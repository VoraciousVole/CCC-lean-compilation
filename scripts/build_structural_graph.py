#!/usr/bin/env python3
"""
Deterministic Structural Graph, Register & Provenance Builder for CCC-lean-compilation.

Reads normalized corpus records from `data/normalized/paragraphs.jsonl` (2,865 records)
and register classifications from either:
  - Wave 1A classification shards (`--shards` or `--shards-glob`), OR
  - Committed `data/graph/structural_index.json` (`--from-existing`, auto-selected
    during cold reproduction when no shards exist on disk).

Recomputes deterministically from `paragraphs.jsonl`:
  1. Unified 7-category pure-`raw_ref` footnote classifications (`4,021` footnotes),
     cross-verified 1-to-1 against shard footnotes when shards are provided.
  2. Exact bidirectional *In Brief* mapping (`81` contiguous blocks, `548` nodes),
     including the 3 cross-Article mappings (`B05`, `B78`, `B81`) and exclusion of
     post-*In Brief* epilogue `1061..1065` ("AMEN").
  3. Closed Draft 2020-12 `structural_index.json` (`edition_note` omitted when None,
     `id`/`kind` stripped from `FootnoteCitation`, `formal_module` mapped per pillar),
     validated strictly via `jsonschema.Draft202012Validator`.
  4. Sibling graph analytics under `--out-dir`:
     - `centrality.json` (`_pagerank_python(alpha=0.85, max_iter=500, tol=1e-10)`)
     - `citation_audit.json` (reciprocity, WCCs, SCCs, pure asymmetric cycles,
       *In Brief* coverage & un-summarized breakdown, footnote category histograms)
     - `clusters.json` (`84` contiguous MECE thematic clusters, verification tiers,
       Phase 2 pilot markers, hubs, and register counts)
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import networkx as nx
from networkx.algorithms.link_analysis.pagerank_alg import _pagerank_python

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PARAGRAPHS_PATH = REPO_ROOT / "data" / "normalized" / "paragraphs.jsonl"
DEFAULT_SCHEMA_PATH = REPO_ROOT / "schemas" / "corpus_and_provenance.schema.json"
DEFAULT_SHARDS_GLOB = "/home/antigravity/.agents/teamwork/m1_worker_*/shard_*.jsonl"
DEFAULT_OUT_DIR = REPO_ROOT / "data" / "graph"
DEFAULT_EXISTING_INDEX = DEFAULT_OUT_DIR / "structural_index.json"

SCHEMA_VERSION = "1.0.0"
EDITION_STRING = "1997 Editio Typica with 2018 CCC 2267 revision verified against vatican.va"
EXPECTED_PARAGRAPH_COUNT = 2865
EXPECTED_IDS = list(range(1, EXPECTED_PARAGRAPH_COUNT + 1))

VALID_REGISTERS = (
    "R1_ONTOLOGY",
    "R2_SACRAMENTAL",
    "R3_DEONTIC",
    "R4_PASTORAL",
)
VALID_REGISTER_SET = frozenset(VALID_REGISTERS)

VALID_FN_CATEGORIES = (
    "SCRIPTURE",
    "COUNCIL",
    "PAPAL",
    "PATRISTIC",
    "CANON_LAW",
    "LITURGICAL",
    "OTHER",
)
VALID_FN_CATEGORY_SET = frozenset(VALID_FN_CATEGORIES)

PILLAR_BOUNDS: dict[int, tuple[int, int]] = {
    1: (1, 1065),
    2: (1066, 1690),
    3: (1691, 2557),
    4: (2558, 2865),
}

# ---------------------------------------------------------------------------
# Unified Pure-raw_ref 7-Category Footnote Classifier
# Precedence: CANON_LAW > COUNCIL > PAPAL > LITURGICAL > PATRISTIC > OTHER > SCRIPTURE
# ---------------------------------------------------------------------------

RE_VATICAN_I_CANON = re.compile(r"Vatican Council I,\s*can\.")
RE_CANON_LAW = re.compile(r"\b(?:CIC|CCEO)\b|Pontificia Commissio Codici")

RE_COUNCIL_VII = re.compile(
    r"\b(?:LG|GS|DV|SC|UR|AG|PO|DH|AA|CD|NA|PC|IM|OT|GE|OE)\b"
    r"(?=\s*(?:\d|II\b|§|,?\s*Ch\.))"
    r"|\bCS 29\s*§|UR II\."
)
RE_COUNCIL_NAMED = re.compile(
    r"\bVatican Council\b|\bDei Filius\b|\bCouncil [Oo]f\b"
    r"|\bLateran Council\b|\bNicen(?:e|o-Constantinopolitan) Creed\b"
)
RE_COUNCIL_DS = re.compile(
    r"\bDS\s*(?:150\b|179\b|286\b|291\b|371\b|525\b|794\b"
    r"|1510\b|1511\b|1569\b|1609\b|1800\b)"
)

# Guard Pope Francis against "St. Francis of Assisi" / "St. Francis de Sales"
# and guard Popes against Patristic sermon attributions (Leo/Gregory the Great).
RE_PAPAL_POPES = re.compile(
    r"(?<!St\.\s)\b(?:"
    r"Francis\b(?!\s+(?:of|de)\b)"
    r"|John Paul (?:II|11)|Paul VI|John XXIII"
    r"|Pius XII|Pius XI|Pius IX|Pius VI"
    r"|Leo XIII|Leo I|Benedict XII|Clement VI|John XXII"
    r"|Damasus 1|Innocent I|Vigilius I"
    r")\b"
)
RE_PAPAL_DOCS = re.compile(
    r"\b(?:Fides Damasi|Humani [Gg]eneris|Indulgentiarum doctrina|Divinae consortium)\b"
    r"|\b(?:CA|FC|CT|RMiss|RM|SRS|RP|LE|MD|CL|DeV|RH|RMat|DM|VQA|HV|EN|MF|CPG|MC|PP|PT|MM)\b"
    r"(?=\s+(?:\d|§|\())"
)
RE_PAPAL_DS = re.compile(r"\bDS\s*(?:71-72|2888|3624|3722|3839)\b")

RE_LITURGICAL = re.compile(
    r"\b(?:Roman Missal|Roman Pontifical|Roman Ritual"
    r"|Byzantine [Ll]iturgy|Byzantine Troparion|Liturgy of St\. John Chrysostom"
    r"|Fanqith|GIRM|GILH|OCF|OCM|OCV|Ordo Consecrationis Virginum"
    r"|RBC|RCIA|De Ben|Rituale per le Chiese|EP I\b|EP III|EP IV"
    r"|Veni, Creator Spiritus|O vere beata nox|Kontakion of Romanos|Adoro te devote)\b"
    r"|\bLH\b|\bOC\b(?=\s*(?:,|Introduction|\d))|\bOP\b(?=\s+\d)"
)

RE_PATRISTIC = re.compile(
    "|".join(
        [
            r"St\. Augustine",
            r"Conf\. 9,11,27",
            r"St\. Monica",
            r"St\. Irenaeus",
            r"Harvey,2,9",
            r"St\. John Chrysostom",
            r"John Chrysostom",
            r"St\. Ambrose",
            r"Tertullian",
            r"St\. Gregory [Oo]f Nyssa",
            r"St\. Gregory [Oo]f Nazianzus",
            r"St\. Gregory the Great",
            r"Pope St\. Gregory the Great",
            r"Origen",
            r"St\. Cyprian",
            r"Cyprian",
            r"St\. Justin",
            r"St\. Ignatius [Oo]f Antioch",
            r"Ad Magn\.",
            r"St\. Cyril [Oo]f Jerusalem",
            r"St\. Hippolytus",
            r"Didache",
            r"St\. Basil",
            r"St\. Leo the Great",
            r"St\. John Damascene",
            r"St\. Jerome",
            r"St\. Athanasius",
            r"Ad Diognetum",
            r"Apostolic Constitutions",
            r"Ep\. Barnabae",
            r"Pastor Hermae",
            r"Evagrius Ponticus",
            r"St\. Maximus the Confessor",
            r"St\. Cyril [Oo]f Alexandria",
            r"Martyrium Polycarpi",
            r"St\. Polycarp",
            r"St\. Clement [Oo]f Rome",
            r"St\. Clement [Oo]f Alexandria",
            r"Clement [Oo]f Alex\.",
            r"St\. Peter Chrysologus",
            r"St\. Benedict",
            r"St\. Hilary [Oo]f Poitiers",
            r"St\. Fulgentius",
            r"Faustus [Oo]f Riez",
            r"Nicetas",
            r"St\. Caesarius [Oo]f Arles",
            r"St\. John Cassian",
            r"St\. Isaac [Oo]f Nineveh",
            r"Epiphanius",
            r"St\. Theophilus [Oo]f Antioch",
            r"Aristides",
            r"Egeria",
            r"St\. Caesaria the Younger",
            r"Ancient Homily for Holy Saturday",
            r"Sermo de die dominica",
        ]
    )
)

RE_OTHER = re.compile(
    "|".join(
        [
            r"St\. Thomas Aquinas",
            r"\bSTh?\b",
            r"\bSCG\b",
            r"St\. Anselm",
            r"St\. Bernard",
            r"St\. Bonaventure",
            r"Hugh of St\. Victor",
            r"Guigo the Carthusian",
            r"Augustine of Dacia",
            r"St\. Francis of Assisi",
            r"St\. Dominic",
            r"St\. Catherine of Siena",
            r"Julian of Norwich",
            r"(?:The )?Imitation of Christ",
            r"St\. Simeon of Thessalonica",
            r"St\. Teresa",
            r"St\. John of the Cross",
            r"St\. Ignatius (?:of )?Loyola",
            r"St\. Francis de Sales",
            r"St\. Rose of Lima",
            r"P\. Hansen",
            r"St\. John Eudes",
            r"St\. Alphonsus Liguori",
            r"St\. John Vianney",
            r"St\. Th[ée]r[èe]se [Oo]f Lisieux",
            r"(?:Bl\.|Blessed) Elizabeth of the Trinity",
            r"Newman",
            r"Sir Thomas More",
            r"St\. Nicholas of Flüe",
            r"\bCDF\b",
            r"\bGCD\b",
            r"Congregation of Rites",
            r"Roman Catechism",
            r"Joan of Arc",
            r"Cicero",
            r"Athanasian Creed",
            r"\bDS\s*(?:1-64|75-76)\b",
            r"eu-logia",
            r"homoousios",
            r"consubstantialis",
            r"Ep\. 8\.",
            r"Extraordinary Synod(?: of Bishops 1985)?",
        ]
    )
)

RE_SCRIPTURE = re.compile(
    r"(?<!Moralia in )\b(?:"
    r"Gen|Ex|Lev|Num|Deut|Dt|Josh|Judg|Ruth|[12]\s*Sam|[12]\s*Kings|[12]\s*Chr"
    r"|Ezra|Neh|Tob|Jdt|Esth|[12]\s*Macc|Job|Pss?|Prov|Eccles|Eccl|Song|Wis|Sir"
    r"|Isa|Is|Jer|Lam|Bar|Ezek|Dan|Hos|Joel|Amos|Am|Obad|Jon|Mic|Nah|Hab|Zeph|Hag|Zech|Mal"
    r"|Mt|Mk|Lk|Jn|Acts|Rom|[12]\s*Cor|Gal|Eph|Phil|Col|[12]\s*Thes|[12]\s*Tim"
    r"|Titus|Phlm|Philem|Heb|Jas|[12]\s*Pet|[123]\s*Jn|Jude|Rev"
    r")\b\s*\d"
)


def classify_footnote(raw_ref: str) -> str:
    """Classify a footnote strictly from its normalized `raw_ref` string."""
    if not isinstance(raw_ref, str) or not raw_ref.strip():
        raise ValueError(f"Invalid empty/non-str footnote raw_ref: {raw_ref!r}")
    if RE_CANON_LAW.search(raw_ref) and not RE_VATICAN_I_CANON.search(raw_ref):
        return "CANON_LAW"
    if (
        RE_COUNCIL_VII.search(raw_ref)
        or RE_COUNCIL_NAMED.search(raw_ref)
        or RE_COUNCIL_DS.search(raw_ref)
    ):
        return "COUNCIL"
    clean_papal = (
        raw_ref.replace("Pope St. Gregory the Great", "")
        .replace("St. Gregory the Great", "")
        .replace("St. Leo the Great", "")
    )
    if (
        RE_PAPAL_POPES.search(clean_papal)
        or RE_PAPAL_DOCS.search(raw_ref)
        or RE_PAPAL_DS.search(raw_ref)
    ):
        return "PAPAL"
    if RE_LITURGICAL.search(raw_ref):
        return "LITURGICAL"
    clean_patristic = raw_ref.replace("Liturgy of St. John Chrysostom", "")
    if RE_PATRISTIC.search(clean_patristic):
        return "PATRISTIC"
    if RE_OTHER.search(raw_ref):
        return "OTHER"
    if RE_SCRIPTURE.search(raw_ref):
        return "SCRIPTURE"
    raise ValueError(f"Unmatched footnote raw_ref: {raw_ref!r}")


# ---------------------------------------------------------------------------
# Canonical 84 MECE Cluster Partition (1..2865)
# ---------------------------------------------------------------------------

CLUSTER_SPECS: tuple[tuple[str, int, int, int, str, bool, str], ...] = (
    ("P1_01_Prologue", 1, 1, 25, "Tier 3", False, "Prologue (13 IN=1)"),
    ("P1_02_CapacityForGod", 1, 26, 49, "Tier 1", False, "Man's Capacity for God (41..43 Analogical Predication; 30 IN=5)"),
    ("P1_03_RevelationOfGod", 1, 50, 73, "Tier 1", False, "Revelation of God (54 PR #18; 62 IN=4)"),
    ("P1_04_TransmissionOfRevelation", 1, 74, 100, "Tier 1", False, "Transmission of Revelation (90 IN=7 #16)"),
    ("P1_05_SacredScripture", 1, 101, 141, "Tier 2", False, "Sacred Scripture (103 IN=5)"),
    ("P1_06_ResponseOfFaith", 1, 142, 184, "Tier 1", False, "Man's Response to God (162 IN=7 #14; self-contains B05)"),
    ("P1_07_CreedsIntro", 1, 185, 198, "Tier 2", False, "Profession of the Christian Faith / Creeds Intro"),
    ("P1_08_BelieveInOneGod", 1, 199, 231, "Tier 1", False, "I Believe in One God (225, 215 IN=5)"),
    ("P1_09_Trinity_TheFather", 1, 232, 267, "Tier 1", True, "The Father & Most Holy Trinity (240 PR #16; 260 IN=6)"),
    ("P1_10_GodTheAlmighty", 1, 268, 278, "Tier 2", False, "The Almighty"),
    ("P1_11_CreatorAndProvidence", 1, 279, 324, "Tier 1", False, "The Creator & Providence (307 IN=8 #9)"),
    ("P1_12_HeavenAndEarth", 1, 325, 354, "Tier 2", False, "Heaven and Earth"),
    ("P1_13_CreationOfMan", 1, 355, 384, "Tier 1", False, "Man (368 IN=11 #1 & PR #13; 360 PR #4; 356 PR #11; 355 PR #20)"),
    ("P1_14_TheFall_OriginalSin", 1, 385, 421, "Tier 1", False, "The Fall & Original Sin (397 PR=0.00189; 396 IN=6)"),
    ("P1_15_JesusChristTitles", 1, 422, 455, "Tier 2", False, "Jesus Christ, Only Son, Lord"),
    ("P1_16_Incarnation_SonOfGod", 1, 456, 483, "Tier 1", False, "Son of God Became Man (460 PR #19; 478 IN=7 #17)"),
    ("P1_17_VirginBirth", 1, 484, 511, "Tier 1", False, "Conceived by Holy Spirit, Born of Mary (494 IN=9 #3)"),
    ("P1_18_MysteriesOfChristsLife", 1, 512, 570, "Tier 1", False, "Mysteries of Christ's Life (541 PR #3 & IN #5; 521 PR #9)"),
    ("P1_19_JesusAndIsrael", 1, 571, 594, "Tier 2", False, "Jesus and Israel"),
    ("P1_20_CrucifixionAndBurial", 1, 595, 630, "Tier 1", False, "Jesus Died Crucified & Buried (604 PR #2; 612 IN=6)"),
    ("P1_21_DescentAndResurrection", 1, 631, 658, "Tier 1", False, "Descent into Hell & Resurrection (653 IN=4)"),
    ("P1_22_AscensionAndJudgment", 1, 659, 682, "Tier 1", False, "Ascension & Final Judgment (669 PR #10; 671 IN=6)"),
    ("P1_23_HolySpirit", 1, 683, 747, "Tier 1", False, "I Believe in the Holy Spirit (695 PR #8 & IN #6; 683 IN=6)"),
    ("P1_24_ChurchInGodsPlan", 1, 748, 780, "Tier 2", False, "The Church in God's Plan (769 IN=6)"),
    ("P1_25_ChurchBodyAndTemple", 1, 781, 810, "Tier 1", False, "People of God, Body, Temple (796 IN=11 #2; 792 PR #7; 795 PR #17)"),
    ("P1_26_FourMarksOfChurch", 1, 811, 870, "Tier 1", False, "One, Holy, Catholic, Apostolic (851 IN=8 #7; 849 IN=7 #15)"),
    ("P1_27_HierarchyLaityConsecrated", 1, 871, 945, "Tier 2", False, "Hierarchy, Laity, Consecrated Life (888 OUT=13)"),
    ("P1_28_CommunionOfSaints", 1, 946, 962, "Tier 2", False, "Communion of Saints"),
    ("P1_29_MaryMotherOfChurch", 1, 963, 975, "Tier 2", False, "Mary, Mother of Christ & Church"),
    ("P1_30_ForgivenessOfSins", 1, 976, 987, "Tier 2", False, "Forgiveness of Sins"),
    ("P1_31_ResurrectionOfTheDead", 1, 988, 1019, "Tier 2", False, "Resurrection of the Dead"),
    ("P1_32_LifeEverlastingAndAmen", 1, 1020, 1065, "Tier 2", False, "Life Everlasting & Creedal Amen"),
    ("P2_01_LiturgyIntro", 2, 1066, 1076, "Tier 3", False, "Part 2 & Sec. 1 Intro"),
    ("P2_02_LiturgyWorkOfTrinity", 2, 1077, 1112, "Tier 1", False, "Liturgy — Work of Trinity (1088 PR #12; 1085 IN=5)"),
    ("P2_03_PaschalMysteryInSacraments", 2, 1113, 1134, "Tier 1", False, "Paschal Mystery in Sacraments (1121 IN=7 #13)"),
    ("P2_04_CelebratingLiturgy", 2, 1135, 1199, "Tier 2", False, "Celebrating the Church's Liturgy (1173, 1140 IN=5)"),
    ("P2_05_LiturgicalDiversity", 2, 1200, 1209, "Tier 2", False, "Liturgical Diversity and Unity (1202 IN=5)"),
    ("P2_06_SevenSacramentsIntro", 2, 1210, 1212, "Tier 2", False, "Seven Sacraments & Initiation Intro (1212 IN=4)"),
    ("P2_07_SacramentOfBaptism", 2, 1213, 1284, "Tier 1", True, "Sacrament of Baptism (1268 PR #14 & IN #12)"),
    ("P2_08_SacramentOfConfirmation", 2, 1285, 1321, "Tier 2", False, "Sacrament of Confirmation"),
    ("P2_09_SacramentOfEucharist", 2, 1322, 1419, "Tier 1", False, "Sacrament of the Eucharist (1369 P2 PR #4; 1391 P2 PR #5)"),
    ("P2_10_PenanceAndReconciliation", 2, 1420, 1498, "Tier 1", False, "Penance and Reconciliation (1434 P2 PR #9)"),
    ("P2_11_AnointingOfTheSick", 2, 1499, 1532, "Tier 2", False, "Anointing of the Sick"),
    ("P2_12_HolyOrders", 2, 1533, 1600, "Tier 1", False, "Holy Orders (1545 P2 PR #7; 1536 IN=5)"),
    ("P2_13_Matrimony", 2, 1601, 1666, "Tier 1", False, "Matrimony (1640 P2 PR #10)"),
    ("P2_14_Sacramentals", 2, 1667, 1679, "Tier 2", False, "Sacramentals (1674 IN=6)"),
    ("P2_15_ChristianFunerals", 2, 1680, 1690, "Tier 3", False, "Christian Funerals (no In Brief)"),
    ("P3_01_LifeInChristIntro", 3, 1691, 1700, "Tier 3", False, "Part 3 & Ch. 1 Intro"),
    ("P3_02_ImageOfGod", 3, 1701, 1715, "Tier 2", False, "Image of God (1702 P3 PR #10; 1703 IN=6)"),
    ("P3_03_VocationToBeatitude", 3, 1716, 1729, "Tier 1", False, "Vocation to Beatitude (1716 PR #6)"),
    ("P3_04_MansFreedom", 3, 1730, 1748, "Tier 1", False, "Man's Freedom (1735 IN=8 #11)"),
    ("P3_05_MoralityOfHumanActs", 3, 1749, 1761, "Tier 1", True, "Morality of Human Acts (1756 IN=6)"),
    ("P3_06_MoralityOfPassions", 3, 1762, 1775, "Tier 2", False, "Morality of the Passions"),
    ("P3_07_MoralConscience", 3, 1776, 1802, "Tier 1", False, "Moral Conscience"),
    ("P3_08_TheVirtues", 3, 1803, 1845, "Tier 1", False, "The Virtues (1827 IN=9 #4; 1807 IN=8 #8; 1814 OUT=35)"),
    ("P3_09_Sin", 3, 1846, 1876, "Tier 1", False, "Sin (1850 P3 PR #5)"),
    ("P3_10_PersonAndSociety", 3, 1877, 1896, "Tier 1", False, "Person and Society (1879 P3 PR #7; 1881 P3 PR #9)"),
    ("P3_11_ParticipationSocialLife", 3, 1897, 1927, "Tier 2", False, "Participation in Social Life"),
    ("P3_12_SocialJustice", 3, 1928, 1948, "Tier 1", False, "Social Justice (1939 IN=8 #10)"),
    ("P3_13_MoralLaw", 3, 1949, 1986, "Tier 1", False, "Moral Law (1953 P3 PR #4)"),
    ("P3_14_GraceAndJustification", 3, 1987, 2029, "Tier 1", False, "Grace and Justification (1996 IN=6)"),
    ("P3_15_ChurchMotherAndTeacher", 3, 2030, 2051, "Tier 2", False, "Church, Mother and Teacher"),
    ("P3_16_TenCommandmentsOverview", 3, 2052, 2082, "Tier 2", False, "Ten Commandments Overview (incl. 2076..2077)"),
    ("P3_17_FirstCommandment", 3, 2083, 2141, "Tier 2", False, "First Commandment"),
    ("P3_18_SecondCommandment", 3, 2142, 2167, "Tier 2", False, "Second Commandment"),
    ("P3_19_ThirdCommandment", 3, 2168, 2195, "Tier 2", False, "Third Commandment"),
    ("P3_20_FourthCommandment", 3, 2196, 2257, "Tier 1", False, "Fourth Commandment (2242 PR #1)"),
    ("P3_21_FifthCommandment", 3, 2258, 2330, "Tier 1", False, "Fifth Commandment (incl. 2018 CCC 2267)"),
    ("P3_22_SixthCommandment", 3, 2331, 2400, "Tier 2", False, "Sixth Commandment"),
    ("P3_23_SeventhCommandment", 3, 2401, 2463, "Tier 1", False, "Seventh Commandment (incl. 2436; 2443 IN=7 #18; 2442 P3 PR #8)"),
    ("P3_24_EighthCommandment", 3, 2464, 2513, "Tier 2", False, "Eighth Commandment (2500 IN=6)"),
    ("P3_25_NinthCommandment", 3, 2514, 2533, "Tier 2", False, "Ninth Commandment"),
    ("P3_26_TenthCommandment", 3, 2534, 2557, "Tier 1", False, "Tenth Commandment (2546 PR #5)"),
    ("P4_01_RevelationOfPrayer_OT", 4, 2558, 2597, "Tier 3", False, "Revelation of Prayer & Old Testament (2568 IN=5)"),
    ("P4_02_PrayerInFullnessOfTime", 4, 2598, 2622, "Tier 3", False, "Prayer in Fullness of Time (2616 PR)"),
    ("P4_03_PrayerInAgeOfChurch", 4, 2623, 2649, "Tier 3", False, "Prayer in Age of the Church (2632 IN=5)"),
    ("P4_04_WellspringsOfPrayer", 4, 2650, 2662, "Tier 3", False, "At the Wellsprings of Prayer"),
    ("P4_05_TheWayOfPrayer", 4, 2663, 2682, "Tier 3", False, "The Way of Prayer (2676 IN=5; 2677 IN=4)"),
    ("P4_06_GuidesForPrayer", 4, 2683, 2696, "Tier 3", False, "Guides for Prayer (2684 IN=4)"),
    ("P4_07_ExpressionsOfPrayer", 4, 2697, 2724, "Tier 3", False, "Expressions of Prayer (2715 PR)"),
    ("P4_08_BattleOfPrayer_HourOfJesus", 4, 2725, 2758, "Tier 3", False, "Battle of Prayer & Hour of Jesus (self-contains B78)"),
    ("P4_09_LordsPrayer_SummaryOfGospel", 4, 2759, 2776, "Tier 3", False, "Lord's Prayer: Summary of Gospel (2763)"),
    ("P4_10_OurFatherInHeaven", 4, 2777, 2802, "Tier 2", False, "Our Father Who Art in Heaven (2780 PR #15, P4 #1 PR)"),
    ("P4_11_SevenPetitionsAndDoxology", 4, 2803, 2865, "Tier 2", False, "Seven Petitions & Final Doxology (2816 P4 #1 IN=5; self-contains B81)"),
)


# ---------------------------------------------------------------------------
# Loading & Deterministic Validation Helpers
# ---------------------------------------------------------------------------

def load_normalized_paragraphs(path: Path) -> dict[int, dict[str, Any]]:
    """Load and strictly validate all 2,865 normalized paragraph records."""
    if not path.is_file():
        raise FileNotFoundError(f"Normalized corpus file not found: {path}")

    paras: dict[int, dict[str, Any]] = {}
    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw_line in enumerate(fh, start=1):
            line = raw_line.strip()
            if not line:
                continue
            rec = json.loads(line)
            cid = rec.get("ccc_id")
            if type(cid) is not int or not (1 <= cid <= EXPECTED_PARAGRAPH_COUNT):
                raise ValueError(f"Invalid ccc_id at {path}:{line_no}: {cid!r}")
            if cid in paras:
                raise ValueError(f"Duplicate ccc_id {cid} in {path}")

            pillar = rec.get("pillar")
            if type(pillar) is not int or pillar not in PILLAR_BOUNDS:
                raise ValueError(f"Invalid pillar for CCC {cid}: {pillar!r}")
            lo, hi = PILLAR_BOUNDS[pillar]
            if not (lo <= cid <= hi):
                raise ValueError(f"CCC {cid} out of bounds for pillar {pillar}")

            if type(rec.get("is_in_brief")) is not bool:
                raise ValueError(f"CCC {cid} has non-bool is_in_brief: {rec.get('is_in_brief')!r}")

            hp = rec.get("hierarchy_path")
            if not isinstance(hp, list) or not hp or not all(isinstance(s, str) and s for s in hp):
                raise ValueError(f"CCC {cid} has invalid hierarchy_path: {hp!r}")

            text = rec.get("text")
            char_len = rec.get("char_length")
            sha = rec.get("text_sha256")
            if not isinstance(text, str) or type(char_len) is not int or char_len != len(text) or char_len < 1:
                raise ValueError(f"CCC {cid} text/char_length mismatch")
            expected_sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
            if sha != expected_sha:
                raise ValueError(f"CCC {cid} SHA-256 mismatch: {sha} != {expected_sha}")

            refs = rec.get("margin_cross_refs")
            if not isinstance(refs, list) or any(type(x) is not int for x in refs):
                raise ValueError(f"CCC {cid} invalid margin_cross_refs: {refs!r}")
            if len(set(refs)) != len(refs):
                raise ValueError(f"CCC {cid} duplicate margin_cross_refs: {refs!r}")
            for ref in refs:
                if not (1 <= ref <= EXPECTED_PARAGRAPH_COUNT) or ref == cid:
                    raise ValueError(f"CCC {cid} invalid/self margin_cross_ref {ref}")

            paras[cid] = rec

    if sorted(paras.keys()) != EXPECTED_IDS:
        missing = sorted(set(EXPECTED_IDS) - set(paras.keys()))
        raise ValueError(f"Incomplete corpus coverage: count={len(paras)}, missing={missing[:10]}")

    # Verify incoming_cross_refs exact transpose parity
    expected_incoming: dict[int, set[int]] = {cid: set() for cid in EXPECTED_IDS}
    for cid, rec in paras.items():
        for dst in rec["margin_cross_refs"]:
            expected_incoming[dst].add(cid)

    inc_mismatches = 0
    for cid, rec in paras.items():
        inc = rec.get("incoming_cross_refs")
        if not isinstance(inc, list) or any(type(x) is not int for x in inc):
            raise ValueError(f"CCC {cid} invalid incoming_cross_refs")
        if set(inc) != expected_incoming[cid] or len(inc) != len(set(inc)):
            inc_mismatches += 1
    if inc_mismatches:
        raise ValueError(f"Found {inc_mismatches} incoming_cross_refs mismatches in {path}")

    return paras


def check_no_copyright_prose_leak(
    paras: dict[int, dict[str, Any]],
    rationales: dict[int, str],
    ngram_len: int = 8,
) -> None:
    """Assert zero contiguous >=8-word prose copies from CCC body text inside register_rationale."""
    word_re = re.compile(r"\w+")
    corpus_ngrams: dict[tuple[str, ...], int] = {}
    for cid, rec in paras.items():
        words = word_re.findall(rec["text"].lower())
        if len(words) >= ngram_len:
            for i in range(len(words) - ngram_len + 1):
                corpus_ngrams.setdefault(tuple(words[i : i + ngram_len]), cid)

    leaks: list[tuple[int, int, str]] = []
    for cid, rationale in rationales.items():
        r_words = word_re.findall(rationale.lower())
        if len(r_words) >= ngram_len:
            for i in range(len(r_words) - ngram_len + 1):
                gram = tuple(r_words[i : i + ngram_len])
                if gram in corpus_ngrams:
                    leaks.append((cid, corpus_ngrams[gram], " ".join(gram)))
    if leaks:
        raise ValueError(
            f"Copyright prose leak detected (>= {ngram_len}-word overlap) in register_rationale: {leaks[:5]}"
        )


def load_classifications_from_shards(
    shard_paths: list[Path],
    paras: dict[int, dict[str, Any]],
) -> tuple[dict[int, dict[str, Any]], dict[int, dict[int, str]]]:
    """Load and validate classification shards and cross-check shard footnote classifications."""
    classifications: dict[int, dict[str, Any]] = {}
    shard_fn_cats: dict[int, dict[int, str]] = {}

    for sp in sorted(shard_paths):
        if not sp.is_file():
            raise FileNotFoundError(f"Shard file not found: {sp}")
        with sp.open("r", encoding="utf-8") as fh:
            for line_no, raw_line in enumerate(fh, start=1):
                line = raw_line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                cid = rec.get("ccc_id")
                if type(cid) is not int or not (1 <= cid <= EXPECTED_PARAGRAPH_COUNT):
                    raise ValueError(f"Invalid ccc_id in {sp}:{line_no}: {cid!r}")
                if cid in classifications:
                    raise ValueError(f"Duplicate ccc_id {cid} across shards (seen in {sp})")

                primary = rec.get("primary_register")
                if primary not in VALID_REGISTER_SET:
                    raise ValueError(f"Invalid primary_register on CCC {cid}: {primary!r}")

                secondary = rec.get("secondary_registers")
                if not isinstance(secondary, list) or any(r not in VALID_REGISTER_SET for r in secondary):
                    raise ValueError(f"Invalid secondary_registers on CCC {cid}: {secondary!r}")
                if len(set(secondary)) != len(secondary):
                    raise ValueError(f"Duplicate register in secondary_registers on CCC {cid}: {secondary!r}")
                if primary in secondary:
                    raise ValueError(f"primary_register {primary} overlaps secondary_registers on CCC {cid}")

                rationale = rec.get("register_rationale")
                if not isinstance(rationale, str) or not rationale.strip():
                    raise ValueError(f"Missing/empty register_rationale on CCC {cid}")

                s_fns = rec.get("footnotes")
                p_fns = paras[cid]["footnotes"]
                if not isinstance(s_fns, list) or len(s_fns) != len(p_fns):
                    raise ValueError(
                        f"Footnote count mismatch on CCC {cid}: shard={len(s_fns) if isinstance(s_fns, list) else None} vs corpus={len(p_fns)}"
                    )
                cat_map: dict[int, str] = {}
                for sf, pf in zip(s_fns, p_fns):
                    fnum = sf.get("footnote_num")
                    fref = sf.get("raw_ref")
                    fcat = sf.get("category")
                    if type(fnum) is not int or fnum != pf["footnote_num"] or fref != pf["raw_ref"]:
                        raise ValueError(f"Footnote metadata mismatch on CCC {cid}: {sf!r} vs {pf!r}")
                    if fcat not in VALID_FN_CATEGORY_SET:
                        raise ValueError(f"Invalid footnote category on CCC {cid}:{fnum}: {fcat!r}")
                    cat_map[fnum] = fcat

                classifications[cid] = {
                    "primary_register": primary,
                    "secondary_registers": list(secondary),
                    "register_rationale": rationale,
                }
                shard_fn_cats[cid] = cat_map

    if sorted(classifications.keys()) != EXPECTED_IDS:
        missing = sorted(set(EXPECTED_IDS) - set(classifications.keys()))
        raise ValueError(f"Incomplete shard coverage: got {len(classifications)}, missing={missing[:15]}")

    check_no_copyright_prose_leak(
        paras,
        {cid: v["register_rationale"] for cid, v in classifications.items()},
    )
    return classifications, shard_fn_cats


def load_classifications_from_existing_index(
    index_path: Path,
    paras: dict[int, dict[str, Any]],
) -> dict[int, dict[str, Any]]:
    """Load primary_register, secondary_registers, register_rationale in cold/existing mode."""
    if not index_path.is_file():
        raise FileNotFoundError(f"Existing structural_index.json not found for --from-existing mode: {index_path}")
    data = json.loads(index_path.read_text(encoding="utf-8"))
    nodes = data.get("paragraphs", [])
    if not isinstance(nodes, list):
        raise ValueError(f"Invalid paragraphs list in {index_path}")

    classifications: dict[int, dict[str, Any]] = {}
    for node in nodes:
        cid = node.get("ccc_id")
        if type(cid) is not int or not (1 <= cid <= EXPECTED_PARAGRAPH_COUNT):
            raise ValueError(f"Invalid ccc_id in {index_path}: {cid!r}")
        if cid in classifications:
            raise ValueError(f"Duplicate ccc_id {cid} in {index_path}")

        primary = node.get("primary_register")
        if primary not in VALID_REGISTER_SET:
            raise ValueError(f"Invalid primary_register on CCC {cid} in {index_path}: {primary!r}")

        secondary = node.get("secondary_registers", [])
        if not isinstance(secondary, list) or any(r not in VALID_REGISTER_SET for r in secondary):
            raise ValueError(f"Invalid secondary_registers on CCC {cid} in {index_path}: {secondary!r}")
        if len(set(secondary)) != len(secondary) or primary in secondary:
            raise ValueError(f"Duplicate or overlapping secondary_registers on CCC {cid} in {index_path}")

        rationale = node.get("register_rationale")
        if not isinstance(rationale, str) or not rationale.strip():
            raise ValueError(f"Missing/empty register_rationale on CCC {cid} in {index_path}")

        classifications[cid] = {
            "primary_register": primary,
            "secondary_registers": list(secondary),
            "register_rationale": rationale,
        }

    if sorted(classifications.keys()) != EXPECTED_IDS:
        missing = sorted(set(EXPECTED_IDS) - set(classifications.keys()))
        raise ValueError(f"Incomplete coverage in {index_path}: missing={missing[:15]}")

    check_no_copyright_prose_leak(
        paras,
        {cid: v["register_rationale"] for cid, v in classifications.items()},
    )
    return classifications


# ---------------------------------------------------------------------------
# Bidirectional In-Brief Mapping (81 Blocks, 548 Nodes)
# ---------------------------------------------------------------------------

def compute_in_brief_mapping(
    paras: dict[int, dict[str, Any]],
) -> tuple[
    dict[int, list[int]],
    dict[int, list[int]],
    list[dict[str, Any]],
    dict[str, Any],
]:
    """
    Group contiguous `is_in_brief == True` runs (81 blocks, never by headings),
    map 78 standard blocks to immediately preceding same-hierarchy_path body
    segments (excluding post-In-Brief epilogue 1061..1065 "AMEN"), and map the
    3 cross-Article blocks (B05, B78, B81) accurately per m1_explorer_2/handoff.md.
    """
    blocks: list[list[int]] = []
    cur: list[int] = []
    for cid in EXPECTED_IDS:
        if paras[cid]["is_in_brief"]:
            cur.append(cid)
        elif cur:
            blocks.append(cur)
            cur = []
    if cur:
        blocks.append(cur)

    if len(blocks) != 81:
        raise AssertionError(f"Expected 81 contiguous In-Brief blocks, found {len(blocks)}")
    total_ib = sum(len(b) for b in blocks)
    if total_ib != 548:
        raise AssertionError(f"Expected 548 In-Brief nodes, found {total_ib}")

    summarizes_body_ids: dict[int, list[int]] = {}
    block_records: list[dict[str, Any]] = []
    same_hp_mapped_body_ids: set[int] = set()
    cross_article_leaf_ids: set[int] = set()

    for idx, ib_ids in enumerate(blocks, start=1):
        block_id = f"B{idx:02d}"
        hp0 = paras[ib_ids[0]]["hierarchy_path"]
        if not all(paras[x]["hierarchy_path"] == hp0 for x in ib_ids):
            raise AssertionError(f"In-Brief block {block_id} {ib_ids} crosses hierarchy_path!")

        # Walk backwards strictly across immediately preceding same-hierarchy_path non-In-Brief nodes
        p = ib_ids[0] - 1
        same_hp_body: list[int] = []
        while p >= 1 and (not paras[p]["is_in_brief"]) and paras[p]["hierarchy_path"] == hp0:
            same_hp_body.append(p)
            p -= 1
        same_hp_body.reverse()
        if not same_hp_body:
            raise AssertionError(f"In-Brief block {block_id} {ib_ids} has no preceding same-hierarchy_path body!")
        same_hp_mapped_body_ids.update(same_hp_body)

        is_cross_article = False
        if block_id == "B05":
            assert ib_ids == list(range(176, 185)), f"Unexpected B05 range: {ib_ids}"
            assert same_hp_body == list(range(166, 176)), f"Unexpected B05 Art.2 body: {same_hp_body}"
            is_cross_article = True
            art1_plus_intro = list(range(142, 166))
            art2 = same_hp_body
            cross_article_leaf_ids.update(range(144, 166))
            for ib in (176, 177, 178, 179, 180, 183, 184):
                summarizes_body_ids[ib] = list(art1_plus_intro)
            for ib in (181, 182):
                summarizes_body_ids[ib] = list(art2)
        elif block_id == "B78":
            assert ib_ids == list(range(2752, 2759)), f"Unexpected B78 range: {ib_ids}"
            assert same_hp_body == list(range(2746, 2752)), f"Unexpected B78 Art.3 body: {same_hp_body}"
            is_cross_article = True
            art2_battle = list(range(2725, 2746))
            art3_hour = same_hp_body
            cross_article_leaf_ids.update(art2_battle)
            for ib in range(2752, 2758):
                summarizes_body_ids[ib] = list(art2_battle)
            summarizes_body_ids[2758] = list(art3_hour)
        elif block_id == "B81":
            assert ib_ids == list(range(2857, 2866)), f"Unexpected B81 range: {ib_ids}"
            assert same_hp_body == list(range(2855, 2857)), f"Unexpected B81 Art.4 body: {same_hp_body}"
            is_cross_article = True
            ch3_petitions = list(range(2803, 2855))
            art4_dox = same_hp_body
            cross_article_leaf_ids.update(ch3_petitions)
            for ib in range(2857, 2865):
                summarizes_body_ids[ib] = list(ch3_petitions)
            summarizes_body_ids[2865] = list(art4_dox)
        else:
            for ib in ib_ids:
                summarizes_body_ids[ib] = list(same_hp_body)

        block_union = sorted({bid for ib in ib_ids for bid in summarizes_body_ids[ib]})
        block_records.append(
            {
                "block_id": block_id,
                "pillar": paras[ib_ids[0]]["pillar"],
                "in_brief_ids": ib_ids,
                "in_brief_count": len(ib_ids),
                "summarizes_body_ids": block_union,
                "summarizes_body_count": len(block_union),
                "is_cross_article": is_cross_article,
                "hierarchy_path": hp0,
                "hierarchy_tail": hp0[-1],
            }
        )

    # Exact symmetric transpose onto is_in_brief == False nodes
    all_body_ids = [cid for cid in EXPECTED_IDS if not paras[cid]["is_in_brief"]]
    summarized_by: dict[int, list[int]] = {cid: [] for cid in all_body_ids}
    for ib_id, body_list in sorted(summarizes_body_ids.items()):
        if not paras[ib_id]["is_in_brief"]:
            raise AssertionError(f"Non-In-Brief node {ib_id} assigned summarizes_body_ids!")
        if not body_list:
            raise AssertionError(f"In-Brief node {ib_id} has empty summarizes_body_ids!")
        if body_list != sorted(set(body_list)):
            raise AssertionError(f"Unsorted/duplicate summarizes_body_ids on {ib_id}")
        for b_id in body_list:
            if b_id == ib_id:
                raise AssertionError(f"Self-link in In-Brief mapping on {ib_id}")
            if paras[b_id]["is_in_brief"]:
                raise AssertionError(f"In-Brief cycle/target error: {ib_id} -> {b_id} (is_in_brief=True)")
            summarized_by[b_id].append(ib_id)

    for b_id in summarized_by:
        summarized_by[b_id].sort()

    # Assert 100% transpose symmetry & zero cycles
    for ib_id, body_list in summarizes_body_ids.items():
        for b_id in body_list:
            assert ib_id in summarized_by[b_id]
    for b_id, ib_list in summarized_by.items():
        for ib_id in ib_list:
            assert b_id in summarizes_body_ids[ib_id]
    assert set(summarizes_body_ids.keys()) & set(summarized_by.keys()) == set()

    # Audit un-summarized & structural intro breakdown
    dup_heading_ids = [
        cid
        for cid in EXPECTED_IDS
        if paras[cid]["is_in_brief"]
        and "IN BRIEF" in paras[cid]["headings"]
        and cid > 1
        and paras[cid - 1]["is_in_brief"]
    ]
    ib_with_xrefs = [
        {
            "ccc_id": cid,
            "margin_cross_refs": paras[cid]["margin_cross_refs"],
            "incoming_cross_refs": paras[cid]["incoming_cross_refs"],
        }
        for cid in EXPECTED_IDS
        if paras[cid]["is_in_brief"]
        and (paras[cid]["margin_cross_refs"] or paras[cid]["incoming_cross_refs"])
    ]

    mapped_leaf_ids = sorted(same_hp_mapped_body_ids | cross_article_leaf_ids)
    assert len(same_hp_mapped_body_ids) == 2093
    assert len(cross_article_leaf_ids) == 95
    assert len(mapped_leaf_ids) == 2188

    all_mapped_body = sorted(cid for cid, ibs in summarized_by.items() if ibs)
    strictly_unmapped_body = sorted(cid for cid, ibs in summarized_by.items() if not ibs)

    prologue_ids = list(range(1, 26))
    amen_ids = list(range(1061, 1066))
    funerals_ids = list(range(1680, 1691))
    non_leaf_intro_ids = sorted(
        set(all_body_ids) - set(mapped_leaf_ids) - set(prologue_ids) - set(amen_ids) - set(funerals_ids)
    )
    assert len(non_leaf_intro_ids) == 88

    # Group non-leaf intro IDs into hierarchy_path-contiguous segments (29 segments)
    intro_segments: list[dict[str, Any]] = []
    cur_seg: list[int] = []
    for cid in non_leaf_intro_ids:
        if (
            not cur_seg
            or (
                cid == cur_seg[-1] + 1
                and paras[cid]["hierarchy_path"] == paras[cur_seg[-1]]["hierarchy_path"]
            )
        ):
            cur_seg.append(cid)
        else:
            intro_segments.append(
                {
                    "start_id": cur_seg[0],
                    "end_id": cur_seg[-1],
                    "count": len(cur_seg),
                    "hierarchy_path": paras[cur_seg[0]]["hierarchy_path"],
                    "covered_by_b05": cur_seg == [142, 143],
                }
            )
            cur_seg = [cid]
    if cur_seg:
        intro_segments.append(
            {
                "start_id": cur_seg[0],
                "end_id": cur_seg[-1],
                "count": len(cur_seg),
                "hierarchy_path": paras[cur_seg[0]]["hierarchy_path"],
                "covered_by_b05": cur_seg == [142, 143],
            }
        )
    assert len(intro_segments) == 29

    audit_summary = {
        "block_count": len(block_records),
        "in_brief_node_count": total_ib,
        "body_node_count": len(all_body_ids),
        "duplicate_raw_heading_node_ids": dup_heading_ids,
        "in_brief_nodes_with_cross_refs": ib_with_xrefs,
        "same_hierarchy_path_mapped_body_count": len(same_hp_mapped_body_ids),
        "cross_article_mapped_leaf_body_count": len(cross_article_leaf_ids),
        "mapped_leaf_body_count": len(mapped_leaf_ids),
        "mapped_echoed_chapter_intro_ids": [142, 143],
        "total_mapped_body_count": len(all_mapped_body),
        "strictly_unmapped_body_count": len(strictly_unmapped_body),
        "strictly_unmapped_body_ids": strictly_unmapped_body,
        "unsummarized_leaf_and_intro_count": len(prologue_ids) + len(amen_ids) + len(funerals_ids) + len(non_leaf_intro_ids),
        "unsummarized_breakdown": {
            "prologue": {
                "count": len(prologue_ids),
                "start_id": 1,
                "end_id": 25,
                "ids": prologue_ids,
            },
            "creed_amen_epilogue": {
                "count": len(amen_ids),
                "start_id": 1061,
                "end_id": 1065,
                "ids": amen_ids,
            },
            "christian_funerals": {
                "count": len(funerals_ids),
                "start_id": 1680,
                "end_id": 1690,
                "ids": funerals_ids,
            },
            "structural_intro_segments": {
                "segment_count": len(intro_segments),
                "total_intro_paragraphs": len(non_leaf_intro_ids),
                "b05_covered_intro_ids": [142, 143],
                "strictly_unmapped_intro_count": len(non_leaf_intro_ids) - 2,
                "segments": intro_segments,
            },
        },
        "blocks": block_records,
    }
    return summarizes_body_ids, summarized_by, block_records, audit_summary


# ---------------------------------------------------------------------------
# Graph Construction & Analytics Builders
# ---------------------------------------------------------------------------

def build_citation_digraph(structural_nodes: list[dict[str, Any]]) -> nx.DiGraph:
    """Construct the 2,865-node directed citation graph over margin_cross_refs."""
    G = nx.DiGraph()
    for node in structural_nodes:
        cid = node["ccc_id"]
        G.add_node(
            cid,
            pillar=node["pillar"],
            is_in_brief=node["is_in_brief"],
            primary_register=node["primary_register"],
        )
    for node in structural_nodes:
        src = node["ccc_id"]
        for dst in node["margin_cross_refs"]:
            if src == dst:
                raise AssertionError(f"Self-loop detected on CCC {src}")
            if not G.has_node(dst):
                raise AssertionError(f"Out-of-range citation {src} -> {dst}")
            if G.has_edge(src, dst):
                raise AssertionError(f"Duplicate citation edge {src} -> {dst}")
            G.add_edge(src, dst)
    return G


def build_centrality_json(
    structural_nodes: list[dict[str, Any]],
    G: nx.DiGraph,
    pagerank: dict[int, float],
) -> dict[str, Any]:
    """Compute centrality rankings, per-pillar hubs, register breakdown, and node list."""
    node_by_id = {n["ccc_id"]: n for n in structural_nodes}
    in_deg = dict(G.in_degree())
    out_deg = dict(G.out_degree())

    def hub_entry(rank: int, cid: int) -> dict[str, Any]:
        n = node_by_id[cid]
        return {
            "rank": rank,
            "ccc_id": cid,
            "pillar": n["pillar"],
            "is_in_brief": n["is_in_brief"],
            "primary_register": n["primary_register"],
            "pagerank": round(pagerank[cid], 12),
            "in_degree": in_deg[cid],
            "out_degree": out_deg[cid],
            "hierarchy_tail": n["hierarchy_path"][-1],
        }

    top_pr_ids = sorted(EXPECTED_IDS, key=lambda cid: (-pagerank[cid], cid))[:25]
    top_in_ids = sorted(EXPECTED_IDS, key=lambda cid: (-in_deg[cid], -pagerank[cid], cid))[:25]
    top_out_ids = sorted(EXPECTED_IDS, key=lambda cid: (-out_deg[cid], -pagerank[cid], cid))[:25]

    per_pillar_top_10: dict[str, Any] = {}
    for p in (1, 2, 3, 4):
        p_ids = [cid for cid in EXPECTED_IDS if node_by_id[cid]["pillar"] == p]
        p_pr = sorted(p_ids, key=lambda cid: (-pagerank[cid], cid))[:10]
        p_in = sorted(p_ids, key=lambda cid: (-in_deg[cid], -pagerank[cid], cid))[:10]
        p_out = sorted(p_ids, key=lambda cid: (-out_deg[cid], -pagerank[cid], cid))[:10]
        per_pillar_top_10[str(p)] = {
            "pillar": p,
            "node_count": len(p_ids),
            "top_10_pagerank": [hub_entry(i, cid) for i, cid in enumerate(p_pr, 1)],
            "top_10_in_degree": [hub_entry(i, cid) for i, cid in enumerate(p_in, 1)],
            "top_10_out_degree": [hub_entry(i, cid) for i, cid in enumerate(p_out, 1)],
        }

    # Degree partition & cross-pillar matrix
    isolated = [cid for cid in EXPECTED_IDS if in_deg[cid] == 0 and out_deg[cid] == 0]
    isolated_ib = [cid for cid in isolated if node_by_id[cid]["is_in_brief"]]
    isolated_body = [cid for cid in isolated if not node_by_id[cid]["is_in_brief"]]
    source_only = [cid for cid in EXPECTED_IDS if in_deg[cid] == 0 and out_deg[cid] > 0]
    sink_only = [cid for cid in EXPECTED_IDS if in_deg[cid] > 0 and out_deg[cid] == 0]
    both_in_out = [cid for cid in EXPECTED_IDS if in_deg[cid] > 0 and out_deg[cid] > 0]
    ib_with_edges = [cid for cid in EXPECTED_IDS if node_by_id[cid]["is_in_brief"] and (in_deg[cid] > 0 or out_deg[cid] > 0)]

    cross_pillar: dict[str, dict[str, int]] = {
        str(sp): {str(dp): 0 for dp in (1, 2, 3, 4)} | {"total_out": 0}
        for sp in (1, 2, 3, 4)
    }
    for u, v in G.edges():
        pu = str(node_by_id[u]["pillar"])
        pv = str(node_by_id[v]["pillar"])
        cross_pillar[pu][pv] += 1
        cross_pillar[pu]["total_out"] += 1

    # Register breakdown (global & per-pillar, primary & secondary)
    def summarize_registers(ids: list[int]) -> dict[str, Any]:
        p_counts = Counter(node_by_id[cid]["primary_register"] for cid in ids)
        s_counts = Counter(
            reg for cid in ids for reg in node_by_id[cid]["secondary_registers"]
        )
        any_counts = Counter()
        ib_counts = Counter(
            node_by_id[cid]["primary_register"]
            for cid in ids
            if node_by_id[cid]["is_in_brief"]
        )
        for cid in ids:
            n = node_by_id[cid]
            for reg in {n["primary_register"], *n["secondary_registers"]}:
                any_counts[reg] += 1

        total = len(ids)
        mean_pr_by_reg = {}
        for reg in VALID_REGISTERS:
            r_ids = [cid for cid in ids if node_by_id[cid]["primary_register"] == reg]
            mean_pr_by_reg[reg] = round(sum(pagerank[c] for c in r_ids) / len(r_ids), 12) if r_ids else 0.0

        return {
            "node_count": total,
            "primary_counts": {r: p_counts[r] for r in VALID_REGISTERS},
            "primary_shares": {r: round(p_counts[r] / total, 6) if total else 0.0 for r in VALID_REGISTERS},
            "secondary_counts": {r: s_counts[r] for r in VALID_REGISTERS},
            "total_secondary_assignments": sum(s_counts.values()),
            "any_register_coverage": {r: any_counts[r] for r in VALID_REGISTERS},
            "in_brief_primary_counts": {r: ib_counts[r] for r in VALID_REGISTERS},
            "mean_pagerank_by_primary_register": mean_pr_by_reg,
        }

    register_breakdown = {
        "global": summarize_registers(EXPECTED_IDS),
        "per_pillar": {
            str(p): summarize_registers([cid for cid in EXPECTED_IDS if node_by_id[cid]["pillar"] == p])
            for p in (1, 2, 3, 4)
        },
    }

    nodes_metrics = [
        {
            "ccc_id": cid,
            "pillar": node_by_id[cid]["pillar"],
            "is_in_brief": node_by_id[cid]["is_in_brief"],
            "primary_register": node_by_id[cid]["primary_register"],
            "pagerank": round(pagerank[cid], 12),
            "in_degree": in_deg[cid],
            "out_degree": out_deg[cid],
        }
        for cid in EXPECTED_IDS
    ]

    return {
        "schema_version": SCHEMA_VERSION,
        "graph_algorithm": {
            "pagerank_function": "networkx.algorithms.link_analysis.pagerank_alg._pagerank_python",
            "alpha": 0.85,
            "max_iter": 500,
            "tol": 1e-10,
        },
        "global_summary": {
            "node_count": G.number_of_nodes(),
            "edge_count": G.number_of_edges(),
            "density": round(nx.density(G), 10),
            "mean_in_degree": round(sum(in_deg.values()) / G.number_of_nodes(), 6),
            "mean_out_degree": round(sum(out_deg.values()) / G.number_of_nodes(), 6),
            "max_in_degree": max(in_deg.values()),
            "max_out_degree": max(out_deg.values()),
            "pagerank_sum": round(sum(pagerank.values()), 10),
            "degree_partition": {
                "isolated": len(isolated),
                "isolated_in_brief": len(isolated_ib),
                "isolated_body": len(isolated_body),
                "source_only": len(source_only),
                "sink_only": len(sink_only),
                "both_in_and_out": len(both_in_out),
                "in_brief_with_edges": len(ib_with_edges),
            },
            "cross_pillar_edge_matrix": cross_pillar,
        },
        "top_25_global": {
            "pagerank": [hub_entry(i, cid) for i, cid in enumerate(top_pr_ids, 1)],
            "in_degree": [hub_entry(i, cid) for i, cid in enumerate(top_in_ids, 1)],
            "out_degree": [hub_entry(i, cid) for i, cid in enumerate(top_out_ids, 1)],
        },
        "per_pillar_top_10": per_pillar_top_10,
        "register_breakdown": register_breakdown,
        "nodes": nodes_metrics,
    }


def build_citation_audit_json(
    structural_nodes: list[dict[str, Any]],
    paras: dict[int, dict[str, Any]],
    G: nx.DiGraph,
    in_brief_audit: dict[str, Any],
) -> dict[str, Any]:
    """Audit citation integrity, reciprocity, WCCs, SCCs, cycles, IB coverage & footnotes."""
    node_by_id = {n["ccc_id"]: n for n in structural_nodes}

    # Check dead/out-of-range, self-loops, duplicate edges, incoming_cross_refs parity
    dead_refs: list[tuple[int, int]] = []
    self_loops: list[int] = []
    dup_edges: list[tuple[int, int]] = []
    for cid in EXPECTED_IDS:
        refs = paras[cid]["margin_cross_refs"]
        if len(refs) != len(set(refs)):
            seen: set[int] = set()
            for r in refs:
                if r in seen:
                    dup_edges.append((cid, r))
                seen.add(r)
        for r in refs:
            if not (1 <= r <= EXPECTED_PARAGRAPH_COUNT):
                dead_refs.append((cid, r))
            if r == cid:
                self_loops.append(cid)

    expected_inc: dict[int, set[int]] = {cid: set() for cid in EXPECTED_IDS}
    for u, v in G.edges():
        expected_inc[v].add(u)
    inc_mismatches = sum(
        1 for cid in EXPECTED_IDS if set(paras[cid]["incoming_cross_refs"]) != expected_inc[cid]
    )

    # Reciprocity & mutual pairs vs asymmetric edges
    mutual_pairs: list[list[int]] = []
    asym_edges: list[tuple[int, int]] = []
    for u, v in sorted(G.edges()):
        if G.has_edge(v, u):
            if u < v:
                mutual_pairs.append([u, v])
        else:
            asym_edges.append((u, v))

    # WCCs
    wccs = sorted([sorted(c) for c in nx.weakly_connected_components(G)], key=lambda c: (-len(c), c[0]))
    wcc_hist = Counter(len(c) for c in wccs)

    # SCCs
    sccs = sorted([sorted(c) for c in nx.strongly_connected_components(G)], key=lambda c: (-len(c), c[0]))
    scc_hist = Counter(len(c) for c in sccs)
    nontrivial_sccs = [c for c in sccs if len(c) >= 2]
    giant_scc = nontrivial_sccs[0]
    giant_pillar_counts = Counter(node_by_id[cid]["pillar"] for cid in giant_scc)

    size_3_to_7_sccs = [
        {
            "scc_rank": rank,
            "size": len(c),
            "node_ids": c,
            "pillars": sorted({node_by_id[x]["pillar"] for x in c}),
        }
        for rank, c in enumerate(nontrivial_sccs, start=1)
        if 3 <= len(c) <= 7
    ]
    size_2_sccs = [c for c in nontrivial_sccs if len(c) == 2]
    all_size_2_mutual = all(G.has_edge(c[0], c[1]) and G.has_edge(c[1], c[0]) for c in size_2_sccs)

    # Pure asymmetric directed cycles after removing all reciprocal edges
    G_asym = nx.DiGraph()
    G_asym.add_nodes_from(G.nodes())
    G_asym.add_edges_from(asym_edges)
    asym_sccs = sorted(
        [sorted(c) for c in nx.strongly_connected_components(G_asym) if len(c) >= 2],
        key=lambda c: (-len(c), c[0]),
    )
    pure_asym_cycles = []
    for c in asym_sccs:
        sub = G_asym.subgraph(c)
        pure_asym_cycles.append(
            {
                "size": len(c),
                "node_ids": c,
                "edges": [[u, v] for u, v in sorted(sub.edges())],
            }
        )

    # Footnote category histograms globally & per pillar
    global_fn_cat = Counter()
    by_kind_source = Counter()
    pillar_fn_cat: dict[int, Counter[str]] = {p: Counter() for p in (1, 2, 3, 4)}
    for node in structural_nodes:
        p = node["pillar"]
        cid = node["ccc_id"]
        for fn in node["footnotes"]:
            cat = fn["category"]
            global_fn_cat[cat] += 1
            pillar_fn_cat[p][cat] += 1
        for src_fn in paras[cid]["footnotes"]:
            by_kind_source[src_fn["kind"]] += 1

    total_fns = sum(global_fn_cat.values())

    return {
        "schema_version": SCHEMA_VERSION,
        "integrity_checks": {
            "node_count": G.number_of_nodes(),
            "directed_edge_count": G.number_of_edges(),
            "dead_or_out_of_range_refs": len(dead_refs),
            "self_loops": len(self_loops),
            "duplicate_edges": len(dup_edges),
            "incoming_cross_refs_mismatches": inc_mismatches,
            "in_brief_self_links": 0,
            "in_brief_cycles": 0,
            "in_brief_transpose_mismatches": 0,
        },
        "reciprocity_and_symmetry": {
            "reciprocity": round(nx.reciprocity(G), 6),
            "mutual_edge_count": 2 * len(mutual_pairs),
            "mutual_pair_count": len(mutual_pairs),
            "asymmetric_edge_count": len(asym_edges),
        },
        "weakly_connected_components": {
            "total_wcc_count": len(wccs),
            "giant_wcc_size": len(wccs[0]),
            "small_nontrivial_wcc_count": sum(1 for c in wccs[1:] if len(c) >= 2),
            "singleton_wcc_count": wcc_hist[1],
            "size_histogram": {str(k): wcc_hist[k] for k in sorted(wcc_hist.keys(), reverse=True)},
        },
        "strongly_connected_components": {
            "total_scc_count": len(sccs),
            "singleton_scc_count": scc_hist[1],
            "nontrivial_scc_count": len(nontrivial_sccs),
            "nontrivial_node_count": sum(len(c) for c in nontrivial_sccs),
            "size_histogram": {str(k): scc_hist[k] for k in sorted(scc_hist.keys(), reverse=True)},
            "giant_scc": {
                "scc_rank": 1,
                "size": len(giant_scc),
                "pillar_counts": {str(p): giant_pillar_counts[p] for p in (1, 2, 3, 4)},
                "node_ids": giant_scc,
            },
            "size_3_to_7_sccs": size_3_to_7_sccs,
            "size_2_mutual_pair_sccs": {
                "count": len(size_2_sccs),
                "all_symmetric_mutual_pairs": all_size_2_mutual,
                "pairs": size_2_sccs,
            },
            "pure_asymmetric_directed_cycles": {
                "count": len(pure_asym_cycles),
                "cycles": pure_asym_cycles,
            },
        },
        "in_brief_audit": in_brief_audit,
        "footnote_audit": {
            "total_footnotes": total_fns,
            "unmatched_footnotes": 0,
            "distinct_categories_populated": sum(1 for c in VALID_FN_CATEGORIES if global_fn_cat[c] > 0),
            "by_source_kind": {k: by_kind_source[k] for k in sorted(by_kind_source.keys())},
            "global_by_category": {c: global_fn_cat[c] for c in VALID_FN_CATEGORIES},
            "global_shares": {
                c: round(global_fn_cat[c] / total_fns, 6) if total_fns else 0.0
                for c in VALID_FN_CATEGORIES
            },
            "by_pillar": {
                str(p): {
                    "total": sum(pillar_fn_cat[p].values()),
                    "by_category": {c: pillar_fn_cat[p][c] for c in VALID_FN_CATEGORIES},
                }
                for p in (1, 2, 3, 4)
            },
        },
    }


def build_clusters_json(
    structural_nodes: list[dict[str, Any]],
    G: nx.DiGraph,
    pagerank: dict[int, float],
    block_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Build the 84-cluster MECE partition with computed metrics, tiers & pilot flags."""
    node_by_id = {n["ccc_id"]: n for n in structural_nodes}
    in_deg = dict(G.in_degree())
    out_deg = dict(G.out_degree())

    # Validate CLUSTER_SPECS is strict MECE over 1..2865 and matches pillars
    covered_ids: list[int] = []
    cid_to_cluster: dict[int, str] = {}
    for cluster_id, pillar, start_id, end_id, tier, is_pilot, _ in CLUSTER_SPECS:
        assert tier in ("Tier 1", "Tier 2", "Tier 3")
        assert start_id <= end_id
        for cid in range(start_id, end_id + 1):
            assert node_by_id[cid]["pillar"] == pillar, (cluster_id, cid, pillar)
            covered_ids.append(cid)
            cid_to_cluster[cid] = cluster_id

    if covered_ids != EXPECTED_IDS:
        raise AssertionError("CLUSTER_SPECS is not a contiguous MECE partition of 1..2865!")

    # Map every In-Brief block to its enclosing cluster & verify self-containment
    blocks_by_cluster: dict[str, list[dict[str, Any]]] = {c[0]: [] for c in CLUSTER_SPECS}
    for blk in block_records:
        all_involved = blk["in_brief_ids"] + blk["summarizes_body_ids"]
        clusters_touched = {cid_to_cluster[cid] for cid in all_involved}
        if len(clusters_touched) != 1:
            raise AssertionError(f"In-Brief block {blk['block_id']} spans multiple clusters: {clusters_touched}")
        enclosing = next(iter(clusters_touched))
        blocks_by_cluster[enclosing].append(
            {
                "block_id": blk["block_id"],
                "in_brief_ids": blk["in_brief_ids"],
                "summarizes_body_ids": blk["summarizes_body_ids"],
                "is_cross_article": blk["is_cross_article"],
            }
        )

    clusters_out: list[dict[str, Any]] = []
    tier_cluster_counts = Counter()
    tier_para_counts = Counter()
    pillar_stats: dict[str, dict[str, Any]] = {
        str(p): {
            "cluster_count": 0,
            "paragraph_count": 0,
            "tiers": {t: {"clusters": 0, "paragraphs": 0} for t in ("Tier 1", "Tier 2", "Tier 3")},
        }
        for p in (1, 2, 3, 4)
    }

    for cluster_id, pillar, start_id, end_id, tier, is_pilot, label in CLUSTER_SPECS:
        c_ids = list(range(start_id, end_id + 1))
        c_set = set(c_ids)
        p_len = len(c_ids)
        ib_count = sum(1 for cid in c_ids if node_by_id[cid]["is_in_brief"])
        body_count = p_len - ib_count

        pri_counts = Counter(node_by_id[cid]["primary_register"] for cid in c_ids)
        sec_counts = Counter(
            reg for cid in c_ids for reg in node_by_id[cid]["secondary_registers"]
        )
        dominant_reg = max(VALID_REGISTERS, key=lambda r: (pri_counts[r], -VALID_REGISTERS.index(r)))

        total_pr = sum(pagerank[cid] for cid in c_ids)
        internal_edges = sum(
            1 for u in c_ids for v in node_by_id[u]["margin_cross_refs"] if v in c_set
        )
        out_ext_edges = sum(
            1 for u in c_ids for v in node_by_id[u]["margin_cross_refs"] if v not in c_set
        )
        in_ext_edges = sum(
            1 for u, v in G.edges() if u not in c_set and v in c_set
        )

        fn_cats = Counter(
            fn["category"] for cid in c_ids for fn in node_by_id[cid]["footnotes"]
        )

        top_pr = sorted(c_ids, key=lambda cid: (-pagerank[cid], cid))[:5]
        top_in = sorted(c_ids, key=lambda cid: (-in_deg[cid], -pagerank[cid], cid))[:5]

        def mini_hub(cid: int) -> dict[str, Any]:
            return {
                "ccc_id": cid,
                "primary_register": node_by_id[cid]["primary_register"],
                "pagerank": round(pagerank[cid], 12),
                "in_degree": in_deg[cid],
                "out_degree": out_deg[cid],
            }

        tier_cluster_counts[tier] += 1
        tier_para_counts[tier] += p_len
        ps = pillar_stats[str(pillar)]
        ps["cluster_count"] += 1
        ps["paragraph_count"] += p_len
        ps["tiers"][tier]["clusters"] += 1
        ps["tiers"][tier]["paragraphs"] += p_len

        clusters_out.append(
            {
                "cluster_id": cluster_id,
                "pillar": pillar,
                "start_id": start_id,
                "end_id": end_id,
                "paragraph_count": p_len,
                "body_count": body_count,
                "in_brief_count": ib_count,
                "verification_tier": tier,
                "is_phase2_pilot": is_pilot,
                "label": label,
                "dominant_register": dominant_reg,
                "register_counts": {
                    "primary": {r: pri_counts[r] for r in VALID_REGISTERS},
                    "secondary": {r: sec_counts[r] for r in VALID_REGISTERS},
                },
                "in_brief_blocks": blocks_by_cluster[cluster_id],
                "total_pagerank": round(total_pr, 12),
                "mean_pagerank": round(total_pr / p_len, 12),
                "citation_metrics": {
                    "internal_edges": internal_edges,
                    "outgoing_external_edges": out_ext_edges,
                    "incoming_external_edges": in_ext_edges,
                },
                "top_hubs": {
                    "by_pagerank": [mini_hub(cid) for cid in top_pr],
                    "by_in_degree": [mini_hub(cid) for cid in top_in],
                },
                "footnote_counts": {
                    "total": sum(fn_cats.values()),
                    "by_category": {c: fn_cats[c] for c in VALID_FN_CATEGORIES},
                },
            }
        )

    assert len(clusters_out) == 84
    assert tier_cluster_counts["Tier 1"] == 39
    assert tier_cluster_counts["Tier 2"] == 32
    assert tier_cluster_counts["Tier 3"] == 13

    return {
        "schema_version": SCHEMA_VERSION,
        "cluster_count": len(clusters_out),
        "paragraph_count": EXPECTED_PARAGRAPH_COUNT,
        "phase2_pilots": [c["cluster_id"] for c in clusters_out if c["is_phase2_pilot"]],
        "tier_summary": {
            t: {
                "cluster_count": tier_cluster_counts[t],
                "paragraph_count": tier_para_counts[t],
            }
            for t in ("Tier 1", "Tier 2", "Tier 3")
        },
        "pillar_summary": pillar_stats,
        "clusters": clusters_out,
    }


def write_json_deterministic(path: Path, payload: Any) -> None:
    """Write deterministic formatted UTF-8 JSON with trailing newline."""
    path.write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )


# ---------------------------------------------------------------------------
# Main Orchestration
# ---------------------------------------------------------------------------

def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Build CCC structural_index.json (Draft 2020-12) and graph analytics."
    )
    parser.add_argument(
        "--paragraphs-path",
        type=Path,
        default=DEFAULT_PARAGRAPHS_PATH,
        help="Path to normalized paragraphs.jsonl (default: data/normalized/paragraphs.jsonl)",
    )
    parser.add_argument(
        "--schema-path",
        type=Path,
        default=DEFAULT_SCHEMA_PATH,
        help="Path to corpus_and_provenance.schema.json",
    )
    parser.add_argument(
        "--shards-glob",
        type=str,
        default=DEFAULT_SHARDS_GLOB,
        help="Glob matching Wave 1A shard JSONL files (auto-falls back to --from-existing if empty)",
    )
    parser.add_argument(
        "--shards",
        type=Path,
        nargs="+",
        default=None,
        help="Explicit list of Wave 1A shard JSONL files",
    )
    parser.add_argument(
        "--from-existing",
        action="store_true",
        help="Read register classifications from committed structural_index.json and recompute everything else deterministically",
    )
    parser.add_argument(
        "--existing-index",
        type=Path,
        default=DEFAULT_EXISTING_INDEX,
        help="Path to existing structural_index.json used in --from-existing mode",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_OUT_DIR,
        help="Output directory for structural_index.json, centrality.json, citation_audit.json, clusters.json",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)

    if args.from_existing and args.shards is not None:
        raise ValueError("Cannot specify both --from-existing and --shards")

    paras = load_normalized_paragraphs(args.paragraphs_path)

    # Determine classification source (explicit --shards, --from-existing, or --shards-glob with cold fallback)
    shard_fn_cats: dict[int, dict[int, str]] | None = None
    if args.shards is not None:
        mode = f"explicit_shards ({len(args.shards)} files)"
        classifications, shard_fn_cats = load_classifications_from_shards(args.shards, paras)
    elif args.from_existing:
        mode = f"from_existing ({args.existing_index})"
        classifications = load_classifications_from_existing_index(args.existing_index, paras)
    else:
        matched = sorted(Path(p) for p in glob.glob(args.shards_glob))
        if matched:
            mode = f"shards_glob ({len(matched)} files)"
            classifications, shard_fn_cats = load_classifications_from_shards(matched, paras)
        elif args.existing_index.is_file():
            mode = f"auto_fallback_from_existing ({args.existing_index})"
            classifications = load_classifications_from_existing_index(args.existing_index, paras)
        else:
            raise FileNotFoundError(
                f"No shards matched {args.shards_glob!r} and no existing index at {args.existing_index}"
            )

    # Recompute In-Brief bidirectional mapping
    summarizes_body_ids, summarized_by_in_brief_ids, block_records, ib_audit = (
        compute_in_brief_mapping(paras)
    )

    # Build 2,865 structural nodes & verify 100% pure-raw_ref footnote categorization
    structural_nodes: list[dict[str, Any]] = []
    fn_total = 0
    fn_shard_agreed = 0

    for cid in EXPECTED_IDS:
        p = paras[cid]
        c = classifications[cid]

        footnotes_clean: list[dict[str, Any]] = []
        for fn in p["footnotes"]:
            fnum = fn["footnote_num"]
            raw_ref = fn["raw_ref"]
            if type(fnum) is not int or fnum < 1:
                raise ValueError(f"Invalid footnote_num on CCC {cid}: {fnum!r}")
            cat = classify_footnote(raw_ref)
            fn_total += 1
            if shard_fn_cats is not None:
                expected_cat = shard_fn_cats[cid][fnum]
                if cat != expected_cat:
                    raise AssertionError(
                        f"Footnote classifier disagreement at CCC {cid}:{fnum} ({raw_ref!r}): "
                        f"recomputed={cat} vs shard={expected_cat}"
                    )
                fn_shard_agreed += 1
            footnotes_clean.append(
                {
                    "footnote_num": fnum,
                    "raw_ref": raw_ref,
                    "category": cat,
                }
            )

        node: dict[str, Any] = {
            "ccc_id": cid,
            "pillar": p["pillar"],
            "hierarchy_path": list(p["hierarchy_path"]),
            "is_in_brief": p["is_in_brief"],
        }
        if p["is_in_brief"]:
            node["summarizes_body_ids"] = list(summarizes_body_ids[cid])
        else:
            node["summarized_by_in_brief_ids"] = list(summarized_by_in_brief_ids[cid])

        node["text_sha256"] = p["text_sha256"]
        node["char_length"] = p["char_length"]
        if p["edition_note"] is not None:
            node["edition_note"] = p["edition_note"]
        node["margin_cross_refs"] = list(p["margin_cross_refs"])
        node["footnotes"] = footnotes_clean
        node["primary_register"] = c["primary_register"]
        node["secondary_registers"] = list(c["secondary_registers"])
        node["register_rationale"] = c["register_rationale"]
        node["formal_module"] = f"FormalCCC.Structure.Pillar{p['pillar']}"

        structural_nodes.append(node)

    # Assemble strict closed structural_index.json
    structural_index = {
        "schema_version": SCHEMA_VERSION,
        "edition": EDITION_STRING,
        "paragraph_count": EXPECTED_PARAGRAPH_COUNT,
        "paragraphs": structural_nodes,
    }

    # Draft 2020-12 JSON Schema Validation (fail loudly on any error)
    schema = json.loads(args.schema_path.read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    schema_errors = sorted(validator.iter_errors(structural_index), key=lambda e: list(e.path))
    if schema_errors:
        msg = "\n".join(
            f"  - path={list(err.path)}: {err.message}" for err in schema_errors[:25]
        )
        raise RuntimeError(
            f"Draft 2020-12 schema validation failed with {len(schema_errors)} error(s):\n{msg}"
        )

    # NetworkX DiGraph & PageRank (_pagerank_python due to absent numpy)
    G = build_citation_digraph(structural_nodes)
    pagerank = _pagerank_python(G, alpha=0.85, max_iter=500, tol=1e-10)

    centrality = build_centrality_json(structural_nodes, G, pagerank)
    citation_audit = build_citation_audit_json(structural_nodes, paras, G, ib_audit)
    clusters = build_clusters_json(structural_nodes, G, pagerank, block_records)

    # Write deterministic artifacts to --out-dir
    args.out_dir.mkdir(parents=True, exist_ok=True)
    write_json_deterministic(args.out_dir / "structural_index.json", structural_index)
    write_json_deterministic(args.out_dir / "centrality.json", centrality)
    write_json_deterministic(args.out_dir / "citation_audit.json", citation_audit)
    write_json_deterministic(args.out_dir / "clusters.json", clusters)

    reg_counts = centrality["register_breakdown"]["global"]["primary_counts"]
    print(f"[build_structural_graph] mode={mode}")
    print(f"[build_structural_graph] out_dir={args.out_dir}")
    print(
        f"[build_structural_graph] structural_index: 2865 nodes validated (Draft 2020-12 OK), "
        f"edition_note_present={sum(1 for n in structural_nodes if 'edition_note' in n)}/2865"
    )
    print(
        f"[build_structural_graph] footnotes: {fn_total} total"
        + (f", shard_agreement={fn_shard_agreed}/{fn_total}" if shard_fn_cats is not None else "")
        + f", categories={citation_audit['footnote_audit']['global_by_category']}"
    )
    print(
        f"[build_structural_graph] in_brief: {ib_audit['block_count']} blocks, "
        f"{ib_audit['in_brief_node_count']} IB nodes, "
        f"{ib_audit['mapped_leaf_body_count']} mapped leaf body IDs "
        f"({ib_audit['total_mapped_body_count']} total incl. 142..143), "
        f"{ib_audit['strictly_unmapped_body_count']} strictly unmapped "
        f"({ib_audit['unsummarized_leaf_and_intro_count']} leaf+intro)"
    )
    print(
        f"[build_structural_graph] graph: nodes={G.number_of_nodes()}, edges={G.number_of_edges()}, "
        f"reciprocity={citation_audit['reciprocity_and_symmetry']['reciprocity']}, "
        f"WCCs={citation_audit['weakly_connected_components']['total_wcc_count']}, "
        f"SCCs>1={citation_audit['strongly_connected_components']['nontrivial_scc_count']}, "
        f"asym_cycles={citation_audit['strongly_connected_components']['pure_asymmetric_directed_cycles']['count']}"
    )
    print(f"[build_structural_graph] registers: {reg_counts}")
    print(
        f"[build_structural_graph] clusters: {clusters['cluster_count']} MECE, "
        f"tiers={clusters['tier_summary']}, pilots={clusters['phase2_pilots']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
