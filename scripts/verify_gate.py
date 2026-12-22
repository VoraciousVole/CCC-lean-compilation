#!/usr/bin/env python3
"""
Objective Phase Gatekeeper & Hygiene Verifier for CCC-lean-compilation.

Enforces:
1. Open-source copyright & Git hygiene (no raw full-text dumps or PDFs tracked in Git).
2. Epistemic isolation (BlindA never imports BlindB/Adjudicated; BlindB never imports BlindA/Adjudicated).
3. Zero 'Verification Theater' (comment-stripped Lean 4 AST/token scan blocking `sorry`, `admit`, and custom `axiom`).
4. Phase 0..4 structural coverage (all 2,865 paragraphs 1..2865), provenance tags, non-triviality witnesses,
   implicit premise tags, mutant refutation theorems, and clean `lake build`.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_PARAGRAPHS = set(range(1, 2866))
VALID_REGISTERS = {"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC", "R4_PASTORAL"}

FORBIDDEN_GIT_PREFIXES = ("data/raw/", "data/normalized/", "data/cache/", ".lake/")
FORBIDDEN_GIT_SUFFIXES = (".pdf", ".olean", ".ilean")

FROZEN_PRE_SPINE_MODELS = frozenset({
    "FormalCCC/Models/Pillar1/AscensionAndJudgment.lean",
    "FormalCCC/Models/Pillar1/BelieveInOneGod.lean",
    "FormalCCC/Models/Pillar1/CapacityForGod.lean",
    "FormalCCC/Models/Pillar1/ChurchBodyAndTemple.lean",
    "FormalCCC/Models/Pillar1/ChurchInGodsPlan.lean",
    "FormalCCC/Models/Pillar1/CommunionOfSaints.lean",
    "FormalCCC/Models/Pillar1/CreationOfMan.lean",
    "FormalCCC/Models/Pillar1/CreatorAndProvidence.lean",
    "FormalCCC/Models/Pillar1/CreedsIntro.lean",
    "FormalCCC/Models/Pillar1/CrucifixionAndBurial.lean",
    "FormalCCC/Models/Pillar1/DescentAndResurrection.lean",
    "FormalCCC/Models/Pillar1/ForgivenessOfSins.lean",
    "FormalCCC/Models/Pillar1/FourMarksOfChurch.lean",
    "FormalCCC/Models/Pillar1/GodTheAlmighty.lean",
    "FormalCCC/Models/Pillar1/HeavenAndEarth.lean",
    "FormalCCC/Models/Pillar1/HierarchyLaityConsecrated.lean",
    "FormalCCC/Models/Pillar1/HolySpirit.lean",
    "FormalCCC/Models/Pillar1/Incarnation_SonOfGod.lean",
    "FormalCCC/Models/Pillar1/JesusAndIsrael.lean",
    "FormalCCC/Models/Pillar1/JesusChristTitles.lean",
    "FormalCCC/Models/Pillar1/LifeEverlastingAndAmen.lean",
    "FormalCCC/Models/Pillar1/MaryMotherOfChurch.lean",
    "FormalCCC/Models/Pillar1/MysteriesOfChristsLife.lean",
    "FormalCCC/Models/Pillar1/Prologue.lean",
    "FormalCCC/Models/Pillar1/ResponseOfFaith.lean",
    "FormalCCC/Models/Pillar1/ResurrectionOfTheDead.lean",
    "FormalCCC/Models/Pillar1/RevelationOfGod.lean",
    "FormalCCC/Models/Pillar1/SacredScripture.lean",
    "FormalCCC/Models/Pillar1/TheFall_OriginalSin.lean",
    "FormalCCC/Models/Pillar1/TransmissionOfRevelation.lean",
    "FormalCCC/Models/Pillar1/Trinity.lean",
    "FormalCCC/Models/Pillar1/VirginBirth.lean",
    "FormalCCC/Models/Pillar2/Baptism.lean",
    "FormalCCC/Models/Pillar3/MoralityOfHumanActs.lean",
})
REQUIRED_CANONICAL_UNIVERSE_TOKENS = (
    "CanonicalCatholicUniverse",
    "Ω₀",
    "CanonicalPersonId",
    "CanonicalSoulStage",
    "personLedger",
    "stepSacrament",
    "stepAct",
    "toKernelAct",
    "toSacramentalConfig",
)

_TOP_LEVEL_DECL_RE = re.compile(
    r"^(?:(?:theorem|def|abbrev|structure|inductive|class|instance|namespace|end|section|private|protected|"
    r"example|lemma|axiom|noncomputable|opaque|mutual|variable|open|export|universe|attribute|set_option)\b|"
    r"#[a-z_]+\b|@\[)",
    re.MULTILINE,
)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _try_skip_char_literal(src: str, i: int) -> int | None:
    """If src[i:] begins a Lean 4 character literal (not an identifier prime), return end index."""
    n = len(src)
    if src[i] != "'" or (i > 0 and _is_ident_char(src[i - 1])):
        return None
    if i + 2 < n and src[i + 1] == "\\":
        esc = src[i + 2]
        if esc == "x" and i + 5 < n and src[i + 5] == "'":
            return i + 6
        if esc == "u" and i + 7 < n and src[i + 7] == "'":
            return i + 8
        if i + 3 < n and src[i + 3] == "'":
            return i + 4
        return None
    if i + 2 < n and src[i + 1] not in ("'", "\n", "\\") and src[i + 2] == "'":
        return i + 3
    return None


def _try_skip_raw_string(src: str, i: int) -> int | None:
    """If src[i:] begins a Lean 4 raw string literal (r"...", r#"..."#, ...), return end index."""
    n = len(src)
    if src[i] != "r" or (i > 0 and _is_ident_char(src[i - 1])):
        return None
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j >= n or src[j] != '"':
        return None
    hashes = j - (i + 1)
    closing = '"' + ("#" * hashes)
    end_idx = src.find(closing, j + 1)
    if end_idx == -1:
        return n
    return end_idx + len(closing)


def _try_skip_french_ident(src: str, i: int) -> int | None:
    """If src[i:] begins a Lean 4 French-quoted identifier («...»), return end index."""
    if src[i] != "«":
        return None
    end_idx = src.find("»", i + 1)
    if end_idx == -1:
        return len(src)
    return end_idx + 1


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 line comments (-- ...), nested block comments (/- ... -/), strings, raw strings, char literals, and French-quoted identifiers."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif src[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif (char_end := _try_skip_char_literal(src, i)) is not None:
                out.append(" ")
                i = char_end
            elif (fr_end := _try_skip_french_ident(src, i)) is not None:
                out.append(" " + ("\n" * src[i:fr_end].count("\n")))
                i = fr_end
            elif (raw_end := _try_skip_raw_string(src, i)) is not None:
                out.append(" " + ("\n" * src[i:raw_end].count("\n")))
                i = raw_end
            elif src[i] == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def has_doc_comment_tag(src: str, tag: str) -> bool:
    """Return True iff `tag` (regex or literal word) appears inside a Lean `/-- ... -/` doc-comment."""
    pat = re.compile(tag)
    i = 0
    n = len(src)
    in_string = False
    block_depth = 0
    in_doc = False
    doc_start = 0

    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                if block_depth == 0 and in_doc:
                    if pat.search(src[doc_start:i]):
                        return True
                    in_doc = False
                i += 2
            else:
                i += 1
        elif in_string:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 3] == "/--":
                block_depth = 1
                in_doc = True
                doc_start = i + 3
                i += 3
            elif src[i : i + 2] == "/-":
                block_depth = 1
                in_doc = False
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif (char_end := _try_skip_char_literal(src, i)) is not None:
                i = char_end
            elif (fr_end := _try_skip_french_ident(src, i)) is not None:
                i = fr_end
            elif (raw_end := _try_skip_raw_string(src, i)) is not None:
                i = raw_end
            elif src[i] == '"':
                in_string = True
                i += 1
            else:
                i += 1
    return False


def extract_theorem_blocks(stripped: str) -> list[str]:
    """Extract top-level `theorem` declaration blocks up to the next column-0 declaration keyword."""
    blocks: list[str] = []
    starts = list(re.finditer(r"^(?:(?:private|protected)\s+)*theorem\b", stripped, re.MULTILINE))
    for sm in starts:
        s_idx = sm.start()
        body_start = sm.end()
        em = _TOP_LEVEL_DECL_RE.search(stripped, pos=body_start)
        e_idx = em.start() if em else len(stripped)
        blocks.append(stripped[s_idx:e_idx])
    return blocks


def check_git_hygiene(errors: list[str]) -> None:
    res = subprocess.run(
        ["git", "ls-files"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        errors.append(f"Git check failed: {res.stderr.strip()}")
        return

    for rel in res.stdout.splitlines():
        rel_clean = rel.strip()
        if not rel_clean:
            continue
        if rel_clean.startswith(FORBIDDEN_GIT_PREFIXES):
            errors.append(
                f"COPYRIGHT/BUILD HYGIENE VIOLATION: Forbidden path tracked in Git: {rel_clean}"
            )
        if rel_clean.lower().endswith(FORBIDDEN_GIT_SUFFIXES):
            errors.append(
                f"COPYRIGHT/BUILD HYGIENE VIOLATION: Forbidden file type tracked in Git: {rel_clean}"
            )


def scan_lean_files(require_substantive: bool, errors: list[str]) -> dict[str, int]:
    formal_dir = REPO_ROOT / "FormalCCC"
    lean_files = sorted(formal_dir.rglob("*.lean")) if formal_dir.exists() else []

    stats = {
        "lean_files": len(lean_files),
        "provenance_tags": 0,
        "non_trivial_witnesses": 0,
        "mutant_refutations": 0,
        "implicit_premises": 0,
    }

    forbidden_token_re = re.compile(r"\b(sorry|admit|axiom)\b")

    for lf in lean_files:
        rel = lf.relative_to(REPO_ROOT).as_posix()
        raw = lf.read_text(encoding="utf-8")

        stats["provenance_tags"] += len(re.findall(r"@provenance\b", raw))
        stats["non_trivial_witnesses"] += len(re.findall(r"@non_trivial_witness\b", raw))
        stats["mutant_refutations"] += len(re.findall(r"@mutant\b", raw))
        stats["implicit_premises"] += len(re.findall(r"@implicit_premise\b", raw))

        stripped = strip_lean_comments_and_strings(raw)

        for line_no, line in enumerate(stripped.splitlines(), start=1):
            for match in forbidden_token_re.finditer(line):
                tok = match.group(1)
                errors.append(
                    f"VERIFICATION THEATER VIOLATION: Forbidden `{tok}` in {rel}:{line_no}"
                )

            if rel.startswith("FormalCCC/BlindA/"):
                if re.search(r"\bFormalCCC\.(BlindB|Adjudicated)\b", line):
                    errors.append(
                        f"EPISTEMIC ISOLATION VIOLATION: BlindA references BlindB/Adjudicated in {rel}:{line_no}"
                    )
            elif rel.startswith("FormalCCC/BlindB/"):
                if re.search(r"\bFormalCCC\.(BlindA|Adjudicated)\b", line):
                    errors.append(
                        f"EPISTEMIC ISOLATION VIOLATION: BlindB references BlindA/Adjudicated in {rel}:{line_no}"
                    )

    if require_substantive and stats["lean_files"] == 0:
        errors.append("No .lean files found under FormalCCC/.")

    return stats


def check_phase_0(errors: list[str]) -> None:
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        if not (REPO_ROOT / doc).is_file():
            errors.append(f"Phase 0 missing required document: {doc}")

    lock_path = REPO_ROOT / "data" / "provenance.lock.json"
    if not lock_path.is_file():
        errors.append("Phase 0 missing data/provenance.lock.json")
    else:
        try:
            lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
            if not lock_data:
                errors.append("data/provenance.lock.json is empty")
        except Exception as exc:
            errors.append(f"Invalid JSON in data/provenance.lock.json: {exc}")

    norm_dir = REPO_ROOT / "data" / "normalized"
    if not norm_dir.exists() or not any(norm_dir.iterdir()):
        errors.append("Phase 0 missing normalized corpus under gitignored data/normalized/")


def check_phase_1(errors: list[str]) -> None:
    idx_path = REPO_ROOT / "data" / "graph" / "structural_index.json"
    if not idx_path.is_file():
        errors.append("Phase 1 missing data/graph/structural_index.json")
        return

    try:
        data = json.loads(idx_path.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Invalid JSON in structural_index.json: {exc}")
        return

    paragraphs = data.get("paragraphs", [])
    seen_ids: set[int] = set()
    for p in paragraphs:
        cid = p.get("ccc_id")
        if not isinstance(cid, int) or cid not in EXPECTED_PARAGRAPHS:
            errors.append(f"Invalid ccc_id in structural_index.json: {cid}")
            continue
        if cid in seen_ids:
            errors.append(f"Duplicate ccc_id in structural_index.json: {cid}")
        seen_ids.add(cid)

        reg = p.get("primary_register")
        if reg not in VALID_REGISTERS:
            errors.append(f"Paragraph {cid} has invalid primary_register: {reg}")

        for ref in p.get("margin_cross_refs", []):
            if ref not in EXPECTED_PARAGRAPHS:
                errors.append(f"Paragraph {cid} has out-of-range margin_cross_ref: {ref}")

    missing = EXPECTED_PARAGRAPHS - seen_ids
    if missing:
        sample = sorted(missing)[:15]
        errors.append(
            f"Incomplete paragraph coverage: missing {len(missing)} paragraphs (e.g., {sample})"
        )


def run_lake_build(errors: list[str]) -> None:
    if not ((REPO_ROOT / "lakefile.lean").is_file() or (REPO_ROOT / "lakefile.toml").is_file()):
        errors.append("Missing lakefile.lean or lakefile.toml at repository root.")
        return

    res = subprocess.run(
        ["lake", "build"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        tail = "\n".join((res.stdout + "\n" + res.stderr).splitlines()[-40:])
        errors.append(f"`lake build` failed (exit {res.returncode}):\n{tail}")


def check_phase_2(stats: dict[str, int], errors: list[str]) -> None:
    if stats["provenance_tags"] < 10:
        errors.append(
            f"Phase 2 expects substantive @provenance tags across pilot clusters (found {stats['provenance_tags']})."
        )
    if stats["non_trivial_witnesses"] < 3:
        errors.append(
            f"Phase 2 requires >= 3 @non_trivial_witness models across the 3 cross-register pilots (found {stats['non_trivial_witnesses']})."
        )
    if stats["mutant_refutations"] < 3:
        errors.append(
            f"Phase 2 requires >= 3 @mutant refutation theorems across the 3 pilots (found {stats['mutant_refutations']})."
        )


_IMPORT_PREFIX = r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?"


def _direct_import_modules(stripped: str) -> set[str]:
    return set(re.findall(_IMPORT_PREFIX + r"(FormalCCC(?:\.[A-Za-z0-9_]+)*)\b", stripped, re.MULTILINE))


def check_spine_phase_3(errors: list[str]) -> None:
    """Enforce Tightened Option B shared-universe spine artifacts and = rfl Ω₀ rules."""
    models_dir = REPO_ROOT / "FormalCCC" / "Models"
    canon_path = models_dir / "CanonicalUniverse.lean"
    if not canon_path.is_file():
        errors.append("Phase 3 spine missing FormalCCC/Models/CanonicalUniverse.lean")
    else:
        raw = canon_path.read_text(encoding="utf-8")
        if not has_doc_comment_tag(raw, r"@non_trivial_witness\b"):
            errors.append("CanonicalUniverse.lean missing required @non_trivial_witness tag in doc-comment")
        stripped = strip_lean_comments_and_strings(raw)
        for tok in REQUIRED_CANONICAL_UNIVERSE_TOKENS:
            if tok not in stripped:
                errors.append(
                    f"CanonicalUniverse.lean missing required shared-universe token `{tok}`"
                )

    spine_dir = models_dir / "Spine"
    spine_files = sorted(spine_dir.rglob("*.lean")) if spine_dir.is_dir() else []
    if not spine_files:
        errors.append("Phase 3 spine requires >= 1 shard under FormalCCC/Models/Spine/")
    else:
        for sf in spine_files:
            rel = sf.relative_to(REPO_ROOT).as_posix()
            stripped = strip_lean_comments_and_strings(sf.read_text(encoding="utf-8"))
            imports = _direct_import_modules(stripped)
            if "FormalCCC.Models.CanonicalUniverse" not in imports:
                errors.append(
                    f"Spine shard {rel} must import FormalCCC.Models.CanonicalUniverse"
                )
            if "Ω₀" not in stripped:
                errors.append(f"Spine shard {rel} must reference shared universe `Ω₀`")
            if not re.search(r"\brfl\b", stripped):
                errors.append(f"Spine shard {rel} must prove projections using `rfl`")
            clusters = {
                m
                for m in re.findall(
                    _IMPORT_PREFIX + r"FormalCCC\.(?:Adjudicated|Models)\.(Pillar[1-4]\.[A-Za-z0-9_.]+)\b",
                    stripped,
                    re.MULTILINE,
                )
                if not re.fullmatch(r"Pillar[1-4]\.Pillar[1-4]Coherence", m)
            }
            if len(clusters) == 0:
                errors.append(
                    f"Spine shard {rel} must import >= 1 distinct cluster module"
                )
            elif len(clusters) > 10:
                errors.append(
                    f"Spine shard {rel} exceeds 10-cluster limit (imports {len(clusters)} distinct clusters)"
                )

    for pillar in (1, 2, 3, 4):
        coh_path = models_dir / f"Pillar{pillar}" / f"Pillar{pillar}Coherence.lean"
        rel = coh_path.relative_to(REPO_ROOT).as_posix()
        if not coh_path.is_file():
            errors.append(f"Phase 3 spine missing {rel}")
            continue
        raw = coh_path.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(raw)
        imports = _direct_import_modules(stripped)
        if not (
            "FormalCCC.Models.CanonicalUniverse" in imports
            or any(m.startswith("FormalCCC.Models.Spine.") for m in imports)
        ):
            errors.append(
                f"{rel} must import FormalCCC.Models.CanonicalUniverse or a FormalCCC.Models.Spine.* shard"
            )
        same_pillar_cluster_re = re.compile(
            rf"FormalCCC\.(?:Adjudicated|Models)\.Pillar{pillar}\.[A-Za-z0-9_.]+"
        )
        self_coherence_re = re.compile(
            rf"FormalCCC\.(?:Adjudicated|Models)\.Pillar{pillar}\.Pillar{pillar}Coherence"
        )
        has_cluster_or_shard = any(
            m.startswith("FormalCCC.Models.Spine.")
            or (
                same_pillar_cluster_re.fullmatch(m)
                and not self_coherence_re.fullmatch(m)
            )
            for m in imports
        )
        if not has_cluster_or_shard:
            errors.append(
                f"{rel} must import >= 1 FormalCCC.Models.Spine.* shard or FormalCCC.{{Adjudicated,Models}}.Pillar{pillar}.* cluster module"
            )
        if not has_doc_comment_tag(raw, r"@non_trivial_witness\b"):
            errors.append(f"{rel} missing required @non_trivial_witness tag in doc-comment")
        if "Ω₀" not in stripped:
            errors.append(f"{rel} must reference shared universe `Ω₀`")
        if not re.search(r"\brfl\b", stripped):
            errors.append(f"{rel} must prove coherence projections using `rfl`")

    for pillar in (1, 2, 3, 4):
        pillar_dir = models_dir / f"Pillar{pillar}"
        if not pillar_dir.is_dir():
            continue
        coh_name = f"Pillar{pillar}Coherence.lean"
        for mf in sorted(pillar_dir.rglob("*.lean")):
            rel = mf.relative_to(REPO_ROOT).as_posix()
            if mf.name == coh_name or rel in FROZEN_PRE_SPINE_MODELS:
                continue
            raw = mf.read_text(encoding="utf-8")
            stripped = strip_lean_comments_and_strings(raw)
            imports = _direct_import_modules(stripped)
            if "FormalCCC.Models.CanonicalUniverse" not in imports:
                errors.append(
                    f"New cluster model {rel} must import FormalCCC.Models.CanonicalUniverse"
                )
            if not has_doc_comment_tag(raw, r"@non_trivial_witness\b"):
                errors.append(
                    f"New cluster model {rel} missing required @non_trivial_witness tag in doc-comment"
                )
            if "Ω₀" not in stripped:
                errors.append(f"New cluster model {rel} must reference shared universe `Ω₀`")
            if not re.search(r"\brfl\b", stripped):
                errors.append(f"New cluster model {rel} must prove projections using `rfl`")
            thm_blocks = extract_theorem_blocks(stripped)
            if not any(
                re.search(r"(?:Ω₀|\bcanonicalCatholicUniverse\b)", blk) and re.search(r"\brfl\b", blk)
                for blk in thm_blocks
            ):
                errors.append(
                    f"New cluster model {rel} must contain a theorem proving an `Ω₀` projection using `rfl`"
                )


def _has_lakefile() -> bool:
    return (REPO_ROOT / "lakefile.lean").is_file() or (REPO_ROOT / "lakefile.toml").is_file()


_PILLAR_COHERENCE_IDENT_MAP: tuple[tuple[str, int], ...] = (
    ("Pillar1", 1),
    ("mFall", 1),
    ("mForgive", 1),
    ("mTrinity", 1),
    ("Pillar2", 2),
    ("mBaptism", 2),
    ("Pillar3", 3),
    ("mMoral", 3),
    ("Pillar4", 4),
    ("mPrayer", 4),
)
_PILLAR_COHERENCE_IDENT_RE = re.compile(
    r"\b(?:Pillar[1-4](?:Coherence)?|mBaptism|mMoral|mFall|mForgive|mTrinity|mPrayer)\b"
)


def _referenced_pillars(text: str) -> set[int]:
    """Return distinct pillar numbers (1..4) referenced by coherence identifiers in `text`."""
    pillars: set[int] = set()
    for ident in _PILLAR_COHERENCE_IDENT_RE.findall(text):
        for prefix, pillar_num in _PILLAR_COHERENCE_IDENT_MAP:
            if ident.startswith(prefix):
                pillars.add(pillar_num)
                break
    return pillars


def check_spine_phase_4(global_mod: Path, errors: list[str]) -> None:
    """Enforce deep Tightened Option B checks on FormalCCC/GlobalCoherence.lean."""
    stripped = strip_lean_comments_and_strings(global_mod.read_text(encoding="utf-8"))
    imports = _direct_import_modules(stripped)
    required_imports = (
        "FormalCCC.Models.CanonicalUniverse",
        "FormalCCC.Models.Pillar1.Pillar1Coherence",
        "FormalCCC.Models.Pillar2.Pillar2Coherence",
        "FormalCCC.Models.Pillar3.Pillar3Coherence",
        "FormalCCC.Models.Pillar4.Pillar4Coherence",
    )
    for mod in required_imports:
        if mod not in imports:
            errors.append(
                f"Phase 4 GlobalCoherence.lean must import `{mod}`"
            )

    thm_blocks = extract_theorem_blocks(stripped)
    if not thm_blocks:
        errors.append(
            "Phase 4 GlobalCoherence.lean must declare >= 1 pointwise cross-pillar `theorem` (shallow tuple bundle rejected)"
        )

    trace_reqs: tuple[tuple[str, str | None, str], ...] = (
        (
            "Ω₀",
            r"(?:Ω₀|\bcanonicalCatholicUniverse\b)",
            "Phase 4 GlobalCoherence.lean must reference `Ω₀` or `canonicalCatholicUniverse`",
        ),
        (
            "stepSacrament/stepAct",
            r"\b(?:stepSacrament|stepAct)\b",
            "Phase 4 GlobalCoherence.lean must trace `stepSacrament` or `stepAct` transitions",
        ),
        (
            "personLedger/toKernelAct",
            r"\b(?:personLedger|toKernelAct)\b",
            "Phase 4 GlobalCoherence.lean must reference `personLedger` or `toKernelAct`",
        ),
        (
            "rfl",
            r"\brfl\b",
            "Phase 4 GlobalCoherence.lean must prove identity/projection equalities using `rfl`",
        ),
        (
            "CanonicalPerson/Act",
            r"\b(?:CanonicalPerson|CanonicalAct)\b|Ω₀\.(?:Person|Act)\b",
            "Phase 4 GlobalCoherence.lean must quantify/trace over `CanonicalPerson`/`Ω₀.Person` or `CanonicalAct`/`Ω₀.Act`",
        ),
        (
            ">= 2 distinct pillars",
            None,
            "Phase 4 GlobalCoherence.lean must reference >= 2 distinct pillars via coherence identifiers (`Pillar[1-4](Coherence)?`, `mBaptism`, `mMoral`, `mFall`, `mForgive`, `mTrinity`, or `mPrayer`)",
        ),
    )

    def _matches_req(pat: str | None, text: str) -> bool:
        if pat is None:
            return len(_referenced_pillars(text)) >= 2
        return re.search(pat, text) is not None

    if not thm_blocks:
        for _, pat, msg in trace_reqs:
            if not _matches_req(pat, stripped):
                errors.append(msg)
    elif not any(all(_matches_req(pat, blk) for _, pat, _ in trace_reqs) for blk in thm_blocks):
        missing_globally = [msg for _, pat, msg in trace_reqs if not _matches_req(pat, stripped)]
        errors.extend(missing_globally)
        errors.append(
            "Phase 4 GlobalCoherence.lean must contain at least one single `theorem` block combining "
            "`Ω₀`/`canonicalCatholicUniverse`, `stepSacrament`/`stepAct`, `personLedger`/`toKernelAct`, "
            "`rfl`, `CanonicalPerson`/`Ω₀.Person`/`CanonicalAct`/`Ω₀.Act`, and >= 2 distinct pillar "
            "coherence identifiers (shallow tuple bundle rejected)"
        )


def check_phase_3(stats: dict[str, int], errors: list[str]) -> None:
    for subdir in ("Adjudicated", "Models", "Mutants", "Structure"):
        p = REPO_ROOT / "FormalCCC" / subdir
        if not p.exists() or not list(p.rglob("*.lean")):
            errors.append(f"Phase 3 requires Lean modules in FormalCCC/{subdir}/")
    if _has_lakefile():
        check_spine_phase_3(errors)


def check_phase_4(stats: dict[str, int], errors: list[str]) -> None:
    global_mod = REPO_ROOT / "FormalCCC" / "GlobalCoherence.lean"
    if not global_mod.is_file():
        errors.append("Phase 4 missing top-level FormalCCC/GlobalCoherence.lean")
    elif _has_lakefile():
        check_spine_phase_4(global_mod, errors)

    report = REPO_ROOT / "AUDIT_REPORT.md"
    if not report.is_file():
        errors.append("Phase 4 missing final AUDIT_REPORT.md")
    elif report.stat().st_size < 4000:
        errors.append("AUDIT_REPORT.md appears incomplete (< 4 KB).")


def main() -> int:
    parser = argparse.ArgumentParser(description="CCC Formal Audit Phase Gatekeeper")
    parser.add_argument("--phase", type=int, choices=[0, 1, 2, 3, 4], help="Phase gate to verify (0..4)")
    parser.add_argument(
        "--hygiene-only",
        action="store_true",
        help="Run only Git copyright hygiene, epistemic isolation, and zero-sorry/axiom scans",
    )
    args = parser.parse_args()

    if not args.hygiene_only and args.phase is None:
        parser.error("Specify either --phase <0..4> or --hygiene-only")

    errors: list[str] = []
    check_git_hygiene(errors)
    stats = scan_lean_files(
        require_substantive=(not args.hygiene_only and (args.phase or 0) >= 2),
        errors=errors,
    )

    if not args.hygiene_only and args.phase is not None:
        if args.phase >= 0:
            check_phase_0(errors)
        if args.phase >= 1:
            check_phase_1(errors)
        if args.phase >= 2:
            run_lake_build(errors)
            check_phase_2(stats, errors)
        if args.phase >= 3:
            check_phase_3(stats, errors)
        if args.phase >= 4:
            check_phase_4(stats, errors)

    label = "HYGIENE-ONLY" if args.hygiene_only else f"PHASE {args.phase}"
    if errors:
        print(f"[GATE FAILED — {label}] ({len(errors)} issue(s)):")
        for err in errors:
            print(f"  - {err}")
        return 1

    print(
        f"[GATE PASSED — {label}] "
        f"lean_files={stats['lean_files']} "
        f"provenance_tags={stats['provenance_tags']} "
        f"non_trivial_witnesses={stats['non_trivial_witnesses']} "
        f"mutant_refutations={stats['mutant_refutations']} "
        f"implicit_premises={stats['implicit_premises']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
