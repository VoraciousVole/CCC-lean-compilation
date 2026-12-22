import FormalCCC.Models.Pillar1.Trinity
import FormalCCC.Models.Pillar2.Baptism
import FormalCCC.Models.Pillar3.MoralityOfHumanActs
import FormalCCC.Models.Pillar1.Prologue
import FormalCCC.Models.Pillar1.CapacityForGod
import FormalCCC.Models.Pillar1.RevelationOfGod
import FormalCCC.Models.Pillar1.TransmissionOfRevelation
import FormalCCC.Models.Pillar1.SacredScripture
import FormalCCC.Models.Pillar1.ResponseOfFaith
import FormalCCC.Models.Pillar1.CreedsIntro
import FormalCCC.Models.Pillar1.BelieveInOneGod
import FormalCCC.Models.Pillar1.GodTheAlmighty
import FormalCCC.Models.Pillar1.CreatorAndProvidence
import FormalCCC.Models.Pillar1.HeavenAndEarth
import FormalCCC.Models.Pillar1.CreationOfMan
import FormalCCC.Models.Pillar1.TheFall_OriginalSin
import FormalCCC.Models.Pillar1.JesusChristTitles
import FormalCCC.Models.Pillar1.Incarnation_SonOfGod
import FormalCCC.Models.Pillar1.VirginBirth
import FormalCCC.Models.Pillar1.MysteriesOfChristsLife
import FormalCCC.Models.Pillar1.JesusAndIsrael
import FormalCCC.Models.Pillar1.CrucifixionAndBurial
import FormalCCC.Models.Pillar1.DescentAndResurrection
import FormalCCC.Models.Pillar1.AscensionAndJudgment
import FormalCCC.Models.Pillar1.HolySpirit
import FormalCCC.Models.Pillar1.ChurchInGodsPlan
import FormalCCC.Models.Pillar1.ChurchBodyAndTemple
import FormalCCC.Models.Pillar1.FourMarksOfChurch
import FormalCCC.Models.Pillar1.HierarchyLaityConsecrated
import FormalCCC.Models.Pillar1.CommunionOfSaints
import FormalCCC.Models.Pillar1.MaryMotherOfChurch
import FormalCCC.Models.Pillar1.ForgivenessOfSins
import FormalCCC.Models.Pillar1.ResurrectionOfTheDead
import FormalCCC.Models.Pillar1.LifeEverlastingAndAmen
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Models.Spine.PilotsSpine
import FormalCCC.Models.Spine.Pillar1W1A
import FormalCCC.Models.Spine.Pillar1W1B
import FormalCCC.Models.Spine.Pillar1W1C
import FormalCCC.Models.Spine.Pillar1W1D
import FormalCCC.Models.Pillar1.Pillar1Coherence
import FormalCCC.Models.Pillar2.LiturgyIntro
import FormalCCC.Models.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.Models.Pillar2.PaschalMysteryInSacraments
import FormalCCC.Models.Pillar2.CelebratingLiturgy
import FormalCCC.Models.Pillar2.LiturgicalDiversity
import FormalCCC.Models.Pillar2.SevenSacramentsIntro
import FormalCCC.Models.Pillar2.SacramentOfConfirmation
import FormalCCC.Models.Pillar2.SacramentOfEucharist
import FormalCCC.Models.Pillar2.PenanceAndReconciliation
import FormalCCC.Models.Pillar2.AnointingOfTheSick
import FormalCCC.Models.Pillar2.HolyOrders
import FormalCCC.Models.Pillar2.Matrimony
import FormalCCC.Models.Pillar2.Sacramentals
import FormalCCC.Models.Spine.Pillar2W2A
import FormalCCC.Models.Spine.Pillar2W2B
import FormalCCC.Models.Pillar2.Pillar2Coherence
import FormalCCC.Models.Pillar3.ImageOfGod
import FormalCCC.Models.Pillar3.VocationToBeatitude
import FormalCCC.Models.Pillar3.MansFreedom
import FormalCCC.Models.Pillar3.MoralityOfPassions
import FormalCCC.Models.Pillar3.MoralConscience
import FormalCCC.Models.Pillar3.TheVirtues
import FormalCCC.Models.Pillar3.Sin
import FormalCCC.Models.Spine.Pillar3W3A
import FormalCCC.Models.Pillar3.PersonAndSociety
import FormalCCC.Models.Pillar3.ParticipationSocialLife
import FormalCCC.Models.Pillar3.SocialJustice
import FormalCCC.Models.Pillar3.MoralLaw
import FormalCCC.Models.Pillar3.GraceAndJustification
import FormalCCC.Models.Pillar3.ChurchMotherAndTeacher
import FormalCCC.Models.Spine.Pillar3W3B
import FormalCCC.Models.Pillar3.TenCommandmentsOverview
import FormalCCC.Models.Pillar3.FirstCommandment
import FormalCCC.Models.Pillar3.SecondCommandment
import FormalCCC.Models.Pillar3.ThirdCommandment
import FormalCCC.Models.Pillar3.FourthCommandment
import FormalCCC.Models.Spine.Pillar3W3C
import FormalCCC.Models.Pillar3.FifthCommandment
import FormalCCC.Models.Pillar3.SixthCommandment
import FormalCCC.Models.Pillar3.SeventhCommandment
import FormalCCC.Models.Pillar3.EighthCommandment
import FormalCCC.Models.Pillar3.NinthCommandment
import FormalCCC.Models.Pillar3.TenthCommandment
import FormalCCC.Models.Spine.Pillar3W3D
import FormalCCC.Models.Pillar3.Pillar3Coherence
import FormalCCC.Models.Pillar4.RevelationOfPrayer_OT
import FormalCCC.Models.Pillar4.WellspringsOfPrayer
import FormalCCC.Models.Pillar4.TheWayOfPrayer
import FormalCCC.Models.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.Models.Pillar4.OurFatherInHeaven
import FormalCCC.Models.Pillar4.SevenPetitionsAndDoxology
import FormalCCC.Models.Spine.Pillar4W4A
import FormalCCC.Models.Pillar4.Pillar4Coherence

/-!
Top-level import hub for constructive non-trivial model witnesses (`FormalCCC.Models`).
Re-exports:
- `Pillar1.Trinity`: Pilot 1 (`R1_ONTOLOGY`, `CCC 41..43`, `232..267`, `WIT-001 .. WIT-003`, and unbridged countermodels)
- `Pillar2.Baptism`: Pilot 2 (`R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1213..1284`, `WIT-020 .. WIT-021`, and unbridged countermodels)
- `Pillar3.MoralityOfHumanActs`: Pilot 3 (`R3_DEONTIC`, `CCC 1749..1761`, `WIT-040 .. WIT-043`, and unbridged countermodel)
- `Pillar1.Prologue`: `M3.1-W1A` (`CCC 1..25`, `WIT-1020 .. WIT-1022`, and unbridged countermodel)
- `Pillar1.CapacityForGod`: `M3.1-W1A` (`CCC 26..49`, `WIT-1040 .. WIT-1042`, and unbridged countermodel)
- `Pillar1.RevelationOfGod`: `M3.1-W1A` (`CCC 50..73`, `WIT-1060 .. WIT-1062`, and unbridged countermodels)
- `Pillar1.TransmissionOfRevelation`: `M3.1-W1A` (`CCC 74..100`, `WIT-1080 .. WIT-1082`, and unbridged countermodels)
- `Pillar1.SacredScripture`: `M3.1-W1A` (`CCC 101..141`, `WIT-1100 .. WIT-1102`, and unbridged countermodels)
- `Pillar1.ResponseOfFaith`: `M3.1-W1A` (`CCC 142..184`, `WIT-1120 .. WIT-1122`, and unbridged countermodels)
- `Pillar1.CreedsIntro`: `M3.1-W1B` (`CCC 185..198`, `WIT-1140 .. WIT-1142`, and unbridged countermodel)
- `Pillar1.BelieveInOneGod`: `M3.1-W1B` (`CCC 199..231`, `WIT-1160 .. WIT-1162`, and unbridged countermodels)
- `Pillar1.GodTheAlmighty`: `M3.1-W1B` (`CCC 268..278`, `WIT-1200 .. WIT-1202`, and unbridged countermodels)
- `Pillar1.CreatorAndProvidence`: `M3.1-W1B` (`CCC 279..324`, `WIT-1220 .. WIT-1222`, and unbridged countermodels)
- `Pillar1.HeavenAndEarth`: `M3.1-W1B` (`CCC 325..354`, `WIT-1240 .. WIT-1242`, and unbridged countermodels)
- `Pillar1.CreationOfMan`: `M3.1-W1B` (`CCC 355..384`, `WIT-1260 .. WIT-1262`, and unbridged countermodels)
- `Pillar1.TheFall_OriginalSin`: `M3.1-W1B` (`CCC 385..421`, `WIT-1280 .. WIT-1282`, and unbridged countermodels)
- `Pillar1.JesusChristTitles`: `M3.1-W1C` (`CCC 422..455`, `WIT-1300 .. WIT-1302`, and unbridged countermodels)
- `Pillar1.Incarnation_SonOfGod`: `M3.1-W1C` (`CCC 456..483`, `WIT-1320 .. WIT-1322`, and unbridged countermodels)
- `Pillar1.VirginBirth`: `M3.1-W1C` (`CCC 484..511`, `WIT-1340 .. WIT-1342`, and unbridged countermodels)
- `Pillar1.MysteriesOfChristsLife`: `M3.1-W1C` (`CCC 512..570`, `WIT-1360 .. WIT-1362`, and unbridged countermodels)
- `Pillar1.JesusAndIsrael`: `M3.1-W1C` (`CCC 571..594`, `WIT-1380 .. WIT-1382`, and unbridged countermodels)
- `Pillar1.CrucifixionAndBurial`: `M3.1-W1C` (`CCC 595..630`, `WIT-1400 .. WIT-1402`, and unbridged countermodels)
- `Pillar1.DescentAndResurrection`: `M3.1-W1C` (`CCC 631..658`, `WIT-1420 .. WIT-1422`, and unbridged countermodels)
- `Pillar1.AscensionAndJudgment`: `M3.1-W1C` (`CCC 659..682`, `WIT-1440 .. WIT-1442`, and unbridged countermodels)
- `Pillar1.HolySpirit`: `M3.1-W1D` (`CCC 683..747`, `WIT-1460 .. WIT-1462`, and unbridged countermodels)
- `Pillar1.ChurchInGodsPlan`: `M3.1-W1D` (`CCC 748..780`, `WIT-1480 .. WIT-1482`, and unbridged countermodels)
- `Pillar1.ChurchBodyAndTemple`: `M3.1-W1D` (`CCC 781..810`, `WIT-1500 .. WIT-1502`, and unbridged countermodels)
- `Pillar1.FourMarksOfChurch`: `M3.1-W1D` (`CCC 811..870`, `WIT-1520 .. WIT-1522`, and unbridged countermodels)
- `Pillar1.HierarchyLaityConsecrated`: `M3.1-W1D` (`CCC 871..945`, `WIT-1540 .. WIT-1542`, and unbridged countermodels)
- `Pillar1.CommunionOfSaints`: `M3.1-W1D` (`CCC 946..962`, `WIT-1560 .. WIT-1562`, and unbridged countermodels)
- `Pillar1.MaryMotherOfChurch`: `M3.1-W1D` (`CCC 963..975`, `WIT-1580 .. WIT-1582`, and unbridged countermodels)
- `Pillar1.ForgivenessOfSins`: `M3.1-W1D` (`CCC 976..987`, `WIT-1600 .. WIT-1602`, and unbridged countermodels)
- `Pillar1.ResurrectionOfTheDead`: `M3.1-W1D` (`CCC 988..1019`, `WIT-1620 .. WIT-1622`, and unbridged countermodels)
- `Pillar1.LifeEverlastingAndAmen`: `M3.1-W1D` (`CCC 1020..1065`, `WIT-1640 .. WIT-1642`, and unbridged countermodels)
- `CanonicalUniverse`: `M3.1-SPINE` (`Ω₀`, `CanonicalPersonId × CanonicalSoulStage`, `personLedger`, `stepSacrament`, `stepAct`, `toKernelAct`, `toSacramentalConfig`, `WIT-SPINE-001 .. WIT-SPINE-004`, `WIT-SPINE-119`)
- `Spine.PilotsSpine`: `M3.1-SPINE` (`Trinity`, `Baptism`, `MoralityOfHumanActs` over `Ω₀`, `WIT-SPINE-010 .. WIT-SPINE-012`)
- `Spine.Pillar1W1A`: `M3.1-SPINE` (`P1_01..P1_06` over `Ω₀`, `WIT-SPINE-020 .. WIT-SPINE-022`)
- `Spine.Pillar1W1B`: `M3.1-SPINE` (`P1_07, P1_08, P1_10..P1_14` over `Ω₀`, `WIT-SPINE-030 .. WIT-SPINE-032`)
- `Spine.Pillar1W1C`: `M3.1-SPINE` (`P1_15..P1_22` over `Ω₀`, `WIT-SPINE-040 .. WIT-SPINE-042`)
- `Spine.Pillar1W1D`: `M3.1-SPINE` (`P1_23..P1_32` over `Ω₀`, `WIT-SPINE-050 .. WIT-SPINE-052`)
- `Pillar1.Pillar1Coherence`: `M3.1-SPINE` (cross-wave `= rfl` equalities, `.baptismWithVainglory` & 4-stage lifecycle pointwise traces, `WIT-SPINE-060 .. WIT-SPINE-062`)
- `Pillar2.LiturgyIntro`: `M3.2-W2A` (`CCC 1066..1076`, direct `Ω₀` model, `WIT-1660 .. WIT-1661`)
- `Pillar2.LiturgyWorkOfTrinity`: `M3.2-W2A` (`CCC 1077..1112`, direct `Ω₀` model, `WIT-1680 .. WIT-1682`)
- `Pillar2.PaschalMysteryInSacraments`: `M3.2-W2A` (`CCC 1113..1134`, direct `Ω₀` model, `WIT-1700 .. WIT-1703`)
- `Pillar2.CelebratingLiturgy`: `M3.2-W2A` (`CCC 1135..1199`, direct `Ω₀` model, `WIT-1720 .. WIT-1722`)
- `Pillar2.LiturgicalDiversity`: `M3.2-W2A` (`CCC 1200..1209`, direct `Ω₀` model, `WIT-1740 .. WIT-1741`)
- `Pillar2.SevenSacramentsIntro`: `M3.2-W2A` (`CCC 1210..1212`, direct `Ω₀` model, `WIT-1760 .. WIT-1761`)
- `Pillar2.SacramentOfConfirmation`: `M3.2-W2A` (`CCC 1285..1321`, direct `Ω₀` model, `WIT-1800 .. WIT-1802`)
- `Pillar2.SacramentOfEucharist`: `M3.2-W2B` (`CCC 1322..1419`, direct `Ω₀` model, `WIT-1820 .. WIT-1823`)
- `Pillar2.PenanceAndReconciliation`: `M3.2-W2B` (`CCC 1420..1498`, direct `Ω₀` model, `WIT-1840 .. WIT-1843`)
- `Pillar2.AnointingOfTheSick`: `M3.2-W2B` (`CCC 1499..1532`, direct `Ω₀` model, `WIT-1860 .. WIT-1862`)
- `Pillar2.HolyOrders`: `M3.2-W2B` (`CCC 1533..1600`, direct `Ω₀` model, `WIT-1880 .. WIT-1882`)
- `Pillar2.Matrimony`: `M3.2-W2B` (`CCC 1601..1666`, direct `Ω₀` model, `WIT-1900 .. WIT-1902`)
- `Pillar2.Sacramentals`: `M3.2-W2B` (`CCC 1667..1679`, direct `Ω₀` model, `WIT-1920 .. WIT-1922`)
- `Spine.Pillar2W2A`: `M3.2-SPINE` (`W2A` 7 clusters over `Ω₀`, `WIT-SPINE-070 .. WIT-SPINE-071`)
- `Spine.Pillar2W2B`: `M3.2-SPINE` (`W2B` 6 clusters over `Ω₀`, `WIT-SPINE-080 .. WIT-SPINE-081`)
- `Pillar2.Pillar2Coherence`: `M3.2-SPINE` (cross-wave `= rfl` equalities, Initiation–Fall–Reconciliation–Eucharist & Service/Healing pointwise traces, `WIT-SPINE-090 .. WIT-SPINE-092`)
- `Pillar3.ImageOfGod`: `M3.3-W3A` (`CCC 1701..1715`, direct `Ω₀` model, `WIT-1980 .. WIT-1982`)
- `Pillar3.VocationToBeatitude`: `M3.3-W3A` (`CCC 1716..1729`, direct `Ω₀` model, `WIT-2000 .. WIT-2002`)
- `Pillar3.MansFreedom`: `M3.3-W3A` (`CCC 1730..1748`, direct `Ω₀` model, `WIT-2020 .. WIT-2022`)
- `Pillar3.MoralityOfPassions`: `M3.3-W3A` (`CCC 1762..1775`, direct `Ω₀` model, `WIT-2060 .. WIT-2062`)
- `Pillar3.MoralConscience`: `M3.3-W3A` (`CCC 1776..1802`, direct `Ω₀` model, `WIT-2080 .. WIT-2083`)
- `Pillar3.TheVirtues`: `M3.3-W3A` (`CCC 1803..1845`, direct `Ω₀` model, `WIT-2100 .. WIT-2102`)
- `Pillar3.Sin`: `M3.3-W3A` (`CCC 1846..1876`, direct `Ω₀` model, `WIT-2120 .. WIT-2122`)
- `Spine.Pillar3W3A`: `M3.3-W3A` (8 Pillar 3 W3A clusters over `Ω₀`, pointwise action/lifecycle traces, `WIT-SPINE-008 .. WIT-SPINE-009`)
- `Pillar3.PersonAndSociety`: `M3.3-W3B` (`CCC 1877..1896`, direct `Ω₀` model, `WIT-2140 .. WIT-2142`)
- `Pillar3.ParticipationSocialLife`: `M3.3-W3B` (`CCC 1897..1927`, direct `Ω₀` model, `WIT-2160 .. WIT-2162`)
- `Pillar3.SocialJustice`: `M3.3-W3B` (`CCC 1928..1948`, direct `Ω₀` model, `WIT-2180 .. WIT-2182`)
- `Pillar3.MoralLaw`: `M3.3-W3B` (`CCC 1949..1986`, direct `Ω₀` model, `WIT-2200 .. WIT-2202`)
- `Pillar3.GraceAndJustification`: `M3.3-W3B` (`CCC 1987..2029`, direct `Ω₀` model, `WIT-2220 .. WIT-2222`)
- `Pillar3.ChurchMotherAndTeacher`: `M3.3-W3B` (`CCC 2030..2051`, direct `Ω₀` model, `WIT-2240 .. WIT-2242`)
- `Spine.Pillar3W3B`: `M3.3-W3B` (6 Pillar 3 W3B clusters over `Ω₀`, pointwise lifecycle/social-action traces, `WIT-SPINE-100 .. WIT-SPINE-101`)
- `Pillar3.TenCommandmentsOverview`: `M3.3-W3C` (`CCC 2052..2082`, direct `Ω₀` model, `WIT-2260 .. WIT-2262`)
- `Pillar3.FirstCommandment`: `M3.3-W3C` (`CCC 2083..2141`, direct `Ω₀` model, `WIT-2280 .. WIT-2282`)
- `Pillar3.SecondCommandment`: `M3.3-W3C` (`CCC 2142..2167`, direct `Ω₀` model, `WIT-2300 .. WIT-2302`)
- `Pillar3.ThirdCommandment`: `M3.3-W3C` (`CCC 2168..2195`, direct `Ω₀` model, `WIT-2320 .. WIT-2322`)
- `Pillar3.FourthCommandment`: `M3.3-W3C` (`CCC 2196..2257`, direct `Ω₀` model, `WIT-2340 .. WIT-2342`)
- `Spine.Pillar3W3C`: `M3.3-W3C` (5 Pillar 3 W3C clusters over `Ω₀`, pointwise initiation/`ex opere operato`/covenant-deontic traces, `WIT-SPINE-102 .. WIT-SPINE-103`)
- `Pillar3.FifthCommandment`: `M3.3-W3D` (`CCC 2258..2330`, incl. 2018 `CCC 2267`, direct `Ω₀` model, `WIT-2360 .. WIT-2363`)
- `Pillar3.SixthCommandment`: `M3.3-W3D` (`CCC 2331..2400`, direct `Ω₀` model, `WIT-2380 .. WIT-2383`)
- `Pillar3.SeventhCommandment`: `M3.3-W3D` (`CCC 2401..2463`, incl. restored `CCC 2436`, direct `Ω₀` model, `WIT-2400 .. WIT-2403`)
- `Pillar3.EighthCommandment`: `M3.3-W3D` (`CCC 2464..2513`, direct `Ω₀` model, `WIT-2420 .. WIT-2423`)
- `Pillar3.NinthCommandment`: `M3.3-W3D` (`CCC 2514..2533`, direct `Ω₀` model, `WIT-2440 .. WIT-2443`)
- `Pillar3.TenthCommandment`: `M3.3-W3D` (`CCC 2534..2557`, direct `Ω₀` model, `WIT-2460 .. WIT-2463`)
- `Spine.Pillar3W3D`: `M3.3-W3D` (6 Pillar 3 W3D clusters over `Ω₀`, pointwise calumny/theft/penance, chastity/heart-purity, dying-anointed/martyrdom traces, `WIT-SPINE-104 .. WIT-SPINE-105`)
- `Pillar3.Pillar3Coherence`: `M3.3-SPINE` (`P3_01` R4 prologue anchor, cross-wave `= rfl` equalities across all 25 formalized Pillar 3 clusters, infant-baptism/vainglory, married mortal-sin/penance, and Decalogue/objective-deontic pointwise traces, `WIT-SPINE-110 .. WIT-SPINE-112`)
- `Pillar4.RevelationOfPrayer_OT`: `M3.4-W4A` (`CCC 2558..2597`, direct `Ω₀` model, `WIT-2480 .. WIT-2482`)
- `Pillar4.WellspringsOfPrayer`: `M3.4-W4A` (`CCC 2650..2662`, direct `Ω₀` model, `WIT-2540 .. WIT-2542`)
- `Pillar4.TheWayOfPrayer`: `M3.4-W4A` (`CCC 2663..2682`, direct `Ω₀` model, `WIT-2560 .. WIT-2562`)
- `Pillar4.BattleOfPrayer_HourOfJesus`: `M3.4-W4A` (`CCC 2725..2758`, direct `Ω₀` model, `WIT-2620 .. WIT-2622`)
- `Pillar4.OurFatherInHeaven`: `M3.4-W4A` (`CCC 2777..2802`, direct `Ω₀` model, `WIT-2660 .. WIT-2662`)
- `Pillar4.SevenPetitionsAndDoxology`: `M3.4-W4A` (`CCC 2803..2865`, direct `Ω₀` model, `WIT-2680 .. WIT-2682`)
- `Spine.Pillar4W4A`: `M3.4-W4A` (6 substantive Pillar 4 clusters over `Ω₀`, pointwise initiation-to-prayer & lapse-to-perseverance traces, `WIT-SPINE-120 .. WIT-SPINE-121`)
- `Pillar4.Pillar4Coherence`: `M3.4-SPINE` (`308` Pillar 4 nodes & 5 pure-`R4_PASTORAL` clusters [`112` paras] anchored in `Structure.Pillar4`, cross-cluster `= rfl` unity, baptism-to-prayer & battle-to-doxology pointwise traces, `WIT-SPINE-122 .. WIT-SPINE-123`)
-/
