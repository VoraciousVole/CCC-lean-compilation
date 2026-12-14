import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.HolySpirit
import FormalCCC.BlindA.Pillar1.HolySpirit
import FormalCCC.BlindB.Pillar1.HolySpirit

/-!
Adjudicated canonical formalization of Cluster `P1_23_HolySpirit`
(`CCC 683..747`, Tier 1, `inBriefBlock_24` / `B24` `687..741 -> 742..747`
preceded by Chapter 3 introduction `683..686`):
- Locks strictly three top-level structures (`CanonicalHolySpiritModel`,
  `CanonicalHolySpiritBody`, `HolySpiritInBriefPredicates`; zero classes).
- Reconciles Track A (`PrimaryCausality` on `703`, `sinfulTransgressionAct`
  `MoralAct` on `708`, `marianCooperation` on `722`, `spiritCharityWalkAct`
  on `735`, `AnalogicalPredicationSystem` on `738`, `node732` `R4_PASTORAL`
  secondary & liturgical check, and non-smoothing boundary on `InBrief747`)
  and Track B (`CreationGoodness` on `703`, `EschatologicalJudgment` on `686`,
  `AnalogicalBridge` `ruahBridge` + `CreatorDomain`/`CreatureDomain` on `691`,
  `unaidedLawLife` + `lawPedagogueConscience` on `708`, `HumanNature.likeUsExceptSin`
  on `722`, `spiritGraceGift` + `spiritWalkFreedom` + `spiritFruitCooperation`
  + `sinGrievingSpiritAct` on `733..736`, `baptismWaterCfg.isFruitful` on `734`,
  typed domain carriers, `HolySpiritPastoralAnchoringLaws`, and non-smoothing
  boundaries on `InBrief743, 745, 746`).
- Anchors all `24` `R4_PASTORAL` nodes non-vacuously via `Kernel.Pastoral`
  (`PastoralAnchor`, `23` `LiturgicalPrayerAnchor` instances with
  `disposesToOpenReception = true`, `adjPa707` verified no-footnote anchor,
  and `8` `TypologicalPrefiguration` anchors).
- Exports direct Body cores for all six `B24` summaries (`742..747`), isolates
  `IP-1460 .. IP-1465`, and proves `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.HolySpirit

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.HolySpirit
open FormalCCC.BlindA.Pillar1.HolySpirit
  (PastoralSymbolFigure OldCovenantPreparationStage MarianEconomyWitnessFacet
   DivineCondescensionStage PneumaticRecognitionLocus PneumaticDivineTitle
   PneumaticSymbolKind PentecostalEconomyEffect
   HolySpiritPastoralRegistry TrinitarianPneumatologyAndNaming
   SacramentalSymbolsAndOldCovenantEconomy MarianPreparationAndPentecostalChurch
   HolySpiritBodyDoctrine)
open FormalCCC.BlindB.Pillar1.HolySpirit
  (PneumatologicalOrder TrinitarianPedagogyStage JointMissionPattern
   SpiritBiblicalSymbol EcclesialRecognitionLocus FruitOfSpiritVirtue
   AnthropologicalImagoStatus HolySpiritSystem HolySpiritBody)

/-! ## Section 1: Block `B24` Alignment, `R4_PASTORAL` Anchors, & Enum Isomorphisms -/

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_23_HolySpirit` (`CCC 683..747`).
-/
def adjClusterRef_P1_23 : ClusterRef :=
  { clusterId := "P1_23_HolySpirit"
    pillar := 1
    startId := 683
    endId := 747
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Ordered slice of all `65` structural nodes (`CCC 683..747`) from `p1Chunk13[32..49]`
and `p1Chunk14[0..46]`.
-/
def adjHolySpiritNodes : List ParagraphNode :=
  p1Chunk13.drop 32 ++ p1Chunk14.take 47

/-- Structural node for `CCC 732` (`R1_ONTOLOGY`, secondary `R4_PASTORAL`). -/
def adjNode732 : ParagraphNode :=
  p1Chunk14[31]'(by decide)

/-- Exact `24` primary `R4_PASTORAL` paragraph IDs inside `CCC 683..747`. -/
def adjExpectedR4Ids : List Nat :=
  [ 696, 697, 700, 701, 702, 706, 707, 709,
    710, 711, 712, 713, 714, 715, 716, 717,
    718, 719, 720, 721, 724, 725, 726, 741 ]

private def mkAdjPastoral13
    (idx : Nat) (hIdx : idx < p1Chunk13.length) (cid clen : Nat)
    (hReg : (p1Chunk13[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk13[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk13[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk13_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

private def mkAdjPastoral14
    (idx : Nat) (hIdx : idx < p1Chunk14.length) (cid clen : Nat)
    (hReg : (p1Chunk14[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk14[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk14[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk14_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

/-- @provenance ccc_id=696 span=0..971 register=R4_PASTORAL -/
def adjPa696 : PastoralAnchor := mkAdjPastoral13 45 (by decide) 696 971 rfl rfl
/-- @provenance ccc_id=697 span=0..944 register=R4_PASTORAL -/
def adjPa697 : PastoralAnchor := mkAdjPastoral13 46 (by decide) 697 944 rfl rfl
/-- @provenance ccc_id=700 span=0..412 register=R4_PASTORAL -/
def adjPa700 : PastoralAnchor := mkAdjPastoral13 49 (by decide) 700 412 rfl rfl
/-- @provenance ccc_id=701 span=0..601 register=R4_PASTORAL -/
def adjPa701 : PastoralAnchor := mkAdjPastoral14 0 (by decide) 701 601 rfl rfl
/-- @provenance ccc_id=702 span=0..889 register=R4_PASTORAL -/
def adjPa702 : PastoralAnchor := mkAdjPastoral14 1 (by decide) 702 889 rfl rfl
/-- @provenance ccc_id=706 span=0..515 register=R4_PASTORAL -/
def adjPa706 : PastoralAnchor := mkAdjPastoral14 5 (by decide) 706 515 rfl rfl
/-- @provenance ccc_id=707 span=0..387 register=R4_PASTORAL -/
def adjPa707 : PastoralAnchor := mkAdjPastoral14 6 (by decide) 707 387 rfl rfl
/-- @provenance ccc_id=709 span=0..509 register=R4_PASTORAL -/
def adjPa709 : PastoralAnchor := mkAdjPastoral14 8 (by decide) 709 509 rfl rfl
/-- @provenance ccc_id=710 span=0..500 register=R4_PASTORAL -/
def adjPa710 : PastoralAnchor := mkAdjPastoral14 9 (by decide) 710 500 rfl rfl
/-- @provenance ccc_id=711 span=0..500 register=R4_PASTORAL -/
def adjPa711 : PastoralAnchor := mkAdjPastoral14 10 (by decide) 711 500 rfl rfl
/-- @provenance ccc_id=712 span=0..466 register=R4_PASTORAL -/
def adjPa712 : PastoralAnchor := mkAdjPastoral14 11 (by decide) 712 466 rfl rfl
/-- @provenance ccc_id=713 span=0..337 register=R4_PASTORAL -/
def adjPa713 : PastoralAnchor := mkAdjPastoral14 12 (by decide) 713 337 rfl rfl
/-- @provenance ccc_id=714 span=0..408 register=R4_PASTORAL -/
def adjPa714 : PastoralAnchor := mkAdjPastoral14 13 (by decide) 714 408 rfl rfl
/-- @provenance ccc_id=715 span=0..545 register=R4_PASTORAL -/
def adjPa715 : PastoralAnchor := mkAdjPastoral14 14 (by decide) 715 545 rfl rfl
/-- @provenance ccc_id=716 span=0..472 register=R4_PASTORAL -/
def adjPa716 : PastoralAnchor := mkAdjPastoral14 15 (by decide) 716 472 rfl rfl
/-- @provenance ccc_id=717 span=0..274 register=R4_PASTORAL -/
def adjPa717 : PastoralAnchor := mkAdjPastoral14 16 (by decide) 717 274 rfl rfl
/-- @provenance ccc_id=718 span=0..230 register=R4_PASTORAL -/
def adjPa718 : PastoralAnchor := mkAdjPastoral14 17 (by decide) 718 230 rfl rfl
/-- @provenance ccc_id=719 span=0..674 register=R4_PASTORAL -/
def adjPa719 : PastoralAnchor := mkAdjPastoral14 18 (by decide) 719 674 rfl rfl
/-- @provenance ccc_id=720 span=0..245 register=R4_PASTORAL -/
def adjPa720 : PastoralAnchor := mkAdjPastoral14 19 (by decide) 720 245 rfl rfl
/-- @provenance ccc_id=721 span=0..594 register=R4_PASTORAL -/
def adjPa721 : PastoralAnchor := mkAdjPastoral14 20 (by decide) 721 594 rfl rfl
/-- @provenance ccc_id=724 span=0..319 register=R4_PASTORAL -/
def adjPa724 : PastoralAnchor := mkAdjPastoral14 23 (by decide) 724 319 rfl rfl
/-- @provenance ccc_id=725 span=0..262 register=R4_PASTORAL -/
def adjPa725 : PastoralAnchor := mkAdjPastoral14 24 (by decide) 725 262 rfl rfl
/-- @provenance ccc_id=726 span=0..361 register=R4_PASTORAL -/
def adjPa726 : PastoralAnchor := mkAdjPastoral14 25 (by decide) 726 361 rfl rfl
/-- @provenance ccc_id=741 span=0..256 register=R4_PASTORAL -/
def adjPa741 : PastoralAnchor := mkAdjPastoral14 40 (by decide) 741 256 rfl rfl

/-- Ordered list of all `24` verified `R4_PASTORAL` structural anchors (`CCC 696..741`). -/
def adjHolySpiritPastoralAnchors : List PastoralAnchor :=
  [ adjPa696, adjPa697, adjPa700, adjPa701, adjPa702, adjPa706, adjPa707, adjPa709,
    adjPa710, adjPa711, adjPa712, adjPa713, adjPa714, adjPa715, adjPa716, adjPa717,
    adjPa718, adjPa719, adjPa720, adjPa721, adjPa724, adjPa725, adjPa726, adjPa741 ]

/-- @provenance ccc_id=696 span=0..971 register=R4_PASTORAL -/
def adjLpa696 : LiturgicalPrayerAnchor :=
  { anchor := adjPa696, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=697 span=0..944 register=R4_PASTORAL -/
def adjLpa697 : LiturgicalPrayerAnchor :=
  { anchor := adjPa697, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=700 span=0..412 register=R4_PASTORAL -/
def adjLpa700 : LiturgicalPrayerAnchor :=
  { anchor := adjPa700, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=701 span=0..601 register=R4_PASTORAL -/
def adjLpa701 : LiturgicalPrayerAnchor :=
  { anchor := adjPa701, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=702 span=0..889 register=R4_PASTORAL -/
def adjLpa702 : LiturgicalPrayerAnchor :=
  { anchor := adjPa702, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=706 span=0..515 register=R4_PASTORAL -/
def adjLpa706 : LiturgicalPrayerAnchor :=
  { anchor := adjPa706, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=709 span=0..509 register=R4_PASTORAL -/
def adjLpa709 : LiturgicalPrayerAnchor :=
  { anchor := adjPa709, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=710 span=0..500 register=R4_PASTORAL -/
def adjLpa710 : LiturgicalPrayerAnchor :=
  { anchor := adjPa710, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=711 span=0..500 register=R4_PASTORAL -/
def adjLpa711 : LiturgicalPrayerAnchor :=
  { anchor := adjPa711, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=712 span=0..466 register=R4_PASTORAL -/
def adjLpa712 : LiturgicalPrayerAnchor :=
  { anchor := adjPa712, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=713 span=0..337 register=R4_PASTORAL -/
def adjLpa713 : LiturgicalPrayerAnchor :=
  { anchor := adjPa713, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=714 span=0..408 register=R4_PASTORAL -/
def adjLpa714 : LiturgicalPrayerAnchor :=
  { anchor := adjPa714, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=715 span=0..545 register=R4_PASTORAL -/
def adjLpa715 : LiturgicalPrayerAnchor :=
  { anchor := adjPa715, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=716 span=0..472 register=R4_PASTORAL -/
def adjLpa716 : LiturgicalPrayerAnchor :=
  { anchor := adjPa716, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=717 span=0..274 register=R4_PASTORAL -/
def adjLpa717 : LiturgicalPrayerAnchor :=
  { anchor := adjPa717, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=718 span=0..230 register=R4_PASTORAL -/
def adjLpa718 : LiturgicalPrayerAnchor :=
  { anchor := adjPa718, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=719 span=0..674 register=R4_PASTORAL -/
def adjLpa719 : LiturgicalPrayerAnchor :=
  { anchor := adjPa719, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=720 span=0..245 register=R4_PASTORAL -/
def adjLpa720 : LiturgicalPrayerAnchor :=
  { anchor := adjPa720, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=721 span=0..594 register=R4_PASTORAL -/
def adjLpa721 : LiturgicalPrayerAnchor :=
  { anchor := adjPa721, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=724 span=0..319 register=R4_PASTORAL -/
def adjLpa724 : LiturgicalPrayerAnchor :=
  { anchor := adjPa724, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=725 span=0..262 register=R4_PASTORAL -/
def adjLpa725 : LiturgicalPrayerAnchor :=
  { anchor := adjPa725, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=726 span=0..361 register=R4_PASTORAL -/
def adjLpa726 : LiturgicalPrayerAnchor :=
  { anchor := adjPa726, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=741 span=0..256 register=R4_PASTORAL -/
def adjLpa741 : LiturgicalPrayerAnchor :=
  { anchor := adjPa741, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- All `23` `LiturgicalPrayerAnchor` records (`707` verified no-footnote `PastoralAnchor`). -/
def adjHolySpiritLiturgicalAnchors : List LiturgicalPrayerAnchor :=
  [ adjLpa696, adjLpa697, adjLpa700, adjLpa701, adjLpa702, adjLpa706, adjLpa709, adjLpa710,
    adjLpa711, adjLpa712, adjLpa713, adjLpa714, adjLpa715, adjLpa716, adjLpa717, adjLpa718,
    adjLpa719, adjLpa720, adjLpa721, adjLpa724, adjLpa725, adjLpa726, adjLpa741 ]

/-- @provenance ccc_id=696 span=0..971 register=R4_PASTORAL -/
def adjTypo696 : TypologicalPrefiguration :=
  { anchor := adjPa696, figureKind := .petitionaryPrayer, fulfillmentCccIds := [718, 731, 746], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=697 span=0..944 register=R4_PASTORAL -/
def adjTypo697 : TypologicalPrefiguration :=
  { anchor := adjPa697, figureKind := .liturgicalDoxology, fulfillmentCccIds := [484, 554, 659, 723, 731, 744], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=700 span=0..412 register=R4_PASTORAL -/
def adjTypo700 : TypologicalPrefiguration :=
  { anchor := adjPa700, figureKind := .liturgicalDoxology, fulfillmentCccIds := [715, 735, 2056], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=701 span=0..601 register=R4_PASTORAL -/
def adjTypo701 : TypologicalPrefiguration :=
  { anchor := adjPa701, figureKind := .floodArk, fulfillmentCccIds := [535, 694, 720, 734, 1219], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=706 span=0..515 register=R4_PASTORAL -/
def adjTypo706 : TypologicalPrefiguration :=
  { anchor := adjPa706, figureKind := .creationWaters, fulfillmentCccIds := [721, 731, 737], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=710 span=0..500 register=R4_PASTORAL -/
def adjTypo710 : TypologicalPrefiguration :=
  { anchor := adjPa710, figureKind := .redSeaCrossing, fulfillmentCccIds := [711, 716, 737, 738], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=720 span=0..245 register=R4_PASTORAL -/
def adjTypo720 : TypologicalPrefiguration :=
  { anchor := adjPa720, figureKind := .jordanCrossing, fulfillmentCccIds := [535, 537, 694, 734, 737], fulfillmentIdsValid := rfl }
/-- @provenance ccc_id=724 span=0..319 register=R4_PASTORAL -/
def adjTypo724 : TypologicalPrefiguration :=
  { anchor := adjPa724, figureKind := .liturgicalDoxology, fulfillmentCccIds := [723, 725, 729, 737, 744], fulfillmentIdsValid := rfl }

/-- All `8` typological prefiguration anchors uniting Track A (`6`) and Track B (`8`). -/
def adjHolySpiritTypoAnchors : List TypologicalPrefiguration :=
  [ adjTypo696, adjTypo697, adjTypo700, adjTypo701,
    adjTypo706, adjTypo710, adjTypo720, adjTypo724 ]

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=686 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=688 span=0..673 register=R1_ONTOLOGY
@provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL
@provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=701 span=0..601 register=R4_PASTORAL
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=720 span=0..245 register=R4_PASTORAL
@provenance ccc_id=732 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=734 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=735 span=0..294 register=R1_ONTOLOGY
@provenance ccc_id=736 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=739 span=0..509 register=R1_ONTOLOGY
@provenance ccc_id=740 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Structural alignment theorem verifying `adjClusterRef_P1_23`, `inBriefBlock_24` (`B24`),
all `65` valid nodes (`683..747`), Chapter 3 intro (`683..686`), exact primary counts
(`37 R1_ONTOLOGY`, `3 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `24 R4_PASTORAL`), and all
secondary register assignments (`28 R1`, `11 R2`, `3 R3`, `1 R4`).
-/
theorem adjudicated_inBriefBlock_B24_aligned :
    adjClusterRef_P1_23.isValid = true ∧
    inBriefBlock_24.blockId = "B24" ∧
    inBriefBlock_24.pillar = 1 ∧
    blockValid inBriefBlock_24 = true ∧
    inBriefBlock_24.isCrossArticle = false ∧
    inBriefBlock_24.bodyIds = List.range' 687 55 ∧
    inBriefBlock_24.inBriefIds = [742, 743, 744, 745, 746, 747] ∧
    adjHolySpiritNodes.length = 65 ∧
    adjHolySpiritNodes.map (·.cccId) = List.range' 683 65 ∧
    (adjHolySpiritNodes.take 4).map (·.cccId) = [683, 684, 685, 686] ∧
    (adjHolySpiritNodes.take 4).all (fun n => !n.isInBrief && n.summarizedByInBriefIds.isEmpty) = true ∧
    adjHolySpiritNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 37 ∧
    adjHolySpiritNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjHolySpiritNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    adjHolySpiritNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 24 ∧
    (adjHolySpiritNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map (·.cccId) =
      [694, 698, 699] ∧
    (adjHolySpiritNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map (·.cccId) =
      [708] ∧
    adjHolySpiritNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 28 ∧
    adjHolySpiritNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 11 ∧
    adjHolySpiritNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    adjHolySpiritNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 1 ∧
    (adjHolySpiritNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
      [683, 688, 691, 695, 701, 720, 734, 737, 738, 739, 747] ∧
    (adjHolySpiritNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map (·.cccId) =
      [735, 736, 740] ∧
    (adjHolySpiritNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
      [732] ∧
    adjHolySpiritNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=696 span=0..971 register=R4_PASTORAL
@provenance ccc_id=707 span=0..387 register=R4_PASTORAL
@provenance ccc_id=721 span=0..594 register=R4_PASTORAL
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Non-vacuous verification of all `24` `R4_PASTORAL` anchors (`696..741`): unique IDs,
bounded spans, `23` `LiturgicalPrayerAnchor`s with `disposesToOpenReception = true`,
verified empty footnotes on `707`, `8` typologies with valid fulfillment IDs, exhaustivity
of `PastoralAnchor` inside `adjHolySpiritNodes`, and distinctness of pastoral discriminators.
-/
theorem adjudicated_holySpirit_pastoral_anchors_verified :
    adjHolySpiritPastoralAnchors.length = 24 ∧
    adjHolySpiritPastoralAnchors.map (·.node.cccId) = adjExpectedR4Ids ∧
    (adjHolySpiritPastoralAnchors.map (·.node.cccId)).Nodup ∧
    (∀ pa ∈ adjHolySpiritPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_24.inBriefIds) ∧
    adjHolySpiritLiturgicalAnchors.length = 23 ∧
    (∀ l ∈ adjHolySpiritLiturgicalAnchors, l.disposesToOpenReception = true) ∧
    adjPa707.node.cccId = 707 ∧
    adjPa707.node.footnotes = [] ∧
    adjHolySpiritTypoAnchors.length = 8 ∧
    adjHolySpiritTypoAnchors.all (fun t => !t.fulfillmentCccIds.isEmpty && t.fulfillmentCccIds.all validParagraphId) = true ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjHolySpiritNodes → pa.node.cccId ∈ adjExpectedR4Ids) ∧
    PastoralSymbolFigure.elijahAndPentecostFire ≠ PastoralSymbolFigure.floodDoveAndJordanDescent ∧
    OldCovenantPreparationStage.hiddenInspirationLawProphetsWritings ≠
      OldCovenantPreparationStage.jordanRepentancePrefiguringRebirth ∧
    MarianEconomyWitnessFacet.liturgicalSeatOfWisdomMasterwork ≠
      MarianEconomyWitnessFacet.newEveUpperRoomPentecostPrayer := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro pa hmem
    have hall :
        adjHolySpiritPastoralAnchors.all
          (fun p => !p.node.isInBrief && (p.node.summarizedByInBriefIds == inBriefBlock_24.inBriefIds)) = true :=
      rfl
    have hp := List.all_eq_true.mp hall pa hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
      pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral, hp.2⟩
  · intro l hl
    have hall : adjHolySpiritLiturgicalAnchors.all (·.disposesToOpenReception) = true := rfl
    exact List.all_eq_true.mp hall l hl
  · intro pa hmem
    have hchk :
        adjHolySpiritNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨ n.cccId ∈ adjExpectedR4Ids)) = true :=
      rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ### Enum Isomorphisms Between Track A and Track B -/

def condStageAToB : DivineCondescensionStage → TrinitarianPedagogyStage
  | .oldCovenantFatherProclaimedSonVeiled => .oldTestamentFatherProclaimed
  | .newCovenantSonRevealedSpiritGlimpsed => .newTestamentSonRevealed
  | .pentecostalSpiritIndwellingVision => .pentecostalSpiritIndwelling

def condStageBToA : TrinitarianPedagogyStage → DivineCondescensionStage
  | .oldTestamentFatherProclaimed => .oldCovenantFatherProclaimedSonVeiled
  | .newTestamentSonRevealed => .newCovenantSonRevealedSpiritGlimpsed
  | .pentecostalSpiritIndwelling => .pentecostalSpiritIndwellingVision

theorem condStage_iso_left (s : DivineCondescensionStage) :
    condStageBToA (condStageAToB s) = s := by
  cases s <;> rfl

theorem condStage_iso_right (s : TrinitarianPedagogyStage) :
    condStageAToB (condStageBToA s) = s := by
  cases s <;> rfl

def locusAToB : PneumaticRecognitionLocus → EcclesialRecognitionLocus
  | .inspiredScriptures => .inspiredScriptures
  | .patristicTradition => .livingTraditionFathers
  | .assistedMagisterium => .assistedMagisterium
  | .sacramentalLiturgy => .sacramentalLiturgy
  | .intercessoryPrayer => .intercessoryPrayer
  | .charismsAndMinistries => .charismsAndMinistries
  | .apostolicMissionarySigns => .apostolicMissionarySigns
  | .witnessOfSaints => .witnessOfSaints

def locusBToA : EcclesialRecognitionLocus → PneumaticRecognitionLocus
  | .inspiredScriptures => .inspiredScriptures
  | .livingTraditionFathers => .patristicTradition
  | .assistedMagisterium => .assistedMagisterium
  | .sacramentalLiturgy => .sacramentalLiturgy
  | .intercessoryPrayer => .intercessoryPrayer
  | .charismsAndMinistries => .charismsAndMinistries
  | .apostolicMissionarySigns => .apostolicMissionarySigns
  | .witnessOfSaints => .witnessOfSaints

theorem locus_iso_left (l : PneumaticRecognitionLocus) :
    locusBToA (locusAToB l) = l := by
  cases l <;> rfl

theorem locus_iso_right (l : EcclesialRecognitionLocus) :
    locusAToB (locusBToA l) = l := by
  cases l <;> rfl

def symbolAToB : PneumaticSymbolKind → SpiritBiblicalSymbol
  | .livingWaterBaptism => .waterOfNewBirth
  | .chrismAnointingMessiah => .anointingChrism
  | .transformingFire => .transformingFire
  | .luminousVeilingCloud => .cloudAndLight
  | .indelibleSphragisSeal => .indelibleSeal
  | .apostolicImpositionOfHands => .impositionOfHands
  | .paternalRightHandFinger => .fingerOfGod
  | .doveOfPeaceAndBaptism => .doveOverWaters

def symbolBToA : SpiritBiblicalSymbol → PneumaticSymbolKind
  | .waterOfNewBirth => .livingWaterBaptism
  | .anointingChrism => .chrismAnointingMessiah
  | .transformingFire => .transformingFire
  | .cloudAndLight => .luminousVeilingCloud
  | .indelibleSeal => .indelibleSphragisSeal
  | .impositionOfHands => .apostolicImpositionOfHands
  | .fingerOfGod => .paternalRightHandFinger
  | .doveOverWaters => .doveOfPeaceAndBaptism

theorem symbol_iso_left (s : PneumaticSymbolKind) :
    symbolBToA (symbolAToB s) = s := by
  cases s <;> rfl

theorem symbol_iso_right (s : SpiritBiblicalSymbol) :
    symbolAToB (symbolBToA s) = s := by
  cases s <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalHolySpiritModel`, `CanonicalHolySpiritBody`, `HolySpiritInBriefPredicates`) -/

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=684 span=0..974 register=R1_ONTOLOGY
@provenance ccc_id=685 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=686 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=687 span=0..713 register=R1_ONTOLOGY
@provenance ccc_id=688 span=0..673 register=R1_ONTOLOGY
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=690 span=0..1184 register=R1_ONTOLOGY
@provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=692 span=0..294 register=R1_ONTOLOGY
@provenance ccc_id=693 span=0..318 register=R1_ONTOLOGY
@provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL
@provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=703 span=0..330 register=R1_ONTOLOGY
@provenance ccc_id=704 span=0..204 register=R1_ONTOLOGY
@provenance ccc_id=705 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
@provenance ccc_id=723 span=0..238 register=R1_ONTOLOGY
Canonical adjudicated semantic model for `P1_23_HolySpirit` (`CCC 683..747`),
unifying all `Kernel` structures, multi-element carriers, and all `24` `R4_PASTORAL`
anchors from both blind tracks while keeping unassumed *In Brief* bridge targets
(`IP-1460 .. IP-1465`) strictly outside `CanonicalHolySpiritBody`.
-/
structure CanonicalHolySpiritModel where
  -- Kernel ontological, christological, ecclesial, and eschatological foundations
  trinity : TrinitarianOntology
  jointMissionOp : trinity.OperationAdExtra
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSpiritEntity : analogical.Entity
  createdWindEntity : analogical.Entity
  believerMemberEntity : analogical.Entity
  ruahBridge : AnalogicalBridge
  primaryCausality : PrimaryCausality
  creationGoodness : CreationGoodness
  humanComposition : CompositeHumanNature
  originalSin : OriginalSinTransmission
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  -- Sacramental configurations (`683, 691, 694, 695, 698, 699, 734, 737, 739`)
  baptismWaterCfg : SacramentalConfig
  confirmationChrismCfg : SacramentalConfig
  holyOrdersSealCfg : SacramentalConfig
  eucharistSupremeCfg : SacramentalConfig
  -- Grace, Law pedagogy, cooperation, & Deontic acts (`708, 722, 733..736, 740`)
  spiritGraceGift : GraceGift
  unaidedLawLife : SupernaturalLife
  spiritGivenLife : SupernaturalLife
  lawPedagogueConscience : ConscienceJudgment
  spiritWalkFreedom : HumanFreedom
  marianCooperation : GraceFreeWillCooperation
  spiritFruitCooperation : GraceFreeWillCooperation
  sinfulTransgressionAct : MoralAct
  spiritCharityWalkAct : MoralAct
  sinGrievingSpiritAct : MoralAct
  -- Verified structural & pastoral anchors
  clusterNodes : List ParagraphNode
  r4Anchors : List PastoralAnchor
  lpaAnchors : List LiturgicalPrayerAnchor
  typoAnchors : List TypologicalPrefiguration
  pa707Anchor : PastoralAnchor
  -- Multi-element typed carriers (`684, 685, 705`)
  OrderCarrier : Type
  immanentOrder : OrderCarrier
  economicOrder : OrderCarrier
  ordersDistinct : immanentOrder ≠ economicOrder
  orderKindOf : OrderCarrier → PneumatologicalOrder
  PedagogyStageCarrier : Type
  otStage : PedagogyStageCarrier
  ntStage : PedagogyStageCarrier
  pentecostalStage : PedagogyStageCarrier
  pedagogyStagesDistinct : otStage ≠ ntStage ∧ ntStage ≠ pentecostalStage ∧ otStage ≠ pentecostalStage
  stageKindOf : PedagogyStageCarrier → TrinitarianPedagogyStage
  ImagoStateCarrier : Type
  woundedImagoState : ImagoStateCarrier
  restoredImagoState : ImagoStateCarrier
  imagoStatesDistinct : woundedImagoState ≠ restoredImagoState
  imagoKindOf : ImagoStateCarrier → AnthropologicalImagoStatus
  -- Enum-indexed active predicates
  condescensionRealized : DivineCondescensionStage → Prop
  locusKnown : PneumaticRecognitionLocus → Prop
  titleProfessed : PneumaticDivineTitle → Prop
  symbolSignified : PneumaticSymbolKind → Prop
  pentecostEffectActive : PentecostalEconomyEffect → Prop
  fruitActive : FruitOfSpiritVirtue → Prop
  worshippedAndGlorified : trinity.DivineHypostasis → Prop
  symbolFigureHonored : PastoralSymbolFigure → Prop
  otStagePrepared : OldCovenantPreparationStage → Prop
  marianFacetWitnessed : MarianEconomyWitnessFacet → Prop
  -- I. Chapter 3 Introduction (`CCC 683..686`, outside `B24.bodyIds`)
  /-- @provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY -/
  knowledgeOfChristOnlyInSpirit : Prop
  spiritTouchesHeartFirstToKindleFaith : Prop
  baptismCommunicatesTrinitarianLifeFromFatherThroughSon : Prop
  trinitarianKnowledgeOrderSpiritToSonToFather : Prop
  /-- @provenance ccc_id=684 span=0..974 register=R1_ONTOLOGY -/
  spiritAwakensFaithAndEternalLifeFirst : Prop
  spiritRevealedLastInDivineCondescension : Prop
  /-- @provenance ccc_id=685 span=0..410 register=R1_ONTOLOGY -/
  spiritConsubstantialCoWorshippedGlorified : Prop
  article8FocusesOnEconomicMission : Prop
  /-- @provenance ccc_id=686 span=0..537 register=R1_ONTOLOGY -/
  spiritCoWorksFromCreationToConsummation : Prop
  revealedAndWelcomedAsPersonInEndTimes : Prop
  embodyingChristsWorkAsChurchAndResurrection : Prop
  -- II. God's Spirit in Church, Joint Mission, Name, Titles, & Symbols (`687..695, 698..699`)
  /-- @provenance ccc_id=687 span=0..713 register=R1_ONTOLOGY -/
  spiritComprehendsGodDepths : Prop
  selfEffacementRevealsWordNotSelf : Prop
  worldCannotSeeWhileBelieversKnowIndwelling : Prop
  /-- @provenance ccc_id=688 span=0..673 register=R1_ONTOLOGY -/
  churchApostolicCommunionIsPlaceToKnowSpirit : Prop
  /-- @provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY -/
  spiritOfSonConsubstantialAndInseparableInTrinityAndGift : Prop
  personsDistinctInJointInseparableMission : Prop
  sonVisibleImageSpiritInvisibleRevealer : Prop
  /-- @provenance ccc_id=690 span=0..1184 register=R1_ONTOLOGY -/
  jesusAnointedWithSpiritFromIncarnation : Prop
  glorifiedChristSendsSpiritSharingGlory : Prop
  adoptedChildrenUnitedToChristInBody : Prop
  noGapBetweenSonAndSpiritContact : Prop
  /-- @provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY -/
  holySpiritProperNameProfessedInBaptism : Prop
  ruahBreathWindSignifiesTranscendentNewness : Prop
  jointTermsRemoveEquivocationWithCreaturelySpirit : Prop
  /-- @provenance ccc_id=692 span=0..294 register=R1_ONTOLOGY -/
  paracleteConsolerTitleWithJesusFirstConsoler : Prop
  spiritOfTruthTitle : Prop
  /-- @provenance ccc_id=693 span=0..318 register=R1_ONTOLOGY -/
  apostolicPaulineAndPetrineSpiritTitles : Prop
  /-- @provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL -/
  baptismalWaterAfterEpiclesisEfficaciousSign : Prop
  baptizedAndGivenToDrinkOfOneSpirit : Prop
  spiritLivingWaterFromCrucifiedChristToEternalLife : Prop
  /-- @provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY -/
  anointingSynonymAndConfirmationChrismation : Prop
  jesusHumanityWhollyAnointedFromConceptionToResurrection : Prop
  uniqueMessiahAnointingSurpassingOldCovenantKings : Prop
  victoriousChristPoursSpiritBuildingWholeChrist : Prop
  /-- @provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL -/
  fathersSealOnChristAndBelievers : Prop
  sphragisSignifiesIndelibleUnrepeatableCharacter : Prop
  /-- @provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL -/
  jesusAndApostlesImpartSpiritByLayingOnHands : Prop
  churchPreservesLayingHandsInSacramentalEpicleses : Prop
  -- III. Creation, Image/Likeness, Law Pedagogy, & Marian Fullness (`703..705, 708, 722..723`)
  /-- @provenance ccc_id=703 span=0..330 register=R1_ONTOLOGY -/
  wordAndBreathOriginOfAllCreatures : Prop
  consubstantialSpiritRulesSanctifiesPreservesCreation : Prop
  /-- @provenance ccc_id=704 span=0..204 register=R1_ONTOLOGY -/
  twoHandsSonAndSpiritFashionedManAndImpressedForm : Prop
  /-- @provenance ccc_id=705 span=0..392 register=R1_ONTOLOGY -/
  sinDisfiguredImageAndDeprivedOfLikeness : Prop
  abrahamicPromiseInauguratesLikenessRestoration : Prop
  sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit : Prop
  /-- @provenance ccc_id=708 span=0..357 register=R3_DEONTIC -/
  mosaicLawGivenAsPedagogueToChrist : Prop
  lawAlonePowerlessToSaveWithoutDivineLikeness : Prop
  lawAwakensSinAwarenessAndLongingForSpirit : Prop
  /-- @provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY -/
  maryPreparedBySheerGraceConceivedWithoutSin : Prop
  daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon : Prop
  /-- @provenance ccc_id=723 span=0..238 register=R1_ONTOLOGY -/
  virginConceivesAndBearsSonBySpiritPowerAndFaith : Prop
  -- IV. Paschal Glorification, Pentecost, Charity, & Ecclesial Sacrament (`727..740`)
  /-- @provenance ccc_id=727 span=0..491 register=R1_ONTOLOGY -/
  christWholeWorkIsJointMissionOfSonAndSpirit : Prop
  /-- @provenance ccc_id=728 span=0..538 register=R1_ONTOLOGY -/
  spiritAlludedGraduallyBeforePaschalGlorification : Prop
  spiritTaughtOpenlyForPrayerAndWitness : Prop
  /-- @provenance ccc_id=729 span=0..748 register=R1_ONTOLOGY -/
  glorificationFulfillsFathersPromiseSendingParaclete : Prop
  spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist : Prop
  /-- @provenance ccc_id=730 span=0..410 register=R1_ONTOLOGY -/
  paschalDeathAndResurrectionImmediatelyBreathesSpirit : Prop
  jointMissionBecomesMissionOfChurch : Prop
  /-- @provenance ccc_id=731 span=0..269 register=R1_ONTOLOGY -/
  pentecostFulfillsPassoverWithPersonalAbundantOutpouring : Prop
  /-- @provenance ccc_id=732 span=0..569 register=R1_ONTOLOGY -/
  pentecostRevealsFullTrinityAndInauguratesLastDays : Prop
  kingdomInheritedNotConsummatedSharedInFaith : Prop
  byzantinePentecostDoxologyTrueLightTrinity : Prop
  /-- @provenance ccc_id=733 span=0..159 register=R1_ONTOLOGY -/
  godIsLoveFirstGiftPouredIntoHeartsBySpirit : Prop
  /-- @provenance ccc_id=734 span=0..231 register=R1_ONTOLOGY -/
  firstEffectForgivenessOfSinsRestoresLikenessToBaptized : Prop
  /-- @provenance ccc_id=735 span=0..294 register=R1_ONTOLOGY -/
  pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife : Prop
  /-- @provenance ccc_id=736 span=0..577 register=R1_ONTOLOGY -/
  childrenBearFruitOfSpiritViaSelfRenunciation : Prop
  spiritRestoresParadiseAdoptsFilialSharesGlory : Prop
  /-- @provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY -/
  jointMissionCompletedInChurchBodyAndSpiritTemple : Prop
  spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist : Prop
  /-- @provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY -/
  churchIsSacramentNotAdditionToTrinitarianMission : Prop
  undividedSpiritBlendsManyIntoOneBodyUnity : Prop
  /-- @provenance ccc_id=739 span=0..509 register=R1_ONTOLOGY -/
  headPoursSpiritThroughSacramentsToMembers : Prop
  /-- @provenance ccc_id=740 span=0..191 register=R1_ONTOLOGY -/
  sacramentalMightyWorksBearFruitInMoralLife : Prop
  -- V. Pastoral Secondary Contexts (`24 R4_PASTORAL` paragraphs `696..741`)
  /-- @provenance ccc_id=696 span=0..971 register=R4_PASTORAL -/
  fireTransformingCarmelPentecost : Prop
  /-- @provenance ccc_id=697 span=0..944 register=R4_PASTORAL -/
  cloudAndLightTheophanies : Prop
  /-- @provenance ccc_id=700 span=0..412 register=R4_PASTORAL -/
  fingerWritingHeartsVeniCreator : Prop
  /-- @provenance ccc_id=701 span=0..601 register=R4_PASTORAL -/
  doveBaptismAndEucharisticColumbarium : Prop
  /-- @provenance ccc_id=702 span=0..889 register=R4_PASTORAL -/
  hiddenJointMissionAndPropheticScripture : Prop
  /-- @provenance ccc_id=706 span=0..515 register=R4_PASTORAL -/
  abrahamicPromiseAndInheritanceGuarantee : Prop
  /-- @provenance ccc_id=707 span=0..387 register=R4_PASTORAL -/
  theophaniesRevealingAndConcealingWord : Prop
  /-- @provenance ccc_id=709 span=0..509 register=R4_PASTORAL -/
  davidicPromiseSpiritKingdomForPoor : Prop
  /-- @provenance ccc_id=710 span=0..500 register=R4_PASTORAL -/
  exilePurificationAndRemnantChurch : Prop
  /-- @provenance ccc_id=711 span=0..500 register=R4_PASTORAL -/
  convergingMessiahAndNewSpiritLines : Prop
  /-- @provenance ccc_id=712 span=0..466 register=R4_PASTORAL -/
  jesseShootSevenfoldGifts : Prop
  /-- @provenance ccc_id=713 span=0..337 register=R4_PASTORAL -/
  servantSongSelfGivingSpirit : Prop
  /-- @provenance ccc_id=714 span=0..408 register=R4_PASTORAL -/
  isaiah61MessianicAnointing : Prop
  /-- @provenance ccc_id=715 span=0..545 register=R4_PASTORAL -/
  endTimeNewHeartNewLawOracle : Prop
  /-- @provenance ccc_id=716 span=0..472 register=R4_PASTORAL -/
  anawimPoorPreparedInPsalms : Prop
  /-- @provenance ccc_id=717 span=0..274 register=R4_PASTORAL -/
  johnFilledInWombAtVisitation : Prop
  /-- @provenance ccc_id=718 span=0..230 register=R4_PASTORAL -/
  johnElijahFireForerunner : Prop
  /-- @provenance ccc_id=719 span=0..674 register=R4_PASTORAL -/
  johnProphetCycleConclusionLambWitness : Prop
  /-- @provenance ccc_id=720 span=0..245 register=R4_PASTORAL -/
  johnBaptismPrefiguringWaterSpiritNewBirth : Prop
  /-- @provenance ccc_id=721 span=0..594 register=R4_PASTORAL -/
  marySeatOfWisdomDwellingPlace : Prop
  /-- @provenance ccc_id=724 span=0..319 register=R4_PASTORAL -/
  maryBurningBushDefinitiveTheophany : Prop
  /-- @provenance ccc_id=725 span=0..262 register=R4_PASTORAL -/
  maryGathersHumbleFirstFruits : Prop
  /-- @provenance ccc_id=726 span=0..361 register=R4_PASTORAL -/
  maryNewEveUpperRoomPentecostPrayer : Prop
  /-- @provenance ccc_id=741 span=0..256 register=R4_PASTORAL -/
  spiritMasterOfPrayerIntercedingWeakness : Prop
  -- VI. Unassumed *In Brief* Bridge Targets (`IP-1460 .. IP-1465`)
  /-- @provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY -/
  gal46CausalSonshipAndAbbaCry : Prop
  /-- @provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY -/
  beginningToEndEverySonSendingJointlySendsSpirit : Prop
  /-- @provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY -/
  otPreparationsCompletedInMaryAndEmmanuelMt1_23 : Prop
  /-- @provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY -/
  consecratedAsMessiahAtIncarnationPs2 : Prop
  /-- @provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY -/
  constitutedLordAndChristActs2_36OnApostlesAndChurch : Prop
  /-- @provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY -/
  churchHerselfSacramentBuildingAnimatingSanctifying : Prop

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
@provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL
@provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
@provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Canonical Body doctrine for `P1_23_HolySpirit` (`CCC 683..741`), binding all
Kernel carriers, all `35` substantive `R1..R3` Body nodes, and all `24`
`R4_PASTORAL` structural/liturgical/typological anchors while excluding
`IP-1460 .. IP-1465` bridge targets.
-/
structure CanonicalHolySpiritBody (M : CanonicalHolySpiritModel) : Prop where
  nodesMatchStructure : M.clusterNodes = adjHolySpiritNodes
  kernelCoherence :
    M.christology.trinity = M.trinity ∧
    M.christology.isCanonical = true ∧
    M.creationGoodness.primaryCause = M.primaryCausality ∧
    M.creationGoodness.isCanonical = true ∧
    M.humanComposition.isCanonical = true ∧
    M.originalSin.isCanonical = true ∧
    M.ecclesial.isCanonical = true ∧
    M.eschatology.isCanonical = true ∧
    M.spiritGivenLife.grace = M.spiritGraceGift ∧
    M.spiritFruitCooperation.grace = M.spiritGraceGift ∧
    M.spiritFruitCooperation.freedom = M.spiritWalkFreedom
  /--
  @provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
  @provenance ccc_id=686 span=0..537 register=R1_ONTOLOGY
  -/
  chapter3Intro683_686 :
    M.knowledgeOfChristOnlyInSpirit ∧
    M.spiritTouchesHeartFirstToKindleFaith ∧
    M.baptismCommunicatesTrinitarianLifeFromFatherThroughSon ∧
    M.trinitarianKnowledgeOrderSpiritToSonToFather ∧
    M.spiritGivenLife.isActive = true ∧
    M.spiritGivenLife.grace.indwellingTrinity = true ∧
    M.spiritGivenLife.faith = true ∧
    M.spiritGivenLife.adoptedFilialStatus = true ∧
    M.baptismWaterCfg.sacrament = .baptism ∧
    M.baptismWaterCfg.form.trinitarianInvocation = true ∧
    M.baptismWaterCfg.isValid = true ∧
    M.baptismWaterCfg.isLicit = true ∧
    M.baptismWaterCfg.isFruitful = true ∧
    M.spiritAwakensFaithAndEternalLifeFirst ∧
    M.spiritRevealedLastInDivineCondescension ∧
    M.stageKindOf M.otStage = .oldTestamentFatherProclaimed ∧
    M.stageKindOf M.ntStage = .newTestamentSonRevealed ∧
    M.stageKindOf M.pentecostalStage = .pentecostalSpiritIndwelling ∧
    (∀ s : DivineCondescensionStage, M.condescensionRealized s) ∧
    M.spiritConsubstantialCoWorshippedGlorified ∧
    M.article8FocusesOnEconomicMission ∧
    M.orderKindOf M.immanentOrder = .immanentTheologia ∧
    M.orderKindOf M.economicOrder = .salvationOikonomia ∧
    M.trinity.ousiaOf M.trinity.holySpirit = M.trinity.godOusia ∧
    M.trinity.personalPropriety M.trinity.holySpirit = .passiveSpiration ∧
    M.worshippedAndGlorified M.trinity.father ∧
    M.worshippedAndGlorified M.trinity.son ∧
    M.worshippedAndGlorified M.trinity.holySpirit ∧
    M.spiritCoWorksFromCreationToConsummation ∧
    M.revealedAndWelcomedAsPersonInEndTimes ∧
    M.embodyingChristsWorkAsChurchAndResurrection ∧
    M.trinity.actsAdExtra M.trinity.father M.jointMissionOp ∧
    M.trinity.actsAdExtra M.trinity.son M.jointMissionOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.jointMissionOp
  /--
  @provenance ccc_id=687 span=0..713 register=R1_ONTOLOGY
  @provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY
  @provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
  @provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL
  @provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL
  -/
  identityTitlesAndSymbols687_699 :
    M.spiritComprehendsGodDepths ∧
    M.selfEffacementRevealsWordNotSelf ∧
    M.worldCannotSeeWhileBelieversKnowIndwelling ∧
    M.churchApostolicCommunionIsPlaceToKnowSpirit ∧
    (∀ l : PneumaticRecognitionLocus, M.locusKnown l) ∧
    M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift ∧
    M.personsDistinctInJointInseparableMission ∧
    M.sonVisibleImageSpiritInvisibleRevealer ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit ∧
    M.jesusAnointedWithSpiritFromIncarnation ∧
    M.glorifiedChristSendsSpiritSharingGlory ∧
    M.adoptedChildrenUnitedToChristInBody ∧
    M.noGapBetweenSonAndSpiritContact ∧
    M.holySpiritProperNameProfessedInBaptism ∧
    M.ruahBreathWindSignifiesTranscendentNewness ∧
    M.jointTermsRemoveEquivocationWithCreaturelySpirit ∧
    M.analogical.isCreator M.divineSpiritEntity ∧
    M.analogical.isCreature M.createdWindEntity ∧
    M.analogical.analogicallyGood M.divineSpiritEntity ∧
    M.ruahBridge.creator = M.creatorProfile ∧
    M.ruahBridge.creature = M.creatureProfile ∧
    M.ruahBridge.divineAttributionValid = true ∧
    M.paracleteConsolerTitleWithJesusFirstConsoler ∧
    M.spiritOfTruthTitle ∧
    M.apostolicPaulineAndPetrineSpiritTitles ∧
    (∀ t : PneumaticDivineTitle, M.titleProfessed t) ∧
    M.baptismalWaterAfterEpiclesisEfficaciousSign ∧
    M.baptizedAndGivenToDrinkOfOneSpirit ∧
    M.spiritLivingWaterFromCrucifiedChristToEternalLife ∧
    M.baptismWaterCfg.matter.isProperMatter = true ∧
    M.baptismWaterCfg.intention.isSufficient = true ∧
    M.anointingSynonymAndConfirmationChrismation ∧
    M.jesusHumanityWhollyAnointedFromConceptionToResurrection ∧
    M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
    M.victoriousChristPoursSpiritBuildingWholeChrist ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.christology.humanSpec.assumedRationalSoul = true ∧
    M.confirmationChrismCfg.sacrament = .confirmation ∧
    M.confirmationChrismCfg.matter.isProperMatter = true ∧
    M.confirmationChrismCfg.intention.isSufficient = true ∧
    M.confirmationChrismCfg.isValid = true ∧
    M.confirmationChrismCfg.isLicit = true ∧
    M.confirmationChrismCfg.isFruitful = true ∧
    M.fathersSealOnChristAndBelievers ∧
    M.sphragisSignifiesIndelibleUnrepeatableCharacter ∧
    M.baptismWaterCfg.sacrament.hasCharacter = true ∧
    M.confirmationChrismCfg.sacrament.hasCharacter = true ∧
    M.holyOrdersSealCfg.sacrament = .holyOrders ∧
    M.holyOrdersSealCfg.matter.isProperMatter = true ∧
    M.holyOrdersSealCfg.intention.isSufficient = true ∧
    M.holyOrdersSealCfg.isValid = true ∧
    M.holyOrdersSealCfg.isLicit = true ∧
    M.holyOrdersSealCfg.isFruitful = true ∧
    M.holyOrdersSealCfg.sacrament.hasCharacter = true ∧
    M.jesusAndApostlesImpartSpiritByLayingOnHands ∧
    M.churchPreservesLayingHandsInSacramentalEpicleses ∧
    (∀ s : PneumaticSymbolKind, M.symbolSignified s)
  /--
  @provenance ccc_id=703 span=0..330 register=R1_ONTOLOGY
  @provenance ccc_id=705 span=0..392 register=R1_ONTOLOGY
  @provenance ccc_id=708 span=0..357 register=R3_DEONTIC
  @provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
  @provenance ccc_id=723 span=0..238 register=R1_ONTOLOGY
  -/
  creationImageLawAndMary703_723 :
    M.wordAndBreathOriginOfAllCreatures ∧
    M.consubstantialSpiritRulesSanctifiesPreservesCreation ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true ∧
    M.creatorProfile.isEternal = true ∧
    M.primaryCausality.exNihilo = true ∧
    M.primaryCausality.sustainsInBeing = true ∧
    M.trinity.ousiaOf M.trinity.holySpirit = M.trinity.ousiaOf M.trinity.father ∧
    M.twoHandsSonAndSpiritFashionedManAndImpressedForm ∧
    M.humanComposition.bodyIsGood = true ∧
    M.sinDisfiguredImageAndDeprivedOfLikeness ∧
    M.abrahamicPromiseInauguratesLikenessRestoration ∧
    M.sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit ∧
    M.originalSin.deprivedOfOriginalHolinessAndJustice = true ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.imagoKindOf M.woundedImagoState = .sinWoundedImageLostLikeness ∧
    M.imagoKindOf M.restoredImagoState = .restoredLikenessInSpirit ∧
    M.mosaicLawGivenAsPedagogueToChrist ∧
    M.lawAlonePowerlessToSaveWithoutDivineLikeness ∧
    M.lawAwakensSinAwarenessAndLongingForSpirit ∧
    M.lawPedagogueConscience.attunedToObjectiveOrder = true ∧
    M.lawPedagogueConscience.followsJudgmentInGoodFaith = true ∧
    M.unaidedLawLife.grace.sanctifyingGrace = false ∧
    M.unaidedLawLife.grace.gratuitouslyGiven = false ∧
    M.unaidedLawLife.adoptedFilialStatus = false ∧
    M.sinfulTransgressionAct.isDeliberate = true ∧
    M.sinfulTransgressionAct.object.isIntrinsicallyDisordered = true ∧
    M.sinfulTransgressionAct.evaluateObjective = .morallyEvil ∧
    M.maryPreparedBySheerGraceConceivedWithoutSin ∧
    M.daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon ∧
    M.christology.humanSpec.likeUsExceptSin = true ∧
    M.marianCooperation.isAuthenticMerit = true ∧
    M.marianCooperation.grace.gratuitouslyGiven = true ∧
    M.marianCooperation.freedom.freeConsent = true ∧
    M.virginConceivesAndBearsSonBySpiritPowerAndFaith
  /--
  @provenance ccc_id=727 span=0..491 register=R1_ONTOLOGY
  @provenance ccc_id=732 span=0..569 register=R1_ONTOLOGY
  @provenance ccc_id=735 span=0..294 register=R1_ONTOLOGY
  @provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY
  @provenance ccc_id=740 span=0..191 register=R1_ONTOLOGY
  -/
  paschalPentecostAndChurch727_740 :
    M.christWholeWorkIsJointMissionOfSonAndSpirit ∧
    M.spiritAlludedGraduallyBeforePaschalGlorification ∧
    M.spiritTaughtOpenlyForPrayerAndWitness ∧
    M.glorificationFulfillsFathersPromiseSendingParaclete ∧
    M.spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist ∧
    M.paschalDeathAndResurrectionImmediatelyBreathesSpirit ∧
    M.jointMissionBecomesMissionOfChurch ∧
    M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring ∧
    M.pentecostRevealsFullTrinityAndInauguratesLastDays ∧
    M.kingdomInheritedNotConsummatedSharedInFaith ∧
    M.byzantinePentecostDoxologyTrueLightTrinity ∧
    adjNode732.secondaryRegisters = [.R4_PASTORAL] ∧
    adjNode732.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
    M.godIsLoveFirstGiftPouredIntoHeartsBySpirit ∧
    M.spiritGraceGift.gratuitouslyGiven = true ∧
    M.spiritGraceGift.indwellingTrinity = true ∧
    M.spiritGivenLife.charity = true ∧
    M.firstEffectForgivenessOfSinsRestoresLikenessToBaptized ∧
    M.pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife ∧
    M.spiritCharityWalkAct.isDeliberate = true ∧
    M.spiritCharityWalkAct.isIntegralGood = true ∧
    M.spiritCharityWalkAct.evaluateObjective = .morallyGood ∧
    M.childrenBearFruitOfSpiritViaSelfRenunciation ∧
    (∀ f : FruitOfSpiritVirtue, M.fruitActive f) ∧
    M.spiritRestoresParadiseAdoptsFilialSharesGlory ∧
    M.spiritWalkFreedom.isAuthenticExercise = true ∧
    M.spiritFruitCooperation.isAuthenticMerit = true ∧
    M.sinGrievingSpiritAct.isDeliberate = true ∧
    M.sinGrievingSpiritAct.object.isIntrinsicallyDisordered = true ∧
    M.jointMissionCompletedInChurchBodyAndSpiritTemple ∧
    M.spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.eucharistSupremeCfg.sacrament = .eucharist ∧
    M.eucharistSupremeCfg.sacrament.hasCharacter = false ∧
    M.eucharistSupremeCfg.isValid = true ∧
    M.eucharistSupremeCfg.isLicit = true ∧
    M.eucharistSupremeCfg.isFruitful = true ∧
    M.churchIsSacramentNotAdditionToTrinitarianMission ∧
    M.undividedSpiritBlendsManyIntoOneBodyUnity ∧
    M.analogical.isCreator M.divineSpiritEntity ∧
    M.analogical.isCreature M.believerMemberEntity ∧
    M.ecclesial.marks.isOne = true ∧
    M.headPoursSpiritThroughSacramentsToMembers ∧
    M.sacramentalMightyWorksBearFruitInMoralLife ∧
    (∀ e : PentecostalEconomyEffect, M.pentecostEffectActive e)
  /--
  @provenance ccc_id=696 span=0..971 register=R4_PASTORAL
  @provenance ccc_id=707 span=0..387 register=R4_PASTORAL
  @provenance ccc_id=721 span=0..594 register=R4_PASTORAL
  @provenance ccc_id=741 span=0..256 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.r4Anchors.length = 24 ∧
    M.r4Anchors.map (·.node.cccId) = adjExpectedR4Ids ∧
    (M.r4Anchors.map (·.node.cccId)).Nodup ∧
    M.r4Anchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node &&
      !a.node.isInBrief &&
      (a.node.summarizedByInBriefIds == inBriefBlock_24.inBriefIds)) = true ∧
    M.lpaAnchors.length = 23 ∧
    (∀ l ∈ M.lpaAnchors, l.disposesToOpenReception = true) ∧
    M.pa707Anchor.node.cccId = 707 ∧
    M.pa707Anchor.node.footnotes = [] ∧
    M.typoAnchors.length = 8 ∧
    M.typoAnchors.all (fun t => !t.fulfillmentCccIds.isEmpty && t.fulfillmentCccIds.all validParagraphId) = true ∧
    (∀ sf : PastoralSymbolFigure, M.symbolFigureHonored sf) ∧
    (∀ st : OldCovenantPreparationStage, M.otStagePrepared st) ∧
    (∀ mf : MarianEconomyWitnessFacet, M.marianFacetWitnessed mf) ∧
    M.fireTransformingCarmelPentecost ∧
    M.cloudAndLightTheophanies ∧
    M.fingerWritingHeartsVeniCreator ∧
    M.doveBaptismAndEucharisticColumbarium ∧
    M.hiddenJointMissionAndPropheticScripture ∧
    M.abrahamicPromiseAndInheritanceGuarantee ∧
    M.theophaniesRevealingAndConcealingWord ∧
    M.davidicPromiseSpiritKingdomForPoor ∧
    M.exilePurificationAndRemnantChurch ∧
    M.convergingMessiahAndNewSpiritLines ∧
    M.jesseShootSevenfoldGifts ∧
    M.servantSongSelfGivingSpirit ∧
    M.isaiah61MessianicAnointing ∧
    M.endTimeNewHeartNewLawOracle ∧
    M.anawimPoorPreparedInPsalms ∧
    M.johnFilledInWombAtVisitation ∧
    M.johnElijahFireForerunner ∧
    M.johnProphetCycleConclusionLambWitness ∧
    M.johnBaptismPrefiguringWaterSpiritNewBirth ∧
    M.marySeatOfWisdomDwellingPlace ∧
    M.maryBurningBushDefinitiveTheophany ∧
    M.maryGathersHumbleFirstFruits ∧
    M.maryNewEveUpperRoomPentecostPrayer ∧
    M.spiritMasterOfPrayerIntercedingWeakness

/-! ### Locked *In Brief* Target Predicates (`CCC 742..747`) -/

/-- @provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY -/
def InBrief742 (M : CanonicalHolySpiritModel) : Prop :=
  M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift ∧
  M.spiritGivenLife.adoptedFilialStatus = true ∧
  M.spiritGivenLife.grace.indwellingTrinity = true ∧
  M.titleProfessed .spiritOfAdoption ∧
  M.adoptedChildrenUnitedToChristInBody ∧
  M.spiritRestoresParadiseAdoptsFilialSharesGlory ∧
  M.gal46CausalSonshipAndAbbaCry

/-- @provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY -/
def InBrief743 (M : CanonicalHolySpiritModel) : Prop :=
  M.trinity.actsAdExtra M.trinity.son M.jointMissionOp ∧
  M.trinity.actsAdExtra M.trinity.holySpirit M.jointMissionOp ∧
  M.personsDistinctInJointInseparableMission ∧
  M.sonVisibleImageSpiritInvisibleRevealer ∧
  M.christWholeWorkIsJointMissionOfSonAndSpirit ∧
  M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
  M.pentecostEffectActive .lastDaysChurchTimeOpened ∧
  M.beginningToEndEverySonSendingJointlySendsSpirit

/-- @provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY -/
def InBrief744 (M : CanonicalHolySpiritModel) : Prop :=
  M.marianFacetWitnessed .liturgicalSeatOfWisdomMasterwork ∧
  M.maryPreparedBySheerGraceConceivedWithoutSin ∧
  M.marianCooperation.isAuthenticMerit = true ∧
  M.virginConceivesAndBearsSonBySpiritPowerAndFaith ∧
  M.christology.humanSpec.trueCorporealFlesh = true ∧
  M.otStagePrepared .humblePoorSpiritAchievementInPsalms ∧
  M.otPreparationsCompletedInMaryAndEmmanuelMt1_23

/-- @provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY -/
def InBrief745 (M : CanonicalHolySpiritModel) : Prop :=
  M.christology.isCanonical = true ∧
  M.christology.humanSpec.trueCorporealFlesh = true ∧
  M.jesusAnointedWithSpiritFromIncarnation ∧
  M.jesusHumanityWhollyAnointedFromConceptionToResurrection ∧
  M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
  M.christWholeWorkIsJointMissionOfSonAndSpirit ∧
  M.consecratedAsMessiahAtIncarnationPs2

/-- @provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY -/
def InBrief746 (M : CanonicalHolySpiritModel) : Prop :=
  M.glorifiedChristSendsSpiritSharingGlory ∧
  M.christology.humanSpec.trueCorporealFlesh = true ∧
  M.victoriousChristPoursSpiritBuildingWholeChrist ∧
  M.paschalDeathAndResurrectionImmediatelyBreathesSpirit ∧
  M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring ∧
  M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
  M.headPoursSpiritThroughSacramentsToMembers ∧
  M.constitutedLordAndChristActs2_36OnApostlesAndChurch

/-- @provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY -/
def InBrief747 (M : CanonicalHolySpiritModel) : Prop :=
  M.headPoursSpiritThroughSacramentsToMembers ∧
  M.locusKnown .charismsAndMinistries ∧
  M.churchApostolicCommunionIsPlaceToKnowSpirit ∧
  M.eucharistSupremeCfg.isFruitful = true ∧
  M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
  M.jointMissionCompletedInChurchBodyAndSpiritTemple ∧
  M.churchIsSacramentNotAdditionToTrinitarianMission ∧
  M.pentecostEffectActive .oneUndividedBodyMissionSacrament ∧
  M.churchHerselfSacramentBuildingAnimatingSanctifying

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY
@provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_24` / `B24`: `CCC 742..747`).
-/
structure HolySpiritInBriefPredicates (M : CanonicalHolySpiritModel) : Prop where
  ib742 : InBrief742 M
  ib743 : InBrief743 M
  ib744 : InBrief744 M
  ib745 : InBrief745 M
  ib746 : InBrief746 M
  ib747 : InBrief747 M

/-! ## Section 3: Adjudicated Coherence Theorems (Trinitarian, Sacramental, Creation/Deontic) -/

/--
@provenance ccc_id=684 span=0..974 register=R1_ONTOLOGY
@provenance ccc_id=685 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY
Adjudicated Trinitarian anti-collapse, analogical *ruah* purification,
and Chalcedonian anointing theorem unifying both tracks.
-/
theorem adjudicated_holySpirit_trinitarian_and_analogical_coherence
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    ¬ (∀ x y : M.trinity.DivineHypostasis, x = y) ∧
    M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit ∧
    (∀ x, ¬ M.trinity.generates x x) ∧
    M.orderKindOf M.immanentOrder ≠ M.orderKindOf M.economicOrder ∧
    M.stageKindOf M.otStage ≠ M.stageKindOf M.ntStage ∧
    M.stageKindOf M.ntStage ≠ M.stageKindOf M.pentecostalStage ∧
    M.divineSpiritEntity ≠ M.createdWindEntity ∧
    M.divineSpiritEntity ≠ M.believerMemberEntity ∧
    ¬ (∀ x : M.analogical.Entity,
        M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
    M.christology.divineNature ≠ M.christology.humanNature ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son := by
  have hc3 := hBody.chapter3Intro683_686
  have hid := hBody.identityTitlesAndSymbols687_699
  have hpp := hBody.paschalPentecostAndChurch727_740
  have hcons := ousia_identity_does_not_collapse_hypostases M.trinity
  have hnoc := no_hypostasis_one_element_collapse M.trinity
  have hgen := generation_irreflexive_and_asymmetric M.trinity
  have hord : M.orderKindOf M.immanentOrder ≠ M.orderKindOf M.economicOrder := by
    rcases hc3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩
    rw [h1, h2]
    intro heq
    cases heq
  have hst12 : M.stageKindOf M.otStage ≠ M.stageKindOf M.ntStage ∧
      M.stageKindOf M.ntStage ≠ M.stageKindOf M.pentecostalStage := by
    rcases hc3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; intro heq; cases heq
    · rw [h2, h3]; intro heq; cases heq
  have hanaWind : M.divineSpiritEntity ≠ M.createdWindEntity :=
    analogical_separates_creator_and_creature M.analogical
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hanaMem : M.divineSpiritEntity ≠ M.believerMemberEntity :=
    analogical_separates_creator_and_creature M.analogical
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hblk : ¬ (∀ x : M.analogical.Entity,
      M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) :=
    analogical_blocks_univocal_leak M.analogical
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhyp := hypostaticUnion_distinct_natures_one_person M.christology
  exact ⟨hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2.1, hcons.2.2.2.2, hnoc,
    M.trinity.onePrincipleSpiration, hgen.1, hord, hst12.1, hst12.2,
    hanaWind, hanaMem, hblk, hhyp.1, hhyp.2.2⟩

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=694 span=0..577 register=R2_SACRAMENTAL
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=698 span=0..427 register=R2_SACRAMENTAL
@provenance ccc_id=699 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY
Sacramental *sphragis* boundary, anti-Donatist *ex opere operato* invariance,
and *subsistit in* ecclesial communion theorem.
-/
theorem adjudicated_holySpirit_sacramental_and_ecclesial_coherence
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) (g : Bool) :
    ((evaluateSacrament M.baptismWaterCfg).character.indelible = true ∧
     (evaluateSacrament M.confirmationChrismCfg).character.indelible = true ∧
     (evaluateSacrament M.holyOrdersSealCfg).character.indelible = true ∧
     (evaluateSacrament M.eucharistSupremeCfg).character.imprintsCharacter = false) ∧
    (({ M.baptismWaterCfg with minister := { M.baptismWaterCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.confirmationChrismCfg with minister := { M.confirmationChrismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.holyOrdersSealCfg with minister := { M.holyOrdersSealCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.eucharistSupremeCfg with minister := { M.eucharistSupremeCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    (M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     M.ecclesial.marks.allFourHold = true ∧
     M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
     ¬ (∀ c : M.ecclesial.Community,
        M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c)) := by
  have hbapSac := hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.1
  have hbapVal := hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.1
  have hid := hBody.identityTitlesAndSymbols687_699
  rcases hid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hconSac, _, _, hconVal, _, _, _, _, _, _, hordSac, _, _, hordVal, _, _, hordChar, _⟩
  have hpp := hBody.paschalPentecostAndChurch727_740
  rcases hpp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hanim, heucSac, heucChar, heucVal, _⟩
  have hchBap := valid_baptism_imprints_indelible_nonrepeatable_character hbapSac hbapVal
  have hchCon : (evaluateSacrament M.confirmationChrismCfg).character.indelible = true := by
    simp [evaluateSacrament, hconVal, hconSac, SacramentKind.hasCharacter]
  have hchOrd : (evaluateSacrament M.holyOrdersSealCfg).character.indelible = true := by
    simp [evaluateSacrament, hordVal, hordSac, SacramentKind.hasCharacter]
  have hchEuc : (evaluateSacrament M.eucharistSupremeCfg).character.imprintsCharacter = false := by
    simp [evaluateSacrament, heucSac, SacramentKind.hasCharacter]
  have hvb := valid_independent_of_minister_holiness M.baptismWaterCfg g
  have hvc := valid_independent_of_minister_holiness M.confirmationChrismCfg g
  have hvo := valid_independent_of_minister_holiness M.holyOrdersSealCfg g
  have hve := valid_independent_of_minister_holiness M.eucharistSupremeCfg g
  rw [hbapVal] at hvb; rw [hconVal] at hvc; rw [hordVal] at hvo; rw [heucVal] at hve
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hBody.kernelCoherence.2.2.2.2.2.2.1
  have hmarks : M.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  exact ⟨⟨hchBap.2.1, hchCon, hchOrd, hchEuc⟩, ⟨hvb, hvc, hvo, hve⟩, ⟨hsub.2.2.2, hmarks, hanim, hrel.1⟩⟩

/--
@provenance ccc_id=703 span=0..330 register=R1_ONTOLOGY
@provenance ccc_id=705 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
@provenance ccc_id=735 span=0..294 register=R1_ONTOLOGY
@provenance ccc_id=736 span=0..577 register=R1_ONTOLOGY
Creation goodness, original-sin likeness deprivation, `R3_DEONTIC` Sinai Law
pedagogy vs. Spirit-enabled charity, and grace-freedom cooperation coherence.
-/
theorem adjudicated_holySpirit_creation_law_deontic_and_marian_coherence
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.creationGoodness.primaryCause.exNihilo = true ∧
    M.creationGoodness.everyCreatedNatureGood = true ∧
    M.originalSin.deprivedOfOriginalHolinessAndJustice = true ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.imagoKindOf M.woundedImagoState ≠ M.imagoKindOf M.restoredImagoState ∧
    M.unaidedLawLife.isActive = false ∧
    M.spiritGivenLife.isActive = true ∧
    M.sinfulTransgressionAct.evaluateObjective = .morallyEvil ∧
    M.sinfulTransgressionAct.isIntegralGood = false ∧
    M.spiritCharityWalkAct.evaluateObjective = .morallyGood ∧
    M.sinGrievingSpiritAct.evaluateObjective = .morallyEvil ∧
    M.sinGrievingSpiritAct.isIntegralGood = false ∧
    M.marianCooperation.grace.gratuitouslyGiven = true ∧
    M.marianCooperation.freedom.freeConsent = true ∧
    M.spiritFruitCooperation.grace.gratuitouslyGiven = true ∧
    M.spiritFruitCooperation.freedom.freeConsent = true := by
  have hk := hBody.kernelCoherence
  have hcg := creationGoodness_exNihilo_and_good M.creationGoodness hk.2.2.2.1
  have hpriv := originalSin_privation_preserves_nature_goodness M.originalSin hk.2.2.2.2.2.1
  have hcr := hBody.creationImageLawAndMary703_723
  rcases hcr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, him1, him2, _, _, _, _, _, hunaided, _, _, hsinDel, hsinDis, hsinEv, _, _, _, hmarAuth, _, _⟩
  have himNe : M.imagoKindOf M.woundedImagoState ≠ M.imagoKindOf M.restoredImagoState := by
    rw [him1, him2]; intro h; cases h
  have hUnAct : M.unaidedLawLife.isActive = false := by
    simp [SupernaturalLife.isActive, hunaided]
  have hsinRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.sinfulTransgressionAct hsinDis
  have hpp := hBody.paschalPentecostAndChurch727_740
  rcases hpp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharEv, _, _, _, _, hfrAuth, hgrievDel, hgrievDis, _⟩
  have hgrievEv := intrinsic_evil_object_never_good M.sinGrievingSpiritAct hgrievDel hgrievDis
  have hgrievRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.sinGrievingSpiritAct hgrievDis
  have hmar := authentic_merit_requires_grace_and_freedom M.marianCooperation hmarAuth
  have hfr := authentic_merit_requires_grace_and_freedom M.spiritFruitCooperation hfrAuth
  exact ⟨hcg.1, hcg.2.1, hpriv.1, hpriv.2.1, himNe, hUnAct,
    hBody.chapter3Intro683_686.2.2.2.2.1, hsinEv, hsinRed.1, hcharEv,
    hgrievEv, hgrievRed.1, hmar.1, hmar.2, hfr.1, hfr.2⟩

/-! ## Section 4: Direct Cores & Audited *In Brief* Entailments (`IP-1460 .. IP-1465`) -/

/--
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=690 span=0..1184 register=R1_ONTOLOGY
@provenance ccc_id=693 span=0..318 register=R1_ONTOLOGY
@provenance ccc_id=736 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 742` from `B24` body nodes `689, 690, 693, 736`.
-/
theorem body_directly_entails_inBrief742_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift ∧
    M.spiritGivenLife.adoptedFilialStatus = true ∧
    M.spiritGivenLife.grace.indwellingTrinity = true ∧
    M.titleProfessed .spiritOfAdoption ∧
    M.adoptedChildrenUnitedToChristInBody ∧
    M.spiritRestoresParadiseAdoptsFilialSharesGlory := by
  have hc3 := hBody.chapter3Intro683_686
  have hid := hBody.identityTitlesAndSymbols687_699
  have hpp := hBody.paschalPentecostAndChurch727_740
  exact ⟨hid.2.2.2.2.2.1, hc3.2.2.2.2.2.2.2.1, hc3.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .spiritOfAdoption,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
Entailment of `InBrief742` explicitly isolating `IP-1460` (`IP1460_PreArticle8Gal4_6CausalSonshipAbbaBridge`).
-/
theorem body_entails_inBrief742
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1460 : IP1460_PreArticle8Gal4_6CausalSonshipAbbaBridge
      M.spiritGivenLife
      M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift
      M.adoptedChildrenUnitedToChristInBody
      M.gal46CausalSonshipAndAbbaCry) :
    InBrief742 M :=
  have hc := body_directly_entails_inBrief742_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1460.filialAdoptionToGal46Abba hc.2.1 hc.2.2.1 hc.1 hc.2.2.2.2.1⟩

/--
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=702 span=0..889 register=R4_PASTORAL
@provenance ccc_id=727 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=732 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 743` from `B24` body nodes `689, 702, 727, 732`.
-/
theorem body_directly_entails_inBrief743_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.trinity.actsAdExtra M.trinity.son M.jointMissionOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.jointMissionOp ∧
    M.personsDistinctInJointInseparableMission ∧
    M.sonVisibleImageSpiritInvisibleRevealer ∧
    M.christWholeWorkIsJointMissionOfSonAndSpirit ∧
    M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
    M.pentecostEffectActive .lastDaysChurchTimeOpened := by
  have hc3 := hBody.chapter3Intro683_686
  have hid := hBody.identityTitlesAndSymbols687_699
  have hpp := hBody.paschalPentecostAndChurch727_740
  have hpa := hBody.pastoralAnchorsIntact
  exact ⟨hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hid.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.1,
    hpp.1,
    hpa.2.2.2.2.2.2.2.2.2.2.2.1 .hiddenInspirationLawProphetsWritings,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .lastDaysChurchTimeOpened⟩

/--
@provenance ccc_id=686 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=689 span=0..636 register=R1_ONTOLOGY
@provenance ccc_id=727 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY
Entailment of `InBrief743` isolating `IP-1461` (`IP1461_UniversalCosmicTimeJointMissionBridge`).
-/
theorem body_entails_inBrief743
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1461 : IP1461_UniversalCosmicTimeJointMissionBridge M.trinity M.jointMissionOp
      M.personsDistinctInJointInseparableMission
      (M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      (M.pentecostEffectActive .lastDaysChurchTimeOpened)
      M.beginningToEndEverySonSendingJointlySendsSpirit) :
    InBrief743 M :=
  have hc := body_directly_entails_inBrief743_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
   hip1461.universalTemporalScopeBridge
     hc.1 hc.2.1 hc.2.2.1 ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.1⟩ hc.2.2.2.2.2.2⟩

/--
@provenance ccc_id=716 span=0..472 register=R4_PASTORAL
@provenance ccc_id=721 span=0..594 register=R4_PASTORAL
@provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
@provenance ccc_id=723 span=0..238 register=R1_ONTOLOGY
@provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 744` from `B24` body nodes `716, 721..723`.
-/
theorem body_directly_entails_inBrief744_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.marianFacetWitnessed .liturgicalSeatOfWisdomMasterwork ∧
    M.maryPreparedBySheerGraceConceivedWithoutSin ∧
    M.marianCooperation.isAuthenticMerit = true ∧
    M.virginConceivesAndBearsSonBySpiritPowerAndFaith ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.otStagePrepared .humblePoorSpiritAchievementInPsalms := by
  have hid := hBody.identityTitlesAndSymbols687_699
  have hcr := hBody.creationImageLawAndMary703_723
  have hpa := hBody.pastoralAnchorsIntact
  exact ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 .liturgicalSeatOfWisdomMasterwork,
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpa.2.2.2.2.2.2.2.2.2.2.2.1 .humblePoorSpiritAchievementInPsalms⟩

/--
@provenance ccc_id=721 span=0..594 register=R4_PASTORAL
@provenance ccc_id=723 span=0..238 register=R1_ONTOLOGY
@provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY
Entailment of `InBrief744` isolating `IP-1462` (`IP1462_MarianTotalityPreparationAndEmmanuelBridge`).
-/
theorem body_entails_inBrief744
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1462 : IP1462_MarianTotalityPreparationAndEmmanuelBridge
      M.christology M.marianCooperation
      (M.marianFacetWitnessed .liturgicalSeatOfWisdomMasterwork ∧
       M.maryPreparedBySheerGraceConceivedWithoutSin ∧
       M.otStagePrepared .humblePoorSpiritAchievementInPsalms)
      M.virginConceivesAndBearsSonBySpiritPowerAndFaith
      M.otPreparationsCompletedInMaryAndEmmanuelMt1_23) :
    InBrief744 M :=
  have hc := body_directly_entails_inBrief744_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1462.marianPreparationToEmmanuelSynthesis
     hc.2.2.2.2.1 hc.2.2.1 ⟨hc.1, hc.2.1, hc.2.2.2.2.2⟩ hc.2.2.2.1⟩

/--
@provenance ccc_id=690 span=0..1184 register=R1_ONTOLOGY
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=727 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 745` from `B24` body nodes `690, 695, 723, 727`.
-/
theorem body_directly_entails_inBrief745_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.christology.isCanonical = true ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.jesusAnointedWithSpiritFromIncarnation ∧
    M.jesusHumanityWhollyAnointedFromConceptionToResurrection ∧
    M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
    M.christWholeWorkIsJointMissionOfSonAndSpirit := by
  have hk := hBody.kernelCoherence
  have hid := hBody.identityTitlesAndSymbols687_699
  exact ⟨hk.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBody.paschalPentecostAndChurch727_740.1⟩

/--
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY
Entailment of `InBrief745` isolating `IP-1463` (`IP1463_Ps2_6_7RoyalMessianicConsecrationBridge`).
-/
theorem body_entails_inBrief745
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1463 : IP1463_Ps2_6_7RoyalMessianicConsecrationBridge M.christology
      (M.jesusAnointedWithSpiritFromIncarnation ∧
       M.jesusHumanityWhollyAnointedFromConceptionToResurrection)
      (M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      M.consecratedAsMessiahAtIncarnationPs2) :
    InBrief745 M :=
  have hc := body_directly_entails_inBrief745_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1463.incarnationAnointingToPs2Consecration
     hc.1 hc.2.1 ⟨hc.2.2.1, hc.2.2.2.1⟩ ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=690 span=0..1184 register=R1_ONTOLOGY
@provenance ccc_id=695 span=0..1390 register=R1_ONTOLOGY
@provenance ccc_id=726 span=0..361 register=R4_PASTORAL
@provenance ccc_id=730 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=731 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=739 span=0..509 register=R1_ONTOLOGY
@provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 746` from `B24` body nodes `690, 695, 726, 730, 731, 739`.
-/
theorem body_directly_entails_inBrief746_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.glorifiedChristSendsSpiritSharingGlory ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.victoriousChristPoursSpiritBuildingWholeChrist ∧
    M.paschalDeathAndResurrectionImmediatelyBreathesSpirit ∧
    M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring ∧
    M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
    M.headPoursSpiritThroughSacramentsToMembers := by
  have hid := hBody.identityTitlesAndSymbols687_699
  have hpp := hBody.paschalPentecostAndChurch727_740
  have hpa := hBody.pastoralAnchorsIntact
  exact ⟨hid.2.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.1,
    hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 .newEveUpperRoomPentecostPrayer,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=730 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=731 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY
Entailment of `InBrief746` isolating `IP-1464` (`IP1464_Acts2_36LordChristAndApostolicOutpouringBridge`).
-/
theorem body_entails_inBrief746
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1464 : IP1464_Acts2_36LordChristAndApostolicOutpouringBridge M.christology
      (M.glorifiedChristSendsSpiritSharingGlory ∧
       M.paschalDeathAndResurrectionImmediatelyBreathesSpirit)
      (M.victoriousChristPoursSpiritBuildingWholeChrist ∧
       M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring)
      (M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
       M.headPoursSpiritThroughSacramentsToMembers)
      M.constitutedLordAndChristActs2_36OnApostlesAndChurch) :
    InBrief746 M :=
  have hc := body_directly_entails_inBrief746_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
   hip1464.paschalPentecostToActs2_36Proclamation
     hc.2.1 ⟨hc.1, hc.2.2.2.1⟩ ⟨hc.2.2.1, hc.2.2.2.2.1⟩ ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=688 span=0..673 register=R1_ONTOLOGY
@provenance ccc_id=737 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=739 span=0..509 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 747` from `B24` body nodes `688, 737..739`.
-/
theorem body_directly_entails_inBrief747_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    M.headPoursSpiritThroughSacramentsToMembers ∧
    M.locusKnown .charismsAndMinistries ∧
    M.churchApostolicCommunionIsPlaceToKnowSpirit ∧
    M.eucharistSupremeCfg.isFruitful = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.jointMissionCompletedInChurchBodyAndSpiritTemple ∧
    M.churchIsSacramentNotAdditionToTrinitarianMission ∧
    M.pentecostEffectActive .oneUndividedBodyMissionSacrament := by
  have hid := hBody.identityTitlesAndSymbols687_699
  have hpp := hBody.paschalPentecostAndChurch727_740
  exact ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.1 .charismsAndMinistries,
    hid.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .oneUndividedBodyMissionSacrament⟩

/--
@provenance ccc_id=738 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=739 span=0..509 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Entailment of `InBrief747` isolating `IP-1465` (`IP1465_ChurchItselfSacramentOfTrinityCommunionBridge`).
-/
theorem body_entails_inBrief747
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1465 : IP1465_ChurchItselfSacramentOfTrinityCommunionBridge
      M.ecclesial M.eucharistSupremeCfg
      (M.churchIsSacramentNotAdditionToTrinitarianMission ∧
       M.pentecostEffectActive .oneUndividedBodyMissionSacrament)
      M.headPoursSpiritThroughSacramentsToMembers
      M.churchHerselfSacramentBuildingAnimatingSanctifying) :
    InBrief747 M :=
  have hc := body_directly_entails_inBrief747_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
   hip1465.missionSacramentToChurchHerselfSacrament
     hc.2.2.2.2.1 hc.2.2.2.1 ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩ hc.1⟩

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `HolySpiritInBriefPredicates M`
(`B24`: `CCC 742..747`) from `CanonicalHolySpiritBody M` plus `IP-1460 .. IP-1465`.
-/
theorem body_entails_holySpirit_inBrief
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1460 : IP1460_PreArticle8Gal4_6CausalSonshipAbbaBridge
      M.spiritGivenLife
      M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift
      M.adoptedChildrenUnitedToChristInBody
      M.gal46CausalSonshipAndAbbaCry)
    (hip1461 : IP1461_UniversalCosmicTimeJointMissionBridge M.trinity M.jointMissionOp
      M.personsDistinctInJointInseparableMission
      (M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      (M.pentecostEffectActive .lastDaysChurchTimeOpened)
      M.beginningToEndEverySonSendingJointlySendsSpirit)
    (hip1462 : IP1462_MarianTotalityPreparationAndEmmanuelBridge
      M.christology M.marianCooperation
      (M.marianFacetWitnessed .liturgicalSeatOfWisdomMasterwork ∧
       M.maryPreparedBySheerGraceConceivedWithoutSin ∧
       M.otStagePrepared .humblePoorSpiritAchievementInPsalms)
      M.virginConceivesAndBearsSonBySpiritPowerAndFaith
      M.otPreparationsCompletedInMaryAndEmmanuelMt1_23)
    (hip1463 : IP1463_Ps2_6_7RoyalMessianicConsecrationBridge M.christology
      (M.jesusAnointedWithSpiritFromIncarnation ∧
       M.jesusHumanityWhollyAnointedFromConceptionToResurrection)
      (M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      M.consecratedAsMessiahAtIncarnationPs2)
    (hip1464 : IP1464_Acts2_36LordChristAndApostolicOutpouringBridge M.christology
      (M.glorifiedChristSendsSpiritSharingGlory ∧
       M.paschalDeathAndResurrectionImmediatelyBreathesSpirit)
      (M.victoriousChristPoursSpiritBuildingWholeChrist ∧
       M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring)
      (M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
       M.headPoursSpiritThroughSacramentsToMembers)
      M.constitutedLordAndChristActs2_36OnApostlesAndChurch)
    (hip1465 : IP1465_ChurchItselfSacramentOfTrinityCommunionBridge
      M.ecclesial M.eucharistSupremeCfg
      (M.churchIsSacramentNotAdditionToTrinitarianMission ∧
       M.pentecostEffectActive .oneUndividedBodyMissionSacrament)
      M.headPoursSpiritThroughSacramentsToMembers
      M.churchHerselfSacramentBuildingAnimatingSanctifying) :
    HolySpiritInBriefPredicates M :=
  { ib742 := body_entails_inBrief742 M hBody hip1460
    ib743 := body_entails_inBrief743 M hBody hip1461
    ib744 := body_entails_inBrief744 M hBody hip1462
    ib745 := body_entails_inBrief745 M hBody hip1463
    ib746 := body_entails_inBrief746 M hBody hip1464
    ib747 := body_entails_inBrief747 M hBody hip1465 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.HolySpirit.HolySpiritBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    HolySpiritBodyDoctrine where
  pneumatology :=
    { trinity := M.trinity
      christology := M.christology
      filialLife := M.spiritGivenLife
      baptismFaithCfg := M.baptismWaterCfg
      jointMissionOp := M.jointMissionOp
      condescensionRealized := M.condescensionRealized
      locusKnown := M.locusKnown
      titleProfessed := M.titleProfessed
      worshippedAndGlorified := M.worshippedAndGlorified
      spiritTouchPrecedesLordshipConfessionAndFilialLife :=
        ⟨hBody.chapter3Intro683_686.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.1⟩
      baptismInitiatesTrinitarianIncorruptibility :=
        ⟨hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      irenaeanAscentSpiritToSonToFather := true
      firstToAwakenFaithYetLastPersonRevealed := true
      allThreeCondescensionStagesRealized :=
        hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      consubstantialAndAdoredWithFatherAndSon :=
        let hc := ousia_identity_does_not_collapse_hypostases M.trinity
        ⟨hc.2.1.symm.trans hc.1.symm, hc.2.1.symm, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      theologiaVsOikonomiaScopeFocus := true
      activeFromOriginToEndTimesEmbodiedInCreed :=
        ⟨hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      endTimesRevealedAndWelcomedAsPerson := true
      spiritComprehendsGodAndRevealsWordWithoutSelfSpeech := true
      worldCannotSeeYetBelieversKnowByIndwelling := true
      allEightEcclesialLociActive := hBody.identityTitlesAndSymbols687_699.2.2.2.2.1
      inseparableInnerLifeAndDistinctJointMission :=
        ⟨hBody.kernelCoherence.2.1,
         hBody.identityTitlesAndSymbols687_699.2.2.2.2.2.2.2.2.1,
         hBody.identityTitlesAndSymbols687_699.2.2.2.2.2.2.2.2.2.1⟩
      sonVisibleImageSpiritInvisibleRevealer := true
      christAnointedAndSendsGloryAfterGlorification := true
      immediateOilContactBetweenSonAndSpirit := true
      properNameHolySpiritFromRuahWithoutEquivocation := true
      jesusFirstParacleteAndOtherParacleteSpiritOfTruth := true
      allNineCanonicalTitlesProfessed :=
        hBody.identityTitlesAndSymbols687_699.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  economyAndSacraments :=
    { trinity := M.trinity
      creator := M.creatorProfile
      primaryCausality := M.primaryCausality
      humanComposition := M.humanComposition
      originalSinState := M.originalSin
      christAnointingUnion := M.christology
      baptismWaterCfg := M.baptismWaterCfg
      confirmationChrismCfg := M.confirmationChrismCfg
      holyOrdersImpositionCfg := M.holyOrdersSealCfg
      eucharistMysteryCfg := M.eucharistSupremeCfg
      sinfulTransgressionAct := M.sinfulTransgressionAct
      sinExposedConscience := M.lawPedagogueConscience
      symbolSignified := M.symbolSignified
      waterSignifiesNewBirthAndLivingWaterFromPiercedSide :=
        ⟨hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.chapter3Intro683_686.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      christHumanityEntirelyAnointedFromConceptionToResurrection :=
        let hid := hBody.identityTitlesAndSymbols687_699
        ⟨hBody.kernelCoherence.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      uniqueMessiahAnointingSurpassingOldCovenantKings := true
      sphragisSealImprintsIndelibleCharacterOnThreeSacraments :=
        let hid := hBody.identityTitlesAndSymbols687_699
        let hpp := hBody.paschalPentecostAndChurch727_740
        ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      apostolicImpositionOfHandsPreservedInEpicleses := true
      allEightPneumaticSymbolsSignified :=
        hBody.identityTitlesAndSymbols687_699.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      wordAndBreathOriginateAndPreserveCreation :=
        let hcr := hBody.creationImageLawAndMary703_723
        ⟨hcr.2.2.1, hcr.2.2.2.1, hcr.2.2.2.2.1, hcr.2.2.2.2.2.1, hcr.2.2.2.2.2.2.1, hcr.2.2.2.2.2.2.2.1⟩
      twoHandsFashionFleshWithDivineForm :=
        ⟨hBody.kernelCoherence.2.2.2.2.1, hBody.creationImageLawAndMary703_723.2.2.2.2.2.2.2.2.2.1⟩
      sinDeprivesLikenessWhilePreservingImageForRestoration :=
        let hcr := hBody.creationImageLawAndMary703_723
        ⟨hBody.kernelCoherence.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      abrahamicPromiseInauguratesLikenessRestoration := true
      sinaiLawExposesDisorderAndKindlesSpiritDesire :=
        let hcr := hBody.creationImageLawAndMary703_723
        ⟨hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      lawPowerlessToSaveWithoutSpiritGift := true }
  marianAndPentecost :=
    { christology := M.christology
      ecclesial := M.ecclesial
      analogical := M.analogical
      godSpiritEntity := M.divineSpiritEntity
      believerMemberEntity := M.believerMemberEntity
      marianCooperation := M.marianCooperation
      restoredFilialLife := M.spiritGivenLife
      eucharistSupremeCfg := M.eucharistSupremeCfg
      spiritCharityWalkAct := M.spiritCharityWalkAct
      pentecostEffectActive := M.pentecostEffectActive
      maryImmaculateFullOfGraceLiftingEcclesialThanksgiving :=
        let hcr := hBody.creationImageLawAndMary703_723
        ⟨hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      virginalConceptionAndBirthBySpiritAndFaith :=
        ⟨hBody.kernelCoherence.2.1,
         hBody.identityTitlesAndSymbols687_699.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      entireCreedChristologyReadAsJointMissionFromIncarnation := true
      gradualGospelAllusionsBeforeGlorification := true
      glorificationHourParacletePromiseAndTruthWitness := true
      paschalCommendationAndInsufflationSendChurch := true
      pentecostFulfillsPassoverFromLordFullness := true
      trinityRevealedAndLastDaysChurchTimeLiturgicallyAdored :=
        let hpp := hBody.paschalPentecostAndChurch727_740
        ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.1, hpp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      godIsLoveAndFirstGiftPouredIntoHearts :=
        ⟨hBody.chapter3Intro683_686.2.2.2.2.1,
         hBody.paschalPentecostAndChurch727_740.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      loveGiftForgivesSinAndRestoresBaptismalLikeness :=
        hBody.chapter3Intro683_686.2.2.2.2.2.2.2.1
      pledgeOfTrinitarianCharityEnablesNewLifePower :=
        let hpp := hBody.paschalPentecostAndChurch727_740
        ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      ninefoldSpiritFruitSelfRenunciationAndFilialGlory := true
      jointMissionCompletedInChurchSupremelyEucharist :=
        let hpp := hBody.paschalPentecostAndChurch727_740
        ⟨hBody.kernelCoherence.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      churchMissionSacramentOfChristAndSpiritBindingOneBody :=
        let hid := hBody.identityTitlesAndSymbols687_699
        let hpp := hBody.paschalPentecostAndChurch727_740
        ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      headPoursSpiritThroughSacramentsToMembers := true
      sacramentalMightyWorksBearFruitInMoralLife := true
      allNinePentecostalEffectsActive :=
        hBody.paschalPentecostAndChurch727_740.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  pastoral :=
    { anchors := M.r4Anchors
      liturgicalAnchors := M.lpaAnchors
      typologies := M.typoAnchors.take 6
      pa707Anchor := M.pa707Anchor
      symbolFigureHonored := M.symbolFigureHonored
      otStagePrepared := M.otStagePrepared
      marianFacetWitnessed := M.marianFacetWitnessed
      allSymbolFiguresHonored := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.1
      allOtStagesPrepared := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.1
      allMarianFacetsWitnessed := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.1
      spiritIntercedesInWeaknessAsPrayerMaster := true
      anchorCountExact := hBody.pastoralAnchorsIntact.1
      liturgicalCountExact := hBody.pastoralAnchorsIntact.2.2.2.2.1
      typologyCountExact := by
        have hlen8 := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.1
        simp [List.length_take, hlen8]
      anchorIdsExact := hBody.pastoralAnchorsIntact.2.1
      pa707IdExact := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.1 }
  preArticle8Gal4_6CausalSonshipAndAbba := M.gal46CausalSonshipAndAbbaCry
  mattheanEmmanuelGodWithUsTitle := M.otPreparationsCompletedInMaryAndEmmanuelMt1_23
  churchItselfSacramentOfTrinityAndSoulAnimation :=
    M.churchHerselfSacramentBuildingAnimatingSanctifying
  pneumatologyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  economyFlagsHold := ⟨rfl, rfl, rfl, rfl⟩
  pentecostFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private inductive AdjOrderCarrier where
  | immanent
  | economic
  deriving DecidableEq, Repr, BEq

private inductive AdjPedagogyCarrier where
  | ot
  | nt
  | pentecost
  deriving DecidableEq, Repr, BEq

private inductive AdjImagoCarrier where
  | wounded
  | restored
  deriving DecidableEq, Repr, BEq

private def adjEnrichCreature : CreatureDomain :=
  { label := "AdjCreatureWind", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

/-- Lift `BlindA.Pillar1.HolySpirit.HolySpiritBodyDoctrine` into `CanonicalHolySpiritModel`. -/
def blindAToCanonical
    (B : HolySpiritBodyDoctrine)
    (creationGoodness : CreationGoodness)
    (eschatology : EschatologicalJudgment)
    (ruahBridge : AnalogicalBridge)
    (unaidedLawLife : SupernaturalLife)
    (spiritWalkFreedom : HumanFreedom)
    (spiritFruitCooperation : GraceFreeWillCooperation)
    (sinGrievingSpiritAct : MoralAct)
    (createdWindEntity : B.marianAndPentecost.analogical.Entity) :
    CanonicalHolySpiritModel where
  trinity := B.pneumatology.trinity
  jointMissionOp := B.pneumatology.jointMissionOp
  analogical := B.marianAndPentecost.analogical
  creatorProfile := B.economyAndSacraments.creator
  creatureProfile := adjEnrichCreature
  divineSpiritEntity := B.marianAndPentecost.godSpiritEntity
  createdWindEntity := createdWindEntity
  believerMemberEntity := B.marianAndPentecost.believerMemberEntity
  ruahBridge := ruahBridge
  primaryCausality := B.economyAndSacraments.primaryCausality
  creationGoodness := creationGoodness
  humanComposition := B.economyAndSacraments.humanComposition
  originalSin := B.economyAndSacraments.originalSinState
  christology := B.pneumatology.christology
  ecclesial := B.marianAndPentecost.ecclesial
  eschatology := eschatology
  baptismWaterCfg := B.economyAndSacraments.baptismWaterCfg
  confirmationChrismCfg := B.economyAndSacraments.confirmationChrismCfg
  holyOrdersSealCfg := B.economyAndSacraments.holyOrdersImpositionCfg
  eucharistSupremeCfg := B.marianAndPentecost.eucharistSupremeCfg
  spiritGraceGift := B.marianAndPentecost.restoredFilialLife.grace
  unaidedLawLife := unaidedLawLife
  spiritGivenLife := B.pneumatology.filialLife
  lawPedagogueConscience := B.economyAndSacraments.sinExposedConscience
  spiritWalkFreedom := spiritWalkFreedom
  marianCooperation := B.marianAndPentecost.marianCooperation
  spiritFruitCooperation := spiritFruitCooperation
  sinfulTransgressionAct := B.economyAndSacraments.sinfulTransgressionAct
  spiritCharityWalkAct := B.marianAndPentecost.spiritCharityWalkAct
  sinGrievingSpiritAct := sinGrievingSpiritAct
  clusterNodes := adjHolySpiritNodes
  r4Anchors := B.pastoral.anchors
  lpaAnchors := B.pastoral.liturgicalAnchors
  typoAnchors := adjHolySpiritTypoAnchors
  pa707Anchor := B.pastoral.pa707Anchor
  OrderCarrier := AdjOrderCarrier
  immanentOrder := .immanent
  economicOrder := .economic
  ordersDistinct := by intro h; cases h
  orderKindOf := fun
    | .immanent => .immanentTheologia
    | .economic => .salvationOikonomia
  PedagogyStageCarrier := AdjPedagogyCarrier
  otStage := .ot
  ntStage := .nt
  pentecostalStage := .pentecost
  pedagogyStagesDistinct := ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  stageKindOf := fun
    | .ot => .oldTestamentFatherProclaimed
    | .nt => .newTestamentSonRevealed
    | .pentecost => .pentecostalSpiritIndwelling
  ImagoStateCarrier := AdjImagoCarrier
  woundedImagoState := .wounded
  restoredImagoState := .restored
  imagoStatesDistinct := by intro h; cases h
  imagoKindOf := fun
    | .wounded => .sinWoundedImageLostLikeness
    | .restored => .restoredLikenessInSpirit
  condescensionRealized := B.pneumatology.condescensionRealized
  locusKnown := B.pneumatology.locusKnown
  titleProfessed := B.pneumatology.titleProfessed
  symbolSignified := B.economyAndSacraments.symbolSignified
  pentecostEffectActive := B.marianAndPentecost.pentecostEffectActive
  fruitActive := fun _ => B.marianAndPentecost.ninefoldSpiritFruitSelfRenunciationAndFilialGlory = true
  worshippedAndGlorified := B.pneumatology.worshippedAndGlorified
  symbolFigureHonored := B.pastoral.symbolFigureHonored
  otStagePrepared := B.pastoral.otStagePrepared
  marianFacetWitnessed := B.pastoral.marianFacetWitnessed
  knowledgeOfChristOnlyInSpirit := B.pneumatology.filialLife.isActive = true
  spiritTouchesHeartFirstToKindleFaith := B.pneumatology.filialLife.grace.indwellingTrinity = true
  baptismCommunicatesTrinitarianLifeFromFatherThroughSon :=
    B.pneumatology.baptismFaithCfg.isValid = true
  trinitarianKnowledgeOrderSpiritToSonToFather :=
    B.pneumatology.irenaeanAscentSpiritToSonToFather = true
  spiritAwakensFaithAndEternalLifeFirst :=
    B.pneumatology.firstToAwakenFaithYetLastPersonRevealed = true
  spiritRevealedLastInDivineCondescension :=
    B.pneumatology.firstToAwakenFaithYetLastPersonRevealed = true
  spiritConsubstantialCoWorshippedGlorified :=
    B.pneumatology.trinity.ousiaOf B.pneumatology.trinity.holySpirit =
      B.pneumatology.trinity.godOusia
  article8FocusesOnEconomicMission := B.pneumatology.theologiaVsOikonomiaScopeFocus = true
  spiritCoWorksFromCreationToConsummation :=
    B.pneumatology.trinity.actsAdExtra B.pneumatology.trinity.father B.pneumatology.jointMissionOp
  revealedAndWelcomedAsPersonInEndTimes :=
    B.pneumatology.endTimesRevealedAndWelcomedAsPerson = true
  embodyingChristsWorkAsChurchAndResurrection :=
    B.pneumatology.endTimesRevealedAndWelcomedAsPerson = true
  spiritComprehendsGodDepths :=
    B.pneumatology.spiritComprehendsGodAndRevealsWordWithoutSelfSpeech = true
  selfEffacementRevealsWordNotSelf :=
    B.pneumatology.spiritComprehendsGodAndRevealsWordWithoutSelfSpeech = true
  worldCannotSeeWhileBelieversKnowIndwelling :=
    B.pneumatology.worldCannotSeeYetBelieversKnowByIndwelling = true
  churchApostolicCommunionIsPlaceToKnowSpirit :=
    ∀ l : PneumaticRecognitionLocus, B.pneumatology.locusKnown l
  spiritOfSonConsubstantialAndInseparableInTrinityAndGift :=
    B.pneumatology.trinity.spirates B.pneumatology.trinity.father
      B.pneumatology.trinity.son B.pneumatology.trinity.holySpirit
  personsDistinctInJointInseparableMission :=
    B.pneumatology.trinity.son ≠ B.pneumatology.trinity.holySpirit
  sonVisibleImageSpiritInvisibleRevealer :=
    B.pneumatology.sonVisibleImageSpiritInvisibleRevealer = true
  jesusAnointedWithSpiritFromIncarnation :=
    B.pneumatology.christAnointedAndSendsGloryAfterGlorification = true
  glorifiedChristSendsSpiritSharingGlory :=
    B.pneumatology.christAnointedAndSendsGloryAfterGlorification = true
  adoptedChildrenUnitedToChristInBody := B.pneumatology.filialLife.adoptedFilialStatus = true
  noGapBetweenSonAndSpiritContact := B.pneumatology.immediateOilContactBetweenSonAndSpirit = true
  holySpiritProperNameProfessedInBaptism :=
    B.pneumatology.properNameHolySpiritFromRuahWithoutEquivocation = true
  ruahBreathWindSignifiesTranscendentNewness :=
    B.pneumatology.properNameHolySpiritFromRuahWithoutEquivocation = true
  jointTermsRemoveEquivocationWithCreaturelySpirit :=
    B.pneumatology.properNameHolySpiritFromRuahWithoutEquivocation = true
  paracleteConsolerTitleWithJesusFirstConsoler :=
    B.pneumatology.jesusFirstParacleteAndOtherParacleteSpiritOfTruth = true
  spiritOfTruthTitle := B.pneumatology.jesusFirstParacleteAndOtherParacleteSpiritOfTruth = true
  apostolicPaulineAndPetrineSpiritTitles :=
    ∀ t : PneumaticDivineTitle, B.pneumatology.titleProfessed t
  baptismalWaterAfterEpiclesisEfficaciousSign :=
    B.economyAndSacraments.baptismWaterCfg.isValid = true
  baptizedAndGivenToDrinkOfOneSpirit := B.economyAndSacraments.baptismWaterCfg.isFruitful = true
  spiritLivingWaterFromCrucifiedChristToEternalLife :=
    B.economyAndSacraments.baptismWaterCfg.isValid = true
  anointingSynonymAndConfirmationChrismation :=
    B.economyAndSacraments.confirmationChrismCfg.isValid = true
  jesusHumanityWhollyAnointedFromConceptionToResurrection :=
    B.economyAndSacraments.christAnointingUnion.isCanonical = true
  uniqueMessiahAnointingSurpassingOldCovenantKings :=
    B.economyAndSacraments.uniqueMessiahAnointingSurpassingOldCovenantKings = true
  victoriousChristPoursSpiritBuildingWholeChrist :=
    B.marianAndPentecost.paschalCommendationAndInsufflationSendChurch = true
  fathersSealOnChristAndBelievers :=
    B.economyAndSacraments.holyOrdersImpositionCfg.sacrament.hasCharacter = true
  sphragisSignifiesIndelibleUnrepeatableCharacter :=
    B.economyAndSacraments.eucharistMysteryCfg.sacrament.hasCharacter = false
  jesusAndApostlesImpartSpiritByLayingOnHands :=
    B.economyAndSacraments.apostolicImpositionOfHandsPreservedInEpicleses = true
  churchPreservesLayingHandsInSacramentalEpicleses :=
    B.economyAndSacraments.apostolicImpositionOfHandsPreservedInEpicleses = true
  wordAndBreathOriginOfAllCreatures := B.economyAndSacraments.primaryCausality.exNihilo = true
  consubstantialSpiritRulesSanctifiesPreservesCreation :=
    B.economyAndSacraments.primaryCausality.sustainsInBeing = true
  twoHandsSonAndSpiritFashionedManAndImpressedForm :=
    B.economyAndSacraments.humanComposition.bodyIsGood = true
  sinDisfiguredImageAndDeprivedOfLikeness :=
    B.economyAndSacraments.originalSinState.deprivedOfOriginalHolinessAndJustice = true
  abrahamicPromiseInauguratesLikenessRestoration :=
    B.economyAndSacraments.abrahamicPromiseInauguratesLikenessRestoration = true
  sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit :=
    B.economyAndSacraments.originalSinState.createdNatureRemainsGood = true
  mosaicLawGivenAsPedagogueToChrist :=
    B.economyAndSacraments.sinExposedConscience.attunedToObjectiveOrder = true
  lawAlonePowerlessToSaveWithoutDivineLikeness :=
    B.economyAndSacraments.lawPowerlessToSaveWithoutSpiritGift = true
  lawAwakensSinAwarenessAndLongingForSpirit :=
    B.economyAndSacraments.sinfulTransgressionAct.evaluateObjective = .morallyEvil
  maryPreparedBySheerGraceConceivedWithoutSin :=
    B.marianAndPentecost.marianCooperation.isAuthenticMerit = true
  daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon :=
    B.marianAndPentecost.marianCooperation.grace.gratuitouslyGiven = true
  virginConceivesAndBearsSonBySpiritPowerAndFaith :=
    B.marianAndPentecost.christology.humanSpec.trueCorporealFlesh = true
  christWholeWorkIsJointMissionOfSonAndSpirit :=
    B.marianAndPentecost.entireCreedChristologyReadAsJointMissionFromIncarnation = true
  spiritAlludedGraduallyBeforePaschalGlorification :=
    B.marianAndPentecost.gradualGospelAllusionsBeforeGlorification = true
  spiritTaughtOpenlyForPrayerAndWitness :=
    B.marianAndPentecost.gradualGospelAllusionsBeforeGlorification = true
  glorificationFulfillsFathersPromiseSendingParaclete :=
    B.marianAndPentecost.glorificationHourParacletePromiseAndTruthWitness = true
  spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist :=
    B.marianAndPentecost.glorificationHourParacletePromiseAndTruthWitness = true
  paschalDeathAndResurrectionImmediatelyBreathesSpirit :=
    B.marianAndPentecost.paschalCommendationAndInsufflationSendChurch = true
  jointMissionBecomesMissionOfChurch :=
    B.marianAndPentecost.paschalCommendationAndInsufflationSendChurch = true
  pentecostFulfillsPassoverWithPersonalAbundantOutpouring :=
    B.marianAndPentecost.pentecostFulfillsPassoverFromLordFullness = true
  pentecostRevealsFullTrinityAndInauguratesLastDays :=
    adjNode732.secondaryRegisters = [.R4_PASTORAL]
  kingdomInheritedNotConsummatedSharedInFaith :=
    adjNode732.secondaryRegisters = [.R4_PASTORAL]
  byzantinePentecostDoxologyTrueLightTrinity :=
    adjNode732.footnotes.any (fun f => f.category == .LITURGICAL) = true
  godIsLoveFirstGiftPouredIntoHeartsBySpirit :=
    B.marianAndPentecost.restoredFilialLife.charity = true
  firstEffectForgivenessOfSinsRestoresLikenessToBaptized :=
    B.marianAndPentecost.restoredFilialLife.adoptedFilialStatus = true
  pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife :=
    B.marianAndPentecost.spiritCharityWalkAct.evaluateObjective = .morallyGood
  childrenBearFruitOfSpiritViaSelfRenunciation :=
    B.marianAndPentecost.ninefoldSpiritFruitSelfRenunciationAndFilialGlory = true
  spiritRestoresParadiseAdoptsFilialSharesGlory :=
    B.marianAndPentecost.ninefoldSpiritFruitSelfRenunciationAndFilialGlory = true
  jointMissionCompletedInChurchBodyAndSpiritTemple :=
    B.marianAndPentecost.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist :=
    B.marianAndPentecost.eucharistSupremeCfg.isFruitful = true
  churchIsSacramentNotAdditionToTrinitarianMission :=
    B.marianAndPentecost.ecclesial.marks.isOne = true
  undividedSpiritBlendsManyIntoOneBodyUnity :=
    B.marianAndPentecost.ecclesial.marks.isOne = true
  headPoursSpiritThroughSacramentsToMembers :=
    B.marianAndPentecost.headPoursSpiritThroughSacramentsToMembers = true
  sacramentalMightyWorksBearFruitInMoralLife :=
    B.marianAndPentecost.sacramentalMightyWorksBearFruitInMoralLife = true
  fireTransformingCarmelPentecost := B.pastoral.symbolFigureHonored .elijahAndPentecostFire
  cloudAndLightTheophanies := B.pastoral.symbolFigureHonored .sinaiToParousiaCloudAndLight
  fingerWritingHeartsVeniCreator := B.pastoral.symbolFigureHonored .paternalFingerHeartInscription
  doveBaptismAndEucharisticColumbarium := B.pastoral.symbolFigureHonored .floodDoveAndJordanDescent
  hiddenJointMissionAndPropheticScripture :=
    B.pastoral.otStagePrepared .hiddenInspirationLawProphetsWritings
  abrahamicPromiseAndInheritanceGuarantee :=
    B.pastoral.otStagePrepared .abrahamicOathPromiseOfProgenyAndSpirit
  theophaniesRevealingAndConcealingWord := B.pastoral.otStagePrepared .cloudTheophaniesConcealingWord
  davidicPromiseSpiritKingdomForPoor := B.pastoral.otStagePrepared .davidicKingdomForPoorInSpirit
  exilePurificationAndRemnantChurch := B.pastoral.otStagePrepared .exileCrossShadowAndRemnantFigure
  convergingMessiahAndNewSpiritLines :=
    B.pastoral.otStagePrepared .convergingMessiahAndNewSpiritOracles
  jesseShootSevenfoldGifts := B.pastoral.otStagePrepared .jesseShootSevenfoldSpiritEndowment
  servantSongSelfGivingSpirit := B.pastoral.otStagePrepared .servantPassionAndSpiritOutpouring
  isaiah61MessianicAnointing := B.pastoral.otStagePrepared .isaiah61AnointedGoodNewsToAfflicted
  endTimeNewHeartNewLawOracle := B.pastoral.otStagePrepared .newHeartAndEngravedLawOracle
  anawimPoorPreparedInPsalms := B.pastoral.otStagePrepared .humblePoorSpiritAchievementInPsalms
  johnFilledInWombAtVisitation :=
    B.pastoral.otStagePrepared .baptistWombSanctificationAtVisitation
  johnElijahFireForerunner := B.pastoral.otStagePrepared .elijahFireForerunnerPreparation
  johnProphetCycleConclusionLambWitness :=
    B.pastoral.otStagePrepared .finalProphetWitnessToLambAndSpirit
  johnBaptismPrefiguringWaterSpiritNewBirth :=
    B.pastoral.otStagePrepared .jordanRepentancePrefiguringRebirth
  marySeatOfWisdomDwellingPlace := B.pastoral.marianFacetWitnessed .liturgicalSeatOfWisdomMasterwork
  maryBurningBushDefinitiveTheophany := B.pastoral.marianFacetWitnessed .burningBushDefinitiveTheophany
  maryGathersHumbleFirstFruits := B.pastoral.marianFacetWitnessed .gatheringShepherdsMagiAndDisciples
  maryNewEveUpperRoomPentecostPrayer :=
    B.pastoral.marianFacetWitnessed .newEveUpperRoomPentecostPrayer
  spiritMasterOfPrayerIntercedingWeakness :=
    B.pastoral.spiritIntercedesInWeaknessAsPrayerMaster = true
  gal46CausalSonshipAndAbbaCry := B.preArticle8Gal4_6CausalSonshipAndAbba
  beginningToEndEverySonSendingJointlySendsSpirit :=
    B.marianAndPentecost.entireCreedChristologyReadAsJointMissionFromIncarnation = true ∧
    B.pneumatology.sonVisibleImageSpiritInvisibleRevealer = true
  otPreparationsCompletedInMaryAndEmmanuelMt1_23 := B.mattheanEmmanuelGodWithUsTitle
  consecratedAsMessiahAtIncarnationPs2 :=
    B.economyAndSacraments.uniqueMessiahAnointingSurpassingOldCovenantKings = true
  constitutedLordAndChristActs2_36OnApostlesAndChurch :=
    B.pneumatology.christAnointedAndSendsGloryAfterGlorification = true ∧
    B.marianAndPentecost.paschalCommendationAndInsufflationSendChurch = true ∧
    B.marianAndPentecost.pentecostFulfillsPassoverFromLordFullness = true ∧
    B.marianAndPentecost.headPoursSpiritThroughSacramentsToMembers = true
  churchHerselfSacramentBuildingAnimatingSanctifying :=
    B.churchItselfSacramentOfTrinityAndSoulAnimation

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=691 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=703 span=0..330 register=R1_ONTOLOGY
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=736 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Lifts `BlindA`'s `HolySpiritBodyDoctrine` together with Track B's Kernel
enrichments (`CreationGoodness`, `EschatologicalJudgment`, `ruahBridge`, `unaidedLawLife`,
`sinGrievingSpiritAct`, `likeUsExceptSin`, pastoral `disposesToOpenReception`, and shared
carrier coherence) into `CanonicalHolySpiritBody`.
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (B : HolySpiritBodyDoctrine)
    (creationGoodness : CreationGoodness)
    (eschatology : EschatologicalJudgment)
    (ruahBridge : AnalogicalBridge)
    (unaidedLawLife : SupernaturalLife)
    (spiritWalkFreedom : HumanFreedom)
    (spiritFruitCooperation : GraceFreeWillCooperation)
    (sinGrievingSpiritAct : MoralAct)
    (createdWindEntity : B.marianAndPentecost.analogical.Entity)
    (hAlign :
      B.pneumatology.christology.trinity = B.pneumatology.trinity ∧
      B.economyAndSacraments.trinity = B.pneumatology.trinity ∧
      B.economyAndSacraments.christAnointingUnion = B.pneumatology.christology ∧
      B.marianAndPentecost.christology = B.pneumatology.christology ∧
      B.economyAndSacraments.baptismWaterCfg = B.pneumatology.baptismFaithCfg ∧
      B.marianAndPentecost.restoredFilialLife = B.pneumatology.filialLife ∧
      B.marianAndPentecost.marianCooperation.grace.gratuitouslyGiven = true)
    (hKernel :
      creationGoodness.primaryCause = B.economyAndSacraments.primaryCausality ∧
      creationGoodness.isCanonical = true ∧
      eschatology.isCanonical = true ∧
      B.marianAndPentecost.ecclesial.isCanonical = true ∧
      B.pneumatology.christology.humanSpec.likeUsExceptSin = true ∧
      B.economyAndSacraments.baptismWaterCfg.matter.isProperMatter = true ∧
      B.economyAndSacraments.baptismWaterCfg.intention.isSufficient = true ∧
      B.economyAndSacraments.confirmationChrismCfg.matter.isProperMatter = true ∧
      B.economyAndSacraments.confirmationChrismCfg.intention.isSufficient = true ∧
      B.economyAndSacraments.holyOrdersImpositionCfg.matter.isProperMatter = true ∧
      B.economyAndSacraments.holyOrdersImpositionCfg.intention.isSufficient = true ∧
      B.pneumatology.trinity.personalPropriety B.pneumatology.trinity.holySpirit = .passiveSpiration)
    (hAnalogical691 :
      B.marianAndPentecost.analogical.isCreature createdWindEntity ∧
      ruahBridge.creator = B.economyAndSacraments.creator ∧
      ruahBridge.creature = adjEnrichCreature ∧
      ruahBridge.divineAttributionValid = true)
    (hLawAndFruit :
      B.economyAndSacraments.sinExposedConscience.followsJudgmentInGoodFaith = true ∧
      unaidedLawLife.grace.sanctifyingGrace = false ∧
      unaidedLawLife.grace.gratuitouslyGiven = false ∧
      unaidedLawLife.adoptedFilialStatus = false ∧
      spiritWalkFreedom.isAuthenticExercise = true ∧
      spiritFruitCooperation.grace = B.marianAndPentecost.restoredFilialLife.grace ∧
      spiritFruitCooperation.freedom = spiritWalkFreedom ∧
      spiritFruitCooperation.isAuthenticMerit = true ∧
      sinGrievingSpiritAct.isDeliberate = true ∧
      sinGrievingSpiritAct.object.isIntrinsicallyDisordered = true)
    (hPastoral :
      B.pastoral.anchors.all (fun a =>
        decide (a.node.primaryRegister = .R4_PASTORAL) &&
        nodeValid a.node &&
        a.span.fitsNode a.node &&
        !a.node.isInBrief &&
        (a.node.summarizedByInBriefIds == inBriefBlock_24.inBriefIds)) = true ∧
      (∀ l ∈ B.pastoral.liturgicalAnchors, l.disposesToOpenReception = true) ∧
      B.pastoral.pa707Anchor.node.footnotes = [] ∧
      B.pastoral.spiritIntercedesInWeaknessAsPrayerMaster = true) :
    CanonicalHolySpiritBody
      (blindAToCanonical B creationGoodness eschatology ruahBridge
        unaidedLawLife spiritWalkFreedom spiritFruitCooperation
        sinGrievingSpiritAct createdWindEntity) := by
  have hflP := B.pneumatologyFlagsHold
  have hflE := B.economyFlagsHold
  have hflM := B.pentecostFlagsHold
  let hTr := B.pneumatology
  let hEc := B.economyAndSacraments
  let hMp := B.marianAndPentecost
  let hPa := B.pastoral
  have hSp := hTr.spiritTouchPrecedesLordshipConfessionAndFilialLife
  have hBap := hTr.baptismInitiatesTrinitarianIncorruptibility
  have hCon := hTr.consubstantialAndAdoredWithFatherAndSon
  have hAct := hTr.activeFromOriginToEndTimesEmbodiedInCreed
  have hIns := hTr.inseparableInnerLifeAndDistinctJointMission
  have hAnn := hEc.christHumanityEntirelyAnointedFromConceptionToResurrection
  have hSph := hEc.sphragisSealImprintsIndelibleCharacterOnThreeSacraments
  have hWb := hEc.wordAndBreathOriginateAndPreserveCreation
  have hTw := hEc.twoHandsFashionFleshWithDivineForm
  have hOs := hEc.sinDeprivesLikenessWhilePreservingImageForRestoration
  have hLw := hEc.sinaiLawExposesDisorderAndKindlesSpiritDesire
  have hMr := hMp.maryImmaculateFullOfGraceLiftingEcclesialThanksgiving
  have h732 := hMp.trinityRevealedAndLastDaysChurchTimeLiturgicallyAdored
  have h733 := hMp.godIsLoveAndFirstGiftPouredIntoHearts
  have h734 := hMp.loveGiftForgivesSinAndRestoresBaptismalLikeness
  have h735 := hMp.pledgeOfTrinitarianCharityEnablesNewLifePower
  have h737 := hMp.jointMissionCompletedInChurchSupremelyEucharist
  have h738 := hMp.churchMissionSacramentOfChristAndSpiritBindingOneBody
  have hTypoAll : adjHolySpiritTypoAnchors.all
      (fun t => !t.fulfillmentCccIds.isEmpty && t.fulfillmentCccIds.all validParagraphId) = true := rfl
  have hChOwn : hTr.christology.natureOwner hTr.christology.humanNature = hTr.christology.trinity.son :=
    hIns.2.1
  have h703Ousia : hTr.trinity.ousiaOf hTr.trinity.holySpirit = hTr.trinity.ousiaOf hTr.trinity.father := by
    have h0 := hWb.2.2.2.2.2
    dsimp [hEc] at h0
    rw [hAlign.2.1] at h0
    exact h0
  have hFlesh : hTr.christology.humanSpec.trueCorporealFlesh = true := by
    rw [← hAlign.2.2.1]; exact hAnn.2.1
  have hSoul : hTr.christology.humanSpec.assumedRationalSoul = true := by
    rw [← hAlign.2.2.1]; exact hAnn.2.2.1
  have hBapValid : hEc.baptismWaterCfg.isValid = true := by rw [hAlign.2.2.2.2.1]; exact hBap.2.2.1
  have hBapLicit : hEc.baptismWaterCfg.isLicit = true := by rw [hAlign.2.2.2.2.1]; exact hBap.2.2.2.1
  have hBapFruit : hEc.baptismWaterCfg.isFruitful = true := by rw [hAlign.2.2.2.2.1]; exact hBap.2.2.2.2
  have hBapSac : hEc.baptismWaterCfg.sacrament = .baptism := by rw [hAlign.2.2.2.2.1]; exact hBap.1
  have hBapTriv : hEc.baptismWaterCfg.form.trinitarianInvocation = true := by rw [hAlign.2.2.2.2.1]; exact hBap.2.1
  have hMpFlesh : hMp.christology.humanSpec.trueCorporealFlesh = true := by
    rw [hAlign.2.2.2.1]; exact hFlesh
  have hGratLife : hMp.restoredFilialLife.grace.gratuitouslyGiven = true := by
    have h := h733.1
    simp only [SupernaturalLife.isActive, Bool.and_eq_true] at h
    exact h.1.2
  have hIndwLife : hMp.restoredFilialLife.grace.indwellingTrinity = true :=
    hAlign.2.2.2.2.2.1 ▸ hSp.2.1
  have hGraceEq : hTr.filialLife.grace = hMp.restoredFilialLife.grace :=
    (congrArg SupernaturalLife.grace hAlign.2.2.2.2.2.1).symm
  have hEucValid : hMp.eucharistSupremeCfg.isValid = true := h737.2.2.2.1
  have hEucLicit : hMp.eucharistSupremeCfg.isLicit = true := h737.2.2.2.2.1
  have hEucFruit : hMp.eucharistSupremeCfg.isFruitful = true := h737.2.2.2.2.2
  have hEucSac : hMp.eucharistSupremeCfg.sacrament = .eucharist := h737.2.2.1
  have hEcclMarks : hMp.ecclesial.marks.isOne = true :=
    (ecclesial_four_marks_and_petrine_foundation hMp.ecclesial hKernel.2.2.2.1).1
  exact
    { nodesMatchStructure := rfl
      kernelCoherence :=
        ⟨hAlign.1, hIns.1, hKernel.1, hKernel.2.1, hTw.1, hOs.1,
         hKernel.2.2.2.1, hKernel.2.2.1, hGraceEq,
         hLawAndFruit.2.2.2.2.2.1, hLawAndFruit.2.2.2.2.2.2.1⟩
      chapter3Intro683_686 :=
        ⟨hSp.1, hSp.2.1, hBap.2.2.1, hflP.1, hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2,
         hBapSac, hBapTriv, hBapValid, hBapLicit, hBapFruit,
         hflP.2.1, hflP.2.1, rfl, rfl, rfl,
         hTr.allThreeCondescensionStagesRealized,
         hTr.trinity.spiritIsGod, hflP.2.2.1, rfl, rfl,
         hTr.trinity.spiritIsGod, hKernel.2.2.2.2.2.2.2.2.2.2.2,
         hCon.2.2.2.2.2.1, hCon.2.2.2.2.2.2.1, hCon.2.2.2.2.2.2.2,
         hAct.1, hflP.2.2.2.1, hflP.2.2.2.1, hAct.1, hAct.2.1, hAct.2.2⟩
      identityTitlesAndSymbols687_699 :=
        ⟨hflP.2.2.2.2.1, hflP.2.2.2.2.1, hflP.2.2.2.2.2.1,
         hTr.allEightEcclesialLociActive, hTr.allEightEcclesialLociActive,
         hIns.2.2, hCon.2.2.2.1, hflP.2.2.2.2.2.2.1, hChOwn, hIns.2.2,
         hflP.2.2.2.2.2.2.2.1, hflP.2.2.2.2.2.2.2.1, hSp.2.2.2,
         hflP.2.2.2.2.2.2.2.2.1, hflP.2.2.2.2.2.2.2.2.2.1,
         hflP.2.2.2.2.2.2.2.2.2.1, hflP.2.2.2.2.2.2.2.2.2.1,
         h738.1, hAnalogical691.1, h738.2.2.1,
         hAnalogical691.2.1, hAnalogical691.2.2.1, hAnalogical691.2.2.2,
         hflP.2.2.2.2.2.2.2.2.2.2, hflP.2.2.2.2.2.2.2.2.2.2,
         hTr.allNineCanonicalTitlesProfessed, hTr.allNineCanonicalTitlesProfessed,
         hBapValid, hBapFruit, hBapValid,
         hKernel.2.2.2.2.2.1, hKernel.2.2.2.2.2.2.1,
         hAnn.2.2.2.2.1, hAnn.1, hflE.1, hflM.2.2.2.1, hFlesh, hSoul,
         hAnn.2.2.2.1, hKernel.2.2.2.2.2.2.2.1, hKernel.2.2.2.2.2.2.2.2.1,
         hAnn.2.2.2.2.1, hAnn.2.2.2.2.2.1, hAnn.2.2.2.2.2.2,
         hSph.2.2.2.2.2.2.1, hSph.2.2.2.2.2.2.2.2,
         hSph.1, hSph.2.1, hSph.2.2.1,
         hKernel.2.2.2.2.2.2.2.2.2.1, hKernel.2.2.2.2.2.2.2.2.2.2.1,
         hSph.2.2.2.1, hSph.2.2.2.2.1, hSph.2.2.2.2.2.1, hSph.2.2.2.2.2.2.1,
         hflE.2.1, hflE.2.1, hEc.allEightPneumaticSymbolsSignified⟩
      creationImageLawAndMary703_723 :=
        ⟨hWb.2.2.2.1, hWb.2.2.2.2.1, hWb.1, hWb.2.1, hWb.2.2.1,
         hWb.2.2.2.1, hWb.2.2.2.2.1, h703Ousia,
         hTw.2, hTw.2, hOs.2.1, hflE.2.2.1, hOs.2.2,
         hOs.2.1, hOs.2.2, rfl, rfl,
         hLw.1, hflE.2.2.2, hLw.2.2.2,
         hLw.1, hLawAndFruit.1,
         hLawAndFruit.2.1, hLawAndFruit.2.2.1, hLawAndFruit.2.2.2.1,
         hLw.2.1, hLw.2.2.1, hLw.2.2.2,
         hMr.1, hMr.2.1, hKernel.2.2.2.2.1,
         hMr.1, hMr.2.1, hMr.2.2, hMpFlesh⟩
      paschalPentecostAndChurch727_740 :=
        ⟨hflM.1, hflM.2.1, hflM.2.1, hflM.2.2.1, hflM.2.2.1,
         hflM.2.2.2.1, hflM.2.2.2.1, hflM.2.2.2.2.1,
         h732.1, h732.1, h732.2, h732.1, h732.2,
         h733.2, hGratLife, hIndwLife, (by dsimp [blindAToCanonical]; rw [← hAlign.2.2.2.2.2.1]; exact h733.2), h734,
         h735.2.2, h735.1, h735.2.1, h735.2.2,
         hflM.2.2.2.2.2.1, fun _ => hflM.2.2.2.2.2.1,
         hflM.2.2.2.2.2.1, hLawAndFruit.2.2.2.2.1, hLawAndFruit.2.2.2.2.2.2.2.1,
         hLawAndFruit.2.2.2.2.2.2.2.2.1, hLawAndFruit.2.2.2.2.2.2.2.2.2,
         h737.2.1, hEucFruit, h737.2.1, hEucSac,
         (by dsimp [blindAToCanonical, hMp]; rw [hEucSac]; rfl), hEucValid, hEucLicit, hEucFruit,
         hEcclMarks, hEcclMarks, h738.1, h738.2.1, hEcclMarks,
         hflM.2.2.2.2.2.2.1, hflM.2.2.2.2.2.2.2, hMp.allNinePentecostalEffectsActive⟩
      pastoralAnchorsIntact :=
        ⟨hPa.anchorCountExact, hPa.anchorIdsExact,
         (by dsimp [blindAToCanonical]; rw [hPa.anchorIdsExact]; decide),
         hPastoral.1, hPa.liturgicalCountExact, hPastoral.2.1,
         hPa.pa707IdExact, hPastoral.2.2.1, rfl, hTypoAll,
         hPa.allSymbolFiguresHonored, hPa.allOtStagesPrepared, hPa.allMarianFacetsWitnessed,
         hPa.allSymbolFiguresHonored .elijahAndPentecostFire,
         hPa.allSymbolFiguresHonored .sinaiToParousiaCloudAndLight,
         hPa.allSymbolFiguresHonored .paternalFingerHeartInscription,
         hPa.allSymbolFiguresHonored .floodDoveAndJordanDescent,
         hPa.allOtStagesPrepared .hiddenInspirationLawProphetsWritings,
         hPa.allOtStagesPrepared .abrahamicOathPromiseOfProgenyAndSpirit,
         hPa.allOtStagesPrepared .cloudTheophaniesConcealingWord,
         hPa.allOtStagesPrepared .davidicKingdomForPoorInSpirit,
         hPa.allOtStagesPrepared .exileCrossShadowAndRemnantFigure,
         hPa.allOtStagesPrepared .convergingMessiahAndNewSpiritOracles,
         hPa.allOtStagesPrepared .jesseShootSevenfoldSpiritEndowment,
         hPa.allOtStagesPrepared .servantPassionAndSpiritOutpouring,
         hPa.allOtStagesPrepared .isaiah61AnointedGoodNewsToAfflicted,
         hPa.allOtStagesPrepared .newHeartAndEngravedLawOracle,
         hPa.allOtStagesPrepared .humblePoorSpiritAchievementInPsalms,
         hPa.allOtStagesPrepared .baptistWombSanctificationAtVisitation,
         hPa.allOtStagesPrepared .elijahFireForerunnerPreparation,
         hPa.allOtStagesPrepared .finalProphetWitnessToLambAndSpirit,
         hPa.allOtStagesPrepared .jordanRepentancePrefiguringRebirth,
         hPa.allMarianFacetsWitnessed .liturgicalSeatOfWisdomMasterwork,
         hPa.allMarianFacetsWitnessed .burningBushDefinitiveTheophany,
         hPa.allMarianFacetsWitnessed .gatheringShepherdsMagiAndDisciples,
         hPa.allMarianFacetsWitnessed .newEveUpperRoomPentecostPrayer,
         hPastoral.2.2.2⟩ }

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Project `(M, hBody)` into `FormalCCC.BlindB.Pillar1.HolySpirit.HolySpiritSystem`.
-/
def toBlindBSystem
    (M : CanonicalHolySpiritModel) (_hBody : CanonicalHolySpiritBody M) :
    HolySpiritSystem where
  trinity := M.trinity
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineSpiritSubject := M.divineSpiritEntity
  createdWindSubject := M.createdWindEntity
  ruahBridge := M.ruahBridge
  hypostatic := M.christology
  creationGoodness := M.creationGoodness
  humanNature := M.humanComposition
  originalSin := M.originalSin
  ecclesial := M.ecclesial
  eschatological := M.eschatology
  baptismWaterConfig := M.baptismWaterCfg
  confirmationChrismConfig := M.confirmationChrismCfg
  holyOrdersSealConfig := M.holyOrdersSealCfg
  eucharistCommunionConfig := M.eucharistSupremeCfg
  spiritGraceGift := M.spiritGraceGift
  unaidedLawLife := M.unaidedLawLife
  spiritGivenLife := M.spiritGivenLife
  lawPedagogueConscience := M.lawPedagogueConscience
  spiritWalkFreedom := M.spiritWalkFreedom
  spiritFruitCooperation := M.spiritFruitCooperation
  spiritWalkCharityAct := M.spiritCharityWalkAct
  sinGrievingSpiritAct := M.sinGrievingSpiritAct
  clusterNodes := M.clusterNodes
  r4Anchors := M.r4Anchors
  OrderCarrier := M.OrderCarrier
  immanentOrder := M.immanentOrder
  economicOrder := M.economicOrder
  ordersDistinct := M.ordersDistinct
  orderKindOf := M.orderKindOf
  PedagogyStageCarrier := M.PedagogyStageCarrier
  otStage := M.otStage
  ntStage := M.ntStage
  pentecostalStage := M.pentecostalStage
  pedagogyStagesDistinct := M.pedagogyStagesDistinct
  stageKindOf := M.stageKindOf
  ImagoStateCarrier := M.ImagoStateCarrier
  woundedImagoState := M.woundedImagoState
  restoredImagoState := M.restoredImagoState
  imagoStatesDistinct := M.imagoStatesDistinct
  imagoKindOf := M.imagoKindOf
  knowledgeOfChristOnlyInSpirit := M.knowledgeOfChristOnlyInSpirit
  spiritTouchesHeartFirstToKindleFaith := M.spiritTouchesHeartFirstToKindleFaith
  baptismCommunicatesTrinitarianLifeFromFatherThroughSon :=
    M.baptismCommunicatesTrinitarianLifeFromFatherThroughSon
  trinitarianKnowledgeOrderSpiritToSonToFather := M.trinitarianKnowledgeOrderSpiritToSonToFather
  spiritAwakensFaithAndEternalLifeFirst := M.spiritAwakensFaithAndEternalLifeFirst
  spiritRevealedLastInDivineCondescension := M.spiritRevealedLastInDivineCondescension
  spiritConsubstantialCoWorshippedGlorified := M.spiritConsubstantialCoWorshippedGlorified
  article8FocusesOnEconomicMission := M.article8FocusesOnEconomicMission
  spiritCoWorksFromCreationToConsummation := M.spiritCoWorksFromCreationToConsummation
  revealedAndWelcomedAsPersonInEndTimes := M.revealedAndWelcomedAsPersonInEndTimes
  embodyingChristsWorkAsChurchAndResurrection := M.embodyingChristsWorkAsChurchAndResurrection
  spiritComprehendsGodDepths := M.spiritComprehendsGodDepths
  selfEffacementRevealsWordNotSelf := M.selfEffacementRevealsWordNotSelf
  worldCannotSeeWhileBelieversKnowIndwelling := M.worldCannotSeeWhileBelieversKnowIndwelling
  churchApostolicCommunionIsPlaceToKnowSpirit := M.churchApostolicCommunionIsPlaceToKnowSpirit
  allEcclesialRecognitionLociActive := fun l => M.locusKnown (locusBToA l)
  spiritOfSonConsubstantialAndInseparableInTrinityAndGift :=
    M.spiritOfSonConsubstantialAndInseparableInTrinityAndGift
  personsDistinctInJointInseparableMission := M.personsDistinctInJointInseparableMission
  christVisibleImageRevealedBySpirit := M.sonVisibleImageSpiritInvisibleRevealer
  jesusAnointedWithSpiritFromIncarnation := M.jesusAnointedWithSpiritFromIncarnation
  glorifiedChristSendsSpiritSharingGlory := M.glorifiedChristSendsSpiritSharingGlory
  adoptedChildrenUnitedToChristInBody := M.adoptedChildrenUnitedToChristInBody
  noGapBetweenSonAndSpiritContact := M.noGapBetweenSonAndSpiritContact
  holySpiritProperNameProfessedInBaptism := M.holySpiritProperNameProfessedInBaptism
  ruahBreathWindSignifiesTranscendentNewness := M.ruahBreathWindSignifiesTranscendentNewness
  jointTermsRemoveEquivocationWithCreaturelySpirit :=
    M.jointTermsRemoveEquivocationWithCreaturelySpirit
  paracleteConsolerTitleWithJesusFirstConsoler := M.paracleteConsolerTitleWithJesusFirstConsoler
  spiritOfTruthTitle := M.spiritOfTruthTitle
  apostolicPaulineAndPetrineSpiritTitles := M.apostolicPaulineAndPetrineSpiritTitles
  baptismalWaterAfterEpiclesisEfficaciousSign := M.baptismalWaterAfterEpiclesisEfficaciousSign
  baptizedAndGivenToDrinkOfOneSpirit := M.baptizedAndGivenToDrinkOfOneSpirit
  spiritLivingWaterFromCrucifiedChristToEternalLife :=
    M.spiritLivingWaterFromCrucifiedChristToEternalLife
  anointingSynonymAndConfirmationChrismation := M.anointingSynonymAndConfirmationChrismation
  jesusHumanityWhollyAnointedFromConceptionToResurrection :=
    M.jesusHumanityWhollyAnointedFromConceptionToResurrection
  victoriousChristPoursSpiritBuildingWholeChrist :=
    M.victoriousChristPoursSpiritBuildingWholeChrist
  fathersSealOnChristAndBelievers := M.fathersSealOnChristAndBelievers
  sphragisSignifiesIndelibleUnrepeatableCharacter :=
    M.sphragisSignifiesIndelibleUnrepeatableCharacter
  jesusAndApostlesImpartSpiritByLayingOnHands := M.jesusAndApostlesImpartSpiritByLayingOnHands
  churchPreservesLayingHandsInSacramentalEpicleses :=
    M.churchPreservesLayingHandsInSacramentalEpicleses
  wordAndBreathOriginOfAllCreatures := M.wordAndBreathOriginOfAllCreatures
  consubstantialSpiritRulesSanctifiesPreservesCreation :=
    M.consubstantialSpiritRulesSanctifiesPreservesCreation
  twoHandsSonAndSpiritFashionedManAndImpressedForm :=
    M.twoHandsSonAndSpiritFashionedManAndImpressedForm
  sinDisfiguredImageAndDeprivedOfLikeness := M.sinDisfiguredImageAndDeprivedOfLikeness
  sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit :=
    M.sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit
  mosaicLawGivenAsPedagogueToChrist := M.mosaicLawGivenAsPedagogueToChrist
  lawAlonePowerlessToSaveWithoutDivineLikeness := M.lawAlonePowerlessToSaveWithoutDivineLikeness
  lawAwakensSinAwarenessAndLongingForSpirit := M.lawAwakensSinAwarenessAndLongingForSpirit
  maryPreparedBySheerGraceConceivedWithoutSin := M.maryPreparedBySheerGraceConceivedWithoutSin
  daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon :=
    M.daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon
  virginConceivesAndBearsSonBySpiritPowerAndFaith :=
    M.virginConceivesAndBearsSonBySpiritPowerAndFaith
  christWholeWorkIsJointMissionOfSonAndSpirit := M.christWholeWorkIsJointMissionOfSonAndSpirit
  spiritAlludedGraduallyBeforePaschalGlorification :=
    M.spiritAlludedGraduallyBeforePaschalGlorification
  spiritTaughtOpenlyForPrayerAndWitness := M.spiritTaughtOpenlyForPrayerAndWitness
  glorificationFulfillsFathersPromiseSendingParaclete :=
    M.glorificationFulfillsFathersPromiseSendingParaclete
  spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist :=
    M.spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist
  paschalDeathAndResurrectionImmediatelyBreathesSpirit :=
    M.paschalDeathAndResurrectionImmediatelyBreathesSpirit
  jointMissionBecomesMissionOfChurch := M.jointMissionBecomesMissionOfChurch
  pentecostFulfillsPassoverWithPersonalAbundantOutpouring :=
    M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring
  pentecostRevealsFullTrinityAndInauguratesLastDays :=
    M.pentecostRevealsFullTrinityAndInauguratesLastDays
  kingdomInheritedNotConsummatedSharedInFaith := M.kingdomInheritedNotConsummatedSharedInFaith
  byzantinePentecostDoxologyTrueLightTrinity := M.byzantinePentecostDoxologyTrueLightTrinity
  godIsLoveFirstGiftPouredIntoHeartsBySpirit := M.godIsLoveFirstGiftPouredIntoHeartsBySpirit
  firstEffectForgivenessOfSinsRestoresLikenessToBaptized :=
    M.firstEffectForgivenessOfSinsRestoresLikenessToBaptized
  pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife :=
    M.pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife
  childrenBearFruitOfSpiritViaSelfRenunciation := M.childrenBearFruitOfSpiritViaSelfRenunciation
  allNineFruitsOfSpiritActive := M.fruitActive
  spiritRestoresParadiseAdoptsFilialSharesGlory := M.spiritRestoresParadiseAdoptsFilialSharesGlory
  jointMissionCompletedInChurchBodyAndSpiritTemple :=
    M.jointMissionCompletedInChurchBodyAndSpiritTemple
  spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist :=
    M.spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist
  churchIsSacramentNotAdditionToTrinitarianMission :=
    M.churchIsSacramentNotAdditionToTrinitarianMission
  undividedSpiritBlendsManyIntoOneBodyUnity := M.undividedSpiritBlendsManyIntoOneBodyUnity
  headPoursSpiritThroughSacramentsToVivifyOrganizeWitnessOffer :=
    M.headPoursSpiritThroughSacramentsToMembers
  sacramentalMightyWorksBearFruitInNewMoralLife :=
    M.sacramentalMightyWorksBearFruitInMoralLife
  fireTransformingCarmelPentecost := M.fireTransformingCarmelPentecost
  cloudAndLightTheophanies := M.cloudAndLightTheophanies
  fingerWritingHeartsVeniCreator := M.fingerWritingHeartsVeniCreator
  doveBaptismAndEucharisticColumbarium := M.doveBaptismAndEucharisticColumbarium
  hiddenJointMissionAndPropheticScripture := M.hiddenJointMissionAndPropheticScripture
  abrahamicPromiseAndInheritanceGuarantee := M.abrahamicPromiseAndInheritanceGuarantee
  theophaniesRevealingAndConcealingWord := M.theophaniesRevealingAndConcealingWord
  davidicPromiseSpiritKingdomForPoor := M.davidicPromiseSpiritKingdomForPoor
  exilePurificationAndRemnantChurch := M.exilePurificationAndRemnantChurch
  convergingMessiahAndNewSpiritLines := M.convergingMessiahAndNewSpiritLines
  jesseShootSevenfoldGifts := M.jesseShootSevenfoldGifts
  servantSongSelfGivingSpirit := M.servantSongSelfGivingSpirit
  isaiah61MessianicAnointing := M.isaiah61MessianicAnointing
  endTimeNewHeartNewLawOracle := M.endTimeNewHeartNewLawOracle
  anawimPoorPreparedInPsalms := M.anawimPoorPreparedInPsalms
  johnFilledInWombAtVisitation := M.johnFilledInWombAtVisitation
  johnElijahFireForerunner := M.johnElijahFireForerunner
  johnProphetCycleConclusionLambWitness := M.johnProphetCycleConclusionLambWitness
  johnBaptismPrefiguringWaterSpiritNewBirth := M.johnBaptismPrefiguringWaterSpiritNewBirth
  marySeatOfWisdomDwellingPlace := M.marySeatOfWisdomDwellingPlace
  maryBurningBushDefinitiveTheophany := M.maryBurningBushDefinitiveTheophany
  maryGathersHumbleFirstFruits := M.maryGathersHumbleFirstFruits
  maryNewEveUpperRoomPentecostPrayer := M.maryNewEveUpperRoomPentecostPrayer
  spiritMasterOfPrayerIntercedingWeakness := M.spiritMasterOfPrayerIntercedingWeakness
  gal46SonsCryAbbaFather := M.gal46CausalSonshipAndAbbaCry
  beginningToEndOfTimeInseparableMission :=
    M.beginningToEndEverySonSendingJointlySendsSpirit
  spiritCompletesAllPreparationsInMaryGivingEmmanuel :=
    M.otPreparationsCompletedInMaryAndEmmanuelMt1_23
  consecratedAsChristBySpiritAtIncarnationPs2 := M.consecratedAsMessiahAtIncarnationPs2
  constitutedLordAndChristPouringSpiritOnApostlesAndChurch :=
    M.constitutedLordAndChristActs2_36OnApostlesAndChurch

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Every `(M, hBody)` directly satisfies Blind Track B's `HolySpiritBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    HolySpiritBody (toBlindBSystem M hBody) := by
  have hk := hBody.kernelCoherence
  have hc3 := hBody.chapter3Intro683_686
  have hid := hBody.identityTitlesAndSymbols687_699
  have hcr := hBody.creationImageLawAndMary703_723
  have hpp := hBody.paschalPentecostAndChurch727_740
  have hpa := hBody.pastoralAnchorsIntact
  have htr3 := M.trinity.threeDistinctHypostases
  exact
    { nodesMatchStructure := hBody.nodesMatchStructure
      chapter3Intro :=
        { spiritPriorityInFaithAndBaptism :=
            ⟨hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.1, hc3.2.2.2.2.2.2.2.2.2.2.1, hc3.2.2.2.2.2.2.2.1⟩
          progressiveTrinitarianCondescension :=
            ⟨hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          consubstantialPersonInEconomicExposition :=
            ⟨hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          creationToEndTimesEmbodiedConsummation :=
            ⟨hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hk.2.2.2.2.2.2.2.1⟩ }
      identityTitlesAndSymbols :=
        { divineSelfEffacementAndIndwelling := ⟨hid.1, hid.2.1, hid.2.2.1⟩
          eightEcclesialRecognitionLoci :=
            ⟨hid.2.2.2.1, fun l => hid.2.2.2.2.1 (locusBToA l), hk.2.2.2.2.2.2.1⟩
          consubstantialJointMission :=
            ⟨hid.2.2.2.2.2.1, hid.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2.1,
             htr3.1, htr3.2.1, htr3.2.2,
             hid.2.2.2.2.2.2.2.2.2.1⟩
          immediateAnointingAndFilialAdoption :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hk.2.1⟩
          properNameAndAnalogicalPurification :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.1⟩
          paracleteAndSpiritOfTruth :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          apostolicScripturalTitles :=
            hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          baptismalWaterSacramentalEpiclesis :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          messianicAnointingAndWholeChrist :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          indelibleSealAcrossThreeCharacterSacraments :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          impositionOfHandsInSacramentalEpicleses :=
            ⟨hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
      creationImageLawAndMary :=
        { wordAndBreathOriginAndPreservation := ⟨hcr.1, hcr.2.1, hk.2.2.2.1⟩
          twoHandsFashionCompositeHumanity := ⟨hcr.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.1⟩
          imageRetainedAndLikenessRestoredInSpirit :=
            ⟨hcr.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hk.2.2.2.2.2.1⟩
          lawAsPedagoguePowerlessWithoutSpirit :=
            ⟨hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc3.2.2.2.2.1,
             hc3.2.2.2.2.2.1⟩
          immaculatePreparationAndDaughterOfZion :=
            ⟨hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          virginalFruitfulnessBySpiritAndFaith :=
            hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
      paschalPentecostAndChurch :=
        { christWholeWorkJointMission := hpp.1
          gradualPrePaschalDisclosure := ⟨hpp.2.1, hpp.2.2.1⟩
          farewellPromiseAndParacleteOffice := ⟨hpp.2.2.2.1, hpp.2.2.2.2.1⟩
          paschalOutbreathingAndEcclesialMission := ⟨hpp.2.2.2.2.2.1, hpp.2.2.2.2.2.2.1⟩
          pentecostAbundantPersonalOutpouring := hpp.2.2.2.2.2.2.2.1
          pentecostTrinityRevelationAndLastDays :=
            ⟨hpp.2.2.2.2.2.2.2.2.1, hpp.2.2.2.2.2.2.2.2.2.1, hpp.2.2.2.2.2.2.2.2.2.2.1⟩
          godIsLoveFirstGift :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          forgivenessOfSinsAndRestoredLikeness :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc3.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          trinitarianCharityPledgeOfNewLife :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          fruitOfSpiritRenunciationAndFilialAdoption :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          jointMissionCompletedInChurchAndEucharist :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          churchSacramentOfTrinitarianCommunion :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          headCommunicatesSpiritThroughSacraments :=
            ⟨hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          sacramentalWorksYieldNewMoralLife :=
            hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
      pastoralAnchoring :=
        { allTwentyFourPresent :=
            ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩
          pastoralSecondaryThemes :=
            ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ } }

/-- Lift `BlindB.Pillar1.HolySpirit.HolySpiritSystem` into `CanonicalHolySpiritModel`. -/
def blindBToCanonical
    (S : HolySpiritSystem)
    (jointMissionOp : S.trinity.OperationAdExtra)
    (believerMemberEntity : S.analogical.Entity)
    (marianCooperation : GraceFreeWillCooperation)
    (sinfulTransgressionAct : MoralAct)
    (lpaAnchors : List LiturgicalPrayerAnchor)
    (pa707Anchor : PastoralAnchor)
    (churchHerselfSacramentBuildingAnimatingSanctifying : Prop) :
    CanonicalHolySpiritModel where
  trinity := S.trinity
  jointMissionOp := jointMissionOp
  analogical := S.analogical
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  divineSpiritEntity := S.divineSpiritSubject
  createdWindEntity := S.createdWindSubject
  believerMemberEntity := believerMemberEntity
  ruahBridge := S.ruahBridge
  primaryCausality := S.creationGoodness.primaryCause
  creationGoodness := S.creationGoodness
  humanComposition := S.humanNature
  originalSin := S.originalSin
  christology := S.hypostatic
  ecclesial := S.ecclesial
  eschatology := S.eschatological
  baptismWaterCfg := S.baptismWaterConfig
  confirmationChrismCfg := S.confirmationChrismConfig
  holyOrdersSealCfg := S.holyOrdersSealConfig
  eucharistSupremeCfg := S.eucharistCommunionConfig
  spiritGraceGift := S.spiritGraceGift
  unaidedLawLife := S.unaidedLawLife
  spiritGivenLife := S.spiritGivenLife
  lawPedagogueConscience := S.lawPedagogueConscience
  spiritWalkFreedom := S.spiritWalkFreedom
  marianCooperation := marianCooperation
  spiritFruitCooperation := S.spiritFruitCooperation
  sinfulTransgressionAct := sinfulTransgressionAct
  spiritCharityWalkAct := S.spiritWalkCharityAct
  sinGrievingSpiritAct := S.sinGrievingSpiritAct
  clusterNodes := S.clusterNodes
  r4Anchors := S.r4Anchors
  lpaAnchors := lpaAnchors
  typoAnchors := adjHolySpiritTypoAnchors
  pa707Anchor := pa707Anchor
  OrderCarrier := S.OrderCarrier
  immanentOrder := S.immanentOrder
  economicOrder := S.economicOrder
  ordersDistinct := S.ordersDistinct
  orderKindOf := S.orderKindOf
  PedagogyStageCarrier := S.PedagogyStageCarrier
  otStage := S.otStage
  ntStage := S.ntStage
  pentecostalStage := S.pentecostalStage
  pedagogyStagesDistinct := S.pedagogyStagesDistinct
  stageKindOf := S.stageKindOf
  ImagoStateCarrier := S.ImagoStateCarrier
  woundedImagoState := S.woundedImagoState
  restoredImagoState := S.restoredImagoState
  imagoStatesDistinct := S.imagoStatesDistinct
  imagoKindOf := S.imagoKindOf
  condescensionRealized := fun _ =>
    S.spiritAwakensFaithAndEternalLifeFirst ∧ S.spiritRevealedLastInDivineCondescension
  locusKnown := fun l => S.allEcclesialRecognitionLociActive (locusAToB l)
  titleProfessed := fun _ =>
    S.holySpiritProperNameProfessedInBaptism ∧
    S.paracleteConsolerTitleWithJesusFirstConsoler ∧
    S.spiritOfTruthTitle ∧
    S.apostolicPaulineAndPetrineSpiritTitles
  symbolSignified := fun _ =>
    S.baptismalWaterAfterEpiclesisEfficaciousSign ∧ S.anointingSynonymAndConfirmationChrismation
  pentecostEffectActive := fun _ =>
    S.pentecostRevealsFullTrinityAndInauguratesLastDays ∧
    S.churchIsSacramentNotAdditionToTrinitarianMission ∧
    S.jointMissionCompletedInChurchBodyAndSpiritTemple
  fruitActive := S.allNineFruitsOfSpiritActive
  worshippedAndGlorified := fun _ => S.spiritConsubstantialCoWorshippedGlorified
  symbolFigureHonored := fun _ => S.fireTransformingCarmelPentecost ∧ S.doveBaptismAndEucharisticColumbarium
  otStagePrepared := fun _ =>
    S.hiddenJointMissionAndPropheticScripture ∧ S.anawimPoorPreparedInPsalms
  marianFacetWitnessed := fun _ =>
    S.marySeatOfWisdomDwellingPlace ∧ S.maryNewEveUpperRoomPentecostPrayer
  knowledgeOfChristOnlyInSpirit := S.knowledgeOfChristOnlyInSpirit
  spiritTouchesHeartFirstToKindleFaith := S.spiritTouchesHeartFirstToKindleFaith
  baptismCommunicatesTrinitarianLifeFromFatherThroughSon :=
    S.baptismCommunicatesTrinitarianLifeFromFatherThroughSon
  trinitarianKnowledgeOrderSpiritToSonToFather := S.trinitarianKnowledgeOrderSpiritToSonToFather
  spiritAwakensFaithAndEternalLifeFirst := S.spiritAwakensFaithAndEternalLifeFirst
  spiritRevealedLastInDivineCondescension := S.spiritRevealedLastInDivineCondescension
  spiritConsubstantialCoWorshippedGlorified := S.spiritConsubstantialCoWorshippedGlorified
  article8FocusesOnEconomicMission := S.article8FocusesOnEconomicMission
  spiritCoWorksFromCreationToConsummation := S.spiritCoWorksFromCreationToConsummation
  revealedAndWelcomedAsPersonInEndTimes := S.revealedAndWelcomedAsPersonInEndTimes
  embodyingChristsWorkAsChurchAndResurrection := S.embodyingChristsWorkAsChurchAndResurrection
  spiritComprehendsGodDepths := S.spiritComprehendsGodDepths
  selfEffacementRevealsWordNotSelf := S.selfEffacementRevealsWordNotSelf
  worldCannotSeeWhileBelieversKnowIndwelling := S.worldCannotSeeWhileBelieversKnowIndwelling
  churchApostolicCommunionIsPlaceToKnowSpirit := S.churchApostolicCommunionIsPlaceToKnowSpirit
  spiritOfSonConsubstantialAndInseparableInTrinityAndGift :=
    S.spiritOfSonConsubstantialAndInseparableInTrinityAndGift
  personsDistinctInJointInseparableMission := S.personsDistinctInJointInseparableMission
  sonVisibleImageSpiritInvisibleRevealer := S.christVisibleImageRevealedBySpirit
  jesusAnointedWithSpiritFromIncarnation := S.jesusAnointedWithSpiritFromIncarnation
  glorifiedChristSendsSpiritSharingGlory := S.glorifiedChristSendsSpiritSharingGlory
  adoptedChildrenUnitedToChristInBody := S.adoptedChildrenUnitedToChristInBody
  noGapBetweenSonAndSpiritContact := S.noGapBetweenSonAndSpiritContact
  holySpiritProperNameProfessedInBaptism := S.holySpiritProperNameProfessedInBaptism
  ruahBreathWindSignifiesTranscendentNewness := S.ruahBreathWindSignifiesTranscendentNewness
  jointTermsRemoveEquivocationWithCreaturelySpirit :=
    S.jointTermsRemoveEquivocationWithCreaturelySpirit
  paracleteConsolerTitleWithJesusFirstConsoler := S.paracleteConsolerTitleWithJesusFirstConsoler
  spiritOfTruthTitle := S.spiritOfTruthTitle
  apostolicPaulineAndPetrineSpiritTitles := S.apostolicPaulineAndPetrineSpiritTitles
  baptismalWaterAfterEpiclesisEfficaciousSign := S.baptismalWaterAfterEpiclesisEfficaciousSign
  baptizedAndGivenToDrinkOfOneSpirit := S.baptizedAndGivenToDrinkOfOneSpirit
  spiritLivingWaterFromCrucifiedChristToEternalLife :=
    S.spiritLivingWaterFromCrucifiedChristToEternalLife
  anointingSynonymAndConfirmationChrismation := S.anointingSynonymAndConfirmationChrismation
  jesusHumanityWhollyAnointedFromConceptionToResurrection :=
    S.jesusHumanityWhollyAnointedFromConceptionToResurrection
  uniqueMessiahAnointingSurpassingOldCovenantKings :=
    S.jesusHumanityWhollyAnointedFromConceptionToResurrection
  victoriousChristPoursSpiritBuildingWholeChrist :=
    S.victoriousChristPoursSpiritBuildingWholeChrist
  fathersSealOnChristAndBelievers := S.fathersSealOnChristAndBelievers
  sphragisSignifiesIndelibleUnrepeatableCharacter :=
    S.sphragisSignifiesIndelibleUnrepeatableCharacter
  jesusAndApostlesImpartSpiritByLayingOnHands := S.jesusAndApostlesImpartSpiritByLayingOnHands
  churchPreservesLayingHandsInSacramentalEpicleses :=
    S.churchPreservesLayingHandsInSacramentalEpicleses
  wordAndBreathOriginOfAllCreatures := S.wordAndBreathOriginOfAllCreatures
  consubstantialSpiritRulesSanctifiesPreservesCreation :=
    S.consubstantialSpiritRulesSanctifiesPreservesCreation
  twoHandsSonAndSpiritFashionedManAndImpressedForm :=
    S.twoHandsSonAndSpiritFashionedManAndImpressedForm
  sinDisfiguredImageAndDeprivedOfLikeness := S.sinDisfiguredImageAndDeprivedOfLikeness
  abrahamicPromiseInauguratesLikenessRestoration := S.abrahamicPromiseAndInheritanceGuarantee
  sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit :=
    S.sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit
  mosaicLawGivenAsPedagogueToChrist := S.mosaicLawGivenAsPedagogueToChrist
  lawAlonePowerlessToSaveWithoutDivineLikeness := S.lawAlonePowerlessToSaveWithoutDivineLikeness
  lawAwakensSinAwarenessAndLongingForSpirit := S.lawAwakensSinAwarenessAndLongingForSpirit
  maryPreparedBySheerGraceConceivedWithoutSin := S.maryPreparedBySheerGraceConceivedWithoutSin
  daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon :=
    S.daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon
  virginConceivesAndBearsSonBySpiritPowerAndFaith :=
    S.virginConceivesAndBearsSonBySpiritPowerAndFaith
  christWholeWorkIsJointMissionOfSonAndSpirit := S.christWholeWorkIsJointMissionOfSonAndSpirit
  spiritAlludedGraduallyBeforePaschalGlorification :=
    S.spiritAlludedGraduallyBeforePaschalGlorification
  spiritTaughtOpenlyForPrayerAndWitness := S.spiritTaughtOpenlyForPrayerAndWitness
  glorificationFulfillsFathersPromiseSendingParaclete :=
    S.glorificationFulfillsFathersPromiseSendingParaclete
  spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist :=
    S.spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist
  paschalDeathAndResurrectionImmediatelyBreathesSpirit :=
    S.paschalDeathAndResurrectionImmediatelyBreathesSpirit
  jointMissionBecomesMissionOfChurch := S.jointMissionBecomesMissionOfChurch
  pentecostFulfillsPassoverWithPersonalAbundantOutpouring :=
    S.pentecostFulfillsPassoverWithPersonalAbundantOutpouring
  pentecostRevealsFullTrinityAndInauguratesLastDays :=
    S.pentecostRevealsFullTrinityAndInauguratesLastDays
  kingdomInheritedNotConsummatedSharedInFaith := S.kingdomInheritedNotConsummatedSharedInFaith
  byzantinePentecostDoxologyTrueLightTrinity := S.byzantinePentecostDoxologyTrueLightTrinity
  godIsLoveFirstGiftPouredIntoHeartsBySpirit := S.godIsLoveFirstGiftPouredIntoHeartsBySpirit
  firstEffectForgivenessOfSinsRestoresLikenessToBaptized :=
    S.firstEffectForgivenessOfSinsRestoresLikenessToBaptized
  pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife :=
    S.pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife
  childrenBearFruitOfSpiritViaSelfRenunciation := S.childrenBearFruitOfSpiritViaSelfRenunciation
  spiritRestoresParadiseAdoptsFilialSharesGlory := S.spiritRestoresParadiseAdoptsFilialSharesGlory
  jointMissionCompletedInChurchBodyAndSpiritTemple :=
    S.jointMissionCompletedInChurchBodyAndSpiritTemple
  spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist :=
    S.spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist
  churchIsSacramentNotAdditionToTrinitarianMission :=
    S.churchIsSacramentNotAdditionToTrinitarianMission
  undividedSpiritBlendsManyIntoOneBodyUnity := S.undividedSpiritBlendsManyIntoOneBodyUnity
  headPoursSpiritThroughSacramentsToMembers :=
    S.headPoursSpiritThroughSacramentsToVivifyOrganizeWitnessOffer
  sacramentalMightyWorksBearFruitInMoralLife := S.sacramentalMightyWorksBearFruitInNewMoralLife
  fireTransformingCarmelPentecost := S.fireTransformingCarmelPentecost
  cloudAndLightTheophanies := S.cloudAndLightTheophanies
  fingerWritingHeartsVeniCreator := S.fingerWritingHeartsVeniCreator
  doveBaptismAndEucharisticColumbarium := S.doveBaptismAndEucharisticColumbarium
  hiddenJointMissionAndPropheticScripture := S.hiddenJointMissionAndPropheticScripture
  abrahamicPromiseAndInheritanceGuarantee := S.abrahamicPromiseAndInheritanceGuarantee
  theophaniesRevealingAndConcealingWord := S.theophaniesRevealingAndConcealingWord
  davidicPromiseSpiritKingdomForPoor := S.davidicPromiseSpiritKingdomForPoor
  exilePurificationAndRemnantChurch := S.exilePurificationAndRemnantChurch
  convergingMessiahAndNewSpiritLines := S.convergingMessiahAndNewSpiritLines
  jesseShootSevenfoldGifts := S.jesseShootSevenfoldGifts
  servantSongSelfGivingSpirit := S.servantSongSelfGivingSpirit
  isaiah61MessianicAnointing := S.isaiah61MessianicAnointing
  endTimeNewHeartNewLawOracle := S.endTimeNewHeartNewLawOracle
  anawimPoorPreparedInPsalms := S.anawimPoorPreparedInPsalms
  johnFilledInWombAtVisitation := S.johnFilledInWombAtVisitation
  johnElijahFireForerunner := S.johnElijahFireForerunner
  johnProphetCycleConclusionLambWitness := S.johnProphetCycleConclusionLambWitness
  johnBaptismPrefiguringWaterSpiritNewBirth := S.johnBaptismPrefiguringWaterSpiritNewBirth
  marySeatOfWisdomDwellingPlace := S.marySeatOfWisdomDwellingPlace
  maryBurningBushDefinitiveTheophany := S.maryBurningBushDefinitiveTheophany
  maryGathersHumbleFirstFruits := S.maryGathersHumbleFirstFruits
  maryNewEveUpperRoomPentecostPrayer := S.maryNewEveUpperRoomPentecostPrayer
  spiritMasterOfPrayerIntercedingWeakness := S.spiritMasterOfPrayerIntercedingWeakness
  gal46CausalSonshipAndAbbaCry := S.gal46SonsCryAbbaFather
  beginningToEndEverySonSendingJointlySendsSpirit := S.beginningToEndOfTimeInseparableMission
  otPreparationsCompletedInMaryAndEmmanuelMt1_23 :=
    S.spiritCompletesAllPreparationsInMaryGivingEmmanuel
  consecratedAsMessiahAtIncarnationPs2 := S.consecratedAsChristBySpiritAtIncarnationPs2
  constitutedLordAndChristActs2_36OnApostlesAndChurch :=
    S.constitutedLordAndChristPouringSpiritOnApostlesAndChurch
  churchHerselfSacramentBuildingAnimatingSanctifying :=
    churchHerselfSacramentBuildingAnimatingSanctifying

/--
@provenance ccc_id=683 span=0..1014 register=R1_ONTOLOGY
@provenance ccc_id=708 span=0..357 register=R3_DEONTIC
@provenance ccc_id=722 span=0..599 register=R1_ONTOLOGY
@provenance ccc_id=735 span=0..294 register=R1_ONTOLOGY
@provenance ccc_id=741 span=0..256 register=R4_PASTORAL
Lifts `BlindB`'s `HolySpiritBody` paired with Track A's `MoralAct` (`708`),
`GraceFreeWillCooperation` (`722`), `23` `LiturgicalPrayerAnchor`s with
`disposesToOpenReception = true` + empty-footnote `707`, and Kernel alignment into
`CanonicalHolySpiritBody`.
-/
theorem blindB_withDeonticAndLiturgicalEnrichment_implies_canonicalBody
    (S : HolySpiritSystem) (hB : HolySpiritBody S)
    (jointMissionOp : S.trinity.OperationAdExtra)
    (believerMemberEntity : S.analogical.Entity)
    (marianCooperation : GraceFreeWillCooperation)
    (sinfulTransgressionAct : MoralAct)
    (lpaAnchors : List LiturgicalPrayerAnchor)
    (pa707Anchor : PastoralAnchor)
    (churchHerselfSacramentBuildingAnimatingSanctifying : Prop)
    (hAlign :
      S.hypostatic.trinity = S.trinity ∧
      S.spiritGivenLife.grace = S.spiritGraceGift ∧
      S.spiritFruitCooperation.grace = S.spiritGraceGift ∧
      S.spiritFruitCooperation.freedom = S.spiritWalkFreedom ∧
      S.trinity.actsAdExtra S.trinity.father jointMissionOp ∧
      S.trinity.actsAdExtra S.trinity.son jointMissionOp ∧
      S.trinity.actsAdExtra S.trinity.holySpirit jointMissionOp ∧
      S.analogical.isCreature believerMemberEntity)
    (hKernel :
      S.creationGoodness.isCanonical = true ∧
      S.humanNature.isCanonical = true ∧
      S.originalSin.isCanonical = true ∧
      S.hypostatic.isCanonical = true ∧
      S.ecclesial.isCanonical = true ∧
      S.eschatological.isCanonical = true ∧
      S.spiritGivenLife.isActive = true ∧
      S.spiritGivenLife.faith = true ∧
      S.spiritGivenLife.charity = true ∧
      S.creatorProfile.isInfinite = true ∧
      S.creatorProfile.isSimple = true ∧
      S.creatorProfile.isEternal = true ∧
      S.trinity.ousiaOf S.trinity.holySpirit = S.trinity.ousiaOf S.trinity.father)
    (hDeonticAndMarian :
      marianCooperation.isAuthenticMerit = true ∧
      marianCooperation.grace.gratuitouslyGiven = true ∧
      marianCooperation.freedom.freeConsent = true ∧
      sinfulTransgressionAct.isDeliberate = true ∧
      sinfulTransgressionAct.object.isIntrinsicallyDisordered = true ∧
      sinfulTransgressionAct.evaluateObjective = .morallyEvil ∧
      S.spiritWalkCharityAct.evaluateObjective = .morallyGood)
    (hSacExtra :
      S.holyOrdersSealConfig.isFruitful = true ∧
      S.baptismWaterConfig.sacrament.hasCharacter = true ∧
      S.confirmationChrismConfig.sacrament.hasCharacter = true ∧
      S.holyOrdersSealConfig.sacrament.hasCharacter = true ∧
      S.eucharistCommunionConfig.sacrament.hasCharacter = false)
    (hPastoral :
      lpaAnchors.length = 23 ∧
      (∀ l ∈ lpaAnchors, l.disposesToOpenReception = true) ∧
      pa707Anchor.node.cccId = 707 ∧
      pa707Anchor.node.footnotes = []) :
    CanonicalHolySpiritBody
      (blindBToCanonical S jointMissionOp believerMemberEntity
        marianCooperation sinfulTransgressionAct lpaAnchors pa707Anchor
        churchHerselfSacramentBuildingAnimatingSanctifying) := by
  have hc3 := hB.chapter3Intro
  have h1 := hc3.spiritPriorityInFaithAndBaptism
  have h2 := hc3.progressiveTrinitarianCondescension
  have h3 := hc3.consubstantialPersonInEconomicExposition
  have h4 := hc3.creationToEndTimesEmbodiedConsummation
  have hid := hB.identityTitlesAndSymbols
  have hd1 := hid.divineSelfEffacementAndIndwelling
  have hd2 := hid.eightEcclesialRecognitionLoci
  have hd3 := hid.consubstantialJointMission
  have hd4 := hid.immediateAnointingAndFilialAdoption
  have hd5 := hid.properNameAndAnalogicalPurification
  have hd6 := hid.paracleteAndSpiritOfTruth
  have hd7 := hid.apostolicScripturalTitles
  have hd8 := hid.baptismalWaterSacramentalEpiclesis
  have hd9 := hid.messianicAnointingAndWholeChrist
  have hd10 := hid.indelibleSealAcrossThreeCharacterSacraments
  have hd11 := hid.impositionOfHandsInSacramentalEpicleses
  have hcr := hB.creationImageLawAndMary
  have hcr1 := hcr.wordAndBreathOriginAndPreservation
  have hcr2 := hcr.twoHandsFashionCompositeHumanity
  have hcr3 := hcr.imageRetainedAndLikenessRestoredInSpirit
  have hcr4 := hcr.lawAsPedagoguePowerlessWithoutSpirit
  have hcr5 := hcr.immaculatePreparationAndDaughterOfZion
  have hcr6 := hcr.virginalFruitfulnessBySpiritAndFaith
  have hpp := hB.paschalPentecostAndChurch
  have hpp1 := hpp.christWholeWorkJointMission
  have hpp2 := hpp.gradualPrePaschalDisclosure
  have hpp3 := hpp.farewellPromiseAndParacleteOffice
  have hpp4 := hpp.paschalOutbreathingAndEcclesialMission
  have hpp5 := hpp.pentecostAbundantPersonalOutpouring
  have hpp6 := hpp.pentecostTrinityRevelationAndLastDays
  have hpp7 := hpp.godIsLoveFirstGift
  have hpp8 := hpp.forgivenessOfSinsAndRestoredLikeness
  have hpp9 := hpp.trinitarianCharityPledgeOfNewLife
  have hpp10 := hpp.fruitOfSpiritRenunciationAndFilialAdoption
  have hpp11 := hpp.jointMissionCompletedInChurchAndEucharist
  have hpp12 := hpp.churchSacramentOfTrinitarianCommunion
  have hpp13 := hpp.headCommunicatesSpiritThroughSacraments
  have hpp14 := hpp.sacramentalWorksYieldNewMoralLife
  have hpa := hB.pastoralAnchoring
  have hp1 := hpa.allTwentyFourPresent
  have hp2 := hpa.pastoralSecondaryThemes
  have hBodyGood : S.humanNature.bodyIsGood = true :=
    (compositeHumanNature_blocks_substance_dualism_and_traducianism S.humanNature hKernel.2.1).2.2.2.2.2.2.1
  have hSinBits := originalSin_privation_preserves_nature_goodness S.originalSin hKernel.2.2.1
  have hHypBits := hypostaticUnion_blocks_five_christological_heresies S.hypostatic hKernel.2.2.2.1
  have hHypOwn := (hypostaticUnion_distinct_natures_one_person S.hypostatic).2.2
  have hEcclMark := (ecclesial_four_marks_and_petrine_foundation S.ecclesial hKernel.2.2.2.2.1).1
  have hPrimSust : S.creationGoodness.primaryCause.sustainsInBeing = true := by
    have hc := hKernel.1
    simp only [CreationGoodness.isCanonical, Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1.1.2
  have hPrimEx : S.creationGoodness.primaryCause.exNihilo = true :=
    (creationGoodness_exNihilo_and_good S.creationGoodness hKernel.1).1
  have h732R4 : adjNode732.secondaryRegisters = [.R4_PASTORAL] := rfl
  have h732Lit : adjNode732.footnotes.any (fun f => f.category == .LITURGICAL) = true := rfl
  have hTypoAll : adjHolySpiritTypoAnchors.all
      (fun t => !t.fulfillmentCccIds.isEmpty && t.fulfillmentCccIds.all validParagraphId) = true := rfl
  have hNodesEq : S.clusterNodes = adjHolySpiritNodes := hB.nodesMatchStructure
  exact
    { nodesMatchStructure := hNodesEq
      kernelCoherence :=
        ⟨hAlign.1, hKernel.2.2.2.1, rfl, hKernel.1, hKernel.2.1, hKernel.2.2.1,
         hKernel.2.2.2.2.1, hKernel.2.2.2.2.2.1, hAlign.2.1, hAlign.2.2.1, hAlign.2.2.2.1⟩
      chapter3Intro683_686 :=
        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
         hKernel.2.2.2.2.2.2.1, hcr4.2.2.2.2.2.2.2.2.2,
         hKernel.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2,
         h1.2.2.2.2.1, hd5.2.2.2.2.2.2.2.2.2, h1.2.2.2.2.2.1, hd8.2.2.2.2.2.2.1,
         hd8.2.2.2.2.2.2.2.1,
         h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
         fun _ => ⟨h2.1, h2.2.1⟩,
         h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2,
         h3.1, h3.1, h3.1,
         h4.1, h4.2.1, h4.2.2.1,
         hAlign.2.2.2.2.1, hAlign.2.2.2.2.2.1, hAlign.2.2.2.2.2.2.1⟩
      identityTitlesAndSymbols687_699 :=
        ⟨hd1.1, hd1.2.1, hd1.2.2, hd2.1,
         fun l => hd2.2.1 (locusAToB l),
         hd3.1, hd3.2.1, hd3.2.2.1, hHypOwn, hd3.2.2.2.2.2.2,
         hd4.1, hd4.2.1, hd4.2.2.1, hd4.2.2.2.1,
         hd5.1, hd5.2.1, hd5.2.2.1,
         hd5.2.2.2.1, hd5.2.2.2.2.1, hd5.2.2.2.2.2.1,
         hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2.2.1,
         hd6.1, hd6.2, hd7,
         fun _ => ⟨hd5.1, hd6.1, hd6.2, hd7⟩,
         hd8.1, hd8.2.1, hd8.2.2.1,
         hd8.2.2.2.2.1, hd8.2.2.2.2.2.2.2.2,
         hd9.1, hd9.2.1, hd9.2.1, hd9.2.2.1,
         hHypBits.2.2.1, hHypBits.2.2.2.1,
         hd9.2.2.2.1, hd11.2.2.1, hd11.2.2.2.2.1, hd9.2.2.2.2.1, hd9.2.2.2.2.2.1, hd9.2.2.2.2.2.2,
         hd10.1, hd10.2.1,
         hSacExtra.2.1, hSacExtra.2.2.1,
         hd10.2.2.1, hd11.2.2.2.1, hd11.2.2.2.2.2,
         hd10.2.2.2.1, hd10.2.2.2.2, hSacExtra.1, hSacExtra.2.2.2.1,
         hd11.1, hd11.2.1,
         fun _ => ⟨hd8.1, hd9.1⟩⟩
      creationImageLawAndMary703_723 :=
        ⟨hcr1.1, hcr1.2.1,
         hKernel.2.2.2.2.2.2.2.2.2.1, hKernel.2.2.2.2.2.2.2.2.2.2.1, hKernel.2.2.2.2.2.2.2.2.2.2.2.1,
         hPrimEx, hPrimSust, hKernel.2.2.2.2.2.2.2.2.2.2.2.2,
         hcr2.1, hBodyGood,
         hcr3.1, hp2.2.2.2.2.2.1, hcr3.2.1,
         hSinBits.1, hSinBits.2.1, hcr3.2.2.1, hcr3.2.2.2.1,
         hcr4.1, hcr4.2.1, hcr4.2.2.1,
         hcr4.2.2.2.1, hcr4.2.2.2.2.1,
         hcr4.2.2.2.2.2.1, hcr4.2.2.2.2.2.2.1, hcr4.2.2.2.2.2.2.2.1,
         hDeonticAndMarian.2.2.2.1, hDeonticAndMarian.2.2.2.2.1, hDeonticAndMarian.2.2.2.2.2.1,
         hcr5.1, hcr5.2.1, hcr5.2.2,
         hDeonticAndMarian.1, hDeonticAndMarian.2.1, hDeonticAndMarian.2.2.1, hcr6⟩
      paschalPentecostAndChurch727_740 :=
        ⟨hpp1, hpp2.1, hpp2.2, hpp3.1, hpp3.2, hpp4.1, hpp4.2, hpp5,
         hpp6.1, hpp6.2.1, hpp6.2.2, h732R4, h732Lit,
         hpp7.1, hpp7.2.1, hpp7.2.2, hKernel.2.2.2.2.2.2.2.2.1,
         hpp8.1, hpp9.1,
         hpp9.2.1, hpp9.2.2, hDeonticAndMarian.2.2.2.2.2.2,
         hpp10.1, hpp10.2.1, hpp10.2.2.1, hpp10.2.2.2.1, hpp10.2.2.2.2.1,
         hpp10.2.2.2.2.2.1, hpp10.2.2.2.2.2.2,
         hpp11.1, hpp11.2.1, hpp13.2,
         hpp11.2.2.1, hSacExtra.2.2.2.2,
         hpp11.2.2.2.1, hpp11.2.2.2.2.1, hpp11.2.2.2.2.2,
         hpp12.1, hpp12.2,
         hd5.2.2.2.1, hAlign.2.2.2.2.2.2.2,
         hEcclMark, hpp13.1, hpp14,
         fun _ => ⟨hpp6.1, hpp12.1, hpp11.1⟩⟩
      pastoralAnchorsIntact :=
        ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2,
         hPastoral.1, hPastoral.2.1, hPastoral.2.2.1, hPastoral.2.2.2,
         rfl, hTypoAll,
         fun _ => ⟨hp2.1, hp2.2.2.2.1⟩,
         fun _ => ⟨hp2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         fun _ => ⟨hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                   hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2.1,
         hp2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY
@provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Unconditional `InBrief742, 744, 747` and modulo-bridge `InBrief743, 745, 746`
equivalence between `CanonicalHolySpiritModel` and `BlindA.Pillar1.HolySpirit`.
-/
theorem canonical_inBrief_iff_blindA_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief742 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief742 A) ∧
    (InBrief743 M ↔
      (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief743 A ∧
       M.beginningToEndEverySonSendingJointlySendsSpirit)) ∧
    (InBrief744 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief744 A) ∧
    (InBrief745 M ↔
      (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief745 A ∧
       M.consecratedAsMessiahAtIncarnationPs2)) ∧
    (InBrief746 M ↔
      (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief746 A ∧
       M.constitutedLordAndChristActs2_36OnApostlesAndChurch)) ∧
    (InBrief747 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief747 A) := by
  intro A
  have hc42 := body_directly_entails_inBrief742_core M hBody
  have hc43 := body_directly_entails_inBrief743_core M hBody
  have hc44 := body_directly_entails_inBrief744_core M hBody
  have hc45 := body_directly_entails_inBrief745_core M hBody
  have hc46 := body_directly_entails_inBrief746_core M hBody
  have hc47 := body_directly_entails_inBrief747_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨hc42.2.1, hc42.2.2.1, hc42.2.2.2.1, rfl, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc42.1, hc42.2.1, hc42.2.2.1, hc42.2.2.2.1, hc42.2.2.2.2.1, hc42.2.2.2.2.2,
        h.1.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨FormalCCC.BlindA.Pillar1.HolySpirit.body_directly_entails_inBrief743 A,
        h.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc43.1, hc43.2.1, hc43.2.2.1, hc43.2.2.2.1, hc43.2.2.2.2.1, hc43.2.2.2.2.2.1,
        hc43.2.2.2.2.2.2, h.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc44.1, hc44.2.2.1, hc44.2.2.2.2.1, hc44.2.2.2.2.2, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc44.1, hc44.2.1, hc44.2.2.1, hc44.2.2.2.1, hc44.2.2.2.2.1, hc44.2.2.2.2.2,
        h.1.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨FormalCCC.BlindA.Pillar1.HolySpirit.body_directly_entails_inBrief745 A,
        h.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc45.1, hc45.2.1, hc45.2.2.1, hc45.2.2.2.1, hc45.2.2.2.2.1, hc45.2.2.2.2.2, h.2⟩
  · constructor
    · intro h
      exact ⟨FormalCCC.BlindA.Pillar1.HolySpirit.body_directly_entails_inBrief746 A,
        h.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc46.1, hc46.2.1, hc46.2.2.1, hc46.2.2.2.1, hc46.2.2.2.2.1, hc46.2.2.2.2.2.1,
        hc46.2.2.2.2.2.2, h.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, hc47.2.1, hc47.2.2.2.1, hc47.2.2.2.2.1, hc47.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc47.1, hc47.2.1, hc47.2.2.1, hc47.2.2.2.1, hc47.2.2.2.2.1, hc47.2.2.2.2.2.1,
        hc47.2.2.2.2.2.2.1, hc47.2.2.2.2.2.2.2, h.1.2.2.2.2.2⟩

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=743 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=744 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=745 span=0..121 register=R1_ONTOLOGY
@provenance ccc_id=746 span=0..181 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all six *In Brief* propositions (`CCC 742..747`)
between `CanonicalHolySpiritModel` and `BlindA.Pillar1.HolySpirit`,
parameterized by `IP-1461`, `IP-1463`, `IP-1464`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1461 : IP1461_UniversalCosmicTimeJointMissionBridge M.trinity M.jointMissionOp
      M.personsDistinctInJointInseparableMission
      (M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      (M.pentecostEffectActive .lastDaysChurchTimeOpened)
      M.beginningToEndEverySonSendingJointlySendsSpirit)
    (hip1463 : IP1463_Ps2_6_7RoyalMessianicConsecrationBridge M.christology
      (M.jesusAnointedWithSpiritFromIncarnation ∧
       M.jesusHumanityWhollyAnointedFromConceptionToResurrection)
      (M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      M.consecratedAsMessiahAtIncarnationPs2)
    (hip1464 : IP1464_Acts2_36LordChristAndApostolicOutpouringBridge M.christology
      (M.glorifiedChristSendsSpiritSharingGlory ∧
       M.paschalDeathAndResurrectionImmediatelyBreathesSpirit)
      (M.victoriousChristPoursSpiritBuildingWholeChrist ∧
       M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring)
      (M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
       M.headPoursSpiritThroughSacramentsToMembers)
      M.constitutedLordAndChristActs2_36OnApostlesAndChurch) :
    let A := toBlindADoctrine M hBody
    (InBrief742 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief742 A) ∧
    (InBrief743 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief743 A) ∧
    (InBrief744 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief744 A) ∧
    (InBrief745 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief745 A) ∧
    (InBrief746 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief746 A) ∧
    (InBrief747 M ↔ FormalCCC.BlindA.Pillar1.HolySpirit.InBrief747 A) := by
  have hcore := canonical_inBrief_iff_blindA_core M hBody
  have h43 := body_entails_inBrief743 M hBody hip1461
  have h45 := body_entails_inBrief745 M hBody hip1463
  have h46 := body_entails_inBrief746 M hBody hip1464
  refine ⟨hcore.1, ?_, hcore.2.2.1, ?_, ?_, hcore.2.2.2.2.2⟩
  · constructor
    · intro h; exact (hcore.2.1.mp h).1
    · intro _; exact h43
  · constructor
    · intro h; exact (hcore.2.2.2.1.mp h).1
    · intro _; exact h45
  · constructor
    · intro h; exact (hcore.2.2.2.2.1.mp h).1
    · intro _; exact h46

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Unconditional `InBrief742..746` and modulo-`IP-1465` `InBrief747` equivalence
between `CanonicalHolySpiritModel` and `BlindB.Pillar1.HolySpirit`.
-/
theorem canonical_inBrief_iff_blindB_core
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M) :
    let S := toBlindBSystem M hBody
    (InBrief742 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief742 S) ∧
    (InBrief743 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief743 S) ∧
    (InBrief744 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief744 S) ∧
    (InBrief745 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief745 S) ∧
    (InBrief746 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief746 S) ∧
    (InBrief747 M ↔
      (FormalCCC.BlindB.Pillar1.HolySpirit.InBrief747 S ∧
       M.churchHerselfSacramentBuildingAnimatingSanctifying)) := by
  intro S
  have hc42 := body_directly_entails_inBrief742_core M hBody
  have hc43 := body_directly_entails_inBrief743_core M hBody
  have hc44 := body_directly_entails_inBrief744_core M hBody
  have hc45 := body_directly_entails_inBrief745_core M hBody
  have hc46 := body_directly_entails_inBrief746_core M hBody
  have hc47 := body_directly_entails_inBrief747_core M hBody
  have hBB := canonicalBody_implies_blindB M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨hc42.1, hc42.2.2.2.2.1, hc42.2.2.2.2.2, h.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc42.1, hc42.2.1, hc42.2.2.1, hc42.2.2.2.1, hc42.2.2.2.2.1,
        hc42.2.2.2.2.2, h.2.2.2⟩
  · constructor
    · intro h; exact ⟨hc43.2.2.1, hc43.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc43.1, hc43.2.1, hc43.2.2.1, hc43.2.2.2.1, hc43.2.2.2.2.1,
        hc43.2.2.2.2.2.1, hc43.2.2.2.2.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc44.2.1, hc44.2.2.2.1, h.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc44.1, hc44.2.1, hc44.2.2.1, hc44.2.2.2.1, hc44.2.2.2.2.1,
        hc44.2.2.2.2.2, h.2.2.2⟩
  · constructor
    · intro h; exact ⟨hc45.2.2.1, hc45.2.2.2.1, h.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc45.1, hc45.2.1, hc45.2.2.1, hc45.2.2.2.1, hc45.2.2.2.2.1,
        hc45.2.2.2.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨hc46.2.2.1, hc46.2.2.2.1, hc46.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc46.1, hc46.2.1, hc46.2.2.1, hc46.2.2.2.1, hc46.2.2.2.2.1,
        hc46.2.2.2.2.2.1, hc46.2.2.2.2.2.2, h.2.2.2⟩
  · constructor
    · intro h
      exact ⟨FormalCCC.BlindB.Pillar1.HolySpirit.body_entails_inBrief_747 S hBB,
        h.2.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc47.1, hc47.2.1, hc47.2.2.1, hc47.2.2.2.1, hc47.2.2.2.2.1,
        hc47.2.2.2.2.2.1, hc47.2.2.2.2.2.2.1, hc47.2.2.2.2.2.2.2, h.2⟩

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all six *In Brief* propositions (`CCC 742..747`)
between `CanonicalHolySpiritModel` and `BlindB.Pillar1.HolySpirit`,
parameterized by `IP-1465`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1465 : IP1465_ChurchItselfSacramentOfTrinityCommunionBridge
      M.ecclesial M.eucharistSupremeCfg
      (M.churchIsSacramentNotAdditionToTrinitarianMission ∧
       M.pentecostEffectActive .oneUndividedBodyMissionSacrament)
      M.headPoursSpiritThroughSacramentsToMembers
      M.churchHerselfSacramentBuildingAnimatingSanctifying) :
    let S := toBlindBSystem M hBody
    (InBrief742 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief742 S) ∧
    (InBrief743 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief743 S) ∧
    (InBrief744 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief744 S) ∧
    (InBrief745 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief745 S) ∧
    (InBrief746 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief746 S) ∧
    (InBrief747 M ↔ FormalCCC.BlindB.Pillar1.HolySpirit.InBrief747 S) := by
  have hcore := canonical_inBrief_iff_blindB_core M hBody
  have h47 := body_entails_inBrief747 M hBody hip1465
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, ?_⟩
  constructor
  · intro h; exact (hcore.2.2.2.2.2.mp h).1
  · intro _; exact h47

/--
@provenance ccc_id=742 span=0..110 register=R1_ONTOLOGY
@provenance ccc_id=747 span=0..171 register=R1_ONTOLOGY
Transitive `BlindA ↔ BlindB` correspondence across all six *In Brief* summaries
(`CCC 742..747`) mediated by `CanonicalHolySpiritModel` and parameterized explicitly by
`IP-1461`, `IP-1463`, `IP-1464`, `IP-1465`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalHolySpiritModel) (hBody : CanonicalHolySpiritBody M)
    (hip1461 : IP1461_UniversalCosmicTimeJointMissionBridge M.trinity M.jointMissionOp
      M.personsDistinctInJointInseparableMission
      (M.otStagePrepared .hiddenInspirationLawProphetsWritings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      (M.pentecostEffectActive .lastDaysChurchTimeOpened)
      M.beginningToEndEverySonSendingJointlySendsSpirit)
    (hip1463 : IP1463_Ps2_6_7RoyalMessianicConsecrationBridge M.christology
      (M.jesusAnointedWithSpiritFromIncarnation ∧
       M.jesusHumanityWhollyAnointedFromConceptionToResurrection)
      (M.uniqueMessiahAnointingSurpassingOldCovenantKings ∧
       M.christWholeWorkIsJointMissionOfSonAndSpirit)
      M.consecratedAsMessiahAtIncarnationPs2)
    (hip1464 : IP1464_Acts2_36LordChristAndApostolicOutpouringBridge M.christology
      (M.glorifiedChristSendsSpiritSharingGlory ∧
       M.paschalDeathAndResurrectionImmediatelyBreathesSpirit)
      (M.victoriousChristPoursSpiritBuildingWholeChrist ∧
       M.pentecostFulfillsPassoverWithPersonalAbundantOutpouring)
      (M.marianFacetWitnessed .newEveUpperRoomPentecostPrayer ∧
       M.headPoursSpiritThroughSacramentsToMembers)
      M.constitutedLordAndChristActs2_36OnApostlesAndChurch)
    (hip1465 : IP1465_ChurchItselfSacramentOfTrinityCommunionBridge
      M.ecclesial M.eucharistSupremeCfg
      (M.churchIsSacramentNotAdditionToTrinitarianMission ∧
       M.pentecostEffectActive .oneUndividedBodyMissionSacrament)
      M.headPoursSpiritThroughSacramentsToMembers
      M.churchHerselfSacramentBuildingAnimatingSanctifying) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief742 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief742 S) ∧
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief743 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief743 S) ∧
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief744 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief744 S) ∧
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief745 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief745 S) ∧
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief746 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief746 S) ∧
    (FormalCCC.BlindA.Pillar1.HolySpirit.InBrief747 A ↔
      FormalCCC.BlindB.Pillar1.HolySpirit.InBrief747 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody hip1461 hip1463 hip1464
  have hB := canonical_inBrief_iff_blindB M hBody hip1465
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.symm.trans hB.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.HolySpirit
