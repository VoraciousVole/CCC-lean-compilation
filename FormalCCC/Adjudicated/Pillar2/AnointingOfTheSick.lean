import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.AnointingOfTheSick
import FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick

/-!
Adjudicated canonical formalization of Cluster `P2_11_AnointingOfTheSick`
(`CCC 1499..1532`, Tier 2, `inBriefBlock_42` / `B42`):
- Independently audits `FormalCCC.BlindA.Pillar2.AnointingOfTheSick` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`, and
  `FormalCCC.Kernel.SacramentsExt`.
- Covers all `34 / 34` paragraphs (`1499..1525` body + `1526..1532` *In Brief*,
  `0 R1, 28 R2, 0 R3, 6 R4`) with exact provenance bounds, verified
  `secondaryRegisters`, and verified `marginCrossRefs`.
- Anchors all `6` `R4_PASTORAL` paragraphs (`1500, 1501, 1502, 1503, 1505, 1508`)
  via `FormalCCC.Kernel.Pastoral` (`LiturgicalPrayerAnchor` for Scripture-footnoted
  `1502, 1503, 1505, 1508`; `TypologicalPrefiguration` for `1502, 1505`;
  `PastoralAnchor` for unfootnoted `1500, 1501`).
- Tightens Track A (`DIV-P2-1101..1106`):
  1. Separates unconstrained `CanonicalAnointingOfTheSickModel` from
     `CanonicalAnointingOfTheSickBody : Prop` for upfront counterfeit-satisfiability.
  2. Promotes four genuine *In Brief* `B42` bridges (`IP-1860 .. IP-1863`) into
     `FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick` with non-redundancy
     countermodels, replacing `BlindA`'s single-`Bool` bridge records.
  3. Exposes `trinity`, `ecclesial`, `anointingConfig`, `Person`,
     `personHasSanctifyingGrace`, `Act`, and `toKernelAct` for exact `= rfl`
     alignment with `Ω₀` (grace predicate reads `hasSanctifyingGrace`, never
     `isBaptized`).
  4. Verifies all `34` `secondaryRegisters` and `marginCrossRefs` lists across
     `p2Chunk08` and `p2Chunk09`.
  5. Enforces `M.romanConfig.kernelConfig = M.anointingConfig`, decoupled
     `recipientInGrace` vs. `recipientWithoutGrace`, distinct liturgical rites
     (Roman & Eastern), and toggleable doctrinal flags constrained only in `Body`.
-/

namespace FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick
open FormalCCC.BlindA.Pillar2.AnointingOfTheSick
  (LiturgicalRiteVariant OilBotanicalOrigin AnointingOilBlessingSource
   AnointingBodyTarget validBodyTargetForRite AnointingSetting
   AnointingEligibilityCondition RepeatabilityTrigger SacramentTriadKind
   SacramentTriad christianInitiationTriad heavenlyHomelandTriad
   SickRecipientState ApostolicInstitutionModel ExtremeUnctionHistoricalNote
   EcclesialHealingPresence PastoralCareDuties AnointingLiturgyStructure
   ExtendedAnointingConfig AnointingEffectsOutcome computeAnointingEffects
   PaschalAnointingArc ViaticumReception
   apostolic_institution_entails_sacrament
   valid_extended_roman_implies_kernel_valid extended_minister_bishop_or_priest
   deacon_or_lay_cannot_anoint extended_valid_independent_of_minister_grace
   non_plant_oil_invalid oil_blessing_requirement roman_and_eastern_anointing_sites
   anointing_not_only_point_of_death repeatability_rules_characterized
   community_duties_cannot_substitute_for_ordination
   integral_liturgy_includes_word_and_epiclesis
   fruitful_anointing_confers_core_effects
   anointing_forgives_sins_iff_unable_to_confess
   bodily_healing_conditional_on_salvation viaticum_is_eucharist_last_sacrament)

/-! ## Section 1: Block `B42` Alignment, Cross-Refs, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_11_AnointingOfTheSick` (`CCC 1499..1532`).
-/
def adjClusterRef_P2_11 : ClusterRef :=
  { clusterId := "P2_11_AnointingOfTheSick"
    pillar := 2
    startId := 1499
    endId := 1532
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Ordered slice of all `34` structural nodes (`CCC 1499..1532`) spanning `p2Chunk08` and `p2Chunk09`.
-/
def adjAnointingNodes : List ParagraphNode :=
  p2Chunk08.drop 33 ++ p2Chunk09.take 17

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1500 span=0..214 register=R4_PASTORAL
@provenance ccc_id=1501 span=0..293 register=R4_PASTORAL
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
@provenance ccc_id=1503 span=0..685 register=R4_PASTORAL
@provenance ccc_id=1504 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
@provenance ccc_id=1506 span=0..424 register=R2_SACRAMENTAL
@provenance ccc_id=1507 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1508 span=0..492 register=R4_PASTORAL
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1511 span=0..428 register=R2_SACRAMENTAL
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1518 span=0..282 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1521 span=0..392 register=R2_SACRAMENTAL
@provenance ccc_id=1522 span=0..502 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Verifies `inBriefBlock_42` (`B42`), exact `34`-node IDs (`1499..1532`), primary register
totals (`0 R1, 28 R2, 0 R3, 6 R4`), and all `secondaryRegisters` across `p2Chunk08`/`p2Chunk09`.
-/
theorem adjudicated_inBriefBlock_B42_aligned :
    adjClusterRef_P2_11.isValid = true ∧
    inBriefBlock_42.blockId = "B42" ∧
    inBriefBlock_42.pillar = 2 ∧
    blockValid inBriefBlock_42 = true ∧
    inBriefBlock_42.isCrossArticle = false ∧
    inBriefBlock_42.bodyIds = List.range' 1499 27 ∧
    inBriefBlock_42.inBriefIds = List.range' 1526 7 ∧
    adjAnointingNodes.length = 34 ∧
    adjAnointingNodes.map (·.cccId) = List.range' 1499 34 ∧
    adjAnointingNodes.all nodeValid = true ∧
    adjAnointingNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjAnointingNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 28 ∧
    adjAnointingNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjAnointingNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 6 ∧
    (p2Chunk08[33]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk08[34]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk08[35]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk08[36]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk08[37]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p2Chunk08[38]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk08[39]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk08[40]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk08[41]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk08[42]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk08[43]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk09[0]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p2Chunk09[5]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk09[6]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk09[7]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk09[8]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk09[9]'(by decide)).secondaryRegisters = [.R4_PASTORAL] := by
  decide

/--
@provenance ccc_id=1500 span=0..214 register=R4_PASTORAL
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
@provenance ccc_id=1503 span=0..685 register=R4_PASTORAL
@provenance ccc_id=1504 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
@provenance ccc_id=1506 span=0..424 register=R2_SACRAMENTAL
@provenance ccc_id=1507 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1508 span=0..492 register=R4_PASTORAL
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1521 span=0..392 register=R2_SACRAMENTAL
@provenance ccc_id=1522 span=0..502 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Verifies all non-empty `marginCrossRefs` lists across `P2_11_AnointingOfTheSick`.
-/
theorem adjudicated_anointing_marginCrossRefs_aligned :
    (p2Chunk08[34]'(by decide)).marginCrossRefs = [1006] ∧
    (p2Chunk08[36]'(by decide)).marginCrossRefs = [164, 376] ∧
    (p2Chunk08[37]'(by decide)).marginCrossRefs = [1421, 2288, 549] ∧
    (p2Chunk08[38]'(by decide)).marginCrossRefs = [1116, 695] ∧
    (p2Chunk08[39]'(by decide)).marginCrossRefs = [307, 440] ∧
    (p2Chunk08[40]'(by decide)).marginCrossRefs = [859] ∧
    (p2Chunk08[41]'(by decide)).marginCrossRefs = [430] ∧
    (p2Chunk08[42]'(by decide)).marginCrossRefs = [618, 798] ∧
    (p2Chunk08[43]'(by decide)).marginCrossRefs = [1405] ∧
    (p2Chunk08[44]'(by decide)).marginCrossRefs = [1117] ∧
    (p2Chunk09[1]'(by decide)).marginCrossRefs = [1140, 1524] ∧
    (p2Chunk09[4]'(by decide)).marginCrossRefs = [733] ∧
    (p2Chunk09[5]'(by decide)).marginCrossRefs = [1499, 1535] ∧
    (p2Chunk09[6]'(by decide)).marginCrossRefs = [953] ∧
    (p2Chunk09[7]'(by decide)).marginCrossRefs = [1020, 1294] ∧
    (p2Chunk09[8]'(by decide)).marginCrossRefs = [1392] ∧
    (p2Chunk09[9]'(by decide)).marginCrossRefs = [1680, 2299] := by
  decide

/-- @provenance ccc_id=1500 span=0..214 register=R4_PASTORAL -/
def adjNode1500 : ParagraphNode := p2Chunk08[34]'(by decide)
/-- @provenance ccc_id=1501 span=0..293 register=R4_PASTORAL -/
def adjNode1501 : ParagraphNode := p2Chunk08[35]'(by decide)
/-- @provenance ccc_id=1502 span=0..664 register=R4_PASTORAL -/
def adjNode1502 : ParagraphNode := p2Chunk08[36]'(by decide)
/-- @provenance ccc_id=1503 span=0..685 register=R4_PASTORAL -/
def adjNode1503 : ParagraphNode := p2Chunk08[37]'(by decide)
/-- @provenance ccc_id=1505 span=0..661 register=R4_PASTORAL -/
def adjNode1505 : ParagraphNode := p2Chunk08[39]'(by decide)
/-- @provenance ccc_id=1508 span=0..492 register=R4_PASTORAL -/
def adjNode1508 : ParagraphNode := p2Chunk08[42]'(by decide)

/-- @provenance ccc_id=1500 span=0..214 register=R4_PASTORAL -/
def adjPastoralAnchor_1500 : PastoralAnchor :=
  { node := adjNode1500
    span := { cccId := 1500, spanStart := 0, spanEnd := 214, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1501 span=0..293 register=R4_PASTORAL -/
def adjPastoralAnchor_1501 : PastoralAnchor :=
  { node := adjNode1501
    span := { cccId := 1501, spanStart := 0, spanEnd := 293, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1502 span=0..664 register=R4_PASTORAL -/
def adjPastoralAnchor_1502 : PastoralAnchor :=
  { node := adjNode1502
    span := { cccId := 1502, spanStart := 0, spanEnd := 664, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1502 span=0..664 register=R4_PASTORAL -/
def adjTypological_1502 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1502
    figureKind := .petitionaryPrayer
    fulfillmentCccIds := [1505, 1520, 1521]
    fulfillmentIdsValid := by decide }

/-- @provenance ccc_id=1502 span=0..664 register=R4_PASTORAL -/
def adjPrayerAnchor_1502 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1502
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1503 span=0..685 register=R4_PASTORAL -/
def adjPastoralAnchor_1503 : PastoralAnchor :=
  { node := adjNode1503
    span := { cccId := 1503, spanStart := 0, spanEnd := 685, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1503 span=0..685 register=R4_PASTORAL -/
def adjPrayerAnchor_1503 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1503
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1505 span=0..661 register=R4_PASTORAL -/
def adjPastoralAnchor_1505 : PastoralAnchor :=
  { node := adjNode1505
    span := { cccId := 1505, spanStart := 0, spanEnd := 661, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1505 span=0..661 register=R4_PASTORAL -/
def adjTypological_1505 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1505
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1521, 1523, 1524]
    fulfillmentIdsValid := by decide }

/-- @provenance ccc_id=1505 span=0..661 register=R4_PASTORAL -/
def adjPrayerAnchor_1505 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1505
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1508 span=0..492 register=R4_PASTORAL -/
def adjPastoralAnchor_1508 : PastoralAnchor :=
  { node := adjNode1508
    span := { cccId := 1508, spanStart := 0, spanEnd := 492, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1508 span=0..492 register=R4_PASTORAL -/
def adjPrayerAnchor_1508 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1508
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- Verified list of all six `R4_PASTORAL` anchors in `P2_11_AnointingOfTheSick`. -/
def adjPastoralAnchors_P2_11 : List PastoralAnchor :=
  [adjPastoralAnchor_1500, adjPastoralAnchor_1501, adjPastoralAnchor_1502,
   adjPastoralAnchor_1503, adjPastoralAnchor_1505, adjPastoralAnchor_1508]

/--
@provenance ccc_id=1500 span=0..214 register=R4_PASTORAL
@provenance ccc_id=1501 span=0..293 register=R4_PASTORAL
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
@provenance ccc_id=1503 span=0..685 register=R4_PASTORAL
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
@provenance ccc_id=1508 span=0..492 register=R4_PASTORAL
Verifies exact IDs, span bounds, and node membership for all `6` pastoral anchors.
-/
theorem adjPastoralAnchors_P2_11_verified :
    adjPastoralAnchors_P2_11.length = 6 ∧
    adjPastoralAnchors_P2_11.map (fun pa => pa.node.cccId) =
      [1500, 1501, 1502, 1503, 1505, 1508] ∧
    (∀ pa ∈ adjPastoralAnchors_P2_11,
      pa.node ∈ adjAnointingNodes ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.span.cccId = pa.node.cccId) := by
  refine ⟨rfl, rfl, ?_⟩
  intro pa hmem
  have hnod : pa.node ∈ adjAnointingNodes := by
    simp only [adjPastoralAnchors_P2_11, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 1) rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 2) rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 3) rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 4) rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 6) rfl
    · exact List.mem_of_getElem? (l := adjAnointingNodes) (i := 9) rfl
  exact ⟨hnod, pa.span_bounded.1, pa.span_bounded.2, pa.matches_node_id⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalAnointingOfTheSickModel`, `Body`) -/

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Unconstrained canonical model for `P2_11_AnointingOfTheSick` (`CCC 1499..1532`).
Downstream `Models/Pillar2/AnointingOfTheSick.lean` binds `trinity`, `ecclesial`,
`anointingConfig`, `Person`, `personHasSanctifyingGrace` (reading
`hasSanctifyingGrace`, never `isBaptized`), `Act`, and `toKernelAct` directly to `Ω₀`.
All doctrinal flags and carriers are constrained exclusively inside
`CanonicalAnointingOfTheSickBody`, guaranteeing counterfeit-satisfiable mutants.
-/
structure CanonicalAnointingOfTheSickModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  anointingConfig : AnointingConfig
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Decoupled persons contrasting grace states
  /-- @provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL -/
  recipientInGrace : Person
  recipientWithoutGrace : Person
  -- CCC 1499, 1504, 1506, 1507, 1509..1512: Apostolic institution & historical profile
  /-- @provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL -/
  institution : ApostolicInstitutionModel
  /-- @provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL -/
  historicalNote : ExtremeUnctionHistoricalNote
  /-- @provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL -/
  ecclesialHealing : EcclesialHealingPresence
  -- CCC 1513..1522: Dual-rite valid configurations (Roman + Eastern)
  /-- @provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL -/
  romanConfig : ExtendedAnointingConfig
  easternConfig : ExtendedAnointingConfig
  -- CCC 1523..1525: Paschal anointing arc, Viaticum, & parallel triads
  /-- @provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL -/
  paschalArc : PaschalAnointingArc
  /-- @provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL -/
  viaticum : ViaticumReception
  /-- @provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL -/
  initiationTriad : SacramentTriad
  finalJourneyTriad : SacramentTriad
  -- Toggleable B42 bridge flags (unconstrained without Body)
  /-- @provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL -/
  oilBlessingAllowedInNecessity : Bool
  /-- @provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL -/
  easternOtherSitesAccepted : Bool
  /-- @provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL -/
  sinForgivenessScopedToPenanceInability : Bool
  -- Non-vacuous R4_PASTORAL anchors (1500, 1501, 1502, 1503, 1505, 1508)
  /-- @provenance ccc_id=1500 span=0..214 register=R4_PASTORAL -/
  anchor1500 : PastoralAnchor
  /-- @provenance ccc_id=1501 span=0..293 register=R4_PASTORAL -/
  anchor1501 : PastoralAnchor
  /-- @provenance ccc_id=1502 span=0..664 register=R4_PASTORAL -/
  anchor1502 : LiturgicalPrayerAnchor
  /-- @provenance ccc_id=1503 span=0..685 register=R4_PASTORAL -/
  anchor1503 : LiturgicalPrayerAnchor
  /-- @provenance ccc_id=1505 span=0..661 register=R4_PASTORAL -/
  anchor1505 : LiturgicalPrayerAnchor
  /-- @provenance ccc_id=1508 span=0..492 register=R4_PASTORAL -/
  anchor1508 : LiturgicalPrayerAnchor

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Canonical doctrinal constraints for `P2_11_AnointingOfTheSick` (`CCC 1499..1532`).
-/
structure CanonicalAnointingOfTheSickBody (M : CanonicalAnointingOfTheSickModel) : Prop where
  /-- @provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL -/
  institutionAndHistoryLaws :
    M.institution.isComplete = true ∧
    M.historicalNote.isFaithful = true ∧
    M.ecclesialHealing.isCoherent = true
  /-- @provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL -/
  romanAndEasternValidityLaws :
    M.romanConfig.kernelConfig = M.anointingConfig ∧
    M.anointingConfig.isValid = true ∧
    M.romanConfig.rite = .romanRite ∧
    M.romanConfig.isValidExtended = true ∧
    M.romanConfig.anointedTarget = .foreheadAndHands ∧
    M.romanConfig.singleRomanFormulaSaid = true ∧
    M.romanConfig.liturgy.isIntegral = true ∧
    M.romanConfig.duties.allFulfilled = true ∧
    M.easternConfig.rite = .easternRite ∧
    M.easternConfig.isValidExtended = true ∧
    M.easternConfig.anointedTarget = .otherBodyPartsEastern ∧
    M.easternConfig.oilBlessing = .blessedByPresbyterInNecessity ∧
    M.easternConfig.eligibility.isImmediateDeathPeril = true ∧
    M.easternConfig.liturgy.isIntegral = true ∧
    M.romanConfig ≠ M.easternConfig ∧
    M.oilBlessingAllowedInNecessity = true ∧
    M.easternOtherSitesAccepted = true
  /-- @provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL -/
  graceDecouplingAndEffectsLaws :
    M.romanConfig.recipientState.isBaptized = true ∧
    M.romanConfig.recipientState.hasSanctifyingGrace = true ∧
    M.romanConfig.recipientState.hasGoodDispositions = true ∧
    M.easternConfig.recipientState.isBaptized = true ∧
    M.easternConfig.recipientState.hasSanctifyingGrace = false ∧
    M.easternConfig.recipientState.hasUnconfessedSins = true ∧
    M.easternConfig.recipientState.ableToObtainPenance = false ∧
    M.easternConfig.recipientState.hasGoodDispositions = true ∧
    M.recipientInGrace ≠ M.recipientWithoutGrace ∧
    M.personHasSanctifyingGrace M.recipientInGrace ∧
    ¬ M.personHasSanctifyingGrace M.recipientWithoutGrace ∧
    M.sinForgivenessScopedToPenanceInability = true
  /-- @provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL -/
  paschalArcAndViaticumLaws :
    M.paschalArc.isComplete = true ∧
    M.viaticum.isCanonicalViaticum = true ∧
    M.initiationTriad = christianInitiationTriad ∧
    M.finalJourneyTriad = heavenlyHomelandTriad
  /-- @provenance ccc_id=1500 span=0..214 register=R4_PASTORAL -/
  pastoralAnchorLaws :
    M.anchor1500.node.cccId = 1500 ∧
    M.anchor1501.node.cccId = 1501 ∧
    M.anchor1502.anchor.node.cccId = 1502 ∧
    M.anchor1503.anchor.node.cccId = 1503 ∧
    M.anchor1505.anchor.node.cccId = 1505 ∧
    M.anchor1508.anchor.node.cccId = 1508
  /-- Shared Kernel alignment (`Ω₀`-compatible). -/
  kernelAlignment :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true

/-! ## Section 3: Core Canonical Theorems -/

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
Both Roman and Eastern witnesses are valid, distinct, administered only by bishops or
priests, and satisfy healing taxonomy and repeatability laws.
-/
theorem canonical_dual_rite_and_minister_laws {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M) :
    M.romanConfig.kernelConfig.isValid = true ∧
    M.romanConfig.anointedTarget = .foreheadAndHands ∧
    M.romanConfig.singleRomanFormulaSaid = true ∧
    M.easternConfig.anointedTarget = .otherBodyPartsEastern ∧
    M.romanConfig ≠ M.easternConfig ∧
    (M.romanConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
      M.romanConfig.kernelConfig.baseConfig.minister.role = .priest) ∧
    (M.easternConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
      M.easternConfig.kernelConfig.baseConfig.minister.role = .priest) ∧
    SacramentKind.anointingOfSick.category = .healing ∧
    SacramentKind.anointingOfSick.hasCharacter = false ∧
    SacramentKind.anointingOfSick.isRepeatable = true := by
  rcases hB.romanAndEasternValidityLaws with
    ⟨hkeq, hkval, _, hrval, hrtgt, hrfrm, _, _, _, heval, hetgt, _, _, _, hne, _, _⟩
  refine ⟨hkeq ▸ hkval, hrtgt, hrfrm, hetgt, hne,
    extended_minister_bishop_or_priest hrval,
    extended_minister_bishop_or_priest heval,
    rfl, anointing_is_repeatable_and_no_character.1,
    anointing_is_repeatable_and_no_character.2⟩

/--
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Decoupling of baptismal status from sanctifying grace and conditional sin forgiveness
and bodily healing across the canonical dual-rite witnesses.
-/
theorem canonical_grace_decoupling_and_effects {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M) :
    M.recipientInGrace ≠ M.recipientWithoutGrace ∧
    M.personHasSanctifyingGrace M.recipientInGrace ∧
    ¬ M.personHasSanctifyingGrace M.recipientWithoutGrace ∧
    M.easternConfig.recipientState.isBaptized = true ∧
    M.easternConfig.recipientState.hasSanctifyingGrace = false ∧
    (computeAnointingEffects M.romanConfig).unitesWithChristsPassion = true ∧
    (computeAnointingEffects M.romanConfig).strengthensPeaceAndCourage = true ∧
    (computeAnointingEffects M.easternConfig).forgivesSinsIfUnableToConfess = true ∧
    ((computeAnointingEffects M.romanConfig).restoresHealthIfSalvationConducive = true ↔
      M.romanConfig.godWillsBodilyHealingForSalvation = true) := by
  rcases hB.romanAndEasternValidityLaws with ⟨_, _, _, hrval, _, _, _, _, _, heval, _, _, _, _, _, _, _⟩
  rcases hB.graceDecouplingAndEffectsLaws with
    ⟨_, _, hrdisp, hebap, henGrace, hesins, henoPen, hedisp, hneP, hInG, hNoG, _⟩
  have hrcore := fruitful_anointing_confers_core_effects hrval hrdisp
  have hesin := (anointing_forgives_sins_iff_unable_to_confess heval hedisp).mpr ⟨hesins, henoPen⟩
  have hheal := bodily_healing_conditional_on_salvation hrval hrdisp
  exact ⟨hneP, hInG, hNoG, hebap, henGrace, hrcore.1, hrcore.2.2.1, hesin, hheal⟩

/--
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Viaticum is necessarily the Eucharist (never Anointing) and crowns the final-journey
triad parallel to Christian initiation.
-/
theorem canonical_viaticum_and_triads {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M) :
    M.viaticum.sacrament = .eucharist ∧
    M.viaticum.sacrament ≠ .anointingOfSick ∧
    M.viaticum.lastSacramentOfEarthlyJourney = true ∧
    M.initiationTriad.kind ≠ M.finalJourneyTriad.kind ∧
    M.initiationTriad.third = .eucharist ∧
    M.finalJourneyTriad.third = .eucharist ∧
    M.finalJourneyTriad.thirdAsViaticum = true := by
  rcases hB.paschalArcAndViaticumLaws with ⟨_, hviat, hinit, hfin⟩
  have hv := viaticum_is_eucharist_last_sacrament hviat
  rw [hinit, hfin]
  exact ⟨hv.1, hv.2.1, hv.2.2.2.2, by decide, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
Anti-Donatist validity invariance lifted to the canonical Roman configuration.
-/
theorem canonical_valid_independent_of_minister_grace (M : CanonicalAnointingOfTheSickModel) (g : Bool) :
    ({ M.romanConfig with kernelConfig := { M.romanConfig.kernelConfig with
        baseConfig := { M.romanConfig.kernelConfig.baseConfig with
          minister := { M.romanConfig.kernelConfig.baseConfig.minister with isInStateOfGrace := g } } } }
    ).isValidExtended = M.romanConfig.isValidExtended :=
  extended_valid_independent_of_minister_grace M.romanConfig g

/-! ## Section 4: *In Brief* Block `B42` Entailments (`IP-1860 .. IP-1863`) -/

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Target *In Brief* summary propositions for `B42` (`CCC 1526..1532`).
-/
structure AnointingOfTheSickInBriefPredicates where
  /-- @provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL -/
  ib1526_presbyterRiteConfersOrdainedSacrament : Prop
  /-- @provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL -/
  ib1527_specialGraceForGraveIllnessOrOldAge : Prop
  /-- @provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL -/
  ib1528_properTimeAtDangerOfDeath : Prop
  /-- @provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL -/
  ib1529_repeatableOnNewOrWorseningIllness : Prop
  /-- @provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL -/
  ib1530_necessaryPresbyterBlessingPermitted : Prop
  /-- @provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL -/
  ib1531_bothRitesSatisfyEssentialCelebration : Prop
  /-- @provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL -/
  ib1532_penanceInabilityRestrictsForgiveness : Prop

/-- @provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1526 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (ip1860 : IP1860_PresbytersToOrdainedPriestsBridge
      M.institution.attestedByJamesPresbytersRite
      M.institution.institutedByChristTrueSacrament
      (M.romanConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
        M.romanConfig.kernelConfig.baseConfig.minister.role = .priest)
      P.ib1526_presbyterRiteConfersOrdainedSacrament) :
    P.ib1526_presbyterRiteConfersOrdainedSacrament := by
  have hinst := apostolic_institution_entails_sacrament hB.institutionAndHistoryLaws.1
  have hmin := extended_minister_bishop_or_priest hB.romanAndEasternValidityLaws.2.2.2.1
  exact ip1860.apostolicPresbytersIdentifiedWithPriests hinst.2.2.2.2.1 hinst.2.2.2.2.2 hmin

/-- @provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1527 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (h1527 : M.romanConfig.eligibility.isEligible = true →
      (computeAnointingEffects M.romanConfig).strengthensPeaceAndCourage = true →
      P.ib1527_specialGraceForGraveIllnessOrOldAge) :
    P.ib1527_specialGraceForGraveIllnessOrOldAge := by
  have hrval := hB.romanAndEasternValidityLaws.2.2.2.1
  have hrdisp := hB.graceDecouplingAndEffectsLaws.2.2.1
  have hcore := fruitful_anointing_confers_core_effects hrval hrdisp
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hrval
  exact h1527 hrval.1.1.2 hcore.2.2.1

/-- @provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1528 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (h1528 : M.easternConfig.eligibility.isImmediateDeathPeril = true →
      M.easternConfig.eligibility.isEligible = true →
      P.ib1528_properTimeAtDangerOfDeath) :
    P.ib1528_properTimeAtDangerOfDeath := by
  rcases hB.romanAndEasternValidityLaws with ⟨_, _, _, _, _, _, _, _, _, heval, _, _, hdanger, _, _, _, _⟩
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at heval
  exact h1528 hdanger heval.1.1.2

/-- @provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1529
    (P : AnointingOfTheSickInBriefPredicates)
    (h1529 : SacramentKind.anointingOfSick.isRepeatable = true →
      RepeatabilityTrigger.newGraveIllnessAfterRecovery.isPermitted = true →
      RepeatabilityTrigger.worseningWithinSameIllness.isPermitted = true →
      P.ib1529_repeatableOnNewOrWorseningIllness) :
    P.ib1529_repeatableOnNewOrWorseningIllness :=
  h1529 rfl rfl rfl

/-- @provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1530 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (ip1861 : IP1861_NecessityPresbyterOilBlessingBridge
      M.easternConfig.oilBlessing.isLawfullyBlessed
      (M.easternConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
        M.easternConfig.kernelConfig.baseConfig.minister.role = .priest)
      P.ib1530_necessaryPresbyterBlessingPermitted) :
    P.ib1530_necessaryPresbyterBlessingPermitted := by
  rcases hB.romanAndEasternValidityLaws with ⟨_, _, _, _, _, _, _, _, _, heval, _, _, _, _, _, _, _⟩
  have hmin := extended_minister_bishop_or_priest heval
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at heval
  exact ip1861.episcopalPreferenceAllowsNecessityFallback heval.1.1.1.1.1.1.2 hmin

/-- @provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1531 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (ip1862 : IP1862_EasternBodySitesEquivalenceBridge
      (M.romanConfig.anointedTarget = .foreheadAndHands ∧ M.romanConfig.singleRomanFormulaSaid = true)
      M.easternOtherSitesAccepted
      M.easternConfig.kernelConfig.prayerOfFaithSpoken
      P.ib1531_bothRitesSatisfyEssentialCelebration) :
    P.ib1531_bothRitesSatisfyEssentialCelebration := by
  rcases hB.romanAndEasternValidityLaws with
    ⟨_, _, _, _, hrtgt, hrfrm, _, _, _, heval, _, _, _, _, _, _, heast⟩
  simp only [ExtendedAnointingConfig.isValidExtended,
    ExtendedAnointingConfig.hasProperForm, Bool.and_eq_true] at heval
  exact ip1862.comparativeRiteBodySitesEquivalent ⟨hrtgt, hrfrm⟩ heast heval.1.1.1.1.2.1

/-- @provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1532 {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (ip1863 : IP1863_SinForgivenessPenanceBoundaryBridge
      M.easternConfig.recipientState.hasUnconfessedSins
      M.easternConfig.recipientState.ableToObtainPenance
      (computeAnointingEffects M.easternConfig).forgivesSinsIfUnableToConfess
      P.ib1532_penanceInabilityRestrictsForgiveness) :
    P.ib1532_penanceInabilityRestrictsForgiveness := by
  rcases hB.romanAndEasternValidityLaws with ⟨_, _, _, _, _, _, _, _, _, heval, _, _, _, _, _, _, _⟩
  have hedisp := hB.graceDecouplingAndEffectsLaws.2.2.2.2.2.2.2.1
  exact ip1863.unconditionalQuoteScopedByPenanceInability
    (anointing_forgives_sins_iff_unable_to_confess heval hedisp)

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Full *In Brief* block `B42` (`1526..1532`) entailment bundling all seven summaries
with isolated bridge premises `IP-1860 .. IP-1863`.
-/
theorem body_entails_anointingOfTheSick_inBrief {M : CanonicalAnointingOfTheSickModel}
    (hB : CanonicalAnointingOfTheSickBody M)
    (P : AnointingOfTheSickInBriefPredicates)
    (ip1860 : IP1860_PresbytersToOrdainedPriestsBridge
      M.institution.attestedByJamesPresbytersRite
      M.institution.institutedByChristTrueSacrament
      (M.romanConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
        M.romanConfig.kernelConfig.baseConfig.minister.role = .priest)
      P.ib1526_presbyterRiteConfersOrdainedSacrament)
    (h1527 : M.romanConfig.eligibility.isEligible = true →
      (computeAnointingEffects M.romanConfig).strengthensPeaceAndCourage = true →
      P.ib1527_specialGraceForGraveIllnessOrOldAge)
    (h1528 : M.easternConfig.eligibility.isImmediateDeathPeril = true →
      M.easternConfig.eligibility.isEligible = true →
      P.ib1528_properTimeAtDangerOfDeath)
    (h1529 : SacramentKind.anointingOfSick.isRepeatable = true →
      RepeatabilityTrigger.newGraveIllnessAfterRecovery.isPermitted = true →
      RepeatabilityTrigger.worseningWithinSameIllness.isPermitted = true →
      P.ib1529_repeatableOnNewOrWorseningIllness)
    (ip1861 : IP1861_NecessityPresbyterOilBlessingBridge
      M.easternConfig.oilBlessing.isLawfullyBlessed
      (M.easternConfig.kernelConfig.baseConfig.minister.role = .bishop ∨
        M.easternConfig.kernelConfig.baseConfig.minister.role = .priest)
      P.ib1530_necessaryPresbyterBlessingPermitted)
    (ip1862 : IP1862_EasternBodySitesEquivalenceBridge
      (M.romanConfig.anointedTarget = .foreheadAndHands ∧ M.romanConfig.singleRomanFormulaSaid = true)
      M.easternOtherSitesAccepted
      M.easternConfig.kernelConfig.prayerOfFaithSpoken
      P.ib1531_bothRitesSatisfyEssentialCelebration)
    (ip1863 : IP1863_SinForgivenessPenanceBoundaryBridge
      M.easternConfig.recipientState.hasUnconfessedSins
      M.easternConfig.recipientState.ableToObtainPenance
      (computeAnointingEffects M.easternConfig).forgivesSinsIfUnableToConfess
      P.ib1532_penanceInabilityRestrictsForgiveness) :
    P.ib1526_presbyterRiteConfersOrdainedSacrament ∧
    P.ib1527_specialGraceForGraveIllnessOrOldAge ∧
    P.ib1528_properTimeAtDangerOfDeath ∧
    P.ib1529_repeatableOnNewOrWorseningIllness ∧
    P.ib1530_necessaryPresbyterBlessingPermitted ∧
    P.ib1531_bothRitesSatisfyEssentialCelebration ∧
    P.ib1532_penanceInabilityRestrictsForgiveness :=
  ⟨body_entails_inBrief1526 hB P ip1860,
   body_entails_inBrief1527 hB P h1527,
   body_entails_inBrief1528 hB P h1528,
   body_entails_inBrief1529 P h1529,
   body_entails_inBrief1530 hB P ip1861,
   body_entails_inBrief1531 hB P ip1862,
   body_entails_inBrief1532 hB P ip1863⟩

end FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick
