import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.ImplicitPremises.Pillar2.LiturgyWorkOfTrinity

/-!
Adjudicated canonical formalization of Cluster `P2_02_LiturgyWorkOfTrinity`
(`CCC 1077..1112`, Tier 1, `inBriefBlock_34` / `B34`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `36/36` paragraphs (`1077..1109` body + `1110..1112` *In Brief*)
   with exact register counts (`R1=17, R2=7, R3=0, R4=12`) and verified
   `@provenance` tags strictly within Pillar 2 (`1077..1112`).
2. Anchors all `12` `R4_PASTORAL` paragraphs (`1079, 1080, 1081, 1090, 1093,
   1094, 1095, 1096, 1100, 1101, 1102, 1109`) to `p2Chunk00` via
   `Kernel.PastoralAnchor`, keeping `LiturgicalPrayerAnchor` on the two
   scripture-backed nodes (`1094, 1109`), correcting `1093`'s over-specific
   `jordanCrossing` attribution (`DIV-P2-0201`), and keeping `TaggedPastoralAnchor`
   genre metadata.
3. Unifies `BlindA`'s `Prop`-based relational structures and strict blessing-polarity
   separation (`1078`, `DIV-P2-0204`) with `BlindB`'s quantitative Paschal counters
   (`1085`), 4-stage `ApostolicLinkStage` chain (`1086..1087`), 3-field
   `HeartDisposition` (`1098`), `PerceptibleSignBundle` (`1084`), `EpiclesisTarget`
   (`1105..1109`), and `CommunionAxis` (`1108`).
4. Leaves `CanonicalLiturgyWorkOfTrinityModel` completely unconstrained (only data
   carriers, predicates, and `Prop` fields) so downstream heresy mutants
   (`M_heretic : CanonicalLiturgyWorkOfTrinityModel`) are counterfeit-satisfiable
   without `CanonicalLiturgyWorkOfTrinityBody` and genuinely refuted by `Body`.
5. Designs shared Kernel fields (`trinity`, `analogical`, `hypostaticUnion`,
   `ecclesial`, `eschatology`, `Person`, `personHasSanctifyingGrace`,
   `personIsBaptized`, `exemplarSacramentCfg`) for direct `= rfl` projection from
   `Ω₀` (`CanonicalUniverse`).
6. Isolates all four uncovered *In Brief* `B34` bridge premises strictly inside
   `FormalCCC.ImplicitPremises.Pillar2.LiturgyWorkOfTrinity` (`IP-1680..IP-1683`).
-/

namespace FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.LiturgyWorkOfTrinity

/-! ## Section 0: Re-Exported Domain Taxonomies (`BlindA` & `BlindB` Unified) -/

abbrev BlindASys := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.LiturgyWorkOfTrinitySystem
abbrev BlindBDoc := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.LiturgyWorkOfTrinityBody

abbrev BlessingPolarity := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.BlessingPolarity
abbrev SalvationHistoryEpoch := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.SalvationHistoryEpoch
abbrev LiturgicalMovement := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.LiturgicalMovement
abbrev ChristPresenceMode := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.ChristPresenceMode
abbrev BlindBPresenceMode := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.ChristPresenceMode
abbrev SpiritLiturgyOperation := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.SpiritLiturgyOperation
abbrev BlindBSpiritPhase := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.SpiritOperationPhase
abbrev RetainedOldCovenantElement := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.RetainedOldCovenantElement
abbrev TypologicalPairKind := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.TypologicalPairKind
abbrev PassoverOrientation := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.PassoverOrientation
abbrev KeyLiturgicalSeason := FormalCCC.BlindA.Pillar2.LiturgyWorkOfTrinity.KeyLiturgicalSeason

abbrev PastoralGenreTag := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.PastoralGenreTag
abbrev TaggedPastoralAnchor := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.TaggedPastoralAnchor
abbrev HistoricalEventKind := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.HistoricalEventKind
abbrev ApostolicLinkStage := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.ApostolicLinkStage
abbrev EpiclesisTarget := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.EpiclesisTarget
abbrev CommunionAxis := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.CommunionAxis
abbrev HeartDisposition := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.HeartDisposition
abbrev PerceptibleSignBundle := FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.PerceptibleSignBundle

/-! ## Section 1: Cluster `B34` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Cluster descriptor for `P2_02_LiturgyWorkOfTrinity` (`CCC 1077..1112`).
-/
def adjClusterRef_P2_02 : ClusterRef :=
  { clusterId := "P2_02_LiturgyWorkOfTrinity"
    pillar := 2
    startId := 1077
    endId := 1112
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Ordered slice of all `36` structural nodes (`CCC 1077..1112`) from `p2Chunk00[11..46]`.
-/
def adjLiturgyNodes : List ParagraphNode :=
  (p2Chunk00.drop 11).take 36

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Alignment theorem verifying `inBriefBlock_34` (`B34`), exact `36`-node range,
and exact primary register counts (`17 R1_ONTOLOGY`, `7 R2_SACRAMENTAL`,
`0 R3_DEONTIC`, `12 R4_PASTORAL`).
-/
theorem adjudicated_inBriefBlock_B34_aligned :
    adjClusterRef_P2_02.isValid = true ∧
    inBriefBlock_34.blockId = "B34" ∧
    inBriefBlock_34.pillar = 2 ∧
    blockValid inBriefBlock_34 = true ∧
    inBriefBlock_34.isCrossArticle = false ∧
    inBriefBlock_34.bodyIds = List.range' 1077 33 ∧
    inBriefBlock_34.inBriefIds = [1110, 1111, 1112] ∧
    adjLiturgyNodes.length = 36 ∧
    adjLiturgyNodes.map (·.cccId) = List.range' 1077 36 ∧
    adjLiturgyNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 17 ∧
    adjLiturgyNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 7 ∧
    adjLiturgyNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjLiturgyNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 12 ∧
    adjLiturgyNodes.all nodeValid = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=1079 span=0..251 register=R4_PASTORAL -/
def adjPastoralAnchor_1079 : PastoralAnchor :=
  { node := p2Chunk00[13]'(by decide)
    span := { cccId := 1079, spanStart := 0, spanEnd := 251, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1079 span=0..251 register=R4_PASTORAL -/
def adjTaggedPastoral_1079 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1079
    genre := .redemptiveArcOverview
    linksToTrinitarianAgent := .father }

/-- @provenance ccc_id=1080 span=0..485 register=R4_PASTORAL -/
def adjPastoralAnchor_1080 : PastoralAnchor :=
  { node := p2Chunk00[14]'(by decide)
    span := { cccId := 1080, spanStart := 0, spanEnd := 485, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1080 span=0..485 register=R4_PASTORAL -/
def adjTypology_1080_creation : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1080
    figureKind := .creationWaters
    fulfillmentCccIds := [1082, 1084]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1081 span=0..478 register=R4_PASTORAL -/
def adjPastoralAnchor_1081 : PastoralAnchor :=
  { node := p2Chunk00[15]'(by decide)
    span := { cccId := 1081, spanStart := 0, spanEnd := 478, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1081 span=0..478 register=R4_PASTORAL -/
def adjTypology_1081_exodus : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1081
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1085, 1093, 1103]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1090 span=0..556 register=R4_PASTORAL -/
def adjPastoralAnchor_1090 : PastoralAnchor :=
  { node := p2Chunk00[24]'(by decide)
    span := { cccId := 1090, spanStart := 0, spanEnd := 556, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1090 span=0..556 register=R4_PASTORAL -/
def adjTaggedPastoral_1090 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1090
    genre := .eschatologicalForetaste
    linksToTrinitarianAgent := .son }

/-- @provenance ccc_id=1093 span=0..629 register=R4_PASTORAL -/
def adjPastoralAnchor_1093 : PastoralAnchor :=
  { node := p2Chunk00[27]'(by decide)
    span := { cccId := 1093, spanStart := 0, spanEnd := 629, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1093 span=0..629 register=R4_PASTORAL -/
def adjTaggedPastoral_1093 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1093
    genre := .oldTestamentWorship
    linksToTrinitarianAgent := .holySpirit }

/-- @provenance ccc_id=1094 span=0..791 register=R4_PASTORAL -/
def adjPastoralAnchor_1094 : PastoralAnchor :=
  { node := p2Chunk00[28]'(by decide)
    span := { cccId := 1094, spanStart := 0, spanEnd := 791, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1094 span=0..791 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1094 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1094
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1094 span=0..791 register=R4_PASTORAL -/
def adjTypology_1094_floodArk : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1094
    figureKind := .floodArk
    fulfillmentCccIds := [1219, 1221]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1094 span=0..791 register=R4_PASTORAL -/
def adjTypology_1094_redSea : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1094
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1221, 1334]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1095 span=0..384 register=R4_PASTORAL -/
def adjPastoralAnchor_1095 : PastoralAnchor :=
  { node := p2Chunk00[29]'(by decide)
    span := { cccId := 1095, spanStart := 0, spanEnd := 384, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1095 span=0..384 register=R4_PASTORAL -/
def adjTaggedPastoral_1095 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1095
    genre := .liturgicalCalendarReliving
    linksToTrinitarianAgent := .holySpirit }

/-- @provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL -/
def adjPastoralAnchor_1096 : PastoralAnchor :=
  { node := p2Chunk00[30]'(by decide)
    span := { cccId := 1096, spanStart := 0, spanEnd := 1262, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL -/
def adjTaggedPastoral_1096 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1096
    genre := .jewishChristianContinuity
    linksToTrinitarianAgent := .son }

/-- @provenance ccc_id=1100 span=0..527 register=R4_PASTORAL -/
def adjPastoralAnchor_1100 : PastoralAnchor :=
  { node := p2Chunk00[34]'(by decide)
    span := { cccId := 1100, spanStart := 0, spanEnd := 527, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1100 span=0..527 register=R4_PASTORAL -/
def adjTaggedPastoral_1100 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1100
    genre := .scripturalProclamation
    linksToTrinitarianAgent := .holySpirit }

/-- @provenance ccc_id=1101 span=0..452 register=R4_PASTORAL -/
def adjPastoralAnchor_1101 : PastoralAnchor :=
  { node := p2Chunk00[35]'(by decide)
    span := { cccId := 1101, spanStart := 0, spanEnd := 452, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1101 span=0..452 register=R4_PASTORAL -/
def adjTaggedPastoral_1101 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1101
    genre := .spiritualUnderstanding
    linksToTrinitarianAgent := .holySpirit }

/-- @provenance ccc_id=1102 span=0..486 register=R4_PASTORAL -/
def adjPastoralAnchor_1102 : PastoralAnchor :=
  { node := p2Chunk00[36]'(by decide)
    span := { cccId := 1102, spanStart := 0, spanEnd := 486, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1102 span=0..486 register=R4_PASTORAL -/
def adjTaggedPastoral_1102 : TaggedPastoralAnchor :=
  { anchor := adjPastoralAnchor_1102
    genre := .faithResponseCommunion
    linksToTrinitarianAgent := .holySpirit }

/-- @provenance ccc_id=1109 span=0..576 register=R4_PASTORAL -/
def adjPastoralAnchor_1109 : PastoralAnchor :=
  { node := p2Chunk00[43]'(by decide)
    span := { cccId := 1109, spanStart := 0, spanEnd := 576, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1109 span=0..576 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1109 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1109
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1079 span=0..251 register=R4_PASTORAL
@provenance ccc_id=1080 span=0..485 register=R4_PASTORAL
@provenance ccc_id=1081 span=0..478 register=R4_PASTORAL
@provenance ccc_id=1090 span=0..556 register=R4_PASTORAL
@provenance ccc_id=1093 span=0..629 register=R4_PASTORAL
@provenance ccc_id=1094 span=0..791 register=R4_PASTORAL
@provenance ccc_id=1095 span=0..384 register=R4_PASTORAL
@provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL
@provenance ccc_id=1100 span=0..527 register=R4_PASTORAL
@provenance ccc_id=1101 span=0..452 register=R4_PASTORAL
@provenance ccc_id=1102 span=0..486 register=R4_PASTORAL
@provenance ccc_id=1109 span=0..576 register=R4_PASTORAL
Canonical collection of all twelve verified `R4_PASTORAL` anchors in `CCC 1077..1112`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1079, adjPastoralAnchor_1080, adjPastoralAnchor_1081
  , adjPastoralAnchor_1090, adjPastoralAnchor_1093, adjPastoralAnchor_1094
  , adjPastoralAnchor_1095, adjPastoralAnchor_1096, adjPastoralAnchor_1100
  , adjPastoralAnchor_1101, adjPastoralAnchor_1102, adjPastoralAnchor_1109 ]

/--
@provenance ccc_id=1079 span=0..251 register=R4_PASTORAL
@provenance ccc_id=1109 span=0..576 register=R4_PASTORAL
Every `R4_PASTORAL` anchor satisfies exact ID match, bounded span, and `R4_PASTORAL` register.
-/
theorem adjudicatedPastoralAnchors_verified :
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) =
      [1079, 1080, 1081, 1090, 1093, 1094, 1095, 1096, 1100, 1101, 1102, 1109] ∧
    adjudicatedPastoralAnchors.length = 12 ∧
    ∀ pa ∈ adjudicatedPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL := by
  refine ⟨rfl, rfl, ?_⟩
  intro pa _
  exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩

/-! ## Section 2: Locked Canonical Structures (Counterfeit-Satisfiable Model + Body + B34) -/

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1082 span=0..374 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1086 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
@provenance ccc_id=1089 span=0..246 register=R1_ONTOLOGY
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=1097 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
@provenance ccc_id=1099 span=0..268 register=R1_ONTOLOGY
@provenance ccc_id=1103 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1105 span=0..281 register=R1_ONTOLOGY
@provenance ccc_id=1106 span=0..501 register=R1_ONTOLOGY
@provenance ccc_id=1107 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Unconstrained semantic model signature for `P2_02_LiturgyWorkOfTrinity`.
Shared Kernel singletons (`trinity`, `analogical`, `hypostaticUnion`, `ecclesial`,
`eschatology`), `Person`, `personHasSanctifyingGrace`, `personIsBaptized`, and
`exemplarSacramentCfg` project directly from `Ω₀` by `= rfl`. All doctrinal
constraints live exclusively in `CanonicalLiturgyWorkOfTrinityBody` so counterfeit
heresy witnesses (`M_heretic : CanonicalLiturgyWorkOfTrinityModel`) are satisfiable.
-/
structure CanonicalLiturgyWorkOfTrinityModel where
  -- Direct `Ω₀`-compatible Kernel singletons and carriers
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  trinitarianLiturgy : TrinitarianLiturgy
  exemplarSacramentCfg : SacramentalConfig
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  personIsBaptized : Person → Prop
  dispositionOf : Person → HeartDisposition
  personOpenToFruitfulReception : Person → Prop
  -- Unconstrained domain carriers (allow 1-element collapse mutants without Body)
  BlessingAction : Type
  HistoricalEvent : Type
  ApostolicAgent : Type
  Celebration : Type
  PassoverRite : Type
  -- Father blessing data (`1077..1083`)
  /-- @provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY -/
  blessingPolarity : BlessingAction → BlessingPolarity
  blessingOrigin : BlessingAction → trinity.DivineHypostasis
  isDivineWordAndGift : BlessingAction → Prop
  isHumanAdorationAndThanksgiving : BlessingAction → Prop
  isBlessingOfCreation : BlessingAction → Prop
  isBlessingOfSalvation : BlessingAction → Prop
  divineBlessingSample : BlessingAction
  humanBlessingSample : BlessingAction
  epochHasDivineBlessing : SalvationHistoryEpoch → Prop
  movementRealized : LiturgicalMovement → Prop
  /-- @provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY -/
  eternalElectionInSonForHoliness : Prop
  destinesFilialAdoptionThroughSon : Prop
  praisesGloriousFreeGrace : Prop
  /-- @provenance ccc_id=1080 span=0..485 register=R4_PASTORAL -/
  noahicRenewalRestoresFruitfulness : Prop
  abrahamicFaithRedirectsDeathToLife : Prop
  /-- @provenance ccc_id=1081 span=0..478 register=R4_PASTORAL -/
  israelRecallsAndPraises : Prop
  /-- @provenance ccc_id=1082 span=0..374 register=R1_ONTOLOGY -/
  fatherSourceAndEndOfAllBlessings : Prop
  blessingsBestowedInIncarnatePaschalWord : Prop
  spiritPouredAsGiftContainingAllGifts : Prop
  /-- @provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL -/
  churchOffersOwnGiftsToFatherWithEpiclesis : Prop
  orderedToFruitsOfLife : Prop
  -- Christ liturgical work data (`1084..1090`)
  /-- @provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL -/
  signBundle : PerceptibleSignBundle
  sacramentalSignsPerceptible : Prop
  efficaciouslyMakesPresentSignifiedGrace : Prop
  christActsThroughSpiritPower : Prop
  /-- @provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY -/
  paschalEvent : HistoricalEvent
  ordinaryEvent : HistoricalEvent
  eventClass : HistoricalEvent → HistoricalEventKind
  occurredInHistory : HistoricalEvent → Prop
  occursOnceAndPasses : HistoricalEvent → Prop
  participatesInDivineEternity : HistoricalEvent → Prop
  madePresentInAllTimes : HistoricalEvent → Prop
  occurrenceCount : HistoricalEvent → Nat
  celebrationCount : HistoricalEvent → Nat
  /-- @provenance ccc_id=1086 span=0..517 register=R2_SACRAMENTAL -/
  apostlesSentForWordAndSacraments : Prop
  liturgyRevolvesAroundSacrificeAndSacraments : Prop
  stageAgent : ApostolicLinkStage → ApostolicAgent
  /-- @provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL -/
  successionSacrament : SacramentKind
  sanctifyingPowerTransmittedToSuccessors : Prop
  /-- @provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY -/
  christPresentInMode : ChristPresenceMode → Prop
  modeIsPreeminent : ChristPresenceMode → Bool
  /-- @provenance ccc_id=1089 span=0..246 register=R1_ONTOLOGY -/
  churchAssociatedAsBrideAndBody : Prop
  godPerfectlyGlorifiedAndHumanitySanctified : Prop
  /-- @provenance ccc_id=1090 span=0..556 register=R4_PASTORAL -/
  earthlyLiturgyForetasteOfHeavenly : Prop
  expectsEschatologicalAppearance : Prop
  -- Holy Spirit & Church data (`1091..1109`)
  /-- @provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY -/
  spiritTeachesFaithAndCraftsSacraments : Prop
  responseOfFaithArousedBySpirit : Prop
  commonWorkOfSpiritAndChurch : Prop
  /-- @provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY -/
  spiritOperationActive : SpiritLiturgyOperation → Prop
  /-- @provenance ccc_id=1093 span=0..629 register=R4_PASTORAL -/
  retainsOldCovenantElement : RetainedOldCovenantElement → Prop
  /-- @provenance ccc_id=1094 span=0..791 register=R4_PASTORAL -/
  typologyUnveiled : TypologicalPairKind → Prop
  /-- @provenance ccc_id=1095 span=0..384 register=R4_PASTORAL -/
  relivedInSeason : KeyLiturgicalSeason → Prop
  /-- @provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL -/
  jewishPassover : PassoverRite
  christianPassover : PassoverRite
  sharesScriptureAndPraise : PassoverRite → Prop
  passoverOrientation : PassoverRite → PassoverOrientation
  /-- @provenance ccc_id=1097 span=0..395 register=R2_SACRAMENTAL -/
  assemblyEncountersChrist : Prop
  assemblyUnityTranscendsHumanDivisions : Prop
  /-- @provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL -/
  disposedPersonSample : Person
  undisposedPersonSample : Person
  assemblyDisposedBySpiritAndChurch : Prop
  /-- @provenance ccc_id=1099 span=0..268 register=R1_ONTOLOGY -/
  liturgyIsMemorial : Prop
  memorialPrimaryInEucharist : Prop
  memorialAnalogousInOtherSacraments : Prop
  spiritIsLivingMemory : Prop
  /-- @provenance ccc_id=1100 span=0..527 register=R4_PASTORAL -/
  scriptureGivesForceToLiturgy : Prop
  /-- @provenance ccc_id=1101 span=0..452 register=R4_PASTORAL -/
  spiritualUnderstandingByDisposition : Prop
  /-- @provenance ccc_id=1102 span=0..486 register=R4_PASTORAL -/
  proclamationElicitsFaithConsent : Prop
  /-- @provenance ccc_id=1103 span=0..720 register=R2_SACRAMENTAL -/
  anamnesisLinksDeedsWordsAndDoxology : Prop
  /-- @provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY -/
  celebrationFirst : Celebration
  celebrationSecond : Celebration
  celebrationActualizesPaschalMystery : Celebration → Prop
  celebrationRepeatsRite : Celebration → Prop
  paschalMysteryRepeated : Celebration → Prop
  /-- @provenance ccc_id=1105 span=0..281 register=R1_ONTOLOGY -/
  epiclesisActive : EpiclesisTarget → Prop
  /-- @provenance ccc_id=1106 span=0..501 register=R1_ONTOLOGY -/
  epiclesisAndAnamnesisAtHeartOfSacraments : Prop
  spiritAccomplishesAnalogousToIncarnation : Prop
  /-- @provenance ccc_id=1107 span=0..400 register=R1_ONTOLOGY -/
  spiritIsGuaranteeAnticipatingTrinityCommunion : Prop
  /-- @provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY -/
  spiritAbidesIndefectiblyInChurch : Prop
  churchIsGreatSacramentOfCommunion : Prop
  communionFruit : CommunionAxis → Prop
  /-- @provenance ccc_id=1109 span=0..576 register=R4_PASTORAL -/
  transformsLivesIntoLivingSacrifice : Prop
  fostersEcclesialUnityAndCharityMission : Prop

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1082 span=0..374 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1086 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
@provenance ccc_id=1089 span=0..246 register=R1_ONTOLOGY
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=1097 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
@provenance ccc_id=1099 span=0..268 register=R1_ONTOLOGY
@provenance ccc_id=1103 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1105 span=0..281 register=R1_ONTOLOGY
@provenance ccc_id=1106 span=0..501 register=R1_ONTOLOGY
@provenance ccc_id=1107 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Doctrinal body constraints for `CCC 1077..1109`. Deliberately excludes the four
external *In Brief* `B34` bridge conclusions (`IP-1680..IP-1683`).
-/
structure CanonicalLiturgyWorkOfTrinityBody (M : CanonicalLiturgyWorkOfTrinityModel) : Prop where
  -- Kernel coherence
  trinityMatchesLiturgy : M.trinitarianLiturgy.trinity = M.trinity
  trinityMatchesHypostatic : M.hypostaticUnion.trinity = M.trinity
  liturgyKernelCanonical : M.trinitarianLiturgy.isCanonical = true
  exemplarSacramentValid : M.exemplarSacramentCfg.isValid = true
  -- Father blessing constraints (`1077..1083`)
  eternalBlessingInSonHolds :
    M.eternalElectionInSonForHoliness ∧ M.destinesFilialAdoptionThroughSon ∧ M.praisesGloriousFreeGrace
  divineSamplePolarity : M.blessingPolarity M.divineBlessingSample = .divineDescendingGift
  humanSamplePolarity : M.blessingPolarity M.humanBlessingSample = .humanAscendingAdoration
  divineBlessingFromFatherAsWordGift :
    ∀ b : M.BlessingAction, M.blessingPolarity b = .divineDescendingGift →
      M.blessingOrigin b = M.trinity.father ∧ M.isDivineWordAndGift b ∧ ¬ M.isHumanAdorationAndThanksgiving b
  humanBlessingIsAdoration :
    ∀ b : M.BlessingAction, M.blessingPolarity b = .humanAscendingAdoration →
      M.isHumanAdorationAndThanksgiving b ∧ ¬ M.isDivineWordAndGift b
  allEpochsBlessed : ∀ e : SalvationHistoryEpoch, M.epochHasDivineBlessing e
  patriarchalBlessingUnfolds : M.noahicRenewalRestoresFruitfulness ∧ M.abrahamicFaithRedirectsDeathToLife
  israelWorshipActive : M.israelRecallsAndPraises
  coversCreationBlessing :
    ∃ b : M.BlessingAction, M.blessingPolarity b = .divineDescendingGift ∧ M.isBlessingOfCreation b
  coversSalvationBlessing :
    ∃ b : M.BlessingAction, M.blessingPolarity b = .divineDescendingGift ∧ M.isBlessingOfSalvation b
  trinitarianBlessingFullness :
    M.fatherSourceAndEndOfAllBlessings ∧
    M.blessingsBestowedInIncarnatePaschalWord ∧
    M.spiritPouredAsGiftContainingAllGifts
  dualMovementActive :
    M.movementRealized .ascendingPraiseAndThanksgiving ∧
    M.movementRealized .descendingOfferingAndEpiclesis ∧
    M.churchOffersOwnGiftsToFatherWithEpiclesis ∧
    M.orderedToFruitsOfLife
  -- Christ liturgical work constraints (`1084..1090`)
  signBundleEfficacious : M.signBundle.isEfficaciousSign = true
  christActsSacramentally :
    M.sacramentalSignsPerceptible ∧
    M.efficaciouslyMakesPresentSignifiedGrace ∧
    M.christActsThroughSpiritPower
  paschalIsHistorical : M.occurredInHistory M.paschalEvent
  ordinaryIsHistorical : M.occurredInHistory M.ordinaryEvent
  paschalClassEternalized : M.eventClass M.paschalEvent = .eternalizedPaschalEvent
  ordinaryClassTransient : M.eventClass M.ordinaryEvent = .ordinaryTransientEvent
  ordinaryPassesAway : M.occursOnceAndPasses M.ordinaryEvent
  paschalDoesNotPassAway : ¬ M.occursOnceAndPasses M.paschalEvent
  paschalParticipatesInEternity : M.participatesInDivineEternity M.paschalEvent
  paschalPresentAcrossTimes : M.madePresentInAllTimes M.paschalEvent
  paschalOccursOnceForAll : M.occurrenceCount M.paschalEvent = 1
  paschalCelebratedRepeatedly : 1 < M.celebrationCount M.paschalEvent
  apostolicMissionIntegral :
    M.apostlesSentForWordAndSacraments ∧ M.liturgyRevolvesAroundSacrificeAndSacraments
  apostolicStagesDistinct :
    M.stageAgent .fatherSendsSon ≠ M.stageAgent .sonSendsApostles ∧
    M.stageAgent .sonSendsApostles ≠ M.stageAgent .apostlesTransmitToSuccessors ∧
    M.stageAgent .apostlesTransmitToSuccessors ≠ M.stageAgent .successorsCelebrateSacraments
  successionIsHolyOrders : M.successionSacrament = .holyOrders
  apostolicSuccessionActive : M.sanctifyingPowerTransmittedToSuccessors
  allFivePresencesHold : ∀ mode : ChristPresenceMode, M.christPresentInMode mode
  eucharisticPreeminenceSpec :
    ∀ mode : ChristPresenceMode, M.modeIsPreeminent mode = true ↔ mode = .eucharisticSpecies
  brideAssociationHolds :
    M.churchAssociatedAsBrideAndBody ∧ M.godPerfectlyGlorifiedAndHumanitySanctified
  heavenlyParticipationHolds :
    M.earthlyLiturgyForetasteOfHeavenly ∧ M.expectsEschatologicalAppearance
  -- Holy Spirit & Church constraints (`1091..1109`)
  spiritSynergyHolds :
    M.spiritTeachesFaithAndCraftsSacraments ∧
    M.responseOfFaithArousedBySpirit ∧
    M.commonWorkOfSpiritAndChurch
  allFourSpiritOperations : ∀ op : SpiritLiturgyOperation, M.spiritOperationActive op
  retainsAllCoreElements : ∀ el : RetainedOldCovenantElement, M.retainsOldCovenantElement el
  allTypologiesUnveiled : ∀ tp : TypologicalPairKind, M.typologyUnveiled tp
  keySeasonsRelived : ∀ s : KeyLiturgicalSeason, M.relivedInSeason s
  jewishSharesElements : M.sharesScriptureAndPraise M.jewishPassover
  christianSharesElements : M.sharesScriptureAndPraise M.christianPassover
  jewishOrientationSpec : M.passoverOrientation M.jewishPassover = .historicalTowardFuture
  christianOrientationSpec : M.passoverOrientation M.christianPassover = .fulfilledAwaitingConsummation
  assemblyEncounterAndUnity : M.assemblyEncountersChrist ∧ M.assemblyUnityTranscendsHumanDivisions
  disposedSampleInGraceAndWellDisposed :
    M.personHasSanctifyingGrace M.disposedPersonSample ∧
    (M.dispositionOf M.disposedPersonSample).isWellDisposed = true
  undisposedSampleBlocked : (M.dispositionOf M.undisposedPersonSample).isWellDisposed = false
  dispositionRequiredForFruits :
    ∀ p : M.Person, M.personOpenToFruitfulReception p → (M.dispositionOf p).isWellDisposed = true
  assemblyDispositionJointWork : M.assemblyDisposedBySpiritAndChurch
  memorialHolds :
    M.liturgyIsMemorial ∧
    M.memorialPrimaryInEucharist ∧
    M.memorialAnalogousInOtherSacraments ∧
    M.spiritIsLivingMemory
  wordOfGodActive :
    M.scriptureGivesForceToLiturgy ∧
    M.spiritualUnderstandingByDisposition ∧
    M.proclamationElicitsFaithConsent
  anamnesisHolds : M.anamnesisLinksDeedsWordsAndDoxology
  distinctCelebrations : M.celebrationFirst ≠ M.celebrationSecond
  firstActualizes : M.celebrationActualizesPaschalMystery M.celebrationFirst
  secondActualizes : M.celebrationActualizesPaschalMystery M.celebrationSecond
  celebrationsAreRepeated : ∀ c : M.Celebration, M.celebrationRepeatsRite c
  paschalMysteryNeverRepeated : ∀ c : M.Celebration, ¬ M.paschalMysteryRepeated c
  allEpiclesisTargets : ∀ t : EpiclesisTarget, M.epiclesisActive t
  epiclesisAndIncarnationHolds :
    M.epiclesisAndAnamnesisAtHeartOfSacraments ∧ M.spiritAccomplishesAnalogousToIncarnation
  eschatologicalGuaranteeHolds : M.spiritIsGuaranteeAnticipatingTrinityCommunion
  communionInseparable :
    M.spiritAbidesIndefectiblyInChurch ∧
    M.churchIsGreatSacramentOfCommunion ∧
    (M.communionFruit .trinitarianVertical ↔ M.communionFruit .fraternalHorizontal) ∧
    M.communionFruit .trinitarianVertical
  epiclesisFruitBeyondCelebration :
    M.transformsLivesIntoLivingSacrifice ∧ M.fostersEcclesialUnityAndCharityMission
  -- Cross-subsystem coherence
  actualizationMatchesPaschal :
    M.spiritOperationActive .actualizeByPower → M.madePresentInAllTimes M.paschalEvent
  ecclesialFullnessHolds : M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch
  newHeavensHolds : M.eschatology.newHeavensAndNewEarth = true

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Target *In Brief* `B34` (`CCC 1110..1112`) summary propositions. The four bridge
targets isolated in `IP-1680..IP-1683` are intentionally external to `Body`.
-/
structure LiturgyWorkOfTrinityInBriefPredicates (M : CanonicalLiturgyWorkOfTrinityModel) where
  /-- @provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY -/
  inBrief1110_givesSpiritOfFilialAdoption : Prop
  /-- @provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY -/
  inBrief1111_churchLikeSacramentSignAndInstrument : Prop
  /-- @provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY -/
  inBrief1111_foretasteGroundsSacramentality : Prop
  /-- @provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY -/
  inBrief1112_preparesAssemblyAndCommunionBearsFruit : Prop

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Explicit bundle of all four non-redundant implicit bridge premises (`IP-1680..IP-1683`)
connecting `CCC 1077..1109` to `inBriefBlock_34` (`1110..1112`).
-/
structure LiturgyWorkOfTrinityBridges
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (IB : LiturgyWorkOfTrinityInBriefPredicates M) : Prop where
  ip1680 : IP1680_SpiritOfFilialAdoptionBridge
    M.trinity
    M.destinesFilialAdoptionThroughSon
    M.spiritPouredAsGiftContainingAllGifts
    IB.inBrief1110_givesSpiritOfFilialAdoption
  ip1681 : IP1681_ChurchSignAndInstrumentBridge
    M.ecclesial
    M.churchIsGreatSacramentOfCommunion
    M.churchAssociatedAsBrideAndBody
    IB.inBrief1111_churchLikeSacramentSignAndInstrument
  ip1682 : IP1682_ForetastePromotedToOntologyBridge
    adjPastoralAnchor_1090
    M.eschatology
    M.earthlyLiturgyForetasteOfHeavenly
    IB.inBrief1111_foretasteGroundsSacramentality
  ip1683 : IP1683_SpiritAssemblyAndFruitBridge
    (M.spiritOperationActive .prepareEncounter)
    (M.spiritOperationActive .uniteInCommunion)
    M.assemblyDisposedBySpiritAndChurch
    M.transformsLivesIntoLivingSacrifice
    IB.inBrief1112_preparesAssemblyAndCommunionBearsFruit

/-! ## Section 3: Key Non-Collapse & Coherence Theorems -/

/--
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
Anti-collapse law: divine descending word-and-gift blessing from the Father and
human ascending adoration-and-thanksgiving are strictly distinct actions.
-/
theorem adjudicated_divine_blessing_ne_human_blessing
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.divineBlessingSample ≠ M.humanBlessingSample ∧
    M.blessingOrigin M.divineBlessingSample = M.trinity.father ∧
    M.isDivineWordAndGift M.divineBlessingSample ∧
    M.isHumanAdorationAndThanksgiving M.humanBlessingSample ∧
    ¬ M.isHumanAdorationAndThanksgiving M.divineBlessingSample ∧
    ¬ M.isDivineWordAndGift M.humanBlessingSample := by
  have hd := body.divineBlessingFromFatherAsWordGift M.divineBlessingSample body.divineSamplePolarity
  have hh := body.humanBlessingIsAdoration M.humanBlessingSample body.humanSamplePolarity
  refine ⟨?_, hd.1, hd.2.1, hh.1, hd.2.2, hh.2⟩
  intro heq
  have hp := body.divineSamplePolarity
  rw [heq, body.humanSamplePolarity] at hp
  cases hp

/--
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
Anti-collapse law: Christ's unique eternalized Paschal mystery cannot collapse into
an ordinary passing past event and is celebrated repeatedly after occurring once for all.
-/
theorem adjudicated_paschal_mystery_ne_ordinary_event
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.paschalEvent ≠ M.ordinaryEvent ∧
    M.eventClass M.paschalEvent = .eternalizedPaschalEvent ∧
    M.eventClass M.ordinaryEvent = .ordinaryTransientEvent ∧
    M.occurrenceCount M.paschalEvent = 1 ∧
    1 < M.celebrationCount M.paschalEvent ∧
    M.participatesInDivineEternity M.paschalEvent ∧
    M.madePresentInAllTimes M.paschalEvent := by
  refine ⟨?_, body.paschalClassEternalized, body.ordinaryClassTransient,
    body.paschalOccursOnceForAll, body.paschalCelebratedRepeatedly,
    body.paschalParticipatesInEternity, body.paschalPresentAcrossTimes⟩
  intro heq
  exact body.paschalDoesNotPassAway (heq ▸ body.ordinaryPassesAway)

/--
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
Apostolic succession is sacramental, anchored in Holy Orders, indelible, and non-repeatable.
-/
theorem adjudicated_apostolic_succession_holy_orders
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.successionSacrament = .holyOrders ∧
    M.successionSacrament.hasCharacter = true ∧
    M.successionSacrament.isRepeatable = false := by
  rw [body.successionIsHolyOrders]
  exact ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
All five modes of Christ's liturgical presence hold while Eucharistic species alone is preeminent.
-/
theorem adjudicated_eucharistic_presence_uniquely_preeminent
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    (∀ mode : ChristPresenceMode, M.christPresentInMode mode) ∧
    M.modeIsPreeminent .eucharisticSpecies = true ∧
    (∀ mode : ChristPresenceMode, mode ≠ .eucharisticSpecies → M.modeIsPreeminent mode = false) := by
  refine ⟨body.allFivePresencesHold, (body.eucharisticPreeminenceSpec .eucharisticSpecies).mpr rfl, ?_⟩
  intro mode hne
  cases hp : M.modeIsPreeminent mode
  · rfl
  · exact absurd ((body.eucharisticPreeminenceSpec mode).mp hp) hne

/--
@provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL
Jewish and Christian Passover rites share scriptural/prayer heritage yet remain strictly
distinct in eschatological orientation.
-/
theorem adjudicated_passover_shared_yet_distinct
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.jewishPassover ≠ M.christianPassover ∧
    M.sharesScriptureAndPraise M.jewishPassover ∧
    M.sharesScriptureAndPraise M.christianPassover ∧
    M.passoverOrientation M.jewishPassover = .historicalTowardFuture ∧
    M.passoverOrientation M.christianPassover = .fulfilledAwaitingConsummation := by
  refine ⟨?_, body.jewishSharesElements, body.christianSharesElements,
    body.jewishOrientationSpec, body.christianOrientationSpec⟩
  intro heq
  have h := body.jewishOrientationSpec
  rw [heq, body.christianOrientationSpec] at h
  cases h

/--
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
An undisposed person lacks the precondition for fruitful reception and differs from the
disposed sample in sanctifying grace.
-/
theorem adjudicated_undisposed_person_not_fruitfully_open
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.disposedPersonSample ≠ M.undisposedPersonSample ∧
    M.personHasSanctifyingGrace M.disposedPersonSample ∧
    ¬ M.personOpenToFruitfulReception M.undisposedPersonSample := by
  refine ⟨?_, body.disposedSampleInGraceAndWellDisposed.1, ?_⟩
  · intro heq
    have hd := body.disposedSampleInGraceAndWellDisposed.2
    rw [heq, body.undisposedSampleBlocked] at hd
    cases hd
  · intro ho
    have hd := body.dispositionRequiredForFruits M.undisposedPersonSample ho
    rw [body.undisposedSampleBlocked] at hd
    cases hd

/--
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
Celebrations repeat the rite across distinct occasions while the unique Paschal mystery
is actualized without being repeated.
-/
theorem adjudicated_celebration_repeated_not_paschal_mystery
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.celebrationFirst ≠ M.celebrationSecond ∧
    M.celebrationActualizesPaschalMystery M.celebrationFirst ∧
    M.celebrationActualizesPaschalMystery M.celebrationSecond ∧
    M.celebrationRepeatsRite M.celebrationFirst ∧
    ¬ M.paschalMysteryRepeated M.celebrationFirst :=
  ⟨body.distinctCelebrations, body.firstActualizes, body.secondActualizes,
    body.celebrationsAreRepeated M.celebrationFirst,
    body.paschalMysteryNeverRepeated M.celebrationFirst⟩

/--
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Vertical Trinitarian communion and horizontal fraternal communion are inseparable fruits.
-/
theorem adjudicated_trinitarian_and_fraternal_communion_inseparable
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    (.trinitarianVertical : CommunionAxis) ≠ .fraternalHorizontal ∧
    (M.communionFruit .trinitarianVertical ↔ M.communionFruit .fraternalHorizontal) ∧
    M.communionFruit .trinitarianVertical ∧
    M.communionFruit .fraternalHorizontal := by
  have hiff := body.communionInseparable.2.2.1
  have ht := body.communionInseparable.2.2.2
  exact ⟨(fun h => by cases h), hiff, ht, hiff.mp ht⟩

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
Shared indivisible divine Ousia in liturgy does not collapse the three divine Hypostases.
-/
theorem adjudicated_trinitarian_no_modal_collapse
    (M : CanonicalLiturgyWorkOfTrinityModel) :
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit :=
  ousia_identity_does_not_collapse_hypostases M.trinity

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
Canonical projection into `Kernel.TrinitarianLiturgy` preserves all seven canonical flags.
-/
theorem adjudicated_kernel_trinitarian_liturgy_canonical
    (M : CanonicalLiturgyWorkOfTrinityModel) (body : CanonicalLiturgyWorkOfTrinityBody M) :
    M.trinitarianLiturgy.trinity = M.trinity ∧
    M.hypostaticUnion.trinity = M.trinity ∧
    M.trinitarianLiturgy.fatherSourceAndGoal = true ∧
    M.trinitarianLiturgy.christPriestlyAction = true ∧
    M.trinitarianLiturgy.paschalMysteryMadePresent = true ∧
    M.trinitarianLiturgy.opusOperatumEfficacy = true ∧
    M.trinitarianLiturgy.spiritAnamnesis = true ∧
    M.trinitarianLiturgy.spiritEpiclesis = true ∧
    M.trinitarianLiturgy.synergyWithChurchFaith = true := by
  have hc := body.liturgyKernelCanonical
  simp only [TrinitarianLiturgy.isCanonical, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hf, hchr⟩, hpm⟩, hop⟩, han⟩, hep⟩, hsyn⟩
  exact ⟨body.trinityMatchesLiturgy, body.trinityMatchesHypostatic,
    hf, hchr, hpm, hop, han, hep, hsyn⟩

/-! ## Section 4: *In Brief* `B34` (`CCC 1110..1112`) Entailment Theorems -/

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1082 span=0..374 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1110`, consuming `IP-1680`.
-/
theorem body_entails_inBrief1110
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M)
    (IB : LiturgyWorkOfTrinityInBriefPredicates M)
    (bridges : LiturgyWorkOfTrinityBridges M IB) :
    M.trinitarianLiturgy.fatherSourceAndGoal = true ∧
    M.fatherSourceAndEndOfAllBlessings ∧
    (∃ b : M.BlessingAction, M.blessingPolarity b = .divineDescendingGift ∧ M.isBlessingOfCreation b) ∧
    (∃ b : M.BlessingAction, M.blessingPolarity b = .divineDescendingGift ∧ M.isBlessingOfSalvation b) ∧
    M.isHumanAdorationAndThanksgiving M.humanBlessingSample ∧
    M.blessingsBestowedInIncarnatePaschalWord ∧
    IB.inBrief1110_givesSpiritOfFilialAdoption := by
  have hk := adjudicated_kernel_trinitarian_liturgy_canonical M body
  have hpol := adjudicated_divine_blessing_ne_human_blessing M body
  have hsp := bridges.ip1680.adoptionAndSpiritGiftYieldAdoptionSpirit
    M.trinity.threeDistinctHypostases.1
    M.trinity.threeDistinctHypostases.2.1
    body.eternalBlessingInSonHolds.2.1
    body.trinitarianBlessingFullness.2.2
  exact ⟨hk.2.2.1,
    body.trinitarianBlessingFullness.1,
    body.coversCreationBlessing,
    body.coversSalvationBlessing,
    hpol.2.2.2.1,
    body.trinitarianBlessingFullness.2.1,
    hsp⟩

/--
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1090 span=0..556 register=R4_PASTORAL
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Body-to-*In Brief* entailment for `CCC 1111`, consuming `IP-1681` and `IP-1682`.
-/
theorem body_entails_inBrief1111
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M)
    (IB : LiturgyWorkOfTrinityInBriefPredicates M)
    (bridges : LiturgyWorkOfTrinityBridges M IB) :
    M.efficaciouslyMakesPresentSignifiedGrace ∧
    M.madePresentInAllTimes M.paschalEvent ∧
    M.spiritOperationActive .actualizeByPower ∧
    IB.inBrief1111_churchLikeSacramentSignAndInstrument ∧
    IB.inBrief1111_foretasteGroundsSacramentality := by
  have hact := body.allFourSpiritOperations .actualizeByPower
  have hchurch := bridges.ip1681.greatCommunionSacramentImpliesSignAndInstrument
    body.ecclesialFullnessHolds
    body.communionInseparable.2.1
    body.brideAssociationHolds.1
  have hfore := bridges.ip1682.promotePastoralForetasteToOntologicalGround
    rfl
    body.newHeavensHolds
    body.heavenlyParticipationHolds.1
  exact ⟨body.christActsSacramentally.2.1,
    body.actualizationMatchesPaschal hact,
    hact,
    hchurch,
    hfore⟩

/--
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1109 span=0..576 register=R4_PASTORAL
Body-to-*In Brief* entailment for `CCC 1112`, consuming `IP-1683`.
-/
theorem body_entails_inBrief1112
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M)
    (IB : LiturgyWorkOfTrinityInBriefPredicates M)
    (bridges : LiturgyWorkOfTrinityBridges M IB) :
    M.spiritOperationActive .prepareEncounter ∧
    M.spiritOperationActive .recallAndManifest ∧
    M.spiritOperationActive .actualizeByPower ∧
    M.spiritOperationActive .uniteInCommunion ∧
    IB.inBrief1112_preparesAssemblyAndCommunionBearsFruit := by
  have hp := body.allFourSpiritOperations .prepareEncounter
  have hr := body.allFourSpiritOperations .recallAndManifest
  have ha := body.allFourSpiritOperations .actualizeByPower
  have hu := body.allFourSpiritOperations .uniteInCommunion
  have hfr := bridges.ip1683.bridgeChurchPrepAndUnionToAssemblyFruit
    hp hu body.assemblyDispositionJointWork body.epiclesisFruitBeyondCelebration.1
  exact ⟨hp, hr, ha, hu, hfr⟩

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Combined entailment theorem covering the entire `inBriefBlock_34` (`B34`: `CCC 1110..1112`).
-/
theorem body_entails_liturgyWorkOfTrinity_inBrief
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M)
    (IB : LiturgyWorkOfTrinityInBriefPredicates M)
    (bridges : LiturgyWorkOfTrinityBridges M IB) :
    (M.trinitarianLiturgy.fatherSourceAndGoal = true ∧
      IB.inBrief1110_givesSpiritOfFilialAdoption) ∧
    (M.madePresentInAllTimes M.paschalEvent ∧
      IB.inBrief1111_churchLikeSacramentSignAndInstrument ∧
      IB.inBrief1111_foretasteGroundsSacramentality) ∧
    (M.spiritOperationActive .prepareEncounter ∧
      M.spiritOperationActive .recallAndManifest ∧
      M.spiritOperationActive .actualizeByPower ∧
      M.spiritOperationActive .uniteInCommunion ∧
      IB.inBrief1112_preparesAssemblyAndCommunionBearsFruit) := by
  have h10 := body_entails_inBrief1110 M body IB bridges
  have h11 := body_entails_inBrief1111 M body IB bridges
  have h12 := body_entails_inBrief1112 M body IB bridges
  exact ⟨⟨h10.1, h10.2.2.2.2.2.2⟩,
    ⟨h11.2.1, h11.2.2.2.1, h11.2.2.2.2⟩,
    h12⟩

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
Bijection mapping `BlindA.ChristPresenceMode` to `BlindB.ChristPresenceMode`.
-/
def presenceModeAtoB : ChristPresenceMode → BlindBPresenceMode
  | .ministerInMass => .inMinisterPerson
  | .eucharisticSpecies => .inEucharisticSpecies
  | .sacramentalPower => .inSacramentalPower
  | .proclaimedWord => .inProclaimedScripture
  | .prayingAndSingingAssembly => .inPrayingAssembly

/--
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
Inverse bijection mapping `BlindB.ChristPresenceMode` to `BlindA.ChristPresenceMode`.
-/
def presenceModeBtoA : BlindBPresenceMode → ChristPresenceMode
  | .inMinisterPerson => .ministerInMass
  | .inEucharisticSpecies => .eucharisticSpecies
  | .inSacramentalPower => .sacramentalPower
  | .inProclaimedScripture => .proclaimedWord
  | .inPrayingAssembly => .prayingAndSingingAssembly

/--
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
The five presence modes in `BlindA` and `BlindB` are in exact preeminence-preserving bijection.
-/
theorem canonical_blindA_blindB_presence_modes_equiv (m : ChristPresenceMode)
    (mb : BlindBPresenceMode) :
    presenceModeBtoA (presenceModeAtoB m) = m ∧
    presenceModeAtoB (presenceModeBtoA mb) = mb ∧
    (presenceModeAtoB m).isSpeciallyEucharistic = m.isPreeminent := by
  refine ⟨?_, ?_, ?_⟩
  · cases m <;> rfl
  · cases mb <;> rfl
  · cases m <;> rfl

/--
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
Bijection mapping `BlindA.SpiritLiturgyOperation` to `BlindB.SpiritOperationPhase`.
-/
def spiritOpAtoB : SpiritLiturgyOperation → BlindBSpiritPhase
  | .prepareEncounter => .prepareAssembly
  | .recallAndManifest => .recallAndManifestChrist
  | .actualizeByPower => .actualizeMysteryNow
  | .uniteInCommunion => .uniteInCommunion

/--
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
Inverse bijection mapping `BlindB.SpiritOperationPhase` to `BlindA.SpiritLiturgyOperation`.
-/
def spiritOpBtoA : BlindBSpiritPhase → SpiritLiturgyOperation
  | .prepareAssembly => .prepareEncounter
  | .recallAndManifestChrist => .recallAndManifest
  | .actualizeMysteryNow => .actualizeByPower
  | .uniteInCommunion => .uniteInCommunion

/--
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
The four Holy Spirit liturgical phases in `BlindA` and `BlindB` are in exact bijection.
-/
theorem canonical_blindA_blindB_spirit_ops_equiv (op : SpiritLiturgyOperation)
    (ph : BlindBSpiritPhase) :
    spiritOpBtoA (spiritOpAtoB op) = op ∧
    spiritOpAtoB (spiritOpBtoA ph) = ph := by
  constructor
  · cases op <;> rfl
  · cases ph <;> rfl

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
Forward embedding constructing a `BlindA.LiturgyWorkOfTrinitySystem` directly from any
valid `(M, body)` with zero extra implicit-premise assumptions.
-/
def canonical_to_blindA
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M) : BlindASys where
  trinity := M.trinity
  trinitarianLiturgy := M.trinitarianLiturgy
  trinityMatchesKernel := body.trinityMatchesLiturgy
  kernelCanonical := body.liturgyKernelCanonical
  father :=
    { BlessingAction := M.BlessingAction
      polarity := M.blessingPolarity
      originPerson := M.blessingOrigin
      isWordAndGift := M.isDivineWordAndGift
      isAdorationAndThanksgiving := M.isHumanAdorationAndThanksgiving
      isBlessingOfCreation := M.isBlessingOfCreation
      isBlessingOfSalvation := M.isBlessingOfSalvation
      epochHasDivineBlessing := M.epochHasDivineBlessing
      eternalElectionInSonForHoliness := M.eternalElectionInSonForHoliness
      destinesFilialAdoptionThroughSon := M.destinesFilialAdoptionThroughSon
      praisesGloriousFreeGrace := M.praisesGloriousFreeGrace
      eternalBlessingInSonHolds := body.eternalBlessingInSonHolds
      hasDivineBlessing := ⟨M.divineBlessingSample, body.divineSamplePolarity⟩
      hasHumanBlessing := ⟨M.humanBlessingSample, body.humanSamplePolarity⟩
      divineBlessingFromFatherAsWordGift := fun b hb =>
        ⟨(body.divineBlessingFromFatherAsWordGift b hb).1,
         (body.divineBlessingFromFatherAsWordGift b hb).2.1⟩
      humanBlessingIsAdorationThanksgiving := fun b hb =>
        (body.humanBlessingIsAdoration b hb).1
      allEpochsBlessed := body.allEpochsBlessed
      noahicRenewalRestoresFruitfulness := M.noahicRenewalRestoresFruitfulness
      abrahamicFaithRedirectsDeathToLife := M.abrahamicFaithRedirectsDeathToLife
      patriarchalBlessingUnfolds := body.patriarchalBlessingUnfolds
      israelRecallsAndPraises := M.israelRecallsAndPraises
      israelWorshipActive := body.israelWorshipActive
      fatherSourceAndEndOfAllBlessings := M.fatherSourceAndEndOfAllBlessings
      blessingsBestowedInIncarnatePaschalWord := M.blessingsBestowedInIncarnatePaschalWord
      spiritPouredAsGiftContainingAllGifts := M.spiritPouredAsGiftContainingAllGifts
      coversCreationBlessings := body.coversCreationBlessing
      coversSalvationBlessings := body.coversSalvationBlessing
      trinitarianBlessingFullness := body.trinitarianBlessingFullness
      movementRealized := M.movementRealized
      churchOffersOwnGiftsToFatherWithEpiclesis := M.churchOffersOwnGiftsToFatherWithEpiclesis
      dualMovementActive :=
        ⟨body.dualMovementActive.1, body.dualMovementActive.2.1, body.dualMovementActive.2.2.1⟩ }
  christ :=
    { HistoricalEvent := M.HistoricalEvent
      paschalEvent := M.paschalEvent
      ordinaryEvent := M.ordinaryEvent
      occurredInHistory := M.occurredInHistory
      occursOnceAndPasses := M.occursOnceAndPasses
      participatesInDivineEternity := M.participatesInDivineEternity
      madePresentInAllTimes := M.madePresentInAllTimes
      sacramentalSignsPerceptible := M.sacramentalSignsPerceptible
      efficaciouslyMakesPresentSignifiedGrace := M.efficaciouslyMakesPresentSignifiedGrace
      christActsThroughInstitutedSacraments :=
        ⟨body.christActsSacramentally.1, body.christActsSacramentally.2.1⟩
      paschalIsHistorical := body.paschalIsHistorical
      ordinaryIsHistorical := body.ordinaryIsHistorical
      ordinaryPassesAway := body.ordinaryPassesAway
      paschalDoesNotPassAway := body.paschalDoesNotPassAway
      paschalParticipatesInEternity := body.paschalParticipatesInEternity
      paschalPresentAcrossTimes := body.paschalPresentAcrossTimes
      apostlesSentForWordAndSacraments := M.apostlesSentForWordAndSacraments
      liturgyRevolvesAroundSacrificeAndSacraments := M.liturgyRevolvesAroundSacrificeAndSacraments
      apostolicMissionIntegral := body.apostolicMissionIntegral
      successionSacrament := M.successionSacrament
      successionIsHolyOrders := body.successionIsHolyOrders
      successionHasIndelibleCharacter := by rw [body.successionIsHolyOrders]; rfl
      sanctifyingPowerTransmittedToSuccessors := M.sanctifyingPowerTransmittedToSuccessors
      apostolicSuccessionHolds := body.apostolicSuccessionActive
      christPresentInMode := M.christPresentInMode
      allFivePresencesHold := body.allFivePresencesHold
      eucharisticSpeciesPreeminent :=
        ⟨rfl, fun m hm => by cases m <;> first | exact absurd rfl hm | rfl⟩
      churchAssociatedInGlorificationAndSanctification := M.churchAssociatedAsBrideAndBody
      associationHolds := body.brideAssociationHolds.1
      earthlyLiturgyForetasteOfHeavenly := M.earthlyLiturgyForetasteOfHeavenly
      expectsEschatologicalAppearance := M.expectsEschatologicalAppearance
      heavenlyParticipationHolds := body.heavenlyParticipationHolds }
  spirit :=
    { Celebration := M.Celebration
      AssemblyMember := M.Person
      PassoverRite := M.PassoverRite
      spiritTeachesFaithAndCraftsSacraments := M.spiritTeachesFaithAndCraftsSacraments
      commonWorkOfSpiritAndChurch := M.commonWorkOfSpiritAndChurch
      synergyHolds := ⟨body.spiritSynergyHolds.1, body.spiritSynergyHolds.2.2⟩
      spiritOperationActive := M.spiritOperationActive
      allFourSpiritOperations := body.allFourSpiritOperations
      retainsOldCovenantElement := M.retainsOldCovenantElement
      retainsAllCoreElements := body.retainsAllCoreElements
      typologyUnveiled := M.typologyUnveiled
      allTypologiesUnveiled := body.allTypologiesUnveiled
      relivedInSeason := M.relivedInSeason
      keySeasonsRelived := body.keySeasonsRelived
      jewishPassover := M.jewishPassover
      christianPassover := M.christianPassover
      sharesScriptureAndPraise := M.sharesScriptureAndPraise
      passoverOrientation := M.passoverOrientation
      jewishSharesElements := body.jewishSharesElements
      christianSharesElements := body.christianSharesElements
      jewishOrientationSpec := body.jewishOrientationSpec
      christianOrientationSpec := body.christianOrientationSpec
      assemblyUnityTranscendsHumanDivisions := M.assemblyUnityTranscendsHumanDivisions
      unityTranscendsHolds := body.assemblyEncounterAndUnity.2
      hasDisposedHeart := fun p => (M.dispositionOf p).isWellDisposed = true
      openToFruitfulReception := M.personOpenToFruitfulReception
      hasDisposedSample := ⟨M.disposedPersonSample, body.disposedSampleInGraceAndWellDisposed.2⟩
      hasUndisposedSample := ⟨M.undisposedPersonSample, fun h => by
        rw [body.undisposedSampleBlocked] at h; cases h⟩
      dispositionRequiredForFruits := body.dispositionRequiredForFruits
      liturgyIsMemorial := M.liturgyIsMemorial
      spiritIsLivingMemory := M.spiritIsLivingMemory
      memorialHolds := ⟨body.memorialHolds.1, body.memorialHolds.2.2.2⟩
      scriptureGivesForceToLiturgy := M.scriptureGivesForceToLiturgy
      spiritualUnderstandingByDisposition := M.spiritualUnderstandingByDisposition
      proclamationElicitsFaithConsent := M.proclamationElicitsFaithConsent
      wordOfGodActive := body.wordOfGodActive
      anamnesisLinksDeedsWordsAndDoxology := M.anamnesisLinksDeedsWordsAndDoxology
      anamnesisHolds := body.anamnesisHolds
      celebrationFirst := M.celebrationFirst
      celebrationSecond := M.celebrationSecond
      distinctCelebrations := body.distinctCelebrations
      celebrationActualizesPaschalMystery := M.celebrationActualizesPaschalMystery
      celebrationRepeatsRite := M.celebrationRepeatsRite
      paschalMysteryRepeated := M.paschalMysteryRepeated
      firstActualizes := body.firstActualizes
      secondActualizes := body.secondActualizes
      celebrationsAreRepeated := body.celebrationsAreRepeated
      paschalMysteryNeverRepeated := body.paschalMysteryNeverRepeated
      epiclesisInvokesSpiritOnOfferingsAndFaithful := M.epiclesisActive .consecrateOfferings
      epiclesisAndAnamnesisAtHeartOfSacraments := M.epiclesisAndAnamnesisAtHeartOfSacraments
      epiclesisHolds := ⟨body.allEpiclesisTargets .consecrateOfferings, body.epiclesisAndIncarnationHolds.1⟩
      spiritIsGuaranteeAnticipatingTrinityCommunion := M.spiritIsGuaranteeAnticipatingTrinityCommunion
      eschatologicalGuaranteeHolds := body.eschatologicalGuaranteeHolds
      spiritAbidesIndefectiblyInChurch := M.spiritAbidesIndefectiblyInChurch
      churchIsGreatSacramentOfCommunion := M.churchIsGreatSacramentOfCommunion
      trinitarianCommunionFruit := M.communionFruit .trinitarianVertical
      fraternalCommunionFruit := M.communionFruit .fraternalHorizontal
      communionInseparable := body.communionInseparable
      transformsLivesIntoLivingSacrifice := M.transformsLivesIntoLivingSacrifice
      fostersEcclesialUnityAndCharityMission := M.fostersEcclesialUnityAndCharityMission
      epiclesisFruitBeyondCelebration := body.epiclesisFruitBeyondCelebration }
  sampleSacramentConfig := M.exemplarSacramentCfg
  sampleConfigValid := body.exemplarSacramentValid
  actualizationMatchesPaschal := body.actualizationMatchesPaschal

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
Forward embedding constructing a `BlindB.LiturgyWorkOfTrinityBody` directly from any
valid `(M, body)`.
-/
def canonical_to_blindB
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M) : BlindBDoc where
  father :=
    { trinity := M.trinity
      eternalBlessingInSon := true
      orderedToFilialAdoption := true
      sourceIsFather := M.trinity.fatherIsGod
      blessingIsWordAndGift := fun _ => true
      descendingIsLifeGiving := rfl
      ascendingIsAdorationSurrender := rfl
      fatherIsSourceAndEnd := true
      mediatedThroughIncarnateWord := true
      spiritIsGiftContainingAllGifts := true
      responseActive := fun _ => true
      praiseResponseHolds := rfl
      offeringSupplicationHolds := rfl
      orderedToFruitsOfLife := true }
  christ :=
    { Event := M.HistoricalEvent
      Agent := M.ApostolicAgent
      paschalEvent := M.paschalEvent
      ordinaryEvent := M.ordinaryEvent
      distinctEvents := (adjudicated_paschal_mystery_ne_ordinary_event M body).1
      eventClass := M.eventClass
      paschalIsEternalized := body.paschalClassEternalized
      ordinaryIsTransient := body.ordinaryClassTransient
      occurrenceCount := M.occurrenceCount
      celebrationCount := M.celebrationCount
      paschalOccursOnceForAll := body.paschalOccursOnceForAll
      paschalCelebratedRepeatedly := body.paschalCelebratedRepeatedly
      remainsOnlyInPast := M.occursOnceAndPasses
      ordinaryPassesAway := body.ordinaryPassesAway
      paschalTranscendsTime := body.paschalDoesNotPassAway
      signBundle := M.signBundle
      makesPresentSignifiedGrace := true
      christActsThroughSpiritPower := true
      stageAgent := M.stageAgent
      distinctAgents := body.apostolicStagesDistinct
      transmissionSacrament := M.successionSacrament
      transmissionIsHolyOrders := body.successionIsHolyOrders
      modeActive := fun _ => true
      allFiveModesActive := fun _ => rfl
      churchAssociatedAsBride := true
      godPerfectlyGlorified := true
      humanitySanctified := true }
  spirit :=
    { teacherOfFaith := true
      artisanOfSacraments := true
      responseOfFaithArousedBySpirit := true
      genuineSynergyCommonWork := true
      phaseActive := fun _ => true
      allFourPhasesActive := fun _ => rfl
      encounterBetweenChristAndChurch := true
      unityFromSpiritCommunion := true
      transcendsHumanAffinities := true
      assemblyDisposition := M.dispositionOf M.disposedPersonSample
      dispositionJointWork := true
      preconditionForGraceAndFruits := fun _ => true
      livingMemoryOfChurch := true
      memorialPrimaryInEucharist := true
      memorialAnalogousInOtherSacraments := true
      recallsSavingDeedsAndWords := true
      inspiresDoxology := true
      actualizesWithoutRepeating := true
      epiclesisActive := fun _ => true
      epiclesisOfferingsTransformed := rfl
      epiclesisLivingSacrifice := rfl
      epiclesisKingdomAnticipation := rfl
      epiclesisHeartWithAnamnesis := true
      spiritAccomplishesBeyondHumanThought := true
      analogousToIncarnationWork := true
      pledgeOfInheritance := true
      abidesIndefectiblyInChurch := true
      churchGreatSacramentOfCommunion := true
      communionFruit := fun _ => true
      inseparableCommunion := ⟨rfl, rfl⟩ }
  exemplarSacramentCfg := M.exemplarSacramentCfg
  exemplarIsValid := body.exemplarSacramentValid

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1105 span=0..281 register=R1_ONTOLOGY
Equivalence theorem confirming `Canonical`, `BlindA`, and `BlindB` agree on canonical
`Kernel.TrinitarianLiturgy` projection and `BlindB.isIntegral`.
-/
theorem canonical_blindA_blindB_kernel_equiv
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M) :
    (canonical_to_blindA M body).trinitarianLiturgy.isCanonical = true ∧
    (canonical_to_blindB M body).isIntegral = true ∧
    (canonical_to_blindB M body).toKernelTrinitarianLiturgy.isCanonical = true := by
  refine ⟨body.liturgyKernelCanonical, ?_, ?_⟩
  · simp [FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.LiturgyWorkOfTrinityBody.isIntegral,
      FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.FatherBlessingEconomy.isIntegral,
      FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.ChristLiturgicalWork.isIntegral,
      FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.SpiritLiturgicalMission.isIntegral,
      canonical_to_blindB, body.signBundleEfficacious, body.disposedSampleInGraceAndWellDisposed.2]
  · simp [FormalCCC.BlindB.Pillar2.LiturgyWorkOfTrinity.LiturgyWorkOfTrinityBody.toKernelTrinitarianLiturgy,
      TrinitarianLiturgy.isCanonical, canonical_to_blindB,
      body.signBundleEfficacious, body.exemplarSacramentValid]

/--
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
Biconditional preservation of Paschal uniqueness and non-repetition between Canonical and BlindA.
-/
theorem canonical_iff_blindA_paschal_and_repetition
    (M : CanonicalLiturgyWorkOfTrinityModel)
    (body : CanonicalLiturgyWorkOfTrinityBody M) :
    (M.paschalEvent ≠ M.ordinaryEvent ∧ M.celebrationFirst ≠ M.celebrationSecond) ↔
    ((canonical_to_blindA M body).christ.paschalEvent ≠ (canonical_to_blindA M body).christ.ordinaryEvent ∧
     (canonical_to_blindA M body).spirit.celebrationFirst ≠ (canonical_to_blindA M body).spirit.celebrationSecond) :=
  Iff.rfl

end FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity
