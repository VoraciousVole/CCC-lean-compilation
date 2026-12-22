import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.PenanceAndReconciliation
import FormalCCC.BlindB.Pillar2.PenanceAndReconciliation
import FormalCCC.ImplicitPremises.Pillar2.PenanceAndReconciliation

/-!
Adjudicated canonical formalization of Cluster `P2_10_PenanceAndReconciliation`
(`CCC 1420..1498`, Tier 1, `inBriefBlock_41` / `B41`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `79/79` paragraphs (`1420..1421` intro, `1422..1484` body,
   `1485..1498` *In Brief*) with exact register counts (`R1=5, R2=45, R3=27,
   R4=2`) and verified provenance tags strictly within `1420..1498`.
2. Anchors both `R4_PASTORAL` paragraphs (`1437, 1439`) to `p2Chunk07` via
   `Kernel.PastoralAnchor`, keeping `LiturgicalPrayerAnchor` on Scripture-backed
   `1439` and `PenitentialPastoralAnchor` metadata from `BlindB`.
3. Preserves the critical Kernel nuance: `SacramentalConfig.ministerCapable`
   for `.penance` (`Sacramental.lean:146-147`) checks only `bishop || priest`,
   while canonical faculty enforcement (`CCC 1461, 1463`) and the inviolable
   seal (`CCC 1467`) reside in `PenanceActConfig.isValidAbsolution`
   (`SacramentsExt.lean:497-503`).
4. Decouples `isBaptized` / `hasBaptismalCharacter` strictly from
   `hasSanctifyingGrace`, proving post-baptismal mortal sin blocks grace without
   erasing baptismal character until sacramental reconciliation restores grace.
5. Resolves `BlindB`'s `GraveNecessityConditions.isAuthorized` omission of
   `largeFeastOrPilgrimageCrowdOnly` (`DIV-P2-1001`), adopts `BlindB`'s
   `isChildBeforeFirstCommunion` check (`CCC 1457`) and `AbsolutionAuthorityGrade`,
   and adopts `BlindA`'s full `ChurchState` indulgence exclusion and temporal
   punishment preservation on `applyAbsolution`.
6. Leaves `CanonicalPenanceAndReconciliationModel` completely unconstrained (zero
   proof fields inside `Model`) so counterfeit heresy models are satisfiable
   without `CanonicalPenanceAndReconciliationBody` and genuinely refuted by `Body`.
7. Designs shared Kernel fields (`trinity`, `ecclesial`, `eschatology`, `grace`,
   `penanceActConfig`, `exemplar*Cfg`, `Person`, `Act`, `toKernelAct`) for
   direct `= rfl` projection from `Ω₀` (`CanonicalUniverse`).
8. Isolates all seven uncovered *In Brief* `B41` bridge premises strictly inside
   `FormalCCC.ImplicitPremises.Pillar2.PenanceAndReconciliation` (`IP-1840..IP-1846`).
-/

namespace FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.PenanceAndReconciliation

/-! ## Section 0: Re-Exported Domain Taxonomies (`BlindA` & `BlindB` Unified) -/

abbrev HealingSacramentKind := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.HealingSacramentKind
abbrev BlindBHealingSacramentKind := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.HealingSacramentKind
abbrev PenanceTitle := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PenanceTitle
abbrev BlindBPenanceTitle := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.PenanceTitle
abbrev ConversionOrder := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConversionOrder
abbrev BlindBConversionStage := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.ConversionStage
abbrev PenanceExpressionMode := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PenanceExpressionMode
abbrev HistoricalPenanceDiscipline := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.HistoricalPenanceDiscipline
abbrev BlindBHistoricalDisciplineEra := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.HistoricalDisciplineEra
abbrev AbsolutionFormulaKind := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.AbsolutionFormulaKind
abbrev BlindBAbsolutionFormulaTradition := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.AbsolutionFormulaTradition
abbrev PunishmentKind := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PunishmentKind
abbrev BlindBPunishmentSpecies := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.PunishmentSpecies
abbrev IndulgenceScope := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.IndulgenceScope
abbrev BlindBIndulgenceScope := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.IndulgenceScope
abbrev ChurchState := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ChurchState
abbrev BlindBCommunionState := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.CommunionState
abbrev CelebrationForm := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.CelebrationForm
abbrev BlindBCelebrationForm := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.CelebrationForm
abbrev ProdigalSonStage := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ProdigalSonStage
abbrev PenanceSubjectState := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PenanceSubjectState
abbrev BaptizedSoulState := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.BaptizedSoulState
abbrev AbsolutionAuthorityGrade := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.AbsolutionAuthorityGrade
abbrev CensureStatus := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.CensureStatus
abbrev ExaminationSource := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.ExaminationSource
abbrev OrdinaryRiteStep := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.OrdinaryRiteStep
abbrev PenitentialPastoralKind := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.PenitentialPastoralKind
abbrev PenitentialPastoralAnchor := FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.PenitentialPastoralAnchor

abbrev HealingSacramentEconomy := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.HealingSacramentEconomy
abbrev PostInitiationCondition := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PostInitiationCondition
abbrev ConversionProcess := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConversionProcess
abbrev InteriorPenanceForms := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.InteriorPenanceForms
abbrev PenitentialLiturgicalSupport := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PenitentialLiturgicalSupport
abbrev SinDoubleRupture := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinDoubleRupture
abbrev ApostolicAbsolutionAuthority := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ApostolicAbsolutionAuthority
abbrev SecondPlankInstitution := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SecondPlankInstitution
abbrev SacramentFundamentalStructure := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SacramentFundamentalStructure
abbrev AbsolutionFormulaStructure := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.AbsolutionFormulaStructure
abbrev ContritionEvaluation := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ContritionEvaluation
abbrev ConfessionIntegritySpec := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConfessionIntegritySpec
abbrev ConfessionPrecepts := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConfessionPrecepts
abbrev SatisfactionOrder := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SatisfactionOrder
abbrev AbsolutionCase := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.AbsolutionCase
abbrev ConfessorDuties := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConfessorDuties
abbrev PenanceEffects := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.PenanceEffects
abbrev SinConsequenceOntology := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinConsequenceOntology
abbrev CommunionOfSaintsExchange := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.CommunionOfSaintsExchange
abbrev TreasuryOfTheChurch := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.TreasuryOfTheChurch
abbrev IndulgenceApplication := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.IndulgenceApplication
abbrev TemporalPurificationPractice := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.TemporalPurificationPractice
abbrev OrdinaryRiteElements := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.OrdinaryRiteElements
abbrev ByzantineFormulaSpec := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ByzantineFormulaSpec
abbrev CelebrationNature := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.CelebrationNature
abbrev GeneralAbsolutionConditions := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.GeneralAbsolutionConditions
abbrev OrdinaryWayRule := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.OrdinaryWayRule

/-! ## Section 1: Cluster `B41` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
Cluster descriptor for `P2_10_PenanceAndReconciliation` (`CCC 1420..1498`).
-/
def adjClusterRef_P2_10 : ClusterRef :=
  { clusterId := "P2_10_PenanceAndReconciliation"
    pillar := 2
    startId := 1420
    endId := 1498
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
Ordered slice of all `79` structural nodes (`CCC 1420..1498`) across `p2Chunk07` and `p2Chunk08`.
-/
def adjPenanceNodes : List ParagraphNode :=
  p2Chunk07.drop 4 ++ p2Chunk08.take 33

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
Alignment theorem verifying `inBriefBlock_41` (`B41`), exact `79`-node range,
and exact primary register counts (`5 R1_ONTOLOGY`, `45 R2_SACRAMENTAL`,
`27 R3_DEONTIC`, `2 R4_PASTORAL`).
-/
theorem adjudicated_inBriefBlock_B41_aligned :
    adjClusterRef_P2_10.isValid = true ∧
    inBriefBlock_41.blockId = "B41" ∧
    inBriefBlock_41.pillar = 2 ∧
    blockValid inBriefBlock_41 = true ∧
    inBriefBlock_41.isCrossArticle = false ∧
    inBriefBlock_41.bodyIds = List.range' 1422 63 ∧
    inBriefBlock_41.inBriefIds = List.range' 1485 14 ∧
    adjPenanceNodes.length = 79 ∧
    adjPenanceNodes.map (·.cccId) = List.range' 1420 79 ∧
    adjPenanceNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 5 ∧
    adjPenanceNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 45 ∧
    adjPenanceNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 27 ∧
    adjPenanceNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 ∧
    adjPenanceNodes.all nodeValid = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=1437 span=0..226 register=R4_PASTORAL -/
def adjPastoralAnchor_1437 : PastoralAnchor :=
  { node := p2Chunk07[21]'(by decide)
    span := { cccId := 1437, spanStart := 0, spanEnd := 226, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1437 span=0..226 register=R4_PASTORAL -/
def adjTaggedPastoral_1437 : PenitentialPastoralAnchor :=
  { anchor := adjPastoralAnchor_1437
    kind := .devotionalScriptureAndPrayer
    nourishesInteriorConversion := true
    pointsToMercifulFather := true }

/-- @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
def adjPastoralAnchor_1439 : PastoralAnchor :=
  { node := p2Chunk07[23]'(by decide)
    span := { cccId := 1439, spanStart := 0, spanEnd := 997, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1439 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1439
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
def adjTaggedPastoral_1439 : PenitentialPastoralAnchor :=
  { anchor := adjPastoralAnchor_1439
    kind := .prodigalSonMercyParable
    nourishesInteriorConversion := true
    pointsToMercifulFather := true }

/--
@provenance ccc_id=1437 span=0..226 register=R4_PASTORAL
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Canonical list of both verified `R4_PASTORAL` anchors in `CCC 1420..1498`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_1437, adjPastoralAnchor_1439]

/--
@provenance ccc_id=1437 span=0..226 register=R4_PASTORAL
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Both `R4_PASTORAL` anchors match exact IDs, span bounds, `R4_PASTORAL` register,
and `1439` carries a verified scriptural footnote source (`LiturgicalPrayerAnchor`).
-/
theorem adjudicatedPastoralAnchors_verified :
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) = [1437, 1439] ∧
    adjudicatedPastoralAnchors.length = 2 ∧
    adjLiturgicalAnchor_1439.disposesToOpenReception = true ∧
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ProdigalSonStage.abandonedHome ≠
      FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ProdigalSonStage.restoredToBanquet ∧
    ∀ pa ∈ adjudicatedPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL := by
  refine ⟨rfl, rfl, rfl, (fun h => by cases h), ?_⟩
  intro pa _
  exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩

/-! ## Section 2: Locked Canonical Structures (Counterfeit-Satisfiable Model + Body + B41) -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1422 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1424 span=0..662 register=R2_SACRAMENTAL
@provenance ccc_id=1425 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1426 span=0..686 register=R2_SACRAMENTAL
@provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL
@provenance ccc_id=1428 span=0..475 register=R3_DEONTIC
@provenance ccc_id=1429 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1430 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1431 span=0..532 register=R3_DEONTIC
@provenance ccc_id=1432 span=0..691 register=R3_DEONTIC
@provenance ccc_id=1433 span=0..276 register=R3_DEONTIC
@provenance ccc_id=1434 span=0..579 register=R3_DEONTIC
@provenance ccc_id=1435 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1436 span=0..361 register=R2_SACRAMENTAL
@provenance ccc_id=1438 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1441 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1442 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1443 span=0..428 register=R2_SACRAMENTAL
@provenance ccc_id=1444 span=0..540 register=R2_SACRAMENTAL
@provenance ccc_id=1445 span=0..269 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL
@provenance ccc_id=1448 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL
@provenance ccc_id=1450 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1451 span=0..179 register=R3_DEONTIC
@provenance ccc_id=1452 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1453 span=0..570 register=R3_DEONTIC
@provenance ccc_id=1454 span=0..321 register=R3_DEONTIC
@provenance ccc_id=1455 span=0..355 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
@provenance ccc_id=1457 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1458 span=0..1051 register=R3_DEONTIC
@provenance ccc_id=1459 span=0..640 register=R3_DEONTIC
@provenance ccc_id=1460 span=0..1096 register=R3_DEONTIC
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1462 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1464 span=0..178 register=R2_SACRAMENTAL
@provenance ccc_id=1465 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=1466 span=0..525 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
@provenance ccc_id=1470 span=0..507 register=R2_SACRAMENTAL
@provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1473 span=0..514 register=R3_DEONTIC
@provenance ccc_id=1474 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1477 span=0..546 register=R1_ONTOLOGY
@provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL
@provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL
@provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Unconstrained semantic model signature for `P2_10_PenanceAndReconciliation`.
Shared Kernel singletons (`trinity`, `ecclesial`, `eschatology`, `grace`,
`penanceActConfig`, `exemplar*Cfg`), `Person`, `personIsBaptized`,
`personHasBaptismalCharacter`, `personHasSanctifyingGrace`, `Act`, and
`toKernelAct` project directly from `Ω₀` by `= rfl`. All doctrinal constraints
live strictly inside `CanonicalPenanceAndReconciliationBody` so counterfeit
heresy witnesses are satisfiable without `Body`.
-/
structure CanonicalPenanceAndReconciliationModel where
  -- Direct `Ω₀`-compatible Kernel singletons and configurations
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  grace : GraceGift
  penanceActConfig : PenanceActConfig
  dangerOfDeathPenanceCfg : PenanceActConfig
  noFacultyPenanceCfg : PenanceActConfig
  exemplarOrdinaryCfg : SacramentalConfig
  exemplarDangerOfDeathCfg : SacramentalConfig
  exemplarNoFacultyCfg : SacramentalConfig
  -- Identity/lifecycle carriers projected from `Ω₀`
  Person : Type
  personIsBaptized : Person → Prop
  personHasBaptismalCharacter : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  unbaptizedSample : Person
  baptizedInGraceSample : Person
  baptizedMortalSinSample : Person
  reconciledSample : Person
  -- Action carrier projected from `Ω₀`
  Act : Type
  toKernelAct : Act → MoralAct
  sealBreachAct : Act
  unworthyCommunionAct : Act
  reverentReceptionAct : Act
  -- Dedicated deontic `MoralAct` witnesses (`CCC 1430, 1455..1459, 1467`)
  hollowExternalPenanceMoralAct : MoralAct
  deliberateWithholdingMoralAct : MoralAct
  refuseRestitutionMoralAct : MoralAct
  sincereConfessionMoralAct : MoralAct
  sealBreachIgnoranceMoralAct : MoralAct
  -- Unconstrained domain carriers enabling 1-element collapse mutants without Body
  PunishmentCarrier : Type
  CelebrationCarrier : Type
  TitleCarrier : Type
  ConversionCarrier : Type
  DisciplineCarrier : Type
  FormulaCarrier : Type
  StateCarrier : Type
  -- Carrier samples
  eternalPunishmentSample : PunishmentCarrier
  temporalPunishmentSample : PunishmentCarrier
  individualFormSample : CelebrationCarrier
  generalFormSample : CelebrationCarrier
  titleConversionSample : TitleCarrier
  titleReconciliationSample : TitleCarrier
  firstConversionSample : ConversionCarrier
  secondConversionSample : ConversionCarrier
  ancientDisciplineSample : DisciplineCarrier
  privateDisciplineSample : DisciplineCarrier
  latinFormulaSample : FormulaCarrier
  byzantineFormulaSample : FormulaCarrier
  pilgrimStateSample : StateCarrier
  purgatoryStateSample : StateCarrier
  heavenlyStateSample : StateCarrier
  -- Healing economy & conversion (`1420..1438`)
  /-- @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
  healingEconomy : HealingSacramentEconomy
  /-- @provenance ccc_id=1426 span=0..686 register=R2_SACRAMENTAL -/
  postInitiation : PostInitiationCondition
  /-- @provenance ccc_id=1431 span=0..532 register=R3_DEONTIC -/
  conversionProcess : ConversionProcess
  /-- @provenance ccc_id=1434 span=0..579 register=R3_DEONTIC -/
  interiorForms : InteriorPenanceForms
  /-- @provenance ccc_id=1436 span=0..361 register=R2_SACRAMENTAL -/
  liturgicalSupport : PenitentialLiturgicalSupport
  -- Ecclesial authority, history & absolution formula (`1440..1449`)
  /-- @provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL -/
  sinRupture : SinDoubleRupture
  /-- @provenance ccc_id=1445 span=0..269 register=R2_SACRAMENTAL -/
  apostolicAuthority : ApostolicAbsolutionAuthority
  /-- @provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL -/
  secondPlank : SecondPlankInstitution
  /-- @provenance ccc_id=1448 span=0..675 register=R2_SACRAMENTAL -/
  fundamentalStructure : SacramentFundamentalStructure
  /-- @provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL -/
  absolutionFormula : AbsolutionFormulaStructure
  -- Penitent acts & precepts (`1450..1460`)
  /-- @provenance ccc_id=1452 span=0..298 register=R3_DEONTIC -/
  contritionPerfectNoAbs : ContritionEvaluation
  /-- @provenance ccc_id=1453 span=0..570 register=R3_DEONTIC -/
  contritionAttritionNoAbs : ContritionEvaluation
  contritionAttritionWithAbs : ContritionEvaluation
  /-- @provenance ccc_id=1456 span=0..836 register=R3_DEONTIC -/
  confessionIntegrity : ConfessionIntegritySpec
  /-- @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
  confessionPrecepts : ConfessionPrecepts
  childBeforeFirstCommunionCleared : Bool
  /-- @provenance ccc_id=1459 span=0..640 register=R3_DEONTIC -/
  satisfactionOrder : SatisfactionOrder
  -- Minister, faculty, danger of death & seal (`1461..1467`)
  /-- @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
  absolutionCaseOrdinary : AbsolutionCase
  absolutionCaseDanger : AbsolutionCase
  absolutionCaseReservedBlocked : AbsolutionCase
  ordinaryAuthorityGrade : AbsolutionAuthorityGrade
  reservedCensureStatus : CensureStatus
  /-- @provenance ccc_id=1466 span=0..525 register=R2_SACRAMENTAL -/
  confessorDuties : ConfessorDuties
  /-- @provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL -/
  sealBreachPermitted : Bool
  -- Effects & soul state transitions (`1468..1470`)
  /-- @provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL -/
  subjectPreFall : PenanceSubjectState
  subjectPostFall : PenanceSubjectState
  subjectPostAbsolution : PenanceSubjectState
  /-- @provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL -/
  penanceEffects : PenanceEffects
  -- Indulgences, twofold consequence & treasury (`1471..1479`)
  /-- @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
  sinConsequence : SinConsequenceOntology
  /-- @provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY -/
  communionOfSaints : CommunionOfSaintsExchange
  /-- @provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY -/
  treasury : TreasuryOfTheChurch
  /-- @provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL -/
  indulgenceLiving : IndulgenceApplication
  /-- @provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL -/
  indulgenceDeparted : IndulgenceApplication
  indulgenceHeavenlyBlocked : IndulgenceApplication
  /-- @provenance ccc_id=1473 span=0..514 register=R3_DEONTIC -/
  temporalPractice : TemporalPurificationPractice
  -- Celebration forms & grave necessity (`1480..1484`)
  /-- @provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL -/
  ordinaryRite : OrdinaryRiteElements
  /-- @provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL -/
  byzantineFormula : ByzantineFormulaSpec
  /-- @provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL -/
  celebrationNature : CelebrationNature
  /-- @provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL -/
  generalAbsolutionFeastBlocked : GeneralAbsolutionConditions
  generalAbsolutionValidCase : GeneralAbsolutionConditions
  /-- @provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL -/
  ordinaryWayRule : OrdinaryWayRule
  -- Toggleable doctrinal propositions constrained strictly in Body
  healingIncludesBothSacraments : Prop
  baptismalCharacterPersistsUnderMortalSin : Prop
  ecclesialInseparableFromDivine : Prop
  temporalPurificationRemainsPossible : Prop
  feastCrowdAloneNotGraveNecessity : Prop
  individualConfessionSoleOrdinaryWay : Prop
  indulgencesRequireForgivenGuilt : Prop

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1450 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Doctrinal body constraints for `CCC 1420..1484`. Deliberately excludes the
seven external *In Brief* `B41` bridge conclusions (`IP-1840..IP-1846`).
-/
structure CanonicalPenanceAndReconciliationBody
    (M : CanonicalPenanceAndReconciliationModel) : Prop where
  -- Kernel & `Ω₀` alignment
  trinityDistinct :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit
  ecclesialFullnessHolds : M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch
  purgatoryDistinctFromHell : M.eschatology.purgatoryDistinctFromHell = true
  graceGratuitous : M.grace.gratuitouslyGiven = true
  ordinaryCfgMatches : M.penanceActConfig.baseConfig = M.exemplarOrdinaryCfg
  dangerCfgMatches : M.dangerOfDeathPenanceCfg.baseConfig = M.exemplarDangerOfDeathCfg
  noFacultyCfgMatches : M.noFacultyPenanceCfg.baseConfig = M.exemplarNoFacultyCfg
  -- Critical Kernel nuance (`Sacramental.lean:146-147` vs `SacramentsExt.lean:497-503`)
  penanceActValid : M.penanceActConfig.isValidAbsolution = true
  penanceActOrdinaryNoDanger : M.penanceActConfig.inDangerOfDeath = false
  dangerOfDeathValid : M.dangerOfDeathPenanceCfg.isValidAbsolution = true
  dangerHasNoOrdinaryFaculty : M.dangerOfDeathPenanceCfg.hasCanonicalFaculty = false
  dangerFlagTrue : M.dangerOfDeathPenanceCfg.inDangerOfDeath = true
  noFacultyBaseValid : M.exemplarNoFacultyCfg.isValid = true
  noFacultyBaseMinisterCapable : M.exemplarNoFacultyCfg.ministerCapable = true
  noFacultyMinisterIsPriest : M.exemplarNoFacultyCfg.minister.role = .priest
  noFacultyNoDanger : M.noFacultyPenanceCfg.inDangerOfDeath = false
  noFacultyMissing : M.noFacultyPenanceCfg.hasCanonicalFaculty = false
  -- Strict decoupling of `isBaptized` / `hasBaptismalCharacter` from `hasSanctifyingGrace`
  unbaptizedLacksAll :
    ¬ M.personIsBaptized M.unbaptizedSample ∧
    ¬ M.personHasBaptismalCharacter M.unbaptizedSample ∧
    ¬ M.personHasSanctifyingGrace M.unbaptizedSample
  baptizedInGraceHolds :
    M.personIsBaptized M.baptizedInGraceSample ∧
    M.personHasBaptismalCharacter M.baptizedInGraceSample ∧
    M.personHasSanctifyingGrace M.baptizedInGraceSample
  mortalSinKeepsBaptismBlocksGrace :
    M.personIsBaptized M.baptizedMortalSinSample ∧
    M.personHasBaptismalCharacter M.baptizedMortalSinSample ∧
    ¬ M.personHasSanctifyingGrace M.baptizedMortalSinSample
  reconciledRestoresGraceKeepsCharacter :
    M.personIsBaptized M.reconciledSample ∧
    M.personHasBaptismalCharacter M.reconciledSample ∧
    M.personHasSanctifyingGrace M.reconciledSample
  -- Deontic `MoralAct` constraints (`Ω₀.toKernelAct` + dedicated acts)
  sealBreachEvil : (M.toKernelAct M.sealBreachAct).evaluateObjective = .morallyEvil
  unworthyCommunionEvil : (M.toKernelAct M.unworthyCommunionAct).evaluateObjective = .morallyEvil
  reverentReceptionGood : (M.toKernelAct M.reverentReceptionAct).evaluateObjective = .morallyGood
  hollowPenanceEvil : M.hollowExternalPenanceMoralAct.evaluateObjective = .morallyEvil
  withholdingEvil : M.deliberateWithholdingMoralAct.evaluateObjective = .morallyEvil
  refuseRestitutionEvil : M.refuseRestitutionMoralAct.evaluateObjective = .morallyEvil
  sincereConfessionGood : M.sincereConfessionMoralAct.evaluateObjective = .morallyGood
  sealBreachIgnoranceSeparated :
    M.sealBreachIgnoranceMoralAct.evaluateObjective = .morallyEvil ∧
    M.sealBreachIgnoranceMoralAct.evaluateSubjectiveCulpability = .nonImputable
  -- Non-collapse of domain carriers
  punishmentsDistinct : M.eternalPunishmentSample ≠ M.temporalPunishmentSample
  celebrationFormsDistinct : M.individualFormSample ≠ M.generalFormSample
  titlesDistinct : M.titleConversionSample ≠ M.titleReconciliationSample
  conversionsDistinct : M.firstConversionSample ≠ M.secondConversionSample
  disciplinesDistinct : M.ancientDisciplineSample ≠ M.privateDisciplineSample
  formulasDistinct : M.latinFormulaSample ≠ M.byzantineFormulaSample
  churchStatesDistinct :
    M.pilgrimStateSample ≠ M.purgatoryStateSample ∧
    M.purgatoryStateSample ≠ M.heavenlyStateSample ∧
    M.pilgrimStateSample ≠ M.heavenlyStateSample
  -- Healing economy, conversion & ecclesial structure
  healingCanonical : M.healingEconomy.isCanonical = true
  postInitiationCanonical : M.postInitiation.isCanonical = true
  conversionAuthentic : M.conversionProcess.isAuthentic = true
  classicTriadPresent : M.interiorForms.hasClassicTriad = true
  liturgicalSupportCanonical : M.liturgicalSupport.isCanonical = true
  sinRuptureComplete : M.sinRupture.isComplete = true
  apostolicAuthorityCanonical : M.apostolicAuthority.isCanonical = true
  secondPlankCanonical : M.secondPlank.isCanonical = true
  fundamentalEssencePreserved : M.fundamentalStructure.preservesEssence = true
  absolutionFormulaComplete : M.absolutionFormula.isComplete = true
  -- Contrition, integrity, precepts & satisfaction (`1450..1460`)
  perfectNoAbsSpec :
    M.contritionPerfectNoAbs.kind = .perfectContrition ∧
    M.contritionPerfectNoAbs.inspiredByFaithAndGrace = true ∧
    M.contritionPerfectNoAbs.firmVowToConfessSoon = false ∧
    M.contritionPerfectNoAbs.sacramentalAbsolutionReceived = false
  attritionNoAbsSpec :
    M.contritionAttritionNoAbs.kind = .imperfectAttrition ∧
    M.contritionAttritionNoAbs.sacramentalAbsolutionReceived = false
  attritionWithAbsSpec :
    M.contritionAttritionWithAbs.kind = .imperfectAttrition ∧
    M.contritionAttritionWithAbs.inspiredByFaithAndGrace = true ∧
    M.contritionAttritionWithAbs.sacramentalAbsolutionReceived = true
  confessionIsIntegral : M.confessionIntegrity.isIntegral = true
  preceptsVenialCounsel :
    M.confessionPrecepts.venialConfessionStrictlyRequired = false ∧
    M.confessionPrecepts.venialConfessionStronglyRecommended = true
  preceptsAnnualSatisfied : M.confessionPrecepts.satisfiesAnnualPrecept = true
  childClearedForFirstCommunion : M.childBeforeFirstCommunionCleared = true
  satisfactionCanonical : M.satisfactionOrder.isCanonical = true
  -- Minister, reserved censures & absolute seal (`1461..1467`)
  ordinaryCaseValid : M.absolutionCaseOrdinary.isValidCase = true
  dangerCaseValid : M.absolutionCaseDanger.isValidCase = true
  dangerCaseFlag : M.absolutionCaseDanger.config.inDangerOfDeath = true
  reservedCaseBlocked :
    M.absolutionCaseReservedBlocked.involvesReservedExcommunication = true ∧
    M.absolutionCaseReservedBlocked.config.inDangerOfDeath = false ∧
    M.absolutionCaseReservedBlocked.grantedByPopeOrLocalBishopOrDelegate = false
  ordinaryGradeValid : M.ordinaryAuthorityGrade ≠ .uncommissionedPriest
  reservedCensureKind : M.reservedCensureStatus = .reservedExcommunication
  confessorDutiesFulfilled : M.confessorDuties.isFulfilled = true
  sealDisclosureForbidden : M.sealBreachPermitted = false
  -- Soul-state transitions & spiritual effects (`1468..1470`)
  subjectPreFallState :
    M.subjectPreFall.isBaptized = true ∧
    M.subjectPreFall.hasBaptismalCharacter = true ∧
    M.subjectPreFall.hasSanctifyingGrace = true
  subjectPostFallState :
    M.subjectPostFall.isBaptized = true ∧
    M.subjectPostFall.hasBaptismalCharacter = true ∧
    M.subjectPostFall.hasSanctifyingGrace = false ∧
    M.subjectPostFall.hasConsciousMortalSin = true ∧
    M.subjectPostFall.hasTemporalPunishmentDue = true
  subjectPostAbsMatchesTransition :
    M.subjectPostAbsolution =
      FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.applyAbsolution M.subjectPostFall false
  penanceEffectsComplete :
    M.penanceEffects.reconciledWithGod = true ∧
    M.penanceEffects.graceRestored = true ∧
    M.penanceEffects.reconciledWithChurch = true ∧
    M.penanceEffects.eternalPunishmentRemitted = true ∧
    M.penanceEffects.temporalPunishmentPartiallyRemitted = true ∧
    M.penanceEffects.peaceOfConscience = true ∧
    M.penanceEffects.spiritualStrengthIncreased = true ∧
    M.penanceEffects.reconciledWithSelfAndBrethrenAndCreation = true ∧
    M.penanceEffects.anticipatesFinalJudgment = true
  -- Indulgences, twofold consequence & treasury (`1471..1479`)
  sinConsequenceCanonical : M.sinConsequence.isCanonical = true
  communionOfSaintsCanonical : M.communionOfSaints.isCanonical = true
  treasuryCanonical : M.treasury.isCanonical = true
  indulgenceLivingValid :
    M.indulgenceLiving.isValid = true ∧
    M.indulgenceLiving.targetState = .pilgrimEarth
  indulgenceDepartedValid :
    M.indulgenceDeparted.isValid = true ∧
    M.indulgenceDeparted.targetState = .purgatoryPurifying
  indulgenceHeavenlyFlag : M.indulgenceHeavenlyBlocked.targetState = .heavenlyHomeland
  temporalPracticeOrdered : M.temporalPractice.isWellOrdered = true
  -- Celebration forms & grave necessity (`1480..1484`)
  ordinaryRiteComplete : M.ordinaryRite.isComplete = true
  byzantineIsPrecative :
    M.byzantineFormula.kind = .byzantinePrecative ∧
    M.byzantineFormula.isPrecativeInvocation = true
  celebrationIsEcclesialLiturgical :
    M.celebrationNature.isLiturgicalAction = true ∧
    M.celebrationNature.isEcclesialAndPublic = true
  feastBlockedFlag : M.generalAbsolutionFeastBlocked.largeFeastOrPilgrimageGatheringOnly = true
  generalAbsolutionValid : M.generalAbsolutionValidCase.isValid = true
  ordinaryWayLawful : M.ordinaryWayRule.isLawful = true
  -- Core propositional flags
  healingIncludesBothHolds : M.healingIncludesBothSacraments
  characterPersistsHolds : M.baptismalCharacterPersistsUnderMortalSin
  ecclesialInseparableHolds : M.ecclesialInseparableFromDivine
  temporalPurificationHolds : M.temporalPurificationRemainsPossible
  feastCrowdBlockedHolds : M.feastCrowdAloneNotGraveNecessity
  ordinaryWaySoleHolds : M.individualConfessionSoleOrdinaryWay
  indulgencesRequireGuiltHolds : M.indulgencesRequireForgivenGuilt

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
Target *In Brief* `B41` bridge propositions isolated inside `IP-1840..IP-1846`,
intentionally external to `CanonicalPenanceAndReconciliationBody`.
-/
structure PenanceAndReconciliationInBriefPredicates
    (M : CanonicalPenanceAndReconciliationModel) where
  /-- @provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL -/
  inBrief1485_easterSpiritBreathForgiveOrRetain : Prop
  /-- @provenance ccc_id=1487 span=0..193 register=R3_DEONTIC -/
  inBrief1487_woundsHumanFilialDignity : Prop
  /-- @provenance ccc_id=1488 span=0..147 register=R3_DEONTIC -/
  inBrief1488_noEvilGraverThanSinInFaith : Prop
  /-- @provenance ccc_id=1489 span=0..228 register=R3_DEONTIC -/
  inBrief1489_petitionGraceForSelfAndOthers : Prop
  /-- @provenance ccc_id=1490 span=0..256 register=R3_DEONTIC -/
  inBrief1490_spansPastFutureNourishedByHope : Prop
  /-- @provenance ccc_id=1493 span=0..307 register=R3_DEONTIC -/
  inBrief1493_integralDisclosureRuleSatisfied : Prop
  /-- @provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL -/
  inBrief1496_peaceConsolationAndCombatStrength : Prop

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
Explicit bundle of all seven non-redundant implicit bridge premises (`IP-1840..IP-1846`)
connecting `CCC 1420..1484` to `inBriefBlock_41` (`1485..1498`).
-/
structure PenanceAndReconciliationBridges
    (M : CanonicalPenanceAndReconciliationModel)
    (IB : PenanceAndReconciliationInBriefPredicates M) : Prop where
  ip1840 : IP1840_JohannineEasterMandateBridge
    (M.apostolicAuthority.christDelegatesToApostles = true)
    (M.apostolicAuthority.powerOfBindingAndLoosing = true)
    IB.inBrief1485_easterSpiritBreathForgiveOrRetain
  ip1841 : IP1841_ThreefoldSinWoundBridge
    (M.sinRupture.offendsGod = true)
    (M.sinRupture.damagesChurchCommunion = true)
    (M.sinConsequence.everySinCreatesDisorderedAttachment = true)
    IB.inBrief1487_woundsHumanFilialDignity
  ip1842 : IP1842_SinGravitySuperlativeBridge
    (M.sinConsequence.graveSinDeprivesCommunion = true)
    (M.sinRupture.offendsGod = true)
    IB.inBrief1488_noEvilGraverThanSinInFaith
  ip1843 : IP1843_ConversionTemporalAxesBridge
    (M.conversionProcess.sorrowForPastSin = true)
    (M.conversionProcess.firmResolutionNotToSin = true)
    (M.conversionProcess.hopeInDivineMercy = true)
    IB.inBrief1490_spansPastFutureNourishedByHope
  ip1844 : IP1844_RememberedGraveSinsIntegrityBridge
    (M.confessionIntegrity.diligentExaminationMade = true)
    (M.confessionIntegrity.allRememberedMortalSinsDeclared = true)
    IB.inBrief1493_integralDisclosureRuleSatisfied
  ip1845 : IP1845_AbsolutionConsolationAndStrengthBridge
    (M.subjectPostAbsolution.hasSanctifyingGrace = true ∧
      M.subjectPostAbsolution.inEcclesialCommunion = true)
    (M.subjectPostAbsolution.hasEternalPunishmentDue = false)
    IB.inBrief1496_peaceConsolationAndCombatStrength
  ip1846 : IP1846_PastoralReturnDisposesSacramentBridge
    adjPastoralAnchor_1437
    adjPastoralAnchor_1439
    (M.conversionProcess.precedingDivineGrace = true)
    IB.inBrief1489_petitionGraceForSelfAndOthers

/-! ## Section 3: Key Non-Collapse, Kernel-Nuance & Coherence Theorems -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
Strict decoupling theorem: post-baptismal mortal sin blocks sanctifying grace
while preserving both `isBaptized` and indelible `hasBaptismalCharacter`, and
reconciliation restores grace without erasing character or changing baptism status.
-/
theorem adjudicated_baptism_decoupled_from_grace
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.baptizedMortalSinSample ≠ M.baptizedInGraceSample ∧
    M.baptizedMortalSinSample ≠ M.reconciledSample ∧
    M.baptizedMortalSinSample ≠ M.unbaptizedSample ∧
    M.personIsBaptized M.baptizedMortalSinSample ∧
    M.personHasBaptismalCharacter M.baptizedMortalSinSample ∧
    ¬ M.personHasSanctifyingGrace M.baptizedMortalSinSample ∧
    M.personHasSanctifyingGrace M.reconciledSample ∧
    M.personHasBaptismalCharacter M.reconciledSample := by
  refine ⟨?_, ?_, ?_,
    body.mortalSinKeepsBaptismBlocksGrace.1,
    body.mortalSinKeepsBaptismBlocksGrace.2.1,
    body.mortalSinKeepsBaptismBlocksGrace.2.2,
    body.reconciledRestoresGraceKeepsCharacter.2.2,
    body.reconciledRestoresGraceKeepsCharacter.2.1⟩
  · intro h
    exact body.mortalSinKeepsBaptismBlocksGrace.2.2 (h ▸ body.baptizedInGraceHolds.2.2)
  · intro h
    exact body.mortalSinKeepsBaptismBlocksGrace.2.2 (h ▸ body.reconciledRestoresGraceKeepsCharacter.2.2)
  · intro h
    exact body.unbaptizedLacksAll.1 (h ▸ body.mortalSinKeepsBaptismBlocksGrace.1)

/--
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
Key Kernel nuance theorem: `SacramentalConfig.ministerCapable` (and `isValid`)
for `.penance` only verify priestly/episcopal ordination, whereas canonical
faculty enforcement outside danger of death lives inside
`PenanceActConfig.isValidAbsolution`.
-/
theorem adjudicated_faculty_gap_preserved
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.exemplarNoFacultyCfg.minister.role = .priest ∧
    M.exemplarNoFacultyCfg.ministerCapable = true ∧
    M.exemplarNoFacultyCfg.isValid = true ∧
    M.noFacultyPenanceCfg.inDangerOfDeath = false ∧
    M.noFacultyPenanceCfg.hasCanonicalFaculty = false ∧
    M.noFacultyPenanceCfg.isValidAbsolution = false := by
  exact ⟨body.noFacultyMinisterIsPriest,
    body.noFacultyBaseMinisterCapable,
    body.noFacultyBaseValid,
    body.noFacultyNoDanger,
    body.noFacultyMissing,
    penance_ordinary_requires_canonical_faculty M.noFacultyPenanceCfg
      body.noFacultyNoDanger body.noFacultyMissing⟩

/--
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
In danger of death, any priest may absolve every sin and reserved excommunication
even without ordinary canonical faculties.
-/
theorem adjudicated_danger_of_death_absolves_all
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.dangerOfDeathPenanceCfg.hasCanonicalFaculty = false ∧
    M.dangerOfDeathPenanceCfg.hasAbsolutionAuthority = true ∧
    M.dangerOfDeathPenanceCfg.isValidAbsolution = true ∧
    M.absolutionCaseDanger.canAbsolveExcommunication = true ∧
    M.absolutionCaseReservedBlocked.isValidCase = false := by
  have hd := penance_danger_of_death_exception M.dangerOfDeathPenanceCfg body.dangerFlagTrue
  have hcase := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.danger_of_death_absolves_all
    M.absolutionCaseDanger body.dangerCaseFlag
  have hres := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.reserved_excommunication_blocked_without_delegation
    M.absolutionCaseReservedBlocked
    body.reservedCaseBlocked.1
    body.reservedCaseBlocked.2.1
    body.reservedCaseBlocked.2.2
  exact ⟨body.dangerHasNoOrdinaryFaculty, hd, body.dangerOfDeathValid, hcase.2, hres⟩

/--
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Absolute inviolability of the sacramental seal across both `Kernel.PenanceActConfig`
and `Kernel.MoralAct` (via `Ω₀.toKernelAct`), plus objective/subjective separation
under invincible ignorance.
-/
theorem adjudicated_sacramental_seal_inviolable
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.penanceActConfig.sacramentalSeal = true ∧
    M.penanceActConfig.sealDisclosurePermitted = false ∧
    M.dangerOfDeathPenanceCfg.sacramentalSeal = true ∧
    M.dangerOfDeathPenanceCfg.sealDisclosurePermitted = false ∧
    M.sealBreachPermitted = false ∧
    (M.toKernelAct M.sealBreachAct).evaluateObjective = .morallyEvil ∧
    M.sealBreachIgnoranceMoralAct.evaluateObjective = .morallyEvil ∧
    M.sealBreachIgnoranceMoralAct.evaluateSubjectiveCulpability = .nonImputable := by
  have hs1 := seal_inviolable body.penanceActValid
  have hs2 := seal_inviolable body.dangerOfDeathValid
  exact ⟨hs1.1, hs1.2, hs2.1, hs2.2, body.sealDisclosureForbidden,
    body.sealBreachEvil,
    body.sealBreachIgnoranceSeparated.1,
    body.sealBreachIgnoranceSeparated.2⟩

/--
@provenance ccc_id=1430 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1455 span=0..355 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
@provenance ccc_id=1457 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1459 span=0..640 register=R3_DEONTIC
Summary of all key `R3_DEONTIC` moral-act evaluations in Penance.
-/
theorem adjudicated_deontic_penance_acts
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    (M.toKernelAct M.unworthyCommunionAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.reverentReceptionAct).evaluateObjective = .morallyGood ∧
    M.hollowExternalPenanceMoralAct.evaluateObjective = .morallyEvil ∧
    M.deliberateWithholdingMoralAct.evaluateObjective = .morallyEvil ∧
    M.refuseRestitutionMoralAct.evaluateObjective = .morallyEvil ∧
    M.sincereConfessionMoralAct.evaluateObjective = .morallyGood ∧
    M.unworthyCommunionAct ≠ M.reverentReceptionAct := by
  refine ⟨body.unworthyCommunionEvil, body.reverentReceptionGood,
    body.hollowPenanceEvil, body.withholdingEvil, body.refuseRestitutionEvil,
    body.sincereConfessionGood, ?_⟩
  intro heq
  have h := body.unworthyCommunionEvil
  rw [heq, body.reverentReceptionGood] at h
  cases h

/--
@provenance ccc_id=1452 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1453 span=0..570 register=R3_DEONTIC
Contrition and attrition rules distinguishing remission with vs. without absolution.
-/
theorem adjudicated_contrition_rules
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.contritionPerfectNoAbs.remitsMortalSin = false ∧
    M.contritionAttritionNoAbs.remitsMortalSin = false ∧
    M.contritionAttritionWithAbs.remitsMortalSin = true := by
  exact ⟨FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.perfect_contrition_mortal_requires_vow
      M.contritionPerfectNoAbs body.perfectNoAbsSpec.1
      body.perfectNoAbsSpec.2.2.2 body.perfectNoAbsSpec.2.2.1,
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.attrition_alone_cannot_remit_mortal_sin
      M.contritionAttritionNoAbs body.attritionNoAbsSpec.1 body.attritionNoAbsSpec.2,
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.attrition_with_absolution_remits_mortal_sin
      M.contritionAttritionWithAbs body.attritionWithAbsSpec.1
      body.attritionWithAbsSpec.2.1 body.attritionWithAbsSpec.2.2⟩

/--
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
@provenance ccc_id=1470 span=0..507 register=R2_SACRAMENTAL
Valid absolution restores grace and communion, remits eternal punishment,
preserves baptismal identity and character, and keeps temporal debt tracked.
-/
theorem adjudicated_absolution_state_transition
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.subjectPostAbsolution.hasSanctifyingGrace = true ∧
    M.subjectPostAbsolution.hasConsciousMortalSin = false ∧
    M.subjectPostAbsolution.inEcclesialCommunion = true ∧
    M.subjectPostAbsolution.hasEternalPunishmentDue = false ∧
    M.subjectPostAbsolution.isBaptized = true ∧
    M.subjectPostAbsolution.hasBaptismalCharacter = true ∧
    M.subjectPostAbsolution.hasTemporalPunishmentDue = true := by
  rw [body.subjectPostAbsMatchesTransition]
  have h := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.absolution_effects_and_preservation
    M.subjectPostFall
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_⟩
  · exact h.2.2.2.2.1.trans body.subjectPostFallState.1
  · exact h.2.2.2.2.2.1.trans body.subjectPostFallState.2.1
  · exact h.2.2.2.2.2.2.trans body.subjectPostFallState.2.2.2.2

/--
@provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL
@provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL
Treasury is non-material and inexhaustible; indulgences apply to living pilgrims
and purifying souls in Purgatory, never to the heavenly blessed.
-/
theorem adjudicated_treasury_and_indulgences
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.treasury.isMaterialGoods = false ∧
    M.treasury.christMeritsInfinite = true ∧
    M.treasury.exhaustible = false ∧
    M.indulgenceLiving.isValid = true ∧
    M.indulgenceDeparted.isValid = true ∧
    M.indulgenceHeavenlyBlocked.isValid = false := by
  have ht := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.treasury_non_material_and_infinite
    M.treasury body.treasuryCanonical
  have hh := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.indulgence_not_applicable_to_heavenly
    M.indulgenceHeavenlyBlocked body.indulgenceHeavenlyFlag
  exact ⟨ht.1, ht.2.1, ht.2.2, body.indulgenceLivingValid.1, body.indulgenceDepartedValid.1, hh⟩

/--
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Large feast or pilgrimage crowds alone never constitute grave necessity, and
general absolution requires proper authorization plus intent for later confession.
-/
theorem adjudicated_general_absolution_guard
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.generalAbsolutionFeastBlocked.isGraveNecessity = false ∧
    M.generalAbsolutionFeastBlocked.isValid = false ∧
    M.generalAbsolutionValidCase.isValid = true ∧
    M.ordinaryWayRule.isLawful = true := by
  have hf := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.large_feast_not_grave_necessity
    M.generalAbsolutionFeastBlocked body.feastBlockedFlag
  exact ⟨hf.1, hf.2, body.generalAbsolutionValid, body.ordinaryWayLawful⟩

/--
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL
@provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
Anti-collapse proof confirming all seven domain carriers remain non-degenerate.
-/
theorem adjudicated_carriers_non_degenerate
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.eternalPunishmentSample ≠ M.temporalPunishmentSample ∧
    M.individualFormSample ≠ M.generalFormSample ∧
    M.titleConversionSample ≠ M.titleReconciliationSample ∧
    M.firstConversionSample ≠ M.secondConversionSample ∧
    M.ancientDisciplineSample ≠ M.privateDisciplineSample ∧
    M.latinFormulaSample ≠ M.byzantineFormulaSample ∧
    M.pilgrimStateSample ≠ M.purgatoryStateSample ∧
    M.purgatoryStateSample ≠ M.heavenlyStateSample :=
  ⟨body.punishmentsDistinct, body.celebrationFormsDistinct, body.titlesDistinct,
    body.conversionsDistinct, body.disciplinesDistinct, body.formulasDistinct,
    body.churchStatesDistinct.1, body.churchStatesDistinct.2.1⟩

/-! ## Section 4: *In Brief* `B41` (`CCC 1485..1498`) Entailment Theorems -/

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1441 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1442 span=0..460 register=R2_SACRAMENTAL
*In Brief* `1485` entailment consuming `IP-1840`.
-/
theorem body_entails_inBrief1485
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.apostolicAuthority.christDelegatesToApostles = true ∧
    IB.inBrief1485_easterSpiritBreathForgiveOrRetain := by
  have h := body.apostolicAuthorityCanonical
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ApostolicAbsolutionAuthority.isCanonical,
    Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, bridges.ip1840.apostolicDelegationGroundsJn20Mandate h.1.1.1.1.2 h.1.1.1.2⟩

/--
@provenance ccc_id=1486 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
*In Brief* `1486`: dedicated healing sacrament forgives post-baptismal sins.
-/
theorem body_entails_inBrief1486
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.secondPlank.addressesPostBaptismalGraveSin = true ∧
    M.secondPlank.offersRecoveryOfJustification = true ∧
    M.titleConversionSample ≠ M.titleReconciliationSample := by
  have h := body.secondPlankCanonical
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SecondPlankInstitution.isCanonical,
    Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, body.titlesDistinct⟩

/--
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
*In Brief* `1487` entailment consuming `IP-1841`.
-/
theorem body_entails_inBrief1487
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.sinRupture.offendsGod = true ∧
    M.sinRupture.damagesChurchCommunion = true ∧
    IB.inBrief1487_woundsHumanFilialDignity := by
  have hr := body.sinRuptureComplete
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinDoubleRupture.isComplete,
    Bool.and_eq_true] at hr
  have hc := body.sinConsequenceCanonical
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinConsequenceOntology.isCanonical,
    Bool.and_eq_true] at hc
  exact ⟨hr.1.1.1, hr.1.1.2,
    bridges.ip1841.doubleRuptureAndDisorderWoundFilialDignity hr.1.1.1 hr.1.1.2 hc.1.1.1.2⟩

/--
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
*In Brief* `1488` entailment consuming `IP-1842`.
-/
theorem body_entails_inBrief1488
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.sinConsequence.graveSinDeprivesCommunion = true ∧
    IB.inBrief1488_noEvilGraverThanSinInFaith := by
  have hr := body.sinRuptureComplete
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinDoubleRupture.isComplete,
    Bool.and_eq_true] at hr
  have hc := body.sinConsequenceCanonical
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SinConsequenceOntology.isCanonical,
    Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1,
    bridges.ip1842.deprivationAndOffenseImplyWorstEvilInFaith hc.1.1.1.1.1 hr.1.1.1⟩

/--
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1432 span=0..691 register=R3_DEONTIC
@provenance ccc_id=1437 span=0..226 register=R4_PASTORAL
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
*In Brief* `1489` entailment consuming cross-register `IP-1846`.
-/
theorem body_entails_inBrief1489
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.conversionProcess.precedingDivineGrace = true ∧
    IB.inBrief1489_petitionGraceForSelfAndOthers := by
  have hg := (FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.conversion_requires_preceding_grace
    M.conversionProcess body.conversionAuthentic).1
  exact ⟨hg, bridges.ip1846.promotePastoralMercyToPetitionaryGrace rfl rfl hg⟩

/--
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1431 span=0..532 register=R3_DEONTIC
*In Brief* `1490` entailment consuming `IP-1843`.
-/
theorem body_entails_inBrief1490
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.conversionProcess.sorrowForPastSin = true ∧
    M.conversionProcess.firmResolutionNotToSin = true ∧
    M.conversionProcess.hopeInDivineMercy = true ∧
    IB.inBrief1490_spansPastFutureNourishedByHope := by
  have h := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.conversion_spans_past_future_and_hope
    M.conversionProcess body.conversionAuthentic
  exact ⟨h.1, h.2.1, h.2.2,
    bridges.ip1843.interiorRepentanceSynthesizesTemporalAxes h.1 h.2.1 h.2.2⟩

/--
@provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL
*In Brief* `1491`: three penitent acts plus priestly absolution form one whole.
-/
theorem body_entails_inBrief1491
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.penanceActConfig.penitentActs.contrition ≠ .noContrition ∧
    M.penanceActConfig.penitentActs.integralConfession = true ∧
    M.penanceActConfig.penitentActs.willingnessForSatisfaction = true ∧
    M.penanceActConfig.wordsOfAbsolutionSpoken = true :=
  FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1491_entailment body.penanceActValid

/--
@provenance ccc_id=1492 span=0..233 register=R3_DEONTIC
*In Brief* `1492`: faith-rooted contrition is either perfect or imperfect.
-/
theorem body_entails_inBrief1492
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.contritionAttritionWithAbs.inspiredByFaithAndGrace = true ∧
    (M.contritionAttritionWithAbs.kind = .perfectContrition ∨
      M.contritionAttritionWithAbs.kind = .imperfectAttrition) :=
  ⟨body.attritionWithAbsSpec.2.1, Or.inr body.attritionWithAbsSpec.1⟩

/--
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1454 span=0..321 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
@provenance ccc_id=1458 span=0..1051 register=R3_DEONTIC
*In Brief* `1493` entailment consuming `IP-1844`.
-/
theorem body_entails_inBrief1493
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.confessionIntegrity.allRememberedMortalSinsDeclared = true ∧
    M.confessionPrecepts.venialConfessionStrictlyRequired = false ∧
    M.confessionPrecepts.venialConfessionStronglyRecommended = true ∧
    IB.inBrief1493_integralDisclosureRuleSatisfied := by
  have hint := body.confessionIsIntegral
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.ConfessionIntegritySpec.isIntegral,
    Bool.and_eq_true] at hint
  exact ⟨hint.1.1.2,
    body.preceptsVenialCounsel.1,
    body.preceptsVenialCounsel.2,
    bridges.ip1844.examinationAndDeclarationYieldIntegralRule hint.1.1.1 hint.1.1.2⟩

/--
@provenance ccc_id=1494 span=0..218 register=R3_DEONTIC
@provenance ccc_id=1460 span=0..1096 register=R3_DEONTIC
*In Brief* `1494`: confessor imposes proportional satisfaction ordered to healing.
-/
theorem body_entails_inBrief1494
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.satisfactionOrder.penanceFitsPersonalCondition = true ∧
    M.satisfactionOrder.penanceProportionalToSinGravity = true ∧
    M.satisfactionOrder.seeksSpiritualHealth = true :=
  FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1494_entailment
    M.satisfactionOrder body.satisfactionCanonical

/--
@provenance ccc_id=1495 span=0..128 register=R2_SACRAMENTAL
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
*In Brief* `1495`: outside danger of death, only priests holding canonical faculty absolve.
-/
theorem body_entails_inBrief1495
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    (M.penanceActConfig.baseConfig.minister.role = .bishop ∨
      M.penanceActConfig.baseConfig.minister.role = .priest) ∧
    M.penanceActConfig.hasCanonicalFaculty = true ∧
    M.noFacultyPenanceCfg.isValidAbsolution = false := by
  have h1 := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1495_entailment
    M.penanceActConfig body.penanceActOrdinaryNoDanger body.penanceActValid
  exact ⟨h1.1, h1.2,
    penance_ordinary_requires_canonical_faculty M.noFacultyPenanceCfg
      body.noFacultyNoDanger body.noFacultyMissing⟩

/--
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
*In Brief* `1496` entailment consuming `IP-1845`.
-/
theorem body_entails_inBrief1496
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    M.subjectPostAbsolution.hasSanctifyingGrace = true ∧
    M.subjectPostAbsolution.inEcclesialCommunion = true ∧
    M.subjectPostAbsolution.hasEternalPunishmentDue = false ∧
    M.penanceEffects.temporalPunishmentPartiallyRemitted = true ∧
    IB.inBrief1496_peaceConsolationAndCombatStrength := by
  have h := adjudicated_absolution_state_transition M body
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, body.penanceEffectsComplete.2.2.2.2.1,
    bridges.ip1845.absolutionEffectsYieldPeaceAndStrength ⟨h.1, h.2.2.1⟩ h.2.2.2.1⟩

/--
@provenance ccc_id=1497 span=0..151 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
*In Brief* `1497`: individual integral confession remains the sole ordinary way.
-/
theorem body_entails_inBrief1497
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (r : OrdinaryWayRule) (hlaw : r.isLawful = true)
    (hnoImp : r.physicalOrMoralImpossibility = false) :
    M.individualConfessionSoleOrdinaryWay ∧
    (r.form = .individualPrivate ∨ r.form = .communalWithIndividualAbsolution) :=
  ⟨body.ordinaryWaySoleHolds,
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1497_entailment r hlaw hnoImp⟩

/--
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
@provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL
@provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL
@provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL
*In Brief* `1498`: indulgences remit temporal punishment for the living and Purgatory souls.
-/
theorem body_entails_inBrief1498
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    M.indulgenceLiving.guiltAlreadyForgiven = true ∧
    M.indulgenceLiving.targetState = .pilgrimEarth ∧
    M.indulgenceDeparted.guiltAlreadyForgiven = true ∧
    M.indulgenceDeparted.targetState = .purgatoryPurifying ∧
    M.indulgenceHeavenlyBlocked.isValid = false := by
  have h1 := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1498_entailment
    M.indulgenceLiving body.indulgenceLivingValid.1
  have h2 := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.inBrief_1498_entailment
    M.indulgenceDeparted body.indulgenceDepartedValid.1
  have h3 := FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.indulgence_not_applicable_to_heavenly
    M.indulgenceHeavenlyBlocked body.indulgenceHeavenlyFlag
  exact ⟨h1.1, body.indulgenceLivingValid.2, h2.1, body.indulgenceDepartedValid.2, h3⟩

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1486 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1492 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1494 span=0..218 register=R3_DEONTIC
@provenance ccc_id=1495 span=0..128 register=R2_SACRAMENTAL
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
@provenance ccc_id=1497 span=0..151 register=R2_SACRAMENTAL
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
Combined entailment theorem covering all `14` summaries of `inBriefBlock_41` (`B41`).
-/
theorem body_entails_penance_inBrief
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M)
    (IB : PenanceAndReconciliationInBriefPredicates M)
    (bridges : PenanceAndReconciliationBridges M IB) :
    IB.inBrief1485_easterSpiritBreathForgiveOrRetain ∧
    M.secondPlank.offersRecoveryOfJustification = true ∧
    IB.inBrief1487_woundsHumanFilialDignity ∧
    IB.inBrief1488_noEvilGraverThanSinInFaith ∧
    IB.inBrief1489_petitionGraceForSelfAndOthers ∧
    IB.inBrief1490_spansPastFutureNourishedByHope ∧
    M.penanceActConfig.wordsOfAbsolutionSpoken = true ∧
    M.contritionAttritionWithAbs.inspiredByFaithAndGrace = true ∧
    IB.inBrief1493_integralDisclosureRuleSatisfied ∧
    M.satisfactionOrder.seeksSpiritualHealth = true ∧
    M.noFacultyPenanceCfg.isValidAbsolution = false ∧
    IB.inBrief1496_peaceConsolationAndCombatStrength ∧
    M.individualConfessionSoleOrdinaryWay ∧
    M.indulgenceHeavenlyBlocked.isValid = false := by
  refine ⟨(body_entails_inBrief1485 M body IB bridges).2,
    (body_entails_inBrief1486 M body).2.1,
    (body_entails_inBrief1487 M body IB bridges).2.2,
    (body_entails_inBrief1488 M body IB bridges).2,
    (body_entails_inBrief1489 M body IB bridges).2,
    (body_entails_inBrief1490 M body IB bridges).2.2.2,
    (body_entails_inBrief1491 M body).2.2.2,
    (body_entails_inBrief1492 M body).1,
    (body_entails_inBrief1493 M body IB bridges).2.2.2,
    (body_entails_inBrief1494 M body).2.2,
    penance_ordinary_requires_canonical_faculty M.noFacultyPenanceCfg
      body.noFacultyNoDanger body.noFacultyMissing,
    (body_entails_inBrief1496 M body IB bridges).2.2.2.2,
    body.ordinaryWaySoleHolds,
    (body_entails_inBrief1498 M body).2.2.2.2⟩

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/-- @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
def healingAtoB : HealingSacramentKind → BlindBHealingSacramentKind
  | .penance => .penanceAndReconciliation
  | .anointingOfSick => .anointingOfTheSick

/-- @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
def healingBtoA : BlindBHealingSacramentKind → HealingSacramentKind
  | .penanceAndReconciliation => .penance
  | .anointingOfTheSick => .anointingOfSick

/-- Exact bijection between `BlindA` and `BlindB` healing sacraments preserving `Kernel.SacramentKind`. -/
theorem canonical_blindA_blindB_healing_equiv (a : HealingSacramentKind) (b : BlindBHealingSacramentKind) :
    healingBtoA (healingAtoB a) = a ∧
    healingAtoB (healingBtoA b) = b ∧
    (healingAtoB a).toKernel = a.toSacramentKind := by
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> rfl
  · cases b <;> rfl
  · cases a <;> rfl

/-- @provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL -/
def titleAtoB : PenanceTitle → BlindBPenanceTitle
  | .conversion => .conversion
  | .penance => .penance
  | .confession => .confession
  | .forgiveness => .forgiveness
  | .reconciliation => .reconciliation

/-- @provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL -/
def titleBtoA : BlindBPenanceTitle → PenanceTitle
  | .conversion => .conversion
  | .penance => .penance
  | .confession => .confession
  | .forgiveness => .forgiveness
  | .reconciliation => .reconciliation

/-- Exact bijection across the five traditional titles of Penance. -/
theorem canonical_blindA_blindB_titles_equiv (a : PenanceTitle) (b : BlindBPenanceTitle) :
    titleBtoA (titleAtoB a) = a ∧ titleAtoB (titleBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL -/
def conversionAtoB : ConversionOrder → BlindBConversionStage
  | .firstBaptismal => .firstBaptismalConversion
  | .secondPostBaptismal => .ongoingSecondConversion

/-- @provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL -/
def conversionBtoA : BlindBConversionStage → ConversionOrder
  | .firstBaptismalConversion => .firstBaptismal
  | .ongoingSecondConversion => .secondPostBaptismal

/-- Exact bijection between `BlindA.ConversionOrder` and `BlindB.ConversionStage`. -/
theorem canonical_blindA_blindB_conversion_equiv (a : ConversionOrder) (b : BlindBConversionStage) :
    conversionBtoA (conversionAtoB a) = a ∧ conversionAtoB (conversionBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL -/
def disciplineAtoB : HistoricalPenanceDiscipline → BlindBHistoricalDisciplineEra
  | .ancientPublicOrder => .earlyPublicOrderOfPenitents
  | .irishRepeatablePrivate => .celticMonasticPrivateRepeatable

/-- @provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL -/
def disciplineBtoA : BlindBHistoricalDisciplineEra → HistoricalPenanceDiscipline
  | .earlyPublicOrderOfPenitents => .ancientPublicOrder
  | .celticMonasticPrivateRepeatable => .irishRepeatablePrivate

/-- Exact bijection between historical penitential discipline enumerations. -/
theorem canonical_blindA_blindB_discipline_equiv
    (a : HistoricalPenanceDiscipline) (b : BlindBHistoricalDisciplineEra) :
    disciplineBtoA (disciplineAtoB a) = a ∧ disciplineAtoB (disciplineBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL -/
def formulaAtoB : AbsolutionFormulaKind → BlindBAbsolutionFormulaTradition
  | .latinIndicative => .latinIndicative
  | .byzantinePrecative => .byzantineInvocatory

/-- @provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL -/
def formulaBtoA : BlindBAbsolutionFormulaTradition → AbsolutionFormulaKind
  | .latinIndicative => .latinIndicative
  | .byzantineInvocatory => .byzantinePrecative

/-- Exact bijection between Latin and Byzantine absolution formula kinds. -/
theorem canonical_blindA_blindB_formula_equiv
    (a : AbsolutionFormulaKind) (b : BlindBAbsolutionFormulaTradition) :
    formulaBtoA (formulaAtoB a) = a ∧ formulaAtoB (formulaBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
def punishmentAtoB : PunishmentKind → BlindBPunishmentSpecies
  | .eternalPunishment => .eternalPrivationOfGod
  | .temporalPunishment => .temporalUnhealthyAttachment

/-- @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
def punishmentBtoA : BlindBPunishmentSpecies → PunishmentKind
  | .eternalPrivationOfGod => .eternalPunishment
  | .temporalUnhealthyAttachment => .temporalPunishment

/-- Exact bijection between sin's eternal and temporal punishment consequences. -/
theorem canonical_blindA_blindB_punishment_equiv
    (a : PunishmentKind) (b : BlindBPunishmentSpecies) :
    punishmentBtoA (punishmentAtoB a) = a ∧ punishmentAtoB (punishmentBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
def indulgenceScopeAtoB : IndulgenceScope → BlindBIndulgenceScope
  | .partialRemission => .partialRemission
  | .plenaryRemission => .plenaryRemission

/-- @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
def indulgenceScopeBtoA : BlindBIndulgenceScope → IndulgenceScope
  | .partialRemission => .partialRemission
  | .plenaryRemission => .plenaryRemission

/-- Exact bijection between partial and plenary indulgence scopes. -/
theorem canonical_blindA_blindB_indulgence_scope_equiv
    (a : IndulgenceScope) (b : BlindBIndulgenceScope) :
    indulgenceScopeBtoA (indulgenceScopeAtoB a) = a ∧ indulgenceScopeAtoB (indulgenceScopeBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY -/
def churchStateAtoB : ChurchState → BlindBCommunionState
  | .pilgrimEarth => .pilgrimEarth
  | .purgatoryPurifying => .purifyingPurgatory
  | .heavenlyHomeland => .heavenlyGlory

/-- @provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY -/
def churchStateBtoA : BlindBCommunionState → ChurchState
  | .pilgrimEarth => .pilgrimEarth
  | .purifyingPurgatory => .purgatoryPurifying
  | .heavenlyGlory => .heavenlyHomeland

/-- Exact bijection across the three states of the communion of saints. -/
theorem canonical_blindA_blindB_church_state_equiv
    (a : ChurchState) (b : BlindBCommunionState) :
    churchStateBtoA (churchStateAtoB a) = a ∧ churchStateAtoB (churchStateBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/-- @provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL -/
def celebrationFormAtoB : CelebrationForm → BlindBCelebrationForm
  | .individualPrivate => .individualPrivateRite
  | .communalWithIndividualAbsolution => .communalWithIndividualAbsolution
  | .communalGeneralAbsolution => .communalGeneralAbsolution

/-- @provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL -/
def celebrationFormBtoA : BlindBCelebrationForm → CelebrationForm
  | .individualPrivateRite => .individualPrivate
  | .communalWithIndividualAbsolution => .communalWithIndividualAbsolution
  | .communalGeneralAbsolution => .communalGeneralAbsolution

/-- Exact bijection across the three liturgical celebration forms of Penance. -/
theorem canonical_blindA_blindB_celebration_form_equiv
    (a : CelebrationForm) (b : BlindBCelebrationForm) :
    celebrationFormBtoA (celebrationFormAtoB a) = a ∧ celebrationFormAtoB (celebrationFormBtoA b) = b := by
  constructor
  · cases a <;> rfl
  · cases b <;> rfl

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Cross-track equivalence confirming `Canonical`, `BlindA`, and `BlindB` agree on
the baptism-vs-grace separation, canonical faculty gap, and inviolable seal.
-/
theorem canonical_blindA_blindB_kernel_equiv
    (M : CanonicalPenanceAndReconciliationModel)
    (body : CanonicalPenanceAndReconciliationBody M) :
    (∃ s : PenanceSubjectState,
      s.isBaptized = true ∧ s.hasBaptismalCharacter = true ∧
      s.hasSanctifyingGrace = false ∧ s.hasConsciousMortalSin = true) ∧
    (∃ s : BaptizedSoulState,
      s.isBaptized = true ∧ s.baptismalCharacterIntact = true ∧ s.hasSanctifyingGrace = false) ∧
    (∃ p : PenanceActConfig,
      p.baseConfig.isValid = true ∧ p.hasCanonicalFaculty = false ∧
      p.inDangerOfDeath = false ∧ p.isValidAbsolution = false) ∧
    (M.penanceActConfig.sacramentalSeal = true ∧ M.penanceActConfig.sealDisclosurePermitted = false) := by
  refine ⟨FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.baptized_and_grace_independent,
    FormalCCC.BlindB.Pillar2.PenanceAndReconciliation.baptized_distinct_from_sanctifying_grace,
    ?_,
    seal_inviolable body.penanceActValid⟩
  obtain ⟨p, hv, _, hd, hf, hinv⟩ :=
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.base_valid_does_not_suffice_without_canonical_faculty
  exact ⟨p, hv, hf, hd, hinv⟩

/--
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
Documents the resolved divergence `DIV-P2-1001`: `BlindB`'s `GraveNecessityConditions.isAuthorized`
omitted `largeFeastOrPilgrimageCrowdOnly` as a guard when death/dearth flags were set,
whereas Canonical adopts `BlindA`'s strict guard rejecting feast-only requests.
-/
theorem canonical_resolves_blindB_feast_guard
    (g : GeneralAbsolutionConditions)
    (hfeast : g.largeFeastOrPilgrimageGatheringOnly = true) :
    g.isGraveNecessity = false ∧ g.isValid = false :=
  FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.large_feast_not_grave_necessity g hfeast

end FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation
