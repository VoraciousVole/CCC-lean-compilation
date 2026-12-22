import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.NinthCommandment
import FormalCCC.ImplicitPremises.Pillar3.NinthCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_25_NinthCommandment`
(`CCC 2514..2533`, Tier 2, `inBriefBlock_69` / `B69`):
- Independently audits `FormalCCC.BlindA.Pillar3.NinthCommandment` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, `FormalCCC.Kernel.MoralLawExt`, and
  `FormalCCC.Kernel.Pastoral`.
- Covers all `20 / 20` paragraphs (`2514..2527` body + `2528..2533` *In Brief*;
  primary registers `R1=2, R2=0, R3=15, R4=3`).
- Hardens Track A:
  1. Separates unconstrained `CanonicalNinthCommandmentModel : Type 1` from
     `CanonicalNinthCommandmentBody : Prop` for upfront counterfeit-satisfiability
     in Stage 3 mutants (no proof fields or locked `Bool`s in `Model`).
  2. Promotes all six `B69` bridges (`IP-2440 .. IP-2445`) into cataloged
     `implicit-premise` structures with constructive non-redundancy
     countermodels, leaving all bridge target predicates unconstrained in `Body`.
  3. Verifies all `20` `secondaryRegisters` entries and all `12` non-empty
     `marginCrossRefs` lists (`sum = 22`) alongside `inBriefBlock_69`.
  4. Anchors all `3` `R4_PASTORAL` paragraphs (`2519, 2527, 2531`) without
     vacuous `True` theorems.
  5. Exposes `Ω₀`-compatible singleton fields (`creator`, `creature`,
     `humanNature`, `originalSin` from `CreedExt`, `supernaturalLife`,
     `cooperation`, `beatitudeTeleology`, `virtueHabit`, `freedom`,
     `lawHierarchy`, `Person`, `Act`, `toKernelAct`) plus decoupled person
     ledger predicates for exact `= rfl` projection in Stage 3.
  6. Proves lossless projection into `BlindA`'s `NinthCommandmentSystem`.
-/

namespace FormalCCC.Adjudicated.Pillar3.NinthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.NinthCommandment

/-! ## Section 0: Re-Exported Domain Taxonomies -/

abbrev ConcupiscenceKind := FormalCCC.BlindA.Pillar3.NinthCommandment.ConcupiscenceKind
abbrev PurificationMeansKind := FormalCCC.BlindA.Pillar3.NinthCommandment.PurificationMeansKind

/-! ## Section 1: Cluster `B69` Alignment, Pastoral Anchors & Metadata Verification -/

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Verified cluster descriptor for `P3_25_NinthCommandment` (`CCC 2514..2533`).
-/
def adjClusterRef_P3_25 : ClusterRef :=
  { clusterId := "P3_25_NinthCommandment"
    pillar := 3
    startId := 2514
    endId := 2533
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Ordered slice of all `20` structural nodes (`CCC 2514..2533`) inside `p3Chunk16[23..42]`.
-/
def adjNinthCommandmentNodes : List ParagraphNode :=
  (p3Chunk16.drop 23).take 20

/--
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
Verified `LiturgicalPrayerAnchor` for `CCC 2519` (Scripture footnote, sixth Beatitude).
-/
def adjLiturgicalAnchor_2519 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := FormalCCC.BlindA.Pillar3.NinthCommandment.node2519
        span := { cccId := 2519, spanStart := 0, spanEnd := 353, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := rfl
        validSpan := rfl }
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2527` (council footnote, Gospel renewal of culture).
-/
def adjPastoralAnchor_2527 : PastoralAnchor :=
  { node := FormalCCC.BlindA.Pillar3.NinthCommandment.node2527
    span := { cccId := 2527, spanStart := 0, spanEnd := 445, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2531` (*In Brief* `B69`, pure in heart see God).
-/
def adjPastoralAnchor_2531 : PastoralAnchor :=
  { node := FormalCCC.BlindA.Pillar3.NinthCommandment.node2531
    span := { cccId := 2531, spanStart := 0, spanEnd := 97, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Non-vacuous verification of all three `R4_PASTORAL` structural anchors (`2519, 2527, 2531`).
-/
theorem adjudicated_pastoral_anchors_verified :
    adjLiturgicalAnchor_2519.anchor.node.cccId = 2519 ∧
    adjLiturgicalAnchor_2519.anchor.span.spanEnd = 353 ∧
    adjPastoralAnchor_2527.node.cccId = 2527 ∧
    adjPastoralAnchor_2527.span.spanEnd = 445 ∧
    adjPastoralAnchor_2531.node.cccId = 2531 ∧
    adjPastoralAnchor_2531.span.spanEnd = 97 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Expected `secondaryRegisters` sequence for all `20` paragraphs `CCC 2514..2533`. -/
private def expectedP3_25SecondaryRegs : List (List LogicalRegister) :=
  [[], [.R3_DEONTIC], [.R3_DEONTIC], [.R4_PASTORAL],
   [.R1_ONTOLOGY, .R4_PASTORAL], [.R1_ONTOLOGY], [.R2_SACRAMENTAL, .R4_PASTORAL], [],
   [], [], [], [],
   [], [.R1_ONTOLOGY, .R3_DEONTIC], [], [],
   [], [.R1_ONTOLOGY], [.R4_PASTORAL], []]

/-- Expected non-empty `(cccId, marginCrossRefs)` pairs (`12` entries, sum `22`). -/
private def expectedP3_25NonEmptyXrefs : List (Nat × List Nat) :=
  [(2514, [377, 400]), (2515, [405]), (2516, [362, 407]), (2517, [1809, 368]),
   (2518, [158, 94]), (2519, [2501, 2548, 2819]), (2520, [1264, 1752, 1762, 2337, 2846]),
   (2522, [2492]), (2523, [2354]), (2525, [2344]), (2526, [1740]), (2527, [1204])]

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2517 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2518 span=0..583 register=R3_DEONTIC
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
@provenance ccc_id=2521 span=0..350 register=R3_DEONTIC
@provenance ccc_id=2522 span=0..391 register=R3_DEONTIC
@provenance ccc_id=2523 span=0..402 register=R3_DEONTIC
@provenance ccc_id=2524 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2525 span=0..286 register=R3_DEONTIC
@provenance ccc_id=2526 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Full structural verification of `inBriefBlock_69` (`B69`), exact `20`-node IDs
(`2514..2533`), primary register counts (`2 R1, 0 R2, 15 R3, 3 R4`), all `20`
`secondaryRegisters` entries, and all `12` non-empty `marginCrossRefs` lists
(total `22`).
-/
theorem adjudicated_inBriefBlock_B69_aligned :
    adjClusterRef_P3_25.isValid = true ∧
    inBriefBlock_69.blockId = "B69" ∧
    inBriefBlock_69.pillar = 3 ∧
    blockValid inBriefBlock_69 = true ∧
    inBriefBlock_69.isCrossArticle = false ∧
    inBriefBlock_69.bodyIds = List.range' 2514 14 ∧
    inBriefBlock_69.inBriefIds = List.range' 2528 6 ∧
    adjNinthCommandmentNodes.length = 20 ∧
    adjNinthCommandmentNodes.map (·.cccId) = List.range' 2514 20 ∧
    adjNinthCommandmentNodes.all nodeValid = true ∧
    adjNinthCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjNinthCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjNinthCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 15 ∧
    adjNinthCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjNinthCommandmentNodes.map (·.secondaryRegisters) = expectedP3_25SecondaryRegs ∧
    (adjNinthCommandmentNodes.filter (fun n => !n.marginCrossRefs.isEmpty)).map
      (fun n => (n.cccId, n.marginCrossRefs)) = expectedP3_25NonEmptyXrefs ∧
    (adjNinthCommandmentNodes.map (fun n => n.marginCrossRefs.length)).sum = 22 := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
@provenance ccc_id=2521 span=0..350 register=R3_DEONTIC
Unconstrained carrier model for `P3_25_NinthCommandment`. Contains NO doctrinal
proof fields so Stage 3 mutant refutations can construct explicit counterfeit
`M_heretic` instances without `CanonicalNinthCommandmentBody`. Every singleton
and carrier type matches `FormalCCC.Models.CanonicalUniverse.Ω₀` for exact
`= rfl` projection (including `originalSin : OriginalSinTransmission` from
`FormalCCC.Kernel.CreedExt`).
-/
structure CanonicalNinthCommandmentModel : Type 1 where
  -- Shared `Ω₀` singletons
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  originalSin : OriginalSinTransmission
  supernaturalLife : SupernaturalLife
  cooperation : GraceFreeWillCooperation
  beatitudeTeleology : BeatitudeTeleology
  virtueHabit : VirtueHabit
  freedom : HumanFreedom
  lawHierarchy : LawHierarchy
  -- Shared `Ω₀` carriers & decoupled person ledger predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personHasIndelibleBaptismalCharacter : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- 2514..2516: Concupiscence & composite human struggle
  ninthTarget : ConcupiscenceKind
  tenthTarget : ConcupiscenceKind
  unconsentedInclinationRef : Act
  stemsFromFirstSin : Bool
  unsettlesMoralFacultiesAndInclinesToSin : Bool
  notASinInItself : Bool
  spiritualBattleConcernsVirtuesAndVices : Bool
  linkedCrossRef377 : Nat
  linkedCrossRef400 : Nat
  linkedCrossRef405 : Nat
  linkedCrossRef362 : Nat
  linkedCrossRef407 : Nat
  -- 2517..2520: Purification of the heart & sixth Beatitude
  pureIntention : VoluntaryIntention
  heartIsSeatOfMoralPersonality : Bool
  attunedInCharityChastityOrthodoxy : Bool
  baptismPurifiesAllSinsYetStruggleRemains : Bool
  continenceRequiresDivineGift : Bool
  allFourMeansPracticed : List PurificationMeansKind
  visionOfGodAnchor2519 : LiturgicalPrayerAnchor
  linkedCrossRef1809 : Nat
  linkedCrossRef368 : Nat
  linkedCrossRef158 : Nat
  linkedCrossRef94 : Nat
  linkedCrossRef2501 : Nat
  linkedCrossRef1264 : Nat
  linkedCrossRef1752 : Nat
  linkedCrossRef2337 : Nat
  linkedCrossRef2846 : Nat
  -- 2521..2527: Modesty & purification of social climate
  modestyIntegralToTemperance : Bool
  protectsIntimateCenterOfPerson : Bool
  patienceDecencyAndDiscretion : Bool
  protectsFeelingsAndBodyFromVoyeurism : Bool
  culturalFormsVaryDignityUniversal : Bool
  educatesYouthInRespectForPerson : Bool
  socialClimateAndMediaRestraint : Bool
  rejectsMoralPermissivenessError : Bool
  gospelRenewalAnchor2527 : PastoralAnchor
  linkedCrossRef2492 : Nat
  linkedCrossRef2354 : Nat
  linkedCrossRef2344 : Nat
  linkedCrossRef1740 : Nat
  linkedCrossRef1204 : Nat
  -- 2531: *In Brief* pastoral anchor
  inBriefVisionAnchor2531 : PastoralAnchor
  -- Unconstrained B69 bridge targets (NOT locked in CanonicalNinthCommandmentBody)
  internalAdulteryWarningSummary : Prop
  warnsAgainstCarnalConcupiscenceSummary : Prop
  purifyHeartAndTemperanceSummary : Prop
  pureInHeartSeeGodAnticipatesBeatitudeSummary : Prop
  fourPurificationMeansUnitedSummary : Prop
  modestyProtectsIntimateCenterSummary : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 2514..2527`, `2531` anchor) -/

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Frozen doctrinal body constraints covering every literal assertion of `CCC 2514..2527`,
Kernel canonicity, cross-singleton coherence, and all three `R4_PASTORAL` anchor matches
(`2519, 2527, 2531`). All six `B69` *In Brief* extension predicates (`IP-2440 .. IP-2445`)
remain unconstrained here.
-/
structure CanonicalNinthCommandmentBody (M : CanonicalNinthCommandmentModel) : Prop where
  -- Kernel canonicity & cross-singleton coherence
  creatorInfinite : M.creator.isInfinite = true
  creatorSimple : M.creator.isSimple = true
  creatorEternal : M.creator.isEternal = true
  creatureFinite : M.creature.isFinite = true
  humanNatureCanonical : M.humanNature.isCanonical = true
  humanNatureMatchesCreature : M.humanNature.creatureProfile = M.creature
  originalSinCanonical : M.originalSin.isCanonical = true
  originalSinMatchesHuman : M.originalSin.humanNature = M.humanNature
  supernaturalLifeActive : M.supernaturalLife.isActive = true
  cooperationGraceMatchesLife : M.cooperation.grace = M.supernaturalLife.grace
  cooperationFreedomMatches : M.cooperation.freedom = M.freedom
  cooperationAuthenticMerit : M.cooperation.isAuthenticMerit = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  beatitudeMatchesCreator : M.beatitudeTeleology.creator = M.creator
  virtueHabitCanonical : M.virtueHabit.isCanonical = true
  virtueHabitMatchesLife : M.virtueHabit.rootedInSupernaturalLife = M.supernaturalLife
  freedomAuthentic : M.freedom.isAuthenticExercise = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  -- Non-degenerate person domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  -- 2514..2516
  h2514_2516 :
    M.ninthTarget = .lustOfFlesh ∧
    M.tenthTarget = .lustOfEyes ∧
    M.ninthTarget ≠ M.tenthTarget ∧
    (M.toKernelAct M.unconsentedInclinationRef).isDeliberate = false ∧
    M.stemsFromFirstSin = true ∧
    M.unsettlesMoralFacultiesAndInclinesToSin = true ∧
    M.notASinInItself = true ∧
    M.spiritualBattleConcernsVirtuesAndVices = true ∧
    M.linkedCrossRef377 = 377 ∧
    M.linkedCrossRef400 = 400 ∧
    M.linkedCrossRef405 = 405 ∧
    M.linkedCrossRef362 = 362 ∧
    M.linkedCrossRef407 = 407
  -- 2517..2520
  h2517_2520 :
    M.pureIntention.allEndsGood = true ∧
    M.heartIsSeatOfMoralPersonality = true ∧
    M.attunedInCharityChastityOrthodoxy = true ∧
    M.baptismPurifiesAllSinsYetStruggleRemains = true ∧
    M.continenceRequiresDivineGift = true ∧
    M.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
    M.allFourMeansPracticed.contains .purityOfIntention = true ∧
    M.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
    M.allFourMeansPracticed.contains .prayerForContinence = true ∧
    M.visionOfGodAnchor2519.anchor.node = FormalCCC.BlindA.Pillar3.NinthCommandment.node2519 ∧
    M.linkedCrossRef1809 = 1809 ∧
    M.linkedCrossRef368 = 368 ∧
    M.linkedCrossRef158 = 158 ∧
    M.linkedCrossRef94 = 94 ∧
    M.linkedCrossRef2501 = 2501 ∧
    M.linkedCrossRef1264 = 1264 ∧
    M.linkedCrossRef1752 = 1752 ∧
    M.linkedCrossRef2337 = 2337 ∧
    M.linkedCrossRef2846 = 2846
  -- 2521..2527
  h2521_2527 :
    M.modestyIntegralToTemperance = true ∧
    M.protectsIntimateCenterOfPerson = true ∧
    M.patienceDecencyAndDiscretion = true ∧
    M.protectsFeelingsAndBodyFromVoyeurism = true ∧
    M.culturalFormsVaryDignityUniversal = true ∧
    M.educatesYouthInRespectForPerson = true ∧
    M.socialClimateAndMediaRestraint = true ∧
    M.rejectsMoralPermissivenessError = true ∧
    M.gospelRenewalAnchor2527.node = FormalCCC.BlindA.Pillar3.NinthCommandment.node2527 ∧
    M.linkedCrossRef2492 = 2492 ∧
    M.linkedCrossRef2354 = 2354 ∧
    M.linkedCrossRef2344 = 2344 ∧
    M.linkedCrossRef1740 = 1740 ∧
    M.linkedCrossRef1204 = 1204
  -- 2531 pastoral anchor alignment
  h2531_anchor :
    M.inBriefVisionAnchor2531.node = FormalCCC.BlindA.Pillar3.NinthCommandment.node2531

/-! ## Section 4: *In Brief* `B69` Core & Full Predicates (`CCC 2528..2533`) -/

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
Direct literal core for `CCC 2528`.
-/
structure InBrief2528_Core (M : CanonicalNinthCommandmentModel) : Prop where
  carnalTargetSet : M.ninthTarget = .lustOfFlesh
  heartSeat : M.heartIsSeatOfMoralPersonality = true

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
Full `CCC 2528` summary requiring `IP-2440`.
-/
structure InBrief2528_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2528_Core M
  summary : M.internalAdulteryWarningSummary

/--
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
Direct literal core for `CCC 2529`.
-/
structure InBrief2529_Core (M : CanonicalNinthCommandmentModel) : Prop where
  distinctTargets : M.ninthTarget = .lustOfFlesh ∧ M.ninthTarget ≠ M.tenthTarget
  inclinationNonDeliberate :
    (M.toKernelAct M.unconsentedInclinationRef).evaluateObjective = .nonDeliberate

/--
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
Full `CCC 2529` summary requiring `IP-2441`.
-/
structure InBrief2529_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2529_Core M
  summary : M.warnsAgainstCarnalConcupiscenceSummary

/--
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
Direct literal core for `CCC 2530`.
-/
structure InBrief2530_Core (M : CanonicalNinthCommandmentModel) : Prop where
  attunedHeart : M.attunedInCharityChastityOrthodoxy = true
  modestyTemperance : M.modestyIntegralToTemperance = true

/--
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
Full `CCC 2530` summary requiring `IP-2442`.
-/
structure InBrief2530_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2530_Core M
  summary : M.purifyHeartAndTemperanceSummary

/--
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Direct literal core for `CCC 2531`.
-/
structure InBrief2531_Core (M : CanonicalNinthCommandmentModel) : Prop where
  anchor2519 : M.visionOfGodAnchor2519.anchor.node.cccId = 2519
  anchor2531 : M.inBriefVisionAnchor2531.node.cccId = 2531

/--
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Full `CCC 2531` summary requiring `IP-2443`.
-/
structure InBrief2531_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2531_Core M
  summary : M.pureInHeartSeeGodAnticipatesBeatitudeSummary

/--
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
Direct literal core for `CCC 2532`.
-/
structure InBrief2532_Core (M : CanonicalNinthCommandmentModel) : Prop where
  allFourMeans :
    M.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
    M.allFourMeansPracticed.contains .purityOfIntention = true ∧
    M.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
    M.allFourMeansPracticed.contains .prayerForContinence = true
  baptismStruggleRemains : M.baptismPurifiesAllSinsYetStruggleRemains = true

/--
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
Full `CCC 2532` summary requiring `IP-2444`.
-/
structure InBrief2532_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2532_Core M
  summary : M.fourPurificationMeansUnitedSummary

/--
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Direct literal core for `CCC 2533`.
-/
structure InBrief2533_Core (M : CanonicalNinthCommandmentModel) : Prop where
  modestyTemperance : M.modestyIntegralToTemperance = true
  culturalDignityUniversal : M.culturalFormsVaryDignityUniversal = true

/--
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Full `CCC 2533` summary requiring `IP-2445`.
-/
structure InBrief2533_Full (M : CanonicalNinthCommandmentModel) : Prop where
  core : InBrief2533_Core M
  summary : M.modestyProtectsIntimateCenterSummary

/-- Complete `B69` *In Brief* bundle (`CCC 2528..2533`). -/
structure NinthCommandmentInBriefPredicates (M : CanonicalNinthCommandmentModel) : Prop where
  ib2528 : InBrief2528_Full M
  ib2529 : InBrief2529_Full M
  ib2530 : InBrief2530_Full M
  ib2531 : InBrief2531_Full M
  ib2532 : InBrief2532_Full M
  ib2533 : InBrief2533_Full M

/-! ## Section 5: Direct Core Entailments & `IP-2440..2445` Full Entailments -/

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
Direct literal entailment for `CCC 2528` core.
-/
theorem body_directly_entails_inBrief2528_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2528_Core M :=
  ⟨hB.h2514_2516.1, hB.h2517_2520.2.1⟩

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
Full `CCC 2528` entailment via `IP-2440`.
-/
theorem body_entails_inBrief2528
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2440 : IP2440_LustfulLookInternalAdulteryBridge
      (M.ninthTarget = .lustOfFlesh)
      (M.heartIsSeatOfMoralPersonality = true)
      M.internalAdulteryWarningSummary) :
    InBrief2528_Full M :=
  let c := body_directly_entails_inBrief2528_core M hB
  ⟨c, h2440.covetousnessInHeartConstitutesInternalAdultery c.carnalTargetSet c.heartSeat⟩

/--
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
Direct literal entailment for `CCC 2529` core.
-/
theorem body_directly_entails_inBrief2529_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2529_Core M :=
  ⟨⟨hB.h2514_2516.1, hB.h2514_2516.2.2.1⟩,
   by simp [MoralAct.evaluateObjective, hB.h2514_2516.2.2.2.1]⟩

/--
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
Full `CCC 2529` entailment via `IP-2441`.
-/
theorem body_entails_inBrief2529
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2441 : IP2441_CarnalConcupiscenceWarningBridge
      (M.ninthTarget = .lustOfFlesh ∧ M.ninthTarget ≠ M.tenthTarget)
      ((M.toKernelAct M.unconsentedInclinationRef).evaluateObjective = .nonDeliberate)
      M.warnsAgainstCarnalConcupiscenceSummary) :
    InBrief2529_Full M :=
  let c := body_directly_entails_inBrief2529_core M hB
  ⟨c, h2441.distinctionFramesNinthPreceptWarning c.distinctTargets c.inclinationNonDeliberate⟩

/--
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
Direct literal entailment for `CCC 2530` core.
-/
theorem body_directly_entails_inBrief2530_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2530_Core M :=
  ⟨hB.h2517_2520.2.2.1, hB.h2521_2527.1⟩

/--
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
Full `CCC 2530` entailment via `IP-2442`.
-/
theorem body_entails_inBrief2530
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2442 : IP2442_HeartPurificationTemperancePairBridge
      (M.attunedInCharityChastityOrthodoxy = true)
      (M.modestyIntegralToTemperance = true)
      M.purifyHeartAndTemperanceSummary) :
    InBrief2530_Full M :=
  let c := body_directly_entails_inBrief2530_core M hB
  ⟨c, h2442.purityAndTemperanceFormPairedImperative c.attunedHeart c.modestyTemperance⟩

/--
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Direct literal entailment for `CCC 2531` core.
-/
theorem body_directly_entails_inBrief2531_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2531_Core M :=
  ⟨by rw [hB.h2517_2520.2.2.2.2.2.2.2.2.2.1]; rfl,
   by rw [hB.h2531_anchor]; rfl⟩

/--
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Full `CCC 2531` entailment via `IP-2443`.
-/
theorem body_entails_inBrief2531
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2443 : IP2443_PresentGodwardVisionBeatitudeBridge
      (M.visionOfGodAnchor2519.anchor.node.cccId = 2519)
      (M.inBriefVisionAnchor2531.node.cccId = 2531)
      M.pureInHeartSeeGodAnticipatesBeatitudeSummary) :
    InBrief2531_Full M :=
  let c := body_directly_entails_inBrief2531_core M hB
  ⟨c, h2443.presentPurityAnticipatesBeatificVision c.anchor2519 c.anchor2531⟩

/--
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
Direct literal entailment for `CCC 2532` core.
-/
theorem body_directly_entails_inBrief2532_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2532_Core M :=
  ⟨⟨hB.h2517_2520.2.2.2.2.2.1,
    hB.h2517_2520.2.2.2.2.2.2.1,
    hB.h2517_2520.2.2.2.2.2.2.2.1,
    hB.h2517_2520.2.2.2.2.2.2.2.2.1⟩,
   hB.h2517_2520.2.2.2.1⟩

/--
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
Full `CCC 2532` entailment via `IP-2444`.
-/
theorem body_entails_inBrief2532
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2444 : IP2444_FourPurificationMeansRegimenBridge
      (M.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
       M.allFourMeansPracticed.contains .purityOfIntention = true ∧
       M.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
       M.allFourMeansPracticed.contains .prayerForContinence = true)
      (M.baptismPurifiesAllSinsYetStruggleRemains = true)
      M.fourPurificationMeansUnitedSummary) :
    InBrief2532_Full M :=
  let c := body_directly_entails_inBrief2532_core M hB
  ⟨c, h2444.fourMeansFormUnifiedRegimen c.allFourMeans c.baptismStruggleRemains⟩

/--
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Direct literal entailment for `CCC 2533` core.
-/
theorem body_directly_entails_inBrief2533_core
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    InBrief2533_Core M :=
  ⟨hB.h2521_2527.1, hB.h2521_2527.2.2.2.2.1⟩

/--
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Full `CCC 2533` entailment via `IP-2445`.
-/
theorem body_entails_inBrief2533
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2445 : IP2445_ModestyUniversalTemperanceNormBridge
      (M.modestyIntegralToTemperance = true)
      (M.culturalFormsVaryDignityUniversal = true)
      M.modestyProtectsIntimateCenterSummary) :
    InBrief2533_Full M :=
  let c := body_directly_entails_inBrief2533_core M hB
  ⟨c, h2445.temperanceAndUniversalDignityProtectCenter
    c.modestyTemperance c.culturalDignityUniversal⟩

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Complete `B69` *In Brief* entailment combining `CanonicalNinthCommandmentBody`
with all six cataloged implicit premises (`IP-2440 .. IP-2445`).
-/
theorem body_entails_ninthCommandment_inBrief
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M)
    (h2440 : IP2440_LustfulLookInternalAdulteryBridge
      (M.ninthTarget = .lustOfFlesh)
      (M.heartIsSeatOfMoralPersonality = true)
      M.internalAdulteryWarningSummary)
    (h2441 : IP2441_CarnalConcupiscenceWarningBridge
      (M.ninthTarget = .lustOfFlesh ∧ M.ninthTarget ≠ M.tenthTarget)
      ((M.toKernelAct M.unconsentedInclinationRef).evaluateObjective = .nonDeliberate)
      M.warnsAgainstCarnalConcupiscenceSummary)
    (h2442 : IP2442_HeartPurificationTemperancePairBridge
      (M.attunedInCharityChastityOrthodoxy = true)
      (M.modestyIntegralToTemperance = true)
      M.purifyHeartAndTemperanceSummary)
    (h2443 : IP2443_PresentGodwardVisionBeatitudeBridge
      (M.visionOfGodAnchor2519.anchor.node.cccId = 2519)
      (M.inBriefVisionAnchor2531.node.cccId = 2531)
      M.pureInHeartSeeGodAnticipatesBeatitudeSummary)
    (h2444 : IP2444_FourPurificationMeansRegimenBridge
      (M.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
       M.allFourMeansPracticed.contains .purityOfIntention = true ∧
       M.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
       M.allFourMeansPracticed.contains .prayerForContinence = true)
      (M.baptismPurifiesAllSinsYetStruggleRemains = true)
      M.fourPurificationMeansUnitedSummary)
    (h2445 : IP2445_ModestyUniversalTemperanceNormBridge
      (M.modestyIntegralToTemperance = true)
      (M.culturalFormsVaryDignityUniversal = true)
      M.modestyProtectsIntimateCenterSummary) :
    NinthCommandmentInBriefPredicates M :=
  { ib2528 := body_entails_inBrief2528 M hB h2440
    ib2529 := body_entails_inBrief2529 M hB h2441
    ib2530 := body_entails_inBrief2530 M hB h2442
    ib2531 := body_entails_inBrief2531 M hB h2443
    ib2532 := body_entails_inBrief2532 M hB h2444
    ib2533 := body_entails_inBrief2533 M hB h2445 }

/-! ## Section 6: Adjudicated Doctrinal Theorems & Lossless `BlindA` Projection -/

/--
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
Concupiscence without deliberate consent evaluates as non-deliberate, not formal sin.
-/
theorem adjudicated_concupiscence_not_formal_sin
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    (M.toKernelAct M.unconsentedInclinationRef).evaluateObjective = .nonDeliberate := by
  simp [MoralAct.evaluateObjective, hB.h2514_2516.2.2.2.1]

/--
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
Spiritual battle never condemns the human body: composite nature and creation stay good.
-/
theorem adjudicated_spiritual_battle_affirms_bodily_goodness
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    M.humanNature.formsSingleHumanNature = true ∧
    M.humanNature.bodyIsGood = true ∧
    M.originalSin.createdNatureRemainsGood = true := by
  have h1 := originalSin_privation_preserves_nature_goodness M.originalSin hB.originalSinCanonical
  have h2 := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanNature hB.humanNatureCanonical
  exact ⟨h2.1, h2.2.2.2.2.2.2.1, h1.2.1⟩

/--
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
Continence and heart purification require gratuitous grace and free human cooperation.
-/
theorem adjudicated_continence_requires_grace_and_freedom
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    M.cooperation.grace.gratuitouslyGiven = true ∧
    M.cooperation.freedom.freeConsent = true ∧
    M.virtueHabit.originOf M.virtueHabit.theologicalExemplar ≠ .acquiredByHumanEffort ∧
    M.visionOfGodAnchor2519.anchor.node.cccId = 2519 := by
  have hmerit := authentic_merit_requires_grace_and_freedom
    M.cooperation hB.cooperationAuthenticMerit
  exact ⟨hmerit.1, hmerit.2, virtue_blocks_pelagian_infused_acquisition M.virtueHabit,
    by rw [hB.h2517_2520.2.2.2.2.2.2.2.2.2.1]; rfl⟩

/--
@provenance ccc_id=2526 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
Authentic freedom rejects moral permissiveness while respecting universal dignity.
-/
theorem adjudicated_modesty_and_law_ordered_freedom
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    M.protectsIntimateCenterOfPerson = true ∧
    M.culturalFormsVaryDignityUniversal = true ∧
    M.rejectsMoralPermissivenessError = true ∧
    M.gospelRenewalAnchor2527.node.cccId = 2527 :=
  ⟨hB.h2521_2527.2.1, hB.h2521_2527.2.2.2.2.1, hB.h2521_2527.2.2.2.2.2.2.2.1,
   by rw [hB.h2521_2527.2.2.2.2.2.2.2.2.1]; rfl⟩

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Lossless projection from a canonical model satisfying `Body` into Track A's
`NinthCommandmentSystem`.
-/
def canonical_to_blindA_system
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.NinthCommandment.NinthCommandmentSystem :=
  { concupiscence :=
      { originalSin := M.originalSin
        ninthTarget := M.ninthTarget
        tenthTarget := M.tenthTarget
        distinctTargets := hB.h2514_2516.2.2.1
        unconsentedInclination := M.toKernelAct M.unconsentedInclinationRef
        inclinationNotDeliberate := hB.h2514_2516.2.2.2.1
        stemsFromFirstSin := M.stemsFromFirstSin
        unsettlesMoralFacultiesAndInclinesToSin := M.unsettlesMoralFacultiesAndInclinesToSin
        notASinInItself := M.notASinInItself
        spiritualBattleConcernsVirtuesAndVices := M.spiritualBattleConcernsVirtuesAndVices
        linkedCrossRef377 := M.linkedCrossRef377
        linkedCrossRef400 := M.linkedCrossRef400
        linkedCrossRef405 := M.linkedCrossRef405
        linkedCrossRef362 := M.linkedCrossRef362
        linkedCrossRef407 := M.linkedCrossRef407 }
    purification :=
      { beatitude := M.beatitudeTeleology
        virtueHabit := M.virtueHabit
        graceCooperation := M.cooperation
        pureIntention := M.pureIntention
        heartIsSeatOfMoralPersonality := M.heartIsSeatOfMoralPersonality
        attunedInCharityChastityOrthodoxy := M.attunedInCharityChastityOrthodoxy
        baptismPurifiesAllSinsYetStruggleRemains := M.baptismPurifiesAllSinsYetStruggleRemains
        continenceRequiresDivineGift := M.continenceRequiresDivineGift
        allFourMeansPracticed := M.allFourMeansPracticed
        includesAllFourMeans := by
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨hB.h2517_2520.2.2.2.2.2.1,
                   hB.h2517_2520.2.2.2.2.2.2.1⟩,
                  hB.h2517_2520.2.2.2.2.2.2.2.1⟩,
                 hB.h2517_2520.2.2.2.2.2.2.2.2.1⟩
        visionOfGodAnchor2519 := M.visionOfGodAnchor2519
        anchor2519Exact := hB.h2517_2520.2.2.2.2.2.2.2.2.2.1
        linkedCrossRef1809 := M.linkedCrossRef1809
        linkedCrossRef368 := M.linkedCrossRef368
        linkedCrossRef158 := M.linkedCrossRef158
        linkedCrossRef94 := M.linkedCrossRef94
        linkedCrossRef2501 := M.linkedCrossRef2501
        linkedCrossRef1264 := M.linkedCrossRef1264
        linkedCrossRef1752 := M.linkedCrossRef1752
        linkedCrossRef2337 := M.linkedCrossRef2337
        linkedCrossRef2846 := M.linkedCrossRef2846 }
    modesty :=
      { lawHierarchy := M.lawHierarchy
        freedom := M.freedom
        modestyIntegralToTemperance := M.modestyIntegralToTemperance
        protectsIntimateCenterOfPerson := M.protectsIntimateCenterOfPerson
        patienceDecencyAndDiscretion := M.patienceDecencyAndDiscretion
        protectsFeelingsAndBodyFromVoyeurism := M.protectsFeelingsAndBodyFromVoyeurism
        culturalFormsVaryDignityUniversal := M.culturalFormsVaryDignityUniversal
        educatesYouthInRespectForPerson := M.educatesYouthInRespectForPerson
        socialClimateAndMediaRestraint := M.socialClimateAndMediaRestraint
        rejectsMoralPermissivenessError := M.rejectsMoralPermissivenessError
        gospelRenewalAnchor2527 := M.gospelRenewalAnchor2527
        anchor2527Exact := hB.h2521_2527.2.2.2.2.2.2.2.2.1
        linkedCrossRef2492 := M.linkedCrossRef2492
        linkedCrossRef2354 := M.linkedCrossRef2354
        linkedCrossRef2344 := M.linkedCrossRef2344
        linkedCrossRef1740 := M.linkedCrossRef1740
        linkedCrossRef1204 := M.linkedCrossRef1204 }
    inBriefVisionAnchor2531 := M.inBriefVisionAnchor2531
    anchor2531Exact := hB.h2531_anchor }

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Confirms that the projected Track A system satisfies `isCanonical = true`.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalNinthCommandmentModel) (hB : CanonicalNinthCommandmentBody M) :
    (canonical_to_blindA_system M hB).isCanonical = true := by
  have h1 := hB.h2514_2516
  have h2 := hB.h2517_2520
  have h3 := hB.h2521_2527
  simp [canonical_to_blindA_system,
    FormalCCC.BlindA.Pillar3.NinthCommandment.NinthCommandmentSystem.isCanonical,
    FormalCCC.BlindA.Pillar3.NinthCommandment.ConcupiscenceOntology.isCanonical,
    FormalCCC.BlindA.Pillar3.NinthCommandment.HeartPurificationModel.isCanonical,
    FormalCCC.BlindA.Pillar3.NinthCommandment.ModestyAndSocialClimate.isCanonical,
    hB.originalSinCanonical, hB.beatitudeCanonical, hB.virtueHabitCanonical,
    hB.cooperationAuthenticMerit, hB.lawHierarchyCanonical, hB.freedomAuthentic,
    h1, h2, h3]
  exact ⟨rfl, rfl⟩

end FormalCCC.Adjudicated.Pillar3.NinthCommandment
