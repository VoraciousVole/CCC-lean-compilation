import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.NinthCommandment
import FormalCCC.BlindA.Pillar3.NinthCommandment
import FormalCCC.Adjudicated.Pillar3.NinthCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_25_NinthCommandment` (`CCC 2514..2533`, `inBriefBlock_69` / `B69`).

Tightened Option B invariants:
1. Projects all ten shared singletons (`creator`, `creature`, `humanNature`,
   `originalSin`, `supernaturalLife`, `cooperation`, `beatitudeTeleology`,
   `virtueHabit`, `freedom`, `lawHierarchy`) directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl`.
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing every `personIs*` / `personHas*` predicate directly to
   `Ω₀.personLedger`.
3. Proves `CanonicalNinthCommandmentBody` inhabitation, instantiates all six
   explicit `B69` implicit premises (`IP-2440 .. IP-2445`), inhabits every
   `InBrief2528..2533_{Core,Full}` structure and `NinthCommandmentInBriefPredicates`,
   and projects losslessly into `BlindA.Pillar3.NinthCommandment`.
4. Exports strict non-vacuous witnesses (`WIT-2440 .. WIT-2443`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar3.NinthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.NinthCommandment
open FormalCCC.Adjudicated.Pillar3.NinthCommandment hiding
  ConcupiscenceKind PurificationMeansKind
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar3.NinthCommandment
  (ConcupiscenceKind PurificationMeansKind)

/-! ## Section 1: Concrete `Ω₀` Exemplars & Model Instantiation -/

/-- First distinct human exemplar on `Ω₀`: baptized infant candidate in sanctifying grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.infantCandidate, .baptizedInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: adult convert reconciled through Penance. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.adultConvert, .reconciledPostPenance⟩

/-- Post-mortal-sin state of `canonicalFirstPerson` preserving indelible baptismal character. -/
def canonicalFirstPostMortalSin : Ω₀.Person :=
  Ω₀.stepAct canonicalFirstPerson .mortalSinFullConsentAct

/-- Post-Penance reconciled state restoring grace while preserving identity and character. -/
def canonicalFirstReconciled : Ω₀.Person :=
  Ω₀.stepSacrament canonicalFirstPostMortalSin .validPenanceAbsolution

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Concrete `Ω₀`-anchored model instantiating `CanonicalNinthCommandmentModel`.
`unconsentedInclinationRef` selects `Ω₀.Act.nonDeliberateReflex` (`isDeliberate = false`),
and `pureIntention` factors through `(Ω₀.toKernelAct .virtuousPrudenceAct).intention.voluntary`.
-/
def canonicalNinthCommandmentModel : CanonicalNinthCommandmentModel where
  creator := Ω₀.creator
  creature := Ω₀.creature
  humanNature := Ω₀.humanNature
  originalSin := Ω₀.originalSin
  supernaturalLife := Ω₀.life
  cooperation := Ω₀.cooperation
  beatitudeTeleology := Ω₀.beatitudeTeleology
  virtueHabit := Ω₀.virtueHabit
  freedom := Ω₀.freedom
  lawHierarchy := Ω₀.lawHierarchy
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personHasIndelibleBaptismalCharacter :=
    fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  -- 2514..2516
  ninthTarget := .lustOfFlesh
  tenthTarget := .lustOfEyes
  unconsentedInclinationRef := .nonDeliberateReflex
  stemsFromFirstSin := true
  unsettlesMoralFacultiesAndInclinesToSin := true
  notASinInItself := true
  spiritualBattleConcernsVirtuesAndVices := true
  linkedCrossRef377 := 377
  linkedCrossRef400 := 400
  linkedCrossRef405 := 405
  linkedCrossRef362 := 362
  linkedCrossRef407 := 407
  -- 2517..2520
  pureIntention := (Ω₀.toKernelAct .virtuousPrudenceAct).intention.voluntary
  heartIsSeatOfMoralPersonality := true
  attunedInCharityChastityOrthodoxy := true
  baptismPurifiesAllSinsYetStruggleRemains := true
  continenceRequiresDivineGift := true
  allFourMeansPracticed :=
    [.virtueAndGiftOfChastity, .purityOfIntention,
     .purityOfVisionAndImagination, .prayerForContinence]
  visionOfGodAnchor2519 := adjLiturgicalAnchor_2519
  linkedCrossRef1809 := 1809
  linkedCrossRef368 := 368
  linkedCrossRef158 := 158
  linkedCrossRef94 := 94
  linkedCrossRef2501 := 2501
  linkedCrossRef1264 := 1264
  linkedCrossRef1752 := 1752
  linkedCrossRef2337 := 2337
  linkedCrossRef2846 := 2846
  -- 2521..2527
  modestyIntegralToTemperance := true
  protectsIntimateCenterOfPerson := true
  patienceDecencyAndDiscretion := true
  protectsFeelingsAndBodyFromVoyeurism := true
  culturalFormsVaryDignityUniversal := true
  educatesYouthInRespectForPerson := true
  socialClimateAndMediaRestraint := true
  rejectsMoralPermissivenessError := true
  gospelRenewalAnchor2527 := adjPastoralAnchor_2527
  linkedCrossRef2492 := 2492
  linkedCrossRef2354 := 2354
  linkedCrossRef2344 := 2344
  linkedCrossRef1740 := 1740
  linkedCrossRef1204 := 1204
  -- 2531 pastoral anchor
  inBriefVisionAnchor2531 := adjPastoralAnchor_2531
  -- Unconstrained B69 bridge targets (substantive non-vacuous propositions)
  internalAdulteryWarningSummary :=
    ConcupiscenceKind.lustOfFlesh ≠ ConcupiscenceKind.lustOfEyes ∧
    Ω₀.freedom.isAuthenticExercise = true
  warnsAgainstCarnalConcupiscenceSummary :=
    (Ω₀.toKernelAct .nonDeliberateReflex).evaluateObjective = .nonDeliberate ∧
    ConcupiscenceKind.lustOfFlesh ≠ ConcupiscenceKind.prideOfLife
  purifyHeartAndTemperanceSummary :=
    Ω₀.virtueHabit.isCanonical = true ∧
    Ω₀.virtueHabit.cardinalExemplar ≠ Ω₀.virtueHabit.theologicalExemplar
  pureInHeartSeeGodAnticipatesBeatitudeSummary :=
    Ω₀.beatitudeTeleology.isCanonical = true ∧
    Ω₀.beatitudeTeleology.godUltimateEnd ≠ Ω₀.beatitudeTeleology.createdGoodEnd
  fourPurificationMeansUnitedSummary :=
    PurificationMeansKind.virtueAndGiftOfChastity ≠ PurificationMeansKind.prayerForContinence ∧
    Ω₀.cooperation.isAuthenticMerit = true
  modestyProtectsIntimateCenterSummary :=
    Ω₀.lawHierarchy.isCanonical = true ∧ Ω₀.humanNature.bodyIsGood = true

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorems -/

theorem ninthCommandment_creator_eq :
    canonicalNinthCommandmentModel.creator = Ω₀.creator := rfl

theorem ninthCommandment_creature_eq :
    canonicalNinthCommandmentModel.creature = Ω₀.creature := rfl

theorem ninthCommandment_humanNature_eq :
    canonicalNinthCommandmentModel.humanNature = Ω₀.humanNature := rfl

theorem ninthCommandment_originalSin_eq :
    canonicalNinthCommandmentModel.originalSin = Ω₀.originalSin := rfl

theorem ninthCommandment_supernaturalLife_eq :
    canonicalNinthCommandmentModel.supernaturalLife = Ω₀.life := rfl

theorem ninthCommandment_cooperation_eq :
    canonicalNinthCommandmentModel.cooperation = Ω₀.cooperation := rfl

theorem ninthCommandment_beatitudeTeleology_eq :
    canonicalNinthCommandmentModel.beatitudeTeleology = Ω₀.beatitudeTeleology := rfl

theorem ninthCommandment_virtueHabit_eq :
    canonicalNinthCommandmentModel.virtueHabit = Ω₀.virtueHabit := rfl

theorem ninthCommandment_freedom_eq :
    canonicalNinthCommandmentModel.freedom = Ω₀.freedom := rfl

theorem ninthCommandment_lawHierarchy_eq :
    canonicalNinthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy := rfl

theorem ninthCommandment_person_eq :
    canonicalNinthCommandmentModel.Person = Ω₀.Person := rfl

theorem ninthCommandment_act_eq :
    canonicalNinthCommandmentModel.Act = Ω₀.Act := rfl

theorem ninthCommandment_toKernelAct_eq :
    canonicalNinthCommandmentModel.toKernelAct = Ω₀.toKernelAct := rfl

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
Master `= rfl` theorem binding all shared singletons, `Person`, `personLedger`
predicates, `Act`, `toKernelAct`, exemplar act ref, pure intention factorization,
and identity-preserving transitions on `canonicalNinthCommandmentModel` directly to `Ω₀`.
-/
theorem canonical_eq_omega0_ninthCommandment :
    canonicalNinthCommandmentModel.creator = Ω₀.creator ∧
    canonicalNinthCommandmentModel.creature = Ω₀.creature ∧
    canonicalNinthCommandmentModel.humanNature = Ω₀.humanNature ∧
    canonicalNinthCommandmentModel.originalSin = Ω₀.originalSin ∧
    canonicalNinthCommandmentModel.supernaturalLife = Ω₀.life ∧
    canonicalNinthCommandmentModel.cooperation = Ω₀.cooperation ∧
    canonicalNinthCommandmentModel.beatitudeTeleology = Ω₀.beatitudeTeleology ∧
    canonicalNinthCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalNinthCommandmentModel.freedom = Ω₀.freedom ∧
    canonicalNinthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalNinthCommandmentModel.Person = Ω₀.Person ∧
    canonicalNinthCommandmentModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalNinthCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalNinthCommandmentModel.personHasIndelibleBaptismalCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true) ∧
    canonicalNinthCommandmentModel.Act = Ω₀.Act ∧
    canonicalNinthCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalNinthCommandmentModel.unconsentedInclinationRef = .nonDeliberateReflex ∧
    canonicalNinthCommandmentModel.pureIntention =
      (Ω₀.toKernelAct .virtuousPrudenceAct).intention.voluntary ∧
    canonicalFirstPostMortalSin.id = canonicalFirstPerson.id ∧
    canonicalFirstReconciled.id = canonicalFirstPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: `CanonicalNinthCommandmentBody`, `IP-2440..2445`, & `B69` -/

/--
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
Proves `canonicalNinthCommandmentModel` satisfies `CanonicalNinthCommandmentBody`.
-/
theorem canonicalNinthCommandmentBody :
    CanonicalNinthCommandmentBody canonicalNinthCommandmentModel where
  creatorInfinite := rfl
  creatorSimple := rfl
  creatorEternal := rfl
  creatureFinite := rfl
  humanNatureCanonical := rfl
  humanNatureMatchesCreature := rfl
  originalSinCanonical := rfl
  originalSinMatchesHuman := rfl
  supernaturalLifeActive := rfl
  cooperationGraceMatchesLife := rfl
  cooperationFreedomMatches := rfl
  cooperationAuthenticMerit := rfl
  beatitudeCanonical := rfl
  beatitudeMatchesCreator := rfl
  virtueHabitCanonical := rfl
  virtueHabitMatchesLife := rfl
  freedomAuthentic := rfl
  lawHierarchyCanonical := rfl
  distinctPersons := by intro h; cases h
  h2514_2516 :=
    ⟨rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl⟩
  h2517_2520 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2521_2527 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl⟩
  h2531_anchor := rfl

/-- Concrete instance of `IP-2440` (`Evangelical-Interiority`). -/
theorem canonicalIP2440 :
    IP2440_LustfulLookInternalAdulteryBridge
      (canonicalNinthCommandmentModel.ninthTarget = .lustOfFlesh)
      (canonicalNinthCommandmentModel.heartIsSeatOfMoralPersonality = true)
      canonicalNinthCommandmentModel.internalAdulteryWarningSummary :=
  ⟨fun _ _ => ⟨(by intro h; cases h), rfl⟩⟩

/-- Concrete instance of `IP-2441` (`Augustinian-Moral`). -/
theorem canonicalIP2441 :
    IP2441_CarnalConcupiscenceWarningBridge
      (canonicalNinthCommandmentModel.ninthTarget = .lustOfFlesh ∧
       canonicalNinthCommandmentModel.ninthTarget ≠ canonicalNinthCommandmentModel.tenthTarget)
      ((canonicalNinthCommandmentModel.toKernelAct canonicalNinthCommandmentModel.unconsentedInclinationRef).evaluateObjective = .nonDeliberate)
      canonicalNinthCommandmentModel.warnsAgainstCarnalConcupiscenceSummary :=
  ⟨fun _ _ => ⟨rfl, (by intro h; cases h)⟩⟩

/-- Concrete instance of `IP-2442` (`Thomistic-Virtue`). -/
theorem canonicalIP2442 :
    IP2442_HeartPurificationTemperancePairBridge
      (canonicalNinthCommandmentModel.attunedInCharityChastityOrthodoxy = true)
      (canonicalNinthCommandmentModel.modestyIntegralToTemperance = true)
      canonicalNinthCommandmentModel.purifyHeartAndTemperanceSummary :=
  ⟨fun _ _ => ⟨rfl, Ω₀.virtueHabit.distinctVirtueOrders⟩⟩

/-- Concrete instance of `IP-2443` (`Beatitudinal-Eschatological`). -/
theorem canonicalIP2443 :
    IP2443_PresentGodwardVisionBeatitudeBridge
      (canonicalNinthCommandmentModel.visionOfGodAnchor2519.anchor.node.cccId = 2519)
      (canonicalNinthCommandmentModel.inBriefVisionAnchor2531.node.cccId = 2531)
      canonicalNinthCommandmentModel.pureInHeartSeeGodAnticipatesBeatitudeSummary :=
  ⟨fun _ _ => ⟨rfl, Ω₀.beatitudeTeleology.distinctEnds⟩⟩

/-- Concrete instance of `IP-2444` (`Ascetical-Sacramental`). -/
theorem canonicalIP2444 :
    IP2444_FourPurificationMeansRegimenBridge
      (canonicalNinthCommandmentModel.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
       canonicalNinthCommandmentModel.allFourMeansPracticed.contains .purityOfIntention = true ∧
       canonicalNinthCommandmentModel.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
       canonicalNinthCommandmentModel.allFourMeansPracticed.contains .prayerForContinence = true)
      (canonicalNinthCommandmentModel.baptismPurifiesAllSinsYetStruggleRemains = true)
      canonicalNinthCommandmentModel.fourPurificationMeansUnitedSummary :=
  ⟨fun _ _ => ⟨(by intro h; cases h), rfl⟩⟩

/-- Concrete instance of `IP-2445` (`NaturalLaw-Personalist`). -/
theorem canonicalIP2445 :
    IP2445_ModestyUniversalTemperanceNormBridge
      (canonicalNinthCommandmentModel.modestyIntegralToTemperance = true)
      (canonicalNinthCommandmentModel.culturalFormsVaryDignityUniversal = true)
      canonicalNinthCommandmentModel.modestyProtectsIntimateCenterSummary :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- @provenance ccc_id=2528 span=0..105 register=R3_DEONTIC -/
theorem canonicalInBrief2528_core : InBrief2528_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2528_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2528 span=0..105 register=R3_DEONTIC -/
theorem canonicalInBrief2528 : InBrief2528_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2528 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2440

/-- @provenance ccc_id=2529 span=0..65 register=R3_DEONTIC -/
theorem canonicalInBrief2529_core : InBrief2529_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2529_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2529 span=0..65 register=R3_DEONTIC -/
theorem canonicalInBrief2529 : InBrief2529_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2529 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2441

/-- @provenance ccc_id=2530 span=0..88 register=R3_DEONTIC -/
theorem canonicalInBrief2530_core : InBrief2530_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2530_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2530 span=0..88 register=R3_DEONTIC -/
theorem canonicalInBrief2530 : InBrief2530_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2530 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2442

/-- @provenance ccc_id=2531 span=0..97 register=R4_PASTORAL -/
theorem canonicalInBrief2531_core : InBrief2531_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2531_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2531 span=0..97 register=R4_PASTORAL -/
theorem canonicalInBrief2531 : InBrief2531_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2531 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2443

/-- @provenance ccc_id=2532 span=0..102 register=R3_DEONTIC -/
theorem canonicalInBrief2532_core : InBrief2532_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2532_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2532 span=0..102 register=R3_DEONTIC -/
theorem canonicalInBrief2532 : InBrief2532_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2532 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2444

/-- @provenance ccc_id=2533 span=0..132 register=R3_DEONTIC -/
theorem canonicalInBrief2533_core : InBrief2533_Core canonicalNinthCommandmentModel :=
  body_directly_entails_inBrief2533_core canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- @provenance ccc_id=2533 span=0..132 register=R3_DEONTIC -/
theorem canonicalInBrief2533 : InBrief2533_Full canonicalNinthCommandmentModel :=
  body_entails_inBrief2533 canonicalNinthCommandmentModel canonicalNinthCommandmentBody canonicalIP2445

/--
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
Complete `B69` *In Brief* bundle instantiated on `canonicalNinthCommandmentModel`.
-/
theorem canonicalNinthCommandmentInBrief :
    NinthCommandmentInBriefPredicates canonicalNinthCommandmentModel :=
  body_entails_ninthCommandment_inBrief
    canonicalNinthCommandmentModel canonicalNinthCommandmentBody
    canonicalIP2440 canonicalIP2441 canonicalIP2442
    canonicalIP2443 canonicalIP2444 canonicalIP2445

/-! ## Section 4: Adjudicated Doctrinal Instantiations & Lossless `BlindA` Projection -/

theorem canonical_concupiscence_not_formal_sin :
    (canonicalNinthCommandmentModel.toKernelAct canonicalNinthCommandmentModel.unconsentedInclinationRef).evaluateObjective =
      .nonDeliberate :=
  adjudicated_concupiscence_not_formal_sin
    canonicalNinthCommandmentModel canonicalNinthCommandmentBody

theorem canonical_spiritual_battle_affirms_body :
    canonicalNinthCommandmentModel.humanNature.formsSingleHumanNature = true ∧
    canonicalNinthCommandmentModel.humanNature.bodyIsGood = true ∧
    canonicalNinthCommandmentModel.originalSin.createdNatureRemainsGood = true :=
  adjudicated_spiritual_battle_affirms_bodily_goodness
    canonicalNinthCommandmentModel canonicalNinthCommandmentBody

theorem canonical_continence_grace_and_freedom :
    canonicalNinthCommandmentModel.cooperation.grace.gratuitouslyGiven = true ∧
    canonicalNinthCommandmentModel.cooperation.freedom.freeConsent = true ∧
    canonicalNinthCommandmentModel.virtueHabit.originOf canonicalNinthCommandmentModel.virtueHabit.theologicalExemplar ≠
      .acquiredByHumanEffort ∧
    canonicalNinthCommandmentModel.visionOfGodAnchor2519.anchor.node.cccId = 2519 :=
  adjudicated_continence_requires_grace_and_freedom
    canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- Lossless Track A system projected from `canonicalNinthCommandmentModel`. -/
def canonicalBlindANinthCommandmentSystem :
    FormalCCC.BlindA.Pillar3.NinthCommandment.NinthCommandmentSystem :=
  canonical_to_blindA_system canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-- Verifies the projected Track A system satisfies `isCanonical = true`. -/
theorem canonicalBlindANinthCommandment_isCanonical :
    canonicalBlindANinthCommandmentSystem.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalNinthCommandmentModel canonicalNinthCommandmentBody

/-! ## Section 5: Strict Non-Vacuous Witnesses (`WIT-2440 .. WIT-2443`) -/

/--
@non_trivial_witness id=WIT-2440 register=R1_ONTOLOGY
Proves pairwise separation between the two `Ω₀.Person` exemplars, identity-preserving
mortal-sin and Penance transitions keeping `hasIndelibleBaptismalCharacter = true` while
toggling `hasSanctifyingGrace`, and distinctness of Creator vs. finite creature.
-/
theorem witness_ninthCommandment_persons_transitions_and_domains :
    canonicalNinthCommandmentModel.firstPerson ≠
      canonicalNinthCommandmentModel.secondPerson ∧
    canonicalFirstPerson ≠ canonicalFirstPostMortalSin ∧
    canonicalFirstPostMortalSin ≠ canonicalFirstReconciled ∧
    canonicalFirstPostMortalSin.id = canonicalFirstPerson.id ∧
    canonicalFirstReconciled.id = canonicalFirstPerson.id ∧
    (Ω₀.personLedger canonicalFirstPerson).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger canonicalFirstPostMortalSin).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger canonicalFirstReconciled).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger canonicalFirstPerson).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger canonicalFirstPostMortalSin).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger canonicalFirstReconciled).hasSanctifyingGrace = true ∧
    DomainSubject.divine canonicalNinthCommandmentModel.creator ≠
      DomainSubject.creature canonicalNinthCommandmentModel.creature := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2441 register=R3_DEONTIC
Proves non-collapse across `ConcupiscenceKind`, `PurificationMeansKind`, and
non-deliberate inclination vs. deliberate morally evil and good `Ω₀.Act` exemplars.
-/
theorem witness_ninthCommandment_concupiscence_and_acts_distinct :
    canonicalNinthCommandmentModel.ninthTarget ≠
      canonicalNinthCommandmentModel.tenthTarget ∧
    ConcupiscenceKind.lustOfFlesh ≠ ConcupiscenceKind.prideOfLife ∧
    ConcupiscenceKind.lustOfEyes ≠ ConcupiscenceKind.prideOfLife ∧
    PurificationMeansKind.virtueAndGiftOfChastity ≠
      PurificationMeansKind.purityOfIntention ∧
    PurificationMeansKind.purityOfVisionAndImagination ≠
      PurificationMeansKind.prayerForContinence ∧
    canonicalNinthCommandmentModel.allFourMeansPracticed.length = 4 ∧
    (canonicalNinthCommandmentModel.toKernelAct canonicalNinthCommandmentModel.unconsentedInclinationRef).evaluateObjective =
      .nonDeliberate ∧
    (canonicalNinthCommandmentModel.toKernelAct .mortalSinFullConsentAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalNinthCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective =
      .morallyGood ∧
    (canonicalNinthCommandmentModel.toKernelAct canonicalNinthCommandmentModel.unconsentedInclinationRef).evaluateObjective ≠
      (canonicalNinthCommandmentModel.toKernelAct .mortalSinFullConsentAct).evaluateObjective ∧
    (canonicalNinthCommandmentModel.toKernelAct canonicalNinthCommandmentModel.unconsentedInclinationRef).evaluateObjective ≠
      (canonicalNinthCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2442 register=R4_PASTORAL
Proves distinctness of the three verified `R4_PASTORAL` structural anchors
(`2519, 2527, 2531`) alongside non-degenerate `BeatitudeTeleology`, `VirtueHabit`,
and `LawHierarchy` carriers on `Ω₀`.
-/
theorem witness_ninthCommandment_pastoral_anchors_and_singletons :
    canonicalNinthCommandmentModel.visionOfGodAnchor2519.anchor.node.cccId = 2519 ∧
    canonicalNinthCommandmentModel.gospelRenewalAnchor2527.node.cccId = 2527 ∧
    canonicalNinthCommandmentModel.inBriefVisionAnchor2531.node.cccId = 2531 ∧
    canonicalNinthCommandmentModel.visionOfGodAnchor2519.anchor.node.cccId ≠
      canonicalNinthCommandmentModel.gospelRenewalAnchor2527.node.cccId ∧
    canonicalNinthCommandmentModel.gospelRenewalAnchor2527.node.cccId ≠
      canonicalNinthCommandmentModel.inBriefVisionAnchor2531.node.cccId ∧
    canonicalNinthCommandmentModel.visionOfGodAnchor2519.anchor.node.cccId ≠
      canonicalNinthCommandmentModel.inBriefVisionAnchor2531.node.cccId ∧
    canonicalNinthCommandmentModel.beatitudeTeleology.godUltimateEnd ≠
      canonicalNinthCommandmentModel.beatitudeTeleology.createdGoodEnd ∧
    canonicalNinthCommandmentModel.virtueHabit.cardinalExemplar ≠
      canonicalNinthCommandmentModel.virtueHabit.theologicalExemplar ∧
    canonicalNinthCommandmentModel.lawHierarchy.eternalLaw ≠
      canonicalNinthCommandmentModel.lawHierarchy.naturalLaw := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_,
    Ω₀.beatitudeTeleology.distinctEnds,
    Ω₀.virtueHabit.distinctVirtueOrders,
    Ω₀.lawHierarchy.eternalNeNatural⟩
  all_goals decide

/--
@non_trivial_witness id=WIT-2443 register=R1_ONTOLOGY
Proves non-collision between pre-baptismal original sin and post-baptismal grace
on persistent `.infantCandidate`, confirming bodily goodness remains preserved
throughout spiritual combat.
-/
theorem witness_ninthCommandment_baptism_struggle_and_goodness :
    let pPre : CanonicalPerson := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let pPost : CanonicalPerson := Ω₀.stepSacrament pPre .infantBaptismInGrace
    pPre ≠ pPost ∧
    pPre.id = pPost.id ∧
    (Ω₀.personLedger pPre).isBaptized = false ∧
    (Ω₀.personLedger pPost).isBaptized = true ∧
    (Ω₀.personLedger pPost).hasSanctifyingGrace = true ∧
    canonicalNinthCommandmentModel.humanNature.bodyIsGood = true ∧
    canonicalNinthCommandmentModel.originalSin.createdNatureRemainsGood = true ∧
    canonicalNinthCommandmentModel.baptismPurifiesAllSinsYetStruggleRemains = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h; cases h

end FormalCCC.Models.Pillar3.NinthCommandment
