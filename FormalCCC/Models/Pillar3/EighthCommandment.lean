import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.ImplicitPremises.Pillar3.EighthCommandment
import FormalCCC.BlindA.Pillar3.EighthCommandment
import FormalCCC.Adjudicated.Pillar3.EighthCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_24_EighthCommandment` (`CCC 2464..2513`, `inBriefBlock_68` / `B68`).

Tightened Option B invariants:
1. Projects all eight shared ontological, virtue, precept-polarity, penance,
   natural-law, social-justice, and supernatural-life singletons directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl`.
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, `toKernelAct := Ω₀.toKernelAct`,
   `lieAct := .calumnyAct`, and `truthfulWitnessAct := .virtuousPrudenceAct` by
   `rfl`, synchronizing every `person*` predicate strictly to `Ω₀.personLedger`.
3. Instantiates `CanonicalEighthCommandmentBody`, all six explicit
   `implicit-premise` structures `IP-2420 .. IP-2425` (including cross-cluster
   `IP-2424` and `IP-2425`), all direct and bridge-parameterized `B68` *In Brief*
   theorems, and lossless `BlindA` projection soundness.
4. Exports strict non-vacuous witnesses (`WIT-2420 .. WIT-2423`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar3.EighthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.EighthCommandment
open FormalCCC.Adjudicated.Pillar3.EighthCommandment
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar3.EighthCommandment
  (TruthfulnessKind WitnessMode TruthOffenseKind TruthOffenseSpec SecretKind
   node2474 node2493 node2500 node2501 node2502 node2503 node2513)

/-! ## Section 1: Concrete `Ω₀` Exemplars & Canonical Model -/

/-- Unbaptized martyr witness exemplar in `Ω₀.Person` (`CCC 1258, 2473`). -/
def canonicalMartyrPerson : Ω₀.Person :=
  ⟨.martyrWitness, .martyrdomOfBlood⟩

/-- Pre-martyrdom unbaptized state sharing persistent ID `.martyrWitness`. -/
def canonicalMartyrPreDeath : Ω₀.Person :=
  ⟨.martyrWitness, .preBaptismOriginalSin⟩

/-- Adult convert in grace used for identity-preserving calumny/penance transitions. -/
def canonicalTruthAgent : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Post-calumny state of `canonicalTruthAgent` preserving baptismal character. -/
def canonicalTruthAgentPostCalumny : Ω₀.Person :=
  Ω₀.stepAct canonicalTruthAgent .calumnyAct

/-- Reconciled state of `canonicalTruthAgentPostCalumny` after valid Penance. -/
def canonicalTruthAgentReconciled : Ω₀.Person :=
  Ω₀.stepSacrament canonicalTruthAgentPostCalumny .validPenanceAbsolution

/-- Mortal-gravity lie input meeting all three subjective/objective conditions (`CCC 2484`). -/
def canonicalGraveLieSinInput : SinEvaluationInput :=
  { graveMatter := true
    fullKnowledge := true
    deliberateConsent := true
    isMoralDefect := true
    destroysCharity := true }

/-- Non-grave lie input failing grave matter so classification is strictly non-mortal (`CCC 2484`). -/
def canonicalVenialLieSinInput : SinEvaluationInput :=
  { graveMatter := false
    fullKnowledge := true
    deliberateConsent := true
    isMoralDefect := true
    destroysCharity := false }

/-- Extraordinary baptism-of-blood record for unbaptized martyrdom (`CCC 1258, 2473`). -/
def canonicalBaptismOfBloodWitness : ExtraordinaryGraceWitness :=
  { mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/--
@provenance ccc_id=2464 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2465 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2466 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=2473 span=0..397 register=R3_DEONTIC
@provenance ccc_id=2484 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2490 span=0..259 register=R2_SACRAMENTAL
@provenance ccc_id=2503 span=0..318 register=R4_PASTORAL
Concrete `Ω₀`-anchored model instantiating `CanonicalEighthCommandmentModel`.
-/
def canonicalEighthCommandmentModel : CanonicalEighthCommandmentModel where
  creator := Ω₀.creator
  creature := Ω₀.creature
  life := Ω₀.life
  virtueHabit := Ω₀.virtueHabit
  moralPreceptPolarity := Ω₀.moralPreceptPolarity
  penanceActConfig := Ω₀.penanceActConfig
  lawHierarchy := Ω₀.lawHierarchy
  socialJusticePrinciples := Ω₀.socialJusticePrinciples
  Person := Ω₀.Person
  martyrPerson := canonicalMartyrPerson
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personSufferedFaithDeathUnbaptized := fun p => (Ω₀.personLedger p).sufferedDeathForFaithUnbaptized
  personCanBeSaved := fun p => (Ω₀.personLedger p).canBeSaved
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  lieAct := .calumnyAct
  truthfulWitnessAct := .virtuousPrudenceAct
  forbidsMisrepresentingTruth := true
  offensesHarmCovenantFidelity := true
  godIsSourceOfAllTruth := true
  christManifestsFullDivineTruth := true
  spiritLeadsIntoAllTruth := true
  unconditionalSimpleYesNoNorm := true
  humanNatureInclinedToSeekTruth := true
  moralDutyToSeekAndAdhereToTruth := true
  exemplarConduct := .sincereTruthfulness
  sincereInDeedsAndWords := true
  guardsAgainstDuplicityDissimulationHypocrisy := true
  mutualConfidenceSustainsSociety := true
  keepsJustMeanCandorAndDiscretion := true
  discipleshipAbidesInTruthSimplicity := true
  unequivocalConfessionRequired := true
  clearConscienceTowardGodAndOthers := true
  transmitsFaithByWordAndDeed := true
  witnessIsActOfJustice := true
  flowsFromBaptismAndConfirmation := true
  martyrdomMode := .martyrdomUntoDeath
  martyrdomIsSupremeWitness := true
  unitedToChristByCharity := true
  enduresDeathByFortitude := true
  extraordinaryBaptismOfBlood := canonicalBaptismOfBloodWitness
  putAwayFalsehoodAndSlander := true
  falseWitnessViolatesJustice := true
  perjuryAggravatedByOath := true
  reputationIsNaturalRight := true
  favorableInterpretationDuty := true
  clarifyAndCorrectWithLove := true
  adulationForbiddenWhenAccomplice := true
  adulationVenialWhenMerelyAgreeable := true
  boastingAndMaliciousIronyCondemned := true
  lieDisturbsTruthAndTrust := true
  graveLieSinInput := canonicalGraveLieSinInput
  offenseAlreadyForgiven := true
  publicReparationPossible := true
  directCompensationPossible := true
  reparationRequiredInConscience := true
  secretReparationIfPublicImpossible := true
  moralSatisfactionIfDirectImpossible := true
  coversReputationDamage := true
  proportionedToDamageExtent := true
  rightToTruthNotUnconditional := true
  fraternalLoveGuidesDisclosure := true
  safetyPrivacyCommonGoodJustifySilence := true
  scandalAvoidanceCommandsDiscretion := true
  professionalSecretsPreservedNormally := true
  professionalGraveHarmExceptionBounded := true
  prejudicialInfoRequiresGraveProportionateReason := true
  mediaReserveForPrivateLives := true
  servesCommonGood := true
  societyHasRightToTrueFreeJustInfo := true
  honestGatheringAndDignityRespected := true
  allMembersPromoteSoundPublicOpinion := true
  usersPracticeModerationAndVigilance := true
  journalistsServeTruthWithoutDefamation := true
  authoritySafeguardsFreedomOfInfo := true
  authorityPunishesPrivacyReputationBreach := true
  noDisinformationManipulation := true
  condemnsTotalitarianTruthFalsification := true
  artOrderedToUltimateEnd := true
  sacredArtEvokesTranscendentMystery := true
  bishopsPromoteAuthenticAndRemoveUnfit := true
  anchor2474Node := node2474
  anchor2493Node := node2493
  anchor2500Node := node2500
  anchor2501Node := node2501
  anchor2502Node := node2502
  anchor2503Node := node2503
  anchor2513Node := node2513
  inBrief2504_target :=
    Ω₀.moralPreceptPolarity.negativeSample.polarity = .negativeUniversal
  inBrief2510_target :=
    Ω₀.socialJusticePrinciples.commonGoodHasThreeElements = true
  inBrief2511_target :=
    Ω₀.penanceActConfig.sealDisclosurePermitted = false ∧
    SecretKind.sacramentalConfessionSeal.admitsGraveHarmException = false
  inBrief2513_target :=
    Ω₀.creator.isInfinite = true ∧ Ω₀.creator.isSimple = true

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorems -/

theorem eighthCommandment_creator_eq :
    canonicalEighthCommandmentModel.creator = Ω₀.creator := rfl

theorem eighthCommandment_creature_eq :
    canonicalEighthCommandmentModel.creature = Ω₀.creature := rfl

theorem eighthCommandment_life_eq :
    canonicalEighthCommandmentModel.life = Ω₀.life := rfl

theorem eighthCommandment_virtueHabit_eq :
    canonicalEighthCommandmentModel.virtueHabit = Ω₀.virtueHabit := rfl

theorem eighthCommandment_moralPreceptPolarity_eq :
    canonicalEighthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity := rfl

theorem eighthCommandment_penanceActConfig_eq :
    canonicalEighthCommandmentModel.penanceActConfig = Ω₀.penanceActConfig := rfl

theorem eighthCommandment_lawHierarchy_eq :
    canonicalEighthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy := rfl

theorem eighthCommandment_socialJustice_eq :
    canonicalEighthCommandmentModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples := rfl

theorem eighthCommandment_person_eq :
    canonicalEighthCommandmentModel.Person = Ω₀.Person := rfl

theorem eighthCommandment_act_eq :
    canonicalEighthCommandmentModel.Act = Ω₀.Act := rfl

theorem eighthCommandment_toKernelAct_eq :
    canonicalEighthCommandmentModel.toKernelAct = Ω₀.toKernelAct := rfl

/--
@provenance ccc_id=2464 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2465 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2490 span=0..259 register=R2_SACRAMENTAL
Master `= rfl` theorem binding every shared singleton, `Person`, `personLedger`
predicate, `Act`, `toKernelAct`, and exemplar act on `canonicalEighthCommandmentModel`
directly to `Ω₀`.
-/
theorem canonical_eq_omega0_eighthCommandment :
    canonicalEighthCommandmentModel.creator = Ω₀.creator ∧
    canonicalEighthCommandmentModel.creature = Ω₀.creature ∧
    canonicalEighthCommandmentModel.life = Ω₀.life ∧
    canonicalEighthCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalEighthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity ∧
    canonicalEighthCommandmentModel.penanceActConfig = Ω₀.penanceActConfig ∧
    canonicalEighthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalEighthCommandmentModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples ∧
    canonicalEighthCommandmentModel.Person = Ω₀.Person ∧
    canonicalEighthCommandmentModel.personIsLiving =
      (fun p => (Ω₀.personLedger p).isLiving) ∧
    canonicalEighthCommandmentModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalEighthCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalEighthCommandmentModel.personSufferedFaithDeathUnbaptized =
      (fun p => (Ω₀.personLedger p).sufferedDeathForFaithUnbaptized) ∧
    canonicalEighthCommandmentModel.personCanBeSaved =
      (fun p => (Ω₀.personLedger p).canBeSaved) ∧
    canonicalEighthCommandmentModel.Act = Ω₀.Act ∧
    canonicalEighthCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalEighthCommandmentModel.lieAct = .calumnyAct ∧
    canonicalEighthCommandmentModel.truthfulWitnessAct = .virtuousPrudenceAct ∧
    canonicalMartyrPreDeath.id = canonicalMartyrPerson.id ∧
    canonicalTruthAgentPostCalumny.id = canonicalTruthAgent.id ∧
    canonicalTruthAgentReconciled.id = canonicalTruthAgent.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: `CanonicalEighthCommandmentBody`, `IP-2420..2425`, & `B68` -/

/--
@provenance ccc_id=2464 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2465 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2466 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=2473 span=0..397 register=R3_DEONTIC
@provenance ccc_id=2474 span=0..931 register=R4_PASTORAL
@provenance ccc_id=2487 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2490 span=0..259 register=R2_SACRAMENTAL
@provenance ccc_id=2493 span=0..276 register=R4_PASTORAL
@provenance ccc_id=2500 span=0..1450 register=R4_PASTORAL
@provenance ccc_id=2501 span=0..830 register=R4_PASTORAL
@provenance ccc_id=2502 span=0..594 register=R4_PASTORAL
@provenance ccc_id=2503 span=0..318 register=R4_PASTORAL
@provenance ccc_id=2513 span=0..333 register=R4_PASTORAL
Proves `canonicalEighthCommandmentModel` satisfies `CanonicalEighthCommandmentBody`.
-/
theorem canonicalEighthCommandmentBody :
    CanonicalEighthCommandmentBody canonicalEighthCommandmentModel where
  creatorCanonical := ⟨rfl, rfl, rfl⟩
  creatureFinite := rfl
  virtueHabitCanonical := rfl
  virtueLifeAligned := rfl
  preceptPolarityCanonical := rfl
  lawHierarchyCanonical := rfl
  socialJusticeCanonical := rfl
  penanceAbsolutionValid := rfl
  martyrNotBaptized := rfl
  martyrSufferedFaithDeath := rfl
  martyrCanBeSaved := rfl
  lieActDeliberate := rfl
  lieActDisordered := rfl
  truthfulWitnessGood := rfl
  graveLieTriad := ⟨rfl, rfl, rfl⟩
  forbidsMisrepresentingTruth_ok := rfl
  offensesHarmCovenantFidelity_ok := rfl
  godIsSourceOfAllTruth_ok := rfl
  christManifestsFullDivineTruth_ok := rfl
  spiritLeadsIntoAllTruth_ok := rfl
  unconditionalSimpleYesNoNorm_ok := rfl
  humanNatureInclinedToSeekTruth_ok := rfl
  moralDutyToSeekAndAdhereToTruth_ok := rfl
  exemplarConduct_ok := rfl
  sincereInDeedsAndWords_ok := rfl
  guardsAgainstDuplicityDissimulationHypocrisy_ok := rfl
  mutualConfidenceSustainsSociety_ok := rfl
  keepsJustMeanCandorAndDiscretion_ok := rfl
  discipleshipAbidesInTruthSimplicity_ok := rfl
  unequivocalConfessionRequired_ok := rfl
  clearConscienceTowardGodAndOthers_ok := rfl
  transmitsFaithByWordAndDeed_ok := rfl
  witnessIsActOfJustice_ok := rfl
  flowsFromBaptismAndConfirmation_ok := rfl
  martyrdomMode_ok := rfl
  martyrdomIsSupremeWitness_ok := rfl
  unitedToChristByCharity_ok := rfl
  enduresDeathByFortitude_ok := rfl
  baptismOfBloodCanonical := rfl
  baptismOfBloodMode := rfl
  putAwayFalsehoodAndSlander_ok := rfl
  falseWitnessViolatesJustice_ok := rfl
  perjuryAggravatedByOath_ok := rfl
  reputationIsNaturalRight_ok := rfl
  favorableInterpretationDuty_ok := rfl
  clarifyAndCorrectWithLove_ok := rfl
  adulationForbiddenWhenAccomplice_ok := rfl
  adulationVenialWhenMerelyAgreeable_ok := rfl
  boastingAndMaliciousIronyCondemned_ok := rfl
  lieDisturbsTruthAndTrust_ok := rfl
  reparationRequiredInConscience_ok := rfl
  secretReparationIfPublicImpossible_ok := rfl
  moralSatisfactionIfDirectImpossible_ok := rfl
  coversReputationDamage_ok := rfl
  proportionedToDamageExtent_ok := rfl
  rightToTruthNotUnconditional_ok := rfl
  fraternalLoveGuidesDisclosure_ok := rfl
  safetyPrivacyCommonGoodJustifySilence_ok := rfl
  scandalAvoidanceCommandsDiscretion_ok := rfl
  professionalSecretsPreservedNormally_ok := rfl
  professionalGraveHarmExceptionBounded_ok := rfl
  prejudicialInfoRequiresGraveProportionateReason_ok := rfl
  mediaReserveForPrivateLives_ok := rfl
  servesCommonGood_ok := rfl
  societyHasRightToTrueFreeJustInfo_ok := rfl
  honestGatheringAndDignityRespected_ok := rfl
  allMembersPromoteSoundPublicOpinion_ok := rfl
  usersPracticeModerationAndVigilance_ok := rfl
  journalistsServeTruthWithoutDefamation_ok := rfl
  authoritySafeguardsFreedomOfInfo_ok := rfl
  authorityPunishesPrivacyReputationBreach_ok := rfl
  noDisinformationManipulation_ok := rfl
  condemnsTotalitarianTruthFalsification_ok := rfl
  artOrderedToUltimateEnd_ok := rfl
  sacredArtEvokesTranscendentMystery_ok := rfl
  bishopsPromoteAuthenticAndRemoveUnfit_ok := rfl
  anchor2474_exact := rfl
  anchor2493_exact := rfl
  anchor2500_exact := rfl
  anchor2501_exact := rfl
  anchor2502_exact := rfl
  anchor2503_exact := rfl
  anchor2513_exact := rfl

/-- Concrete instance of `IP-2420` (`Decalogue-Hermeneutic`). -/
theorem canonicalIP2420 :
    IP2420_TruthGroundedInDecalogueAndNewSelfBridge
      canonicalEighthCommandmentModel.forbidsMisrepresentingTruth
      canonicalEighthCommandmentModel.godIsSourceOfAllTruth
      canonicalEighthCommandmentModel.christManifestsFullDivineTruth
      canonicalEighthCommandmentModel.inBrief2504_target :=
  ⟨fun _ _ _ => rfl⟩

/-- Concrete instance of `IP-2421` (`Christian-Ethics`). -/
theorem canonicalIP2421 :
    IP2421_GoldenRuleDisclosureBridge
      canonicalEighthCommandmentModel.rightToTruthNotUnconditional
      canonicalEighthCommandmentModel.fraternalLoveGuidesDisclosure
      canonicalEighthCommandmentModel.safetyPrivacyCommonGoodJustifySilence
      canonicalEighthCommandmentModel.inBrief2510_target :=
  ⟨fun _ _ _ => rfl⟩

/-- Concrete instance of `IP-2422` (`Sacramental-Canonical`). -/
theorem canonicalIP2422 :
    IP2422_SealAndProfessionalSecretsBridge
      canonicalEighthCommandmentModel.penanceActConfig
      canonicalEighthCommandmentModel.professionalSecretsPreservedNormally
      canonicalEighthCommandmentModel.prejudicialInfoRequiresGraveProportionateReason
      canonicalEighthCommandmentModel.inBrief2511_target :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2423` (`Theological-Aesthetics`). -/
theorem canonicalIP2423 :
    IP2423_SacredArtInfiniteBeautyBridge
      canonicalEighthCommandmentModel.sacredArtEvokesTranscendentMystery
      canonicalEighthCommandmentModel.artOrderedToUltimateEnd
      canonicalEighthCommandmentModel.anchor2513Node.cccId
      canonicalEighthCommandmentModel.inBrief2513_target :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Bundled `EighthCommandmentInBriefPredicates` instance (`IP-2420 .. IP-2423`). -/
theorem canonicalEighthCommandmentInBriefPredicates :
    EighthCommandmentInBriefPredicates canonicalEighthCommandmentModel :=
  ⟨canonicalIP2420, canonicalIP2421, canonicalIP2422, canonicalIP2423⟩

/-- Concrete cross-cluster instance of `IP-2424` (`Aristotelian-Thomistic`). -/
theorem canonicalCrossClusterLyingBridge :
    IP2424_LyingAndGraveLieKernelActBridge
      canonicalEighthCommandmentModel.Act
      canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.lieAct
      canonicalEighthCommandmentModel.truthfulWitnessAct
      canonicalEighthCommandmentModel.graveLieSinInput :=
  cross_cluster_lying_kernel_act_bridge
    canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- Concrete cross-cluster instance of `IP-2425` (`Sacramental-Martyrology`). -/
theorem canonicalCrossClusterSealMartyrdomBridge :
    IP2425_SacramentalSealAndMartyrdomBridge
      canonicalEighthCommandmentModel.Person
      canonicalEighthCommandmentModel.martyrPerson
      canonicalEighthCommandmentModel.personSufferedFaithDeathUnbaptized
      canonicalEighthCommandmentModel.personCanBeSaved
      canonicalEighthCommandmentModel.penanceActConfig
      canonicalEighthCommandmentModel.extraordinaryBaptismOfBlood :=
  cross_cluster_seal_and_martyrdom_bridge
    canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2504 span=0..195 register=R3_DEONTIC -/
theorem canonicalInBrief2504 :
    canonicalEighthCommandmentModel.inBrief2504_target :=
  body_entails_inBrief2504 canonicalEighthCommandmentModel canonicalEighthCommandmentBody
    canonicalIP2420

/-- @provenance ccc_id=2505 span=0..168 register=R3_DEONTIC -/
theorem canonicalInBrief2505 :
    canonicalEighthCommandmentModel.sincereInDeedsAndWords = true ∧
    canonicalEighthCommandmentModel.guardsAgainstDuplicityDissimulationHypocrisy = true ∧
    TruthfulnessKind.sincereTruthfulness ≠ .hypocrisy :=
  body_entails_inBrief2505 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2506 span=0..158 register=R3_DEONTIC -/
theorem canonicalInBrief2506 :
    canonicalEighthCommandmentModel.unequivocalConfessionRequired = true ∧
    canonicalEighthCommandmentModel.martyrdomIsSupremeWitness = true ∧
    canonicalEighthCommandmentModel.martyrdomMode = .martyrdomUntoDeath :=
  body_entails_inBrief2506 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2507 span=0..103 register=R3_DEONTIC -/
theorem canonicalInBrief2507 :
    canonicalEighthCommandmentModel.reputationIsNaturalRight = true :=
  body_entails_inBrief2507 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2508 span=0..86 register=R3_DEONTIC -/
theorem canonicalInBrief2508 :
    (canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.lieAct).evaluateObjective = .morallyEvil :=
  body_entails_inBrief2508 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2509 span=0..59 register=R3_DEONTIC -/
theorem canonicalInBrief2509 :
    canonicalEighthCommandmentModel.reparationRequiredInConscience = true ∧
    canonicalEighthCommandmentModel.coversReputationDamage = true :=
  body_entails_inBrief2509 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2510 span=0..145 register=R3_DEONTIC -/
theorem canonicalInBrief2510 :
    canonicalEighthCommandmentModel.inBrief2510_target :=
  body_entails_inBrief2510 canonicalEighthCommandmentModel canonicalEighthCommandmentBody
    canonicalIP2421

/-- @provenance ccc_id=2511 span=0..151 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2511 :
    canonicalEighthCommandmentModel.inBrief2511_target :=
  body_entails_inBrief2511 canonicalEighthCommandmentModel canonicalEighthCommandmentBody
    canonicalIP2422

/-- @provenance ccc_id=2512 span=0..165 register=R3_DEONTIC -/
theorem canonicalInBrief2512 :
    canonicalEighthCommandmentModel.societyHasRightToTrueFreeJustInfo = true ∧
    canonicalEighthCommandmentModel.usersPracticeModerationAndVigilance = true ∧
    canonicalEighthCommandmentModel.condemnsTotalitarianTruthFalsification = true :=
  body_entails_inBrief2512 canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- @provenance ccc_id=2513 span=0..333 register=R4_PASTORAL -/
theorem canonicalInBrief2513 :
    canonicalEighthCommandmentModel.inBrief2513_target :=
  body_entails_inBrief2513 canonicalEighthCommandmentModel canonicalEighthCommandmentBody
    canonicalIP2423

/-- Master *In Brief* `B68` entailment instantiated on `canonicalEighthCommandmentModel`. -/
theorem canonicalEighthCommandmentInBrief :
    canonicalEighthCommandmentModel.inBrief2504_target ∧
    canonicalEighthCommandmentModel.sincereInDeedsAndWords = true ∧
    canonicalEighthCommandmentModel.martyrdomIsSupremeWitness = true ∧
    canonicalEighthCommandmentModel.reputationIsNaturalRight = true ∧
    (canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.lieAct).evaluateObjective = .morallyEvil ∧
    canonicalEighthCommandmentModel.reparationRequiredInConscience = true ∧
    canonicalEighthCommandmentModel.inBrief2510_target ∧
    canonicalEighthCommandmentModel.inBrief2511_target ∧
    canonicalEighthCommandmentModel.societyHasRightToTrueFreeJustInfo = true ∧
    canonicalEighthCommandmentModel.inBrief2513_target :=
  body_entails_eighthCommandment_inBrief
    canonicalEighthCommandmentModel
    canonicalEighthCommandmentBody
    canonicalEighthCommandmentInBriefPredicates

/-! ## Section 4: Lossless `BlindA` Projection Soundness -/

/-- Canonical `BlindA` system projected losslessly from `canonicalEighthCommandmentModel`. -/
def canonicalBlindAEighthCommandmentSystem :
    FormalCCC.BlindA.Pillar3.EighthCommandment.EighthCommandmentSystem :=
  canonical_to_blindA_system canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- Verifies the projected `BlindA` system satisfies `isCanonical = true`. -/
theorem canonicalBlindAEighthCommandment_isCanonical :
    canonicalBlindAEighthCommandmentSystem.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- Verifies `BlindA` *In Brief* `B68` soundness on the projected `Ω₀` system. -/
theorem canonicalBlindAEighthCommandment_inBrief_sound :
    FormalCCC.BlindA.Pillar3.EighthCommandment.InBriefB68Summary
      canonicalBlindAEighthCommandmentSystem :=
  canonical_to_blindA_inBrief_sound canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-- Verifies the `BlindA` projection shares identical `Ω₀` singletons by `rfl`. -/
theorem canonicalEighthCommandment_projection_shares_omega0_singletons :
    canonicalBlindAEighthCommandmentSystem.truthFoundation.creator = Ω₀.creator ∧
    canonicalBlindAEighthCommandmentSystem.truthFoundation.creature = Ω₀.creature ∧
    canonicalBlindAEighthCommandmentSystem.truthFoundation.virtueHabit = Ω₀.virtueHabit ∧
    canonicalBlindAEighthCommandmentSystem.truthFoundation.preceptPolarity =
      Ω₀.moralPreceptPolarity ∧
    canonicalBlindAEighthCommandmentSystem.discretion.penanceConfig = Ω₀.penanceActConfig ∧
    canonicalBlindAEighthCommandmentSystem.communications.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalBlindAEighthCommandmentSystem.communications.socialJustice =
      Ω₀.socialJusticePrinciples :=
  canonical_to_blindA_shares_kernel_singletons
    canonicalEighthCommandmentModel canonicalEighthCommandmentBody

/-! ## Section 5: Strict Non-Vacuous Witnesses (`WIT-2420 .. WIT-2423`) -/

/--
@non_trivial_witness id=WIT-2420 register=R1_ONTOLOGY
Proves Creator/creature separation, non-collision between pre-martyrdom and
martyrdom-of-blood lifecycle states on the shared `.martyrWitness` ID, and
extraordinary baptism-of-blood grace flags without sacramental character.
-/
theorem witness_eighthCommandment_creator_and_martyr_separation :
    DomainSubject.divine canonicalEighthCommandmentModel.creator ≠
      DomainSubject.creature canonicalEighthCommandmentModel.creature ∧
    canonicalMartyrPreDeath ≠ canonicalMartyrPerson ∧
    canonicalMartyrPreDeath.id = canonicalMartyrPerson.id ∧
    (Ω₀.personLedger canonicalMartyrPreDeath).isBaptized = false ∧
    (Ω₀.personLedger canonicalMartyrPreDeath).sufferedDeathForFaithUnbaptized = false ∧
    (Ω₀.personLedger canonicalMartyrPerson).isBaptized = false ∧
    (Ω₀.personLedger canonicalMartyrPerson).sufferedDeathForFaithUnbaptized = true ∧
    (Ω₀.personLedger canonicalMartyrPerson).canBeSaved = true ∧
    canonicalEighthCommandmentModel.extraordinaryBaptismOfBlood.mode = .baptismOfBlood ∧
    canonicalEighthCommandmentModel.extraordinaryBaptismOfBlood.isSacrament = false ∧
    canonicalEighthCommandmentModel.extraordinaryBaptismOfBlood.confersFruitsOfBaptism = true ∧
    canonicalEighthCommandmentModel.extraordinaryBaptismOfBlood.imprintsCharacter = false := by
  refine ⟨body_creator_ne_creature canonicalEighthCommandmentModel,
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-2421 register=R3_DEONTIC
Proves non-collapse between `lieAct` and `truthfulWitnessAct`, opposite objective
moral evaluations (`.morallyEvil` vs `.morallyGood`), mortal vs venial lie gravity
separation, and strict distinction between the inviolable sacramental seal and
bounded professional confidentiality.
-/
theorem witness_eighthCommandment_acts_gravity_and_seal_separation :
    canonicalEighthCommandmentModel.lieAct ≠
      canonicalEighthCommandmentModel.truthfulWitnessAct ∧
    (canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.lieAct).evaluateObjective = .morallyEvil ∧
    (canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.truthfulWitnessAct).evaluateObjective = .morallyGood ∧
    (canonicalEighthCommandmentModel.toKernelAct
      canonicalEighthCommandmentModel.lieAct).evaluateObjective ≠
      (canonicalEighthCommandmentModel.toKernelAct
        canonicalEighthCommandmentModel.truthfulWitnessAct).evaluateObjective ∧
    classifySinGravity canonicalGraveLieSinInput = .mortal ∧
    classifySinGravity canonicalVenialLieSinInput = .venial ∧
    classifySinGravity canonicalGraveLieSinInput ≠
      classifySinGravity canonicalVenialLieSinInput ∧
    SecretKind.sacramentalConfessionSeal ≠ SecretKind.professionalSecret ∧
    SecretKind.sacramentalConfessionSeal.admitsGraveHarmException = false ∧
    SecretKind.professionalSecret.admitsGraveHarmException = true ∧
    canonicalEighthCommandmentModel.penanceActConfig.sacramentalSeal = true ∧
    canonicalEighthCommandmentModel.penanceActConfig.sealDisclosurePermitted = false := by
  have hl := body_lying_never_good canonicalEighthCommandmentModel canonicalEighthCommandmentBody
  have hs := body_seal_inviolable_stricter_than_professional
    canonicalEighthCommandmentModel canonicalEighthCommandmentBody
  refine ⟨?_, hl.1, hl.2.1, hl.2.2,
    body_grave_lie_is_mortal canonicalEighthCommandmentModel canonicalEighthCommandmentBody,
    rfl, ?_, hs.2.2.2.2, hs.2.2.1, hs.2.2.2.1, hs.1, hs.2.1⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2422 register=R3_DEONTIC
Proves non-collapse of Eighth Commandment taxonomies (`TruthfulnessKind`,
`WitnessMode`, `TruthOffenseKind`), distinction between detraction and calumny,
grave vs venial adulation tiers, and full `7 / 7` `R4_PASTORAL` anchoring with
distinct boundary nodes (`node2474 ≠ node2513`).
-/
theorem witness_eighthCommandment_taxonomies_and_pastoral_anchors :
    let detractionSpec : TruthOffenseSpec :=
      { kind := .detraction, statementIsFalse := false, intentToDeceive := false,
        madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := true,
        harmsReputationOrHonor := true, accompliceInGraveSin := false,
        graveInjuryToJusticeOrCharity := false }
    let calumnySpec : TruthOffenseSpec :=
      { kind := .calumny, statementIsFalse := true, intentToDeceive := true,
        madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := false,
        harmsReputationOrHonor := true, accompliceInGraveSin := false,
        graveInjuryToJusticeOrCharity := true }
    TruthfulnessKind.sincereTruthfulness ≠ TruthfulnessKind.duplicity ∧
    TruthfulnessKind.sincereTruthfulness ≠ TruthfulnessKind.hypocrisy ∧
    WitnessMode.ordinaryLifeWitness ≠ WitnessMode.martyrdomUntoDeath ∧
    TruthOffenseKind.falseWitnessInCourt ≠ TruthOffenseKind.perjuryUnderOath ∧
    TruthOffenseKind.detraction ≠ TruthOffenseKind.calumny ∧
    detractionSpec.statementIsFalse ≠ calumnySpec.statementIsFalse ∧
    detractionSpec ≠ calumnySpec ∧
    allEighthPastoralAnchors.length = 7 ∧
    allEighthScriptureAnchors.length = 3 ∧
    canonicalEighthCommandmentModel.anchor2474Node ≠
      canonicalEighthCommandmentModel.anchor2513Node := by
  have hd := FormalCCC.BlindA.Pillar3.EighthCommandment.detraction_differs_from_calumny
    { kind := .detraction, statementIsFalse := false, intentToDeceive := false,
      madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := true,
      harmsReputationOrHonor := true, accompliceInGraveSin := false,
      graveInjuryToJusticeOrCharity := false }
    { kind := .calumny, statementIsFalse := true, intentToDeceive := true,
      madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := false,
      harmsReputationOrHonor := true, accompliceInGraveSin := false,
      graveInjuryToJusticeOrCharity := true }
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hd.1, hd.2, rfl, rfl, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hid := congrArg ParagraphNode.cccId h
    cases hid

/--
@non_trivial_witness id=WIT-2423 register=R2_SACRAMENTAL
Proves identity-preserving mortal-sin (`.calumnyAct`) and Penance transitions on
`canonicalTruthAgent`: `hasSanctifyingGrace` moves `true → false → true` while
persistent identity and indelible baptismal character remain intact, alongside
valid absolution and inviolable sacramental seal.
-/
theorem witness_eighthCommandment_calumny_penance_lifecycle :
    canonicalTruthAgent ≠ canonicalTruthAgentPostCalumny ∧
    canonicalTruthAgentPostCalumny ≠ canonicalTruthAgentReconciled ∧
    canonicalTruthAgentPostCalumny.id = canonicalTruthAgent.id ∧
    canonicalTruthAgentReconciled.id = canonicalTruthAgent.id ∧
    (Ω₀.personLedger canonicalTruthAgent).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger canonicalTruthAgentPostCalumny).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger canonicalTruthAgentReconciled).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger canonicalTruthAgentPostCalumny).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger canonicalTruthAgentReconciled).hasIndelibleBaptismalCharacter = true ∧
    canonicalEighthCommandmentModel.penanceActConfig.isValidAbsolution = true ∧
    canonicalEighthCommandmentModel.penanceActConfig.sacramentalSeal = true ∧
    canonicalEighthCommandmentModel.penanceActConfig.sealDisclosurePermitted = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.EighthCommandment
