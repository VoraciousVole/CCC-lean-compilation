import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.SixthCommandment
import FormalCCC.BlindA.Pillar3.SixthCommandment
import FormalCCC.Adjudicated.Pillar3.SixthCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_22_SixthCommandment` (`CCC 2331..2400`, `inBriefBlock_66` / `B66`).

Tightened Option B invariants:
1. Projects all ten shared singletons (`creator`, `creature`, `humanNature`,
   `matrimonialCovenant`, `supernaturalLife`, `virtueHabit`, `freedom`,
   `sinGravity`, `lawHierarchy`, `moralPreceptPolarity`) directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl`.
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing every `personIs*` / `personHas*` predicate directly to
   `Ω₀.personLedger`.
3. Proves `CanonicalSixthCommandmentBody` inhabitation, instantiates all nine
   explicit `B66` implicit premises (`IP-2380 .. IP-2388`), inhabits every
   `InBrief2392..2400_{Core,Full}` structure and `SixthCommandmentInBriefPredicates`,
   and projects losslessly into `BlindA.Pillar3.SixthCommandment`.
4. Exports strict non-vacuous witnesses (`WIT-2380 .. WIT-2383`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar3.SixthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SixthCommandment
open FormalCCC.Adjudicated.Pillar3.SixthCommandment hiding
  BiologicalSex SexualComplementarityAspect ChastityStateOfLife ChastityGrowthStage
  ChastityOffenseKind ChastityOffenseProfile profileChastityOffense OrientationVsActKind
  MarriageEndKind BirthRegulationMethod ProcreationTechnique MarriageOffenseKind
  DivorceSpouseRole
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar3.SixthCommandment
  (BiologicalSex SexualComplementarityAspect ChastityStateOfLife ChastityGrowthStage
   ChastityOffenseKind ChastityOffenseProfile profileChastityOffense OrientationVsActKind
   MarriageEndKind BirthRegulationMethod ProcreationTechnique MarriageOffenseKind
   DivorceSpouseRole)

/-! ## Section 1: Concrete `Ω₀` Exemplars & Model Instantiation -/

/-- First distinct human exemplar on `Ω₀`: married adult convert in sanctifying grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.adultConvert, .marriedCovenantInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: baptized infant candidate in sanctifying grace. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.infantCandidate, .baptizedInGrace⟩

/-- Post-mortal-sin state of `canonicalFirstPerson` preserving identity and marriage bond. -/
def canonicalFirstPostMortalSin : Ω₀.Person :=
  Ω₀.stepAct canonicalFirstPerson .mortalSinFullConsentAct

/-- Post-Penance reconciled state of `canonicalFirstPostMortalSin` restoring grace. -/
def canonicalFirstReconciled : Ω₀.Person :=
  Ω₀.stepSacrament canonicalFirstPostMortalSin .validPenanceAbsolution

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Concrete `Ω₀`-anchored model instantiating `CanonicalSixthCommandmentModel`.
Note: `masturbationActRef` selects `Ω₀.Act.theftUnderInvincibleIgnorance`, the unique
frozen `CanonicalAct` carrying `isIntrinsicallyDisordered = true` alongside
`conscience.invincibleIgnorance = true` and `conscience.culpableNegligence = false`,
so objective disorder vs. subjective non-imputability can be witnessed directly (`CCC 1735, 2352`).
`contraceptionActRef` selects `Ω₀.Act.disorderedObjectGoodEnd`, showing that even a good
primary end cannot redeem an intrinsically disordered object (`CCC 2368, 2370`).
-/
def canonicalSixthCommandmentModel : CanonicalSixthCommandmentModel where
  creator := Ω₀.creator
  creature := Ω₀.creature
  humanNature := Ω₀.humanNature
  matrimonialCovenant := Ω₀.matrimonialCovenant
  supernaturalLife := Ω₀.life
  virtueHabit := Ω₀.virtueHabit
  freedom := Ω₀.freedom
  sinGravity := Ω₀.sinGravity
  lawHierarchy := Ω₀.lawHierarchy
  moralPreceptPolarity := Ω₀.moralPreceptPolarity
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personIsMarriedInCovenant := fun p => (Ω₀.personLedger p).isMarriedInCovenant = true
  personIsInvinciblyIgnorant := fun p => (Ω₀.personLedger p).ignorantOfGospelSeeksTruth = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  -- 2331..2336
  godIsPersonalLoveCommunion := true
  loveVocationInscribedInHumanity := true
  sexualityPervadesBodySoulUnity := true
  affectsLoveProcreationAndBonds := true
  dutyToAcceptSexualIdentity := true
  complementarityPhysicalMoralSpiritual := true
  complementarityServesMarriageFamilySociety := true
  dignityMale := 1
  dignityFemale := 1
  imagesDivinePowerAndTendernessDifferently := true
  oneFleshUnionImitatesCreatorGenerosity := true
  christRestoresCreationPurity := true
  sermonCoversInteriorLustfulDesire := true
  encompassesTotalHumanSexuality := true
  linkedXref2331To1604 := 1604
  linkedXref2332To362 := 362
  linkedXref2336To1614 := 1614
  -- 2337..2350
  cardinalParent := .temperance
  integratesSexualityInPerson := true
  integrityOfPersonAndGift := true
  rejectsDoubleLifeAndDuplicity := true
  apprenticeshipInSelfMastery := true
  governsPassionsForInnerPeace := true
  baptismalMeansAdopted := true
  renewedEffortAllLifeStages := true
  lawsOfGrowthThroughFreeDecisions := true
  personalAndCulturalTask := true
  rightToRespectfulMoralEducation := true
  isMoralVirtueAndGraceGift := true
  charityIsFormMakingSelfGiftSchool := true
  blossomsInDisinterestedFriendship := true
  allBaptizedCalledToChastity := true
  stateFormValid := fun st => st.isValidStateExpression
  engagedCalledToContinence := true
  engagedReserveMaritalExpressions := true
  -- 2351..2359
  lustActRef := .mortalSinFullConsentAct
  masturbationActRef := .theftUnderInvincibleIgnorance
  rapeActRef := .mortalSinFullConsentAct
  lustDisorderedIsolationFromEnds := true
  masturbationAttenuationAcknowledged := true
  fornicationGraveOffenseAndScandalIfYouth := true
  pornographyGraveDisplayInjuryAndCivilDuty := true
  prostitutionBuyerViolatesBaptismalTemple := true
  prostitutionDestitutionBlackmailAttenuates := true
  incestChildRapeGraverStill := true
  homosexualActsIntrinsicallyDisordered := true
  inclinationObjectivelyDisorderedTrial := true
  respectCompassionSensitivityRequired := true
  unjustDiscriminationForbidden := true
  uniteDifficultiesToCross := true
  homosexualPersonsCalledToChastity := true
  linkedXref2354To2523 := 2523
  linkedXref2356To1756 := 1756
  linkedXref2356To2297 := 2297
  -- 2360..2365
  sexualityOrderedToConjugalLove := true
  physicalIntimacyPledgeOfSpiritualCommunion := true
  notMerelyBiologicalTotalSelfGift := true
  maritalActsNobleAndHonorable := true
  creatorWilledJoyAndPleasure := true
  pleasureWithinJustModeration := true
  unitiveEndPresent := true
  procreativeEndPresent := true
  twofoldEndsInseparable := true
  rootedInIrrevocablePersonalConsent := true
  oneFleshUniqueIndissoluble := true
  fidelityMirrorsGodAndChristChurch := true
  linkedXref2364To1646 := 1646
  linkedXref2365To1640 := 1640
  -- 2366..2379
  contraceptionActRef := .disorderedObjectGoodEnd
  fecundityIsGiftAndEnd := true
  inseparableUnitiveProcreativeLink := true
  spousesCooperateWithCreatorFatherhood := true
  justReasonsForSpacingWithoutSelfishness := true
  objectiveCriteriaBeyondSincereMotives := true
  periodicContinenceRespectsBodyAndFreedom := true
  contraceptionFalsifiesTotalSelfGift := true
  lifeOrderedToEternalDestiny := true
  stateMayInformNotCoerce := true
  stateMayNotUsurpSpousalInitiative := true
  anchor2373LargeFamilies := adjPastoralAnchor_2373
  anchor2374InfertilityLament := adjLiturgicalAnchor_2374
  sterilityResearchEncouragedIfServingPerson := true
  heterologousArtGravelyImmoral := true
  homologousArtDissociatesActImmoral := true
  childIsGiftNotOwedProperty := true
  childRightToConjugalOriginAndConceptionDignity := true
  anchor2379SpiritualFecundity := adjPastoralAnchor_2379
  sterilityNotAbsoluteEvil := true
  adoptionAndServiceExpressGenerosity := true
  -- 2380..2391
  adulteryEvenTransientOrDesireForbidden := true
  adulteryInjusticeToCovenantRightsChildren := true
  jesusAbrogatesOldLawAccommodations := true
  ratifiedConsummatedDissolubleOnlyByDeath := true
  separationPreservingBondCanBeLicit := true
  civilDivorceForRightsChildrenInheritanceTolerated := true
  divorceGraveOffenseAgainstNaturalLaw := true
  newCivilUnionIsPublicPermanentAdultery := true
  divorceHarmsSpouseChildrenSociety := true
  innocentDivorceVictimNotCulpable := true
  polygamyViolatesEqualDignityAndUnity := true
  formerPolygamistJusticeDutyToWivesChildren := true
  incestCorruptsFamilyRelations := true
  childAbuseCompoundsLifelongScandal := true
  freeUnionContraryToMoralLaw := true
  extraMaritalSexExcludesFromCommunion := true
  trialMarriageIncompatibleWithDefinitiveGift := true
  linkedXref2382To1614 := 1614
  linkedXref2383To1649 := 1649
  linkedXref2384To1650 := 1650
  linkedXref2386To1640 := 1640
  linkedXref2387To1610 := 1610
  linkedXref2388To2356 := 2356
  linkedXref2390To1385 := 1385
  linkedXref2391To2364 := 2364
  -- Unconstrained B66 bridge targets (substantive non-vacuous propositions)
  loveFundamentalVocationSummary :=
    Ω₀.creator.isInfinite = true ∧ Ω₀.humanNature.isCanonical = true
  equalDignityAcceptIdentitySummary :=
    BiologicalSex.male ≠ BiologicalSex.female ∧
    (∀ s : BiologicalSex, s = .male ∨ s = .female)
  christModelChastityAllBaptizedSummary :=
    Ω₀.life.isActive = true ∧
    (∀ st : ChastityStateOfLife, st.isValidStateExpression = true)
  chastityIntegrationSelfMasterySummary :=
    Ω₀.virtueHabit.isCanonical = true ∧ Ω₀.freedom.isAuthenticExercise = true
  graveChastitySinsEnumeratedSummary :=
    ∀ k : ChastityOffenseKind,
      (profileChastityOffense k).isIntrinsicallyDisordered = true ∧
      (profileChastityOffense k).isGraveMatter = true
  covenantFaithfulIndissolubleSummary :=
    Ω₀.matrimonialCovenant.isAbsolutelyIndissoluble = true
  fecundityGiftCreatorFatherhoodSummary :=
    Ω₀.matrimonialCovenant.opennessToFecundity = true ∧ Ω₀.creator.isEternal = true
  goodIntentCannotJustifySterilizationOrContraceptionSummary :=
    (Ω₀.toKernelAct .disorderedObjectGoodEnd).isIntegralGood = false ∧
    BirthRegulationMethod.contraception.isMorallyLicit = false ∧
    BirthRegulationMethod.directSterilization.isMorallyLicit = false
  graveMarriageOffensesEnumeratedSummary :=
    MarriageOffenseKind.polygamy.isGraveMoralOffense = true ∧
    MarriageOffenseKind.freeUnion.isGraveMoralOffense = true ∧
    MarriageOffenseKind.trialMarriage.isGraveMoralOffense = true

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorems -/

theorem sixthCommandment_creator_eq :
    canonicalSixthCommandmentModel.creator = Ω₀.creator := rfl

theorem sixthCommandment_creature_eq :
    canonicalSixthCommandmentModel.creature = Ω₀.creature := rfl

theorem sixthCommandment_humanNature_eq :
    canonicalSixthCommandmentModel.humanNature = Ω₀.humanNature := rfl

theorem sixthCommandment_matrimonialCovenant_eq :
    canonicalSixthCommandmentModel.matrimonialCovenant = Ω₀.matrimonialCovenant := rfl

theorem sixthCommandment_supernaturalLife_eq :
    canonicalSixthCommandmentModel.supernaturalLife = Ω₀.life := rfl

theorem sixthCommandment_virtueHabit_eq :
    canonicalSixthCommandmentModel.virtueHabit = Ω₀.virtueHabit := rfl

theorem sixthCommandment_freedom_eq :
    canonicalSixthCommandmentModel.freedom = Ω₀.freedom := rfl

theorem sixthCommandment_sinGravity_eq :
    canonicalSixthCommandmentModel.sinGravity = Ω₀.sinGravity := rfl

theorem sixthCommandment_lawHierarchy_eq :
    canonicalSixthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy := rfl

theorem sixthCommandment_moralPreceptPolarity_eq :
    canonicalSixthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity := rfl

theorem sixthCommandment_person_eq :
    canonicalSixthCommandmentModel.Person = Ω₀.Person := rfl

theorem sixthCommandment_act_eq :
    canonicalSixthCommandmentModel.Act = Ω₀.Act := rfl

theorem sixthCommandment_toKernelAct_eq :
    canonicalSixthCommandmentModel.toKernelAct = Ω₀.toKernelAct := rfl

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
Master `= rfl` theorem binding all shared singletons, `Person`, `personLedger`
predicates, `Act`, `toKernelAct`, exemplar act refs, and identity-preserving
transitions on `canonicalSixthCommandmentModel` directly to `Ω₀`.
-/
theorem canonical_eq_omega0_sixthCommandment :
    canonicalSixthCommandmentModel.creator = Ω₀.creator ∧
    canonicalSixthCommandmentModel.creature = Ω₀.creature ∧
    canonicalSixthCommandmentModel.humanNature = Ω₀.humanNature ∧
    canonicalSixthCommandmentModel.matrimonialCovenant = Ω₀.matrimonialCovenant ∧
    canonicalSixthCommandmentModel.supernaturalLife = Ω₀.life ∧
    canonicalSixthCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalSixthCommandmentModel.freedom = Ω₀.freedom ∧
    canonicalSixthCommandmentModel.sinGravity = Ω₀.sinGravity ∧
    canonicalSixthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalSixthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity ∧
    canonicalSixthCommandmentModel.Person = Ω₀.Person ∧
    canonicalSixthCommandmentModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalSixthCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalSixthCommandmentModel.personIsMarriedInCovenant =
      (fun p => (Ω₀.personLedger p).isMarriedInCovenant = true) ∧
    canonicalSixthCommandmentModel.personIsInvinciblyIgnorant =
      (fun p => (Ω₀.personLedger p).ignorantOfGospelSeeksTruth = true) ∧
    canonicalSixthCommandmentModel.Act = Ω₀.Act ∧
    canonicalSixthCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalSixthCommandmentModel.lustActRef = .mortalSinFullConsentAct ∧
    canonicalSixthCommandmentModel.masturbationActRef = .theftUnderInvincibleIgnorance ∧
    canonicalSixthCommandmentModel.rapeActRef = .mortalSinFullConsentAct ∧
    canonicalSixthCommandmentModel.contraceptionActRef = .disorderedObjectGoodEnd ∧
    canonicalFirstPostMortalSin.id = canonicalFirstPerson.id ∧
    canonicalFirstReconciled.id = canonicalFirstPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: `CanonicalSixthCommandmentBody`, `IP-2380..2388`, & `B66` -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Proves `canonicalSixthCommandmentModel` satisfies `CanonicalSixthCommandmentBody`.
-/
theorem canonicalSixthCommandmentBody :
    CanonicalSixthCommandmentBody canonicalSixthCommandmentModel where
  creatorInfinite := rfl
  creatorSimple := rfl
  creatorEternal := rfl
  creatureFinite := rfl
  creatureSexDiff := rfl
  humanNatureCanonical := rfl
  humanNatureMatchesCreature := rfl
  covenantIndissoluble := rfl
  supernaturalLifeActive := rfl
  virtueHabitCanonical := rfl
  virtueHabitMatchesLife := rfl
  freedomAuthentic := rfl
  sinGravityCanonical := rfl
  lawHierarchyCanonical := rfl
  preceptPolarityCanonical := rfl
  distinctPersons := by intro h; cases h
  h2331_2336 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide, by decide⟩
  h2337_2350 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun st => by cases st <;> rfl, rfl, rfl⟩
  h2351_2359 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide, by decide⟩
  h2360_2365 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide⟩
  h2366_2379 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2380_2391 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete instance of `IP-2380` (`Personalist-Anthropological`). -/
theorem canonicalIP2380 :
    IP2380_LoveFundamentalVocationBridge
      (canonicalSixthCommandmentModel.loveVocationInscribedInHumanity = true)
      (canonicalSixthCommandmentModel.godIsPersonalLoveCommunion = true)
      canonicalSixthCommandmentModel.loveFundamentalVocationSummary :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2381` (`Thomistic-Anthropological`). -/
theorem canonicalIP2381 :
    IP2381_EqualDignityAcceptIdentityBridge
      (canonicalSixthCommandmentModel.dignityMale = canonicalSixthCommandmentModel.dignityFemale)
      (canonicalSixthCommandmentModel.dutyToAcceptSexualIdentity = true)
      canonicalSixthCommandmentModel.equalDignityAcceptIdentitySummary :=
  ⟨fun _ _ =>
    ⟨FormalCCC.BlindA.Pillar3.SixthCommandment.biologicalSex_distinct,
     fun s => by cases s; exact Or.inl rfl; exact Or.inr rfl⟩⟩

/-- Concrete instance of `IP-2382` (`Christological-Sacramental`). -/
theorem canonicalIP2382 :
    IP2382_ChristModelChastityAllBaptizedBridge
      (canonicalSixthCommandmentModel.christRestoresCreationPurity = true)
      (canonicalSixthCommandmentModel.allBaptizedCalledToChastity = true)
      canonicalSixthCommandmentModel.christModelChastityAllBaptizedSummary :=
  ⟨fun _ _ => ⟨rfl, fun st => by cases st <;> rfl⟩⟩

/-- Concrete instance of `IP-2383` (`Aristotelian-Thomistic`). -/
theorem canonicalIP2383 :
    IP2383_ChastityIntegrationSelfMasteryBridge
      (canonicalSixthCommandmentModel.integratesSexualityInPerson = true)
      (canonicalSixthCommandmentModel.apprenticeshipInSelfMastery = true)
      canonicalSixthCommandmentModel.chastityIntegrationSelfMasterySummary :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2384` (`Moral-Taxonomy`). -/
theorem canonicalIP2384 :
    IP2384_GraveChastitySinsEnumeratedBridge
      (canonicalSixthCommandmentModel.lustDisorderedIsolationFromEnds = true ∧
       (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).object.isIntrinsicallyDisordered = true ∧
       (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.rapeActRef).object.isIntrinsicallyDisordered = true)
      (canonicalSixthCommandmentModel.homosexualActsIntrinsicallyDisordered = true)
      canonicalSixthCommandmentModel.graveChastitySinsEnumeratedSummary :=
  ⟨fun _ _ k => by cases k <;> exact ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2385` (`Covenantal-Sacramental`). -/
theorem canonicalIP2385 :
    IP2385_CovenantFaithfulIndissolubleBridge
      (canonicalSixthCommandmentModel.matrimonialCovenant.isAbsolutelyIndissoluble = true)
      (canonicalSixthCommandmentModel.fidelityMirrorsGodAndChristChurch = true)
      canonicalSixthCommandmentModel.covenantFaithfulIndissolubleSummary :=
  ⟨fun _ _ => rfl⟩

/-- Concrete instance of `IP-2386` (`Thomistic-Teleological`). -/
theorem canonicalIP2386 :
    IP2386_FecundityGiftCreatorFatherhoodBridge
      (canonicalSixthCommandmentModel.fecundityIsGiftAndEnd = true)
      (canonicalSixthCommandmentModel.spousesCooperateWithCreatorFatherhood = true)
      canonicalSixthCommandmentModel.fecundityGiftCreatorFatherhoodSummary :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2387` (`NaturalLaw-HumanaeVitae`). -/
theorem canonicalIP2387 :
    IP2387_ObjectiveCriterionContraceptionSterilizationBridge
      ((canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.contraceptionActRef).isIntegralGood = false)
      (canonicalSixthCommandmentModel.objectiveCriteriaBeyondSincereMotives = true)
      canonicalSixthCommandmentModel.goodIntentCannotJustifySterilizationOrContraceptionSummary :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- Concrete instance of `IP-2388` (`Canonical-Moral`). -/
theorem canonicalIP2388 :
    IP2388_GraveMarriageOffensesEnumeratedBridge
      (canonicalSixthCommandmentModel.polygamyViolatesEqualDignityAndUnity = true)
      (canonicalSixthCommandmentModel.freeUnionContraryToMoralLaw = true ∧
       canonicalSixthCommandmentModel.trialMarriageIncompatibleWithDefinitiveGift = true)
      canonicalSixthCommandmentModel.graveMarriageOffensesEnumeratedSummary :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- @provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY -/
theorem canonicalInBrief2392_core : InBrief2392_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2392_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY -/
theorem canonicalInBrief2392 : InBrief2392_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2392 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2380

/-- @provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY -/
theorem canonicalInBrief2393_core : InBrief2393_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2393_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY -/
theorem canonicalInBrief2393 : InBrief2393_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2393 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2381

/-- @provenance ccc_id=2394 span=0..135 register=R3_DEONTIC -/
theorem canonicalInBrief2394_core : InBrief2394_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2394_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2394 span=0..135 register=R3_DEONTIC -/
theorem canonicalInBrief2394 : InBrief2394_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2394 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2382

/-- @provenance ccc_id=2395 span=0..109 register=R3_DEONTIC -/
theorem canonicalInBrief2395_core : InBrief2395_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2395_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2395 span=0..109 register=R3_DEONTIC -/
theorem canonicalInBrief2395 : InBrief2395_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2395 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2383

/-- @provenance ccc_id=2396 span=0..113 register=R3_DEONTIC -/
theorem canonicalInBrief2396_core : InBrief2396_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2396_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2396 span=0..113 register=R3_DEONTIC -/
theorem canonicalInBrief2396 : InBrief2396_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2396 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2384

/-- @provenance ccc_id=2397 span=0..145 register=R3_DEONTIC -/
theorem canonicalInBrief2397_core : InBrief2397_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2397_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2397 span=0..145 register=R3_DEONTIC -/
theorem canonicalInBrief2397 : InBrief2397_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2397 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2385

/-- @provenance ccc_id=2398 span=0..108 register=R3_DEONTIC -/
theorem canonicalInBrief2398_core : InBrief2398_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2398_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2398 span=0..108 register=R3_DEONTIC -/
theorem canonicalInBrief2398 : InBrief2398_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2398 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2386

/-- @provenance ccc_id=2399 span=0..253 register=R3_DEONTIC -/
theorem canonicalInBrief2399_core : InBrief2399_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2399_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2399 span=0..253 register=R3_DEONTIC -/
theorem canonicalInBrief2399 : InBrief2399_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2399 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2387

/-- @provenance ccc_id=2400 span=0..95 register=R3_DEONTIC -/
theorem canonicalInBrief2400_core : InBrief2400_Core canonicalSixthCommandmentModel :=
  body_directly_entails_inBrief2400_core canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- @provenance ccc_id=2400 span=0..95 register=R3_DEONTIC -/
theorem canonicalInBrief2400 : InBrief2400_Full canonicalSixthCommandmentModel :=
  body_entails_inBrief2400 canonicalSixthCommandmentModel canonicalSixthCommandmentBody canonicalIP2388

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Complete `B66` *In Brief* bundle instantiated on `canonicalSixthCommandmentModel`.
-/
theorem canonicalSixthCommandmentInBrief :
    SixthCommandmentInBriefPredicates canonicalSixthCommandmentModel :=
  body_entails_sixthCommandment_inBrief
    canonicalSixthCommandmentModel canonicalSixthCommandmentBody
    canonicalIP2380 canonicalIP2381 canonicalIP2382 canonicalIP2383
    canonicalIP2384 canonicalIP2385 canonicalIP2386 canonicalIP2387 canonicalIP2388

/-! ## Section 4: Adjudicated Doctrinal Instantiations & Lossless `BlindA` Projection -/

theorem canonical_masturbation_objective_vs_subjective :
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).evaluateObjective =
      .morallyEvil ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).evaluateSubjectiveCulpability =
      .nonImputable :=
  adjudicated_masturbation_objective_vs_subjective_separation
    canonicalSixthCommandmentModel canonicalSixthCommandmentBody rfl rfl rfl

theorem canonical_rape_always_evil :
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.rapeActRef).evaluateObjective =
      .morallyEvil :=
  adjudicated_rape_always_intrinsically_evil
    canonicalSixthCommandmentModel canonicalSixthCommandmentBody rfl

theorem canonical_contraception_never_justified :
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.contraceptionActRef).evaluateObjective =
      .morallyEvil ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.contraceptionActRef).isIntegralGood =
      false ∧
    BirthRegulationMethod.periodicContinenceNatural.isMorallyLicit = true ∧
    BirthRegulationMethod.contraception.isMorallyLicit = false :=
  adjudicated_contraception_never_justified_by_intent
    canonicalSixthCommandmentModel canonicalSixthCommandmentBody rfl

/-- Lossless Track A system projected from `canonicalSixthCommandmentModel`. -/
def canonicalBlindASixthCommandmentSystem :
    FormalCCC.BlindA.Pillar3.SixthCommandment.SixthCommandmentSystem :=
  canonical_to_blindA_system canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- Verifies the projected Track A system satisfies `isCanonical = true`. -/
theorem canonicalBlindASixthCommandment_isCanonical :
    canonicalBlindASixthCommandmentSystem.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalSixthCommandmentModel canonicalSixthCommandmentBody

/-- Verifies both covenant sub-structures share `Ω₀.matrimonialCovenant` by `rfl`. -/
theorem canonicalBlindASixthCommandment_unified_covenant :
    canonicalBlindASixthCommandmentSystem.conjugalLove.covenant = Ω₀.matrimonialCovenant ∧
    canonicalBlindASixthCommandmentSystem.marriageOffenses.covenant = Ω₀.matrimonialCovenant :=
  ⟨rfl, rfl⟩

/-! ## Section 5: Strict Non-Vacuous Witnesses (`WIT-2380 .. WIT-2383`) -/

/--
@non_trivial_witness id=WIT-2380 register=R1_ONTOLOGY
Proves pairwise distinctness between the two `Ω₀.Person` exemplars, identity-preserving
mortal-sin and Penance transitions keeping `isMarriedInCovenant = true` while toggling
`hasSanctifyingGrace`, and distinctness of Creator vs. finite sex-differentiated creature.
-/
theorem witness_sixthCommandment_persons_transitions_and_domains :
    canonicalSixthCommandmentModel.firstPerson ≠
      canonicalSixthCommandmentModel.secondPerson ∧
    canonicalFirstPerson ≠ canonicalFirstPostMortalSin ∧
    canonicalFirstPostMortalSin ≠ canonicalFirstReconciled ∧
    canonicalFirstPostMortalSin.id = canonicalFirstPerson.id ∧
    canonicalFirstReconciled.id = canonicalFirstPerson.id ∧
    (Ω₀.personLedger canonicalFirstPerson).isMarriedInCovenant = true ∧
    (Ω₀.personLedger canonicalFirstPostMortalSin).isMarriedInCovenant = true ∧
    (Ω₀.personLedger canonicalFirstReconciled).isMarriedInCovenant = true ∧
    (Ω₀.personLedger canonicalFirstPerson).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger canonicalFirstPostMortalSin).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger canonicalFirstReconciled).hasSanctifyingGrace = true ∧
    DomainSubject.divine canonicalSixthCommandmentModel.creator ≠
      DomainSubject.creature canonicalSixthCommandmentModel.creature := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2381 register=R3_DEONTIC
Proves strict pairwise distinctness of `Ω₀.Act` references, opposite objective evaluations
between disordered acts and virtuous acts, and non-imputable vs. full culpability separation.
-/
theorem witness_sixthCommandment_acts_objective_subjective_separation :
    canonicalSixthCommandmentModel.masturbationActRef ≠
      canonicalSixthCommandmentModel.rapeActRef ∧
    canonicalSixthCommandmentModel.contraceptionActRef ≠
      canonicalSixthCommandmentModel.rapeActRef ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).evaluateObjective =
      .morallyEvil ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).evaluateSubjectiveCulpability =
      .nonImputable ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.rapeActRef).evaluateObjective =
      .morallyEvil ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.rapeActRef).evaluateSubjectiveCulpability =
      .fullCulpability ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.masturbationActRef).evaluateSubjectiveCulpability ≠
      (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.rapeActRef).evaluateSubjectiveCulpability ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.contraceptionActRef).isIntegralGood =
      false ∧
    (canonicalSixthCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective =
      .morallyGood ∧
    (canonicalSixthCommandmentModel.toKernelAct canonicalSixthCommandmentModel.contraceptionActRef).evaluateObjective ≠
      (canonicalSixthCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2382 register=R3_DEONTIC
Proves non-collapse across Sixth Commandment taxonomies (`BiologicalSex`,
`ChastityStateOfLife`, `OrientationVsActKind`, `MarriageEndKind`,
`BirthRegulationMethod`, `ProcreationTechnique`, `MarriageOffenseKind`,
`DivorceSpouseRole`) and separates licit natural spacing from illicit methods.
-/
theorem witness_sixthCommandment_taxonomies_and_methods_distinct :
    BiologicalSex.male ≠ BiologicalSex.female ∧
    SexualComplementarityAspect.physical ≠ SexualComplementarityAspect.spiritual ∧
    ChastityStateOfLife.marriedConjugal ≠
      ChastityStateOfLife.consecratedCelibacyOrVirginity ∧
    ChastityGrowthStage.imperfectForming ≠ ChastityGrowthStage.matureSelfGift ∧
    ChastityOffenseKind.lust ≠ ChastityOffenseKind.rape ∧
    OrientationVsActKind.deepSeatedInclination ≠
      OrientationVsActKind.deliberateHomosexualAct ∧
    MarriageEndKind.goodOfSpousesUnitive ≠
      MarriageEndKind.transmissionOfLifeProcreative ∧
    BirthRegulationMethod.periodicContinenceNatural ≠
      BirthRegulationMethod.contraception ∧
    BirthRegulationMethod.periodicContinenceNatural.isMorallyLicit = true ∧
    BirthRegulationMethod.contraception.isMorallyLicit = false ∧
    BirthRegulationMethod.directSterilization.isMorallyLicit = false ∧
    ProcreationTechnique.naturalConjugalAct.isMorallyAcceptable = true ∧
    ProcreationTechnique.therapeuticSterilityResearch.isMorallyAcceptable = true ∧
    ProcreationTechnique.heterologousArt.isMorallyAcceptable = false ∧
    ProcreationTechnique.homologousArt.isMorallyAcceptable = false ∧
    MarriageOffenseKind.civilDivorceForLegalProtection.isGraveMoralOffense = false ∧
    MarriageOffenseKind.divorceWithNewUnion.isGraveMoralOffense = true ∧
    DivorceSpouseRole.innocentVictimOfCivilDivorce ≠
      DivorceSpouseRole.culpableDestroyerOfValidBond := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2383 register=R4_PASTORAL
Proves distinctness of the three verified `R4_PASTORAL` structural anchors
(`2373, 2374, 2379`) alongside canonical validity of `Ω₀.matrimonialCovenant`
and `Ω₀.virtueHabit`.
-/
theorem witness_sixthCommandment_pastoral_anchors_and_covenant :
    canonicalSixthCommandmentModel.anchor2373LargeFamilies.node.cccId = 2373 ∧
    canonicalSixthCommandmentModel.anchor2374InfertilityLament.anchor.node.cccId = 2374 ∧
    canonicalSixthCommandmentModel.anchor2379SpiritualFecundity.node.cccId = 2379 ∧
    canonicalSixthCommandmentModel.anchor2373LargeFamilies.node.cccId ≠
      canonicalSixthCommandmentModel.anchor2374InfertilityLament.anchor.node.cccId ∧
    canonicalSixthCommandmentModel.anchor2374InfertilityLament.anchor.node.cccId ≠
      canonicalSixthCommandmentModel.anchor2379SpiritualFecundity.node.cccId ∧
    canonicalSixthCommandmentModel.anchor2373LargeFamilies.node.cccId ≠
      canonicalSixthCommandmentModel.anchor2379SpiritualFecundity.node.cccId ∧
    canonicalSixthCommandmentModel.matrimonialCovenant.isAbsolutelyIndissoluble = true ∧
    canonicalSixthCommandmentModel.virtueHabit.cardinalExemplar ≠
      canonicalSixthCommandmentModel.virtueHabit.theologicalExemplar := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, Ω₀.virtueHabit.distinctVirtueOrders⟩
  all_goals decide

end FormalCCC.Models.Pillar3.SixthCommandment
