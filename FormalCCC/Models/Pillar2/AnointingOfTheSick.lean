import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick
import FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B42` bridge instantiation,
and `= rfl` projection theorem for Cluster `P2_11_AnointingOfTheSick`
(`CCC 1499..1532`, Tier 2).

Summary of guarantees:
1. Instantiates all 3 top-level structures declared in
   `FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick`
   (`CanonicalAnointingOfTheSickModel`, `CanonicalAnointingOfTheSickBody`,
   `AnointingOfTheSickInBriefPredicates`).
2. Projects `trinity`, `ecclesial`, `anointingConfig`, `Person`,
   `personHasSanctifyingGrace` (reading `hasSanctifyingGrace`, never `isBaptized`),
   `Act`, and `toKernelAct` directly from `Ω₀` by `rfl`.
3. Exhibits valid, distinct Roman (`.foreheadAndHands`, episcopal oil, prior to serious
   surgery) and Eastern (`.otherBodyPartsEastern`, presbyteral oil in necessity, peril
   of death, unable to obtain Penance) configurations.
4. Exports 3 strict non-triviality witness theorems (`WIT-1860..WIT-1862`).
-/

namespace FormalCCC.Models.Pillar2.AnointingOfTheSick

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick
open FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick
open FormalCCC.BlindA.Pillar2.AnointingOfTheSick
  (LiturgicalRiteVariant OilBotanicalOrigin AnointingOilBlessingSource
   AnointingBodyTarget AnointingSetting AnointingEligibilityCondition
   RepeatabilityTrigger SacramentTriad christianInitiationTriad
   heavenlyHomelandTriad SickRecipientState ApostolicInstitutionModel
   ExtremeUnctionHistoricalNote EcclesialHealingPresence PastoralCareDuties
   AnointingLiturgyStructure ExtendedAnointingConfig PaschalAnointingArc
   ViaticumReception computeAnointingEffects)

/-! ## Section 1: Concrete `Ω₀` Samples & Dual-Rite Configurations -/

/-- Disposed sick recipient in `Ω₀.Person`: baptized infant in sanctifying grace. -/
def sickRecipientInGraceSample : Ω₀.Person :=
  ⟨.infantCandidate, .baptizedInGrace⟩

/-- Sick recipient in `Ω₀.Person` without sanctifying grace (baptismal character intact). -/
def sickRecipientWithoutGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedMortalSinCharacterIntact⟩

private def canonicalCareDuties : PastoralCareDuties :=
  { pastorsInstructOnBenefits := true
    faithfulEncourageCallingPriest := true
    sickPrepareWithGoodDispositions := true
    communitySurroundsWithPrayer := true }

private def canonicalRomanLiturgy : AnointingLiturgyStructure :=
  { setting := .hospital
    isCommunalCelebration := true
    forGroupPossible := true
    celebratedWithinEucharistFitting := true
    precededByPenanceIfSuggested := true
    openedByActOfRepentance := true
    liturgyOfWordAwakensFaith := true
    silentLayingOnOfHands := true
    epiclesisPrayerInChurchFaith := true
    oilBlessedByBishopIfPossible := true }

private def canonicalEasternLiturgy : AnointingLiturgyStructure :=
  { setting := .familyHome
    isCommunalCelebration := true
    forGroupPossible := false
    celebratedWithinEucharistFitting := true
    precededByPenanceIfSuggested := true
    openedByActOfRepentance := true
    liturgyOfWordAwakensFaith := true
    silentLayingOnOfHands := true
    epiclesisPrayerInChurchFaith := true
    oilBlessedByBishopIfPossible := true }

/-- Canonical Roman Rite configuration sharing `Ω₀.anointingConfig` by `rfl`. -/
def canonicalRomanConfig : ExtendedAnointingConfig :=
  { kernelConfig := Ω₀.anointingConfig
    rite := .romanRite
    oilOrigin := .oliveOil
    oilBlessing := .blessedByBishop
    anointedTarget := .foreheadAndHands
    singleRomanFormulaSaid := true
    eligibility := .priorToSeriousSurgery
    trigger := .beforeMajorOperation
    recipientState :=
      { isLivingHuman := true
        isBaptized := true
        hasBaptismalCharacter := true
        hasSanctifyingGrace := true
        hasUnconfessedSins := false
        ableToObtainPenance := true
        hasGoodDispositions := true }
    liturgy := canonicalRomanLiturgy
    duties := canonicalCareDuties
    godWillsBodilyHealingForSalvation := true
    personInFinalPassage := false }

/-- Canonical Eastern Rite configuration in immediate peril of death without access to Penance. -/
def canonicalEasternConfig : ExtendedAnointingConfig :=
  { kernelConfig :=
      { Ω₀.anointingConfig with
        anointingForeheadAndHands := false }
    rite := .easternRite
    oilOrigin := .oliveOil
    oilBlessing := .blessedByPresbyterInNecessity
    anointedTarget := .otherBodyPartsEastern
    singleRomanFormulaSaid := false
    eligibility := .dangerOfDeathFromOldAge
    trigger := .deepeningOldAgeWeakness
    recipientState :=
      { isLivingHuman := true
        isBaptized := true
        hasBaptismalCharacter := true
        hasSanctifyingGrace := false
        hasUnconfessedSins := true
        ableToObtainPenance := false
        hasGoodDispositions := true }
    liturgy := canonicalEasternLiturgy
    duties := canonicalCareDuties
    godWillsBodilyHealingForSalvation := false
    personInFinalPassage := true }

/-! ## Section 2: Concrete `Ω₀` Model, Body, & *In Brief* `B42` Instances -/

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Concrete `CanonicalAnointingOfTheSickModel` projecting all shared singletons,
`anointingConfig`, `Person`, `personHasSanctifyingGrace`, `Act`, and `toKernelAct`
directly from `Ω₀`.
-/
def canonicalAnointingModel : CanonicalAnointingOfTheSickModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  anointingConfig := Ω₀.anointingConfig
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  recipientInGrace := sickRecipientInGraceSample
  recipientWithoutGrace := sickRecipientWithoutGraceSample
  institution :=
    { wholeChurchCommendsSick := true
      exhortsUnionWithPassion := true
      faithAndSensibleSignsUsed := true
      sacramentsContinueHealingTouch := true
      disciplesSentWithOil := true
      risenLordRenewsHealingMission := true
      churchCarriesHealingCharge := true
      eucharistActiveForSoulAndBody := true
      attestedByJamesPresbytersRite := true
      institutedByChristTrueSacrament := true
      alludedInMarkPromulgatedInJames := true
      ancientEastWestOilTestimony := true
      liturgyAlwaysAsksRecoveryIfSalutary := true }
  historicalNote :=
    { historicallyNamedExtremeUnction := true
      liturgyRestrictedToDyingOnly := false
      liturgyPetitionsRecoveryIfSalutary := true
      eastAndWestAttestBlessedOil := true }
  ecclesialHealing :=
    { followsLordsHealingMandate := true
      accompaniesSickWithIntercession := true
      activeInSacraments := true
      speciallyActiveInEucharist := true
      eucharistLinkedToBodilyHealth := true }
  romanConfig := canonicalRomanConfig
  easternConfig := canonicalEasternConfig
  paschalArc :=
    { baptismSealedNewLife := true
      confirmationStrengthenedCombat := true
      anointingFortifiesFinalStruggles := true
      calledSacramentumExeuntium := true }
  viaticum :=
    { sacrament := .eucharist
      isForDepartingBeliever := true
      isSeedOfEternalLife := true
      isPowerOfResurrection := true
      lastSacramentOfEarthlyJourney := true }
  initiationTriad := christianInitiationTriad
  finalJourneyTriad := heavenlyHomelandTriad
  oilBlessingAllowedInNecessity := true
  easternOtherSitesAccepted := true
  sinForgivenessScopedToPenanceInability := true
  anchor1500 := adjPastoralAnchor_1500
  anchor1501 := adjPastoralAnchor_1501
  anchor1502 := adjPrayerAnchor_1502
  anchor1503 := adjPrayerAnchor_1503
  anchor1505 := adjPrayerAnchor_1505
  anchor1508 := adjPrayerAnchor_1508

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Constructive proof that `canonicalAnointingModel` satisfies every doctrinal constraint
in `CanonicalAnointingOfTheSickBody`.
-/
theorem canonicalAnointingBody :
    CanonicalAnointingOfTheSickBody canonicalAnointingModel where
  institutionAndHistoryLaws := ⟨rfl, rfl, rfl⟩
  romanAndEasternValidityLaws :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; have := congrArg ExtendedAnointingConfig.rite h; cases this),
     rfl, rfl⟩
  graceDecouplingAndEffectsLaws :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl,
     (by intro h; cases h),
     rfl⟩
  paschalArcAndViaticumLaws := ⟨rfl, rfl, rfl, rfl⟩
  pastoralAnchorLaws := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  kernelAlignment := ⟨Ω₀.trinity.threeDistinctHypostases.1, rfl⟩

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Canonical *In Brief* `B42` predicate bundle instantiated over `Ω₀`.
-/
def canonicalAnointingInBriefPredicates : AnointingOfTheSickInBriefPredicates where
  ib1526_presbyterRiteConfersOrdainedSacrament :=
    canonicalAnointingModel.institution.attestedByJamesPresbytersRite = true ∧
    canonicalAnointingModel.institution.institutedByChristTrueSacrament = true
  ib1527_specialGraceForGraveIllnessOrOldAge :=
    canonicalAnointingModel.romanConfig.eligibility.isEligible = true ∧
    (computeAnointingEffects canonicalAnointingModel.romanConfig).strengthensPeaceAndCourage = true
  ib1528_properTimeAtDangerOfDeath :=
    canonicalAnointingModel.easternConfig.eligibility.isImmediateDeathPeril = true
  ib1529_repeatableOnNewOrWorseningIllness :=
    SacramentKind.anointingOfSick.isRepeatable = true ∧
    RepeatabilityTrigger.newGraveIllnessAfterRecovery.isPermitted = true
  ib1530_necessaryPresbyterBlessingPermitted :=
    canonicalAnointingModel.easternConfig.oilBlessing.isLawfullyBlessed = true
  ib1531_bothRitesSatisfyEssentialCelebration :=
    canonicalAnointingModel.romanConfig.anointedTarget = .foreheadAndHands ∧
    canonicalAnointingModel.easternOtherSitesAccepted = true
  ib1532_penanceInabilityRestrictsForgiveness :=
    (computeAnointingEffects canonicalAnointingModel.easternConfig).forgivesSinsIfUnableToConfess = true

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Closed *In Brief* `B42` entailment instantiated with `IP-1860..IP-1863` over `Ω₀`.
-/
theorem canonical_anointing_entails_inBrief_B42 :
    canonicalAnointingInBriefPredicates.ib1526_presbyterRiteConfersOrdainedSacrament ∧
    canonicalAnointingInBriefPredicates.ib1527_specialGraceForGraveIllnessOrOldAge ∧
    canonicalAnointingInBriefPredicates.ib1528_properTimeAtDangerOfDeath ∧
    canonicalAnointingInBriefPredicates.ib1529_repeatableOnNewOrWorseningIllness ∧
    canonicalAnointingInBriefPredicates.ib1530_necessaryPresbyterBlessingPermitted ∧
    canonicalAnointingInBriefPredicates.ib1531_bothRitesSatisfyEssentialCelebration ∧
    canonicalAnointingInBriefPredicates.ib1532_penanceInabilityRestrictsForgiveness :=
  body_entails_anointingOfTheSick_inBrief
    canonicalAnointingBody
    canonicalAnointingInBriefPredicates
    { apostolicPresbytersIdentifiedWithPriests := fun h1 h2 _ => ⟨h1, h2⟩ }
    (fun h1 h2 => ⟨h1, h2⟩)
    (fun h1 _ => h1)
    (fun h1 h2 _ => ⟨h1, h2⟩)
    { episcopalPreferenceAllowsNecessityFallback := fun h1 _ => h1 }
    { comparativeRiteBodySitesEquivalent := fun ⟨h1, _⟩ h2 _ => ⟨h1, h2⟩ }
    { unconditionalQuoteScopedByPenanceInability := fun hiff => hiff.mpr ⟨rfl, rfl⟩ }

/-! ## Section 3: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
Verifies that all shared singletons, `anointingConfig`, `Person`,
`personHasSanctifyingGrace`, `Act`, and `toKernelAct` project directly from `Ω₀` by `rfl`.
-/
theorem anointingOfTheSick_projects_omega0_rfl :
    canonicalAnointingModel.trinity = Ω₀.trinity ∧
    canonicalAnointingModel.ecclesial = Ω₀.ecclesial ∧
    canonicalAnointingModel.anointingConfig = Ω₀.anointingConfig ∧
    canonicalAnointingModel.romanConfig.kernelConfig = Ω₀.anointingConfig ∧
    canonicalAnointingModel.Person = Ω₀.Person ∧
    canonicalAnointingModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalAnointingModel.Act = Ω₀.Act ∧
    canonicalAnointingModel.toKernelAct = Ω₀.toKernelAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Strict Non-Triviality Witnesses (`WIT-1860..WIT-1862`) -/

/--
@non_trivial_witness id=WIT-1860 register=R2_SACRAMENTAL
Proves multi-element separation between Roman and Eastern valid Anointing rites,
their distinct body targets, oil blessing sources, and eligibility conditions
(`CCC 1513, 1514, 1530, 1531`).
-/
theorem witness_anointing_dual_rite_distinct :
    canonicalAnointingModel.romanConfig ≠ canonicalAnointingModel.easternConfig ∧
    canonicalAnointingModel.romanConfig.rite ≠ canonicalAnointingModel.easternConfig.rite ∧
    canonicalAnointingModel.romanConfig.anointedTarget ≠
      canonicalAnointingModel.easternConfig.anointedTarget ∧
    canonicalAnointingModel.romanConfig.oilBlessing ≠
      canonicalAnointingModel.easternConfig.oilBlessing ∧
    canonicalAnointingModel.romanConfig.eligibility.isImmediateDeathPeril = false ∧
    canonicalAnointingModel.easternConfig.eligibility.isImmediateDeathPeril = true ∧
    canonicalAnointingModel.romanConfig.isValidExtended = true ∧
    canonicalAnointingModel.easternConfig.isValidExtended = true := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro h
    have := congrArg ExtendedAnointingConfig.rite h
    cases this
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
@non_trivial_witness id=WIT-1861 register=R2_SACRAMENTAL
Proves non-collapse of `Ω₀.Person` grace states (both baptized, opposite
`hasSanctifyingGrace`), conditional sin forgiveness when unable to obtain Penance,
and bodily-healing conditionality (`CCC 1520, 1523, 1532`).
-/
theorem witness_anointing_omega0_grace_decoupled_and_effects :
    sickRecipientInGraceSample ≠ sickRecipientWithoutGraceSample ∧
    (Ω₀.personLedger sickRecipientInGraceSample).isBaptized = true ∧
    (Ω₀.personLedger sickRecipientWithoutGraceSample).isBaptized = true ∧
    (Ω₀.personLedger sickRecipientInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger sickRecipientWithoutGraceSample).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger sickRecipientWithoutGraceSample).hasIndelibleBaptismalCharacter = true ∧
    (computeAnointingEffects canonicalAnointingModel.romanConfig).restoresHealthIfSalvationConducive = true ∧
    (computeAnointingEffects canonicalAnointingModel.easternConfig).restoresHealthIfSalvationConducive = false ∧
    (computeAnointingEffects canonicalAnointingModel.romanConfig).forgivesSinsIfUnableToConfess = false ∧
    (computeAnointingEffects canonicalAnointingModel.easternConfig).forgivesSinsIfUnableToConfess = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-1862 register=R2_SACRAMENTAL
Proves Viaticum is necessarily Eucharist (distinct from Anointing), initiation and
final-journey triads are distinct and culminate in Eucharist, and `Ω₀.anointingConfig`
remains valid (`CCC 1524, 1525`).
-/
theorem witness_anointing_viaticum_and_triads_distinct :
    canonicalAnointingModel.viaticum.sacrament = .eucharist ∧
    canonicalAnointingModel.viaticum.sacrament ≠ .anointingOfSick ∧
    canonicalAnointingModel.initiationTriad ≠ canonicalAnointingModel.finalJourneyTriad ∧
    canonicalAnointingModel.initiationTriad.third = .eucharist ∧
    canonicalAnointingModel.finalJourneyTriad.third = .eucharist ∧
    canonicalAnointingModel.finalJourneyTriad.thirdAsViaticum = true ∧
    canonicalAnointingModel.anointingConfig.isValid = true := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h
    have := congrArg SacramentTriad.kind h
    cases this

end FormalCCC.Models.Pillar2.AnointingOfTheSick
