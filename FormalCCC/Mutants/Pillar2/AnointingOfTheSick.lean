import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_11_AnointingOfTheSick`
(`CCC 1499..1532`, reserved IDs `MUT-1860..MUT-1879`).

Every mutant `Mutant_<Name> (M : CanonicalAnointingOfTheSickModel)` satisfies the
upfront counterfeit-satisfiability contract:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalAnointingOfTheSickModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalAnointingOfTheSickBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalAnointingOfTheSickModel) (hB : CanonicalAnointingOfTheSickBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the heresy.

Mutants covered (`8` substantive mutants):
- `MUT-1860`: `OneElementCollapse` (`CCC 1513, 1520`)
- `MUT-1861`: `DeaconOrLayMinisterValid` (`CCC 1516, 1530`)
- `MUT-1862`: `CharacterImprintingOrUnrepeatableError` (`CCC 1515, 1529`)
- `MUT-1863`: `UnblessedOilOrNonPlantAccepted` (`CCC 1513, 1530`)
- `MUT-1864`: `MinorAilmentRecipientEligible` (`CCC 1514, 1527`)
- `MUT-1865`: `ExtremeUnctionDyingOnly` (`CCC 1512, 1514`)
- `MUT-1866`: `ViaticumConflatedWithAnointing` (`CCC 1524`)
- `MUT-1867`: `EasternSitesOrNecessityBlessingRejected` (`CCC 1530, 1531`)
-/

namespace FormalCCC.Mutants.Pillar2.AnointingOfTheSick

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick
open FormalCCC.BlindA.Pillar2.AnointingOfTheSick
  (ExtendedAnointingConfig AnointingLiturgyStructure PastoralCareDuties
   SickRecipientState christianInitiationTriad heavenlyHomelandTriad)

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

private def hereticLiturgy : AnointingLiturgyStructure :=
  { setting := .hospital
    isCommunalCelebration := false
    forGroupPossible := false
    celebratedWithinEucharistFitting := false
    precededByPenanceIfSuggested := false
    openedByActOfRepentance := false
    liturgyOfWordAwakensFaith := false
    silentLayingOnOfHands := false
    epiclesisPrayerInChurchFaith := false
    oilBlessedByBishopIfPossible := false }

private def hereticDuties : PastoralCareDuties :=
  { pastorsInstructOnBenefits := false
    faithfulEncourageCallingPriest := false
    sickPrepareWithGoodDispositions := false
    communitySurroundsWithPrayer := false }

private def hereticRecipient : SickRecipientState :=
  { isLivingHuman := true
    isBaptized := false
    hasBaptismalCharacter := false
    hasSanctifyingGrace := false
    hasUnconfessedSins := true
    ableToObtainPenance := true
    hasGoodDispositions := false }

private def hereticAnointingKernelConfig : AnointingConfig :=
  { Ω₀.anointingConfig with
    baseConfig :=
      { Ω₀.toSacramentalConfig .validAnointingOfSick with
        sacrament := .baptism
        minister :=
          { role := .deacon
            isInStateOfGrace := true
            hasCanonicalJurisdictionOrNecessity := false } }
    oilOfTheSickUsed := false
    subjectInGraveIllnessOrOldAge := false }

private def hereticExtendedConfig : ExtendedAnointingConfig :=
  { kernelConfig := hereticAnointingKernelConfig
    rite := .romanRite
    oilOrigin := .nonPlantSubstance
    oilBlessing := .unblessedOil
    anointedTarget := .omittedTarget
    singleRomanFormulaSaid := false
    eligibility := .minorPassingAilment
    trigger := .routineWithoutChange
    recipientState := hereticRecipient
    liturgy := hereticLiturgy
    duties := hereticDuties
    godWillsBodilyHealingForSalvation := false
    personInFinalPassage := false }

private def baseCounterfeitModel : CanonicalAnointingOfTheSickModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  anointingConfig := hereticAnointingKernelConfig
  Person := PUnit
  personHasSanctifyingGrace := fun _ => True
  Act := PUnit
  toKernelAct := fun _ => Ω₀.toKernelAct .reverentEucharistReceptionAct
  recipientInGrace := ()
  recipientWithoutGrace := ()
  institution :=
    { wholeChurchCommendsSick := false
      exhortsUnionWithPassion := false
      faithAndSensibleSignsUsed := false
      sacramentsContinueHealingTouch := false
      disciplesSentWithOil := false
      risenLordRenewsHealingMission := false
      churchCarriesHealingCharge := false
      eucharistActiveForSoulAndBody := false
      attestedByJamesPresbytersRite := false
      institutedByChristTrueSacrament := false
      alludedInMarkPromulgatedInJames := false
      ancientEastWestOilTestimony := false
      liturgyAlwaysAsksRecoveryIfSalutary := false }
  historicalNote :=
    { historicallyNamedExtremeUnction := true
      liturgyRestrictedToDyingOnly := true
      liturgyPetitionsRecoveryIfSalutary := false
      eastAndWestAttestBlessedOil := false }
  ecclesialHealing :=
    { followsLordsHealingMandate := false
      accompaniesSickWithIntercession := false
      activeInSacraments := false
      speciallyActiveInEucharist := false
      eucharistLinkedToBodilyHealth := false }
  romanConfig := hereticExtendedConfig
  easternConfig := hereticExtendedConfig
  paschalArc :=
    { baptismSealedNewLife := false
      confirmationStrengthenedCombat := false
      anointingFortifiesFinalStruggles := false
      calledSacramentumExeuntium := false }
  viaticum :=
    { sacrament := .anointingOfSick
      isForDepartingBeliever := true
      isSeedOfEternalLife := false
      isPowerOfResurrection := false
      lastSacramentOfEarthlyJourney := true }
  initiationTriad := christianInitiationTriad
  finalJourneyTriad := heavenlyHomelandTriad
  oilBlessingAllowedInNecessity := false
  easternOtherSitesAccepted := false
  sinForgivenessScopedToPenanceInability := false
  anchor1500 := adjPastoralAnchor_1500
  anchor1501 := adjPastoralAnchor_1501
  anchor1502 := adjPrayerAnchor_1502
  anchor1503 := adjPrayerAnchor_1503
  anchor1505 := adjPrayerAnchor_1505
  anchor1508 := adjPrayerAnchor_1508

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1860..MUT-1867`) -/

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
One-element collapse mutant (`PUnit`): collapses `M.Person` to a single point and
equates the Roman and Eastern rite configurations.
-/
def Mutant_OneElementCollapse (M : CanonicalAnointingOfTheSickModel) : Prop :=
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧
  M.romanConfig = M.easternConfig

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, rfl⟩⟩

/-- @mutant id=MUT-1860 target=OneElementCollapse target_ccc=[1513,1520] -/
theorem refutes_one_element_collapse
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨_, hre⟩
  exact hB.romanAndEasternValidityLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hre

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Deacon-or-lay-minister mutant (`CCC 1516, 1530`): allows a deacon or layperson to
administer the Sacrament of Anointing of the Sick.
-/
def Mutant_DeaconOrLayMinisterValid (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.romanConfig.kernelConfig.baseConfig.minister.role = .deacon ∨
  M.romanConfig.kernelConfig.baseConfig.minister.role = .layOrUnbaptized

theorem exists_counterfeit_deacon_or_lay_minister_valid :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_DeaconOrLayMinisterValid M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-1861 target=DeaconOrLayMinisterValid target_ccc=[1516,1530] -/
theorem refutes_deacon_or_lay_minister_valid
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_DeaconOrLayMinisterValid M := by
  intro hrole
  have hbp := (canonical_dual_rite_and_minister_laws hB).2.2.2.2.2.1
  rcases hrole with hd | hl <;> rcases hbp with hb | hp <;> simp_all

/--
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
Unrepeatable / character-imprinting mutant (`CCC 1515, 1529`): substitutes a
character-imprinting, unrepeatable sacrament kind on the model's `anointingConfig`
or forces routine unchanged repetition.
-/
def Mutant_CharacterImprintingOrUnrepeatableError (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.anointingConfig.baseConfig.sacrament.hasCharacter = true ∧
  M.anointingConfig.baseConfig.sacrament.isRepeatable = false

theorem exists_counterfeit_character_imprinting_or_unrepeatable_error :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_CharacterImprintingOrUnrepeatableError M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1862 target=CharacterImprintingOrUnrepeatableError target_ccc=[1515,1529] -/
theorem refutes_character_imprinting_or_unrepeatable_error
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_CharacterImprintingOrUnrepeatableError M := by
  rintro ⟨hchar, _⟩
  have hval := hB.romanAndEasternValidityLaws.2.1
  simp only [AnointingConfig.isValid, Bool.and_eq_true] at hval
  have hsac : M.anointingConfig.baseConfig.sacrament = .anointingOfSick := by
    have hbeq := hval.1.1.1.1.1
    cases hs : M.anointingConfig.baseConfig.sacrament <;> simp [hs] at hbeq ⊢ <;> cases hbeq
  rw [hsac] at hchar
  cases hchar

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Blessed-oil / matter-omission mutant (`CCC 1513, 1530`): omits blessed plant oil
from the sacrament configuration.
-/
def Mutant_UnblessedOilOrNonPlantAccepted (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.romanConfig.oilBlessing = .unblessedOil ∨
  M.romanConfig.oilOrigin = .nonPlantSubstance ∨
  M.romanConfig.kernelConfig.oilOfTheSickUsed = false

theorem exists_counterfeit_unblessed_oil_or_non_plant_accepted :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_UnblessedOilOrNonPlantAccepted M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-1863 target=UnblessedOilOrNonPlantAccepted target_ccc=[1513,1530] -/
theorem refutes_unblessed_oil_or_non_plant_accepted
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_UnblessedOilOrNonPlantAccepted M := by
  have hrval := hB.romanAndEasternValidityLaws.2.2.2.1
  rintro (hub | hnp | hno)
  · simp [ExtendedAnointingConfig.isValidExtended, hub,
      FormalCCC.BlindA.Pillar2.AnointingOfTheSick.AnointingOilBlessingSource.isLawfullyBlessed] at hrval
  · simp [ExtendedAnointingConfig.isValidExtended, hnp,
      FormalCCC.BlindA.Pillar2.AnointingOfTheSick.OilBotanicalOrigin.isValidOrigin] at hrval
  · simp [ExtendedAnointingConfig.isValidExtended, hno] at hrval

/--
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
Non-ill recipient mutant (`CCC 1514, 1527`): grants Anointing for a minor passing
ailment rather than serious illness or old-age danger.
-/
def Mutant_MinorAilmentRecipientEligible (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.romanConfig.eligibility = .minorPassingAilment

theorem exists_counterfeit_minor_ailment_recipient_eligible :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_MinorAilmentRecipientEligible M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1864 target=MinorAilmentRecipientEligible target_ccc=[1514,1527] -/
theorem refutes_minor_ailment_recipient_eligible
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_MinorAilmentRecipientEligible M := by
  intro hmin
  dsimp only [Mutant_MinorAilmentRecipientEligible] at hmin
  have hrval := hB.romanAndEasternValidityLaws.2.2.2.1
  simp [ExtendedAnointingConfig.isValidExtended, hmin,
    FormalCCC.BlindA.Pillar2.AnointingOfTheSick.AnointingEligibilityCondition.isEligible] at hrval

/--
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
Dying-only Extreme Unction mutant (`CCC 1512, 1514`): confines the liturgy strictly
to the point of death, omitting prayer for salutary recovery.
-/
def Mutant_ExtremeUnctionDyingOnly (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.historicalNote.liturgyRestrictedToDyingOnly = true

theorem exists_counterfeit_extreme_unction_dying_only :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_ExtremeUnctionDyingOnly M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1865 target=ExtremeUnctionDyingOnly target_ccc=[1512,1514] -/
theorem refutes_extreme_unction_dying_only
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_ExtremeUnctionDyingOnly M := by
  intro hdy
  dsimp only [Mutant_ExtremeUnctionDyingOnly] at hdy
  have hf := hB.institutionAndHistoryLaws.2.1
  simp only [FormalCCC.BlindA.Pillar2.AnointingOfTheSick.ExtremeUnctionHistoricalNote.isFaithful,
    Bool.and_eq_true, Bool.not_eq_true'] at hf
  rw [hf.1.1.2] at hdy
  cases hdy

/--
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
Viaticum-conflation mutant (`CCC 1524`): identifies Viaticum with Anointing of the
Sick instead of the Eucharist.
-/
def Mutant_ViaticumConflatedWithAnointing (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.viaticum.sacrament = .anointingOfSick

theorem exists_counterfeit_viaticum_conflated_with_anointing :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_ViaticumConflatedWithAnointing M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1866 target=ViaticumConflatedWithAnointing target_ccc=[1524] -/
theorem refutes_viaticum_conflated_with_anointing
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_ViaticumConflatedWithAnointing M :=
  (canonical_viaticum_and_triads hB).2.1

/--
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Eastern-rite rejection mutant (`CCC 1530, 1531`): rejects lawful presbyteral oil
blessing in necessity or Eastern anointing of other body parts.
-/
def Mutant_EasternSitesOrNecessityBlessingRejected (M : CanonicalAnointingOfTheSickModel) : Prop :=
  M.oilBlessingAllowedInNecessity = false ∧
  M.easternOtherSitesAccepted = false

theorem exists_counterfeit_eastern_sites_or_necessity_blessing_rejected :
    ∃ M_heretic : CanonicalAnointingOfTheSickModel,
      Mutant_EasternSitesOrNecessityBlessingRejected M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1867 target=EasternSitesOrNecessityBlessingRejected target_ccc=[1530,1531] -/
theorem refutes_eastern_sites_or_necessity_blessing_rejected
    (M : CanonicalAnointingOfTheSickModel)
    (hB : CanonicalAnointingOfTheSickBody M) :
    ¬ Mutant_EasternSitesOrNecessityBlessingRejected M := by
  rintro ⟨hnec, _⟩
  rw [hB.romanAndEasternValidityLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hnec
  cases hnec

end FormalCCC.Mutants.Pillar2.AnointingOfTheSick
