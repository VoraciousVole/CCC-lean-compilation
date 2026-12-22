import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.Matrimony

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_13_Matrimony`
(`CCC 1601..1666`, reserved IDs `MUT-1900..MUT-1919`).

Every mutant `Mutant_<Name> (M : CanonicalMatrimonyModel)` satisfies the upfront
**counterfeit-satisfiability contract**:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalMatrimonyModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalMatrimonyBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalMatrimonyModel) (hB : CanonicalMatrimonyBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the heresy.

Mutants covered (`10` substantive mutants):
- `MUT-1900`: `OneElementCollapse` (`CCC 1623, 1625, 1650`)
- `MUT-1901`: `CoercedOrMissingConsentValid` (`CCC 1626, 1628`)
- `MUT-1902`: `DissolutionOfRatifiedConsummated` (`CCC 1640`)
- `MUT-1903`: `EasternValidWithoutPriestlyBlessing` (`CCC 1623`)
- `MUT-1904`: `DisparityOfCultSacramentalWithoutDispensation` (`CCC 1635`)
- `MUT-1905`: `PolygamyMoral` (`CCC 1645`)
- `MUT-1906`: `TribunalClaimsDissolutionOfValid` (`CCC 1629`)
- `MUT-1907`: `MatrimonyImprintsCharacter` (`CCC 1638`)
- `MUT-1908`: `RelationalDisorderFromCreatedNature` (`CCC 1607`)
- `MUT-1909`: `UndisposedSpouseOpenToFruitful` (`CCC 1622, 1650`)
-/

namespace FormalCCC.Mutants.Pillar2.Matrimony

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.Matrimony

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Counterfeit `SpousalPersonState` used solely inside the base heretic model. -/
private def counterfeitSpouse : SpousalPersonState :=
  { sex := .man
    isCatholic := true
    isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := false
    freeFromNaturalImpediment := true
    freeFromEcclesialImpediment := true
    inValidLivingBond := true
    civillyRemarriedWhileBound := true }

/-- Counterfeit `SpousalConsent` flagged valid despite lacking consent. -/
private def counterfeitValidConsent : SpousalConsent :=
  { partyA := counterfeitSpouse
    partyB := { counterfeitSpouse with sex := .woman }
    freedomA := Ω₀.freedom
    freedomB := Ω₀.freedom
    consentExchanged := true
    mutualSelfGift := true
    graveExternalFearAbsent := true
    substitutedByExternalPower := false }

/-- Counterfeit good `MoralAct` used to populate heretic moral-act slots. -/
private def counterfeitGoodAct : MoralAct :=
  Ω₀.toKernelAct .faithfulMaritalConsentAct

/-- Base unconstrained `CanonicalMatrimonyModel` on `PUnit` carriers. -/
private def baseCounterfeitModel : CanonicalMatrimonyModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  humanNature := Ω₀.humanNature
  privatio := Ω₀.privatio
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  grace := Ω₀.grace
  freedom := Ω₀.freedom
  matrimonialCovenant := Ω₀.matrimonialCovenant
  exemplarSacramentalCfg := Ω₀.toSacramentalConfig .validSacramentalMatrimony
  exemplarNaturalCfg := Ω₀.toSacramentalConfig .validNaturalMatrimony
  exemplarInvalidNoConsentCfg := Ω₀.toSacramentalConfig .invalidMatrimonyNoConsent
  Person := PUnit
  personIsBaptized := fun _ => True
  personHasBaptismalCharacter := fun _ => True
  personHasSanctifyingGrace := fun _ => False
  personInValidLivingBond := fun _ => True
  personOpenToFruitfulReception := fun _ => True
  disposedSpouseSample := ()
  undisposedSpouseSample := ()
  unbaptizedPartnerSample := ()
  Act := PUnit
  toKernelAct := fun _ => counterfeitGoodAct
  faithfulMaritalConsentAct := ()
  divorceValidBondAct := counterfeitGoodAct
  coercedConversionAct := counterfeitGoodAct
  polygamyAct := counterfeitGoodAct
  provisionalUnionAct := counterfeitGoodAct
  remarriageWhileBoundAct := counterfeitGoodAct
  remarriageInvincibleIgnoranceAct := counterfeitGoodAct
  refusalOfFertilityAct := counterfeitGoodAct
  physicalSeparationOnlyAct := counterfeitGoodAct
  MarriageInstance := PUnit
  sampleLatinInstance := ()
  sampleEasternInstance := ()
  instanceTradition := fun _ => .latinRite
  creationOrder := FormalCCC.BlindA.Pillar2.Matrimony.canonicalCreationOrder
  underSin :=
    { disorderOrigin := .createdNatureItself
      discordThreatensUnion := true
      dominationAndLustDistortAttraction := true
      childbearingAndWorkBurdened := true
      creationOrderPersistsThoughWounded := false
      graceRefusedByGod := true
      graceRequiredForOriginalUnion := false }
  marriageInTheLord :=
    { covenant := Ω₀.matrimonialCovenant
      israelCovenantPreparedIncarnation := true
      canaConfirmsGoodnessAndPresence := true
      graceIsFruitOfCross := true
      restoresOriginalOrder := true
      signifiesChristAndChurchUnion := true
      baptismAsNuptialBathPrecedes := true
      communicatesSacramentalGrace := true }
  divorceNormLayer := .mosaicConcessionHardnessOfHeart
  vocationComplementarity :=
    { marriageFromLord := true
      virginityFromLord := true
      marriageIsTrueGood := false
      virginityHigherSign := true
      mutualEsteemPreserved := false }
  liturgicalCelebration :=
    { tradition := .latinRite
      celebratedDuringMass := false
      bothPartiesCatholic := true
      connectedToPaschalMystery := true
      sealsConsentInEucharisticOffering := true
      spousesPreparedViaPenance := false
      validCelebration := true
      worthyCelebration := false
      fruitfulCelebration := false }
  latinMinisterNoBlessing :=
    { tradition := .latinRite
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := false
      priestlyBlessingConferred := false }
  easternMinisterNoBlessing :=
    { tradition := .latinRite
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := true
      priestlyBlessingConferred := false }
  easternMinisterDeaconOnly :=
    { tradition := .latinRite
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := false
      priestlyBlessingConferred := false }
  easternMinisterWithBlessing :=
    { tradition := .easternChurches
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := true
      priestlyBlessingConferred := false }
  epiclesis :=
    { prayerOfBlessingInvoked := false
      epiclesisInvoked := false
      holySpiritAsSealOfCovenant := false
      sourceOfRenewedFidelity := false }
  validConsentSample := counterfeitValidConsent
  missingConsentSample := counterfeitValidConsent
  coercedConsentSample := counterfeitValidConsent
  fearConsentSample := counterfeitValidConsent
  substitutedConsentSample := counterfeitValidConsent
  sameSexConsentSample := counterfeitValidConsent
  tribunalProcess :=
    { competentTribunalExamined := true
      priorDefectProven := false
      determination := .validMarriageDissolved
      priorNaturalObligationsDischarged := false
      partiesFreeToMarry := true }
  tribunalUnifiedOutcome := .validMarriageDissolved
  civilDivorceStandingOutcome := .validMarriageDissolved
  ecclesiasticalForm :=
    { ministerReceivesInChurchName := false
      churchBlessingGiven := false
      witnessesPresent := false
      celebratedInPublicLiturgy := false
      establishesEcclesialRightsDuties := false
      ensuresCertaintyOfState := false
      protectsPublicConsentFidelity := false }
  marriagePreparation :=
    { familyExampleAndTeaching := false
      pastorAndCommunitySupport := false
      timelyFormationInDignityAndChastity := false
      preparesFreeResponsibleConsent := false }
  mixedNoPermissionCase :=
    { unionKind := .mixedMarriage
      expressPermissionGranted := false
      expressDispensationGranted := false
      endsAndPropertiesNotExcluded := true
      catholicPreservesOwnFaith := true
      catholicEducatesChildrenInChurch := true
      obligationsDisclosedToOtherParty := true
      baseConsentValid := true }
  mixedWithPermissionCase :=
    { unionKind := .mixedMarriage
      expressPermissionGranted := false
      expressDispensationGranted := false
      endsAndPropertiesNotExcluded := false
      catholicPreservesOwnFaith := false
      catholicEducatesChildrenInChurch := false
      obligationsDisclosedToOtherParty := false
      baseConsentValid := false }
  disparityNoDispensationCase :=
    { unionKind := .bothCatholic
      expressPermissionGranted := false
      expressDispensationGranted := false
      endsAndPropertiesNotExcluded := true
      catholicPreservesOwnFaith := true
      catholicEducatesChildrenInChurch := true
      obligationsDisclosedToOtherParty := true
      baseConsentValid := true }
  disparityWithDispensationCase :=
    { unionKind := .disparityOfCult
      expressPermissionGranted := false
      expressDispensationGranted := false
      endsAndPropertiesNotExcluded := false
      catholicPreservesOwnFaith := false
      catholicEducatesChildrenInChurch := false
      obligationsDisclosedToOtherParty := false
      baseConsentValid := false }
  disparityKernelCovenant := Ω₀.matrimonialCovenant
  crossConfessionalTension :=
    { confessionalDifferenceInsurmountable := true
      requiresParticularPastoralCare := false
      disparityIncreasesRisk := false
      childEducationRequiresDiscernment := false
      guardAgainstReligiousIndifference := false }
  bondEffect :=
    { covenant := Ω₀.matrimonialCovenant
      perpetualAndExclusive := true
      sealedByGod := true
      integratedIntoDivineCovenant := true
      churchCanDissolveRatifiedConsummated := true
      imprintsSacramentalCharacter := true
      repeatableAfterDeathOfSpouse := false }
  graceEffect :=
    { gift := Ω₀.grace
      christIsSource := false
      perfectsConjugalLove := false
      strengthensIndissolubleUnity := false
      aidsHolinessAndChildEducation := false
      sustainsCrossesAndForgiveness := false
      foretasteOfLambFeast := false }
  bondFruitfulWhenInGrace := fun _ _ => True
  conjugalLove :=
    { integratesWholePerson := false
      unityMonogamous := false
      equalPersonalDignity := false
      inviolableFidelity := false
      indissolubleCommunity := false
      opennessToFertility := false
      rootedInDivineFidelity := false
      sustainedByCommunitySupport := false }
  physicalSeparation :=
    { livingTogetherImpossible := true
      physicallySeparated := true
      validBondRemainsIntact := false
      freeToContractNewUnion := true
      reconciliationPreferredIfPossible := false
      communitySupportsFidelity := false }
  divorcedRemarried :=
    { spouse := counterfeitSpouse
      firstMarriageValid := true
      newCivilUnionRecognizedValid := true
      objectivelyContravenesGodLaw := false
      separatedFromChurch := true
      mayReceiveEucharisticCommunion := true
      mayExerciseCertainEcclesialOffices := true
      repentedViolation := false
      committedToCompleteContinence := false
      absolutionMayBeGranted := true
      encouragedToWordMassPrayerCharity := false }
  irregularSituation :=
    { firstMarriageValid := true
      physicalSeparationPracticallyNecessary := false
      contractedCivilRemarriage := true
      repentedAndCommittedToContinence := true
      separatedFromChurch := true
      encouragedToHearWordAttendMassPray := false
      encouragedToEducateChildrenInFaith := false }
  fecundityDuty :=
    { orderedToProcreation := false
      orderedToEducation := false
      parentsAreFirstEducators := false
      servesLifeMoralAndSpiritual := false
      cooperatesWithCreatorLove := false }
  moralNorms :=
    { jesusTeachesOriginalIndissolubility := false
      mosesDivorceWasConcessionToHardness := false
      mixedAndDisparityRequireCircumspection := false
      disunityCreatesTensionOverFaithAndChildren := false
      believingSpouseSanctifiesThroughWitness := false
      conjugalLoveInvolvesTotality := false
      unityExcludesPolygamy := false
      equalPersonalDignityOfSpouses := false
      fidelityIsDefinitiveNotProvisional := false
      groundedInDivineCovenantFidelity := false
      opennessToProcreationAndEducation := false
      parentsAreFirstEducators := false }
  nonCharacterFlag := true
  repeatableAfterDeathFlag := false
  churchCanDissolveFlag := true

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1900..MUT-1909`) -/

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
One-element collapse mutant: collapses `MarriageInstance`, `Person`, and `Act`
to single-point carriers.
-/
def Mutant_OneElementCollapse (M : CanonicalMatrimonyModel) : Prop :=
  (∀ i₁ i₂ : M.MarriageInstance, i₁ = i₂) ∧
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧
  (∀ a₁ a₂ : M.Act, a₁ = a₂)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalMatrimonyModel, Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-1900 target=OneElementCollapse target_ccc=[1623,1625,1650] -/
theorem refutes_one_element_collapse
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hi, _, _⟩
  exact hB.distinctTraditionInstances (hi M.sampleLatinInstance M.sampleEasternInstance)

/--
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Consent-defect mutant (`CCC 1626, 1628`): claims a marriage lacking consent or
entered under coercion is still valid.
-/
def Mutant_CoercedOrMissingConsentValid (M : CanonicalMatrimonyModel) : Prop :=
  M.missingConsentSample.isValid = true ∨ M.coercedConsentSample.isValid = true

theorem exists_counterfeit_coerced_or_missing_consent_valid :
    ∃ M_heretic : CanonicalMatrimonyModel, Mutant_CoercedOrMissingConsentValid M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-1901 target=CoercedOrMissingConsentValid target_ccc=[1626,1628] -/
theorem refutes_coerced_or_missing_consent_valid
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_CoercedOrMissingConsentValid M := by
  rintro (hm | hc)
  · rw [hB.missingConsentInvalid] at hm; cases hm
  · rw [hB.coercedConsentInvalid] at hc; cases hc

/--
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Dissolution mutant (`CCC 1640`): claims the Church can dissolve a ratified and
consummated sacramental marriage bond.
-/
def Mutant_DissolutionOfRatifiedConsummated (M : CanonicalMatrimonyModel) : Prop :=
  M.churchCanDissolveFlag = true

theorem exists_counterfeit_dissolution_of_ratified_consummated :
    ∃ M_heretic : CanonicalMatrimonyModel,
      Mutant_DissolutionOfRatifiedConsummated M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1902 target=DissolutionOfRatifiedConsummated target_ccc=[1640] -/
theorem refutes_dissolution_of_ratified_consummated
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_DissolutionOfRatifiedConsummated M := by
  intro ht
  dsimp only [Mutant_DissolutionOfRatifiedConsummated] at ht
  rw [hB.churchCannotDissolve] at ht
  cases ht

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Eastern-minister mutant (`CCC 1623`): treats the Eastern no-blessing profile as
ministerially valid, collapsing Eastern validity into the Latin rule.
-/
def Mutant_EasternValidWithoutPriestlyBlessing (M : CanonicalMatrimonyModel) : Prop :=
  M.easternMinisterNoBlessing.priestlyBlessingConferred = false ∧
  M.easternMinisterNoBlessing.isValidMinisterialConferral = true

theorem exists_counterfeit_eastern_valid_without_priestly_blessing :
    ∃ M_heretic : CanonicalMatrimonyModel,
      Mutant_EasternValidWithoutPriestlyBlessing M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1903 target=EasternValidWithoutPriestlyBlessing target_ccc=[1623] -/
theorem refutes_eastern_valid_without_priestly_blessing
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_EasternValidWithoutPriestlyBlessing M := by
  rintro ⟨_, hv⟩
  rw [hB.easternNoBlessInvalid] at hv
  cases hv

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Disparity-of-cult mutant (`CCC 1635`): treats an undispensed disparity-of-cult
union as both valid and sacramental.
-/
def Mutant_DisparityOfCultSacramentalWithoutDispensation
    (M : CanonicalMatrimonyModel) : Prop :=
  M.disparityNoDispensationCase.isValid = true ∧
  M.disparityKernelCovenant.isSacramentalMarriage = true

theorem exists_counterfeit_disparity_of_cult_sacramental_without_dispensation :
    ∃ M_heretic : CanonicalMatrimonyModel,
      Mutant_DisparityOfCultSacramentalWithoutDispensation M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1904 target=DisparityOfCultSacramentalWithoutDispensation target_ccc=[1635] -/
theorem refutes_disparity_of_cult_sacramental_without_dispensation
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_DisparityOfCultSacramentalWithoutDispensation M := by
  rintro ⟨hv, _⟩
  rw [hB.disparityNoDispInvalid] at hv
  cases hv

/--
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
Polygamy-moral mutant (`CCC 1645`): evaluates polygamy as objectively morally good.
-/
def Mutant_PolygamyMoral (M : CanonicalMatrimonyModel) : Prop :=
  M.polygamyAct.evaluateObjective = .morallyGood

theorem exists_counterfeit_polygamy_moral :
    ∃ M_heretic : CanonicalMatrimonyModel, Mutant_PolygamyMoral M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1905 target=PolygamyMoral target_ccc=[1645] -/
theorem refutes_polygamy_moral
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_PolygamyMoral M := by
  intro hg
  dsimp only [Mutant_PolygamyMoral] at hg
  rw [hB.polygamyActEvil] at hg
  cases hg

/--
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
Tribunal-dissolution mutant (`CCC 1629`): claims the tribunal outcome dissolves
a previously valid marriage instead of declaring nullity.
-/
def Mutant_TribunalClaimsDissolutionOfValid (M : CanonicalMatrimonyModel) : Prop :=
  M.tribunalUnifiedOutcome = .validMarriageDissolved

theorem exists_counterfeit_tribunal_claims_dissolution_of_valid :
    ∃ M_heretic : CanonicalMatrimonyModel,
      Mutant_TribunalClaimsDissolutionOfValid M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1906 target=TribunalClaimsDissolutionOfValid target_ccc=[1629] -/
theorem refutes_tribunal_claims_dissolution_of_valid
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_TribunalClaimsDissolutionOfValid M := by
  intro hd
  dsimp only [Mutant_TribunalClaimsDissolutionOfValid] at hd
  rw [hB.tribunalOutcomeNullity] at hd
  cases hd

/--
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
Character-conflation mutant (`CCC 1638`): falsely asserts Matrimony imprints an
indelible sacramental character alongside Baptism, Confirmation, and Holy Orders.
-/
def Mutant_MatrimonyImprintsCharacter (M : CanonicalMatrimonyModel) : Prop :=
  M.nonCharacterFlag = true

theorem exists_counterfeit_matrimony_imprints_character :
    ∃ M_heretic : CanonicalMatrimonyModel, Mutant_MatrimonyImprintsCharacter M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1907 target=MatrimonyImprintsCharacter target_ccc=[1638] -/
theorem refutes_matrimony_imprints_character
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_MatrimonyImprintsCharacter M := by
  intro ht
  dsimp only [Mutant_MatrimonyImprintsCharacter] at ht
  have hf := (adjudicated_non_character_yet_indissoluble_bond M hB).2.2.1
  rw [hf] at ht
  cases ht

/--
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
Nature-blaming mutant (`CCC 1607`): attributes marital discord and domination to
created human nature itself rather than primal sin.
-/
def Mutant_RelationalDisorderFromCreatedNature (M : CanonicalMatrimonyModel) : Prop :=
  M.underSin.disorderOrigin = .createdNatureItself

theorem exists_counterfeit_relational_disorder_from_created_nature :
    ∃ M_heretic : CanonicalMatrimonyModel,
      Mutant_RelationalDisorderFromCreatedNature M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1908 target=RelationalDisorderFromCreatedNature target_ccc=[1607] -/
theorem refutes_relational_disorder_from_created_nature
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_RelationalDisorderFromCreatedNature M :=
  (adjudicated_fall_disorder_not_nature M hB).1

/--
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
Fruitful-without-grace mutant (`CCC 1622, 1650`): asserts a baptized spouse who
lacks sanctifying grace remains open to fruitful sacramental reception.
-/
def Mutant_UndisposedSpouseOpenToFruitful (M : CanonicalMatrimonyModel) : Prop :=
  M.personOpenToFruitfulReception M.undisposedSpouseSample

theorem exists_counterfeit_undisposed_spouse_open_to_fruitful :
    ∃ M_heretic : CanonicalMatrimonyModel, Mutant_UndisposedSpouseOpenToFruitful M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1909 target=UndisposedSpouseOpenToFruitful target_ccc=[1622,1650] -/
theorem refutes_undisposed_spouse_open_to_fruitful
    (M : CanonicalMatrimonyModel)
    (hB : CanonicalMatrimonyBody M) :
    ¬ Mutant_UndisposedSpouseOpenToFruitful M :=
  (adjudicated_grace_decoupled_and_irregular_status M hB).2.2.2.1

end FormalCCC.Mutants.Pillar2.Matrimony
