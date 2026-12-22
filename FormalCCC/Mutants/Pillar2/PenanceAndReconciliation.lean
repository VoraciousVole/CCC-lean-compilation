import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_10_PenanceAndReconciliation`
(`CCC 1420..1498`, reserved IDs `MUT-1840..MUT-1859`).

Every mutant `Mutant_<Name> (M : CanonicalPenanceAndReconciliationModel)` satisfies the
upfront counterfeit-satisfiability contract:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalPenanceAndReconciliationModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalPenanceAndReconciliationBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalPenanceAndReconciliationModel) (hB : CanonicalPenanceAndReconciliationBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the heresy.

Mutants covered (`10` substantive mutants):
- `MUT-1840`: `OneElementCollapse` (`CCC 1423, 1427, 1447, 1449, 1472, 1475, 1482`)
- `MUT-1841`: `NoFacultyOutsideDangerValid` (`CCC 1461, 1463`)
- `MUT-1842`: `SealBreachPermitted` (`CCC 1467`)
- `MUT-1843`: `FeastCrowdGraveNecessity` (`CCC 1483`)
- `MUT-1844`: `AttritionAloneRemitsMortalSin` (`CCC 1453`)
- `MUT-1845`: `NovatianismDeniesAbsolution` (`CCC 1441, 1446`)
- `MUT-1846`: `MortalSinErasesBaptismalCharacter` (`CCC 1446, 1468`)
- `MUT-1847`: `IndulgenceAppliesToHeavenly` (`CCC 1479`)
- `MUT-1848`: `MaterialOrExhaustibleTreasury` (`CCC 1476`)
- `MUT-1849`: `GeneralAbsolutionAsOrdinaryWay` (`CCC 1484`)
-/

namespace FormalCCC.Mutants.Pillar2.PenanceAndReconciliation

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

private def hereticNoFacultyPenanceCfg : PenanceActConfig :=
  { Ω₀.penanceActConfig with
    baseConfig := Ω₀.toSacramentalConfig .invalidPenanceNoFacultyOutsideDanger
    hasCanonicalFaculty := false
    inDangerOfDeath := false
    sealDisclosurePermitted := true }

private def hereticSubjectState : PenanceSubjectState :=
  { isBaptized := true
    hasBaptismalCharacter := false
    hasSanctifyingGrace := false
    concupiscenceRemains := true
    hasConsciousMortalSin := true
    hasVenialSin := false
    inEcclesialCommunion := false
    hasEternalPunishmentDue := true
    hasTemporalPunishmentDue := true
    isExcommunicated := false
    hasAgeOfDiscretion := true
    inDangerOfDeath := false }

private def hereticTreasury : TreasuryOfTheChurch :=
  { isMaterialGoods := true
    christMeritsInfinite := false
    includesMarianMeritsAndPrayers := false
    includesSaintsGoodWorks := false
    exhaustible := true }

private def baseCounterfeitModel : CanonicalPenanceAndReconciliationModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  grace := Ω₀.grace
  penanceActConfig := hereticNoFacultyPenanceCfg
  dangerOfDeathPenanceCfg := hereticNoFacultyPenanceCfg
  noFacultyPenanceCfg := hereticNoFacultyPenanceCfg
  exemplarOrdinaryCfg := Ω₀.toSacramentalConfig .validPenanceAbsolution
  exemplarDangerOfDeathCfg := Ω₀.toSacramentalConfig .validPenanceDangerOfDeath
  exemplarNoFacultyCfg := Ω₀.toSacramentalConfig .invalidPenanceNoFacultyOutsideDanger
  Person := PUnit
  personIsBaptized := fun _ => True
  personHasBaptismalCharacter := fun _ => False
  personHasSanctifyingGrace := fun _ => True
  unbaptizedSample := ()
  baptizedInGraceSample := ()
  baptizedMortalSinSample := ()
  reconciledSample := ()
  Act := PUnit
  toKernelAct := fun _ => Ω₀.toKernelAct .reverentEucharistReceptionAct
  sealBreachAct := ()
  unworthyCommunionAct := ()
  reverentReceptionAct := ()
  hollowExternalPenanceMoralAct := Ω₀.toKernelAct .reverentEucharistReceptionAct
  deliberateWithholdingMoralAct := Ω₀.toKernelAct .reverentEucharistReceptionAct
  refuseRestitutionMoralAct := Ω₀.toKernelAct .reverentEucharistReceptionAct
  sincereConfessionMoralAct := Ω₀.toKernelAct .reverentEucharistReceptionAct
  sealBreachIgnoranceMoralAct := Ω₀.toKernelAct .reverentEucharistReceptionAct
  PunishmentCarrier := PUnit
  CelebrationCarrier := PUnit
  TitleCarrier := PUnit
  ConversionCarrier := PUnit
  DisciplineCarrier := PUnit
  FormulaCarrier := PUnit
  StateCarrier := PUnit
  eternalPunishmentSample := ()
  temporalPunishmentSample := ()
  individualFormSample := ()
  generalFormSample := ()
  titleConversionSample := ()
  titleReconciliationSample := ()
  firstConversionSample := ()
  secondConversionSample := ()
  ancientDisciplineSample := ()
  privateDisciplineSample := ()
  latinFormulaSample := ()
  byzantineFormulaSample := ()
  pilgrimStateSample := ()
  purgatoryStateSample := ()
  heavenlyStateSample := ()
  healingEconomy :=
    { initiationConfersNewLife := false
      humanFrailtyPersists := false
      christHealsSoulAndBody := false
      churchContinuesHealingBySpirit := false
      twoHealingSacraments := []
      obtainsDivinePardon := false
      reconcilesWithChurch := false }
  postInitiation :=
    { washedAndSanctifiedByInitiation := false
      sinExcludedByVocation := false
      subjectStillProneToSin := false
      concupiscenceRemains := false
      ongoingStruggleWithGrace := false
      reciprocalForgivenessLinked := false }
  conversionProcess :=
    { order := .firstBaptismal
      hasInteriorConversion := false
      hasOutwardPenitentialWorks := false
      precedingDivineGrace := false
      spiritConvictsAndConsoles := false
      sorrowForPastSin := false
      firmResolutionNotToSin := false
      hopeInDivineMercy := false
      communitarianDimension := false }
  interiorForms :=
    { includesFastingForSelf := false
      includesPrayerForGod := false
      includesAlmsgivingForOthers := false
      dailyExpressions := [] }
  liturgicalSupport :=
    { nourishedByEucharist := false
      remediesDailyFaults := false
      preservesFromMortalSin := false
      observedInLentAndFridays := false }
  sinRupture :=
    { offendsGod := false
      damagesChurchCommunion := false
      requiresDivineForgiveness := false
      requiresEcclesialReconciliation := false }
  apostolicAuthority :=
    { onlyGodForgivesProperly := true
      christDelegatesToApostles := false
      powerOfBindingAndLoosing := false
      churchSignAndInstrument := false
      reintegratesIntoCommunity := false
      ecclesialInseparableFromDivine := false }
  secondPlank :=
    { institutedForSinfulMembers := false
      addressesPostBaptismalGraveSin := false
      offersRecoveryOfJustification := false
      distinctFromBaptism := false }
  fundamentalStructure :=
    { discipline := .ancientPublicOrder
      penitentActsIncluded := false
      churchMediatingActionIncluded := false
      restoresEcclesialCommunion := false }
  absolutionFormula :=
    { formulaKind := .latinIndicative
      namesFatherAsMercySource := false
      citesPaschalReconciliation := false
      invokesHolySpirit := false
      mentionsChurchMinistry := false
      speaksAbsolutionInTrinity := false }
  contritionPerfectNoAbs :=
    { kind := .perfectContrition
      inspiredByFaithAndGrace := true
      firmVowToConfessSoon := false
      sacramentalAbsolutionReceived := true }
  contritionAttritionNoAbs :=
    { kind := .imperfectAttrition
      inspiredByFaithAndGrace := true
      firmVowToConfessSoon := true
      sacramentalAbsolutionReceived := true }
  contritionAttritionWithAbs :=
    { kind := .imperfectAttrition
      inspiredByFaithAndGrace := false
      firmVowToConfessSoon := false
      sacramentalAbsolutionReceived := false }
  confessionIntegrity :=
    { diligentExaminationMade := false
      guidedByWordAndDecalogue := false
      allRememberedMortalSinsDeclared := false
      knowinglyWithheldMortalSin := true
      acts := Ω₀.penanceActConfig.penitentActs }
  confessionPrecepts :=
    { subject := hereticSubjectState
      confessedGraveSinsThisYear := false
      hasGraveReasonForCommunion := false
      noPossibilityToConfess := false
      venialConfessionStrictlyRequired := true
      venialConfessionStronglyRecommended := false }
  childBeforeFirstCommunionCleared := false
  satisfactionOrder :=
    { justiceRepairToNeighborPossible := true
      justiceRepairIntended := false
      penanceFitsPersonalCondition := false
      penanceProportionalToSinGravity := false
      efficacyRootedInChrist := false
      seeksSpiritualHealth := false }
  absolutionCaseOrdinary :=
    { config := hereticNoFacultyPenanceCfg
      involvesReservedExcommunication := true
      grantedByPopeOrLocalBishopOrDelegate := false }
  absolutionCaseDanger :=
    { config := hereticNoFacultyPenanceCfg
      involvesReservedExcommunication := true
      grantedByPopeOrLocalBishopOrDelegate := false }
  absolutionCaseReservedBlocked :=
    { config := hereticNoFacultyPenanceCfg
      involvesReservedExcommunication := true
      grantedByPopeOrLocalBishopOrDelegate := true }
  ordinaryAuthorityGrade := .uncommissionedPriest
  reservedCensureStatus := .noCensure
  confessorDuties :=
    { makesSelfAvailable := false
      actsAsGoodShepherdAndSamaritan := false
      actsAsMercifulFatherAndJustJudge := false
      servantNotMasterOfForgiveness := false
      faithfulToMagisterium := false
      praysAndDoesPenanceForPenitent := false }
  sealBreachPermitted := true
  subjectPreFall := hereticSubjectState
  subjectPostFall := hereticSubjectState
  subjectPostAbsolution := hereticSubjectState
  penanceEffects :=
    { reconciledWithGod := false
      graceRestored := false
      reconciledWithChurch := false
      eternalPunishmentRemitted := false
      temporalPunishmentPartiallyRemitted := false
      peaceOfConscience := false
      spiritualStrengthIncreased := false
      reconciledWithSelfAndBrethrenAndCreation := false
      anticipatesFinalJudgment := false }
  sinConsequence :=
    { graveSinDeprivesCommunion := false
      eternalPunishmentIsPrivation := false
      everySinCreatesDisorderedAttachment := false
      temporalPurificationEarthOrPurgatory := false
      notExternalVengeance := false
      ferventCharityCanPurifyCompletely := false }
  communionOfSaints :=
    { states := []
      unitedInChristAsOneBody := false
      perennialLinkOfCharity := false
      holinessOfOneProfitsOthers := false }
  treasury := hereticTreasury
  indulgenceLiving :=
    { scope := .partialRemission
      targetState := .heavenlyHomeland
      guiltAlreadyForgiven := false
      recipientDulyDisposed := false
      prescribedConditionsFulfilled := false
      appliedByChurchPower := false
      treasury := hereticTreasury }
  indulgenceDeparted :=
    { scope := .plenaryRemission
      targetState := .heavenlyHomeland
      guiltAlreadyForgiven := false
      recipientDulyDisposed := false
      prescribedConditionsFulfilled := false
      appliedByChurchPower := false
      treasury := hereticTreasury }
  indulgenceHeavenlyBlocked :=
    { scope := .plenaryRemission
      targetState := .pilgrimEarth
      guiltAlreadyForgiven := true
      recipientDulyDisposed := true
      prescribedConditionsFulfilled := true
      appliedByChurchPower := true
      treasury :=
        { isMaterialGoods := false
          christMeritsInfinite := true
          includesMarianMeritsAndPrayers := true
          includesSaintsGoodWorks := true
          exhaustible := false } }
  temporalPractice :=
    { eternalPunishmentAlreadyRemitted := false
      temporalPunishmentRemains := true
      patientAcceptanceOfTrials := false
      worksOfMercyAndCharity := false
      prayerAndPenance := false }
  ordinaryRite :=
    { greetingAndBlessing := false
      wordOfGodReading := false
      confessionOfSins := false
      penanceImposedAndAccepted := false
      priestAbsolution := false
      thanksgivingAndDismissal := false }
  byzantineFormula :=
    { kind := .latinIndicative
      isPrecativeInvocation := false
      invokesForgivenessInThisLifeAndNext := false }
  celebrationNature :=
    { form := .communalGeneralAbsolution
      isLiturgicalAction := false
      isEcclesialAndPublic := false }
  generalAbsolutionFeastBlocked :=
    { imminentDangerOfDeathNoTime := true
      insufficientConfessorsLongDeprivation := true
      largeFeastOrPilgrimageGatheringOnly := true
      bishopJudgedConditionsMet := true
      penitentIntendsLaterIndividualConfession := true }
  generalAbsolutionValidCase :=
    { imminentDangerOfDeathNoTime := false
      insufficientConfessorsLongDeprivation := false
      largeFeastOrPilgrimageGatheringOnly := true
      bishopJudgedConditionsMet := false
      penitentIntendsLaterIndividualConfession := false }
  ordinaryWayRule :=
    { form := .communalGeneralAbsolution
      physicalOrMoralImpossibility := false }
  healingIncludesBothSacraments := False
  baptismalCharacterPersistsUnderMortalSin := False
  ecclesialInseparableFromDivine := False
  temporalPurificationRemainsPossible := False
  feastCrowdAloneNotGraveNecessity := False
  individualConfessionSoleOrdinaryWay := False
  indulgencesRequireForgivenGuilt := False

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1840..MUT-1849`) -/

/--
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
One-element collapse mutant (`PUnit`): collapses every unconstrained carrier in
`CanonicalPenanceAndReconciliationModel` to a single point.
-/
def Mutant_OneElementCollapse (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  (∀ x y : M.PunishmentCarrier, x = y) ∧
  (∀ x y : M.CelebrationCarrier, x = y) ∧
  (∀ x y : M.TitleCarrier, x = y) ∧
  (∀ x y : M.ConversionCarrier, x = y) ∧
  (∀ x y : M.DisciplineCarrier, x = y) ∧
  (∀ x y : M.FormulaCarrier, x = y) ∧
  (∀ x y : M.StateCarrier, x = y) ∧
  (∀ x y : M.Person, x = y)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-1840 target=OneElementCollapse target_ccc=[1423,1472,1475,1482] -/
theorem refutes_one_element_collapse
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hpun, _, _, _, _, _, _, _⟩
  exact hB.punishmentsDistinct (hpun M.eternalPunishmentSample M.temporalPunishmentSample)

/--
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
Uncommissioned-priest mutant (`CCC 1461, 1463`): claims a priest without canonical
faculty may validly absolve outside danger of death.
-/
def Mutant_NoFacultyOutsideDangerValid (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.ordinaryAuthorityGrade = .uncommissionedPriest ∨
  (M.noFacultyPenanceCfg.hasCanonicalFaculty = false ∧
    M.noFacultyPenanceCfg.inDangerOfDeath = false ∧
    M.noFacultyPenanceCfg.isValidAbsolution = true)

theorem exists_counterfeit_no_faculty_outside_danger_valid :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_NoFacultyOutsideDangerValid M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-1841 target=NoFacultyOutsideDangerValid target_ccc=[1461,1463] -/
theorem refutes_no_faculty_outside_danger_valid
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_NoFacultyOutsideDangerValid M := by
  rintro (hgrade | ⟨hf, hd, hval⟩)
  · exact hB.ordinaryGradeValid hgrade
  · have hinv := penance_ordinary_requires_canonical_faculty M.noFacultyPenanceCfg hd hf
    rw [hinv] at hval
    cases hval

/--
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Seal-breach mutant (`CCC 1467`): permits breaking the sacramental seal of confession.
-/
def Mutant_SealBreachPermitted (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.sealBreachPermitted = true ∧
  (M.toKernelAct M.sealBreachAct).evaluateObjective = .morallyGood

theorem exists_counterfeit_seal_breach_permitted :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_SealBreachPermitted M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1842 target=SealBreachPermitted target_ccc=[1467] -/
theorem refutes_seal_breach_permitted
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_SealBreachPermitted M := by
  rintro ⟨hperm, _⟩
  rw [hB.sealDisclosureForbidden] at hperm
  cases hperm

/--
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
Feast-crowd mutant (`CCC 1483`): treats a large feast or pilgrimage crowd alone as
grave necessity justifying general absolution.
-/
def Mutant_FeastCrowdGraveNecessity (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.generalAbsolutionValidCase.largeFeastOrPilgrimageGatheringOnly = true ∧
  ¬ M.feastCrowdAloneNotGraveNecessity

theorem exists_counterfeit_feast_crowd_grave_necessity :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_FeastCrowdGraveNecessity M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, id⟩⟩

/-- @mutant id=MUT-1843 target=FeastCrowdGraveNecessity target_ccc=[1483] -/
theorem refutes_feast_crowd_grave_necessity
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_FeastCrowdGraveNecessity M := by
  rintro ⟨_, hnot⟩
  exact hnot hB.feastCrowdBlockedHolds

/--
@provenance ccc_id=1453 span=0..570 register=R3_DEONTIC
Attrition-alone mutant (`CCC 1453`): claims imperfect contrition (attrition) without
sacramental absolution suffices to remit mortal sin.
-/
def Mutant_AttritionAloneRemitsMortalSin (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.contritionAttritionNoAbs.kind = .imperfectAttrition ∧
  M.contritionAttritionNoAbs.remitsMortalSin = true

theorem exists_counterfeit_attrition_alone_remits_mortal_sin :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_AttritionAloneRemitsMortalSin M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1844 target=AttritionAloneRemitsMortalSin target_ccc=[1453] -/
theorem refutes_attrition_alone_remits_mortal_sin
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_AttritionAloneRemitsMortalSin M := by
  rintro ⟨_, hrem⟩
  have hno := (adjudicated_contrition_rules M hB).2.1
  rw [hno] at hrem
  cases hrem

/--
@provenance ccc_id=1441 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
Novatianism mutant (`CCC 1441, 1446`): denies that Christ delegated absolution power
or that the Church offers recovery of justification after post-baptismal grave sin.
-/
def Mutant_NovatianismDeniesAbsolution (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.apostolicAuthority.powerOfBindingAndLoosing = false ∧
  M.secondPlank.offersRecoveryOfJustification = false

theorem exists_counterfeit_novatianism_denies_absolution :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_NovatianismDeniesAbsolution M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1845 target=NovatianismDeniesAbsolution target_ccc=[1441,1446] -/
theorem refutes_novatianism_denies_absolution
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_NovatianismDeniesAbsolution M := by
  rintro ⟨_, hrec⟩
  have h := hB.secondPlankCanonical
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.SecondPlankInstitution.isCanonical,
    Bool.and_eq_true] at h
  rw [h.1.2] at hrec
  cases hrec

/--
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
Erased-character mutant (`CCC 1446, 1468`): asserts that post-baptismal mortal sin
destroys the indelible baptismal character.
-/
def Mutant_MortalSinErasesBaptismalCharacter (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  ¬ M.personHasBaptismalCharacter M.baptizedMortalSinSample ∧
  M.subjectPostFall.hasBaptismalCharacter = false

theorem exists_counterfeit_mortal_sin_erases_baptismal_character :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_MortalSinErasesBaptismalCharacter M_heretic :=
  ⟨baseCounterfeitModel, ⟨id, rfl⟩⟩

/-- @mutant id=MUT-1846 target=MortalSinErasesBaptismalCharacter target_ccc=[1446,1468] -/
theorem refutes_mortal_sin_erases_baptismal_character
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_MortalSinErasesBaptismalCharacter M := by
  rintro ⟨hnot, _⟩
  exact hnot hB.mortalSinKeepsBaptismBlocksGrace.2.1

/--
@provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL
Indulgence-in-heaven mutant (`CCC 1479`): treats the heavenly Church state as a valid
indulgence target alongside pilgrim earth.
-/
def Mutant_IndulgenceAppliesToHeavenly (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.indulgenceLiving.targetState = .heavenlyHomeland

theorem exists_counterfeit_indulgence_applies_to_heavenly :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_IndulgenceAppliesToHeavenly M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1847 target=IndulgenceAppliesToHeavenly target_ccc=[1479] -/
theorem refutes_indulgence_applies_to_heavenly
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_IndulgenceAppliesToHeavenly M := by
  intro hh
  have hl := hB.indulgenceLivingValid.2
  rw [hh] at hl
  cases hl

/--
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
Material-treasury mutant (`CCC 1476`): reduces the Church's spiritual treasury to
material, exhaustible goods.
-/
def Mutant_MaterialOrExhaustibleTreasury (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.treasury.isMaterialGoods = true ∧ M.treasury.exhaustible = true

theorem exists_counterfeit_material_or_exhaustible_treasury :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_MaterialOrExhaustibleTreasury M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1848 target=MaterialOrExhaustibleTreasury target_ccc=[1476] -/
theorem refutes_material_or_exhaustible_treasury
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_MaterialOrExhaustibleTreasury M := by
  rintro ⟨hmat, _⟩
  have ht := (adjudicated_treasury_and_indulgences M hB).1
  rw [ht] at hmat
  cases hmat

/--
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
General-absolution-as-ordinary-way mutant (`CCC 1484`): asserts general absolution
is the ordinary way without physical or moral impossibility.
-/
def Mutant_GeneralAbsolutionAsOrdinaryWay (M : CanonicalPenanceAndReconciliationModel) : Prop :=
  M.ordinaryWayRule.form = .communalGeneralAbsolution ∧
  M.ordinaryWayRule.physicalOrMoralImpossibility = false

theorem exists_counterfeit_general_absolution_as_ordinary_way :
    ∃ M_heretic : CanonicalPenanceAndReconciliationModel,
      Mutant_GeneralAbsolutionAsOrdinaryWay M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1849 target=GeneralAbsolutionAsOrdinaryWay target_ccc=[1484] -/
theorem refutes_general_absolution_as_ordinary_way
    (M : CanonicalPenanceAndReconciliationModel)
    (hB : CanonicalPenanceAndReconciliationBody M) :
    ¬ Mutant_GeneralAbsolutionAsOrdinaryWay M := by
  rintro ⟨hform, himp⟩
  have hlaw := hB.ordinaryWayLawful
  simp only [FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.OrdinaryWayRule.isLawful,
    hform, himp] at hlaw
  cases hlaw

end FormalCCC.Mutants.Pillar2.PenanceAndReconciliation
