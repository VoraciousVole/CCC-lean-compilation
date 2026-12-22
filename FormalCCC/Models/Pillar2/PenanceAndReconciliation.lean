import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.PenanceAndReconciliation
import FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B41` bridge instantiation,
unbridged non-redundancy countermodel, `= rfl` projection theorem, and confirmed
mortal-sin/reconciliation character-preservation proof for Cluster
`P2_10_PenanceAndReconciliation` (`CCC 1420..1498`, Tier 1).

Summary of guarantees:
1. Instantiates all 4 top-level structures declared in
   `FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation`
   (`CanonicalPenanceAndReconciliationModel`, `CanonicalPenanceAndReconciliationBody`,
   `PenanceAndReconciliationInBriefPredicates`, `PenanceAndReconciliationBridges`).
2. Projects `trinity`, `ecclesial`, `eschatology`, `grace`, `penanceActConfig`,
   `exemplarOrdinaryCfg`, `exemplarDangerOfDeathCfg`, `exemplarNoFacultyCfg`,
   `Person`, `personIsBaptized`, `personHasBaptismalCharacter`,
   `personHasSanctifyingGrace` (reading `hasSanctifyingGrace`, never `isBaptized`),
   `Act`, and `toKernelAct` directly from `Ω₀` by `rfl`.
3. Explicitly proves on `Ω₀.Person` that `.confirmedMortalSinCharactersIntact` loses
   sanctifying grace while retaining both baptismal and confirmation characters, and
   transitions via `Ω₀.stepSacrament ... .validPenanceAbsolution` to
   `.confirmedReconciledPostPenance` restoring sanctifying grace on the same
   persistent `CanonicalPersonId`.
4. Exports 4 strict non-triviality witness theorems (`WIT-1840..WIT-1843`).
-/

namespace FormalCCC.Models.Pillar2.PenanceAndReconciliation

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.PenanceAndReconciliation
open FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers (`|D| > 1`) -/

/--
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
Two-element punishment carrier separating eternal privation from temporal debt.
-/
inductive PenancePunishmentWitness where
  | eternalPrivation
  | temporalAttachmentDebt
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
Two-element celebration-form carrier separating individual confession from general absolution.
-/
inductive PenanceCelebrationWitness where
  | individualConfessionForm
  | communalGeneralAbsolutionForm
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
Two-element title carrier separating Conversion and Reconciliation designations.
-/
inductive PenanceTitleWitness where
  | sacramentOfConversion
  | sacramentOfReconciliation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL
Two-element conversion carrier separating baptismal first conversion from ongoing second conversion.
-/
inductive PenanceConversionWitness where
  | baptismalFirstConversion
  | ongoingSecondConversion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL
Two-element historical-discipline carrier separating ancient public order from repeatable private penance.
-/
inductive PenanceDisciplineWitness where
  | ancientPublicOrderOfPenitents
  | repeatablePrivatePractice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL
Two-element absolution-formula carrier separating Latin indicative and Byzantine precative traditions.
-/
inductive PenanceFormulaWitness where
  | latinIndicativeTradition
  | byzantinePrecativeTradition
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
Three-element Church-state carrier separating earthly pilgrims, purifying souls, and heavenly blessed.
-/
inductive PenanceChurchStateWitness where
  | pilgrimChurchEarth
  | purifyingChurchPurgatory
  | heavenlyChurchGlory
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person, Action, & Config Helpers -/

/-- Unbaptized adult sample in `Ω₀.Person`. -/
def unbaptizedAdultSample : Ω₀.Person :=
  ⟨.adultConvert, .preBaptismOriginalSin⟩

/-- Baptized adult sample in sanctifying grace in `Ω₀.Person`. -/
def baptizedAdultInGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Baptized adult in mortal sin derived via `Ω₀.stepAct`, retaining indelible character. -/
def baptizedAdultMortalSinSample : Ω₀.Person :=
  Ω₀.stepAct baptizedAdultInGraceSample .calumnyAct

/-- Reconciled adult derived via `Ω₀.stepSacrament` restoring sanctifying grace. -/
def reconciledAdultSample : Ω₀.Person :=
  Ω₀.stepSacrament baptizedAdultMortalSinSample .validPenanceAbsolution

/-- Confirmed adult in grace on `Ω₀.Person`. -/
def confirmedAdultInGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .confirmedInGrace⟩

/-- Confirmed adult in mortal sin: loses grace, retains both indelible characters. -/
def confirmedAdultMortalSinSample : Ω₀.Person :=
  Ω₀.stepAct confirmedAdultInGraceSample .calumnyAct

/-- Confirmed adult reconciled through valid Penance absolution restoring grace. -/
def confirmedAdultReconciledSample : Ω₀.Person :=
  Ω₀.stepSacrament confirmedAdultMortalSinSample .validPenanceAbsolution

/-- Concrete valid Penance config in danger of death without ordinary faculty (`CCC 1463`). -/
def canonicalDangerOfDeathPenanceCfg : PenanceActConfig :=
  { Ω₀.penanceActConfig with
    baseConfig := Ω₀.toSacramentalConfig .validPenanceDangerOfDeath
    hasCanonicalFaculty := false
    inDangerOfDeath := true }

/-- Concrete Penance config lacking canonical faculty outside danger of death (`CCC 1461`). -/
def canonicalNoFacultyPenanceCfg : PenanceActConfig :=
  { Ω₀.penanceActConfig with
    baseConfig := Ω₀.toSacramentalConfig .invalidPenanceNoFacultyOutsideDanger
    hasCanonicalFaculty := false
    inDangerOfDeath := false }

private def goodEndOf (lbl : String) : IntentionEnd :=
  { targetLabel := lbl
    conformsToTrueGood := true
    orderedToUltimateEnd := true
    isIntrinsicallyEvil := false }

private def badEndOf (lbl : String) (intrinsic : Bool) : IntentionEnd :=
  { targetLabel := lbl
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := intrinsic }

private def goodObjOf (lbl : String) : MoralObject :=
  { objectLabel := lbl
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def badObjOf (lbl : String) (intrinsic : Bool) : MoralObject :=
  { objectLabel := lbl
    conformsToTrueGood := false
    intrinsicallyEvil := intrinsic
    intrinsicallyDisordered := true }

private def attunedConscienceWitness : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def invincibleIgnoranceConscienceWitness : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := true
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def hollowExternalPenanceAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := attunedConscienceWitness
    object := badObjOf "hollowExternalRiteWithoutConversion" false
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := badEndOf "appearDevoutWithoutRepentance" false
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def deliberateWithholdingAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := attunedConscienceWitness
    object := badObjOf "willfulConcealmentOfGraveSin" true
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := badEndOf "hideGraveSinFromConfessor" false
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def refuseRestitutionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := attunedConscienceWitness
    object := badObjOf "refusalOfDueJusticeRepair" false
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := badEndOf "retainUnjustGain" false
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def sincereConfessionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := attunedConscienceWitness
    object := goodObjOf "integralSincereConfession"
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := goodEndOf "reconciliationWithGodAndChurch"
            secondaryEnds := []
            directedToEcclesialAct := true } }
    circumstances := [] }

private def sealBreachIgnoranceAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := invincibleIgnoranceConscienceWitness
    object := badObjOf "sacramentalSealViolation" true
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := goodEndOf "avoidHarmInMistakenBelief"
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def preFallSubjectWitness : PenanceSubjectState :=
  { isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := true
    concupiscenceRemains := true
    hasConsciousMortalSin := false
    hasVenialSin := false
    inEcclesialCommunion := true
    hasEternalPunishmentDue := false
    hasTemporalPunishmentDue := false
    isExcommunicated := false
    hasAgeOfDiscretion := true
    inDangerOfDeath := false }

private def postFallSubjectWitness : PenanceSubjectState :=
  { isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := false
    concupiscenceRemains := true
    hasConsciousMortalSin := true
    hasVenialSin := true
    inEcclesialCommunion := false
    hasEternalPunishmentDue := true
    hasTemporalPunishmentDue := true
    isExcommunicated := false
    hasAgeOfDiscretion := true
    inDangerOfDeath := false }

private def canonicalTreasuryWitness : TreasuryOfTheChurch :=
  { isMaterialGoods := false
    christMeritsInfinite := true
    includesMarianMeritsAndPrayers := true
    includesSaintsGoodWorks := true
    exhaustible := false }

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B41`, & Bridge Instances -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1452 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1453 span=0..570 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Concrete `CanonicalPenanceAndReconciliationModel` projecting all shared singletons,
`Person`, `personIsBaptized`, `personHasBaptismalCharacter`,
`personHasSanctifyingGrace`, `Act`, `toKernelAct`, and exemplar sacramental
configurations directly from `Ω₀`.
-/
def canonicalPenanceModel : CanonicalPenanceAndReconciliationModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  grace := Ω₀.grace
  penanceActConfig := Ω₀.penanceActConfig
  dangerOfDeathPenanceCfg := canonicalDangerOfDeathPenanceCfg
  noFacultyPenanceCfg := canonicalNoFacultyPenanceCfg
  exemplarOrdinaryCfg := Ω₀.toSacramentalConfig .validPenanceAbsolution
  exemplarDangerOfDeathCfg := Ω₀.toSacramentalConfig .validPenanceDangerOfDeath
  exemplarNoFacultyCfg := Ω₀.toSacramentalConfig .invalidPenanceNoFacultyOutsideDanger
  Person := Ω₀.Person
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasBaptismalCharacter := fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  unbaptizedSample := unbaptizedAdultSample
  baptizedInGraceSample := baptizedAdultInGraceSample
  baptizedMortalSinSample := baptizedAdultMortalSinSample
  reconciledSample := reconciledAdultSample
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  sealBreachAct := .sacramentalSealBreachAct
  unworthyCommunionAct := .unworthyCommunionAct
  reverentReceptionAct := .reverentEucharistReceptionAct
  hollowExternalPenanceMoralAct := hollowExternalPenanceAct
  deliberateWithholdingMoralAct := deliberateWithholdingAct
  refuseRestitutionMoralAct := refuseRestitutionAct
  sincereConfessionMoralAct := sincereConfessionAct
  sealBreachIgnoranceMoralAct := sealBreachIgnoranceAct
  PunishmentCarrier := PenancePunishmentWitness
  CelebrationCarrier := PenanceCelebrationWitness
  TitleCarrier := PenanceTitleWitness
  ConversionCarrier := PenanceConversionWitness
  DisciplineCarrier := PenanceDisciplineWitness
  FormulaCarrier := PenanceFormulaWitness
  StateCarrier := PenanceChurchStateWitness
  eternalPunishmentSample := .eternalPrivation
  temporalPunishmentSample := .temporalAttachmentDebt
  individualFormSample := .individualConfessionForm
  generalFormSample := .communalGeneralAbsolutionForm
  titleConversionSample := .sacramentOfConversion
  titleReconciliationSample := .sacramentOfReconciliation
  firstConversionSample := .baptismalFirstConversion
  secondConversionSample := .ongoingSecondConversion
  ancientDisciplineSample := .ancientPublicOrderOfPenitents
  privateDisciplineSample := .repeatablePrivatePractice
  latinFormulaSample := .latinIndicativeTradition
  byzantineFormulaSample := .byzantinePrecativeTradition
  pilgrimStateSample := .pilgrimChurchEarth
  purgatoryStateSample := .purifyingChurchPurgatory
  heavenlyStateSample := .heavenlyChurchGlory
  healingEconomy :=
    { initiationConfersNewLife := true
      humanFrailtyPersists := true
      christHealsSoulAndBody := true
      churchContinuesHealingBySpirit := true
      twoHealingSacraments := [.penance, .anointingOfSick]
      obtainsDivinePardon := true
      reconcilesWithChurch := true }
  postInitiation :=
    { washedAndSanctifiedByInitiation := true
      sinExcludedByVocation := true
      subjectStillProneToSin := true
      concupiscenceRemains := true
      ongoingStruggleWithGrace := true
      reciprocalForgivenessLinked := true }
  conversionProcess :=
    { order := .secondPostBaptismal
      hasInteriorConversion := true
      hasOutwardPenitentialWorks := true
      precedingDivineGrace := true
      spiritConvictsAndConsoles := true
      sorrowForPastSin := true
      firmResolutionNotToSin := true
      hopeInDivineMercy := true
      communitarianDimension := true }
  interiorForms :=
    { includesFastingForSelf := true
      includesPrayerForGod := true
      includesAlmsgivingForOthers := true
      dailyExpressions := [.fasting, .prayer, .almsgiving, .conscienceExamination] }
  liturgicalSupport :=
    { nourishedByEucharist := true
      remediesDailyFaults := true
      preservesFromMortalSin := true
      observedInLentAndFridays := true }
  sinRupture :=
    { offendsGod := true
      damagesChurchCommunion := true
      requiresDivineForgiveness := true
      requiresEcclesialReconciliation := true }
  apostolicAuthority :=
    { onlyGodForgivesProperly := true
      christDelegatesToApostles := true
      powerOfBindingAndLoosing := true
      churchSignAndInstrument := true
      reintegratesIntoCommunity := true
      ecclesialInseparableFromDivine := true }
  secondPlank :=
    { institutedForSinfulMembers := true
      addressesPostBaptismalGraveSin := true
      offersRecoveryOfJustification := true
      distinctFromBaptism := true }
  fundamentalStructure :=
    { discipline := .irishRepeatablePrivate
      penitentActsIncluded := true
      churchMediatingActionIncluded := true
      restoresEcclesialCommunion := true }
  absolutionFormula :=
    { formulaKind := .latinIndicative
      namesFatherAsMercySource := true
      citesPaschalReconciliation := true
      invokesHolySpirit := true
      mentionsChurchMinistry := true
      speaksAbsolutionInTrinity := true }
  contritionPerfectNoAbs :=
    { kind := .perfectContrition
      inspiredByFaithAndGrace := true
      firmVowToConfessSoon := false
      sacramentalAbsolutionReceived := false }
  contritionAttritionNoAbs :=
    { kind := .imperfectAttrition
      inspiredByFaithAndGrace := true
      firmVowToConfessSoon := true
      sacramentalAbsolutionReceived := false }
  contritionAttritionWithAbs :=
    { kind := .imperfectAttrition
      inspiredByFaithAndGrace := true
      firmVowToConfessSoon := true
      sacramentalAbsolutionReceived := true }
  confessionIntegrity :=
    { diligentExaminationMade := true
      guidedByWordAndDecalogue := true
      allRememberedMortalSinsDeclared := true
      knowinglyWithheldMortalSin := false
      acts := Ω₀.penanceActConfig.penitentActs }
  confessionPrecepts :=
    { subject := postFallSubjectWitness
      confessedGraveSinsThisYear := true
      hasGraveReasonForCommunion := false
      noPossibilityToConfess := false
      venialConfessionStrictlyRequired := false
      venialConfessionStronglyRecommended := true }
  childBeforeFirstCommunionCleared := true
  satisfactionOrder :=
    { justiceRepairToNeighborPossible := true
      justiceRepairIntended := true
      penanceFitsPersonalCondition := true
      penanceProportionalToSinGravity := true
      efficacyRootedInChrist := true
      seeksSpiritualHealth := true }
  absolutionCaseOrdinary :=
    { config := Ω₀.penanceActConfig
      involvesReservedExcommunication := false
      grantedByPopeOrLocalBishopOrDelegate := false }
  absolutionCaseDanger :=
    { config := canonicalDangerOfDeathPenanceCfg
      involvesReservedExcommunication := true
      grantedByPopeOrLocalBishopOrDelegate := false }
  absolutionCaseReservedBlocked :=
    { config := Ω₀.penanceActConfig
      involvesReservedExcommunication := true
      grantedByPopeOrLocalBishopOrDelegate := false }
  ordinaryAuthorityGrade := .commissionedPriestOrdinary
  reservedCensureStatus := .reservedExcommunication
  confessorDuties :=
    { makesSelfAvailable := true
      actsAsGoodShepherdAndSamaritan := true
      actsAsMercifulFatherAndJustJudge := true
      servantNotMasterOfForgiveness := true
      faithfulToMagisterium := true
      praysAndDoesPenanceForPenitent := true }
  sealBreachPermitted := false
  subjectPreFall := preFallSubjectWitness
  subjectPostFall := postFallSubjectWitness
  subjectPostAbsolution :=
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.applyAbsolution postFallSubjectWitness false
  penanceEffects :=
    { reconciledWithGod := true
      graceRestored := true
      reconciledWithChurch := true
      eternalPunishmentRemitted := true
      temporalPunishmentPartiallyRemitted := true
      peaceOfConscience := true
      spiritualStrengthIncreased := true
      reconciledWithSelfAndBrethrenAndCreation := true
      anticipatesFinalJudgment := true }
  sinConsequence :=
    { graveSinDeprivesCommunion := true
      eternalPunishmentIsPrivation := true
      everySinCreatesDisorderedAttachment := true
      temporalPurificationEarthOrPurgatory := true
      notExternalVengeance := true
      ferventCharityCanPurifyCompletely := true }
  communionOfSaints :=
    { states := [.pilgrimEarth, .purgatoryPurifying, .heavenlyHomeland]
      unitedInChristAsOneBody := true
      perennialLinkOfCharity := true
      holinessOfOneProfitsOthers := true }
  treasury := canonicalTreasuryWitness
  indulgenceLiving :=
    { scope := .partialRemission
      targetState := .pilgrimEarth
      guiltAlreadyForgiven := true
      recipientDulyDisposed := true
      prescribedConditionsFulfilled := true
      appliedByChurchPower := true
      treasury := canonicalTreasuryWitness }
  indulgenceDeparted :=
    { scope := .plenaryRemission
      targetState := .purgatoryPurifying
      guiltAlreadyForgiven := true
      recipientDulyDisposed := true
      prescribedConditionsFulfilled := true
      appliedByChurchPower := true
      treasury := canonicalTreasuryWitness }
  indulgenceHeavenlyBlocked :=
    { scope := .plenaryRemission
      targetState := .heavenlyHomeland
      guiltAlreadyForgiven := true
      recipientDulyDisposed := true
      prescribedConditionsFulfilled := true
      appliedByChurchPower := true
      treasury := canonicalTreasuryWitness }
  temporalPractice :=
    { eternalPunishmentAlreadyRemitted := true
      temporalPunishmentRemains := true
      patientAcceptanceOfTrials := true
      worksOfMercyAndCharity := true
      prayerAndPenance := true }
  ordinaryRite :=
    { greetingAndBlessing := true
      wordOfGodReading := true
      confessionOfSins := true
      penanceImposedAndAccepted := true
      priestAbsolution := true
      thanksgivingAndDismissal := true }
  byzantineFormula :=
    { kind := .byzantinePrecative
      isPrecativeInvocation := true
      invokesForgivenessInThisLifeAndNext := true }
  celebrationNature :=
    { form := .individualPrivate
      isLiturgicalAction := true
      isEcclesialAndPublic := true }
  generalAbsolutionFeastBlocked :=
    { imminentDangerOfDeathNoTime := false
      insufficientConfessorsLongDeprivation := false
      largeFeastOrPilgrimageGatheringOnly := true
      bishopJudgedConditionsMet := false
      penitentIntendsLaterIndividualConfession := true }
  generalAbsolutionValidCase :=
    { imminentDangerOfDeathNoTime := true
      insufficientConfessorsLongDeprivation := false
      largeFeastOrPilgrimageGatheringOnly := false
      bishopJudgedConditionsMet := true
      penitentIntendsLaterIndividualConfession := true }
  ordinaryWayRule :=
    { form := .individualPrivate
      physicalOrMoralImpossibility := false }
  healingIncludesBothSacraments :=
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.HealingSacramentKind.penance ≠
      FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.HealingSacramentKind.anointingOfSick
  baptismalCharacterPersistsUnderMortalSin :=
    (Ω₀.personLedger baptizedAdultMortalSinSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger baptizedAdultMortalSinSample).hasSanctifyingGrace = false
  ecclesialInseparableFromDivine :=
    Ω₀.ecclesial.hasFullnessOfMeans Ω₀.ecclesial.catholicChurch
  temporalPurificationRemainsPossible :=
    Ω₀.eschatology.purgatoryDistinctFromHell = true
  feastCrowdAloneNotGraveNecessity :=
    ∀ g : GeneralAbsolutionConditions,
      g.largeFeastOrPilgrimageGatheringOnly = true → g.isValid = false
  individualConfessionSoleOrdinaryWay :=
    FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.CelebrationForm.individualPrivate ≠
      FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.CelebrationForm.communalGeneralAbsolution
  indulgencesRequireForgivenGuilt :=
    canonicalTreasuryWitness.isMaterialGoods = false

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Constructive proof that `canonicalPenanceModel` satisfies every doctrinal constraint
in `CanonicalPenanceAndReconciliationBody`.
-/
theorem canonicalPenanceBody :
    CanonicalPenanceAndReconciliationBody canonicalPenanceModel where
  trinityDistinct := Ω₀.trinity.threeDistinctHypostases
  ecclesialFullnessHolds := Ω₀.ecclesial.catholicHasFullness
  purgatoryDistinctFromHell := rfl
  graceGratuitous := rfl
  ordinaryCfgMatches := rfl
  dangerCfgMatches := rfl
  noFacultyCfgMatches := rfl
  penanceActValid := rfl
  penanceActOrdinaryNoDanger := rfl
  dangerOfDeathValid := rfl
  dangerHasNoOrdinaryFaculty := rfl
  dangerFlagTrue := rfl
  noFacultyBaseValid := rfl
  noFacultyBaseMinisterCapable := rfl
  noFacultyMinisterIsPriest := rfl
  noFacultyNoDanger := rfl
  noFacultyMissing := rfl
  unbaptizedLacksAll := ⟨Bool.false_ne_true, Bool.false_ne_true, Bool.false_ne_true⟩
  baptizedInGraceHolds := ⟨rfl, rfl, rfl⟩
  mortalSinKeepsBaptismBlocksGrace := ⟨rfl, rfl, by intro h; cases h⟩
  reconciledRestoresGraceKeepsCharacter := ⟨rfl, rfl, rfl⟩
  sealBreachEvil := rfl
  unworthyCommunionEvil := rfl
  reverentReceptionGood := rfl
  hollowPenanceEvil := rfl
  withholdingEvil := rfl
  refuseRestitutionEvil := rfl
  sincereConfessionGood := rfl
  sealBreachIgnoranceSeparated := ⟨rfl, rfl⟩
  punishmentsDistinct := by intro h; cases h
  celebrationFormsDistinct := by intro h; cases h
  titlesDistinct := by intro h; cases h
  conversionsDistinct := by intro h; cases h
  disciplinesDistinct := by intro h; cases h
  formulasDistinct := by intro h; cases h
  churchStatesDistinct := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  healingCanonical := rfl
  postInitiationCanonical := rfl
  conversionAuthentic := rfl
  classicTriadPresent := rfl
  liturgicalSupportCanonical := rfl
  sinRuptureComplete := rfl
  apostolicAuthorityCanonical := rfl
  secondPlankCanonical := rfl
  fundamentalEssencePreserved := rfl
  absolutionFormulaComplete := rfl
  perfectNoAbsSpec := ⟨rfl, rfl, rfl, rfl⟩
  attritionNoAbsSpec := ⟨rfl, rfl⟩
  attritionWithAbsSpec := ⟨rfl, rfl, rfl⟩
  confessionIsIntegral := rfl
  preceptsVenialCounsel := ⟨rfl, rfl⟩
  preceptsAnnualSatisfied := rfl
  childClearedForFirstCommunion := rfl
  satisfactionCanonical := rfl
  ordinaryCaseValid := rfl
  dangerCaseValid := rfl
  dangerCaseFlag := rfl
  reservedCaseBlocked := ⟨rfl, rfl, rfl⟩
  ordinaryGradeValid := by intro h; cases h
  reservedCensureKind := rfl
  confessorDutiesFulfilled := rfl
  sealDisclosureForbidden := rfl
  subjectPreFallState := ⟨rfl, rfl, rfl⟩
  subjectPostFallState := ⟨rfl, rfl, rfl, rfl, rfl⟩
  subjectPostAbsMatchesTransition := rfl
  penanceEffectsComplete := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sinConsequenceCanonical := rfl
  communionOfSaintsCanonical := rfl
  treasuryCanonical := rfl
  indulgenceLivingValid := ⟨rfl, rfl⟩
  indulgenceDepartedValid := ⟨rfl, rfl⟩
  indulgenceHeavenlyFlag := rfl
  temporalPracticeOrdered := rfl
  ordinaryRiteComplete := rfl
  byzantineIsPrecative := ⟨rfl, rfl⟩
  celebrationIsEcclesialLiturgical := ⟨rfl, rfl⟩
  feastBlockedFlag := rfl
  generalAbsolutionValid := rfl
  ordinaryWayLawful := rfl
  healingIncludesBothHolds := by intro h; cases h
  characterPersistsHolds := ⟨rfl, rfl⟩
  ecclesialInseparableHolds := Ω₀.ecclesial.catholicHasFullness
  temporalPurificationHolds := rfl
  feastCrowdBlockedHolds := fun g hg =>
    (FormalCCC.BlindA.Pillar2.PenanceAndReconciliation.large_feast_not_grave_necessity g hg).2
  ordinaryWaySoleHolds := by intro h; cases h
  indulgencesRequireGuiltHolds := rfl

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
Canonical *In Brief* `B41` target predicate bundle instantiated positively over `Ω₀`.
-/
def canonicalPenanceInBriefPredicates :
    PenanceAndReconciliationInBriefPredicates canonicalPenanceModel where
  inBrief1485_easterSpiritBreathForgiveOrRetain :=
    canonicalPenanceModel.apostolicAuthority.christDelegatesToApostles = true ∧
    canonicalPenanceModel.apostolicAuthority.powerOfBindingAndLoosing = true
  inBrief1487_woundsHumanFilialDignity :=
    canonicalPenanceModel.sinRupture.offendsGod = true ∧
    canonicalPenanceModel.sinRupture.damagesChurchCommunion = true
  inBrief1488_noEvilGraverThanSinInFaith :=
    canonicalPenanceModel.sinConsequence.graveSinDeprivesCommunion = true
  inBrief1489_petitionGraceForSelfAndOthers :=
    canonicalPenanceModel.conversionProcess.precedingDivineGrace = true
  inBrief1490_spansPastFutureNourishedByHope :=
    canonicalPenanceModel.conversionProcess.sorrowForPastSin = true ∧
    canonicalPenanceModel.conversionProcess.firmResolutionNotToSin = true ∧
    canonicalPenanceModel.conversionProcess.hopeInDivineMercy = true
  inBrief1493_integralDisclosureRuleSatisfied :=
    canonicalPenanceModel.confessionIntegrity.diligentExaminationMade = true ∧
    canonicalPenanceModel.confessionIntegrity.allRememberedMortalSinsDeclared = true
  inBrief1496_peaceConsolationAndCombatStrength :=
    canonicalPenanceModel.subjectPostAbsolution.hasSanctifyingGrace = true ∧
    canonicalPenanceModel.subjectPostAbsolution.inEcclesialCommunion = true ∧
    canonicalPenanceModel.subjectPostAbsolution.hasEternalPunishmentDue = false

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
Instantiated `IP-1840..IP-1846` bridge bundle closing `B41` over `Ω₀`.
-/
theorem canonicalPenanceBridges :
    PenanceAndReconciliationBridges canonicalPenanceModel canonicalPenanceInBriefPredicates where
  ip1840 := { apostolicDelegationGroundsJn20Mandate := fun h1 h2 => ⟨h1, h2⟩ }
  ip1841 := { doubleRuptureAndDisorderWoundFilialDignity := fun h1 h2 _ => ⟨h1, h2⟩ }
  ip1842 := { deprivationAndOffenseImplyWorstEvilInFaith := fun h1 _ => h1 }
  ip1843 := { interiorRepentanceSynthesizesTemporalAxes := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1844 := { examinationAndDeclarationYieldIntegralRule := fun h1 h2 => ⟨h1, h2⟩ }
  ip1845 := { absolutionEffectsYieldPeaceAndStrength := fun ⟨h1, h2⟩ h3 => ⟨h1, h2, h3⟩ }
  ip1846 := { promotePastoralMercyToPetitionaryGrace := fun _ _ h => h }

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
Unbridged `B41` predicate instance setting all external conclusions to `False`.
-/
def unbridgedPenanceInBriefPredicates :
    PenanceAndReconciliationInBriefPredicates canonicalPenanceModel where
  inBrief1485_easterSpiritBreathForgiveOrRetain := False
  inBrief1487_woundsHumanFilialDignity := False
  inBrief1488_noEvilGraverThanSinInFaith := False
  inBrief1489_petitionGraceForSelfAndOthers := False
  inBrief1490_spansPastFutureNourishedByHope := False
  inBrief1493_integralDisclosureRuleSatisfied := False
  inBrief1496_peaceConsolationAndCombatStrength := False

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
Closed *In Brief* `B41` entailment instantiated on the concrete `Ω₀` model and bridges.
-/
theorem canonical_penance_entails_inBrief_B41 :
    canonicalPenanceInBriefPredicates.inBrief1485_easterSpiritBreathForgiveOrRetain ∧
    canonicalPenanceModel.secondPlank.offersRecoveryOfJustification = true ∧
    canonicalPenanceInBriefPredicates.inBrief1487_woundsHumanFilialDignity ∧
    canonicalPenanceInBriefPredicates.inBrief1488_noEvilGraverThanSinInFaith ∧
    canonicalPenanceInBriefPredicates.inBrief1489_petitionGraceForSelfAndOthers ∧
    canonicalPenanceInBriefPredicates.inBrief1490_spansPastFutureNourishedByHope ∧
    canonicalPenanceModel.penanceActConfig.wordsOfAbsolutionSpoken = true ∧
    canonicalPenanceModel.contritionAttritionWithAbs.inspiredByFaithAndGrace = true ∧
    canonicalPenanceInBriefPredicates.inBrief1493_integralDisclosureRuleSatisfied ∧
    canonicalPenanceModel.satisfactionOrder.seeksSpiritualHealth = true ∧
    canonicalPenanceModel.noFacultyPenanceCfg.isValidAbsolution = false ∧
    canonicalPenanceInBriefPredicates.inBrief1496_peaceConsolationAndCombatStrength ∧
    canonicalPenanceModel.individualConfessionSoleOrdinaryWay ∧
    canonicalPenanceModel.indulgenceHeavenlyBlocked.isValid = false :=
  body_entails_penance_inBrief
    canonicalPenanceModel
    canonicalPenanceBody
    canonicalPenanceInBriefPredicates
    canonicalPenanceBridges

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
Confirms `unbridgedPenanceInBriefPredicates` blocks the bridge bundle while `Body` holds.
-/
theorem unbridged_penance_blocks_bridges :
    CanonicalPenanceAndReconciliationBody canonicalPenanceModel ∧
    (PenanceAndReconciliationBridges
      canonicalPenanceModel
      unbridgedPenanceInBriefPredicates → False) := by
  refine ⟨canonicalPenanceBody, ?_⟩
  intro hb
  exact hb.ip1840.apostolicDelegationGroundsJn20Mandate rfl rfl

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Verifies that all shared ontological singletons, `Person`, `Act`, `toKernelAct`,
grace/baptism/character ledgers, and exemplar sacrament configs project from `Ω₀` by `rfl`.
-/
theorem penanceAndReconciliation_projects_omega0_rfl :
    canonicalPenanceModel.trinity = Ω₀.trinity ∧
    canonicalPenanceModel.ecclesial = Ω₀.ecclesial ∧
    canonicalPenanceModel.eschatology = Ω₀.eschatology ∧
    canonicalPenanceModel.grace = Ω₀.grace ∧
    canonicalPenanceModel.penanceActConfig = Ω₀.penanceActConfig ∧
    canonicalPenanceModel.exemplarOrdinaryCfg =
      Ω₀.toSacramentalConfig .validPenanceAbsolution ∧
    canonicalPenanceModel.exemplarDangerOfDeathCfg =
      Ω₀.toSacramentalConfig .validPenanceDangerOfDeath ∧
    canonicalPenanceModel.exemplarNoFacultyCfg =
      Ω₀.toSacramentalConfig .invalidPenanceNoFacultyOutsideDanger ∧
    canonicalPenanceModel.Person = Ω₀.Person ∧
    canonicalPenanceModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalPenanceModel.personHasBaptismalCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true) ∧
    canonicalPenanceModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalPenanceModel.Act = Ω₀.Act ∧
    canonicalPenanceModel.toKernelAct = Ω₀.toKernelAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Confirmed Mortal-Sin & Reconciliation Transition Proof -/

/--
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
Explicit `Ω₀` lifecycle proof: `.confirmedMortalSinCharactersIntact` loses sanctifying
grace while retaining BOTH indelible baptismal and confirmation characters, and
transitions via `Ω₀.stepSacrament ... .validPenanceAbsolution` to
`.confirmedReconciledPostPenance` restoring sanctifying grace on the identical
persistent `CanonicalPersonId`.
-/
theorem confirmed_mortal_sin_and_reconciliation_transition :
    confirmedAdultMortalSinSample.id = confirmedAdultInGraceSample.id ∧
    confirmedAdultReconciledSample.id = confirmedAdultMortalSinSample.id ∧
    confirmedAdultMortalSinSample.stage = .confirmedMortalSinCharactersIntact ∧
    confirmedAdultReconciledSample.stage = .confirmedReconciledPostPenance ∧
    confirmedAdultMortalSinSample ≠ confirmedAdultReconciledSample ∧
    (Ω₀.personLedger confirmedAdultInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasIndelibleConfirmationCharacter = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasIndelibleConfirmationCharacter = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/-! ## Section 6: Strict Non-Triviality Witnesses (`WIT-1840..WIT-1843`) -/

/--
@non_trivial_witness id=WIT-1840 register=R2_SACRAMENTAL
Proves non-collapse of `Ω₀.Person` lifecycle stages across unbaptized, baptized-in-grace,
baptized-in-mortal-sin, and reconciled states on the identical `.adultConvert` ID,
strictly decoupling baptism and character from sanctifying grace (`CCC 1446, 1468`).
-/
theorem witness_penance_omega0_baptism_grace_decoupled :
    baptizedAdultMortalSinSample ≠ baptizedAdultInGraceSample ∧
    baptizedAdultMortalSinSample ≠ reconciledAdultSample ∧
    baptizedAdultMortalSinSample ≠ unbaptizedAdultSample ∧
    baptizedAdultMortalSinSample.id = reconciledAdultSample.id ∧
    (Ω₀.personLedger unbaptizedAdultSample).isBaptized = false ∧
    (Ω₀.personLedger baptizedAdultMortalSinSample).isBaptized = true ∧
    (Ω₀.personLedger baptizedAdultMortalSinSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger baptizedAdultMortalSinSample).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger reconciledAdultSample).hasSanctifyingGrace = true := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1841 register=R2_SACRAMENTAL
Proves non-collapse on `.confirmedMortalSinCharactersIntact` vs.
`.confirmedReconciledPostPenance`, confirming both baptismal and confirmation
characters persist across mortal sin and reconciliation (`CCC 1446, 1468`).
-/
theorem witness_penance_confirmed_characters_intact_across_reconciliation :
    confirmedAdultMortalSinSample ≠ confirmedAdultReconciledSample ∧
    confirmedAdultMortalSinSample.stage = .confirmedMortalSinCharactersIntact ∧
    confirmedAdultReconciledSample.stage = .confirmedReconciledPostPenance ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger confirmedAdultMortalSinSample).hasIndelibleConfirmationCharacter = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger confirmedAdultReconciledSample).hasIndelibleConfirmationCharacter = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-1842 register=R2_SACRAMENTAL
Proves distinctness across all seven domain carriers, the three Church states,
and the faculty/seal separation between `exemplarNoFacultyCfg` and
`noFacultyPenanceCfg` (`CCC 1461, 1463, 1467, 1472, 1475, 1482`).
-/
theorem witness_penance_carriers_and_faculty_distinct :
    canonicalPenanceModel.eternalPunishmentSample ≠
      canonicalPenanceModel.temporalPunishmentSample ∧
    canonicalPenanceModel.individualFormSample ≠
      canonicalPenanceModel.generalFormSample ∧
    canonicalPenanceModel.titleConversionSample ≠
      canonicalPenanceModel.titleReconciliationSample ∧
    canonicalPenanceModel.firstConversionSample ≠
      canonicalPenanceModel.secondConversionSample ∧
    canonicalPenanceModel.ancientDisciplineSample ≠
      canonicalPenanceModel.privateDisciplineSample ∧
    canonicalPenanceModel.latinFormulaSample ≠
      canonicalPenanceModel.byzantineFormulaSample ∧
    canonicalPenanceModel.pilgrimStateSample ≠
      canonicalPenanceModel.purgatoryStateSample ∧
    canonicalPenanceModel.purgatoryStateSample ≠
      canonicalPenanceModel.heavenlyStateSample ∧
    canonicalPenanceModel.exemplarNoFacultyCfg.isValid = true ∧
    canonicalPenanceModel.noFacultyPenanceCfg.isValidAbsolution = false ∧
    canonicalPenanceModel.dangerOfDeathPenanceCfg.isValidAbsolution = true ∧
    canonicalPenanceModel.penanceActConfig.sealDisclosurePermitted = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1843 register=R3_DEONTIC
Proves moral-act separation on `Ω₀.toKernelAct`, objective-vs-subjective distinction
under invincible ignorance, contrition vs. attrition separation, and feast-crowd
rejection (`CCC 1452, 1453, 1467, 1483`).
-/
theorem witness_penance_acts_contrition_and_feast_guard :
    canonicalPenanceModel.unworthyCommunionAct ≠
      canonicalPenanceModel.reverentReceptionAct ∧
    (Ω₀.toKernelAct .sacramentalSealBreachAct).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .unworthyCommunionAct).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .reverentEucharistReceptionAct).evaluateObjective = .morallyGood ∧
    canonicalPenanceModel.sealBreachIgnoranceMoralAct.evaluateObjective = .morallyEvil ∧
    canonicalPenanceModel.sealBreachIgnoranceMoralAct.evaluateSubjectiveCulpability = .nonImputable ∧
    canonicalPenanceModel.contritionAttritionNoAbs.remitsMortalSin = false ∧
    canonicalPenanceModel.contritionAttritionWithAbs.remitsMortalSin = true ∧
    canonicalPenanceModel.generalAbsolutionFeastBlocked.isValid = false ∧
    canonicalPenanceModel.generalAbsolutionValidCase.isValid = true ∧
    canonicalPenanceModel.indulgenceLiving.isValid = true ∧
    canonicalPenanceModel.indulgenceHeavenlyBlocked.isValid = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

end FormalCCC.Models.Pillar2.PenanceAndReconciliation
