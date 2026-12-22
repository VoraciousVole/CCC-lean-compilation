import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.Matrimony
import FormalCCC.Adjudicated.Pillar2.Matrimony

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B44` bridge instantiation,
unbridged non-redundancy countermodel, and `= rfl` projection theorems for Cluster
`P2_13_Matrimony` (`CCC 1601..1666`, Tier 1).

Verifies:
1. All 4 structures declared in `FormalCCC.Adjudicated.Pillar2.Matrimony`
   (`CanonicalMatrimonyModel`, `CanonicalMatrimonyBody`,
   `MatrimonyInBriefPredicates`, `MatrimonyBridges`) are instantiated over the
   shared concrete universe `Ω₀` (`T2-F12-05`).
2. Shared singletons (`trinity`, `creator`, `creature`, `humanNature`, `privatio`,
   `ecclesial`, `eschatology`, `grace`, `freedom`, `matrimonialCovenant`),
   `exemplar*Cfg`, `Person` and all 5 ledger predicates (`personHasSanctifyingGrace`
   reading `hasSanctifyingGrace`, never `isBaptized`), `Act`, `toKernelAct`, and
   `faithfulMaritalConsentAct` project directly from `Ω₀` by `= rfl`, witnessed in
   top-level theorem `matrimony_projects_omega0_rfl`.
3. Preserves Latin vs. Eastern ministerial validity (`CCC 1623`), non-character yet
   indissoluble ratified-and-consummated bond (`CCC 1638..1640`), 4-way tribunal
   classification (`CCC 1629`), mixed-marriage permission vs. disparity-of-cult
   dispensation (`CCC 1635`), and all `Kernel.Deontic` moral-act evaluations.
4. Three strict non-triviality witness theorems (`WIT-1900..WIT-1902`) verify
   multi-element separation across traditions, consent/tribunal states, `Ω₀.Person`
   grace decoupling, `Ω₀.toKernelAct .faithfulMaritalConsentAct`, non-character
   indissolubility, and mixed vs. disparity unions.
-/

namespace FormalCCC.Models.Pillar2.Matrimony

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.Matrimony
open FormalCCC.Adjudicated.Pillar2.Matrimony

/-! ## Section 1: Concrete Non-Degenerate Domain Carrier (`|D| > 1`) -/

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Two-element carrier separating Latin-rite and Eastern-rite marriage celebrations
with distinct ministerial validity requirements.
-/
inductive MatrimonyCelebrationInstance where
  | latinInstance
  | easternInstance
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person Samples & Helper Records -/

/-- Disposed baptized Catholic spouse in sanctifying grace inside a valid covenant bond. -/
def disposedSpouseSample : Ω₀.Person :=
  ⟨.adultConvert, .marriedCovenantInGrace⟩

/-- Baptized spouse who lost sanctifying grace while keeping indelible baptismal character. -/
def undisposedSpouseSample : Ω₀.Person :=
  ⟨.lapsedAdult, .baptizedMortalSinCharacterIntact⟩

/-- Unbaptized partner sample confirming independence from baptismal status. -/
def unbaptizedPartnerSample : Ω₀.Person :=
  ⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩

/-- Standard baptized Catholic man `SpousalPersonState`. -/
def sampleManSpouse : SpousalPersonState :=
  { sex := .man
    isCatholic := true
    isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := true
    freeFromNaturalImpediment := true
    freeFromEcclesialImpediment := true
    inValidLivingBond := false
    civillyRemarriedWhileBound := false }

/-- Standard baptized Catholic woman `SpousalPersonState`. -/
def sampleWomanSpouse : SpousalPersonState :=
  { sex := .woman
    isCatholic := true
    isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := true
    freeFromNaturalImpediment := true
    freeFromEcclesialImpediment := true
    inValidLivingBond := false
    civillyRemarriedWhileBound := false }

/-- Coerced `HumanFreedom` sample violating authentic free consent. -/
def coercedFreedomSample : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := false
    coercedOrCompelled := true
    cooperatingWithGrace := false }

/-- Base valid `SpousalConsent` between complementary baptized spouses. -/
def canonicalValidConsent : SpousalConsent :=
  { partyA := sampleManSpouse
    partyB := sampleWomanSpouse
    freedomA := Ω₀.freedom
    freedomB := Ω₀.freedom
    consentExchanged := true
    mutualSelfGift := true
    graveExternalFearAbsent := true
    substitutedByExternalPower := false }

/-- Non-sacramental disparity-of-cult covenant derived from `Ω₀.toSacramentalConfig`. -/
def canonicalDisparityCovenant : MatrimonialCovenant :=
  { baseConfig := Ω₀.toSacramentalConfig .validNaturalMatrimony
    spousesAreMinisters := true
    freeInformedConsent := true
    bothSpousesBaptized := false
    unityMonogamous := true
    conjugalFidelity := true
    opennessToFecundity := true
    orderedToGoodOfSpouses := true
    ratified := true
    consummated := false }

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B44`, & Bridge Instances -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
Concrete `CanonicalMatrimonyModel` projecting all ten shared singletons, three
`Ω₀.toSacramentalConfig` exemplars, `Ω₀.Person` ledgers, and `Ω₀.Act` /
`Ω₀.toKernelAct .faithfulMaritalConsentAct` directly from `Ω₀` by `rfl`.
-/
def canonicalMatrimonyModel : CanonicalMatrimonyModel where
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
  Person := Ω₀.Person
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasBaptismalCharacter := fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personInValidLivingBond := fun p => (Ω₀.personLedger p).isMarriedInCovenant = true
  personOpenToFruitfulReception := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  disposedSpouseSample := disposedSpouseSample
  undisposedSpouseSample := undisposedSpouseSample
  unbaptizedPartnerSample := unbaptizedPartnerSample
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  faithfulMaritalConsentAct := .faithfulMaritalConsentAct
  divorceValidBondAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.divorceValidBondMoralAct false false
  coercedConversionAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.coercedConversionMoralAct
  polygamyAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.polygamyMoralAct
  provisionalUnionAct :=
    FormalCCC.BlindB.Pillar2.Matrimony.provisionalUnionAct
      (FormalCCC.BlindB.Pillar2.Matrimony.goodConjugalIntention "trialArrangement")
  remarriageWhileBoundAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.remarriageWhileBoundMoralAct false true
  remarriageInvincibleIgnoranceAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.remarriageWhileBoundMoralAct true false
  refusalOfFertilityAct :=
    FormalCCC.BlindA.Pillar2.Matrimony.refusalOfFertilityMoralAct
  physicalSeparationOnlyAct :=
    FormalCCC.BlindB.Pillar2.Matrimony.physicalSeparationOnlyAct
  MarriageInstance := MatrimonyCelebrationInstance
  sampleLatinInstance := .latinInstance
  sampleEasternInstance := .easternInstance
  instanceTradition := fun
    | .latinInstance => .latinRite
    | .easternInstance => .easternChurches
  creationOrder := FormalCCC.BlindA.Pillar2.Matrimony.canonicalCreationOrder
  underSin :=
    { disorderOrigin := .primalSinRupture
      discordThreatensUnion := true
      dominationAndLustDistortAttraction := true
      childbearingAndWorkBurdened := true
      creationOrderPersistsThoughWounded := true
      graceRefusedByGod := false
      graceRequiredForOriginalUnion := true }
  marriageInTheLord :=
    { covenant := Ω₀.matrimonialCovenant
      israelCovenantPreparedIncarnation := true
      canaConfirmsGoodnessAndPresence := true
      graceIsFruitOfCross := true
      restoresOriginalOrder := true
      signifiesChristAndChurchUnion := true
      baptismAsNuptialBathPrecedes := true
      communicatesSacramentalGrace := true }
  divorceNormLayer := .christDefinitiveRestoration
  vocationComplementarity :=
    { marriageFromLord := true
      virginityFromLord := true
      marriageIsTrueGood := true
      virginityHigherSign := true
      mutualEsteemPreserved := true }
  liturgicalCelebration :=
    { tradition := .latinRite
      celebratedDuringMass := true
      bothPartiesCatholic := true
      connectedToPaschalMystery := true
      sealsConsentInEucharisticOffering := true
      spousesPreparedViaPenance := true
      validCelebration := true
      worthyCelebration := true
      fruitfulCelebration := true }
  latinMinisterNoBlessing :=
    { tradition := .latinRite
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := false
      priestlyBlessingConferred := false }
  easternMinisterNoBlessing :=
    { tradition := .easternChurches
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := true
      priestlyBlessingConferred := false }
  easternMinisterDeaconOnly :=
    { tradition := .easternChurches
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := false
      priestlyBlessingConferred := true }
  easternMinisterWithBlessing :=
    { tradition := .easternChurches
      spousesMutuallyConferConsent := true
      expressedBeforeChurch := true
      assistingClericIsPriestOrBishop := true
      priestlyBlessingConferred := true }
  epiclesis :=
    { prayerOfBlessingInvoked := true
      epiclesisInvoked := true
      holySpiritAsSealOfCovenant := true
      sourceOfRenewedFidelity := true }
  validConsentSample := canonicalValidConsent
  missingConsentSample := { canonicalValidConsent with consentExchanged := false }
  coercedConsentSample := { canonicalValidConsent with freedomA := coercedFreedomSample }
  fearConsentSample := { canonicalValidConsent with graveExternalFearAbsent := false }
  substitutedConsentSample := { canonicalValidConsent with substitutedByExternalPower := true }
  sameSexConsentSample := { canonicalValidConsent with partyB := sampleManSpouse }
  tribunalProcess :=
    { competentTribunalExamined := true
      priorDefectProven := true
      determination := .marriageNeverExisted
      priorNaturalObligationsDischarged := true
      partiesFreeToMarry := true }
  tribunalUnifiedOutcome := .nullityDeclaredNeverExisted
  civilDivorceStandingOutcome := .civillyDivorcedBondStillStanding
  ecclesiasticalForm :=
    { ministerReceivesInChurchName := true
      churchBlessingGiven := true
      witnessesPresent := true
      celebratedInPublicLiturgy := true
      establishesEcclesialRightsDuties := true
      ensuresCertaintyOfState := true
      protectsPublicConsentFidelity := true }
  marriagePreparation :=
    { familyExampleAndTeaching := true
      pastorAndCommunitySupport := true
      timelyFormationInDignityAndChastity := true
      preparesFreeResponsibleConsent := true }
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
      expressPermissionGranted := true
      expressDispensationGranted := false
      endsAndPropertiesNotExcluded := true
      catholicPreservesOwnFaith := true
      catholicEducatesChildrenInChurch := true
      obligationsDisclosedToOtherParty := true
      baseConsentValid := true }
  disparityNoDispensationCase :=
    { unionKind := .disparityOfCult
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
      expressDispensationGranted := true
      endsAndPropertiesNotExcluded := true
      catholicPreservesOwnFaith := true
      catholicEducatesChildrenInChurch := true
      obligationsDisclosedToOtherParty := true
      baseConsentValid := true }
  disparityKernelCovenant := canonicalDisparityCovenant
  crossConfessionalTension :=
    { confessionalDifferenceInsurmountable := false
      requiresParticularPastoralCare := true
      disparityIncreasesRisk := true
      childEducationRequiresDiscernment := true
      guardAgainstReligiousIndifference := true }
  bondEffect :=
    { covenant := Ω₀.matrimonialCovenant
      perpetualAndExclusive := true
      sealedByGod := true
      integratedIntoDivineCovenant := true
      churchCanDissolveRatifiedConsummated := false
      imprintsSacramentalCharacter := false
      repeatableAfterDeathOfSpouse := true }
  graceEffect :=
    { gift := Ω₀.grace
      christIsSource := true
      perfectsConjugalLove := true
      strengthensIndissolubleUnity := true
      aidsHolinessAndChildEducation := true
      sustainsCrossesAndForgiveness := true
      foretasteOfLambFeast := true }
  bondFruitfulWhenInGrace := fun a b =>
    (Ω₀.personLedger a).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger b).hasSanctifyingGrace = true
  conjugalLove :=
    { integratesWholePerson := true
      unityMonogamous := true
      equalPersonalDignity := true
      inviolableFidelity := true
      indissolubleCommunity := true
      opennessToFertility := true
      rootedInDivineFidelity := true
      sustainedByCommunitySupport := true }
  physicalSeparation :=
    { livingTogetherImpossible := true
      physicallySeparated := true
      validBondRemainsIntact := true
      freeToContractNewUnion := false
      reconciliationPreferredIfPossible := true
      communitySupportsFidelity := true }
  divorcedRemarried :=
    { spouse :=
        { sampleManSpouse with
            hasSanctifyingGrace := false
            inValidLivingBond := true
            civillyRemarriedWhileBound := true }
      firstMarriageValid := true
      newCivilUnionRecognizedValid := false
      objectivelyContravenesGodLaw := true
      separatedFromChurch := false
      mayReceiveEucharisticCommunion := false
      mayExerciseCertainEcclesialOffices := false
      repentedViolation := false
      committedToCompleteContinence := false
      absolutionMayBeGranted := false
      encouragedToWordMassPrayerCharity := true }
  irregularSituation :=
    { firstMarriageValid := true
      physicalSeparationPracticallyNecessary := false
      contractedCivilRemarriage := true
      repentedAndCommittedToContinence := false
      separatedFromChurch := false
      encouragedToHearWordAttendMassPray := true
      encouragedToEducateChildrenInFaith := true }
  fecundityDuty :=
    { orderedToProcreation := true
      orderedToEducation := true
      parentsAreFirstEducators := true
      servesLifeMoralAndSpiritual := true
      cooperatesWithCreatorLove := true }
  moralNorms :=
    { jesusTeachesOriginalIndissolubility := true
      mosesDivorceWasConcessionToHardness := true
      mixedAndDisparityRequireCircumspection := true
      disunityCreatesTensionOverFaithAndChildren := true
      believingSpouseSanctifiesThroughWitness := true
      conjugalLoveInvolvesTotality := true
      unityExcludesPolygamy := true
      equalPersonalDignityOfSpouses := true
      fidelityIsDefinitiveNotProvisional := true
      groundedInDivineCovenantFidelity := true
      opennessToProcreationAndEducation := true
      parentsAreFirstEducators := true }
  nonCharacterFlag := false
  repeatableAfterDeathFlag := true
  churchCanDissolveFlag := false

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
Constructive proof that `canonicalMatrimonyModel` satisfies every constraint in
`CanonicalMatrimonyBody`.
-/
theorem canonicalMatrimonyBody :
    CanonicalMatrimonyBody canonicalMatrimonyModel where
  covenantMatchesExemplar := rfl
  sacramentalCfgValid := rfl
  naturalCfgValid := rfl
  noConsentCfgInvalid := rfl
  covenantIndissoluble := rfl
  humanNatureMatchesCreature := rfl
  privatioIsDueGood := rfl
  godNotAuthorOfEvil := rfl
  ecclesialFullnessHolds := Ω₀.ecclesial.catholicHasFullness
  newHeavensHolds := rfl
  graceIsSanctifying := rfl
  freedomAuthentic := rfl
  distinctTraditionInstances := by intro h; cases h
  latinInstanceTrad := rfl
  easternInstanceTrad := rfl
  creationOrderCanonical := rfl
  underSinOrthodox := rfl
  marriageInTheLordCanonical := rfl
  divorceNormIsRestoration := rfl
  vocationBalanced := rfl
  liturgicalCelebrationExemplary := rfl
  liturgicalTradLatin := rfl
  liturgicalBothCatholic := rfl
  latinProfileTrad := rfl
  latinProfileNoBlessing := rfl
  latinProfileValid := rfl
  easternNoBlessTrad := rfl
  easternNoBlessFlag := rfl
  easternNoBlessInvalid := rfl
  easternDeaconTrad := rfl
  easternDeaconFlag := rfl
  easternDeaconInvalid := rfl
  easternBlessTrad := rfl
  easternBlessValid := rfl
  epiclesisCanonical := rfl
  validConsentOk := rfl
  missingConsentFlag := rfl
  missingConsentInvalid := rfl
  coercedConsentFlag := rfl
  coercedConsentInvalid := rfl
  fearConsentFlag := rfl
  fearConsentInvalid := rfl
  substitutedConsentFlag := rfl
  substitutedConsentInvalid := rfl
  sameSexNotComplement := rfl
  sameSexConsentInvalid := rfl
  tribunalCanonical := rfl
  tribunalOutcomeNullity := rfl
  civilDivorceOutcomeStanding := rfl
  ecclesiasticalFormComplete := rfl
  marriagePreparationAdequate := rfl
  mixedNoPermKind := rfl
  mixedNoPermFlag := rfl
  mixedNoPermValid := rfl
  mixedNoPermIllicit := rfl
  mixedWithPermKind := rfl
  mixedWithPermLicit := rfl
  disparityNoDispKind := rfl
  disparityNoDispFlag := rfl
  disparityNoDispInvalid := rfl
  disparityWithDispKind := rfl
  disparityWithDispValid := rfl
  disparityNotBaptized := rfl
  disparityNotSacramental := rfl
  tensionBalanced := rfl
  bondEffectCanonical := rfl
  nonCharacterMatchesKernel := rfl
  repeatableMatchesKernel := rfl
  churchCannotDissolve := rfl
  graceEffectFruitful := rfl
  disposedSpouseSpec := ⟨rfl, rfl, rfl, rfl, rfl⟩
  undisposedSpouseSpec := ⟨rfl, rfl, by intro h; cases h⟩
  unbaptizedPartnerSpec := ⟨(by intro h; cases h), (by intro h; cases h)⟩
  openRequiresSanctifyingGrace := fun _ hp => hp
  fruitfulReadsGraceOnly := fun _ _ h => h
  faithfulActGood := rfl
  divorceActEvil :=
    FormalCCC.BlindA.Pillar2.Matrimony.divorceValidBond_objectively_evil false false
  coercedConversionActEvil :=
    FormalCCC.BlindA.Pillar2.Matrimony.coerced_conversion_objectively_evil
  polygamyActEvil :=
    FormalCCC.BlindA.Pillar2.Matrimony.polygamy_objectively_evil
  provisionalUnionActEvil :=
    FormalCCC.BlindB.Pillar2.Matrimony.provisional_union_always_morally_evil _
  remarriageActEvil :=
    FormalCCC.Kernel.intrinsic_evil_object_never_good _ rfl rfl
  remarriageIgnoranceSplit :=
    FormalCCC.BlindA.Pillar2.Matrimony.remarriage_while_bound_objective_vs_subjective
  refusalOfFertilityActEvil :=
    FormalCCC.BlindA.Pillar2.Matrimony.refusal_of_fertility_objectively_evil
  physicalSeparationActGood := rfl
  conjugalLoveAuthentic := rfl
  physicalSeparationCanonical := rfl
  divorcedRemarriedCanonical := rfl
  divorcedRemarriedDecoupled := ⟨rfl, rfl, rfl, rfl⟩
  irregularSynced := ⟨rfl, rfl, rfl, rfl, rfl⟩
  fecundityDutyCanonical := rfl
  moralNormsUpheld := rfl

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
@provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Canonical *In Brief* `B44` target predicate bundle instantiated positively.
-/
def canonicalMatrimonyInBriefPredicates :
    MatrimonyInBriefPredicates canonicalMatrimonyModel where
  inBrief1659_paulineMysterySummary :=
    canonicalMatrimonyModel.marriageInTheLord.signifiesChristAndChurchUnion = true
  inBrief1660_raisedCovenantDefinition :=
    canonicalMatrimonyModel.creationOrder.authoredByCreator = true ∧
    canonicalMatrimonyModel.matrimonialCovenant.bothSpousesBaptized = true ∧
    canonicalMatrimonyModel.matrimonialCovenant.orderedToGoodOfSpouses = true ∧
    canonicalMatrimonyModel.fecundityDuty.orderedToProcreation = true
  inBrief1661_sanctifiesTowardEternalLife :=
    canonicalMatrimonyModel.marriageInTheLord.signifiesChristAndChurchUnion = true ∧
    canonicalMatrimonyModel.graceEffect.perfectsConjugalLove = true ∧
    canonicalMatrimonyModel.graceEffect.strengthensIndissolubleUnity = true
  inBrief1662_irrevocableSelfGiftFormula :=
    canonicalMatrimonyModel.matrimonialCovenant.freeInformedConsent = true ∧
    canonicalMatrimonyModel.validConsentSample.graveExternalFearAbsent = true ∧
    canonicalMatrimonyModel.validConsentSample.mutualSelfGift = true
  inBrief1663_publicAssemblyFormula :=
    canonicalMatrimonyModel.ecclesiasticalForm.ministerReceivesInChurchName = true ∧
    canonicalMatrimonyModel.ecclesiasticalForm.witnessesPresent = true ∧
    canonicalMatrimonyModel.ecclesiasticalForm.celebratedInPublicLiturgy = true
  inBrief1664_triadExcludesCounterActs :=
    canonicalMatrimonyModel.matrimonialCovenant.unityMonogamous = true ∧
    canonicalMatrimonyModel.matrimonialCovenant.isAbsolutelyIndissoluble = true ∧
    canonicalMatrimonyModel.conjugalLove.opennessToFertility = true
  inBrief1665_childFaithEducationDuty :=
    canonicalMatrimonyModel.irregularSituation.contravenesDivineLaw = true ∧
    canonicalMatrimonyModel.divorcedRemarried.mayReceiveEucharisticCommunion = false ∧
    canonicalMatrimonyModel.divorcedRemarried.separatedFromChurch = false
  inBrief1666_domesticChurchDefinition :=
    adjPastoralAnchor_1655.span.cccId = 1655 ∧
    adjPastoralAnchor_1656.span.cccId = 1656 ∧
    adjPastoralAnchor_1657.span.cccId = 1657 ∧
    adjDomesticChurchProfile.exercisesBaptismalPriesthood = true

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Instantiated `IP-1900..IP-1907` bridge bundle closing *In Brief* `B44` over `Ω₀`.
-/
theorem canonicalMatrimonyBridges :
    MatrimonyBridges canonicalMatrimonyModel canonicalMatrimonyInBriefPredicates where
  ip1900 := { typologyCondensesToEph5Formula := fun h => h }
  ip1901 := { creationAndBaptismYieldCanonicalDefinition := fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩ }
  ip1902 := { graceAndSignYieldEternalSanctification := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1903 := { consentAndTotalityYieldIrrevocableFormula := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1904 := { liturgicalNormsYieldPublicSummary := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1905 := { threePropertiesFormExcludingTriad := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1906 := { irregularStatusRetainsParentalFaithDuty := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
  ip1907 := { promotePastoralHomeToDomesticChurchSummary := fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩ }

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Unbridged `B44` predicate instance where all eight external target propositions are false.
-/
def unbridgedMatrimonyInBriefPredicates :
    MatrimonyInBriefPredicates canonicalMatrimonyModel where
  inBrief1659_paulineMysterySummary := False
  inBrief1660_raisedCovenantDefinition := False
  inBrief1661_sanctifiesTowardEternalLife := False
  inBrief1662_irrevocableSelfGiftFormula := False
  inBrief1663_publicAssemblyFormula := False
  inBrief1664_triadExcludesCounterActs := False
  inBrief1665_childFaithEducationDuty := False
  inBrief1666_domesticChurchDefinition := False

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Closed *In Brief* `B44` entailment instantiated on the concrete `Ω₀` model and bridges.
-/
theorem canonical_matrimony_entails_inBrief_B44 :
    canonicalMatrimonyInBriefPredicates.inBrief1659_paulineMysterySummary ∧
    canonicalMatrimonyInBriefPredicates.inBrief1660_raisedCovenantDefinition ∧
    canonicalMatrimonyInBriefPredicates.inBrief1661_sanctifiesTowardEternalLife ∧
    canonicalMatrimonyInBriefPredicates.inBrief1662_irrevocableSelfGiftFormula ∧
    canonicalMatrimonyInBriefPredicates.inBrief1663_publicAssemblyFormula ∧
    canonicalMatrimonyInBriefPredicates.inBrief1664_triadExcludesCounterActs ∧
    canonicalMatrimonyInBriefPredicates.inBrief1665_childFaithEducationDuty ∧
    canonicalMatrimonyInBriefPredicates.inBrief1666_domesticChurchDefinition :=
  body_entails_matrimony_inBrief
    canonicalMatrimonyModel
    canonicalMatrimonyBody
    canonicalMatrimonyInBriefPredicates
    canonicalMatrimonyBridges

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
Non-redundancy witness confirming `unbridgedMatrimonyInBriefPredicates` rejects the
bridge bundle while `canonicalMatrimonyBody` continues to hold.
-/
theorem unbridged_matrimony_blocks_bridges :
    CanonicalMatrimonyBody canonicalMatrimonyModel ∧
    (MatrimonyBridges canonicalMatrimonyModel unbridgedMatrimonyInBriefPredicates → False) := by
  refine ⟨canonicalMatrimonyBody, ?_⟩
  intro hb
  exact hb.ip1900.typologyCondensesToEph5Formula rfl

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
Verifies that all ten shared ontological singletons, three `toSacramentalConfig`
exemplars, `Person` and all five ledger predicates (`personHasSanctifyingGrace`
reading `hasSanctifyingGrace`, never `isBaptized`), `Act`, `toKernelAct`, and
`faithfulMaritalConsentAct` project directly from `Ω₀` by `rfl`.
-/
theorem matrimony_projects_omega0_rfl :
    canonicalMatrimonyModel.trinity = Ω₀.trinity ∧
    canonicalMatrimonyModel.creator = Ω₀.creator ∧
    canonicalMatrimonyModel.creature = Ω₀.creature ∧
    canonicalMatrimonyModel.humanNature = Ω₀.humanNature ∧
    canonicalMatrimonyModel.privatio = Ω₀.privatio ∧
    canonicalMatrimonyModel.ecclesial = Ω₀.ecclesial ∧
    canonicalMatrimonyModel.eschatology = Ω₀.eschatology ∧
    canonicalMatrimonyModel.grace = Ω₀.grace ∧
    canonicalMatrimonyModel.freedom = Ω₀.freedom ∧
    canonicalMatrimonyModel.matrimonialCovenant = Ω₀.matrimonialCovenant ∧
    canonicalMatrimonyModel.exemplarSacramentalCfg =
      Ω₀.toSacramentalConfig .validSacramentalMatrimony ∧
    canonicalMatrimonyModel.exemplarNaturalCfg =
      Ω₀.toSacramentalConfig .validNaturalMatrimony ∧
    canonicalMatrimonyModel.exemplarInvalidNoConsentCfg =
      Ω₀.toSacramentalConfig .invalidMatrimonyNoConsent ∧
    canonicalMatrimonyModel.Person = Ω₀.Person ∧
    canonicalMatrimonyModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalMatrimonyModel.personHasBaptismalCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true) ∧
    canonicalMatrimonyModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalMatrimonyModel.personInValidLivingBond =
      (fun p => (Ω₀.personLedger p).isMarriedInCovenant = true) ∧
    canonicalMatrimonyModel.personOpenToFruitfulReception =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalMatrimonyModel.Act = Ω₀.Act ∧
    canonicalMatrimonyModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalMatrimonyModel.faithfulMaritalConsentAct = .faithfulMaritalConsentAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-1900..WIT-1902`) -/

/--
@non_trivial_witness id=WIT-1900 register=R2_SACRAMENTAL
Proves multi-element separation across Latin and Eastern marriage instances and
ministerial validity rules (`CCC 1623`), plus four-way tribunal classification
separating declared nullity from a standing bond after civil divorce (`CCC 1629`).
-/
theorem witness_matrimony_latin_eastern_and_tribunal_distinct :
    canonicalMatrimonyModel.sampleLatinInstance ≠
      canonicalMatrimonyModel.sampleEasternInstance ∧
    canonicalMatrimonyModel.latinMinisterNoBlessing.isValidMinisterialConferral = true ∧
    canonicalMatrimonyModel.easternMinisterNoBlessing.isValidMinisterialConferral = false ∧
    canonicalMatrimonyModel.easternMinisterDeaconOnly.isValidMinisterialConferral = false ∧
    canonicalMatrimonyModel.easternMinisterWithBlessing.isValidMinisterialConferral = true ∧
    canonicalMatrimonyModel.tribunalUnifiedOutcome ≠
      canonicalMatrimonyModel.civilDivorceStandingOutcome ∧
    canonicalMatrimonyModel.tribunalUnifiedOutcome ≠ .validMarriageDissolved ∧
    canonicalMatrimonyModel.civilDivorceStandingOutcome ≠ .validMarriageDissolved := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1901 register=R3_DEONTIC
Proves on `Ω₀.Person` and `Ω₀.Act` that disposed and undisposed spouses are distinct
baptized persons diverging on `hasSanctifyingGrace` (`true` vs. `false`), distinct
from the unbaptized partner sample, and that `Ω₀.toKernelAct .faithfulMaritalConsentAct`
is objectively morally good whereas `polygamyAct` and `divorceValidBondAct` are evil
and `remarriageInvincibleIgnoranceAct` separates objective evil from non-imputability.
-/
theorem witness_matrimony_omega0_grace_decoupling_and_consent_act :
    disposedSpouseSample ≠ undisposedSpouseSample ∧
    disposedSpouseSample ≠ unbaptizedPartnerSample ∧
    undisposedSpouseSample ≠ unbaptizedPartnerSample ∧
    (Ω₀.personLedger disposedSpouseSample).isBaptized = true ∧
    (Ω₀.personLedger undisposedSpouseSample).isBaptized = true ∧
    (Ω₀.personLedger disposedSpouseSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger undisposedSpouseSample).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger unbaptizedPartnerSample).isBaptized = false ∧
    (Ω₀.toKernelAct .faithfulMaritalConsentAct).evaluateObjective = .morallyGood ∧
    canonicalMatrimonyModel.polygamyAct.evaluateObjective = .morallyEvil ∧
    canonicalMatrimonyModel.divorceValidBondAct.evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .faithfulMaritalConsentAct).evaluateObjective ≠
      canonicalMatrimonyModel.polygamyAct.evaluateObjective ∧
    canonicalMatrimonyModel.remarriageInvincibleIgnoranceAct.evaluateObjective = .morallyEvil ∧
    canonicalMatrimonyModel.remarriageInvincibleIgnoranceAct.evaluateSubjectiveCulpability =
      .nonImputable := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    canonicalMatrimonyBody.polygamyActEvil,
    canonicalMatrimonyBody.divorceActEvil,
    ?_,
    canonicalMatrimonyBody.remarriageIgnoranceSplit.1,
    canonicalMatrimonyBody.remarriageIgnoranceSplit.2⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [canonicalMatrimonyBody.polygamyActEvil]; intro h; cases h

/--
@non_trivial_witness id=WIT-1902 register=R2_SACRAMENTAL
Proves non-collapse of Matrimony's non-character repeatability alongside absolute
ratified-consummated indissolubility (`CCC 1638..1640`), mixed-marriage permission
vs. disparity-of-cult dispensation (`CCC 1635`), consent defects (`CCC 1625..1628`),
and Trinitarian hypostasis distinctness sharing one indivisible Ousia.
-/
theorem witness_matrimony_non_character_indissoluble_and_mixed_disparity :
    canonicalMatrimonyModel.nonCharacterFlag = false ∧
    canonicalMatrimonyModel.repeatableAfterDeathFlag = true ∧
    canonicalMatrimonyModel.churchCanDissolveFlag = false ∧
    canonicalMatrimonyModel.validConsentSample ≠ canonicalMatrimonyModel.missingConsentSample ∧
    canonicalMatrimonyModel.validConsentSample.isValid = true ∧
    canonicalMatrimonyModel.missingConsentSample.isValid = false ∧
    canonicalMatrimonyModel.coercedConsentSample.isValid = false ∧
    canonicalMatrimonyModel.mixedNoPermissionCase.isValid = true ∧
    canonicalMatrimonyModel.mixedNoPermissionCase.isLicit = false ∧
    canonicalMatrimonyModel.disparityNoDispensationCase.isValid = false ∧
    canonicalMatrimonyModel.disparityWithDispensationCase.isValid = true ∧
    canonicalMatrimonyModel.disparityKernelCovenant.isSacramentalMarriage = false ∧
    canonicalMatrimonyModel.trinity.father ≠ canonicalMatrimonyModel.trinity.son ∧
    canonicalMatrimonyModel.trinity.ousiaOf canonicalMatrimonyModel.trinity.father =
      canonicalMatrimonyModel.trinity.ousiaOf canonicalMatrimonyModel.trinity.son := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;>
    intro h <;> cases h

end FormalCCC.Models.Pillar2.Matrimony
