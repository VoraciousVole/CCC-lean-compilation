import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist
import FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B40` bridge instantiation,
unbridged non-redundancy witness, and exact `= rfl` projection theorems for Cluster
`P2_09_SacramentOfEucharist` (`CCC 1322..1419`, Tier 1).

Verifies:
1. All 4 structures declared in `FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist`
   (`CanonicalSacramentOfEucharistModel`, `CanonicalSacramentOfEucharistBody`,
   `SacramentOfEucharistInBriefPredicates`, `SacramentOfEucharistBridges`) are
   instantiated over the shared concrete universe `Ω₀` (`T2-F12-05`).
2. Shared singletons (`trinity`, `analogical`, `hypostaticUnion`, `ecclesial`,
   `eschatology`, `kernelPresence`, `exemplarSacramentCfg`), `Person`,
   `personIsBaptized`, and `personHasSanctifyingGrace` project directly from `Ω₀` by
   `= rfl`, witnessed in top-level theorem `sacramentOfEucharist_projects_omega0_rfl`.
3. `personHasSanctifyingGrace` reads `(Ω₀.personLedger p).hasSanctifyingGrace = true`
   (never `isBaptized`), distinguishing `disposedPersonSample`
   (`⟨.adultConvert, .eucharisticCommunicantInGrace⟩`) from `undisposedPersonSample`
   (`Ω₀.stepAct disposedPersonSample .calumnyAct = ⟨.adultConvert, .confirmedMortalSinCharactersIntact⟩`)
   on the identical persistent `CanonicalPersonId`.
4. Four strict non-triviality witness theorems (`WIT-1820..WIT-1823`) prove
   multi-element carrier separation across transubstantiation substance/accidents,
   sacrificial victim/manner, `Ω₀.Person` worthy vs. unworthy communicants, the
   eight Christ presence modes, reception forms, and ecumenical orders boundaries.
-/

namespace FormalCCC.Models.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist
open FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers (`|D| > 1`) -/

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
Non-degenerate Eucharistic substance carrier separating unconsecrated bread and wine
from the substantial Body and Blood of Christ.
-/
inductive EucharistSubstance where
  | unconsecratedBreadAndWine
  | bodyAndBloodOfChrist
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
Non-degenerate Eucharistic accidents carrier distinguishing visible bread and wine
appearances preserved through transubstantiation.
-/
inductive EucharistAccidents where
  | breadSpeciesAppearance
  | wineSpeciesAppearance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
Non-degenerate victim carrier separating the one Christ offered on Calvary and in
the Eucharist from a merely symbolic substitute.
-/
inductive EucharistVictim where
  | oneChristHighPriestAndVictim
  | merelySymbolicSubstitute
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person Samples -/

/-- Disposed communicant sample in `Ω₀.Person`: baptized, confirmed, in grace. -/
def disposedCommunicantSample : Ω₀.Person :=
  ⟨.adultConvert, .eucharisticCommunicantInGrace⟩

/--
Undisposed communicant sample derived via `Ω₀.stepAct`: identical `.adultConvert`
identity, still baptized and confirmed, yet deprived of sanctifying grace by grave sin.
-/
def undisposedCommunicantSample : Ω₀.Person :=
  Ω₀.stepAct disposedCommunicantSample .calumnyAct

/-- Complete list of all 11 canonical Eucharistic titles (`CCC 1328..1332`). -/
def canonicalTitlesList : List EucharisticTitle :=
  [ .eucharistThanksgiving, .lordsSupper, .breakingOfBread, .synaxisAssembly
  , .memorialOfPassover, .holySacrifice, .divineLiturgy, .mostBlessedSacrament
  , .holyCommunion, .sanctaMedicineViaticum, .holyMassMissio ]

/-- Complete list of all 9 core liturgical parts (`CCC 1345..1355`). -/
def canonicalLiturgicalPartsList : List LiturgicalPart :=
  [ .assemblyGathering, .liturgyOfTheWord, .offertoryPresentation
  , .anaphoraPreface, .epiclesisInvocation, .institutionNarrative
  , .anamnesisAndIntercessions, .communionBanquet, .dismissalMission ]

/-- Complete list of all 4 adoration practices (`CCC 1378..1380`). -/
def canonicalAdorationPracticesList : List AdorationAct :=
  [ .genuflectionOrDeepBow, .tabernacleReservation
  , .solemnExpositionVisit, .communionProcession ]

/-- Complete list of all 7 Communion fruits (`CCC 1391..1397`). -/
def canonicalFruitsList : List CommunionFruit :=
  [ .deepenedUnionWithChrist, .spiritualLifePreserved, .separationFromSin
  , .venialSinsRemitted, .futureMortalSinsGuarded, .mysticalBodyUnity
  , .solidarityWithPoor ]

/-- Complete list of all 4 eschatological dimensions (`CCC 1402..1405`). -/
def canonicalEschatologicalList : List EschatologicalDimension :=
  [ .pledgeOfFutureGlory, .kingdomPassoverFulfillment
  , .veiledPresenceAwaitingParousia, .medicineOfImmortality ]

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B40`, & Bridge Instances -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
Concrete `CanonicalSacramentOfEucharistModel` projecting shared singletons,
`Person`, baptism/grace ledgers, and Eucharistic configuration directly from `Ω₀`.
-/
def canonicalSacramentOfEucharistModel : CanonicalSacramentOfEucharistModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  kernelPresence := Ω₀.eucharisticPresence
  exemplarSacramentCfg := Ω₀.toSacramentalConfig .validEucharistWorthy
  Person := Ω₀.Person
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personConsciousOfMortalSin := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = false
  personAbsolvedInPenance := fun p =>
    p.stage = .reconciledPostPenance ∨ p.stage = .confirmedReconciledPostPenance
  personInFullCommunion := fun p =>
    (Ω₀.personLedger p).communionStatus = .fullCatholicCommunion
  personHoldsCatholicFaith := fun _ => True
  personCanReceiveWorthily := fun p =>
    (Ω₀.personLedger p).isBaptized = true ∧
    (Ω₀.personLedger p).communionStatus = .fullCatholicCommunion ∧
    (Ω₀.personLedger p).hasSanctifyingGrace = true ∧
    (¬ ((Ω₀.personLedger p).hasSanctifyingGrace = false) ∨
      p.stage = .reconciledPostPenance ∨ p.stage = .confirmedReconciledPostPenance) ∧
    True
  disposedPersonSample := disposedCommunicantSample
  undisposedPersonSample := undisposedCommunicantSample
  SubstanceCarrier := EucharistSubstance
  priorSubstanceSample := .unconsecratedBreadAndWine
  consecratedSubstanceSample := .bodyAndBloodOfChrist
  AccidentsCarrier := EucharistAccidents
  priorAccidentsSample := .breadSpeciesAppearance
  consecratedAccidentsSample := .breadSpeciesAppearance
  presenceModeClaim := .substantialTransubstantiation
  ministerRoleClaim := .priest
  Victim := EucharistVictim
  crossVictim := .oneChristHighPriestAndVictim
  eucharistVictim := .oneChristHighPriestAndVictim
  crossManner := .bloodyOnCross
  altarManner := .unbloodySacramental
  modeIsSubstantialUnique := fun m => m = .inEucharisticSpecies
  wholeChristInPart := fun _ => True
  fullGraceUnderReceptionForm := fun _ => True
  moreCompleteMealSign := fun f => f = .bothKinds
  latinCommonForm := .breadAlone
  easternUsualForm := .bothKinds
  hasValidApostolicSuccession := fun
    | .catholicFullCommunion | .easternSeparatedChurch => True
    | .reformationEcclesialCommunity => False
  hasValidEucharist := fun
    | .catholicFullCommunion | .easternSeparatedChurch => True
    | .reformationEcclesialCommunity => False
  ordinaryIntercommunionAllowed := fun
    | .catholicFullCommunion => True
    | .easternSeparatedChurch | .reformationEcclesialCommunity => False
  graveNecessityPermitsAdmission := fun g r f d => g && r && f && d
  recognizedTitles := canonicalTitlesList
  liturgicalPartsPresent := canonicalLiturgicalPartsList
  adorationPractices := canonicalAdorationPracticesList
  fruitsPresent := canonicalFruitsList
  eschatologicalDimensions := canonicalEschatologicalList
  completesInitiationAfterBaptismAndConfirmation := True
  institutedAtLastSupper := True
  perpetuatesSacrificeOfCross := True
  isSourceAndSummitOfChristianLife := True
  otherSacramentsOrderedToIt := True
  signAndCauseOfEcclesialUnity := True
  anticipatesHeavenlyLiturgy := True
  summaryOfCatholicFaith := True
  breadAndWineCentralSigns := True
  christWordsAndSpiritEpiclesis := True
  lovingUntoTheEndWashingFeet := True
  attestedBySynopticsPaulAndJohn := True
  fulfillsOldCovenantPassover := True
  constitutesApostlesNewCovenantPriests := True
  commandToRepeatLiturgically := True
  apostolicBreakingOfBreadContinuity := True
  sundayResurrectionDayGathering := True
  pilgrimAdvanceUntilReturn := True
  attestedSinceJustinMartyr := True
  unifiesWordAndTable := True
  mirrorsEmmausJourney := True
  christPrincipalAgentThroughOrdained := True
  activeLaityAmenParticipation := True
  includesScriptureHomilyAndPrayers := True
  presentsBreadAndWineAtAltar := True
  includesAnaphoraPrefaceThanksgiving := True
  includesEpiclesisOnGiftsAndAssembly := True
  includesAnamnesisAndIntercessions := True
  includesLordsPrayerFractionAndCommunion := True
  ancientAdmissionRequiresFaithBaptismAndLife := True
  boundByLordsCommand := True
  offersCreationGiftsConverted := True
  isThanksgivingAndPraiseToFather := True
  makesPresentUniquePassover := True
  anamnesisMakesPresentNotBareMemory := True
  trulyPropitiatory := True
  appliesRedemptiveFruit := True
  churchParticipatesInHeadOffering := True
  unitesPopeAndLocalBishop := True
  presbyteriumAndDeaconsAssociated := True
  unitesMaryAndSaintsInGlory := True
  offeredForFaithfulDeparted := True
  churchOfferedInWhatSheOffers := True
  efficaciousWordAndSpiritConversion := True
  beginsAtConsecration := True
  persistsWhileSpeciesRemain := True
  breakingDoesNotDivideChrist := True
  sensesDetectChangeOfSubstance := False
  faithAssentsToSubstantialPresence := True
  reliesOnDivineAuthority := True
  christCannotLie := True
  worshipOfLatriaDue := True
  tabernacleForSickAndAdoration := True
  adorationDuringAndOutsideMass := True
  inseparablySacrificeAndBanquet := True
  altarRepresentsSacrificeAndTable := True
  lordInvitesToReceive := True
  requiresStateOfGraceAndExamination := True
  fastAndDemeanorRecommended := True
  frequentCommunionRecommended := True
  sundayAndAnnualPrecept := True
  servesAsViaticumAtDeath := True
  eucharistForgivesExistingMortalSin := False
  existingMortalSinProperToPenance := True
  mustRecognizeChristInPoor := True
  withholdingMercyDishonorsTable := True
  limitedEasternCommunionWithApproval := True
  reformationRetainsMemorialHope := True
  pledgeOfLifeToCome := True
  awaitsKingdomPassoverFulfillment := True
  presenceVeiledUntilParousia := True
  echoesMaranaThaInvocation := True
  medicineOfImmortality := True
  pastoralAnchorCount := 7

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
Constructive proof that `canonicalSacramentOfEucharistModel` satisfies every
doctrinal law in `CanonicalSacramentOfEucharistBody`.
-/
theorem canonicalSacramentOfEucharistBody :
    CanonicalSacramentOfEucharistBody canonicalSacramentOfEucharistModel where
  hypostaticTrinityMatch := rfl
  eschatologyNewHeavens := rfl
  kernelPresenceBaseEq := rfl
  kernelPresenceValid := rfl
  kernelPresenceWorthy := rfl
  substanceActuallyChanged := fun h => by cases h
  accidentsActuallyPreserved := rfl
  presenceModeTransubstantiation := rfl
  presenceModeMatchesKernel := rfl
  ministerRoleMatchesKernel := rfl
  oneIdenticalVictim := rfl
  crossMannerBloody := rfl
  altarMannerUnbloody := rfl
  distinctOfferingManner := fun h => by cases h
  substantialUniqueIffEucharist := fun _ => Iff.rfl
  allPartsHoldWholeChrist := fun _ => trivial
  breadAloneFullGrace := trivial
  bothKindsFullGrace := trivial
  bothKindsFullerSign := rfl
  breadAloneNotFullerSign := fun h => by cases h
  latinCommonBreadAlone := rfl
  easternCommonBothKinds := rfl
  worthyReceptionIff := fun _ => Iff.rfl
  disposedSampleWorthy := ⟨rfl, rfl, ⟨rfl, rfl, rfl, Or.inl (by intro h; cases h), trivial⟩⟩
  undisposedSampleBaptizedYetUnworthy :=
    ⟨rfl, (fun h => by cases h), rfl,
      (fun h => by rcases h with h1 | h2; exact nomatch h1; exact nomatch h2),
      (fun hw => by cases hw.2.2.1)⟩
  catholicHasSuccession := trivial
  easternHasSuccession := trivial
  reformationNoFullSuccession := id
  catholicValidEucharist := trivial
  easternValidEucharist := trivial
  reformationNoValidEucharist := id
  catholicOrdinaryIntercommunion := trivial
  easternNoOrdinaryIntercommunion := id
  reformationNoOrdinaryIntercommunion := id
  graveNecessityFormula := fun _ _ _ _ => rfl
  allTitlesCovered := rfl
  allCoreLiturgicalPartsCovered := rfl
  allAdorationPracticesCovered := rfl
  allFruitsCovered := rfl
  allEschatologicalDimensionsCovered := rfl
  hCompletesInitiation := trivial
  hInstitutedAtLastSupper := trivial
  hPerpetuatesCross := trivial
  hSourceAndSummit := trivial
  hOtherSacramentsOrdered := trivial
  hSignCauseUnity := trivial
  hAnticipatesHeavenly := trivial
  hSummaryOfFaith := trivial
  hBreadAndWineSigns := trivial
  hWordsAndEpiclesis := trivial
  hLovingUntoEnd := trivial
  hAttestedNT := trivial
  hFulfillsPassover := trivial
  hApostlesPriests := trivial
  hRepeatCommand := trivial
  hApostolicContinuity := trivial
  hSundayGathering := trivial
  hPilgrimAdvance := trivial
  hJustinWitness := trivial
  hUnifiesWordTable := trivial
  hMirrorsEmmaus := trivial
  hChristPrincipalAgent := trivial
  hActiveLaityAmen := trivial
  hScriptureHomilyPrayers := trivial
  hPresentsBreadWine := trivial
  hAnaphoraPreface := trivial
  hEpiclesisGiftsAssembly := trivial
  hAnamnesisIntercessions := trivial
  hLordsPrayerFractionCommunion := trivial
  hAncientAdmission := trivial
  hBoundByCommand := trivial
  hOffersCreationGifts := trivial
  hThanksgivingToFather := trivial
  hMakesPresentPassover := trivial
  hAnamnesisNotBareMemory := trivial
  hTrulyPropitiatory := trivial
  hAppliesRedemptiveFruit := trivial
  hChurchParticipates := trivial
  hUnitesPopeBishop := trivial
  hPresbyteriumDeacons := trivial
  hUnitesMarySaints := trivial
  hOfferedForDeparted := trivial
  hChurchOfferedInOffering := trivial
  hEfficaciousConversion := trivial
  hBeginsAtConsecration := trivial
  hPersistsWhileSpecies := trivial
  hBreakingNotDivide := trivial
  hSensesFailToDetect := id
  hFaithAssents := trivial
  hReliesDivineAuth := trivial
  hChristCannotLie := trivial
  hLatriaDue := trivial
  hTabernacleSick := trivial
  hAdorationDuringOutside := trivial
  hInseparablySacrificeBanquet := trivial
  hAltarSacrificeTable := trivial
  hLordInvites := trivial
  hRequiresGraceExam := trivial
  hFastDemeanor := trivial
  hFrequentRecommended := trivial
  hSundayAnnualPrecept := trivial
  hViaticum := trivial
  hDoesNotForgiveExistingMortal := id
  hExistingMortalProperToPenance := trivial
  hRecognizeChristInPoor := trivial
  hWithholdingMercyDishonors := trivial
  hLimitedEastern := trivial
  hReformationMemorialHope := trivial
  hPledgeGlory := trivial
  hKingdomFulfillment := trivial
  hVeiledUntilParousia := trivial
  hMaranaTha := trivial
  hMedicineImmortality := trivial
  hPastoralCountSeven := rfl

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Canonical *In Brief* `B40` target predicate bundle over `Ω₀`.
-/
def canonicalEucharistInBriefPredicates :
    SacramentOfEucharistInBriefPredicates canonicalSacramentOfEucharistModel where
  inBrief1406_citesJohnSixEternalLife :=
    canonicalSacramentOfEucharistModel.lordInvitesToReceive ∧
    canonicalSacramentOfEucharistModel.medicineOfImmortality
  inBrief1413_tridentineDogmaticTransubstantiation :=
    Ω₀.eucharisticPresence.transubstantiation.presenceMode = .substantialTransubstantiation ∧
    canonicalSacramentOfEucharistModel.priorSubstanceSample ≠
      canonicalSacramentOfEucharistModel.consecratedSubstanceSample
  inBrief1414_reparationForSinsAndBenefits :=
    canonicalSacramentOfEucharistModel.trulyPropitiatory ∧
    canonicalSacramentOfEucharistModel.offeredForFaithfulDeparted
  inBrief1417_minimumOncePerYearEasterObligation :=
    canonicalSacramentOfEucharistModel.frequentCommunionRecommended ∧
    canonicalSacramentOfEucharistModel.sundayAndAnnualPrecept
  inBrief1418_visitExpressesGratitudeLoveDuty :=
    adjPastoralAnchor_1380.node.cccId = 1380 ∧
    canonicalSacramentOfEucharistModel.worshipOfLatriaDue ∧
    canonicalSacramentOfEucharistModel.tabernacleForSickAndAdoration
  inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly :=
    Ω₀.eschatology.newHeavensAndNewEarth = true ∧
    canonicalSacramentOfEucharistModel.pledgeOfLifeToCome ∧
    canonicalSacramentOfEucharistModel.unitesMaryAndSaintsInGlory

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Instantiated `IP-1820..IP-1825` bridge bundle closing *In Brief* `B40` over `Ω₀`.
-/
theorem canonicalSacramentOfEucharistBridges :
    SacramentOfEucharistBridges
      canonicalSacramentOfEucharistModel
      canonicalEucharistInBriefPredicates where
  ip1820 := { invitationAndImmortalityYieldJohnSixClaim := fun hi hm => ⟨hi, hm⟩ }
  ip1821 := { conversionAndEnduringSpeciesYieldDogmaticTerm := fun hm hc _ => ⟨hm, hc⟩ }
  ip1822 := { propitiationAndDepartedYieldReparationAndBenefits := fun hp hd => ⟨hp, hd⟩ }
  ip1823 := { recommendationAndPreceptYieldAnnualMinimum := fun hr hp => ⟨hr, hp⟩ }
  ip1824 := { latriaAndReservationYieldVisitDuty := fun ha hl ht => ⟨ha, hl, ht⟩ }
  ip1825 := { pledgeAndHeavenlyUnionYieldHeartIdentification := fun hn hp hu => ⟨hn, hp, hu⟩ }

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Unbridged `B40` predicate instance setting every external bridge conclusion to `False`,
witnessing that `Body` alone does not discharge `IP-1820..IP-1825`.
-/
def unbridgedEucharistInBriefPredicates :
    SacramentOfEucharistInBriefPredicates canonicalSacramentOfEucharistModel where
  inBrief1406_citesJohnSixEternalLife := False
  inBrief1413_tridentineDogmaticTransubstantiation := False
  inBrief1414_reparationForSinsAndBenefits := False
  inBrief1417_minimumOncePerYearEasterObligation := False
  inBrief1418_visitExpressesGratitudeLoveDuty := False
  inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly := False

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Closed *In Brief* `B40` entailment theorem instantiated on the concrete `Ω₀` model.
-/
theorem canonical_eucharist_entails_inBrief_B40 :
    (canonicalSacramentOfEucharistModel.lordInvitesToReceive ∧
      canonicalEucharistInBriefPredicates.inBrief1406_citesJohnSixEternalLife) ∧
    (canonicalSacramentOfEucharistModel.isSourceAndSummitOfChristianLife ∧
      canonicalSacramentOfEucharistModel.churchParticipatesInHeadOffering ∧
      canonicalSacramentOfEucharistModel.isThanksgivingAndPraiseToFather) ∧
    (canonicalSacramentOfEucharistModel.unifiesWordAndTable ∧
      canonicalSacramentOfEucharistModel.includesScriptureHomilyAndPrayers ∧
      canonicalSacramentOfEucharistModel.includesAnaphoraPrefaceThanksgiving ∧
      canonicalSacramentOfEucharistModel.includesLordsPrayerFractionAndCommunion) ∧
    (canonicalSacramentOfEucharistModel.makesPresentUniquePassover ∧
      canonicalSacramentOfEucharistModel.eucharistVictim =
        canonicalSacramentOfEucharistModel.crossVictim) ∧
    (canonicalSacramentOfEucharistModel.christPrincipalAgentThroughOrdained ∧
      canonicalSacramentOfEucharistModel.kernelPresence.ministerInPersonaChristiCapitis = true ∧
      canonicalSacramentOfEucharistModel.eucharistVictim =
        canonicalSacramentOfEucharistModel.crossVictim) ∧
    (canonicalSacramentOfEucharistModel.ministerRoleClaim = .bishop ∨
      canonicalSacramentOfEucharistModel.ministerRoleClaim = .priest) ∧
    (canonicalSacramentOfEucharistModel.kernelPresence.wheatBreadUsed = true ∧
      canonicalSacramentOfEucharistModel.kernelPresence.grapeWineUsed = true ∧
      canonicalSacramentOfEucharistModel.kernelPresence.epiclesisInvoked = true ∧
      canonicalSacramentOfEucharistModel.kernelPresence.wordsOfInstitutionSpoken = true) ∧
    (canonicalSacramentOfEucharistModel.presenceModeClaim = .substantialTransubstantiation ∧
      canonicalSacramentOfEucharistModel.priorSubstanceSample ≠
        canonicalSacramentOfEucharistModel.consecratedSubstanceSample ∧
      canonicalSacramentOfEucharistModel.consecratedAccidentsSample =
        canonicalSacramentOfEucharistModel.priorAccidentsSample ∧
      canonicalEucharistInBriefPredicates.inBrief1413_tridentineDogmaticTransubstantiation) ∧
    (canonicalSacramentOfEucharistModel.offeredForFaithfulDeparted ∧
      canonicalEucharistInBriefPredicates.inBrief1414_reparationForSinsAndBenefits) ∧
    (canonicalSacramentOfEucharistModel.requiresStateOfGraceAndExamination ∧
      (∀ p : canonicalSacramentOfEucharistModel.Person,
        canonicalSacramentOfEucharistModel.personCanReceiveWorthily p →
        canonicalSacramentOfEucharistModel.personHasSanctifyingGrace p) ∧
      (¬ canonicalSacramentOfEucharistModel.personCanReceiveWorthily
        canonicalSacramentOfEucharistModel.undisposedPersonSample)) ∧
    (canonicalSacramentOfEucharistModel.fruitsPresent.contains .deepenedUnionWithChrist = true ∧
      canonicalSacramentOfEucharistModel.fruitsPresent.contains .venialSinsRemitted = true ∧
      canonicalSacramentOfEucharistModel.fruitsPresent.contains .futureMortalSinsGuarded = true ∧
      canonicalSacramentOfEucharistModel.fruitsPresent.contains .mysticalBodyUnity = true ∧
      (¬ canonicalSacramentOfEucharistModel.eucharistForgivesExistingMortalSin)) ∧
    (canonicalSacramentOfEucharistModel.frequentCommunionRecommended ∧
      canonicalSacramentOfEucharistModel.sundayAndAnnualPrecept ∧
      canonicalEucharistInBriefPredicates.inBrief1417_minimumOncePerYearEasterObligation) ∧
    (canonicalSacramentOfEucharistModel.worshipOfLatriaDue ∧
      canonicalEucharistInBriefPredicates.inBrief1418_visitExpressesGratitudeLoveDuty) ∧
    (canonicalSacramentOfEucharistModel.pledgeOfLifeToCome ∧
      canonicalSacramentOfEucharistModel.unitesMaryAndSaintsInGlory ∧
      canonicalEucharistInBriefPredicates.inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly) :=
  body_entails_sacramentOfEucharist_inBrief
    canonicalSacramentOfEucharistBody
    canonicalSacramentOfEucharistBridges

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Non-redundancy witness confirming `unbridgedEucharistInBriefPredicates` rejects the
bridge bundle while `canonicalSacramentOfEucharistBody` holds.
-/
theorem unbridged_eucharist_blocks_bridges :
    CanonicalSacramentOfEucharistBody canonicalSacramentOfEucharistModel ∧
    (SacramentOfEucharistBridges
      canonicalSacramentOfEucharistModel
      unbridgedEucharistInBriefPredicates → False) := by
  refine ⟨canonicalSacramentOfEucharistBody, ?_⟩
  intro hb
  exact hb.ip1820.invitationAndImmortalityYieldJohnSixClaim trivial trivial

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
Verifies that all shared singletons, `Person`, baptism/grace ledgers, and exemplar
Eucharistic configuration project directly from `Ω₀` by `rfl`.
-/
theorem sacramentOfEucharist_projects_omega0_rfl :
    canonicalSacramentOfEucharistModel.trinity = Ω₀.trinity ∧
    canonicalSacramentOfEucharistModel.analogical = Ω₀.analogical ∧
    canonicalSacramentOfEucharistModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalSacramentOfEucharistModel.ecclesial = Ω₀.ecclesial ∧
    canonicalSacramentOfEucharistModel.eschatology = Ω₀.eschatology ∧
    canonicalSacramentOfEucharistModel.kernelPresence = Ω₀.eucharisticPresence ∧
    canonicalSacramentOfEucharistModel.exemplarSacramentCfg =
      Ω₀.toSacramentalConfig .validEucharistWorthy ∧
    canonicalSacramentOfEucharistModel.Person = Ω₀.Person ∧
    canonicalSacramentOfEucharistModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalSacramentOfEucharistModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-1820..WIT-1823`) -/

/--
@non_trivial_witness id=WIT-1820 register=R1_ONTOLOGY
Proves non-collapse across Eucharistic substance and accidents carriers, distinct
bloody vs. unbloody offering manners of the single victim, and distinct Trinitarian
hypostases sharing one indivisible divine Ousia (`CCC 1367, 1376`).
-/
theorem witness_eucharist_substance_accidents_and_victim_distinct :
    canonicalSacramentOfEucharistModel.priorSubstanceSample ≠
      canonicalSacramentOfEucharistModel.consecratedSubstanceSample ∧
    EucharistAccidents.breadSpeciesAppearance ≠ EucharistAccidents.wineSpeciesAppearance ∧
    EucharistVictim.oneChristHighPriestAndVictim ≠ EucharistVictim.merelySymbolicSubstitute ∧
    canonicalSacramentOfEucharistModel.eucharistVictim =
      canonicalSacramentOfEucharistModel.crossVictim ∧
    canonicalSacramentOfEucharistModel.crossManner ≠
      canonicalSacramentOfEucharistModel.altarManner ∧
    canonicalSacramentOfEucharistModel.trinity.father ≠
      canonicalSacramentOfEucharistModel.trinity.son ∧
    canonicalSacramentOfEucharistModel.trinity.ousiaOf
        canonicalSacramentOfEucharistModel.trinity.father =
      canonicalSacramentOfEucharistModel.trinity.ousiaOf
        canonicalSacramentOfEucharistModel.trinity.son := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1821 register=R3_DEONTIC
Proves on `Ω₀.Person` that `disposedCommunicantSample` and
`undisposedCommunicantSample` (derived via `Ω₀.stepAct ... .calumnyAct`) share the
identical persistent `.adultConvert` identity, are distinct lifecycle states, are
both baptized and confirmed, yet diverge on `hasSanctifyingGrace` (`true` vs. `false`)
and worthy reception eligibility (`CCC 1385, 1415`).
-/
theorem witness_eucharist_omega0_worthy_vs_unworthy_communicant :
    disposedCommunicantSample ≠ undisposedCommunicantSample ∧
    disposedCommunicantSample.id = undisposedCommunicantSample.id ∧
    disposedCommunicantSample.id = .adultConvert ∧
    (Ω₀.personLedger disposedCommunicantSample).isBaptized = true ∧
    (Ω₀.personLedger undisposedCommunicantSample).isBaptized = true ∧
    (Ω₀.personLedger undisposedCommunicantSample).hasIndelibleConfirmationCharacter = true ∧
    (Ω₀.personLedger disposedCommunicantSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger undisposedCommunicantSample).hasSanctifyingGrace = false ∧
    canonicalSacramentOfEucharistModel.personCanReceiveWorthily disposedCommunicantSample ∧
    (canonicalSacramentOfEucharistModel.personCanReceiveWorthily
      undisposedCommunicantSample → False) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, Or.inl (by intro h; cases h), trivial⟩,
    fun hw => by cases hw.2.2.1⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-1822 register=R1_ONTOLOGY
Proves non-collapse of the eight Christ presence modes, reception form distinction,
and ecumenical apostolic-succession asymmetry (`CCC 1374, 1390, 1399..1400`).
-/
theorem witness_eucharist_presence_modes_forms_and_ecumenism_distinct :
    ((.inEucharisticSpecies : ChristPresenceMode) ≠ .inWord) ∧
    ((.inPrayer : ChristPresenceMode) ≠ .inGatheredAssembly) ∧
    ((.inMassSacrifice : ChristPresenceMode) ≠ .inMinister) ∧
    canonicalSacramentOfEucharistModel.latinCommonForm ≠
      canonicalSacramentOfEucharistModel.easternUsualForm ∧
    ((.catholicFullCommunion : EcclesialCommunityKind) ≠ .easternSeparatedChurch) ∧
    ((.easternSeparatedChurch : EcclesialCommunityKind) ≠ .reformationEcclesialCommunity) ∧
    canonicalSacramentOfEucharistModel.hasValidEucharist .easternSeparatedChurch ∧
    (canonicalSacramentOfEucharistModel.hasValidEucharist
      .reformationEcclesialCommunity → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, id⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1823 register=R2_SACRAMENTAL
Proves strict cardinality separation across recognized Eucharistic titles (`11 > 1`),
core liturgical parts (`9 > 1`), adoration practices (`4 > 1`), Communion fruits
(`7 > 1`), and eschatological dimensions (`4 > 1`).
-/
theorem witness_eucharist_catalog_cardinalities_gt_one :
    1 < canonicalSacramentOfEucharistModel.recognizedTitles.length ∧
    1 < canonicalSacramentOfEucharistModel.liturgicalPartsPresent.length ∧
    1 < canonicalSacramentOfEucharistModel.adorationPractices.length ∧
    1 < canonicalSacramentOfEucharistModel.fruitsPresent.length ∧
    1 < canonicalSacramentOfEucharistModel.eschatologicalDimensions.length ∧
    canonicalSacramentOfEucharistModel.pastoralAnchorCount = 7 := by
  refine ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    rfl⟩

end FormalCCC.Models.Pillar2.SacramentOfEucharist
