import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.ImplicitPremises.Baptism
import FormalCCC.Adjudicated.Pillar2.Baptism

/-!
Constructive non-trivial consistency model (`|Person| = 10 > 1`), distinct
`SacramentalOutcome` state witnesses, *In Brief* `IP-020`..`IP-036` bridge
instantiation, and unbridged countermodel for Pilot 2 (`P2_07_SacramentOfBaptism`,
`CCC 1213..1284`).

Verifies:
1. All 2 structures declared in `FormalCCC.Adjudicated.Pillar2.Baptism`
   (`CanonicalBaptismModel` and `BaptismInBriefPredicates`) are constructively
   inhabited with zero `sorry` and zero custom axioms.
2. All 5 `R4_PASTORAL` structural anchors (`[1217, 1218, 1219, 1221, 1222]`) are
   instantiated from `Adjudicated.Pillar2.Baptism.adjudicatedPastoralAnchors`.
3. Positive non-triviality witness theorems (`WIT-020`, `WIT-021`) prove explicit
   `≠` distinctness across 10 `Person` roles and 4+ `SacramentalOutcome` states
   (plus distinct `ExtraordinaryGraceWitness` channels).
4. `BaptismImplicitPremiseBundle` (`IP-020`..`IP-036`) closes `InBriefB38Prop` on the
   canonical model, while an unbridged `BaptismInBriefPredicates` instance produces
   explicit countermodels (`¬ InBrief1277Prop`, `¬ InBrief1280Prop`,
   `¬ InBrief1283Prop`, `¬ InBriefB38Prop`), proving non-redundancy of the bridges.
-/

namespace FormalCCC.Models.Pillar2.Baptism

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Baptism
open FormalCCC.Adjudicated.Pillar2.Baptism

/-! ## Section 1: Concrete 10-Element Person Domain (`|Person| = 10 > 1`) -/

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL
@provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Concrete ten-element person carrier witnessing non-collapse across baptized adults
(fruitful vs. unfruitful under moral obstacle), separated validly baptized Christians,
baptized and unbaptized children, living and deceased catechumens, unbaptized martyrs,
sincere non-Gospel truth-seekers, and deceased unbaptized infants.
-/
inductive BaptismModelPerson where
  | validFruitfulAdult
  | validUnfruitfulSinner
  | separatedBaptizedChristian
  | baptizedChild
  | livingCatechumen
  | unbaptizedLivingChild
  | unbaptizedMartyr
  | deceasedCatechumen
  | truthSeeker
  | deceasedUnbaptizedInfant
  deriving DecidableEq, Repr, BEq

/-- Living status predicate for `BaptismModelPerson` (`CCC 1246`). -/
def personIsLiving : BaptismModelPerson → Bool
  | .validFruitfulAdult => true
  | .validUnfruitfulSinner => true
  | .separatedBaptizedChristian => true
  | .baptizedChild => true
  | .livingCatechumen => true
  | .unbaptizedLivingChild => true
  | .truthSeeker => true
  | .unbaptizedMartyr => false
  | .deceasedCatechumen => false
  | .deceasedUnbaptizedInfant => false

/-- Valid sacramental Baptism reception status (`CCC 1246, 1272`). -/
def personIsBaptized : BaptismModelPerson → Bool
  | .validFruitfulAdult => true
  | .validUnfruitfulSinner => true
  | .separatedBaptizedChristian => true
  | .baptizedChild => true
  | _ => false

/-- Active sanctifying grace status separating fruitful recipients from sinners with `obex` (`CCC 1266, 1272`). -/
def personHasSanctifyingGrace : BaptismModelPerson → Bool
  | .validFruitfulAdult => true
  | .separatedBaptizedChristian => true
  | .baptizedChild => true
  | _ => false

/-- Catechumen status (`CCC 1247..1249, 1259`). -/
def personIsCatechumen : BaptismModelPerson → Bool
  | .livingCatechumen => true
  | .deceasedCatechumen => true
  | _ => false

/-- Child status (`CCC 1250..1255, 1261`). -/
def personIsChild : BaptismModelPerson → Bool
  | .baptizedChild => true
  | .unbaptizedLivingChild => true
  | .deceasedUnbaptizedInfant => true
  | _ => false

/-- Gospel proclamation and capacity to ask for Baptism (`CCC 1257`). -/
def personGospelProclaimedAndCouldAsk : BaptismModelPerson → Bool
  | .validFruitfulAdult => true
  | .validUnfruitfulSinner => true
  | .separatedBaptizedChristian => true
  | .livingCatechumen => true
  | .deceasedCatechumen => true
  | _ => false

/-- Salvific attainment status across ordinary and extraordinary paths (`CCC 1257..1261, 1272`). -/
def personCanBeSaved : BaptismModelPerson → Bool
  | .validFruitfulAdult => true
  | .separatedBaptizedChristian => true
  | .baptizedChild => true
  | .unbaptizedMartyr => true
  | .deceasedCatechumen => true
  | .truthSeeker => true
  | _ => false

/-- Visible/sacramental ecclesial communion classification (`CCC 1249, 1271`). -/
def personCommunionStatus :
    BaptismModelPerson → FormalCCC.BlindA.Pillar2.Baptism.EcclesialCommunionStatus
  | .validFruitfulAdult => .fullCatholicCommunion
  | .validUnfruitfulSinner => .fullCatholicCommunion
  | .baptizedChild => .fullCatholicCommunion
  | .separatedBaptizedChristian => .imperfectBaptismalCommunion
  | .livingCatechumen => .catechumenHouseholdUnion
  | .deceasedCatechumen => .catechumenHouseholdUnion
  | _ => .outsideVisibleCommunion

/-! ## Section 2: Constructive Sub-Structures (`CCC 1213..1274`) -/

/--
@provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL
Active `SupernaturalLife` organism bestowed at fruitful Baptism (`CCC 1266`).
-/
def canonicalGraceLife : SupernaturalLife :=
  { grace :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/--
@provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
Canonical extraordinary witness for Baptism of blood (`CCC 1258`).
-/
def canonicalBloodWitness : ExtraordinaryGraceWitness :=
  { mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/--
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
Canonical extraordinary witness for Baptism by explicit desire (`CCC 1259`).
-/
def canonicalExplicitDesireWitness : ExtraordinaryGraceWitness :=
  { mode := .explicitDesire
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/--
@provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL
Canonical extraordinary witness for Baptism by implicit desire (`CCC 1260`).
-/
def canonicalImplicitDesireWitness : ExtraordinaryGraceWitness :=
  { mode := .implicitDesire
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1214 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1215 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1216 span=0..908 register=R2_SACRAMENTAL
@provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL
@provenance ccc_id=1223 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1224 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1225 span=0..643 register=R2_SACRAMENTAL
@provenance ccc_id=1226 span=0..680 register=R2_SACRAMENTAL
@provenance ccc_id=1227 span=0..530 register=R2_SACRAMENTAL
@provenance ccc_id=1228 span=0..223 register=R2_SACRAMENTAL
@provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL
@provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL
@provenance ccc_id=1231 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1232 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL
@provenance ccc_id=1236 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1237 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1238 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
@provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL
Constructive witness for `BaptismOriginsAndRites` (`CCC 1213..1245`).
-/
def canonicalOrigins : FormalCCC.BlindA.Pillar2.Baptism.BaptismOriginsAndRites where
  isBasisAndGatewayOfChristianLife := True
  isDoorToOtherSacraments := True
  baptismIsBirthIntoNewLife := True
  immersionSignifiesDeathBurialAndResurrectionWithChrist := True
  washingOfRegenerationRequiredForKingdom := True
  patristicTitlesIncludeEnlightenmentAndSeal := True
  conferredOnThoseBringingNothingOfOwn := True
  waterSymbolizesAspect := fun _ => True
  christFulfilledPrefigurationsAtJordan := True
  greatCommissionMakeDisciplesAllNations := True
  greatCommissionBaptizeInTrinitarianName := True
  greatCommissionTeachAllChristCommanded := True
  christKenoticJordanManifestedTrinity := True
  paschalCrossBloodAndWaterOpenedFountain := True
  pentecostCelebratedBaptismConnectedWithFaith := True
  paulineBathPurifiesJustifiesSanctifies := True
  wordBroughtToWaterBecomesSacrament := True
  apostolicInitiationIncludesStage := fun _ => True
  catechumenateHistoricalPreparatoryRites := True
  infantBaptismRequiresPostBaptismalCatechumenate := True
  vaticanIIRestoredAdultCatechumenateAndAdaptation := True
  initiationAccomplishedByTriad := fun _ => True
  riteSequencingDistinguished := fun tr immediate =>
    ((tr == .easternRite && immediate == true) ||
     (tr == .latinRite && immediate == false)) = true
  ritesSignifyAndBringAboutGrace := True
  thresholdSignOfCrossMarksOwnership := True
  wordProclamationElicitsFaithResponse := True
  preBaptismalExorcismRenunciationProfession := True
  baptismalWaterConsecratedByEpiclesis := True
  essentialRiteSignifiesDeathToSinAndTrinityEntry := True
  essentialWaterValid := fun m => m.isTripleEssentialMode = true
  essentialFormulaValid := fun tr f =>
    ((tr == .latinRite && f == .latinActive true) ||
     (tr == .easternRite && f == .easternPassive)) = true
  postBaptismalRiteObserved := fun _ => True
  confirmationConfirmsAndCompletesBaptismAnointing := True
  neophyteChildOfGodEntitledToPrayOurFather := True
  eucharistFeedsNewLifeWithBodyAndBlood := True
  solemnBlessingAndMothersBlessingConclude := True
  basisAndNewLifeHold := by repeat (first | constructor | trivial)
  institutionAndGreatCommissionHold := by repeat (first | constructor | trivial)
  catechumenateAndCelebrationHold := by repeat (first | constructor | trivial)
  waterAspectsComplete := fun _ => trivial
  initiationStagesComplete := fun _ => trivial
  triadComplete := fun _ => trivial
  sequencingRecorded := ⟨by decide, by decide⟩
  tripleWaterModesValid := ⟨rfl, rfl⟩
  trinitarianFormulasValid := ⟨by decide, by decide, by intro tr; cases tr <;> decide⟩
  postRitesComplete := fun _ => trivial

/-- Constructive Blind B institution witness (`CCC 1213..1228`). -/
def canonicalInstitutionB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalInstitutionAndMeaning :=
  { basisOfChristianLifeAndDoorToSacraments := true
    regenerationThroughWaterInWord := true
    plungeSymbolizesBurialAndResurrection := true
    washingSignifiesAndEffectsBirthOfWaterAndSpirit := true
    enlightenmentAndGratuitousGiftWithoutPriorMerit := true
    waterSymbolizesLifeAndDeathWithChrist := true
    fulfillsOTPrefigurationsAndJordanBaptism := true
    mandateMt28MakeDisciplesBaptizeTrinityTeachAll := true
    kenoticSubmissionAndTrinitarianManifestation := true
    passoverCrossOpenedFountainOfBaptism := true
    pentecostPreachingAndFaithLinkedAdministration := true
    paulineCommunionInDeathBurialResurrection := true
    wordJoinedToMaterialWaterMakesSacrament := true }

/-- Constructive Blind B initiation witness (`CCC 1229..1249`). -/
def canonicalInitiationB : FormalCCC.BlindB.Pillar2.Baptism.InitiationEconomyAndCatechumenate :=
  { essentialElementsWordConversionFaithBaptismSpiritEucharist := true
    historicalPreparatoryCatechumenateRites := true
    infantBaptismRequiresPostBaptismalCatechumenate := true
    vaticanIIRestoredAdultCatechumenateRCIA := true
    triadBaptismConfirmationEucharistAccomplishesInitiation := true
    confirmationCompletesBaptismalAnointing := true
    eucharistFeedsWithBodyAndBloodOfChrist := true
    adultCatechumenateDisposesForAllThreeSacraments := true
    catechumenateMaturesFaithInEcclesialUnion := true
    catechumensAlreadyJoinedToChurchHousehold := true }

/-- Constructive Blind B rites profile witness (`CCC 1234..1245`). -/
def canonicalRitesB : FormalCCC.BlindB.Pillar2.Baptism.CelebrationRitesProfile :=
  { ritesSignifyAndEffectGrace := true
    signOfCrossAtThreshold := true
    wordProclamationElicitsFaith := true
    exorcismAnointingAndSatanRenunciation := true
    waterConsecratedByEpiclesis := true
    postBaptismalChrismSignifiesSpirit := true
    whiteGarmentCandleAndOurFatherEntitlement := true
    solemnConcludingAndMaternalBlessing := true }

/-- Constructive Blind B infant Baptism witness (`CCC 1250..1255`). -/
def canonicalInfantDoctrineB : FormalCCC.BlindB.Pillar2.Baptism.InfantBaptismAndFaithEconomy :=
  { childrenBornInOriginalSinNeedNewBirthToFreedom := true
    sheerGratuitousnessOfGraceManifestInInfants := true
    parentsAndChurchObligedNotToDenyEarlyBaptism := true
    accordsWithParentalNurtureOfGodEntrustedLife := true
    immemorialTraditionExplicitSecondCenturyPlausibleApostolic := true
    faithLivesWithinChurchCommunityGodparentAsksFaith := true
    faithMustGrowPostBaptismWithAnnualEasterRenewal := true
    parentsGodparentsAndCommunityBearEcclesialOfficium := true }

/-- Constructive Blind B necessity & extraordinary economy witness (`CCC 1257..1261`). -/
def canonicalNecessityB : FormalCCC.BlindB.Pillar2.Baptism.NecessityAndExtraordinaryEconomy :=
  { necessaryByLordsWillForProclaimedHearersAbleToAsk := true
    churchKnowsNoOtherAssuredOrdinaryMeans := true
    godBoundSalvationToSacramentYetIsNotBoundBySacraments := true
    baptismOfBloodMartyrdomWitness := canonicalBloodWitness
    bloodWitnessValid := ⟨rfl, rfl⟩
    catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation := true
    spiritOffersPaschalMysteryToAllInWayKnownToGod := true
    ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved := true
    implicitDesirePresumedForSuchSincereSeekers := true
    unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope := true
    urgentCallNotToHinderLivingChildrenFromBaptism := true }

/-- Constructive Blind B grace effects witness (`CCC 1262..1266`). -/
def canonicalGraceB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalGraceEffects :=
  { principalEffectsPurificationAndSpiritNewBirth := true
    originalAndAllPersonalSinsForgiven := true
    allPunishmentForSinRemittedNoKingdomImpediment := true
    temporalConsequencesAndConcupiscenceRemainHarmlessWithGrace := true
    newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit := true
    supernaturalLife := canonicalGraceLife
    spiritGiftsAndMoralVirtueRootsEstablished := true }

/-- Constructive Blind B ecclesial incorporation witness (`CCC 1267..1271`). -/
def canonicalEcclesialB : FormalCCC.BlindB.Pillar2.Baptism.EcclesialIncorporationEffects :=
  { memberOfChristIncorporatedIntoUniversalChurch := true
    transcendsNationsCulturesRacesSexes := true
    commonPriesthoodPropheticAndRoyalMission := true
    ecclesialDutiesAndRightsToSacramentsAndWord := true
    publicConfessionOfFaithAndApostolicMission := true
    ecumenicalCommunionBondAmongAllProperlyBaptized := true }

/-- Constructive Blind B indelible character witness (`CCC 1272..1274`). -/
def canonicalCharacterB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCharacterEffects :=
  { configuredToChristWithIndelibleCharacter := true
    noSinErasesCharacterEvenWhenSinBlocksFruits := true
    givenOnceForAllCannotBeRepeated := true
    consecratesForChristianWorshipLiturgyAndCharity := true
    sealOfEternalLifeIfFaithfulToEnd := true }

/-! ## Section 3: Instantiation of `CanonicalBaptismModel` (`Adjudicated/Pillar2/Baptism.lean`) -/

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Inhabited canonical model instantiating `Adjudicated.Pillar2.Baptism.CanonicalBaptismModel`
over the 10-element `BaptismModelPerson` carrier and all 5 verified `R4_PASTORAL`
anchors `[1217, 1218, 1219, 1221, 1222]`.
-/
def canonicalBaptismModel : CanonicalBaptismModel where
  Person := BaptismModelPerson
  isLivingPerson := fun p => personIsLiving p = true
  isBaptized := fun p => personIsBaptized p = true
  isAbleToBeBaptized := fun p => personIsLiving p = true ∧ ¬ (personIsBaptized p = true)
  isCatechumen := fun p => personIsCatechumen p = true
  catechumenDiedBeforeBaptism := fun p => p = .deceasedCatechumen
  isChild := fun p => personIsChild p = true
  bornWithFallenNatureAndOriginalSin := fun p => personIsChild p = true
  needsRebirthForFreedomOfChildrenOfGod := fun p => personIsChild p = true
  gospelProclaimedAndCouldAsk := fun p => personGospelProclaimedAndCouldAsk p = true
  necessaryForOrdinarySalvation := fun p => personGospelProclaimedAndCouldAsk p = true
  canBeSaved := fun p => personCanBeSaved p = true
  sufferedDeathForFaithUnbaptized := fun p => p = .unbaptizedMartyr
  receivesFruitsOfBaptismWithoutSacrament := fun p => p = .unbaptizedMartyr
  diedCatechumenWithExplicitDesireRepentanceCharity := fun p => p = .deceasedCatechumen
  ignorantOfGospelAndChurchSeeksTruthDoesGodWill := fun p => p = .truthSeeker
  childDiedWithoutBaptism := fun p => p = .deceasedUnbaptizedInfant
  entrustedToMercyInFuneralRites := fun p => p = .deceasedUnbaptizedInfant
  hopedWayOfSalvationByDivineMercy := fun p => p = .deceasedUnbaptizedInfant
  communionStatus := personCommunionStatus
  purificationFromSinAndSpiritRebirth := fun p => personIsBaptized p = true
  forgivenOriginalAndAllPersonalSinsAndPunishment := fun p => personIsBaptized p = true
  nothingRemainsImpedingKingdomEntry := fun p => personIsBaptized p = true
  temporalConsequencesAndConcupiscenceRemainForCombat := fun p => personIsBaptized p = true
  concupiscenceHarmlessWithoutConsentByGrace := fun p => personIsBaptized p = true
  isNewCreature := fun p => personIsBaptized p = true
  isAdoptedSonOfGod := fun p => personIsBaptized p = true
  isPartakerOfDivineNature := fun p => personIsBaptized p = true
  isMemberOfChristAndCoHeir := fun p => personIsBaptized p = true
  isTempleOfHolySpirit := fun p => personIsBaptized p = true
  hasSanctifyingGraceOrganism := fun p s =>
    personHasSanctifyingGrace p = true ∧ s = canonicalGraceLife
  isMemberOfBodyOfChrist := fun p => personIsBaptized p = true
  isIncorporatedIntoChurch := fun p => personIsBaptized p = true
  sharesCommonPriesthoodPriestlyPropheticRoyal := fun p => personIsBaptized p = true
  hasEcclesialDutiesAndSacramentalRights := fun p => personIsBaptized p = true
  mustProfessFaithAndJoinMission := fun p => personIsBaptized p = true
  hasIndelibleBaptismalCharacter := fun p => personIsBaptized p = true
  noSinErasesCharacterDespiteBlockingFruit := fun p => personIsBaptized p = true
  cannotBeRepeated := fun p => personIsBaptized p = true
  characterConsecratesForWorshipAndCharity := fun p => personIsBaptized p = true
  eschatologicalSealForResurrectionHope := fun p => personIsBaptized p = true
  origins := canonicalOrigins
  institution := canonicalInstitutionB
  initiation := canonicalInitiationB
  rites := canonicalRitesB
  infantDoctrine := canonicalInfantDoctrineB
  necessityB := canonicalNecessityB
  graceB := canonicalGraceB
  ecclesialB := canonicalEcclesialB
  characterB := canonicalCharacterB
  adultCatechumenateDisposesForInitiation := True
  catechumenFormationInMysteryVirtuesCharity := True
  infantBaptismManifestsGratuitousGrace := True
  dutyNotToDenyOrDelayInfantBaptism := True
  accordsWithParentalNurturingRole := True
  infantBaptismImmemorialTradition := True
  infantBaptismSecondCenturyWitnessAndPossibleApostolic := True
  believingRequiresCommunityFaithOfChurch := True
  faithRequiredIsBeginningNotMature := True
  faithMustGrowAfterBaptismAndEasterVigilRenewal := True
  parentsGodparentsOfficiumAndCommunitySafeguardGrace := True
  groundedInUniversalSavingWillAndNecessity := True
  lordAffirmsBaptismNecessaryForSalvation := True
  churchKnowsNoOtherAssuredOrdinaryMeans := True
  godBoundSalvationToBaptismYetNotBoundBySacraments := True
  spiritOffersPaschalPossibilityToAll := True
  urgentCallNotToHinderInfantBaptism := True
  onePeopleTranscendingNaturalLimits := True
  isOrdinaryMinister := fun tr role =>
    match tr, role with
    | .latinRite, .bishop | .latinRite, .priest | .latinRite, .deacon => True
    | .easternRite, .bishop | .easternRite, .priest => True
    | _, _ => False
  emergencyValidlyBaptizes := fun _ w f intent =>
    w.isTripleEssentialMode = true ∧ f.isTrinitarian = true ∧ intent.isSufficient = true
  bloodWitness := canonicalBloodWitness
  graceLifeWitness := canonicalGraceLife
  pastoralAnchors := adjudicatedPastoralAnchors
  pastoralAnchorsIntact := by
    refine ⟨rfl, rfl, ?_⟩
    intro pa _
    exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩
  blindBFlagsComplete := by decide
  eligibilityRule := fun _ => Iff.rfl
  catechumenJoinedToChurch := by
    intro p hcat _
    cases p <;> simp [personIsCatechumen] at hcat <;> rfl
  childrenNeedBaptismForFreedom := by
    intro _ _ hborn
    exact hborn
  formationAndInfantDoctrineHold := by repeat (first | constructor | trivial)
  ordinaryMinisterSpec := by repeat (first | constructor | trivial)
  emergencyRuleAnyPerson := fun _ _ _ _ hw hf hi => ⟨hw, hf, hi⟩
  ordinaryNecessityWhenGospelProclaimed := fun _ hp => hp
  baptismOfBloodConfersFruits := fun _ hp => hp
  explicitDesireAssuresSalvation := by
    intro p hp
    subst hp
    rfl
  implicitDesireCanBeSaved := by
    intro p hp
    subst hp
    rfl
  deceasedChildMercyAndHope := fun _ hp => ⟨hp, hp⟩
  necessityAndMercyPrinciplesHold := by repeat (first | constructor | trivial)
  baptizedPrincipalEffects := fun _ hp => hp
  sanctifyingGraceEnablesVirtuesAndGifts := by
    intro _ s ⟨_, hs⟩
    subst hs
    decide
  baptizedSinRemission := fun _ hp => ⟨hp, hp⟩
  baptizedConcupiscenceLaw := fun _ hp => ⟨hp, hp⟩
  baptizedFilialAndTempleStatus := fun _ hp => ⟨hp, hp, hp, hp, hp⟩
  baptizedEcclesialIncorporation := fun _ hp => ⟨hp, hp, trivial, hp, hp, hp⟩
  ecumenicalSacramentalBondOfUnity := by
    intro p hbap
    cases p <;> simp [personIsBaptized] at hbap <;> simp [personCommunionStatus]
  baptizedCharacterEffects := fun _ hp => ⟨hp, hp, hp, hp, hp⟩
  bloodWitnessCanonical := ⟨rfl, by decide⟩
  graceLifeActive := by decide

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Verifies that `canonicalBaptismModel` carries all 5 `R4_PASTORAL` anchors in exact order.
-/
theorem canonical_pastoral_anchors_match :
    canonicalBaptismModel.pastoralAnchors.length = 5 ∧
    canonicalBaptismModel.pastoralAnchors.map (fun pa => pa.node.cccId) =
      [1217, 1218, 1219, 1221, 1222] :=
  ⟨rfl, rfl⟩

/-! ## Section 4: `SacramentalConfig` & Distinct `SacramentalOutcome` States -/

private def sampleMinisterialIntention : MinisterialIntention :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismIntention true

/--
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Configuration 1: valid, canonically licit, and fruitful adult Baptism.
-/
def cfgValidLicitFruitful : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .tripleImmersion
    (.latinActive true)
    { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    true true false true true true
    { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/--
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Configuration 2: valid (anti-Donatist, non-grace minister), canonically illicit, and unfruitful (`obex`).
-/
def cfgValidIllicitUnfruitful : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .triplePouring
    .easternPassive
    { role := .deacon, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := false }
    true true false true false false
    { isEmergencyNecessity := false, followsLiturgicalNorms := false }

/--
@provenance ccc_id=1272 span=184..278 register=R2_SACRAMENTAL
Configuration 3: valid and canonically licit Baptism blocked from grace fruit by moral obstacle (`obex`).
-/
def cfgValidLicitUnfruitful : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .triplePouring
    (.latinActive true)
    { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    true true false true false false
    { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=279..326 register=R2_SACRAMENTAL
Configuration 4: invalid attempted re-baptism of an already-baptized recipient (`CCC 1246, 1272`).
-/
def cfgInvalidRepeat : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .tripleImmersion
    (.latinActive true)
    { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    true true true true true true
    { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/--
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
Configuration 5: valid emergency Baptism conferred by an unbaptized layperson (`CCC 1256`).
-/
def cfgEmergencyLayValid : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .triplePouring
    (.latinActive true)
    { role := .layOrUnbaptized, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
    true true false true true true
    { isEmergencyNecessity := true, followsLiturgicalNorms := true }

/--
@provenance ccc_id=1240 span=81..486 register=R2_SACRAMENTAL
Configuration 6: invalid Baptism using defective non-Trinitarian speech (`CCC 1240`).
-/
def cfgInvalidNonTrinitarian : SacramentalConfig :=
  FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .tripleImmersion
    .nonTrinitarian
    { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    true true false true true true
    { isEmergencyNecessity := false, followsLiturgicalNorms := true }

def outcomeValidLicitFruitful : SacramentalOutcome := evaluateSacrament cfgValidLicitFruitful
def outcomeValidIllicitUnfruitful : SacramentalOutcome := evaluateSacrament cfgValidIllicitUnfruitful
def outcomeValidLicitUnfruitful : SacramentalOutcome := evaluateSacrament cfgValidLicitUnfruitful
def outcomeInvalidRepeat : SacramentalOutcome := evaluateSacrament cfgInvalidRepeat
def outcomeEmergencyLayValid : SacramentalOutcome := evaluateSacrament cfgEmergencyLayValid
def outcomeInvalidNonTrinitarian : SacramentalOutcome := evaluateSacrament cfgInvalidNonTrinitarian

/-! ## Section 5: AST-Compliant Non-Triviality Witnesses (`WIT-020`, `WIT-021`) -/

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
@non_trivial_witness id=WIT-020 ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Proves explicit `≠` distinctness across the 10-element `Person` domain
(`validFruitfulAdult ≠ validUnfruitfulSinner ≠ unbaptizedMartyr ≠ deceasedCatechumen ≠ truthSeeker ≠ deceasedUnbaptizedInfant`, etc.)
and across all four separated `SacramentalOutcome` regimes
(`valid ∧ licit ∧ fruitful`, `valid ∧ ¬licit ∧ ¬fruitful`, `valid ∧ licit ∧ ¬fruitful`, `¬valid`).
-/
theorem witness_baptism_person_and_outcome_nontrivial :
    ∃ (pAdultFruitful pAdultUnfruitful pSeparatedChristian pBapChild
       pLivingCat pUnbapChild pMartyr pDeceasedCat pSeeker pDeceasedInfant :
        canonicalBaptismModel.Person),
      pAdultFruitful ≠ pAdultUnfruitful ∧
      pAdultFruitful ≠ pSeparatedChristian ∧
      pAdultFruitful ≠ pBapChild ∧
      pAdultFruitful ≠ pLivingCat ∧
      pAdultFruitful ≠ pUnbapChild ∧
      pAdultFruitful ≠ pMartyr ∧
      pAdultFruitful ≠ pDeceasedCat ∧
      pAdultFruitful ≠ pSeeker ∧
      pAdultFruitful ≠ pDeceasedInfant ∧
      pAdultUnfruitful ≠ pSeparatedChristian ∧
      pAdultUnfruitful ≠ pMartyr ∧
      pAdultUnfruitful ≠ pDeceasedCat ∧
      pAdultUnfruitful ≠ pSeeker ∧
      pAdultUnfruitful ≠ pDeceasedInfant ∧
      pSeparatedChristian ≠ pLivingCat ∧
      pBapChild ≠ pUnbapChild ∧
      pLivingCat ≠ pDeceasedCat ∧
      pMartyr ≠ pDeceasedCat ∧
      pMartyr ≠ pSeeker ∧
      pMartyr ≠ pDeceasedInfant ∧
      pDeceasedCat ≠ pSeeker ∧
      pDeceasedCat ≠ pDeceasedInfant ∧
      pSeeker ≠ pDeceasedInfant ∧
      canonicalBaptismModel.isBaptized pAdultFruitful ∧
      canonicalBaptismModel.hasSanctifyingGraceOrganism pAdultFruitful canonicalGraceLife ∧
      personHasSanctifyingGrace pAdultFruitful = true ∧
      canonicalBaptismModel.isBaptized pAdultUnfruitful ∧
      canonicalBaptismModel.hasIndelibleBaptismalCharacter pAdultUnfruitful ∧
      canonicalBaptismModel.cannotBeRepeated pAdultUnfruitful ∧
      personHasSanctifyingGrace pAdultUnfruitful = false ∧
      canonicalBaptismModel.communionStatus pAdultFruitful = .fullCatholicCommunion ∧
      canonicalBaptismModel.communionStatus pSeparatedChristian = .imperfectBaptismalCommunion ∧
      canonicalBaptismModel.isCatechumen pLivingCat ∧
      canonicalBaptismModel.isAbleToBeBaptized pLivingCat ∧
      canonicalBaptismModel.communionStatus pLivingCat = .catechumenHouseholdUnion ∧
      canonicalBaptismModel.sufferedDeathForFaithUnbaptized pMartyr ∧
      canonicalBaptismModel.receivesFruitsOfBaptismWithoutSacrament pMartyr ∧
      canonicalBaptismModel.canBeSaved pMartyr ∧
      canonicalBaptismModel.catechumenDiedBeforeBaptism pDeceasedCat ∧
      canonicalBaptismModel.diedCatechumenWithExplicitDesireRepentanceCharity pDeceasedCat ∧
      canonicalBaptismModel.canBeSaved pDeceasedCat ∧
      canonicalBaptismModel.ignorantOfGospelAndChurchSeeksTruthDoesGodWill pSeeker ∧
      canonicalBaptismModel.canBeSaved pSeeker ∧
      canonicalBaptismModel.childDiedWithoutBaptism pDeceasedInfant ∧
      canonicalBaptismModel.entrustedToMercyInFuneralRites pDeceasedInfant ∧
      canonicalBaptismModel.hopedWayOfSalvationByDivineMercy pDeceasedInfant ∧
      outcomeValidLicitFruitful ≠ outcomeValidIllicitUnfruitful ∧
      outcomeValidLicitFruitful ≠ outcomeValidLicitUnfruitful ∧
      outcomeValidLicitFruitful ≠ outcomeInvalidRepeat ∧
      outcomeValidIllicitUnfruitful ≠ outcomeValidLicitUnfruitful ∧
      outcomeValidIllicitUnfruitful ≠ outcomeInvalidRepeat ∧
      outcomeValidLicitUnfruitful ≠ outcomeInvalidRepeat ∧
      outcomeValidLicitFruitful.isValid = true ∧
      outcomeValidLicitFruitful.isLicit = true ∧
      outcomeValidLicitFruitful.isFruitful = true ∧
      outcomeValidLicitFruitful.character.imprintsCharacter = true ∧
      outcomeValidIllicitUnfruitful.isValid = true ∧
      outcomeValidIllicitUnfruitful.isLicit = false ∧
      outcomeValidIllicitUnfruitful.isFruitful = false ∧
      outcomeValidIllicitUnfruitful.character.imprintsCharacter = true ∧
      outcomeValidLicitUnfruitful.isValid = true ∧
      outcomeValidLicitUnfruitful.isLicit = true ∧
      outcomeValidLicitUnfruitful.isFruitful = false ∧
      outcomeValidLicitUnfruitful.character.imprintsCharacter = true ∧
      outcomeInvalidRepeat.isValid = false ∧
      outcomeInvalidRepeat.isLicit = false ∧
      outcomeInvalidRepeat.isFruitful = false ∧
      outcomeInvalidRepeat.character.imprintsCharacter = false := by
  refine ⟨.validFruitfulAdult, .validUnfruitfulSinner, .separatedBaptizedChristian,
    .baptizedChild, .livingCatechumen, .unbaptizedLivingChild, .unbaptizedMartyr,
    .deceasedCatechumen, .truthSeeker, .deceasedUnbaptizedInfant, ?_⟩
  refine ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h),
    rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, fun h => by cases h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/--
@provenance ccc_id=1240 span=81..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL
@non_trivial_witness id=WIT-021 ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Proves `≠` distinctness across emergency lay Baptism, non-Trinitarian invalid
celebration, and all three canonical extraordinary salvation channels.
-/
theorem witness_emergency_and_extraordinary_channels_distinct :
    cfgValidLicitFruitful ≠ cfgEmergencyLayValid ∧
    cfgEmergencyLayValid ≠ cfgInvalidNonTrinitarian ∧
    outcomeEmergencyLayValid ≠ outcomeInvalidNonTrinitarian ∧
    outcomeEmergencyLayValid.isValid = true ∧
    outcomeEmergencyLayValid.isLicit = true ∧
    outcomeEmergencyLayValid.isFruitful = true ∧
    outcomeEmergencyLayValid.character.indelible = true ∧
    outcomeInvalidNonTrinitarian.isValid = false ∧
    canonicalBloodWitness ≠ canonicalExplicitDesireWitness ∧
    canonicalBloodWitness ≠ canonicalImplicitDesireWitness ∧
    canonicalExplicitDesireWitness ≠ canonicalImplicitDesireWitness ∧
    canonicalBloodWitness.isCanonical = true ∧
    canonicalExplicitDesireWitness.isCanonical = true ∧
    canonicalImplicitDesireWitness.isCanonical = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/--
@provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=184..278 register=R2_SACRAMENTAL
Confirming that `validUnfruitfulSinner` lacks any `SupernaturalLife` grace organism
and lacks salvation attainment while retaining the indelible baptismal character.
-/
theorem valid_unfruitful_sinner_lacks_grace_organism :
    (∀ s, ¬ canonicalBaptismModel.hasSanctifyingGraceOrganism .validUnfruitfulSinner s) ∧
    ¬ canonicalBaptismModel.canBeSaved .validUnfruitfulSinner ∧
    canonicalBaptismModel.hasIndelibleBaptismalCharacter .validUnfruitfulSinner := by
  refine ⟨?_, ?_, rfl⟩
  · intro s ⟨hgr, _⟩
    cases hgr
  · intro h
    cases h

/-! ## Section 6: `BaptismInBriefPredicates` & `IP-020`..`IP-036` Bridge Satisfaction -/

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Bridged *In Brief* predicate interpretation over `canonicalBaptismModel`.
-/
def canonicalInBriefPredicates : BaptismInBriefPredicates canonicalBaptismModel where
  confirmationStrengthensNewLife := True
  eucharistTransformsInChrist := True
  triadTeleologicallyTogether := True
  churchHerselfNecessaryForSalvation := True
  baptismIsEntryIntoChurch := True
  baptismNecessaryForSalvationSummary := True
  minimalEssentialRiteIsolated := True
  adoptedSonOfFather := fun p => personIsBaptized p = true
  characterInheresInSoul := fun p => personIsBaptized p = true
  becauseOfCharacterCannotBeRepeated := fun p => personIsBaptized p = true
  graceInspiredSincereSeeker := fun p => p = .truthSeeker
  sinceEarliestTimesAdministeredToChildren := True
  doesNotPresupposeHumanMerit := True
  givesAccessToTrueFreedom := True
  childrenBaptizedInFaithOfChurch := fun p => personIsChild p = true ∧ personIsBaptized p = true
  liturgyInvitesPrayerForSalvation := fun p => p = .deceasedUnbaptizedInfant
  emergencyGeneralPouringUnnamedValid := fun _ intent => intent.isSufficient = true

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Constructive witness instantiating all 17 implicit premises (`IP-020`..`IP-036`)
in `BaptismImplicitPremiseBundle` for `canonicalBaptismModel` and `canonicalInBriefPredicates`.
-/
theorem canonicalBaptismImplicitPremiseBundle :
    BaptismImplicitPremiseBundle
      canonicalBaptismModel.Person
      canonicalBaptismModel.origins.confirmationConfirmsAndCompletesBaptismAnointing
      canonicalInBriefPredicates.confirmationStrengthensNewLife
      canonicalBaptismModel.origins.eucharistFeedsNewLifeWithBodyAndBlood
      (∀ s, canonicalBaptismModel.origins.initiationAccomplishedByTriad s)
      canonicalInBriefPredicates.eucharistTransformsInChrist
      canonicalInBriefPredicates.triadTeleologicallyTogether
      (∀ p, canonicalBaptismModel.isBaptized p →
        canonicalBaptismModel.isIncorporatedIntoChurch p)
      canonicalBaptismModel.churchKnowsNoOtherAssuredOrdinaryMeans
      canonicalInBriefPredicates.churchHerselfNecessaryForSalvation
      canonicalInBriefPredicates.baptismIsEntryIntoChurch
      (∀ p, canonicalBaptismModel.gospelProclaimedAndCouldAsk p →
        canonicalBaptismModel.necessaryForOrdinarySalvation p)
      canonicalBaptismModel.godBoundSalvationToBaptismYetNotBoundBySacraments
      canonicalInBriefPredicates.baptismNecessaryForSalvationSummary
      (canonicalBaptismModel.origins.essentialWaterValid .tripleImmersion ∧
       canonicalBaptismModel.origins.essentialWaterValid .triplePouring)
      (canonicalBaptismModel.origins.essentialFormulaValid .latinRite (.latinActive true) ∧
       canonicalBaptismModel.origins.essentialFormulaValid .easternRite .easternPassive)
      (∀ r, canonicalBaptismModel.origins.postBaptismalRiteObserved r)
      canonicalInBriefPredicates.minimalEssentialRiteIsolated
      canonicalBaptismModel.isAdoptedSonOfGod
      canonicalInBriefPredicates.adoptedSonOfFather
      canonicalBaptismModel.isMemberOfChristAndCoHeir
      canonicalBaptismModel.isMemberOfBodyOfChrist
      canonicalBaptismModel.isIncorporatedIntoChurch
      canonicalBaptismModel.hasIndelibleBaptismalCharacter
      canonicalInBriefPredicates.characterInheresInSoul
      canonicalBaptismModel.cannotBeRepeated
      canonicalInBriefPredicates.becauseOfCharacterCannotBeRepeated
      canonicalBaptismModel.receivesFruitsOfBaptismWithoutSacrament
      canonicalBaptismModel.canBeSaved
      canonicalBaptismModel.catechumenDiedBeforeBaptism
      canonicalBaptismModel.diedCatechumenWithExplicitDesireRepentanceCharity
      canonicalBaptismModel.spiritOffersPaschalPossibilityToAll
      canonicalInBriefPredicates.graceInspiredSincereSeeker
      canonicalBaptismModel.ignorantOfGospelAndChurchSeeksTruthDoesGodWill
      canonicalBaptismModel.infantBaptismImmemorialTradition
      canonicalBaptismModel.infantBaptismSecondCenturyWitnessAndPossibleApostolic
      canonicalInBriefPredicates.sinceEarliestTimesAdministeredToChildren
      canonicalBaptismModel.origins.conferredOnThoseBringingNothingOfOwn
      canonicalBaptismModel.infantBaptismManifestsGratuitousGrace
      (∀ p, canonicalBaptismModel.isChild p →
        canonicalBaptismModel.bornWithFallenNatureAndOriginalSin p →
        canonicalBaptismModel.needsRebirthForFreedomOfChildrenOfGod p)
      canonicalInBriefPredicates.doesNotPresupposeHumanMerit
      canonicalInBriefPredicates.givesAccessToTrueFreedom
      canonicalBaptismModel.believingRequiresCommunityFaithOfChurch
      canonicalBaptismModel.isChild
      canonicalBaptismModel.isBaptized
      canonicalInBriefPredicates.childrenBaptizedInFaithOfChurch
      canonicalBaptismModel.entrustedToMercyInFuneralRites
      canonicalBaptismModel.hopedWayOfSalvationByDivineMercy
      canonicalInBriefPredicates.liturgyInvitesPrayerForSalvation
      (fun r intent =>
        canonicalBaptismModel.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent)
      canonicalInBriefPredicates.emergencyGeneralPouringUnnamedValid where
  ip020 := { completesAnointingImpliesStrengthening := fun _ => trivial }
  ip021 :=
    { feedsBodyAndBloodImpliesTransforms := fun _ => trivial
      triadAccomplishesImpliesTeleologicalUnity := fun _ => trivial }
  ip022 :=
    { churchNecessityFromCCC846 := fun _ _ => trivial
      incorporationIsEntryIntoChurch := fun _ => trivial }
  ip023 := { scopedOrdinaryNecessityGroundsSummary := fun _ _ => trivial }
  ip024 := { essentialRiteIsolatedFromComplementary := fun _ _ _ => trivial }
  ip025 := { sonOfGodAppropriatedToFather := fun _ h => h }
  ip026 := { memberOfChristEoIpsoChurchBody := fun _ h => ⟨h, h⟩ }
  ip027 := { characterResidesOnSoul := fun _ h => h }
  ip028 :=
    { universalCharacterNonRepeatabilityLaw := fun _ h => h
      characterCausallyGroundsNonRepeatability := fun _ h _ => h }
  ip029 :=
    { fruitsOfBaptismImplySalvationPossibility := by
        intro p hp
        dsimp [canonicalBaptismModel] at hp ⊢
        subst hp
        rfl }
  ip030 :=
    { catechumenSummaryPresupposesDispositions := fun _ h => h
      disposedCatechumenSaved := by
        intro p hp _
        dsimp [canonicalBaptismModel] at hp ⊢
        subst hp
        rfl }
  ip031 := { graceInspiredSeekerEquivalentToTruthSeeker := fun _ _ h => h }
  ip032 := { possibleApostolicToEarliestTimes := fun _ _ => trivial }
  ip033 :=
    { gratuitousnessImpliesNoHumanMerit := fun _ _ => trivial
      filialFreedomIsTrueFreedom := fun _ => trivial }
  ip034 := { ecclesialProxyFaithSufficesForChildren := fun _ _ hc hb => ⟨hc, hb⟩ }
  ip035 := { funeralEntrustmentAndHopeInvitePrayer := fun _ h _ => h }
  ip036 := { emergencyDropsTripleAndNamePrefix := fun _ _ hint _ => hint }

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
The canonical model + bridged predicates + `IP-020`..`IP-036` bundle satisfy the full
*In Brief* specification `InBriefB38Prop`.
-/
theorem canonical_satisfies_inBrief_B38 :
    InBriefB38Prop canonicalBaptismModel canonicalInBriefPredicates :=
  adjudicated_inBrief_B38
    canonicalBaptismModel
    canonicalInBriefPredicates
    canonicalBaptismImplicitPremiseBundle

/-! ## Section 7: Unbridged *In Brief* Countermodel (`IP-022`, `IP-027`, `IP-035` Omitted) -/

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
Countermodel `BaptismInBriefPredicates` instance over `canonicalBaptismModel`
leaving all unstated bridge target predicates (`IP-020`..`IP-036`) unestablished.
-/
def unbridgedInBriefPredicates : BaptismInBriefPredicates canonicalBaptismModel where
  confirmationStrengthensNewLife := False
  eucharistTransformsInChrist := False
  triadTeleologicallyTogether := False
  churchHerselfNecessaryForSalvation := False
  baptismIsEntryIntoChurch := False
  baptismNecessaryForSalvationSummary := False
  minimalEssentialRiteIsolated := False
  adoptedSonOfFather := fun _ => False
  characterInheresInSoul := fun _ => False
  becauseOfCharacterCannotBeRepeated := fun _ => False
  graceInspiredSincereSeeker := fun _ => False
  sinceEarliestTimesAdministeredToChildren := False
  doesNotPresupposeHumanMerit := False
  givesAccessToTrueFreedom := False
  childrenBaptizedInFaithOfChurch := fun _ => False
  liturgyInvitesPrayerForSalvation := fun _ => False
  emergencyGeneralPouringUnnamedValid := fun _ _ => False

/--
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
Even without any implicit-premise bridges, `InBrief1276Prop` still follows directly
from `CCC 1223`.
-/
theorem canonical_satisfies_inBrief_1276_without_bridges :
    InBrief1276Prop canonicalBaptismModel :=
  adjudicated_inBrief_1276 canonicalBaptismModel

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL
Unbridged countermodel witness: without `IP-022` / `IP-023`, `canonicalBaptismModel`
together with `unbridgedInBriefPredicates` satisfies every body axiom of `CCC 1213..1274`
yet falsifies `InBrief1277Prop`. (Countermodel theorem kept untagged as witness.)
-/
theorem countermodel_unbridged_inBrief_fails :
    ¬ InBrief1277Prop canonicalBaptismModel unbridgedInBriefPredicates := by
  intro h
  exact h.2.2.1

/--
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Unbridged countermodel witness for `CCC 1280`: without `IP-027` (character soul inherence)
and `IP-028` (causal grounding of non-repeatability), `InBrief1280Prop` fails on
baptized person `.validFruitfulAdult`.
-/
theorem countermodel_unbridged_inBrief_1280_fails :
    ¬ InBrief1280Prop canonicalBaptismModel unbridgedInBriefPredicates := by
  intro h
  have hchar := h.1 .validFruitfulAdult rfl
  exact hchar.2.1

/--
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
Unbridged countermodel witness for `CCC 1283`: without `IP-035` (*lex orandi* funeral
prayer bridge), `InBrief1283Prop` fails on `.deceasedUnbaptizedInfant`.
-/
theorem countermodel_unbridged_inBrief_1283_fails :
    ¬ InBrief1283Prop canonicalBaptismModel unbridgedInBriefPredicates := by
  intro h
  have hinf := h .deceasedUnbaptizedInfant rfl
  exact hinf.2.2

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Unbridged countermodel witness for bundled `B38`: omitting `IP-020`..`IP-036` leaves
`InBriefB38Prop` unprovable on `canonicalBaptismModel`.
-/
theorem countermodel_unbridged_B38_fails :
    ¬ InBriefB38Prop canonicalBaptismModel unbridgedInBriefPredicates := by
  intro h
  exact countermodel_unbridged_inBrief_fails h.2.2.1

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Verifies Blind Track B flag completeness on `canonicalBaptismModel.toBlindB`.
-/
theorem canonical_toBlindB_flags_complete :
    canonicalBaptismModel.toBlindB.allDoctrinalFlagsActive = true := by
  decide

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
Individual non-redundancy separation: even with all other *In Brief* bridges satisfied,
omitting `IP-022` leaves `InBrief1277Prop` false, omitting `IP-027` leaves `InBrief1280Prop`
false, and omitting `IP-035` leaves `InBrief1283Prop` false.
-/
theorem countermodel_individual_bridges_nonredundant :
    (¬ InBrief1277Prop canonicalBaptismModel
        { canonicalInBriefPredicates with churchHerselfNecessaryForSalvation := False }) ∧
    (¬ InBrief1280Prop canonicalBaptismModel
        { canonicalInBriefPredicates with characterInheresInSoul := fun _ => False }) ∧
    (¬ InBrief1283Prop canonicalBaptismModel
        { canonicalInBriefPredicates with liturgyInvitesPrayerForSalvation := fun _ => False }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h.2.2.1
  · intro h
    have hchar := h.1 .validFruitfulAdult rfl
    exact hchar.2.1
  · intro h
    have hinf := h .deceasedUnbaptizedInfant rfl
    exact hinf.2.2

end FormalCCC.Models.Pillar2.Baptism
