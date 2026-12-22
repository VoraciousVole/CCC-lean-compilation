import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer Track B (`BlindB`) for Pillar 2 cluster
`P2_09_SacramentOfEucharist` (`CCC 1322..1419`, 98 paragraphs:
`R1=7, R2=79, R3=5, R4=7`; *In Brief* block `B40:1406..1419`).

Epistemically independent Track-B algebraic/record formalization built strictly
from `FormalCCC.Kernel.*`, `FormalCCC.Structure.*`, and normalized spans
`1322..1419`. Avoids degenerate `Unit` carriers and keeps `isBaptized` strictly
distinct from `hasSanctifyingGrace` and `consciousOfMortalSin`.
-/

namespace FormalCCC.BlindB.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Initiation Culmination, Source, and Summit (`CCC 1322..1327`) -/

/-! @provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL -/
/-- Completes Christian initiation by linking royal priesthood and deeper configuration to Christ's offering. -/
structure InitiationCulmination where
  baptismConfersRoyalPriesthood : Bool
  confirmationDeepensConfiguration : Bool
  eucharistCompletesInitiation : Bool
  participatesInLordsSacrifice : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1323 span=0..509 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1325 span=0..332 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1326 span=0..150 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1327 span=0..167 register=R2_SACRAMENTAL -/
/-- Overview of the Eucharist as source, summit, communion cause, heavenly foretaste, and summary of faith. -/
structure EucharisticMysteryOverview where
  institutedAtLastSupper : Bool
  perpetuatesCrossSacrifice : Bool
  isSourceAndSummit : Bool
  orientsAllOtherSacramentsAndMinistries : Bool
  containsWholeSpiritualGood : Bool
  isEfficaciousSignOfCommunionAndUnity : Bool
  culminatesSanctificationAndWorship : Bool
  unitesWithHeavenlyLiturgy : Bool
  summarizesChristianFaith : Bool
  deriving DecidableEq, Repr, BEq

def EucharisticMysteryOverview.isCanonical (o : EucharisticMysteryOverview) : Bool :=
  o.institutedAtLastSupper &&
  o.perpetuatesCrossSacrifice &&
  o.isSourceAndSummit &&
  o.orientsAllOtherSacramentsAndMinistries &&
  o.containsWholeSpiritualGood &&
  o.isEfficaciousSignOfCommunionAndUnity &&
  o.culminatesSanctificationAndWorship &&
  o.unitesWithHeavenlyLiturgy &&
  o.summarizesChristianFaith

/-! ### 2. Polyvalent Names of the Sacrament (`CCC 1328..1332`) -/

/-! @provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1329 span=0..849 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1330 span=0..751 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1331 span=0..349 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL -/
/-- Distinct traditional titles highlighting facets of the single Eucharistic mystery. -/
inductive EucharisticTitle where
  | eucharistThanksgiving
  | lordsSupper
  | breakingOfBread
  | synaxisAssembly
  | memorialOfPassover
  | holySacrifice
  | divineLiturgy
  | mostBlessedSacrament
  | holyCommunion
  | sanctaMedicineViaticum
  | holyMassMissio
  deriving DecidableEq, Repr, BEq

/-- Primary theological aspect emphasized by each traditional name. -/
inductive TitleAspect where
  | thanksgivingBlessing
  | mealAndWeddingFeast
  | oneBodyRecognition
  | visibleChurchAssembly
  | paschalMemorial
  | sacrificialOffering
  | liturgicalCenter
  | sacramentOfSacraments
  | unionWithChrist
  | nourishmentForImmortality
  | missionSendingForth
  deriving DecidableEq, Repr, BEq

def EucharisticTitle.aspect : EucharisticTitle → TitleAspect
  | .eucharistThanksgiving => .thanksgivingBlessing
  | .lordsSupper => .mealAndWeddingFeast
  | .breakingOfBread => .oneBodyRecognition
  | .synaxisAssembly => .visibleChurchAssembly
  | .memorialOfPassover => .paschalMemorial
  | .holySacrifice => .sacrificialOffering
  | .divineLiturgy => .liturgicalCenter
  | .mostBlessedSacrament => .sacramentOfSacraments
  | .holyCommunion => .unionWithChrist
  | .sanctaMedicineViaticum => .nourishmentForImmortality
  | .holyMassMissio => .missionSendingForth

theorem eucharisticTitle_aspect_injective (t1 t2 : EucharisticTitle)
    (h : t1.aspect = t2.aspect) : t1 = t2 := by
  cases t1 <;> cases t2 <;> first | rfl | cases h

/-! ### 3. Bread and Wine Signs, Institution, and Sunday Practice (`CCC 1333, 1337..1344`) -/

/-! @provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL -/
/-- Material signs grounded in creation and human labor, prefigured by Melchizedek. -/
structure EucharisticMatterSign where
  wheatBread : Bool
  grapeWine : Bool
  signifiesCreationGoodness : Bool
  fruitOfHumanLabor : Bool
  prefiguredByMelchizedek : Bool
  transformedByWordAndSpirit : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1337 span=0..552 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1338 span=0..304 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1339 span=0..885 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1340 span=0..397 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1341 span=0..339 register=R2_SACRAMENTAL -/
/-- Historical institution during Passover establishing the apostolic priesthood and liturgical mandate. -/
structure LastSupperInstitution where
  loveCommandmentAndFootwashing : Bool
  synopticAndPaulineAccounts : Bool
  johannineBreadOfLifePreparation : Bool
  celebratedDuringPassover : Bool
  fulfillsJewishPassover : Bool
  anticipatesKingdomPassover : Bool
  constitutesApostlesNewCovenantPriests : Bool
  mandatesLiturgicalRepetitionUntilReturn : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1342 span=0..353 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1343 span=0..356 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1344 span=0..270 register=R2_SACRAMENTAL -/
/-- Early Church fidelity, Sunday assembly cadence, and pilgrim advance toward the Kingdom. -/
structure ApostolicSundayPractice where
  jerusalemCommunityFidelity : Bool
  sundayResurrectionDayGathering : Bool
  preservesFundamentalStructure : Bool
  pilgrimAdvanceTowardBanquet : Bool
  deriving DecidableEq, Repr, BEq

/-! ### 4. Liturgical Structure and Presidency (`CCC 1345..1350, 1352..1355`) -/

/-! @provenance ccc_id=1345 span=0..1617 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1347 span=0..230 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1349 span=0..496 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1350 span=0..696 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1353 span=0..593 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1354 span=0..544 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL -/
/-- Two unified liturgical tables mirroring the Emmaus movement and second-century witness. -/
inductive LiturgyPart where
  | liturgyOfTheWord
  | liturgyOfTheEucharist
  deriving DecidableEq, Repr, BEq

/-- Ordered elements of the single unified Eucharistic act of worship. -/
structure EucharisticLiturgyStructure where
  attestedByJustinMartyr : Bool
  wordAndEucharistOneActOfWorship : Bool
  mirrorsEmmausWordAndMeal : Bool
  christPrincipalAgent : Bool
  ordainedPresidesInPersonaChristiCapitis : Bool
  activeLaityAmenParticipation : Bool
  scriptureHomilyAndGeneralIntercessions : Bool
  offertoryPresentationOfGifts : Bool
  prefaceJoinsHeavenlyPraise : Bool
  epiclesisInvokesHolySpirit : Bool
  institutionNarrativeSpoken : Bool
  anamnesisRecallsPaschalMystery : Bool
  ecclesialIntercessionsLivingAndDead : Bool
  communionFollowsLordsPrayerAndFraction : Bool
  ancientAdmissionRequiresFaithBaptismAndLife : Bool
  deriving DecidableEq, Repr, BEq

def EucharisticLiturgyStructure.isComplete (ls : EucharisticLiturgyStructure) : Bool :=
  ls.wordAndEucharistOneActOfWorship &&
  ls.christPrincipalAgent &&
  ls.ordainedPresidesInPersonaChristiCapitis &&
  ls.scriptureHomilyAndGeneralIntercessions &&
  ls.offertoryPresentationOfGifts &&
  ls.prefaceJoinsHeavenlyPraise &&
  ls.epiclesisInvokesHolySpirit &&
  ls.institutionNarrativeSpoken &&
  ls.anamnesisRecallsPaschalMystery &&
  ls.ecclesialIntercessionsLivingAndDead &&
  ls.communionFollowsLordsPrayerAndFraction

/-! ### 5. Sacramental Sacrifice and Ecclesial Offering (`CCC 1356..1372`) -/

/-! @provenance ccc_id=1356 span=0..292 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1357 span=0..353 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1358 span=0..207 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1359 span=0..452 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1360 span=0..271 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1361 span=0..362 register=R2_SACRAMENTAL -/
/-- Constitutive triple orientation: thanksgiving/praise, sacrificial memorial, and real presence. -/
structure EucharisticTripleAspect where
  boundByDominicalCommand : Bool
  offersCreatorsGiftsBackToFather : Bool
  thanksgivingAndPraiseToFather : Bool
  sacrificialMemorialOfChristAndBody : Bool
  realPresenceByWordAndSpirit : Bool
  gratitudeForCreationRedemptionSanctification : Bool
  doxologyThroughWithInChrist : Bool
  deriving DecidableEq, Repr, BEq

/-- Manner of offering distinguishing Calvary from the sacramental Mass without multiplying victims. -/
inductive SacrificeManner where
  | bloodyOnCross
  | unbloodyInEucharist
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1362 span=0..285 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1363 span=0..451 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1364 span=0..394 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1365 span=0..451 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL -/
/-- Numerical identity of victim and priest between Cross and Eucharist, differing only in manner. -/
structure MemorialSacrifice where
  Victim : Type
  crossVictim : Victim
  eucharistVictim : Victim
  oneIdenticalVictim : eucharistVictim = crossVictim
  crossManner : SacrificeManner
  eucharistManner : SacrificeManner
  distinctManners : crossManner ≠ eucharistManner
  crossIsBloody : crossManner = .bloodyOnCross
  eucharistIsUnbloody : eucharistManner = .unbloodyInEucharist
  anamnesisMakesPresentNotBareMemory : Bool
  rePresentsOnceForAllCrossSacrifice : Bool
  trulyPropitiatory : Bool
  appliesRedemptiveFruit : Bool

theorem memorialSacrifice_one_victim_two_manners (ms : MemorialSacrifice) :
    ms.eucharistVictim = ms.crossVictim ∧
    ms.crossManner = .bloodyOnCross ∧
    ms.eucharistManner = .unbloodyInEucharist ∧
    ms.crossManner ≠ ms.eucharistManner :=
  ⟨ms.oneIdenticalVictim, ms.crossIsBloody, ms.eucharistIsUnbloody, ms.distinctManners⟩

/-! @provenance ccc_id=1368 span=0..879 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1369 span=0..1070 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1370 span=0..381 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1371 span=0..837 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1372 span=0..683 register=R2_SACRAMENTAL -/
/-- Ecclesial offering uniting Head, earthly hierarchy, heavenly saints, and faithful departed. -/
structure EcclesialCommunionOffering where
  membersLivesUnitedWithHead : Bool
  popeNamedForUniversalUnity : Bool
  localBishopResponsibleForEucharist : Bool
  presbyteriumAndDeaconsAssociated : Bool
  unitedWithMaryAndSaintsInHeaven : Bool
  offeredForFaithfulDeparted : Bool
  churchOfferedInWhatSheOffers : Bool
  deriving DecidableEq, Repr, BEq

/-! ### 6. Real Presence, Transubstantiation, Adoration, and Faith (`CCC 1373..1379, 1381`) -/

/-! @provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY -/
/-- Eight real modes of Christ's ecclesial presence, isolating Eucharistic species as substantial and unique. -/
inductive ChristPresenceMode where
  | inWord
  | inPrayer
  | inGatheredAssembly
  | inPoorSickImprisoned
  | inSacraments
  | inMassSacrifice
  | inMinister
  | inEucharisticSpecies
  deriving DecidableEq, Repr, BEq

/-- True solely for the substantial presence of whole Christ under the consecrated species. -/
def ChristPresenceMode.isSubstantialUnique : ChristPresenceMode → Bool
  | .inEucharisticSpecies => true
  | _ => false

/-- Other real presence modes remain genuine without matching the unique substantial mode. -/
theorem other_presence_modes_not_substantial_unique (m : ChristPresenceMode)
    (hne : m ≠ .inEucharisticSpecies) : m.isSubstantialUnique = false := by
  cases m <;> first | rfl | exact absurd rfl hne

/-- Non-degenerate substance carrier ruling out trivial collapse. -/
inductive EucharisticSubstanceKind where
  | breadSubstance
  | wineSubstance
  | bodyOfChristSubstance
  | bloodOfChristSubstance
  deriving DecidableEq, Repr, BEq

/-- Non-degenerate sensible accident profile preserved across consecration. -/
inductive EucharisticAccidentProfile where
  | breadAppearanceTaste
  | wineAppearanceTaste
  deriving DecidableEq, Repr, BEq

/-- Parts of consecrated host/cup witnessing whole presence without division upon fraction. -/
inductive SpeciesPart where
  | wholeHost
  | brokenFragment
  | wholeChalice
  | chaliceDrop
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1375 span=0..1083 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY -/
/-- Track-B substantial conversion pairing bread and wine `Kernel.SacramentsExt.Transubstantiation` with indivisibility. -/
structure TrackBRealPresence where
  breadConversion : Transubstantiation
  wineConversion : Transubstantiation
  presenceBeginsAtConsecration : Bool
  enduresWhileSpeciesRemain : Bool
  wholeChristInEachSpeciesAndPart : SpeciesPart → Bool
  allPartsHoldWholeChrist : ∀ p : SpeciesPart, wholeChristInEachSpeciesAndPart p = true
  breakingDoesNotDivideChrist : Bool
  causedByChristsWordAndSpirit : Bool
  isPerfectionOfSpiritualLife : Bool

/-! @provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1379 span=0..587 register=R2_SACRAMENTAL -/
/-- Latria worship of adoration during and outside Mass, plus worthy tabernacle reservation. -/
structure EucharisticCultAndReservation where
  genuflectionAndReverentBows : Bool
  adorationDuringAndOutsideMass : Bool
  reservedCarefullyInTabernacle : Bool
  broughtToSickAndAbsent : Bool
  solemnVenerationAndProcession : Bool
  worthyTabernaclePlacement : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY -/
/-- Epistemology of Eucharistic faith: senses perceive accidents; faith assents on divine veracity. -/
structure EucharisticFaithEpistemology where
  sensesDetectChangeOfSubstance : Bool
  faithAssentsToSubstantialPresence : Bool
  reliesOnDivineAuthority : Bool
  christCannotLie : Bool
  sensesFailToDetect : sensesDetectChangeOfSubstance = false
  faithGroundedInTruth :
    faithAssentsToSubstantialPresence = true ∧
    reliesOnDivineAuthority = true ∧
    christCannotLie = true

/-! ### 7. Banquet Unity, Reception Rules, and Deontic Precepts (`CCC 1382..1385, 1387..1389, 1397`) -/

/-! @provenance ccc_id=1382 span=0..413 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1383 span=0..1045 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1384 span=0..211 register=R2_SACRAMENTAL -/
/-- Inseparable unity of sacrificial altar and communion banquet responding to Christ's invitation. -/
structure BanquetSacrificeUnity where
  inseparablySacrificeAndBanquet : Bool
  sacrificeDirectedToCommunion : Bool
  altarSignifiesVictimAndTable : Bool
  christInvitesFaithfulToPartake : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1385 span=0..561 register=R3_DEONTIC -/
/--
Communicant state strictly separating `isBaptized` from `hasSanctifyingGrace`,
`consciousOfMortalSin`, `hasPriorReconciliation`, and ecclesial communion status.
-/
structure CommunicantState where
  isBaptized : Bool
  hasSanctifyingGrace : Bool
  consciousOfMortalSin : Bool
  hasPriorReconciliation : Bool
  inFullEcclesialCommunion : Bool
  observesEucharisticFast : Bool
  hasReverentDemeanor : Bool
  holdsCatholicEucharisticFaith : Bool
  deriving DecidableEq, Repr, BEq

/-- Ordinary worthy reception requires baptism, full communion, state of grace, and no unabsolved mortal sin. -/
def CommunicantState.eligibleForOrdinaryCommunion (c : CommunicantState) : Bool :=
  c.isBaptized &&
  c.inFullEcclesialCommunion &&
  c.hasSanctifyingGrace &&
  (!c.consciousOfMortalSin || c.hasPriorReconciliation) &&
  c.holdsCatholicEucharisticFaith

/-- Conscious mortal sin bars reception until sacramental Reconciliation is received. -/
theorem mortal_sin_bars_communion_without_reconciliation (c : CommunicantState)
    (hmortal : c.consciousOfMortalSin = true)
    (hnoRec : c.hasPriorReconciliation = false) :
    c.eligibleForOrdinaryCommunion = false := by
  simp [CommunicantState.eligibleForOrdinaryCommunion, hmortal, hnoRec]

/-- Baptism alone is insufficient for worthy reception when sanctifying grace is absent. -/
theorem baptism_alone_insufficient_for_worthy_communion :
    ∃ c : CommunicantState,
      c.isBaptized = true ∧
      c.hasSanctifyingGrace = false ∧
      c.consciousOfMortalSin = true ∧
      c.eligibleForOrdinaryCommunion = false := by
  refine ⟨{
    isBaptized := true
    hasSanctifyingGrace := false
    consciousOfMortalSin := true
    hasPriorReconciliation := false
    inFullEcclesialCommunion := true
    observesEucharisticFast := true
    hasReverentDemeanor := true
    holdsCatholicEucharisticFaith := true
  }, rfl, rfl, rfl, by decide⟩

/-! @provenance ccc_id=1387 span=0..244 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1388 span=0..381 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1389 span=0..365 register=R3_DEONTIC -/
/-- Precepts and recommendations governing fasting, demeanor, Sunday Mass, and annual Easter reception. -/
structure CommunionPrecepts where
  requiresChurchFast : Bool
  requiresReverentDemeanor : Bool
  recommendsReceptionWhenAttendingMass : Bool
  obligesSundayAndFeastParticipation : Bool
  obligesAnnualReceptionEspeciallyEaster : Bool
  requiresReconciliationPrepIfNeeded : Bool
  encouragesFrequentOrDailyReception : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1397 span=0..462 register=R3_DEONTIC -/
/-- Social-deontic obligation linking authentic Eucharistic reception to mercy toward the poor. -/
structure TableJusticeCommitment where
  mustRecognizeChristInPoor : Bool
  withholdingMercyDishonorsTable : Bool
  receivingInTruthEntailsCharity : Bool
  deriving DecidableEq, Repr, BEq

def TableJusticeCommitment.honorsTable (tj : TableJusticeCommitment) (showsMercy : Bool) : Bool :=
  !tj.withholdingMercyDishonorsTable || showsMercy

/-! ### 8. Species, Fruits, and Ecumenical Boundaries (`CCC 1390..1396, 1399..1401`) -/

/-! @provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL -/
/-- Concomitance rule: bread alone conveys full Eucharistic grace; both kinds give fuller meal sign. -/
inductive ReceptionForm where
  | breadAlone
  | bothKinds
  deriving DecidableEq, Repr, BEq

structure SpeciesReceptionRule where
  fullGraceUnderSingleSpecies : ReceptionForm → Bool
  moreCompleteMealSign : ReceptionForm → Bool
  latinCommonForm : ReceptionForm
  easternUsualForm : ReceptionForm
  breadAloneFullGrace : fullGraceUnderSingleSpecies .breadAlone = true
  bothKindsFullGrace : fullGraceUnderSingleSpecies .bothKinds = true
  bothKindsMoreComplete : moreCompleteMealSign .bothKinds = true
  breadAloneLessCompleteSign : moreCompleteMealSign .breadAlone = false

/-! @provenance ccc_id=1391 span=0..713 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1392 span=0..461 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1393 span=0..685 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1394 span=0..806 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1396 span=0..1044 register=R2_SACRAMENTAL -/
/-- Fruits of worthy Holy Communion, keeping venial-sin remission separate from mortal-sin absolution. -/
structure EucharisticFruits where
  augmentsUnionWithChrist : Bool
  preservesIncreasesRenewsBaptismalGrace : Bool
  servesAsViaticumAtDeath : Bool
  cleansesPastSinsAndPreservesFuture : Bool
  strengthensCharityWipingVenialSins : Bool
  preservesFromFutureMortalSins : Bool
  orderedToForgivingExistingMortalSins : Bool
  existingMortalSinProperToPenance : Bool
  strengthensMysticalBodyUnity : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical separation: Eucharist remits venial sins and prevents future mortal sins, not existing mortal sins. -/
theorem mortal_sin_not_forgiven_by_eucharist_alone (f : EucharisticFruits)
    (hnot : f.orderedToForgivingExistingMortalSins = false)
    (hpen : f.existingMortalSinProperToPenance = true) :
    f.orderedToForgivingExistingMortalSins = false ∧
    f.existingMortalSinProperToPenance = true :=
  ⟨hnot, hpen⟩

/-- Classification of Christian communities for Eucharistic intercommunion discipline. -/
inductive EcclesialCommunityKind where
  | catholicFullCommunion
  | easternSeparatedChurch
  | reformationEcclesialCommunity
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL -/
/-- Ecumenical Eucharist discipline conditioned on valid apostolic succession and grave necessity. -/
structure EcumenicalEucharistDiscipline where
  hasValidApostolicSuccession : EcclesialCommunityKind → Bool
  hasValidEucharist : EcclesialCommunityKind → Bool
  ordinaryIntercommunionAllowed : EcclesialCommunityKind → Bool
  limitedEasternCommunionWithApproval : Bool
  reformationRetainsMemorialHope : Bool
  graveNecessityPermitsAdmission :
    (ordinaryJudgesGraveNecessity : Bool) →
    (requestsFreely : Bool) →
    (holdsCatholicFaith : Bool) →
    (properDispositions : Bool) → Bool
  graveNecessityDef : ∀ g r f d,
    graveNecessityPermitsAdmission g r f d = (g && r && f && d)

/-- Tracks asymmetry: Eastern separated churches possess valid Orders/Eucharist; Reformation communities do not. -/
def EcumenicalEucharistDiscipline.respectsOrdersBoundary (ed : EcumenicalEucharistDiscipline) : Bool :=
  ed.hasValidApostolicSuccession .catholicFullCommunion &&
  ed.hasValidApostolicSuccession .easternSeparatedChurch &&
  !ed.hasValidApostolicSuccession .reformationEcclesialCommunity &&
  ed.hasValidEucharist .easternSeparatedChurch &&
  !ed.hasValidEucharist .reformationEcclesialCommunity &&
  !ed.ordinaryIntercommunionAllowed .reformationEcclesialCommunity &&
  ed.limitedEasternCommunionWithApproval &&
  ed.reformationRetainsMemorialHope

/-! ### 9. Eschatological Pledge (`CCC 1402..1405`) -/

/-! @provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1403 span=0..500 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1404 span=0..432 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL -/
/-- Eschatological dimension: veiled present coming, *Marana tha* longing, and pledge of glory. -/
structure EschatologicalPledge where
  isPledgeOfFutureGlory : Bool
  anticipatesHeavenlyKingdom : Bool
  echoesMaranaThaInvocation : Bool
  presentComingRemainsVeiled : Bool
  awaitsUnveiledBeatificVision : Bool
  medicineOfImmortalityAndNewCreationSign : Bool
  deriving DecidableEq, Repr, BEq

/-! ### 10. Non-Vacuous `R4_PASTORAL` Anchors (`CCC 1334, 1335, 1336, 1351, 1380, 1386, 1398`) -/

/-- Domain-specific classification for pastoral, typological, and devotional paragraphs in Art. 3. -/
inductive EucharisticPastoralGenre where
  | oldTestamentBreadWinePrefiguration
  | gospelMultiplicationAndCanaSign
  | breadOfLifeFaithScandal
  | offertoryCharityCollection
  | abidingPresenceAdorationCall
  | humblePreCommunionPrayer
  | ecumenicalUnitySorrowAndPrayer
  deriving DecidableEq, Repr, BEq

/-- Non-vacuous pastoral wrapper pairing a `Kernel.Pastoral.PastoralAnchor` with fulfillment links. -/
structure EucharisticPastoralAnchor where
  anchor : PastoralAnchor
  genre : EucharisticPastoralGenre
  fulfillmentCccIds : List Nat
  fulfillmentAllInClusterOrPillar2 : fulfillmentCccIds.all (fun id => inRangeForPillar 2 id) = true
  disposesToFaithAndCharity : Bool

/-! @provenance ccc_id=1334 span=0..872 register=R4_PASTORAL -/
def pastoralAnchor_1334 : LiturgicalPrayerAnchor :=
  let node := p2Chunk05[18]'(by rw [p2Chunk05_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1334, spanStart := 0, spanEnd := 872, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1334 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1334.anchor
    genre := .oldTestamentBreadWinePrefiguration
    fulfillmentCccIds := [1339, 1340, 1363]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1335 span=0..484 register=R4_PASTORAL -/
def pastoralAnchor_1335 : LiturgicalPrayerAnchor :=
  let node := p2Chunk05[19]'(by rw [p2Chunk05_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1335, spanStart := 0, spanEnd := 484, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1335 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1335.anchor
    genre := .gospelMultiplicationAndCanaSign
    fulfillmentCccIds := [1337, 1339, 1403]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1336 span=0..529 register=R4_PASTORAL -/
def pastoralAnchor_1336 : LiturgicalPrayerAnchor :=
  let node := p2Chunk05[20]'(by rw [p2Chunk05_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1336, spanStart := 0, spanEnd := 529, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1336 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1336.anchor
    genre := .breadOfLifeFaithScandal
    fulfillmentCccIds := [1381, 1384, 1406]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1351 span=0..523 register=R4_PASTORAL -/
def pastoralAnchor_1351 : LiturgicalPrayerAnchor :=
  let node := p2Chunk05[35]'(by rw [p2Chunk05_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1351, spanStart := 0, spanEnd := 523, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1351 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1351.anchor
    genre := .offertoryCharityCollection
    fulfillmentCccIds := [1350, 1397]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1380 span=0..898 register=R4_PASTORAL -/
def pastoralAnchor_1380 : LiturgicalPrayerAnchor :=
  let node := p2Chunk06[14]'(by rw [p2Chunk06_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1380, spanStart := 0, spanEnd := 898, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1380 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1380.anchor
    genre := .abidingPresenceAdorationCall
    fulfillmentCccIds := [1378, 1379, 1418]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1386 span=0..639 register=R4_PASTORAL -/
def pastoralAnchor_1386 : LiturgicalPrayerAnchor :=
  let node := p2Chunk06[20]'(by rw [p2Chunk06_len]; decide)
  { anchor :=
      { node := node
        span := { cccId := 1386, spanStart := 0, spanEnd := 639, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

def eucharisticPastoral_1386 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1386.anchor
    genre := .humblePreCommunionPrayer
    fulfillmentCccIds := [1384, 1385, 1388]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-! @provenance ccc_id=1398 span=0..409 register=R4_PASTORAL -/
/-- Anchored with `PastoralAnchor` directly (its sole footnote is `COUNCIL`). -/
def pastoralAnchor_1398 : PastoralAnchor :=
  let node := p2Chunk06[32]'(by rw [p2Chunk06_len]; decide)
  { node := node
    span := { cccId := 1398, spanStart := 0, spanEnd := 409, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

def eucharisticPastoral_1398 : EucharisticPastoralAnchor :=
  { anchor := pastoralAnchor_1398
    genre := .ecumenicalUnitySorrowAndPrayer
    fulfillmentCccIds := [1396, 1399, 1400, 1401]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

def allPastoralAnchors : List EucharisticPastoralAnchor :=
  [eucharisticPastoral_1334, eucharisticPastoral_1335, eucharisticPastoral_1336,
   eucharisticPastoral_1351, eucharisticPastoral_1380, eucharisticPastoral_1386,
   eucharisticPastoral_1398]

theorem pastoral_anchors_verified :
    allPastoralAnchors.length = 7 ∧
    allPastoralAnchors.all (fun p => p.anchor.node.primaryRegister == .R4_PASTORAL) = true ∧
    allPastoralAnchors.all (fun p => inRangeForPillar 2 p.anchor.node.cccId) = true ∧
    (allPastoralAnchors.map (fun p => p.anchor.node.cccId)) =
      [1334, 1335, 1336, 1351, 1380, 1386, 1398] := by
  decide

/-! ### 11. Unified Model, Explicit Bridge Hypotheses, and `B40:1406..1419` Entailments -/

/-- Full Track-B Eucharistic doctrinal system uniting all subsections of `CCC 1322..1405`. -/
structure EucharisticDoctrineModel where
  initiation : InitiationCulmination
  overview : EucharisticMysteryOverview
  matter : EucharisticMatterSign
  institution : LastSupperInstitution
  sundayPractice : ApostolicSundayPractice
  liturgy : EucharisticLiturgyStructure
  tripleAspect : EucharisticTripleAspect
  memorialSacrifice : MemorialSacrifice
  ecclesialOffering : EcclesialCommunionOffering
  presence : TrackBRealPresence
  kernelPresence : EucharisticPresence
  cult : EucharisticCultAndReservation
  epistemology : EucharisticFaithEpistemology
  banquetUnity : BanquetSacrificeUnity
  precepts : CommunionPrecepts
  justice : TableJusticeCommitment
  speciesRule : SpeciesReceptionRule
  fruits : EucharisticFruits
  ecumenism : EcumenicalEucharistDiscipline
  eschatology : EschatologicalPledge
  pastoralCountIsSeven : allPastoralAnchors.length = 7

/-- Explicit background bridge premises isolating unstated links for *In Brief* block `B40`. -/
structure EucharisticBridgeHypotheses (m : EucharisticDoctrineModel) where
  breadOfLifeLinksToEternalLife :
    m.institution.johannineBreadOfLifePreparation = true →
    m.eschatology.medicineOfImmortalityAndNewCreationSign = true
  reparationExtendsToLivingAndDeadAndBenefits :
    m.memorialSacrifice.trulyPropitiatory = true →
    m.ecclesialOffering.offeredForFaithfulDeparted = true →
    m.memorialSacrifice.appliesRedemptiveFruit = true
  worshipOfLatriaFollowsSubstantialPresence :
    m.presence.breadConversion.presenceMode = .substantialTransubstantiation →
    m.cult.adorationDuringAndOutsideMass = true
  yearlyPreceptOperationalizesRecommendation :
    m.precepts.recommendsReceptionWhenAttendingMass = true →
    m.precepts.obligesAnnualReceptionEspeciallyEaster = true
  priesthoodRequiredForInPersonaChristiConsecration :
    m.kernelPresence.isValidConsecration = true →
    m.kernelPresence.baseConfig.minister.role = .bishop ∨
    m.kernelPresence.baseConfig.minister.role = .priest

/-- Canonical consistency predicate over the body doctrine (`CCC 1322..1405`). -/
def EucharisticDoctrineModel.bodyCanonical (m : EucharisticDoctrineModel) : Bool :=
  m.overview.isCanonical &&
  m.matter.wheatBread &&
  m.matter.grapeWine &&
  m.matter.transformedByWordAndSpirit &&
  m.institution.johannineBreadOfLifePreparation &&
  m.institution.mandatesLiturgicalRepetitionUntilReturn &&
  m.institution.constitutesApostlesNewCovenantPriests &&
  m.liturgy.isComplete &&
  m.tripleAspect.thanksgivingAndPraiseToFather &&
  m.memorialSacrifice.anamnesisMakesPresentNotBareMemory &&
  m.memorialSacrifice.rePresentsOnceForAllCrossSacrifice &&
  m.memorialSacrifice.trulyPropitiatory &&
  m.ecclesialOffering.membersLivesUnitedWithHead &&
  m.ecclesialOffering.offeredForFaithfulDeparted &&
  m.ecclesialOffering.unitedWithMaryAndSaintsInHeaven &&
  m.presence.causedByChristsWordAndSpirit &&
  m.presence.enduresWhileSpeciesRemain &&
  m.kernelPresence.isValidConsecration &&
  m.cult.adorationDuringAndOutsideMass &&
  m.epistemology.faithAssentsToSubstantialPresence &&
  m.banquetUnity.inseparablySacrificeAndBanquet &&
  m.precepts.recommendsReceptionWhenAttendingMass &&
  m.precepts.obligesAnnualReceptionEspeciallyEaster &&
  m.justice.mustRecognizeChristInPoor &&
  m.fruits.augmentsUnionWithChrist &&
  m.fruits.strengthensCharityWipingVenialSins &&
  m.fruits.preservesFromFutureMortalSins &&
  !m.fruits.orderedToForgivingExistingMortalSins &&
  m.fruits.existingMortalSinProperToPenance &&
  m.fruits.strengthensMysticalBodyUnity &&
  m.ecumenism.respectsOrdersBoundary &&
  m.eschatology.isPledgeOfFutureGlory &&
  m.eschatology.medicineOfImmortalityAndNewCreationSign

/-- Exact alignment with verified structural block `inBriefBlock_40`. -/
theorem b40_block_matches :
    inBriefBlock_40.inBriefIds = List.range' 1406 14 ∧
    inBriefBlock_40.inBriefIds.length = 14 := ⟨rfl, rfl⟩

private theorem bodyCan_fields {m : EucharisticDoctrineModel}
    (hcan : m.bodyCanonical = true) :
    m.overview.isCanonical = true ∧
    m.matter.wheatBread = true ∧
    m.matter.grapeWine = true ∧
    m.matter.transformedByWordAndSpirit = true ∧
    m.institution.johannineBreadOfLifePreparation = true ∧
    m.institution.mandatesLiturgicalRepetitionUntilReturn = true ∧
    m.institution.constitutesApostlesNewCovenantPriests = true ∧
    m.liturgy.isComplete = true ∧
    m.tripleAspect.thanksgivingAndPraiseToFather = true ∧
    m.memorialSacrifice.anamnesisMakesPresentNotBareMemory = true ∧
    m.memorialSacrifice.rePresentsOnceForAllCrossSacrifice = true ∧
    m.memorialSacrifice.trulyPropitiatory = true ∧
    m.ecclesialOffering.membersLivesUnitedWithHead = true ∧
    m.ecclesialOffering.offeredForFaithfulDeparted = true ∧
    m.ecclesialOffering.unitedWithMaryAndSaintsInHeaven = true ∧
    m.presence.causedByChristsWordAndSpirit = true ∧
    m.presence.enduresWhileSpeciesRemain = true ∧
    m.kernelPresence.isValidConsecration = true ∧
    m.cult.adorationDuringAndOutsideMass = true ∧
    m.epistemology.faithAssentsToSubstantialPresence = true ∧
    m.banquetUnity.inseparablySacrificeAndBanquet = true ∧
    m.precepts.recommendsReceptionWhenAttendingMass = true ∧
    m.precepts.obligesAnnualReceptionEspeciallyEaster = true ∧
    m.justice.mustRecognizeChristInPoor = true ∧
    m.fruits.augmentsUnionWithChrist = true ∧
    m.fruits.strengthensCharityWipingVenialSins = true ∧
    m.fruits.preservesFromFutureMortalSins = true ∧
    (!m.fruits.orderedToForgivingExistingMortalSins) = true ∧
    m.fruits.existingMortalSinProperToPenance = true ∧
    m.fruits.strengthensMysticalBodyUnity = true ∧
    m.ecumenism.respectsOrdersBoundary = true ∧
    m.eschatology.isPledgeOfFutureGlory = true ∧
    m.eschatology.medicineOfImmortalityAndNewCreationSign = true := by
  simpa only [EucharisticDoctrineModel.bodyCanonical, Bool.and_eq_true, and_assoc] using hcan

private theorem overview_fields {o : EucharisticMysteryOverview}
    (hov : o.isCanonical = true) :
    o.institutedAtLastSupper = true ∧
    o.perpetuatesCrossSacrifice = true ∧
    o.isSourceAndSummit = true ∧
    o.orientsAllOtherSacramentsAndMinistries = true ∧
    o.containsWholeSpiritualGood = true ∧
    o.isEfficaciousSignOfCommunionAndUnity = true ∧
    o.culminatesSanctificationAndWorship = true ∧
    o.unitesWithHeavenlyLiturgy = true ∧
    o.summarizesChristianFaith = true := by
  simpa only [EucharisticMysteryOverview.isCanonical, Bool.and_eq_true, and_assoc] using hov

private theorem liturgy_fields {ls : EucharisticLiturgyStructure}
    (hlit : ls.isComplete = true) :
    ls.wordAndEucharistOneActOfWorship = true ∧
    ls.christPrincipalAgent = true ∧
    ls.ordainedPresidesInPersonaChristiCapitis = true ∧
    ls.scriptureHomilyAndGeneralIntercessions = true ∧
    ls.offertoryPresentationOfGifts = true ∧
    ls.prefaceJoinsHeavenlyPraise = true ∧
    ls.epiclesisInvokesHolySpirit = true ∧
    ls.institutionNarrativeSpoken = true ∧
    ls.anamnesisRecallsPaschalMystery = true ∧
    ls.ecclesialIntercessionsLivingAndDead = true ∧
    ls.communionFollowsLordsPrayerAndFraction = true := by
  simpa only [EucharisticLiturgyStructure.isComplete, Bool.and_eq_true, and_assoc] using hlit

/-! @provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL -/
theorem inBrief_1406_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.institution.johannineBreadOfLifePreparation = true ∧
    m.eschatology.medicineOfImmortalityAndNewCreationSign = true := by
  have h := bodyCan_fields hcan
  have hj := h.2.2.2.2.1
  exact ⟨hj, bh.breadOfLifeLinksToEternalLife hj⟩

/-! @provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL -/
theorem inBrief_1407_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.overview.isSourceAndSummit = true ∧
    m.tripleAspect.thanksgivingAndPraiseToFather = true ∧
    m.memorialSacrifice.rePresentsOnceForAllCrossSacrifice = true ∧
    m.ecclesialOffering.membersLivesUnitedWithHead = true := by
  rcases bodyCan_fields hcan with ⟨hov, _, _, _, _, _, _, _, hthx, _, hrep, _, hmem, _⟩
  rcases overview_fields hov with ⟨_, _, hss, _⟩
  exact ⟨hss, hthx, hrep, hmem⟩

/-! @provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL -/
theorem inBrief_1408_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.liturgy.wordAndEucharistOneActOfWorship = true ∧
    m.liturgy.scriptureHomilyAndGeneralIntercessions = true ∧
    m.liturgy.prefaceJoinsHeavenlyPraise = true ∧
    m.liturgy.communionFollowsLordsPrayerAndFraction = true := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, hlit, _⟩
  rcases liturgy_fields hlit with ⟨h1, _, _, h4, _, h6, _, _, _, _, h11⟩
  exact ⟨h1, h4, h6, h11⟩

/-! @provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL -/
theorem inBrief_1409_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.memorialSacrifice.anamnesisMakesPresentNotBareMemory = true ∧
    m.memorialSacrifice.eucharistVictim = m.memorialSacrifice.crossVictim := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, _, _, hana, _⟩
  exact ⟨hana, m.memorialSacrifice.oneIdenticalVictim⟩

/-! @provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL -/
theorem inBrief_1410_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.liturgy.christPrincipalAgent = true ∧
    m.liturgy.ordainedPresidesInPersonaChristiCapitis = true ∧
    m.memorialSacrifice.eucharistVictim = m.memorialSacrifice.crossVictim := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, hlit, _⟩
  rcases liturgy_fields hlit with ⟨_, h2, h3, _⟩
  exact ⟨h2, h3, m.memorialSacrifice.oneIdenticalVictim⟩

/-! @provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL -/
theorem inBrief_1411_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.kernelPresence.isValidConsecration = true ∧
    (m.kernelPresence.baseConfig.minister.role = .bishop ∨
     m.kernelPresence.baseConfig.minister.role = .priest) := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩
  exact ⟨hk, bh.priesthoodRequiredForInPersonaChristiConsecration hk⟩

/-! @provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL -/
theorem inBrief_1412_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.matter.wheatBread = true ∧
    m.matter.grapeWine = true ∧
    m.liturgy.epiclesisInvokesHolySpirit = true ∧
    m.liturgy.institutionNarrativeSpoken = true := by
  rcases bodyCan_fields hcan with ⟨_, hwb, hgw, _, _, _, _, hlit, _⟩
  rcases liturgy_fields hlit with ⟨_, _, _, _, _, _, hepi, hinst, _⟩
  exact ⟨hwb, hgw, hepi, hinst⟩

/-! @provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY -/
theorem inBrief_1413_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.presence.breadConversion.presenceMode = .substantialTransubstantiation ∧
    m.presence.wineConversion.presenceMode = .substantialTransubstantiation ∧
    m.presence.breadConversion.priorSubstance ≠ m.presence.breadConversion.consecratedSubstance ∧
    m.presence.breadConversion.consecratedAccidents = m.presence.breadConversion.priorAccidents ∧
    m.kernelPresence.isValidConsecration = true := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩
  exact ⟨m.presence.breadConversion.modeIsTransubstantiation,
         m.presence.wineConversion.modeIsTransubstantiation,
         m.presence.breadConversion.substanceChanged,
         m.presence.breadConversion.accidentsPreserved,
         hk⟩

/-! @provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL -/
theorem inBrief_1414_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.memorialSacrifice.trulyPropitiatory = true ∧
    m.ecclesialOffering.offeredForFaithfulDeparted = true ∧
    m.memorialSacrifice.appliesRedemptiveFruit = true := by
  rcases bodyCan_fields hcan with ⟨_, _, _, _, _, _, _, _, _, _, _, hprop, _, hdep, _⟩
  exact ⟨hprop, hdep, bh.reparationExtendsToLivingAndDeadAndBenefits hprop hdep⟩

/-! @provenance ccc_id=1415 span=0..222 register=R3_DEONTIC -/
theorem inBrief_1415_entailed (c : CommunicantState)
    (hworthy : c.eligibleForOrdinaryCommunion = true) :
    c.hasSanctifyingGrace = true ∧
    (c.consciousOfMortalSin = false ∨ c.hasPriorReconciliation = true) := by
  simp only [CommunicantState.eligibleForOrdinaryCommunion, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hworthy
  exact ⟨hworthy.1.1.2, hworthy.1.2⟩

/-! @provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL -/
theorem inBrief_1416_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.fruits.augmentsUnionWithChrist = true ∧
    m.fruits.strengthensCharityWipingVenialSins = true ∧
    m.fruits.preservesFromFutureMortalSins = true ∧
    m.fruits.strengthensMysticalBodyUnity = true := by
  rcases bodyCan_fields hcan with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf1, hf2, hf3, _, _, hf4, _⟩
  exact ⟨hf1, hf2, hf3, hf4⟩

/-! @provenance ccc_id=1417 span=0..176 register=R3_DEONTIC -/
theorem inBrief_1417_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.precepts.recommendsReceptionWhenAttendingMass = true ∧
    m.precepts.obligesAnnualReceptionEspeciallyEaster = true := by
  rcases bodyCan_fields hcan with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrec, _⟩
  exact ⟨hrec, bh.yearlyPreceptOperationalizesRecommendation hrec⟩

/-! @provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL -/
theorem inBrief_1418_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.cult.adorationDuringAndOutsideMass = true :=
  bh.worshipOfLatriaFollowsSubstantialPresence
    (inBrief_1413_entailed m hcan).1

/-! @provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL -/
theorem inBrief_1419_entailed (m : EucharisticDoctrineModel)
    (hcan : m.bodyCanonical = true) :
    m.eschatology.isPledgeOfFutureGlory = true ∧
    m.eschatology.medicineOfImmortalityAndNewCreationSign = true ∧
    m.ecclesialOffering.unitedWithMaryAndSaintsInHeaven = true := by
  rcases bodyCan_fields hcan with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsaints, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he1, he2⟩
  exact ⟨he1, he2, hsaints⟩

/-- Combined entailment certificate for *In Brief* block `B40:1406..1419`. -/
theorem inBriefBlock_40_all_entailed (m : EucharisticDoctrineModel)
    (bh : EucharisticBridgeHypotheses m) (hcan : m.bodyCanonical = true) :
    m.overview.isSourceAndSummit = true ∧
    m.liturgy.wordAndEucharistOneActOfWorship = true ∧
    m.memorialSacrifice.eucharistVictim = m.memorialSacrifice.crossVictim ∧
    m.presence.breadConversion.presenceMode = .substantialTransubstantiation ∧
    m.fruits.augmentsUnionWithChrist = true ∧
    m.cult.adorationDuringAndOutsideMass = true ∧
    m.eschatology.isPledgeOfFutureGlory = true ∧
    m.eschatology.medicineOfImmortalityAndNewCreationSign = true ∧
    (m.kernelPresence.baseConfig.minister.role = .bishop ∨
     m.kernelPresence.baseConfig.minister.role = .priest) :=
  ⟨(inBrief_1407_entailed m hcan).1,
   (inBrief_1408_entailed m hcan).1,
   (inBrief_1409_entailed m hcan).2,
   (inBrief_1413_entailed m hcan).1,
   (inBrief_1416_entailed m hcan).1,
   inBrief_1418_entailed m bh hcan,
   (inBrief_1419_entailed m hcan).1,
   (inBrief_1406_entailed m bh hcan).2,
   (inBrief_1411_entailed m bh hcan).2⟩

/-! ### 12. Separation Theorems and Non-Degenerate Witness -/

/-- Bridges directly to Kernel anti-lay/anti-deacon consecration impossibility. -/
theorem non_ordained_cannot_consecrate_eucharist (e : EucharisticPresence)
    (hrole : e.baseConfig.minister.role = .deacon ∨ e.baseConfig.minister.role = .layOrUnbaptized) :
    e.isValidConsecration = false :=
  non_ordained_cannot_consecrate e hrole

/-- Bridges directly to Kernel transubstantiation exclusion of merely symbolic and consubstantiation views. -/
theorem transubstantiation_excludes_alternatives (m : EucharisticDoctrineModel) :
    m.presence.breadConversion.presenceMode ≠ .merelySymbolic ∧
    m.presence.breadConversion.presenceMode ≠ .consubstantiation ∧
    m.presence.wineConversion.presenceMode ≠ .merelySymbolic ∧
    m.presence.wineConversion.presenceMode ≠ .consubstantiation := by
  have hb := transubstantiation_preserves_accidents m.presence.breadConversion
  have hw := transubstantiation_preserves_accidents m.presence.wineConversion
  exact ⟨hb.2.2.2.1, hb.2.2.2.2, hw.2.2.2.1, hw.2.2.2.2⟩

/-- Concomitance ensures full grace under bread alone while both kinds manifest a fuller sign. -/
theorem concomitance_suffices_under_bread_alone (sr : SpeciesReceptionRule) :
    sr.fullGraceUnderSingleSpecies .breadAlone = true ∧
    sr.fullGraceUnderSingleSpecies .bothKinds = true ∧
    sr.moreCompleteMealSign .bothKinds = true ∧
    sr.moreCompleteMealSign .breadAlone = false :=
  ⟨sr.breadAloneFullGrace, sr.bothKindsFullGrace,
   sr.bothKindsMoreComplete, sr.breadAloneLessCompleteSign⟩

/-- Ecumenical asymmetry tracks possession of valid apostolic Holy Orders. -/
theorem ecumenical_orders_determines_intercommunion (ed : EcumenicalEucharistDiscipline)
    (hord : ed.respectsOrdersBoundary = true) :
    ed.hasValidEucharist .easternSeparatedChurch = true ∧
    ed.hasValidEucharist .reformationEcclesialCommunity = false ∧
    ed.ordinaryIntercommunionAllowed .reformationEcclesialCommunity = false := by
  simp only [EcumenicalEucharistDiscipline.respectsOrdersBoundary, Bool.and_eq_true,
    Bool.not_eq_true'] at hord
  exact ⟨hord.1.1.1.1.2, hord.1.1.1.2, hord.1.1.2⟩

private def witnessBreadConversion : Transubstantiation :=
  { Substance := EucharisticSubstanceKind
    Accidents := EucharisticAccidentProfile
    priorSubstance := .breadSubstance
    consecratedSubstance := .bodyOfChristSubstance
    priorAccidents := .breadAppearanceTaste
    consecratedAccidents := .breadAppearanceTaste
    substanceChanged := fun h => by cases h
    accidentsPreserved := rfl
    presenceMode := .substantialTransubstantiation
    modeIsTransubstantiation := rfl
    bodyBloodSoulDivinityPresent := true
    wholeChristUnderEachSpecies := true
    persistsWhileSpeciesRemain := true }

private def witnessWineConversion : Transubstantiation :=
  { Substance := EucharisticSubstanceKind
    Accidents := EucharisticAccidentProfile
    priorSubstance := .wineSubstance
    consecratedSubstance := .bloodOfChristSubstance
    priorAccidents := .wineAppearanceTaste
    consecratedAccidents := .wineAppearanceTaste
    substanceChanged := fun h => by cases h
    accidentsPreserved := rfl
    presenceMode := .substantialTransubstantiation
    modeIsTransubstantiation := rfl
    bodyBloodSoulDivinityPresent := true
    wholeChristUnderEachSpecies := true
    persistsWhileSpeciesRemain := true }

private def witnessBaseConfig : SacramentalConfig :=
  { sacrament := .eucharist
    matter := { kind := .eucharist, isProperMatter := true, physicalSign := "wheatBreadGrapeWine" }
    form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "consecrate"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true }
        toDoWhatChurchDoes := true }
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-- Concrete inhabited Track-B witness using non-`Unit` carriers. -/
def witnessEucharistModel : EucharisticDoctrineModel :=
  { initiation :=
      { baptismConfersRoyalPriesthood := true
        confirmationDeepensConfiguration := true
        eucharistCompletesInitiation := true
        participatesInLordsSacrifice := true }
    overview :=
      { institutedAtLastSupper := true
        perpetuatesCrossSacrifice := true
        isSourceAndSummit := true
        orientsAllOtherSacramentsAndMinistries := true
        containsWholeSpiritualGood := true
        isEfficaciousSignOfCommunionAndUnity := true
        culminatesSanctificationAndWorship := true
        unitesWithHeavenlyLiturgy := true
        summarizesChristianFaith := true }
    matter :=
      { wheatBread := true
        grapeWine := true
        signifiesCreationGoodness := true
        fruitOfHumanLabor := true
        prefiguredByMelchizedek := true
        transformedByWordAndSpirit := true }
    institution :=
      { loveCommandmentAndFootwashing := true
        synopticAndPaulineAccounts := true
        johannineBreadOfLifePreparation := true
        celebratedDuringPassover := true
        fulfillsJewishPassover := true
        anticipatesKingdomPassover := true
        constitutesApostlesNewCovenantPriests := true
        mandatesLiturgicalRepetitionUntilReturn := true }
    sundayPractice :=
      { jerusalemCommunityFidelity := true
        sundayResurrectionDayGathering := true
        preservesFundamentalStructure := true
        pilgrimAdvanceTowardBanquet := true }
    liturgy :=
      { attestedByJustinMartyr := true
        wordAndEucharistOneActOfWorship := true
        mirrorsEmmausWordAndMeal := true
        christPrincipalAgent := true
        ordainedPresidesInPersonaChristiCapitis := true
        activeLaityAmenParticipation := true
        scriptureHomilyAndGeneralIntercessions := true
        offertoryPresentationOfGifts := true
        prefaceJoinsHeavenlyPraise := true
        epiclesisInvokesHolySpirit := true
        institutionNarrativeSpoken := true
        anamnesisRecallsPaschalMystery := true
        ecclesialIntercessionsLivingAndDead := true
        communionFollowsLordsPrayerAndFraction := true
        ancientAdmissionRequiresFaithBaptismAndLife := true }
    tripleAspect :=
      { boundByDominicalCommand := true
        offersCreatorsGiftsBackToFather := true
        thanksgivingAndPraiseToFather := true
        sacrificialMemorialOfChristAndBody := true
        realPresenceByWordAndSpirit := true
        gratitudeForCreationRedemptionSanctification := true
        doxologyThroughWithInChrist := true }
    memorialSacrifice :=
      { Victim := ChristPresenceMode
        crossVictim := .inMassSacrifice
        eucharistVictim := .inMassSacrifice
        oneIdenticalVictim := rfl
        crossManner := .bloodyOnCross
        eucharistManner := .unbloodyInEucharist
        distinctManners := fun h => by cases h
        crossIsBloody := rfl
        eucharistIsUnbloody := rfl
        anamnesisMakesPresentNotBareMemory := true
        rePresentsOnceForAllCrossSacrifice := true
        trulyPropitiatory := true
        appliesRedemptiveFruit := true }
    ecclesialOffering :=
      { membersLivesUnitedWithHead := true
        popeNamedForUniversalUnity := true
        localBishopResponsibleForEucharist := true
        presbyteriumAndDeaconsAssociated := true
        unitedWithMaryAndSaintsInHeaven := true
        offeredForFaithfulDeparted := true
        churchOfferedInWhatSheOffers := true }
    presence :=
      { breadConversion := witnessBreadConversion
        wineConversion := witnessWineConversion
        presenceBeginsAtConsecration := true
        enduresWhileSpeciesRemain := true
        wholeChristInEachSpeciesAndPart := fun _ => true
        allPartsHoldWholeChrist := fun _ => rfl
        breakingDoesNotDivideChrist := true
        causedByChristsWordAndSpirit := true
        isPerfectionOfSpiritualLife := true }
    kernelPresence :=
      { baseConfig := witnessBaseConfig
        transubstantiation := witnessBreadConversion
        ministerInPersonaChristiCapitis := true
        wheatBreadUsed := true
        grapeWineUsed := true
        wordsOfInstitutionSpoken := true
        epiclesisInvoked := true
        sacramentalSacrificeRepresented := true
        recipientInStateOfGrace := true
        recipientConsciousOfGraveSin := false }
    cult :=
      { genuflectionAndReverentBows := true
        adorationDuringAndOutsideMass := true
        reservedCarefullyInTabernacle := true
        broughtToSickAndAbsent := true
        solemnVenerationAndProcession := true
        worthyTabernaclePlacement := true }
    epistemology :=
      { sensesDetectChangeOfSubstance := false
        faithAssentsToSubstantialPresence := true
        reliesOnDivineAuthority := true
        christCannotLie := true
        sensesFailToDetect := rfl
        faithGroundedInTruth := ⟨rfl, rfl, rfl⟩ }
    banquetUnity :=
      { inseparablySacrificeAndBanquet := true
        sacrificeDirectedToCommunion := true
        altarSignifiesVictimAndTable := true
        christInvitesFaithfulToPartake := true }
    precepts :=
      { requiresChurchFast := true
        requiresReverentDemeanor := true
        recommendsReceptionWhenAttendingMass := true
        obligesSundayAndFeastParticipation := true
        obligesAnnualReceptionEspeciallyEaster := true
        requiresReconciliationPrepIfNeeded := true
        encouragesFrequentOrDailyReception := true }
    justice :=
      { mustRecognizeChristInPoor := true
        withholdingMercyDishonorsTable := true
        receivingInTruthEntailsCharity := true }
    speciesRule :=
      { fullGraceUnderSingleSpecies := fun _ => true
        moreCompleteMealSign := fun rf => match rf with | .bothKinds => true | .breadAlone => false
        latinCommonForm := .breadAlone
        easternUsualForm := .bothKinds
        breadAloneFullGrace := rfl
        bothKindsFullGrace := rfl
        bothKindsMoreComplete := rfl
        breadAloneLessCompleteSign := rfl }
    fruits :=
      { augmentsUnionWithChrist := true
        preservesIncreasesRenewsBaptismalGrace := true
        servesAsViaticumAtDeath := true
        cleansesPastSinsAndPreservesFuture := true
        strengthensCharityWipingVenialSins := true
        preservesFromFutureMortalSins := true
        orderedToForgivingExistingMortalSins := false
        existingMortalSinProperToPenance := true
        strengthensMysticalBodyUnity := true }
    ecumenism :=
      { hasValidApostolicSuccession := fun k =>
          match k with
          | .catholicFullCommunion | .easternSeparatedChurch => true
          | .reformationEcclesialCommunity => false
        hasValidEucharist := fun k =>
          match k with
          | .catholicFullCommunion | .easternSeparatedChurch => true
          | .reformationEcclesialCommunity => false
        ordinaryIntercommunionAllowed := fun k =>
          match k with
          | .catholicFullCommunion => true
          | .easternSeparatedChurch | .reformationEcclesialCommunity => false
        limitedEasternCommunionWithApproval := true
        reformationRetainsMemorialHope := true
        graveNecessityPermitsAdmission := fun g r f d => g && r && f && d
        graveNecessityDef := fun _ _ _ _ => rfl }
    eschatology :=
      { isPledgeOfFutureGlory := true
        anticipatesHeavenlyKingdom := true
        echoesMaranaThaInvocation := true
        presentComingRemainsVeiled := true
        awaitsUnveiledBeatificVision := true
        medicineOfImmortalityAndNewCreationSign := true }
    pastoralCountIsSeven := by decide }

/-- Non-vacuous witness combining body coherence, transubstantiation, grace separation, and `B40`. -/
theorem eucharist_trackB_non_vacuous_witness :
    witnessEucharistModel.bodyCanonical = true ∧
    witnessEucharistModel.kernelPresence.isWorthyReception = true ∧
    witnessEucharistModel.presence.breadConversion.priorSubstance ≠
      witnessEucharistModel.presence.breadConversion.consecratedSubstance ∧
    witnessEucharistModel.memorialSacrifice.crossManner ≠
      witnessEucharistModel.memorialSacrifice.eucharistManner ∧
    EucharisticSubstanceKind.breadSubstance ≠ .bodyOfChristSubstance ∧
    EucharisticAccidentProfile.breadAppearanceTaste ≠ .wineAppearanceTaste ∧
    (∃ c1 c2 : CommunicantState,
      c1.isBaptized = true ∧ c2.isBaptized = true ∧
      c1.eligibleForOrdinaryCommunion = true ∧
      c2.eligibleForOrdinaryCommunion = false ∧ c1 ≠ c2) := by
  refine ⟨by decide, by decide,
    witnessEucharistModel.presence.breadConversion.substanceChanged,
    witnessEucharistModel.memorialSacrifice.distinctManners,
    (fun h => by cases h),
    (fun h => by cases h), ?_⟩
  refine ⟨{
    isBaptized := true
    hasSanctifyingGrace := true
    consciousOfMortalSin := false
    hasPriorReconciliation := false
    inFullEcclesialCommunion := true
    observesEucharisticFast := true
    hasReverentDemeanor := true
    holdsCatholicEucharisticFaith := true
  }, {
    isBaptized := true
    hasSanctifyingGrace := false
    consciousOfMortalSin := true
    hasPriorReconciliation := false
    inFullEcclesialCommunion := true
    observesEucharisticFast := true
    hasReverentDemeanor := true
    holdsCatholicEucharisticFaith := true
  }, rfl, rfl, by decide, by decide, fun h => by cases h⟩

end FormalCCC.BlindB.Pillar2.SacramentOfEucharist
