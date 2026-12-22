import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_09_SacramentOfEucharist` (`CCC 1322..1419`):
- Body paragraphs: `CCC 1322..1405` (84 paragraphs)
- *In Brief* block `B40`: `CCC 1406..1419` (14 paragraphs)
- Total: 98 paragraphs (`R1=7, R2=79, R3=5, R4=7`).

Formal architecture:
1. Directly reuses `FormalCCC.Kernel.SacramentsExt` (`EucharisticPresence`,
   `Transubstantiation`, `EucharisticSpecies`, `EucharisticPresenceMode`),
   `FormalCCC.Kernel.Sacramental` (`SacramentKind`, `SacramentalConfig`,
   `MinisterialRole`, `evaluateSacrament`), `FormalCCC.Kernel.Pastoral`
   (`PastoralAnchor`, `TypologicalPrefiguration`, `LiturgicalPrayerAnchor`),
   and `FormalCCC.Kernel.Core` (`ClusterRef`, `ProvenanceSpan`).
2. Non-`Unit` carriers throughout: substance (`EucharisticSubstanceCarrier`,
   cardinality 3) and sensible accidents (`EucharisticAccidentsCarrier`,
   cardinality 3), distinct presence modes, liturgical parts, sacrificial offering
   manners, communicant categories, fruits, and eschatological facets.
3. Strict state separation (`CCC 1385, 1415`): `isBaptized` and
   `hasSanctifyingGrace` are independent Boolean dimensions on
   `EucharistRecipientState`; a baptized person conscious of grave sin without
   absolution lacks sanctifying grace and cannot receive worthily.
4. All 7 `R4_PASTORAL` paragraphs (`1334, 1335, 1336, 1351, 1380, 1386, 1398`)
   are anchored non-vacuously against exact `Pillar2` nodes via `Kernel.Pastoral`
   without reducing homiletic, typological, or doxological text to `True`.
5. *In Brief* block `B40` (`CCC 1406..1419`) is proved via explicit entailment
   theorems that expose every unstated bridge premise as a named hypothesis.
6. Structural provenance covers all 98 unique paragraph IDs (`1322..1419`) with
   exact bounds verified against `p2Chunk05`, `p2Chunk06`, and `p2Chunk07`.
-/

namespace FormalCCC.BlindA.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Non-Degenerate Domain Carriers -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
Cluster descriptor for `P2_09_SacramentOfEucharist` (`CCC 1322..1419`).
-/
def clusterRef_P2_09 : ClusterRef :=
  { clusterId := "P2_09_SacramentOfEucharist"
    pillar := 2
    startId := 1322
    endId := 1419
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
Bounds check confirming `P2_09_SacramentOfEucharist` lies inside Pillar 2.
-/
theorem clusterRef_P2_09_valid : clusterRef_P2_09.isValid = true := rfl

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
Non-`Unit` metaphysical carrier for substance before and after consecration.
-/
inductive EucharisticSubstanceCarrier where
  | wheatBreadSubstance
  | grapeWineSubstance
  | christBodyAndBloodSubstance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY
Non-`Unit` carrier for sensible accidents (appearances) preserved across change.
-/
inductive EucharisticAccidentsCarrier where
  | breadSpeciesAppearance
  | wineSpeciesAppearance
  | combinedSpeciesAppearance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1329 span=0..849 register=R2_SACRAMENTAL
@provenance ccc_id=1330 span=0..751 register=R2_SACRAMENTAL
@provenance ccc_id=1331 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
Traditional titles highlighting complementary theological facets of the Eucharist.
-/
inductive EucharistTitle where
  | eucharistThanksgiving
  | lordsSupper
  | breakingOfBread
  | eucharisticAssembly
  | paschalMemorial
  | holySacrifice
  | holyCommunion
  | sanctaHolyThings
  | holyMassMissa
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1345 span=0..1617 register=R2_SACRAMENTAL
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1349 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1350 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1353 span=0..593 register=R2_SACRAMENTAL
@provenance ccc_id=1354 span=0..544 register=R2_SACRAMENTAL
@provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL
Essential structural movements within the unified celebration of the Mass.
-/
inductive LiturgicalPart where
  | assemblyGathering
  | liturgyOfTheWord
  | offertoryPresentation
  | anaphoraPreface
  | epiclesisInvocation
  | institutionNarrative
  | anamnesisAndIntercessions
  | communionBanquet
  | dismissalMission
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1347 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
Macro-division uniting proclamation of Scripture and sacramental table.
-/
inductive CelebrationGreatPart where
  | wordProclamation
  | eucharisticTable
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
Manner of offering distinguishing Calvary from the sacramental altar.
-/
inductive OfferingManner where
  | bloodyOnCross
  | unbloodySacramental
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
Multiple genuine ways Christ is present to his Church, topped by substantial presence.
-/
inductive ChristPresenceKind where
  | inWordProclaimed
  | inEcclesialPrayer
  | inPoorSickPrisoners
  | inSevenSacraments
  | inSacrificeAndMinister
  | substantialUnderSpecies
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1379 span=0..587 register=R2_SACRAMENTAL
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
External cultic acts giving supreme latria adoration to the Eucharistic Christ.
-/
inductive AdorationAct where
  | genuflectionOrDeepBow
  | tabernacleReservation
  | solemnExpositionVisit
  | communionProcession
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL
Distinct ecclesial situations governing Eucharistic admission and intercommunion.
-/
inductive CommunicantStatus where
  | catholicInGrace
  | catholicConsciousGraveSin
  | easternSeparatedChurch
  | reformationCommunityMember
  | unbaptizedCandidate
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1391 span=0..713 register=R2_SACRAMENTAL
@provenance ccc_id=1392 span=0..461 register=R2_SACRAMENTAL
@provenance ccc_id=1393 span=0..685 register=R2_SACRAMENTAL
@provenance ccc_id=1394 span=0..806 register=R2_SACRAMENTAL
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1396 span=0..1044 register=R2_SACRAMENTAL
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
Spiritual and ecclesial fruits flowing from fruitful Holy Communion.
-/
inductive CommunionFruit where
  | deepenedUnionWithChrist
  | spiritualLifePreserved
  | separationFromSin
  | venialSinsRemitted
  | futureMortalSinsGuarded
  | mysticalBodyUnity
  | solidarityWithPoor
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
@provenance ccc_id=1403 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1404 span=0..432 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Eschatological dimensions anticipating the heavenly banquet.
-/
inductive EschatologicalDimension where
  | pledgeOfFutureGlory
  | kingdomPassoverFulfillment
  | veiledPresenceAwaitingParousia
  | medicineOfImmortality
  deriving DecidableEq, Repr, BEq

/-! ## Section 1: Source & Summit, Initiation Completion, & Titles (`CCC 1322..1332`) -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1323 span=0..509 register=R2_SACRAMENTAL
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1325 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=1326 span=0..150 register=R2_SACRAMENTAL
@provenance ccc_id=1327 span=0..167 register=R2_SACRAMENTAL
Foundational ecclesial place of the Eucharist as culmination of initiation and faith.
-/
structure EucharistFoundation where
  completesInitiationAfterBaptismAndConfirmation : Bool
  institutedAtLastSupper : Bool
  perpetuatesSacrificeOfCross : Bool
  isSourceAndSummitOfChristianLife : Bool
  otherSacramentsOrderedToIt : Bool
  signAndCauseOfEcclesialUnity : Bool
  anticipatesHeavenlyLiturgy : Bool
  summaryOfCatholicFaith : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1325 span=0..332 register=R2_SACRAMENTAL
Canonical integrity of the Eucharist's foundational ecclesial position.
-/
def EucharistFoundation.isCanonical (f : EucharistFoundation) : Bool :=
  f.completesInitiationAfterBaptismAndConfirmation &&
  f.institutedAtLastSupper &&
  f.perpetuatesSacrificeOfCross &&
  f.isSourceAndSummitOfChristianLife &&
  f.otherSacramentsOrderedToIt &&
  f.signAndCauseOfEcclesialUnity &&
  f.anticipatesHeavenlyLiturgy &&
  f.summaryOfCatholicFaith

/--
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1329 span=0..849 register=R2_SACRAMENTAL
@provenance ccc_id=1330 span=0..751 register=R2_SACRAMENTAL
@provenance ccc_id=1331 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
Lexicon verifying that the full set of traditional titles is preserved.
-/
structure EucharistNamesRecord where
  recognizedTitles : List EucharistTitle
  coversThanksgiving : Bool
  coversPassoverSupper : Bool
  coversMemorialSacrifice : Bool
  coversCommunionAndSancta : Bool
  coversSendingForthMissa : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
All five thematic title groupings must be represented.
-/
def EucharistNamesRecord.isComplete (nr : EucharistNamesRecord) : Bool :=
  nr.coversThanksgiving &&
  nr.coversPassoverSupper &&
  nr.coversMemorialSacrifice &&
  nr.coversCommunionAndSancta &&
  nr.coversSendingForthMissa &&
  nr.recognizedTitles.contains .eucharistThanksgiving &&
  nr.recognizedTitles.contains .lordsSupper &&
  nr.recognizedTitles.contains .breakingOfBread &&
  nr.recognizedTitles.contains .eucharisticAssembly &&
  nr.recognizedTitles.contains .paschalMemorial &&
  nr.recognizedTitles.contains .holySacrifice &&
  nr.recognizedTitles.contains .holyCommunion &&
  nr.recognizedTitles.contains .sanctaHolyThings &&
  nr.recognizedTitles.contains .holyMassMissa

/-! ## Section 2: Institution, Passover Fulfillment, & Early Assembly (`CCC 1333..1344`) -/

/--
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1337 span=0..552 register=R2_SACRAMENTAL
@provenance ccc_id=1338 span=0..304 register=R2_SACRAMENTAL
@provenance ccc_id=1339 span=0..885 register=R2_SACRAMENTAL
@provenance ccc_id=1340 span=0..397 register=R2_SACRAMENTAL
@provenance ccc_id=1341 span=0..339 register=R2_SACRAMENTAL
@provenance ccc_id=1342 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1343 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1344 span=0..270 register=R2_SACRAMENTAL
Institution of the Eucharist at the Last Supper fulfilling Jewish Passover.
-/
structure EucharistInstitution where
  breadAndWineCentralSigns : Bool
  christWordsAndSpiritEpiclesis : Bool
  lovingUntoTheEndWashingFeet : Bool
  attestedBySynopticsPaulAndJohn : Bool
  fulfillsOldCovenantPassover : Bool
  commandToRepeatLiturgically : Bool
  apostolicBreakingOfBreadContinuity : Bool
  sundayResurrectionDayGathering : Bool
  pilgrimAdvanceUntilReturn : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1340 span=0..397 register=R2_SACRAMENTAL
@provenance ccc_id=1343 span=0..356 register=R2_SACRAMENTAL
Canonical completeness of Eucharistic institution and Sunday continuity.
-/
def EucharistInstitution.isCanonical (inst : EucharistInstitution) : Bool :=
  inst.breadAndWineCentralSigns &&
  inst.christWordsAndSpiritEpiclesis &&
  inst.lovingUntoTheEndWashingFeet &&
  inst.attestedBySynopticsPaulAndJohn &&
  inst.fulfillsOldCovenantPassover &&
  inst.commandToRepeatLiturgically &&
  inst.apostolicBreakingOfBreadContinuity &&
  inst.sundayResurrectionDayGathering &&
  inst.pilgrimAdvanceUntilReturn

/-! ## Section 3: Liturgical Structure & Anaphora (`CCC 1345..1355`) -/

/--
@provenance ccc_id=1345 span=0..1617 register=R2_SACRAMENTAL
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1347 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1349 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1350 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1353 span=0..593 register=R2_SACRAMENTAL
@provenance ccc_id=1354 span=0..544 register=R2_SACRAMENTAL
@provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL
Fundamental structure of the Eucharistic celebration across liturgical rites.
-/
structure EucharisticCelebration where
  attestedSinceJustinMartyr : Bool
  unifiesWordAndTable : Bool
  mirrorsEmmausJourney : Bool
  christPrincipalAgentThroughOrdained : Bool
  includesScriptureHomilyAndPrayers : Bool
  presentsBreadAndWineAtAltar : Bool
  includesAnaphoraPrefaceThanksgiving : Bool
  includesEpiclesisOnGiftsAndAssembly : Bool
  includesAnamnesisAndIntercessions : Bool
  includesLordsPrayerFractionAndCommunion : Bool
  liturgicalPartsPresent : List LiturgicalPart
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL
Canonical liturgical unity of Word, thanksgiving, consecration, and banquet.
-/
def EucharisticCelebration.isCanonical (cel : EucharisticCelebration) : Bool :=
  cel.attestedSinceJustinMartyr &&
  cel.unifiesWordAndTable &&
  cel.mirrorsEmmausJourney &&
  cel.christPrincipalAgentThroughOrdained &&
  cel.includesScriptureHomilyAndPrayers &&
  cel.presentsBreadAndWineAtAltar &&
  cel.includesAnaphoraPrefaceThanksgiving &&
  cel.includesEpiclesisOnGiftsAndAssembly &&
  cel.includesAnamnesisAndIntercessions &&
  cel.includesLordsPrayerFractionAndCommunion &&
  cel.liturgicalPartsPresent.contains .liturgyOfTheWord &&
  cel.liturgicalPartsPresent.contains .offertoryPresentation &&
  cel.liturgicalPartsPresent.contains .anaphoraPreface &&
  cel.liturgicalPartsPresent.contains .epiclesisInvocation &&
  cel.liturgicalPartsPresent.contains .institutionNarrative &&
  cel.liturgicalPartsPresent.contains .anamnesisAndIntercessions &&
  cel.liturgicalPartsPresent.contains .communionBanquet

/--
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
Maps each liturgical movement into one of the two great unified parts of Mass.
-/
def LiturgicalPart.greatPart : LiturgicalPart → CelebrationGreatPart
  | .assemblyGathering => .wordProclamation
  | .liturgyOfTheWord => .wordProclamation
  | .offertoryPresentation => .eucharisticTable
  | .anaphoraPreface => .eucharisticTable
  | .epiclesisInvocation => .eucharisticTable
  | .institutionNarrative => .eucharisticTable
  | .anamnesisAndIntercessions => .eucharisticTable
  | .communionBanquet => .eucharisticTable
  | .dismissalMission => .eucharisticTable

/-! ## Section 4: Thanksgiving, Sacrificial Memorial, & Ecclesial Offering (`CCC 1356..1372`) -/

/--
@provenance ccc_id=1356 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1357 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1358 span=0..207 register=R2_SACRAMENTAL
@provenance ccc_id=1359 span=0..452 register=R2_SACRAMENTAL
@provenance ccc_id=1360 span=0..271 register=R2_SACRAMENTAL
@provenance ccc_id=1361 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1362 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1363 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1364 span=0..394 register=R2_SACRAMENTAL
@provenance ccc_id=1365 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1368 span=0..879 register=R2_SACRAMENTAL
@provenance ccc_id=1369 span=0..1070 register=R2_SACRAMENTAL
@provenance ccc_id=1370 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1371 span=0..837 register=R2_SACRAMENTAL
@provenance ccc_id=1372 span=0..683 register=R2_SACRAMENTAL
Sacrificial memorial binding the one cross-sacrifice to the Church's offering.
-/
structure SacrificialMemorial where
  boundByLordsCommand : Bool
  offersCreationGiftsConverted : Bool
  isThanksgivingAndPraiseToFather : Bool
  makesPresentUniquePassover : Bool
  crossManner : OfferingManner
  altarManner : OfferingManner
  sameVictimAndHighPriest : Bool
  distinctOfferingManner : crossManner ≠ altarManner
  churchParticipatesInHeadOffering : Bool
  unitesPopeAndLocalBishop : Bool
  unitesMaryAndSaintsInGlory : Bool
  offeredForFaithfulDeparted : Bool
  augustineRedeemedCityOffering : Bool

/--
@provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1371 span=0..837 register=R2_SACRAMENTAL
Canonical verification of the Eucharist as one single sacrificial memorial.
-/
def SacrificialMemorial.isCanonical (sm : SacrificialMemorial) : Bool :=
  sm.boundByLordsCommand &&
  sm.offersCreationGiftsConverted &&
  sm.isThanksgivingAndPraiseToFather &&
  sm.makesPresentUniquePassover &&
  (sm.crossManner == .bloodyOnCross) &&
  (sm.altarManner == .unbloodySacramental) &&
  sm.sameVictimAndHighPriest &&
  sm.churchParticipatesInHeadOffering &&
  sm.unitesPopeAndLocalBishop &&
  sm.unitesMaryAndSaintsInGlory &&
  sm.offeredForFaithfulDeparted &&
  sm.augustineRedeemedCityOffering

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
The sacrifice of Calvary and the Eucharist share one victim and priest yet
differ strictly in manner of offering.
-/
theorem single_sacrifice_distinct_manner (sm : SacrificialMemorial)
    (hcan : sm.isCanonical = true) :
    sm.sameVictimAndHighPriest = true ∧
    sm.crossManner = .bloodyOnCross ∧
    sm.altarManner = .unbloodySacramental ∧
    sm.crossManner ≠ sm.altarManner := by
  have beq_iff : ∀ a b : OfferingManner, (a == b) = true ↔ a = b := by
    intro a b; cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h
  simp only [SacrificialMemorial.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1.2,
    (beq_iff _ _).mp hcan.1.1.1.1.1.1.1.2,
    (beq_iff _ _).mp hcan.1.1.1.1.1.1.2,
    sm.distinctOfferingManner⟩

/-! ## Section 5: Real Presence, Transubstantiation, & Adoration (`CCC 1373..1381`) -/

/--
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1375 span=0..1083 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1379 span=0..587 register=R2_SACRAMENTAL
@provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY
Real-presence ontology wrapping `Kernel.EucharisticPresence` and enforcing
distinct presence kinds, non-`Unit` substance/accidents, duration, and latria.
-/
structure RealPresenceDoctrine where
  kernelPresence : EucharisticPresence
  recognizedPresenceKinds : List ChristPresenceKind
  substantialPresenceIsUnique : Bool
  efficaciousWordAndSpiritConversion : Bool
  wholeChristInEveryPart : Bool
  beginsAtConsecration : Bool
  apprehendedByFaithNotSenses : Bool
  worshipOfLatriaDue : Bool
  adorationPractices : List AdorationAct
  tabernacleForSickAndAdoration : Bool

/--
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
Canonical integrity of Eucharistic Real Presence, transubstantiation, and adoration.
-/
def RealPresenceDoctrine.isCanonical (rp : RealPresenceDoctrine) : Bool :=
  rp.kernelPresence.isValidConsecration &&
  rp.recognizedPresenceKinds.contains .inWordProclaimed &&
  rp.recognizedPresenceKinds.contains .inEcclesialPrayer &&
  rp.recognizedPresenceKinds.contains .inPoorSickPrisoners &&
  rp.recognizedPresenceKinds.contains .inSevenSacraments &&
  rp.recognizedPresenceKinds.contains .inSacrificeAndMinister &&
  rp.recognizedPresenceKinds.contains .substantialUnderSpecies &&
  rp.substantialPresenceIsUnique &&
  rp.efficaciousWordAndSpiritConversion &&
  rp.kernelPresence.transubstantiation.persistsWhileSpeciesRemain &&
  rp.wholeChristInEveryPart &&
  rp.beginsAtConsecration &&
  rp.apprehendedByFaithNotSenses &&
  rp.worshipOfLatriaDue &&
  rp.adorationPractices.contains .genuflectionOrDeepBow &&
  rp.adorationPractices.contains .tabernacleReservation &&
  rp.tabernacleForSickAndAdoration

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
Substantial transubstantiation preserves sensible accidents while ruling out
merely symbolic and consubstantiation accounts.
-/
theorem realPresence_transubstantiation_invariant (rp : RealPresenceDoctrine) :
    rp.kernelPresence.transubstantiation.priorSubstance ≠
      rp.kernelPresence.transubstantiation.consecratedSubstance ∧
    rp.kernelPresence.transubstantiation.consecratedAccidents =
      rp.kernelPresence.transubstantiation.priorAccidents ∧
    rp.kernelPresence.transubstantiation.presenceMode = .substantialTransubstantiation ∧
    rp.kernelPresence.transubstantiation.presenceMode ≠ .merelySymbolic ∧
    rp.kernelPresence.transubstantiation.presenceMode ≠ .consubstantiation :=
  transubstantiation_preserves_accidents rp.kernelPresence.transubstantiation

/--
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Non-ordained ministers cannot validly consecrate the Eucharist.
-/
theorem realPresence_non_ordained_cannot_consecrate (rp : RealPresenceDoctrine)
    (hrole : rp.kernelPresence.baseConfig.minister.role = .deacon ∨
             rp.kernelPresence.baseConfig.minister.role = .layOrUnbaptized) :
    rp.kernelPresence.isValidConsecration = false :=
  non_ordained_cannot_consecrate rp.kernelPresence hrole

/--
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
Under valid consecration, the whole Christ is present by concomitance under each species.
-/
theorem realPresence_concomitance {rp : RealPresenceDoctrine}
    (hcan : rp.isCanonical = true) :
    rp.kernelPresence.transubstantiation.bodyBloodSoulDivinityPresent = true ∧
    rp.kernelPresence.transubstantiation.wholeChristUnderEachSpecies = true := by
  simp only [RealPresenceDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hval : rp.kernelPresence.isValidConsecration = true :=
    hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact concomitance_whole_christ_under_either_species hval

/-! ## Section 6: Banquet, Worthy Reception, Deontic Duties, Fruits, & Ecumenism (`CCC 1382..1401`) -/

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1387 span=0..244 register=R2_SACRAMENTAL
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
Recipient state strictly separating `isBaptized` from `hasSanctifyingGrace`
and consciousness of mortal sin (`CCC 1385, 1415`).
-/
structure EucharistRecipientState where
  isBaptized : Bool
  hasSanctifyingGrace : Bool
  consciousOfMortalSin : Bool
  absolvedInPenance : Bool
  observedEucharisticFast : Bool
  participatesOnSundayAndFeasts : Bool
  receivesAtLeastOnceYearly : Bool
  commitsToServePoor : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Worthy reception requires baptism AND sanctifying grace AND freedom from
unabsolved conscious mortal sin — baptism alone never suffices.
-/
def EucharistRecipientState.canReceiveWorthily (s : EucharistRecipientState) : Bool :=
  s.isBaptized &&
  s.hasSanctifyingGrace &&
  (!s.consciousOfMortalSin || s.absolvedInPenance)

/--
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
Precept of the Church requiring Sunday/feast attendance and annual communion.
-/
def EucharistRecipientState.fulfillsPrecept (s : EucharistRecipientState) : Bool :=
  s.participatesOnSundayAndFeasts && s.receivesAtLeastOnceYearly

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Being baptized does NOT imply possessing sanctifying grace or worthy reception.
-/
theorem baptized_does_not_imply_worthy_reception :
    ∃ s : EucharistRecipientState,
      s.isBaptized = true ∧
      s.hasSanctifyingGrace = false ∧
      s.consciousOfMortalSin = true ∧
      s.absolvedInPenance = false ∧
      s.canReceiveWorthily = false := by
  refine ⟨{
    isBaptized := true
    hasSanctifyingGrace := false
    consciousOfMortalSin := true
    absolvedInPenance := false
    observedEucharisticFast := true
    participatesOnSundayAndFeasts := true
    receivesAtLeastOnceYearly := true
    commitsToServePoor := true
  }, by decide⟩

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Any person conscious of mortal sin without sacramental absolution is barred
from worthy Eucharistic reception regardless of baptismal status.
-/
theorem conscious_mortal_sin_blocks_worthy_reception (s : EucharistRecipientState)
    (hsin : s.consciousOfMortalSin = true)
    (hnoabs : s.absolvedInPenance = false) :
    s.canReceiveWorthily = false := by
  simp [EucharistRecipientState.canReceiveWorthily, hsin, hnoabs]

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Worthy reception always entails sanctifying grace in addition to baptism.
-/
theorem worthy_reception_entails_grace_and_baptism {s : EucharistRecipientState}
    (hw : s.canReceiveWorthily = true) :
    s.isBaptized = true ∧ s.hasSanctifyingGrace = true := by
  simp only [EucharistRecipientState.canReceiveWorthily, Bool.and_eq_true] at hw
  exact hw.1

/--
@provenance ccc_id=1382 span=0..413 register=R2_SACRAMENTAL
@provenance ccc_id=1383 span=0..1045 register=R2_SACRAMENTAL
@provenance ccc_id=1384 span=0..211 register=R2_SACRAMENTAL
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1387 span=0..244 register=R2_SACRAMENTAL
@provenance ccc_id=1388 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1391 span=0..713 register=R2_SACRAMENTAL
@provenance ccc_id=1392 span=0..461 register=R2_SACRAMENTAL
@provenance ccc_id=1393 span=0..685 register=R2_SACRAMENTAL
@provenance ccc_id=1394 span=0..806 register=R2_SACRAMENTAL
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1396 span=0..1044 register=R2_SACRAMENTAL
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL
Unified banquet, deontic obligation, communion fruits, and ecumenical discipline.
-/
structure BanquetAndCommunion where
  inseparablySacrificeAndBanquet : Bool
  altarRepresentsSacrificeAndTable : Bool
  lordInvitesToReceive : Bool
  requiresStateOfGraceAndExamination : Bool
  fastAndDemeanorRecommended : Bool
  frequentCommunionRecommended : Bool
  sundayAndAnnualPrecept : Bool
  breadAloneYieldsWholeFruit : Bool
  fruitsPresent : List CommunionFruit
  easternChurchesHaveValidEucharist : Bool
  reformationLacksFullOrdersReality : Bool
  graveNecessityAdmissionRule : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
Canonical integrity of Eucharistic banquet, duties, fruits, and ecumenism.
-/
def BanquetAndCommunion.isCanonical (bc : BanquetAndCommunion) : Bool :=
  bc.inseparablySacrificeAndBanquet &&
  bc.altarRepresentsSacrificeAndTable &&
  bc.lordInvitesToReceive &&
  bc.requiresStateOfGraceAndExamination &&
  bc.fastAndDemeanorRecommended &&
  bc.frequentCommunionRecommended &&
  bc.sundayAndAnnualPrecept &&
  bc.breadAloneYieldsWholeFruit &&
  bc.fruitsPresent.contains .deepenedUnionWithChrist &&
  bc.fruitsPresent.contains .spiritualLifePreserved &&
  bc.fruitsPresent.contains .separationFromSin &&
  bc.fruitsPresent.contains .venialSinsRemitted &&
  bc.fruitsPresent.contains .futureMortalSinsGuarded &&
  bc.fruitsPresent.contains .mysticalBodyUnity &&
  bc.fruitsPresent.contains .solidarityWithPoor &&
  bc.easternChurchesHaveValidEucharist &&
  bc.reformationLacksFullOrdersReality &&
  bc.graveNecessityAdmissionRule

/--
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL
Distinction of ordinary Eucharistic admission across ecclesial categories.
-/
def CommunicantStatus.ordinaryAdmissionPermitted : CommunicantStatus → Bool
  | .catholicInGrace => true
  | .catholicConsciousGraveSin => false
  | .easternSeparatedChurch => false
  | .reformationCommunityMember => false
  | .unbaptizedCandidate => false

/-! ## Section 7: Eschatological Pledge (`CCC 1402..1405`) -/

/--
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
@provenance ccc_id=1403 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1404 span=0..432 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Eschatological hope linking the present veiled banquet to glory to come.
-/
structure EschatologicalPledge where
  dimensions : List EschatologicalDimension
  pledgeOfLifeToCome : Bool
  awaitsKingdomPassoverFulfillment : Bool
  presenceVeiledUntilParousia : Bool
  medicineOfImmortality : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Canonical check for the four eschatological facets of the Eucharist.
-/
def EschatologicalPledge.isCanonical (ep : EschatologicalPledge) : Bool :=
  ep.pledgeOfLifeToCome &&
  ep.awaitsKingdomPassoverFulfillment &&
  ep.presenceVeiledUntilParousia &&
  ep.medicineOfImmortality &&
  ep.dimensions.contains .pledgeOfFutureGlory &&
  ep.dimensions.contains .kingdomPassoverFulfillment &&
  ep.dimensions.contains .veiledPresenceAwaitingParousia &&
  ep.dimensions.contains .medicineOfImmortality

/-! ## Section 8: Unified `EucharistModel` -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Unified Pillar 2 formal model integrating all body subsystems of `CCC 1322..1405`.
-/
structure EucharistModel where
  foundation : EucharistFoundation
  names : EucharistNamesRecord
  institution : EucharistInstitution
  celebration : EucharisticCelebration
  sacrifice : SacrificialMemorial
  realPresence : RealPresenceDoctrine
  banquet : BanquetAndCommunion
  eschatology : EschatologicalPledge

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Full canonical satisfaction predicate over all body subsystems of the Eucharist.
-/
def EucharistModel.isCanonical (m : EucharistModel) : Bool :=
  m.foundation.isCanonical &&
  m.names.isComplete &&
  m.institution.isCanonical &&
  m.celebration.isCanonical &&
  m.sacrifice.isCanonical &&
  m.realPresence.isCanonical &&
  m.banquet.isCanonical &&
  m.eschatology.isCanonical

/-! ## Section 9: Non-Vacuous `R4_PASTORAL` Anchors (`1334, 1335, 1336, 1351, 1380, 1386, 1398`) -/

/--
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
Non-vacuous `TypologicalPrefiguration` anchor for `CCC 1334` (Old Covenant bread,
wine, Melchizedek, and Passover unleavened bread). Note: uses existing
`TypologicalFigureKind.liturgicalDoxology` pending any future Kernel extension.
-/
def pastoral_1334 : TypologicalPrefiguration :=
  { anchor :=
      { node := p2Chunk05[18]'(by decide)
        span := { cccId := 1334, spanStart := 0, spanEnd := 872, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1333, 1339, 1340]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1335 span=0..484 register=R4_PASTORAL
Non-vacuous `TypologicalPrefiguration` anchor for `CCC 1335` (multiplication of
loaves and Cana prefiguring Eucharistic superabundance).
-/
def pastoral_1335 : TypologicalPrefiguration :=
  { anchor :=
      { node := p2Chunk05[19]'(by decide)
        span := { cccId := 1335, spanStart := 0, spanEnd := 484, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1333, 1384, 1392]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1336 span=0..529 register=R4_PASTORAL
Non-vacuous `TypologicalPrefiguration` anchor for `CCC 1336` (the Capernaum
announcement and scandal of the Cross).
-/
def pastoral_1336 : TypologicalPrefiguration :=
  { anchor :=
      { node := p2Chunk05[20]'(by decide)
        span := { cccId := 1336, spanStart := 0, spanEnd := 529, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1339, 1365, 1381]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1351 span=0..523 register=R4_PASTORAL
Non-vacuous `LiturgicalPrayerAnchor` for `CCC 1351` (early Christian collection
for the needy during the Eucharistic presentation).
-/
def pastoral_1351 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := p2Chunk05[35]'(by decide)
        span := { cccId := 1351, spanStart := 0, spanEnd := 523, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1380 span=0..898 register=R4_PASTORAL
Non-vacuous `LiturgicalPrayerAnchor` for `CCC 1380` (fittingness of abiding
sacramental presence and contemplative adoration).
-/
def pastoral_1380 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := p2Chunk06[14]'(by decide)
        span := { cccId := 1380, spanStart := 0, spanEnd := 898, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1386 span=0..639 register=R4_PASTORAL
Non-vacuous `LiturgicalPrayerAnchor` for `CCC 1386` (Centurion's humility prayer
disposing the faithful for worthy Communion).
-/
def pastoral_1386 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := p2Chunk06[20]'(by decide)
        span := { cccId := 1386, spanStart := 0, spanEnd := 639, register := .R4_PASTORAL }
        isPastoral := by decide
        validNode := by decide
        validSpan := by decide }
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1398 span=0..409 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` for `CCC 1398` (Augustine's devotion exclamation
and prayer for Christian unity; footnote category is `COUNCIL`, so anchored via
`PastoralAnchor` directly).
-/
def pastoral_1398 : PastoralAnchor :=
  { node := p2Chunk06[32]'(by decide)
    span := { cccId := 1398, spanStart := 0, spanEnd := 409, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
@provenance ccc_id=1398 span=0..409 register=R4_PASTORAL
All seven `R4_PASTORAL` anchors match their exact `ccc_id`s inside Pillar 2.
-/
theorem all_seven_pastoral_anchors_bound :
    pastoral_1334.anchor.span.cccId = 1334 ∧
    pastoral_1335.anchor.span.cccId = 1335 ∧
    pastoral_1336.anchor.span.cccId = 1336 ∧
    pastoral_1351.anchor.span.cccId = 1351 ∧
    pastoral_1380.anchor.span.cccId = 1380 ∧
    pastoral_1386.anchor.span.cccId = 1386 ∧
    pastoral_1398.span.cccId = 1398 := by
  decide

/-! ## Section 10: *In Brief* `B40` (`CCC 1406..1419`) Entailment & Explicit Bridges -/

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
Explicit bridge premise supplying the Johannine Bread of Life citation behind `CCC 1406`.
-/
structure Jn6BreadOfLifeBridge_1406 where
  citesJohnSixEternalLife : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
Explicit bridge premise articulating reparation for sins and petitionary benefits.
-/
structure ReparationAndBenefitsBridge_1414 where
  offeredInReparationForSins : Bool
  requestsSpiritualAndTemporalBenefits : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
Explicit bridge premise naming the explicit annual frequency obligation.
-/
structure AnnualFrequencyBridge_1417 where
  minimumOncePerYear : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
Explicit bridge premise linking visits to the Blessed Sacrament to gratitude and duty.
-/
structure VisitAdorationBridge_1418 where
  visitExpressesGratitudeLoveDuty : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Explicit bridge premise naming identification with Christ's Heart and Mary's heavenly union.
-/
structure HeavenlyCommunionBridge_1419 where
  identifiesWithChristsHeart : Bool
  unitesWithMaryAndSaints : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL -/
def InBrief_1406 (m : EucharistModel) (b : Jn6BreadOfLifeBridge_1406) : Prop :=
  b.citesJohnSixEternalLife = true ∧ m.banquet.lordInvitesToReceive = true

/-- @provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL -/
def InBrief_1407 (m : EucharistModel) : Prop :=
  m.foundation.isSourceAndSummitOfChristianLife = true ∧
  m.sacrifice.churchParticipatesInHeadOffering = true ∧
  m.sacrifice.isThanksgivingAndPraiseToFather = true

/-- @provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL -/
def InBrief_1408 (m : EucharistModel) : Prop :=
  m.celebration.unifiesWordAndTable = true ∧
  m.celebration.includesAnaphoraPrefaceThanksgiving = true ∧
  m.celebration.includesLordsPrayerFractionAndCommunion = true ∧
  m.realPresence.kernelPresence.isValidConsecration = true

/-- @provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL -/
def InBrief_1409 (m : EucharistModel) : Prop :=
  m.sacrifice.makesPresentUniquePassover = true

/-- @provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL -/
def InBrief_1410 (m : EucharistModel) : Prop :=
  m.sacrifice.sameVictimAndHighPriest = true ∧
  m.realPresence.kernelPresence.ministerInPersonaChristiCapitis = true

/-- @provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL -/
def InBrief_1411 (m : EucharistModel) : Prop :=
  m.realPresence.kernelPresence.baseConfig.minister.role = .bishop ∨
  m.realPresence.kernelPresence.baseConfig.minister.role = .priest

/-- @provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL -/
def InBrief_1412 (m : EucharistModel) : Prop :=
  m.realPresence.kernelPresence.wheatBreadUsed = true ∧
  m.realPresence.kernelPresence.grapeWineUsed = true ∧
  m.realPresence.kernelPresence.epiclesisInvoked = true ∧
  m.realPresence.kernelPresence.wordsOfInstitutionSpoken = true

/-- @provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY -/
def InBrief_1413 (m : EucharistModel) : Prop :=
  m.realPresence.kernelPresence.transubstantiation.presenceMode = .substantialTransubstantiation ∧
  m.realPresence.kernelPresence.transubstantiation.priorSubstance ≠
    m.realPresence.kernelPresence.transubstantiation.consecratedSubstance ∧
  m.realPresence.kernelPresence.transubstantiation.consecratedAccidents =
    m.realPresence.kernelPresence.transubstantiation.priorAccidents ∧
  m.realPresence.kernelPresence.transubstantiation.bodyBloodSoulDivinityPresent = true

/-- @provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL -/
def InBrief_1414 (m : EucharistModel) (b : ReparationAndBenefitsBridge_1414) : Prop :=
  m.sacrifice.offeredForFaithfulDeparted = true ∧
  b.offeredInReparationForSins = true ∧
  b.requestsSpiritualAndTemporalBenefits = true

/-- @provenance ccc_id=1415 span=0..222 register=R3_DEONTIC -/
def InBrief_1415 (m : EucharistModel) : Prop :=
  m.banquet.requiresStateOfGraceAndExamination = true ∧
  (∀ s : EucharistRecipientState,
    s.consciousOfMortalSin = true → s.absolvedInPenance = false → s.canReceiveWorthily = false)

/-- @provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL -/
def InBrief_1416 (m : EucharistModel) : Prop :=
  m.banquet.fruitsPresent.contains .deepenedUnionWithChrist = true ∧
  m.banquet.fruitsPresent.contains .venialSinsRemitted = true ∧
  m.banquet.fruitsPresent.contains .futureMortalSinsGuarded = true ∧
  m.banquet.fruitsPresent.contains .mysticalBodyUnity = true

/-- @provenance ccc_id=1417 span=0..176 register=R3_DEONTIC -/
def InBrief_1417 (m : EucharistModel) (b : AnnualFrequencyBridge_1417) : Prop :=
  m.banquet.frequentCommunionRecommended = true ∧
  m.banquet.sundayAndAnnualPrecept = true ∧
  b.minimumOncePerYear = true

/-- @provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL -/
def InBrief_1418 (m : EucharistModel) (b : VisitAdorationBridge_1418) : Prop :=
  m.realPresence.worshipOfLatriaDue = true ∧
  b.visitExpressesGratitudeLoveDuty = true

/-- @provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL -/
def InBrief_1419 (m : EucharistModel) (b : HeavenlyCommunionBridge_1419) : Prop :=
  m.eschatology.pledgeOfLifeToCome = true ∧
  m.sacrifice.unitesMaryAndSaintsInGlory = true ∧
  b.identifiesWithChristsHeart = true ∧
  b.unitesWithMaryAndSaints = true

/--
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Helper proving valid Eucharistic consecration requires a bishop or priest minister.
-/
theorem valid_consecration_implies_ordained_minister {e : EucharisticPresence}
    (hval : e.isValidConsecration = true) :
    e.baseConfig.minister.role = .bishop ∨ e.baseConfig.minister.role = .priest := by
  cases hrole : e.baseConfig.minister.role with
  | bishop => exact Or.inl rfl
  | priest => exact Or.inr rfl
  | deacon =>
    have hf := non_ordained_cannot_consecrate e (Or.inl hrole)
    rw [hf] at hval; cases hval
  | layOrUnbaptized =>
    have hf := non_ordained_cannot_consecrate e (Or.inr hrole)
    rw [hf] at hval; cases hval

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Complete entailment of *In Brief* block `B40` (`CCC 1406..1419`) from a canonical
`EucharistModel` plus explicit, auditable bridge premise hypotheses.
-/
theorem entails_B40_complete (m : EucharistModel) (hcan : m.isCanonical = true)
    (b1406 : Jn6BreadOfLifeBridge_1406) (hb06 : b1406.citesJohnSixEternalLife = true)
    (b1414 : ReparationAndBenefitsBridge_1414)
    (hb14a : b1414.offeredInReparationForSins = true)
    (hb14b : b1414.requestsSpiritualAndTemporalBenefits = true)
    (b1417 : AnnualFrequencyBridge_1417) (hb17 : b1417.minimumOncePerYear = true)
    (b1418 : VisitAdorationBridge_1418) (hb18 : b1418.visitExpressesGratitudeLoveDuty = true)
    (b1419 : HeavenlyCommunionBridge_1419)
    (hb19a : b1419.identifiesWithChristsHeart = true)
    (hb19b : b1419.unitesWithMaryAndSaints = true) :
    InBrief_1406 m b1406 ∧
    InBrief_1407 m ∧
    InBrief_1408 m ∧
    InBrief_1409 m ∧
    InBrief_1410 m ∧
    InBrief_1411 m ∧
    InBrief_1412 m ∧
    InBrief_1413 m ∧
    InBrief_1414 m b1414 ∧
    InBrief_1415 m ∧
    InBrief_1416 m ∧
    InBrief_1417 m b1417 ∧
    InBrief_1418 m b1418 ∧
    InBrief_1419 m b1419 := by
  simp only [EucharistModel.isCanonical,
    EucharistFoundation.isCanonical,
    EucharisticCelebration.isCanonical,
    SacrificialMemorial.isCanonical,
    RealPresenceDoctrine.isCanonical,
    BanquetAndCommunion.isCanonical,
    EschatologicalPledge.isCanonical,
    Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨⟨⟨hfnd, _hnm⟩, _hinst⟩, hcel⟩, hsac⟩, hrp⟩, hbc⟩, hesc⟩
  have hval : m.realPresence.kernelPresence.isValidConsecration = true :=
    hrp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hvalParts := hval
  simp only [EucharisticPresence.isValidConsecration, Bool.and_eq_true] at hvalParts
  have htr := realPresence_transubstantiation_invariant m.realPresence
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hb06, hbc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨hfnd.1.1.1.1.2, hsac.1.1.1.1.2, hsac.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨hcel.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hcel.1.1.1.1.1.1.1.1.1.1.2,
      hcel.1.1.1.1.1.1.1.2,
      hval⟩
  · exact hsac.1.1.1.1.1.1.1.1.2
  · exact ⟨hsac.1.1.1.1.1.2, hvalParts.1.1.1.1.1.1.1.2⟩
  · exact valid_consecration_implies_ordained_minister hval
  · exact ⟨hvalParts.1.1.1.1.1.1.2,
      hvalParts.1.1.1.1.1.2,
      hvalParts.1.1.1.2,
      hvalParts.1.1.1.1.2⟩
  · exact ⟨htr.2.2.1, htr.1, htr.2.1, hvalParts.1.2⟩
  · exact ⟨hsac.1.2, hb14a, hb14b⟩
  · exact ⟨hbc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      fun s h1 h2 => conscious_mortal_sin_blocks_worthy_reception s h1 h2⟩
  · exact ⟨hbc.1.1.1.1.1.1.1.1.1.2,
      hbc.1.1.1.1.1.1.2,
      hbc.1.1.1.1.1.2,
      hbc.1.1.1.1.2⟩
  · exact ⟨hbc.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hbc.1.1.1.1.1.1.1.1.1.1.1.2,
      hb17⟩
  · exact ⟨hrp.1.1.1.2, hb18⟩
  · exact ⟨hesc.1.1.1.1.1.1.1, hsac.1.1.2, hb19a, hb19b⟩

/-! ## Section 11: Canonical Non-Degenerate Witness & Separation Theorems -/

private def canonicalTransubstantiation : Transubstantiation :=
  { Substance := EucharisticSubstanceCarrier
    Accidents := EucharisticAccidentsCarrier
    priorSubstance := .wheatBreadSubstance
    consecratedSubstance := .christBodyAndBloodSubstance
    priorAccidents := .breadSpeciesAppearance
    consecratedAccidents := .breadSpeciesAppearance
    substanceChanged := fun h => by cases h
    accidentsPreserved := rfl
    presenceMode := .substantialTransubstantiation
    modeIsTransubstantiation := rfl
    bodyBloodSoulDivinityPresent := true
    wholeChristUnderEachSpecies := true
    persistsWhileSpeciesRemain := true }

private def canonicalEucharistIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "consecrateEucharist"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def canonicalEucharistBaseConfig : SacramentalConfig :=
  { sacrament := .eucharist
    matter := { kind := .eucharist, isProperMatter := true, physicalSign := "wheatBreadAndGrapeWine" }
    form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention := canonicalEucharistIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
Canonical non-degenerate witness inhabiting `EucharistModel`.
-/
def canonicalEucharistModel : EucharistModel :=
  { foundation :=
      { completesInitiationAfterBaptismAndConfirmation := true
        institutedAtLastSupper := true
        perpetuatesSacrificeOfCross := true
        isSourceAndSummitOfChristianLife := true
        otherSacramentsOrderedToIt := true
        signAndCauseOfEcclesialUnity := true
        anticipatesHeavenlyLiturgy := true
        summaryOfCatholicFaith := true }
    names :=
      { recognizedTitles :=
          [ .eucharistThanksgiving, .lordsSupper, .breakingOfBread
          , .eucharisticAssembly, .paschalMemorial, .holySacrifice
          , .holyCommunion, .sanctaHolyThings, .holyMassMissa ]
        coversThanksgiving := true
        coversPassoverSupper := true
        coversMemorialSacrifice := true
        coversCommunionAndSancta := true
        coversSendingForthMissa := true }
    institution :=
      { breadAndWineCentralSigns := true
        christWordsAndSpiritEpiclesis := true
        lovingUntoTheEndWashingFeet := true
        attestedBySynopticsPaulAndJohn := true
        fulfillsOldCovenantPassover := true
        commandToRepeatLiturgically := true
        apostolicBreakingOfBreadContinuity := true
        sundayResurrectionDayGathering := true
        pilgrimAdvanceUntilReturn := true }
    celebration :=
      { attestedSinceJustinMartyr := true
        unifiesWordAndTable := true
        mirrorsEmmausJourney := true
        christPrincipalAgentThroughOrdained := true
        includesScriptureHomilyAndPrayers := true
        presentsBreadAndWineAtAltar := true
        includesAnaphoraPrefaceThanksgiving := true
        includesEpiclesisOnGiftsAndAssembly := true
        includesAnamnesisAndIntercessions := true
        includesLordsPrayerFractionAndCommunion := true
        liturgicalPartsPresent :=
          [ .assemblyGathering, .liturgyOfTheWord, .offertoryPresentation
          , .anaphoraPreface, .epiclesisInvocation, .institutionNarrative
          , .anamnesisAndIntercessions, .communionBanquet, .dismissalMission ] }
    sacrifice :=
      { boundByLordsCommand := true
        offersCreationGiftsConverted := true
        isThanksgivingAndPraiseToFather := true
        makesPresentUniquePassover := true
        crossManner := .bloodyOnCross
        altarManner := .unbloodySacramental
        sameVictimAndHighPriest := true
        distinctOfferingManner := fun h => by cases h
        churchParticipatesInHeadOffering := true
        unitesPopeAndLocalBishop := true
        unitesMaryAndSaintsInGlory := true
        offeredForFaithfulDeparted := true
        augustineRedeemedCityOffering := true }
    realPresence :=
      { kernelPresence :=
          { baseConfig := canonicalEucharistBaseConfig
            transubstantiation := canonicalTransubstantiation
            ministerInPersonaChristiCapitis := true
            wheatBreadUsed := true
            grapeWineUsed := true
            wordsOfInstitutionSpoken := true
            epiclesisInvoked := true
            sacramentalSacrificeRepresented := true
            recipientInStateOfGrace := true
            recipientConsciousOfGraveSin := false }
        recognizedPresenceKinds :=
          [ .inWordProclaimed, .inEcclesialPrayer, .inPoorSickPrisoners
          , .inSevenSacraments, .inSacrificeAndMinister, .substantialUnderSpecies ]
        substantialPresenceIsUnique := true
        efficaciousWordAndSpiritConversion := true
        wholeChristInEveryPart := true
        beginsAtConsecration := true
        apprehendedByFaithNotSenses := true
        worshipOfLatriaDue := true
        adorationPractices :=
          [ .genuflectionOrDeepBow, .tabernacleReservation
          , .solemnExpositionVisit, .communionProcession ]
        tabernacleForSickAndAdoration := true }
    banquet :=
      { inseparablySacrificeAndBanquet := true
        altarRepresentsSacrificeAndTable := true
        lordInvitesToReceive := true
        requiresStateOfGraceAndExamination := true
        fastAndDemeanorRecommended := true
        frequentCommunionRecommended := true
        sundayAndAnnualPrecept := true
        breadAloneYieldsWholeFruit := true
        fruitsPresent :=
          [ .deepenedUnionWithChrist, .spiritualLifePreserved, .separationFromSin
          , .venialSinsRemitted, .futureMortalSinsGuarded, .mysticalBodyUnity
          , .solidarityWithPoor ]
        easternChurchesHaveValidEucharist := true
        reformationLacksFullOrdersReality := true
        graveNecessityAdmissionRule := true }
    eschatology :=
      { dimensions :=
          [ .pledgeOfFutureGlory, .kingdomPassoverFulfillment
          , .veiledPresenceAwaitingParousia, .medicineOfImmortality ]
        pledgeOfLifeToCome := true
        awaitsKingdomPassoverFulfillment := true
        presenceVeiledUntilParousia := true
        medicineOfImmortality := true } }

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Master non-degeneracy theorem witnessing canonical validity, non-`Unit`
substance and accidents separation, baptism vs. state-of-grace separation,
anti-symbolic/consubstantiation exclusion, and complete `B40` entailment.
-/
theorem canonicalEucharistModel_non_degenerate :
    canonicalEucharistModel.isCanonical = true ∧
    canonicalEucharistModel.realPresence.kernelPresence.isWorthyReception = true ∧
    EucharisticSubstanceCarrier.wheatBreadSubstance ≠
      EucharisticSubstanceCarrier.christBodyAndBloodSubstance ∧
    EucharisticAccidentsCarrier.breadSpeciesAppearance ≠
      EucharisticAccidentsCarrier.wineSpeciesAppearance ∧
    (∃ s1 s2 : EucharistRecipientState,
      s1.isBaptized = true ∧ s1.hasSanctifyingGrace = true ∧ s1.canReceiveWorthily = true ∧
      s2.isBaptized = true ∧ s2.hasSanctifyingGrace = false ∧ s2.canReceiveWorthily = false) ∧
    (InBrief_1413 canonicalEucharistModel ∧ InBrief_1415 canonicalEucharistModel) := by
  have hcan : canonicalEucharistModel.isCanonical = true := by decide
  have hb40 := entails_B40_complete canonicalEucharistModel hcan
    ⟨true⟩ rfl ⟨true, true⟩ rfl rfl ⟨true⟩ rfl ⟨true⟩ rfl ⟨true, true⟩ rfl rfl
  refine ⟨hcan, by decide, (fun h => by cases h), (fun h => by cases h), ?_,
    ⟨hb40.2.2.2.2.2.2.2.1, hb40.2.2.2.2.2.2.2.2.2.1⟩⟩
  refine ⟨{
    isBaptized := true
    hasSanctifyingGrace := true
    consciousOfMortalSin := false
    absolvedInPenance := false
    observedEucharisticFast := true
    participatesOnSundayAndFeasts := true
    receivesAtLeastOnceYearly := true
    commitsToServePoor := true
  }, {
    isBaptized := true
    hasSanctifyingGrace := false
    consciousOfMortalSin := true
    absolvedInPenance := false
    observedEucharisticFast := true
    participatesOnSundayAndFeasts := true
    receivesAtLeastOnceYearly := true
    commitsToServePoor := true
  }, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 12: Structural Provenance Verification for All 98 Paragraphs (`CCC 1322..1419`) -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1323 span=0..509 register=R2_SACRAMENTAL
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1325 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=1326 span=0..150 register=R2_SACRAMENTAL
@provenance ccc_id=1327 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1329 span=0..849 register=R2_SACRAMENTAL
@provenance ccc_id=1330 span=0..751 register=R2_SACRAMENTAL
@provenance ccc_id=1331 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
@provenance ccc_id=1335 span=0..484 register=R4_PASTORAL
@provenance ccc_id=1336 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1337 span=0..552 register=R2_SACRAMENTAL
@provenance ccc_id=1338 span=0..304 register=R2_SACRAMENTAL
@provenance ccc_id=1339 span=0..885 register=R2_SACRAMENTAL
@provenance ccc_id=1340 span=0..397 register=R2_SACRAMENTAL
@provenance ccc_id=1341 span=0..339 register=R2_SACRAMENTAL
@provenance ccc_id=1342 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1343 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1344 span=0..270 register=R2_SACRAMENTAL
@provenance ccc_id=1345 span=0..1617 register=R2_SACRAMENTAL
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1347 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1349 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1350 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=1351 span=0..523 register=R4_PASTORAL
@provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1353 span=0..593 register=R2_SACRAMENTAL
@provenance ccc_id=1354 span=0..544 register=R2_SACRAMENTAL
@provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL
@provenance ccc_id=1356 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1357 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1358 span=0..207 register=R2_SACRAMENTAL
@provenance ccc_id=1359 span=0..452 register=R2_SACRAMENTAL
@provenance ccc_id=1360 span=0..271 register=R2_SACRAMENTAL
@provenance ccc_id=1361 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1362 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1363 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1364 span=0..394 register=R2_SACRAMENTAL
@provenance ccc_id=1365 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1368 span=0..879 register=R2_SACRAMENTAL
@provenance ccc_id=1369 span=0..1070 register=R2_SACRAMENTAL
@provenance ccc_id=1370 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1371 span=0..837 register=R2_SACRAMENTAL
@provenance ccc_id=1372 span=0..683 register=R2_SACRAMENTAL
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1375 span=0..1083 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1379 span=0..587 register=R2_SACRAMENTAL
@provenance ccc_id=1380 span=0..898 register=R4_PASTORAL
@provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY
@provenance ccc_id=1382 span=0..413 register=R2_SACRAMENTAL
@provenance ccc_id=1383 span=0..1045 register=R2_SACRAMENTAL
@provenance ccc_id=1384 span=0..211 register=R2_SACRAMENTAL
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1386 span=0..639 register=R4_PASTORAL
@provenance ccc_id=1387 span=0..244 register=R2_SACRAMENTAL
@provenance ccc_id=1388 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1391 span=0..713 register=R2_SACRAMENTAL
@provenance ccc_id=1392 span=0..461 register=R2_SACRAMENTAL
@provenance ccc_id=1393 span=0..685 register=R2_SACRAMENTAL
@provenance ccc_id=1394 span=0..806 register=R2_SACRAMENTAL
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1396 span=0..1044 register=R2_SACRAMENTAL
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
@provenance ccc_id=1398 span=0..409 register=R4_PASTORAL
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
@provenance ccc_id=1403 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1404 span=0..432 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Exhaustive list of all 98 `ProvenanceSpan` records covering `CCC 1322..1419`.
-/
def eucharistSpans : List ProvenanceSpan :=
  [ { cccId := 1322, spanStart := 0, spanEnd := 272, register := .R2_SACRAMENTAL }
  , { cccId := 1323, spanStart := 0, spanEnd := 509, register := .R2_SACRAMENTAL }
  , { cccId := 1324, spanStart := 0, spanEnd := 333, register := .R2_SACRAMENTAL }
  , { cccId := 1325, spanStart := 0, spanEnd := 332, register := .R2_SACRAMENTAL }
  , { cccId := 1326, spanStart := 0, spanEnd := 150, register := .R2_SACRAMENTAL }
  , { cccId := 1327, spanStart := 0, spanEnd := 167, register := .R2_SACRAMENTAL }
  , { cccId := 1328, spanStart := 0, spanEnd := 374, register := .R2_SACRAMENTAL }
  , { cccId := 1329, spanStart := 0, spanEnd := 849, register := .R2_SACRAMENTAL }
  , { cccId := 1330, spanStart := 0, spanEnd := 751, register := .R2_SACRAMENTAL }
  , { cccId := 1331, spanStart := 0, spanEnd := 349, register := .R2_SACRAMENTAL }
  , { cccId := 1332, spanStart := 0, spanEnd := 205, register := .R2_SACRAMENTAL }
  , { cccId := 1333, spanStart := 0, spanEnd := 847, register := .R2_SACRAMENTAL }
  , { cccId := 1334, spanStart := 0, spanEnd := 872, register := .R4_PASTORAL }
  , { cccId := 1335, spanStart := 0, spanEnd := 484, register := .R4_PASTORAL }
  , { cccId := 1336, spanStart := 0, spanEnd := 529, register := .R4_PASTORAL }
  , { cccId := 1337, spanStart := 0, spanEnd := 552, register := .R2_SACRAMENTAL }
  , { cccId := 1338, spanStart := 0, spanEnd := 304, register := .R2_SACRAMENTAL }
  , { cccId := 1339, spanStart := 0, spanEnd := 885, register := .R2_SACRAMENTAL }
  , { cccId := 1340, spanStart := 0, spanEnd := 397, register := .R2_SACRAMENTAL }
  , { cccId := 1341, spanStart := 0, spanEnd := 339, register := .R2_SACRAMENTAL }
  , { cccId := 1342, spanStart := 0, spanEnd := 353, register := .R2_SACRAMENTAL }
  , { cccId := 1343, spanStart := 0, spanEnd := 356, register := .R2_SACRAMENTAL }
  , { cccId := 1344, spanStart := 0, spanEnd := 270, register := .R2_SACRAMENTAL }
  , { cccId := 1345, spanStart := 0, spanEnd := 1617, register := .R2_SACRAMENTAL }
  , { cccId := 1346, spanStart := 0, spanEnd := 613, register := .R2_SACRAMENTAL }
  , { cccId := 1347, spanStart := 0, spanEnd := 230, register := .R2_SACRAMENTAL }
  , { cccId := 1348, spanStart := 0, spanEnd := 720, register := .R2_SACRAMENTAL }
  , { cccId := 1349, spanStart := 0, spanEnd := 496, register := .R2_SACRAMENTAL }
  , { cccId := 1350, spanStart := 0, spanEnd := 696, register := .R2_SACRAMENTAL }
  , { cccId := 1351, spanStart := 0, spanEnd := 523, register := .R4_PASTORAL }
  , { cccId := 1352, spanStart := 0, spanEnd := 434, register := .R2_SACRAMENTAL }
  , { cccId := 1353, spanStart := 0, spanEnd := 593, register := .R2_SACRAMENTAL }
  , { cccId := 1354, spanStart := 0, spanEnd := 544, register := .R2_SACRAMENTAL }
  , { cccId := 1355, spanStart := 0, spanEnd := 552, register := .R2_SACRAMENTAL }
  , { cccId := 1356, spanStart := 0, spanEnd := 292, register := .R2_SACRAMENTAL }
  , { cccId := 1357, spanStart := 0, spanEnd := 353, register := .R2_SACRAMENTAL }
  , { cccId := 1358, spanStart := 0, spanEnd := 207, register := .R2_SACRAMENTAL }
  , { cccId := 1359, spanStart := 0, spanEnd := 452, register := .R2_SACRAMENTAL }
  , { cccId := 1360, spanStart := 0, spanEnd := 271, register := .R2_SACRAMENTAL }
  , { cccId := 1361, spanStart := 0, spanEnd := 362, register := .R2_SACRAMENTAL }
  , { cccId := 1362, spanStart := 0, spanEnd := 285, register := .R2_SACRAMENTAL }
  , { cccId := 1363, spanStart := 0, spanEnd := 451, register := .R2_SACRAMENTAL }
  , { cccId := 1364, spanStart := 0, spanEnd := 394, register := .R2_SACRAMENTAL }
  , { cccId := 1365, spanStart := 0, spanEnd := 451, register := .R2_SACRAMENTAL }
  , { cccId := 1366, spanStart := 0, spanEnd := 790, register := .R2_SACRAMENTAL }
  , { cccId := 1367, spanStart := 0, spanEnd := 499, register := .R2_SACRAMENTAL }
  , { cccId := 1368, spanStart := 0, spanEnd := 879, register := .R2_SACRAMENTAL }
  , { cccId := 1369, spanStart := 0, spanEnd := 1070, register := .R2_SACRAMENTAL }
  , { cccId := 1370, spanStart := 0, spanEnd := 381, register := .R2_SACRAMENTAL }
  , { cccId := 1371, spanStart := 0, spanEnd := 837, register := .R2_SACRAMENTAL }
  , { cccId := 1372, spanStart := 0, spanEnd := 683, register := .R2_SACRAMENTAL }
  , { cccId := 1373, spanStart := 0, spanEnd := 466, register := .R1_ONTOLOGY }
  , { cccId := 1374, spanStart := 0, spanEnd := 720, register := .R1_ONTOLOGY }
  , { cccId := 1375, spanStart := 0, spanEnd := 1083, register := .R1_ONTOLOGY }
  , { cccId := 1376, spanStart := 0, spanEnd := 596, register := .R1_ONTOLOGY }
  , { cccId := 1377, spanStart := 0, spanEnd := 303, register := .R1_ONTOLOGY }
  , { cccId := 1378, spanStart := 0, spanEnd := 532, register := .R2_SACRAMENTAL }
  , { cccId := 1379, spanStart := 0, spanEnd := 587, register := .R2_SACRAMENTAL }
  , { cccId := 1380, spanStart := 0, spanEnd := 898, register := .R4_PASTORAL }
  , { cccId := 1381, spanStart := 0, spanEnd := 827, register := .R1_ONTOLOGY }
  , { cccId := 1382, spanStart := 0, spanEnd := 413, register := .R2_SACRAMENTAL }
  , { cccId := 1383, spanStart := 0, spanEnd := 1045, register := .R2_SACRAMENTAL }
  , { cccId := 1384, spanStart := 0, spanEnd := 211, register := .R2_SACRAMENTAL }
  , { cccId := 1385, spanStart := 0, spanEnd := 561, register := .R3_DEONTIC }
  , { cccId := 1386, spanStart := 0, spanEnd := 639, register := .R4_PASTORAL }
  , { cccId := 1387, spanStart := 0, spanEnd := 244, register := .R2_SACRAMENTAL }
  , { cccId := 1388, spanStart := 0, spanEnd := 381, register := .R2_SACRAMENTAL }
  , { cccId := 1389, spanStart := 0, spanEnd := 365, register := .R3_DEONTIC }
  , { cccId := 1390, spanStart := 0, spanEnd := 521, register := .R2_SACRAMENTAL }
  , { cccId := 1391, spanStart := 0, spanEnd := 713, register := .R2_SACRAMENTAL }
  , { cccId := 1392, spanStart := 0, spanEnd := 461, register := .R2_SACRAMENTAL }
  , { cccId := 1393, spanStart := 0, spanEnd := 685, register := .R2_SACRAMENTAL }
  , { cccId := 1394, spanStart := 0, spanEnd := 806, register := .R2_SACRAMENTAL }
  , { cccId := 1395, spanStart := 0, spanEnd := 436, register := .R2_SACRAMENTAL }
  , { cccId := 1396, spanStart := 0, spanEnd := 1044, register := .R2_SACRAMENTAL }
  , { cccId := 1397, spanStart := 0, spanEnd := 462, register := .R3_DEONTIC }
  , { cccId := 1398, spanStart := 0, spanEnd := 409, register := .R4_PASTORAL }
  , { cccId := 1399, spanStart := 0, spanEnd := 488, register := .R2_SACRAMENTAL }
  , { cccId := 1400, spanStart := 0, spanEnd := 566, register := .R2_SACRAMENTAL }
  , { cccId := 1401, spanStart := 0, spanEnd := 379, register := .R2_SACRAMENTAL }
  , { cccId := 1402, spanStart := 0, spanEnd := 466, register := .R2_SACRAMENTAL }
  , { cccId := 1403, spanStart := 0, spanEnd := 500, register := .R2_SACRAMENTAL }
  , { cccId := 1404, spanStart := 0, spanEnd := 432, register := .R2_SACRAMENTAL }
  , { cccId := 1405, spanStart := 0, spanEnd := 381, register := .R2_SACRAMENTAL }
  , { cccId := 1406, spanStart := 0, spanEnd := 233, register := .R2_SACRAMENTAL }
  , { cccId := 1407, spanStart := 0, spanEnd := 305, register := .R2_SACRAMENTAL }
  , { cccId := 1408, spanStart := 0, spanEnd := 338, register := .R2_SACRAMENTAL }
  , { cccId := 1409, spanStart := 0, spanEnd := 192, register := .R2_SACRAMENTAL }
  , { cccId := 1410, spanStart := 0, spanEnd := 277, register := .R2_SACRAMENTAL }
  , { cccId := 1411, spanStart := 0, spanEnd := 148, register := .R2_SACRAMENTAL }
  , { cccId := 1412, spanStart := 0, spanEnd := 311, register := .R2_SACRAMENTAL }
  , { cccId := 1413, spanStart := 0, spanEnd := 347, register := .R1_ONTOLOGY }
  , { cccId := 1414, spanStart := 0, spanEnd := 152, register := .R2_SACRAMENTAL }
  , { cccId := 1415, spanStart := 0, spanEnd := 222, register := .R3_DEONTIC }
  , { cccId := 1416, spanStart := 0, spanEnd := 328, register := .R2_SACRAMENTAL }
  , { cccId := 1417, spanStart := 0, spanEnd := 176, register := .R3_DEONTIC }
  , { cccId := 1418, spanStart := 0, spanEnd := 265, register := .R2_SACRAMENTAL }
  , { cccId := 1419, spanStart := 0, spanEnd := 355, register := .R2_SACRAMENTAL } ]

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Aligned 98-node slice of Pillar 2 for linear-time provenance checking.
-/
def eucharistNodes : List ParagraphNode :=
  p2Chunk05.drop 6 ++ p2Chunk06 ++ p2Chunk07.take 4

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
All 98 `eucharistSpans` match exact `ParagraphNode` IDs, bounds, and registers
inside `p2Chunk05.drop 6 ++ p2Chunk06 ++ p2Chunk07.take 4`.
-/
theorem eucharistSpans_fit_pillar2 :
    eucharistSpans.length = 98 ∧
    eucharistNodes.length = 98 ∧
    (List.zipWith ProvenanceSpan.fitsNode eucharistSpans eucharistNodes).all id = true := by
  decide

end FormalCCC.BlindA.Pillar2.SacramentOfEucharist
