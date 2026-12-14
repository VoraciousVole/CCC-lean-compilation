import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_14_TheFall_OriginalSin`
(`CCC 385..421`):
- Tier 1 cluster (`37/37` paragraphs: `23 R1_ONTOLOGY`, `1 R2_SACRAMENTAL`, `13 R3_DEONTIC`,
  `inBriefBlock_12`)
- Substantive formalization of:
  1. Reality of sin, mystery of evil, and angelic fall (`CCC 385..395`), integrating
     `Kernel.CreedExt.PrivatioBoni` and `EvilOriginKind` to block Manichaean dualism
     and secular reductionisms while grounding diabolic limitation in divine providence;
  2. Primal human fall and historical universality of sin (`CCC 396..401`), integrating
     `Kernel.Deontic.MoralAct` and `Kernel.Core.HumanFreedom`;
  3. Transmitted original sin vs. personal act, wounded-not-destroyed human nature,
     anti-Pelagian and anti-total-depravity bounds, and Baptismal regeneration
     (`CCC 402..407`), integrating `Kernel.CreedExt.OriginalSinTransmission`, `SinMode`,
     and `Kernel.Sacramental` (`403` `R2_SACRAMENTAL`, `405`);
  4. Sin of the world, spiritual combat, Protoevangelium, New Adam/New Eve victory, and
     redemptive permission of evil (`CCC 408..412`), integrating `GraceFreeWillCooperation`;
  5. *In Brief* summaries (`CCC 413..421`): direct Body entailments (`416, 417, 418`) and
     direct cores (`414, 419, 420`) cleanly separated from explicit `Prop` bridge
     hypotheses (`413, 414, 415, 419, 420, 421`) under zero smoothing.

Epistemically isolated from Track B and Adjudicated modules.
-/

namespace FormalCCC.BlindA.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata & All 37 Structural Nodes (`CCC 385..421`) -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
Cluster descriptor for `P1_14_TheFall_OriginalSin` (`CCC 385..421`).
-/
def clusterRef_P1_14 : ClusterRef :=
  { clusterId := "P1_14_TheFall_OriginalSin"
    pillar := 1
    startId := 385
    endId := 421
    dominantRegister := .R1_ONTOLOGY }

/-- @provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY -/
def node385 : ParagraphNode := p1Chunk07[34]'(by decide)
/-- @provenance ccc_id=386 span=0..407 register=R3_DEONTIC -/
def node386 : ParagraphNode := p1Chunk07[35]'(by decide)
/-- @provenance ccc_id=387 span=0..560 register=R3_DEONTIC -/
def node387 : ParagraphNode := p1Chunk07[36]'(by decide)
/-- @provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY -/
def node388 : ParagraphNode := p1Chunk07[37]'(by decide)
/-- @provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY -/
def node389 : ParagraphNode := p1Chunk07[38]'(by decide)
/-- @provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY -/
def node390 : ParagraphNode := p1Chunk07[39]'(by decide)
/-- @provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY -/
def node391 : ParagraphNode := p1Chunk07[40]'(by decide)
/-- @provenance ccc_id=392 span=0..356 register=R3_DEONTIC -/
def node392 : ParagraphNode := p1Chunk07[41]'(by decide)
/-- @provenance ccc_id=393 span=0..246 register=R3_DEONTIC -/
def node393 : ParagraphNode := p1Chunk07[42]'(by decide)
/-- @provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY -/
def node394 : ParagraphNode := p1Chunk07[43]'(by decide)
/-- @provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY -/
def node395 : ParagraphNode := p1Chunk07[44]'(by decide)
/-- @provenance ccc_id=396 span=0..587 register=R3_DEONTIC -/
def node396 : ParagraphNode := p1Chunk07[45]'(by decide)
/-- @provenance ccc_id=397 span=0..253 register=R3_DEONTIC -/
def node397 : ParagraphNode := p1Chunk07[46]'(by decide)
/-- @provenance ccc_id=398 span=0..406 register=R3_DEONTIC -/
def node398 : ParagraphNode := p1Chunk07[47]'(by decide)
/-- @provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY -/
def node399 : ParagraphNode := p1Chunk07[48]'(by decide)
/-- @provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY -/
def node400 : ParagraphNode := p1Chunk07[49]'(by decide)
/-- @provenance ccc_id=401 span=0..1020 register=R3_DEONTIC -/
def node401 : ParagraphNode := p1Chunk08[0]'(by decide)
/-- @provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY -/
def node402 : ParagraphNode := p1Chunk08[1]'(by decide)
/-- @provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL -/
def node403 : ParagraphNode := p1Chunk08[2]'(by decide)
/-- @provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY -/
def node404 : ParagraphNode := p1Chunk08[3]'(by decide)
/-- @provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY -/
def node405 : ParagraphNode := p1Chunk08[4]'(by decide)
/-- @provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY -/
def node406 : ParagraphNode := p1Chunk08[5]'(by decide)
/-- @provenance ccc_id=407 span=0..543 register=R3_DEONTIC -/
def node407 : ParagraphNode := p1Chunk08[6]'(by decide)
/-- @provenance ccc_id=408 span=0..332 register=R3_DEONTIC -/
def node408 : ParagraphNode := p1Chunk08[7]'(by decide)
/-- @provenance ccc_id=409 span=0..487 register=R3_DEONTIC -/
def node409 : ParagraphNode := p1Chunk08[8]'(by decide)
/-- @provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY -/
def node410 : ParagraphNode := p1Chunk08[9]'(by decide)
/-- @provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY -/
def node411 : ParagraphNode := p1Chunk08[10]'(by decide)
/-- @provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY -/
def node412 : ParagraphNode := p1Chunk08[11]'(by decide)
/-- @provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY -/
def node413 : ParagraphNode := p1Chunk08[12]'(by decide)
/-- @provenance ccc_id=414 span=0..203 register=R3_DEONTIC -/
def node414 : ParagraphNode := p1Chunk08[13]'(by decide)
/-- @provenance ccc_id=415 span=0..216 register=R3_DEONTIC -/
def node415 : ParagraphNode := p1Chunk08[14]'(by decide)
/-- @provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY -/
def node416 : ParagraphNode := p1Chunk08[15]'(by decide)
/-- @provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY -/
def node417 : ParagraphNode := p1Chunk08[16]'(by decide)
/-- @provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY -/
def node418 : ParagraphNode := p1Chunk08[17]'(by decide)
/-- @provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY -/
def node419 : ParagraphNode := p1Chunk08[18]'(by decide)
/-- @provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY -/
def node420 : ParagraphNode := p1Chunk08[19]'(by decide)
/-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
def node421 : ParagraphNode := p1Chunk08[20]'(by decide)

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Complete ordered list of all 37 structural nodes (`CCC 385..421`) in `P1_14_TheFall_OriginalSin`.
-/
def fallNodes : List ParagraphNode :=
  [node385, node386, node387, node388, node389, node390, node391, node392, node393, node394,
   node395, node396, node397, node398, node399, node400, node401, node402, node403, node404,
   node405, node406, node407, node408, node409, node410, node411, node412, node413, node414,
   node415, node416, node417, node418, node419, node420, node421]

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Verification that `clusterRef_P1_14`, `inBriefBlock_12`, and all 37 `ParagraphNode`s align
cleanly (`23 R1_ONTOLOGY`, `1 R2_SACRAMENTAL`, `13 R3_DEONTIC`, `0 R4_PASTORAL`).
-/
theorem clusterAndBlock_B12_consistent :
    clusterRef_P1_14.isValid = true ∧
    blockValid inBriefBlock_12 = true ∧
    fallNodes.length = 37 ∧
    fallNodes.map (·.cccId) = inBriefBlock_12.bodyIds ++ inBriefBlock_12.inBriefIds ∧
    inBriefBlock_12.inBriefIds = [413, 414, 415, 416, 417, 418, 419, 420, 421] ∧
    fallNodes.all nodeValid = true ∧
    fallNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 23 ∧
    fallNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    fallNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 13 ∧
    fallNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    node403.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node405.secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Doctrinal Taxonomies (`CCC 387, 391..393, 400, 406`) -/

/--
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
Competing accounts of moral sin contrasted in `CCC 387`: four naturalistic
reductions vs. Revelation's disclosure of deliberate misuse of love-oriented freedom.
-/
inductive SinExplanationKind where
  | developmentalFlaw
  | psychologicalWeakness
  | mereCognitiveMistake
  | inadequateSocialStructure
  | freeAbuseOfLoveCapacity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=387 span=392..560 register=R3_DEONTIC
Classifier accepting solely the revealed account of sin as misused freedom.
-/
def isRevealedSinAccount : SinExplanationKind → Bool
  | .freeAbuseOfLoveCapacity => true
  | _ => false

/--
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
Reason why post-fall angelic defection admits no pardon (`CCC 393`): irrevocability
of free spiritual decision rather than deficiency in divine mercy.
-/
inductive AngelicUnforgivabilityGround where
  | irrevocableChoiceCharacter
  | defectInInfiniteMercy
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
Fourfold original harmony shattered by primal disobedience (`CCC 400`): interior
psychosomatic mastery, spousal communion, cosmic harmony, and immunity from death.
-/
inductive ShatteredOriginalHarmony where
  | spiritualControlOverBodyBroken
  | spousalUnionMarkedByTensionAndLust
  | visibleCreationAlienAndSubjectToDecay
  | bodilyDeathEnteredHistory
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
Historical doctrines on original sin (`CCC 406`): Catholic conciliar teaching
contrasted with Pelagian moral autonomy and Reformation radical depravity.
-/
inductive OriginalSinDoctrineKind where
  | catholicConciliarTeaching
  | pelagianNaturalAutonomy
  | reformationalTotalDepravity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
Classifier identifying the orthodox conciliar doctrine (`Orange II` / `Trent`)
and rejecting both Pelagianism and total-depravity determinism.
-/
def isOrthodoxOriginalSinView : OriginalSinDoctrineKind → Bool
  | .catholicConciliarTeaching => true
  | _ => false

/-! ## Section 2: Substantive Body Doctrine (`CCC 385..412`) -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=386 span=0..407 register=R3_DEONTIC
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
Reality of sin, mystery of evil, and angelic fall (`CCC 385..395`), grounded in
`Kernel.CreedExt.PrivatioBoni`, `EvilOriginKind`, `PrimaryCausality`, and `HumanFreedom`.
-/
structure RealityOfSinAndFallenAngels where
  creator : CreatorDomain
  providenceCause : PrimaryCausality
  privatio : PrivatioBoni
  sinFreedom : HumanFreedom
  sinExplanationHeld : SinExplanationKind → Prop
  angelicUnforgivabilityGround : AngelicUnforgivabilityGround
  satanHost : privatio.Being
  faithfulAngelHost : privatio.Being
  /-- @provenance ccc_id=385 span=0..311 register=R1_ONTOLOGY -/
  godInfinitelyGoodAllWorksGood :
    creator.isInfinite = true ∧ creator.isSimple = true ∧ creator.isEternal = true ∧
    privatio.evilOrigin = .privationOfDueGood ∧ privatio.godIsAuthorOfMoralEvil = false
  /-- @provenance ccc_id=385 span=312..768 register=R1_ONTOLOGY -/
  mysteryOfLawlessnessClarifiedByChristConqueror :
    privatio.providenceDrawsGoodFromEvil = true
  revelationManifestsSinExtentAndGraceSuperabundance : Bool
  /-- @provenance ccc_id=386 span=0..407 register=R3_DEONTIC -/
  sinPresentAndUnmaskedInRelationToGodAsOpposition : Bool
  /-- @provenance ccc_id=387 span=0..560 register=R3_DEONTIC -/
  revelationClarifiesSinAsAbuseOfLoveFreedom :
    sinExplanationHeld .freeAbuseOfLoveCapacity ∧
    sinFreedom.isAuthenticExercise = true
  rejectsFourNaturalisticReductions :
    ∀ k : SinExplanationKind, isRevealedSinAccount k = false → ¬ sinExplanationHeld k
  /-- @provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY -/
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete : Bool
  knowChristGraceSourceToKnowAdamSinSource : Bool
  /-- @provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY -/
  originalSinReverseSideOfUniversalSalvationInChrist : Bool
  tamperingWithOriginalSinUnderminesChristMystery : Bool
  /-- @provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY -/
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory : Bool
  /-- @provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY -/
  satanCreatedGoodBecameEvilByOwnDoing :
    privatio.isCreatedSubstance satanHost ∧
    privatio.isFreeCreature satanHost ∧
    privatio.defectedFreedom satanHost ∧
    privatio.isCreatedSubstance faithfulAngelHost ∧
    privatio.possessesDuePerfection faithfulAngelHost
  demonEnvyAndOtherDemonsExistInFallenHost : Bool
  /-- @provenance ccc_id=392 span=0..356 register=R3_DEONTIC -/
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign : Bool
  tempterEchoesRebellionWithFalseAutonomyAndLies : Bool
  /-- @provenance ccc_id=393 span=0..246 register=R3_DEONTIC -/
  unforgivableByIrrevocableChoiceNotMercyDefect :
    angelicUnforgivabilityGround = .irrevocableChoiceCharacter
  /-- @provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY -/
  murdererTriedToDivertJesusAndSonDestroysDevilWorks : Bool
  gravestWorkWasMendaciousSeductionToDisobedience : Bool
  /-- @provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY -/
  satanFiniteCreatureCannotPreventGodReign :
    providenceCause.creator = creator ∧
    providenceCause.movesWithoutViolatingFreedom = true
  diabolicInjuriesPermittedByProvidenceForGood : Bool

/--
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=401 span=0..1020 register=R3_DEONTIC
Primal human fall, creaturely limits, loss of original holiness/justice, fourfold
shattered harmony, death's entry, and universal spread of sin (`CCC 396..401`),
grounded in `Kernel.Deontic.MoralAct` and `Kernel.Core.HumanFreedom`.
-/
structure PrimalHumanFallAndSpread where
  preFallFreedom : HumanFreedom
  primalSinAct : MoralAct
  subsequentSinAct : MoralAct
  harmonyLost : ShatteredOriginalHarmony → Prop
  /-- @provenance ccc_id=396 span=0..587 register=R3_DEONTIC -/
  imagoDeiFriendshipInFreeSubmissionToLimits :
    preFallFreedom.isAuthenticExercise = true ∧
    preFallFreedom.cooperatingWithGrace = true
  dependentCreatureSubjectToLawsAndMoralNorms : Bool
  /-- @provenance ccc_id=397 span=0..253 register=R3_DEONTIC -/
  primalSinIsDisobedientAbuseOfFreedomAndDistrust :
    primalSinAct.isDeliberate = true ∧
    primalSinAct.object.isIntrinsicallyDisordered = true
  allSubsequentSinSharesDisobedienceAndDistrust :
    subsequentSinAct.isDeliberate = true ∧
    subsequentSinAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=398 span=0..406 register=R3_DEONTIC -/
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood : Bool
  destinedForDivinizationSoughtLikenessApartFromGod : Bool
  /-- @provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY -/
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod : Bool
  /-- @provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY -/
  fourfoldOriginalHarmonyShattered :
    ∀ h : ShatteredOriginalHarmony, harmonyLost h
  /-- @provenance ccc_id=401 span=0..1020 register=R3_DEONTIC -/
  universalInundationOfSinThroughHistoryAndExperience : Bool
  refusalOfSourceBreaksLastEndAndCosmicOrder : Bool

/--
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Original sin transmission, analogical contracted-state distinction, wounded-not-destroyed
nature, anti-Pelagian & anti-total-depravity bounds, and Baptismal remission
(`CCC 402..407`), integrating `OriginalSinTransmission`, `SinMode`, `SacramentalConfig`,
`SupernaturalLife`, and `HumanFreedom`.
-/
structure OriginalSinAndBaptismalGrace where
  transmission : OriginalSinTransmission
  infantBaptismConfig : SacramentalConfig
  baptizedLife : SupernaturalLife
  postFallFreedom : HumanFreedom
  doctrineHeld : OriginalSinDoctrineKind → Prop
  /-- @provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY -/
  allImplicatedInAdamSinAndUniversalChristAcquittal : Bool
  /-- @provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL -/
  inheritedSoulDeathBeforePersonalActRequiresInfantBaptism :
    infantBaptismConfig.sacrament = .baptism ∧
    infantBaptismConfig.isValid = true ∧
    infantBaptismConfig.isLicit = true ∧
    infantBaptismConfig.isFruitful = true ∧
    infantBaptismConfig.recipient.hasFaithOrEcclesialProxy = true ∧
    infantBaptismConfig.recipient.freeOfMoralObstacle = true
  /-- @provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY -/
  canonicalTransmissionByPropagationAsContractedState :
    transmission.isCanonical = true
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation : Bool
  /-- @provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY -/
  properToEachNotPersonalFaultAndNatureWoundedNotCorrupted :
    transmission.deprivedOfOriginalHolinessAndJustice = true ∧
    transmission.createdNatureRemainsGood = true ∧
    transmission.freedomWoundedNotAnnihilated = true
  subjectToIgnoranceSufferingDeathAndConcupiscence : Bool
  /-- @provenance ccc_id=405 span=392..640 register=R1_ONTOLOGY -/
  baptismImpartsChristGraceTurnsToGodYetConsequencesPersist :
    baptizedLife.isActive = true ∧
    baptizedLife.adoptedFilialStatus = true
  /-- @provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY -/
  acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors :
    doctrineHeld .catholicConciliarTeaching ∧
    (∀ d : OriginalSinDoctrineKind, isOrthodoxOriginalSinView d = false → ¬ doctrineHeld d)
  concupiscenceDistinctFromInheritedSin : Bool
  /-- @provenance ccc_id=407 span=0..543 register=R3_DEONTIC -/
  devilCaptivityUnderDeathWhileManRemainsFree :
    postFallFreedom.isAuthenticExercise = true
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors : Bool

/--
@provenance ccc_id=408 span=0..332 register=R3_DEONTIC
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Sin of the world, historical spiritual combat, Protoevangelium (`Gen 3:15`),
New Adam / New Eve victory, and redemptive divine permission of evil (`CCC 408..412`).
-/
structure SpiritualCombatAndProtoevangelium where
  graceCombatCooperation : GraceFreeWillCooperation
  /-- @provenance ccc_id=408 span=0..332 register=R3_DEONTIC -/
  sinOfWorldAndNegativeSocialStructuresFromSins : Bool
  /-- @provenance ccc_id=409 span=0..487 register=R3_DEONTIC -/
  historyIsCombatRequiringCostlyGraceAidedIntegrity :
    graceCombatCooperation.isAuthenticMerit = true
  /-- @provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY -/
  godCallsFallenManAndHeraldsMessiahBattleAndVictory : Bool
  /-- @provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY -/
  newAdamObedientUntoCrossAmendsSuperabundantly : Bool
  maryNewEvePreservedImmaculateAndSinlessByGrace : Bool
  /-- @provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY -/
  leoGreaterBlessingsThanDemonEnvyTookAway : Bool
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased : Bool

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Complete Body doctrine for `inBriefBlock_12` (`CCC 385..412`), strictly separating
attested Body claims from unassumed `Prop` slots for *In Brief* extensions (`413..421`).
-/
structure FallBodyDoctrine where
  sinAndAngels : RealityOfSinAndFallenAngels
  primalFall : PrimalHumanFallAndSpread
  originalSin : OriginalSinAndBaptismalGrace
  combatAndHope : SpiritualCombatAndProtoevangelium
  /-- Unassumed `Prop` bridge slots for *In Brief* formulations (`413..415, 419..421`). -/
  wisdom1_13GodDidNotMakeNorDelightInDeath : Prop
  demonsTryToAssociateHumanityInOwnRevolt : Prop
  gs13_1StateOfRectitudeAndGoalApartFromGod : Prop
  cpg16TrentPropagationNotImitationFormula : Prop
  christVictoryBlessingsExceedWhatSinTook : Prop
  gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory : Prop
  /-- Attested boolean flags for `CCC 385..395`. -/
  sinAndAngelsFlagsHold :
    sinAndAngels.revelationManifestsSinExtentAndGraceSuperabundance = true ∧
    sinAndAngels.sinPresentAndUnmaskedInRelationToGodAsOpposition = true ∧
    sinAndAngels.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete = true ∧
    sinAndAngels.knowChristGraceSourceToKnowAdamSinSource = true ∧
    sinAndAngels.originalSinReverseSideOfUniversalSalvationInChrist = true ∧
    sinAndAngels.tamperingWithOriginalSinUnderminesChristMystery = true ∧
    sinAndAngels.genesisThreeAffirmsPrimevalFaultMarkingAllHistory = true ∧
    sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true ∧
    sinAndAngels.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign = true ∧
    sinAndAngels.tempterEchoesRebellionWithFalseAutonomyAndLies = true ∧
    sinAndAngels.murdererTriedToDivertJesusAndSonDestroysDevilWorks = true ∧
    sinAndAngels.gravestWorkWasMendaciousSeductionToDisobedience = true ∧
    sinAndAngels.diabolicInjuriesPermittedByProvidenceForGood = true
  /-- Attested boolean flags for `CCC 396..401`. -/
  primalFallFlagsHold :
    primalFall.dependentCreatureSubjectToLawsAndMoralNorms = true ∧
    primalFall.preferredSelfOverGodAgainstCreatureStatusAndOwnGood = true ∧
    primalFall.destinedForDivinizationSoughtLikenessApartFromGod = true ∧
    primalFall.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod = true ∧
    primalFall.universalInundationOfSinThroughHistoryAndExperience = true ∧
    primalFall.refusalOfSourceBreaksLastEndAndCosmicOrder = true
  /-- Attested boolean flags for `CCC 402..407`. -/
  originalSinFlagsHold :
    originalSin.allImplicatedInAdamSinAndUniversalChristAcquittal = true ∧
    originalSin.humanRaceUnifiedInAdamAndMysteryKnownByRevelation = true ∧
    originalSin.subjectToIgnoranceSufferingDeathAndConcupiscence = true ∧
    originalSin.concupiscenceDistinctFromInheritedSin = true ∧
    originalSin.ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors = true
  /-- Attested boolean flags for `CCC 408..412`. -/
  combatAndHopeFlagsHold :
    combatAndHope.sinOfWorldAndNegativeSocialStructuresFromSins = true ∧
    combatAndHope.godCallsFallenManAndHeraldsMessiahBattleAndVictory = true ∧
    combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true ∧
    combatAndHope.maryNewEvePreservedImmaculateAndSinlessByGrace = true ∧
    combatAndHope.leoGreaterBlessingsThanDemonEnvyTookAway = true ∧
    combatAndHope.aquinasAndPaulGraceSuperaboundedWhereSinIncreased = true

/-! ## Section 3: Substantive Anti-Dualism, Anti-Pelagianism & Sacramental Theorems -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
Anti-Manichaean and anti-reductionist theorem (`CCC 385, 387, 391, 393`):
1. `PrivatioBoni` blocks a co-eternal evil principle, hostless evil, evil-by-nature
   substances, and divine authorship of moral evil;
2. Satan's created substance remains ontologically good under free defection while
   remaining distinct from an unfallen angel (`satanHost ≠ faithfulAngelHost`);
3. All four naturalistic sin reductions fail and angelic unforgivability rests on
   choice irrevocability, not divine mercy deficiency.
-/
theorem fall_blocks_manichaeism_and_reductionism (B : FallBodyDoctrine) :
    (B.sinAndAngels.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     ¬ (∃ x : B.sinAndAngels.privatio.Being,
       B.sinAndAngels.privatio.suffersPrivation x ∧
       ¬ B.sinAndAngels.privatio.natureIsGood x) ∧
     ¬ (∃ x : B.sinAndAngels.privatio.Being,
       B.sinAndAngels.privatio.isCreatedSubstance x ∧
       ¬ B.sinAndAngels.privatio.natureIsGood x) ∧
     B.sinAndAngels.privatio.godIsAuthorOfMoralEvil = false) ∧
    (B.sinAndAngels.privatio.natureIsGood B.sinAndAngels.satanHost ∧
     B.sinAndAngels.privatio.suffersPrivation B.sinAndAngels.satanHost ∧
     B.sinAndAngels.satanHost ≠ B.sinAndAngels.faithfulAngelHost) ∧
    (¬ B.sinAndAngels.sinExplanationHeld .developmentalFlaw ∧
     ¬ B.sinAndAngels.sinExplanationHeld .psychologicalWeakness ∧
     ¬ B.sinAndAngels.sinExplanationHeld .mereCognitiveMistake ∧
     ¬ B.sinAndAngels.sinExplanationHeld .inadequateSocialStructure) ∧
    B.sinAndAngels.angelicUnforgivabilityGround ≠ .defectInInfiniteMercy := by
  have hpriv := privatioBoni_blocks_manichaean_dualism B.sinAndAngels.privatio
  have hsat := B.sinAndAngels.satanCreatedGoodBecameEvilByOwnDoing
  have hdef := free_defection_preserves_created_goodness
    B.sinAndAngels.privatio hsat.1 hsat.2.1 hsat.2.2.1
  have hneq := privatioBoni_intact_vs_deprived_distinct
    B.sinAndAngels.privatio hsat.2.2.2.2 hdef.2.1
  refine ⟨⟨hpriv.1, hpriv.2.1, hpriv.2.2.1, hpriv.2.2.2⟩,
    ⟨hdef.1, hdef.2.1, hneq.symm⟩,
    ⟨B.sinAndAngels.rejectsFourNaturalisticReductions .developmentalFlaw rfl,
     B.sinAndAngels.rejectsFourNaturalisticReductions .psychologicalWeakness rfl,
     B.sinAndAngels.rejectsFourNaturalisticReductions .mereCognitiveMistake rfl,
     B.sinAndAngels.rejectsFourNaturalisticReductions .inadequateSocialStructure rfl⟩,
    ?_⟩
  rw [B.sinAndAngels.unforgivableByIrrevocableChoiceNotMercyDefect]
  intro h; cases h

/--
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Primal sin and original-sin bounds (`CCC 397, 404..407`):
1. Primal and subsequent deliberate disordered acts evaluate strictly as `.morallyEvil`;
2. Original sin is contracted by propagation rather than personally committed;
3. Both Pelagian grace-denial and total-depravity destruction of nature/freedom fail;
4. Post-fall human freedom retains authentic rational-volitional exercise.
-/
theorem fall_blocks_pelagianism_and_total_depravity (B : FallBodyDoctrine) :
    (B.primalFall.primalSinAct.evaluateObjective = .morallyEvil ∧
     B.primalFall.subsequentSinAct.evaluateObjective = .morallyEvil) ∧
    (B.originalSin.transmission.sinMode = .contractedOriginalState ∧
     B.originalSin.transmission.sinMode ≠ .committedPersonalAct ∧
     B.originalSin.transmission.analogicalSenseOfSin = true ∧
     B.originalSin.transmission.transmittedByPropagation = true) ∧
    (B.originalSin.transmission.createdNatureRemainsGood = true ∧
     B.originalSin.transmission.freedomWoundedNotAnnihilated = true ∧
     B.originalSin.transmission.humanNature.bodyIsGood = true ∧
     ¬ B.originalSin.doctrineHeld .pelagianNaturalAutonomy ∧
     ¬ B.originalSin.doctrineHeld .reformationalTotalDepravity) ∧
    B.originalSin.postFallFreedom.isAuthenticExercise = true := by
  have hcan := B.originalSin.canonicalTransmissionByPropagationAsContractedState
  have hdist := originalSin_distinct_from_personal_sin B.originalSin.transmission hcan
  have hgood := originalSin_privation_preserves_nature_goodness B.originalSin.transmission hcan
  exact
    ⟨⟨intrinsic_evil_object_never_good B.primalFall.primalSinAct
        B.primalFall.primalSinIsDisobedientAbuseOfFreedomAndDistrust.1
        B.primalFall.primalSinIsDisobedientAbuseOfFreedomAndDistrust.2,
      intrinsic_evil_object_never_good B.primalFall.subsequentSinAct
        B.primalFall.allSubsequentSinSharesDisobedienceAndDistrust.1
        B.primalFall.allSubsequentSinSharesDisobedienceAndDistrust.2⟩,
     hdist,
     ⟨hgood.2.1, hgood.2.2.1, hgood.2.2.2,
      B.originalSin.acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors.2
        .pelagianNaturalAutonomy rfl,
      B.originalSin.acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors.2
        .reformationalTotalDepravity rfl⟩,
     B.originalSin.devilCaptivityUnderDeathWhileManRemainsFree⟩

/--
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=405 span=392..640 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
Baptismal regeneration theorem (`CCC 403, 405, 409`): valid Baptism for infants
imprints an indelible non-repeatable character independently of minister holiness,
remains fruitful via ecclesial proxy faith, imparts active filial grace, and coexists
with persisting concupiscence summoning free grace cooperation in spiritual combat.
-/
theorem baptism_erases_original_sin_ex_opere_operato (B : FallBodyDoctrine) (g : Bool) :
    let out := evaluateSacrament B.originalSin.infantBaptismConfig
    out.isValid = true ∧
    out.isLicit = true ∧
    out.isFruitful = true ∧
    out.character.imprintsCharacter = true ∧
    out.character.indelible = true ∧
    out.character.nonRepeatable = true ∧
    ({ B.originalSin.infantBaptismConfig with
       minister := { B.originalSin.infantBaptismConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    B.originalSin.baptizedLife.isActive = true ∧
    B.combatAndHope.graceCombatCooperation.grace.gratuitouslyGiven = true ∧
    B.combatAndHope.graceCombatCooperation.freedom.freeConsent = true := by
  have hcfg := B.originalSin.inheritedSoulDeathBeforePersonalActRequiresInfantBaptism
  have hchar := valid_baptism_imprints_indelible_nonrepeatable_character hcfg.1 hcfg.2.1
  have hmin := valid_independent_of_minister_holiness B.originalSin.infantBaptismConfig g
  have hmer := authentic_merit_requires_grace_and_freedom B.combatAndHope.graceCombatCooperation
    B.combatAndHope.historyIsCombatRequiringCostlyGraceAidedIntegrity
  refine ⟨hcfg.2.1, hcfg.2.2.1, hcfg.2.2.2.1, hchar.1, hchar.2.1, hchar.2.2, ?_,
    B.originalSin.baptismImpartsChristGraceTurnsToGodYetConsequencesPersist.1,
    hmer.1, hmer.2⟩
  rw [hmin, hcfg.2.1]

/-! ## Section 4: *In Brief* Targets (`CCC 413..421`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
*In Brief* `CCC 413` (`Wis 1:13; 2:24`): God neither made death nor delights in dying
creatures; death entered cosmic history through the devil's envy.
-/
structure InBrief413 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=413 span=0..90 register=R1_ONTOLOGY -/
  godDidNotMakeDeathNorDelightInDeath : B.wisdom1_13GodDidNotMakeNorDelightInDeath
  /-- @provenance ccc_id=413 span=91..158 register=R1_ONTOLOGY -/
  deathEnteredThroughDevilEnvy :
    B.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true ∧
    B.primalFall.harmonyLost .bodilyDeathEnteredHistory

/--
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
*In Brief* `CCC 414`: Satan and demons are fallen angels who freely, definitively
rejected God's plan and seek to draw humans into that revolt.
-/
structure InBrief414 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=414 span=0..152 register=R3_DEONTIC -/
  fallenAngelsFreeIrrevocableRefusal :
    B.sinAndAngels.privatio.defectedFreedom B.sinAndAngels.satanHost ∧
    B.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true ∧
    B.sinAndAngels.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign = true ∧
    B.sinAndAngels.angelicUnforgivabilityGround = .irrevocableChoiceCharacter
  /-- @provenance ccc_id=414 span=153..203 register=R3_DEONTIC -/
  tryToAssociateHumanityInRevolt : B.demonsTryToAssociateHumanityInOwnRevolt

/--
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
*In Brief* `CCC 415` (`GS 13 § 1`): placed in rectitude and enticed by the evil one,
humanity abused freedom at history's dawn, seeking its end apart from God.
-/
structure InBrief415 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=415 span=0..216 register=R3_DEONTIC -/
  gs13RectitudeAbuseAndAutonomyApartFromGod :
    B.sinAndAngels.genesisThreeAffirmsPrimevalFaultMarkingAllHistory = true ∧
    B.primalFall.primalSinAct.evaluateObjective = .morallyEvil ∧
    B.primalFall.destinedForDivinizationSoughtLikenessApartFromGod = true ∧
    B.gs13_1StateOfRectitudeAndGoalApartFromGod

/--
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
*In Brief* `CCC 416`: by sinning as first man, Adam forfeited received original
holiness and justice both for himself and for all humanity.
-/
structure InBrief416 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY -/
  adamForfeitedOriginalHolinessAndJusticeForAll :
    B.originalSin.transmission.adamReceivedHolinessForAllNature = true ∧
    B.primalFall.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod = true ∧
    B.originalSin.transmission.deprivedOfOriginalHolinessAndJustice = true

/--
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
*In Brief* `CCC 417`: first parents passed to descendants a human nature wounded
by their primal sin and deprived of original holiness and justice ("original sin").
-/
structure InBrief417 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY -/
  transmittedWoundedAndDeprivedNature :
    B.originalSin.transmission.transmittedByPropagation = true ∧
    B.originalSin.transmission.deprivedOfOriginalHolinessAndJustice = true ∧
    B.originalSin.transmission.freedomWoundedNotAnnihilated = true ∧
    B.originalSin.transmission.sinMode = .contractedOriginalState

/--
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
*In Brief* `CCC 418`: original sin weakens human powers and subjects nature to
ignorance, suffering, death's dominion, and evil-inclination (concupiscence).
-/
structure InBrief418 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY -/
  weakenedPowersIgnoranceSufferingDeathConcupiscence :
    B.originalSin.transmission.freedomWoundedNotAnnihilated = true ∧
    B.originalSin.subjectToIgnoranceSufferingDeathAndConcupiscence = true ∧
    B.primalFall.harmonyLost .bodilyDeathEnteredHistory

/--
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
*In Brief* `CCC 419` (`Paul VI, CPG § 16` / Trent): fallen privation passes generationally
alongside human nature rather than mimetic imitation, inhering in every individual.
-/
structure InBrief419 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY -/
  trentAndCPG16PropagationNotImitationProperToEach :
    B.originalSin.transmission.transmittedByPropagation = true ∧
    ¬ B.originalSin.doctrineHeld .pelagianNaturalAutonomy ∧
    B.cpg16TrentPropagationNotImitationFormula

/--
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
*In Brief* `CCC 420` (`Rom 5:20`): Christ's sin-conquering victory yields richer
gifts than sin removed, since grace superabounded where sin increased.
-/
structure InBrief420 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY -/
  superabundantVictoryBlessingsOverSinLoss :
    B.combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true ∧
    B.combatAndHope.aquinasAndPaulGraceSuperaboundedWhereSinIncreased = true ∧
    B.christVictoryBlessingsExceedWhatSinTook

/--
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
*In Brief* `CCC 421` (`GS 2 § 2`): world established and sustained by Creator's love,
enslaved by sin, yet liberated by crucified and risen Christ breaking evil's power.
-/
structure InBrief421 (B : FallBodyDoctrine) : Prop where
  /-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
  gs2_2LoveConservationSinSlaveryAndPaschalLiberation :
    B.sinAndAngels.murdererTriedToDivertJesusAndSonDestroysDevilWorks = true ∧
    B.sinAndAngels.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete = true ∧
    B.gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_12` (`CCC 413..421`).
-/
structure FallInBrief (B : FallBodyDoctrine) : Prop where
  ib413 : InBrief413 B
  ib414 : InBrief414 B
  ib415 : InBrief415 B
  ib416 : InBrief416 B
  ib417 : InBrief417 B
  ib418 : InBrief418 B
  ib419 : InBrief419 B
  ib420 : InBrief420 B
  ib421 : InBrief421 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=385 span=0..311 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
Bridge `413`: supplies the explicit `Wis 1:13` negation (God neither authored death nor
takes joy in dying) beyond `385` (good works) and `391` (`Wis 2:24` devil's envy).
-/
structure Bridge413_Wisdom1_13DeathNotGodsWork (B : FallBodyDoctrine) : Prop where
  goodCreationAndDevilEnvyToWis1_13 :
    B.sinAndAngels.privatio.godIsAuthorOfMoralEvil = false →
    B.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true →
    B.primalFall.harmonyLost .bodilyDeathEnteredHistory →
    B.wisdom1_13GodDidNotMakeNorDelightInDeath

/--
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=414 span=153..203 register=R3_DEONTIC
Bridge `414`: aligns `392` (echoing rebellion) and `394` (mendacious seduction
toward disobedience) with `414`'s phrasing that demons enlist humans in their revolt.
-/
structure Bridge414_SeductionAsRevoltAssociation (B : FallBodyDoctrine) : Prop where
  rebellionAndSeductionToRevoltAssociation :
    B.sinAndAngels.tempterEchoesRebellionWithFalseAutonomyAndLies = true →
    B.sinAndAngels.gravestWorkWasMendaciousSeductionToDisobedience = true →
    B.demonsTryToAssociateHumanityInOwnRevolt

/--
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
Bridge `415`: integrates `390` (primeval fault), `396` (friendship/submission), `397`
(abused freedom under devil's temptation), and `398` (seeking divinity apart from God)
with *Gaudium et Spes* 13 § 1's explicit rectitude-state and extra-divine telos framing.
-/
structure Bridge415_GS13_1StateOfRectitudeAndGoal (B : FallBodyDoctrine) : Prop where
  genesisFallToGS13_1RectitudeAndGoal :
    B.sinAndAngels.genesisThreeAffirmsPrimevalFaultMarkingAllHistory = true →
    B.primalFall.primalSinAct.evaluateObjective = .morallyEvil →
    B.primalFall.destinedForDivinizationSoughtLikenessApartFromGod = true →
    B.gs13_1StateOfRectitudeAndGoalApartFromGod

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
Bridge `419`: joins `404` (propagation), `405` (proper to each), and `406` (anti-Pelagian
rejection of mere bad example) with Paul VI's *CPG* § 16 / Trent exclusion formula
(generative propagation rather than exemplary imitation).
-/
structure Bridge419_CPG16PropagationNotImitation (B : FallBodyDoctrine) : Prop where
  propagationAndAntiPelagianExampleToCPG16 :
    B.originalSin.transmission.transmittedByPropagation = true →
    ¬ B.originalSin.doctrineHeld .pelagianNaturalAutonomy →
    B.cpg16TrentPropagationNotImitationFormula

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
Bridge `420`: equates `412`'s Leo formula (surpassing gifts above demonic envy's theft)
paired with `411` (Christ's victory) and `Rom 5:20` with `420`'s loss-to-grace comparison.
-/
structure Bridge420_VictoryBlessingsOverSinLoss (B : FallBodyDoctrine) : Prop where
  leoEnvyLossAndNewAdamToSinLoss :
    B.combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true →
    B.combatAndHope.leoGreaterBlessingsThanDemonEnvyTookAway = true →
    B.combatAndHope.aquinasAndPaulGraceSuperaboundedWhereSinIncreased = true →
    B.christVictoryBlessingsExceedWhatSinTook

/--
@provenance ccc_id=385 span=312..768 register=R1_ONTOLOGY
@provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Bridge `421`: imports continuous creative conservation by love (`CCC 299..301` outside
`385..412`) together with *Gaudium et Spes* 2 § 2's Paschal liberation synthesis
(cross-and-resurrection emancipation overthrowing diabolic dominion).
-/
structure Bridge421_GS2_2ConservationAndPaschalLiberation (B : FallBodyDoctrine) : Prop where
  crossClusterConservationAndPaschalDefeatToGS2_2 :
    B.sinAndAngels.murdererTriedToDivertJesusAndSonDestroysDevilWorks = true →
    B.sinAndAngels.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete = true →
    B.gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for deriving `FallInBrief` (`CCC 413..421`).
-/
structure FallInBriefBridges (B : FallBodyDoctrine) : Prop where
  b413 : Bridge413_Wisdom1_13DeathNotGodsWork B
  b414 : Bridge414_SeductionAsRevoltAssociation B
  b415 : Bridge415_GS13_1StateOfRectitudeAndGoal B
  b419 : Bridge419_CPG16PropagationNotImitation B
  b420 : Bridge420_VictoryBlessingsOverSinLoss B
  b421 : Bridge421_GS2_2ConservationAndPaschalLiberation B

/-! ### Direct Entailments (`416, 417, 418`), Direct Cores & Bridge-Parameterized Theorems -/

/--
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
Full entailment of `CCC 413` isolating `Bridge413_Wisdom1_13DeathNotGodsWork`.
-/
theorem body_entails_inBrief413 (B : FallBodyDoctrine)
    (hbr : Bridge413_Wisdom1_13DeathNotGodsWork B) :
    InBrief413 B := by
  have hdenvy := B.sinAndAngelsFlagsHold.2.2.2.2.2.2.2.1
  have hdeath := B.primalFall.fourfoldOriginalHarmonyShattered .bodilyDeathEnteredHistory
  exact
    { godDidNotMakeDeathNorDelightInDeath :=
        hbr.goodCreationAndDevilEnvyToWis1_13
          B.sinAndAngels.godInfinitelyGoodAllWorksGood.2.2.2.2 hdenvy hdeath
      deathEnteredThroughDevilEnvy := ⟨hdenvy, hdeath⟩ }

/--
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=414 span=0..152 register=R3_DEONTIC
Direct Body core of `CCC 414`: fallen angels freely and irrevocably refused God's reign.
-/
theorem body_directly_entails_inBrief414_core (B : FallBodyDoctrine) :
    B.sinAndAngels.privatio.defectedFreedom B.sinAndAngels.satanHost ∧
    B.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true ∧
    B.sinAndAngels.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign = true ∧
    B.sinAndAngels.angelicUnforgivabilityGround = .irrevocableChoiceCharacter :=
  ⟨B.sinAndAngels.satanCreatedGoodBecameEvilByOwnDoing.2.2.1,
   B.sinAndAngelsFlagsHold.2.2.2.2.2.2.2.1,
   B.sinAndAngelsFlagsHold.2.2.2.2.2.2.2.2.1,
   B.sinAndAngels.unforgivableByIrrevocableChoiceNotMercyDefect⟩

/--
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
Full entailment of `CCC 414` isolating `Bridge414_SeductionAsRevoltAssociation`.
-/
theorem body_entails_inBrief414 (B : FallBodyDoctrine)
    (hbr : Bridge414_SeductionAsRevoltAssociation B) :
    InBrief414 B :=
  { fallenAngelsFreeIrrevocableRefusal := body_directly_entails_inBrief414_core B
    tryToAssociateHumanityInRevolt :=
      hbr.rebellionAndSeductionToRevoltAssociation
        B.sinAndAngelsFlagsHold.2.2.2.2.2.2.2.2.2.1
        B.sinAndAngelsFlagsHold.2.2.2.2.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
Full entailment of `CCC 415` isolating `Bridge415_GS13_1StateOfRectitudeAndGoal`.
-/
theorem body_entails_inBrief415 (B : FallBodyDoctrine)
    (hbr : Bridge415_GS13_1StateOfRectitudeAndGoal B) :
    InBrief415 B := by
  have hgen := B.sinAndAngelsFlagsHold.2.2.2.2.2.2.1
  have hevil := (fall_blocks_pelagianism_and_total_depravity B).1.1
  have hapart := B.primalFallFlagsHold.2.2.1
  exact
    { gs13RectitudeAbuseAndAutonomyApartFromGod :=
        ⟨hgen, hevil, hapart,
         hbr.genesisFallToGS13_1RectitudeAndGoal hgen hevil hapart⟩ }

/--
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 399, 404` directly entail `CCC 416`.
-/
theorem body_directly_entails_inBrief416 (B : FallBodyDoctrine) :
    InBrief416 B := by
  have hcan := B.originalSin.canonicalTransmissionByPropagationAsContractedState
  simp only [OriginalSinTransmission.isCanonical, Bool.and_eq_true] at hcan
  exact
    { adamForfeitedOriginalHolinessAndJusticeForAll :=
        ⟨hcan.1.1.1.1.1.1.2,
         B.primalFallFlagsHold.2.2.2.1,
         hcan.1.1.1.1.2⟩ }

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 404, 405` directly entail `CCC 417`.
-/
theorem body_directly_entails_inBrief417 (B : FallBodyDoctrine) :
    InBrief417 B := by
  rcases fall_blocks_pelagianism_and_total_depravity B with
    ⟨_, ⟨hmode, _, _, hprop⟩, ⟨_, hwound, _⟩, _⟩
  exact
    { transmittedWoundedAndDeprivedNature :=
        ⟨hprop,
         B.originalSin.properToEachNotPersonalFaultAndNatureWoundedNotCorrupted.1,
         hwound,
         hmode⟩ }

/--
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 400, 405` directly entail `CCC 418`.
-/
theorem body_directly_entails_inBrief418 (B : FallBodyDoctrine) :
    InBrief418 B :=
  { weakenedPowersIgnoranceSufferingDeathConcupiscence :=
      ⟨B.originalSin.properToEachNotPersonalFaultAndNatureWoundedNotCorrupted.2.2,
       B.originalSinFlagsHold.2.2.1,
       B.primalFall.fourfoldOriginalHarmonyShattered .bodilyDeathEnteredHistory⟩ }

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
Direct Body core of `CCC 419`: propagated transmission and rejection of Pelagian bad-example reduction.
-/
theorem body_directly_entails_inBrief419_core (B : FallBodyDoctrine) :
    B.originalSin.transmission.transmittedByPropagation = true ∧
    ¬ B.originalSin.doctrineHeld .pelagianNaturalAutonomy := by
  rcases fall_blocks_pelagianism_and_total_depravity B with
    ⟨_, ⟨_, _, _, hprop⟩, ⟨_, _, _, hnopel, _⟩, _⟩
  exact ⟨hprop, hnopel⟩

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
Full entailment of `CCC 419` isolating `Bridge419_CPG16PropagationNotImitation`.
-/
theorem body_entails_inBrief419 (B : FallBodyDoctrine)
    (hbr : Bridge419_CPG16PropagationNotImitation B) :
    InBrief419 B := by
  have hcore := body_directly_entails_inBrief419_core B
  exact
    { trentAndCPG16PropagationNotImitationProperToEach :=
        ⟨hcore.1, hcore.2, hbr.propagationAndAntiPelagianExampleToCPG16 hcore.1 hcore.2⟩ }

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
Direct Body core of `CCC 420`: New Adam's superabundant obedience and `Rom 5:20` grace excess.
-/
theorem body_directly_entails_inBrief420_core (B : FallBodyDoctrine) :
    B.combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true ∧
    B.combatAndHope.aquinasAndPaulGraceSuperaboundedWhereSinIncreased = true :=
  ⟨B.combatAndHopeFlagsHold.2.2.1, B.combatAndHopeFlagsHold.2.2.2.2.2⟩

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
Full entailment of `CCC 420` isolating `Bridge420_VictoryBlessingsOverSinLoss`.
-/
theorem body_entails_inBrief420 (B : FallBodyDoctrine)
    (hbr : Bridge420_VictoryBlessingsOverSinLoss B) :
    InBrief420 B := by
  have hcore := body_directly_entails_inBrief420_core B
  have hleo := B.combatAndHopeFlagsHold.2.2.2.2.1
  exact
    { superabundantVictoryBlessingsOverSinLoss :=
        ⟨hcore.1, hcore.2, hbr.leoEnvyLossAndNewAdamToSinLoss hcore.1 hleo hcore.2⟩ }

/--
@provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Full entailment of `CCC 421` isolating `Bridge421_GS2_2ConservationAndPaschalLiberation`.
-/
theorem body_entails_inBrief421 (B : FallBodyDoctrine)
    (hbr : Bridge421_GS2_2ConservationAndPaschalLiberation B) :
    InBrief421 B := by
  rcases B.sinAndAngelsFlagsHold with ⟨_, _, hult, _, _, _, _, _, _, _, hmurd, _, _⟩
  exact
    { gs2_2LoveConservationSinSlaveryAndPaschalLiberation :=
        ⟨hmurd, hult, hbr.crossClusterConservationAndPaschalDefeatToGS2_2 hmurd hult⟩ }

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Master entailment theorem deriving `FallInBrief B` (`CCC 413..421`) from
`FallBodyDoctrine` (`CCC 385..412`) plus explicit `Prop` bridge hypotheses.
-/
theorem body_entails_fall_inBrief (B : FallBodyDoctrine)
    (hbr : FallInBriefBridges B) :
    FallInBrief B :=
  { ib413 := body_entails_inBrief413 B hbr.b413
    ib414 := body_entails_inBrief414 B hbr.b414
    ib415 := body_entails_inBrief415 B hbr.b415
    ib416 := body_directly_entails_inBrief416 B
    ib417 := body_directly_entails_inBrief417 B
    ib418 := body_directly_entails_inBrief418 B
    ib419 := body_entails_inBrief419 B hbr.b419
    ib420 := body_entails_inBrief420 B hbr.b420
    ib421 := body_entails_inBrief421 B hbr.b421 }

/-! ## Section 5: Constructive Non-Trivial Model Witness & Anti-Smoothing -/

private inductive WitnessFallenSpiritHost where
  | faithfulAngel
  | fallenDemon
  | humanHeir
  deriving DecidableEq, Repr, BEq

private def witnessFallCreator : CreatorDomain :=
  { label := "InfiniteGoodCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessFallCreature : CreatureDomain :=
  { label := "CompositeHumanNature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessFallPrivatio : PrivatioBoni where
  Being := WitnessFallenSpiritHost
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .faithfulAngel
  suffersPrivation := fun b => b ≠ .faithfulAngel
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b ≠ .faithfulAngel
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb => ⟨trivial, hb⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

private def witnessPrimalSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "disobedientSelfPreference"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "godlikenessApartFromGod"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "primordialTest"
         isFitting := false
         hasGoodConsequence := false
         responsibilityModifier := .none }] }

private def witnessSubsequentSinAct : MoralAct :=
  { witnessPrimalSinAct with
    object :=
      { objectLabel := "replicatedDisobedienceAndDistrust"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true } }

private def witnessOriginalSinTransmission : OriginalSinTransmission :=
  { humanNature :=
      { creatureProfile := witnessFallCreature
        hasMaterialBody := true
        hasSpiritualSoul := true
        soulIsFormOfBody := true
        formsSingleHumanNature := true
        soulOrigin := .immediateCreationByGod
        soulIsImmortal := true
        bodyReunitedAtResurrection := true
        spiritOrderedToSupernaturalEnd := true
        noDualityInSoul := true
        bodyIsGood := true }
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

private def witnessInfantBaptismConfig : SacramentalConfig :=
  { sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister :=
      { role := .priest
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "baptismalRemission"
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

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
Constructive inhabited model witness for `FallBodyDoctrine` with multi-element domains
(`|Being| = 3`, `|SinExplanationKind| = 5`, `|OriginalSinDoctrineKind| = 3`,
`|ShatteredOriginalHarmony| = 4`, `|SinMode| = 2`, `|EvilOriginKind| = 2`),
satisfying all `CCC 385..412` Body assertions while leaving uncovered *In Brief* bridge
conclusions (`413, 414, 415, 419, 420, 421`) strictly unassumed (`False`).
-/
def canonicalFallWitness : FallBodyDoctrine where
  sinAndAngels :=
    { creator := witnessFallCreator
      providenceCause :=
        { creator := witnessFallCreator
          exNihilo := true
          sustainsInBeing := true
          movesWithoutViolatingFreedom := true }
      privatio := witnessFallPrivatio
      sinFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := false
          coercedOrCompelled := false }
      sinExplanationHeld := fun k => k = .freeAbuseOfLoveCapacity
      angelicUnforgivabilityGround := .irrevocableChoiceCharacter
      satanHost := .fallenDemon
      faithfulAngelHost := .faithfulAngel
      godInfinitelyGoodAllWorksGood := ⟨rfl, rfl, rfl, rfl, rfl⟩
      mysteryOfLawlessnessClarifiedByChristConqueror := rfl
      revelationManifestsSinExtentAndGraceSuperabundance := true
      sinPresentAndUnmaskedInRelationToGodAsOpposition := true
      revelationClarifiesSinAsAbuseOfLoveFreedom := ⟨rfl, rfl⟩
      rejectsFourNaturalisticReductions := fun k hbad hk => by
        subst hk
        cases hbad
      ultimateMeaningRevealedInChristDeathResurrectionAndParaclete := true
      knowChristGraceSourceToKnowAdamSinSource := true
      originalSinReverseSideOfUniversalSalvationInChrist := true
      tamperingWithOriginalSinUnderminesChristMystery := true
      genesisThreeAffirmsPrimevalFaultMarkingAllHistory := true
      satanCreatedGoodBecameEvilByOwnDoing := ⟨trivial, trivial, (by intro h; cases h), trivial, rfl⟩
      demonEnvyAndOtherDemonsExistInFallenHost := true
      angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign := true
      tempterEchoesRebellionWithFalseAutonomyAndLies := true
      unforgivableByIrrevocableChoiceNotMercyDefect := rfl
      murdererTriedToDivertJesusAndSonDestroysDevilWorks := true
      gravestWorkWasMendaciousSeductionToDisobedience := true
      satanFiniteCreatureCannotPreventGodReign := ⟨rfl, rfl⟩
      diabolicInjuriesPermittedByProvidenceForGood := true }
  primalFall :=
    { preFallFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      primalSinAct := witnessPrimalSinAct
      subsequentSinAct := witnessSubsequentSinAct
      harmonyLost := fun _ => True
      imagoDeiFriendshipInFreeSubmissionToLimits := ⟨rfl, rfl⟩
      dependentCreatureSubjectToLawsAndMoralNorms := true
      primalSinIsDisobedientAbuseOfFreedomAndDistrust := ⟨rfl, rfl⟩
      allSubsequentSinSharesDisobedienceAndDistrust := ⟨rfl, rfl⟩
      preferredSelfOverGodAgainstCreatureStatusAndOwnGood := true
      destinedForDivinizationSoughtLikenessApartFromGod := true
      immediatelyLostOriginalHolinessGraceAndFearedDistortedGod := true
      fourfoldOriginalHarmonyShattered := fun _ => trivial
      universalInundationOfSinThroughHistoryAndExperience := true
      refusalOfSourceBreaksLastEndAndCosmicOrder := true }
  originalSin :=
    { transmission := witnessOriginalSinTransmission
      infantBaptismConfig := witnessInfantBaptismConfig
      baptizedLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      postFallFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := false
          coercedOrCompelled := false }
      doctrineHeld := fun d => d = .catholicConciliarTeaching
      allImplicatedInAdamSinAndUniversalChristAcquittal := true
      inheritedSoulDeathBeforePersonalActRequiresInfantBaptism := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      canonicalTransmissionByPropagationAsContractedState := rfl
      humanRaceUnifiedInAdamAndMysteryKnownByRevelation := true
      properToEachNotPersonalFaultAndNatureWoundedNotCorrupted := ⟨rfl, rfl, rfl⟩
      subjectToIgnoranceSufferingDeathAndConcupiscence := true
      baptismImpartsChristGraceTurnsToGodYetConsequencesPersist := ⟨rfl, rfl⟩
      acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors :=
        ⟨rfl, fun d hbad hd => by subst hd; cases hbad⟩
      concupiscenceDistinctFromInheritedSin := true
      devilCaptivityUnderDeathWhileManRemainsFree := rfl
      ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors := true }
  combatAndHope :=
    { graceCombatCooperation :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          freedom :=
            { hasReasonAndWill := true
              freeConsent := true
              cooperatingWithGrace := true
              coercedOrCompelled := false }
          precedingDivineInitiative := true
          meritOrderEstablished := true }
      sinOfWorldAndNegativeSocialStructuresFromSins := true
      historyIsCombatRequiringCostlyGraceAidedIntegrity := rfl
      godCallsFallenManAndHeraldsMessiahBattleAndVictory := true
      newAdamObedientUntoCrossAmendsSuperabundantly := true
      maryNewEvePreservedImmaculateAndSinlessByGrace := true
      leoGreaterBlessingsThanDemonEnvyTookAway := true
      aquinasAndPaulGraceSuperaboundedWhereSinIncreased := true }
  wisdom1_13GodDidNotMakeNorDelightInDeath := False
  demonsTryToAssociateHumanityInOwnRevolt := False
  gs13_1StateOfRectitudeAndGoalApartFromGod := False
  cpg16TrentPropagationNotImitationFormula := False
  christVictoryBlessingsExceedWhatSinTook := False
  gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory := False
  sinAndAngelsFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  primalFallFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  originalSinFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl⟩
  combatAndHopeFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalFallWitness`:
1. Multi-element domain distinctness (`|Being| > 1`, distinct `EvilOriginKind`, `SinMode`,
   `MoralAct`, and `OriginalSinDoctrineKind`);
2. Direct *In Brief* entailments (`InBrief416, InBrief417, InBrief418`) and direct cores
   (`414_core, 419_core, 420_core`) hold constructively;
3. Bridge-dependent *In Brief* propositions (`413, 414, 415, 419, 420, 421`) strictly fail
   without their explicit `Prop` bridge hypotheses.
-/
theorem canonicalFallWitness_nontrivial_and_unsmoothed :
    (∃ b1 b2 : canonicalFallWitness.sinAndAngels.privatio.Being, b1 ≠ b2) ∧
    canonicalFallWitness.primalFall.primalSinAct ≠
      canonicalFallWitness.primalFall.subsequentSinAct ∧
    EvilOriginKind.privationOfDueGood ≠ EvilOriginKind.coEternalEvilPrinciple ∧
    SinMode.contractedOriginalState ≠ SinMode.committedPersonalAct ∧
    OriginalSinDoctrineKind.catholicConciliarTeaching ≠
      OriginalSinDoctrineKind.pelagianNaturalAutonomy ∧
    (InBrief416 canonicalFallWitness ∧
     InBrief417 canonicalFallWitness ∧
     InBrief418 canonicalFallWitness) ∧
    (¬ InBrief413 canonicalFallWitness ∧
     ¬ InBrief414 canonicalFallWitness ∧
     ¬ InBrief415 canonicalFallWitness ∧
     ¬ InBrief419 canonicalFallWitness ∧
     ¬ InBrief420 canonicalFallWitness ∧
     ¬ InBrief421 canonicalFallWitness) := by
  refine ⟨⟨.faithfulAngel, .fallenDemon, ?_⟩,
    ?_, ?_, ?_, ?_,
    ⟨body_directly_entails_inBrief416 canonicalFallWitness,
     body_directly_entails_inBrief417 canonicalFallWitness,
     body_directly_entails_inBrief418 canonicalFallWitness⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; cases h
  · intro h
    have hlbl : ("disobedientSelfPreference" : String) = "replicatedDisobedienceAndDistrust" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h413; exact h413.godDidNotMakeDeathNorDelightInDeath
  · intro h414; exact h414.tryToAssociateHumanityInRevolt
  · intro h415; exact h415.gs13RectitudeAbuseAndAutonomyApartFromGod.2.2.2
  · intro h419; exact h419.trentAndCPG16PropagationNotImitationProperToEach.2.2
  · intro h420; exact h420.superabundantVictoryBlessingsOverSinLoss.2.2
  · intro h421; exact h421.gs2_2LoveConservationSinSlaveryAndPaschalLiberation.2.2

end FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
