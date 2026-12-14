import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_14_TheFall_OriginalSin` (`CCC 385..421`,
Tier 1, `inBriefBlock_12` `B12: 413..421`):
- `R1_ONTOLOGY` doctrines on divine goodness and *privatio boni* vs. dualism
  (`CCC 385, 391, 394..395`), Christological illumination and historicity of the
  first sin (`CCC 388..390, 399..400, 402`), analogical transmission of contracted
  original sin vs. committed personal acts (`CCC 404..406` via `Kernel.CreedExt`),
  and the Protoevangelium of the New Adam, New Eve, and superabundant grace
  (`CCC 410..412`).
- `R2_SACRAMENTAL` doctrine grounding infant Baptism for remission of original sin
  (`CCC 403`, linked with `CCC 405`) via `Kernel.Sacramental` (`SacramentalConfig`,
  *ex opere operato* validity, fruitfulness, and indelible character).
- `R3_DEONTIC` doctrines on sin as willful opposition to God (`CCC 386..387`),
  irrevocable angelic rebellion (`CCC 392..393`), primal disobedience and
  disordered self-preference (`CCC 396..398` via `Kernel.Deontic.MoralAct`),
  universal personal sinfulness (`CCC 401`), social sin structures, and lifelong
  moral combat (`CCC 407..409`).
- Constructive non-triviality witness (`|D| > 1`), anti-Manichaean / anti-Pelagian /
  anti-total-depravity / baptismal-character theorems, and *In Brief* (`CCC 413..421`)
  entailments explicitly surfacing unstated bridge hypotheses.
-/

namespace FormalCCC.BlindB.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel
open FormalCCC.Structure

/--
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
Non-theological reductions of sin rejected by divine Revelation.
-/
inductive ReductionistSinError where
  | developmentalDefect
  | psychologicalFrailty
  | mereCognitiveMistake
  | faultySocialStructureOnly
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
Fourfold fracture of prelapsarian harmony caused by primordial disobedience.
-/
inductive ShatteredHarmonyAxis where
  | soulMasteryOverBodyLost
  | manWomanLustAndDomination
  | hostileCosmicCreationBondage
  | entranceOfBodilyDeath
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
Wounded conditions persisting in fallen human nature without annihilating
created goodness or moral agency.
-/
inductive FallenWoundAspect where
  | weakenedNaturalPowers
  | ignorance
  | suffering
  | dominionOfDeath
  | concupiscenceInclination
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
Twin doctrinal distortions refuted by Augustine, Orange II, and Trent:
Pelagian grace-denial vs. total-depravity destruction of human freedom.
-/
inductive OriginalSinHeresyKind where
  | pelagianSelfSufficiency
  | totalDepravityDestruction
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=408 span=0..332 register=R3_DEONTIC
Global and structural dimensions of accumulated human sinfulness.
-/
inductive SocialSinDimension where
  | globalSinCondition
  | sinfulCommunalStructures
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Redemptive typological counterparts reversing primordial disobedience:
Christ the obedient New Adam and Mary the preserved New Eve.
-/
inductive RedemptiveCounterpart where
  | newAdamChristObedient
  | newEveMaryPreserved
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Verified correspondence between `inBriefBlock_12` (`B12`) and `CCC 385..421`.
-/
theorem fallCluster_matches_inBriefBlock_12 :
    blockValid inBriefBlock_12 = true ∧
    inBriefBlock_12.bodyIds.head? = some 385 ∧
    inBriefBlock_12.bodyIds.getLast? = some 412 ∧
    inBriefBlock_12.inBriefIds = [413, 414, 415, 416, 417, 418, 419, 420, 421] := by
  exact ⟨inBriefBlock_12_valid, rfl, rfl, rfl⟩

/-! ### Semantic Signature & Doctrinal Laws (`CCC 385..412`) -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
Semantic signature over which Body (`CCC 385..412`) and *In Brief* (`CCC 413..421`)
doctrines on angelic/human fall, original sin, baptismal remission, and
redemptive victory are evaluated using `Kernel.CreedExt`, `Kernel.Sacramental`,
and `Kernel.Deontic`.
-/
structure FallAndOriginalSinSystem where
  privatio : PrivatioBoni
  creationGoodness : CreationGoodness
  primaryCause : PrimaryCausality
  humanNature : CompositeHumanNature
  originalSin : OriginalSinTransmission
  graceGift : GraceGift
  firstSinFreedom : HumanFreedom
  firstSinDisorderedIntention : VoluntaryIntention
  firstSinAct : MoralAct
  spiritualBattleFreedom : HumanFreedom
  spiritualBattleIntention : VoluntaryIntention
  spiritualBattleAct : MoralAct
  infantBaptismConfig : SacramentalConfig
  -- Distinct ontological host witnesses inside privatio.Being (|Being| > 1)
  goodAngelEntity : privatio.Being
  fallenDemonEntity : privatio.Being
  adamNatureHost : privatio.Being
  immaculateMaryHost : privatio.Being
  -- I. Theodicy & Angelic Fall (CCC 385, 391..395)
  godInfinitelyGoodAndWorksGood : Prop
  sufferingAndMoralEvilExperience : Prop
  evilOriginResolvedOnlyInLivingGod : Prop
  christLoveRevealsEvilAndSuperabundantGrace : Prop
  faithFixesEyesOnConqueror : Prop
  seductiveVoiceBehindFirstDisobedience : Prop
  satanCreatedNaturallyGoodBecameEvilFreely : Prop
  angelicFallRadicalIrrevocableRejection : Prop
  tempterLiarAndFatherOfLies : Prop
  irrevocabilityNotMercyDefectBarsPardon : Prop
  postMortemHumanIrrevocabilityAnalogy : Prop
  satanMurdererTestedChristMission : Prop
  sonAppearedToDestroyWorksOfDevil : Prop
  gravestWorkMendaciousSeductionOfMan : Prop
  satanFiniteCreatureCannotThwartReign : Prop
  providencePermitsDiabolicalInjuriesForGreaterGood : Prop
  -- II. Mystery of Sin & First Fall (CCC 386..390, 396..401)
  sinPresentAndUnmaskable : Prop
  sinDefinedOnlyThroughRelationToGod : Prop
  sinIsRejectionAndOppositionToGod : Prop
  revelationAloneClarifiesOriginSin : Prop
  rejectsReductionistSubstitutes : ReductionistSinError → Prop
  sinAbusesFreedomGivenForLove : Prop
  passionResurrectionUnlocksFallMeaning : Prop
  knowChristGraceToKnowAdamSin : Prop
  paracleteConvictsByRevealingRedeemer : Prop
  originalSinReverseSideOfUniversalSalvation : Prop
  tamperingWithFallUnderminesChristMystery : Prop
  genesisFigurativeYetHistoricalPrimevalDeed : Prop
  entireHistoryMarkedByFirstParentsFault : Prop
  primordialFriendshipRequiresFreeSubmission : Prop
  treeSignifiesInsurmountableCreaturelyLimits : Prop
  subjectToCreationLawsAndMoralNorms : Prop
  letTrustInCreatorDieAndDisobeyed : Prop
  allSubsequentSinIsDisobedienceAndDistrust : Prop
  preferredSelfOverGodAndOwnTrueGood : Prop
  soughtDeificationWithoutAndAgainstGod : Prop
  immediateLossOfOriginalHolinessGrace : Prop
  distortedFearOfJealousGod : Prop
  originalJusticeHarmonyShattered : ShatteredHarmonyAxis → Prop
  universalFloodOfPersonalSinsAcrossHistory : Prop
  experienceConfirmsInteriorInclinationToWrong : Prop
  upsetRelationToEndAndCreatedOrder : Prop
  -- III. Original Sin Transmission, Wounded Nature, & Baptism (CCC 402..407)
  allImplicatedInAdamDisobedienceAndDeath : Prop
  universalSinContrastedWithChristRighteousness : Prop
  transmittedSinIsDeathOfSoul : Prop
  infantBaptismForRemissionDespiteNoPersonalSin : Prop
  humanRaceUnityInAdam : Prop
  adamReceivedHolinessForAllHumanNature : Prop
  personalActTransmittedFallenNatureByPropagation : Prop
  transmissionMysteryNotFullyFathomable : Prop
  properToEachWithoutPersonalFault : Prop
  natureWoundedAspects : FallenWoundAspect → Prop
  baptismErasesOriginalSinTurnsToGod : Prop
  consequencesPersistCallingToSpiritualBattle : Prop
  clarifiedAgainstPelagianismAndReformers : Prop
  rejectsHeresy : OriginalSinHeresyKind → Prop
  orangeIIAndTrentDogmaticJudgments : Prop
  devilCaptivityYetHumanFreedomRemains : Prop
  ignoringWoundedNatureCorruptsSocietyAndMorals : Prop
  -- IV. Spiritual Combat & Protoevangelium (CCC 408..412)
  sinOfWorldDimensions : SocialSinDimension → Prop
  humanHistoryAsCombatWithEvilPowers : Prop
  struggleWithGraceAchievesInnerIntegrity : Prop
  godDidNotAbandonAfterFall : Prop
  protoevangeliumHeraldsMessiahVictoryOverSerpent : Prop
  redemptiveCounterparts : RedemptiveCounterpart → Prop
  christObedienceUntoCrossSuperabundant : Prop
  maryPreservedFromOriginalAndPersonalSin : Prop
  evilPermittedToDrawGreaterGood : Prop
  superabundantGraceOutweighsLostBlessings : Prop
  -- V. In Brief gap targets (CCC 413..421)
  godDidNotMakeDeathOrDelightInDestruction : Prop
  setInRectitudeAbusedFreedom : Prop
  transmittedByPropagationNotImitation : Prop
  worldEstablishedAndKeptInBeingByCreatorLove : Prop
  freedByCrucifiedAndRisenChristFromSlavery : Prop

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
Creator goodness, *privatio boni* rejection of dualism, angelic defection as
irrevocable free refusal, finite diabolical limits, and divine providence
(`CCC 385, 391..395`).
-/
structure AngelFallAndAntiManichaeismLaws (S : FallAndOriginalSinSystem) : Prop where
  /-- @provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY -/
  goodCreationAndVictoryLens :
    S.godInfinitelyGoodAndWorksGood ∧
    S.sufferingAndMoralEvilExperience ∧
    S.evilOriginResolvedOnlyInLivingGod ∧
    S.christLoveRevealsEvilAndSuperabundantGrace ∧
    S.faithFixesEyesOnConqueror ∧
    S.creationGoodness.isCanonical = true ∧
    S.privatio.providenceDrawsGoodFromEvil = true
  /-- @provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY -/
  angelicGoodOriginAndFreeDefection :
    S.seductiveVoiceBehindFirstDisobedience ∧
    S.satanCreatedNaturallyGoodBecameEvilFreely ∧
    S.privatio.isCreatedSubstance S.goodAngelEntity ∧
    S.privatio.possessesDuePerfection S.goodAngelEntity ∧
    S.privatio.isCreatedSubstance S.fallenDemonEntity ∧
    S.privatio.isFreeCreature S.fallenDemonEntity ∧
    S.privatio.defectedFreedom S.fallenDemonEntity
  /-- @provenance ccc_id=392 span=0..356 register=R3_DEONTIC -/
  irrevocableAngelicRebellion :
    S.angelicFallRadicalIrrevocableRejection ∧
    S.tempterLiarAndFatherOfLies
  /-- @provenance ccc_id=393 span=0..246 register=R3_DEONTIC -/
  irrevocabilityNotMercyFailure :
    S.irrevocabilityNotMercyDefectBarsPardon ∧
    S.postMortemHumanIrrevocabilityAnalogy
  /-- @provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY -/
  christDestroysDiabolicalWorks :
    S.satanMurdererTestedChristMission ∧
    S.sonAppearedToDestroyWorksOfDevil ∧
    S.gravestWorkMendaciousSeductionOfMan
  /-- @provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY -/
  creaturelyLimitAndProvidencePermission :
    S.satanFiniteCreatureCannotThwartReign ∧
    S.providencePermitsDiabolicalInjuriesForGreaterGood ∧
    S.primaryCause.sustainsInBeing = true ∧
    S.primaryCause.movesWithoutViolatingFreedom = true

/--
@provenance ccc_id=386 span=0..407 register=R3_DEONTIC
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=401 span=0..1020 register=R3_DEONTIC
Mystery of sin unmasked by Christ's saving Revelation, primeval historical fault,
creaturely moral limit, disobedience and distrust, disordered self-preference,
shattered harmony, and historical flood of personal sins (`CCC 386..390, 396..401`).
-/
structure SinMysteryAndFirstFallLaws (S : FallAndOriginalSinSystem) : Prop where
  /-- @provenance ccc_id=386 span=0..407 register=R3_DEONTIC -/
  sinRelationToGod :
    S.sinPresentAndUnmaskable ∧
    S.sinDefinedOnlyThroughRelationToGod ∧
    S.sinIsRejectionAndOppositionToGod
  /-- @provenance ccc_id=387 span=0..560 register=R3_DEONTIC -/
  revelationAntiReductionism :
    S.revelationAloneClarifiesOriginSin ∧
    (∀ e : ReductionistSinError, S.rejectsReductionistSubstitutes e) ∧
    S.sinAbusesFreedomGivenForLove
  /-- @provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY -/
  christIlluminatesAdamSin :
    S.passionResurrectionUnlocksFallMeaning ∧
    S.knowChristGraceToKnowAdamSin ∧
    S.paracleteConvictsByRevealingRedeemer
  /-- @provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY -/
  reverseSideOfUniversalSalvation :
    S.originalSinReverseSideOfUniversalSalvation ∧
    S.tamperingWithFallUnderminesChristMystery
  /-- @provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY -/
  primevalHistoricalDeed :
    S.genesisFigurativeYetHistoricalPrimevalDeed ∧
    S.entireHistoryMarkedByFirstParentsFault
  /-- @provenance ccc_id=396 span=0..587 register=R3_DEONTIC -/
  creaturelyFreedomMoralLimit :
    S.primordialFriendshipRequiresFreeSubmission ∧
    S.treeSignifiesInsurmountableCreaturelyLimits ∧
    S.subjectToCreationLawsAndMoralNorms ∧
    S.firstSinFreedom.isAuthenticExercise = true
  /-- @provenance ccc_id=397 span=0..253 register=R3_DEONTIC -/
  disobedienceAndDistrust :
    S.letTrustInCreatorDieAndDisobeyed ∧
    S.allSubsequentSinIsDisobedienceAndDistrust ∧
    S.firstSinAct.isDeliberate = true ∧
    S.firstSinAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=398 span=0..406 register=R3_DEONTIC -/
  disorderedSelfPreference :
    S.preferredSelfOverGodAndOwnTrueGood ∧
    S.soughtDeificationWithoutAndAgainstGod ∧
    S.firstSinDisorderedIntention.allEndsGood = false ∧
    S.firstSinAct.intention.voluntary = S.firstSinDisorderedIntention
  /-- @provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY -/
  lossOfOriginalHoliness :
    S.immediateLossOfOriginalHolinessGrace ∧
    S.distortedFearOfJealousGod
  /-- @provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY -/
  shatteredPrelapsarianHarmony :
    ∀ ax : ShatteredHarmonyAxis, S.originalJusticeHarmonyShattered ax
  /-- @provenance ccc_id=401 span=0..1020 register=R3_DEONTIC -/
  universalInundationOfPersonalSin :
    S.universalFloodOfPersonalSinsAcrossHistory ∧
    S.experienceConfirmsInteriorInclinationToWrong ∧
    S.upsetRelationToEndAndCreatedOrder

/--
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Universal implication in Adam contrasted with Christ, infant Baptism for
remission (`R2_SACRAMENTAL`), analogical contracted-vs-committed transmission
(`Kernel.CreedExt.OriginalSinTransmission`), wounded-yet-good human nature
refuting both Pelagianism and total depravity, and real human freedom under
post-fall discernment (`CCC 402..407`).
-/
structure OriginalSinAndBaptismalGraceLaws (S : FallAndOriginalSinSystem) : Prop where
  /-- @provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY -/
  universalAdamChristContrast :
    S.allImplicatedInAdamDisobedienceAndDeath ∧
    S.universalSinContrastedWithChristRighteousness
  /-- @provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL -/
  infantBaptismRemissionRule :
    S.transmittedSinIsDeathOfSoul ∧
    S.infantBaptismForRemissionDespiteNoPersonalSin ∧
    S.infantBaptismConfig.sacrament = .baptism ∧
    S.infantBaptismConfig.isValid = true ∧
    S.infantBaptismConfig.isLicit = true ∧
    S.infantBaptismConfig.isFruitful = true ∧
    S.infantBaptismConfig.recipient.hasFaithOrEcclesialProxy = true
  /-- @provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY -/
  contractedAnalogicalPropagation :
    S.humanRaceUnityInAdam ∧
    S.adamReceivedHolinessForAllHumanNature ∧
    S.personalActTransmittedFallenNatureByPropagation ∧
    S.transmissionMysteryNotFullyFathomable ∧
    S.originalSin.isCanonical = true ∧
    S.originalSin.humanNature = S.humanNature ∧
    S.privatio.isCreatedSubstance S.adamNatureHost ∧
    S.privatio.suffersPrivation S.adamNatureHost
  /-- @provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY -/
  woundedNatureAndBaptismalGrace :
    S.properToEachWithoutPersonalFault ∧
    (∀ w : FallenWoundAspect, S.natureWoundedAspects w) ∧
    S.baptismErasesOriginalSinTurnsToGod ∧
    S.consequencesPersistCallingToSpiritualBattle ∧
    S.graceGift.sanctifyingGrace = true ∧
    S.graceGift.gratuitouslyGiven = true
  /-- @provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY -/
  antiPelagianAndAntiTotalDepravity :
    S.clarifiedAgainstPelagianismAndReformers ∧
    (∀ h : OriginalSinHeresyKind, S.rejectsHeresy h) ∧
    S.orangeIIAndTrentDogmaticJudgments
  /-- @provenance ccc_id=407 span=0..543 register=R3_DEONTIC -/
  captivityYetRemainingFreedom :
    S.devilCaptivityYetHumanFreedomRemains ∧
    S.ignoringWoundedNatureCorruptsSocietyAndMorals ∧
    S.spiritualBattleFreedom.isAuthenticExercise = true

/--
@provenance ccc_id=408 span=0..332 register=R3_DEONTIC
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Social structures of sin, lifelong moral combat aided by grace, the
Protoevangelium promise, the New Adam and Immaculate New Eve, and divine
permission drawing forth superabundant grace (`CCC 408..412`).
-/
structure CombatAndProtoevangeliumLaws (S : FallAndOriginalSinSystem) : Prop where
  /-- @provenance ccc_id=408 span=0..332 register=R3_DEONTIC -/
  sinOfTheWorld :
    ∀ d : SocialSinDimension, S.sinOfWorldDimensions d
  /-- @provenance ccc_id=409 span=0..487 register=R3_DEONTIC -/
  spiritualBattleWithGrace :
    S.humanHistoryAsCombatWithEvilPowers ∧
    S.struggleWithGraceAchievesInnerIntegrity ∧
    S.spiritualBattleAct.isDeliberate = true ∧
    S.spiritualBattleIntention.allEndsGood = true ∧
    S.spiritualBattleAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY -/
  protoevangeliumVictoryHeralded :
    S.godDidNotAbandonAfterFall ∧
    S.protoevangeliumHeraldsMessiahVictoryOverSerpent
  /-- @provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY -/
  newAdamAndImmaculateNewEve :
    (∀ c : RedemptiveCounterpart, S.redemptiveCounterparts c) ∧
    S.christObedienceUntoCrossSuperabundant ∧
    S.maryPreservedFromOriginalAndPersonalSin ∧
    S.privatio.isCreatedSubstance S.immaculateMaryHost ∧
    S.privatio.possessesDuePerfection S.immaculateMaryHost
  /-- @provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY -/
  felixCulpaSuperabundantGrace :
    S.evilPermittedToDrawGreaterGood ∧
    S.superabundantGraceOutweighsLostBlessings

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Complete Body structure for `P1_14_TheFall_OriginalSin` (`CCC 385..412`).
-/
structure FallAndOriginalSinBody (S : FallAndOriginalSinSystem) : Prop where
  angelFall : AngelFallAndAntiManichaeismLaws S
  sinAndFirstFall : SinMysteryAndFirstFallLaws S
  originalSinAndBaptism : OriginalSinAndBaptismalGraceLaws S
  combatAndPromise : CombatAndProtoevangeliumLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
Anti-Manichaean *privatio boni* theorem (`CCC 385, 391, 395`):
blocks a co-eternal evil principle and clears God from authoring moral evil,
while proving that angelic defection leaves created nature ontologically good
and keeps good angels distinct from fallen spirits.
-/
theorem fallBody_blocks_manichaeism_and_preserves_goodness
    {S : FallAndOriginalSinSystem} (h : FallAndOriginalSinBody S) :
    S.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
    S.privatio.godIsAuthorOfMoralEvil = false ∧
    S.privatio.natureIsGood S.fallenDemonEntity ∧
    S.privatio.suffersPrivation S.fallenDemonEntity ∧
    S.goodAngelEntity ≠ S.fallenDemonEntity ∧
    S.satanFiniteCreatureCannotThwartReign := by
  have hpm := privatioBoni_blocks_manichaean_dualism S.privatio
  have hdef := free_defection_preserves_created_goodness S.privatio
    h.angelFall.angelicGoodOriginAndFreeDefection.2.2.2.2.1
    h.angelFall.angelicGoodOriginAndFreeDefection.2.2.2.2.2.1
    h.angelFall.angelicGoodOriginAndFreeDefection.2.2.2.2.2.2
  have hdist := privatioBoni_intact_vs_deprived_distinct S.privatio
    h.angelFall.angelicGoodOriginAndFreeDefection.2.2.2.1
    hdef.2.1
  exact ⟨hpm.1, hpm.2.2.2, hdef.1, hdef.2.1, hdist,
    h.angelFall.creaturelyLimitAndProvidencePermission.1⟩

/--
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
Deontic theorem on humanity's first sin (`CCC 387, 396..398` via `Kernel.Deontic`):
the primal sin is a genuine, non-coerced exercise of created freedom choosing an
intrinsically disordered object and self-referential end, yielding objective
moral evil that neither reductions nor deceptive ambitions can redeem.
-/
theorem fallBody_first_sin_is_morally_evil_and_free
    {S : FallAndOriginalSinSystem} (h : FallAndOriginalSinBody S) :
    S.firstSinFreedom.isAuthenticExercise = true ∧
    S.firstSinAct.evaluateObjective = .morallyEvil ∧
    S.firstSinAct.isIntegralGood = false ∧
    S.firstSinDisorderedIntention.allEndsGood = false ∧
    ReductionistSinError.developmentalDefect ≠ .faultySocialStructureOnly := by
  have hev := intrinsic_evil_object_never_good S.firstSinAct
    h.sinAndFirstFall.disobedienceAndDistrust.2.2.1
    h.sinAndFirstFall.disobedienceAndDistrust.2.2.2
  have hnotg := good_end_and_consequences_cannot_redeem_intrinsic_evil S.firstSinAct
    h.sinAndFirstFall.disobedienceAndDistrust.2.2.2
  refine ⟨h.sinAndFirstFall.creaturelyFreedomMoralLimit.2.2.2,
    hev, hnotg.1, h.sinAndFirstFall.disorderedSelfPreference.2.2.1, ?_⟩
  intro heq
  cases heq

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Anti-Pelagian and anti-total-depravity theorem (`CCC 404..407` via `Kernel.CreedExt`):
original sin is contracted by propagation rather than committed personally,
deprives nature of original holiness while preserving nature's goodness and
wounded freedom, and keeps deprived fallen nature distinct from Mary's
immaculate preservation (`CCC 411`).
-/
theorem fallBody_original_sin_contracted_blocks_pelagian_and_total_depravity
    {S : FallAndOriginalSinSystem} (h : FallAndOriginalSinBody S) :
    S.originalSin.sinMode = .contractedOriginalState ∧
    S.originalSin.sinMode ≠ .committedPersonalAct ∧
    S.originalSin.createdNatureRemainsGood = true ∧
    S.originalSin.freedomWoundedNotAnnihilated = true ∧
    ¬ (S.originalSin.transmittedByPropagation = false ∨
       S.originalSin.deprivedOfOriginalHolinessAndJustice = false) ∧
    ¬ (S.originalSin.createdNatureRemainsGood = false ∨ S.humanNature.bodyIsGood = false) ∧
    S.adamNatureHost ≠ S.immaculateMaryHost := by
  have hmode := originalSin_distinct_from_personal_sin S.originalSin
    h.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  have hgood := originalSin_privation_preserves_nature_goodness S.originalSin
    h.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  have hblk := originalSin_blocks_pelagian_and_total_depravity S.originalSin
    h.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  rw [h.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.2.1] at hblk
  have hmary := privatioBoni_intact_vs_deprived_distinct S.privatio
    h.combatAndPromise.newAdamAndImmaculateNewEve.2.2.2.2
    h.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.2.2.2
  exact ⟨hmode.1, hmode.2.1, hgood.2.1, hgood.2.2.1, hblk.1, hblk.2, hmary.symm⟩

/--
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
Sacramental grace and anti-Donatist Baptism theorem (`CCC 403, 405` via
`Kernel.Sacramental`): infant Baptism validly and fruitfully erases original
sin via ecclesial faith proxy, imprints an indelible non-repeatable character,
and remains valid independently of the minister's subjective state of grace.
-/
theorem fallBody_baptism_erases_original_sin_and_imprints_character
    {S : FallAndOriginalSinSystem} (h : FallAndOriginalSinBody S) (g : Bool) :
    (evaluateSacrament S.infantBaptismConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament S.infantBaptismConfig).character.indelible = true ∧
    (evaluateSacrament S.infantBaptismConfig).character.nonRepeatable = true ∧
    ({ S.infantBaptismConfig with
         minister := { S.infantBaptismConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    S.baptismErasesOriginalSinTurnsToGod ∧
    S.consequencesPersistCallingToSpiritualBattle := by
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character
    h.originalSinAndBaptism.infantBaptismRemissionRule.2.2.1
    h.originalSinAndBaptism.infantBaptismRemissionRule.2.2.2.1
  have hdon := valid_independent_of_minister_holiness S.infantBaptismConfig g
  rw [h.originalSinAndBaptism.infantBaptismRemissionRule.2.2.2.1] at hdon
  exact ⟨hch.1, hch.2.1, hch.2.2, hdon,
    h.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.2.1,
    h.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.2.2.1⟩

/-! ### *In Brief* Propositions (`CCC 413..421`) and Audited Entailments -/

/-- @provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY -/
def InBrief413 (S : FallAndOriginalSinSystem) : Prop :=
  S.godDidNotMakeDeathOrDelightInDestruction ∧
  S.originalJusticeHarmonyShattered .entranceOfBodilyDeath

/-- @provenance ccc_id=414 span=0..203 register=R3_DEONTIC -/
def InBrief414 (S : FallAndOriginalSinSystem) : Prop :=
  S.satanCreatedNaturallyGoodBecameEvilFreely ∧
  S.angelicFallRadicalIrrevocableRejection ∧
  S.gravestWorkMendaciousSeductionOfMan

/-- @provenance ccc_id=415 span=0..216 register=R3_DEONTIC -/
def InBrief415 (S : FallAndOriginalSinSystem) : Prop :=
  S.setInRectitudeAbusedFreedom ∧
  S.letTrustInCreatorDieAndDisobeyed ∧
  S.soughtDeificationWithoutAndAgainstGod

/-- @provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY -/
def InBrief416 (S : FallAndOriginalSinSystem) : Prop :=
  S.adamReceivedHolinessForAllHumanNature ∧
  S.immediateLossOfOriginalHolinessGrace ∧
  S.allImplicatedInAdamDisobedienceAndDeath

/-- @provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY -/
def InBrief417 (S : FallAndOriginalSinSystem) : Prop :=
  S.personalActTransmittedFallenNatureByPropagation ∧
  S.originalSin.deprivedOfOriginalHolinessAndJustice = true ∧
  S.originalSin.sinMode = .contractedOriginalState

/-- @provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY -/
def InBrief418 (S : FallAndOriginalSinSystem) : Prop :=
  S.natureWoundedAspects .weakenedNaturalPowers ∧
  S.natureWoundedAspects .ignorance ∧
  S.natureWoundedAspects .suffering ∧
  S.natureWoundedAspects .dominionOfDeath ∧
  S.natureWoundedAspects .concupiscenceInclination

/-- @provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY -/
def InBrief419 (S : FallAndOriginalSinSystem) : Prop :=
  S.originalSin.transmittedByPropagation = true ∧
  S.properToEachWithoutPersonalFault ∧
  S.transmittedByPropagationNotImitation

/-- @provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY -/
def InBrief420 (S : FallAndOriginalSinSystem) : Prop :=
  S.christObedienceUntoCrossSuperabundant ∧
  S.superabundantGraceOutweighsLostBlessings

/-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
def InBrief421 (S : FallAndOriginalSinSystem) : Prop :=
  S.worldEstablishedAndKeptInBeingByCreatorLove ∧
  S.devilCaptivityYetHumanFreedomRemains ∧
  S.freedByCrucifiedAndRisenChristFromSlavery

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
Entailment of `InBrief413` from `FallAndOriginalSinBody`:
death's entry (`400`) holds directly; `hWisdomLifeOriginBridge` explicitly
surfaces Wis 1:13's premise that God neither made death nor delights in
destroying the living, beyond `385`'s general goodness and `391`'s envy-driven
entrance of death.
-/
theorem body_entails_inBrief_413 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S)
    (hWisdomLifeOriginBridge :
      S.godInfinitelyGoodAndWorksGood →
      S.privatio.godIsAuthorOfMoralEvil = false →
      S.seductiveVoiceBehindFirstDisobedience →
      S.originalJusticeHarmonyShattered .entranceOfBodilyDeath →
      S.godDidNotMakeDeathOrDelightInDestruction) :
    InBrief413 S :=
  ⟨hWisdomLifeOriginBridge
     hBody.angelFall.goodCreationAndVictoryLens.1
     S.privatio.godNeverAuthorsMoralEvil
     hBody.angelFall.angelicGoodOriginAndFreeDefection.1
     (hBody.sinAndFirstFall.shatteredPrelapsarianHarmony .entranceOfBodilyDeath),
   hBody.sinAndFirstFall.shatteredPrelapsarianHarmony .entranceOfBodilyDeath⟩

/--
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief414` directly from `CCC 391, 392, 394`.
-/
theorem body_entails_inBrief_414 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S) :
    InBrief414 S :=
  ⟨hBody.angelFall.angelicGoodOriginAndFreeDefection.2.1,
   hBody.angelFall.irrevocableAngelicRebellion.1,
   hBody.angelFall.christDestroysDiabolicalWorks.2.2⟩

/--
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
Entailment of `InBrief415` from `FallAndOriginalSinBody`:
disobedience (`397`) and seeking deification apart from God (`398`) follow
directly; `hRectitudeStateBridge` explicitly exposes linking `390` (primeval
start of history) and `396` (primordial friendship/limits) to `GS 13 § 1`'s
explicit "state of rectitude" framing (`374..376`).
-/
theorem body_entails_inBrief_415 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S)
    (hRectitudeStateBridge :
      S.genesisFigurativeYetHistoricalPrimevalDeed →
      S.primordialFriendshipRequiresFreeSubmission →
      S.seductiveVoiceBehindFirstDisobedience →
      S.firstSinFreedom.isAuthenticExercise = true →
      S.setInRectitudeAbusedFreedom) :
    InBrief415 S :=
  ⟨hRectitudeStateBridge
     hBody.sinAndFirstFall.primevalHistoricalDeed.1
     hBody.sinAndFirstFall.creaturelyFreedomMoralLimit.1
     hBody.angelFall.angelicGoodOriginAndFreeDefection.1
     hBody.sinAndFirstFall.creaturelyFreedomMoralLimit.2.2.2,
   hBody.sinAndFirstFall.disobedienceAndDistrust.1,
   hBody.sinAndFirstFall.disorderedSelfPreference.2.1⟩

/--
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief416` directly from `CCC 399, 402, 404`.
-/
theorem body_entails_inBrief_416 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S) :
    InBrief416 S :=
  ⟨hBody.originalSinAndBaptism.contractedAnalogicalPropagation.2.1,
   hBody.sinAndFirstFall.lossOfOriginalHoliness.1,
   hBody.originalSinAndBaptism.universalAdamChristContrast.1⟩

/--
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief417` directly from `CCC 404` and
`Kernel.CreedExt.OriginalSinTransmission`.
-/
theorem body_entails_inBrief_417 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S) :
    InBrief417 S := by
  have hcan := hBody.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  have hmode := originalSin_distinct_from_personal_sin S.originalSin hcan
  have hdepr := originalSin_privation_preserves_nature_goodness S.originalSin hcan
  exact ⟨hBody.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.1,
    hdepr.1, hmode.1⟩

/--
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief418` directly from `CCC 405`.
-/
theorem body_entails_inBrief_418 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S) :
    InBrief418 S :=
  ⟨hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.1 .weakenedNaturalPowers,
   hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.1 .ignorance,
   hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.1 .suffering,
   hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.1 .dominionOfDeath,
   hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.2.1 .concupiscenceInclination⟩

/--
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
Entailment of `InBrief419` from `FallAndOriginalSinBody`:
propagation (`404`) and individual inherence (`405`) follow directly;
`hTrentNonImitationBridge` explicitly isolates deriving Trent/`CPG § 16`'s exact
antithesis formula (propagation vs. mere imitation) from `404` and `406`'s
anti-Pelagian rejection of bad-example reduction.
-/
theorem body_entails_inBrief_419 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S)
    (hTrentNonImitationBridge :
      S.originalSin.transmittedByPropagation = true →
      S.properToEachWithoutPersonalFault →
      S.rejectsHeresy .pelagianSelfSufficiency →
      S.orangeIIAndTrentDogmaticJudgments →
      S.transmittedByPropagationNotImitation) :
    InBrief419 S := by
  have hcan := hBody.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  have hmode := originalSin_distinct_from_personal_sin S.originalSin hcan
  exact ⟨hmode.2.2.2,
    hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.1,
    hTrentNonImitationBridge
      hmode.2.2.2
      hBody.originalSinAndBaptism.woundedNatureAndBaptismalGrace.1
      (hBody.originalSinAndBaptism.antiPelagianAndAntiTotalDepravity.2.1 .pelagianSelfSufficiency)
      hBody.originalSinAndBaptism.antiPelagianAndAntiTotalDepravity.2.2⟩

/--
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief420` directly from `CCC 411` and `412`.
-/
theorem body_entails_inBrief_420 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S) :
    InBrief420 S :=
  ⟨hBody.combatAndPromise.newAdamAndImmaculateNewEve.2.1,
   hBody.combatAndPromise.felixCulpaSuperabundantGrace.2⟩

/--
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Entailment of `InBrief421` from `FallAndOriginalSinBody`:
slavery/captivity under sin and evil's power holds directly (`407`);
`hCosmicConservationAndPaschalBridge` explicitly surfaces `GS 2 § 2`'s
cross-cluster synthesis uniting divine creation/conservation in love (`CCC 295..301`)
with crucified-and-risen Paschal liberation (`CCC 654`) beyond `385, 395, 411`.
-/
theorem body_entails_inBrief_421 (S : FallAndOriginalSinSystem) (hBody : FallAndOriginalSinBody S)
    (hCosmicConservationAndPaschalBridge :
      S.godInfinitelyGoodAndWorksGood →
      S.primaryCause.sustainsInBeing = true →
      S.sonAppearedToDestroyWorksOfDevil →
      S.christObedienceUntoCrossSuperabundant →
      S.passionResurrectionUnlocksFallMeaning →
      S.worldEstablishedAndKeptInBeingByCreatorLove ∧
      S.freedByCrucifiedAndRisenChristFromSlavery) :
    InBrief421 S := by
  have hb := hCosmicConservationAndPaschalBridge
    hBody.angelFall.goodCreationAndVictoryLens.1
    hBody.angelFall.creaturelyLimitAndProvidencePermission.2.2.1
    hBody.angelFall.christDestroysDiabolicalWorks.2.1
    hBody.combatAndPromise.newAdamAndImmaculateNewEve.2.1
    hBody.sinAndFirstFall.christIlluminatesAdamSin.1
  exact ⟨hb.1,
    hBody.originalSinAndBaptism.captivityYetRemainingFreedom.1,
    hb.2⟩

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private inductive FallWitnessBeing where
  | intactGoodHost
  | deprivedWoundedHost
  deriving DecidableEq, Repr, BEq

private def fallCreatorDomain : CreatorDomain :=
  { label := "GoodCreatorConqueror", isInfinite := true, isSimple := true, isEternal := true }

private def fallCreatureDomain : CreatureDomain :=
  { label := "FallibleCompositeHuman", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def fallPrimaryCause : PrimaryCausality :=
  { creator := fallCreatorDomain
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

private def fallCreationGoodness : CreationGoodness :=
  { primaryCause := fallPrimaryCause
    creatureNature := fallCreatureDomain
    orderedByDivineWisdom := true
    everyCreatedNatureGood := true
    inStateOfJourneying := true
    permitsFreeConsentAndTrial := true }

private def fallHumanNature : CompositeHumanNature :=
  { creatureProfile := fallCreatureDomain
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

private def fallPrivatioBoni : PrivatioBoni where
  Being := FallWitnessBeing
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .intactGoodHost
  suffersPrivation := fun b => b = .deprivedWoundedHost
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = .deprivedWoundedHost
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb =>
    ⟨trivial, fun hp => by rw [hb] at hp; cases hp⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

private def fallInfantBaptismConfig : SacramentalConfig :=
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
              { targetLabel := "remitOriginalSinAndImpartGrace"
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

private def fallFirstSinIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "selfPreferenceWithoutGod"
        conformsToTrueGood := false
        orderedToUltimateEnd := false
        isIntrinsicallyEvil := true }
    secondaryEnds := []
    directedToEcclesialAct := false }

private def fallFirstSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "disobeyCreatorCommand"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention := { voluntary := fallFirstSinIntention }
    circumstances := [] }

private def fallBattleIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "persevereInInnerIntegrityByGrace"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

private def fallBattleAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object :=
      { objectLabel := "wageGracedSpiritualCombat"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention := { voluntary := fallBattleIntention }
    circumstances := [] }

private def fallWitnessSystem : FallAndOriginalSinSystem where
  privatio := fallPrivatioBoni
  creationGoodness := fallCreationGoodness
  primaryCause := fallPrimaryCause
  humanNature := fallHumanNature
  originalSin :=
    { humanNature := fallHumanNature
      adamReceivedHolinessForAllNature := true
      transmittedByPropagation := true
      deprivedOfOriginalHolinessAndJustice := true
      sinMode := .contractedOriginalState
      analogicalSenseOfSin := true
      createdNatureRemainsGood := true
      freedomWoundedNotAnnihilated := true }
  graceGift :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  firstSinFreedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := false
      coercedOrCompelled := false }
  firstSinDisorderedIntention := fallFirstSinIntention
  firstSinAct := fallFirstSinAct
  spiritualBattleFreedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  spiritualBattleIntention := fallBattleIntention
  spiritualBattleAct := fallBattleAct
  infantBaptismConfig := fallInfantBaptismConfig
  goodAngelEntity := .intactGoodHost
  fallenDemonEntity := .deprivedWoundedHost
  adamNatureHost := .deprivedWoundedHost
  immaculateMaryHost := .intactGoodHost
  godInfinitelyGoodAndWorksGood := EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  sufferingAndMoralEvilExperience := EvilSpecies.physicalEvil ≠ .moralEvil
  evilOriginResolvedOnlyInLivingGod := EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  christLoveRevealsEvilAndSuperabundantGrace := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  faithFixesEyesOnConqueror := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  seductiveVoiceBehindFirstDisobedience := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  satanCreatedNaturallyGoodBecameEvilFreely := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  angelicFallRadicalIrrevocableRejection := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  tempterLiarAndFatherOfLies := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  irrevocabilityNotMercyDefectBarsPardon := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  postMortemHumanIrrevocabilityAnalogy := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  satanMurdererTestedChristMission := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  sonAppearedToDestroyWorksOfDevil := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  gravestWorkMendaciousSeductionOfMan := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  satanFiniteCreatureCannotThwartReign := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  providencePermitsDiabolicalInjuriesForGreaterGood := EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  sinPresentAndUnmaskable := EvilSpecies.physicalEvil ≠ .moralEvil
  sinDefinedOnlyThroughRelationToGod := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  sinIsRejectionAndOppositionToGod := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  revelationAloneClarifiesOriginSin := ReductionistSinError.developmentalDefect ≠ .faultySocialStructureOnly
  rejectsReductionistSubstitutes := fun e =>
    e = .developmentalDefect ∨ e = .psychologicalFrailty ∨
    e = .mereCognitiveMistake ∨ e = .faultySocialStructureOnly
  sinAbusesFreedomGivenForLove := SinMode.contractedOriginalState ≠ .committedPersonalAct
  passionResurrectionUnlocksFallMeaning := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  knowChristGraceToKnowAdamSin := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  paracleteConvictsByRevealingRedeemer := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  originalSinReverseSideOfUniversalSalvation := SinMode.contractedOriginalState ≠ .committedPersonalAct
  tamperingWithFallUnderminesChristMystery := SinMode.contractedOriginalState ≠ .committedPersonalAct
  genesisFigurativeYetHistoricalPrimevalDeed := SinMode.contractedOriginalState ≠ .committedPersonalAct
  entireHistoryMarkedByFirstParentsFault := SinMode.contractedOriginalState ≠ .committedPersonalAct
  primordialFriendshipRequiresFreeSubmission := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  treeSignifiesInsurmountableCreaturelyLimits := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  subjectToCreationLawsAndMoralNorms := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  letTrustInCreatorDieAndDisobeyed := SinMode.contractedOriginalState ≠ .committedPersonalAct
  allSubsequentSinIsDisobedienceAndDistrust := SinMode.contractedOriginalState ≠ .committedPersonalAct
  preferredSelfOverGodAndOwnTrueGood := SinMode.contractedOriginalState ≠ .committedPersonalAct
  soughtDeificationWithoutAndAgainstGod := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  immediateLossOfOriginalHolinessGrace := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  distortedFearOfJealousGod := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  originalJusticeHarmonyShattered := fun ax =>
    ax = .soulMasteryOverBodyLost ∨ ax = .manWomanLustAndDomination ∨
    ax = .hostileCosmicCreationBondage ∨ ax = .entranceOfBodilyDeath
  universalFloodOfPersonalSinsAcrossHistory := SinMode.contractedOriginalState ≠ .committedPersonalAct
  experienceConfirmsInteriorInclinationToWrong := FallenWoundAspect.concupiscenceInclination ≠ .weakenedNaturalPowers
  upsetRelationToEndAndCreatedOrder := ShatteredHarmonyAxis.hostileCosmicCreationBondage ≠ .entranceOfBodilyDeath
  allImplicatedInAdamDisobedienceAndDeath := SinMode.contractedOriginalState ≠ .committedPersonalAct
  universalSinContrastedWithChristRighteousness := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  transmittedSinIsDeathOfSoul := SinMode.contractedOriginalState ≠ .committedPersonalAct
  infantBaptismForRemissionDespiteNoPersonalSin := SinMode.contractedOriginalState ≠ .committedPersonalAct
  humanRaceUnityInAdam := SinMode.contractedOriginalState ≠ .committedPersonalAct
  adamReceivedHolinessForAllHumanNature := SinMode.contractedOriginalState ≠ .committedPersonalAct
  personalActTransmittedFallenNatureByPropagation := SinMode.contractedOriginalState ≠ .committedPersonalAct
  transmissionMysteryNotFullyFathomable := SinMode.contractedOriginalState ≠ .committedPersonalAct
  properToEachWithoutPersonalFault := SinMode.contractedOriginalState ≠ .committedPersonalAct
  natureWoundedAspects := fun w =>
    w = .weakenedNaturalPowers ∨ w = .ignorance ∨ w = .suffering ∨
    w = .dominionOfDeath ∨ w = .concupiscenceInclination
  baptismErasesOriginalSinTurnsToGod := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  consequencesPersistCallingToSpiritualBattle := FallenWoundAspect.concupiscenceInclination ≠ .weakenedNaturalPowers
  clarifiedAgainstPelagianismAndReformers := OriginalSinHeresyKind.pelagianSelfSufficiency ≠ .totalDepravityDestruction
  rejectsHeresy := fun hk =>
    hk = .pelagianSelfSufficiency ∨ hk = .totalDepravityDestruction
  orangeIIAndTrentDogmaticJudgments := OriginalSinHeresyKind.pelagianSelfSufficiency ≠ .totalDepravityDestruction
  devilCaptivityYetHumanFreedomRemains := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  ignoringWoundedNatureCorruptsSocietyAndMorals := FallenWoundAspect.weakenedNaturalPowers ≠ .ignorance
  sinOfWorldDimensions := fun d =>
    d = .globalSinCondition ∨ d = .sinfulCommunalStructures
  humanHistoryAsCombatWithEvilPowers := SocialSinDimension.globalSinCondition ≠ .sinfulCommunalStructures
  struggleWithGraceAchievesInnerIntegrity := SocialSinDimension.globalSinCondition ≠ .sinfulCommunalStructures
  godDidNotAbandonAfterFall := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  protoevangeliumHeraldsMessiahVictoryOverSerpent := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  redemptiveCounterparts := fun c =>
    c = .newAdamChristObedient ∨ c = .newEveMaryPreserved
  christObedienceUntoCrossSuperabundant := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  maryPreservedFromOriginalAndPersonalSin := FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost
  evilPermittedToDrawGreaterGood := EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  superabundantGraceOutweighsLostBlessings := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  godDidNotMakeDeathOrDelightInDestruction := EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  setInRectitudeAbusedFreedom := SinMode.contractedOriginalState ≠ .committedPersonalAct
  transmittedByPropagationNotImitation := SinMode.contractedOriginalState ≠ .committedPersonalAct
  worldEstablishedAndKeptInBeingByCreatorLove := DomainSubject.divine fallCreatorDomain ≠ .creature fallCreatureDomain
  freedByCrucifiedAndRisenChristFromSlavery := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Constructive non-triviality witness (`|privatio.Being| > 1`) proving joint
satisfiability of `FallAndOriginalSinBody` with distinct intact vs. fallen
created hosts, contracted original sin distinct from committed personal acts,
and valid, licit, fruitful infant Baptism.
-/
theorem fallBody_consistent_nontrivial :
    ∃ S : FallAndOriginalSinSystem,
      FallAndOriginalSinBody S ∧
      S.goodAngelEntity ≠ S.fallenDemonEntity ∧
      S.adamNatureHost ≠ S.immaculateMaryHost ∧
      S.originalSin.sinMode = .contractedOriginalState ∧
      S.infantBaptismConfig.isValid = true ∧
      S.infantBaptismConfig.isFruitful = true := by
  have hev : EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple := by
    intro h; cases h
  have hsp : EvilSpecies.physicalEvil ≠ .moralEvil := by
    intro h; cases h
  have hrc : RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved := by
    intro h; cases h
  have hfb : FallWitnessBeing.intactGoodHost ≠ .deprivedWoundedHost := by
    intro h; cases h
  have hfb' : FallWitnessBeing.deprivedWoundedHost ≠ .intactGoodHost := hfb.symm
  have hcc := creator_ne_creature fallCreatorDomain fallCreatureDomain
  have hred : ReductionistSinError.developmentalDefect ≠ .faultySocialStructureOnly := by
    intro h; cases h
  have hsm : SinMode.contractedOriginalState ≠ .committedPersonalAct := by
    intro h; cases h
  have hfw1 : FallenWoundAspect.concupiscenceInclination ≠ .weakenedNaturalPowers := by
    intro h; cases h
  have hfw2 : FallenWoundAspect.weakenedNaturalPowers ≠ .ignorance := by
    intro h; cases h
  have hsh : ShatteredHarmonyAxis.hostileCosmicCreationBondage ≠ .entranceOfBodilyDeath := by
    intro h; cases h
  have hoh : OriginalSinHeresyKind.pelagianSelfSufficiency ≠ .totalDepravityDestruction := by
    intro h; cases h
  have hsd : SocialSinDimension.globalSinCondition ≠ .sinfulCommunalStructures := by
    intro h; cases h
  refine ⟨fallWitnessSystem, ?_, hfb, hfb', rfl, by decide, by decide⟩
  exact
    { angelFall :=
        { goodCreationAndVictoryLens := ⟨hev, hsp, hev, hrc, hrc, rfl, rfl⟩
          angelicGoodOriginAndFreeDefection := ⟨hfb, hfb, trivial, rfl, trivial, trivial, rfl⟩
          irrevocableAngelicRebellion := ⟨hfb, hfb⟩
          irrevocabilityNotMercyFailure := ⟨hfb, hfb⟩
          christDestroysDiabolicalWorks := ⟨hfb, hrc, hfb⟩
          creaturelyLimitAndProvidencePermission := ⟨hcc, hev, rfl, rfl⟩ }
      sinAndFirstFall :=
        { sinRelationToGod := ⟨hsp, hcc, hcc⟩
          revelationAntiReductionism :=
            ⟨hred, fun e => by cases e <;> simp [fallWitnessSystem], hsm⟩
          christIlluminatesAdamSin := ⟨hrc, hrc, hrc⟩
          reverseSideOfUniversalSalvation := ⟨hsm, hsm⟩
          primevalHistoricalDeed := ⟨hsm, hsm⟩
          creaturelyFreedomMoralLimit := ⟨hcc, hcc, hcc, rfl⟩
          disobedienceAndDistrust := ⟨hsm, hsm, rfl, rfl⟩
          disorderedSelfPreference := ⟨hsm, hcc, by decide, rfl⟩
          lossOfOriginalHoliness := ⟨hfb, hfb⟩
          shatteredPrelapsarianHarmony := fun ax => by cases ax <;> simp [fallWitnessSystem]
          universalInundationOfPersonalSin := ⟨hsm, hfw1, hsh⟩ }
      originalSinAndBaptism :=
        { universalAdamChristContrast := ⟨hsm, hrc⟩
          infantBaptismRemissionRule :=
            ⟨hsm, hsm, rfl, by decide, by decide, by decide, rfl⟩
          contractedAnalogicalPropagation :=
            ⟨hsm, hsm, hsm, hsm, rfl, rfl, trivial, rfl⟩
          woundedNatureAndBaptismalGrace :=
            ⟨hsm, fun w => by cases w <;> simp [fallWitnessSystem], hfb, hfw1, rfl, rfl⟩
          antiPelagianAndAntiTotalDepravity :=
            ⟨hoh, fun hk => by cases hk <;> simp [fallWitnessSystem], hoh⟩
          captivityYetRemainingFreedom := ⟨hfb, hfw2, rfl⟩ }
      combatAndPromise :=
        { sinOfTheWorld := fun d => by cases d <;> simp [fallWitnessSystem]
          spiritualBattleWithGrace := ⟨hsd, hsd, rfl, by decide, by decide⟩
          protoevangeliumVictoryHeralded := ⟨hrc, hrc⟩
          newAdamAndImmaculateNewEve :=
            ⟨fun c => by cases c <;> simp [fallWitnessSystem], hrc, hfb, trivial, rfl⟩
          felixCulpaSuperabundantGrace := ⟨hev, hrc⟩ } }

end FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
