import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
import FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
import FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
import FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1280 .. IP-1286`),
and Unbridged *In Brief* Countermodels for `P1_14_TheFall_OriginalSin`
(`CCC 385..421`, Tier 1, `inBriefBlock_12` / `B12`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin`:
   - `CanonicalFallAndOriginalSinModel` (`witnessFallModel`)
   - `CanonicalFallAndOriginalSinBody` (`witnessFallBody`)
   - `FallAndOriginalSinInBriefPredicates` (`witnessFallInBrief`, derived via
     `body_entails_fall_inBrief` consuming `witnessIP1280 .. witnessIP1286`)
2. Instantiates all seven uncovered implicit bridge structures `IP-1280 .. IP-1286`
   from `FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin`.
3. Exports positive non-triviality witness theorems (`WIT-1280 .. WIT-1282`,
   reserved block `1280..1299`) proving fourfold ontological host separation inside
   `privatio.Being` (`faithfulAngel`, `fallenSatan`, `fallenAdamNature`, `immaculateMary`),
   distinct `MoralAct` species (`primalSinAct`, `subsequentSinAct`, `spiritualBattleAct`),
   distinct `HumanFreedom` states (`preFallFreedom ≠ postFallFreedom`), distinct
   sacramental states (valid-and-fruitful infant Baptism vs. valid-but-unfruitful
   obstructed configuration), `SinMode`, `EvilOriginKind`, `OriginalSinDoctrineKind`,
   and `adjFallNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelFallTrackBBoundary`,
   `countermodelFallUnbridgedAll`) proving `CanonicalFallAndOriginalSinBody` and
   direct zero-bridge entailments (`InBrief416, InBrief417, InBrief418`, plus all direct
   Body cores `413_core .. 415_core, 419_core, 420_core`) hold while bridged
   *In Brief* conclusions (`413..415, 419..421`) fail without `IP-1280 .. IP-1286`.
-/

namespace FormalCCC.Models.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
open FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
  (SinExplanationKind AngelicUnforgivabilityGround ShatteredOriginalHarmony
   OriginalSinDoctrineKind)
open FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
  (ReductionistSinError ShatteredHarmonyAxis FallenWoundAspect
   OriginalSinHeresyKind SocialSinDimension RedemptiveCounterpart)
open FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 385..412`)
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
-/

/--
Four-element ontological host carrier inside `PrivatioBoni.Being` distinguishing
an unfallen faithful angel, fallen Satan, fallen Adamic human nature, and Mary
preserved immaculate by grace (`CCC 391, 404, 411`).
-/
inductive WitnessFallBeing where
  | faithfulAngel
  | fallenSatan
  | fallenAdamNature
  | immaculateMary
  deriving DecidableEq, Repr, BEq

/-- Infinite, simple, eternal good Creator profile (`CCC 385`). -/
def witnessFallCreator : CreatorDomain :=
  { label := "InfiniteGoodCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite, fallible composite human creature profile (`CCC 385, 396, 404`). -/
def witnessFallCreature : CreatureDomain :=
  { label := "FallibleCompositeHuman"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Primary providential causality sustaining creation and permitting trials (`CCC 395`). -/
def witnessFallProvidence : PrimaryCausality :=
  { creator := witnessFallCreator
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

/-- Canonical goodness of the created order ordered by divine wisdom (`CCC 385`). -/
def witnessFallCreationGoodness : CreationGoodness :=
  { primaryCause := witnessFallProvidence
    creatureNature := witnessFallCreature
    orderedByDivineWisdom := true
    everyCreatedNatureGood := true
    inStateOfJourneying := true
    permitsFreeConsentAndTrial := true }

/-- Four-host anti-Manichaean *privatio boni* framework (`CCC 385, 391, 404, 411`). -/
def witnessFallPrivatio : PrivatioBoni where
  Being := WitnessFallBeing
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .faithfulAngel ∨ b = .immaculateMary
  suffersPrivation := fun b => b = .fallenSatan ∨ b = .fallenAdamNature
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = .fallenSatan
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hpriv =>
    ⟨trivial, fun hperf => by
      rcases hpriv with h1 | h2
      · rw [h1] at hperf
        rcases hperf with ha | hb
        · cases ha
        · cases hb
      · rw [h2] at hperf
        rcases hperf with ha | hb
        · cases ha
        · cases hb⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, Or.inl hdef⟩
  godNeverAuthorsMoralEvil := rfl

/-- Canonical composite human nature (`CCC 404..405`). -/
def witnessFallHumanNature : CompositeHumanNature :=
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

/-- Analogical transmission record for contracted original sin (`CCC 404..405`). -/
def witnessFallTransmission : OriginalSinTransmission :=
  { humanNature := witnessFallHumanNature
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

/-- Valid, licit, and fruitful infant Baptism configuration (`CCC 403, 405`). -/
def witnessInfantBaptismConfig : SacramentalConfig :=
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
              { targetLabel := "baptismalRemissionOfOriginalSin"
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

/-- Contrasting valid-but-unfruitful Baptism configuration blocked by moral obstacle (*obex*). -/
def witnessObstructedBaptismConfig : SacramentalConfig :=
  { witnessInfantBaptismConfig with
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := false
        freeOfMoralObstacle := false
        openToGrace := false } }

/-- Gratuitous sanctifying grace imparted originally and restored in Baptism (`CCC 399, 405`). -/
def witnessFallOriginalGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

/-- Active supernatural filial life imparted through Baptism (`CCC 405`). -/
def witnessBaptizedLife : SupernaturalLife :=
  { grace := witnessFallOriginalGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/-- Authentic prelapsarian freedom cooperating with grace (`CCC 396`). -/
def witnessPreFallFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

/-- Authentic post-fall wounded yet non-coerced freedom (`CCC 387, 397, 407`). -/
def witnessPostFallFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := false
    coercedOrCompelled := false }

/-- Disordered primal intention aiming at self-deification apart from God (`CCC 398`). -/
def witnessFirstSinDisorderedIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "likenessApartFromGod"
        conformsToTrueGood := false
        orderedToUltimateEnd := false
        isIntrinsicallyEvil := true }
    secondaryEnds := []
    directedToEcclesialAct := false }

/-- Primal human sin act evaluating strictly `.morallyEvil` (`CCC 397..398`). -/
def witnessPrimalSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "primalDisobedienceAndDistrust"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention := { voluntary := witnessFirstSinDisorderedIntention }
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "primordialProbation"
         isFitting := false
         hasGoodConsequence := false
         responsibilityModifier := .none }] }

/-- Subsequent personal sin act replicating disobedience and distrust (`CCC 397, 401`). -/
def witnessSubsequentSinAct : MoralAct :=
  { witnessPrimalSinAct with
    object :=
      { objectLabel := "subsequentDisobedientAct"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true } }

/-- Good intention ordered to persevering integrity in graced spiritual combat (`CCC 409`). -/
def witnessSpiritualBattleIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "innerIntegrityInChrist"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

/-- Morally good act of graced spiritual battle (`CCC 409`). -/
def witnessSpiritualBattleAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object :=
      { objectLabel := "gracedSpiritualCombat"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention := { voluntary := witnessSpiritualBattleIntention }
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "costlyGraceStruggle"
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

/-- Authentic merit cooperation between gratuitous grace and free consent (`CCC 409`). -/
def witnessGraceCombatCooperation : GraceFreeWillCooperation :=
  { grace := witnessFallOriginalGrace
    freedom := witnessPreFallFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

/-!
### 2. Constructive Instantiation of `CanonicalFallAndOriginalSinModel` and `CanonicalFallAndOriginalSinBody`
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
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=401 span=0..1020 register=R3_DEONTIC
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
@provenance ccc_id=408 span=0..332 register=R3_DEONTIC
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalFallAndOriginalSinModel` uniting four-host
*privatio boni*, `CreationGoodness`, `OriginalSinTransmission`, `SacramentalConfig`,
deontic sin/combat `MoralAct`s, all Body laws (`CCC 385..412`), and all bridged
*In Brief* propositions (`CCC 413..421`).
-/
def witnessFallModel : CanonicalFallAndOriginalSinModel where
  creator := witnessFallCreator
  providenceCause := witnessFallProvidence
  creationGoodness := witnessFallCreationGoodness
  privatio := witnessFallPrivatio
  humanNature := witnessFallHumanNature
  transmission := witnessFallTransmission
  infantBaptismConfig := witnessInfantBaptismConfig
  originalGrace := witnessFallOriginalGrace
  baptizedLife := witnessBaptizedLife
  sinFreedom := witnessPostFallFreedom
  preFallFreedom := witnessPreFallFreedom
  firstSinFreedom := witnessPostFallFreedom
  postFallFreedom := witnessPostFallFreedom
  spiritualBattleFreedom := witnessPreFallFreedom
  firstSinDisorderedIntention := witnessFirstSinDisorderedIntention
  primalSinAct := witnessPrimalSinAct
  subsequentSinAct := witnessSubsequentSinAct
  spiritualBattleIntention := witnessSpiritualBattleIntention
  spiritualBattleAct := witnessSpiritualBattleAct
  graceCombatCooperation := witnessGraceCombatCooperation
  faithfulAngelHost := .faithfulAngel
  satanHost := .fallenSatan
  adamNatureHost := .fallenAdamNature
  immaculateMaryHost := .immaculateMary
  sufferingAndMoralEvilExperience := WitnessFallBeing.faithfulAngel ≠ .fallenSatan
  evilOriginResolvedOnlyInLivingGod :=
    EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  revelationManifestsSinExtentAndGraceSuperabundance :=
    witnessFallCreationGoodness.isCanonical = true
  faithFixesEyesOnConqueror := RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  demonEnvyAndOtherDemonsExistInFallenHost := WitnessFallBeing.fallenSatan ≠ .faithfulAngel
  seductiveVoiceBehindFirstDisobedience := witnessFallPrivatio.defectedFreedom .fallenSatan
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign :=
    AngelicUnforgivabilityGround.irrevocableChoiceCharacter ≠ .defectInInfiniteMercy
  tempterEchoesRebellionWithFalseAutonomyAndLies :=
    WitnessFallBeing.fallenSatan ≠ .immaculateMary
  angelicUnforgivabilityGround := .irrevocableChoiceCharacter
  postMortemHumanIrrevocabilityAnalogy :=
    AngelicUnforgivabilityGround.irrevocableChoiceCharacter ≠ .defectInInfiniteMercy
  murdererTriedToDivertJesusAndSonDestroysDevilWorks :=
    witnessSpiritualBattleAct.evaluateObjective = .morallyGood
  sonAppearedToDestroyWorksOfDevil := witnessBaptizedLife.isActive = true
  gravestWorkWasMendaciousSeductionToDisobedience :=
    witnessPrimalSinAct.evaluateObjective = .morallyEvil
  satanFiniteCreatureCannotPreventGodReign :=
    witnessFallProvidence.movesWithoutViolatingFreedom = true
  diabolicInjuriesPermittedByProvidenceForGood :=
    witnessFallPrivatio.providenceDrawsGoodFromEvil = true
  sinPresentAndUnmaskedInRelationToGodAsOpposition :=
    witnessPrimalSinAct.evaluateObjective = .morallyEvil
  sinDefinedOnlyThroughRelationToGod :=
    SinExplanationKind.freeAbuseOfLoveCapacity ≠ .mereCognitiveMistake
  revelationAloneClarifiesOriginSin :=
    SinExplanationKind.freeAbuseOfLoveCapacity ≠ .developmentalFlaw
  sinExplanationHeld := fun k => k = .freeAbuseOfLoveCapacity
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete :=
    witnessBaptizedLife.adoptedFilialStatus = true
  knowChristGraceSourceToKnowAdamSinSource :=
    witnessFallOriginalGrace.gratuitouslyGiven = true
  paracleteConvictsByRevealingRedeemer :=
    witnessGraceCombatCooperation.isAuthenticMerit = true
  originalSinReverseSideOfUniversalSalvationInChrist :=
    SinMode.contractedOriginalState ≠ .committedPersonalAct
  tamperingWithOriginalSinUnderminesChristMystery :=
    OriginalSinDoctrineKind.catholicConciliarTeaching ≠ .pelagianNaturalAutonomy
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory :=
    witnessPrimalSinAct ≠ witnessSubsequentSinAct
  entireHistoryMarkedByFirstParentsFault :=
    witnessFallTransmission.transmittedByPropagation = true
  primordialFriendshipRequiresFreeSubmission :=
    witnessPreFallFreedom.cooperatingWithGrace = true
  treeSignifiesInsurmountableCreaturelyLimits :=
    witnessFallCreature.isFinite = true
  dependentCreatureSubjectToLawsAndMoralNorms :=
    witnessFallCreature.isFallible = true
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood :=
    witnessFirstSinDisorderedIntention.allEndsGood = false
  destinedForDivinizationSoughtLikenessApartFromGod :=
    witnessPrimalSinAct.object.isIntrinsicallyDisordered = true
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod :=
    witnessFallTransmission.deprivedOfOriginalHolinessAndJustice = true
  distortedFearOfJealousGod :=
    WitnessFallBeing.fallenAdamNature ≠ .immaculateMary
  harmonyLost := fun h =>
    h = .spiritualControlOverBodyBroken ∨
    h = .spousalUnionMarkedByTensionAndLust ∨
    h = .visibleCreationAlienAndSubjectToDecay ∨
    h = .bodilyDeathEnteredHistory
  universalInundationOfSinThroughHistoryAndExperience :=
    witnessSubsequentSinAct.evaluateObjective = .morallyEvil
  experienceConfirmsInteriorInclinationToWrong :=
    FallenWoundAspect.concupiscenceInclination ≠ .weakenedNaturalPowers
  refusalOfSourceBreaksLastEndAndCosmicOrder :=
    ShatteredOriginalHarmony.visibleCreationAlienAndSubjectToDecay ≠ .bodilyDeathEnteredHistory
  allImplicatedInAdamSinAndUniversalChristAcquittal :=
    witnessFallTransmission.adamReceivedHolinessForAllNature = true
  universalSinContrastedWithChristRighteousness :=
    RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  transmittedSinIsDeathOfSoul := witnessInfantBaptismConfig.sacrament = .baptism
  infantBaptismForRemissionDespiteNoPersonalSin :=
    witnessInfantBaptismConfig.isFruitful = true
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation :=
    witnessFallTransmission.isCanonical = true
  personalActTransmittedFallenNatureByPropagation :=
    witnessFallTransmission.transmittedByPropagation = true
  transmissionMysteryNotFullyFathomable :=
    witnessFallTransmission.analogicalSenseOfSin = true
  properToEachWithoutPersonalFault :=
    SinMode.contractedOriginalState ≠ .committedPersonalAct
  natureWoundedAspects := fun w =>
    w = .weakenedNaturalPowers ∨ w = .ignorance ∨ w = .suffering ∨
    w = .dominionOfDeath ∨ w = .concupiscenceInclination
  baptismErasesOriginalSinTurnsToGod := witnessBaptizedLife.isActive = true
  consequencesPersistCallingToSpiritualBattle :=
    witnessSpiritualBattleAct.evaluateObjective = .morallyGood
  concupiscenceDistinctFromInheritedSin :=
    FallenWoundAspect.concupiscenceInclination ≠ .dominionOfDeath
  doctrineHeld := fun d => d = .catholicConciliarTeaching
  orangeIIAndTrentDogmaticJudgments :=
    OriginalSinDoctrineKind.catholicConciliarTeaching ≠ .reformationalTotalDepravity
  devilCaptivityUnderDeathWhileManRemainsFree :=
    witnessPostFallFreedom.isAuthenticExercise = true
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors :=
    FallenWoundAspect.ignorance ≠ .suffering
  sinOfWorldDimensions := fun d =>
    d = .globalSinCondition ∨ d = .sinfulCommunalStructures
  humanHistoryAsCombatWithEvilPowers :=
    SocialSinDimension.globalSinCondition ≠ .sinfulCommunalStructures
  struggleWithGraceAchievesInnerIntegrity :=
    witnessGraceCombatCooperation.isAuthenticMerit = true
  godCallsFallenManAndHeraldsMessiahBattleAndVictory :=
    witnessFallPrivatio.providenceDrawsGoodFromEvil = true
  redemptiveCounterparts := fun c =>
    c = .newAdamChristObedient ∨ c = .newEveMaryPreserved
  newAdamObedientUntoCrossAmendsSuperabundantly :=
    RedemptiveCounterpart.newAdamChristObedient ≠ .newEveMaryPreserved
  maryNewEvePreservedImmaculateAndSinlessByGrace :=
    WitnessFallBeing.immaculateMary ≠ .fallenAdamNature
  leoGreaterBlessingsThanDemonEnvyTookAway :=
    witnessFallOriginalGrace.gratuitouslyGiven = true
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased :=
    witnessBaptizedLife.adoptedFilialStatus = true
  wis1_13GodDidNotMakeNorDelightInDeath :=
    witnessFallPrivatio.godIsAuthorOfMoralEvil = false ∧
    WitnessFallBeing.faithfulAngel ≠ .fallenSatan
  demonsTryToAssociateHumanityInRevolt :=
    WitnessFallBeing.fallenSatan ≠ .faithfulAngel ∧
    witnessPrimalSinAct.evaluateObjective = .morallyEvil
  gs13_1StateOfRectitudeAndGoalApartFromGod :=
    witnessPreFallFreedom.cooperatingWithGrace = true ∧
    witnessPrimalSinAct.evaluateObjective = .morallyEvil
  cpg16TrentPropagationNotImitation :=
    witnessFallTransmission.transmittedByPropagation = true ∧
    SinMode.contractedOriginalState ≠ .committedPersonalAct
  christVictoryBlessingsExceedSinLoss :=
    witnessFallOriginalGrace.gratuitouslyGiven = true ∧
    witnessBaptizedLife.adoptedFilialStatus = true
  worldEstablishedAndKeptByLove :=
    witnessFallCreationGoodness.isCanonical = true ∧
    witnessFallProvidence.sustainsInBeing = true
  freedByCrucifiedAndRisenChrist :=
    witnessBaptizedLife.isActive = true ∧
    witnessSpiritualBattleAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Constructive witness proving `CanonicalFallAndOriginalSinBody witnessFallModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessFallBody : CanonicalFallAndOriginalSinBody witnessFallModel where
  godInfinitelyGoodAllWorksGood :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     rfl,
     (by intro h; cases h)⟩
  satanCreatedGoodBecameEvilByOwnDoing :=
    ⟨trivial, trivial, rfl, trivial, Or.inl rfl,
     (by intro h; cases h), rfl⟩
  angelicRebellionIrrevocable :=
    ⟨(by intro h; cases h),
     (by intro h; cases h),
     rfl,
     (by intro h; cases h)⟩
  christDestroysDevilWorks := ⟨rfl, rfl, rfl⟩
  satanFiniteUnderProvidence := ⟨rfl, rfl, rfl, rfl, rfl⟩
  sinRelationToGod := ⟨rfl, (by intro h; cases h)⟩
  revelationAntiReductionism :=
    ⟨(by intro h; cases h),
     rfl,
     (fun k hnon hk => by
       subst hk
       cases hnon),
     rfl⟩
  christAndParacleteIlluminateSin :=
    ⟨rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩
  primevalHistoricalDeed :=
    ⟨(fun heq => by
        have hlab : ("primalDisobedienceAndDistrust" : String) = "subsequentDisobedientAct" :=
          congrArg (fun a : MoralAct => a.object.objectLabel) heq
        exact absurd hlab (by decide)),
     rfl⟩
  creaturelyFreedomAndMoralLimits := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  disobedienceAndDisorderedSelfPreference := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  lossOfHolinessAndShatteredHarmony :=
    ⟨rfl,
     (by intro h; cases h),
     (fun h => by
       cases h
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl)))⟩
  universalSinInundation := ⟨rfl, (by intro h; cases h), (by intro h; cases h)⟩
  universalAdamChristContrast := ⟨rfl, (by intro h; cases h)⟩
  infantBaptismRemissionRule := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  contractedAnalogicalPropagation := ⟨rfl, rfl, trivial, Or.inr rfl, rfl, rfl, rfl⟩
  woundedNatureAndBaptismalGrace :=
    ⟨(by intro h; cases h),
     rfl, rfl, rfl,
     (fun w => by
       cases w
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
     rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h)⟩
  antiPelagianAndAntiTotalDepravity :=
    ⟨rfl,
     (fun d hnon hd => by
       subst hd
       cases hnon),
     (by intro h; cases h)⟩
  captivityYetRemainingFreedom := ⟨rfl, rfl, rfl, (by intro h; cases h)⟩
  sinOfWorldAndCombat :=
    ⟨(fun d => by
       cases d
       · exact Or.inl rfl
       · exact Or.inr rfl),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl⟩
  protoevangeliumAndNewAdamEve :=
    ⟨rfl,
     (fun c => by
       cases c
       · exact Or.inl rfl
       · exact Or.inr rfl),
     (by intro h; cases h),
     (by intro h; cases h),
     trivial, Or.inr rfl⟩
  felixCulpaAndSuperabundantGrace := ⟨rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1280 .. IP-1286` & `FallAndOriginalSinInBriefPredicates`
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1280` (`IP1280_Wis1_13LifeOriginBridge`). -/
theorem witnessIP1280 : IP1280_Wis1_13LifeOriginBridge
    witnessFallModel.privatio
    witnessFallModel.demonEnvyAndOtherDemonsExistInFallenHost
    (witnessFallModel.harmonyLost .bodilyDeathEnteredHistory)
    witnessFallModel.wis1_13GodDidNotMakeNorDelightInDeath where
  goodCreationAndEnvyToWis1_13 := fun hno _ _ => ⟨hno, by intro h; cases h⟩

/-- Concrete witness for `IP-1281` (`IP1281_AngelicRevoltAssociationBridge`). -/
theorem witnessIP1281 : IP1281_AngelicRevoltAssociationBridge
    witnessFallModel.tempterEchoesRebellionWithFalseAutonomyAndLies
    witnessFallModel.gravestWorkWasMendaciousSeductionToDisobedience
    witnessFallModel.demonsTryToAssociateHumanityInRevolt where
  seductionToRevoltAssociation := fun _ hsed => ⟨(by intro h; cases h), hsed⟩

/-- Concrete witness for `IP-1282` (`IP1282_GS13_1RectitudeAndGoalBridge`). -/
theorem witnessIP1282 : IP1282_GS13_1RectitudeAndGoalBridge
    witnessFallModel.genesisThreeAffirmsPrimevalFaultMarkingAllHistory
    witnessFallModel.primordialFriendshipRequiresFreeSubmission
    witnessFallModel.primalSinAct
    witnessFallModel.destinedForDivinizationSoughtLikenessApartFromGod
    witnessFallModel.gs13_1StateOfRectitudeAndGoalApartFromGod where
  primevalFallToGS13_1Synthesis := fun _ hsub hev _ => ⟨hsub, hev⟩

/-- Concrete witness for `IP-1283` (`IP1283_CPG16TrentPropagationFormulaBridge`). -/
theorem witnessIP1283 : IP1283_CPG16TrentPropagationFormulaBridge
    witnessFallModel.transmission
    witnessFallModel.properToEachWithoutPersonalFault
    (¬ witnessFallModel.doctrineHeld .pelagianNaturalAutonomy)
    witnessFallModel.orangeIIAndTrentDogmaticJudgments
    witnessFallModel.cpg16TrentPropagationNotImitation where
  propagationAndAntiPelagianismToCPG16 := fun hprop hmode _ _ => ⟨hprop, hmode⟩

/-- Concrete witness for `IP-1284` (`IP1284_VictoryBlessingsOverSinLossBridge`). -/
theorem witnessIP1284 : IP1284_VictoryBlessingsOverSinLossBridge
    witnessFallModel.newAdamObedientUntoCrossAmendsSuperabundantly
    witnessFallModel.leoGreaterBlessingsThanDemonEnvyTookAway
    witnessFallModel.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
    witnessFallModel.christVictoryBlessingsExceedSinLoss where
  leoEnvyFormulaToSinVictoryComparison := fun _ hleo hrom => ⟨hleo, hrom⟩

/-- Concrete witness for `IP-1285` (`IP1285_CosmicConservationInLoveBridge`). -/
theorem witnessIP1285 : IP1285_CosmicConservationInLoveBridge
    witnessFallModel.revelationManifestsSinExtentAndGraceSuperabundance
    witnessFallModel.providenceCause
    witnessFallModel.creationGoodness
    witnessFallModel.worldEstablishedAndKeptByLove where
  creatorGoodnessAndSustenanceToLoveConservation := fun _ hsust hcan => ⟨hcan, hsust⟩

/-- Concrete witness for `IP-1286` (`IP1286_GS2_2PaschalLiberationBridge`). -/
theorem witnessIP1286 : IP1286_GS2_2PaschalLiberationBridge
    witnessFallModel.devilCaptivityUnderDeathWhileManRemainsFree
    witnessFallModel.sonAppearedToDestroyWorksOfDevil
    witnessFallModel.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete
    witnessFallModel.newAdamObedientUntoCrossAmendsSuperabundantly
    witnessFallModel.freedByCrucifiedAndRisenChrist where
  paschalMysteryBreaksEvilPowerGS2_2 := fun _ hson _ _ => ⟨hson, rfl⟩

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Constructive instantiation of `FallAndOriginalSinInBriefPredicates witnessFallModel`
via `body_entails_fall_inBrief` consuming `witnessFallBody` and `witnessIP1280 .. witnessIP1286`.
-/
theorem witnessFallInBrief : FallAndOriginalSinInBriefPredicates witnessFallModel :=
  body_entails_fall_inBrief
    witnessFallModel
    witnessFallBody
    witnessIP1280
    witnessIP1281
    witnessIP1282
    witnessIP1283
    witnessIP1284
    witnessIP1285
    witnessIP1286

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
Verified application of adjudicated `B12` alignment, anti-Manichaean, anti-Pelagian,
anti-total-depravity, infant-Baptism, and bidirectional `BlindA ↔ BlindB` theorems
on `witnessFallModel`.
-/
theorem witness_fall_guardrails_and_equivalences_hold :
    (inBriefBlock_12.blockId = "B12" ∧
     adjFallNodes.length = 37 ∧
     (∀ pa : PastoralAnchor, pa.node ∈ adjFallNodes → False)) ∧
    (witnessFallModel.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     witnessFallModel.satanHost ≠ witnessFallModel.faithfulAngelHost ∧
     witnessFallModel.adamNatureHost ≠ witnessFallModel.immaculateMaryHost) ∧
    (witnessFallModel.transmission.sinMode = .contractedOriginalState ∧
     witnessFallModel.transmission.createdNatureRemainsGood = true ∧
     ¬ witnessFallModel.doctrineHeld .pelagianNaturalAutonomy ∧
     ¬ witnessFallModel.doctrineHeld .reformationalTotalDepravity) ∧
    ((evaluateSacrament witnessFallModel.infantBaptismConfig).isValid = true ∧
     (evaluateSacrament witnessFallModel.infantBaptismConfig).isFruitful = true ∧
     (evaluateSacrament witnessObstructedBaptismConfig).isValid = true ∧
     (evaluateSacrament witnessObstructedBaptismConfig).isFruitful = false) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief414
       (toBlindADoctrine witnessFallModel witnessFallBody) ↔
     FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief414
       (toBlindBSystem witnessFallModel witnessFallBody)) := by
  have hb12 := adjudicated_inBriefBlock_B12_aligned
  have hman := adjudicated_fall_blocks_manichaeism_and_reductionism witnessFallModel witnessFallBody
  have hpel := adjudicated_fall_blocks_pelagianism_and_total_depravity witnessFallModel witnessFallBody
  have hbap := adjudicated_fall_baptism_and_spiritual_combat witnessFallModel witnessFallBody false
  have hiff := blinda_inBrief_iff_blindb_via_canonical
    witnessFallModel witnessFallBody witnessIP1281 witnessIP1284
  refine ⟨⟨hb12.2.1, hb12.2.2.2.2.2.1, hb12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hman.1.1, hman.2.1.2.2.1, hman.2.1.2.2.2⟩,
    ⟨hpel.2.1.1, hpel.2.2.1.1, hpel.2.2.1.2.2.2.1, hpel.2.2.1.2.2.2.2⟩,
    ⟨hbap.1, hbap.2.2.1, rfl, rfl⟩,
    hiff.2.1⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1280 .. WIT-1282`)
-/

/--
Constructive non-triviality witness proving real ontological distinctness across
all four `PrivatioBoni` hosts (`faithfulAngel`, `fallenSatan`, `fallenAdamNature`,
`immaculateMary`), distinct `MoralAct` objects, distinct `HumanFreedom` states,
`EvilOriginKind`, `SinMode`, `OriginalSinDoctrineKind`, `AngelicUnforgivabilityGround`,
`FallenWoundAspect`, and `RedemptiveCounterpart`.
@non_trivial_witness id=WIT-1280 ccc_id=385 span=0..768 register=R1_ONTOLOGY
-/
theorem witnessFall_distinct_hosts_acts_and_doctrines :
    witnessFallModel.faithfulAngelHost ≠ witnessFallModel.satanHost ∧
    witnessFallModel.adamNatureHost ≠ witnessFallModel.immaculateMaryHost ∧
    witnessFallModel.faithfulAngelHost ≠ witnessFallModel.adamNatureHost ∧
    witnessFallModel.satanHost ≠ witnessFallModel.immaculateMaryHost ∧
    witnessFallModel.primalSinAct ≠ witnessFallModel.subsequentSinAct ∧
    witnessFallModel.primalSinAct ≠ witnessFallModel.spiritualBattleAct ∧
    witnessFallModel.preFallFreedom ≠ witnessFallModel.postFallFreedom ∧
    EvilOriginKind.privationOfDueGood ≠ EvilOriginKind.coEternalEvilPrinciple ∧
    SinMode.contractedOriginalState ≠ SinMode.committedPersonalAct ∧
    OriginalSinDoctrineKind.catholicConciliarTeaching ≠
      OriginalSinDoctrineKind.pelagianNaturalAutonomy ∧
    OriginalSinDoctrineKind.pelagianNaturalAutonomy ≠
      OriginalSinDoctrineKind.reformationalTotalDepravity ∧
    AngelicUnforgivabilityGround.irrevocableChoiceCharacter ≠
      AngelicUnforgivabilityGround.defectInInfiniteMercy ∧
    FallenWoundAspect.weakenedNaturalPowers ≠ FallenWoundAspect.concupiscenceInclination ∧
    RedemptiveCounterpart.newAdamChristObedient ≠ RedemptiveCounterpart.newEveMaryPreserved := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hlab : ("primalDisobedienceAndDistrust" : String) = "subsequentDisobedientAct" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlab (by decide)
  · intro h
    have hev : witnessFallModel.primalSinAct.evaluateObjective =
        witnessFallModel.spiritualBattleAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · intro h
    have hco : witnessFallModel.preFallFreedom.cooperatingWithGrace =
        witnessFallModel.postFallFreedom.cooperatingWithGrace :=
      congrArg HumanFreedom.cooperatingWithGrace h
    cases hco
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
Joint satisfiability and cardinality witness (`|privatio.Being| >= 4`, `adjFallNodes.length >= 2`)
proving `CanonicalFallAndOriginalSinBody` and `FallAndOriginalSinInBriefPredicates` hold
simultaneously on `witnessFallModel` with four pairwise distinct created hosts.
@non_trivial_witness id=WIT-1281 ccc_id=404 span=0..911 register=R1_ONTOLOGY
-/
theorem witnessFall_joint_satisfiability_nontrivial :
    ∃ (b1 b2 b3 b4 : witnessFallModel.privatio.Being)
      (a1 a2 : MoralAct),
      b1 ≠ b2 ∧ b2 ≠ b3 ∧ b3 ≠ b4 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b4 ∧
      a1 ≠ a2 ∧
      witnessFallModel.privatio.possessesDuePerfection b1 ∧
      witnessFallModel.privatio.defectedFreedom b2 ∧
      witnessFallModel.privatio.suffersPrivation b3 ∧
      witnessFallModel.privatio.possessesDuePerfection b4 ∧
      adjFallNodes.length ≥ 2 ∧
      CanonicalFallAndOriginalSinBody witnessFallModel ∧
      FallAndOriginalSinInBriefPredicates witnessFallModel := by
  refine ⟨.faithfulAngel, .fallenSatan, .fallenAdamNature, .immaculateMary,
    witnessPrimalSinAct, witnessSpiritualBattleAct,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl rfl, rfl, Or.inr rfl, Or.inr rfl, ?_,
    witnessFallBody, witnessFallInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessPrimalSinAct.evaluateObjective = witnessSpiritualBattleAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B12_aligned.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Deontic and sacramental state separation witness proving objective evil vs. good acts
(`primalSinAct.evaluateObjective ≠ spiritualBattleAct.evaluateObjective`) and valid-fruitful
infant Baptism vs. valid-unfruitful obstructed Baptism (`CCC 397, 403, 409`).
@non_trivial_witness id=WIT-1282 ccc_id=403 span=0..471 register=R2_SACRAMENTAL
-/
theorem witnessFall_sacramental_and_deontic_distinct :
    witnessFallModel.primalSinAct.evaluateObjective ≠
      witnessFallModel.spiritualBattleAct.evaluateObjective ∧
    witnessFallModel.infantBaptismConfig ≠ witnessObstructedBaptismConfig ∧
    (evaluateSacrament witnessFallModel.infantBaptismConfig).isFruitful ≠
      (evaluateSacrament witnessObstructedBaptismConfig).isFruitful ∧
    (evaluateSacrament witnessObstructedBaptismConfig).isValid = true := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro h; cases h
  · intro h
    have hobs : witnessFallModel.infantBaptismConfig.recipient.freeOfMoralObstacle =
        witnessObstructedBaptismConfig.recipient.freeOfMoralObstacle :=
      congrArg (fun c : SacramentalConfig => c.recipient.freeOfMoralObstacle) h
    cases hobs
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1280 .. IP-1286` Withheld)
Prove `CanonicalFallAndOriginalSinBody` and all three direct zero-bridge entailments
(`InBrief416, InBrief417, InBrief418`) plus direct Body cores (`413_core .. 415_core,
419_core, 420_core`) hold while bridged *In Brief* propositions (`413..415, 419..421`)
genuinely fail without `IP-1280 .. IP-1286`.
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
-/

/--
Track B boundary countermodel withholding solely `IP-1281` (`CCC 414`) and `IP-1284`
(`CCC 420`), demonstrating why `canonical_inBrief_iff_blindB` requires both bridges.
-/
def countermodelFallTrackBBoundary : CanonicalFallAndOriginalSinModel :=
  { witnessFallModel with
    demonsTryToAssociateHumanityInRevolt := False
    christVictoryBlessingsExceedSinLoss := False }

/-- `countermodelFallTrackBBoundary` satisfies Body, `416..418`, and `413, 415, 419, 421`, while falsifying `414` and `420`. -/
theorem countermodel_fall_trackB_boundary :
    CanonicalFallAndOriginalSinBody countermodelFallTrackBBoundary ∧
    InBrief413 countermodelFallTrackBBoundary ∧
    InBrief415 countermodelFallTrackBBoundary ∧
    InBrief416 countermodelFallTrackBBoundary ∧
    InBrief417 countermodelFallTrackBBoundary ∧
    InBrief418 countermodelFallTrackBBoundary ∧
    InBrief419 countermodelFallTrackBBoundary ∧
    InBrief421 countermodelFallTrackBBoundary ∧
    ¬ InBrief414 countermodelFallTrackBBoundary ∧
    ¬ InBrief420 countermodelFallTrackBBoundary := by
  have hb : CanonicalFallAndOriginalSinBody countermodelFallTrackBBoundary :=
    { witnessFallBody with }
  refine ⟨hb,
    body_entails_inBrief413 countermodelFallTrackBBoundary hb witnessIP1280,
    body_entails_inBrief415 countermodelFallTrackBBoundary hb witnessIP1282,
    body_directly_entails_inBrief416 countermodelFallTrackBBoundary hb,
    body_directly_entails_inBrief417 countermodelFallTrackBBoundary hb,
    body_directly_entails_inBrief418 countermodelFallTrackBBoundary hb,
    body_entails_inBrief419 countermodelFallTrackBBoundary hb witnessIP1283,
    body_entails_inBrief421 countermodelFallTrackBBoundary hb witnessIP1285 witnessIP1286,
    ?_, ?_⟩
  · intro h414; exact h414.2.2.2.2.2
  · intro h420; exact h420.2.2

/-- Master unbridged countermodel withholding all seven bridge targets (`IP-1280 .. IP-1286`). -/
def countermodelFallUnbridgedAll : CanonicalFallAndOriginalSinModel :=
  { witnessFallModel with
    wis1_13GodDidNotMakeNorDelightInDeath := False
    demonsTryToAssociateHumanityInRevolt := False
    gs13_1StateOfRectitudeAndGoalApartFromGod := False
    cpg16TrentPropagationNotImitation := False
    christVictoryBlessingsExceedSinLoss := False
    worldEstablishedAndKeptByLove := False
    freedByCrucifiedAndRisenChrist := False }

/-- `countermodelFallUnbridgedAll` still satisfies every Body law in `CanonicalFallAndOriginalSinBody`. -/
theorem countermodelFallUnbridgedAll_satisfies_body :
    CanonicalFallAndOriginalSinBody countermodelFallUnbridgedAll :=
  { witnessFallBody with }

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelFallUnbridgedAll` satisfies
`CanonicalFallAndOriginalSinBody`, direct `InBrief416`, `InBrief417`, `InBrief418`,
and all direct Body cores (`413_core .. 415_core, 419_core, 420_core`), while
falsifying `InBrief413, InBrief414, InBrief415, InBrief419, InBrief420, InBrief421`,
and `FallAndOriginalSinInBriefPredicates`.
-/
theorem countermodel_fall_unbridged_inBrief_separation :
    CanonicalFallAndOriginalSinBody countermodelFallUnbridgedAll ∧
    InBrief416 countermodelFallUnbridgedAll ∧
    InBrief417 countermodelFallUnbridgedAll ∧
    InBrief418 countermodelFallUnbridgedAll ∧
    (countermodelFallUnbridgedAll.demonEnvyAndOtherDemonsExistInFallenHost ∧
     countermodelFallUnbridgedAll.harmonyLost .bodilyDeathEnteredHistory) ∧
    (countermodelFallUnbridgedAll.privatio.defectedFreedom countermodelFallUnbridgedAll.satanHost ∧
     countermodelFallUnbridgedAll.demonEnvyAndOtherDemonsExistInFallenHost ∧
     countermodelFallUnbridgedAll.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign ∧
     countermodelFallUnbridgedAll.angelicUnforgivabilityGround = .irrevocableChoiceCharacter ∧
     countermodelFallUnbridgedAll.gravestWorkWasMendaciousSeductionToDisobedience) ∧
    (countermodelFallUnbridgedAll.genesisThreeAffirmsPrimevalFaultMarkingAllHistory ∧
     countermodelFallUnbridgedAll.primalSinAct.evaluateObjective = .morallyEvil ∧
     countermodelFallUnbridgedAll.destinedForDivinizationSoughtLikenessApartFromGod) ∧
    (countermodelFallUnbridgedAll.transmission.transmittedByPropagation = true ∧
     countermodelFallUnbridgedAll.properToEachWithoutPersonalFault ∧
     ¬ countermodelFallUnbridgedAll.doctrineHeld .pelagianNaturalAutonomy) ∧
    (countermodelFallUnbridgedAll.newAdamObedientUntoCrossAmendsSuperabundantly ∧
     countermodelFallUnbridgedAll.aquinasAndPaulGraceSuperaboundedWhereSinIncreased) ∧
    ¬ InBrief413 countermodelFallUnbridgedAll ∧
    ¬ InBrief414 countermodelFallUnbridgedAll ∧
    ¬ InBrief415 countermodelFallUnbridgedAll ∧
    ¬ InBrief419 countermodelFallUnbridgedAll ∧
    ¬ InBrief420 countermodelFallUnbridgedAll ∧
    ¬ InBrief421 countermodelFallUnbridgedAll ∧
    ¬ FallAndOriginalSinInBriefPredicates countermodelFallUnbridgedAll := by
  have hb := countermodelFallUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief416 countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief417 countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief418 countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief413_core countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief414_core countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief415_core countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief419_core countermodelFallUnbridgedAll hb,
    body_directly_entails_inBrief420_core countermodelFallUnbridgedAll hb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h413; exact h413.1
  · intro h414; exact h414.2.2.2.2.2
  · intro h415; exact h415.2.2.2
  · intro h419; exact h419.2.2.2
  · intro h420; exact h420.2.2
  · intro h421; exact h421.1
  · intro hbun; exact hbun.ib413.1

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Proves all seven implicit bridge structures (`IP-1280 .. IP-1286`) are strictly
uninhabitable on `countermodelFallUnbridgedAll`.
-/
theorem countermodel_fall_bridges_uninhabitable :
    ¬ IP1280_Wis1_13LifeOriginBridge
        countermodelFallUnbridgedAll.privatio
        countermodelFallUnbridgedAll.demonEnvyAndOtherDemonsExistInFallenHost
        (countermodelFallUnbridgedAll.harmonyLost .bodilyDeathEnteredHistory)
        countermodelFallUnbridgedAll.wis1_13GodDidNotMakeNorDelightInDeath ∧
    ¬ IP1281_AngelicRevoltAssociationBridge
        countermodelFallUnbridgedAll.tempterEchoesRebellionWithFalseAutonomyAndLies
        countermodelFallUnbridgedAll.gravestWorkWasMendaciousSeductionToDisobedience
        countermodelFallUnbridgedAll.demonsTryToAssociateHumanityInRevolt ∧
    ¬ IP1282_GS13_1RectitudeAndGoalBridge
        countermodelFallUnbridgedAll.genesisThreeAffirmsPrimevalFaultMarkingAllHistory
        countermodelFallUnbridgedAll.primordialFriendshipRequiresFreeSubmission
        countermodelFallUnbridgedAll.primalSinAct
        countermodelFallUnbridgedAll.destinedForDivinizationSoughtLikenessApartFromGod
        countermodelFallUnbridgedAll.gs13_1StateOfRectitudeAndGoalApartFromGod ∧
    ¬ IP1283_CPG16TrentPropagationFormulaBridge
        countermodelFallUnbridgedAll.transmission
        countermodelFallUnbridgedAll.properToEachWithoutPersonalFault
        (¬ countermodelFallUnbridgedAll.doctrineHeld .pelagianNaturalAutonomy)
        countermodelFallUnbridgedAll.orangeIIAndTrentDogmaticJudgments
        countermodelFallUnbridgedAll.cpg16TrentPropagationNotImitation ∧
    ¬ IP1284_VictoryBlessingsOverSinLossBridge
        countermodelFallUnbridgedAll.newAdamObedientUntoCrossAmendsSuperabundantly
        countermodelFallUnbridgedAll.leoGreaterBlessingsThanDemonEnvyTookAway
        countermodelFallUnbridgedAll.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
        countermodelFallUnbridgedAll.christVictoryBlessingsExceedSinLoss ∧
    ¬ IP1285_CosmicConservationInLoveBridge
        countermodelFallUnbridgedAll.revelationManifestsSinExtentAndGraceSuperabundance
        countermodelFallUnbridgedAll.providenceCause
        countermodelFallUnbridgedAll.creationGoodness
        countermodelFallUnbridgedAll.worldEstablishedAndKeptByLove ∧
    ¬ IP1286_GS2_2PaschalLiberationBridge
        countermodelFallUnbridgedAll.devilCaptivityUnderDeathWhileManRemainsFree
        countermodelFallUnbridgedAll.sonAppearedToDestroyWorksOfDevil
        countermodelFallUnbridgedAll.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete
        countermodelFallUnbridgedAll.newAdamObedientUntoCrossAmendsSuperabundantly
        countermodelFallUnbridgedAll.freedByCrucifiedAndRisenChrist := by
  have hb := countermodelFallUnbridgedAll_satisfies_body
  have hc13 := body_directly_entails_inBrief413_core countermodelFallUnbridgedAll hb
  have hc14 := body_directly_entails_inBrief414_core countermodelFallUnbridgedAll hb
  have hc15 := body_directly_entails_inBrief415_core countermodelFallUnbridgedAll hb
  have hc19 := body_directly_entails_inBrief419_core countermodelFallUnbridgedAll hb
  have hc20 := body_directly_entails_inBrief420_core countermodelFallUnbridgedAll hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.goodCreationAndEnvyToWis1_13
      hb.godInfinitelyGoodAllWorksGood.2.2.2.2.2.1 hc13.1 hc13.2
  · intro hip1
    exact hip1.seductionToRevoltAssociation
      hb.angelicRebellionIrrevocable.2.1 hc14.2.2.2.2
  · intro hip2
    exact hip2.primevalFallToGS13_1Synthesis
      hc15.1 hb.creaturelyFreedomAndMoralLimits.2.2.2.1 hc15.2.1 hc15.2.2
  · intro hip3
    exact hip3.propagationAndAntiPelagianismToCPG16
      hc19.1 hc19.2.1 hc19.2.2 hb.antiPelagianAndAntiTotalDepravity.2.2
  · intro hip4
    exact hip4.leoEnvyFormulaToSinVictoryComparison
      hc20.1 hb.felixCulpaAndSuperabundantGrace.1 hc20.2
  · intro hip5
    exact hip5.creatorGoodnessAndSustenanceToLoveConservation
      hb.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.2.2.1
      hb.satanFiniteUnderProvidence.2.1
      hb.godInfinitelyGoodAllWorksGood.2.2.2.1
  · intro hip6
    exact hip6.paschalMysteryBreaksEvilPowerGS2_2
      hb.captivityYetRemainingFreedom.2.2.1
      hb.christDestroysDevilWorks.2.1
      hb.christAndParacleteIlluminateSin.1
      hc20.1

end FormalCCC.Models.Pillar1.TheFall_OriginalSin
