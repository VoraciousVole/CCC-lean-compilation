import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
import FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
import FormalCCC.BlindB.Pillar1.TheFall_OriginalSin

/-!
Adjudicated canonical formalization of Cluster `P1_14_TheFall_OriginalSin`
(`CCC 385..421`, Tier 1, `inBriefBlock_12` / `B12`):
- Locks `CanonicalFallAndOriginalSinModel`, `CanonicalFallAndOriginalSinBody`
  (`CCC 385..412`), and `FallAndOriginalSinInBriefPredicates` (`CCC 413..421`).
- Unifies Track A (`sinFreedom`, `subsequentSinAct`, `baptizedLife : SupernaturalLife`,
  `GraceFreeWillCooperation`, `AngelicUnforgivabilityGround`, explicit `freeOfMoralObstacle`)
  with Track B (`CreationGoodness`, four distinct `PrivatioBoni` host entities including
  `adamNatureHost ≠ immaculateMaryHost`, `firstSinDisorderedIntention`, `spiritualBattleAct`,
  `FallenWoundAspect`, `SocialSinDimension`, `RedemptiveCounterpart`, and `orangeIIAndTrent`).
- Verifies exact structural alignment with `inBriefBlock_12` (`23 R1_ONTOLOGY`,
  `1 R2_SACRAMENTAL` (`403`), `13 R3_DEONTIC`, `0 R4_PASTORAL` primary nodes) while
  preserving secondary `R4_PASTORAL` tags on `409, 410, 412` (`Exsultet`) and proving
  that no `Kernel.Pastoral.PastoralAnchor` inhabits `P1_14_TheFall_OriginalSin`.
- Proves direct zero-bridge entailments for `InBrief416`, `InBrief417`, and `InBrief418`,
  and isolates non-redundant bridges `IP-1280 .. IP-1286` explicitly (preserving
  Track A's non-smoothing boundaries on `InBrief414` and `InBrief420`).
- Proves bidirectional correspondence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
open FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
  (SinExplanationKind isRevealedSinAccount AngelicUnforgivabilityGround
   ShatteredOriginalHarmony OriginalSinDoctrineKind isOrthodoxOriginalSinView
   FallBodyDoctrine)
open FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
  (ReductionistSinError ShatteredHarmonyAxis FallenWoundAspect
   OriginalSinHeresyKind SocialSinDimension RedemptiveCounterpart
   FallAndOriginalSinSystem FallAndOriginalSinBody)

/-! ## Section 1: Block `B12` Alignment, Secondary `R4` Audit & Enum Isomorphisms -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_14_TheFall_OriginalSin` (`CCC 385..421`).
-/
def adjClusterRef_P1_14 : ClusterRef :=
  { clusterId := "P1_14_TheFall_OriginalSin"
    pillar := 1
    startId := 385
    endId := 421
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Ordered slice of all `37` structural `ParagraphNode`s (`CCC 385..421`) across
`p1Chunk07[34..49]` and `p1Chunk08[0..20]`.
-/
def adjFallNodes : List ParagraphNode :=
  p1Chunk07.drop 34 ++ p1Chunk08.take 21

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=386 span=0..407 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Verification that `adjClusterRef_P1_14`, `inBriefBlock_12`, and all `37` nodes (`385..421`)
align strictly (`23 R1_ONTOLOGY`, `1 R2_SACRAMENTAL`, `13 R3_DEONTIC`, `0 R4_PASTORAL`),
preserving secondary register tags (`R4_PASTORAL` on `409, 410, 412`; `R2_SACRAMENTAL`
on `405`) and proving that no `Kernel.Pastoral.PastoralAnchor` targets `P1_14_TheFall_OriginalSin`.
-/
theorem adjudicated_inBriefBlock_B12_aligned :
    adjClusterRef_P1_14.isValid = true ∧
    inBriefBlock_12.blockId = "B12" ∧
    inBriefBlock_12.pillar = 1 ∧
    blockValid inBriefBlock_12 = true ∧
    inBriefBlock_12.isCrossArticle = false ∧
    adjFallNodes.length = 37 ∧
    adjFallNodes.map (·.cccId) = inBriefBlock_12.bodyIds ++ inBriefBlock_12.inBriefIds ∧
    inBriefBlock_12.bodyIds = List.range' 385 28 ∧
    inBriefBlock_12.inBriefIds = [413, 414, 415, 416, 417, 418, 419, 420, 421] ∧
    adjFallNodes.all nodeValid = true ∧
    adjFallNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 23 ∧
    adjFallNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    adjFallNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 13 ∧
    adjFallNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (p1Chunk08[2]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk08[4]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    (p1Chunk08[8]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk08[9]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk08[11]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjFallNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hno : adjFallNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := by decide
  have hne := List.all_eq_true.mp hno pa.node hmem
  rw [pa.isPastoral] at hne
  cases hne

/-! ### Enum Bijections Between Track A and Track B -/

def harmonyAToB : ShatteredOriginalHarmony → ShatteredHarmonyAxis
  | .spiritualControlOverBodyBroken => .soulMasteryOverBodyLost
  | .spousalUnionMarkedByTensionAndLust => .manWomanLustAndDomination
  | .visibleCreationAlienAndSubjectToDecay => .hostileCosmicCreationBondage
  | .bodilyDeathEnteredHistory => .entranceOfBodilyDeath

def harmonyBToA : ShatteredHarmonyAxis → ShatteredOriginalHarmony
  | .soulMasteryOverBodyLost => .spiritualControlOverBodyBroken
  | .manWomanLustAndDomination => .spousalUnionMarkedByTensionAndLust
  | .hostileCosmicCreationBondage => .visibleCreationAlienAndSubjectToDecay
  | .entranceOfBodilyDeath => .bodilyDeathEnteredHistory

theorem harmony_iso_left (h : ShatteredOriginalHarmony) :
    harmonyBToA (harmonyAToB h) = h := by
  cases h <;> rfl

theorem harmony_iso_right (ax : ShatteredHarmonyAxis) :
    harmonyAToB (harmonyBToA ax) = ax := by
  cases ax <;> rfl

def reductionBToA : ReductionistSinError → SinExplanationKind
  | .developmentalDefect => .developmentalFlaw
  | .psychologicalFrailty => .psychologicalWeakness
  | .mereCognitiveMistake => .mereCognitiveMistake
  | .faultySocialStructureOnly => .inadequateSocialStructure

theorem reductionBToA_non_revealed (e : ReductionistSinError) :
    isRevealedSinAccount (reductionBToA e) = false := by
  cases e <;> rfl

def heresyBToA : OriginalSinHeresyKind → OriginalSinDoctrineKind
  | .pelagianSelfSufficiency => .pelagianNaturalAutonomy
  | .totalDepravityDestruction => .reformationalTotalDepravity

theorem heresyBToA_non_orthodox (h : OriginalSinHeresyKind) :
    isOrthodoxOriginalSinView (heresyBToA h) = false := by
  cases h <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalFallAndOriginalSinModel`, `CanonicalFallAndOriginalSinBody`, `FallAndOriginalSinInBriefPredicates`) -/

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
Canonical adjudicated semantic model for `P1_14_TheFall_OriginalSin` (`CCC 385..421`),
uniting Track A and Track B carriers, `Kernel.CreedExt`, `Kernel.Sacramental`,
`Kernel.Deontic`, and `Kernel.Ontology` while isolating unassumed *In Brief* bridge
targets (`IP-1280 .. IP-1286`) outside `CanonicalFallAndOriginalSinBody`.
-/
structure CanonicalFallAndOriginalSinModel where
  -- Kernel foundations
  creator : CreatorDomain
  providenceCause : PrimaryCausality
  creationGoodness : CreationGoodness
  privatio : PrivatioBoni
  humanNature : CompositeHumanNature
  transmission : OriginalSinTransmission
  infantBaptismConfig : SacramentalConfig
  originalGrace : GraceGift
  baptizedLife : SupernaturalLife
  sinFreedom : HumanFreedom
  preFallFreedom : HumanFreedom
  firstSinFreedom : HumanFreedom
  postFallFreedom : HumanFreedom
  spiritualBattleFreedom : HumanFreedom
  firstSinDisorderedIntention : VoluntaryIntention
  primalSinAct : MoralAct
  subsequentSinAct : MoralAct
  spiritualBattleIntention : VoluntaryIntention
  spiritualBattleAct : MoralAct
  graceCombatCooperation : GraceFreeWillCooperation
  -- Four distinct hosts inside `privatio.Being`
  faithfulAngelHost : privatio.Being
  satanHost : privatio.Being
  adamNatureHost : privatio.Being
  immaculateMaryHost : privatio.Being
  -- I. Theodicy & fallen angels (`385, 391..395`)
  /-- @provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY -/
  sufferingAndMoralEvilExperience : Prop
  evilOriginResolvedOnlyInLivingGod : Prop
  revelationManifestsSinExtentAndGraceSuperabundance : Prop
  faithFixesEyesOnConqueror : Prop
  /-- @provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY -/
  demonEnvyAndOtherDemonsExistInFallenHost : Prop
  seductiveVoiceBehindFirstDisobedience : Prop
  /-- @provenance ccc_id=392 span=0..356 register=R3_DEONTIC -/
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign : Prop
  tempterEchoesRebellionWithFalseAutonomyAndLies : Prop
  /-- @provenance ccc_id=393 span=0..246 register=R3_DEONTIC -/
  angelicUnforgivabilityGround : AngelicUnforgivabilityGround
  postMortemHumanIrrevocabilityAnalogy : Prop
  /-- @provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY -/
  murdererTriedToDivertJesusAndSonDestroysDevilWorks : Prop
  sonAppearedToDestroyWorksOfDevil : Prop
  gravestWorkWasMendaciousSeductionToDisobedience : Prop
  /-- @provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY -/
  satanFiniteCreatureCannotPreventGodReign : Prop
  diabolicInjuriesPermittedByProvidenceForGood : Prop
  -- II. Sin mystery & primal human fall (`386..390, 396..401`)
  /-- @provenance ccc_id=386 span=0..407 register=R3_DEONTIC -/
  sinPresentAndUnmaskedInRelationToGodAsOpposition : Prop
  sinDefinedOnlyThroughRelationToGod : Prop
  /-- @provenance ccc_id=387 span=0..560 register=R3_DEONTIC -/
  revelationAloneClarifiesOriginSin : Prop
  sinExplanationHeld : SinExplanationKind → Prop
  /-- @provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY -/
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete : Prop
  knowChristGraceSourceToKnowAdamSinSource : Prop
  paracleteConvictsByRevealingRedeemer : Prop
  /-- @provenance ccc_id=389 span=0..354 register=R1_ONTOLOGY -/
  originalSinReverseSideOfUniversalSalvationInChrist : Prop
  tamperingWithOriginalSinUnderminesChristMystery : Prop
  /-- @provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY -/
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory : Prop
  entireHistoryMarkedByFirstParentsFault : Prop
  /-- @provenance ccc_id=396 span=0..587 register=R3_DEONTIC -/
  primordialFriendshipRequiresFreeSubmission : Prop
  treeSignifiesInsurmountableCreaturelyLimits : Prop
  dependentCreatureSubjectToLawsAndMoralNorms : Prop
  /-- @provenance ccc_id=398 span=0..406 register=R3_DEONTIC -/
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood : Prop
  destinedForDivinizationSoughtLikenessApartFromGod : Prop
  /-- @provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY -/
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod : Prop
  distortedFearOfJealousGod : Prop
  /-- @provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY -/
  harmonyLost : ShatteredOriginalHarmony → Prop
  /-- @provenance ccc_id=401 span=0..1020 register=R3_DEONTIC -/
  universalInundationOfSinThroughHistoryAndExperience : Prop
  experienceConfirmsInteriorInclinationToWrong : Prop
  refusalOfSourceBreaksLastEndAndCosmicOrder : Prop
  -- III. Original sin transmission & Baptism (`402..407`)
  /-- @provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY -/
  allImplicatedInAdamSinAndUniversalChristAcquittal : Prop
  universalSinContrastedWithChristRighteousness : Prop
  /-- @provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL -/
  transmittedSinIsDeathOfSoul : Prop
  infantBaptismForRemissionDespiteNoPersonalSin : Prop
  /-- @provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY -/
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation : Prop
  personalActTransmittedFallenNatureByPropagation : Prop
  transmissionMysteryNotFullyFathomable : Prop
  /-- @provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY -/
  properToEachWithoutPersonalFault : Prop
  natureWoundedAspects : FallenWoundAspect → Prop
  baptismErasesOriginalSinTurnsToGod : Prop
  consequencesPersistCallingToSpiritualBattle : Prop
  concupiscenceDistinctFromInheritedSin : Prop
  /-- @provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY -/
  doctrineHeld : OriginalSinDoctrineKind → Prop
  orangeIIAndTrentDogmaticJudgments : Prop
  /-- @provenance ccc_id=407 span=0..543 register=R3_DEONTIC -/
  devilCaptivityUnderDeathWhileManRemainsFree : Prop
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors : Prop
  -- IV. Spiritual combat & Protoevangelium (`408..412`)
  /-- @provenance ccc_id=408 span=0..332 register=R3_DEONTIC -/
  sinOfWorldDimensions : SocialSinDimension → Prop
  /-- @provenance ccc_id=409 span=0..487 register=R3_DEONTIC -/
  humanHistoryAsCombatWithEvilPowers : Prop
  struggleWithGraceAchievesInnerIntegrity : Prop
  /-- @provenance ccc_id=410 span=0..393 register=R1_ONTOLOGY -/
  godCallsFallenManAndHeraldsMessiahBattleAndVictory : Prop
  /-- @provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY -/
  redemptiveCounterparts : RedemptiveCounterpart → Prop
  newAdamObedientUntoCrossAmendsSuperabundantly : Prop
  maryNewEvePreservedImmaculateAndSinlessByGrace : Prop
  /-- @provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY -/
  leoGreaterBlessingsThanDemonEnvyTookAway : Prop
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased : Prop
  -- Unassumed *In Brief* bridge targets (`413..415, 419..421`)
  /-- @provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY -/
  wis1_13GodDidNotMakeNorDelightInDeath : Prop
  /-- @provenance ccc_id=414 span=153..203 register=R3_DEONTIC -/
  demonsTryToAssociateHumanityInRevolt : Prop
  /-- @provenance ccc_id=415 span=0..216 register=R3_DEONTIC -/
  gs13_1StateOfRectitudeAndGoalApartFromGod : Prop
  /-- @provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY -/
  cpg16TrentPropagationNotImitation : Prop
  /-- @provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY -/
  christVictoryBlessingsExceedSinLoss : Prop
  /-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
  worldEstablishedAndKeptByLove : Prop
  /-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
  freedByCrucifiedAndRisenChrist : Prop

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Canonical Body constraints scoped strictly to `CCC 385..412` (`inBriefBlock_12.bodyIds`)
without smuggling `IP-1280 .. IP-1286`.
-/
structure CanonicalFallAndOriginalSinBody (M : CanonicalFallAndOriginalSinModel) : Prop where
  -- I. Theodicy & fallen angels (`385, 391..395`)
  godInfinitelyGoodAllWorksGood :
    M.creator.isInfinite = true ∧
    M.creator.isSimple = true ∧
    M.creator.isEternal = true ∧
    M.creationGoodness.isCanonical = true ∧
    M.privatio.evilOrigin = .privationOfDueGood ∧
    M.privatio.godIsAuthorOfMoralEvil = false ∧
    M.privatio.providenceDrawsGoodFromEvil = true ∧
    M.sufferingAndMoralEvilExperience ∧
    M.evilOriginResolvedOnlyInLivingGod ∧
    M.revelationManifestsSinExtentAndGraceSuperabundance ∧
    M.faithFixesEyesOnConqueror
  satanCreatedGoodBecameEvilByOwnDoing :
    M.privatio.isCreatedSubstance M.satanHost ∧
    M.privatio.isFreeCreature M.satanHost ∧
    M.privatio.defectedFreedom M.satanHost ∧
    M.privatio.isCreatedSubstance M.faithfulAngelHost ∧
    M.privatio.possessesDuePerfection M.faithfulAngelHost ∧
    M.demonEnvyAndOtherDemonsExistInFallenHost ∧
    M.seductiveVoiceBehindFirstDisobedience
  angelicRebellionIrrevocable :
    M.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign ∧
    M.tempterEchoesRebellionWithFalseAutonomyAndLies ∧
    M.angelicUnforgivabilityGround = .irrevocableChoiceCharacter ∧
    M.postMortemHumanIrrevocabilityAnalogy
  christDestroysDevilWorks :
    M.murdererTriedToDivertJesusAndSonDestroysDevilWorks ∧
    M.sonAppearedToDestroyWorksOfDevil ∧
    M.gravestWorkWasMendaciousSeductionToDisobedience
  satanFiniteUnderProvidence :
    M.providenceCause.creator = M.creator ∧
    M.providenceCause.sustainsInBeing = true ∧
    M.providenceCause.movesWithoutViolatingFreedom = true ∧
    M.satanFiniteCreatureCannotPreventGodReign ∧
    M.diabolicInjuriesPermittedByProvidenceForGood
  -- II. Sin mystery & primal human fall (`386..390, 396..401`)
  sinRelationToGod :
    M.sinPresentAndUnmaskedInRelationToGodAsOpposition ∧
    M.sinDefinedOnlyThroughRelationToGod
  revelationAntiReductionism :
    M.revelationAloneClarifiesOriginSin ∧
    M.sinExplanationHeld .freeAbuseOfLoveCapacity ∧
    (∀ k : SinExplanationKind, isRevealedSinAccount k = false → ¬ M.sinExplanationHeld k) ∧
    M.sinFreedom.isAuthenticExercise = true
  christAndParacleteIlluminateSin :
    M.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete ∧
    M.knowChristGraceSourceToKnowAdamSinSource ∧
    M.paracleteConvictsByRevealingRedeemer ∧
    M.originalSinReverseSideOfUniversalSalvationInChrist ∧
    M.tamperingWithOriginalSinUnderminesChristMystery
  primevalHistoricalDeed :
    M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory ∧
    M.entireHistoryMarkedByFirstParentsFault
  creaturelyFreedomAndMoralLimits :
    M.preFallFreedom.isAuthenticExercise = true ∧
    M.preFallFreedom.cooperatingWithGrace = true ∧
    M.firstSinFreedom.isAuthenticExercise = true ∧
    M.primordialFriendshipRequiresFreeSubmission ∧
    M.treeSignifiesInsurmountableCreaturelyLimits ∧
    M.dependentCreatureSubjectToLawsAndMoralNorms
  disobedienceAndDisorderedSelfPreference :
    M.primalSinAct.isDeliberate = true ∧
    M.primalSinAct.object.isIntrinsicallyDisordered = true ∧
    M.subsequentSinAct.isDeliberate = true ∧
    M.subsequentSinAct.object.isIntrinsicallyDisordered = true ∧
    M.firstSinDisorderedIntention.allEndsGood = false ∧
    M.primalSinAct.intention.voluntary = M.firstSinDisorderedIntention ∧
    M.preferredSelfOverGodAgainstCreatureStatusAndOwnGood ∧
    M.destinedForDivinizationSoughtLikenessApartFromGod
  lossOfHolinessAndShatteredHarmony :
    M.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod ∧
    M.distortedFearOfJealousGod ∧
    (∀ h : ShatteredOriginalHarmony, M.harmonyLost h)
  universalSinInundation :
    M.universalInundationOfSinThroughHistoryAndExperience ∧
    M.experienceConfirmsInteriorInclinationToWrong ∧
    M.refusalOfSourceBreaksLastEndAndCosmicOrder
  -- III. Original sin transmission & Baptism (`402..407`)
  universalAdamChristContrast :
    M.allImplicatedInAdamSinAndUniversalChristAcquittal ∧
    M.universalSinContrastedWithChristRighteousness
  infantBaptismRemissionRule :
    M.transmittedSinIsDeathOfSoul ∧
    M.infantBaptismForRemissionDespiteNoPersonalSin ∧
    M.infantBaptismConfig.sacrament = .baptism ∧
    M.infantBaptismConfig.isValid = true ∧
    M.infantBaptismConfig.isLicit = true ∧
    M.infantBaptismConfig.isFruitful = true ∧
    M.infantBaptismConfig.recipient.hasFaithOrEcclesialProxy = true ∧
    M.infantBaptismConfig.recipient.freeOfMoralObstacle = true
  contractedAnalogicalPropagation :
    M.transmission.isCanonical = true ∧
    M.transmission.humanNature = M.humanNature ∧
    M.privatio.isCreatedSubstance M.adamNatureHost ∧
    M.privatio.suffersPrivation M.adamNatureHost ∧
    M.humanRaceUnifiedInAdamAndMysteryKnownByRevelation ∧
    M.personalActTransmittedFallenNatureByPropagation ∧
    M.transmissionMysteryNotFullyFathomable
  woundedNatureAndBaptismalGrace :
    M.properToEachWithoutPersonalFault ∧
    M.transmission.deprivedOfOriginalHolinessAndJustice = true ∧
    M.transmission.createdNatureRemainsGood = true ∧
    M.transmission.freedomWoundedNotAnnihilated = true ∧
    (∀ w : FallenWoundAspect, M.natureWoundedAspects w) ∧
    M.baptizedLife.isActive = true ∧
    M.baptizedLife.adoptedFilialStatus = true ∧
    M.originalGrace.sanctifyingGrace = true ∧
    M.originalGrace.gratuitouslyGiven = true ∧
    M.baptismErasesOriginalSinTurnsToGod ∧
    M.consequencesPersistCallingToSpiritualBattle ∧
    M.concupiscenceDistinctFromInheritedSin
  antiPelagianAndAntiTotalDepravity :
    M.doctrineHeld .catholicConciliarTeaching ∧
    (∀ d : OriginalSinDoctrineKind, isOrthodoxOriginalSinView d = false → ¬ M.doctrineHeld d) ∧
    M.orangeIIAndTrentDogmaticJudgments
  captivityYetRemainingFreedom :
    M.postFallFreedom.isAuthenticExercise = true ∧
    M.spiritualBattleFreedom.isAuthenticExercise = true ∧
    M.devilCaptivityUnderDeathWhileManRemainsFree ∧
    M.ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors
  -- IV. Spiritual combat & Protoevangelium (`408..412`)
  sinOfWorldAndCombat :
    (∀ d : SocialSinDimension, M.sinOfWorldDimensions d) ∧
    M.humanHistoryAsCombatWithEvilPowers ∧
    M.struggleWithGraceAchievesInnerIntegrity ∧
    M.graceCombatCooperation.isAuthenticMerit = true ∧
    M.spiritualBattleAct.isDeliberate = true ∧
    M.spiritualBattleIntention.allEndsGood = true ∧
    M.spiritualBattleAct.evaluateObjective = .morallyGood
  protoevangeliumAndNewAdamEve :
    M.godCallsFallenManAndHeraldsMessiahBattleAndVictory ∧
    (∀ c : RedemptiveCounterpart, M.redemptiveCounterparts c) ∧
    M.newAdamObedientUntoCrossAmendsSuperabundantly ∧
    M.maryNewEvePreservedImmaculateAndSinlessByGrace ∧
    M.privatio.isCreatedSubstance M.immaculateMaryHost ∧
    M.privatio.possessesDuePerfection M.immaculateMaryHost
  felixCulpaAndSuperabundantGrace :
    M.leoGreaterBlessingsThanDemonEnvyTookAway ∧
    M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased

/-! ### Locked *In Brief* Target Predicates (`CCC 413..421`) -/

/-- @provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY -/
def InBrief413 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.wis1_13GodDidNotMakeNorDelightInDeath ∧
  M.demonEnvyAndOtherDemonsExistInFallenHost ∧
  M.harmonyLost .bodilyDeathEnteredHistory

/-- @provenance ccc_id=414 span=0..203 register=R3_DEONTIC -/
def InBrief414 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.privatio.defectedFreedom M.satanHost ∧
  M.demonEnvyAndOtherDemonsExistInFallenHost ∧
  M.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign ∧
  M.angelicUnforgivabilityGround = .irrevocableChoiceCharacter ∧
  M.gravestWorkWasMendaciousSeductionToDisobedience ∧
  M.demonsTryToAssociateHumanityInRevolt

/-- @provenance ccc_id=415 span=0..216 register=R3_DEONTIC -/
def InBrief415 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory ∧
  M.primalSinAct.evaluateObjective = .morallyEvil ∧
  M.destinedForDivinizationSoughtLikenessApartFromGod ∧
  M.gs13_1StateOfRectitudeAndGoalApartFromGod

/-- @provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY -/
def InBrief416 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.transmission.adamReceivedHolinessForAllNature = true ∧
  M.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod ∧
  M.transmission.deprivedOfOriginalHolinessAndJustice = true ∧
  M.allImplicatedInAdamSinAndUniversalChristAcquittal

/-- @provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY -/
def InBrief417 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.personalActTransmittedFallenNatureByPropagation ∧
  M.transmission.transmittedByPropagation = true ∧
  M.transmission.deprivedOfOriginalHolinessAndJustice = true ∧
  M.transmission.freedomWoundedNotAnnihilated = true ∧
  M.transmission.sinMode = .contractedOriginalState

/-- @provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY -/
def InBrief418 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.transmission.freedomWoundedNotAnnihilated = true ∧
  M.harmonyLost .bodilyDeathEnteredHistory ∧
  (∀ w : FallenWoundAspect, M.natureWoundedAspects w)

/-- @provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY -/
def InBrief419 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.transmission.transmittedByPropagation = true ∧
  M.properToEachWithoutPersonalFault ∧
  ¬ M.doctrineHeld .pelagianNaturalAutonomy ∧
  M.cpg16TrentPropagationNotImitation

/-- @provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY -/
def InBrief420 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.newAdamObedientUntoCrossAmendsSuperabundantly ∧
  M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased ∧
  M.christVictoryBlessingsExceedSinLoss

/-- @provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY -/
def InBrief421 (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.worldEstablishedAndKeptByLove ∧
  M.devilCaptivityUnderDeathWhileManRemainsFree ∧
  M.freedByCrucifiedAndRisenChrist

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Master *In Brief* summary bundle for `P1_14_TheFall_OriginalSin` (`inBriefBlock_12`).
-/
structure FallAndOriginalSinInBriefPredicates (M : CanonicalFallAndOriginalSinModel) : Prop where
  ib413 : InBrief413 M
  ib414 : InBrief414 M
  ib415 : InBrief415 M
  ib416 : InBrief416 M
  ib417 : InBrief417 M
  ib418 : InBrief418 M
  ib419 : InBrief419 M
  ib420 : InBrief420 M
  ib421 : InBrief421 M

/-! ## Section 3: Guardrail Theorems (Anti-Manichaeism, Anti-Pelagianism, Baptismal Grace) -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Anti-Manichaean and anti-reductionist guardrail theorem (`CCC 385, 387, 391, 393, 404, 411`):
blocks a co-eternal evil principle and divine authorship of moral evil, confirms
goodness of created substance for fallen demons (`satanHost ≠ faithfulAngelHost`) and
for fallen Adam's nature distinct from Mary (`adamNatureHost ≠ immaculateMaryHost`),
refutes all four naturalistic sin reductions, and clears divine mercy from fault.
-/
theorem adjudicated_fall_blocks_manichaeism_and_reductionism
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    (M.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     ¬ (∃ x : M.privatio.Being, M.privatio.suffersPrivation x ∧ ¬ M.privatio.natureIsGood x) ∧
     ¬ (∃ x : M.privatio.Being, M.privatio.isCreatedSubstance x ∧ ¬ M.privatio.natureIsGood x) ∧
     M.privatio.godIsAuthorOfMoralEvil = false ∧
     M.creationGoodness.everyCreatedNatureGood = true) ∧
    (M.privatio.natureIsGood M.satanHost ∧
     M.privatio.suffersPrivation M.satanHost ∧
     M.satanHost ≠ M.faithfulAngelHost ∧
     M.adamNatureHost ≠ M.immaculateMaryHost) ∧
    (∀ e : ReductionistSinError, ¬ M.sinExplanationHeld (reductionBToA e)) ∧
    M.angelicUnforgivabilityGround ≠ .defectInInfiniteMercy := by
  have hpriv := privatioBoni_blocks_manichaean_dualism M.privatio
  have hcg := creationGoodness_exNihilo_and_good M.creationGoodness hBody.godInfinitelyGoodAllWorksGood.2.2.2.1
  have hsat := hBody.satanCreatedGoodBecameEvilByOwnDoing
  have hdef := free_defection_preserves_created_goodness M.privatio hsat.1 hsat.2.1 hsat.2.2.1
  have hneqAng := privatioBoni_intact_vs_deprived_distinct M.privatio hsat.2.2.2.2.1 hdef.2.1
  have hneqMary := privatioBoni_intact_vs_deprived_distinct M.privatio
    hBody.protoevangeliumAndNewAdamEve.2.2.2.2.2
    hBody.contractedAnalogicalPropagation.2.2.2.1
  refine ⟨⟨hpriv.1, hpriv.2.1, hpriv.2.2.1, hpriv.2.2.2, hcg.2.1⟩,
    ⟨hdef.1, hdef.2.1, hneqAng.symm, hneqMary.symm⟩,
    fun e => hBody.revelationAntiReductionism.2.2.1 (reductionBToA e) (reductionBToA_non_revealed e),
    ?_⟩
  rw [hBody.angelicRebellionIrrevocable.2.2.1]
  intro h; cases h

/--
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Anti-Pelagian and anti-total-depravity guardrail theorem (`CCC 397..398, 404..407`):
primal and subsequent sins evaluate `.morallyEvil` with disordered self-preferring intention,
original sin is contracted by propagation rather than committed personally, both Pelagian
autonomy and total-depravity destruction are rejected, and wounded freedom remains authentic.
-/
theorem adjudicated_fall_blocks_pelagianism_and_total_depravity
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    (M.primalSinAct.evaluateObjective = .morallyEvil ∧
     M.subsequentSinAct.evaluateObjective = .morallyEvil ∧
     M.firstSinDisorderedIntention.allEndsGood = false) ∧
    (M.transmission.sinMode = .contractedOriginalState ∧
     M.transmission.sinMode ≠ .committedPersonalAct ∧
     M.transmission.analogicalSenseOfSin = true ∧
     M.transmission.transmittedByPropagation = true) ∧
    (M.transmission.createdNatureRemainsGood = true ∧
     M.transmission.freedomWoundedNotAnnihilated = true ∧
     M.transmission.humanNature.bodyIsGood = true ∧
     ¬ M.doctrineHeld .pelagianNaturalAutonomy ∧
     ¬ M.doctrineHeld .reformationalTotalDepravity) ∧
    M.postFallFreedom.isAuthenticExercise = true := by
  have hcan := hBody.contractedAnalogicalPropagation.1
  have hdist := originalSin_distinct_from_personal_sin M.transmission hcan
  have hgood := originalSin_privation_preserves_nature_goodness M.transmission hcan
  have hpr := intrinsic_evil_object_never_good M.primalSinAct
    hBody.disobedienceAndDisorderedSelfPreference.1
    hBody.disobedienceAndDisorderedSelfPreference.2.1
  have hsub := intrinsic_evil_object_never_good M.subsequentSinAct
    hBody.disobedienceAndDisorderedSelfPreference.2.2.1
    hBody.disobedienceAndDisorderedSelfPreference.2.2.2.1
  exact
    ⟨⟨hpr, hsub, hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.1⟩,
     hdist,
     ⟨hgood.2.1, hgood.2.2.1, hgood.2.2.2,
      hBody.antiPelagianAndAntiTotalDepravity.2.1 .pelagianNaturalAutonomy rfl,
      hBody.antiPelagianAndAntiTotalDepravity.2.1 .reformationalTotalDepravity rfl⟩,
     hBody.captivityYetRemainingFreedom.1⟩

/--
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=405 span=392..640 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
Baptismal regeneration and spiritual combat theorem (`CCC 403, 405, 409`):
infant Baptism validly, licitly, and fruitfully imprints an indelible non-repeatable
character independently of the minister's state of grace, imparts active filial grace,
and equips redeemed believers for morally good graced combat.
-/
theorem adjudicated_fall_baptism_and_spiritual_combat
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) (g : Bool) :
    let out := evaluateSacrament M.infantBaptismConfig
    out.isValid = true ∧
    out.isLicit = true ∧
    out.isFruitful = true ∧
    out.character.imprintsCharacter = true ∧
    out.character.indelible = true ∧
    out.character.nonRepeatable = true ∧
    ({ M.infantBaptismConfig with
       minister := { M.infantBaptismConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    M.baptizedLife.isActive = true ∧
    M.spiritualBattleAct.evaluateObjective = .morallyGood ∧
    M.graceCombatCooperation.grace.gratuitouslyGiven = true ∧
    M.graceCombatCooperation.freedom.freeConsent = true := by
  have hcfg := hBody.infantBaptismRemissionRule
  have hchar := valid_baptism_imprints_indelible_nonrepeatable_character hcfg.2.2.1 hcfg.2.2.2.1
  have hmin := valid_independent_of_minister_holiness M.infantBaptismConfig g
  have hmer := authentic_merit_requires_grace_and_freedom M.graceCombatCooperation
    hBody.sinOfWorldAndCombat.2.2.2.1
  refine ⟨hcfg.2.2.2.1, hcfg.2.2.2.2.1, hcfg.2.2.2.2.2.1, hchar.1, hchar.2.1, hchar.2.2,
    ?_, hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.1,
    hBody.sinOfWorldAndCombat.2.2.2.2.2.2, hmer.1, hmer.2⟩
  rw [hmin, hcfg.2.2.2.1]

/-! ## Section 4: Direct & Audited *In Brief* Entailments (`IP-1280 .. IP-1286`) -/

/--
@provenance ccc_id=399 span=0..253 register=R1_ONTOLOGY
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief416` directly from `CCC 399, 402, 404`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief416
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    InBrief416 M := by
  have hcan := hBody.contractedAnalogicalPropagation.1
  simp only [OriginalSinTransmission.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1.1.2,
    hBody.lossOfHolinessAndShatteredHarmony.1,
    hBody.woundedNatureAndBaptismalGrace.2.1,
    hBody.universalAdamChristContrast.1⟩

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief417` directly from `CCC 404..405`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief417
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    InBrief417 M := by
  rcases adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody with
    ⟨_, ⟨hmode, _, _, hprop⟩, ⟨_, hwound, _⟩, _⟩
  exact ⟨hBody.contractedAnalogicalPropagation.2.2.2.2.2.1,
    hprop, hBody.woundedNatureAndBaptismalGrace.2.1, hwound, hmode⟩

/--
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief418` directly from `CCC 400, 405`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief418
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    InBrief418 M :=
  ⟨hBody.woundedNatureAndBaptismalGrace.2.2.2.1,
   hBody.lossOfHolinessAndShatteredHarmony.2.2 .bodilyDeathEnteredHistory,
   hBody.woundedNatureAndBaptismalGrace.2.2.2.2.1⟩

/--
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
Direct Body core of `InBrief413` (zero external bridges): demonic envy and
bodily death entering human history (`391, 400`).
-/
theorem body_directly_entails_inBrief413_core
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    M.demonEnvyAndOtherDemonsExistInFallenHost ∧
    M.harmonyLost .bodilyDeathEnteredHistory :=
  ⟨hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.2.1,
   hBody.lossOfHolinessAndShatteredHarmony.2.2 .bodilyDeathEnteredHistory⟩

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=400 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
Entailment of `InBrief413` explicitly isolating `IP-1280`
(`IP1280_Wis1_13LifeOriginBridge`).
-/
theorem body_entails_inBrief413
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1280 : IP1280_Wis1_13LifeOriginBridge
      M.privatio M.demonEnvyAndOtherDemonsExistInFallenHost
      (M.harmonyLost .bodilyDeathEnteredHistory)
      M.wis1_13GodDidNotMakeNorDelightInDeath) :
    InBrief413 M :=
  have hc := body_directly_entails_inBrief413_core M hBody
  ⟨hip1280.goodCreationAndEnvyToWis1_13
     hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.1 hc.1 hc.2,
   hc.1, hc.2⟩

/--
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..152 register=R3_DEONTIC
Direct Body core of `InBrief414` (zero external bridges): fallen demons' free,
irrevocable refusal of God and mendacious seduction of humanity (`391..394`).
-/
theorem body_directly_entails_inBrief414_core
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    M.privatio.defectedFreedom M.satanHost ∧
    M.demonEnvyAndOtherDemonsExistInFallenHost ∧
    M.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign ∧
    M.angelicUnforgivabilityGround = .irrevocableChoiceCharacter ∧
    M.gravestWorkWasMendaciousSeductionToDisobedience :=
  ⟨hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.1,
   hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.2.1,
   hBody.angelicRebellionIrrevocable.1,
   hBody.angelicRebellionIrrevocable.2.2.1,
   hBody.christDestroysDevilWorks.2.2⟩

/--
@provenance ccc_id=392 span=0..356 register=R3_DEONTIC
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
Entailment of `InBrief414` explicitly isolating `IP-1281`
(`IP1281_AngelicRevoltAssociationBridge`).
-/
theorem body_entails_inBrief414
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1281 : IP1281_AngelicRevoltAssociationBridge
      M.tempterEchoesRebellionWithFalseAutonomyAndLies
      M.gravestWorkWasMendaciousSeductionToDisobedience
      M.demonsTryToAssociateHumanityInRevolt) :
    InBrief414 M :=
  have hc := body_directly_entails_inBrief414_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1281.seductionToRevoltAssociation
     hBody.angelicRebellionIrrevocable.2.1 hc.2.2.2.2⟩

/--
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
Direct Body core of `InBrief415` (zero external bridges): primeval historical fault,
evil disobedience, and seeking likeness apart from God (`390, 397..398`).
-/
theorem body_directly_entails_inBrief415_core
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory ∧
    M.primalSinAct.evaluateObjective = .morallyEvil ∧
    M.destinedForDivinizationSoughtLikenessApartFromGod :=
  ⟨hBody.primevalHistoricalDeed.1,
   (adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody).1.1,
   hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=390 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
Entailment of `InBrief415` explicitly isolating `IP-1282`
(`IP1282_GS13_1RectitudeAndGoalBridge`).
-/
theorem body_entails_inBrief415
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1282 : IP1282_GS13_1RectitudeAndGoalBridge
      M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory
      M.primordialFriendshipRequiresFreeSubmission
      M.primalSinAct
      M.destinedForDivinizationSoughtLikenessApartFromGod
      M.gs13_1StateOfRectitudeAndGoalApartFromGod) :
    InBrief415 M :=
  have hc := body_directly_entails_inBrief415_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1282.primevalFallToGS13_1Synthesis
     hc.1 hBody.creaturelyFreedomAndMoralLimits.2.2.2.1 hc.2.1 hc.2.2⟩

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
Direct Body core of `InBrief419` (zero external bridges): propagation, inherence
proper to each, and anti-Pelagian rejection (`404..406`).
-/
theorem body_directly_entails_inBrief419_core
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    M.transmission.transmittedByPropagation = true ∧
    M.properToEachWithoutPersonalFault ∧
    ¬ M.doctrineHeld .pelagianNaturalAutonomy := by
  rcases adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody with
    ⟨_, ⟨_, _, _, hprop⟩, ⟨_, _, _, hnopel, _⟩, _⟩
  exact ⟨hprop, hBody.woundedNatureAndBaptismalGrace.1, hnopel⟩

/--
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
Entailment of `InBrief419` explicitly isolating `IP-1283`
(`IP1283_CPG16TrentPropagationFormulaBridge`).
-/
theorem body_entails_inBrief419
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1283 : IP1283_CPG16TrentPropagationFormulaBridge
      M.transmission M.properToEachWithoutPersonalFault
      (¬ M.doctrineHeld .pelagianNaturalAutonomy)
      M.orangeIIAndTrentDogmaticJudgments
      M.cpg16TrentPropagationNotImitation) :
    InBrief419 M :=
  have hc := body_directly_entails_inBrief419_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1283.propagationAndAntiPelagianismToCPG16
     hc.1 hc.2.1 hc.2.2 hBody.antiPelagianAndAntiTotalDepravity.2.2⟩

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
Direct Body core of `InBrief420` (zero external bridges): New Adam's superabundant
cross obedience and `Rom 5:20` grace excess (`411..412`).
-/
theorem body_directly_entails_inBrief420_core
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    M.newAdamObedientUntoCrossAmendsSuperabundantly ∧
    M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased :=
  ⟨hBody.protoevangeliumAndNewAdamEve.2.2.1,
   hBody.felixCulpaAndSuperabundantGrace.2⟩

/--
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
Entailment of `InBrief420` explicitly isolating `IP-1284`
(`IP1284_VictoryBlessingsOverSinLossBridge`).
-/
theorem body_entails_inBrief420
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1284 : IP1284_VictoryBlessingsOverSinLossBridge
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.leoGreaterBlessingsThanDemonEnvyTookAway
      M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
      M.christVictoryBlessingsExceedSinLoss) :
    InBrief420 M :=
  have hc := body_directly_entails_inBrief420_core M hBody
  ⟨hc.1, hc.2,
   hip1284.leoEnvyFormulaToSinVictoryComparison
     hc.1 hBody.felixCulpaAndSuperabundantGrace.1 hc.2⟩

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=388 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=394 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Entailment of `InBrief421` explicitly isolating cross-cluster bridges `IP-1285`
(`IP1285_CosmicConservationInLoveBridge`, `CCC 299..301`) and `IP-1286`
(`IP1286_GS2_2PaschalLiberationBridge`, `CCC 654`).
-/
theorem body_entails_inBrief421
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1285 : IP1285_CosmicConservationInLoveBridge
      M.revelationManifestsSinExtentAndGraceSuperabundance
      M.providenceCause M.creationGoodness M.worldEstablishedAndKeptByLove)
    (hip1286 : IP1286_GS2_2PaschalLiberationBridge
      M.devilCaptivityUnderDeathWhileManRemainsFree
      M.sonAppearedToDestroyWorksOfDevil
      M.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.freedByCrucifiedAndRisenChrist) :
    InBrief421 M :=
  ⟨hip1285.creatorGoodnessAndSustenanceToLoveConservation
     hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.2.2.1
     hBody.satanFiniteUnderProvidence.2.1
     hBody.godInfinitelyGoodAllWorksGood.2.2.2.1,
   hBody.captivityYetRemainingFreedom.2.2.1,
   hip1286.paschalMysteryBreaksEvilPowerGS2_2
     hBody.captivityYetRemainingFreedom.2.2.1
     hBody.christDestroysDevilWorks.2.1
     hBody.christAndParacleteIlluminateSin.1
     hBody.protoevangeliumAndNewAdamEve.2.2.1⟩

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Master *In Brief* entailment theorem proving `FallAndOriginalSinInBriefPredicates M`
from `CanonicalFallAndOriginalSinBody M` plus explicit implicit premises
`IP-1280 .. IP-1286` (with zero bridges on `416`, `417`, `418`).
-/
theorem body_entails_fall_inBrief
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1280 : IP1280_Wis1_13LifeOriginBridge
      M.privatio M.demonEnvyAndOtherDemonsExistInFallenHost
      (M.harmonyLost .bodilyDeathEnteredHistory)
      M.wis1_13GodDidNotMakeNorDelightInDeath)
    (hip1281 : IP1281_AngelicRevoltAssociationBridge
      M.tempterEchoesRebellionWithFalseAutonomyAndLies
      M.gravestWorkWasMendaciousSeductionToDisobedience
      M.demonsTryToAssociateHumanityInRevolt)
    (hip1282 : IP1282_GS13_1RectitudeAndGoalBridge
      M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory
      M.primordialFriendshipRequiresFreeSubmission
      M.primalSinAct
      M.destinedForDivinizationSoughtLikenessApartFromGod
      M.gs13_1StateOfRectitudeAndGoalApartFromGod)
    (hip1283 : IP1283_CPG16TrentPropagationFormulaBridge
      M.transmission M.properToEachWithoutPersonalFault
      (¬ M.doctrineHeld .pelagianNaturalAutonomy)
      M.orangeIIAndTrentDogmaticJudgments
      M.cpg16TrentPropagationNotImitation)
    (hip1284 : IP1284_VictoryBlessingsOverSinLossBridge
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.leoGreaterBlessingsThanDemonEnvyTookAway
      M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
      M.christVictoryBlessingsExceedSinLoss)
    (hip1285 : IP1285_CosmicConservationInLoveBridge
      M.revelationManifestsSinExtentAndGraceSuperabundance
      M.providenceCause M.creationGoodness M.worldEstablishedAndKeptByLove)
    (hip1286 : IP1286_GS2_2PaschalLiberationBridge
      M.devilCaptivityUnderDeathWhileManRemainsFree
      M.sonAppearedToDestroyWorksOfDevil
      M.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.freedByCrucifiedAndRisenChrist) :
    FallAndOriginalSinInBriefPredicates M :=
  { ib413 := body_entails_inBrief413 M hBody hip1280
    ib414 := body_entails_inBrief414 M hBody hip1281
    ib415 := body_entails_inBrief415 M hBody hip1282
    ib416 := body_directly_entails_inBrief416 M hBody
    ib417 := body_directly_entails_inBrief417 M hBody
    ib418 := body_directly_entails_inBrief418 M hBody
    ib419 := body_entails_inBrief419 M hBody hip1283
    ib420 := body_entails_inBrief420 M hBody hip1284
    ib421 := body_entails_inBrief421 M hBody hip1285 hip1286 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Project `(M, hBody)` directly into Blind Track A's `FallBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    FallBodyDoctrine where
  sinAndAngels :=
    { creator := M.creator
      providenceCause := M.providenceCause
      privatio := M.privatio
      sinFreedom := M.sinFreedom
      sinExplanationHeld := M.sinExplanationHeld
      angelicUnforgivabilityGround := M.angelicUnforgivabilityGround
      satanHost := M.satanHost
      faithfulAngelHost := M.faithfulAngelHost
      godInfinitelyGoodAllWorksGood :=
        ⟨hBody.godInfinitelyGoodAllWorksGood.1,
         hBody.godInfinitelyGoodAllWorksGood.2.1,
         hBody.godInfinitelyGoodAllWorksGood.2.2.1,
         hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.1,
         hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.1⟩
      mysteryOfLawlessnessClarifiedByChristConqueror :=
        hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.1
      revelationManifestsSinExtentAndGraceSuperabundance := true
      sinPresentAndUnmaskedInRelationToGodAsOpposition := true
      revelationClarifiesSinAsAbuseOfLoveFreedom :=
        ⟨hBody.revelationAntiReductionism.2.1,
         hBody.revelationAntiReductionism.2.2.2⟩
      rejectsFourNaturalisticReductions := hBody.revelationAntiReductionism.2.2.1
      ultimateMeaningRevealedInChristDeathResurrectionAndParaclete := true
      knowChristGraceSourceToKnowAdamSinSource := true
      originalSinReverseSideOfUniversalSalvationInChrist := true
      tamperingWithOriginalSinUnderminesChristMystery := true
      genesisThreeAffirmsPrimevalFaultMarkingAllHistory := true
      satanCreatedGoodBecameEvilByOwnDoing :=
        ⟨hBody.satanCreatedGoodBecameEvilByOwnDoing.1,
         hBody.satanCreatedGoodBecameEvilByOwnDoing.2.1,
         hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.1,
         hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.1,
         hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.1⟩
      demonEnvyAndOtherDemonsExistInFallenHost := true
      angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign := true
      tempterEchoesRebellionWithFalseAutonomyAndLies := true
      unforgivableByIrrevocableChoiceNotMercyDefect := hBody.angelicRebellionIrrevocable.2.2.1
      murdererTriedToDivertJesusAndSonDestroysDevilWorks := true
      gravestWorkWasMendaciousSeductionToDisobedience := true
      satanFiniteCreatureCannotPreventGodReign :=
        ⟨hBody.satanFiniteUnderProvidence.1, hBody.satanFiniteUnderProvidence.2.2.1⟩
      diabolicInjuriesPermittedByProvidenceForGood := true }
  primalFall :=
    { preFallFreedom := M.preFallFreedom
      primalSinAct := M.primalSinAct
      subsequentSinAct := M.subsequentSinAct
      harmonyLost := M.harmonyLost
      imagoDeiFriendshipInFreeSubmissionToLimits :=
        ⟨hBody.creaturelyFreedomAndMoralLimits.1, hBody.creaturelyFreedomAndMoralLimits.2.1⟩
      dependentCreatureSubjectToLawsAndMoralNorms := true
      primalSinIsDisobedientAbuseOfFreedomAndDistrust :=
        ⟨hBody.disobedienceAndDisorderedSelfPreference.1,
         hBody.disobedienceAndDisorderedSelfPreference.2.1⟩
      allSubsequentSinSharesDisobedienceAndDistrust :=
        ⟨hBody.disobedienceAndDisorderedSelfPreference.2.2.1,
         hBody.disobedienceAndDisorderedSelfPreference.2.2.2.1⟩
      preferredSelfOverGodAgainstCreatureStatusAndOwnGood := true
      destinedForDivinizationSoughtLikenessApartFromGod := true
      immediatelyLostOriginalHolinessGraceAndFearedDistortedGod := true
      fourfoldOriginalHarmonyShattered := hBody.lossOfHolinessAndShatteredHarmony.2.2
      universalInundationOfSinThroughHistoryAndExperience := true
      refusalOfSourceBreaksLastEndAndCosmicOrder := true }
  originalSin :=
    { transmission := M.transmission
      infantBaptismConfig := M.infantBaptismConfig
      baptizedLife := M.baptizedLife
      postFallFreedom := M.postFallFreedom
      doctrineHeld := M.doctrineHeld
      allImplicatedInAdamSinAndUniversalChristAcquittal := true
      inheritedSoulDeathBeforePersonalActRequiresInfantBaptism :=
        ⟨hBody.infantBaptismRemissionRule.2.2.1,
         hBody.infantBaptismRemissionRule.2.2.2.1,
         hBody.infantBaptismRemissionRule.2.2.2.2.1,
         hBody.infantBaptismRemissionRule.2.2.2.2.2.1,
         hBody.infantBaptismRemissionRule.2.2.2.2.2.2.1,
         hBody.infantBaptismRemissionRule.2.2.2.2.2.2.2⟩
      canonicalTransmissionByPropagationAsContractedState :=
        hBody.contractedAnalogicalPropagation.1
      humanRaceUnifiedInAdamAndMysteryKnownByRevelation := true
      properToEachNotPersonalFaultAndNatureWoundedNotCorrupted :=
        ⟨hBody.woundedNatureAndBaptismalGrace.2.1,
         hBody.woundedNatureAndBaptismalGrace.2.2.1,
         hBody.woundedNatureAndBaptismalGrace.2.2.2.1⟩
      subjectToIgnoranceSufferingDeathAndConcupiscence := true
      baptismImpartsChristGraceTurnsToGodYetConsequencesPersist :=
        ⟨hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.1,
         hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.1⟩
      acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors :=
        ⟨hBody.antiPelagianAndAntiTotalDepravity.1,
         hBody.antiPelagianAndAntiTotalDepravity.2.1⟩
      concupiscenceDistinctFromInheritedSin := true
      devilCaptivityUnderDeathWhileManRemainsFree := hBody.captivityYetRemainingFreedom.1
      ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors := true }
  combatAndHope :=
    { graceCombatCooperation := M.graceCombatCooperation
      sinOfWorldAndNegativeSocialStructuresFromSins := true
      historyIsCombatRequiringCostlyGraceAidedIntegrity :=
        hBody.sinOfWorldAndCombat.2.2.2.1
      godCallsFallenManAndHeraldsMessiahBattleAndVictory := true
      newAdamObedientUntoCrossAmendsSuperabundantly := true
      maryNewEvePreservedImmaculateAndSinlessByGrace := true
      leoGreaterBlessingsThanDemonEnvyTookAway := true
      aquinasAndPaulGraceSuperaboundedWhereSinIncreased := true }
  wisdom1_13GodDidNotMakeNorDelightInDeath := M.wis1_13GodDidNotMakeNorDelightInDeath
  demonsTryToAssociateHumanityInOwnRevolt := M.demonsTryToAssociateHumanityInRevolt
  gs13_1StateOfRectitudeAndGoalApartFromGod := M.gs13_1StateOfRectitudeAndGoalApartFromGod
  cpg16TrentPropagationNotImitationFormula := M.cpg16TrentPropagationNotImitation
  christVictoryBlessingsExceedWhatSinTook := M.christVictoryBlessingsExceedSinLoss
  gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory :=
    M.worldEstablishedAndKeptByLove ∧ M.freedByCrucifiedAndRisenChrist
  sinAndAngelsFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  primalFallFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  originalSinFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl⟩
  combatAndHopeFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Project `(M, hBody)` into Blind Track B's `FallAndOriginalSinSystem`.
-/
def toBlindBSystem
    (M : CanonicalFallAndOriginalSinModel) (_hBody : CanonicalFallAndOriginalSinBody M) :
    FallAndOriginalSinSystem where
  privatio := M.privatio
  creationGoodness := M.creationGoodness
  primaryCause := M.providenceCause
  humanNature := M.humanNature
  originalSin := M.transmission
  graceGift := M.originalGrace
  firstSinFreedom := M.firstSinFreedom
  firstSinDisorderedIntention := M.firstSinDisorderedIntention
  firstSinAct := M.primalSinAct
  spiritualBattleFreedom := M.spiritualBattleFreedom
  spiritualBattleIntention := M.spiritualBattleIntention
  spiritualBattleAct := M.spiritualBattleAct
  infantBaptismConfig := M.infantBaptismConfig
  goodAngelEntity := M.faithfulAngelHost
  fallenDemonEntity := M.satanHost
  adamNatureHost := M.adamNatureHost
  immaculateMaryHost := M.immaculateMaryHost
  godInfinitelyGoodAndWorksGood :=
    M.creator.isInfinite = true ∧ M.creator.isSimple = true ∧ M.creator.isEternal = true
  sufferingAndMoralEvilExperience := M.sufferingAndMoralEvilExperience
  evilOriginResolvedOnlyInLivingGod := M.evilOriginResolvedOnlyInLivingGod
  christLoveRevealsEvilAndSuperabundantGrace :=
    M.revelationManifestsSinExtentAndGraceSuperabundance
  faithFixesEyesOnConqueror := M.faithFixesEyesOnConqueror
  seductiveVoiceBehindFirstDisobedience := M.seductiveVoiceBehindFirstDisobedience
  satanCreatedNaturallyGoodBecameEvilFreely :=
    M.privatio.defectedFreedom M.satanHost ∧ M.demonEnvyAndOtherDemonsExistInFallenHost
  angelicFallRadicalIrrevocableRejection :=
    M.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign
  tempterLiarAndFatherOfLies := M.tempterEchoesRebellionWithFalseAutonomyAndLies
  irrevocabilityNotMercyDefectBarsPardon :=
    M.angelicUnforgivabilityGround = .irrevocableChoiceCharacter
  postMortemHumanIrrevocabilityAnalogy := M.postMortemHumanIrrevocabilityAnalogy
  satanMurdererTestedChristMission := M.murdererTriedToDivertJesusAndSonDestroysDevilWorks
  sonAppearedToDestroyWorksOfDevil := M.sonAppearedToDestroyWorksOfDevil
  gravestWorkMendaciousSeductionOfMan := M.gravestWorkWasMendaciousSeductionToDisobedience
  satanFiniteCreatureCannotThwartReign := M.satanFiniteCreatureCannotPreventGodReign
  providencePermitsDiabolicalInjuriesForGreaterGood :=
    M.diabolicInjuriesPermittedByProvidenceForGood
  sinPresentAndUnmaskable := M.sinPresentAndUnmaskedInRelationToGodAsOpposition
  sinDefinedOnlyThroughRelationToGod := M.sinDefinedOnlyThroughRelationToGod
  sinIsRejectionAndOppositionToGod := M.sinPresentAndUnmaskedInRelationToGodAsOpposition
  revelationAloneClarifiesOriginSin := M.revelationAloneClarifiesOriginSin
  rejectsReductionistSubstitutes := fun e => ¬ M.sinExplanationHeld (reductionBToA e)
  sinAbusesFreedomGivenForLove := M.sinExplanationHeld .freeAbuseOfLoveCapacity
  passionResurrectionUnlocksFallMeaning :=
    M.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete
  knowChristGraceToKnowAdamSin := M.knowChristGraceSourceToKnowAdamSinSource
  paracleteConvictsByRevealingRedeemer := M.paracleteConvictsByRevealingRedeemer
  originalSinReverseSideOfUniversalSalvation :=
    M.originalSinReverseSideOfUniversalSalvationInChrist
  tamperingWithFallUnderminesChristMystery := M.tamperingWithOriginalSinUnderminesChristMystery
  genesisFigurativeYetHistoricalPrimevalDeed :=
    M.genesisThreeAffirmsPrimevalFaultMarkingAllHistory
  entireHistoryMarkedByFirstParentsFault := M.entireHistoryMarkedByFirstParentsFault
  primordialFriendshipRequiresFreeSubmission := M.primordialFriendshipRequiresFreeSubmission
  treeSignifiesInsurmountableCreaturelyLimits := M.treeSignifiesInsurmountableCreaturelyLimits
  subjectToCreationLawsAndMoralNorms := M.dependentCreatureSubjectToLawsAndMoralNorms
  letTrustInCreatorDieAndDisobeyed := M.primalSinAct.evaluateObjective = .morallyEvil
  allSubsequentSinIsDisobedienceAndDistrust :=
    M.subsequentSinAct.evaluateObjective = .morallyEvil
  preferredSelfOverGodAndOwnTrueGood := M.preferredSelfOverGodAgainstCreatureStatusAndOwnGood
  soughtDeificationWithoutAndAgainstGod := M.destinedForDivinizationSoughtLikenessApartFromGod
  immediateLossOfOriginalHolinessGrace :=
    M.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod
  distortedFearOfJealousGod := M.distortedFearOfJealousGod
  originalJusticeHarmonyShattered := fun ax => M.harmonyLost (harmonyBToA ax)
  universalFloodOfPersonalSinsAcrossHistory :=
    M.universalInundationOfSinThroughHistoryAndExperience
  experienceConfirmsInteriorInclinationToWrong := M.experienceConfirmsInteriorInclinationToWrong
  upsetRelationToEndAndCreatedOrder := M.refusalOfSourceBreaksLastEndAndCosmicOrder
  allImplicatedInAdamDisobedienceAndDeath :=
    M.allImplicatedInAdamSinAndUniversalChristAcquittal
  universalSinContrastedWithChristRighteousness := M.universalSinContrastedWithChristRighteousness
  transmittedSinIsDeathOfSoul := M.transmittedSinIsDeathOfSoul
  infantBaptismForRemissionDespiteNoPersonalSin :=
    M.infantBaptismForRemissionDespiteNoPersonalSin
  humanRaceUnityInAdam := M.humanRaceUnifiedInAdamAndMysteryKnownByRevelation
  adamReceivedHolinessForAllHumanNature := M.transmission.adamReceivedHolinessForAllNature = true
  personalActTransmittedFallenNatureByPropagation :=
    M.personalActTransmittedFallenNatureByPropagation
  transmissionMysteryNotFullyFathomable := M.transmissionMysteryNotFullyFathomable
  properToEachWithoutPersonalFault := M.properToEachWithoutPersonalFault
  natureWoundedAspects := M.natureWoundedAspects
  baptismErasesOriginalSinTurnsToGod := M.baptismErasesOriginalSinTurnsToGod
  consequencesPersistCallingToSpiritualBattle := M.consequencesPersistCallingToSpiritualBattle
  clarifiedAgainstPelagianismAndReformers := M.doctrineHeld .catholicConciliarTeaching
  rejectsHeresy := fun hk => ¬ M.doctrineHeld (heresyBToA hk)
  orangeIIAndTrentDogmaticJudgments := M.orangeIIAndTrentDogmaticJudgments
  devilCaptivityYetHumanFreedomRemains := M.devilCaptivityUnderDeathWhileManRemainsFree
  ignoringWoundedNatureCorruptsSocietyAndMorals :=
    M.ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors
  sinOfWorldDimensions := M.sinOfWorldDimensions
  humanHistoryAsCombatWithEvilPowers := M.humanHistoryAsCombatWithEvilPowers
  struggleWithGraceAchievesInnerIntegrity := M.struggleWithGraceAchievesInnerIntegrity
  godDidNotAbandonAfterFall := M.godCallsFallenManAndHeraldsMessiahBattleAndVictory
  protoevangeliumHeraldsMessiahVictoryOverSerpent :=
    M.godCallsFallenManAndHeraldsMessiahBattleAndVictory
  redemptiveCounterparts := M.redemptiveCounterparts
  christObedienceUntoCrossSuperabundant := M.newAdamObedientUntoCrossAmendsSuperabundantly
  maryPreservedFromOriginalAndPersonalSin := M.maryNewEvePreservedImmaculateAndSinlessByGrace
  evilPermittedToDrawGreaterGood := M.privatio.providenceDrawsGoodFromEvil = true
  superabundantGraceOutweighsLostBlessings := M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
  godDidNotMakeDeathOrDelightInDestruction := M.wis1_13GodDidNotMakeNorDelightInDeath
  setInRectitudeAbusedFreedom := M.gs13_1StateOfRectitudeAndGoalApartFromGod
  transmittedByPropagationNotImitation := M.cpg16TrentPropagationNotImitation
  worldEstablishedAndKeptInBeingByCreatorLove := M.worldEstablishedAndKeptByLove
  freedByCrucifiedAndRisenChristFromSlavery := M.freedByCrucifiedAndRisenChrist

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Every `(M, hBody)` directly satisfies Blind Track B's full `FallAndOriginalSinBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    FallAndOriginalSinBody (toBlindBSystem M hBody) := by
  have hMod := adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody
  have hcan := hBody.contractedAnalogicalPropagation.1
  have hAdamProp : M.transmission.adamReceivedHolinessForAllNature = true := by
    simp only [OriginalSinTransmission.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.1.2
  exact
    { angelFall :=
        { goodCreationAndVictoryLens :=
            ⟨⟨hBody.godInfinitelyGoodAllWorksGood.1,
              hBody.godInfinitelyGoodAllWorksGood.2.1,
              hBody.godInfinitelyGoodAllWorksGood.2.2.1⟩,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.1,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.2.1,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.2.2.1,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.2.2.2.2,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.1,
             hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.1⟩
          angelicGoodOriginAndFreeDefection :=
            ⟨hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.2.2,
             ⟨hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.1,
              hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.2.1⟩,
             hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.1,
             hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.2.2.1,
             hBody.satanCreatedGoodBecameEvilByOwnDoing.1,
             hBody.satanCreatedGoodBecameEvilByOwnDoing.2.1,
             hBody.satanCreatedGoodBecameEvilByOwnDoing.2.2.1⟩
          irrevocableAngelicRebellion :=
            ⟨hBody.angelicRebellionIrrevocable.1,
             hBody.angelicRebellionIrrevocable.2.1⟩
          irrevocabilityNotMercyFailure :=
            ⟨hBody.angelicRebellionIrrevocable.2.2.1,
             hBody.angelicRebellionIrrevocable.2.2.2⟩
          christDestroysDiabolicalWorks :=
            ⟨hBody.christDestroysDevilWorks.1,
             hBody.christDestroysDevilWorks.2.1,
             hBody.christDestroysDevilWorks.2.2⟩
          creaturelyLimitAndProvidencePermission :=
            ⟨hBody.satanFiniteUnderProvidence.2.2.2.1,
             hBody.satanFiniteUnderProvidence.2.2.2.2,
             hBody.satanFiniteUnderProvidence.2.1,
             hBody.satanFiniteUnderProvidence.2.2.1⟩ }
      sinAndFirstFall :=
        { sinRelationToGod :=
            ⟨hBody.sinRelationToGod.1, hBody.sinRelationToGod.2, hBody.sinRelationToGod.1⟩
          revelationAntiReductionism :=
            ⟨hBody.revelationAntiReductionism.1,
             fun e => hBody.revelationAntiReductionism.2.2.1
               (reductionBToA e) (reductionBToA_non_revealed e),
             hBody.revelationAntiReductionism.2.1⟩
          christIlluminatesAdamSin :=
            ⟨hBody.christAndParacleteIlluminateSin.1,
             hBody.christAndParacleteIlluminateSin.2.1,
             hBody.christAndParacleteIlluminateSin.2.2.1⟩
          reverseSideOfUniversalSalvation :=
            ⟨hBody.christAndParacleteIlluminateSin.2.2.2.1,
             hBody.christAndParacleteIlluminateSin.2.2.2.2⟩
          primevalHistoricalDeed := hBody.primevalHistoricalDeed
          creaturelyFreedomMoralLimit :=
            ⟨hBody.creaturelyFreedomAndMoralLimits.2.2.2.1,
             hBody.creaturelyFreedomAndMoralLimits.2.2.2.2.1,
             hBody.creaturelyFreedomAndMoralLimits.2.2.2.2.2,
             hBody.creaturelyFreedomAndMoralLimits.2.2.1⟩
          disobedienceAndDistrust :=
            ⟨hMod.1.1, hMod.1.2.1,
             hBody.disobedienceAndDisorderedSelfPreference.1,
             hBody.disobedienceAndDisorderedSelfPreference.2.1⟩
          disorderedSelfPreference :=
            ⟨hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.2.2.1,
             hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.2.2.2,
             hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.1,
             hBody.disobedienceAndDisorderedSelfPreference.2.2.2.2.2.1⟩
          lossOfOriginalHoliness :=
            ⟨hBody.lossOfHolinessAndShatteredHarmony.1,
             hBody.lossOfHolinessAndShatteredHarmony.2.1⟩
          shatteredPrelapsarianHarmony := fun ax =>
            hBody.lossOfHolinessAndShatteredHarmony.2.2 (harmonyBToA ax)
          universalInundationOfPersonalSin := hBody.universalSinInundation }
      originalSinAndBaptism :=
        { universalAdamChristContrast := hBody.universalAdamChristContrast
          infantBaptismRemissionRule :=
            ⟨hBody.infantBaptismRemissionRule.1,
             hBody.infantBaptismRemissionRule.2.1,
             hBody.infantBaptismRemissionRule.2.2.1,
             hBody.infantBaptismRemissionRule.2.2.2.1,
             hBody.infantBaptismRemissionRule.2.2.2.2.1,
             hBody.infantBaptismRemissionRule.2.2.2.2.2.1,
             hBody.infantBaptismRemissionRule.2.2.2.2.2.2.1⟩
          contractedAnalogicalPropagation :=
            ⟨hBody.contractedAnalogicalPropagation.2.2.2.2.1,
             hAdamProp,
             hBody.contractedAnalogicalPropagation.2.2.2.2.2.1,
             hBody.contractedAnalogicalPropagation.2.2.2.2.2.2,
             hBody.contractedAnalogicalPropagation.1,
             hBody.contractedAnalogicalPropagation.2.1,
             hBody.contractedAnalogicalPropagation.2.2.1,
             hBody.contractedAnalogicalPropagation.2.2.2.1⟩
          woundedNatureAndBaptismalGrace :=
            ⟨hBody.woundedNatureAndBaptismalGrace.1,
             hBody.woundedNatureAndBaptismalGrace.2.2.2.2.1,
             hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.2.2.1,
             hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.2.2.2.1,
             hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.1,
             hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.2.1⟩
          antiPelagianAndAntiTotalDepravity :=
            ⟨hBody.antiPelagianAndAntiTotalDepravity.1,
             fun hk => hBody.antiPelagianAndAntiTotalDepravity.2.1
               (heresyBToA hk) (heresyBToA_non_orthodox hk),
             hBody.antiPelagianAndAntiTotalDepravity.2.2⟩
          captivityYetRemainingFreedom :=
            ⟨hBody.captivityYetRemainingFreedom.2.2.1,
             hBody.captivityYetRemainingFreedom.2.2.2,
             hBody.captivityYetRemainingFreedom.2.1⟩ }
      combatAndPromise :=
        { sinOfTheWorld := hBody.sinOfWorldAndCombat.1
          spiritualBattleWithGrace :=
            ⟨hBody.sinOfWorldAndCombat.2.1,
             hBody.sinOfWorldAndCombat.2.2.1,
             hBody.sinOfWorldAndCombat.2.2.2.2.1,
             hBody.sinOfWorldAndCombat.2.2.2.2.2.1,
             hBody.sinOfWorldAndCombat.2.2.2.2.2.2⟩
          protoevangeliumVictoryHeralded :=
            ⟨hBody.protoevangeliumAndNewAdamEve.1,
             hBody.protoevangeliumAndNewAdamEve.1⟩
          newAdamAndImmaculateNewEve :=
            ⟨hBody.protoevangeliumAndNewAdamEve.2.1,
             hBody.protoevangeliumAndNewAdamEve.2.2.1,
             hBody.protoevangeliumAndNewAdamEve.2.2.2.1,
             hBody.protoevangeliumAndNewAdamEve.2.2.2.2.1,
             hBody.protoevangeliumAndNewAdamEve.2.2.2.2.2⟩
          felixCulpaSuperabundantGrace :=
            ⟨hBody.godInfinitelyGoodAllWorksGood.2.2.2.2.2.2.1,
             hBody.felixCulpaAndSuperabundantGrace.2⟩ } }

/-- Lift Blind Track A's `FallBodyDoctrine` into `CanonicalFallAndOriginalSinModel`. -/
def blindAToCanonical
    (A : FallBodyDoctrine)
    (creationGoodness : CreationGoodness)
    (adamNatureHost immaculateMaryHost : A.sinAndAngels.privatio.Being)
    (spiritualBattleFreedom : HumanFreedom)
    (spiritualBattleIntention : VoluntaryIntention)
    (spiritualBattleAct : MoralAct) :
    CanonicalFallAndOriginalSinModel where
  creator := A.sinAndAngels.creator
  providenceCause := A.sinAndAngels.providenceCause
  creationGoodness := creationGoodness
  privatio := A.sinAndAngels.privatio
  humanNature := A.originalSin.transmission.humanNature
  transmission := A.originalSin.transmission
  infantBaptismConfig := A.originalSin.infantBaptismConfig
  originalGrace := A.combatAndHope.graceCombatCooperation.grace
  baptizedLife := A.originalSin.baptizedLife
  sinFreedom := A.sinAndAngels.sinFreedom
  preFallFreedom := A.primalFall.preFallFreedom
  firstSinFreedom := A.primalFall.preFallFreedom
  postFallFreedom := A.originalSin.postFallFreedom
  spiritualBattleFreedom := spiritualBattleFreedom
  firstSinDisorderedIntention := A.primalFall.primalSinAct.intention.voluntary
  primalSinAct := A.primalFall.primalSinAct
  subsequentSinAct := A.primalFall.subsequentSinAct
  spiritualBattleIntention := spiritualBattleIntention
  spiritualBattleAct := spiritualBattleAct
  graceCombatCooperation := A.combatAndHope.graceCombatCooperation
  faithfulAngelHost := A.sinAndAngels.faithfulAngelHost
  satanHost := A.sinAndAngels.satanHost
  adamNatureHost := adamNatureHost
  immaculateMaryHost := immaculateMaryHost
  sufferingAndMoralEvilExperience := A.sinAndAngels.privatio.evilOrigin = .privationOfDueGood
  evilOriginResolvedOnlyInLivingGod :=
    A.sinAndAngels.revelationManifestsSinExtentAndGraceSuperabundance = true
  revelationManifestsSinExtentAndGraceSuperabundance :=
    A.sinAndAngels.revelationManifestsSinExtentAndGraceSuperabundance = true
  faithFixesEyesOnConqueror :=
    A.sinAndAngels.revelationManifestsSinExtentAndGraceSuperabundance = true
  demonEnvyAndOtherDemonsExistInFallenHost :=
    A.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true
  seductiveVoiceBehindFirstDisobedience :=
    A.sinAndAngels.demonEnvyAndOtherDemonsExistInFallenHost = true
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign :=
    A.sinAndAngels.angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign = true
  tempterEchoesRebellionWithFalseAutonomyAndLies :=
    A.sinAndAngels.tempterEchoesRebellionWithFalseAutonomyAndLies = true
  angelicUnforgivabilityGround := A.sinAndAngels.angelicUnforgivabilityGround
  postMortemHumanIrrevocabilityAnalogy :=
    A.sinAndAngels.angelicUnforgivabilityGround = .irrevocableChoiceCharacter
  murdererTriedToDivertJesusAndSonDestroysDevilWorks :=
    A.sinAndAngels.murdererTriedToDivertJesusAndSonDestroysDevilWorks = true
  sonAppearedToDestroyWorksOfDevil :=
    A.sinAndAngels.murdererTriedToDivertJesusAndSonDestroysDevilWorks = true
  gravestWorkWasMendaciousSeductionToDisobedience :=
    A.sinAndAngels.gravestWorkWasMendaciousSeductionToDisobedience = true
  satanFiniteCreatureCannotPreventGodReign :=
    A.sinAndAngels.providenceCause.movesWithoutViolatingFreedom = true
  diabolicInjuriesPermittedByProvidenceForGood :=
    A.sinAndAngels.diabolicInjuriesPermittedByProvidenceForGood = true
  sinPresentAndUnmaskedInRelationToGodAsOpposition :=
    A.sinAndAngels.sinPresentAndUnmaskedInRelationToGodAsOpposition = true
  sinDefinedOnlyThroughRelationToGod :=
    A.sinAndAngels.sinPresentAndUnmaskedInRelationToGodAsOpposition = true
  revelationAloneClarifiesOriginSin :=
    A.sinAndAngels.sinExplanationHeld .freeAbuseOfLoveCapacity
  sinExplanationHeld := A.sinAndAngels.sinExplanationHeld
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete :=
    A.sinAndAngels.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete = true
  knowChristGraceSourceToKnowAdamSinSource :=
    A.sinAndAngels.knowChristGraceSourceToKnowAdamSinSource = true
  paracleteConvictsByRevealingRedeemer :=
    A.sinAndAngels.ultimateMeaningRevealedInChristDeathResurrectionAndParaclete = true
  originalSinReverseSideOfUniversalSalvationInChrist :=
    A.sinAndAngels.originalSinReverseSideOfUniversalSalvationInChrist = true
  tamperingWithOriginalSinUnderminesChristMystery :=
    A.sinAndAngels.tamperingWithOriginalSinUnderminesChristMystery = true
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory :=
    A.sinAndAngels.genesisThreeAffirmsPrimevalFaultMarkingAllHistory = true
  entireHistoryMarkedByFirstParentsFault :=
    A.sinAndAngels.genesisThreeAffirmsPrimevalFaultMarkingAllHistory = true
  primordialFriendshipRequiresFreeSubmission :=
    A.primalFall.dependentCreatureSubjectToLawsAndMoralNorms = true
  treeSignifiesInsurmountableCreaturelyLimits :=
    A.primalFall.dependentCreatureSubjectToLawsAndMoralNorms = true
  dependentCreatureSubjectToLawsAndMoralNorms :=
    A.primalFall.dependentCreatureSubjectToLawsAndMoralNorms = true
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood :=
    A.primalFall.preferredSelfOverGodAgainstCreatureStatusAndOwnGood = true
  destinedForDivinizationSoughtLikenessApartFromGod :=
    A.primalFall.destinedForDivinizationSoughtLikenessApartFromGod = true
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod :=
    A.primalFall.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod = true
  distortedFearOfJealousGod :=
    A.primalFall.immediatelyLostOriginalHolinessGraceAndFearedDistortedGod = true
  harmonyLost := A.primalFall.harmonyLost
  universalInundationOfSinThroughHistoryAndExperience :=
    A.primalFall.universalInundationOfSinThroughHistoryAndExperience = true
  experienceConfirmsInteriorInclinationToWrong :=
    A.primalFall.universalInundationOfSinThroughHistoryAndExperience = true
  refusalOfSourceBreaksLastEndAndCosmicOrder :=
    A.primalFall.refusalOfSourceBreaksLastEndAndCosmicOrder = true
  allImplicatedInAdamSinAndUniversalChristAcquittal :=
    A.originalSin.allImplicatedInAdamSinAndUniversalChristAcquittal = true
  universalSinContrastedWithChristRighteousness :=
    A.originalSin.allImplicatedInAdamSinAndUniversalChristAcquittal = true
  transmittedSinIsDeathOfSoul :=
    A.originalSin.infantBaptismConfig.sacrament = .baptism
  infantBaptismForRemissionDespiteNoPersonalSin :=
    A.originalSin.infantBaptismConfig.isFruitful = true
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation :=
    A.originalSin.humanRaceUnifiedInAdamAndMysteryKnownByRevelation = true
  personalActTransmittedFallenNatureByPropagation :=
    A.originalSin.transmission.transmittedByPropagation = true
  transmissionMysteryNotFullyFathomable :=
    A.originalSin.humanRaceUnifiedInAdamAndMysteryKnownByRevelation = true
  properToEachWithoutPersonalFault :=
    A.originalSin.transmission.deprivedOfOriginalHolinessAndJustice = true
  natureWoundedAspects := fun _ =>
    A.originalSin.subjectToIgnoranceSufferingDeathAndConcupiscence = true
  baptismErasesOriginalSinTurnsToGod := A.originalSin.baptizedLife.isActive = true
  consequencesPersistCallingToSpiritualBattle :=
    A.originalSin.subjectToIgnoranceSufferingDeathAndConcupiscence = true
  concupiscenceDistinctFromInheritedSin :=
    A.originalSin.concupiscenceDistinctFromInheritedSin = true
  doctrineHeld := A.originalSin.doctrineHeld
  orangeIIAndTrentDogmaticJudgments :=
    A.originalSin.doctrineHeld .catholicConciliarTeaching
  devilCaptivityUnderDeathWhileManRemainsFree :=
    A.originalSin.postFallFreedom.isAuthenticExercise = true
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors :=
    A.originalSin.ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors = true
  sinOfWorldDimensions := fun _ =>
    A.combatAndHope.sinOfWorldAndNegativeSocialStructuresFromSins = true
  humanHistoryAsCombatWithEvilPowers :=
    A.combatAndHope.graceCombatCooperation.isAuthenticMerit = true
  struggleWithGraceAchievesInnerIntegrity :=
    A.combatAndHope.graceCombatCooperation.isAuthenticMerit = true
  godCallsFallenManAndHeraldsMessiahBattleAndVictory :=
    A.combatAndHope.godCallsFallenManAndHeraldsMessiahBattleAndVictory = true
  redemptiveCounterparts := fun c =>
    match c with
    | .newAdamChristObedient => A.combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true
    | .newEveMaryPreserved => A.combatAndHope.maryNewEvePreservedImmaculateAndSinlessByGrace = true
  newAdamObedientUntoCrossAmendsSuperabundantly :=
    A.combatAndHope.newAdamObedientUntoCrossAmendsSuperabundantly = true
  maryNewEvePreservedImmaculateAndSinlessByGrace :=
    A.combatAndHope.maryNewEvePreservedImmaculateAndSinlessByGrace = true
  leoGreaterBlessingsThanDemonEnvyTookAway :=
    A.combatAndHope.leoGreaterBlessingsThanDemonEnvyTookAway = true
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased :=
    A.combatAndHope.aquinasAndPaulGraceSuperaboundedWhereSinIncreased = true
  wis1_13GodDidNotMakeNorDelightInDeath := A.wisdom1_13GodDidNotMakeNorDelightInDeath
  demonsTryToAssociateHumanityInRevolt := A.demonsTryToAssociateHumanityInOwnRevolt
  gs13_1StateOfRectitudeAndGoalApartFromGod := A.gs13_1StateOfRectitudeAndGoalApartFromGod
  cpg16TrentPropagationNotImitation := A.cpg16TrentPropagationNotImitationFormula
  christVictoryBlessingsExceedSinLoss := A.christVictoryBlessingsExceedWhatSinTook
  worldEstablishedAndKeptByLove := A.gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory
  freedByCrucifiedAndRisenChrist := A.gs2_2EstablishedKeptByLoveAndFreedByPaschalVictory

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Blind Track A lifts cleanly into `CanonicalFallAndOriginalSinBody` when paired with
Track B's explicit Kernel enrichments (`CreationGoodness`, `adamNatureHost`,
`immaculateMaryHost`, `sustainsInBeing`, disordered intention, and combat act).
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (A : FallBodyDoctrine)
    (creationGoodness : CreationGoodness)
    (adamNatureHost immaculateMaryHost : A.sinAndAngels.privatio.Being)
    (spiritualBattleFreedom : HumanFreedom)
    (spiritualBattleIntention : VoluntaryIntention)
    (spiritualBattleAct : MoralAct)
    (hCG : creationGoodness.isCanonical = true)
    (hSust : A.sinAndAngels.providenceCause.sustainsInBeing = true)
    (hIntBad : A.primalFall.primalSinAct.intention.voluntary.allEndsGood = false)
    (hHosts :
      A.sinAndAngels.privatio.isCreatedSubstance adamNatureHost ∧
      A.sinAndAngels.privatio.suffersPrivation adamNatureHost ∧
      A.sinAndAngels.privatio.isCreatedSubstance immaculateMaryHost ∧
      A.sinAndAngels.privatio.possessesDuePerfection immaculateMaryHost)
    (hGrace : A.combatAndHope.graceCombatCooperation.grace.sanctifyingGrace = true ∧
              A.combatAndHope.graceCombatCooperation.grace.gratuitouslyGiven = true)
    (hBattle :
      spiritualBattleFreedom.isAuthenticExercise = true ∧
      spiritualBattleAct.isDeliberate = true ∧
      spiritualBattleIntention.allEndsGood = true ∧
      spiritualBattleAct.evaluateObjective = .morallyGood) :
    CanonicalFallAndOriginalSinBody
      (blindAToCanonical A creationGoodness adamNatureHost immaculateMaryHost
        spiritualBattleFreedom spiritualBattleIntention spiritualBattleAct) := by
  have hsf := A.sinAndAngelsFlagsHold
  have hpf := A.primalFallFlagsHold
  have hof := A.originalSinFlagsHold
  have hcf := A.combatAndHopeFlagsHold
  have hg := A.sinAndAngels.godInfinitelyGoodAllWorksGood
  have hsat := A.sinAndAngels.satanCreatedGoodBecameEvilByOwnDoing
  have hinf := A.originalSin.inheritedSoulDeathBeforePersonalActRequiresInfantBaptism
  have hpr := A.originalSin.properToEachNotPersonalFaultAndNatureWoundedNotCorrupted
  have hbap := A.originalSin.baptismImpartsChristGraceTurnsToGodYetConsequencesPersist
  exact
    { godInfinitelyGoodAllWorksGood :=
        ⟨hg.1, hg.2.1, hg.2.2.1, hCG, hg.2.2.2.1, hg.2.2.2.2,
         A.sinAndAngels.mysteryOfLawlessnessClarifiedByChristConqueror,
         hg.2.2.2.1, hsf.1, hsf.1, hsf.1⟩
      satanCreatedGoodBecameEvilByOwnDoing :=
        ⟨hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2.1, hsat.2.2.2.2,
         hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.1⟩
      angelicRebellionIrrevocable :=
        ⟨hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.1,
         A.sinAndAngels.unforgivableByIrrevocableChoiceNotMercyDefect,
         A.sinAndAngels.unforgivableByIrrevocableChoiceNotMercyDefect⟩
      christDestroysDevilWorks :=
        ⟨hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1,
         hsf.2.2.2.2.2.2.2.2.2.2.2.1⟩
      satanFiniteUnderProvidence :=
        ⟨A.sinAndAngels.satanFiniteCreatureCannotPreventGodReign.1, hSust,
         A.sinAndAngels.satanFiniteCreatureCannotPreventGodReign.2,
         A.sinAndAngels.satanFiniteCreatureCannotPreventGodReign.2,
         hsf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      sinRelationToGod := ⟨hsf.2.1, hsf.2.1⟩
      revelationAntiReductionism :=
        ⟨A.sinAndAngels.revelationClarifiesSinAsAbuseOfLoveFreedom.1,
         A.sinAndAngels.revelationClarifiesSinAsAbuseOfLoveFreedom.1,
         A.sinAndAngels.rejectsFourNaturalisticReductions,
         A.sinAndAngels.revelationClarifiesSinAsAbuseOfLoveFreedom.2⟩
      christAndParacleteIlluminateSin :=
        ⟨hsf.2.2.1, hsf.2.2.2.1, hsf.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1⟩
      primevalHistoricalDeed := ⟨hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.1⟩
      creaturelyFreedomAndMoralLimits :=
        ⟨A.primalFall.imagoDeiFriendshipInFreeSubmissionToLimits.1,
         A.primalFall.imagoDeiFriendshipInFreeSubmissionToLimits.2,
         A.primalFall.imagoDeiFriendshipInFreeSubmissionToLimits.1,
         hpf.1, hpf.1, hpf.1⟩
      disobedienceAndDisorderedSelfPreference :=
        ⟨A.primalFall.primalSinIsDisobedientAbuseOfFreedomAndDistrust.1,
         A.primalFall.primalSinIsDisobedientAbuseOfFreedomAndDistrust.2,
         A.primalFall.allSubsequentSinSharesDisobedienceAndDistrust.1,
         A.primalFall.allSubsequentSinSharesDisobedienceAndDistrust.2,
         hIntBad, rfl, hpf.2.1, hpf.2.2.1⟩
      lossOfHolinessAndShatteredHarmony :=
        ⟨hpf.2.2.2.1, hpf.2.2.2.1, A.primalFall.fourfoldOriginalHarmonyShattered⟩
      universalSinInundation := ⟨hpf.2.2.2.2.1, hpf.2.2.2.2.1, hpf.2.2.2.2.2⟩
      universalAdamChristContrast := ⟨hof.1, hof.1⟩
      infantBaptismRemissionRule :=
        ⟨hinf.1, hinf.2.2.2.1, hinf.1, hinf.2.1, hinf.2.2.1, hinf.2.2.2.1,
         hinf.2.2.2.2.1, hinf.2.2.2.2.2⟩
      contractedAnalogicalPropagation :=
        ⟨A.originalSin.canonicalTransmissionByPropagationAsContractedState, rfl,
         hHosts.1, hHosts.2.1, hof.2.1,
         (originalSin_distinct_from_personal_sin A.originalSin.transmission
           A.originalSin.canonicalTransmissionByPropagationAsContractedState).2.2.2,
         hof.2.1⟩
      woundedNatureAndBaptismalGrace :=
        ⟨hpr.1, hpr.1, hpr.2.1, hpr.2.2, fun _ => hof.2.2.1,
         hbap.1, hbap.2, hGrace.1, hGrace.2, hbap.1, hof.2.2.1, hof.2.2.2.1⟩
      antiPelagianAndAntiTotalDepravity :=
        ⟨A.originalSin.acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors.1,
         A.originalSin.acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors.2,
         A.originalSin.acceptsConciliarDoctrineAndRejectsPelagianAndReformationErrors.1⟩
      captivityYetRemainingFreedom :=
        ⟨A.originalSin.devilCaptivityUnderDeathWhileManRemainsFree,
         hBattle.1, A.originalSin.devilCaptivityUnderDeathWhileManRemainsFree, hof.2.2.2.2⟩
      sinOfWorldAndCombat :=
        ⟨fun _ => hcf.1,
         A.combatAndHope.historyIsCombatRequiringCostlyGraceAidedIntegrity,
         A.combatAndHope.historyIsCombatRequiringCostlyGraceAidedIntegrity,
         A.combatAndHope.historyIsCombatRequiringCostlyGraceAidedIntegrity,
         hBattle.2.1, hBattle.2.2.1, hBattle.2.2.2⟩
      protoevangeliumAndNewAdamEve :=
        ⟨hcf.2.1,
         fun c => match c with
           | .newAdamChristObedient => hcf.2.2.1
           | .newEveMaryPreserved => hcf.2.2.2.1,
         hcf.2.2.1, hcf.2.2.2.1, hHosts.2.2.1, hHosts.2.2.2⟩
      felixCulpaAndSuperabundantGrace := ⟨hcf.2.2.2.2.1, hcf.2.2.2.2.2⟩ }

/-- Lift Blind Track B's `FallAndOriginalSinSystem` into `CanonicalFallAndOriginalSinModel`. -/
def blindBToCanonical
    (S : FallAndOriginalSinSystem)
    (sinFreedom preFallFreedom postFallFreedom : HumanFreedom)
    (subsequentSinAct : MoralAct)
    (baptizedLife : SupernaturalLife)
    (graceCombatCooperation : GraceFreeWillCooperation) :
    CanonicalFallAndOriginalSinModel where
  creator := S.creationGoodness.primaryCause.creator
  providenceCause := S.primaryCause
  creationGoodness := S.creationGoodness
  privatio := S.privatio
  humanNature := S.humanNature
  transmission := S.originalSin
  infantBaptismConfig := S.infantBaptismConfig
  originalGrace := S.graceGift
  baptizedLife := baptizedLife
  sinFreedom := sinFreedom
  preFallFreedom := preFallFreedom
  firstSinFreedom := S.firstSinFreedom
  postFallFreedom := postFallFreedom
  spiritualBattleFreedom := S.spiritualBattleFreedom
  firstSinDisorderedIntention := S.firstSinDisorderedIntention
  primalSinAct := S.firstSinAct
  subsequentSinAct := subsequentSinAct
  spiritualBattleIntention := S.spiritualBattleIntention
  spiritualBattleAct := S.spiritualBattleAct
  graceCombatCooperation := graceCombatCooperation
  faithfulAngelHost := S.goodAngelEntity
  satanHost := S.fallenDemonEntity
  adamNatureHost := S.adamNatureHost
  immaculateMaryHost := S.immaculateMaryHost
  sufferingAndMoralEvilExperience := S.sufferingAndMoralEvilExperience
  evilOriginResolvedOnlyInLivingGod := S.evilOriginResolvedOnlyInLivingGod
  revelationManifestsSinExtentAndGraceSuperabundance := S.christLoveRevealsEvilAndSuperabundantGrace
  faithFixesEyesOnConqueror := S.faithFixesEyesOnConqueror
  demonEnvyAndOtherDemonsExistInFallenHost := S.satanCreatedNaturallyGoodBecameEvilFreely
  seductiveVoiceBehindFirstDisobedience := S.seductiveVoiceBehindFirstDisobedience
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign := S.angelicFallRadicalIrrevocableRejection
  tempterEchoesRebellionWithFalseAutonomyAndLies := S.tempterLiarAndFatherOfLies
  angelicUnforgivabilityGround := .irrevocableChoiceCharacter
  postMortemHumanIrrevocabilityAnalogy := S.postMortemHumanIrrevocabilityAnalogy
  murdererTriedToDivertJesusAndSonDestroysDevilWorks := S.satanMurdererTestedChristMission
  sonAppearedToDestroyWorksOfDevil := S.sonAppearedToDestroyWorksOfDevil
  gravestWorkWasMendaciousSeductionToDisobedience := S.gravestWorkMendaciousSeductionOfMan
  satanFiniteCreatureCannotPreventGodReign := S.satanFiniteCreatureCannotThwartReign
  diabolicInjuriesPermittedByProvidenceForGood := S.providencePermitsDiabolicalInjuriesForGreaterGood
  sinPresentAndUnmaskedInRelationToGodAsOpposition :=
    S.sinPresentAndUnmaskable ∧ S.sinIsRejectionAndOppositionToGod
  sinDefinedOnlyThroughRelationToGod := S.sinDefinedOnlyThroughRelationToGod
  revelationAloneClarifiesOriginSin := S.revelationAloneClarifiesOriginSin
  sinExplanationHeld := fun k =>
    match k with
    | .freeAbuseOfLoveCapacity => S.sinAbusesFreedomGivenForLove
    | .developmentalFlaw => ¬ S.rejectsReductionistSubstitutes .developmentalDefect
    | .psychologicalWeakness => ¬ S.rejectsReductionistSubstitutes .psychologicalFrailty
    | .mereCognitiveMistake => ¬ S.rejectsReductionistSubstitutes .mereCognitiveMistake
    | .inadequateSocialStructure => ¬ S.rejectsReductionistSubstitutes .faultySocialStructureOnly
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete :=
    S.passionResurrectionUnlocksFallMeaning
  knowChristGraceSourceToKnowAdamSinSource := S.knowChristGraceToKnowAdamSin
  paracleteConvictsByRevealingRedeemer := S.paracleteConvictsByRevealingRedeemer
  originalSinReverseSideOfUniversalSalvationInChrist :=
    S.originalSinReverseSideOfUniversalSalvation
  tamperingWithOriginalSinUnderminesChristMystery := S.tamperingWithFallUnderminesChristMystery
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory := S.genesisFigurativeYetHistoricalPrimevalDeed
  entireHistoryMarkedByFirstParentsFault := S.entireHistoryMarkedByFirstParentsFault
  primordialFriendshipRequiresFreeSubmission := S.primordialFriendshipRequiresFreeSubmission
  treeSignifiesInsurmountableCreaturelyLimits := S.treeSignifiesInsurmountableCreaturelyLimits
  dependentCreatureSubjectToLawsAndMoralNorms := S.subjectToCreationLawsAndMoralNorms
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood := S.preferredSelfOverGodAndOwnTrueGood
  destinedForDivinizationSoughtLikenessApartFromGod := S.soughtDeificationWithoutAndAgainstGod
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod :=
    S.immediateLossOfOriginalHolinessGrace
  distortedFearOfJealousGod := S.distortedFearOfJealousGod
  harmonyLost := fun h => S.originalJusticeHarmonyShattered (harmonyAToB h)
  universalInundationOfSinThroughHistoryAndExperience :=
    S.universalFloodOfPersonalSinsAcrossHistory
  experienceConfirmsInteriorInclinationToWrong := S.experienceConfirmsInteriorInclinationToWrong
  refusalOfSourceBreaksLastEndAndCosmicOrder := S.upsetRelationToEndAndCreatedOrder
  allImplicatedInAdamSinAndUniversalChristAcquittal :=
    S.allImplicatedInAdamDisobedienceAndDeath
  universalSinContrastedWithChristRighteousness := S.universalSinContrastedWithChristRighteousness
  transmittedSinIsDeathOfSoul := S.transmittedSinIsDeathOfSoul
  infantBaptismForRemissionDespiteNoPersonalSin :=
    S.infantBaptismForRemissionDespiteNoPersonalSin
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation := S.humanRaceUnityInAdam
  personalActTransmittedFallenNatureByPropagation :=
    S.personalActTransmittedFallenNatureByPropagation
  transmissionMysteryNotFullyFathomable := S.transmissionMysteryNotFullyFathomable
  properToEachWithoutPersonalFault := S.properToEachWithoutPersonalFault
  natureWoundedAspects := S.natureWoundedAspects
  baptismErasesOriginalSinTurnsToGod := S.baptismErasesOriginalSinTurnsToGod
  consequencesPersistCallingToSpiritualBattle := S.consequencesPersistCallingToSpiritualBattle
  concupiscenceDistinctFromInheritedSin :=
    S.originalSin.deprivedOfOriginalHolinessAndJustice = true
  doctrineHeld := fun d =>
    match d with
    | .catholicConciliarTeaching => S.clarifiedAgainstPelagianismAndReformers
    | .pelagianNaturalAutonomy => ¬ S.rejectsHeresy .pelagianSelfSufficiency
    | .reformationalTotalDepravity => ¬ S.rejectsHeresy .totalDepravityDestruction
  orangeIIAndTrentDogmaticJudgments := S.orangeIIAndTrentDogmaticJudgments
  devilCaptivityUnderDeathWhileManRemainsFree := S.devilCaptivityYetHumanFreedomRemains
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors :=
    S.ignoringWoundedNatureCorruptsSocietyAndMorals
  sinOfWorldDimensions := S.sinOfWorldDimensions
  humanHistoryAsCombatWithEvilPowers := S.humanHistoryAsCombatWithEvilPowers
  struggleWithGraceAchievesInnerIntegrity := S.struggleWithGraceAchievesInnerIntegrity
  godCallsFallenManAndHeraldsMessiahBattleAndVictory :=
    S.godDidNotAbandonAfterFall ∧ S.protoevangeliumHeraldsMessiahVictoryOverSerpent
  redemptiveCounterparts := S.redemptiveCounterparts
  newAdamObedientUntoCrossAmendsSuperabundantly := S.christObedienceUntoCrossSuperabundant
  maryNewEvePreservedImmaculateAndSinlessByGrace := S.maryPreservedFromOriginalAndPersonalSin
  leoGreaterBlessingsThanDemonEnvyTookAway := S.superabundantGraceOutweighsLostBlessings
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased := S.superabundantGraceOutweighsLostBlessings
  wis1_13GodDidNotMakeNorDelightInDeath := S.godDidNotMakeDeathOrDelightInDestruction
  demonsTryToAssociateHumanityInRevolt := False
  gs13_1StateOfRectitudeAndGoalApartFromGod := S.setInRectitudeAbusedFreedom
  cpg16TrentPropagationNotImitation := S.transmittedByPropagationNotImitation
  christVictoryBlessingsExceedSinLoss := False
  worldEstablishedAndKeptByLove := S.worldEstablishedAndKeptInBeingByCreatorLove
  freedByCrucifiedAndRisenChrist := S.freedByCrucifiedAndRisenChristFromSlavery

/--
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
Blind Track B (`FallAndOriginalSinBody S`) lifts to `CanonicalFallAndOriginalSinBody`
when paired with Track A's explicit `sinFreedom`, `preFallFreedom`, `postFallFreedom`,
`subsequentSinAct`, `baptizedLife`, `graceCombatCooperation`, and `primaryCause.creator` alignment.
-/
theorem blindB_withActsAndLife_implies_canonicalBody
    (S : FallAndOriginalSinSystem) (hB : FallAndOriginalSinBody S)
    (sinFreedom preFallFreedom postFallFreedom : HumanFreedom)
    (subsequentSinAct : MoralAct)
    (baptizedLife : SupernaturalLife)
    (graceCombatCooperation : GraceFreeWillCooperation)
    (hProvCreator : S.primaryCause.creator = S.creationGoodness.primaryCause.creator)
    (hFreedoms :
      sinFreedom.isAuthenticExercise = true ∧
      preFallFreedom.isAuthenticExercise = true ∧
      preFallFreedom.cooperatingWithGrace = true ∧
      postFallFreedom.isAuthenticExercise = true)
    (hSubAct :
      subsequentSinAct.isDeliberate = true ∧
      subsequentSinAct.object.isIntrinsicallyDisordered = true)
    (hLife :
      baptizedLife.isActive = true ∧
      baptizedLife.adoptedFilialStatus = true ∧
      graceCombatCooperation.isAuthenticMerit = true)
    (hCreatorEternal : S.creationGoodness.primaryCause.creator.isEternal = true) :
    CanonicalFallAndOriginalSinBody
      (blindBToCanonical S sinFreedom preFallFreedom postFallFreedom
        subsequentSinAct baptizedLife graceCombatCooperation) := by
  have hcg' := hB.angelFall.goodCreationAndVictoryLens.2.2.2.2.2.1
  simp only [CreationGoodness.isCanonical, Bool.and_eq_true] at hcg'
  have hGood := originalSin_privation_preserves_nature_goodness S.originalSin
    hB.originalSinAndBaptism.contractedAnalogicalPropagation.2.2.2.2.1
  have hObst : S.infantBaptismConfig.recipient.freeOfMoralObstacle = true := by
    have hfr := hB.originalSinAndBaptism.infantBaptismRemissionRule.2.2.2.2.2.1
    simp only [SacramentalConfig.isFruitful, Bool.and_eq_true] at hfr
    exact hfr.1.2
  have hAng := hB.angelFall.angelicGoodOriginAndFreeDefection
  have hSin := hB.sinAndFirstFall
  have hOrig := hB.originalSinAndBaptism
  have hCom := hB.combatAndPromise
  exact
    { godInfinitelyGoodAllWorksGood :=
        ⟨hcg'.1.1.1.1.1.2, hcg'.1.1.1.1.2, hCreatorEternal,
         hB.angelFall.goodCreationAndVictoryLens.2.2.2.2.2.1,
         S.privatio.originIsPrivationOnly, S.privatio.godNeverAuthorsMoralEvil,
         hB.angelFall.goodCreationAndVictoryLens.2.2.2.2.2.2,
         hB.angelFall.goodCreationAndVictoryLens.2.1,
         hB.angelFall.goodCreationAndVictoryLens.2.2.1,
         hB.angelFall.goodCreationAndVictoryLens.2.2.2.1,
         hB.angelFall.goodCreationAndVictoryLens.2.2.2.2.1⟩
      satanCreatedGoodBecameEvilByOwnDoing :=
        ⟨hAng.2.2.2.2.1, hAng.2.2.2.2.2.1, hAng.2.2.2.2.2.2,
         hAng.2.2.1, hAng.2.2.2.1, hAng.2.1, hAng.1⟩
      angelicRebellionIrrevocable :=
        ⟨hB.angelFall.irrevocableAngelicRebellion.1,
         hB.angelFall.irrevocableAngelicRebellion.2,
         rfl, hB.angelFall.irrevocabilityNotMercyFailure.2⟩
      christDestroysDevilWorks := hB.angelFall.christDestroysDiabolicalWorks
      satanFiniteUnderProvidence :=
        ⟨hProvCreator,
         hB.angelFall.creaturelyLimitAndProvidencePermission.2.2.1,
         hB.angelFall.creaturelyLimitAndProvidencePermission.2.2.2,
         hB.angelFall.creaturelyLimitAndProvidencePermission.1,
         hB.angelFall.creaturelyLimitAndProvidencePermission.2.1⟩
      sinRelationToGod :=
        ⟨⟨hSin.sinRelationToGod.1, hSin.sinRelationToGod.2.2⟩,
         hSin.sinRelationToGod.2.1⟩
      revelationAntiReductionism :=
        ⟨hSin.revelationAntiReductionism.1,
         hSin.revelationAntiReductionism.2.2,
         (fun (k : SinExplanationKind) hnr hd => by
           cases k with
           | developmentalFlaw => exact hd (hSin.revelationAntiReductionism.2.1 .developmentalDefect)
           | psychologicalWeakness => exact hd (hSin.revelationAntiReductionism.2.1 .psychologicalFrailty)
           | mereCognitiveMistake => exact hd (hSin.revelationAntiReductionism.2.1 .mereCognitiveMistake)
           | inadequateSocialStructure => exact hd (hSin.revelationAntiReductionism.2.1 .faultySocialStructureOnly)
           | freeAbuseOfLoveCapacity => cases hnr),
         hFreedoms.1⟩
      christAndParacleteIlluminateSin :=
        ⟨hSin.christIlluminatesAdamSin.1, hSin.christIlluminatesAdamSin.2.1,
         hSin.christIlluminatesAdamSin.2.2, hSin.reverseSideOfUniversalSalvation.1,
         hSin.reverseSideOfUniversalSalvation.2⟩
      primevalHistoricalDeed := hSin.primevalHistoricalDeed
      creaturelyFreedomAndMoralLimits :=
        ⟨hFreedoms.2.1, hFreedoms.2.2.1,
         hSin.creaturelyFreedomMoralLimit.2.2.2,
         hSin.creaturelyFreedomMoralLimit.1,
         hSin.creaturelyFreedomMoralLimit.2.1,
         hSin.creaturelyFreedomMoralLimit.2.2.1⟩
      disobedienceAndDisorderedSelfPreference :=
        ⟨hSin.disobedienceAndDistrust.2.2.1, hSin.disobedienceAndDistrust.2.2.2,
         hSubAct.1, hSubAct.2,
         hSin.disorderedSelfPreference.2.2.1, hSin.disorderedSelfPreference.2.2.2,
         hSin.disorderedSelfPreference.1, hSin.disorderedSelfPreference.2.1⟩
      lossOfHolinessAndShatteredHarmony :=
        ⟨hSin.lossOfOriginalHoliness.1, hSin.lossOfOriginalHoliness.2,
         fun h => hSin.shatteredPrelapsarianHarmony (harmonyAToB h)⟩
      universalSinInundation := hSin.universalInundationOfPersonalSin
      universalAdamChristContrast := hOrig.universalAdamChristContrast
      infantBaptismRemissionRule :=
        ⟨hOrig.infantBaptismRemissionRule.1, hOrig.infantBaptismRemissionRule.2.1,
         hOrig.infantBaptismRemissionRule.2.2.1, hOrig.infantBaptismRemissionRule.2.2.2.1,
         hOrig.infantBaptismRemissionRule.2.2.2.2.1, hOrig.infantBaptismRemissionRule.2.2.2.2.2.1,
         hOrig.infantBaptismRemissionRule.2.2.2.2.2.2, hObst⟩
      contractedAnalogicalPropagation :=
        ⟨hOrig.contractedAnalogicalPropagation.2.2.2.2.1,
         hOrig.contractedAnalogicalPropagation.2.2.2.2.2.1,
         hOrig.contractedAnalogicalPropagation.2.2.2.2.2.2.1,
         hOrig.contractedAnalogicalPropagation.2.2.2.2.2.2.2,
         hOrig.contractedAnalogicalPropagation.1,
         hOrig.contractedAnalogicalPropagation.2.2.1,
         hOrig.contractedAnalogicalPropagation.2.2.2.1⟩
      woundedNatureAndBaptismalGrace :=
        ⟨hOrig.woundedNatureAndBaptismalGrace.1,
         hGood.1, hGood.2.1, hGood.2.2.1,
         hOrig.woundedNatureAndBaptismalGrace.2.1,
         hLife.1, hLife.2.1,
         hOrig.woundedNatureAndBaptismalGrace.2.2.2.2.1,
         hOrig.woundedNatureAndBaptismalGrace.2.2.2.2.2,
         hOrig.woundedNatureAndBaptismalGrace.2.2.1,
         hOrig.woundedNatureAndBaptismalGrace.2.2.2.1,
         hGood.1⟩
      antiPelagianAndAntiTotalDepravity :=
        ⟨hOrig.antiPelagianAndAntiTotalDepravity.1,
         fun d hno hd => by
           cases d with
           | catholicConciliarTeaching => cases hno
           | pelagianNaturalAutonomy => exact hd (hOrig.antiPelagianAndAntiTotalDepravity.2.1 .pelagianSelfSufficiency)
           | reformationalTotalDepravity => exact hd (hOrig.antiPelagianAndAntiTotalDepravity.2.1 .totalDepravityDestruction),
         hOrig.antiPelagianAndAntiTotalDepravity.2.2⟩
      captivityYetRemainingFreedom :=
        ⟨hFreedoms.2.2.2, hOrig.captivityYetRemainingFreedom.2.2,
         hOrig.captivityYetRemainingFreedom.1, hOrig.captivityYetRemainingFreedom.2.1⟩
      sinOfWorldAndCombat :=
        ⟨hCom.sinOfTheWorld,
         hCom.spiritualBattleWithGrace.1,
         hCom.spiritualBattleWithGrace.2.1,
         hLife.2.2,
         hCom.spiritualBattleWithGrace.2.2.1,
         hCom.spiritualBattleWithGrace.2.2.2.1,
         hCom.spiritualBattleWithGrace.2.2.2.2⟩
      protoevangeliumAndNewAdamEve :=
        ⟨hCom.protoevangeliumVictoryHeralded,
         hCom.newAdamAndImmaculateNewEve.1,
         hCom.newAdamAndImmaculateNewEve.2.1,
         hCom.newAdamAndImmaculateNewEve.2.2.1,
         hCom.newAdamAndImmaculateNewEve.2.2.2.1,
         hCom.newAdamAndImmaculateNewEve.2.2.2.2⟩
      felixCulpaAndSuperabundantGrace :=
        ⟨hCom.felixCulpaSuperabundantGrace.2, hCom.felixCulpaSuperabundantGrace.2⟩ }

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Exact bidirectional equivalence across all nine *In Brief* propositions (`CCC 413..421`)
between `CanonicalFallAndOriginalSinModel` and Blind Track A under `toBlindADoctrine`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief413 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief413 A) ∧
    (InBrief414 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief414 A) ∧
    (InBrief415 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief415 A) ∧
    (InBrief416 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief416 A) ∧
    (InBrief417 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief417 A) ∧
    (InBrief418 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief418 A) ∧
    (InBrief419 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief419 A) ∧
    (InBrief420 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief420 A) ∧
    (InBrief421 M ↔ FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief421 A) := by
  intro A
  have hc13 := body_directly_entails_inBrief413_core M hBody
  have hc14 := body_directly_entails_inBrief414_core M hBody
  have hc15 := body_directly_entails_inBrief415_core M hBody
  have hd16 := body_directly_entails_inBrief416 M hBody
  have hd17 := body_directly_entails_inBrief417 M hBody
  have hd18 := body_directly_entails_inBrief418 M hBody
  have hc19 := body_directly_entails_inBrief419_core M hBody
  have hc20 := body_directly_entails_inBrief420_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.1, rfl, h.2.2⟩
    · intro h; exact ⟨h.godDidNotMakeDeathNorDelightInDeath, hc13.1, hc13.2⟩
  · constructor
    · intro h; exact ⟨⟨hc14.1, rfl, rfl, hc14.2.2.2.1⟩, h.2.2.2.2.2⟩
    · intro h; exact ⟨hc14.1, hc14.2.1, hc14.2.2.1, hc14.2.2.2.1, hc14.2.2.2.2,
        h.tryToAssociateHumanityInRevolt⟩
  · constructor
    · intro h; exact ⟨⟨rfl, h.2.1, rfl, h.2.2.2⟩⟩
    · intro h; exact ⟨hc15.1, hc15.2.1, hc15.2.2, h.gs13RectitudeAbuseAndAutonomyApartFromGod.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.body_directly_entails_inBrief416 A
    · intro _; exact hd16
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.body_directly_entails_inBrief417 A
    · intro _; exact hd17
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.body_directly_entails_inBrief418 A
    · intro _; exact hd18
  · constructor
    · intro h; exact ⟨⟨hc19.1, hc19.2.2, h.2.2.2⟩⟩
    · intro h; exact ⟨hc19.1, hc19.2.1, hc19.2.2, h.trentAndCPG16PropagationNotImitationProperToEach.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, h.2.2⟩⟩
    · intro h; exact ⟨hc20.1, hc20.2, h.superabundantVictoryBlessingsOverSinLoss.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, ⟨h.1, h.2.2⟩⟩⟩
    · intro h; exact ⟨h.gs2_2LoveConservationSinSlaveryAndPaschalLiberation.2.2.1,
        hBody.captivityYetRemainingFreedom.2.2.1,
        h.gs2_2LoveConservationSinSlaveryAndPaschalLiberation.2.2.2⟩

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=415 span=0..216 register=R3_DEONTIC
@provenance ccc_id=416 span=0..146 register=R1_ONTOLOGY
@provenance ccc_id=417 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=418 span=0..195 register=R1_ONTOLOGY
@provenance ccc_id=419 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Bidirectional correspondence between canonical `InBrief413..421` and Blind Track B's
`InBrief413..421` under `toBlindBSystem`, explicitly exposing the `IP-1281` (`414`)
and `IP-1284` (`420`) non-smoothing boundaries.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1281 : IP1281_AngelicRevoltAssociationBridge
      M.tempterEchoesRebellionWithFalseAutonomyAndLies
      M.gravestWorkWasMendaciousSeductionToDisobedience
      M.demonsTryToAssociateHumanityInRevolt)
    (hip1284 : IP1284_VictoryBlessingsOverSinLossBridge
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.leoGreaterBlessingsThanDemonEnvyTookAway
      M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
      M.christVictoryBlessingsExceedSinLoss) :
    let S := toBlindBSystem M hBody
    (InBrief413 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief413 S) ∧
    (InBrief414 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief414 S) ∧
    (InBrief415 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief415 S) ∧
    (InBrief416 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief416 S) ∧
    (InBrief417 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief417 S) ∧
    (InBrief418 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief418 S) ∧
    (InBrief419 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief419 S) ∧
    (InBrief420 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief420 S) ∧
    (InBrief421 M ↔ FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief421 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc13 := body_directly_entails_inBrief413_core M hBody
  have hc15 := body_directly_entails_inBrief415_core M hBody
  have hd16 := body_directly_entails_inBrief416 M hBody
  have hd17 := body_directly_entails_inBrief417 M hBody
  have hd18 := body_directly_entails_inBrief418 M hBody
  have hc19 := body_directly_entails_inBrief419_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2⟩
    · intro h; exact ⟨h.1, hc13.1, hc13.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.body_entails_inBrief_414 S hBB
    · intro _
      exact body_entails_inBrief414 M hBody hip1281
  · constructor
    · intro h; exact ⟨h.2.2.2, hc15.2.1, h.2.2.1⟩
    · intro h; exact ⟨hc15.1, hc15.2.1, hc15.2.2, h.1⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.body_entails_inBrief_416 S hBB
    · intro _; exact hd16
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.body_entails_inBrief_417 S hBB
    · intro _; exact hd17
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.body_entails_inBrief_418 S hBB
    · intro _; exact hd18
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.2⟩
    · intro h; exact ⟨hc19.1, hc19.2.1, hc19.2.2, h.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.body_entails_inBrief_420 S hBB
    · intro _
      exact body_entails_inBrief420 M hBody hip1284
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2⟩
    · intro h; exact ⟨h.1, h.2.1, h.2.2⟩

/--
@provenance ccc_id=413 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=414 span=0..203 register=R3_DEONTIC
@provenance ccc_id=420 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=421 span=0..231 register=R1_ONTOLOGY
Direct transitive `BlindA ↔ BlindB` equivalence across all nine *In Brief*
propositions (`CCC 413..421`) mediated by `CanonicalFallAndOriginalSinModel`,
explicitly parameterized by `IP-1281` and `IP-1284`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M)
    (hip1281 : IP1281_AngelicRevoltAssociationBridge
      M.tempterEchoesRebellionWithFalseAutonomyAndLies
      M.gravestWorkWasMendaciousSeductionToDisobedience
      M.demonsTryToAssociateHumanityInRevolt)
    (hip1284 : IP1284_VictoryBlessingsOverSinLossBridge
      M.newAdamObedientUntoCrossAmendsSuperabundantly
      M.leoGreaterBlessingsThanDemonEnvyTookAway
      M.aquinasAndPaulGraceSuperaboundedWhereSinIncreased
      M.christVictoryBlessingsExceedSinLoss) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief413 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief413 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief414 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief414 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief415 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief415 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief416 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief416 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief417 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief417 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief418 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief418 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief419 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief419 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief420 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief420 S) ∧
    (FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.InBrief421 A ↔
      FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.InBrief421 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody hip1281 hip1284
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.symm.trans hB.2.2.2.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin
