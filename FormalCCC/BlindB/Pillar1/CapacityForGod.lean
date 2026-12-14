import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_02_CapacityForGod` (`CCC 26..49`,
Tier 1, `inBriefBlock_01` `B01: 44..49`):
- Section 1 preamble (`CCC 26`) kept separate from the `B01` body (`27..43`).
- `R1_ONTOLOGY` doctrines on humanity's Creator-oriented desire and vital bond
  (`CCC 27, 29`), natural-reason pathways and historical limits (`CCC 31..38`),
  and analogical naming grounded in `Kernel.Ontology` (`CCC 40..43`).
- `R4_PASTORAL` structural anchors (`CCC 28, 30, 39`) constructed via
  `Kernel.Pastoral` (`PastoralAnchor` and `LiturgicalPrayerAnchor`) over
  `FormalCCC.Structure.Pillar1`.
- *In Brief* propositions (`CCC 44..49`) and audited entailment theorems
  isolating every unstated or pastoral-to-doctrinal bridge premise explicitly.
-/

namespace FormalCCC.BlindB.Pillar1.CapacityForGod

open FormalCCC.Kernel
open FormalCCC.Structure

/--
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
Twofold departure domain for rational approaches to God from creation.
-/
inductive KnowledgeAvenue where
  | physicalWorldOrder
  | humanSpiritualInteriority
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
Distinction between natural cognitive light and supernatural faith enabled by grace.
-/
inductive EpistemicOrder where
  | naturalLightOfReason
  | supernaturalGraceOfFaith
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
Enumerated factors explaining why human subjects overlook or reject the Creator bond.
-/
inductive RejectionFactor where
  | revoltAgainstEvil
  | ignoranceOrIndifference
  | worldlyPreoccupations
  | scandalOfBadWitness
  | hostileThoughtCurrents
  | fearfulAvoidanceOfCall
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
Historical impediments obstructing fruitful exercise of unaided natural reason.
-/
inductive ReasonObstacle where
  | selfSurrenderCost
  | sensoryImaginationDrag
  | disorderedAppetiteAfterFall
  | selfPersuasionIntoDoubt
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Triadic structure of analogical theological naming: creaturely affirmation,
negation of imperfection, and genuine yet non-exhaustive attainment.
-/
inductive TriadicNamingStage where
  | creaturelyAffirmation
  | apophaticPurification
  | nonExhaustiveAttainment
  deriving DecidableEq, Repr, BEq

/-! ### Verified `R4_PASTORAL` Structural Anchors (`CCC 28, 30, 39`) -/

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
Structural anchor for `CCC 28` (universal religious practice as pastoral witness).
-/
def pastoralAnchor28 : PastoralAnchor where
  node := p1Chunk00[27]'(by decide)
  span := { cccId := 28, spanStart := 0, spanEnd := 709, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := rfl
  validSpan := rfl

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
Scripture-backed pastoral anchor for `CCC 28` (referencing Acts 17:26-28).
-/
def prayerAnchor28 : LiturgicalPrayerAnchor where
  anchor := pastoralAnchor28
  hasLiturgicalOrScripturalSource := rfl
  disposesToOpenReception := true

/--
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
Structural anchor for `CCC 30` (divine persistence calling seekers and Augustinian praise).
-/
def pastoralAnchor30 : PastoralAnchor where
  node := p1Chunk00[29]'(by decide)
  span := { cccId := 30, spanStart := 0, spanEnd := 848, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := rfl
  validSpan := rfl

/--
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
Scripture-backed liturgical/prayer anchor for `CCC 30` (Ps 105:3 and Confessions 1,1,1).
-/
def prayerAnchor30 : LiturgicalPrayerAnchor where
  anchor := pastoralAnchor30
  hasLiturgicalOrScripturalSource := rfl
  disposesToOpenReception := true

/--
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Structural anchor for `CCC 39` (ecclesial confidence in universal rational dialogue).
-/
def pastoralAnchor39 : PastoralAnchor where
  node := p1Chunk00[38]'(by decide)
  span := { cccId := 39, spanStart := 0, spanEnd := 282, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := rfl
  validSpan := rfl

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Structural integrity theorem over all `R4_PASTORAL` anchors in `CCC 26..49`:
verified paragraph IDs, exact span bounds, and shared `B01` *In Brief* linkage.
-/
theorem pastoral_anchors_capacityForGod_verified :
    pastoralAnchor28.node.cccId = 28 ∧
    pastoralAnchor30.node.cccId = 30 ∧
    pastoralAnchor39.node.cccId = 39 ∧
    pastoralAnchor28.span.spanEnd = 709 ∧
    pastoralAnchor30.span.spanEnd = 848 ∧
    pastoralAnchor39.span.spanEnd = 282 ∧
    pastoralAnchor28.node.summarizedByInBriefIds = inBriefBlock_01.inBriefIds ∧
    pastoralAnchor30.node.summarizedByInBriefIds = inBriefBlock_01.inBriefIds ∧
    pastoralAnchor39.node.summarizedByInBriefIds = inBriefBlock_01.inBriefIds ∧
    prayerAnchor28.disposesToOpenReception = true ∧
    prayerAnchor30.disposesToOpenReception = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Verified correspondence between `inBriefBlock_01` (`B01`) and `CCC 27..49`.
-/
theorem capacityCluster_matches_inBriefBlock_01 :
    blockValid inBriefBlock_01 = true ∧
    inBriefBlock_01.bodyIds.head? = some 27 ∧
    inBriefBlock_01.bodyIds.getLast? = some 43 ∧
    inBriefBlock_01.inBriefIds = [44, 45, 46, 47, 48, 49] := by
  exact ⟨inBriefBlock_01_valid, rfl, rfl, rfl⟩

/-! ### Semantic Signature & Doctrinal Laws (`CCC 26..49`) -/

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
Semantic signature over which Section 1 preamble (`CCC 26`), Body (`CCC 27..43`),
and *In Brief* propositions (`CCC 44..49`) are evaluated without equivocation.
-/
structure CapacitySystem where
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSubject : analogical.Entity
  creatureSubject : analogical.Entity
  namedPredicate : AnalogicalPredicate
  purifiedBridge : AnalogicalBridge
  primaryCause : PrimaryCausality
  secondaryAgent : SecondaryCausality
  humanAnthropology : CompositeHumanNature
  humanFreedom : HumanFreedom
  graceGift : GraceGift
  -- Section 1 Preamble (CCC 26, strictly outside B01 body)
  faithRespondsToSelfDisclosingGod : Prop
  revelationIlluminatesUltimateMeaning : Prop
  fourPartCatechismStructurePlan : Prop
  -- Desire & Vital Bond (CCC 27, 29; anchored R4: 28, 30, 39)
  desireInscribedInHeart : Prop
  createdByGodAndForGod : Prop
  godContinuouslyDrawsHuman : Prop
  truthAndHappinessOnlyInGod : Prop
  dignityRootedInCommunionInvitation : Prop
  sustainedInBeingByCreativeLove : Prop
  authenticLifeRequiresFreeEntrustment : Prop
  vitalBondForgettableOrRejectable : Prop
  rejectionCauses : RejectionFactor → Prop
  pastoralAnchorQuest : PastoralAnchor
  pastoralAnchorRestlessHeart : PastoralAnchor
  pastoralAnchorDialogue : PastoralAnchor
  -- Natural Knowledge Ways & Limits (CCC 31..38)
  convergingArgumentsYieldTruthCertainty : Prop
  twofoldStartingPointAvailable : KnowledgeAvenue → Prop
  worldFeaturesPointToOriginAndEnd : Prop
  personSignsPointToSpiritualSoul : Prop
  soulOriginSolelyInGod : Prop
  worldAndPersonLackSelfPrinciple : Prop
  participatesInUncausedBeing : Prop
  knowableFirstCauseAndFinalEnd : Prop
  facultiesKnowPersonalGodExistence : Prop
  intimacyRequiresRevelationAndFaithGrace : Prop
  argumentsPredisposeAndHarmonizeWithFaith : Prop
  churchTeachesNaturalCertaintyFromWorld : Prop
  naturalCapacityPrerequisiteForRevelation : Prop
  capacityGroundedInImagoDei : Prop
  reasonCapableOfGodAndNaturalLaw : Prop
  historicalObstaclesImpedeReason : ReasonObstacle → Prop
  revelationNeededForMoralAndSupraRationalEase : Prop
  epistemicOrdersDistinct : EpistemicOrder → Prop
  -- Analogical Naming (CCC 40..43)
  limitedKnowledgeEntailsLimitedSpeech : Prop
  namingStartsFromCreaturelyModes : Prop
  creaturesBearDivineResemblance : Prop
  creaturelyPerfectionsReflectInfinite : Prop
  canNameGodFromCreaturePerfections : Prop
  godTranscendsEveryCreature : Prop
  continualApophaticPurificationNeeded : Prop
  humanWordsFallShortOfMystery : Prop
  humanSpeechReallyAttainsGod : Prop
  speechCannotExhaustInfiniteSimplicity : Prop
  maiorDissimilitudoBetweenCreatorCreature : Prop
  relationalNotQuidditativeGrasp : Prop
  triadicNamingStagesDistinct : TriadicNamingStage → Prop
  -- In Brief targets (CCC 44..49)
  humanReligiousByNatureAndVocation : Prop
  originatingFromAndMovingTowardGod : Prop
  fullyHumanLifeViaFreeBond : Prop
  madeForCommunionFindingHappiness : Prop
  completeUnionEndsSorrowAndTrials : Prop
  listeningToCreationAndConscienceYieldsCertainty : Prop
  certaintyOfGodAsCauseAndEndOfAll : Prop
  churchTeachesOneTrueGodCreatorLordCertainty : Prop
  knownFromWorksByNaturalReasonLight : Prop
  reallyNameGodFromCreatureLikenesses : Prop
  limitedLanguageCannotExhaustMystery : Prop
  withoutCreatorCreatureVanishes : Prop
  christLoveUrgesWitnessToNonBelievers : Prop

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
Section 1 introductory framing (`CCC 26`), intentionally separated from
`CapacityBody` (`27..43`) so `B01` entailments remain strictly scoped.
-/
structure ProfessionOfFaithIntro (S : CapacitySystem) : Prop where
  /-- @provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY -/
  faithResponseAndMeaningLight :
    S.faithRespondsToSelfDisclosingGod ∧
    S.revelationIlluminatesUltimateMeaning ∧
    S.fourPartCatechismStructurePlan

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
Creator-oriented desire, existential dependence on divine love, free entrustment,
and historical possibilities of rejecting that vital bond (`CCC 27, 29`).
-/
structure DesireAndBondLaws (S : CapacitySystem) : Prop where
  /-- @provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY -/
  desireAndCreation :
    S.desireInscribedInHeart ∧
    S.createdByGodAndForGod ∧
    S.godContinuouslyDrawsHuman ∧
    S.truthAndHappinessOnlyInGod
  /-- @provenance ccc_id=27 span=220..629 register=R1_ONTOLOGY -/
  communionAndFreeResponse :
    S.dignityRootedInCommunionInvitation ∧
    S.sustainedInBeingByCreativeLove ∧
    S.authenticLifeRequiresFreeEntrustment ∧
    S.humanFreedom.isAuthenticExercise = true ∧
    S.primaryCause.sustainsInBeing = true
  /-- @provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY -/
  rejectionPossibilityAndCauses :
    S.vitalBondForgettableOrRejectable ∧
    (∀ f : RejectionFactor, S.rejectionCauses f)

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Verification tying the three `R4_PASTORAL` anchors (`28, 30, 39`) inside
`B01` strictly to `Kernel.Pastoral` without fabricating vacuous propositions.
-/
structure PastoralAnchoringCapacity (S : CapacitySystem) : Prop where
  /-- @provenance ccc_id=28 span=0..709 register=R4_PASTORAL -/
  anchor28Valid :
    S.pastoralAnchorQuest.node.cccId = 28 ∧
    S.pastoralAnchorQuest.node.primaryRegister = .R4_PASTORAL ∧
    nodeValid S.pastoralAnchorQuest.node = true ∧
    S.pastoralAnchorQuest.span.fitsNode S.pastoralAnchorQuest.node = true
  /-- @provenance ccc_id=30 span=0..848 register=R4_PASTORAL -/
  anchor30Valid :
    S.pastoralAnchorRestlessHeart.node.cccId = 30 ∧
    S.pastoralAnchorRestlessHeart.node.primaryRegister = .R4_PASTORAL ∧
    nodeValid S.pastoralAnchorRestlessHeart.node = true ∧
    S.pastoralAnchorRestlessHeart.span.fitsNode S.pastoralAnchorRestlessHeart.node = true
  /-- @provenance ccc_id=39 span=0..282 register=R4_PASTORAL -/
  anchor39Valid :
    S.pastoralAnchorDialogue.node.cccId = 39 ∧
    S.pastoralAnchorDialogue.node.primaryRegister = .R4_PASTORAL ∧
    nodeValid S.pastoralAnchorDialogue.node = true ∧
    S.pastoralAnchorDialogue.span.fitsNode S.pastoralAnchorDialogue.node = true

/--
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
Rational avenues from physical cosmos and spiritual human interiority (`CCC 31..34`).
-/
structure NaturalWaysLaws (S : CapacitySystem) : Prop where
  /-- @provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY -/
  convergingWays :
    S.convergingArgumentsYieldTruthCertainty ∧
    (∀ a : KnowledgeAvenue, S.twofoldStartingPointAvailable a)
  /-- @provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY -/
  wayOfPhysicalCosmos : S.worldFeaturesPointToOriginAndEnd
  /-- @provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY -/
  wayOfHumanPerson :
    S.personSignsPointToSpiritualSoul ∧
    S.soulOriginSolelyInGod ∧
    S.humanAnthropology.isCanonical = true
  /-- @provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY -/
  metaphysicalParticipation :
    S.worldAndPersonLackSelfPrinciple ∧
    S.participatesInUncausedBeing ∧
    S.knowableFirstCauseAndFinalEnd ∧
    S.primaryCause.exNihilo = true ∧
    S.secondaryAgent.sustainedByPrimary = true

/--
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
Natural reason certainty, *imago Dei* grounding, historical impediments, and
moral necessity of revelation (`CCC 35..38`).
-/
structure ReasonScopeAndLimitsLaws (S : CapacitySystem) : Prop where
  /-- @provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY -/
  reasonAndFaithDistinction :
    S.facultiesKnowPersonalGodExistence ∧
    S.intimacyRequiresRevelationAndFaithGrace ∧
    S.argumentsPredisposeAndHarmonizeWithFaith ∧
    S.graceGift.gratuitouslyGiven = true
  /-- @provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY -/
  vaticanINaturalCertainty :
    S.churchTeachesNaturalCertaintyFromWorld ∧
    S.naturalCapacityPrerequisiteForRevelation ∧
    S.capacityGroundedInImagoDei
  /-- @provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY -/
  historicalImpediments :
    S.reasonCapableOfGodAndNaturalLaw ∧
    (∀ obs : ReasonObstacle, S.historicalObstaclesImpedeReason obs)
  /-- @provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY -/
  moralNecessityOfRevelation :
    S.revelationNeededForMoralAndSupraRationalEase ∧
    (∀ ord : EpistemicOrder, S.epistemicOrdersDistinct ord)

/--
@provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Analogical predication constraints (`CCC 40..43`) wired into `Kernel.Ontology`,
blocking univocal transfer of creaturely finitude into divine attributes.
-/
structure AnalogicalNamingLaws (S : CapacitySystem) : Prop where
  isCreatorWitness : S.analogical.isCreator S.divineSubject
  isCreatureWitness : S.analogical.isCreature S.creatureSubject
  creatorAnalogicalGood : S.analogical.analogicallyGood S.divineSubject
  /-- @provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY -/
  limitedKnowledgeAndModes :
    S.limitedKnowledgeEntailsLimitedSpeech ∧
    S.namingStartsFromCreaturelyModes
  /-- @provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY -/
  creaturelyPerfectionGround :
    S.creaturesBearDivineResemblance ∧
    S.creaturelyPerfectionsReflectInfinite ∧
    S.canNameGodFromCreaturePerfections
  /-- @provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY -/
  transcendenceAndPurification :
    S.godTranscendsEveryCreature ∧
    S.continualApophaticPurificationNeeded ∧
    S.humanWordsFallShortOfMystery ∧
    S.creatorProfile.isInfinite = true ∧
    S.creatorProfile.isSimple = true
  /-- @provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY -/
  attainmentAndMaiorDissimilitudo :
    S.humanSpeechReallyAttainsGod ∧
    S.speechCannotExhaustInfiniteSimplicity ∧
    S.maiorDissimilitudoBetweenCreatorCreature ∧
    S.relationalNotQuidditativeGrasp ∧
    (∀ st : TriadicNamingStage, S.triadicNamingStagesDistinct st)
  bridgeIntegrity :
    S.purifiedBridge.predicate = S.namedPredicate ∧
    S.purifiedBridge.creator = S.creatorProfile ∧
    S.purifiedBridge.creature = S.creatureProfile ∧
    S.purifiedBridge.divineAttributionValid = true

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Complete Body structure for `P1_02_CapacityForGod` (`CCC 27..43`), with `R4`
paragraphs anchored via `Kernel.Pastoral` and zero hidden *In Brief* premises.
-/
structure CapacityBody (S : CapacitySystem) : Prop where
  desireAndBond : DesireAndBondLaws S
  pastoralAnchors : PastoralAnchoringCapacity S
  naturalWays : NaturalWaysLaws S
  reasonScope : ReasonScopeAndLimitsLaws S
  analogicalNaming : AnalogicalNamingLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Anti-univocity theorem: `CapacityBody` enforces Creator-creature separation,
blocks univocal leakage of spatiotemporal finitude into divine attributes, and
requires properly purified analogical predication.
-/
theorem capacityBody_blocks_univocal_leak {S : CapacitySystem} (h : CapacityBody S) :
    S.divineSubject ≠ S.creatureSubject ∧
    ¬ (∀ x : S.analogical.Entity,
        S.analogical.analogicallyGood x → S.analogical.finiteSpatiotemporal x) ∧
    S.namedPredicate.isProperlyPurified = true ∧
    S.creatorProfile.isInfinite = true ∧
    S.creatorProfile.isSimple = true := by
  have hsep := analogical_separates_creator_and_creature S.analogical
    h.analogicalNaming.isCreatorWitness h.analogicalNaming.isCreatureWitness
  have hblk := analogical_blocks_univocal_leak S.analogical
    h.analogicalNaming.isCreatorWitness h.analogicalNaming.creatorAnalogicalGood
  have hpur := S.purifiedBridge.purifiedFromFinitude h.analogicalNaming.bridgeIntegrity.2.2.2
  rw [h.analogicalNaming.bridgeIntegrity.1, h.analogicalNaming.bridgeIntegrity.2.1] at hpur
  exact ⟨hsep, hblk, hpur⟩

/--
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
Anti-materialism and anti-traducianism theorem (`CCC 33` linked to `CreedExt`):
the human spiritual soul is immediately created by God, immortal, and never
reducible to material generation or pre-existent emanation.
-/
theorem capacityBody_soul_irreducible_to_matter {S : CapacitySystem} (h : CapacityBody S) :
    S.humanAnthropology.soulOrigin = .immediateCreationByGod ∧
    S.humanAnthropology.soulOrigin ≠ .parentalGeneration ∧
    S.humanAnthropology.soulOrigin ≠ .preexistentEmanation ∧
    S.humanAnthropology.soulIsImmortal = true ∧
    S.humanAnthropology.formsSingleHumanNature = true := by
  have hc := compositeHumanNature_blocks_substance_dualism_and_traducianism
    S.humanAnthropology h.naturalWays.wayOfHumanPerson.2.2
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2, hc.1⟩

/--
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
Distinction of epistemic orders and rejection of both fideism and self-sufficient
rationalism: natural reason attains Creator certainty yet cannot attain filial
intimacy without grace/revelation, nor operate effortlessly without revelation's aid.
-/
theorem capacityBody_separates_epistemic_orders {S : CapacitySystem} (h : CapacityBody S) :
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith ∧
    KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority ∧
    S.churchTeachesNaturalCertaintyFromWorld ∧
    S.intimacyRequiresRevelationAndFaithGrace ∧
    S.revelationNeededForMoralAndSupraRationalEase ∧
    S.graceGift.gratuitouslyGiven = true := by
  refine ⟨?_, ?_,
    h.reasonScope.vaticanINaturalCertainty.1,
    h.reasonScope.reasonAndFaithDistinction.2.1,
    h.reasonScope.moralNecessityOfRevelation.1,
    h.reasonScope.reasonAndFaithDistinction.2.2.2⟩
  · intro heq; cases heq
  · intro heq; cases heq

/-! ### *In Brief* Propositions (`CCC 44..49`) and Audited Entailments -/

/-- @provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY -/
def InBrief44 (S : CapacitySystem) : Prop :=
  S.createdByGodAndForGod ∧
  S.humanReligiousByNatureAndVocation ∧
  S.originatingFromAndMovingTowardGod ∧
  S.fullyHumanLifeViaFreeBond

/-- @provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY -/
def InBrief45 (S : CapacitySystem) : Prop :=
  S.dignityRootedInCommunionInvitation ∧
  S.madeForCommunionFindingHappiness ∧
  S.completeUnionEndsSorrowAndTrials

/-- @provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY -/
def InBrief46 (S : CapacitySystem) : Prop :=
  S.convergingArgumentsYieldTruthCertainty ∧
  S.listeningToCreationAndConscienceYieldsCertainty ∧
  S.certaintyOfGodAsCauseAndEndOfAll

/-- @provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY -/
def InBrief47 (S : CapacitySystem) : Prop :=
  S.churchTeachesOneTrueGodCreatorLordCertainty ∧
  S.knownFromWorksByNaturalReasonLight

/-- @provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY -/
def InBrief48 (S : CapacitySystem) : Prop :=
  S.canNameGodFromCreaturePerfections ∧
  S.creaturesBearDivineResemblance ∧
  S.creaturelyPerfectionsReflectInfinite ∧
  S.humanSpeechReallyAttainsGod ∧
  S.humanWordsFallShortOfMystery ∧
  S.speechCannotExhaustInfiniteSimplicity ∧
  S.purifiedBridge.divineAttributionValid = true

/-- @provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY -/
def InBrief49 (S : CapacitySystem) : Prop :=
  S.withoutCreatorCreatureVanishes ∧
  S.christLoveUrgesWitnessToNonBelievers

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
Entailment of `InBrief44` from `CapacityBody`.
`createdByGodAndForGod` comes directly from `CCC 27`; `hReligiousVocationBridge`
explicitly isolates the step connecting `CCC 27` (origin/end/free entrustment),
`CCC 29` (vital bond), and `CCC 28`'s verified `R4_PASTORAL` anchor to `44`'s
explicit religious-vocation anthropology.
-/
theorem body_entails_inBrief_44 (S : CapacitySystem) (hBody : CapacityBody S)
    (hReligiousVocationBridge :
      S.createdByGodAndForGod →
      S.dignityRootedInCommunionInvitation →
      S.authenticLifeRequiresFreeEntrustment →
      S.vitalBondForgettableOrRejectable →
      S.pastoralAnchorQuest.node.cccId = 28 →
      S.humanReligiousByNatureAndVocation ∧
      S.originatingFromAndMovingTowardGod ∧
      S.fullyHumanLifeViaFreeBond) :
    InBrief44 S := by
  have hb := hReligiousVocationBridge
    hBody.desireAndBond.desireAndCreation.2.1
    hBody.desireAndBond.communionAndFreeResponse.1
    hBody.desireAndBond.communionAndFreeResponse.2.2.1
    hBody.desireAndBond.rejectionPossibilityAndCauses.1
    hBody.pastoralAnchors.anchor28Valid.1
  exact ⟨hBody.desireAndBond.desireAndCreation.2.1, hb.1, hb.2.1, hb.2.2⟩

/--
@provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
Entailment of `InBrief45` from `CapacityBody`.
Communion dignity follows from `CCC 27`; `hAugustineBeatitudeBridge` isolates
the bridge linking `CCC 27` (truth and happiness only in God) and `CCC 30`'s
verified `R4_PASTORAL` anchor to `CCC 45`'s eschatological fullness claim.
-/
theorem body_entails_inBrief_45 (S : CapacitySystem) (hBody : CapacityBody S)
    (hAugustineBeatitudeBridge :
      S.dignityRootedInCommunionInvitation →
      S.truthAndHappinessOnlyInGod →
      S.pastoralAnchorRestlessHeart.node.cccId = 30 →
      S.madeForCommunionFindingHappiness ∧
      S.completeUnionEndsSorrowAndTrials) :
    InBrief45 S := by
  have hb := hAugustineBeatitudeBridge
    hBody.desireAndBond.communionAndFreeResponse.1
    hBody.desireAndBond.desireAndCreation.2.2.2
    hBody.pastoralAnchors.anchor30Valid.1
  exact ⟨hBody.desireAndBond.communionAndFreeResponse.1, hb.1, hb.2⟩

/--
@provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
Entailment of `InBrief46` from `CapacityBody`.
Converging truth certainty comes directly from `CCC 31`; `hWaysSynthesisBridge`
isolates the synthesis uniting cosmic order (`32`), conscience/person (`33`),
and first-cause/final-end participation (`34`) into `46`'s joint condition.
-/
theorem body_entails_inBrief_46 (S : CapacitySystem) (hBody : CapacityBody S)
    (hWaysSynthesisBridge :
      S.convergingArgumentsYieldTruthCertainty →
      S.worldFeaturesPointToOriginAndEnd →
      S.personSignsPointToSpiritualSoul →
      S.knowableFirstCauseAndFinalEnd →
      S.listeningToCreationAndConscienceYieldsCertainty ∧
      S.certaintyOfGodAsCauseAndEndOfAll) :
    InBrief46 S := by
  have hb := hWaysSynthesisBridge
    hBody.naturalWays.convergingWays.1
    hBody.naturalWays.wayOfPhysicalCosmos
    hBody.naturalWays.wayOfHumanPerson.1
    hBody.naturalWays.metaphysicalParticipation.2.2.1
  exact ⟨hBody.naturalWays.convergingWays.1, hb.1, hb.2⟩

/--
@provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
Entailment of `InBrief47` from `CapacityBody`.
`hDeiFiliusCanonBridge` explicitly records the attribution bridge from `CCC 36`
(first principle and last end) and `CCC 37` (personal God) to Vatican I's
explicit *Creator and Lord* formula in `CCC 47`.
-/
theorem body_entails_inBrief_47 (S : CapacitySystem) (hBody : CapacityBody S)
    (hDeiFiliusCanonBridge :
      S.churchTeachesNaturalCertaintyFromWorld →
      S.knowableFirstCauseAndFinalEnd →
      S.reasonCapableOfGodAndNaturalLaw →
      S.churchTeachesOneTrueGodCreatorLordCertainty ∧
      S.knownFromWorksByNaturalReasonLight) :
    InBrief47 S :=
  hDeiFiliusCanonBridge
    hBody.reasonScope.vaticanINaturalCertainty.1
    hBody.naturalWays.metaphysicalParticipation.2.2.1
    hBody.reasonScope.historicalImpediments.1

/--
@provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Pure direct entailment of `InBrief48` from `CapacityBody`: zero unstated bridge
premises are needed, as positive naming (`41`), apophatic shortfall (`42`),
and genuine yet non-exhaustive attainment (`43`) follow directly.
-/
theorem body_entails_inBrief_48 (S : CapacitySystem) (hBody : CapacityBody S) :
    InBrief48 S :=
  ⟨hBody.analogicalNaming.creaturelyPerfectionGround.2.2,
   hBody.analogicalNaming.creaturelyPerfectionGround.1,
   hBody.analogicalNaming.creaturelyPerfectionGround.2.1,
   hBody.analogicalNaming.attainmentAndMaiorDissimilitudo.1,
   hBody.analogicalNaming.transcendenceAndPurification.2.2.1,
   hBody.analogicalNaming.attainmentAndMaiorDissimilitudo.2.1,
   hBody.analogicalNaming.bridgeIntegrity.2.2.2⟩

/--
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Entailment of `InBrief49` from `CapacityBody`.
Explicitly exposes two unstated cross-section bridges absent from `CCC 27..43`:
1. `hCreatorSustainingDependencyBridge`: linking sustaining love (`27`) and
   participated being (`34`) to `GS 36`'s ontological annihilation limit;
2. `hChristLoveMissionBridge`: introducing the Christological charity motive
   (`2 Cor 5:14`) absent from `27..43` to connect rejection (`29`) and rational
   dialogue (`39` pastoral anchor) with missionary proclamation.
-/
theorem body_entails_inBrief_49 (S : CapacitySystem) (hBody : CapacityBody S)
    (hCreatorSustainingDependencyBridge :
      S.sustainedInBeingByCreativeLove →
      S.worldAndPersonLackSelfPrinciple →
      S.participatesInUncausedBeing →
      S.primaryCause.sustainsInBeing = true →
      S.withoutCreatorCreatureVanishes)
    (hChristLoveMissionBridge :
      S.vitalBondForgettableOrRejectable →
      S.revelationNeededForMoralAndSupraRationalEase →
      S.pastoralAnchorDialogue.node.cccId = 39 →
      S.christLoveUrgesWitnessToNonBelievers) :
    InBrief49 S := by
  refine ⟨?_, ?_⟩
  · exact hCreatorSustainingDependencyBridge
      hBody.desireAndBond.communionAndFreeResponse.2.1
      hBody.naturalWays.metaphysicalParticipation.1
      hBody.naturalWays.metaphysicalParticipation.2.1
      hBody.desireAndBond.communionAndFreeResponse.2.2.2.2
  · exact hChristLoveMissionBridge
      hBody.desireAndBond.rejectionPossibilityAndCauses.1
      hBody.reasonScope.moralNecessityOfRevelation.1
      hBody.pastoralAnchors.anchor39Valid.1

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private def capCreatorDomain : CreatorDomain :=
  { label := "TranscendentCreator", isInfinite := true, isSimple := true, isEternal := true }

private def capCreatureDomain : CreatureDomain :=
  { label := "FiniteHumanSeeker", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def capAnalogicalSystem : AnalogicalPredicationSystem where
  Entity := DomainSubject
  isCreator := fun x => ∃ c, x = .divine c
  isCreature := fun x => ∃ cr, x = .creature cr
  analogicallyGood := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature cr => cr.isFinite = true
  finiteSpatiotemporal := fun x =>
    match x with
    | .divine _ => False
    | .creature cr => cr.isFinite = true
  creatorCreatureDisjoint := fun x h => by
    rcases h with ⟨⟨c, hc⟩, ⟨cr, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun x hx hfin => by
    rcases hx with ⟨c, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun x hx hgood => by
    rcases hx with ⟨cr, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun g c hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

private def capAnalogicalPredicate : AnalogicalPredicate :=
  { res := { perfectionName := "WisdomAndGoodness", compatibleWithSimplicity := true,
             viaAffirmationisGround := true, viaNegationisPurified := true }
    creatureModus := { conceptualMode := "creaturelyPerfection", boundedByFinitude := true,
                       carriesComposition := true, carriesCreaturelyDefect := true }
    viaAffirmationis := true, viaNegationis := true,
    viaEminentiae := true, maiorDissimilitudo := true }

private def capHumanNature : CompositeHumanNature :=
  { creatureProfile := capCreatureDomain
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

private def capWitnessSystem : CapacitySystem where
  analogical := capAnalogicalSystem
  creatorProfile := capCreatorDomain
  creatureProfile := capCreatureDomain
  divineSubject := .divine capCreatorDomain
  creatureSubject := .creature capCreatureDomain
  namedPredicate := capAnalogicalPredicate
  purifiedBridge :=
    { predicate := capAnalogicalPredicate
      creator := capCreatorDomain
      creature := capCreatureDomain
      divineAttributionValid := true
      purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }
  primaryCause :=
    { creator := capCreatorDomain
      exNihilo := true
      sustainsInBeing := true
      movesWithoutViolatingFreedom := true }
  secondaryAgent :=
    { createdAgent := capCreatureDomain
      sustainedByPrimary := true
      genuineCreatedEfficacy := true
      autonomousWithinCreatedOrder := true }
  humanAnthropology := capHumanNature
  humanFreedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  graceGift :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faithRespondsToSelfDisclosingGod := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  revelationIlluminatesUltimateMeaning := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  fourPartCatechismStructurePlan := KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority
  desireInscribedInHeart := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  createdByGodAndForGod := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  godContinuouslyDrawsHuman := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  truthAndHappinessOnlyInGod := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  dignityRootedInCommunionInvitation := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  sustainedInBeingByCreativeLove := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  authenticLifeRequiresFreeEntrustment := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  vitalBondForgettableOrRejectable := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  rejectionCauses := fun f =>
    f = .revoltAgainstEvil ∨ f = .ignoranceOrIndifference ∨ f = .worldlyPreoccupations ∨
    f = .scandalOfBadWitness ∨ f = .hostileThoughtCurrents ∨ f = .fearfulAvoidanceOfCall
  pastoralAnchorQuest := pastoralAnchor28
  pastoralAnchorRestlessHeart := pastoralAnchor30
  pastoralAnchorDialogue := pastoralAnchor39
  convergingArgumentsYieldTruthCertainty := KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority
  twofoldStartingPointAvailable := fun a => a = .physicalWorldOrder ∨ a = .humanSpiritualInteriority
  worldFeaturesPointToOriginAndEnd := KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority
  personSignsPointToSpiritualSoul := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  soulOriginSolelyInGod := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation
  worldAndPersonLackSelfPrinciple := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  participatesInUncausedBeing := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  knowableFirstCauseAndFinalEnd := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  facultiesKnowPersonalGodExistence := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  intimacyRequiresRevelationAndFaithGrace := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  argumentsPredisposeAndHarmonizeWithFaith := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  churchTeachesNaturalCertaintyFromWorld := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  naturalCapacityPrerequisiteForRevelation := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  capacityGroundedInImagoDei := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  reasonCapableOfGodAndNaturalLaw := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  historicalObstaclesImpedeReason := fun o =>
    o = .selfSurrenderCost ∨ o = .sensoryImaginationDrag ∨
    o = .disorderedAppetiteAfterFall ∨ o = .selfPersuasionIntoDoubt
  revelationNeededForMoralAndSupraRationalEase := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  epistemicOrdersDistinct := fun ord => ord = .naturalLightOfReason ∨ ord = .supernaturalGraceOfFaith
  limitedKnowledgeEntailsLimitedSpeech := TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.apophaticPurification
  namingStartsFromCreaturelyModes := TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.apophaticPurification
  creaturesBearDivineResemblance := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  creaturelyPerfectionsReflectInfinite := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  canNameGodFromCreaturePerfections := TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.nonExhaustiveAttainment
  godTranscendsEveryCreature := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  continualApophaticPurificationNeeded := TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment
  humanWordsFallShortOfMystery := TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment
  humanSpeechReallyAttainsGod := TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.nonExhaustiveAttainment
  speechCannotExhaustInfiniteSimplicity := TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment
  maiorDissimilitudoBetweenCreatorCreature := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  relationalNotQuidditativeGrasp := TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment
  triadicNamingStagesDistinct := fun s =>
    s = .creaturelyAffirmation ∨ s = .apophaticPurification ∨ s = .nonExhaustiveAttainment
  humanReligiousByNatureAndVocation := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  originatingFromAndMovingTowardGod := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  fullyHumanLifeViaFreeBond := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  madeForCommunionFindingHappiness := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  completeUnionEndsSorrowAndTrials := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  listeningToCreationAndConscienceYieldsCertainty := KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority
  certaintyOfGodAsCauseAndEndOfAll := KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority
  churchTeachesOneTrueGodCreatorLordCertainty := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  knownFromWorksByNaturalReasonLight := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  reallyNameGodFromCreatureLikenesses := TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.nonExhaustiveAttainment
  limitedLanguageCannotExhaustMystery := TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment
  withoutCreatorCreatureVanishes := DomainSubject.divine capCreatorDomain ≠ DomainSubject.creature capCreatureDomain
  christLoveUrgesWitnessToNonBelievers := EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Constructive non-triviality witness (`|Entity| > 1`) proving joint satisfiability
of `CapacityBody` and `ProfessionOfFaithIntro` while keeping Creator distinct from
creature, epistemic orders distinct, and soul creation immediate.
-/
theorem capacityBody_consistent_nontrivial :
    ∃ S : CapacitySystem,
      CapacityBody S ∧
      ProfessionOfFaithIntro S ∧
      S.divineSubject ≠ S.creatureSubject ∧
      S.humanAnthropology.soulOrigin = .immediateCreationByGod := by
  have hcc := creator_ne_creature capCreatorDomain capCreatureDomain
  have hko : KnowledgeAvenue.physicalWorldOrder ≠ KnowledgeAvenue.humanSpiritualInteriority := by
    intro h; cases h
  have heo : EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith := by
    intro h; cases h
  have hsp : SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration := by
    intro h; cases h
  have hse : SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation := by
    intro h; cases h
  have hta : TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.apophaticPurification := by
    intro h; cases h
  have htn : TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.nonExhaustiveAttainment := by
    intro h; cases h
  have hpn : TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment := by
    intro h; cases h
  refine ⟨capWitnessSystem, ?_, ⟨hcc, heo, hko⟩, hcc, rfl⟩
  exact
    { desireAndBond :=
        { desireAndCreation := ⟨hcc, hcc, hcc, hcc⟩
          communionAndFreeResponse := ⟨hcc, hcc, hcc, rfl, rfl⟩
          rejectionPossibilityAndCauses := ⟨hcc, fun f => by
            cases f <;> simp [capWitnessSystem]⟩ }
      pastoralAnchors :=
        { anchor28Valid := ⟨rfl, rfl, rfl, rfl⟩
          anchor30Valid := ⟨rfl, rfl, rfl, rfl⟩
          anchor39Valid := ⟨rfl, rfl, rfl, rfl⟩ }
      naturalWays :=
        { convergingWays := ⟨hko, fun a => by cases a <;> simp [capWitnessSystem]⟩
          wayOfPhysicalCosmos := hko
          wayOfHumanPerson := ⟨hsp, hse, rfl⟩
          metaphysicalParticipation := ⟨hcc, hcc, hcc, rfl, rfl⟩ }
      reasonScope :=
        { reasonAndFaithDistinction := ⟨heo, heo, heo, rfl⟩
          vaticanINaturalCertainty := ⟨heo, heo, hsp⟩
          historicalImpediments := ⟨heo, fun o => by cases o <;> simp [capWitnessSystem]⟩
          moralNecessityOfRevelation := ⟨heo, fun ord => by cases ord <;> simp [capWitnessSystem]⟩ }
      analogicalNaming :=
        { isCreatorWitness := ⟨capCreatorDomain, rfl⟩
          isCreatureWitness := ⟨capCreatureDomain, rfl⟩
          creatorAnalogicalGood := rfl
          limitedKnowledgeAndModes := ⟨hta, hta⟩
          creaturelyPerfectionGround := ⟨hcc, hcc, htn⟩
          transcendenceAndPurification := ⟨hcc, hpn, hpn, rfl, rfl⟩
          attainmentAndMaiorDissimilitudo := ⟨htn, hpn, hcc, hpn, fun s => by cases s <;> simp [capWitnessSystem]⟩
          bridgeIntegrity := ⟨rfl, rfl, rfl, rfl⟩ } }

end FormalCCC.BlindB.Pillar1.CapacityForGod
