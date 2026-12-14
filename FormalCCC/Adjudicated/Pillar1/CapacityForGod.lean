import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.CapacityForGod
import FormalCCC.BlindA.Pillar1.CapacityForGod
import FormalCCC.BlindB.Pillar1.CapacityForGod

/-!
Adjudicated canonical formalization of `P1_02_CapacityForGod` (`CCC 26..49`, Tier 1,
`inBriefBlock_01` / `B01`):
- Section 1 introductory frame (`CCC 26`, outside `B01`) kept cleanly separated from
  the `B01` body doctrine (`CCC 27..43`).
- Substantive formalization of `R1_ONTOLOGY` doctrines (`27, 29, 31..38, 40..43`)
  inside frozen `CanonicalCapacityForGodModel` and `CanonicalCapacityForGodBody`,
  integrating `Kernel.Ontology` (`AnalogicalPredicationSystem`, `PrimaryCausality`,
  `SecondaryCausality`, `HumanFreedom`, `GraceGift`) and `Kernel.CreedExt`
  (`CompositeHumanNature`).
- Non-vacuous `Kernel.Pastoral` anchors for all three `R4_PASTORAL` paragraphs
  (`28, 30, 39`) over `FormalCCC.Structure.p1Chunk00`, with zero vacuous `True` theorems.
- Audited *In Brief* entailments (`CCC 44..49` -> `CapacityForGodInBriefPredicates`)
  explicitly consuming `IP-1040 .. IP-1046` (with `InBrief48` proven directly with
  zero implicit premises).
- Full bidirectional equivalence `BlindA ↔ CanonicalCapacityForGodModel ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.CapacityForGod

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CapacityForGod
open FormalCCC.BlindA.Pillar1.CapacityForGod
  (SectionOneChapter BondRejectionCause NaturalKnowledgeDeparture ReasonObstacleKind)
open FormalCCC.BlindB.Pillar1.CapacityForGod
  (KnowledgeAvenue EpistemicOrder RejectionFactor ReasonObstacle TriadicNamingStage)

/-! ## Section 1: Cluster & `B01` Alignment + `R4_PASTORAL` Anchors (`CCC 28, 30, 39`) -/

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Verified structural alignment of `P1_02_CapacityForGod` with `inBriefBlock_01` (`B01`).
-/
theorem adjudicated_capacity_block_B01_aligned :
    inBriefBlock_01.blockId = "B01" ∧
    inBriefBlock_01.pillar = 1 ∧
    blockValid inBriefBlock_01 = true ∧
    inBriefBlock_01.bodyIds = [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] ∧
    inBriefBlock_01.inBriefIds = [44, 45, 46, 47, 48, 49] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=28 span=0..709 register=R4_PASTORAL -/
def adjNode28 : ParagraphNode := p1Chunk00[27]'(by decide)
/-- @provenance ccc_id=30 span=0..848 register=R4_PASTORAL -/
def adjNode30 : ParagraphNode := p1Chunk00[29]'(by decide)
/-- @provenance ccc_id=39 span=0..282 register=R4_PASTORAL -/
def adjNode39 : ParagraphNode := p1Chunk00[38]'(by decide)

/-- @provenance ccc_id=28 span=0..709 register=R4_PASTORAL -/
def adjPastoralAnchor_28 : PastoralAnchor :=
  { node := adjNode28
    span := { cccId := 28, spanStart := 0, spanEnd := 709, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=28 span=0..709 register=R4_PASTORAL -/
def adjLiturgicalAnchor_28 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_28
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=30 span=0..848 register=R4_PASTORAL -/
def adjPastoralAnchor_30 : PastoralAnchor :=
  { node := adjNode30
    span := { cccId := 30, spanStart := 0, spanEnd := 848, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=30 span=0..848 register=R4_PASTORAL -/
def adjLiturgicalAnchor_30 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_30
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=39 span=0..282 register=R4_PASTORAL -/
def adjPastoralAnchor_39 : PastoralAnchor :=
  { node := adjNode39
    span := { cccId := 39, spanStart := 0, spanEnd := 282, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Canonical list of all three `R4_PASTORAL` structural anchors in `P1_02_CapacityForGod`.
-/
def adjCapacityPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_28, adjPastoralAnchor_30, adjPastoralAnchor_39]

/--
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
Non-vacuous verification of all three `R4_PASTORAL` anchors (`28, 30, 39`) and
their `B01` *In Brief* linkage.
-/
theorem adjudicated_capacity_pastoral_anchors_verified :
    adjCapacityPastoralAnchors.length = 3 ∧
    adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39] ∧
    (adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjCapacityPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_01.inBriefIds) ∧
    adjLiturgicalAnchor_28.anchor.node.cccId = 28 ∧
    adjLiturgicalAnchor_30.anchor.node.cccId = 30 := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl⟩
  intro pa hmem
  simp only [adjCapacityPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, by decide, by decide, rfl, rfl⟩

/-! ### Enum Isomorphisms Between Blind A and Blind B -/

def causeAToB : BondRejectionCause → RejectionFactor
  | .revoltAgainstWorldEvil => .revoltAgainstEvil
  | .religiousIgnoranceOrIndifference => .ignoranceOrIndifference
  | .worldlyCaresAndRiches => .worldlyPreoccupations
  | .scandalOfBelieversBadExample => .scandalOfBadWitness
  | .antiReligiousCurrentsOfThought => .hostileThoughtCurrents
  | .sinfulFearHidingFromGodCall => .fearfulAvoidanceOfCall

def causeBToA : RejectionFactor → BondRejectionCause
  | .revoltAgainstEvil => .revoltAgainstWorldEvil
  | .ignoranceOrIndifference => .religiousIgnoranceOrIndifference
  | .worldlyPreoccupations => .worldlyCaresAndRiches
  | .scandalOfBadWitness => .scandalOfBelieversBadExample
  | .hostileThoughtCurrents => .antiReligiousCurrentsOfThought
  | .fearfulAvoidanceOfCall => .sinfulFearHidingFromGodCall

theorem cause_iso_left (c : BondRejectionCause) : causeBToA (causeAToB c) = c := by
  cases c <;> rfl

theorem cause_iso_right (f : RejectionFactor) : causeAToB (causeBToA f) = f := by
  cases f <;> rfl

def depAToB : NaturalKnowledgeDeparture → KnowledgeAvenue
  | .physicalWorld => .physicalWorldOrder
  | .humanPerson => .humanSpiritualInteriority

def depBToA : KnowledgeAvenue → NaturalKnowledgeDeparture
  | .physicalWorldOrder => .physicalWorld
  | .humanSpiritualInteriority => .humanPerson

theorem dep_iso_left (d : NaturalKnowledgeDeparture) : depBToA (depAToB d) = d := by
  cases d <;> rfl

theorem dep_iso_right (a : KnowledgeAvenue) : depAToB (depBToA a) = a := by
  cases a <;> rfl

def obsAToB : ReasonObstacleKind → ReasonObstacle
  | .truthsTranscendVisibleOrderAndDemandAbnegation => .selfSurrenderCost
  | .sensesAndImaginationHamperMind => .sensoryImaginationDrag
  | .disorderedAppetitesFromOriginalSin => .disorderedAppetiteAfterFall
  | .selfPersuasionTowardDoubtOrFalsehood => .selfPersuasionIntoDoubt

def obsBToA : ReasonObstacle → ReasonObstacleKind
  | .selfSurrenderCost => .truthsTranscendVisibleOrderAndDemandAbnegation
  | .sensoryImaginationDrag => .sensesAndImaginationHamperMind
  | .disorderedAppetiteAfterFall => .disorderedAppetitesFromOriginalSin
  | .selfPersuasionIntoDoubt => .selfPersuasionTowardDoubtOrFalsehood

theorem obs_iso_left (k : ReasonObstacleKind) : obsBToA (obsAToB k) = k := by
  cases k <;> rfl

theorem obs_iso_right (o : ReasonObstacle) : obsAToB (obsBToA o) = o := by
  cases o <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalCapacityForGodModel`, `CanonicalCapacityForGodBody`, `CapacityForGodInBriefPredicates`) -/

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Canonical model unifying Track A (`HumanPerson` quantifiers) and Track B
(`Kernel.CreedExt`, `Kernel.Ontology`, `TriadicNamingStage`, `EpistemicOrder`)
for `CCC 26..49`, while keeping `CCC 26` and uncovered *In Brief* targets (`44..49`)
outside `CanonicalCapacityForGodBody`.
-/
structure CanonicalCapacityForGodModel where
  -- Carriers & Kernel structures
  HumanPerson : Type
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
  -- Verified `R4_PASTORAL` structural anchors (`CCC 28, 30, 39`)
  pastoralAnchors : List PastoralAnchor
  liturgicalAnchor28 : LiturgicalPrayerAnchor
  liturgicalAnchor30 : LiturgicalPrayerAnchor
  -- Section 1 introductory frame (`CCC 26`, strictly outside `B01` body)
  professesPersonalAndEcclesialCreed : Bool
  faithIsResponseToSelfRevealingGod : Prop
  revelationIlluminatesUltimateMeaning : Prop
  fourPartCatechismStructurePlan : Prop
  coversSectionOneChapter : SectionOneChapter → Prop
  -- Desire for God & alienation (`CCC 27, 29`)
  isHuman : HumanPerson → Prop
  desireWrittenInHeart : HumanPerson → Prop
  createdByAndForGod : HumanPerson → Prop
  sustainedInExistenceByLove : HumanPerson → Prop
  calledToCommunionWithGod : HumanPerson → Prop
  freelyAcknowledgesAndEntrusts : HumanPerson → Prop
  livesFullyAccordingToTruth : HumanPerson → Prop
  findsTruthAndHappinessOnlyInGod : HumanPerson → Prop
  dignityRootedInCommunionInvitation : HumanPerson → Prop
  vitalBondForgettableOrRejectable : Prop
  bondCanBeForgottenOrRejectedBy : HumanPerson → BondRejectionCause → Prop
  -- Ways of coming to know God (`CCC 31..35`)
  convergingArgumentsYieldCertainty : Prop
  distinctFromNaturalScienceProof : Bool
  attainsViaDeparture : NaturalKnowledgeDeparture → Prop
  physicalWorldPointsToOriginAndEnd : Prop
  mutableBeautiesPointToImmutableBeauty : Bool
  conscienceAndInfiniteLongingDiscloseSoulSigns : Prop
  spiritualSoulIrreducibleToMatterOriginatesOnlyInGod : Prop
  worldAndPersonLackSelfPrinciple : Prop
  worldAndHumanParticipateInBeingItself : Prop
  certaintyOfFirstCauseAndFinalEndCalledGod : Prop
  naturalKnowledgeAttainsExistenceOfPersonalGod : Prop
  intimacyRequiresRevelationAndGraceOfFaith : Prop
  proofsPredisposeAndAgreeWithFaith : Prop
  -- Vatican I, historical obstacles, moral necessity (`CCC 36..38`)
  vaticanOneFirstPrincipleLastEndFromCreatedWorld : Prop
  naturalCapacityPrerequisiteForRevelation : Prop
  imagoDeiGroundsCapacityToWelcomeRevelation : Prop
  reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw : Prop
  historicalObstacleActive : ReasonObstacleKind → Prop
  revelationNeededForEaseCertaintyWithoutError : Prop
  epistemicOrdersDistinct : EpistemicOrder → Prop
  -- Analogical naming (`CCC 40..43`)
  limitedKnowledgeEntailsLimitedSpeech : Prop
  namingStartsFromCreaturelyModes : Prop
  creaturesBearDivineResemblance : Prop
  creaturesResembleAndReflectInfiniteCreator : Prop
  canNameGodFromCreaturePerfections : Prop
  godTranscendsAllCreatures : Prop
  continualApophaticPurificationNeeded : Prop
  humanWordsFallShortOfMystery : Prop
  languageReallyAttainsGod : Prop
  speechCannotExhaustInfiniteSimplicity : Prop
  maiorDissimilitudoAndApophaticRelation : Prop
  relationalNotQuidditativeGrasp : Prop
  triadicNamingStagesDistinct : TriadicNamingStage → Prop
  -- Unconstrained *In Brief* bridge targets (`CCC 44..49`)
  manIsReligiousBeingByNatureAndVocation : Prop
  comingFromGodGoingTowardGod : Prop
  livesFullyHumanLifeIffLivesBondWithGod : HumanPerson → Prop
  augustineCompleteUnionEndsSorrowAndTrials : Prop
  listeningToCreationAndConscienceYieldsGodCertainty : Prop
  churchTeachesOneTrueGodCreatorLordCertainty : Prop
  knownFromWorksByNaturalReasonLight : Prop
  gs36WithoutCreatorCreatureVanishes : Prop
  christLoveUrgesBringingLightToIgnorantAndRejectors : Prop

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
Section 1 introductory frame (`CCC 26`), verified independently of `CanonicalCapacityForGodBody`.
-/
def SectionOneBeliefIntro (M : CanonicalCapacityForGodModel) : Prop :=
  M.professesPersonalAndEcclesialCreed = true ∧
  M.faithIsResponseToSelfRevealingGod ∧
  M.revelationIlluminatesUltimateMeaning ∧
  M.fourPartCatechismStructurePlan ∧
  ∀ c : SectionOneChapter, M.coversSectionOneChapter c

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
@provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Body constraints scoped strictly to `CCC 27..43` (`inBriefBlock_01.bodyIds`) without
smuggling `IP-1040 .. IP-1046`.
-/
structure CanonicalCapacityForGodBody (M : CanonicalCapacityForGodModel) : Prop where
  /-- @provenance ccc_id=28 span=0..709 register=R4_PASTORAL -/
  pastoralAnchorsIntact :
    M.pastoralAnchors.length = 3 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39] ∧
    (∀ pa ∈ M.pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    M.liturgicalAnchor28.anchor.node.cccId = 28 ∧
    M.liturgicalAnchor28.disposesToOpenReception = true ∧
    M.liturgicalAnchor30.anchor.node.cccId = 30 ∧
    M.liturgicalAnchor30.disposesToOpenReception = true
  /-- @provenance ccc_id=27 span=0..226 register=R1_ONTOLOGY -/
  desireAndCreationForGod :
    ∀ h : M.HumanPerson, M.isHuman h →
      M.desireWrittenInHeart h ∧
      M.createdByAndForGod h ∧
      M.calledToCommunionWithGod h ∧
      M.findsTruthAndHappinessOnlyInGod h
  /-- @provenance ccc_id=27 span=227..517 register=R1_ONTOLOGY -/
  dignityAndSustenanceInLove :
    ∀ h : M.HumanPerson, M.isHuman h →
      M.dignityRootedInCommunionInvitation h ∧
      M.sustainedInExistenceByLove h
  /-- @provenance ccc_id=27 span=518..629 register=R1_ONTOLOGY -/
  fullTruthLifeRequiresFreeEntrustment :
    ∀ h : M.HumanPerson, M.isHuman h →
      M.livesFullyAccordingToTruth h → M.freelyAcknowledgesAndEntrusts h
  /-- @provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY -/
  sixCausesCanSeverVitalBond :
    M.vitalBondForgettableOrRejectable ∧
    ∀ c : BondRejectionCause, ∃ h : M.HumanPerson, M.isHuman h ∧ M.bondCanBeForgottenOrRejectedBy h c
  /-- @provenance ccc_id=27 span=518..629 register=R1_ONTOLOGY -/
  humanFreedomAndPrimarySustenance :
    M.humanFreedom.isAuthenticExercise = true ∧
    M.primaryCause.exNihilo = true ∧
    M.primaryCause.sustainsInBeing = true ∧
    M.secondaryAgent.sustainedByPrimary = true
  /-- @provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY -/
  twofoldDepartureAttained :
    M.convergingArgumentsYieldCertainty ∧
    M.distinctFromNaturalScienceProof = true ∧
    ∀ d : NaturalKnowledgeDeparture, M.attainsViaDeparture d
  /-- @provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY -/
  physicalWorldWay :
    M.physicalWorldPointsToOriginAndEnd ∧
    M.mutableBeautiesPointToImmutableBeauty = true
  /-- @provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY -/
  humanPersonAndSoulWay :
    M.conscienceAndInfiniteLongingDiscloseSoulSigns ∧
    M.spiritualSoulIrreducibleToMatterOriginatesOnlyInGod ∧
    M.humanAnthropology.isCanonical = true
  /-- @provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY -/
  participationAndFirstCause :
    M.worldAndPersonLackSelfPrinciple ∧
    M.worldAndHumanParticipateInBeingItself ∧
    M.certaintyOfFirstCauseAndFinalEndCalledGod ∧
    (M.attainsViaDeparture .physicalWorld →
      M.attainsViaDeparture .humanPerson →
      M.certaintyOfFirstCauseAndFinalEndCalledGod)
  /-- @provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY -/
  reasonAndFaithBoundary :
    M.naturalKnowledgeAttainsExistenceOfPersonalGod ∧
    M.intimacyRequiresRevelationAndGraceOfFaith ∧
    M.proofsPredisposeAndAgreeWithFaith ∧
    M.graceGift.gratuitouslyGiven = true
  /-- @provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY -/
  vaticanOneTeaching :
    M.vaticanOneFirstPrincipleLastEndFromCreatedWorld ∧
    M.naturalCapacityPrerequisiteForRevelation ∧
    M.imagoDeiGroundsCapacityToWelcomeRevelation
  /-- @provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY -/
  historicalObstaclesAndReason :
    M.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw ∧
    ∀ k : ReasonObstacleKind, M.historicalObstacleActive k
  /-- @provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY -/
  moralNecessityOfRevelation :
    M.revelationNeededForEaseCertaintyWithoutError ∧
    ∀ ord : EpistemicOrder, M.epistemicOrdersDistinct ord
  /-- @provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY -/
  limitedKnowledgeAndModes :
    M.limitedKnowledgeEntailsLimitedSpeech ∧
    M.namingStartsFromCreaturelyModes
  /-- @provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY -/
  creaturelyPerfectionGround :
    M.creaturesBearDivineResemblance ∧
    M.creaturesResembleAndReflectInfiniteCreator ∧
    M.canNameGodFromCreaturePerfections
  /-- @provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY -/
  transcendenceAndPurification :
    M.godTranscendsAllCreatures ∧
    M.continualApophaticPurificationNeeded ∧
    M.humanWordsFallShortOfMystery ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true
  /-- @provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY -/
  attainmentAndMaiorDissimilitudo :
    M.languageReallyAttainsGod ∧
    M.speechCannotExhaustInfiniteSimplicity ∧
    M.maiorDissimilitudoAndApophaticRelation ∧
    M.relationalNotQuidditativeGrasp ∧
    ∀ st : TriadicNamingStage, M.triadicNamingStagesDistinct st
  /-- @provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY -/
  analogicalWitnessesAndBridge :
    M.analogical.isCreator M.divineSubject ∧
    M.analogical.isCreature M.creatureSubject ∧
    M.analogical.analogicallyGood M.divineSubject ∧
    M.purifiedBridge.predicate = M.namedPredicate ∧
    M.purifiedBridge.creator = M.creatorProfile ∧
    M.purifiedBridge.creature = M.creatureProfile ∧
    M.purifiedBridge.divineAttributionValid = true ∧
    M.creatureProfile.isFinite = true ∧
    M.creatureProfile.isComposite = true

/-! ### Locked *In Brief* Target Predicates (`CCC 44..49`) -/

/-- @provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY -/
def InBrief44 (M : CanonicalCapacityForGodModel) : Prop :=
  (∀ h : M.HumanPerson, M.isHuman h → M.createdByAndForGod h) ∧
  M.manIsReligiousBeingByNatureAndVocation ∧
  M.comingFromGodGoingTowardGod ∧
  ∀ h : M.HumanPerson, M.isHuman h → M.livesFullyHumanLifeIffLivesBondWithGod h

/-- @provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY -/
def InBrief45 (M : CanonicalCapacityForGodModel) : Prop :=
  (∀ h : M.HumanPerson, M.isHuman h → M.dignityRootedInCommunionInvitation h) ∧
  (∀ h : M.HumanPerson, M.isHuman h →
    M.calledToCommunionWithGod h ∧ M.findsTruthAndHappinessOnlyInGod h) ∧
  M.augustineCompleteUnionEndsSorrowAndTrials

/-- @provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY -/
def InBrief46 (M : CanonicalCapacityForGodModel) : Prop :=
  M.convergingArgumentsYieldCertainty ∧
  M.listeningToCreationAndConscienceYieldsGodCertainty ∧
  M.certaintyOfFirstCauseAndFinalEndCalledGod

/-- @provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY -/
def InBrief47 (M : CanonicalCapacityForGodModel) : Prop :=
  M.vaticanOneFirstPrincipleLastEndFromCreatedWorld ∧
  M.churchTeachesOneTrueGodCreatorLordCertainty ∧
  M.knownFromWorksByNaturalReasonLight

/-- @provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY -/
def InBrief48 (M : CanonicalCapacityForGodModel) : Prop :=
  M.canNameGodFromCreaturePerfections ∧
  M.creaturesBearDivineResemblance ∧
  M.creaturesResembleAndReflectInfiniteCreator ∧
  M.languageReallyAttainsGod ∧
  M.humanWordsFallShortOfMystery ∧
  M.speechCannotExhaustInfiniteSimplicity ∧
  M.limitedKnowledgeEntailsLimitedSpeech ∧
  M.purifiedBridge.divineAttributionValid = true

/-- @provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY -/
def InBrief49 (M : CanonicalCapacityForGodModel) : Prop :=
  M.gs36WithoutCreatorCreatureVanishes ∧
  M.christLoveUrgesBringingLightToIgnorantAndRejectors

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Master *In Brief* summary bundle for `CCC 44..49` (`inBriefBlock_01`).
-/
structure CapacityForGodInBriefPredicates (M : CanonicalCapacityForGodModel) : Prop where
  ib44 : InBrief44 M
  ib45 : InBrief45 M
  ib46 : InBrief46 M
  ib47 : InBrief47 M
  ib48 : InBrief48 M
  ib49 : InBrief49 M

/-! ## Section 3: Anti-Univocity, Soul Irreducibility & Epistemic Order Theorems -/

/--
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Anti-univocity theorem: Creator and creature never collapse, creaturely finitude
never leaks univocally to God, and `namedPredicate` is apophatically purified.
-/
theorem adjudicated_capacity_blocks_univocal_leak
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    M.divineSubject ≠ M.creatureSubject ∧
    ¬ (∀ x : M.analogical.Entity,
        M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
    DomainSubject.divine M.creatorProfile ≠ DomainSubject.creature M.creatureProfile ∧
    M.namedPredicate.isProperlyPurified = true ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true := by
  have hb := hBody.analogicalWitnessesAndBridge
  have hsep := analogical_separates_creator_and_creature M.analogical hb.1 hb.2.1
  have hblk := analogical_blocks_univocal_leak M.analogical hb.1 hb.2.2.1
  have hpur := M.purifiedBridge.purifiedFromFinitude hb.2.2.2.2.2.2.1
  rw [hb.2.2.2.1, hb.2.2.2.2.1] at hpur
  exact ⟨hsep, hblk, creator_ne_creature M.creatorProfile M.creatureProfile, hpur⟩

/--
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
Anti-materialism and anti-traducianism theorem (`CCC 33` via `Kernel.CreedExt`):
the spiritual soul is created immediately by God, immortal, and one with the body.
-/
theorem adjudicated_capacity_soul_irreducible_to_matter
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    M.humanAnthropology.soulOrigin = .immediateCreationByGod ∧
    M.humanAnthropology.soulOrigin ≠ .parentalGeneration ∧
    M.humanAnthropology.soulOrigin ≠ .preexistentEmanation ∧
    M.humanAnthropology.soulIsImmortal = true ∧
    M.humanAnthropology.formsSingleHumanNature = true := by
  have hc := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanAnthropology hBody.humanPersonAndSoulWay.2.2
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2, hc.1⟩

/--
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
Anti-fideism and anti-rationalism theorem: natural reason attains Creator certainty,
while intimacy requires revelation and grace and ease requires divine illumination.
-/
theorem adjudicated_capacity_separates_epistemic_orders
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith ∧
    NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson ∧
    M.vaticanOneFirstPrincipleLastEndFromCreatedWorld ∧
    M.intimacyRequiresRevelationAndGraceOfFaith ∧
    M.revelationNeededForEaseCertaintyWithoutError ∧
    M.graceGift.gratuitouslyGiven = true := by
  refine ⟨?_, ?_,
    hBody.vaticanOneTeaching.1,
    hBody.reasonAndFaithBoundary.2.1,
    hBody.moralNecessityOfRevelation.1,
    hBody.reasonAndFaithBoundary.2.2.2⟩
  · intro heq; cases heq
  · intro heq; cases heq

/-! ## Section 4: Audited *In Brief* Entailments (`IP-1040 .. IP-1046`) -/

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
Entailment of `InBrief44` explicitly requiring `IP-1040` and `IP-1041`.
-/
theorem body_entails_inBrief44
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1040 : ReligiousVocationAndOriginBridge
      (∀ h : M.HumanPerson, M.isHuman h → M.createdByAndForGod h)
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.worldAndHumanParticipateInBeingItself
      M.manIsReligiousBeingByNatureAndVocation
      M.comingFromGodGoingTowardGod)
    (hip1041 : FullyHumanLifeVitalBondBridge
      M.HumanPerson M.isHuman M.livesFullyAccordingToTruth M.freelyAcknowledgesAndEntrusts
      M.vitalBondForgettableOrRejectable M.livesFullyHumanLifeIffLivesBondWithGod) :
    InBrief44 M := by
  have hcre : ∀ h : M.HumanPerson, M.isHuman h → M.createdByAndForGod h :=
    fun h hh => (hBody.desireAndCreationForGod h hh).2.1
  exact ⟨hcre,
    hip1040.creationAndQuestToReligiousNatureVocation hcre hBody.pastoralAnchorsIntact.2.1,
    hip1040.participationToOriginAndDestiny hBody.participationAndFirstCause.2.1 hcre,
    hip1041.truthLifeAndVitalBondToFullyHumanLife
      hBody.fullTruthLifeRequiresFreeEntrustment hBody.sixCausesCanSeverVitalBond.1⟩

/--
@provenance ccc_id=27 span=120..226 register=R1_ONTOLOGY
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY
Entailment of `InBrief45` explicitly requiring `IP-1042`.
-/
theorem body_entails_inBrief45
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1042 : AugustinianEschatologicalUnionBridge
      M.HumanPerson M.isHuman M.findsTruthAndHappinessOnlyInGod
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.augustineCompleteUnionEndsSorrowAndTrials) :
    InBrief45 M :=
  ⟨fun h hh => (hBody.dignityAndSustenanceInLove h hh).1,
   fun h hh =>
     ⟨(hBody.desireAndCreationForGod h hh).2.2.1,
      (hBody.desireAndCreationForGod h hh).2.2.2⟩,
   hip1042.communionHappinessToEschatologicalFullness
     (fun h hh => (hBody.desireAndCreationForGod h hh).2.2.2)
     hBody.pastoralAnchorsIntact.2.1⟩

/--
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=32 span=0..878 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY
Entailment of `InBrief46` explicitly requiring `IP-1043`.
-/
theorem body_entails_inBrief46
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1043 : CreationAndConscienceListeningBridge
      M.convergingArgumentsYieldCertainty
      M.physicalWorldPointsToOriginAndEnd
      M.conscienceAndInfiniteLongingDiscloseSoulSigns
      M.certaintyOfFirstCauseAndFinalEndCalledGod
      M.listeningToCreationAndConscienceYieldsGodCertainty) :
    InBrief46 M :=
  ⟨hBody.twofoldDepartureAttained.1,
   hip1043.twofoldWaysToListeningSynthesis
     hBody.twofoldDepartureAttained.1
     hBody.physicalWorldWay.1
     hBody.humanPersonAndSoulWay.1
     hBody.participationAndFirstCause.2.2.1,
   hBody.participationAndFirstCause.2.2.1⟩

/--
@provenance ccc_id=34 span=140..366 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=94..412 register=R1_ONTOLOGY
@provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY
Entailment of `InBrief47` explicitly requiring `IP-1044`.
-/
theorem body_entails_inBrief47
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1044 : VaticanICanonTwoCreatorLordBridge
      M.vaticanOneFirstPrincipleLastEndFromCreatedWorld
      M.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw
      M.certaintyOfFirstCauseAndFinalEndCalledGod
      M.churchTeachesOneTrueGodCreatorLordCertainty
      M.knownFromWorksByNaturalReasonLight) :
    InBrief47 M := by
  have hcan := hip1044.deiFiliusCh2ToCanon2CreatorAndLord
    hBody.vaticanOneTeaching.1
    hBody.historicalObstaclesAndReason.1
    hBody.participationAndFirstCause.2.2.1
  exact ⟨hBody.vaticanOneTeaching.1, hcan.1, hcan.2⟩

/--
@provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
@provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief48` from `CCC 40..43`.
-/
theorem body_directly_entails_inBrief48
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    InBrief48 M :=
  ⟨hBody.creaturelyPerfectionGround.2.2,
   hBody.creaturelyPerfectionGround.1,
   hBody.creaturelyPerfectionGround.2.1,
   hBody.attainmentAndMaiorDissimilitudo.1,
   hBody.transcendenceAndPurification.2.2.1,
   hBody.attainmentAndMaiorDissimilitudo.2.1,
   hBody.limitedKnowledgeAndModes.1,
   hBody.analogicalWitnessesAndBridge.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=27 span=357..517 register=R1_ONTOLOGY
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=39 span=0..282 register=R4_PASTORAL
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Entailment of `InBrief49` explicitly requiring `IP-1045` and `IP-1046`.
-/
theorem body_entails_inBrief49
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1045 : GaudiumEtSpes36ContingencyBridge
      M.HumanPerson M.isHuman M.sustainedInExistenceByLove
      M.worldAndHumanParticipateInBeingItself M.primaryCause.sustainsInBeing
      M.gs36WithoutCreatorCreatureVanishes)
    (hip1046 : ChristologicalMissionaryCharityBridge
      M.vitalBondForgettableOrRejectable
      M.revelationNeededForEaseCertaintyWithoutError
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.christLoveUrgesBringingLightToIgnorantAndRejectors) :
    InBrief49 M :=
  ⟨hip1045.creativeSustenanceToCounterfactualVanishing
     (fun h hh => (hBody.dignityAndSustenanceInLove h hh).2)
     hBody.participationAndFirstCause.2.1
     hBody.humanFreedomAndPrimarySustenance.2.2.1,
   hip1046.pastoralDialogueAndRejectionToChristLoveMission
     hBody.sixCausesCanSeverVitalBond.1
     hBody.moralNecessityOfRevelation.1
     hBody.pastoralAnchorsIntact.2.1⟩

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Master *In Brief* entailment deriving all six summaries (`CCC 44..49`) in
`CapacityForGodInBriefPredicates M` from `CanonicalCapacityForGodBody M` plus
explicitly enumerated implicit premises `IP-1040 .. IP-1046`.
-/
theorem body_entails_capacity_inBrief
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hip1040 : ReligiousVocationAndOriginBridge
      (∀ h : M.HumanPerson, M.isHuman h → M.createdByAndForGod h)
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.worldAndHumanParticipateInBeingItself
      M.manIsReligiousBeingByNatureAndVocation
      M.comingFromGodGoingTowardGod)
    (hip1041 : FullyHumanLifeVitalBondBridge
      M.HumanPerson M.isHuman M.livesFullyAccordingToTruth M.freelyAcknowledgesAndEntrusts
      M.vitalBondForgettableOrRejectable M.livesFullyHumanLifeIffLivesBondWithGod)
    (hip1042 : AugustinianEschatologicalUnionBridge
      M.HumanPerson M.isHuman M.findsTruthAndHappinessOnlyInGod
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.augustineCompleteUnionEndsSorrowAndTrials)
    (hip1043 : CreationAndConscienceListeningBridge
      M.convergingArgumentsYieldCertainty
      M.physicalWorldPointsToOriginAndEnd
      M.conscienceAndInfiniteLongingDiscloseSoulSigns
      M.certaintyOfFirstCauseAndFinalEndCalledGod
      M.listeningToCreationAndConscienceYieldsGodCertainty)
    (hip1044 : VaticanICanonTwoCreatorLordBridge
      M.vaticanOneFirstPrincipleLastEndFromCreatedWorld
      M.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw
      M.certaintyOfFirstCauseAndFinalEndCalledGod
      M.churchTeachesOneTrueGodCreatorLordCertainty
      M.knownFromWorksByNaturalReasonLight)
    (hip1045 : GaudiumEtSpes36ContingencyBridge
      M.HumanPerson M.isHuman M.sustainedInExistenceByLove
      M.worldAndHumanParticipateInBeingItself M.primaryCause.sustainsInBeing
      M.gs36WithoutCreatorCreatureVanishes)
    (hip1046 : ChristologicalMissionaryCharityBridge
      M.vitalBondForgettableOrRejectable
      M.revelationNeededForEaseCertaintyWithoutError
      (M.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
      M.christLoveUrgesBringingLightToIgnorantAndRejectors) :
    CapacityForGodInBriefPredicates M :=
  { ib44 := body_entails_inBrief44 M hBody hip1040 hip1041
    ib45 := body_entails_inBrief45 M hBody hip1042
    ib46 := body_entails_inBrief46 M hBody hip1043
    ib47 := body_entails_inBrief47 M hBody hip1044
    ib48 := body_directly_entails_inBrief48 M hBody
    ib49 := body_entails_inBrief49 M hBody hip1045 hip1046 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/-- Project `CanonicalCapacityForGodModel` into `BlindA.SectionOneBeliefFrame` (`CCC 26`). -/
def toBlindAIntro
    (M : CanonicalCapacityForGodModel) (hIntro : SectionOneBeliefIntro M) :
    FormalCCC.BlindA.Pillar1.CapacityForGod.SectionOneBeliefFrame where
  professesPersonalAndEcclesialCreed := true
  faithIsResponseToSelfRevealingGod := true
  bringsSuperabundantLightForUltimateMeaning := true
  coversChapter := M.coversSectionOneChapter
  coversAllThreeChapters := hIntro.2.2.2.2

/-- Project `CanonicalCapacityForGodModel` into `BlindA.CapacityForGodBodyDoctrine` (`CCC 27..43`). -/
def toBlindADoctrine
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    FormalCCC.BlindA.Pillar1.CapacityForGod.CapacityForGodBodyDoctrine where
  desire :=
    { HumanPerson := M.HumanPerson
      isHuman := M.isHuman
      desireWrittenInHeart := M.desireWrittenInHeart
      createdByAndForGod := M.createdByAndForGod
      sustainedInExistenceByLove := M.sustainedInExistenceByLove
      calledToCommunionWithGod := M.calledToCommunionWithGod
      freelyAcknowledgesAndEntrusts := M.freelyAcknowledgesAndEntrusts
      livesFullyAccordingToTruth := M.livesFullyAccordingToTruth
      findsTruthAndHappinessOnlyInGod := M.findsTruthAndHappinessOnlyInGod
      bondCanBeForgottenOrRejectedBy := M.bondCanBeForgottenOrRejectedBy
      desireAndCreationForGod := hBody.desireAndCreationForGod
      dignityAndSustenanceInLove := fun h hh => (hBody.dignityAndSustenanceInLove h hh).2
      fullTruthLifeRequiresFreeEntrustment := hBody.fullTruthLifeRequiresFreeEntrustment
      sixCausesCanSeverVitalBond := hBody.sixCausesCanSeverVitalBond.2 }
  ways :=
    { convergingArgumentsYieldCertainty := true
      distinctFromNaturalScienceProof := M.distinctFromNaturalScienceProof
      attainsViaDeparture := M.attainsViaDeparture
      twofoldDepartureAttained := hBody.twofoldDepartureAttained.2.2
      physicalWorldPointsToOriginAndEnd := true
      mutableBeautiesPointToImmutableBeauty := M.mutableBeautiesPointToImmutableBeauty
      conscienceAndInfiniteLongingDiscloseSoulSigns := true
      spiritualSoulIrreducibleToMatterOriginatesOnlyInGod := true
      worldAndHumanParticipateInBeingItself := true
      certaintyOfFirstCauseAndFinalEndCalledGod := M.certaintyOfFirstCauseAndFinalEndCalledGod
      naturalKnowledgeAttainsExistenceOfPersonalGod := M.naturalKnowledgeAttainsExistenceOfPersonalGod
      intimacyRequiresRevelationAndGraceOfFaith := true
      proofsPredisposeAndAgreeWithFaith := true
      waysGroundFirstCauseCertainty := hBody.participationAndFirstCause.2.2.2 }
  obstacles :=
    { vaticanOneFirstPrincipleLastEndFromCreatedWorld :=
        M.vaticanOneFirstPrincipleLastEndFromCreatedWorld
      imagoDeiGroundsCapacityToWelcomeRevelation := true
      reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw := true
      historicalObstacleActive := M.historicalObstacleActive
      allFourObstaclesAffirmed := hBody.historicalObstaclesAndReason.2
      revelationNeededForEaseCertaintyWithoutError := true }
  analogy :=
    { system := M.analogical
      perfectionBridge := M.purifiedBridge
      limitedKnowledgeEntailsLimitedLanguage := true
      creaturesResembleAndReflectInfiniteCreator := true
      canNameGodFromCreaturePerfections := M.canNameGodFromCreaturePerfections
      godTranscendsAllCreaturesAndLanguageMustBePurified := true
      humanWordsFallShortOfMystery := M.humanWordsFallShortOfMystery
      languageReallyAttainsGodButNotInfiniteSimplicity := M.languageReallyAttainsGod
      maiorDissimilitudoAndApophaticRelation := M.maiorDissimilitudoAndApophaticRelation
      bridgePurifiedAndInfinite := by
        have hbr := hBody.analogicalWitnessesAndBridge
        have hpur := M.purifiedBridge.purifiedFromFinitude hbr.2.2.2.2.2.2.1
        have hfin : M.purifiedBridge.creature.isFinite = true := by
          rw [hbr.2.2.2.2.2.1]; exact hbr.2.2.2.2.2.2.2.1
        have hcomp : M.purifiedBridge.creature.isComposite = true := by
          rw [hbr.2.2.2.2.2.1]; exact hbr.2.2.2.2.2.2.2.2
        exact ⟨hbr.2.2.2.2.2.2.1, hpur.1, hpur.2.1, hpur.2.2, hfin, hcomp⟩ }
  manIsReligiousBeingByNatureAndVocation := M.manIsReligiousBeingByNatureAndVocation
  comingFromGodGoingTowardGod := M.comingFromGodGoingTowardGod
  livesFullyHumanLifeIffLivesBondWithGod := M.livesFullyHumanLifeIffLivesBondWithGod
  augustineCompleteUnionEndsSorrowAndTrials := M.augustineCompleteUnionEndsSorrowAndTrials
  listeningToCreationAndConscienceYieldsGodCertainty :=
    M.listeningToCreationAndConscienceYieldsGodCertainty
  churchTeachesOneTrueCreatorLordKnownFromWorksByReason :=
    M.churchTeachesOneTrueGodCreatorLordCertainty ∧ M.knownFromWorksByNaturalReasonLight
  gs36WithoutCreatorCreatureVanishes := M.gs36WithoutCreatorCreatureVanishes
  christLoveUrgesBringingLightToIgnorantAndRejectors :=
    M.christLoveUrgesBringingLightToIgnorantAndRejectors
  bodyCoreFlagsHold :=
    ⟨rfl, hBody.twofoldDepartureAttained.2.1, rfl, hBody.physicalWorldWay.2,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyCorePropsHold :=
    ⟨hBody.participationAndFirstCause.2.2.1,
     hBody.reasonAndFaithBoundary.1,
     hBody.vaticanOneTeaching.1,
     hBody.creaturelyPerfectionGround.2.2,
     hBody.transcendenceAndPurification.2.2.1,
     hBody.attainmentAndMaiorDissimilitudo.1,
     hBody.attainmentAndMaiorDissimilitudo.2.2.1⟩

/-- Project `CanonicalCapacityForGodModel` into `BlindB.CapacitySystem`. -/
def toBlindBSystem
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    FormalCCC.BlindB.Pillar1.CapacityForGod.CapacitySystem where
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineSubject := M.divineSubject
  creatureSubject := M.creatureSubject
  namedPredicate := M.namedPredicate
  purifiedBridge := M.purifiedBridge
  primaryCause := M.primaryCause
  secondaryAgent := M.secondaryAgent
  humanAnthropology := M.humanAnthropology
  humanFreedom := M.humanFreedom
  graceGift := M.graceGift
  faithRespondsToSelfDisclosingGod := M.faithIsResponseToSelfRevealingGod
  revelationIlluminatesUltimateMeaning := M.revelationIlluminatesUltimateMeaning
  fourPartCatechismStructurePlan := M.fourPartCatechismStructurePlan
  desireInscribedInHeart := ∀ h : M.HumanPerson, M.isHuman h → M.desireWrittenInHeart h
  createdByGodAndForGod := ∀ h : M.HumanPerson, M.isHuman h → M.createdByAndForGod h
  godContinuouslyDrawsHuman := ∀ h : M.HumanPerson, M.isHuman h → M.calledToCommunionWithGod h
  truthAndHappinessOnlyInGod :=
    ∀ h : M.HumanPerson, M.isHuman h → M.findsTruthAndHappinessOnlyInGod h
  dignityRootedInCommunionInvitation :=
    ∀ h : M.HumanPerson, M.isHuman h → M.dignityRootedInCommunionInvitation h
  sustainedInBeingByCreativeLove :=
    ∀ h : M.HumanPerson, M.isHuman h → M.sustainedInExistenceByLove h
  authenticLifeRequiresFreeEntrustment :=
    ∀ h : M.HumanPerson, M.isHuman h →
      M.livesFullyAccordingToTruth h → M.freelyAcknowledgesAndEntrusts h
  vitalBondForgettableOrRejectable := M.vitalBondForgettableOrRejectable
  rejectionCauses := fun f =>
    ∃ h : M.HumanPerson, M.isHuman h ∧ M.bondCanBeForgottenOrRejectedBy h (causeBToA f)
  pastoralAnchorQuest := M.pastoralAnchors[0]'(by rw [hBody.pastoralAnchorsIntact.1]; decide)
  pastoralAnchorRestlessHeart := M.pastoralAnchors[1]'(by rw [hBody.pastoralAnchorsIntact.1]; decide)
  pastoralAnchorDialogue := M.pastoralAnchors[2]'(by rw [hBody.pastoralAnchorsIntact.1]; decide)
  convergingArgumentsYieldTruthCertainty := M.convergingArgumentsYieldCertainty
  twofoldStartingPointAvailable := fun a => M.attainsViaDeparture (depBToA a)
  worldFeaturesPointToOriginAndEnd := M.physicalWorldPointsToOriginAndEnd
  personSignsPointToSpiritualSoul := M.conscienceAndInfiniteLongingDiscloseSoulSigns
  soulOriginSolelyInGod := M.spiritualSoulIrreducibleToMatterOriginatesOnlyInGod
  worldAndPersonLackSelfPrinciple := M.worldAndPersonLackSelfPrinciple
  participatesInUncausedBeing := M.worldAndHumanParticipateInBeingItself
  knowableFirstCauseAndFinalEnd := M.certaintyOfFirstCauseAndFinalEndCalledGod
  facultiesKnowPersonalGodExistence := M.naturalKnowledgeAttainsExistenceOfPersonalGod
  intimacyRequiresRevelationAndFaithGrace := M.intimacyRequiresRevelationAndGraceOfFaith
  argumentsPredisposeAndHarmonizeWithFaith := M.proofsPredisposeAndAgreeWithFaith
  churchTeachesNaturalCertaintyFromWorld := M.vaticanOneFirstPrincipleLastEndFromCreatedWorld
  naturalCapacityPrerequisiteForRevelation := M.naturalCapacityPrerequisiteForRevelation
  capacityGroundedInImagoDei := M.imagoDeiGroundsCapacityToWelcomeRevelation
  reasonCapableOfGodAndNaturalLaw := M.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw
  historicalObstaclesImpedeReason := fun o => M.historicalObstacleActive (obsBToA o)
  revelationNeededForMoralAndSupraRationalEase := M.revelationNeededForEaseCertaintyWithoutError
  epistemicOrdersDistinct := M.epistemicOrdersDistinct
  limitedKnowledgeEntailsLimitedSpeech := M.limitedKnowledgeEntailsLimitedSpeech
  namingStartsFromCreaturelyModes := M.namingStartsFromCreaturelyModes
  creaturesBearDivineResemblance := M.creaturesBearDivineResemblance
  creaturelyPerfectionsReflectInfinite := M.creaturesResembleAndReflectInfiniteCreator
  canNameGodFromCreaturePerfections := M.canNameGodFromCreaturePerfections
  godTranscendsEveryCreature := M.godTranscendsAllCreatures
  continualApophaticPurificationNeeded := M.continualApophaticPurificationNeeded
  humanWordsFallShortOfMystery := M.humanWordsFallShortOfMystery
  humanSpeechReallyAttainsGod := M.languageReallyAttainsGod
  speechCannotExhaustInfiniteSimplicity := M.speechCannotExhaustInfiniteSimplicity
  maiorDissimilitudoBetweenCreatorCreature := M.maiorDissimilitudoAndApophaticRelation
  relationalNotQuidditativeGrasp := M.relationalNotQuidditativeGrasp
  triadicNamingStagesDistinct := M.triadicNamingStagesDistinct
  humanReligiousByNatureAndVocation := M.manIsReligiousBeingByNatureAndVocation
  originatingFromAndMovingTowardGod := M.comingFromGodGoingTowardGod
  fullyHumanLifeViaFreeBond :=
    ∀ h : M.HumanPerson, M.isHuman h → M.livesFullyHumanLifeIffLivesBondWithGod h
  madeForCommunionFindingHappiness :=
    ∀ h : M.HumanPerson, M.isHuman h →
      M.calledToCommunionWithGod h ∧ M.findsTruthAndHappinessOnlyInGod h
  completeUnionEndsSorrowAndTrials := M.augustineCompleteUnionEndsSorrowAndTrials
  listeningToCreationAndConscienceYieldsCertainty :=
    M.listeningToCreationAndConscienceYieldsGodCertainty
  certaintyOfGodAsCauseAndEndOfAll := M.certaintyOfFirstCauseAndFinalEndCalledGod
  churchTeachesOneTrueGodCreatorLordCertainty := M.churchTeachesOneTrueGodCreatorLordCertainty
  knownFromWorksByNaturalReasonLight := M.knownFromWorksByNaturalReasonLight
  reallyNameGodFromCreatureLikenesses := M.canNameGodFromCreaturePerfections
  limitedLanguageCannotExhaustMystery := M.humanWordsFallShortOfMystery
  withoutCreatorCreatureVanishes := M.gs36WithoutCreatorCreatureVanishes
  christLoveUrgesWitnessToNonBelievers := M.christLoveUrgesBringingLightToIgnorantAndRejectors

theorem canonicalBody_implies_blindB
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    FormalCCC.BlindB.Pillar1.CapacityForGod.CapacityBody (toBlindBSystem M hBody) := by
  rcases hBody.pastoralAnchorsIntact with ⟨hlen, hmap, hbounds, _⟩
  have hlist :
      ∃ pa0 pa1 pa2 : PastoralAnchor,
        M.pastoralAnchors = [pa0, pa1, pa2] ∧
        pa0.node.cccId = 28 ∧ pa1.node.cccId = 30 ∧ pa2.node.cccId = 39 := by
    cases hpa : M.pastoralAnchors with
    | nil => simp [hpa] at hlen
    | cons a0 r0 =>
      cases r0 with
      | nil => simp [hpa] at hlen
      | cons a1 r1 =>
        cases r1 with
        | nil => simp [hpa] at hlen
        | cons a2 r2 =>
          cases r2 with
          | nil =>
            rw [hpa] at hmap
            simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
            exact ⟨a0, a1, a2, rfl, hmap.1, hmap.2.1, hmap.2.2.1⟩
          | cons _ _ => simp [hpa] at hlen
  rcases hlist with ⟨pa0, pa1, pa2, hpaeq, hid0, hid1, hid2⟩
  have ha0 : pa0 = M.pastoralAnchors[0]'(by rw [hlen]; decide) := by simp [hpaeq]
  have ha1 : pa1 = M.pastoralAnchors[1]'(by rw [hlen]; decide) := by simp [hpaeq]
  have ha2 : pa2 = M.pastoralAnchors[2]'(by rw [hlen]; decide) := by simp [hpaeq]
  have hb0 := hbounds pa0 (by rw [hpaeq]; exact List.mem_cons_self)
  have hb1 := hbounds pa1 (by rw [hpaeq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hb2 := hbounds pa2
    (by rw [hpaeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine
    { desireAndBond :=
        { desireAndCreation :=
            ⟨fun h hh => (hBody.desireAndCreationForGod h hh).1,
             fun h hh => (hBody.desireAndCreationForGod h hh).2.1,
             fun h hh => (hBody.desireAndCreationForGod h hh).2.2.1,
             fun h hh => (hBody.desireAndCreationForGod h hh).2.2.2⟩
          communionAndFreeResponse :=
            ⟨fun h hh => (hBody.dignityAndSustenanceInLove h hh).1,
             fun h hh => (hBody.dignityAndSustenanceInLove h hh).2,
             hBody.fullTruthLifeRequiresFreeEntrustment,
             hBody.humanFreedomAndPrimarySustenance.1,
             hBody.humanFreedomAndPrimarySustenance.2.2.1⟩
          rejectionPossibilityAndCauses :=
            ⟨hBody.sixCausesCanSeverVitalBond.1,
             fun f => hBody.sixCausesCanSeverVitalBond.2 (causeBToA f)⟩ }
      pastoralAnchors :=
        { anchor28Valid := ⟨?_, ?_, ?_, ?_⟩
          anchor30Valid := ⟨?_, ?_, ?_, ?_⟩
          anchor39Valid := ⟨?_, ?_, ?_, ?_⟩ }
      naturalWays :=
        { convergingWays :=
            ⟨hBody.twofoldDepartureAttained.1,
             fun a => hBody.twofoldDepartureAttained.2.2 (depBToA a)⟩
          wayOfPhysicalCosmos := hBody.physicalWorldWay.1
          wayOfHumanPerson :=
            ⟨hBody.humanPersonAndSoulWay.1,
             hBody.humanPersonAndSoulWay.2.1,
             hBody.humanPersonAndSoulWay.2.2⟩
          metaphysicalParticipation :=
            ⟨hBody.participationAndFirstCause.1,
             hBody.participationAndFirstCause.2.1,
             hBody.participationAndFirstCause.2.2.1,
             hBody.humanFreedomAndPrimarySustenance.2.1,
             hBody.humanFreedomAndPrimarySustenance.2.2.2⟩ }
      reasonScope :=
        { reasonAndFaithDistinction :=
            ⟨hBody.reasonAndFaithBoundary.1,
             hBody.reasonAndFaithBoundary.2.1,
             hBody.reasonAndFaithBoundary.2.2.1,
             hBody.reasonAndFaithBoundary.2.2.2⟩
          vaticanINaturalCertainty := hBody.vaticanOneTeaching
          historicalImpediments :=
            ⟨hBody.historicalObstaclesAndReason.1,
             fun o => hBody.historicalObstaclesAndReason.2 (obsBToA o)⟩
          moralNecessityOfRevelation := hBody.moralNecessityOfRevelation }
      analogicalNaming :=
        { isCreatorWitness := hBody.analogicalWitnessesAndBridge.1
          isCreatureWitness := hBody.analogicalWitnessesAndBridge.2.1
          creatorAnalogicalGood := hBody.analogicalWitnessesAndBridge.2.2.1
          limitedKnowledgeAndModes := hBody.limitedKnowledgeAndModes
          creaturelyPerfectionGround := hBody.creaturelyPerfectionGround
          transcendenceAndPurification := hBody.transcendenceAndPurification
          attainmentAndMaiorDissimilitudo := hBody.attainmentAndMaiorDissimilitudo
          bridgeIntegrity :=
            ⟨hBody.analogicalWitnessesAndBridge.2.2.2.1,
             hBody.analogicalWitnessesAndBridge.2.2.2.2.1,
             hBody.analogicalWitnessesAndBridge.2.2.2.2.2.1,
             hBody.analogicalWitnessesAndBridge.2.2.2.2.2.2.1⟩ } }
  all_goals dsimp [toBlindBSystem]
  · rw [← ha0]; exact hid0
  · rw [← ha0]; exact hb0.2.2.2
  · rw [← ha0]; exact pa0.validNode
  · rw [← ha0]; exact pa0.validSpan
  · rw [← ha1]; exact hid1
  · rw [← ha1]; exact hb1.2.2.2
  · rw [← ha1]; exact pa1.validNode
  · rw [← ha1]; exact pa1.validSpan
  · rw [← ha2]; exact hid2
  · rw [← ha2]; exact hb2.2.2.2
  · rw [← ha2]; exact pa2.validNode
  · rw [← ha2]; exact pa2.validSpan

theorem canonicalIntro_implies_blindB
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M)
    (hIntro : SectionOneBeliefIntro M) :
    FormalCCC.BlindB.Pillar1.CapacityForGod.ProfessionOfFaithIntro (toBlindBSystem M hBody) :=
  { faithResponseAndMeaningLight := ⟨hIntro.2.1, hIntro.2.2.1, hIntro.2.2.2.1⟩ }

/-- Lift `BlindB.CapacitySystem` into `CanonicalCapacityForGodModel`. -/
def blindBToCanonical
    (S : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacitySystem)
    (hB : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacityBody S) :
    CanonicalCapacityForGodModel :=
  let crp : CreatureDomain := { S.creatureProfile with isFinite := true, isComposite := true }
  { HumanPerson := Bool
    analogical := S.analogical
    creatorProfile := S.creatorProfile
    creatureProfile := crp
    divineSubject := S.divineSubject
    creatureSubject := S.creatureSubject
    namedPredicate := S.namedPredicate
    purifiedBridge :=
      { predicate := S.namedPredicate
        creator := S.creatorProfile
        creature := crp
        divineAttributionValid := true
        purifiedFromFinitude := fun _ => by
          have hpur := S.purifiedBridge.purifiedFromFinitude
            hB.analogicalNaming.bridgeIntegrity.2.2.2
          rw [hB.analogicalNaming.bridgeIntegrity.1,
            hB.analogicalNaming.bridgeIntegrity.2.1] at hpur
          exact hpur }
    primaryCause := S.primaryCause
    secondaryAgent := S.secondaryAgent
    humanAnthropology := S.humanAnthropology
    humanFreedom := S.humanFreedom
    graceGift := S.graceGift
    pastoralAnchors := [S.pastoralAnchorQuest, S.pastoralAnchorRestlessHeart, S.pastoralAnchorDialogue]
    liturgicalAnchor28 := adjLiturgicalAnchor_28
    liturgicalAnchor30 := adjLiturgicalAnchor_30
    professesPersonalAndEcclesialCreed := true
    faithIsResponseToSelfRevealingGod := S.faithRespondsToSelfDisclosingGod
    revelationIlluminatesUltimateMeaning := S.revelationIlluminatesUltimateMeaning
    fourPartCatechismStructurePlan := S.fourPartCatechismStructurePlan
    coversSectionOneChapter := fun _ => True
    isHuman := fun _ => True
    desireWrittenInHeart := fun _ => S.desireInscribedInHeart
    createdByAndForGod := fun _ => S.createdByGodAndForGod
    sustainedInExistenceByLove := fun _ => S.sustainedInBeingByCreativeLove
    calledToCommunionWithGod := fun _ => S.godContinuouslyDrawsHuman
    freelyAcknowledgesAndEntrusts := fun _ => S.authenticLifeRequiresFreeEntrustment
    livesFullyAccordingToTruth := fun _ => S.authenticLifeRequiresFreeEntrustment
    findsTruthAndHappinessOnlyInGod := fun _ => S.truthAndHappinessOnlyInGod
    dignityRootedInCommunionInvitation := fun _ => S.dignityRootedInCommunionInvitation
    vitalBondForgettableOrRejectable := S.vitalBondForgettableOrRejectable
    bondCanBeForgottenOrRejectedBy := fun _ c => S.rejectionCauses (causeAToB c)
    convergingArgumentsYieldCertainty := S.convergingArgumentsYieldTruthCertainty
    distinctFromNaturalScienceProof := true
    attainsViaDeparture := fun d => S.twofoldStartingPointAvailable (depAToB d)
    physicalWorldPointsToOriginAndEnd := S.worldFeaturesPointToOriginAndEnd
    mutableBeautiesPointToImmutableBeauty := true
    conscienceAndInfiniteLongingDiscloseSoulSigns := S.personSignsPointToSpiritualSoul
    spiritualSoulIrreducibleToMatterOriginatesOnlyInGod := S.soulOriginSolelyInGod
    worldAndPersonLackSelfPrinciple := S.worldAndPersonLackSelfPrinciple
    worldAndHumanParticipateInBeingItself := S.participatesInUncausedBeing
    certaintyOfFirstCauseAndFinalEndCalledGod := S.knowableFirstCauseAndFinalEnd
    naturalKnowledgeAttainsExistenceOfPersonalGod := S.facultiesKnowPersonalGodExistence
    intimacyRequiresRevelationAndGraceOfFaith := S.intimacyRequiresRevelationAndFaithGrace
    proofsPredisposeAndAgreeWithFaith := S.argumentsPredisposeAndHarmonizeWithFaith
    vaticanOneFirstPrincipleLastEndFromCreatedWorld := S.churchTeachesNaturalCertaintyFromWorld
    naturalCapacityPrerequisiteForRevelation := S.naturalCapacityPrerequisiteForRevelation
    imagoDeiGroundsCapacityToWelcomeRevelation := S.capacityGroundedInImagoDei
    reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw := S.reasonCapableOfGodAndNaturalLaw
    historicalObstacleActive := fun k => S.historicalObstaclesImpedeReason (obsAToB k)
    revelationNeededForEaseCertaintyWithoutError := S.revelationNeededForMoralAndSupraRationalEase
    epistemicOrdersDistinct := S.epistemicOrdersDistinct
    limitedKnowledgeEntailsLimitedSpeech := S.limitedKnowledgeEntailsLimitedSpeech
    namingStartsFromCreaturelyModes := S.namingStartsFromCreaturelyModes
    creaturesBearDivineResemblance := S.creaturesBearDivineResemblance
    creaturesResembleAndReflectInfiniteCreator := S.creaturelyPerfectionsReflectInfinite
    canNameGodFromCreaturePerfections := S.canNameGodFromCreaturePerfections
    godTranscendsAllCreatures := S.godTranscendsEveryCreature
    continualApophaticPurificationNeeded := S.continualApophaticPurificationNeeded
    humanWordsFallShortOfMystery := S.humanWordsFallShortOfMystery
    languageReallyAttainsGod := S.humanSpeechReallyAttainsGod
    speechCannotExhaustInfiniteSimplicity := S.speechCannotExhaustInfiniteSimplicity
    maiorDissimilitudoAndApophaticRelation := S.maiorDissimilitudoBetweenCreatorCreature
    relationalNotQuidditativeGrasp := S.relationalNotQuidditativeGrasp
    triadicNamingStagesDistinct := S.triadicNamingStagesDistinct
    manIsReligiousBeingByNatureAndVocation := S.humanReligiousByNatureAndVocation
    comingFromGodGoingTowardGod := S.originatingFromAndMovingTowardGod
    livesFullyHumanLifeIffLivesBondWithGod := fun _ => S.fullyHumanLifeViaFreeBond
    augustineCompleteUnionEndsSorrowAndTrials := S.completeUnionEndsSorrowAndTrials
    listeningToCreationAndConscienceYieldsGodCertainty :=
      S.listeningToCreationAndConscienceYieldsCertainty
    churchTeachesOneTrueGodCreatorLordCertainty := S.churchTeachesOneTrueGodCreatorLordCertainty
    knownFromWorksByNaturalReasonLight := S.knownFromWorksByNaturalReasonLight
    gs36WithoutCreatorCreatureVanishes := S.withoutCreatorCreatureVanishes
    christLoveUrgesBringingLightToIgnorantAndRejectors := S.christLoveUrgesWitnessToNonBelievers }

theorem blindB_implies_canonicalBody
    (S : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacitySystem)
    (hB : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacityBody S) :
    CanonicalCapacityForGodBody (blindBToCanonical S hB) :=
  { pastoralAnchorsIntact := by
      have h28 := hB.pastoralAnchors.anchor28Valid
      have h30 := hB.pastoralAnchors.anchor30Valid
      have h39 := hB.pastoralAnchors.anchor39Valid
      refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · simp [blindBToCanonical, h28.1, h30.1, h39.1]
      · intro pa hmem
        simp only [blindBToCanonical, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨S.pastoralAnchorQuest.matches_node_id,
            (S.pastoralAnchorQuest.span_bounded).1,
            (S.pastoralAnchorQuest.span_bounded).2, h28.2.1⟩
        · exact ⟨S.pastoralAnchorRestlessHeart.matches_node_id,
            (S.pastoralAnchorRestlessHeart.span_bounded).1,
            (S.pastoralAnchorRestlessHeart.span_bounded).2, h30.2.1⟩
        · exact ⟨S.pastoralAnchorDialogue.matches_node_id,
            (S.pastoralAnchorDialogue.span_bounded).1,
            (S.pastoralAnchorDialogue.span_bounded).2, h39.2.1⟩
    desireAndCreationForGod := fun _ _ =>
      ⟨hB.desireAndBond.desireAndCreation.1,
       hB.desireAndBond.desireAndCreation.2.1,
       hB.desireAndBond.desireAndCreation.2.2.1,
       hB.desireAndBond.desireAndCreation.2.2.2⟩
    dignityAndSustenanceInLove := fun _ _ =>
      ⟨hB.desireAndBond.communionAndFreeResponse.1,
       hB.desireAndBond.communionAndFreeResponse.2.1⟩
    fullTruthLifeRequiresFreeEntrustment := fun _ _ _ =>
      hB.desireAndBond.communionAndFreeResponse.2.2.1
    sixCausesCanSeverVitalBond :=
      ⟨hB.desireAndBond.rejectionPossibilityAndCauses.1,
       fun c => ⟨true, trivial, hB.desireAndBond.rejectionPossibilityAndCauses.2 (causeAToB c)⟩⟩
    humanFreedomAndPrimarySustenance :=
      ⟨hB.desireAndBond.communionAndFreeResponse.2.2.2.1,
       hB.naturalWays.metaphysicalParticipation.2.2.2.1,
       hB.desireAndBond.communionAndFreeResponse.2.2.2.2,
       hB.naturalWays.metaphysicalParticipation.2.2.2.2⟩
    twofoldDepartureAttained :=
      ⟨hB.naturalWays.convergingWays.1,
       rfl,
       fun d => hB.naturalWays.convergingWays.2 (depAToB d)⟩
    physicalWorldWay := ⟨hB.naturalWays.wayOfPhysicalCosmos, rfl⟩
    humanPersonAndSoulWay := hB.naturalWays.wayOfHumanPerson
    participationAndFirstCause :=
      ⟨hB.naturalWays.metaphysicalParticipation.1,
       hB.naturalWays.metaphysicalParticipation.2.1,
       hB.naturalWays.metaphysicalParticipation.2.2.1,
       fun _ _ => hB.naturalWays.metaphysicalParticipation.2.2.1⟩
    reasonAndFaithBoundary := hB.reasonScope.reasonAndFaithDistinction
    vaticanOneTeaching := hB.reasonScope.vaticanINaturalCertainty
    historicalObstaclesAndReason :=
      ⟨hB.reasonScope.historicalImpediments.1,
       fun k => hB.reasonScope.historicalImpediments.2 (obsAToB k)⟩
    moralNecessityOfRevelation := hB.reasonScope.moralNecessityOfRevelation
    limitedKnowledgeAndModes := hB.analogicalNaming.limitedKnowledgeAndModes
    creaturelyPerfectionGround := hB.analogicalNaming.creaturelyPerfectionGround
    transcendenceAndPurification := hB.analogicalNaming.transcendenceAndPurification
    attainmentAndMaiorDissimilitudo := hB.analogicalNaming.attainmentAndMaiorDissimilitudo
    analogicalWitnessesAndBridge :=
      ⟨hB.analogicalNaming.isCreatorWitness,
       hB.analogicalNaming.isCreatureWitness,
       hB.analogicalNaming.creatorAnalogicalGood,
       rfl, rfl, rfl, rfl, rfl, rfl⟩ }

theorem blindB_intro_implies_canonicalIntro
    (S : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacitySystem)
    (hB : FormalCCC.BlindB.Pillar1.CapacityForGod.CapacityBody S)
    (hI : FormalCCC.BlindB.Pillar1.CapacityForGod.ProfessionOfFaithIntro S) :
    SectionOneBeliefIntro (blindBToCanonical S hB) :=
  ⟨rfl,
   hI.faithResponseAndMeaningLight.1,
   hI.faithResponseAndMeaningLight.2.1,
   hI.faithResponseAndMeaningLight.2.2,
   fun _ => trivial⟩

/-- Lift `BlindA.CapacityForGodBodyDoctrine` + `SectionOneBeliefFrame` into `CanonicalCapacityForGodModel`. -/
def blindAToCanonical
    (A : FormalCCC.BlindA.Pillar1.CapacityForGod.CapacityForGodBodyDoctrine)
    (F : FormalCCC.BlindA.Pillar1.CapacityForGod.SectionOneBeliefFrame)
    (g c : A.analogy.system.Entity)
    (_hg : A.analogy.system.isCreator g ∧ A.analogy.system.analogicallyGood g)
    (_hc : A.analogy.system.isCreature c) :
    CanonicalCapacityForGodModel where
  HumanPerson := A.desire.HumanPerson
  analogical := A.analogy.system
  creatorProfile := A.analogy.perfectionBridge.creator
  creatureProfile := A.analogy.perfectionBridge.creature
  divineSubject := g
  creatureSubject := c
  namedPredicate := A.analogy.perfectionBridge.predicate
  purifiedBridge := A.analogy.perfectionBridge
  primaryCause :=
    { creator := A.analogy.perfectionBridge.creator
      exNihilo := true
      sustainsInBeing := true
      movesWithoutViolatingFreedom := true }
  secondaryAgent :=
    { createdAgent := A.analogy.perfectionBridge.creature
      sustainedByPrimary := true
      genuineCreatedEfficacy := true
      autonomousWithinCreatedOrder := true }
  humanAnthropology :=
    { creatureProfile := A.analogy.perfectionBridge.creature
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
  pastoralAnchors := adjCapacityPastoralAnchors
  liturgicalAnchor28 := adjLiturgicalAnchor_28
  liturgicalAnchor30 := adjLiturgicalAnchor_30
  professesPersonalAndEcclesialCreed := F.professesPersonalAndEcclesialCreed
  faithIsResponseToSelfRevealingGod := F.faithIsResponseToSelfRevealingGod = true
  revelationIlluminatesUltimateMeaning := F.bringsSuperabundantLightForUltimateMeaning = true
  fourPartCatechismStructurePlan := F.professesPersonalAndEcclesialCreed = true
  coversSectionOneChapter := F.coversChapter
  isHuman := A.desire.isHuman
  desireWrittenInHeart := A.desire.desireWrittenInHeart
  createdByAndForGod := A.desire.createdByAndForGod
  sustainedInExistenceByLove := A.desire.sustainedInExistenceByLove
  calledToCommunionWithGod := A.desire.calledToCommunionWithGod
  freelyAcknowledgesAndEntrusts := A.desire.freelyAcknowledgesAndEntrusts
  livesFullyAccordingToTruth := A.desire.livesFullyAccordingToTruth
  findsTruthAndHappinessOnlyInGod := A.desire.findsTruthAndHappinessOnlyInGod
  dignityRootedInCommunionInvitation := A.desire.calledToCommunionWithGod
  vitalBondForgettableOrRejectable :=
    ∀ k : BondRejectionCause,
      ∃ h : A.desire.HumanPerson, A.desire.isHuman h ∧ A.desire.bondCanBeForgottenOrRejectedBy h k
  bondCanBeForgottenOrRejectedBy := A.desire.bondCanBeForgottenOrRejectedBy
  convergingArgumentsYieldCertainty := A.ways.convergingArgumentsYieldCertainty = true
  distinctFromNaturalScienceProof := A.ways.distinctFromNaturalScienceProof
  attainsViaDeparture := A.ways.attainsViaDeparture
  physicalWorldPointsToOriginAndEnd := A.ways.physicalWorldPointsToOriginAndEnd = true
  mutableBeautiesPointToImmutableBeauty := A.ways.mutableBeautiesPointToImmutableBeauty
  conscienceAndInfiniteLongingDiscloseSoulSigns :=
    A.ways.conscienceAndInfiniteLongingDiscloseSoulSigns = true
  spiritualSoulIrreducibleToMatterOriginatesOnlyInGod :=
    A.ways.spiritualSoulIrreducibleToMatterOriginatesOnlyInGod = true
  worldAndPersonLackSelfPrinciple := A.ways.worldAndHumanParticipateInBeingItself = true
  worldAndHumanParticipateInBeingItself := A.ways.worldAndHumanParticipateInBeingItself = true
  certaintyOfFirstCauseAndFinalEndCalledGod := A.ways.certaintyOfFirstCauseAndFinalEndCalledGod
  naturalKnowledgeAttainsExistenceOfPersonalGod :=
    A.ways.naturalKnowledgeAttainsExistenceOfPersonalGod
  intimacyRequiresRevelationAndGraceOfFaith :=
    A.ways.intimacyRequiresRevelationAndGraceOfFaith = true
  proofsPredisposeAndAgreeWithFaith := A.ways.proofsPredisposeAndAgreeWithFaith = true
  vaticanOneFirstPrincipleLastEndFromCreatedWorld :=
    A.obstacles.vaticanOneFirstPrincipleLastEndFromCreatedWorld
  naturalCapacityPrerequisiteForRevelation :=
    A.obstacles.imagoDeiGroundsCapacityToWelcomeRevelation = true
  imagoDeiGroundsCapacityToWelcomeRevelation :=
    A.obstacles.imagoDeiGroundsCapacityToWelcomeRevelation = true
  reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw :=
    A.obstacles.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw = true
  historicalObstacleActive := A.obstacles.historicalObstacleActive
  revelationNeededForEaseCertaintyWithoutError :=
    A.obstacles.revelationNeededForEaseCertaintyWithoutError = true
  epistemicOrdersDistinct := fun _ => A.ways.intimacyRequiresRevelationAndGraceOfFaith = true
  limitedKnowledgeEntailsLimitedSpeech := A.analogy.limitedKnowledgeEntailsLimitedLanguage = true
  namingStartsFromCreaturelyModes := A.analogy.limitedKnowledgeEntailsLimitedLanguage = true
  creaturesBearDivineResemblance := A.analogy.creaturesResembleAndReflectInfiniteCreator = true
  creaturesResembleAndReflectInfiniteCreator :=
    A.analogy.creaturesResembleAndReflectInfiniteCreator = true
  canNameGodFromCreaturePerfections := A.analogy.canNameGodFromCreaturePerfections
  godTranscendsAllCreatures :=
    A.analogy.godTranscendsAllCreaturesAndLanguageMustBePurified = true
  continualApophaticPurificationNeeded :=
    A.analogy.godTranscendsAllCreaturesAndLanguageMustBePurified = true
  humanWordsFallShortOfMystery := A.analogy.humanWordsFallShortOfMystery
  languageReallyAttainsGod := A.analogy.languageReallyAttainsGodButNotInfiniteSimplicity
  speechCannotExhaustInfiniteSimplicity :=
    A.analogy.languageReallyAttainsGodButNotInfiniteSimplicity
  maiorDissimilitudoAndApophaticRelation := A.analogy.maiorDissimilitudoAndApophaticRelation
  relationalNotQuidditativeGrasp := A.analogy.maiorDissimilitudoAndApophaticRelation
  triadicNamingStagesDistinct := fun _ => A.analogy.maiorDissimilitudoAndApophaticRelation
  manIsReligiousBeingByNatureAndVocation := A.manIsReligiousBeingByNatureAndVocation
  comingFromGodGoingTowardGod := A.comingFromGodGoingTowardGod
  livesFullyHumanLifeIffLivesBondWithGod := A.livesFullyHumanLifeIffLivesBondWithGod
  augustineCompleteUnionEndsSorrowAndTrials := A.augustineCompleteUnionEndsSorrowAndTrials
  listeningToCreationAndConscienceYieldsGodCertainty :=
    A.listeningToCreationAndConscienceYieldsGodCertainty
  churchTeachesOneTrueGodCreatorLordCertainty :=
    A.churchTeachesOneTrueCreatorLordKnownFromWorksByReason
  knownFromWorksByNaturalReasonLight :=
    A.churchTeachesOneTrueCreatorLordKnownFromWorksByReason
  gs36WithoutCreatorCreatureVanishes := A.gs36WithoutCreatorCreatureVanishes
  christLoveUrgesBringingLightToIgnorantAndRejectors :=
    A.christLoveUrgesBringingLightToIgnorantAndRejectors

theorem blindA_implies_canonicalBody
    (A : FormalCCC.BlindA.Pillar1.CapacityForGod.CapacityForGodBodyDoctrine)
    (F : FormalCCC.BlindA.Pillar1.CapacityForGod.SectionOneBeliefFrame)
    (g c : A.analogy.system.Entity)
    (hg : A.analogy.system.isCreator g ∧ A.analogy.system.analogicallyGood g)
    (hc : A.analogy.system.isCreature c) :
    CanonicalCapacityForGodBody (blindAToCanonical A F g c hg hc) := by
  have hf := A.bodyCoreFlagsHold
  have hp := A.bodyCorePropsHold
  have hbr := A.analogy.bridgePurifiedAndInfinite
  have hcomp : A.analogy.perfectionBridge.creature.isComposite = true := hbr.2.2.2.2.2
  have hhumCan : (blindAToCanonical A F g c hg hc).humanAnthropology.isCanonical = true := by
    have hbeq : (SoulOriginKind.immediateCreationByGod == SoulOriginKind.immediateCreationByGod) = true := rfl
    simp [blindAToCanonical, CompositeHumanNature.isCanonical, hcomp, hbeq]
  exact
    { pastoralAnchorsIntact :=
        ⟨rfl, rfl,
         fun pa _ => ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩,
         rfl, rfl, rfl, rfl⟩
      desireAndCreationForGod := A.desire.desireAndCreationForGod
      dignityAndSustenanceInLove := fun h hh =>
        ⟨(A.desire.desireAndCreationForGod h hh).2.2.1, A.desire.dignityAndSustenanceInLove h hh⟩
      fullTruthLifeRequiresFreeEntrustment := A.desire.fullTruthLifeRequiresFreeEntrustment
      sixCausesCanSeverVitalBond :=
        ⟨A.desire.sixCausesCanSeverVitalBond, A.desire.sixCausesCanSeverVitalBond⟩
      humanFreedomAndPrimarySustenance := ⟨rfl, rfl, rfl, rfl⟩
      twofoldDepartureAttained := ⟨hf.1, hf.2.1, A.ways.twofoldDepartureAttained⟩
      physicalWorldWay := ⟨hf.2.2.1, hf.2.2.2.1⟩
      humanPersonAndSoulWay := ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1, hhumCan⟩
      participationAndFirstCause :=
        ⟨hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hp.1, fun _ _ => hp.1⟩
      reasonAndFaithBoundary := ⟨hp.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, rfl⟩
      vaticanOneTeaching := ⟨hp.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
      historicalObstaclesAndReason :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.1, A.obstacles.allFourObstaclesAffirmed⟩
      moralNecessityOfRevelation :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => hf.2.2.2.2.2.2.2.1⟩
      limitedKnowledgeAndModes :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      creaturelyPerfectionGround :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.1⟩
      transcendenceAndPurification :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hp.2.2.2.2.1,
         hbr.2.2.1,
         hbr.2.2.2.1⟩
      attainmentAndMaiorDissimilitudo :=
        ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2, hp.2.2.2.2.2.2, fun _ => hp.2.2.2.2.2.2⟩
      analogicalWitnessesAndBridge :=
        ⟨hg.1, hc, hg.2, rfl, rfl, rfl, hbr.1, hbr.2.2.2.2.1, hbr.2.2.2.2.2⟩ }

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all six *In Brief* propositions (`CCC 44..49`)
between `CanonicalCapacityForGodModel` and `BlindA.Pillar1.CapacityForGod`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    (InBrief44 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief44 (toBlindADoctrine M hBody)) ∧
    (InBrief45 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief45 (toBlindADoctrine M hBody)) ∧
    (InBrief46 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief46 (toBlindADoctrine M hBody)) ∧
    (InBrief47 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief47 (toBlindADoctrine M hBody)) ∧
    (InBrief48 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief48 (toBlindADoctrine M hBody)) ∧
    (InBrief49 M ↔ FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief49 (toBlindADoctrine M hBody)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · intro h
      exact ⟨fun x hx => (hBody.desireAndCreationForGod x hx).2.1,
        h.religiousBeingByNatureAndVocation,
        h.originAndDestinyInGod,
        h.fullyHumanLifeViaFreeBond⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2⟩
    · intro h
      exact ⟨fun x hx => (hBody.dignityAndSustenanceInLove x hx).1,
        h.madeForCommunionAndHappiness,
        h.completeUnionEliminatesSorrowAndTrials⟩
  · constructor
    · intro h; exact ⟨h.2.2, h.2.1⟩
    · intro h
      exact ⟨hBody.twofoldDepartureAttained.1,
        h.twofoldListeningYieldsFirstCauseEndCertainty.2,
        h.twofoldListeningYieldsFirstCauseEndCertainty.1⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2⟩
    · intro h
      exact ⟨h.canonTwoWorksAndLordship.1,
        h.canonTwoWorksAndLordship.2.1,
        h.canonTwoWorksAndLordship.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.2.2.1, rfl⟩, ⟨rfl, h.2.2.2.2.1⟩⟩
    · intro _
      exact body_directly_entails_inBrief48 M hBody
  · exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.withoutCreatorCreatureVanishes, h.christLoveUrgesMissionToNonBelievers⟩⟩

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all six *In Brief* propositions (`CCC 44..49`)
between `CanonicalCapacityForGodModel` and `BlindB.Pillar1.CapacityForGod`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    (InBrief44 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief44 (toBlindBSystem M hBody)) ∧
    (InBrief45 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief45 (toBlindBSystem M hBody)) ∧
    (InBrief46 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief46 (toBlindBSystem M hBody)) ∧
    (InBrief47 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief47 (toBlindBSystem M hBody)) ∧
    (InBrief48 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief48 (toBlindBSystem M hBody)) ∧
    (InBrief49 M ↔ FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief49 (toBlindBSystem M hBody)) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, Iff.rfl⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2⟩
    · intro h; exact ⟨hBody.vaticanOneTeaching.1, h.1, h.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        hBody.limitedKnowledgeAndModes.1, h.2.2.2.2.2.2⟩

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Direct transitive `BlindA ↔ BlindB` equivalence across all six *In Brief*
propositions (`CCC 44..49`) mediated by `CanonicalCapacityForGodModel`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief44 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief44 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief45 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief45 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief46 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief46 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief47 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief47 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief48 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief48 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief49 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief49 (toBlindBSystem M hBody)) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.symm.trans hB.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.CapacityForGod
