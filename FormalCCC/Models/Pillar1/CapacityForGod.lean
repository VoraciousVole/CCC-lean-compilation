import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.CapacityForGod
import FormalCCC.BlindA.Pillar1.CapacityForGod
import FormalCCC.BlindB.Pillar1.CapacityForGod
import FormalCCC.Adjudicated.Pillar1.CapacityForGod

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1040 .. IP-1046`),
and Unbridged *In Brief* Countermodels for `P1_02_CapacityForGod`
(`CCC 26..49`, `inBriefBlock_01` / `B01`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.CapacityForGod`:
   - `CanonicalCapacityForGodModel` (`witnessCapacityModel`)
   - `CanonicalCapacityForGodBody` (`witnessCapacityBody`)
   - `CapacityForGodInBriefPredicates` (`witnessCapacityInBrief`, derived via
     `body_entails_capacity_inBrief` from `witnessIP1040 .. witnessIP1046`)
   plus `SectionOneBeliefIntro` (`witnessSectionOneIntro`, `CCC 26`).
2. Verifies non-triviality and domain separation (`|HumanPerson| = 6`,
   `Creator ≠ Creature`, `|EpistemicOrder| = 2`, `|NaturalKnowledgeDeparture| = 2`,
   `|TriadicNamingStage| = 3`, immediate creation of the spiritual soul) via
   positive witness theorems (`WIT-1040 .. WIT-1042`).
3. Constructs an unbridged countermodel (`countermodelCapacityUnbridged`) proving
   that `CanonicalCapacityForGodBody`, `SectionOneBeliefIntro`, and direct zero-bridge
   `InBrief48` all hold while `InBrief44 .. InBrief47` and `InBrief49` fail when
   `IP-1040 .. IP-1046` are withheld.
-/

namespace FormalCCC.Models.Pillar1.CapacityForGod

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CapacityForGod
open FormalCCC.BlindA.Pillar1.CapacityForGod
  (SectionOneChapter BondRejectionCause NaturalKnowledgeDeparture ReasonObstacleKind)
open FormalCCC.BlindB.Pillar1.CapacityForGod
  (EpistemicOrder TriadicNamingStage)
open FormalCCC.Adjudicated.Pillar1.CapacityForGod

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 26..43`)
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
-/

/--
Concrete six-element `HumanPerson` carrier distinguishing faithful seekers
living truthfully from persons affected by the six rejection causes (`CCC 27, 29`).
-/
inductive CapacityHumanPerson where
  | contemplativeBeliever
  | faithfulSeeker
  | rebelliousDoubter
  | indifferentCitizen
  | worldlyDistracted
  | scandalizedFearful
  deriving DecidableEq, Repr, BEq

/-- Witness mapping for which subjects suffer a given `BondRejectionCause` (`CCC 29`). -/
def capacityBondRejectedBy (h : CapacityHumanPerson) (c : BondRejectionCause) : Prop :=
  match h, c with
  | .rebelliousDoubter, .revoltAgainstWorldEvil => True
  | .rebelliousDoubter, .antiReligiousCurrentsOfThought => True
  | .indifferentCitizen, .religiousIgnoranceOrIndifference => True
  | .worldlyDistracted, .worldlyCaresAndRiches => True
  | .scandalizedFearful, .scandalOfBelieversBadExample => True
  | .scandalizedFearful, .sinfulFearHidingFromGodCall => True
  | _, _ => False

/-- Transcendent Creator domain profile (`CCC 41..43`). -/
def witnessCapacityCreator : CreatorDomain :=
  { label := "FirstPrincipleAndLastEnd"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite composite creature domain profile (`CCC 33, 41..43`). -/
def witnessCapacityCreature : CreatureDomain :=
  { label := "CompositeHumanNature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Domain-separated analogical predication system (`CCC 41..43`). -/
def witnessCapacityAnalogical : AnalogicalPredicationSystem where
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
  creatorCreatureDisjoint := fun _ h => by
    rcases h with ⟨⟨_, hc⟩, ⟨_, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun _ hx hfin => by
    rcases hx with ⟨_, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun _ hx hgood => by
    rcases hx with ⟨_, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun _ _ hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

/-- Apophatically purified analogical predicate (`CCC 41..43`). -/
def witnessCapacityPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "WisdomAndBeing"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "finiteHumanConcept"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

/-- Purified analogical bridge separating Creator from creaturely defect (`CCC 41..43`). -/
def witnessCapacityBridge : AnalogicalBridge :=
  { predicate := witnessCapacityPredicate
    creator := witnessCapacityCreator
    creature := witnessCapacityCreature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Primary divine causality creating *ex nihilo* and sustaining creatures (`CCC 27, 34`). -/
def witnessCapacityPrimaryCause : PrimaryCausality :=
  { creator := witnessCapacityCreator
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

/-- Secondary human agency sustained by Primary Causality (`CCC 34`). -/
def witnessCapacitySecondaryAgent : SecondaryCausality :=
  { createdAgent := witnessCapacityCreature
    sustainedByPrimary := true
    genuineCreatedEfficacy := true
    autonomousWithinCreatedOrder := true }

/-- Canonical hylomorphic human anthropology with immediate soul creation (`CCC 33`). -/
def witnessCapacityAnthropology : CompositeHumanNature :=
  { creatureProfile := witnessCapacityCreature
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

/-- Authentic human freedom profile (`CCC 27`). -/
def witnessCapacityFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

/-- Gratuitous grace gift enabling faith intimacy (`CCC 35, 38`). -/
def witnessCapacityGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private theorem capacity_creator_ne_creature :
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature :=
  creator_ne_creature witnessCapacityCreator witnessCapacityCreature

private theorem epistemic_orders_ne :
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith := by
  intro h; cases h

private theorem natural_departures_ne :
    NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson := by
  intro h; cases h

/-!
### 2. Constructive Instantiation of `CanonicalCapacityForGodModel`, `SectionOneBeliefIntro`, and `CanonicalCapacityForGodBody`
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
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
-/

/--
Constructive inhabited `CanonicalCapacityForGodModel` satisfying all Section 1 intro
constraints (`CCC 26`), all `B01` body laws (`CCC 27..43`), and all *In Brief* bridge
targets (`CCC 44..49`).
-/
def witnessCapacityModel : CanonicalCapacityForGodModel where
  HumanPerson := CapacityHumanPerson
  analogical := witnessCapacityAnalogical
  creatorProfile := witnessCapacityCreator
  creatureProfile := witnessCapacityCreature
  divineSubject := .divine witnessCapacityCreator
  creatureSubject := .creature witnessCapacityCreature
  namedPredicate := witnessCapacityPredicate
  purifiedBridge := witnessCapacityBridge
  primaryCause := witnessCapacityPrimaryCause
  secondaryAgent := witnessCapacitySecondaryAgent
  humanAnthropology := witnessCapacityAnthropology
  humanFreedom := witnessCapacityFreedom
  graceGift := witnessCapacityGrace
  pastoralAnchors := adjCapacityPastoralAnchors
  liturgicalAnchor28 := adjLiturgicalAnchor_28
  liturgicalAnchor30 := adjLiturgicalAnchor_30
  -- Section 1 intro (`CCC 26`)
  professesPersonalAndEcclesialCreed := true
  faithIsResponseToSelfRevealingGod := witnessCapacityGrace.gratuitouslyGiven = true
  revelationIlluminatesUltimateMeaning := witnessCapacityCreator.isInfinite = true
  fourPartCatechismStructurePlan := witnessCapacityCreator.isEternal = true
  coversSectionOneChapter := fun c =>
    c = .humanSearchForGod ∨ c = .divineSelfRevelation ∨ c = .humanResponseOfFaith
  -- Desire & alienation (`CCC 27, 29`)
  isHuman := fun _ => True
  desireWrittenInHeart := fun _ => witnessCapacityCreator.isEternal = true
  createdByAndForGod := fun _ => witnessCapacityPrimaryCause.exNihilo = true
  sustainedInExistenceByLove := fun _ => witnessCapacityPrimaryCause.sustainsInBeing = true
  calledToCommunionWithGod := fun _ => witnessCapacityCreator.isInfinite = true
  freelyAcknowledgesAndEntrusts := fun h =>
    h = .contemplativeBeliever ∨ h = .faithfulSeeker
  livesFullyAccordingToTruth := fun h =>
    h = .contemplativeBeliever ∨ h = .faithfulSeeker
  findsTruthAndHappinessOnlyInGod := fun _ => witnessCapacityCreator.isSimple = true
  dignityRootedInCommunionInvitation := fun _ => witnessCapacityCreator.isInfinite = true
  vitalBondForgettableOrRejectable :=
    BondRejectionCause.revoltAgainstWorldEvil ≠ BondRejectionCause.sinfulFearHidingFromGodCall
  bondCanBeForgottenOrRejectedBy := capacityBondRejectedBy
  -- Ways of coming to know God (`CCC 31..35`)
  convergingArgumentsYieldCertainty :=
    NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson
  distinctFromNaturalScienceProof := true
  attainsViaDeparture := fun d => d = .physicalWorld ∨ d = .humanPerson
  physicalWorldPointsToOriginAndEnd := witnessCapacityPrimaryCause.exNihilo = true
  mutableBeautiesPointToImmutableBeauty := true
  conscienceAndInfiniteLongingDiscloseSoulSigns := witnessCapacityAnthropology.isCanonical = true
  spiritualSoulIrreducibleToMatterOriginatesOnlyInGod :=
    witnessCapacityAnthropology.soulOrigin = .immediateCreationByGod
  worldAndPersonLackSelfPrinciple := witnessCapacitySecondaryAgent.sustainedByPrimary = true
  worldAndHumanParticipateInBeingItself :=
    witnessCapacityPrimaryCause.sustainsInBeing = true ∧
    witnessCapacitySecondaryAgent.sustainedByPrimary = true
  certaintyOfFirstCauseAndFinalEndCalledGod :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  naturalKnowledgeAttainsExistenceOfPersonalGod :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  intimacyRequiresRevelationAndGraceOfFaith := witnessCapacityGrace.gratuitouslyGiven = true
  proofsPredisposeAndAgreeWithFaith :=
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  -- Vatican I, historical obstacles, moral necessity (`CCC 36..38`)
  vaticanOneFirstPrincipleLastEndFromCreatedWorld :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  naturalCapacityPrerequisiteForRevelation := witnessCapacityAnthropology.isCanonical = true
  imagoDeiGroundsCapacityToWelcomeRevelation := witnessCapacityAnthropology.formsSingleHumanNature = true
  reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw :=
    witnessCapacityCreator.isInfinite = true
  historicalObstacleActive := fun k =>
    k = .truthsTranscendVisibleOrderAndDemandAbnegation ∨
    k = .sensesAndImaginationHamperMind ∨
    k = .disorderedAppetitesFromOriginalSin ∨
    k = .selfPersuasionTowardDoubtOrFalsehood
  revelationNeededForEaseCertaintyWithoutError :=
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith
  epistemicOrdersDistinct := fun ord =>
    ord = .naturalLightOfReason ∨ ord = .supernaturalGraceOfFaith
  -- Analogical naming (`CCC 40..43`)
  limitedKnowledgeEntailsLimitedSpeech := witnessCapacityCreature.isFinite = true
  namingStartsFromCreaturelyModes := witnessCapacityCreature.isComposite = true
  creaturesBearDivineResemblance := witnessCapacityBridge.divineAttributionValid = true
  creaturesResembleAndReflectInfiniteCreator := witnessCapacityPredicate.viaAffirmationis = true
  canNameGodFromCreaturePerfections := witnessCapacityPredicate.isProperlyPurified = true
  godTranscendsAllCreatures :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  continualApophaticPurificationNeeded := witnessCapacityPredicate.viaNegationis = true
  humanWordsFallShortOfMystery :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  languageReallyAttainsGod := witnessCapacityPredicate.res.viaAffirmationisGround = true
  speechCannotExhaustInfiniteSimplicity := witnessCapacityCreator.isSimple = true
  maiorDissimilitudoAndApophaticRelation := witnessCapacityPredicate.maiorDissimilitudo = true
  relationalNotQuidditativeGrasp := witnessCapacityPredicate.viaEminentiae = true
  triadicNamingStagesDistinct := fun st =>
    st = .creaturelyAffirmation ∨
    st = .apophaticPurification ∨
    st = .nonExhaustiveAttainment
  -- Bridged *In Brief* targets (`CCC 44..49`)
  manIsReligiousBeingByNatureAndVocation :=
    witnessCapacityPrimaryCause.exNihilo = true ∧
    adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]
  comingFromGodGoingTowardGod :=
    witnessCapacityPrimaryCause.sustainsInBeing = true ∧
    witnessCapacityPrimaryCause.exNihilo = true
  livesFullyHumanLifeIffLivesBondWithGod := fun _ =>
    witnessCapacityFreedom.isAuthenticExercise = true
  augustineCompleteUnionEndsSorrowAndTrials :=
    witnessCapacityCreator.isSimple = true ∧
    adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]
  listeningToCreationAndConscienceYieldsGodCertainty :=
    NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson ∧
    witnessCapacityAnthropology.isCanonical = true
  churchTeachesOneTrueGodCreatorLordCertainty :=
    DomainSubject.divine witnessCapacityCreator ≠ DomainSubject.creature witnessCapacityCreature
  knownFromWorksByNaturalReasonLight := witnessCapacityCreator.isInfinite = true
  gs36WithoutCreatorCreatureVanishes :=
    witnessCapacityPrimaryCause.sustainsInBeing = true ∧
    witnessCapacitySecondaryAgent.sustainedByPrimary = true
  christLoveUrgesBringingLightToIgnorantAndRejectors :=
    witnessCapacityGrace.gratuitouslyGiven = true ∧
    adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]

/--
@provenance ccc_id=26 span=0..630 register=R1_ONTOLOGY
Constructive verification of Section 1 intro frame (`CCC 26`) on `witnessCapacityModel`.
-/
theorem witnessSectionOneIntro : SectionOneBeliefIntro witnessCapacityModel := by
  refine ⟨rfl, rfl, rfl, rfl, fun c => ?_⟩
  cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=37 span=0..1106 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Constructive witness proving `CanonicalCapacityForGodBody witnessCapacityModel`
is inhabited with zero `sorry` and zero custom axioms.
-/
theorem witnessCapacityBody : CanonicalCapacityForGodBody witnessCapacityModel where
  pastoralAnchorsIntact :=
    ⟨adjudicated_capacity_pastoral_anchors_verified.1,
     adjudicated_capacity_pastoral_anchors_verified.2.1,
     fun pa hmem =>
       let hp := adjudicated_capacity_pastoral_anchors_verified.2.2.2.1 pa hmem
       ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩,
     adjudicated_capacity_pastoral_anchors_verified.2.2.2.2.1,
     rfl,
     adjudicated_capacity_pastoral_anchors_verified.2.2.2.2.2,
     rfl⟩
  desireAndCreationForGod := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  dignityAndSustenanceInLove := fun _ _ => ⟨rfl, rfl⟩
  fullTruthLifeRequiresFreeEntrustment := fun _ _ htruth => htruth
  sixCausesCanSeverVitalBond := by
    refine ⟨?_, fun c => ?_⟩
    · intro h; cases h
    · cases c
      · exact ⟨.rebelliousDoubter, trivial, trivial⟩
      · exact ⟨.indifferentCitizen, trivial, trivial⟩
      · exact ⟨.worldlyDistracted, trivial, trivial⟩
      · exact ⟨.scandalizedFearful, trivial, trivial⟩
      · exact ⟨.rebelliousDoubter, trivial, trivial⟩
      · exact ⟨.scandalizedFearful, trivial, trivial⟩
  humanFreedomAndPrimarySustenance := ⟨rfl, rfl, rfl, rfl⟩
  twofoldDepartureAttained := by
    refine ⟨natural_departures_ne, rfl, fun d => ?_⟩
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  physicalWorldWay := ⟨rfl, rfl⟩
  humanPersonAndSoulWay := ⟨rfl, rfl, rfl⟩
  participationAndFirstCause :=
    ⟨rfl, ⟨rfl, rfl⟩, capacity_creator_ne_creature, fun _ _ => capacity_creator_ne_creature⟩
  reasonAndFaithBoundary :=
    ⟨capacity_creator_ne_creature, rfl, epistemic_orders_ne, rfl⟩
  vaticanOneTeaching := ⟨capacity_creator_ne_creature, rfl, rfl⟩
  historicalObstaclesAndReason := by
    refine ⟨rfl, fun k => ?_⟩
    cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  moralNecessityOfRevelation := by
    refine ⟨epistemic_orders_ne, fun ord => ?_⟩
    cases ord
    · exact Or.inl rfl
    · exact Or.inr rfl
  limitedKnowledgeAndModes := ⟨rfl, rfl⟩
  creaturelyPerfectionGround := ⟨rfl, rfl, rfl⟩
  transcendenceAndPurification :=
    ⟨capacity_creator_ne_creature, rfl, capacity_creator_ne_creature, rfl, rfl⟩
  attainmentAndMaiorDissimilitudo := by
    refine ⟨rfl, rfl, rfl, rfl, fun st => ?_⟩
    cases st
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  analogicalWitnessesAndBridge :=
    ⟨⟨witnessCapacityCreator, rfl⟩, ⟨witnessCapacityCreature, rfl⟩, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1040 .. IP-1046` & `CapacityForGodInBriefPredicates`
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1040` (`ReligiousVocationAndOriginBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1040 : ReligiousVocationAndOriginBridge
    (∀ h : witnessCapacityModel.HumanPerson,
      witnessCapacityModel.isHuman h → witnessCapacityModel.createdByAndForGod h)
    (witnessCapacityModel.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
    witnessCapacityModel.worldAndHumanParticipateInBeingItself
    witnessCapacityModel.manIsReligiousBeingByNatureAndVocation
    witnessCapacityModel.comingFromGodGoingTowardGod where
  creationAndQuestToReligiousNatureVocation := fun _ hpa => ⟨rfl, hpa⟩
  participationToOriginAndDestiny := fun hpart _ => hpart

/-- Concrete witness for `IP-1041` (`FullyHumanLifeVitalBondBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1041 : FullyHumanLifeVitalBondBridge
    witnessCapacityModel.HumanPerson
    witnessCapacityModel.isHuman
    witnessCapacityModel.livesFullyAccordingToTruth
    witnessCapacityModel.freelyAcknowledgesAndEntrusts
    witnessCapacityModel.vitalBondForgettableOrRejectable
    witnessCapacityModel.livesFullyHumanLifeIffLivesBondWithGod where
  truthLifeAndVitalBondToFullyHumanLife := fun _ _ _ _ => rfl

/-- Concrete witness for `IP-1042` (`AugustinianEschatologicalUnionBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1042 : AugustinianEschatologicalUnionBridge
    witnessCapacityModel.HumanPerson
    witnessCapacityModel.isHuman
    witnessCapacityModel.findsTruthAndHappinessOnlyInGod
    (witnessCapacityModel.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
    witnessCapacityModel.augustineCompleteUnionEndsSorrowAndTrials where
  communionHappinessToEschatologicalFullness := fun _ hpa => ⟨rfl, hpa⟩

/-- Concrete witness for `IP-1043` (`CreationAndConscienceListeningBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1043 : CreationAndConscienceListeningBridge
    witnessCapacityModel.convergingArgumentsYieldCertainty
    witnessCapacityModel.physicalWorldPointsToOriginAndEnd
    witnessCapacityModel.conscienceAndInfiniteLongingDiscloseSoulSigns
    witnessCapacityModel.certaintyOfFirstCauseAndFinalEndCalledGod
    witnessCapacityModel.listeningToCreationAndConscienceYieldsGodCertainty where
  twofoldWaysToListeningSynthesis := fun hconv _ hsoul _ => ⟨hconv, hsoul⟩

/-- Concrete witness for `IP-1044` (`VaticanICanonTwoCreatorLordBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1044 : VaticanICanonTwoCreatorLordBridge
    witnessCapacityModel.vaticanOneFirstPrincipleLastEndFromCreatedWorld
    witnessCapacityModel.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw
    witnessCapacityModel.certaintyOfFirstCauseAndFinalEndCalledGod
    witnessCapacityModel.churchTeachesOneTrueGodCreatorLordCertainty
    witnessCapacityModel.knownFromWorksByNaturalReasonLight where
  deiFiliusCh2ToCanon2CreatorAndLord := fun hv1 hrea _ => ⟨hv1, hrea⟩

/-- Concrete witness for `IP-1045` (`GaudiumEtSpes36ContingencyBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1045 : GaudiumEtSpes36ContingencyBridge
    witnessCapacityModel.HumanPerson
    witnessCapacityModel.isHuman
    witnessCapacityModel.sustainedInExistenceByLove
    witnessCapacityModel.worldAndHumanParticipateInBeingItself
    witnessCapacityModel.primaryCause.sustainsInBeing
    witnessCapacityModel.gs36WithoutCreatorCreatureVanishes where
  creativeSustenanceToCounterfactualVanishing := fun _ hpart _ => hpart

/-- Concrete witness for `IP-1046` (`ChristologicalMissionaryCharityBridge`) on `witnessCapacityModel`. -/
theorem witnessIP1046 : ChristologicalMissionaryCharityBridge
    witnessCapacityModel.vitalBondForgettableOrRejectable
    witnessCapacityModel.revelationNeededForEaseCertaintyWithoutError
    (witnessCapacityModel.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
    witnessCapacityModel.christLoveUrgesBringingLightToIgnorantAndRejectors where
  pastoralDialogueAndRejectionToChristLoveMission := fun _ _ hpa => ⟨rfl, hpa⟩

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Constructive instantiation of `CapacityForGodInBriefPredicates witnessCapacityModel`
derived via `body_entails_capacity_inBrief` using `witnessCapacityBody` and
`witnessIP1040 .. witnessIP1046`.
-/
theorem witnessCapacityInBrief : CapacityForGodInBriefPredicates witnessCapacityModel :=
  body_entails_capacity_inBrief
    witnessCapacityModel
    witnessCapacityBody
    witnessIP1040
    witnessIP1041
    witnessIP1042
    witnessIP1043
    witnessIP1044
    witnessIP1045
    witnessIP1046

/--
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
Verified application of adjudicated guardrail theorems and dual-blind
`InBrief` equivalences on `witnessCapacityModel`.
-/
theorem witness_capacity_guardrails_and_equivalences_hold :
    (witnessCapacityModel.divineSubject ≠ witnessCapacityModel.creatureSubject ∧
     ¬ (∀ x : witnessCapacityModel.analogical.Entity,
         witnessCapacityModel.analogical.analogicallyGood x →
         witnessCapacityModel.analogical.finiteSpatiotemporal x)) ∧
    (witnessCapacityModel.humanAnthropology.soulOrigin = .immediateCreationByGod ∧
     witnessCapacityModel.humanAnthropology.soulOrigin ≠ .parentalGeneration ∧
     witnessCapacityModel.humanAnthropology.soulOrigin ≠ .preexistentEmanation ∧
     witnessCapacityModel.humanAnthropology.soulIsImmortal = true ∧
     witnessCapacityModel.humanAnthropology.formsSingleHumanNature = true) ∧
    (EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith ∧
     NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson) ∧
    ((FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief44
        (toBlindADoctrine witnessCapacityModel witnessCapacityBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief44
        (toBlindBSystem witnessCapacityModel witnessCapacityBody)) ∧
     (FormalCCC.BlindA.Pillar1.CapacityForGod.InBrief49
        (toBlindADoctrine witnessCapacityModel witnessCapacityBody) ↔
      FormalCCC.BlindB.Pillar1.CapacityForGod.InBrief49
        (toBlindBSystem witnessCapacityModel witnessCapacityBody))) ∧
    witnessCapacityModel.livesFullyAccordingToTruth .contemplativeBeliever ∧
    ¬ witnessCapacityModel.livesFullyAccordingToTruth .rebelliousDoubter := by
  have huniv := adjudicated_capacity_blocks_univocal_leak witnessCapacityModel witnessCapacityBody
  have hsoul := adjudicated_capacity_soul_irreducible_to_matter witnessCapacityModel witnessCapacityBody
  have hepi := adjudicated_capacity_separates_epistemic_orders witnessCapacityModel witnessCapacityBody
  have hiff := blinda_inBrief_iff_blindb_via_canonical witnessCapacityModel witnessCapacityBody
  have hblindAIntro := toBlindAIntro witnessCapacityModel witnessSectionOneIntro
  have hblindBIntro := canonicalIntro_implies_blindB witnessCapacityModel witnessCapacityBody witnessSectionOneIntro
  refine ⟨⟨huniv.1, huniv.2.1⟩, hsoul, ⟨hepi.1, hepi.2.1⟩, ⟨hiff.1, hiff.2.2.2.2.2⟩, Or.inl rfl, ?_⟩
  · intro h
    rcases h with h1 | h2
    · cases h1
    · cases h2

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1040 .. WIT-1042`)
-/

/--
Constructive non-triviality witness proving real distinctness across
`HumanPerson` states, Creator vs. Creature `DomainSubject`, `EpistemicOrder`,
`NaturalKnowledgeDeparture`, `TriadicNamingStage`, `SectionOneChapter`,
`BondRejectionCause`, and `ReasonObstacleKind`.
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1040 ccc_id=27 span=0..629 register=R1_ONTOLOGY
-/
theorem witnessCapacity_distinct_persons_creator_and_orders :
    CapacityHumanPerson.contemplativeBeliever ≠ CapacityHumanPerson.rebelliousDoubter ∧
    CapacityHumanPerson.faithfulSeeker ≠ CapacityHumanPerson.indifferentCitizen ∧
    CapacityHumanPerson.worldlyDistracted ≠ CapacityHumanPerson.scandalizedFearful ∧
    witnessCapacityModel.divineSubject ≠ witnessCapacityModel.creatureSubject ∧
    DomainSubject.divine witnessCapacityModel.creatorProfile ≠
      DomainSubject.creature witnessCapacityModel.creatureProfile ∧
    EpistemicOrder.naturalLightOfReason ≠ EpistemicOrder.supernaturalGraceOfFaith ∧
    NaturalKnowledgeDeparture.physicalWorld ≠ NaturalKnowledgeDeparture.humanPerson ∧
    TriadicNamingStage.creaturelyAffirmation ≠ TriadicNamingStage.apophaticPurification ∧
    TriadicNamingStage.apophaticPurification ≠ TriadicNamingStage.nonExhaustiveAttainment ∧
    SectionOneChapter.humanSearchForGod ≠ SectionOneChapter.divineSelfRevelation ∧
    BondRejectionCause.revoltAgainstWorldEvil ≠ BondRejectionCause.sinfulFearHidingFromGodCall ∧
    ReasonObstacleKind.truthsTranscendVisibleOrderAndDemandAbnegation ≠
      ReasonObstacleKind.selfPersuasionTowardDoubtOrFalsehood := by
  refine ⟨?_, ?_, ?_, capacity_creator_ne_creature, capacity_creator_ne_creature,
    epistemic_orders_ne, natural_departures_ne, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|HumanPerson| >= 2`,
`|Entity| >= 2`, `|EpistemicOrder| >= 2`) proving `CanonicalCapacityForGodModel`,
`CanonicalCapacityForGodBody`, `SectionOneBeliefIntro`, and
`CapacityForGodInBriefPredicates` are jointly inhabited.
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1041 ccc_id=41 span=0..431 register=R1_ONTOLOGY
-/
theorem witnessCapacity_joint_satisfiability_nontrivial :
    ∃ (p1 p2 : witnessCapacityModel.HumanPerson)
      (g c : witnessCapacityModel.analogical.Entity)
      (o1 o2 : EpistemicOrder),
      p1 ≠ p2 ∧ g ≠ c ∧ o1 ≠ o2 ∧
      witnessCapacityModel.pastoralAnchors.length ≥ 2 ∧
      CanonicalCapacityForGodBody witnessCapacityModel ∧
      SectionOneBeliefIntro witnessCapacityModel ∧
      CapacityForGodInBriefPredicates witnessCapacityModel := by
  refine ⟨.contemplativeBeliever, .rebelliousDoubter,
    .divine witnessCapacityCreator, .creature witnessCapacityCreature,
    .naturalLightOfReason, .supernaturalGraceOfFaith,
    ?_, capacity_creator_ne_creature, epistemic_orders_ne, ?_,
    witnessCapacityBody, witnessSectionOneIntro, witnessCapacityInBrief⟩
  · intro h; cases h
  · change adjCapacityPastoralAnchors.length ≥ 2
    rw [adjudicated_capacity_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Anthropological soul-origin and analogical separation witness proving
`soulOrigin ≠ .parentalGeneration` and `soulOrigin ≠ .preexistentEmanation`
alongside Creator/creature separation (`CCC 33, 41..43`).
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1042 ccc_id=33 span=0..406 register=R1_ONTOLOGY
-/
theorem witnessCapacity_soul_origin_and_analogy_distinct :
    witnessCapacityModel.humanAnthropology.soulOrigin ≠ .parentalGeneration ∧
    witnessCapacityModel.humanAnthropology.soulOrigin ≠ .preexistentEmanation ∧
    witnessCapacityModel.divineSubject ≠ witnessCapacityModel.creatureSubject ∧
    witnessCapacityModel.humanAnthropology.isCanonical = true ∧
    witnessCapacityModel.namedPredicate.isProperlyPurified = true := by
  refine ⟨?_, ?_, capacity_creator_ne_creature, rfl, rfl⟩ <;>
    intro h <;> cases h

/-!
### 5. Unbridged *In Brief* Countermodel (`IP-1040 .. IP-1046` Omitted)
Proves `CanonicalCapacityForGodBody`, `SectionOneBeliefIntro`, and direct zero-bridge
`InBrief48` remain jointly satisfiable while `InBrief44 .. InBrief47` and `InBrief49`
genuinely fail without `IP-1040 .. IP-1046`.
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=45 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=46 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=47 span=0..190 register=R1_ONTOLOGY
@provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
-/

/--
Countermodel preserving all Section 1 intro and `B01` body constraints
(`CCC 26..43`) while withholding all bridged *In Brief* conclusions (`44..47, 49`).
-/
def countermodelCapacityUnbridged : CanonicalCapacityForGodModel :=
  { witnessCapacityModel with
    manIsReligiousBeingByNatureAndVocation := False
    comingFromGodGoingTowardGod := False
    livesFullyHumanLifeIffLivesBondWithGod := fun _ => False
    augustineCompleteUnionEndsSorrowAndTrials := False
    listeningToCreationAndConscienceYieldsGodCertainty := False
    churchTeachesOneTrueGodCreatorLordCertainty := False
    knownFromWorksByNaturalReasonLight := False
    gs36WithoutCreatorCreatureVanishes := False
    christLoveUrgesBringingLightToIgnorantAndRejectors := False }

/-- `countermodelCapacityUnbridged` satisfies every constraint in `CanonicalCapacityForGodBody`. -/
theorem countermodelCapacityUnbridged_satisfies_body :
    CanonicalCapacityForGodBody countermodelCapacityUnbridged :=
  { witnessCapacityBody with }

/-- `countermodelCapacityUnbridged` also preserves `SectionOneBeliefIntro` (`CCC 26`). -/
theorem countermodelCapacityUnbridged_satisfies_intro :
    SectionOneBeliefIntro countermodelCapacityUnbridged :=
  witnessSectionOneIntro

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=48 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCapacityUnbridged` satisfies
`CanonicalCapacityForGodBody`, `SectionOneBeliefIntro`, and direct `InBrief48`,
while falsifying `InBrief44 .. InBrief47`, `InBrief49`, and `CapacityForGodInBriefPredicates`.
-/
theorem countermodel_unbridged_inBrief_separation :
    CanonicalCapacityForGodBody countermodelCapacityUnbridged ∧
    SectionOneBeliefIntro countermodelCapacityUnbridged ∧
    InBrief48 countermodelCapacityUnbridged ∧
    ¬ InBrief44 countermodelCapacityUnbridged ∧
    ¬ InBrief45 countermodelCapacityUnbridged ∧
    ¬ InBrief46 countermodelCapacityUnbridged ∧
    ¬ InBrief47 countermodelCapacityUnbridged ∧
    ¬ InBrief49 countermodelCapacityUnbridged ∧
    ¬ CapacityForGodInBriefPredicates countermodelCapacityUnbridged := by
  have hb := countermodelCapacityUnbridged_satisfies_body
  refine ⟨hb, countermodelCapacityUnbridged_satisfies_intro,
    body_directly_entails_inBrief48 countermodelCapacityUnbridged hb,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h44; exact h44.2.1
  · intro h45; exact h45.2.2
  · intro h46; exact h46.2.1
  · intro h47; exact h47.2.1
  · intro h49; exact h49.1
  · intro hbun; exact hbun.ib49.1

/--
@provenance ccc_id=44 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=49 span=0..209 register=R1_ONTOLOGY
Proves implicit bridge premises `IP-1040`, `IP-1041`, `IP-1045`, and `IP-1046`
are strictly uninhabitable on `countermodelCapacityUnbridged`.
-/
theorem countermodel_capacity_bridges_uninhabitable :
    ¬ ReligiousVocationAndOriginBridge
        (∀ h : countermodelCapacityUnbridged.HumanPerson,
          countermodelCapacityUnbridged.isHuman h →
          countermodelCapacityUnbridged.createdByAndForGod h)
        (countermodelCapacityUnbridged.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
        countermodelCapacityUnbridged.worldAndHumanParticipateInBeingItself
        countermodelCapacityUnbridged.manIsReligiousBeingByNatureAndVocation
        countermodelCapacityUnbridged.comingFromGodGoingTowardGod ∧
    ¬ FullyHumanLifeVitalBondBridge
        countermodelCapacityUnbridged.HumanPerson
        countermodelCapacityUnbridged.isHuman
        countermodelCapacityUnbridged.livesFullyAccordingToTruth
        countermodelCapacityUnbridged.freelyAcknowledgesAndEntrusts
        countermodelCapacityUnbridged.vitalBondForgettableOrRejectable
        countermodelCapacityUnbridged.livesFullyHumanLifeIffLivesBondWithGod ∧
    ¬ GaudiumEtSpes36ContingencyBridge
        countermodelCapacityUnbridged.HumanPerson
        countermodelCapacityUnbridged.isHuman
        countermodelCapacityUnbridged.sustainedInExistenceByLove
        countermodelCapacityUnbridged.worldAndHumanParticipateInBeingItself
        countermodelCapacityUnbridged.primaryCause.sustainsInBeing
        countermodelCapacityUnbridged.gs36WithoutCreatorCreatureVanishes ∧
    ¬ ChristologicalMissionaryCharityBridge
        countermodelCapacityUnbridged.vitalBondForgettableOrRejectable
        countermodelCapacityUnbridged.revelationNeededForEaseCertaintyWithoutError
        (countermodelCapacityUnbridged.pastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39])
        countermodelCapacityUnbridged.christLoveUrgesBringingLightToIgnorantAndRejectors := by
  have hb := countermodelCapacityUnbridged_satisfies_body
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hip1040
    exact hip1040.creationAndQuestToReligiousNatureVocation
      (fun h hh => (hb.desireAndCreationForGod h hh).2.1)
      hb.pastoralAnchorsIntact.2.1
  · intro hip1041
    exact hip1041.truthLifeAndVitalBondToFullyHumanLife
      hb.fullTruthLifeRequiresFreeEntrustment
      hb.sixCausesCanSeverVitalBond.1
      .contemplativeBeliever
      trivial
  · intro hip1045
    exact hip1045.creativeSustenanceToCounterfactualVanishing
      (fun h hh => (hb.dignityAndSustenanceInLove h hh).2)
      hb.participationAndFirstCause.2.1
      hb.humanFreedomAndPrimarySustenance.2.2.1
  · intro hip1046
    exact hip1046.pastoralDialogueAndRejectionToChristLoveMission
      hb.sixCausesCanSeverVitalBond.1
      hb.moralNecessityOfRevelation.1
      hb.pastoralAnchorsIntact.2.1

end FormalCCC.Models.Pillar1.CapacityForGod
