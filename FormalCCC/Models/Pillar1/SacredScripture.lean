import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.SacredScripture
import FormalCCC.ImplicitPremises.Pillar1.SacredScripture
import FormalCCC.Adjudicated.Pillar1.SacredScripture

/-!
Constructive Model Witnesses and Unbridged Countermodels for Cluster
`P1_05_SacredScripture` (`CCC 101..141`, `inBriefBlock_04`).

1. Instantiates all three structures declared in
   `FormalCCC.Adjudicated.Pillar1.SacredScripture`:
   - `CanonicalSacredScriptureModel` (`witnessSacredScriptureModel`)
   - `CanonicalSacredScriptureBody` (`witnessSacredScriptureBody`)
   - `SacredScriptureInBriefPredicates` (`witnessSacredScriptureInBrief`, derived
     via `body_entails_scripture_inBrief` from `witnessIP1100 .. witnessIP1106`).
2. Instantiates all seven uncovered implicit bridge premises `IP-1100 .. IP-1106`
   from `FormalCCC.ImplicitPremises.Pillar1.SacredScripture`.
3. Proves constructive non-triviality and domain non-collapse across sacred writings
   (canonical vs. non-canonical), inspired affirmations, revealed truths, interpretive
   senses, Testaments, Gospel formation stages, Creator/Creature domains, Chalcedonian
   natures and wills, ecclesial communion, and the 21 `R4_PASTORAL` anchors.
4. Constructs explicit unbridged countermodels (`countermodelUnbridged134`,
   `countermodelUnbridged137_141`, `countermodelUnbridgedAll`) showing that
   omitting `IP-1100 .. IP-1106` preserves `CanonicalSacredScriptureBody` and direct
   `InBrief136` while falsifying `InBrief134`, `InBrief135`, and `InBrief137 .. InBrief141`.
-/

namespace FormalCCC.Models.Pillar1.SacredScripture

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar1.SacredScripture
  (GospelFormationStage TestamentDivision SacredScripturePastoralRegistry
   canonicalScripturePastoralRegistry)
open FormalCCC.ImplicitPremises.Pillar1.SacredScripture
open FormalCCC.Adjudicated.Pillar1.SacredScripture

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Foundations (`CCC 101..126`)
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=103 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY
@provenance ccc_id=107 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=114 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=119 span=0..573 register=R2_SACRAMENTAL
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
-/

/-- Finite carrier distinguishing canonical Old/New Testament books from non-canonical texts. -/
inductive WitnessSacredWriting where
  | genesisScroll
  | isaiahScroll
  | gospelsCodex
  | paulineEpistles
  | apocryphalText
  deriving DecidableEq, Repr, BEq

/-- Canonical status predicate separating inspired biblical books from non-canonical texts. -/
def witnessIsCanonicalBook : WitnessSacredWriting → Prop
  | .genesisScroll => WitnessSacredWriting.genesisScroll ≠ .apocryphalText
  | .isaiahScroll => WitnessSacredWriting.isaiahScroll ≠ .apocryphalText
  | .gospelsCodex => WitnessSacredWriting.gospelsCodex ≠ .apocryphalText
  | .paulineEpistles => WitnessSacredWriting.paulineEpistles ≠ .apocryphalText
  | .apocryphalText => False

/-- Finite carrier separating Spirit-guided scriptural affirmations from uninspired opinions. -/
inductive WitnessScripturalAffirmation where
  | salvificPromise
  | christologicalFulfillment
  | uninspiredOpinion
  deriving DecidableEq, Repr, BEq

/-- Inspired-writer affirmation predicate distinguishing canonical assertions. -/
def witnessAffirmedByInspired : WitnessScripturalAffirmation → Prop
  | .salvificPromise => WitnessScripturalAffirmation.salvificPromise ≠ .uninspiredOpinion
  | .christologicalFulfillment => WitnessScripturalAffirmation.christologicalFulfillment ≠ .uninspiredOpinion
  | .uninspiredOpinion => False

/-- Finite carrier for revealed truths harmonized under the analogy of faith (`CCC 114`). -/
inductive WitnessRevealedTruth where
  | creationAndCovenant
  | incarnationAndRedemption
  | pentecostAndChurch
  deriving DecidableEq, Repr, BEq

/-- Finite carrier for the four classical senses of biblical exegesis (`CCC 115..118`). -/
inductive WitnessInterpretation where
  | literalSense
  | allegoricalSense
  | moralSense
  | anagogicalSense
  deriving DecidableEq, Repr, BEq

/-- Finite carrier for external Trinitarian operations in salvation history. -/
inductive WitnessEconomyAction where
  | creation
  | incarnation
  | inspiration
  deriving DecidableEq, Repr, BEq

/-- Concrete finite carrier for ecclesial communion vs. separated communities (`CCC 119`). -/
inductive WitnessEcclesialCommunity where
  | catholicChurchFullness
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Transcendent divine Creator profile (`CCC 101..102`). -/
def witnessCreatorDomain : CreatorDomain :=
  { label := "EternalWordCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite human creature profile representing inspired human authors (`CCC 106`). -/
def witnessCreatureDomain : CreatureDomain :=
  { label := "InspiredHumanAuthor"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Domain-separated analogical predication system for divine condescension (`CCC 101`). -/
def witnessAnalogicalSystem : AnalogicalPredicationSystem where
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

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian carrier supporting Christology (`CCC 101, 108`). -/
def witnessScriptureTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessEconomyAction
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical composite human nature assumed by the Incarnate Word (`CCC 101, 126`). -/
def witnessCompositeHuman : CompositeHumanNature :=
  { creatureProfile := witnessCreatureDomain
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

/-- Chalcedonian hypostatic union grounding divine condescension in human words (`CCC 101`). -/
def witnessChristology : HypostaticUnion where
  trinity := witnessScriptureTrinity
  divineSpec :=
    { creator := witnessCreatorDomain
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := witnessCompositeHuman
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := fun h => by cases h
  completeDualNatures := fun n => by
    cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

/-- Canonical ecclesial communion anchoring Church judgment over Scripture (`CCC 119`). -/
def witnessEcclesial : EcclesialCommunion where
  Community := WitnessEcclesialCommunity
  catholicChurch := .catholicChurchFullness
  separatedCommunity := .separatedCommunity
  marks :=
    { isOne := true
      isHoly := true
      isCatholic := true
      isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = .catholicChurchFullness
  hasRealSanctifyingElements := fun c =>
    c = .catholicChurchFullness ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicChurchFullness
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun c hc => Or.inl hc
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr rfl
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private theorem witnessCreator_ne_creature :
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain :=
  creator_ne_creature witnessCreatorDomain witnessCreatureDomain

private theorem witnessWriting_canonical_ne_apocryphal :
    WitnessSacredWriting.genesisScroll ≠ WitnessSacredWriting.apocryphalText := by
  intro h; cases h

private theorem witnessAffirmation_salvific_ne_uninspired :
    WitnessScripturalAffirmation.salvificPromise ≠ WitnessScripturalAffirmation.uninspiredOpinion := by
  intro h; cases h

private theorem witnessTestament_ot_ne_nt :
    TestamentDivision.oldTestament ≠ TestamentDivision.newTestament := by
  intro h; cases h

private theorem witnessGospelStage_distinct :
    GospelFormationStage.jesusEarthlyLifeAndTeaching ≠ GospelFormationStage.apostolicOralPreaching ∧
    GospelFormationStage.apostolicOralPreaching ≠ GospelFormationStage.writtenFourGospels ∧
    GospelFormationStage.jesusEarthlyLifeAndTeaching ≠ GospelFormationStage.writtenFourGospels := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-!
### 2. Constructive Instantiation of `CanonicalSacredScriptureModel` and `CanonicalSacredScriptureBody`
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=102 span=0..415 register=R1_ONTOLOGY
@provenance ccc_id=103 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY
@provenance ccc_id=107 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=108 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=114 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=119 span=0..573 register=R2_SACRAMENTAL
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=123 span=0..205 register=R1_ONTOLOGY
@provenance ccc_id=124 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=125 span=0..148 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalSacredScriptureModel` uniting non-trivial
scriptural carriers, Chalcedonian Christology, ecclesial communion, `46/27` canon
counts, and all `21` verified `R4_PASTORAL` anchors (`CCC 101..141`).
-/
def witnessSacredScriptureModel : CanonicalSacredScriptureModel where
  SacredWriting := WitnessSacredWriting
  Affirmation := WitnessScripturalAffirmation
  RevealedTruth := WitnessRevealedTruth
  Interpretation := WitnessInterpretation
  analogical := witnessAnalogicalSystem
  christology := witnessChristology
  ecclesial := witnessEcclesial
  divineSubject := .divine witnessCreatorDomain
  creatureSubject := .creature witnessCreatureDomain
  eucharisticReferenceKind := .eucharist
  divineCondescensionSpeaksHumanWords :=
    witnessChristology.isCanonical = true ∧
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  singleEternalWordAcrossAllScripture :=
    witnessChristology.divineNature ≠ witnessChristology.humanNature
  oneUtteranceTranscendingTime := witnessCreatorDomain.isEternal = true
  scripturesVeneratedLikeLordsBody :=
    SacramentKind.eucharist = .eucharist ∧
    witnessChristology.humanSpec.trueCorporealFlesh = true
  religionOfLivingWordNotDeadBook :=
    witnessChristology.actsAttributedToSonPerson = true ∧
    witnessEcclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  christThroughSpiritOpensMinds :=
    witnessScriptureTrinity.son ≠ witnessScriptureTrinity.holySpirit ∧
    witnessEcclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  isCanonicalBook := witnessIsCanonicalBook
  writtenUnderSpiritInspiration := witnessIsCanonicalBook
  hasGodAsAuthor := witnessIsCanonicalBook
  churchAcceptsWholeWithAllParts := witnessEcclesial.isCanonical = true
  handedOnToChurchAsGodAuthored := witnessEcclesial.foundation.preservesApostolicDepositOfFaith = true
  humanWritersAreTrueAuthors := witnessCreatureDomain.isComposite = true
  humanAuthorsUsedOwnFaculties := witnessCompositeHuman.hasSpiritualSoul = true
  wroteAllAndOnlyWhatGodWilled := witnessCreatorDomain.isSimple = true
  affirmedByInspiredWriter := witnessAffirmedByInspired
  affirmedByHolySpirit := witnessAffirmedByInspired
  teachesSavingTruthWithoutError := witnessAffirmedByInspired
  coherentWithinPlanOfRevelation := fun t1 t2 =>
    (t1 = .creationAndCovenant ∨ t1 = .incarnationAndRedemption ∨ t1 = .pentecostAndChurch) ∧
    (t2 = .creationAndCovenant ∨ t2 = .incarnationAndRedemption ∨ t2 = .pentecostAndChurch)
  exegeticalResearchServesChurchJudgment := witnessEcclesial.isCanonical = true
  subjectToChurchJudgment := fun i =>
    i = .literalSense ∨ i = .allegoricalSense ∨ i = .moralSense ∨ i = .anagogicalSense
  discernedByApostolicTradition := witnessEcclesial.foundation.builtOnTwelveApostles = true
  otBookCount := 46
  otJerLamCombinedCount := 45
  ntBookCount := 27
  veneratedAsTrueWordOfGod := fun d => d = .oldTestament ∨ d = .newTestament
  divinelyInspired := fun d => d = .oldTestament ∨ d = .newTestament
  canBeRejectedAsVoid := fun _ => False
  otIndispensablePermanentValue :=
    TestamentDivision.oldTestament ≠ TestamentDivision.newTestament
  oldCovenantNeverRevoked := witnessCreatorDomain.isEternal = true
  centralObjectOfNtIsJesusChrist :=
    witnessChristology.natureOwner witnessChristology.humanNature = witnessScriptureTrinity.son
  fourGospelCount := 4
  gospelsHeartPrincipalSourceOfWord :=
    GospelFormationStage.jesusEarthlyLifeAndTeaching ≠ GospelFormationStage.writtenFourGospels
  stageAttested := fun s =>
    s = .jesusEarthlyLifeAndTeaching ∨
    s = .apostolicOralPreaching ∨
    s = .writtenFourGospels
  honestTruthAboutJesusDelivered := witnessChristology.humanSpec.likeUsExceptSin = true
  pastoralRegistry := canonicalScripturePastoralRegistry
  pastoralAnchors := adjScripturePastoralAnchors
  allScriptureIsOneBookChrist :=
    witnessChristology.trinity.son ≠ witnessChristology.trinity.father
  allScriptureSpeaksOfAndFulfilledInChrist :=
    witnessChristology.actsAttributedToSonPerson = true
  booksContainAndTrulyAreWordOfGod :=
    WitnessSacredWriting.gospelsCodex ≠ WitnessSacredWriting.apocryphalText
  interpretationAttendsToGodsSalvificDisclosure :=
    WitnessInterpretation.literalSense ≠ WitnessInterpretation.anagogicalSense
  spiritOriginUnderstoodOnlyBySpiritAction :=
    witnessEcclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  churchAcceptsAndVeneratesBothTestaments :=
    TestamentDivision.oldTestament ≠ TestamentDivision.newTestament
  fourGospelsOccupyCentralPlaceAroundChrist :=
    witnessChristology.natureOwner witnessChristology.divineNature = witnessScriptureTrinity.son
  twoTestamentsUnityFromOnePlanAndPreparationFulfillment :=
    WitnessRevealedTruth.creationAndCovenant ≠ WitnessRevealedTruth.incarnationAndRedemption
  scriptureAndEucharistNourishAndGovernWholeLife :=
    SacramentKind.eucharist ≠ SacramentKind.baptism

/--
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
Constructive witness proving `CanonicalSacredScriptureBody witnessSacredScriptureModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessSacredScriptureBody : CanonicalSacredScriptureBody witnessSacredScriptureModel where
  isCreatorWitness := ⟨witnessCreatorDomain, rfl⟩
  isCreatureWitness := ⟨witnessCreatureDomain, rfl⟩
  condescensionSpeaksHumanWords := ⟨rfl, witnessCreator_ne_creature⟩
  christologyCanonical := rfl
  singleEternalWord := witnessChristology.twoDistinctNatures
  oneUtteranceTranscendsTime := rfl
  veneratedLikeLordsBody := ⟨rfl, rfl⟩
  oneTableEucharist := rfl
  religionOfLivingWord := ⟨rfl, rfl⟩
  christOpensMindsViaSpirit := ⟨canonicalHypostasis_distinct.2.1, rfl⟩
  canonicalBooksInspiredAndGodAuthored := fun _ hw => ⟨hw, hw⟩
  churchAcceptsWholeCanon := rfl
  handedOnAsGodAuthored := rfl
  dualAuthorshipCoherence := ⟨rfl, rfl, rfl⟩
  writerAffirmationEqualsSpiritAffirmation := fun _ ha => ha
  inspiredAffirmationInerrantInSavingTruth := fun _ ha => ha
  analogyOfFaithUniversalCoherence := fun t1 t2 => by
    constructor
    · cases t1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · cases t2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  researchServesChurchJudgment := rfl
  allInterpretationsSubjectToChurch := fun interp => by
    cases interp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  churchExercisesDivineCommission := rfl
  discernedByApostolicTradition := rfl
  canonCountsExact := ⟨rfl, rfl, rfl⟩
  oldTestamentInspiredAndPermanent := ⟨Or.inl rfl, witnessTestament_ot_ne_nt, rfl⟩
  antiMarcionismAndOtVeneration := ⟨Or.inl rfl, id⟩
  newTestamentInspiredAndUltimateTruth := ⟨Or.inr rfl, Or.inr rfl, rfl⟩
  fourGospelsHeart := ⟨rfl, witnessGospelStage_distinct.2.2⟩
  gospelHistoricityAndThreeStagesHold :=
    ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl⟩
  pastoralRegistryIdsExact := canonicalScripturePastoralRegistry.idsExact
  pastoralAnchorsIntact := ⟨rfl, rfl, fun pa _ =>
    ⟨PastoralAnchor.matches_node_id pa,
     (PastoralAnchor.span_bounded pa).1,
     (PastoralAnchor.span_bounded pa).2,
     pa.isPastoral⟩⟩

/-!
### 3. Concrete Witnesses for `IP-1100 .. IP-1106` & `SacredScriptureInBriefPredicates` (`CCC 134..141`)
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY
@provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
@provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY
@provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
-/

/-- Concrete witness for `IP-1100` (`IP1100_ChristologicalBookUnityBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1100 : IP1100_ChristologicalBookUnityBridge
    witnessSacredScriptureModel.singleEternalWordAcrossAllScripture
    witnessSacredScriptureModel.centralObjectOfNtIsJesusChrist
    (witnessSacredScriptureModel.pastoralRegistry.tp128.anchor.node.cccId = 128)
    witnessSacredScriptureModel.allScriptureIsOneBookChrist
    witnessSacredScriptureModel.allScriptureSpeaksOfAndFulfilledInChrist where
  oneWordYieldsOneBookChrist := fun _ _ _ => canonicalHypostasis_distinct.1.symm
  christologicalScriptureFulfillment := fun _ _ => rfl

/-- Concrete witness for `IP-1101` (`IP1101_InspirationWordOfGodBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1101 : IP1101_InspirationWordOfGodBridge
    witnessSacredScriptureModel.SacredWriting
    witnessSacredScriptureModel.isCanonicalBook
    witnessSacredScriptureModel.writtenUnderSpiritInspiration
    witnessSacredScriptureModel.hasGodAsAuthor
    (witnessSacredScriptureModel.pastoralRegistry.pa104.node.cccId = 104 ∧
     witnessSacredScriptureModel.handedOnToChurchAsGodAuthored)
    witnessSacredScriptureModel.booksContainAndTrulyAreWordOfGod where
  inspiredDivineAuthorshipIsWordOfGod := fun _ _ => by intro h; cases h

/-- Concrete witness for `IP-1102` (`IP1102_SpiritHermeneuticBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1102 : IP1102_SpiritHermeneuticBridge
    witnessSacredScriptureModel.christThroughSpiritOpensMinds
    (witnessSacredScriptureModel.pastoralRegistry.pa109.node.cccId = 109)
    (witnessSacredScriptureModel.pastoralRegistry.pa111.node.cccId = 111)
    (∀ a : witnessSacredScriptureModel.Affirmation,
      witnessSacredScriptureModel.affirmedByHolySpirit a →
      witnessSacredScriptureModel.teachesSavingTruthWithoutError a)
    witnessSacredScriptureModel.interpretationAttendsToGodsSalvificDisclosure
    witnessSacredScriptureModel.spiritOriginUnderstoodOnlyBySpiritAction where
  salvationFocusFrom109And107 := fun _ _ => by intro h; cases h
  spiritRequiresSpiritAction := fun _ _ => rfl

/-- Concrete witness for `IP-1103` (`IP1103_CanonicalVenerationBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1103 : IP1103_CanonicalVenerationBridge
    witnessSacredScriptureModel.otBookCount
    witnessSacredScriptureModel.ntBookCount
    witnessSacredScriptureModel.churchAcceptsWholeWithAllParts
    witnessSacredScriptureModel.scripturesVeneratedLikeLordsBody
    (witnessSacredScriptureModel.divinelyInspired .oldTestament ∧
     witnessSacredScriptureModel.divinelyInspired .newTestament)
    witnessSacredScriptureModel.churchAcceptsAndVeneratesBothTestaments where
  jointCanonAcceptanceAndVeneration := fun _ _ _ _ _ => witnessTestament_ot_ne_nt

/-- Concrete witness for `IP-1104` (`IP1104_GospelCentralityBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1104 : IP1104_GospelCentralityBridge
    witnessSacredScriptureModel.fourGospelCount
    witnessSacredScriptureModel.gospelsHeartPrincipalSourceOfWord
    witnessSacredScriptureModel.centralObjectOfNtIsJesusChrist
    witnessSacredScriptureModel.fourGospelsOccupyCentralPlaceAroundChrist where
  gospelsCentralBecauseOfChrist := fun _ _ _ => rfl

/-- Concrete witness for `IP-1105` (`IP1105_TwoTestamentsUnityBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1105 : IP1105_TwoTestamentsUnityBridge
    (∀ t1 t2 : witnessSacredScriptureModel.RevealedTruth,
      witnessSacredScriptureModel.coherentWithinPlanOfRevelation t1 t2)
    (witnessSacredScriptureModel.pastoralRegistry.tp122.anchor.node.cccId = 122)
    (witnessSacredScriptureModel.pastoralRegistry.tp128.anchor.node.cccId = 128)
    (witnessSacredScriptureModel.pastoralRegistry.tp129.anchor.node.cccId = 129)
    witnessSacredScriptureModel.twoTestamentsUnityFromOnePlanAndPreparationFulfillment where
  onePlanPreparationAndFulfillment := fun _ _ _ _ => by intro h; cases h

/-- Concrete witness for `IP-1106` (`IP1106_EucharisticScripturalLifeBridge`) on `witnessSacredScriptureModel`. -/
theorem witnessIP1106 : IP1106_EucharisticScripturalLifeBridge
    (witnessSacredScriptureModel.scripturesVeneratedLikeLordsBody ∧
     witnessSacredScriptureModel.eucharisticReferenceKind = .eucharist)
    (witnessSacredScriptureModel.pastoralRegistry.pa104.node.cccId = 104)
    (witnessSacredScriptureModel.pastoralRegistry.pa131.node.cccId = 131)
    witnessSacredScriptureModel.scriptureAndEucharistNourishAndGovernWholeLife where
  oneTableAndFoodGovernChristianLife := fun _ _ _ => by intro h; cases h

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Constructive instantiation of `SacredScriptureInBriefPredicates witnessSacredScriptureModel`
via `body_entails_scripture_inBrief` using `witnessSacredScriptureBody` and
`witnessIP1100 .. witnessIP1106`.
-/
theorem witnessSacredScriptureInBrief :
    SacredScriptureInBriefPredicates witnessSacredScriptureModel :=
  body_entails_scripture_inBrief
    witnessSacredScriptureModel
    witnessSacredScriptureBody
    witnessIP1100
    witnessIP1101
    witnessIP1102
    witnessIP1103
    witnessIP1104
    witnessIP1105
    witnessIP1106

/--
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
Instantiation of all adjudicated pastoral-anchor and anti-Marcionism/dictation
guardrails on `witnessSacredScriptureModel`.
-/
theorem witness_scripture_guardrails_hold :
    (witnessSacredScriptureModel.pastoralAnchors.length = 21 ∧
     witnessSacredScriptureModel.pastoralAnchors.map (fun pa => pa.node.cccId) =
       expectedScripturePastoralIds ∧
     (witnessSacredScriptureModel.pastoralAnchors.map (fun pa => pa.node.cccId)).Nodup) ∧
    (¬ witnessSacredScriptureModel.canBeRejectedAsVoid .oldTestament ∧
     witnessSacredScriptureModel.veneratedAsTrueWordOfGod .oldTestament ∧
     witnessSacredScriptureModel.oldCovenantNeverRevoked ∧
     witnessSacredScriptureModel.otBookCount ≠ witnessSacredScriptureModel.ntBookCount ∧
     witnessSacredScriptureModel.divineSubject ≠ witnessSacredScriptureModel.creatureSubject ∧
     witnessSacredScriptureModel.christology.divineNature ≠
       witnessSacredScriptureModel.christology.humanNature ∧
     witnessSacredScriptureModel.ecclesial.catholicChurch ≠
       witnessSacredScriptureModel.ecclesial.separatedCommunity) := by
  have hp := adjudicated_scripture_pastoral_anchors_verified
    witnessSacredScriptureModel witnessSacredScriptureBody
  have hg := adjudicated_scripture_blocks_marcionism_dictation_and_collapse
    witnessSacredScriptureModel witnessSacredScriptureBody
  exact ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩,
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
     hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2⟩⟩

/-!
### 4. Non-Triviality Witness Theorems (`WIT-1100 .. WIT-1102`)
-/

/--
Constructive non-triviality witness proving distinctness across sacred writings
(canonical vs. non-canonical), inspired affirmations, Testament divisions, OT/NT book
counts (`46 ≠ 27`), Gospel formation stages, Creator/Creature subjects, Chalcedonian
natures and wills, and ecclesial communion.
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1100 ccc_id=120 span=0..1146 register=R1_ONTOLOGY
-/
theorem witnessScripture_distinct_canon_testaments_and_domains :
    WitnessSacredWriting.genesisScroll ≠ WitnessSacredWriting.apocryphalText ∧
    WitnessSacredWriting.isaiahScroll ≠ WitnessSacredWriting.gospelsCodex ∧
    WitnessScripturalAffirmation.salvificPromise ≠ WitnessScripturalAffirmation.uninspiredOpinion ∧
    TestamentDivision.oldTestament ≠ TestamentDivision.newTestament ∧
    witnessSacredScriptureModel.otBookCount ≠ witnessSacredScriptureModel.ntBookCount ∧
    GospelFormationStage.jesusEarthlyLifeAndTeaching ≠ GospelFormationStage.writtenFourGospels ∧
    witnessSacredScriptureModel.divineSubject ≠ witnessSacredScriptureModel.creatureSubject ∧
    witnessSacredScriptureModel.christology.divineNature ≠
      witnessSacredScriptureModel.christology.humanNature ∧
    witnessSacredScriptureModel.christology.divineWill ≠
      witnessSacredScriptureModel.christology.humanWill ∧
    witnessSacredScriptureModel.ecclesial.catholicChurch ≠
      witnessSacredScriptureModel.ecclesial.separatedCommunity := by
  refine ⟨witnessWriting_canonical_ne_apocryphal, ?_,
    witnessAffirmation_salvific_ne_uninspired, witnessTestament_ot_ne_nt, ?_,
    witnessGospelStage_distinct.2.2, witnessCreator_ne_creature,
    witnessChristology.twoDistinctNatures, hypostaticUnion_two_distinct_wills witnessChristology,
    (subsistitIn_preserves_fullness_and_outside_elements witnessEcclesial).2.2.2⟩
  · intro h; cases h
  · decide

/--
Joint satisfiability and non-degenerate domain witness showing distinct canonical vs.
non-canonical writings, distinct inspired vs. uninspired affirmations, distinct
revealed truths, distinct interpretive senses, `CanonicalSacredScriptureBody`, and
`SacredScriptureInBriefPredicates` hold simultaneously on `witnessSacredScriptureModel`.
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1101 ccc_id=105 span=0..549 register=R1_ONTOLOGY
-/
theorem witnessScripture_joint_satisfiability_nontrivial :
    ∃ (wCan wNon : witnessSacredScriptureModel.SacredWriting)
      (aGood aUninsp : witnessSacredScriptureModel.Affirmation)
      (t1 t2 : witnessSacredScriptureModel.RevealedTruth)
      (i1 i2 : witnessSacredScriptureModel.Interpretation),
      wCan ≠ wNon ∧ aGood ≠ aUninsp ∧ t1 ≠ t2 ∧ i1 ≠ i2 ∧
      witnessSacredScriptureModel.isCanonicalBook wCan ∧
      ¬ witnessSacredScriptureModel.isCanonicalBook wNon ∧
      witnessSacredScriptureModel.affirmedByInspiredWriter aGood ∧
      ¬ witnessSacredScriptureModel.affirmedByInspiredWriter aUninsp ∧
      CanonicalSacredScriptureBody witnessSacredScriptureModel ∧
      SacredScriptureInBriefPredicates witnessSacredScriptureModel := by
  refine ⟨.gospelsCodex, .apocryphalText, .salvificPromise, .uninspiredOpinion,
    .creationAndCovenant, .incarnationAndRedemption, .literalSense, .anagogicalSense,
    ?_, witnessAffirmation_salvific_ne_uninspired, ?_, ?_,
    ?_, id, witnessAffirmation_salvific_ne_uninspired, id, witnessSacredScriptureBody, witnessSacredScriptureInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
Non-trivial distinctness witness over `R4_PASTORAL` anchor identifiers, verified
anchor list cardinality (`length ≥ 2`), and Trinitarian Hypostasis distinctness.
@provenance ccc_id=104 span=0..277 register=R4_PASTORAL
@non_trivial_witness id=WIT-1102 ccc_id=104 span=0..277 register=R4_PASTORAL
-/
theorem witnessScripture_pastoral_anchors_and_hypostases_distinct :
    witnessSacredScriptureModel.pastoralAnchors.length ≥ 2 ∧
    witnessSacredScriptureModel.pastoralRegistry.pa104.node.cccId ≠
      witnessSacredScriptureModel.pastoralRegistry.pa137.node.cccId ∧
    witnessSacredScriptureModel.pastoralRegistry.tp140.anchor.node.cccId ≠
      witnessSacredScriptureModel.pastoralRegistry.lpa141.anchor.node.cccId ∧
    witnessSacredScriptureModel.christology.trinity.father ≠
      witnessSacredScriptureModel.christology.trinity.son ∧
    witnessSacredScriptureModel.christology.trinity.son ≠
      witnessSacredScriptureModel.christology.trinity.holySpirit := by
  refine ⟨by decide, by decide, by decide,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩

/-!
### 5. Unbridged *In Brief* Countermodels (`CCC 134, 135, 137..141`)
Prove that `CanonicalSacredScriptureBody` and direct `InBrief136` remain satisfiable
when uncovered bridge premises `IP-1100 .. IP-1106` are withheld, while
`InBrief134`, `InBrief135`, and `InBrief137 .. InBrief141` fail cleanly.
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY
@provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
@provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY
@provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
-/

/-- Countermodel withholding solely `IP-1100` (`InBrief134` Christological book unity). -/
def countermodelUnbridged134 : CanonicalSacredScriptureModel :=
  { witnessSacredScriptureModel with
    allScriptureIsOneBookChrist := False
    allScriptureSpeaksOfAndFulfilledInChrist := False }

/-- `countermodelUnbridged134` satisfies `CanonicalSacredScriptureBody` while falsifying `InBrief134`. -/
theorem countermodel_unbridged_134_fails :
    CanonicalSacredScriptureBody countermodelUnbridged134 ∧
    ¬ InBrief134 countermodelUnbridged134 := by
  refine ⟨{ witnessSacredScriptureBody with }, fun h134 => h134.2.1⟩

/-- Countermodel withholding `IP-1102 .. IP-1106` (`InBrief137 .. InBrief141`). -/
def countermodelUnbridged137_141 : CanonicalSacredScriptureModel :=
  { witnessSacredScriptureModel with
    interpretationAttendsToGodsSalvificDisclosure := False
    spiritOriginUnderstoodOnlyBySpiritAction := False
    churchAcceptsAndVeneratesBothTestaments := False
    fourGospelsOccupyCentralPlaceAroundChrist := False
    twoTestamentsUnityFromOnePlanAndPreparationFulfillment := False
    scriptureAndEucharistNourishAndGovernWholeLife := False }

/-- `countermodelUnbridged137_141` satisfies `CanonicalSacredScriptureBody` while falsifying `InBrief137 .. InBrief141`. -/
theorem countermodel_unbridged_137_to_141_fail :
    CanonicalSacredScriptureBody countermodelUnbridged137_141 ∧
    ¬ InBrief137 countermodelUnbridged137_141 ∧
    ¬ InBrief138 countermodelUnbridged137_141 ∧
    ¬ InBrief139 countermodelUnbridged137_141 ∧
    ¬ InBrief140 countermodelUnbridged137_141 ∧
    ¬ InBrief141 countermodelUnbridged137_141 := by
  refine ⟨{ witnessSacredScriptureBody with }, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.1
  · intro h; exact h.2.2.2.2
  · intro h; exact h.2.2
  · intro h; exact h.2.2.2
  · intro h; exact h.2.2

/-- Master unbridged countermodel setting all seven bridge targets (`IP-1100 .. IP-1106`) to `False`. -/
def countermodelUnbridgedAll : CanonicalSacredScriptureModel :=
  { witnessSacredScriptureModel with
    allScriptureIsOneBookChrist := False
    allScriptureSpeaksOfAndFulfilledInChrist := False
    booksContainAndTrulyAreWordOfGod := False
    interpretationAttendsToGodsSalvificDisclosure := False
    spiritOriginUnderstoodOnlyBySpiritAction := False
    churchAcceptsAndVeneratesBothTestaments := False
    fourGospelsOccupyCentralPlaceAroundChrist := False
    twoTestamentsUnityFromOnePlanAndPreparationFulfillment := False
    scriptureAndEucharistNourishAndGovernWholeLife := False }

/-- `countermodelUnbridgedAll` still satisfies every Body law in `CanonicalSacredScriptureBody`. -/
theorem countermodelUnbridgedAll_satisfies_body :
    CanonicalSacredScriptureBody countermodelUnbridgedAll :=
  { witnessSacredScriptureBody with }

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Complete anti-smoothing separation: `countermodelUnbridgedAll` satisfies
`CanonicalSacredScriptureBody` and direct `InBrief136` while falsifying all seven
bridged *In Brief* propositions (`InBrief134`, `InBrief135`, `InBrief137 .. InBrief141`)
and `SacredScriptureInBriefPredicates`.
-/
theorem countermodel_unbridged_all_inBrief_separation :
    CanonicalSacredScriptureBody countermodelUnbridgedAll ∧
    InBrief136 countermodelUnbridgedAll ∧
    ¬ InBrief134 countermodelUnbridgedAll ∧
    ¬ InBrief135 countermodelUnbridgedAll ∧
    ¬ InBrief137 countermodelUnbridgedAll ∧
    ¬ InBrief138 countermodelUnbridgedAll ∧
    ¬ InBrief139 countermodelUnbridgedAll ∧
    ¬ InBrief140 countermodelUnbridgedAll ∧
    ¬ InBrief141 countermodelUnbridgedAll ∧
    ¬ SacredScriptureInBriefPredicates countermodelUnbridgedAll := by
  refine ⟨countermodelUnbridgedAll_satisfies_body,
    body_directly_entails_inBrief136 countermodelUnbridgedAll countermodelUnbridgedAll_satisfies_body,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.1
  · intro h; exact h.2
  · intro h; exact h.2.1
  · intro h; exact h.2.2.2.2
  · intro h; exact h.2.2
  · intro h; exact h.2.2.2
  · intro h; exact h.2.2
  · intro h; exact h.ib134.2.1

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Proves `IP-1100`, `IP-1102`, and `IP-1106` are uninhabitable on `countermodelUnbridgedAll`.
-/
theorem countermodel_bridges_uninhabitable :
    ¬ IP1100_ChristologicalBookUnityBridge
        countermodelUnbridgedAll.singleEternalWordAcrossAllScripture
        countermodelUnbridgedAll.centralObjectOfNtIsJesusChrist
        (countermodelUnbridgedAll.pastoralRegistry.tp128.anchor.node.cccId = 128)
        countermodelUnbridgedAll.allScriptureIsOneBookChrist
        countermodelUnbridgedAll.allScriptureSpeaksOfAndFulfilledInChrist ∧
    ¬ IP1102_SpiritHermeneuticBridge
        countermodelUnbridgedAll.christThroughSpiritOpensMinds
        (countermodelUnbridgedAll.pastoralRegistry.pa109.node.cccId = 109)
        (countermodelUnbridgedAll.pastoralRegistry.pa111.node.cccId = 111)
        (∀ a : countermodelUnbridgedAll.Affirmation,
          countermodelUnbridgedAll.affirmedByHolySpirit a →
          countermodelUnbridgedAll.teachesSavingTruthWithoutError a)
        countermodelUnbridgedAll.interpretationAttendsToGodsSalvificDisclosure
        countermodelUnbridgedAll.spiritOriginUnderstoodOnlyBySpiritAction ∧
    ¬ IP1106_EucharisticScripturalLifeBridge
        (countermodelUnbridgedAll.scripturesVeneratedLikeLordsBody ∧
         countermodelUnbridgedAll.eucharisticReferenceKind = .eucharist)
        (countermodelUnbridgedAll.pastoralRegistry.pa104.node.cccId = 104)
        (countermodelUnbridgedAll.pastoralRegistry.pa131.node.cccId = 131)
        countermodelUnbridgedAll.scriptureAndEucharistNourishAndGovernWholeLife := by
  have hb := countermodelUnbridgedAll_satisfies_body
  refine ⟨?_, ?_, ?_⟩
  · intro hip0
    exact hip0.oneWordYieldsOneBookChrist
      hb.singleEternalWord
      hb.newTestamentInspiredAndUltimateTruth.2.2
      hb.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip2
    exact hip2.salvationFocusFrom109And107
      hb.pastoralRegistryIdsExact.2.1
      hb.inspiredAffirmationInerrantInSavingTruth
  · intro hip6
    exact hip6.oneTableAndFoodGovernChristianLife
      ⟨hb.veneratedLikeLordsBody, hb.oneTableEucharist⟩
      hb.pastoralRegistryIdsExact.1
      hb.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end FormalCCC.Models.Pillar1.SacredScripture
