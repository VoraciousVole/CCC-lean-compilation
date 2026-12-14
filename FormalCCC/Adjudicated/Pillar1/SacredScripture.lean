import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.SacredScripture
import FormalCCC.ImplicitPremises.Pillar1.SacredScripture

/-!
Adjudicated canonical formalization of Cluster `P1_05_SacredScripture`
(`CCC 101..141`, Tier 2, `dominant_register = R4_PASTORAL`, `inBriefBlock_04` / `B04`):
- Locks `CanonicalSacredScriptureModel`, `CanonicalSacredScriptureBody` (`CCC 101..133`),
  and `SacredScriptureInBriefPredicates` (`CCC 134..141`).
- Substantively formalizes all `20` `R1..R2` paragraphs (`101..103, 105..108, 114,
  119..121, 123..126, 134..136, 138..139`), remedying Blind A's unconstrained `Bool`
  fields on `102, 108` and explicit Old Covenant permanence (`121`) alongside
  DV 24 Word-of-God identity (`IP-1101`).
- Anchors all `21` `R4_PASTORAL` paragraphs (`104, 109..113, 115..118, 122, 127..133,
  137, 140..141`) non-vacuously via `Kernel.Pastoral` against `p1Chunk02`.
- Proves correspondence with `FormalCCC.BlindA.Pillar1.SacredScripture` and proves
  `body_entails_scripture_inBrief` isolating `IP-1100..IP-1106` explicitly.
-/

namespace FormalCCC.Adjudicated.Pillar1.SacredScripture

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.SacredScripture
open FormalCCC.BlindA.Pillar1.SacredScripture
  (GospelFormationStage TestamentDivision SacredScripturePastoralRegistry
   canonicalScripturePastoralRegistry)

/-! ## Section 1: Block Alignment & `R4_PASTORAL` Anchors (`21` Paragraphs in `p1Chunk02`) -/

/--
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Structural alignment of adjudicated `P1_05_SacredScripture` with `inBriefBlock_04` (`B04`).
-/
theorem adjudicated_inBriefBlock_B04_aligned :
    inBriefBlock_04.blockId = "B04" ∧
    inBriefBlock_04.pillar = 1 ∧
    inBriefBlock_04.bodyIds.length = 33 ∧
    inBriefBlock_04.inBriefIds = [134, 135, 136, 137, 138, 139, 140, 141] ∧
    inBriefBlock_04.isCrossArticle = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=104 span=0..277 register=R4_PASTORAL
@provenance ccc_id=109 span=0..222 register=R4_PASTORAL
@provenance ccc_id=110 span=0..421 register=R4_PASTORAL
@provenance ccc_id=111 span=0..398 register=R4_PASTORAL
@provenance ccc_id=112 span=0..573 register=R4_PASTORAL
@provenance ccc_id=113 span=0..453 register=R4_PASTORAL
@provenance ccc_id=115 span=0..319 register=R4_PASTORAL
@provenance ccc_id=116 span=0..205 register=R4_PASTORAL
@provenance ccc_id=117 span=0..752 register=R4_PASTORAL
@provenance ccc_id=118 span=0..157 register=R4_PASTORAL
@provenance ccc_id=122 span=0..533 register=R4_PASTORAL
@provenance ccc_id=127 span=0..626 register=R4_PASTORAL
@provenance ccc_id=128 span=0..312 register=R4_PASTORAL
@provenance ccc_id=129 span=0..548 register=R4_PASTORAL
@provenance ccc_id=130 span=0..294 register=R4_PASTORAL
@provenance ccc_id=131 span=0..318 register=R4_PASTORAL
@provenance ccc_id=132 span=0..330 register=R4_PASTORAL
@provenance ccc_id=133 span=0..227 register=R4_PASTORAL
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Canonical list of all `21` `R4_PASTORAL` structural anchors extracted from `p1Chunk02`.
-/
def adjScripturePastoralAnchorsFromRegistry
    (R : SacredScripturePastoralRegistry) : List PastoralAnchor :=
  [ R.pa104, R.pa109, R.pa110, R.pa111, R.lpa112.anchor, R.pa113, R.pa115
  , R.pa116, R.tp117.anchor, R.pa118, R.tp122.anchor, R.pa127, R.tp128.anchor
  , R.tp129.anchor, R.tp130.anchor, R.pa131, R.pa132, R.pa133, R.pa137
  , R.tp140.anchor, R.lpa141.anchor ]

/-- Canonical list of all `21` `R4_PASTORAL` anchors in `P1_05_SacredScripture`. -/
def adjScripturePastoralAnchors : List PastoralAnchor :=
  adjScripturePastoralAnchorsFromRegistry canonicalScripturePastoralRegistry

/-- Expected ordered CCC IDs of all `21` `R4_PASTORAL` paragraphs in `101..141`. -/
def expectedScripturePastoralIds : List Nat :=
  [ 104, 109, 110, 111, 112, 113, 115, 116, 117, 118, 122
  , 127, 128, 129, 130, 131, 132, 133, 137, 140, 141 ]

/--
@provenance ccc_id=112 span=0..573 register=R4_PASTORAL
@provenance ccc_id=117 span=0..752 register=R4_PASTORAL
@provenance ccc_id=122 span=0..533 register=R4_PASTORAL
@provenance ccc_id=128 span=0..312 register=R4_PASTORAL
@provenance ccc_id=129 span=0..548 register=R4_PASTORAL
@provenance ccc_id=130 span=0..294 register=R4_PASTORAL
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Non-vacuous verification of the `6` `TypologicalPrefiguration`s and `2` `LiturgicalPrayerAnchor`s
for `P1_05_SacredScripture`.
-/
theorem adjudicated_scripture_typologies_and_liturgy_verified :
    (∀ tp ∈ [ canonicalScripturePastoralRegistry.tp117
             , canonicalScripturePastoralRegistry.tp122
             , canonicalScripturePastoralRegistry.tp128
             , canonicalScripturePastoralRegistry.tp129
             , canonicalScripturePastoralRegistry.tp130
             , canonicalScripturePastoralRegistry.tp140 ],
      tp.fulfillmentCccIds.length ≥ 1 ∧
      tp.fulfillmentCccIds.all validParagraphId = true ∧
      tp.anchor.node.primaryRegister = .R4_PASTORAL) ∧
    (canonicalScripturePastoralRegistry.lpa112.disposesToOpenReception = true ∧
     canonicalScripturePastoralRegistry.lpa141.disposesToOpenReception = true) := by
  refine ⟨?_, ⟨rfl, rfl⟩⟩
  intro tp hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalSacredScriptureModel`, `CanonicalSacredScriptureBody`, `SacredScriptureInBriefPredicates`) -/

/--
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
Canonical adjudicated semantic model for `P1_05_SacredScripture` (`CCC 101..141`)
uniting `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Sacramental`, and `Kernel.Pastoral`
anchors (`21` `R4_PASTORAL` nodes) with uncovered *In Brief* bridge targets kept explicit.
-/
structure CanonicalSacredScriptureModel : Type 1 where
  -- Carriers
  SacredWriting : Type
  Affirmation : Type
  RevealedTruth : Type
  Interpretation : Type
  -- Kernel foundations (`101, 103, 119`)
  analogical : AnalogicalPredicationSystem
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  divineSubject : analogical.Entity
  creatureSubject : analogical.Entity
  eucharisticReferenceKind : SacramentKind
  -- Word condescension & living reading (`101..103, 108`)
  /-- @provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY -/
  divineCondescensionSpeaksHumanWords : Prop
  /-- @provenance ccc_id=102 span=0..415 register=R1_ONTOLOGY -/
  singleEternalWordAcrossAllScripture : Prop
  /-- @provenance ccc_id=102 span=0..415 register=R1_ONTOLOGY -/
  oneUtteranceTranscendingTime : Prop
  /-- @provenance ccc_id=103 span=0..218 register=R2_SACRAMENTAL -/
  scripturesVeneratedLikeLordsBody : Prop
  /-- @provenance ccc_id=108 span=0..376 register=R1_ONTOLOGY -/
  religionOfLivingWordNotDeadBook : Prop
  /-- @provenance ccc_id=108 span=0..376 register=R1_ONTOLOGY -/
  christThroughSpiritOpensMinds : Prop
  -- Inspiration, dual authorship, and salvific inerrancy (`105..107`)
  isCanonicalBook : SacredWriting → Prop
  writtenUnderSpiritInspiration : SacredWriting → Prop
  hasGodAsAuthor : SacredWriting → Prop
  /-- @provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY -/
  churchAcceptsWholeWithAllParts : Prop
  /-- @provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY -/
  handedOnToChurchAsGodAuthored : Prop
  /-- @provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY -/
  humanWritersAreTrueAuthors : Prop
  /-- @provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY -/
  humanAuthorsUsedOwnFaculties : Prop
  /-- @provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY -/
  wroteAllAndOnlyWhatGodWilled : Prop
  affirmedByInspiredWriter : Affirmation → Prop
  affirmedByHolySpirit : Affirmation → Prop
  teachesSavingTruthWithoutError : Affirmation → Prop
  -- Analogy of faith & ecclesial exegesis (`114, 119`)
  coherentWithinPlanOfRevelation : RevealedTruth → RevealedTruth → Prop
  exegeticalResearchServesChurchJudgment : Prop
  subjectToChurchJudgment : Interpretation → Prop
  -- Canon, testament unity, Gospels, and three stages (`120..121, 123..126`)
  /-- @provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY -/
  discernedByApostolicTradition : Prop
  otBookCount : Nat
  otJerLamCombinedCount : Nat
  ntBookCount : Nat
  veneratedAsTrueWordOfGod : TestamentDivision → Prop
  divinelyInspired : TestamentDivision → Prop
  canBeRejectedAsVoid : TestamentDivision → Prop
  /-- @provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY -/
  otIndispensablePermanentValue : Prop
  /-- @provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY -/
  oldCovenantNeverRevoked : Prop
  /-- @provenance ccc_id=124 span=0..400 register=R1_ONTOLOGY -/
  centralObjectOfNtIsJesusChrist : Prop
  /-- @provenance ccc_id=125 span=0..148 register=R1_ONTOLOGY -/
  fourGospelCount : Nat
  /-- @provenance ccc_id=125 span=0..148 register=R1_ONTOLOGY -/
  gospelsHeartPrincipalSourceOfWord : Prop
  /-- @provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY -/
  stageAttested : GospelFormationStage → Prop
  /-- @provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY -/
  honestTruthAboutJesusDelivered : Prop
  -- Pastoral registry (`21` R4_PASTORAL anchors)
  pastoralRegistry : SacredScripturePastoralRegistry
  pastoralAnchors : List PastoralAnchor
  -- Unassumed *In Brief* bridge target predicates (`134..135, 137..141`)
  /-- @provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY -/
  allScriptureIsOneBookChrist : Prop
  /-- @provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY -/
  allScriptureSpeaksOfAndFulfilledInChrist : Prop
  /-- @provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY -/
  booksContainAndTrulyAreWordOfGod : Prop
  /-- @provenance ccc_id=137 span=0..269 register=R4_PASTORAL -/
  interpretationAttendsToGodsSalvificDisclosure : Prop
  /-- @provenance ccc_id=137 span=0..269 register=R4_PASTORAL -/
  spiritOriginUnderstoodOnlyBySpiritAction : Prop
  /-- @provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY -/
  churchAcceptsAndVeneratesBothTestaments : Prop
  /-- @provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY -/
  fourGospelsOccupyCentralPlaceAroundChrist : Prop
  /-- @provenance ccc_id=140 span=0..229 register=R4_PASTORAL -/
  twoTestamentsUnityFromOnePlanAndPreparationFulfillment : Prop
  /-- @provenance ccc_id=141 span=0..235 register=R4_PASTORAL -/
  scriptureAndEucharistNourishAndGovernWholeLife : Prop

def registryIdsExactProp (R : SacredScripturePastoralRegistry) : Prop :=
  R.pa104.node.cccId = 104 ∧ R.pa109.node.cccId = 109 ∧ R.pa110.node.cccId = 110 ∧
  R.pa111.node.cccId = 111 ∧ R.lpa112.anchor.node.cccId = 112 ∧ R.pa113.node.cccId = 113 ∧
  R.pa115.node.cccId = 115 ∧ R.pa116.node.cccId = 116 ∧ R.tp117.anchor.node.cccId = 117 ∧
  R.pa118.node.cccId = 118 ∧ R.tp122.anchor.node.cccId = 122 ∧ R.pa127.node.cccId = 127 ∧
  R.tp128.anchor.node.cccId = 128 ∧ R.tp129.anchor.node.cccId = 129 ∧ R.tp130.anchor.node.cccId = 130 ∧
  R.pa131.node.cccId = 131 ∧ R.pa132.node.cccId = 132 ∧ R.pa133.node.cccId = 133 ∧
  R.pa137.node.cccId = 137 ∧ R.tp140.anchor.node.cccId = 140 ∧ R.lpa141.anchor.node.cccId = 141

/--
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
Adjudicated Body doctrine structure scoped strictly to `CCC 101..133` without
smoothing uncovered *In Brief* bridge claims (`IP-1100 .. IP-1106`).
-/
structure CanonicalSacredScriptureBody (M : CanonicalSacredScriptureModel) : Prop where
  -- Analogical & Christological condescension (`101..103, 108`)
  isCreatorWitness : M.analogical.isCreator M.divineSubject
  isCreatureWitness : M.analogical.isCreature M.creatureSubject
  condescensionSpeaksHumanWords : M.divineCondescensionSpeaksHumanWords
  christologyCanonical : M.christology.isCanonical = true
  singleEternalWord : M.singleEternalWordAcrossAllScripture
  oneUtteranceTranscendsTime : M.oneUtteranceTranscendingTime
  veneratedLikeLordsBody : M.scripturesVeneratedLikeLordsBody
  oneTableEucharist : M.eucharisticReferenceKind = .eucharist
  religionOfLivingWord : M.religionOfLivingWordNotDeadBook
  christOpensMindsViaSpirit : M.christThroughSpiritOpensMinds
  -- Inspiration, dual authorship, and inerrancy (`105..107`)
  canonicalBooksInspiredAndGodAuthored :
    ∀ w : M.SacredWriting, M.isCanonicalBook w →
      M.writtenUnderSpiritInspiration w ∧ M.hasGodAsAuthor w
  churchAcceptsWholeCanon : M.churchAcceptsWholeWithAllParts
  handedOnAsGodAuthored : M.handedOnToChurchAsGodAuthored
  dualAuthorshipCoherence :
    M.humanWritersAreTrueAuthors ∧
    M.humanAuthorsUsedOwnFaculties ∧
    M.wroteAllAndOnlyWhatGodWilled
  writerAffirmationEqualsSpiritAffirmation :
    ∀ a : M.Affirmation, M.affirmedByInspiredWriter a → M.affirmedByHolySpirit a
  inspiredAffirmationInerrantInSavingTruth :
    ∀ a : M.Affirmation, M.affirmedByHolySpirit a → M.teachesSavingTruthWithoutError a
  -- Analogy of faith & ecclesial exegesis (`114, 119`)
  analogyOfFaithUniversalCoherence :
    ∀ t1 t2 : M.RevealedTruth, M.coherentWithinPlanOfRevelation t1 t2
  researchServesChurchJudgment : M.exegeticalResearchServesChurchJudgment
  allInterpretationsSubjectToChurch :
    ∀ interp : M.Interpretation, M.subjectToChurchJudgment interp
  churchExercisesDivineCommission : M.ecclesial.isCanonical = true
  -- Canon, OT permanence, NT Christocentrism, Gospels, and three stages (`120..126`)
  discernedByApostolicTradition : M.discernedByApostolicTradition
  canonCountsExact :
    M.otBookCount = 46 ∧ M.otJerLamCombinedCount = 45 ∧ M.ntBookCount = 27
  oldTestamentInspiredAndPermanent :
    M.divinelyInspired .oldTestament ∧
    M.otIndispensablePermanentValue ∧
    M.oldCovenantNeverRevoked
  antiMarcionismAndOtVeneration :
    M.veneratedAsTrueWordOfGod .oldTestament ∧
    ¬ M.canBeRejectedAsVoid .oldTestament
  newTestamentInspiredAndUltimateTruth :
    M.divinelyInspired .newTestament ∧
    M.veneratedAsTrueWordOfGod .newTestament ∧
    M.centralObjectOfNtIsJesusChrist
  fourGospelsHeart :
    M.fourGospelCount = 4 ∧ M.gospelsHeartPrincipalSourceOfWord
  gospelHistoricityAndThreeStagesHold :
    M.stageAttested .jesusEarthlyLifeAndTeaching ∧
    M.stageAttested .apostolicOralPreaching ∧
    M.stageAttested .writtenFourGospels ∧
    M.honestTruthAboutJesusDelivered

  -- Verified `21` `R4_PASTORAL` anchors (`104, 109..113, 115..118, 122, 127..133, 137, 140..141`)
  pastoralRegistryIdsExact : registryIdsExactProp M.pastoralRegistry
  pastoralAnchorsIntact :
    M.pastoralAnchors.length = 21 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = expectedScripturePastoralIds ∧
    (∀ pa ∈ M.pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL)

/-! ## Section 3: Locked *In Brief* Target Predicates (`CCC 134..141`) -/

/-- @provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY -/
def InBrief134 (M : CanonicalSacredScriptureModel) : Prop :=
  M.singleEternalWordAcrossAllScripture ∧
  M.allScriptureIsOneBookChrist ∧
  M.allScriptureSpeaksOfAndFulfilledInChrist

/-- @provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY -/
def InBrief135 (M : CanonicalSacredScriptureModel) : Prop :=
  (∀ w : M.SacredWriting, M.isCanonicalBook w →
    M.writtenUnderSpiritInspiration w ∧ M.hasGodAsAuthor w) ∧
  M.booksContainAndTrulyAreWordOfGod

/-- @provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY -/
def InBrief136 (M : CanonicalSacredScriptureModel) : Prop :=
  (∀ w : M.SacredWriting, M.isCanonicalBook w → M.hasGodAsAuthor w) ∧
  M.humanWritersAreTrueAuthors ∧
  M.humanAuthorsUsedOwnFaculties ∧
  (∀ a : M.Affirmation, M.affirmedByInspiredWriter a →
    M.teachesSavingTruthWithoutError a)

/-- @provenance ccc_id=137 span=0..269 register=R4_PASTORAL -/
def InBrief137 (M : CanonicalSacredScriptureModel) : Prop :=
  M.pastoralRegistry.pa137.node.cccId = 137 ∧
  M.interpretationAttendsToGodsSalvificDisclosure ∧
  M.spiritOriginUnderstoodOnlyBySpiritAction

/-- @provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY -/
def InBrief138 (M : CanonicalSacredScriptureModel) : Prop :=
  M.otBookCount = 46 ∧
  M.ntBookCount = 27 ∧
  M.divinelyInspired .oldTestament ∧
  M.divinelyInspired .newTestament ∧
  M.churchAcceptsAndVeneratesBothTestaments

/-- @provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY -/
def InBrief139 (M : CanonicalSacredScriptureModel) : Prop :=
  M.fourGospelCount = 4 ∧
  M.centralObjectOfNtIsJesusChrist ∧
  M.fourGospelsOccupyCentralPlaceAroundChrist

/-- @provenance ccc_id=140 span=0..229 register=R4_PASTORAL -/
def InBrief140 (M : CanonicalSacredScriptureModel) : Prop :=
  M.pastoralRegistry.tp140.anchor.node.cccId = 140 ∧
  M.veneratedAsTrueWordOfGod .oldTestament ∧
  M.veneratedAsTrueWordOfGod .newTestament ∧
  M.twoTestamentsUnityFromOnePlanAndPreparationFulfillment

/-- @provenance ccc_id=141 span=0..235 register=R4_PASTORAL -/
def InBrief141 (M : CanonicalSacredScriptureModel) : Prop :=
  M.pastoralRegistry.lpa141.anchor.node.cccId = 141 ∧
  M.scripturesVeneratedLikeLordsBody ∧
  M.scriptureAndEucharistNourishAndGovernWholeLife

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY
@provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
@provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY
@provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Locked *In Brief* bundle (`B04`: `CCC 134..141`) for `P1_05_SacredScripture`.
-/
structure SacredScriptureInBriefPredicates (M : CanonicalSacredScriptureModel) : Prop where
  ib134 : InBrief134 M
  ib135 : InBrief135 M
  ib136 : InBrief136 M
  ib137 : InBrief137 M
  ib138 : InBrief138 M
  ib139 : InBrief139 M
  ib140 : InBrief140 M
  ib141 : InBrief141 M

/-! ## Section 4: Pastoral Anchor Verification & Guardrail Theorems -/

/--
@provenance ccc_id=104 span=0..277 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Non-vacuous verification that all `21` `R4_PASTORAL` paragraphs in `CanonicalSacredScriptureModel`
have unique IDs matching `expectedScripturePastoralIds` and bounded character spans.
-/
theorem adjudicated_scripture_pastoral_anchors_verified
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M) :
    M.pastoralAnchors.length = 21 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = expectedScripturePastoralIds ∧
    (M.pastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    ∀ pa ∈ M.pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL := by
  rcases hBody.pastoralAnchorsIntact with ⟨hlen, hmap, hbounds⟩
  refine ⟨hlen, hmap, ?_, hbounds⟩
  rw [hmap]
  decide

/--
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY
@provenance ccc_id=119 span=0..573 register=R2_SACRAMENTAL
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=123 span=0..205 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
Guardrail theorem blocking Marcionism, mechanical dictation, Creator-creature
collapse, Christological monophysitism, and relativist ecclesiology.
-/
theorem adjudicated_scripture_blocks_marcionism_dictation_and_collapse
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M) :
    ¬ M.canBeRejectedAsVoid .oldTestament ∧
    M.veneratedAsTrueWordOfGod .oldTestament ∧
    M.oldCovenantNeverRevoked ∧
    M.humanWritersAreTrueAuthors ∧
    M.humanAuthorsUsedOwnFaculties ∧
    M.otBookCount ≠ M.ntBookCount ∧
    GospelFormationStage.jesusEarthlyLifeAndTeaching ≠ GospelFormationStage.writtenFourGospels ∧
    M.divineSubject ≠ M.creatureSubject ∧
    M.christology.divineNature ≠ M.christology.humanNature ∧
    M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity := by
  have hEccl := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  refine ⟨hBody.antiMarcionismAndOtVeneration.2,
    hBody.antiMarcionismAndOtVeneration.1,
    hBody.oldTestamentInspiredAndPermanent.2.2,
    hBody.dualAuthorshipCoherence.1,
    hBody.dualAuthorshipCoherence.2.1,
    ?_, ?_,
    analogical_separates_creator_and_creature M.analogical
      hBody.isCreatorWitness hBody.isCreatureWitness,
    M.christology.twoDistinctNatures,
    hEccl.2.2.2⟩
  · rw [hBody.canonCountsExact.1, hBody.canonCountsExact.2.2]
    decide
  · intro h
    cases h

/-! ## Section 5: Direct and Bridge-Parameterized *In Brief* Entailments (`IP-1100 .. IP-1106`) -/

/--
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=106 span=0..343 register=R1_ONTOLOGY
@provenance ccc_id=107 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=136 span=0..208 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief136` from `CCC 105..107`.
-/
theorem body_directly_entails_inBrief136
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M) :
    InBrief136 M :=
  ⟨fun w hw => (hBody.canonicalBooksInspiredAndGodAuthored w hw).2,
   hBody.dualAuthorshipCoherence.1,
   hBody.dualAuthorshipCoherence.2.1,
   fun a ha =>
     hBody.inspiredAffirmationInerrantInSavingTruth a
       (hBody.writerAffirmationEqualsSpiritAffirmation a ha)⟩

/--
@provenance ccc_id=102 span=0..415 register=R1_ONTOLOGY
@provenance ccc_id=112 span=0..573 register=R4_PASTORAL
@provenance ccc_id=124 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=128 span=0..312 register=R4_PASTORAL
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
Entailment of `InBrief134` explicitly isolating `IP-1100` (`IP1100_ChristologicalBookUnityBridge`).
-/
theorem body_entails_inBrief134
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1100 : IP1100_ChristologicalBookUnityBridge
      M.singleEternalWordAcrossAllScripture
      M.centralObjectOfNtIsJesusChrist
      (M.pastoralRegistry.tp128.anchor.node.cccId = 128)
      M.allScriptureIsOneBookChrist
      M.allScriptureSpeaksOfAndFulfilledInChrist) :
    InBrief134 M :=
  ⟨hBody.singleEternalWord,
   hip1100.oneWordYieldsOneBookChrist
     hBody.singleEternalWord
     hBody.newTestamentInspiredAndUltimateTruth.2.2
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hip1100.christologicalScriptureFulfillment
     hBody.newTestamentInspiredAndUltimateTruth.2.2
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=104 span=0..277 register=R4_PASTORAL
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=107 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY
Entailment of `InBrief135` explicitly isolating `IP-1101` (`IP1101_InspirationWordOfGodBridge`).
-/
theorem body_entails_inBrief135
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1101 : IP1101_InspirationWordOfGodBridge
      M.SacredWriting M.isCanonicalBook M.writtenUnderSpiritInspiration M.hasGodAsAuthor
      (M.pastoralRegistry.pa104.node.cccId = 104 ∧ M.handedOnToChurchAsGodAuthored)
      M.booksContainAndTrulyAreWordOfGod) :
    InBrief135 M :=
  ⟨hBody.canonicalBooksInspiredAndGodAuthored,
   hip1101.inspiredDivineAuthorshipIsWordOfGod
     hBody.canonicalBooksInspiredAndGodAuthored
     ⟨hBody.pastoralRegistryIdsExact.1, hBody.handedOnAsGodAuthored⟩⟩

/--
@provenance ccc_id=107 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=108 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=109 span=0..222 register=R4_PASTORAL
@provenance ccc_id=111 span=0..398 register=R4_PASTORAL
@provenance ccc_id=137 span=0..269 register=R4_PASTORAL
Entailment of `InBrief137` explicitly isolating `IP-1102` (`IP1102_SpiritHermeneuticBridge`).
-/
theorem body_entails_inBrief137
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1102 : IP1102_SpiritHermeneuticBridge
      M.christThroughSpiritOpensMinds
      (M.pastoralRegistry.pa109.node.cccId = 109)
      (M.pastoralRegistry.pa111.node.cccId = 111)
      (∀ a : M.Affirmation, M.affirmedByHolySpirit a → M.teachesSavingTruthWithoutError a)
      M.interpretationAttendsToGodsSalvificDisclosure
      M.spiritOriginUnderstoodOnlyBySpiritAction) :
    InBrief137 M :=
  ⟨hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hip1102.salvationFocusFrom109And107
     hBody.pastoralRegistryIdsExact.2.1
     hBody.inspiredAffirmationInerrantInSavingTruth,
   hip1102.spiritRequiresSpiritAction
     hBody.christOpensMindsViaSpirit
     hBody.pastoralRegistryIdsExact.2.2.2.1⟩

/--
@provenance ccc_id=103 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=105 span=0..549 register=R1_ONTOLOGY
@provenance ccc_id=120 span=0..1146 register=R1_ONTOLOGY
@provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=123 span=0..205 register=R1_ONTOLOGY
@provenance ccc_id=138 span=0..107 register=R1_ONTOLOGY
Entailment of `InBrief138` explicitly isolating `IP-1103` (`IP1103_CanonicalVenerationBridge`).
-/
theorem body_entails_inBrief138
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1103 : IP1103_CanonicalVenerationBridge
      M.otBookCount M.ntBookCount
      M.churchAcceptsWholeWithAllParts
      M.scripturesVeneratedLikeLordsBody
      (M.divinelyInspired .oldTestament ∧ M.divinelyInspired .newTestament)
      M.churchAcceptsAndVeneratesBothTestaments) :
    InBrief138 M :=
  ⟨hBody.canonCountsExact.1,
   hBody.canonCountsExact.2.2,
   hBody.oldTestamentInspiredAndPermanent.1,
   hBody.newTestamentInspiredAndUltimateTruth.1,
   hip1103.jointCanonAcceptanceAndVeneration
     hBody.canonCountsExact.1
     hBody.canonCountsExact.2.2
     hBody.churchAcceptsWholeCanon
     hBody.veneratedLikeLordsBody
     ⟨hBody.oldTestamentInspiredAndPermanent.1, hBody.newTestamentInspiredAndUltimateTruth.1⟩⟩

/--
@provenance ccc_id=124 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=125 span=0..148 register=R1_ONTOLOGY
@provenance ccc_id=126 span=0..1013 register=R1_ONTOLOGY
@provenance ccc_id=139 span=0..77 register=R1_ONTOLOGY
Entailment of `InBrief139` explicitly isolating `IP-1104` (`IP1104_GospelCentralityBridge`).
-/
theorem body_entails_inBrief139
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1104 : IP1104_GospelCentralityBridge
      M.fourGospelCount
      M.gospelsHeartPrincipalSourceOfWord
      M.centralObjectOfNtIsJesusChrist
      M.fourGospelsOccupyCentralPlaceAroundChrist) :
    InBrief139 M :=
  ⟨hBody.fourGospelsHeart.1,
   hBody.newTestamentInspiredAndUltimateTruth.2.2,
   hip1104.gospelsCentralBecauseOfChrist
     hBody.fourGospelsHeart.1
     hBody.fourGospelsHeart.2
     hBody.newTestamentInspiredAndUltimateTruth.2.2⟩

/--
@provenance ccc_id=114 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=122 span=0..533 register=R4_PASTORAL
@provenance ccc_id=128 span=0..312 register=R4_PASTORAL
@provenance ccc_id=129 span=0..548 register=R4_PASTORAL
@provenance ccc_id=140 span=0..229 register=R4_PASTORAL
Entailment of `InBrief140` explicitly isolating `IP-1105` (`IP1105_TwoTestamentsUnityBridge`).
-/
theorem body_entails_inBrief140
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1105 : IP1105_TwoTestamentsUnityBridge
      (∀ t1 t2 : M.RevealedTruth, M.coherentWithinPlanOfRevelation t1 t2)
      (M.pastoralRegistry.tp122.anchor.node.cccId = 122)
      (M.pastoralRegistry.tp128.anchor.node.cccId = 128)
      (M.pastoralRegistry.tp129.anchor.node.cccId = 129)
      M.twoTestamentsUnityFromOnePlanAndPreparationFulfillment) :
    InBrief140 M :=
  ⟨hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.antiMarcionismAndOtVeneration.1,
   hBody.newTestamentInspiredAndUltimateTruth.2.1,
   hip1105.onePlanPreparationAndFulfillment
     hBody.analogyOfFaithUniversalCoherence
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.1
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.1
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=103 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=104 span=0..277 register=R4_PASTORAL
@provenance ccc_id=131 span=0..318 register=R4_PASTORAL
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Entailment of `InBrief141` explicitly isolating `IP-1106` (`IP1106_EucharisticScripturalLifeBridge`).
-/
theorem body_entails_inBrief141
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1106 : IP1106_EucharisticScripturalLifeBridge
      (M.scripturesVeneratedLikeLordsBody ∧ M.eucharisticReferenceKind = .eucharist)
      (M.pastoralRegistry.pa104.node.cccId = 104)
      (M.pastoralRegistry.pa131.node.cccId = 131)
      M.scriptureAndEucharistNourishAndGovernWholeLife) :
    InBrief141 M :=
  ⟨hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hBody.veneratedLikeLordsBody,
   hip1106.oneTableAndFoodGovernChristianLife
     ⟨hBody.veneratedLikeLordsBody, hBody.oneTableEucharist⟩
     hBody.pastoralRegistryIdsExact.1
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Master *In Brief* entailment theorem proving `SacredScriptureInBriefPredicates M`
from `CanonicalSacredScriptureBody M` plus explicit implicit premises `IP-1100 .. IP-1106`.
-/
theorem body_entails_scripture_inBrief
    (M : CanonicalSacredScriptureModel) (hBody : CanonicalSacredScriptureBody M)
    (hip1100 : IP1100_ChristologicalBookUnityBridge
      M.singleEternalWordAcrossAllScripture
      M.centralObjectOfNtIsJesusChrist
      (M.pastoralRegistry.tp128.anchor.node.cccId = 128)
      M.allScriptureIsOneBookChrist
      M.allScriptureSpeaksOfAndFulfilledInChrist)
    (hip1101 : IP1101_InspirationWordOfGodBridge
      M.SacredWriting M.isCanonicalBook M.writtenUnderSpiritInspiration M.hasGodAsAuthor
      (M.pastoralRegistry.pa104.node.cccId = 104 ∧ M.handedOnToChurchAsGodAuthored)
      M.booksContainAndTrulyAreWordOfGod)
    (hip1102 : IP1102_SpiritHermeneuticBridge
      M.christThroughSpiritOpensMinds
      (M.pastoralRegistry.pa109.node.cccId = 109)
      (M.pastoralRegistry.pa111.node.cccId = 111)
      (∀ a : M.Affirmation, M.affirmedByHolySpirit a → M.teachesSavingTruthWithoutError a)
      M.interpretationAttendsToGodsSalvificDisclosure
      M.spiritOriginUnderstoodOnlyBySpiritAction)
    (hip1103 : IP1103_CanonicalVenerationBridge
      M.otBookCount M.ntBookCount
      M.churchAcceptsWholeWithAllParts
      M.scripturesVeneratedLikeLordsBody
      (M.divinelyInspired .oldTestament ∧ M.divinelyInspired .newTestament)
      M.churchAcceptsAndVeneratesBothTestaments)
    (hip1104 : IP1104_GospelCentralityBridge
      M.fourGospelCount
      M.gospelsHeartPrincipalSourceOfWord
      M.centralObjectOfNtIsJesusChrist
      M.fourGospelsOccupyCentralPlaceAroundChrist)
    (hip1105 : IP1105_TwoTestamentsUnityBridge
      (∀ t1 t2 : M.RevealedTruth, M.coherentWithinPlanOfRevelation t1 t2)
      (M.pastoralRegistry.tp122.anchor.node.cccId = 122)
      (M.pastoralRegistry.tp128.anchor.node.cccId = 128)
      (M.pastoralRegistry.tp129.anchor.node.cccId = 129)
      M.twoTestamentsUnityFromOnePlanAndPreparationFulfillment)
    (hip1106 : IP1106_EucharisticScripturalLifeBridge
      (M.scripturesVeneratedLikeLordsBody ∧ M.eucharisticReferenceKind = .eucharist)
      (M.pastoralRegistry.pa104.node.cccId = 104)
      (M.pastoralRegistry.pa131.node.cccId = 131)
      M.scriptureAndEucharistNourishAndGovernWholeLife) :
    SacredScriptureInBriefPredicates M :=
  { ib134 := body_entails_inBrief134 M hBody hip1100
    ib135 := body_entails_inBrief135 M hBody hip1101
    ib136 := body_directly_entails_inBrief136 M hBody
    ib137 := body_entails_inBrief137 M hBody hip1102
    ib138 := body_entails_inBrief138 M hBody hip1103
    ib139 := body_entails_inBrief139 M hBody hip1104
    ib140 := body_entails_inBrief140 M hBody hip1105
    ib141 := body_entails_inBrief141 M hBody hip1106 }

/-! ## Section 6: Correspondence with Blind Track A (`Canonical ↔ BlindA`) -/

/--
@provenance ccc_id=101 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=133 span=0..227 register=R4_PASTORAL
Embed `(M, hBody)` together with `IP-1101` (`booksAreTrulyWordOfGod` in `105/104 -> 135`)
into `FormalCCC.BlindA.Pillar1.SacredScripture.SacredScriptureBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalSacredScriptureModel)
    (hBody : CanonicalSacredScriptureBody M)
    (hip1101 : IP1101_InspirationWordOfGodBridge
      M.SacredWriting M.isCanonicalBook M.writtenUnderSpiritInspiration M.hasGodAsAuthor
      (M.pastoralRegistry.pa104.node.cccId = 104 ∧ M.handedOnToChurchAsGodAuthored)
      M.booksContainAndTrulyAreWordOfGod) :
    FormalCCC.BlindA.Pillar1.SacredScripture.SacredScriptureBodyDoctrine :=
  let _ := hip1101.inspiredDivineAuthorshipIsWordOfGod
    hBody.canonicalBooksInspiredAndGodAuthored
    ⟨hBody.pastoralRegistryIdsExact.1, hBody.handedOnAsGodAuthored⟩
  { word :=
      { analogical := M.analogical
        christology := M.christology
        divineCondescensionSpeaksHumanWords := true
        analogousToIncarnationOfWord := hBody.christologyCanonical
        singleEternalWordAcrossAllScripture := true
        oneUtteranceTranscendingTime := true
        scripturesVeneratedLikeLordsBody := true
        eucharisticReferenceKind := .eucharist
        oneTableOfWordAndLordsBody := rfl
        religionOfLivingWordNotDeadBook := true
        christThroughSpiritOpensMinds := true }
    inspiration :=
      { SacredWriting := M.SacredWriting
        Affirmation := M.Affirmation
        isCanonicalBook := M.isCanonicalBook
        writtenUnderSpiritInspiration := M.writtenUnderSpiritInspiration
        hasGodAsAuthor := M.hasGodAsAuthor
        humanWritersAreTrueAuthors := true
        humanAuthorsUsedOwnFaculties := true
        wroteAllAndOnlyWhatGodWilled := true
        canonicalBooksInspiredAndGodAuthored := hBody.canonicalBooksInspiredAndGodAuthored
        churchAcceptsWholeWithAllParts := true
        dualAuthorshipCoherence := ⟨rfl, rfl, rfl⟩
        affirmedByInspiredWriter := M.affirmedByInspiredWriter
        affirmedByHolySpirit := M.affirmedByHolySpirit
        teachesSavingTruthWithoutError := M.teachesSavingTruthWithoutError
        writerAffirmationEqualsSpiritAffirmation := hBody.writerAffirmationEqualsSpiritAffirmation
        inspiredAffirmationInerrantInSavingTruth := hBody.inspiredAffirmationInerrantInSavingTruth
        booksAreTrulyWordOfGod := true }
    exegesis :=
      { RevealedTruth := M.RevealedTruth
        Interpretation := M.Interpretation
        ecclesial := M.ecclesial
        coherentWithinPlanOfRevelation := M.coherentWithinPlanOfRevelation
        analogyOfFaithUniversalCoherence := hBody.analogyOfFaithUniversalCoherence
        exegeticalResearchServesChurchJudgment := true
        subjectToChurchJudgment := M.subjectToChurchJudgment
        allInterpretationsSubjectToChurch := hBody.allInterpretationsSubjectToChurch
        churchExercisesDivineCommission := hBody.churchExercisesDivineCommission }
    canon :=
      { discernedByApostolicTradition := true
        otBookCount := M.otBookCount
        otJerLamCombinedCount := M.otJerLamCombinedCount
        ntBookCount := M.ntBookCount
        canonCountsExact := hBody.canonCountsExact
        veneratedAsTrueWordOfGod := M.veneratedAsTrueWordOfGod
        divinelyInspired := M.divinelyInspired
        canBeRejectedAsVoid := M.canBeRejectedAsVoid
        oldTestamentInspiredAndUnrevoked :=
          ⟨hBody.oldTestamentInspiredAndPermanent.1, hBody.antiMarcionismAndOtVeneration.1⟩
        antiMarcionismRefutesOtRejection := hBody.antiMarcionismAndOtVeneration.2
        newTestamentInspiredAndUltimateTruth :=
          ⟨hBody.newTestamentInspiredAndUltimateTruth.1,
           hBody.newTestamentInspiredAndUltimateTruth.2.1⟩
        centralObjectOfNtIsJesusChrist := true
        fourGospelCount := M.fourGospelCount
        fourGospelsHeartOfAllScriptures := hBody.fourGospelsHeart.1
        stageAttested := M.stageAttested
        gospelHistoricityAndThreeStagesHold :=
          ⟨hBody.gospelHistoricityAndThreeStagesHold.1,
           hBody.gospelHistoricityAndThreeStagesHold.2.1,
           hBody.gospelHistoricityAndThreeStagesHold.2.2.1⟩
        honestTruthAboutJesusDelivered := true }
    pastoral := M.pastoralRegistry
    allScriptureIsOneBookChrist := M.allScriptureIsOneBookChrist
    allScriptureSpeaksOfAndFulfilledInChrist := M.allScriptureSpeaksOfAndFulfilledInChrist
    interpretationAttendsToGodsSalvificDisclosure := M.interpretationAttendsToGodsSalvificDisclosure
    spiritOriginUnderstoodOnlyBySpiritAction := M.spiritOriginUnderstoodOnlyBySpiritAction
    churchAcceptsAndVeneratesBothTestaments := M.churchAcceptsAndVeneratesBothTestaments
    fourGospelsOccupyCentralPlaceAroundChrist := M.fourGospelsOccupyCentralPlaceAroundChrist
    twoTestamentsUnityFromOnePlanAndPreparationFulfillment :=
      M.twoTestamentsUnityFromOnePlanAndPreparationFulfillment
    scriptureAndEucharistNourishAndGovernWholeLife := M.scriptureAndEucharistNourishAndGovernWholeLife
    bodyConstraintsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

/-- Lift Blind Track A's `SacredScriptureBodyDoctrine` into `CanonicalSacredScriptureModel`. -/
def blindAToCanonical
    (B : FormalCCC.BlindA.Pillar1.SacredScripture.SacredScriptureBodyDoctrine)
    (g c : B.word.analogical.Entity) :
    CanonicalSacredScriptureModel where
  SacredWriting := B.inspiration.SacredWriting
  Affirmation := B.inspiration.Affirmation
  RevealedTruth := B.exegesis.RevealedTruth
  Interpretation := B.exegesis.Interpretation
  analogical := B.word.analogical
  christology := B.word.christology
  ecclesial := B.exegesis.ecclesial
  divineSubject := g
  creatureSubject := c
  eucharisticReferenceKind := B.word.eucharisticReferenceKind
  divineCondescensionSpeaksHumanWords := B.word.divineCondescensionSpeaksHumanWords = true
  singleEternalWordAcrossAllScripture := B.word.singleEternalWordAcrossAllScripture = true
  oneUtteranceTranscendingTime := B.word.oneUtteranceTranscendingTime = true
  scripturesVeneratedLikeLordsBody := B.word.scripturesVeneratedLikeLordsBody = true
  religionOfLivingWordNotDeadBook := B.word.religionOfLivingWordNotDeadBook = true
  christThroughSpiritOpensMinds := B.word.christThroughSpiritOpensMinds = true
  isCanonicalBook := B.inspiration.isCanonicalBook
  writtenUnderSpiritInspiration := B.inspiration.writtenUnderSpiritInspiration
  hasGodAsAuthor := B.inspiration.hasGodAsAuthor
  churchAcceptsWholeWithAllParts := B.inspiration.churchAcceptsWholeWithAllParts = true
  handedOnToChurchAsGodAuthored := B.inspiration.churchAcceptsWholeWithAllParts = true
  humanWritersAreTrueAuthors := B.inspiration.humanWritersAreTrueAuthors = true
  humanAuthorsUsedOwnFaculties := B.inspiration.humanAuthorsUsedOwnFaculties = true
  wroteAllAndOnlyWhatGodWilled := B.inspiration.wroteAllAndOnlyWhatGodWilled = true
  affirmedByInspiredWriter := B.inspiration.affirmedByInspiredWriter
  affirmedByHolySpirit := B.inspiration.affirmedByHolySpirit
  teachesSavingTruthWithoutError := B.inspiration.teachesSavingTruthWithoutError
  coherentWithinPlanOfRevelation := B.exegesis.coherentWithinPlanOfRevelation
  exegeticalResearchServesChurchJudgment := B.exegesis.exegeticalResearchServesChurchJudgment = true
  subjectToChurchJudgment := B.exegesis.subjectToChurchJudgment
  discernedByApostolicTradition := B.canon.discernedByApostolicTradition = true
  otBookCount := B.canon.otBookCount
  otJerLamCombinedCount := B.canon.otJerLamCombinedCount
  ntBookCount := B.canon.ntBookCount
  veneratedAsTrueWordOfGod := B.canon.veneratedAsTrueWordOfGod
  divinelyInspired := B.canon.divinelyInspired
  canBeRejectedAsVoid := B.canon.canBeRejectedAsVoid
  otIndispensablePermanentValue :=
    B.canon.divinelyInspired .oldTestament ∧ ¬ B.canon.canBeRejectedAsVoid .oldTestament
  oldCovenantNeverRevoked := ¬ B.canon.canBeRejectedAsVoid .oldTestament
  centralObjectOfNtIsJesusChrist := B.canon.centralObjectOfNtIsJesusChrist = true
  fourGospelCount := B.canon.fourGospelCount
  gospelsHeartPrincipalSourceOfWord := B.canon.fourGospelCount = 4
  stageAttested := B.canon.stageAttested
  honestTruthAboutJesusDelivered := B.canon.honestTruthAboutJesusDelivered = true
  pastoralRegistry := B.pastoral
  pastoralAnchors := adjScripturePastoralAnchorsFromRegistry B.pastoral
  allScriptureIsOneBookChrist := B.allScriptureIsOneBookChrist
  allScriptureSpeaksOfAndFulfilledInChrist := B.allScriptureSpeaksOfAndFulfilledInChrist
  booksContainAndTrulyAreWordOfGod := B.inspiration.booksAreTrulyWordOfGod = true
  interpretationAttendsToGodsSalvificDisclosure := B.interpretationAttendsToGodsSalvificDisclosure
  spiritOriginUnderstoodOnlyBySpiritAction := B.spiritOriginUnderstoodOnlyBySpiritAction
  churchAcceptsAndVeneratesBothTestaments := B.churchAcceptsAndVeneratesBothTestaments
  fourGospelsOccupyCentralPlaceAroundChrist := B.fourGospelsOccupyCentralPlaceAroundChrist
  twoTestamentsUnityFromOnePlanAndPreparationFulfillment :=
    B.twoTestamentsUnityFromOnePlanAndPreparationFulfillment
  scriptureAndEucharistNourishAndGovernWholeLife := B.scriptureAndEucharistNourishAndGovernWholeLife

/--
@provenance ccc_id=102 span=0..415 register=R1_ONTOLOGY
@provenance ccc_id=108 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=121 span=0..170 register=R1_ONTOLOGY
@provenance ccc_id=135 span=0..119 register=R1_ONTOLOGY
When `BlindA`'s two unconstrained body flags (`102` timeless utterance and `108` living-Word
religion) hold alongside a valid `R4` anchor list matching `expectedScripturePastoralIds`,
`SacredScriptureBodyDoctrine` implies both `CanonicalSacredScriptureBody` and `IP-1101`.
-/
theorem blindA_implies_canonicalBody_and_ip1101
    (B : FormalCCC.BlindA.Pillar1.SacredScripture.SacredScriptureBodyDoctrine)
    (g c : B.word.analogical.Entity)
    (hg : B.word.analogical.isCreator g)
    (hc : B.word.analogical.isCreature c)
    (hExtra : B.word.oneUtteranceTranscendingTime = true ∧
              B.word.religionOfLivingWordNotDeadBook = true)
    (hpastBounds : ∀ pa ∈ adjScripturePastoralAnchorsFromRegistry B.pastoral,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) :
    let C := blindAToCanonical B g c
    CanonicalSacredScriptureBody C ∧
    IP1101_InspirationWordOfGodBridge
      C.SacredWriting C.isCanonicalBook C.writtenUnderSpiritInspiration C.hasGodAsAuthor
      (C.pastoralRegistry.pa104.node.cccId = 104 ∧ C.handedOnToChurchAsGodAuthored)
      C.booksContainAndTrulyAreWordOfGod := by
  have hcHold := B.bodyConstraintsHold
  have hPastMap :
      (adjScripturePastoralAnchorsFromRegistry B.pastoral).map (fun pa => pa.node.cccId) =
      expectedScripturePastoralIds := by
    rcases B.pastoral.idsExact with
      ⟨h104, h109, h110, h111, h112, h113, h115, h116, h117, h118, h122,
       h127, h128, h129, h130, h131, h132, h133, h137, h140, h141⟩
    simp [adjScripturePastoralAnchorsFromRegistry, expectedScripturePastoralIds,
      h104, h109, h110, h111, h112, h113, h115, h116, h117, h118, h122,
      h127, h128, h129, h130, h131, h132, h133, h137, h140, h141]
  refine ⟨?_, ?_⟩
  · exact
      { isCreatorWitness := hg
        isCreatureWitness := hc
        condescensionSpeaksHumanWords := hcHold.1
        christologyCanonical := B.word.analogousToIncarnationOfWord
        singleEternalWord := hcHold.2.1
        oneUtteranceTranscendsTime := hExtra.1
        veneratedLikeLordsBody := hcHold.2.2.1
        oneTableEucharist := B.word.oneTableOfWordAndLordsBody
        religionOfLivingWord := hExtra.2
        christOpensMindsViaSpirit := hcHold.2.2.2.1
        canonicalBooksInspiredAndGodAuthored := B.inspiration.canonicalBooksInspiredAndGodAuthored
        churchAcceptsWholeCanon := hcHold.2.2.2.2.1
        handedOnAsGodAuthored := hcHold.2.2.2.2.1
        dualAuthorshipCoherence := B.inspiration.dualAuthorshipCoherence
        writerAffirmationEqualsSpiritAffirmation := B.inspiration.writerAffirmationEqualsSpiritAffirmation
        inspiredAffirmationInerrantInSavingTruth := B.inspiration.inspiredAffirmationInerrantInSavingTruth
        analogyOfFaithUniversalCoherence := B.exegesis.analogyOfFaithUniversalCoherence
        researchServesChurchJudgment := hcHold.2.2.2.2.2.2.1
        allInterpretationsSubjectToChurch := B.exegesis.allInterpretationsSubjectToChurch
        churchExercisesDivineCommission := B.exegesis.churchExercisesDivineCommission
        discernedByApostolicTradition := hcHold.2.2.2.2.2.2.2.1
        canonCountsExact := B.canon.canonCountsExact
        oldTestamentInspiredAndPermanent :=
          ⟨B.canon.oldTestamentInspiredAndUnrevoked.1,
           ⟨B.canon.oldTestamentInspiredAndUnrevoked.1, B.canon.antiMarcionismRefutesOtRejection⟩,
           B.canon.antiMarcionismRefutesOtRejection⟩
        antiMarcionismAndOtVeneration :=
          ⟨B.canon.oldTestamentInspiredAndUnrevoked.2, B.canon.antiMarcionismRefutesOtRejection⟩
        newTestamentInspiredAndUltimateTruth :=
          ⟨B.canon.newTestamentInspiredAndUltimateTruth.1,
           B.canon.newTestamentInspiredAndUltimateTruth.2,
           hcHold.2.2.2.2.2.2.2.2.1⟩
        fourGospelsHeart := ⟨B.canon.fourGospelsHeartOfAllScriptures, B.canon.fourGospelsHeartOfAllScriptures⟩
        gospelHistoricityAndThreeStagesHold :=
          ⟨B.canon.gospelHistoricityAndThreeStagesHold.1,
           B.canon.gospelHistoricityAndThreeStagesHold.2.1,
           B.canon.gospelHistoricityAndThreeStagesHold.2.2,
           hcHold.2.2.2.2.2.2.2.2.2⟩
        pastoralRegistryIdsExact := B.pastoral.idsExact
        pastoralAnchorsIntact := ⟨rfl, hPastMap, hpastBounds⟩ }
  · exact
      { inspiredDivineAuthorshipIsWordOfGod := fun _ _ => hcHold.2.2.2.2.2.1 }

/--
@provenance ccc_id=134 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=141 span=0..235 register=R4_PASTORAL
Exact bidirectional equivalence between canonical `InBrief134..141` and Blind A's
`InBrief134..141` under `(M, hBody, hip1101)`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalSacredScriptureModel)
    (hBody : CanonicalSacredScriptureBody M)
    (hip1101 : IP1101_InspirationWordOfGodBridge
      M.SacredWriting M.isCanonicalBook M.writtenUnderSpiritInspiration M.hasGodAsAuthor
      (M.pastoralRegistry.pa104.node.cccId = 104 ∧ M.handedOnToChurchAsGodAuthored)
      M.booksContainAndTrulyAreWordOfGod) :
    let B := toBlindADoctrine M hBody hip1101
    (InBrief134 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief134 B) ∧
    (InBrief135 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief135 B) ∧
    (InBrief136 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief136 B) ∧
    (InBrief137 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief137 B) ∧
    (InBrief138 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief138 B) ∧
    (InBrief139 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief139 B) ∧
    (InBrief140 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief140 B) ∧
    (InBrief141 M ↔ FormalCCC.BlindA.Pillar1.SacredScripture.InBrief141 B) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2.1, h.2.2⟩⟩
    · intro h
      exact ⟨hBody.singleEternalWord, h.1.2.1, h.1.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.SacredScripture.body_directly_entails_inBrief135 B
    · intro _
      exact body_entails_inBrief135 M hBody hip1101
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.SacredScripture.body_directly_entails_inBrief136 B
    · intro _
      exact body_directly_entails_inBrief136 M hBody
  · constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, hBody.newTestamentInspiredAndUltimateTruth.2.2, h.1.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, hBody.veneratedLikeLordsBody, h.1.2.2⟩

end FormalCCC.Adjudicated.Pillar1.SacredScripture
