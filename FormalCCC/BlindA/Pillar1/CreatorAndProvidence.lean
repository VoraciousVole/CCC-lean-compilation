import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_11_CreatorAndProvidence`
(`CCC 279..324`):
- Tier 1 cluster (`46/46` paragraphs: `42 R1_ONTOLOGY`, `4 R4_PASTORAL`, `inBriefBlock_09`)
- Structural & scriptural anchoring of all 4 `R4_PASTORAL` paragraphs
  (`CCC 281, 305, 313, 322`) via `FormalCCC.Kernel.Pastoral`
- Substantive formalization of creation catechesis, science/metaphysics distinction,
  explicit refutation of six rival origin accounts (pantheism, emanationism,
  Manichaean dualism, gnostic anti-materialism, watchmaker deism, materialism),
  Trinitarian creation *ex nihilo*, free goodness (`Kernel.CreedExt.CreationGoodness`),
  transcendence with inmost immanence, continuous conservation and Divine Providence,
  non-competitive `PrimaryCausality` / `SecondaryCausality` cooperation, and the
  mystery of physical vs. moral evil (`Kernel.CreedExt.PrivatioBoni`, `EvilSpecies`)
- *In Brief* summaries (`CCC 315..324`): direct Body entailments (`321, 323`)
  separated cleanly from explicit unstated bridge premises (`315..320, 322, 324`).

Epistemically isolated from Track B and Adjudicated modules.
-/

namespace FormalCCC.BlindA.Pillar1.CreatorAndProvidence

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata & All 46 Paragraph Nodes (`CCC 279..324`) -/

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
Cluster descriptor for `P1_11_CreatorAndProvidence` (`CCC 279..324`).
-/
def clusterRef_P1_11 : ClusterRef :=
  { clusterId := "P1_11_CreatorAndProvidence"
    pillar := 1
    startId := 279
    endId := 324
    dominantRegister := .R1_ONTOLOGY }

/-- @provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY -/
def node279 : ParagraphNode := p1Chunk05[28]'(by decide)
/-- @provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY -/
def node280 : ParagraphNode := p1Chunk05[29]'(by decide)
/-- @provenance ccc_id=281 span=0..366 register=R4_PASTORAL -/
def node281 : ParagraphNode := p1Chunk05[30]'(by decide)
/-- @provenance ccc_id=282 span=0..558 register=R1_ONTOLOGY -/
def node282 : ParagraphNode := p1Chunk05[31]'(by decide)
/-- @provenance ccc_id=283 span=0..666 register=R1_ONTOLOGY -/
def node283 : ParagraphNode := p1Chunk05[32]'(by decide)
/-- @provenance ccc_id=284 span=0..615 register=R1_ONTOLOGY -/
def node284 : ParagraphNode := p1Chunk05[33]'(by decide)
/-- @provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY -/
def node285 : ParagraphNode := p1Chunk05[34]'(by decide)
/-- @provenance ccc_id=286 span=0..507 register=R1_ONTOLOGY -/
def node286 : ParagraphNode := p1Chunk05[35]'(by decide)
/-- @provenance ccc_id=287 span=0..578 register=R1_ONTOLOGY -/
def node287 : ParagraphNode := p1Chunk05[36]'(by decide)
/-- @provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY -/
def node288 : ParagraphNode := p1Chunk05[37]'(by decide)
/-- @provenance ccc_id=289 span=0..678 register=R1_ONTOLOGY -/
def node289 : ParagraphNode := p1Chunk05[38]'(by decide)
/-- @provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY -/
def node290 : ParagraphNode := p1Chunk05[39]'(by decide)
/-- @provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY -/
def node291 : ParagraphNode := p1Chunk05[40]'(by decide)
/-- @provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY -/
def node292 : ParagraphNode := p1Chunk05[41]'(by decide)
/-- @provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY -/
def node293 : ParagraphNode := p1Chunk05[42]'(by decide)
/-- @provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY -/
def node294 : ParagraphNode := p1Chunk05[43]'(by decide)
/-- @provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY -/
def node295 : ParagraphNode := p1Chunk05[44]'(by decide)
/-- @provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY -/
def node296 : ParagraphNode := p1Chunk05[45]'(by decide)
/-- @provenance ccc_id=297 span=0..706 register=R1_ONTOLOGY -/
def node297 : ParagraphNode := p1Chunk05[46]'(by decide)
/-- @provenance ccc_id=298 span=0..428 register=R1_ONTOLOGY -/
def node298 : ParagraphNode := p1Chunk05[47]'(by decide)
/-- @provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY -/
def node299 : ParagraphNode := p1Chunk05[48]'(by decide)
/-- @provenance ccc_id=300 span=0..415 register=R1_ONTOLOGY -/
def node300 : ParagraphNode := p1Chunk05[49]'(by decide)
/-- @provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY -/
def node301 : ParagraphNode := p1Chunk06[0]'(by decide)
/-- @provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY -/
def node302 : ParagraphNode := p1Chunk06[1]'(by decide)
/-- @provenance ccc_id=303 span=0..567 register=R1_ONTOLOGY -/
def node303 : ParagraphNode := p1Chunk06[2]'(by decide)
/-- @provenance ccc_id=304 span=0..392 register=R1_ONTOLOGY -/
def node304 : ParagraphNode := p1Chunk06[3]'(by decide)
/-- @provenance ccc_id=305 span=0..361 register=R4_PASTORAL -/
def node305 : ParagraphNode := p1Chunk06[4]'(by decide)
/-- @provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY -/
def node306 : ParagraphNode := p1Chunk06[5]'(by decide)
/-- @provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY -/
def node307 : ParagraphNode := p1Chunk06[6]'(by decide)
/-- @provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY -/
def node308 : ParagraphNode := p1Chunk06[7]'(by decide)
/-- @provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY -/
def node309 : ParagraphNode := p1Chunk06[8]'(by decide)
/-- @provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY -/
def node310 : ParagraphNode := p1Chunk06[9]'(by decide)
/-- @provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY -/
def node311 : ParagraphNode := p1Chunk06[10]'(by decide)
/-- @provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY -/
def node312 : ParagraphNode := p1Chunk06[11]'(by decide)
/-- @provenance ccc_id=313 span=0..838 register=R4_PASTORAL -/
def node313 : ParagraphNode := p1Chunk06[12]'(by decide)
/-- @provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY -/
def node314 : ParagraphNode := p1Chunk06[13]'(by decide)
/-- @provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY -/
def node315 : ParagraphNode := p1Chunk06[14]'(by decide)
/-- @provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY -/
def node316 : ParagraphNode := p1Chunk06[15]'(by decide)
/-- @provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY -/
def node317 : ParagraphNode := p1Chunk06[16]'(by decide)
/-- @provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY -/
def node318 : ParagraphNode := p1Chunk06[17]'(by decide)
/-- @provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY -/
def node319 : ParagraphNode := p1Chunk06[18]'(by decide)
/-- @provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY -/
def node320 : ParagraphNode := p1Chunk06[19]'(by decide)
/-- @provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY -/
def node321 : ParagraphNode := p1Chunk06[20]'(by decide)
/-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
def node322 : ParagraphNode := p1Chunk06[21]'(by decide)
/-- @provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY -/
def node323 : ParagraphNode := p1Chunk06[22]'(by decide)
/-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
def node324 : ParagraphNode := p1Chunk06[23]'(by decide)

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Complete ordered list of all 46 structural nodes (`CCC 279..324`) in `P1_11_CreatorAndProvidence`.
-/
def creatorNodes : List ParagraphNode :=
  [node279, node280, node281, node282, node283, node284, node285, node286, node287, node288,
   node289, node290, node291, node292, node293, node294, node295, node296, node297, node298,
   node299, node300, node301, node302, node303, node304, node305, node306, node307, node308,
   node309, node310, node311, node312, node313, node314, node315, node316, node317, node318,
   node319, node320, node321, node322, node323, node324]

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Verification that `clusterRef_P1_11`, `inBriefBlock_09`, and all 46 `ParagraphNode`s
align cleanly (`42 R1_ONTOLOGY`, `4 R4_PASTORAL`, consecutive IDs `279..324`).
-/
theorem clusterAndBlock_B09_consistent :
    clusterRef_P1_11.isValid = true ∧
    blockValid inBriefBlock_09 = true ∧
    creatorNodes.length = 46 ∧
    creatorNodes.map (·.cccId) =
      inBriefBlock_09.bodyIds ++ inBriefBlock_09.inBriefIds ∧
    inBriefBlock_09.inBriefIds = [315, 316, 317, 318, 319, 320, 321, 322, 323, 324] ∧
    creatorNodes.all nodeValid = true ∧
    creatorNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 42 ∧
    creatorNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: `R4_PASTORAL` Anchors (`CCC 281, 305, 313, 322`) -/

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
Pastoral anchor for `CCC 281` (liturgical vigils and baptismal catechetical itinerary).
-/
def pastoralAnchor_281 : PastoralAnchor :=
  { node := node281
    span := { cccId := 281, spanStart := 0, spanEnd := 366, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
Typological prefiguration anchor linking `CCC 281`'s Paschal creation reading
to new creation (`280`) and Easter Vigil sacramental initiation (`1095`).
-/
def typologicalAnchor_281 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_281
    figureKind := .creationWaters
    fulfillmentCccIds := [280, 1095]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
Pastoral anchor for `CCC 305` (filial trust in heavenly providence without anxiety).
-/
def pastoralAnchor_305 : PastoralAnchor :=
  { node := node305
    span := { cccId := 305, spanStart := 0, spanEnd := 361, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 305` (`Mt 6:31-33`).
-/
def liturgicalAnchor_305 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_305
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
Pastoral anchor for `CCC 313` (hagiographic witnesses to provident love amid trials).
-/
def pastoralAnchor_313 : PastoralAnchor :=
  { node := node313
    span := { cccId := 313, spanStart := 0, spanEnd := 838, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
Scriptural witness anchor for `CCC 313` (`Rom 8:28`).
-/
def liturgicalAnchor_313 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_313
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Pastoral anchor for *In Brief* `CCC 322` (filial confidence and casting anxieties upon God).
-/
def pastoralAnchor_322 : PastoralAnchor :=
  { node := node322
    span := { cccId := 322, spanStart := 0, spanEnd := 211, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 322` (`Mt 6:26-34`, `1 Pet 5:7`, `Ps 55:23`).
-/
def liturgicalAnchor_322 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_322
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Complete list of all 4 `R4_PASTORAL` structural anchors in `P1_11_CreatorAndProvidence`.
-/
def creatorPastoralAnchors : List PastoralAnchor :=
  [pastoralAnchor_281, pastoralAnchor_305, pastoralAnchor_313, pastoralAnchor_322]

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Verification of all 4 `R4_PASTORAL` nodes (`281, 305, 313, 322`), bounded spans,
secondary registers, typological link (`281`), and scriptural anchors (`305, 313, 322`).
-/
theorem creatorPastoralAnchors_verified :
    creatorPastoralAnchors.map (fun pa => pa.node.cccId) = [281, 305, 313, 322] ∧
    (∀ pa ∈ creatorPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    node281.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node305.secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    node313.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node322.secondaryRegisters = [.R1_ONTOLOGY] ∧
    typologicalAnchor_281.fulfillmentCccIds = [280, 1095] ∧
    [liturgicalAnchor_305.anchor.node.cccId,
     liturgicalAnchor_313.anchor.node.cccId,
     liturgicalAnchor_322.anchor.node.cccId] = [305, 313, 322] := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pa hmem
  exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩

/-! ## Section 2: Cosmological Taxonomies (`CCC 285, 289, 298`) -/

/--
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
Christian *ex nihilo* doctrine contrasted against the six competing origin theories
cataloged in `CCC 285` (pantheism, emanationism, dualism/Manichaeism, gnosticism,
watchmaker deism, and unoriginated materialism).
-/
inductive OriginWorldviewKind where
  | christianCreationExNihilo
  | pantheism
  | necessaryEmanation
  | manichaeanDualism
  | gnosticAntiMatter
  | deistWatchmaker
  | eternalMaterialism
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
Classifier identifying the Christian *ex nihilo* account and rejecting all six rivals.
-/
def isOrthodoxOriginAccount : OriginWorldviewKind → Bool
  | .christianCreationExNihilo => true
  | _ => false

/--
@provenance ccc_id=289 span=177..467 register=R1_ONTOLOGY
Five core realities taught in Genesis 1–3 (`CCC 289`).
-/
inductive GenesisBeginningTruth where
  | divineOriginAndEnd
  | cosmicOrderAndGoodness
  | humanVocation
  | dramaOfSin
  | promiseOfSalvation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=298 span=0..428 register=R1_ONTOLOGY
Three redemptive and cognitive extensions of *ex nihilo* creative power (`CCC 298`).
-/
inductive ExNihiloPowerCorollary where
  | pureHeartCreationInSinners
  | bodilyResurrectionForDead
  | lightOfFaithViaWord
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine (`CCC 279, 280, 282..304, 306..312, 314`) -/

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=282 span=0..558 register=R1_ONTOLOGY
@provenance ccc_id=283 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=284 span=0..615 register=R1_ONTOLOGY
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
@provenance ccc_id=286 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=287 span=0..578 register=R1_ONTOLOGY
@provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=289 span=0..678 register=R1_ONTOLOGY
Creation catechesis, Christological telos, science/metaphysics distinction, rejection
of rival cosmologies, natural rational certainty enlightened by faith, covenantal
disclosure to Israel, and Genesis 1–3 as principal catechetical source (`CCC 279..280, 282..289`).
-/
structure CreationCatechesisAndWorldviews where
  worldviewHeld : OriginWorldviewKind → Prop
  genesisTruthAffirmed : GenesisBeginningTruth → Prop
  /-- @provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY -/
  creedConfessesAlmightyMakerOfSeenAndUnseen : Bool
  /-- @provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY -/
  creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist : Bool
  /-- @provenance ccc_id=282 span=0..558 register=R1_ONTOLOGY -/
  originAndDestinyInseparableDecidingLifeDirection : Bool
  /-- @provenance ccc_id=283 span=0..666 register=R1_ONTOLOGY -/
  empiricalScienceEnrichesWonderAndGratitude : Bool
  /-- @provenance ccc_id=284 span=0..615 register=R1_ONTOLOGY -/
  meaningOfOriginAndEvilTranscendNaturalScience : Bool
  /-- @provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY -/
  acceptsChristianExNihilo : worldviewHeld .christianCreationExNihilo
  /-- @provenance ccc_id=285 span=154..994 register=R1_ONTOLOGY -/
  rejectsSixRivalWorldviews :
    ∀ w : OriginWorldviewKind, isOrthodoxOriginAccount w = false → ¬ worldviewHeld w
  /-- @provenance ccc_id=286 span=0..507 register=R1_ONTOLOGY -/
  naturalReasonCertaintyConfirmedAndEnlightenedByFaith : Bool
  /-- @provenance ccc_id=287 span=0..578 register=R1_ONTOLOGY -/
  progressiveRevelationToIsraelCreatorOfAllPeoples : Bool
  /-- @provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY -/
  firstStepTowardCovenantAndUniversalLoveWitness : Bool
  /-- @provenance ccc_id=289 span=0..678 register=R1_ONTOLOGY -/
  genesisOneToThreeReadInChristScriptureTradition :
    ∀ t : GenesisBeginningTruth, genesisTruthAffirmed t

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY
@provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=297 span=0..706 register=R1_ONTOLOGY
@provenance ccc_id=298 span=0..428 register=R1_ONTOLOGY
Trinitarian creative causality, free creation *ex nihilo* out of loving goodness for
divine glory and human beatitude, rejection of necessity/fate/emanation, and
resurrection/grace corollaries (`CCC 290..298`).
-/
structure TrinitarianCreationExNihilo where
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creator : CreatorDomain
  creature : CreatureDomain
  primaryCause : PrimaryCausality
  goodnessProfile : CreationGoodness
  godEntity : analogical.Entity
  cosmosEntity : analogical.Entity
  creationOp : trinity.OperationAdExtra
  corollaryAffirmed : ExNihiloPowerCorollary → Prop
  godIsCreator : analogical.isCreator godEntity
  cosmosIsCreature : analogical.isCreature cosmosEntity
  godAnalogicallyGood : analogical.analogicallyGood godEntity
  /-- @provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY -/
  eternalGodAloneGaveBeginningToAllOutsideSelf :
    primaryCause.creator = creator ∧
    primaryCause.exNihilo = true ∧
    creator.isEternal = true ∧
    creator.isInfinite = true ∧
    creator.isSimple = true
  /-- @provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY -/
  createdThroughEternalWordAndLifeGivingSpirit :
    trinity.father ≠ trinity.son ∧
    trinity.son ≠ trinity.holySpirit ∧
    trinity.father ≠ trinity.holySpirit
  /-- @provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY -/
  creationIsCommonWorkOfHolyTrinity :
    trinity.actsAdExtra trinity.father creationOp ∧
    trinity.actsAdExtra trinity.son creationOp ∧
    trinity.actsAdExtra trinity.holySpirit creationOp
  /-- @provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY -/
  createdFreelyToManifestAndCommunicateGlory :
    goodnessProfile.isCanonical = true ∧
    goodnessProfile.primaryCause = primaryCause
  /-- @provenance ccc_id=293 span=290..563 register=R1_ONTOLOGY -/
  notToIncreaseOwnBeatitudeOrAttainPerfection : Bool
  /-- @provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY -/
  gloryAssuredSimultaneouslyWithFilialBeatitude : Bool
  /-- @provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY -/
  createdByFreeWillAndWisdomNotNecessityFateChance : Bool
  /-- @provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY -/
  needsNoPreexistentMatterOrHelpNorEmanation : Bool
  /-- @provenance ccc_id=297 span=0..706 register=R1_ONTOLOGY -/
  exNihiloGroundsMartyrResurrectionHope : Bool
  /-- @provenance ccc_id=298 span=0..428 register=R1_ONTOLOGY -/
  allThreeExNihiloCorollariesAffirmed : ∀ c : ExNihiloPowerCorollary, corollaryAffirmed c

/--
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=300 span=0..415 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY
@provenance ccc_id=303 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=304 span=0..392 register=R1_ONTOLOGY
@provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
Creation's ordered physical goodness, infinite transcendence paired with inmost
immanence, continuous conservation, *in statu viae* providence, and non-competitive
`PrimaryCausality` / `SecondaryCausality` human cooperation (`CCC 299..304, 306..308`).
-/
structure TranscendenceConservationAndProvidence
    (primary : PrimaryCausality) (goodness : CreationGoodness) where
  secondaryCause : SecondaryCausality
  CreatureAgent : Type
  isCreatureAgent : CreatureAgent → Prop
  isHumanAgent : CreatureAgent → Prop
  humanImpliesCreature : ∀ a : CreatureAgent, isHumanAgent a → isCreatureAgent a
  sustainedAtEveryMoment : CreatureAgent → Prop
  actsWithCreatedEfficacy : CreatureAgent → Prop
  freelyCollaboratesInProvidence : CreatureAgent → Prop
  vanishesIfSeveredFromCreator : CreatureAgent → Prop
  /-- @provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY -/
  orderedByWisdomAddressedToImagoDeiAndPhysicallyGood :
    goodness.orderedByDivineWisdom = true ∧ goodness.everyCreatedNatureGood = true
  /-- @provenance ccc_id=300 span=0..415 register=R1_ONTOLOGY -/
  infinitelyGreaterYetPresentToInmostBeing : Bool
  /-- @provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY -/
  continuousConservationAndLoveTowardFinalEnd :
    primary.sustainsInBeing = true ∧
    (∀ a : CreatureAgent, isCreatureAgent a → sustainedAtEveryMoment a)
  /-- @provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY -/
  inStatuViaeGovernedByProvidenceDispositions :
    goodness.inStateOfJourneying = true
  /-- @provenance ccc_id=303 span=0..567 register=R1_ONTOLOGY -/
  concreteImmediateSolicitudeAndHistorySovereignty : Bool
  /-- @provenance ccc_id=304 span=0..392 register=R1_ONTOLOGY -/
  scripturalDirectAttributionTeachesPrimacyAndTrust : Bool
  /-- @provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY -/
  secondaryCausesGrantedEfficacyByDivineGoodness :
    secondaryCause.sustainedByPrimary = true ∧
    secondaryCause.genuineCreatedEfficacy = true ∧
    secondaryCause.autonomousWithinCreatedOrder = true
  /-- @provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY -/
  humanFellowWorkersCooperateFreelyInPlan :
    ∀ a : CreatureAgent, isHumanAgent a →
      actsWithCreatedEfficacy a ∧ freelyCollaboratesInProvidence a
  /-- @provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY -/
  firstCauseOperatesInSecondaryWithoutDiminishingDignity :
    primary.movesWithoutViolatingFreedom = true ∧
    (∀ a : CreatureAgent, isCreatureAgent a → vanishesIfSeveredFromCreator a)
  /-- @provenance ccc_id=308 span=477..568 register=R1_ONTOLOGY -/
  graceRequiredForUltimateEnd : Bool

/--
@provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Integral Christian answer to evil (`309`), physical becoming in *statu viae* (`310`),
moral evil as free creaturely defection without divine authorship (`311`, `PrivatioBoni`),
bringing redemptive good from evil without calling evil good (`312`), and eschatological
sabbath disclosure (`314`).
-/
structure ProvidenceAndMysteryOfEvil where
  privatio : PrivatioBoni
  evilPermitted : EvilSpecies → Prop
  evilCalledGood : EvilSpecies → Prop
  /-- @provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY -/
  wholeChristianFaithAnswersEvilQuestion : Bool
  /-- @provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY -/
  couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil :
    evilPermitted .physicalEvil
  /-- @provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY -/
  freeCreaturesSinnedAndGodNeverAuthorsMoralEvil :
    evilPermitted .moralEvil ∧
    privatio.evilOrigin = .privationOfDueGood ∧
    privatio.godIsAuthorOfMoralEvil = false ∧
    privatio.providenceDrawsGoodFromEvil = true
  /-- @provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY -/
  graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood :
    ∀ s : EvilSpecies, ¬ evilCalledGood s
  /-- @provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY -/
  fullWaysKnownOnlyInFaceToFaceSabbathRest : Bool

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Complete Body doctrine for `P1_11_CreatorAndProvidence` (`CCC 279..314`), pairing
strictly attested Body claims with explicit semantic slots for unstated *In Brief* bridges.
-/
structure CreatorAndProvidenceBodyDoctrine where
  catechesis : CreationCatechesisAndWorldviews
  creation : TrinitarianCreationExNihilo
  providence : TranscendenceConservationAndProvidence creation.primaryCause creation.goodnessProfile
  evilTheodicy : ProvidenceAndMysteryOfEvil
  /-- Explicit semantic slots for *In Brief* extensions (`CCC 315..320, 322, 324`). -/
  proclaimsPlanOfLovingGoodness : Prop
  attributedToFatherParticularlyAsOneIndivisiblePrinciple : Prop
  createdDirectlyWithoutIntermediary : Prop
  noCreatureHasInfinitePowerToCreate_DS3624 : Prop
  glorySharesTruthGoodnessAndBeauty : Prop
  conservedThroughWordHeb1_3AndSpirit : Prop
  peterRepeatsCastAllAnxieties_1Pet5_7 : Prop
  christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil : Prop
  /-- Attested Body boolean flags (`CCC 279..314`). -/
  bodyCoreFlagsHold :
    catechesis.creedConfessesAlmightyMakerOfSeenAndUnseen = true ∧
    catechesis.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist = true ∧
    catechesis.originAndDestinyInseparableDecidingLifeDirection = true ∧
    catechesis.empiricalScienceEnrichesWonderAndGratitude = true ∧
    catechesis.meaningOfOriginAndEvilTranscendNaturalScience = true ∧
    catechesis.naturalReasonCertaintyConfirmedAndEnlightenedByFaith = true ∧
    catechesis.progressiveRevelationToIsraelCreatorOfAllPeoples = true ∧
    catechesis.firstStepTowardCovenantAndUniversalLoveWitness = true ∧
    creation.notToIncreaseOwnBeatitudeOrAttainPerfection = true ∧
    creation.gloryAssuredSimultaneouslyWithFilialBeatitude = true ∧
    creation.createdByFreeWillAndWisdomNotNecessityFateChance = true ∧
    creation.needsNoPreexistentMatterOrHelpNorEmanation = true ∧
    creation.exNihiloGroundsMartyrResurrectionHope = true ∧
    providence.infinitelyGreaterYetPresentToInmostBeing = true ∧
    providence.concreteImmediateSolicitudeAndHistorySovereignty = true ∧
    providence.scripturalDirectAttributionTeachesPrimacyAndTrust = true ∧
    providence.graceRequiredForUltimateEnd = true ∧
    evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true ∧
    evilTheodicy.fullWaysKnownOnlyInFaceToFaceSabbathRest = true

/-! ## Section 4: Anti-Pantheism, Anti-Emanationism, Anti-Dualism & Concurrence Theorems -/

/--
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=300 span=0..415 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
Anti-myth and anti-collapse theorem (`CCC 285, 296, 300, 301, 311`):
1. Rejects all six heterodox origin accounts (pantheism, emanationism, Manichaean
   dualism, gnosticism, watchmaker deism, materialism);
2. Blocks pantheism/univocity via `AnalogicalPredicationSystem` and `DomainSubject`;
3. Blocks deism via continuous conservation and `SecondaryCausality` concurrence;
4. Blocks Manichaean dualism via `PrivatioBoni` (no co-eternal evil principle,
   created nature good, God never authors moral evil, evil never called good).
-/
theorem creator_blocks_six_myths_and_collapses (B : CreatorAndProvidenceBodyDoctrine) :
    (¬ B.catechesis.worldviewHeld .pantheism ∧
     ¬ B.catechesis.worldviewHeld .necessaryEmanation ∧
     ¬ B.catechesis.worldviewHeld .manichaeanDualism ∧
     ¬ B.catechesis.worldviewHeld .gnosticAntiMatter ∧
     ¬ B.catechesis.worldviewHeld .deistWatchmaker ∧
     ¬ B.catechesis.worldviewHeld .eternalMaterialism) ∧
    (B.creation.godEntity ≠ B.creation.cosmosEntity ∧
     DomainSubject.divine B.creation.creator ≠ DomainSubject.creature B.creation.creature ∧
     ¬ ∀ x : B.creation.analogical.Entity,
       B.creation.analogical.analogicallyGood x →
       B.creation.analogical.finiteSpatiotemporal x) ∧
    (B.creation.primaryCause.sustainsInBeing = true ∧
     B.providence.secondaryCause.sustainedByPrimary = true ∧
     B.providence.secondaryCause.genuineCreatedEfficacy = true) ∧
    (B.evilTheodicy.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     ¬ (∃ x : B.evilTheodicy.privatio.Being,
       B.evilTheodicy.privatio.isCreatedSubstance x ∧
       ¬ B.evilTheodicy.privatio.natureIsGood x) ∧
     B.evilTheodicy.privatio.godIsAuthorOfMoralEvil = false ∧
     ∀ s : EvilSpecies, ¬ B.evilTheodicy.evilCalledGood s) := by
  have hpriv := privatioBoni_blocks_manichaean_dualism B.evilTheodicy.privatio
  refine ⟨⟨B.catechesis.rejectsSixRivalWorldviews .pantheism rfl,
           B.catechesis.rejectsSixRivalWorldviews .necessaryEmanation rfl,
           B.catechesis.rejectsSixRivalWorldviews .manichaeanDualism rfl,
           B.catechesis.rejectsSixRivalWorldviews .gnosticAntiMatter rfl,
           B.catechesis.rejectsSixRivalWorldviews .deistWatchmaker rfl,
           B.catechesis.rejectsSixRivalWorldviews .eternalMaterialism rfl⟩,
    ⟨analogical_separates_creator_and_creature
       B.creation.analogical B.creation.godIsCreator B.creation.cosmosIsCreature,
     creator_ne_creature B.creation.creator B.creation.creature,
     analogical_blocks_univocal_leak
       B.creation.analogical B.creation.godIsCreator B.creation.godAnalogicallyGood⟩,
    ⟨B.providence.continuousConservationAndLoveTowardFinalEnd.1,
     B.providence.secondaryCausesGrantedEfficacyByDivineGoodness.1,
     B.providence.secondaryCausesGrantedEfficacyByDivineGoodness.2.1⟩,
    ⟨hpriv.1, hpriv.2.2.1, hpriv.2.2.2,
     B.evilTheodicy.graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood⟩⟩

/--
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
Trinitarian creation and providence concurrence coherence: the three distinct
Hypostases act inseparably ad extra in creation (`292`), primary causality
moves without violating human freedom (`306..308`), and physical vs. moral evil
remain distinct without implicating divine authorship (`310..311`).
-/
theorem creator_trinitarian_concurrence_and_evil_distinction
    (B : CreatorAndProvidenceBodyDoctrine)
    {a : B.providence.CreatureAgent} (ha : B.providence.isHumanAgent a) :
    (B.creation.trinity.father ≠ B.creation.trinity.son ∧
     B.creation.trinity.son ≠ B.creation.trinity.holySpirit ∧
     (B.creation.trinity.actsAdExtra B.creation.trinity.father B.creation.creationOp ↔
      B.creation.trinity.actsAdExtra B.creation.trinity.son B.creation.creationOp)) ∧
    (B.providence.actsWithCreatedEfficacy a ∧
     B.providence.freelyCollaboratesInProvidence a ∧
     B.providence.vanishesIfSeveredFromCreator a ∧
     B.creation.primaryCause.movesWithoutViolatingFreedom = true) ∧
    EvilSpecies.physicalEvil ≠ EvilSpecies.moralEvil := by
  refine ⟨⟨B.creation.trinity.threeDistinctHypostases.1,
           B.creation.trinity.threeDistinctHypostases.2.1,
           B.creation.trinity.inseparableOperationAdExtra
             B.creation.trinity.father B.creation.trinity.son B.creation.creationOp⟩,
    ⟨(B.providence.humanFellowWorkersCooperateFreelyInPlan a ha).1,
     (B.providence.humanFellowWorkersCooperateFreelyInPlan a ha).2,
     B.providence.firstCauseOperatesInSecondaryWithoutDiminishingDignity.2
       a (B.providence.humanImpliesCreature a ha),
     B.providence.firstCauseOperatesInSecondaryWithoutDiminishingDignity.1⟩,
    ?_⟩
  intro h; cases h

/-! ## Section 5: *In Brief* Targets (`CCC 315..324`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
*In Brief* `CCC 315`: creation of cosmos and humanity as universal witness to
almighty love and wisdom, proclaiming the plan of loving goodness oriented toward
the new creation in Christ.
-/
structure InBrief315 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY -/
  universalWitnessToLoveWisdomAndNewCreationGoal :
    B.catechesis.firstStepTowardCovenantAndUniversalLoveWitness = true ∧
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true ∧
    B.catechesis.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist = true ∧
    B.proclaimsPlanOfLovingGoodness

/--
@provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY
*In Brief* `CCC 316`: personal appropriation of creation to the Father paired with
joint faith that Father, Son, and Spirit constitute one indivisible principle.
-/
structure InBrief316 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY -/
  attributedToFatherYetOneIndivisiblePrinciple :
    B.catechesis.creedConfessesAlmightyMakerOfSeenAndUnseen = true ∧
    B.creation.trinity.actsAdExtra B.creation.trinity.father B.creation.creationOp ∧
    B.creation.trinity.actsAdExtra B.creation.trinity.son B.creation.creationOp ∧
    B.creation.trinity.actsAdExtra B.creation.trinity.holySpirit B.creation.creationOp ∧
    B.attributedToFatherParticularlyAsOneIndivisiblePrinciple

/--
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
*In Brief* `CCC 317`: God created the cosmos alone, freely, directly, and unaided.
-/
structure InBrief317 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY -/
  aloneFreelyDirectlyWithoutHelp :
    B.creation.primaryCause.exNihilo = true ∧
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true ∧
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true ∧
    B.createdDirectlyWithoutIntermediary

/--
@provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY
*In Brief* `CCC 318`: no creature possesses the infinite power needed to confer
being strictly from non-being (*DS* 3624).
-/
structure InBrief318 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY -/
  noCreatureCanCreateExNihilo :
    B.creation.creator.isInfinite = true ∧
    B.noCreatureHasInfinitePowerToCreate_DS3624

/--
@provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY
*In Brief* `CCC 319`: world created to display and communicate divine glory via
creaturely participation in divine truth, goodness, and beauty.
-/
structure InBrief319 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY -/
  manifestGloryViaTruthGoodnessBeauty :
    B.creation.goodnessProfile.isCanonical = true ∧
    B.creation.gloryAssuredSimultaneouslyWithFilialBeatitude = true ∧
    B.glorySharesTruthGoodnessAndBeauty

/--
@provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY
*In Brief* `CCC 320`: creation and continuous conservation sustained through the
Word (`Heb 1:3`) and the life-giving Creator Spirit.
-/
structure InBrief320 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY -/
  createdAndConservedViaWordAndCreatorSpirit :
    B.creation.primaryCause.sustainsInBeing = true ∧
    B.creation.trinity.son ≠ B.creation.trinity.holySpirit ∧
    B.conservedThroughWordHeb1_3AndSpirit

/--
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
*In Brief* `CCC 321`: divine providence as the dispositions directing all creatures
with wisdom and love toward their ultimate end.
-/
structure InBrief321 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY -/
  dispositionsGuidingWithWisdomAndLoveToUltimateEnd :
    B.creation.goodnessProfile.orderedByDivineWisdom = true ∧
    B.creation.primaryCause.sustainsInBeing = true ∧
    (∀ a : B.providence.CreatureAgent,
      B.providence.isCreatureAgent a → B.providence.sustainedAtEveryMoment a) ∧
    B.creation.goodnessProfile.inStateOfJourneying = true

/--
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
*In Brief* `CCC 322`: Christ's call to filial confidence in the heavenly Father's
providence paired with St. Peter's exhortation (`1 Pet 5:7`; `Ps 55:23`).
-/
structure InBrief322 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
  christFilialTrustAndPetrineExhortation :
    liturgicalAnchor_305.anchor.node.cccId = 305 ∧
    liturgicalAnchor_322.anchor.node.cccId = 322 ∧
    B.peterRepeatsCastAllAnxieties_1Pet5_7

/--
@provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY
*In Brief* `CCC 323`: providence operates through creaturely actions and grants
humans free collaboration with divine plans.
-/
structure InBrief323 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY -/
  operatesThroughCreaturesAndHumanFreeCooperation :
    B.providence.secondaryCause.sustainedByPrimary = true ∧
    B.providence.secondaryCause.genuineCreatedEfficacy = true ∧
    B.creation.primaryCause.movesWithoutViolatingFreedom = true ∧
    (∀ a : B.providence.CreatureAgent,
      B.providence.isHumanAgent a →
        B.providence.actsWithCreatedEfficacy a ∧
        B.providence.freelyCollaboratesInProvidence a)

/--
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
*In Brief* `CCC 324`: permission of physical and moral evil illuminated by Christ's
death and Resurrection, faith's certainty that God brings good from any permitted
evil, and full comprehension deferred to eternal life.
-/
structure InBrief324 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  /-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
  paschalIlluminationFaithCertaintyAndEternalKnowledge :
    B.evilTheodicy.evilPermitted .physicalEvil ∧
    B.evilTheodicy.evilPermitted .moralEvil ∧
    B.evilTheodicy.privatio.providenceDrawsGoodFromEvil = true ∧
    B.evilTheodicy.fullWaysKnownOnlyInFaceToFaceSabbathRest = true ∧
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Combined *In Brief* doctrinal target bundle for `inBriefBlock_09` (`CCC 315..324`).
-/
structure CreatorAndProvidenceInBrief (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  ib315 : InBrief315 B
  ib316 : InBrief316 B
  ib317 : InBrief317 B
  ib318 : InBrief318 B
  ib319 : InBrief319 B
  ib320 : InBrief320 B
  ib321 : InBrief321 B
  ib322 : InBrief322 B
  ib323 : InBrief323 B
  ib324 : InBrief324 B

/-! ### Explicit Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
Bridge `315`: aligns `280` (all divine saving plans) + `288` (universal love witness)
+ `295` (wisdom) with `315`'s explicit cross-cluster "plan of his loving goodness"
phrasing (`CCC 50` / `Eph 1:9`).
-/
structure Bridge315_PlanOfLovingGoodness (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  savingPlansToPlanOfLovingGoodness :
    B.catechesis.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist = true →
    B.catechesis.firstStepTowardCovenantAndUniversalLoveWitness = true →
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true →
    B.proclaimsPlanOfLovingGoodness

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY
Bridge `316`: joins `279` (creedal attribution to Father) and `292` (common Trinitarian
creative act) with `258`'s appropriation rule and conciliar "one indivisible principle".
-/
structure Bridge316_AppropriationAndIndivisiblePrinciple
    (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  commonWorkAndFatherAttributionToIndivisiblePrinciple :
    B.catechesis.creedConfessesAlmightyMakerOfSeenAndUnseen = true →
    B.creation.trinity.actsAdExtra B.creation.trinity.father B.creation.creationOp →
    B.creation.trinity.actsAdExtra B.creation.trinity.son B.creation.creationOp →
    B.creation.trinity.actsAdExtra B.creation.trinity.holySpirit B.creation.creationOp →
    B.attributedToFatherParticularlyAsOneIndivisiblePrinciple

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
Bridge `317`: surfaces immediacy without intermediary demiurges (`directly`) beyond
`290` (sole Creator) and `296` (no pre-existent matter or help).
-/
structure Bridge317_DirectWithoutIntermediary (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  soleUnaidedExNihiloToDirect :
    B.creation.primaryCause.exNihilo = true →
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true →
    B.createdDirectlyWithoutIntermediary

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY
Bridge `318`: supplies the Magisterial/metaphysical premise (`DS 3624`) that
creating *ex nihilo* requires strictly infinite power impossible for any creature.
-/
structure Bridge318_InfinitePowerRequiredDS3624 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  infinitePowerExcludesCreatureCreation :
    B.creation.creator.isInfinite = true →
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true →
    B.noCreatureHasInfinitePowerToCreate_DS3624

/--
@provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY
@provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY
Bridge `319`: unifies `293..295` (manifesting/communicating glory and sharing
being, wisdom, and goodness) with the transcendental triad (truth, goodness, beauty).
-/
structure Bridge319_TranscendentalTriadGlory (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  gloryCommunicationToTruthGoodnessBeauty :
    B.creation.goodnessProfile.isCanonical = true →
    B.creation.gloryAssuredSimultaneouslyWithFilialBeatitude = true →
    B.glorySharesTruthGoodnessAndBeauty

/--
@provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY
Bridge `320`: connects `301` continuous conservation with `291` Word/Spirit agency
via `Heb 1:3` (the Son sustaining the cosmos through powerful speech, absent from `279..314`).
-/
structure Bridge320_ConservationHeb1_3WordAndSpirit
    (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  conservationAndWordSpiritToHeb1_3 :
    B.creation.primaryCause.sustainsInBeing = true →
    B.creation.trinity.actsAdExtra B.creation.trinity.son B.creation.creationOp →
    B.creation.trinity.actsAdExtra B.creation.trinity.holySpirit B.creation.creationOp →
    B.conservedThroughWordHeb1_3AndSpirit

/--
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Bridge `322`: supplies the Petrine exhortation (`1 Pet 5:7`; `Ps 55:23`) absent
from `CCC 305` alongside Christ's call to unanxious trust (`Mt 6:26-34`).
-/
structure Bridge322_PetrineExhortation1Pet5_7 (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  mattheanTrustToPetrineExhortation :
    liturgicalAnchor_305.anchor.node.cccId = 305 →
    liturgicalAnchor_322.anchor.node.cccId = 322 →
    B.peterRepeatsCastAllAnxieties_1Pet5_7

/--
@provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Bridge `324`: integrates `312` (Christ's redemptive Passion) with explicit
Resurrection conquest (`died and rose`, cf. `272`) and extends `311`'s Augustine
rule to faith's universal certainty covering every permitted physical or moral evil.
-/
structure Bridge324_PaschalConquestAndGeneralEvilRule
    (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  paschalVictoryAndUniversalEvilCertainty :
    B.evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true →
    B.evilTheodicy.privatio.providenceDrawsGoodFromEvil = true →
    B.evilTheodicy.evilPermitted .physicalEvil →
    B.evilTheodicy.evilPermitted .moralEvil →
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Bundled explicit bridges for deriving `CreatorAndProvidenceInBrief` (`CCC 315..324`).
-/
structure CreatorInBriefBridges (B : CreatorAndProvidenceBodyDoctrine) : Prop where
  b315 : Bridge315_PlanOfLovingGoodness B
  b316 : Bridge316_AppropriationAndIndivisiblePrinciple B
  b317 : Bridge317_DirectWithoutIntermediary B
  b318 : Bridge318_InfinitePowerRequiredDS3624 B
  b319 : Bridge319_TranscendentalTriadGlory B
  b320 : Bridge320_ConservationHeb1_3WordAndSpirit B
  b322 : Bridge322_PetrineExhortation1Pet5_7 B
  b324 : Bridge324_PaschalConquestAndGeneralEvilRule B

/-! ### Direct Entailments (`321, 323`), Direct Cores & Bridge-Parameterized Entailments -/

/--
@provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
Full entailment of `CCC 315` isolating `Bridge315_PlanOfLovingGoodness`.
-/
theorem body_entails_inBrief315 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge315_PlanOfLovingGoodness B) :
    InBrief315 B := by
  rcases B.bodyCoreFlagsHold with ⟨_, hnew, _, _, _, _, _, hlove, _, _, hfree, _⟩
  exact
    { universalWitnessToLoveWisdomAndNewCreationGoal :=
        ⟨hlove, hfree, hnew, hbr.savingPlansToPlanOfLovingGoodness hnew hlove hfree⟩ }

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY
Full entailment of `CCC 316` isolating `Bridge316_AppropriationAndIndivisiblePrinciple`.
-/
theorem body_entails_inBrief316 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge316_AppropriationAndIndivisiblePrinciple B) :
    InBrief316 B := by
  rcases B.bodyCoreFlagsHold with ⟨hcreed, _⟩
  rcases B.creation.creationIsCommonWorkOfHolyTrinity with ⟨hf, hs, hsp⟩
  exact
    { attributedToFatherYetOneIndivisiblePrinciple :=
        ⟨hcreed, hf, hs, hsp,
         hbr.commonWorkAndFatherAttributionToIndivisiblePrinciple hcreed hf hs hsp⟩ }

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
Direct Body core of `CCC 317`: God created alone, freely, and without pre-existing matter or help.
-/
theorem body_directly_entails_inBrief317_core (B : CreatorAndProvidenceBodyDoctrine) :
    B.creation.primaryCause.exNihilo = true ∧
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true ∧
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true := by
  rcases B.bodyCoreFlagsHold with ⟨_, _, _, _, _, _, _, _, _, _, hfree, hnohelp, _⟩
  exact ⟨B.creation.eternalGodAloneGaveBeginningToAllOutsideSelf.2.1, hfree, hnohelp⟩

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
Full entailment of `CCC 317` isolating `Bridge317_DirectWithoutIntermediary`.
-/
theorem body_entails_inBrief317 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge317_DirectWithoutIntermediary B) :
    InBrief317 B := by
  have hc := body_directly_entails_inBrief317_core B
  exact
    { aloneFreelyDirectlyWithoutHelp :=
        ⟨hc.1, hc.2.1, hc.2.2, hbr.soleUnaidedExNihiloToDirect hc.1 hc.2.2⟩ }

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY
Full entailment of `CCC 318` isolating `Bridge318_InfinitePowerRequiredDS3624`.
-/
theorem body_entails_inBrief318 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge318_InfinitePowerRequiredDS3624 B) :
    InBrief318 B := by
  rcases B.bodyCoreFlagsHold with ⟨_, _, _, _, _, _, _, _, _, _, _, hnohelp, _⟩
  have hinf := B.creation.eternalGodAloneGaveBeginningToAllOutsideSelf.2.2.2.1
  exact
    { noCreatureCanCreateExNihilo :=
        ⟨hinf, hbr.infinitePowerExcludesCreatureCreation hinf hnohelp⟩ }

/--
@provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY
@provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY
@provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY
Full entailment of `CCC 319` isolating `Bridge319_TranscendentalTriadGlory`.
-/
theorem body_entails_inBrief319 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge319_TranscendentalTriadGlory B) :
    InBrief319 B := by
  rcases B.bodyCoreFlagsHold with ⟨_, _, _, _, _, _, _, _, _, hglory, _⟩
  have hcan := B.creation.createdFreelyToManifestAndCommunicateGlory.1
  exact
    { manifestGloryViaTruthGoodnessBeauty :=
        ⟨hcan, hglory, hbr.gloryCommunicationToTruthGoodnessBeauty hcan hglory⟩ }

/--
@provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY
Full entailment of `CCC 320` isolating `Bridge320_ConservationHeb1_3WordAndSpirit`.
-/
theorem body_entails_inBrief320 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge320_ConservationHeb1_3WordAndSpirit B) :
    InBrief320 B :=
  { createdAndConservedViaWordAndCreatorSpirit :=
      ⟨B.providence.continuousConservationAndLoveTowardFinalEnd.1,
       B.creation.createdThroughEternalWordAndLifeGivingSpirit.2.1,
       hbr.conservationAndWordSpiritToHeb1_3
         B.providence.continuousConservationAndLoveTowardFinalEnd.1
         B.creation.creationIsCommonWorkOfHolyTrinity.2.1
         B.creation.creationIsCommonWorkOfHolyTrinity.2.2⟩ }

/--
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 299, 301, 302` directly entail `CCC 321`.
-/
theorem body_directly_entails_inBrief321 (B : CreatorAndProvidenceBodyDoctrine) :
    InBrief321 B :=
  { dispositionsGuidingWithWisdomAndLoveToUltimateEnd :=
      ⟨B.providence.orderedByWisdomAddressedToImagoDeiAndPhysicallyGood.1,
       B.providence.continuousConservationAndLoveTowardFinalEnd.1,
       B.providence.continuousConservationAndLoveTowardFinalEnd.2,
       B.providence.inStatuViaeGovernedByProvidenceDispositions⟩ }

/--
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Full entailment of `CCC 322` isolating `Bridge322_PetrineExhortation1Pet5_7`.
-/
theorem body_entails_inBrief322 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge322_PetrineExhortation1Pet5_7 B) :
    InBrief322 B :=
  { christFilialTrustAndPetrineExhortation :=
      ⟨rfl, rfl, hbr.mattheanTrustToPetrineExhortation rfl rfl⟩ }

/--
@provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 306..308` directly entail `CCC 323`.
-/
theorem body_directly_entails_inBrief323 (B : CreatorAndProvidenceBodyDoctrine) :
    InBrief323 B :=
  { operatesThroughCreaturesAndHumanFreeCooperation :=
      ⟨B.providence.secondaryCausesGrantedEfficacyByDivineGoodness.1,
       B.providence.secondaryCausesGrantedEfficacyByDivineGoodness.2.1,
       B.providence.firstCauseOperatesInSecondaryWithoutDiminishingDignity.1,
       B.providence.humanFellowWorkersCooperateFreelyInPlan⟩ }

/--
@provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Full entailment of `CCC 324` isolating `Bridge324_PaschalConquestAndGeneralEvilRule`.
-/
theorem body_entails_inBrief324 (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : Bridge324_PaschalConquestAndGeneralEvilRule B) :
    InBrief324 B := by
  rcases B.bodyCoreFlagsHold with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwhole, hsab⟩
  have hphys := B.evilTheodicy.couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil
  have hmor := B.evilTheodicy.freeCreaturesSinnedAndGodNeverAuthorsMoralEvil.1
  have hgood := B.evilTheodicy.freeCreaturesSinnedAndGodNeverAuthorsMoralEvil.2.2.2
  exact
    { paschalIlluminationFaithCertaintyAndEternalKnowledge :=
        ⟨hphys, hmor, hgood, hsab,
         hbr.paschalVictoryAndUniversalEvilCertainty hwhole hgood hphys hmor⟩ }

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Master entailment theorem deriving `CreatorAndProvidenceInBrief B` (`CCC 315..324`)
from `CreatorAndProvidenceBodyDoctrine` (`CCC 279..314`) plus explicit bridges.
-/
theorem body_entails_creator_inBrief (B : CreatorAndProvidenceBodyDoctrine)
    (hbr : CreatorInBriefBridges B) :
    CreatorAndProvidenceInBrief B :=
  { ib315 := body_entails_inBrief315 B hbr.b315
    ib316 := body_entails_inBrief316 B hbr.b316
    ib317 := body_entails_inBrief317 B hbr.b317
    ib318 := body_entails_inBrief318 B hbr.b318
    ib319 := body_entails_inBrief319 B hbr.b319
    ib320 := body_entails_inBrief320 B hbr.b320
    ib321 := body_directly_entails_inBrief321 B
    ib322 := body_entails_inBrief322 B hbr.b322
    ib323 := body_directly_entails_inBrief323 B
    ib324 := body_entails_inBrief324 B hbr.b324 }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing -/

private inductive WitnessCreatorEntity where
  | uncreatedSource
  | createdWorld
  deriving DecidableEq, Repr, BEq

private inductive WitnessCreatureAgent where
  | angelicMinister
  | freeHumanWorker
  deriving DecidableEq, Repr, BEq

private def witnessCreatorDomain : CreatorDomain :=
  { label := "TriuneCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessCreatureDomain : CreatureDomain :=
  { label := "JourneyingCosmos"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := false
    isFallible := true }

private def witnessPrimaryCause : PrimaryCausality :=
  { creator := witnessCreatorDomain
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

private def witnessCreationGoodness : CreationGoodness :=
  { primaryCause := witnessPrimaryCause
    creatureNature := witnessCreatureDomain
    orderedByDivineWisdom := true
    everyCreatedNatureGood := true
    inStateOfJourneying := true
    permitsFreeConsentAndTrial := true }

private def witnessCreatorTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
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
    · left; rfl
    · right; left; rfl
    · right; right; rfl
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
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def witnessCreatorAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessCreatorEntity
  isCreator := fun e => e = .uncreatedSource
  isCreature := fun e => e = .createdWorld
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e = .createdWorld
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun _ hc _ => hc
  maiorDissimilitudoHolds := fun g c hg hc => by subst hg hc; intro h; cases h

private def witnessCreatorPrivatio : PrivatioBoni where
  Being := Bool
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = false
  suffersPrivation := fun b => b = true
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = true
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb => ⟨trivial, fun hf => by rw [hb] at hf; cases hf⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
Constructive inhabited model witness for `CreatorAndProvidenceBodyDoctrine`
with multi-element domains (`|Entity| = 2`, `|CreatureAgent| = 2`, `|Being| = 2`,
`|OriginWorldviewKind| = 7`, `|EvilSpecies| = 2`), satisfying all `CCC 279..314` Body
claims while leaving uncovered *In Brief* bridge conclusions strictly `False`.
-/
def canonicalCreatorAndProvidenceWitness : CreatorAndProvidenceBodyDoctrine where
  catechesis :=
    { worldviewHeld := fun w => w = .christianCreationExNihilo
      genesisTruthAffirmed := fun _ => True
      creedConfessesAlmightyMakerOfSeenAndUnseen := true
      creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist := true
      originAndDestinyInseparableDecidingLifeDirection := true
      empiricalScienceEnrichesWonderAndGratitude := true
      meaningOfOriginAndEvilTranscendNaturalScience := true
      acceptsChristianExNihilo := rfl
      rejectsSixRivalWorldviews := fun w hbad hw => by
        subst hw
        cases hbad
      naturalReasonCertaintyConfirmedAndEnlightenedByFaith := true
      progressiveRevelationToIsraelCreatorOfAllPeoples := true
      firstStepTowardCovenantAndUniversalLoveWitness := true
      genesisOneToThreeReadInChristScriptureTradition := fun _ => trivial }
  creation :=
    { trinity := witnessCreatorTrinity
      analogical := witnessCreatorAnalogical
      creator := witnessCreatorDomain
      creature := witnessCreatureDomain
      primaryCause := witnessPrimaryCause
      goodnessProfile := witnessCreationGoodness
      godEntity := .uncreatedSource
      cosmosEntity := .createdWorld
      creationOp := ()
      corollaryAffirmed := fun _ => True
      godIsCreator := rfl
      cosmosIsCreature := rfl
      godAnalogicallyGood := trivial
      eternalGodAloneGaveBeginningToAllOutsideSelf := ⟨rfl, rfl, rfl, rfl, rfl⟩
      createdThroughEternalWordAndLifeGivingSpirit :=
        ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
         canonicalHypostasis_distinct.2.2⟩
      creationIsCommonWorkOfHolyTrinity := ⟨trivial, trivial, trivial⟩
      createdFreelyToManifestAndCommunicateGlory := ⟨rfl, rfl⟩
      notToIncreaseOwnBeatitudeOrAttainPerfection := true
      gloryAssuredSimultaneouslyWithFilialBeatitude := true
      createdByFreeWillAndWisdomNotNecessityFateChance := true
      needsNoPreexistentMatterOrHelpNorEmanation := true
      exNihiloGroundsMartyrResurrectionHope := true
      allThreeExNihiloCorollariesAffirmed := fun _ => trivial }
  providence :=
    { secondaryCause :=
        { createdAgent := witnessCreatureDomain
          sustainedByPrimary := true
          genuineCreatedEfficacy := true
          autonomousWithinCreatedOrder := true }
      CreatureAgent := WitnessCreatureAgent
      isCreatureAgent := fun _ => True
      isHumanAgent := fun a => a = .freeHumanWorker
      humanImpliesCreature := fun _ _ => trivial
      sustainedAtEveryMoment := fun _ => True
      actsWithCreatedEfficacy := fun _ => True
      freelyCollaboratesInProvidence := fun a => a = .freeHumanWorker
      vanishesIfSeveredFromCreator := fun _ => True
      orderedByWisdomAddressedToImagoDeiAndPhysicallyGood := ⟨rfl, rfl⟩
      infinitelyGreaterYetPresentToInmostBeing := true
      continuousConservationAndLoveTowardFinalEnd := ⟨rfl, fun _ _ => trivial⟩
      inStatuViaeGovernedByProvidenceDispositions := rfl
      concreteImmediateSolicitudeAndHistorySovereignty := true
      scripturalDirectAttributionTeachesPrimacyAndTrust := true
      secondaryCausesGrantedEfficacyByDivineGoodness := ⟨rfl, rfl, rfl⟩
      humanFellowWorkersCooperateFreelyInPlan := fun _ ha => ⟨trivial, ha⟩
      firstCauseOperatesInSecondaryWithoutDiminishingDignity := ⟨rfl, fun _ _ => trivial⟩
      graceRequiredForUltimateEnd := true }
  evilTheodicy :=
    { privatio := witnessCreatorPrivatio
      evilPermitted := fun _ => True
      evilCalledGood := fun _ => False
      wholeChristianFaithAnswersEvilQuestion := true
      couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil := trivial
      freeCreaturesSinnedAndGodNeverAuthorsMoralEvil := ⟨trivial, rfl, rfl, rfl⟩
      graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood := fun _ h => h
      fullWaysKnownOnlyInFaceToFaceSabbathRest := true }
  proclaimsPlanOfLovingGoodness := False
  attributedToFatherParticularlyAsOneIndivisiblePrinciple := False
  createdDirectlyWithoutIntermediary := False
  noCreatureHasInfinitePowerToCreate_DS3624 := False
  glorySharesTruthGoodnessAndBeauty := False
  conservedThroughWordHeb1_3AndSpirit := False
  peterRepeatsCastAllAnxieties_1Pet5_7 := False
  christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil := False
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
@provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalCreatorAndProvidenceWitness`:
distinct Creator/Cosmos entities, distinct agents, distinct `PrivatioBoni` beings,
distinct `EvilSpecies`, direct entailments `InBrief321` and `InBrief323` holding
constructively, while uncovered bridge conclusions (`InBrief315, 318, 322, 324`) fail!
-/
theorem canonicalCreatorAndProvidenceWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalCreatorAndProvidenceWitness.creation.analogical.Entity, e1 ≠ e2) ∧
    (∃ a1 a2 : canonicalCreatorAndProvidenceWitness.providence.CreatureAgent, a1 ≠ a2) ∧
    (∃ b1 b2 : canonicalCreatorAndProvidenceWitness.evilTheodicy.privatio.Being, b1 ≠ b2) ∧
    EvilSpecies.physicalEvil ≠ EvilSpecies.moralEvil ∧
    (InBrief321 canonicalCreatorAndProvidenceWitness ∧
     InBrief323 canonicalCreatorAndProvidenceWitness) ∧
    ¬ InBrief315 canonicalCreatorAndProvidenceWitness ∧
    ¬ InBrief318 canonicalCreatorAndProvidenceWitness ∧
    ¬ InBrief322 canonicalCreatorAndProvidenceWitness ∧
    ¬ InBrief324 canonicalCreatorAndProvidenceWitness := by
  refine ⟨⟨.uncreatedSource, .createdWorld, ?_⟩,
    ⟨.angelicMinister, .freeHumanWorker, ?_⟩,
    ⟨false, true, ?_⟩,
    ?_,
    ⟨body_directly_entails_inBrief321 canonicalCreatorAndProvidenceWitness,
     body_directly_entails_inBrief323 canonicalCreatorAndProvidenceWitness⟩,
    ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h315; exact h315.universalWitnessToLoveWisdomAndNewCreationGoal.2.2.2
  · intro h318; exact h318.noCreatureCanCreateExNihilo.2
  · intro h322; exact h322.christFilialTrustAndPetrineExhortation.2.2
  · intro h324; exact h324.paschalIlluminationFaithCertaintyAndEternalKnowledge.2.2.2.2

end FormalCCC.BlindA.Pillar1.CreatorAndProvidence
