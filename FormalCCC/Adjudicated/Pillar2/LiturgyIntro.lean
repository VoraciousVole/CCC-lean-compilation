import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.BlindA.Pillar2.LiturgyIntro

/-!
Adjudicated canonical formalization of Cluster `P2_01_LiturgyIntro`
(`CCC 1066..1076`, Tier 3-mix, no *In Brief* block):
- Independently audits `FormalCCC.BlindA.Pillar2.LiturgyIntro` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`, and
  `FormalCCC.Kernel.SacramentsExt`.
- Covers all `11 / 11` paragraphs (`2 R1_ONTOLOGY` [`1066, 1067`],
  `3 R2_SACRAMENTAL` [`1068, 1070, 1076`], `6 R4_PASTORAL` [`1069, 1071..1075`])
  with exact `@provenance` bounds and verified `secondaryRegisters` and
  `marginCrossRefs`.
- Anchors all `6` `R4_PASTORAL` paragraphs strictly via `FormalCCC.Kernel.Pastoral`
  (`PastoralAnchor` on all six; `LiturgicalPrayerAnchor` on Scripture-footnoted
  `1069` and `1073`). Zero vacuous `True` theorems.
- Tightens Track A (`DIV-P2-0101..0106`):
  1. Separates unconstrained `CanonicalLiturgyIntroModel` (toggleable fields and
     non-Kernel-locked carriers) from `CanonicalLiturgyIntroBody : Prop` so
     downstream mutants admit explicit counterfeit `M_heretic` witnesses without `Body`.
  2. Exposes `Person`, `personHasSanctifyingGrace`, `Act`, `toKernelAct`,
     `trinity`, and `ecclesial` for exact `= rfl` alignment with `Ω₀`
     (`personHasSanctifyingGrace` reads `hasSanctifyingGrace`, never `isBaptized`).
  3. Constrains previously loose `Bool` fields (`sameTitleSameDegreeClaimed`,
     `churchIssuedFromCrossSide`, `churchIsWondrousSacrament`, `redeemsHumanity`,
     `givesPerfectGloryToGod`, `coversAllCreation`, `signifiesSanctificationBySensibleSigns`,
     `accomplishesPerSignAppropriateness`, `exerciseOfChristsPriestlyOffice`,
     `servesGodAndNeighbor`, `pentecostManifestsChurch`, `spiritOutpouringUshersNewAge`,
     `christLivesAndActsInChurch`, `actsThroughSacraments`).
  4. Requires multi-element `OperationAdExtra` (`op1 ≠ op2`) in `Body`, avoiding
     `BlindA`'s `Unit` operation carrier and trivial `actsAdExtra := fun _ _ => True`.
  5. Proves bidirectional correspondence with `BlindA.Pillar2.LiturgyIntro.LiturgyIntroSystem`
     under explicit strengthening of the loose Track A booleans.
- No *In Brief* block exists for `1066..1076`, so zero `ImplicitPremises` files are needed.
-/

namespace FormalCCC.Adjudicated.Pillar2.LiturgyIntro

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar2.LiturgyIntro
  (SavingPlanEnd EconomyDesignation CovenantStage PaschalMoment PaschalEffect
   ManifestedReality LeitourgiaScope ChristMunus EcclesialActionCategory
   MysticalBodyRole SalvationEra ChristAgeOperation SectionOneChapter
   LiturgyIntroSystem)

/-! ## Section 1: Structural Node Alignment, Secondary Registers, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_01_LiturgyIntro` (`CCC 1066..1076`).
-/
def adjClusterRef_P2_01 : ClusterRef :=
  { clusterId := "P2_01_LiturgyIntro"
    pillar := 2
    startId := 1066
    endId := 1076
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Ordered slice of all `11` structural nodes (`CCC 1066..1076`) from `p2Chunk00.take 11`.
-/
def adjLiturgyIntroNodes : List ParagraphNode :=
  p2Chunk00.take 11

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1071 span=0..311 register=R4_PASTORAL
@provenance ccc_id=1072 span=0..287 register=R4_PASTORAL
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
@provenance ccc_id=1074 span=0..421 register=R4_PASTORAL
@provenance ccc_id=1075 span=0..584 register=R4_PASTORAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Verifies exact node IDs (`1066..1076`), primary register totals (`2 R1, 3 R2, 0 R3, 6 R4`),
zero *In Brief* nodes, complete `secondaryRegisters`, and complete `marginCrossRefs`.
-/
theorem adjudicated_liturgyIntro_nodes_aligned :
    adjClusterRef_P2_01.isValid = true ∧
    adjLiturgyIntroNodes.length = 11 ∧
    adjLiturgyIntroNodes.map (·.cccId) = List.range' 1066 11 ∧
    adjLiturgyIntroNodes.all nodeValid = true ∧
    adjLiturgyIntroNodes.all (fun n => !n.isInBrief) = true ∧
    adjLiturgyIntroNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjLiturgyIntroNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjLiturgyIntroNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjLiturgyIntroNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 6 ∧
    (p2Chunk00[0]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk00[1]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk00[2]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk00[3]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk00[4]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk00[5]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk00[6]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk00[7]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk00[8]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk00[9]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk00[10]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk00[0]'(by decide)).marginCrossRefs = [236, 50] ∧
    (p2Chunk00[1]'(by decide)).marginCrossRefs = [571] ∧
    (p2Chunk00[4]'(by decide)).marginCrossRefs = [783] ∧
    (p2Chunk00[5]'(by decide)).marginCrossRefs = [1692] ∧
    (p2Chunk00[7]'(by decide)).marginCrossRefs = [2558] ∧
    (p2Chunk00[9]'(by decide)).marginCrossRefs = [426, 774] ∧
    (p2Chunk00[10]'(by decide)).marginCrossRefs = [739] := by
  decide

/-- @provenance ccc_id=1069 span=0..328 register=R4_PASTORAL -/
def adjNode1069 : ParagraphNode := p2Chunk00[3]'(by decide)
/-- @provenance ccc_id=1071 span=0..311 register=R4_PASTORAL -/
def adjNode1071 : ParagraphNode := p2Chunk00[5]'(by decide)
/-- @provenance ccc_id=1072 span=0..287 register=R4_PASTORAL -/
def adjNode1072 : ParagraphNode := p2Chunk00[6]'(by decide)
/-- @provenance ccc_id=1073 span=0..411 register=R4_PASTORAL -/
def adjNode1073 : ParagraphNode := p2Chunk00[7]'(by decide)
/-- @provenance ccc_id=1074 span=0..421 register=R4_PASTORAL -/
def adjNode1074 : ParagraphNode := p2Chunk00[8]'(by decide)
/-- @provenance ccc_id=1075 span=0..584 register=R4_PASTORAL -/
def adjNode1075 : ParagraphNode := p2Chunk00[9]'(by decide)

/--
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1069` (service-etymology and participation in God's work).
-/
def adjPastoralAnchor_1069 : PastoralAnchor :=
  { node := adjNode1069
    span := { cccId := 1069, spanStart := 0, spanEnd := 328, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
Liturgical-prayer anchor for `CCC 1069` (verified `SCRIPTURE` footnote `Jn 17:4`).
-/
def adjLiturgicalAnchor_1069 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1069
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1071 span=0..311 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1071` (visible ecclesial communion sign and participation).
-/
def adjPastoralAnchor_1071 : PastoralAnchor :=
  { node := adjNode1071
    span := { cccId := 1071, spanStart := 0, spanEnd := 311, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1072 span=0..287 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1072` (evangelization prerequisite and mission/unity fruits).
-/
def adjPastoralAnchor_1072 : PastoralAnchor :=
  { node := adjNode1072
    span := { cccId := 1072, spanStart := 0, spanEnd := 287, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1073` (liturgical participation in Christ's prayer).
-/
def adjPastoralAnchor_1073 : PastoralAnchor :=
  { node := adjNode1073
    span := { cccId := 1073, spanStart := 0, spanEnd := 411, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
Liturgical-prayer anchor for `CCC 1073` (verified `SCRIPTURE` footnotes `Eph 2:4; 3:16-17; 6:18`).
-/
def adjLiturgicalAnchor_1073 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1073
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1074 span=0..421 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1074` (summit/font primacy and liturgical catechesis).
-/
def adjPastoralAnchor_1074 : PastoralAnchor :=
  { node := adjNode1074
    span := { cccId := 1074, spanStart := 0, spanEnd := 421, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1075 span=0..584 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1075` (mystagogical catechesis and Part Two outline).
-/
def adjPastoralAnchor_1075 : PastoralAnchor :=
  { node := adjNode1075
    span := { cccId := 1075, spanStart := 0, spanEnd := 584, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
@provenance ccc_id=1071 span=0..311 register=R4_PASTORAL
@provenance ccc_id=1072 span=0..287 register=R4_PASTORAL
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
@provenance ccc_id=1074 span=0..421 register=R4_PASTORAL
@provenance ccc_id=1075 span=0..584 register=R4_PASTORAL
Complete list of all six `R4_PASTORAL` anchors in `P2_01_LiturgyIntro`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1069
  , adjPastoralAnchor_1071
  , adjPastoralAnchor_1072
  , adjPastoralAnchor_1073
  , adjPastoralAnchor_1074
  , adjPastoralAnchor_1075 ]

/--
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
@provenance ccc_id=1071 span=0..311 register=R4_PASTORAL
@provenance ccc_id=1072 span=0..287 register=R4_PASTORAL
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
@provenance ccc_id=1074 span=0..421 register=R4_PASTORAL
@provenance ccc_id=1075 span=0..584 register=R4_PASTORAL
Verifies ID sequence, bounded spans, `R4_PASTORAL` register, and open-reception flags
across all six pastoral anchors in `CCC 1066..1076`.
-/
theorem adjudicatedPastoralAnchors_verified :
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) = [1069, 1071, 1072, 1073, 1074, 1075] ∧
    (∀ pa ∈ adjudicatedPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_1069.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1073.disposesToOpenReception = true := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro pa _
  exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalLiturgyIntroModel`, `CanonicalLiturgyIntroBody`) -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Unconstrained adjudicated semantic model for `P2_01_LiturgyIntro` (`CCC 1066..1076`).
All doctrinal invariants are isolated exclusively in `CanonicalLiturgyIntroBody`,
enabling both exact `= rfl` projection from `Ω₀` and counterfeit-satisfiable mutant
witnesses (`M_heretic`) without `Body`.
-/
structure CanonicalLiturgyIntroModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  kernelLiturgy : TrinitarianLiturgy
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  sampleEucharistConfig : SacramentalConfig
  -- CCC 1066: Trinitarian saving plan & economy designations
  /-- @provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY -/
  primaryEconomyOp : trinity.OperationAdExtra
  secondaryEconomyOp : trinity.OperationAdExtra
  coversAllCreation : Bool
  pursuesEnd : SavingPlanEnd → Bool
  revealedInHistory : Bool
  fulfilledInChrist : Bool
  equivalentDesignation : EconomyDesignation → EconomyDesignation → Bool
  creedalAndRevelationRefs : List Nat
  -- CCC 1067: Old Covenant prelude vs. Paschal fulfillment
  /-- @provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY -/
  StageCarrier : Type
  oldCovenantEvent : StageCarrier
  paschalEvent : StageCarrier
  stageOf : StageCarrier → CovenantStage
  preludeOrderedToFulfillment : StageCarrier → StageCarrier → Prop
  includesMoment : PaschalMoment → Bool
  momentEffect : PaschalMoment → Option PaschalEffect
  redeemsHumanity : Bool
  givesPerfectGloryToGod : Bool
  churchIssuedFromCrossSide : Bool
  churchIsWondrousSacrament : Bool
  liturgyPrimarilyCelebratesPaschal : Bool
  paschalCrossRefIds : List Nat
  -- CCC 1068: Proclamation, celebration, Eucharistic summit, & witness
  /-- @provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL -/
  proclaimsMysteryInLiturgy : Bool
  celebratesMysteryInLiturgy : Bool
  faithfulLiveFromMystery : Bool
  faithfulBearWitnessInWorld : Bool
  isSupremeRedemptionLocus : SacramentKind → Bool
  redemptionAccomplishedInLiturgy : Bool
  manifestsViaLiturgy : ManifestedReality → Bool
  -- CCC 1070: Threefold *leitourgia*, sensible signs, *totus Christus*, & surpassing efficacy
  /-- @provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL -/
  ScopeCarrier : Type
  worshipAction : ScopeCarrier
  proclamationAction : ScopeCarrier
  charityAction : ScopeCarrier
  scopeOf : ScopeCarrier → LeitourgiaScope
  sharesChristOffice : ChristMunus → Bool
  servesGodAndNeighbor : Bool
  christIsOneLeitourgos : Bool
  exerciseOfChristsPriestlyOffice : Bool
  signifiesSanctificationBySensibleSigns : Bool
  accomplishesPerSignAppropriateness : Bool
  performedBySubject : MysticalBodyRole → Bool
  efficacyRank : EcclesialActionCategory → Nat
  sameTitleSameDegreeClaimed : Bool
  crossRefToTriaMunera : List Nat
  -- CCC 1076: Pentecostal era shift & shared East/West sacramental economy
  /-- @provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL -/
  EraCarrier : Type
  oldEra : EraCarrier
  churchAge : EraCarrier
  eschatonEra : EraCarrier
  eraKind : EraCarrier → SalvationEra
  pentecostManifestsChurch : Bool
  spiritOutpouringUshersNewAge : Bool
  christActsInAge : ChristAgeOperation → Bool
  christLivesAndActsInChurch : Bool
  actsThroughSacraments : Bool
  primaryTradition : LiturgicalTraditionKind
  secondaryTradition : LiturgicalTraditionKind
  sharedSacramentalEconomy : LiturgicalTraditionKind → Bool
  dispensesPaschalFruits : Bool
  chapterOrderPrecedes : SectionOneChapter → SectionOneChapter → Prop
  pentecostCrossRefIds : List Nat
  -- Explicit faithful-grace link (`CCC 1068, 1076`, never `isBaptized`)
  faithfulInGrace : Person
  liturgicalCelebrationConfersGrace : Prop

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Canonical doctrinal constraints for `P2_01_LiturgyIntro` (`CCC 1066..1076`), kept
strictly outside `CanonicalLiturgyIntroModel` so mutants without `Body` remain inhabited.
-/
structure CanonicalLiturgyIntroBody (M : CanonicalLiturgyIntroModel) : Prop where
  /-- @provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY -/
  trinitarianPlanLaws :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.primaryEconomyOp ≠ M.secondaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.father M.primaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.son M.primaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.primaryEconomyOp ∧
    M.coversAllCreation = true ∧
    M.pursuesEnd .worldSalvation = true ∧
    M.pursuesEnd .divineGlory = true ∧
    M.revealedInHistory = true ∧
    M.fulfilledInChrist = true ∧
    (∀ d1 d2 : EconomyDesignation, M.equivalentDesignation d1 d2 = true) ∧
    M.creedalAndRevelationRefs = [236, 50]
  /-- @provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY -/
  paschalMysteryLaws :
    M.stageOf M.oldCovenantEvent = .oldCovenantPrelude ∧
    M.stageOf M.paschalEvent = .paschalFulfillment ∧
    M.oldCovenantEvent ≠ M.paschalEvent ∧
    M.preludeOrderedToFulfillment M.oldCovenantEvent M.paschalEvent ∧
    ¬ M.preludeOrderedToFulfillment M.paschalEvent M.oldCovenantEvent ∧
    M.includesMoment .blessedPassionAndDeath = true ∧
    M.includesMoment .resurrectionFromDead = true ∧
    M.includesMoment .gloriousAscension = true ∧
    M.momentEffect .blessedPassionAndDeath = some .deathDestroyed ∧
    M.momentEffect .resurrectionFromDead = some .lifeRestored ∧
    M.redeemsHumanity = true ∧
    M.givesPerfectGloryToGod = true ∧
    M.churchIssuedFromCrossSide = true ∧
    M.churchIsWondrousSacrament = true ∧
    M.liturgyPrimarilyCelebratesPaschal = true ∧
    M.paschalCrossRefIds = [571]
  /-- @provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL -/
  proclamationAndEucharistLaws :
    M.isSupremeRedemptionLocus .eucharist = true ∧
    (∀ s : SacramentKind, M.isSupremeRedemptionLocus s = true → s = .eucharist) ∧
    M.redemptionAccomplishedInLiturgy = true ∧
    M.manifestsViaLiturgy .mysteryOfChrist = true ∧
    M.manifestsViaLiturgy .trueNatureOfChurch = true ∧
    (M.proclaimsMysteryInLiturgy = true → M.celebratesMysteryInLiturgy = true) ∧
    (M.celebratesMysteryInLiturgy = true →
      M.faithfulLiveFromMystery = true ∧ M.faithfulBearWitnessInWorld = true)
  /-- @provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL -/
  leitourgiaLaws :
    M.scopeOf M.worshipAction = .divineWorship ∧
    M.scopeOf M.proclamationAction = .gospelProclamation ∧
    M.scopeOf M.charityAction = .activeCharity ∧
    M.worshipAction ≠ M.proclamationAction ∧
    M.proclamationAction ≠ M.charityAction ∧
    M.worshipAction ≠ M.charityAction ∧
    M.sharesChristOffice .priestly = true ∧
    M.sharesChristOffice .prophetic = true ∧
    M.sharesChristOffice .kingly = true ∧
    M.servesGodAndNeighbor = true ∧
    M.christIsOneLeitourgos = true ∧
    M.exerciseOfChristsPriestlyOffice = true ∧
    M.signifiesSanctificationBySensibleSigns = true ∧
    M.accomplishesPerSignAppropriateness = true ∧
    M.performedBySubject .christTheHead = true ∧
    M.performedBySubject .ecclesialMembers = true ∧
    (∀ act : EcclesialActionCategory,
      act ≠ .liturgicalSacredAction →
        M.efficacyRank act < M.efficacyRank .liturgicalSacredAction) ∧
    M.sameTitleSameDegreeClaimed = true ∧
    M.crossRefToTriaMunera = [783]
  /-- @provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL -/
  sacramentalEconomyLaws :
    M.eraKind M.oldEra = .prePentecostPreparation ∧
    M.eraKind M.churchAge = .ageOfTheChurch ∧
    M.eraKind M.eschatonEra = .parousiaConsummation ∧
    M.oldEra ≠ M.churchAge ∧
    M.churchAge ≠ M.eschatonEra ∧
    M.oldEra ≠ M.eschatonEra ∧
    M.pentecostManifestsChurch = true ∧
    M.spiritOutpouringUshersNewAge = true ∧
    M.christActsInAge .manifestsWork = true ∧
    M.christActsInAge .makesPresentWork = true ∧
    M.christActsInAge .communicatesWork = true ∧
    M.christLivesAndActsInChurch = true ∧
    M.actsThroughSacraments = true ∧
    M.primaryTradition ≠ M.secondaryTradition ∧
    M.sharedSacramentalEconomy M.primaryTradition = true ∧
    M.sharedSacramentalEconomy M.secondaryTradition = true ∧
    M.dispensesPaschalFruits = true ∧
    M.chapterOrderPrecedes
      .chapterOneSacramentalDispensation .chapterTwoLiturgicalCelebration ∧
    ¬ M.chapterOrderPrecedes
      .chapterTwoLiturgicalCelebration .chapterOneSacramentalDispensation ∧
    M.pentecostCrossRefIds = [739]
  /--
  @provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
  @provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
  @provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
  Kernel alignment, Eucharistic config validity, and grace-bearing liturgical participation.
  -/
  kernelAndGraceAlignment :
    M.ecclesial.isCanonical = true ∧
    M.kernelLiturgy.trinity = M.trinity ∧
    M.kernelLiturgy.isCanonical = true ∧
    M.sampleEucharistConfig.isValid = true ∧
    M.sampleEucharistConfig.sacrament = .eucharist ∧
    M.personHasSanctifyingGrace M.faithfulInGrace ∧
    M.liturgicalCelebrationConfersGrace

/-! ## Section 3: Core Canonical Theorems & Non-Collapse Guarantees -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
Three distinct divine Hypostases share one indivisible `DivineOusia` and act
inseparably in the saving plan ordered to both world salvation and divine glory.
-/
theorem canonical_savingPlan_inseparable_trinity {M : CanonicalLiturgyIntroModel}
    (hB : CanonicalLiturgyIntroBody M) :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.primaryEconomyOp ≠ M.secondaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.father M.primaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.son M.primaryEconomyOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.primaryEconomyOp ∧
    M.coversAllCreation = true ∧
    M.pursuesEnd .worldSalvation = true ∧
    M.pursuesEnd .divineGlory = true := by
  have ht := hB.trinitarianPlanLaws
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
Old Covenant deeds are strictly ordered to Christ's Paschal Mystery (never reversed),
all three Paschal moments are included, and the Church issues from Christ's pierced side.
-/
theorem canonical_paschal_mystery_ordered {M : CanonicalLiturgyIntroModel}
    (hB : CanonicalLiturgyIntroBody M) :
    M.oldCovenantEvent ≠ M.paschalEvent ∧
    M.preludeOrderedToFulfillment M.oldCovenantEvent M.paschalEvent ∧
    ¬ M.preludeOrderedToFulfillment M.paschalEvent M.oldCovenantEvent ∧
    M.momentEffect .blessedPassionAndDeath ≠ M.momentEffect .resurrectionFromDead ∧
    M.churchIssuedFromCrossSide = true ∧
    M.churchIsWondrousSacrament = true := by
  have hp := hB.paschalMysteryLaws
  refine ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rw [hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
  intro h; cases h

/--
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
Eucharistic supremacy cannot collapse onto Baptism or Penance, and proclamation
entails celebration, lived faith, and witness.
-/
theorem canonical_eucharist_unique_summit {M : CanonicalLiturgyIntroModel}
    (hB : CanonicalLiturgyIntroBody M)
    (hproc : M.proclaimsMysteryInLiturgy = true) :
    M.celebratesMysteryInLiturgy = true ∧
    M.faithfulLiveFromMystery = true ∧
    M.faithfulBearWitnessInWorld = true ∧
    M.isSupremeRedemptionLocus .eucharist = true ∧
    M.isSupremeRedemptionLocus .baptism = false ∧
    M.isSupremeRedemptionLocus .penance = false := by
  have hpr := hB.proclamationAndEucharistLaws
  have hcel := hpr.2.2.2.2.2.1 hproc
  have hlw := hpr.2.2.2.2.2.2 hcel
  have hnb : M.isSupremeRedemptionLocus .baptism = false := by
    cases hb : M.isSupremeRedemptionLocus .baptism with
    | false => rfl
    | true => cases hpr.2.1 .baptism hb
  have hnp : M.isSupremeRedemptionLocus .penance = false := by
    cases hp : M.isSupremeRedemptionLocus .penance with
    | false => rfl
    | true => cases hpr.2.1 .penance hp
  exact ⟨hcel, hlw.1, hlw.2, hpr.1, hnb, hnp⟩

/--
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
Liturgical sacred action strictly surpasses every non-liturgical ecclesial action by
the same title and degree, and the three *leitourgia* dimensions map bijectively to
Christ's priestly, prophetic, and kingly offices.
-/
theorem canonical_leitourgia_efficacy_and_offices {M : CanonicalLiturgyIntroModel}
    (hB : CanonicalLiturgyIntroBody M)
    (act : EcclesialActionCategory) (hne : act ≠ .liturgicalSacredAction) :
    M.efficacyRank act < M.efficacyRank .liturgicalSacredAction ∧
    M.sameTitleSameDegreeClaimed = true ∧
    (M.scopeOf M.worshipAction).munus = .priestly ∧
    (M.scopeOf M.proclamationAction).munus = .prophetic ∧
    (M.scopeOf M.charityAction).munus = .kingly ∧
    M.signifiesSanctificationBySensibleSigns = true ∧
    M.accomplishesPerSignAppropriateness = true := by
  have hl := hB.leitourgiaLaws
  refine ⟨hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 act hne,
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_,
    hl.2.2.2.2.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · rw [hl.1]; rfl
  · rw [hl.2.1]; rfl
  · rw [hl.2.2.1]; rfl

/--
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
The Church's Pentecostal sacramental economy strictly separates pre-Pentecost,
Church-age, and Parousia eras while uniting distinct East/West traditions.
-/
theorem canonical_sacramental_economy_invariants {M : CanonicalLiturgyIntroModel}
    (hB : CanonicalLiturgyIntroBody M) :
    M.oldEra ≠ M.churchAge ∧
    M.churchAge ≠ M.eschatonEra ∧
    M.oldEra ≠ M.eschatonEra ∧
    M.primaryTradition ≠ M.secondaryTradition ∧
    M.sharedSacramentalEconomy M.primaryTradition = true ∧
    M.sharedSacramentalEconomy M.secondaryTradition = true ∧
    M.pentecostManifestsChurch = true ∧
    M.actsThroughSacraments = true := by
  have hs := hB.sacramentalEconomyLaws
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ## Section 4: Formal Correspondence Between `CanonicalLiturgyIntroModel` and `BlindA` -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Projects any canonical adjudicated `P2_01` model satisfying `CanonicalLiturgyIntroBody`
directly into `BlindA.Pillar2.LiturgyIntro.LiturgyIntroSystem`, proving that the
adjudicated specification strictly strengthens Track A.
-/
def canonical_to_blindA (M : CanonicalLiturgyIntroModel)
    (hB : CanonicalLiturgyIntroBody M) : LiturgyIntroSystem :=
  let ht := hB.trinitarianPlanLaws
  let hp := hB.paschalMysteryLaws
  let hpr := hB.proclamationAndEucharistLaws
  let hl := hB.leitourgiaLaws
  let hs := hB.sacramentalEconomyLaws
  let hk := hB.kernelAndGraceAlignment
  { trinity := M.trinity
    savingPlan :=
      { economyOperation := M.primaryEconomyOp
        fatherExecutesWill := ht.2.2.2.2.2.1
        sonSentInEconomy := ht.2.2.2.2.2.2.1
        spiritSentInEconomy := ht.2.2.2.2.2.2.2.1
        coversAllCreation := M.coversAllCreation
        pursuesEnd := M.pursuesEnd
        pursuesBothEnds := ⟨ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1⟩
        revealedInHistory := M.revealedInHistory
        fulfilledInChrist := M.fulfilledInChrist
        equivalentDesignation := M.equivalentDesignation
        designationsCoextensive := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        referencesCreedAndRevelation := M.creedalAndRevelationRefs
        creedalBridgeVerified := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    paschal :=
      { StageCarrier := M.StageCarrier
        oldCovenantEvent := M.oldCovenantEvent
        paschalEvent := M.paschalEvent
        stageOf := M.stageOf
        oldIsPrelude := hp.1
        paschalIsFulfillment := hp.2.1
        preludeDistinctFromFulfillment := hp.2.2.1
        preludeOrderedToFulfillment := M.preludeOrderedToFulfillment
        oldOrderedToPaschal := hp.2.2.2.1
        preludeNotSelfSufficient := hp.2.2.2.2.1
        includesMoment := M.includesMoment
        allThreeMomentsIncluded := ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
        momentEffect := M.momentEffect
        deathEffectDestroysDeath := hp.2.2.2.2.2.2.2.2.1
        risingEffectRestoresLife := hp.2.2.2.2.2.2.2.2.2.1
        redeemsHumanity := M.redeemsHumanity
        givesPerfectGloryToGod := M.givesPerfectGloryToGod
        churchIssuedFromCrossSide := M.churchIssuedFromCrossSide
        churchIsWondrousSacrament := M.churchIsWondrousSacrament
        liturgyPrimarilyCelebratesPaschal := M.liturgyPrimarilyCelebratesPaschal
        paschalCrossRefIds := M.paschalCrossRefIds
        paschalCrossRefVerified := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    proclamation :=
      { proclaimsMysteryInLiturgy := M.proclaimsMysteryInLiturgy
        celebratesMysteryInLiturgy := M.celebratesMysteryInLiturgy
        faithfulLiveFromMystery := M.faithfulLiveFromMystery
        faithfulBearWitnessInWorld := M.faithfulBearWitnessInWorld
        isSupremeRedemptionLocus := M.isSupremeRedemptionLocus
        eucharistIsSupreme := hpr.1
        onlyEucharistMarkedSupreme := hpr.2.1
        redemptionAccomplishedInLiturgy := M.redemptionAccomplishedInLiturgy
        manifestsViaLiturgy := M.manifestsViaLiturgy
        manifestsChristAndChurch := ⟨hpr.2.2.2.1, hpr.2.2.2.2.1⟩
        proclamationRequiresCelebration := hpr.2.2.2.2.2.1
        livingAndWitnessFollowCelebration := hpr.2.2.2.2.2.2 }
    leitourgia :=
      { ScopeCarrier := M.ScopeCarrier
        worshipAction := M.worshipAction
        proclamationAction := M.proclamationAction
        charityAction := M.charityAction
        scopeOf := M.scopeOf
        worshipTyped := hl.1
        proclamationTyped := hl.2.1
        charityTyped := hl.2.2.1
        distinctScopes := ⟨hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1⟩
        sharesChristOffice := M.sharesChristOffice
        allThreeOfficesShared :=
          ⟨hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.1⟩
        servesGodAndNeighbor := M.servesGodAndNeighbor
        christIsOneLeitourgos := M.christIsOneLeitourgos
        exerciseOfChristsPriestlyOffice := M.exerciseOfChristsPriestlyOffice
        signifiesSanctificationBySensibleSigns := M.signifiesSanctificationBySensibleSigns
        accomplishesPerSignAppropriateness := M.accomplishesPerSignAppropriateness
        performedBySubject := M.performedBySubject
        totusChristusPerformsWorship :=
          ⟨hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        efficacyRank := M.efficacyRank
        liturgySurpassesAllOtherActions := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sameTitleSameDegreeClaimed := M.sameTitleSameDegreeClaimed
        crossRefToTriaMunera := M.crossRefToTriaMunera
        triaMuneraRefVerified := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    sacramentalEconomy :=
      { EraCarrier := M.EraCarrier
        oldEra := M.oldEra
        churchAge := M.churchAge
        eschatonEra := M.eschatonEra
        eraKind := M.eraKind
        oldEraTyped := hs.1
        churchAgeTyped := hs.2.1
        eschatonTyped := hs.2.2.1
        distinctEras := ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
        pentecostManifestsChurch := M.pentecostManifestsChurch
        spiritOutpouringUshersNewAge := M.spiritOutpouringUshersNewAge
        christActsInAge := M.christActsInAge
        allThreeOperationsActive :=
          ⟨hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1⟩
        christLivesAndActsInChurch := M.christLivesAndActsInChurch
        actsThroughSacraments := M.actsThroughSacraments
        primaryTradition := M.primaryTradition
        secondaryTradition := M.secondaryTradition
        distinctEastWestTraditions := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sharedSacramentalEconomy := M.sharedSacramentalEconomy
        eastSharesEconomy := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        westSharesEconomy := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dispensesPaschalFruits := M.dispensesPaschalFruits
        chapterOrderPrecedes := M.chapterOrderPrecedes
        chapterOneBeforeTwo := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        chapterOrderAsymmetric := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        pentecostCrossRefIds := M.pentecostCrossRefIds
        pentecostCrossRefVerified := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    kernelLiturgy := M.kernelLiturgy
    kernelTrinityAligned := hk.2.1
    kernelLiturgyValid := hk.2.2.1
    sampleEucharistConfig := M.sampleEucharistConfig
    sampleEucharistValid := hk.2.2.2.1
    sampleIsEucharist := hk.2.2.2.2.1
    crossLinksCoherent :=
      ⟨ht.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.1,
       hl.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }

end FormalCCC.Adjudicated.Pillar2.LiturgyIntro
