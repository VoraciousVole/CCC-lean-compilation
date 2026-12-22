import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher
import FormalCCC.ImplicitPremises.Pillar3.ChurchMotherAndTeacher

/-!
Adjudicated canonical formalization of Tier 2 Cluster
`P3_15_ChurchMotherAndTeacher` (`CCC 2030..2051`, independently audited from
`FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher`, `inBriefBlock_59` / `B59`):
- Covers all `22 / 22` paragraphs (`2030..2046` body + `2047..2051` *In Brief*;
  `2 R1_ONTOLOGY`, `4 R2_SACRAMENTAL`, `12 R3_DEONTIC`, `4 R4_PASTORAL`).
- Anchors all four `R4_PASTORAL` paragraphs (`2030, 2033, 2038, 2046`) via
  `Kernel.PastoralAnchor` (with `LiturgicalPrayerAnchor` on `2030` and `2038`
  backed by `SCRIPTURE` footnotes, `2046` backed by its `LITURGICAL` footnote,
  and `2033` with no footnote) with zero vacuous `True` theorems.
- Key independent adjudication upgrades (`DIV-P3-1501 .. DIV-P3-1505`):
  1. Separates unconstrained `CanonicalChurchMotherAndTeacherModel : Type 1`
     from frozen `CanonicalChurchMotherAndTeacherBody : Prop` so Stage 3 mutant
     refutations admit explicit counterfeit `M_heretic` models without `Body`.
  2. Promotes `BlindA`'s inline `hReasonBridge` and `hPastorsBridge` plus the
     unflagged cross-register `2033 (R4_PASTORAL) -> 2049 (R3_DEONTIC)`
     promotion into cataloged `IP-2240 .. IP-2242` with constructive
     non-redundancy countermodels.
  3. Verifies all `22` `secondaryRegisters` and all `14` non-empty
     `marginCrossRefs` lists against `FormalCCC/Structure/Pillar3.lean`.
  4. Exposes `Ω₀`-compatible singleton fields (`ecclesial`, `lawHierarchy`,
     `moralPreceptPolarity`, `beatitudeTeleology`, `virtueHabit`, `grace`,
     `life`, `liturgicalEconomy`, `eucharisticPresence`, `penanceActConfig`,
     `trinity`, `creator`, `creature`), `Person`, `Act`, `toKernelAct`, and
     decoupled person predicates for exact `= rfl` alignment in Stage 3.
  5. Proves lossless projection `canonical_to_blindA_article` into
     `FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ChurchMotherAndTeacherArticle`.
-/

namespace FormalCCC.Adjudicated.Pillar3.ChurchMotherAndTeacher

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.ChurchMotherAndTeacher

/-! ## Section 0: Re-Exported Unified Taxonomies (`BlindA`) -/

abbrev ChurchPreceptKind := FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ChurchPreceptKind
abbrev allFivePrecepts := FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.allFivePrecepts
abbrev MagisterialExerciseMode :=
  FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.MagisterialExerciseMode
abbrev NormOriginKind := FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.NormOriginKind
abbrev MoralCollaborationRole :=
  FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.MoralCollaborationRole
abbrev EcclesialCommunityKind :=
  FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.EcclesialCommunityKind
abbrev DoctrinalElementKind :=
  FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.DoctrinalElementKind

/-! ## Section 1: Block `B59` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Verified cluster descriptor for `P3_15_ChurchMotherAndTeacher` (`CCC 2030..2051`).
-/
def adjClusterRef_P3_15 : ClusterRef :=
  { clusterId := "P3_15_ChurchMotherAndTeacher"
    pillar := 3
    startId := 2030
    endId := 2051
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Ordered slice of all `22` structural nodes (`CCC 2030..2051`) across
`p3Chunk06[39..49]` and `p3Chunk07[0..10]`.
-/
def adjChurchMotherNodes : List ParagraphNode :=
  p3Chunk06.drop 39 ++ p3Chunk07.take 11

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=2032 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2044 span=0..428 register=R3_DEONTIC
@provenance ccc_id=2045 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
@provenance ccc_id=2048 span=0..108 register=R3_DEONTIC
@provenance ccc_id=2049 span=0..207 register=R3_DEONTIC
@provenance ccc_id=2050 span=0..252 register=R3_DEONTIC
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Full structural verification of `inBriefBlock_59` (`B59`), exact `22`-node IDs,
primary register counts (`2 R1, 4 R2, 12 R3, 4 R4`), all `22`
`secondaryRegisters`, and all `14` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B59_aligned :
    adjClusterRef_P3_15.isValid = true ∧
    inBriefBlock_59.blockId = "B59" ∧
    inBriefBlock_59.pillar = 3 ∧
    blockValid inBriefBlock_59 = true ∧
    inBriefBlock_59.isCrossArticle = false ∧
    inBriefBlock_59.bodyIds = List.range' 2030 17 ∧
    inBriefBlock_59.inBriefIds = List.range' 2047 5 ∧
    adjChurchMotherNodes.length = 22 ∧
    adjChurchMotherNodes.map (·.cccId) = List.range' 2030 22 ∧
    adjChurchMotherNodes.all nodeValid = true ∧
    adjChurchMotherNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjChurchMotherNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 4 ∧
    adjChurchMotherNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 12 ∧
    adjChurchMotherNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 ∧
    (p3Chunk06[39]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    (p3Chunk06[40]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[41]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[42]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[43]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk06[44]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[45]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk06[46]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[47]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[48]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[49]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk07[0]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk07[1]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk07[2]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk07[3]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk07[4]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk07[5]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk07[6]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk07[7]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk07[8]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk07[9]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk07[10]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[39]'(by decide)).marginCrossRefs = [1172, 828] ∧
    (p3Chunk06[40]'(by decide)).marginCrossRefs = [1368] ∧
    (p3Chunk06[41]'(by decide)).marginCrossRefs = [2246, 2420, 85, 86, 87, 888, 889, 890, 891, 892] ∧
    (p3Chunk06[42]'(by decide)).marginCrossRefs = [84] ∧
    (p3Chunk06[45]'(by decide)).marginCrossRefs = [1960] ∧
    (p3Chunk06[46]'(by decide)).marginCrossRefs = [2041] ∧
    (p3Chunk06[47]'(by decide)).marginCrossRefs = [2442] ∧
    (p3Chunk06[48]'(by decide)).marginCrossRefs = [1783] ∧
    (p3Chunk06[49]'(by decide)).marginCrossRefs = [167] ∧
    (p3Chunk07[1]'(by decide)).marginCrossRefs = [1389, 1457, 2180] ∧
    (p3Chunk07[2]'(by decide)).marginCrossRefs = [1351, 1387, 1438, 2177] ∧
    (p3Chunk07[3]'(by decide)).marginCrossRefs = [852, 905] ∧
    (p3Chunk07[4]'(by decide)).marginCrossRefs = [753, 828] ∧
    (p3Chunk07[5]'(by decide)).marginCrossRefs = [2819, 671] := by
  exact ⟨by decide, rfl, rfl, inBriefBlock_59_valid, rfl, rfl, rfl,
    rfl, rfl, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=2030 span=0..626 register=R4_PASTORAL -/
def adjNode2030 : ParagraphNode := p3Chunk06[39]'(by decide)

/-- @provenance ccc_id=2033 span=0..630 register=R4_PASTORAL -/
def adjNode2033 : ParagraphNode := p3Chunk06[42]'(by decide)

/-- @provenance ccc_id=2038 span=0..504 register=R4_PASTORAL -/
def adjNode2038 : ParagraphNode := p3Chunk06[47]'(by decide)

/-- @provenance ccc_id=2046 span=0..263 register=R4_PASTORAL -/
def adjNode2046 : ParagraphNode := p3Chunk07[5]'(by decide)

/-- @provenance ccc_id=2030 span=0..626 register=R4_PASTORAL -/
def adjPastoralAnchor_2030 : PastoralAnchor :=
  { node := adjNode2030
    span := { cccId := 2030, spanStart := 0, spanEnd := 626, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2030 span=0..626 register=R4_PASTORAL -/
def adjScripturalAnchor_2030 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_2030
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=2033 span=0..630 register=R4_PASTORAL -/
def adjPastoralAnchor_2033 : PastoralAnchor :=
  { node := adjNode2033
    span := { cccId := 2033, spanStart := 0, spanEnd := 630, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2038 span=0..504 register=R4_PASTORAL -/
def adjPastoralAnchor_2038 : PastoralAnchor :=
  { node := adjNode2038
    span := { cccId := 2038, spanStart := 0, spanEnd := 504, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2038 span=0..504 register=R4_PASTORAL -/
def adjScripturalAnchor_2038 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_2038
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=2046 span=0..263 register=R4_PASTORAL -/
def adjPastoralAnchor_2046 : PastoralAnchor :=
  { node := adjNode2046
    span := { cccId := 2046, spanStart := 0, spanEnd := 263, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2046 span=0..263 register=R4_PASTORAL -/
def adjLiturgicalAnchor_2046 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_2046
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
All four `R4_PASTORAL` anchors are pairwise distinct verified nodes with valid
span bounds and accurate footnote source metadata (`2030`/`2038` scriptural,
`2046` liturgical, `2033` no footnote).
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_2030.node.cccId = 2030 ∧
    adjPastoralAnchor_2033.node.cccId = 2033 ∧
    adjPastoralAnchor_2038.node.cccId = 2038 ∧
    adjPastoralAnchor_2046.node.cccId = 2046 ∧
    adjPastoralAnchor_2030.node.cccId ≠ adjPastoralAnchor_2033.node.cccId ∧
    adjPastoralAnchor_2033.node.cccId ≠ adjPastoralAnchor_2038.node.cccId ∧
    adjPastoralAnchor_2038.node.cccId ≠ adjPastoralAnchor_2046.node.cccId ∧
    adjPastoralAnchor_2030.span.spanEnd = 626 ∧
    adjPastoralAnchor_2033.span.spanEnd = 630 ∧
    adjPastoralAnchor_2038.span.spanEnd = 504 ∧
    adjPastoralAnchor_2046.span.spanEnd = 263 ∧
    adjPastoralAnchor_2030.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2033.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2038.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2046.node.primaryRegister = .R4_PASTORAL ∧
    adjScripturalAnchor_2030.disposesToOpenReception = true ∧
    adjScripturalAnchor_2038.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_2046.disposesToOpenReception = true ∧
    adjPastoralAnchor_2033.node.footnotes = [] := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=2032 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2044 span=0..428 register=R3_DEONTIC
@provenance ccc_id=2045 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Unconstrained canonical carrier model for `P3_15_ChurchMotherAndTeacher`.
Contains NO doctrinal proof obligations so Stage 3 mutant refutations can
instantiate explicit counterfeit `M_heretic` models without
`CanonicalChurchMotherAndTeacherBody`. Singletons and carriers align with `Ω₀`
by `= rfl`, and `personIsBaptized` is decoupled from `personHasSanctifyingGrace`.
-/
structure CanonicalChurchMotherAndTeacherModel : Type 1 where
  -- Shared `Ω₀` singletons (`= rfl` projection in Stage 3)
  ecclesial : EcclesialCommunion
  lawHierarchy : LawHierarchy
  moralPreceptPolarity : MoralPreceptPolarity
  beatitudeTeleology : BeatitudeTeleology
  virtueHabit : VirtueHabit
  grace : GraceGift
  life : SupernaturalLife
  liturgicalEconomy : LiturgicalEconomy
  eucharisticPresence : EucharisticPresence
  penanceActConfig : PenanceActConfig
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  -- Shared `Ω₀` carriers & decoupled person/act predicates
  Person : Type
  pastorExemplar : Person
  faithfulExemplar : Person
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personInFullCommunion : Person → Prop
  personBoundByPrecepts : Person → Prop
  Act : Type
  exemplarAct : Act
  toKernelAct : Act → MoralAct
  -- Verified `R4_PASTORAL` anchors (`2030, 2033, 2038, 2046`)
  vocationAnchor : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.EcclesialVocationAnchor
  catecheticalAnchor : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.CatecheticalTransmissionAnchor
  collaborationAnchor : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.CollaborativeMoralAnchor
  kingdomAnchor : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.KingdomTemporalAnchor
  -- Unconstrained Magisterial infallibility carrier (`CCC 2035`)
  DoctrinalElement : Type
  coreRevelationElement : DoctrinalElement
  necessaryMoralElement : DoctrinalElement
  mutableDisciplinaryElement : DoctrinalElement
  inDepositOfRevelation : DoctrinalElement → Prop
  requiredToPreserveExpoundOrObserveFaith : DoctrinalElement → Prop
  coveredByInfallibility : DoctrinalElement → Prop
  supremeParticipationInChristAuthority : Bool
  -- Unconstrained precept origin and sacrament discriminants (`CCC 2037, 2041..2043`)
  preceptNormOrigin : NormOriginKind
  preceptList : List ChurchPreceptKind
  eucharistKind : SacramentKind
  penanceKind : SacramentKind
  normOriginRef : NormOriginKind → Bool
  -- Unconstrained `BlindA` sub-record flags (locked in `Body`)
  spiritualWorshipLifeFlag : Bool
  offersLivingSacrificeFlag : Bool
  communionWithEucharisticFlag : Bool
  liturgyUnitesFlag : Bool
  enlightensNourishesFlag : Bool
  sourceAndSummitFlag : Bool
  socialMandate : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.MagisterialSocialMandate
  popeAndBishopsAuthorityFlag : Bool
  preachFaithBelievedPracticedFlag : Bool
  ordinaryUniversalCommunionFlag : Bool
  teachesTruthFlag : Bool
  teachesCharityFlag : Bool
  teachesBeatitudeFlag : Bool
  extendsToSpecificNaturalLawFlag : Bool
  observanceDemandedByCreatorFlag : Bool
  observanceNecessarySalvationFlag : Bool
  exercisesPropheticOfficeFlag : Bool
  proclaimsHumanTruthFlag : Bool
  godLawTaughtFlag : Bool
  rightToInstructionFlag : Bool
  preceptsPurifyJudgmentFlag : Bool
  dutyToObserveDecreesFlag : Bool
  disciplinaryDocilityFlag : Bool
  ministriesFraternalFlag : Bool
  conscienceAvoidsIndividualismFlag : Bool
  conscienceCommonGoodFlag : Bool
  accountsForMoralLawFlag : Bool
  accountsForMagisteriumFlag : Bool
  conscienceNotOpposedFlag : Bool
  reasonNotOpposedFlag : Bool
  baptismalGraceBegetsFlag : Bool
  filialSpiritFlowersFlag : Bool
  motherlyMercyPrevailsFlag : Bool
  mercyInReconciliationFlag : Bool
  dailyLiturgicalNourishmentFlag : Bool
  preceptsLiturgicalContextFlag : Bool
  decreedByPastorsFlag : Bool
  guaranteesMinimumFlag : Bool
  supportsGrowthInLoveFlag : Bool
  sundayMassFlag : Bool
  restFromWorksFlag : Bool
  commemoratesResurrectionFlag : Bool
  confessYearlyFlag : Bool
  penancePreparesFlag : Bool
  easterEucharistFlag : Bool
  paschalOriginCenterFlag : Bool
  lastTwoPrecepts : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.AsceticAndSupportPrecepts
  baptizedWitness : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.BaptizedWitnessMission
  buildingUpBody : FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.BuildingUpBodyOfChrist
  -- Unconstrained `B59` extension predicates (NOT locked in `Body`; reached via `IP-2240 .. IP-2242`)
  naturalLawIncludesRationalMoralQuestions : Prop
  pastorsMagisteriumSharesInfallibility : Prop
  decalogueCatechesisDeonticSummary : Prop

/-! ## Section 3: Frozen Canonical Body (`CCC 2030..2046`) -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=2032 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2044 span=0..428 register=R3_DEONTIC
@provenance ccc_id=2045 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Frozen canonical Body specification for `P3_15_ChurchMotherAndTeacher`.
None of the three `B59` extension predicates are constrained here; every
`IP-2240 .. IP-2242` premise remains strictly non-redundant.
-/
structure CanonicalChurchMotherAndTeacherBody
    (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  -- Shared `Ω₀` singleton canonicality
  ecclesialCanonical : M.ecclesial.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  preceptPolarityCanonical : M.moralPreceptPolarity.isCanonical = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  virtueCanonical : M.virtueHabit.isCanonical = true
  liturgicalCanonical : M.liturgicalEconomy.isCanonical = true
  eucharistValid : M.eucharisticPresence.isValidConsecration = true
  penanceValid : M.penanceActConfig.isValidAbsolution = true
  -- Non-degenerate subject domain
  distinctPersons : M.pastorExemplar ≠ M.faithfulExemplar
  faithfulBaptized : M.personIsBaptized M.faithfulExemplar
  faithfulInCommunion : M.personInFullCommunion M.faithfulExemplar
  faithfulBoundByPrecepts : M.personBoundByPrecepts M.faithfulExemplar
  -- Verified `R4_PASTORAL` anchor bindings & canonicality
  vocationMatches2030 : M.vocationAnchor.sourceAnchor.anchor.node.cccId = 2030
  catechesisMatches2033 : M.catecheticalAnchor.anchor.node.cccId = 2033
  collaborationMatches2038 : M.collaborationAnchor.sourceAnchor.anchor.node.cccId = 2038
  kingdomMatches2046 : M.kingdomAnchor.sourceAnchor.anchor.node.cccId = 2046
  vocationCanonical : M.vocationAnchor.isCanonical = true
  catecheticalCanonical : M.catecheticalAnchor.isCanonical = true
  collaborationCanonical : M.collaborationAnchor.isCanonical = true
  kingdomCanonical : M.kingdomAnchor.isCanonical = true
  -- Infallibility invariants (`CCC 2035`)
  elementsDistinct :
    M.coreRevelationElement ≠ M.necessaryMoralElement ∧
    M.necessaryMoralElement ≠ M.mutableDisciplinaryElement ∧
    M.coreRevelationElement ≠ M.mutableDisciplinaryElement
  coreInDeposit : M.inDepositOfRevelation M.coreRevelationElement
  moralRequiredForFaith : M.requiredToPreserveExpoundOrObserveFaith M.necessaryMoralElement
  disciplineNotInDeposit : ¬ M.inDepositOfRevelation M.mutableDisciplinaryElement
  disciplineNotRequired : ¬ M.requiredToPreserveExpoundOrObserveFaith M.mutableDisciplinaryElement
  infallibilityMatchesDepositAndNecessity :
    ∀ d, M.coveredByInfallibility d ↔
      M.inDepositOfRevelation d ∨ M.requiredToPreserveExpoundOrObserveFaith d
  supremeParticipationTrue : M.supremeParticipationInChristAuthority = true
  -- Precepts and norm origin invariants (`CCC 2037, 2041..2043`)
  isPositivePastoralLaw : M.preceptNormOrigin = .ecclesialPositiveLaw
  coversAllFive : M.preceptList = allFivePrecepts
  eucharistIsCorrect : M.eucharistKind = .eucharist
  penanceIsCorrect : M.penanceKind = .penance
  distinguishesDivineFromDisciplinary :
    M.normOriginRef .divineRevealedLaw = true ∧
    M.normOriginRef .naturalMoralLaw = true ∧
    M.normOriginRef .ecclesialPositiveLaw = false
  -- Body boolean flag checks (`2031..2045`)
  spiritualWorshipFlags :
    M.spiritualWorshipLifeFlag = true ∧
    M.offersLivingSacrificeFlag = true ∧
    M.communionWithEucharisticFlag = true ∧
    M.liturgyUnitesFlag = true ∧
    M.enlightensNourishesFlag = true ∧
    M.sourceAndSummitFlag = true
  socialMandateCanonical : M.socialMandate.isCanonical = true
  authenticTeachersFlags :
    M.popeAndBishopsAuthorityFlag = true ∧
    M.preachFaithBelievedPracticedFlag = true ∧
    M.ordinaryUniversalCommunionFlag = true ∧
    M.teachesTruthFlag = true ∧
    M.teachesCharityFlag = true ∧
    M.teachesBeatitudeFlag = true
  naturalLawFlags :
    M.extendsToSpecificNaturalLawFlag = true ∧
    M.observanceDemandedByCreatorFlag = true ∧
    M.observanceNecessarySalvationFlag = true ∧
    M.exercisesPropheticOfficeFlag = true ∧
    M.proclaimsHumanTruthFlag = true
  rightsAndDutiesFlags :
    M.godLawTaughtFlag = true ∧
    M.rightToInstructionFlag = true ∧
    M.preceptsPurifyJudgmentFlag = true ∧
    M.dutyToObserveDecreesFlag = true ∧
    M.disciplinaryDocilityFlag = true
  conscienceFlags :
    M.ministriesFraternalFlag = true ∧
    M.conscienceAvoidsIndividualismFlag = true ∧
    M.conscienceCommonGoodFlag = true ∧
    M.accountsForMoralLawFlag = true ∧
    M.accountsForMagisteriumFlag = true ∧
    M.conscienceNotOpposedFlag = true ∧
    M.reasonNotOpposedFlag = true
  filialLifeFlags :
    M.baptismalGraceBegetsFlag = true ∧
    M.filialSpiritFlowersFlag = true ∧
    M.motherlyMercyPrevailsFlag = true ∧
    M.mercyInReconciliationFlag = true ∧
    M.dailyLiturgicalNourishmentFlag = true
  preceptsGeneralFlags :
    M.preceptsLiturgicalContextFlag = true ∧
    M.decreedByPastorsFlag = true ∧
    M.guaranteesMinimumFlag = true ∧
    M.supportsGrowthInLoveFlag = true
  firstThreePreceptsFlags :
    M.sundayMassFlag = true ∧
    M.restFromWorksFlag = true ∧
    M.commemoratesResurrectionFlag = true ∧
    M.confessYearlyFlag = true ∧
    M.penancePreparesFlag = true ∧
    M.easterEucharistFlag = true ∧
    M.paschalOriginCenterFlag = true
  lastTwoPreceptsCanonical : M.lastTwoPrecepts.isCanonical = true
  baptizedWitnessCanonical : M.baptizedWitness.isCanonical = true
  buildingUpBodyCanonical : M.buildingUpBody.isCanonical = true

/-! ## Section 4: Adjudicated Doctrinal Synthesis Theorems -/

/--
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
Infallibility covers core Revelation and necessary moral doctrine while
excluding merely contingent disciplinary determinations.
-/
theorem adjudicated_infallibility_covers_moral_excludes_discipline
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    M.coveredByInfallibility M.coreRevelationElement ∧
    M.coveredByInfallibility M.necessaryMoralElement ∧
    ¬ M.coveredByInfallibility M.mutableDisciplinaryElement := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hBody.infallibilityMatchesDepositAndNecessity _).mpr (Or.inl hBody.coreInDeposit)
  · exact (hBody.infallibilityMatchesDepositAndNecessity _).mpr (Or.inr hBody.moralRequiredForFaith)
  · intro hcov
    rcases (hBody.infallibilityMatchesDepositAndNecessity _).mp hcov with h1 | h2
    · exact hBody.disciplineNotInDeposit h1
    · exact hBody.disciplineNotRequired h2

/--
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
Coherence of Petrine/episcopal communion, infallibility scope, and distinct
natural vs. new moral law strata.
-/
theorem adjudicated_magisterium_coherence
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
    M.coveredByInfallibility M.necessaryMoralElement ∧
    ¬ M.coveredByInfallibility M.mutableDisciplinaryElement ∧
    M.lawHierarchy.naturalLaw ≠ M.lawHierarchy.newLaw := by
  have hSub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hInf := adjudicated_infallibility_covers_moral_excludes_discipline M hBody
  exact ⟨hSub.2.2.2, hInf.2.1, hInf.2.2, M.lawHierarchy.naturalNeNew⟩

/--
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
Positive ecclesial precepts stay distinct from natural/divine law, cover all
five canonical precepts, and command repeatable non-character sacraments.
-/
theorem adjudicated_precepts_and_sacraments_coherence
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    M.preceptNormOrigin ≠ .naturalMoralLaw ∧
    M.preceptNormOrigin ≠ .divineRevealedLaw ∧
    M.preceptList.length = 5 ∧
    M.eucharistKind.isRepeatable = true ∧
    M.penanceKind.isRepeatable = true ∧
    M.eucharistKind.hasCharacter = false ∧
    M.penanceKind.hasCharacter = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBody.isPositivePastoralLaw]; intro h; cases h
  · rw [hBody.isPositivePastoralLaw]; intro h; cases h
  · rw [hBody.coversAllFive]; rfl
  · rw [hBody.eucharistIsCorrect]; rfl
  · rw [hBody.penanceIsCorrect]; rfl
  · rw [hBody.eucharistIsCorrect]; rfl
  · rw [hBody.penanceIsCorrect]; rfl

/--
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
Moral precept polarity blocks proportionalist excuses for any deliberate
intrinsically disordered act mapped through `M.toKernelAct`.
-/
theorem adjudicated_conscience_blocks_proportionalism
    (M : CanonicalChurchMotherAndTeacherModel)
    (a : M.Act)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hdis : (M.toKernelAct a).object.isIntrinsicallyDisordered = true) :
    M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    (M.toKernelAct a).evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism M.moralPreceptPolarity (M.toKernelAct a) hdelib hdis

/-! ## Section 5: Frozen *In Brief* Block `B59` Signatures & Entailments (`CCC 2047..2051`) -/

/-- @provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL -/
structure InBrief2047 (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  moralLifeIsSpiritualWorship : M.spiritualWorshipLifeFlag = true
  nourishedByLiturgy : M.liturgyUnitesFlag = true
  nourishedBySacraments : M.enlightensNourishesFlag = true

/-- @provenance ccc_id=2048 span=0..108 register=R3_DEONTIC -/
structure InBrief2048 (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  concernsMoralChristianLife : M.supportsGrowthInLoveFlag = true
  unitedAndNourishedByLiturgy : M.preceptsLiturgicalContextFlag = true

/-- @provenance ccc_id=2049 span=0..207 register=R3_DEONTIC -/
structure InBrief2049_Core (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  anchorId : M.catecheticalAnchor.anchor.node.cccId = 2033
  ordinaryCatechesis : M.catecheticalAnchor.exercisedInCatechesisAndPreaching = true
  decalogueValidForAll : M.catecheticalAnchor.decaloguePrinciplesValidForAllHumans = true

/-- @provenance ccc_id=2049 span=0..207 register=R3_DEONTIC -/
structure InBrief2049_Full (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  core : InBrief2049_Core M
  deonticSummaryValidated : M.decalogueCatechesisDeonticSummary

/-- @provenance ccc_id=2050 span=0..252 register=R3_DEONTIC -/
structure InBrief2050_Core (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  popeAndBishopsAuthenticTeachers : M.popeAndBishopsAuthorityFlag = true
  preachFaithBelievedAndApplied : M.preachFaithBelievedPracticedFlag = true
  naturalLawQuestions : M.extendsToSpecificNaturalLawFlag = true

/-- @provenance ccc_id=2050 span=0..252 register=R3_DEONTIC -/
structure InBrief2050_Full (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  core : InBrief2050_Core M
  rationalMoralQuestions : M.naturalLawIncludesRationalMoralQuestions

/-- @provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY -/
structure InBrief2051_Core (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  coversCoreRevelation : M.coveredByInfallibility M.coreRevelationElement
  coversNecessaryMorals : M.coveredByInfallibility M.necessaryMoralElement
  excludesContingentDiscipline : ¬ M.coveredByInfallibility M.mutableDisciplinaryElement

/-- @provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY -/
structure InBrief2051_Full (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  core : InBrief2051_Core M
  pastorsMagisteriumInfallible : M.pastorsMagisteriumSharesInfallibility

/-- Complete *In Brief* block `B59` predicate bundle (`CCC 2047..2051`). -/
structure ChurchMotherAndTeacherInBriefPredicates
    (M : CanonicalChurchMotherAndTeacherModel) : Prop where
  ib2047 : InBrief2047 M
  ib2048 : InBrief2048 M
  ib2049 : InBrief2049_Full M
  ib2050 : InBrief2050_Full M
  ib2051 : InBrief2051_Full M

-- Direct entailments (zero extra bridges)

/-- @provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL -/
theorem body_directly_entails_inBrief2047
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    InBrief2047 M :=
  ⟨hBody.spiritualWorshipFlags.1, hBody.spiritualWorshipFlags.2.2.2.1,
   hBody.spiritualWorshipFlags.2.2.2.2.1⟩

/-- @provenance ccc_id=2048 span=0..108 register=R3_DEONTIC -/
theorem body_directly_entails_inBrief2048
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    InBrief2048 M :=
  ⟨hBody.preceptsGeneralFlags.2.2.2, hBody.preceptsGeneralFlags.1⟩

/-- @provenance ccc_id=2049 span=0..207 register=R3_DEONTIC -/
theorem body_directly_entails_inBrief2049_core
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    InBrief2049_Core M := by
  have hc := hBody.catecheticalCanonical
  simp only [FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.CatecheticalTransmissionAnchor.isCanonical,
    Bool.and_eq_true] at hc
  exact ⟨hBody.catechesisMatches2033, hc.1.1.1.1.1.1, hc.2⟩

/-- @provenance ccc_id=2050 span=0..252 register=R3_DEONTIC -/
theorem body_directly_entails_inBrief2050_core
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    InBrief2050_Core M :=
  ⟨hBody.authenticTeachersFlags.1, hBody.authenticTeachersFlags.2.1, hBody.naturalLawFlags.1⟩

/-- @provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2051_core
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    InBrief2051_Core M :=
  let h := adjudicated_infallibility_covers_moral_excludes_discipline M hBody
  ⟨h.1, h.2.1, h.2.2⟩

-- Bridged entailments (consuming explicit `IP-2240 .. IP-2242` hypotheses)

/-- @provenance ccc_id=2049 span=0..207 register=R3_DEONTIC -/
theorem body_entails_inBrief2049
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M)
    (ip2242 : IP2242_CatecheticalPastoralToDeonticBridge
      M.catecheticalAnchor.anchor
      (M.catecheticalAnchor.exercisedInCatechesisAndPreaching = true)
      (M.catecheticalAnchor.decaloguePrinciplesValidForAllHumans = true)
      M.decalogueCatechesisDeonticSummary) :
    InBrief2049_Full M := by
  have hc := body_directly_entails_inBrief2049_core M hBody
  exact ⟨hc, ip2242.promotePastoralCatechesisToDeonticSummary
    hc.anchorId hc.ordinaryCatechesis hc.decalogueValidForAll⟩

/-- @provenance ccc_id=2050 span=0..252 register=R3_DEONTIC -/
theorem body_entails_inBrief2050
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M)
    (ip2240 : IP2240_NaturalLawIncludesReasonBridge
      (M.extendsToSpecificNaturalLawFlag = true)
      (M.reasonNotOpposedFlag = true)
      M.naturalLawIncludesRationalMoralQuestions) :
    InBrief2050_Full M := by
  have hc := body_directly_entails_inBrief2050_core M hBody
  exact ⟨hc, ip2240.naturalLawAndHarmonyExtendToReason
    hc.naturalLawQuestions hBody.conscienceFlags.2.2.2.2.2.2⟩

/-- @provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2051
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M)
    (ip2241 : IP2241_PastorsMagisteriumInfallibilityBridge
      (M.supremeParticipationInChristAuthority = true)
      (M.popeAndBishopsAuthorityFlag = true)
      M.pastorsMagisteriumSharesInfallibility) :
    InBrief2051_Full M := by
  have hc := body_directly_entails_inBrief2051_core M hBody
  exact ⟨hc, ip2241.identifyMagisteriumWithPastors
    hBody.supremeParticipationTrue hBody.authenticTeachersFlags.1⟩

/--
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Complete *In Brief* block `B59` entailment consuming all three cataloged
bridge premises `IP-2240 .. IP-2242`.
-/
theorem body_entails_church_mother_inBrief
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M)
    (ip2240 : IP2240_NaturalLawIncludesReasonBridge
      (M.extendsToSpecificNaturalLawFlag = true)
      (M.reasonNotOpposedFlag = true)
      M.naturalLawIncludesRationalMoralQuestions)
    (ip2241 : IP2241_PastorsMagisteriumInfallibilityBridge
      (M.supremeParticipationInChristAuthority = true)
      (M.popeAndBishopsAuthorityFlag = true)
      M.pastorsMagisteriumSharesInfallibility)
    (ip2242 : IP2242_CatecheticalPastoralToDeonticBridge
      M.catecheticalAnchor.anchor
      (M.catecheticalAnchor.exercisedInCatechesisAndPreaching = true)
      (M.catecheticalAnchor.decaloguePrinciplesValidForAllHumans = true)
      M.decalogueCatechesisDeonticSummary) :
    ChurchMotherAndTeacherInBriefPredicates M :=
  ⟨body_directly_entails_inBrief2047 M hBody,
   body_directly_entails_inBrief2048 M hBody,
   body_entails_inBrief2049 M hBody ip2242,
   body_entails_inBrief2050 M hBody ip2240,
   body_entails_inBrief2051 M hBody ip2241⟩

/-! ## Section 6: Lossless Projection into `BlindA` -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Lossless projection from the adjudicated canonical model and body into
`FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ChurchMotherAndTeacherArticle`.
-/
def canonical_to_blindA_article
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ChurchMotherAndTeacherArticle :=
  { vocationAnchor := M.vocationAnchor
    vocationMatches2030 := hBody.vocationMatches2030
    spiritualWorship :=
      { liturgy := M.liturgicalEconomy
        eucharist := M.eucharisticPresence
        moralLifeIsSpiritualWorship := M.spiritualWorshipLifeFlag
        offersLivingSacrificeInChristBody := M.offersLivingSacrificeFlag
        communionWithEucharisticOffering := M.communionWithEucharisticFlag
        liturgyUnitesPrayerTeachingGrace := M.liturgyUnitesFlag
        enlightensAndNourishesChristianActivity := M.enlightensNourishesFlag
        sourceAndSummitInEucharisticSacrifice := M.sourceAndSummitFlag }
    socialMandate := M.socialMandate
    catecheticalAnchor := M.catecheticalAnchor
    catechesisMatches2033 := hBody.catechesisMatches2033
    authenticTeachers :=
      { ecclesial := M.ecclesial
        popeAndBishopsEndowedWithChristAuthority := M.popeAndBishopsAuthorityFlag
        preachFaithToBeBelievedAndPracticed := M.preachFaithBelievedPracticedFlag
        ordinaryUniversalRequiresCommunionWithPope := M.ordinaryUniversalCommunionFlag
        teachesTruthToBelieve := M.teachesTruthFlag
        teachesCharityToPractice := M.teachesCharityFlag
        teachesBeatitudeToHopeFor := M.teachesBeatitudeFlag }
    infallibility :=
      { DoctrinalElement := M.DoctrinalElement
        coreRevelationElement := M.coreRevelationElement
        necessaryMoralElement := M.necessaryMoralElement
        mutableDisciplinaryElement := M.mutableDisciplinaryElement
        elementsDistinct := hBody.elementsDistinct
        inDepositOfRevelation := M.inDepositOfRevelation
        requiredToPreserveExpoundOrObserveFaith := M.requiredToPreserveExpoundOrObserveFaith
        coveredByInfallibility := M.coveredByInfallibility
        supremeParticipationInChristAuthority := M.supremeParticipationInChristAuthority
        coreInDeposit := hBody.coreInDeposit
        moralRequiredForFaith := hBody.moralRequiredForFaith
        disciplineNotInDeposit := hBody.disciplineNotInDeposit
        disciplineNotRequired := hBody.disciplineNotRequired
        infallibilityMatchesDepositAndNecessity := hBody.infallibilityMatchesDepositAndNecessity }
    naturalLawMagisterium :=
      { lawHierarchy := M.lawHierarchy
        extendsToSpecificNaturalLawPrecepts := M.extendsToSpecificNaturalLawFlag
        observanceDemandedByCreator := M.observanceDemandedByCreatorFlag
        observanceNecessaryForSalvation := M.observanceNecessarySalvationFlag
        exercisesPropheticOffice := M.exercisesPropheticOfficeFlag
        proclaimsHumanTruthAndVocationBeforeGod := M.proclaimsHumanTruthFlag }
    rightsAndDuties :=
      { godLawTaughtAsWayOfLifeAndTruth := M.godLawTaughtFlag
        rightToInstructionInSavingPrecepts := M.rightToInstructionFlag
        preceptsPurifyJudgmentAndWithGraceHealReason := M.preceptsPurifyJudgmentFlag
        dutyToObserveLegitimateChurchDecrees := M.dutyToObserveDecreesFlag
        disciplinaryNormsCallForDocilityInCharity := M.disciplinaryDocilityFlag
        normOriginRef := M.normOriginRef
        distinguishesDivineFromDisciplinary := hBody.distinguishesDivineFromDisciplinary }
    collaborationAnchor := M.collaborationAnchor
    collaborationMatches2038 := hBody.collaborationMatches2038
    conscienceAndMagisterium :=
      { preceptPolarity := M.moralPreceptPolarity
        ministriesInFraternalServiceInLordsName := M.ministriesFraternalFlag
        conscienceAvoidsIndividualisticConfinement := M.conscienceAvoidsIndividualismFlag
        conscienceConsidersCommonGood := M.conscienceCommonGoodFlag
        accountsForNaturalAndRevealedMoralLaw := M.accountsForMoralLawFlag
        accountsForChurchLawAndMagisterium := M.accountsForMagisteriumFlag
        conscienceNotOpposedToMoralLaw := M.conscienceNotOpposedFlag
        reasonNotOpposedToMagisterium := M.reasonNotOpposedFlag }
    filialLife :=
      { penance := M.penanceActConfig
        eucharist := M.eucharisticPresence
        baptismalGraceBegetsMembersInChrist := M.baptismalGraceBegetsFlag
        filialSpiritFlowersNormallyFromBaptism := M.filialSpiritFlowersFlag
        motherlyMercyPrevailsOverSins := M.motherlyMercyPrevailsFlag
        mercyEspeciallyActiveInReconciliation := M.mercyInReconciliationFlag
        dailyLiturgicalNourishmentWordAndEucharist := M.dailyLiturgicalNourishmentFlag }
    fivePrecepts :=
      { general :=
          { normOrigin := M.preceptNormOrigin
            isPositivePastoralLaw := hBody.isPositivePastoralLaw
            setWithinMoralLifeNourishedByLiturgy := M.preceptsLiturgicalContextFlag
            decreedByPastoralAuthorities := M.decreedByPastorsFlag
            guaranteesNecessaryMinimumPrayerEffort := M.guaranteesMinimumFlag
            supportsGrowthInLoveOfGodAndNeighbor := M.supportsGrowthInLoveFlag }
        firstThree :=
          { sundayAndHolyDaysEucharist := M.sundayMassFlag
            restFromWorksImpedingSanctification := M.restFromWorksFlag
            commemoratesResurrectionAndPrincipalFeasts := M.commemoratesResurrectionFlag
            confessSinsAtLeastYearly := M.confessYearlyFlag
            penancePreparesForEucharistAndContinuesBaptism := M.penancePreparesFlag
            receiveEucharistAtLeastInEasterSeason := M.easterEucharistFlag
            paschalFeastsAreOriginAndCenterOfLiturgy := M.paschalOriginCenterFlag
            eucharistKind := M.eucharistKind
            penanceKind := M.penanceKind
            eucharistIsCorrect := hBody.eucharistIsCorrect
            penanceIsCorrect := hBody.penanceIsCorrect }
        lastTwo := M.lastTwoPrecepts
        preceptList := M.preceptList
        coversAllFive := hBody.coversAllFive }
    baptizedWitness := M.baptizedWitness
    buildingUpBody := M.buildingUpBody
    kingdomAnchor := M.kingdomAnchor
    kingdomMatches2046 := hBody.kingdomMatches2046
    beatitudeRef := M.beatitudeTeleology
    virtueRef := M.virtueHabit }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Every canonical adjudicated instance projects to a canonical `BlindA` article.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalChurchMotherAndTeacherModel)
    (hBody : CanonicalChurchMotherAndTeacherBody M) :
    (canonical_to_blindA_article M hBody).isCanonical = true := by
  have hsw := hBody.spiritualWorshipFlags
  have hat := hBody.authenticTeachersFlags
  have hnl := hBody.naturalLawFlags
  have hrd := hBody.rightsAndDutiesFlags
  have hcm := hBody.conscienceFlags
  have hfl := hBody.filialLifeFlags
  have hpg := hBody.preceptsGeneralFlags
  have hft := hBody.firstThreePreceptsFlags
  simp only [FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ChurchMotherAndTeacherArticle.isCanonical,
    canonical_to_blindA_article,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.SpiritualWorshipProfile.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.AuthenticTeachersProfile.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.MagisterialInfallibility.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.NaturalLawMagisterium.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.FaithfulRightsAndDuties.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.ConscienceAndMagisterium.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.FilialEcclesialLife.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.FiveChurchPrecepts.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.EcclesialPreceptsGeneral.isCanonical,
    FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher.SacramentalPreceptsTriad.isCanonical,
    hBody.vocationCanonical, hBody.liturgicalCanonical, hBody.eucharistValid,
    hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2.1, hsw.2.2.2.2.1, hsw.2.2.2.2.2,
    hBody.socialMandateCanonical, hBody.catecheticalCanonical, hBody.ecclesialCanonical,
    hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2,
    hBody.supremeParticipationTrue, hBody.lawHierarchyCanonical,
    hnl.1, hnl.2.1, hnl.2.2.1, hnl.2.2.2.1, hnl.2.2.2.2,
    hrd.1, hrd.2.1, hrd.2.2.1, hrd.2.2.2.1, hrd.2.2.2.2,
    hBody.collaborationCanonical, hBody.preceptPolarityCanonical,
    hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1, hcm.2.2.2.2.2.1, hcm.2.2.2.2.2.2,
    hBody.penanceValid,
    hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2,
    hpg.1, hpg.2.1, hpg.2.2.1, hpg.2.2.2,
    hft.1, hft.2.1, hft.2.2.1, hft.2.2.2.1, hft.2.2.2.2.1, hft.2.2.2.2.2.1, hft.2.2.2.2.2.2,
    hBody.lastTwoPreceptsCanonical, hBody.coversAllFive,
    hBody.baptizedWitnessCanonical, hBody.buildingUpBodyCanonical,
    hBody.kingdomCanonical, hBody.beatitudeCanonical, hBody.virtueCanonical]
  rfl

end FormalCCC.Adjudicated.Pillar3.ChurchMotherAndTeacher
