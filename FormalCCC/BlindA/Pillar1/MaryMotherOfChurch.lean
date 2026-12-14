import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_29_MaryMotherOfChurch`
(`CCC 963..975`):
- Tier 2 cluster (`13/13` paragraphs: `8 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
  `0 R3_DEONTIC`, `5 R4_PASTORAL` [`964, 965, 967, 971, 972`]; secondary registers:
  `5 R1_ONTOLOGY` [`964, 965, 967, 971, 972`], `1 R2_SACRAMENTAL` [`971`],
  `0 R3_DEONTIC`, `5 R4_PASTORAL` [`963, 966, 968, 969, 975`]), aligned with
  `inBriefBlock_30` (`B30`: `bodyIds = 963..972`, `inBriefIds = 973..975`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `5` primary `R4_PASTORAL` nodes
  (`964, 965, 967, 971, 972`) with exhaustion proof over `maryMotherOfChurchNodes`.
- Substantive formalization of all `13/13` paragraphs via `Kernel.CreedExt`
  (`HypostaticUnion`, `EcclesialCommunion`, `OriginalSinTransmission`,
  `EschatologicalJudgment`), `Kernel.Ontology` (`TrinitarianOntology`,
  `AnalogicalPredicationSystem`), `Kernel.Core` (`SupernaturalLife`, `HumanFreedom`),
  and `Kernel.Sacramental` (liturgical feasts & participated priesthood):
  1. Maternal ecclesial titles (*Theotokos*, Mother of Christ's members, Mother of
     the Church) rooted in Christological union from Nazareth to Calvary and
     upper-room Pentecost prayer (`963..965`);
  2. Immaculate preservation privilege and bodily Assumption into heavenly glory as
     singular participation in Christ's Resurrection anticipating Christians' bodily
     resurrection (`966`);
  3. Exemplary realization (*typus*) of faith and charity (`967`), singular maternal
     cooperation in restoring supernatural grace (`968`), and uninterrupted heavenly
     intercession as Advocate, Helper, Benefactress, and Mediatrix (`969`);
  4. Subordinate participated mediation wholly reliant on Christ's unique merits and
     blocking any creaturely equality with the Incarnate Word (`970`), essential
     separation between Marian liturgical/Rosary devotion and divine Trinitarian
     adoration (`971`), and eschatological icon of the perfected Church (`972`).
- *In Brief* entailment analysis (`B30: 973..975`): direct zero-bridge entailment for
  `974` (Assumption and Resurrection anticipation), paired with direct Body cores and
  explicit unassumed `Prop` bridges for Annunciation *fiat* scope (`973`) and Paul VI
  `CPG § 15`'s *new Eve* credal formula (`975`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.MaryMotherOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 13 Structural Nodes & Register Checks (`CCC 963..975`) -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
Cluster descriptor for `P1_29_MaryMotherOfChurch` (`CCC 963..975`, Tier 2).
-/
def clusterRef_P1_29 : ClusterRef :=
  { clusterId := "P1_29_MaryMotherOfChurch"
    pillar := 1
    startId := 963
    endId := 975
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen19 : p1Chunk19.length = 50 := p1Chunk19_len

private theorem mem_chunk19_valid {idx : Nat} (h : idx < p1Chunk19.length) :
    nodeValid (p1Chunk19[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk19_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY -/
def node963 : ParagraphNode := p1Chunk19[12]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=964 span=0..805 register=R4_PASTORAL -/
def node964 : ParagraphNode := p1Chunk19[13]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=965 span=0..262 register=R4_PASTORAL -/
def node965 : ParagraphNode := p1Chunk19[14]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY -/
def node966 : ParagraphNode := p1Chunk19[15]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=967 span=0..317 register=R4_PASTORAL -/
def node967 : ParagraphNode := p1Chunk19[16]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY -/
def node968 : ParagraphNode := p1Chunk19[17]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY -/
def node969 : ParagraphNode := p1Chunk19[18]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY -/
def node970 : ParagraphNode := p1Chunk19[19]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=971 span=0..720 register=R4_PASTORAL -/
def node971 : ParagraphNode := p1Chunk19[20]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=972 span=0..804 register=R4_PASTORAL -/
def node972 : ParagraphNode := p1Chunk19[21]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY -/
def node973 : ParagraphNode := p1Chunk19[22]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY -/
def node974 : ParagraphNode := p1Chunk19[23]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY -/
def node975 : ParagraphNode := p1Chunk19[24]'(by rw [hLen19]; omega)

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Ordered sequence of `inBriefBlock_30` (`B30`) Body nodes (`CCC 963..972`, `10` nodes).
-/
def b30BodyNodes : List ParagraphNode :=
  [node963, node964, node965, node966, node967, node968, node969, node970, node971, node972]

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_30` (`B30`) *In Brief* nodes (`CCC 973..975`, `3` nodes).
-/
def b30InBriefNodes : List ParagraphNode :=
  [node973, node974, node975]

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Complete ordered list of all `13` structural nodes (`CCC 963..975`) in `P1_29_MaryMotherOfChurch`.
-/
def maryMotherOfChurchNodes : List ParagraphNode :=
  b30BodyNodes ++ b30InBriefNodes

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Verification that `clusterRef_P1_29`, `inBriefBlock_30` (`B30`), and all `13` nodes align
with exact primary (`8 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `5 R4_PASTORAL`)
and secondary (`5 R1_ONTOLOGY`, `1 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `5 R4_PASTORAL`) counts.
-/
theorem clusterAndBlock_B30_consistent :
    clusterRef_P1_29.isValid = true ∧
    blockValid inBriefBlock_30 = true ∧
    maryMotherOfChurchNodes.length = 13 ∧
    b30BodyNodes.map (·.cccId) = inBriefBlock_30.bodyIds ∧
    b30InBriefNodes.map (·.cccId) = inBriefBlock_30.inBriefIds ∧
    maryMotherOfChurchNodes.map (·.cccId) = inBriefBlock_30.bodyIds ++ inBriefBlock_30.inBriefIds ∧
    inBriefBlock_30.bodyIds = [963, 964, 965, 966, 967, 968, 969, 970, 971, 972] ∧
    inBriefBlock_30.inBriefIds = [973, 974, 975] ∧
    maryMotherOfChurchNodes.all nodeValid = true ∧
    maryMotherOfChurchNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 8 ∧
    maryMotherOfChurchNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    maryMotherOfChurchNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    maryMotherOfChurchNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 5 ∧
    node964.primaryRegister = .R4_PASTORAL ∧
    node965.primaryRegister = .R4_PASTORAL ∧
    node967.primaryRegister = .R4_PASTORAL ∧
    node971.primaryRegister = .R4_PASTORAL ∧
    node972.primaryRegister = .R4_PASTORAL ∧
    maryMotherOfChurchNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 5 ∧
    maryMotherOfChurchNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 1 ∧
    maryMotherOfChurchNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 0 ∧
    maryMotherOfChurchNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 5 ∧
    node963.secondaryRegisters = [.R4_PASTORAL] ∧
    node964.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node965.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node966.secondaryRegisters = [.R4_PASTORAL] ∧
    node967.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node968.secondaryRegisters = [.R4_PASTORAL] ∧
    node969.secondaryRegisters = [.R4_PASTORAL] ∧
    node970.secondaryRegisters = [] ∧
    node971.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node972.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node975.secondaryRegisters = [.R4_PASTORAL] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [maryMotherOfChurchNodes, b30BodyNodes, b30InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node963, node964, node965, node966, node967, node968, node969, node970,
    node971, node972, node973, node974, node975,
    mem_chunk19_valid, Bool.and_self]

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors (`CCC 964, 965, 967, 971, 972`) -/

private def mkP1Chunk19MaryPastoral
    (idx : Nat) (hidx : idx < p1Chunk19.length)
    (cid clen : Nat)
    (hId : (p1Chunk19[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk19[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk19[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk19[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk19_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Pastoral-theological genres classifying the five primary `R4_PASTORAL` paragraphs:
Calvary faith pilgrimage (`964`), upper-room Pentecost supplication (`965`), exemplary
*typus* of faith and charity (`967`), Marian feasts and Rosary devotion (`971`), and
eschatological sign of hope for the pilgrim Church (`972`).
-/
inductive MarianPastoralGenre where
  | calvaryFaithPilgrimage
  | upperRoomPentecostSupplication
  | ecclesialTypusModel
  | liturgicalFeastsAndRosaryDevotion
  | eschatologicalSignOfHope
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Non-vacuous `Kernel.Pastoral` wrapper verifying secondary `R1_ONTOLOGY` linkage,
genre tag, and valid outgoing cross-references.
-/
structure MarianPastoralAnchor where
  anchor : PastoralAnchor
  genre : MarianPastoralGenre
  hasOntologicalSecondary : anchor.node.secondaryRegisters.contains .R1_ONTOLOGY = true
  crossRefs : List Nat
  crossRefsValid : crossRefs.all validParagraphId = true

/-- @provenance ccc_id=964 span=0..805 register=R4_PASTORAL -/
def pastoralAnchor_964 : PastoralAnchor :=
  mkP1Chunk19MaryPastoral 13 (by rw [hLen19]; omega) 964 805 rfl rfl rfl

/-- @provenance ccc_id=965 span=0..262 register=R4_PASTORAL -/
def pastoralAnchor_965 : PastoralAnchor :=
  mkP1Chunk19MaryPastoral 14 (by rw [hLen19]; omega) 965 262 rfl rfl rfl

/-- @provenance ccc_id=967 span=0..317 register=R4_PASTORAL -/
def pastoralAnchor_967 : PastoralAnchor :=
  mkP1Chunk19MaryPastoral 16 (by rw [hLen19]; omega) 967 317 rfl rfl rfl

/-- @provenance ccc_id=971 span=0..720 register=R4_PASTORAL -/
def pastoralAnchor_971 : PastoralAnchor :=
  mkP1Chunk19MaryPastoral 20 (by rw [hLen19]; omega) 971 720 rfl rfl rfl

/-- @provenance ccc_id=972 span=0..804 register=R4_PASTORAL -/
def pastoralAnchor_972 : PastoralAnchor :=
  mkP1Chunk19MaryPastoral 21 (by rw [hLen19]; omega) 972 804 rfl rfl rfl

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Complete `Kernel.Pastoral` registry anchoring all `5` primary `R4_PASTORAL` paragraphs
(`964, 965, 967, 971, 972`) inside `P1_29_MaryMotherOfChurch`.
-/
def maryPastoralAnchors : List MarianPastoralAnchor :=
  [ { anchor := pastoralAnchor_964
      genre := .calvaryFaithPilgrimage
      hasOntologicalSecondary := rfl
      crossRefs := [534, 618]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_965
      genre := .upperRoomPentecostSupplication
      hasOntologicalSecondary := rfl
      crossRefs := []
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_967
      genre := .ecclesialTypusModel
      hasOntologicalSecondary := rfl
      crossRefs := [2679, 507]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_971
      genre := .liturgicalFeastsAndRosaryDevotion
      hasOntologicalSecondary := rfl
      crossRefs := [1172, 2673, 2674, 2675, 2676, 2677, 2678, 2679]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_972
      genre := .eschatologicalSignOfHope
      hasOntologicalSecondary := rfl
      crossRefs := [2853, 773, 829]
      crossRefsValid := rfl } ]

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Exactness, boundedness, and exhaustion theorem: all `5` `R4_PASTORAL` anchors carry
valid bounds and exhaust every primary `R4_PASTORAL` node in `CCC 963..975`.
-/
theorem maryPastoralAnchors_exact_and_bounded :
    maryPastoralAnchors.map (fun a => a.anchor.node.cccId) = [964, 965, 967, 971, 972] ∧
    (∀ a ∈ maryPastoralAnchors,
      a.anchor.span.cccId = a.anchor.node.cccId ∧
      a.anchor.span.spanStart ≤ a.anchor.span.spanEnd ∧
      a.anchor.span.spanEnd ≤ a.anchor.node.charLength ∧
      a.anchor.node.primaryRegister = .R4_PASTORAL) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ maryMotherOfChurchNodes →
      pa.node.cccId ∈ [964, 965, 967, 971, 972]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a _
    exact ⟨a.anchor.matches_node_id, (a.anchor.span_bounded).1, (a.anchor.span_bounded).2,
      a.anchor.isPastoral⟩
  · intro pa hmem
    have hchk :
        maryMotherOfChurchNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [964, 965, 967, 971, 972])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Doctrinal Taxonomies (`CCC 963..972`) -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
Ecclesial and Marian titles affirmed in `CCC 963, 969`: Mother of God (`Theotokos`),
Mother of the Redeemer, mother of Christ's members, Mother of the Church, and
invoked titles of maternal intercession.
-/
inductive MarianEcclesialTitle where
  | motherOfGod
  | motherOfRedeemer
  | motherOfChristsMembers
  | motherOfTheChurch
  | advocateHelperBenefactressMediatrix
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
Strict asymmetry separating Christ's unique autonomous mediation from participated
subordinate cooperation by Mary, sacred ministers, and believers (`CCC 970`).
-/
inductive MediationMode where
  | christUniquePrimaryMediation
  | marianSubordinateParticipatedCooperation
  | ministerialAndFaithfulCooperation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Essential separation between divine adoration rendered equally to Father, Incarnate
Word, and Holy Spirit versus special liturgical and devotional honor to Mary (`CCC 971`).
-/
inductive ChristianWorshipMode where
  | divineAdorationToTrinity
  | specialMarianDevotion
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine (`CCC 963..972`) -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Christological, ecclesial, and eschatological foundations of Marian doctrine (`CCC 963..967, 972`):
1. `HypostaticUnion` grounding `Theotokos` and maternal relation to Christ's ecclesial Body (`963`);
2. Pilgrimage of faith from Incarnation to Calvary (`964`), Pentecostal prayer (`965`),
   and exemplary ecclesial realization (`967`);
3. Singular immaculate preservation (contrasted with `OriginalSinTransmission`), bodily Assumption
   into heavenly glory, singular participation in Christ's Resurrection, and eschatological
   anticipation and icon of the perfected Church (`966, 972`).
-/
structure MarianChristologyAndAssumption where
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  ordinaryOriginalSin : OriginalSinTransmission
  titleHeld : MarianEcclesialTitle → Prop
  /-- @provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY -/
  christologyAndEcclesialCanonical :
    christology.isCanonical = true ∧
    christology.humanSpec.trueCorporealFlesh = true ∧
    ecclesial.isCanonical = true ∧
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  allFiveTitlesAffirmed : ∀ t : MarianEcclesialTitle, titleHeld t
  charityCooperatedInBirthOfBelievers : Bool
  /-- @provenance ccc_id=964 span=0..805 register=R4_PASTORAL -/
  inseparableUnionFromConceptionToCross : Bool
  givenAtCrossAsMotherToDisciple : Bool
  /-- @provenance ccc_id=965 span=0..262 register=R4_PASTORAL -/
  upperRoomPrayerForPentecostSpirit : Bool
  /-- @provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY -/
  preservedFreeFromOriginalSinPrivilege :
    ordinaryOriginalSin.isCanonical = true ∧
    ordinaryOriginalSin.transmittedByPropagation = true
  immaculatePreservationDistinguishesMary : Bool
  earthlyLifeCompletedTakenUpBodyAndSoul : Bool
  exaltedAsQueenConformedToConquerorSon : Bool
  singularResurrectionParticipationAnticipatingChristians :
    eschatology.isCanonical = true ∧
    eschatology.bodilyResurrectionAllDead = true ∧
    eschatology.soulReunitedWithOwnBody = true
  /-- @provenance ccc_id=967 span=0..317 register=R4_PASTORAL -/
  preeminentUniqueMemberAndTypusOfChurch : Bool
  /-- @provenance ccc_id=972 span=0..804 register=R4_PASTORAL -/
  eschatologicalImageAndBeginningOfPerfectedChurch : Bool
  shinesAsCertainHopeAndComfortToPilgrims : Bool

/--
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Maternal cooperation in the order of grace (`968`), uninterrupted heavenly intercession
(`969`), strict subordination to Christ's unique mediation (`970`), and liturgical
devotion essentially distinct from divine Trinitarian adoration (`971`).
-/
structure MarianMediationAndDevotion where
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  marianGraceLife : SupernaturalLife
  marianFreedom : HumanFreedom
  marianFeastEucharistCfg : SacramentalConfig
  christRedeemerEntity : analogical.Entity
  maryCreatureEntity : analogical.Entity
  faithfulCreatureEntity : analogical.Entity
  isSoleAutonomousMediator : analogical.Entity → Prop
  participatesSubordinateCooperation : analogical.Entity → Prop
  mediationModeValid : MediationMode → Prop
  worshipDirectedTo : ChristianWorshipMode → analogical.Entity → Prop
  /-- @provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY -/
  singularCooperationRestoringSupernaturalLife :
    marianGraceLife.isActive = true ∧
    marianGraceLife.hope = true ∧
    marianGraceLife.charity = true ∧
    marianFreedom.isAuthenticExercise = true ∧
    marianFreedom.cooperatingWithGrace = true
  motherInOrderOfGrace : Bool
  /-- @provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY -/
  uninterruptedMotherhoodFromConsentToFulfillment : Bool
  heavenlyManifoldIntercessionBringsSalvationGifts : Bool
  /-- @provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY -/
  uniqueChristMediationBlocksCreatureParity :
    analogical.isCreator christRedeemerEntity ∧
    analogical.isCreature maryCreatureEntity ∧
    analogical.isCreature faithfulCreatureEntity ∧
    maryCreatureEntity ≠ faithfulCreatureEntity ∧
    isSoleAutonomousMediator christRedeemerEntity ∧
    (∀ e : analogical.Entity, analogical.isCreature e → ¬ isSoleAutonomousMediator e) ∧
    participatesSubordinateCooperation maryCreatureEntity ∧
    participatesSubordinateCooperation faithfulCreatureEntity
  salutaryInfluenceDrawsAllPowerFromChristMerits : Bool
  neitherObscuresNorDiminishesUniqueMediation : Bool
  allThreeMediationModesOrdered : ∀ m : MediationMode, mediationModeValid m
  /-- @provenance ccc_id=971 span=0..720 register=R4_PASTORAL -/
  devotionEssentiallyDistinctFromTrinitarianAdoration :
    trinity.father ≠ trinity.son ∧
    trinity.son ≠ trinity.holySpirit ∧
    trinity.father ≠ trinity.holySpirit ∧
    worshipDirectedTo .divineAdorationToTrinity christRedeemerEntity ∧
    (∀ e : analogical.Entity,
      analogical.isCreature e → ¬ worshipDirectedTo .divineAdorationToTrinity e) ∧
    worshipDirectedTo .specialMarianDevotion maryCreatureEntity ∧
    marianFeastEucharistCfg.sacrament = .eucharist ∧
    marianFeastEucharistCfg.isValid = true ∧
    marianFeastEucharistCfg.isLicit = true ∧
    marianFeastEucharistCfg.isFruitful = true
  devotionFostersDivineAdoration : Bool
  liturgicalFeastsAndRosaryExpressDevotion : Bool

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Complete Body doctrine structure for `P1_29_MaryMotherOfChurch` (`CCC 963..972`),
leaving uncovered *In Brief* nuances (`973, 975`) strictly unassumed.
-/
structure MaryMotherOfChurchBodyDoctrine where
  christologyAssumption : MarianChristologyAndAssumption
  mediationDevotion : MarianMediationAndDevotion
  pastoralAnchors : List MarianPastoralAnchor
  /-- Unassumed `Prop` slots for *In Brief* bridge gaps (`CCC 973, 975`). -/
  annunciationFiatTermAndUniversalMysticalBodyScope : Prop
  cpg15NewEveTitleAndCredoConfession : Prop
  /-- Verified `R4_PASTORAL` anchor IDs (`964, 965, 967, 971, 972`). -/
  pastoralIdsExact :
    pastoralAnchors.map (fun a => a.anchor.node.cccId) = [964, 965, 967, 971, 972]
  /-- Core Body boolean assertions (`CCC 963..972`). -/
  bodyFlagsHold :
    christologyAssumption.charityCooperatedInBirthOfBelievers = true ∧
    christologyAssumption.inseparableUnionFromConceptionToCross = true ∧
    christologyAssumption.givenAtCrossAsMotherToDisciple = true ∧
    christologyAssumption.upperRoomPrayerForPentecostSpirit = true ∧
    christologyAssumption.immaculatePreservationDistinguishesMary = true ∧
    christologyAssumption.earthlyLifeCompletedTakenUpBodyAndSoul = true ∧
    christologyAssumption.exaltedAsQueenConformedToConquerorSon = true ∧
    christologyAssumption.preeminentUniqueMemberAndTypusOfChurch = true ∧
    christologyAssumption.eschatologicalImageAndBeginningOfPerfectedChurch = true ∧
    christologyAssumption.shinesAsCertainHopeAndComfortToPilgrims = true ∧
    mediationDevotion.motherInOrderOfGrace = true ∧
    mediationDevotion.uninterruptedMotherhoodFromConsentToFulfillment = true ∧
    mediationDevotion.heavenlyManifoldIntercessionBringsSalvationGifts = true ∧
    mediationDevotion.salutaryInfluenceDrawsAllPowerFromChristMerits = true ∧
    mediationDevotion.neitherObscuresNorDiminishesUniqueMediation = true ∧
    mediationDevotion.devotionFostersDivineAdoration = true ∧
    mediationDevotion.liturgicalFeastsAndRosaryExpressDevotion = true

/-! ## Section 4: Substantive Mediation, Worship-Distinction & Assumption Theorems -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
Anti-addition and Christological mediation theorem (`CCC 963, 970`):
1. `AnalogicalPredicationSystem` cleanly separates `christRedeemerEntity` (uncreated
   Creator Person) from `maryCreatureEntity` (created human Mother), blocking any
   additive creaturely parity alongside the Incarnate Redeemer;
2. `¬ isSoleAutonomousMediator maryCreatureEntity` and no creature possesses autonomous
   primary mediation;
3. `HypostaticUnion` preserves one divine Son Hypostasis across two unconfused natures
   (*Theotokos* ground) without Nestorian splitting or Monophysite fusion.
-/
theorem marian_mediation_subordinate_and_non_additive
    (B : MaryMotherOfChurchBodyDoctrine) :
    (B.mediationDevotion.christRedeemerEntity ≠ B.mediationDevotion.maryCreatureEntity ∧
     B.mediationDevotion.isSoleAutonomousMediator B.mediationDevotion.christRedeemerEntity ∧
     ¬ B.mediationDevotion.isSoleAutonomousMediator B.mediationDevotion.maryCreatureEntity ∧
     ¬ (∀ e : B.mediationDevotion.analogical.Entity,
        B.mediationDevotion.analogical.isCreature e →
        B.mediationDevotion.isSoleAutonomousMediator e)) ∧
    (B.christologyAssumption.christology.divineNature ≠
       B.christologyAssumption.christology.humanNature ∧
     B.christologyAssumption.christology.natureOwner
       B.christologyAssumption.christology.humanNature =
       B.christologyAssumption.christology.trinity.son ∧
     ¬ (B.christologyAssumption.christology.natureOwner
          B.christologyAssumption.christology.divineNature ≠
        B.christologyAssumption.christology.natureOwner
          B.christologyAssumption.christology.humanNature)) := by
  have hm := B.mediationDevotion.uniqueChristMediationBlocksCreatureParity
  have hc := B.christologyAssumption.christologyAndEcclesialCanonical
  have hdist := hypostaticUnion_distinct_natures_one_person B.christologyAssumption.christology
  have hher := hypostaticUnion_blocks_five_christological_heresies
    B.christologyAssumption.christology hc.1
  refine ⟨⟨analogical_separates_creator_and_creature B.mediationDevotion.analogical hm.1 hm.2.1,
           hm.2.2.2.2.1,
           hm.2.2.2.2.2.1 B.mediationDevotion.maryCreatureEntity hm.2.1,
           ?_⟩,
          ⟨hdist.1, hdist.2.2, hher.1⟩⟩
  intro hall
  exact hm.2.2.2.2.2.1 B.mediationDevotion.maryCreatureEntity hm.2.1
    (hall B.mediationDevotion.maryCreatureEntity hm.2.1)

/--
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Essential distinction between Marian devotion and Trinitarian adoration (`CCC 971`):
1. `.divineAdorationToTrinity ≠ .specialMarianDevotion`;
2. `¬ worshipDirectedTo .divineAdorationToTrinity maryCreatureEntity` while
   `trinity.father ≠ trinity.son ∧ trinity.son ≠ trinity.holySpirit`;
3. Marian liturgical Eucharistic celebrations remain valid *ex opere operato* across
   minister holiness variation.
-/
theorem marian_devotion_distinct_from_trinitarian_adoration
    (B : MaryMotherOfChurchBodyDoctrine) (g : Bool) :
    ChristianWorshipMode.divineAdorationToTrinity ≠ .specialMarianDevotion ∧
    ¬ B.mediationDevotion.worshipDirectedTo .divineAdorationToTrinity
        B.mediationDevotion.maryCreatureEntity ∧
    B.mediationDevotion.trinity.father ≠ B.mediationDevotion.trinity.son ∧
    B.mediationDevotion.trinity.son ≠ B.mediationDevotion.trinity.holySpirit ∧
    ({ B.mediationDevotion.marianFeastEucharistCfg with
       minister := { B.mediationDevotion.marianFeastEucharistCfg.minister with
                     isInStateOfGrace := g } }).isValid = true := by
  have hd := B.mediationDevotion.devotionEssentiallyDistinctFromTrinitarianAdoration
  have hm := B.mediationDevotion.uniqueChristMediationBlocksCreatureParity
  have hv := valid_independent_of_minister_holiness B.mediationDevotion.marianFeastEucharistCfg g
  refine ⟨(by intro h; cases h),
          hd.2.2.2.2.1 B.mediationDevotion.maryCreatureEntity hm.2.1,
          hd.1, hd.2.1, ?_⟩
  rw [hv, hd.2.2.2.2.2.2.2.1]

/--
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Assumption, immaculate preservation, and eschatological anticipation (`CCC 966, 972`):
contrasts ordinary transmitted original sin (`OriginalSinTransmission`) with Mary's
immaculate privilege and links her bodily Assumption to general resurrection hope.
-/
theorem marian_assumption_and_eschatological_resurrection_anticipation
    (B : MaryMotherOfChurchBodyDoctrine) :
    B.christologyAssumption.ordinaryOriginalSin.sinMode = .contractedOriginalState ∧
    B.christologyAssumption.ordinaryOriginalSin.createdNatureRemainsGood = true ∧
    B.christologyAssumption.eschatology.bodilyResurrectionAllDead = true ∧
    B.christologyAssumption.eschatology.soulReunitedWithOwnBody = true ∧
    B.christologyAssumption.eschatology.particularTiming ≠
      B.christologyAssumption.eschatology.generalTiming := by
  have hos := B.christologyAssumption.preservedFreeFromOriginalSinPrivilege
  have hesch := B.christologyAssumption.singularResurrectionParticipationAnticipatingChristians
  have hmode := originalSin_distinct_from_personal_sin
    B.christologyAssumption.ordinaryOriginalSin hos.1
  have hgood := originalSin_privation_preserves_nature_goodness
    B.christologyAssumption.ordinaryOriginalSin hos.1
  have hpv := particular_vs_final_judgment_distinct
    B.christologyAssumption.eschatology hesch.1
  exact ⟨hmode.1, hgood.2.1, hesch.2.1, hesch.2.2, hpv.1⟩

/-! ## Section 5: *In Brief* Targets (`B30: 973..975`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
*In Brief* `CCC 973` (`B30`): Mary's Annunciation *fiat* and consent to the Incarnation
already initiate cooperation in her Son's entire salvific work, establishing her
motherhood everywhere Christ is Savior and Head of his Mystical Body.
-/
structure InBrief973 (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  /-- @provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY -/
  annunciationConsentAndUniversalMysticalMotherhood :
    B.christologyAssumption.inseparableUnionFromConceptionToCross = true ∧
    B.mediationDevotion.uninterruptedMotherhoodFromConsentToFulfillment = true ∧
    B.christologyAssumption.titleHeld .motherOfChristsMembers ∧
    B.annunciationFiatTermAndUniversalMysticalBodyScope

/--
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
*In Brief* `CCC 974` (`B30`): at the close of earthly existence, Mary entered celestial
beatitude integrally in flesh and spirit, participating uniquely in the risen Lord's
triumph as forerunner of every believer's bodily rising.
-/
structure InBrief974 (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  /-- @provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY -/
  bodilyAssumptionResurrectionShareAndAnticipation :
    B.christologyAssumption.earthlyLifeCompletedTakenUpBodyAndSoul = true ∧
    B.christologyAssumption.exaltedAsQueenConformedToConquerorSon = true ∧
    B.christologyAssumption.eschatology.bodilyResurrectionAllDead = true ∧
    B.christologyAssumption.eschatology.soulReunitedWithOwnBody = true ∧
    B.christologyAssumption.titleHeld .motherOfChristsMembers

/--
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
*In Brief* `CCC 975` (`B30`, secondary `R4_PASTORAL`): credal witness (`CPG § 15`)
confessing the `Theotokos` under the new-Eve and ecclesial-mother titles as actively
sustaining Christ's mystical membership from glory.
-/
structure InBrief975 (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  /-- @provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY -/
  cpg15NewEveMotherOfChurchHeavenlyOffice :
    B.christologyAssumption.titleHeld .motherOfGod ∧
    B.christologyAssumption.titleHeld .motherOfTheChurch ∧
    B.christologyAssumption.titleHeld .motherOfChristsMembers ∧
    B.mediationDevotion.heavenlyManifoldIntercessionBringsSalvationGifts = true ∧
    B.cpg15NewEveTitleAndCredoConfession

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_30` (`B30`: `CCC 973..975`).
-/
structure MaryMotherOfChurchInBrief (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  ib973 : InBrief973 B
  ib974 : InBrief974 B
  ib975 : InBrief975 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under Anti-Smoothing -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
Bridge `973`: supplies the explicit *fiat* Incarnation-consent phrasing and universal
Mystical Body scope quantifier linking Mary's motherhood to Christ's saving headship,
extending `963, 964, 969`.
-/
structure Bridge973_AnnunciationFiatAndMysticalBodyScope
    (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  consentAndUnionToFiatAndUniversalScope :
    B.christologyAssumption.inseparableUnionFromConceptionToCross = true →
    B.mediationDevotion.uninterruptedMotherhoodFromConsentToFulfillment = true →
    B.christologyAssumption.titleHeld .motherOfChristsMembers →
    B.annunciationFiatTermAndUniversalMysticalBodyScope

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Bridge `975`: supplies Paul VI `CPG § 15`'s explicit patristic *new Eve* title and
credal confession formula absent from `963..972` Body.
-/
structure Bridge975_CPG15NewEveTitleAndCredo
    (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  titlesAndIntercessionToCPG15NewEve :
    B.christologyAssumption.titleHeld .motherOfGod →
    B.christologyAssumption.titleHeld .motherOfTheChurch →
    B.mediationDevotion.heavenlyManifoldIntercessionBringsSalvationGifts = true →
    B.cpg15NewEveTitleAndCredoConfession

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for `inBriefBlock_30` (`973, 975`), leaving
`InBrief974` strictly bridge-free.
-/
structure MaryMotherOfChurchInBriefBridges
    (B : MaryMotherOfChurchBodyDoctrine) : Prop where
  b973 : Bridge973_AnnunciationFiatAndMysticalBodyScope B
  b975 : Bridge975_CPG15NewEveTitleAndCredo B

/-! ### Direct (`974`), Direct Cores (`973, 975`), and Bridged Entailments -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
Direct Body core of `CCC 973` (zero external bridges): inseparable union from virginal
conception, uninterrupted consent, and motherhood of Christ's members (`963, 964, 969`).
-/
theorem body_directly_entails_inBrief973_core (B : MaryMotherOfChurchBodyDoctrine) :
    B.christologyAssumption.inseparableUnionFromConceptionToCross = true ∧
    B.mediationDevotion.uninterruptedMotherhoodFromConsentToFulfillment = true ∧
    B.christologyAssumption.titleHeld .motherOfChristsMembers :=
  ⟨B.bodyFlagsHold.2.1,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.2.2.1,
   B.christologyAssumption.allFiveTitlesAffirmed .motherOfChristsMembers⟩

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
Full entailment of `CCC 973` isolating `Bridge973_AnnunciationFiatAndMysticalBodyScope`.
-/
theorem body_entails_inBrief973 (B : MaryMotherOfChurchBodyDoctrine)
    (hbr : Bridge973_AnnunciationFiatAndMysticalBodyScope B) :
    InBrief973 B :=
  have hc := body_directly_entails_inBrief973_core B
  { annunciationConsentAndUniversalMysticalMotherhood :=
      ⟨hc.1, hc.2.1, hc.2.2,
       hbr.consentAndUnionToFiatAndUniversalScope hc.1 hc.2.1 hc.2.2⟩ }

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 963, 966` directly entail `InBrief974`
(completed earthly course, body-and-soul Assumption, Resurrection participation, and
anticipation of members' resurrection).
-/
theorem body_directly_entails_inBrief974 (B : MaryMotherOfChurchBodyDoctrine) :
    InBrief974 B :=
  have hesch := B.christologyAssumption.singularResurrectionParticipationAnticipatingChristians
  { bodilyAssumptionResurrectionShareAndAnticipation :=
      ⟨B.bodyFlagsHold.2.2.2.2.2.1,
       B.bodyFlagsHold.2.2.2.2.2.2.1,
       hesch.2.1,
       hesch.2.2,
       B.christologyAssumption.allFiveTitlesAffirmed .motherOfChristsMembers⟩ }

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Direct Body core of `CCC 975` (zero external bridges): Mother of God, Mother of the
Church, Mother of Christ's members, and heavenly intercession (`963, 969`).
-/
theorem body_directly_entails_inBrief975_core (B : MaryMotherOfChurchBodyDoctrine) :
    B.christologyAssumption.titleHeld .motherOfGod ∧
    B.christologyAssumption.titleHeld .motherOfTheChurch ∧
    B.christologyAssumption.titleHeld .motherOfChristsMembers ∧
    B.mediationDevotion.heavenlyManifoldIntercessionBringsSalvationGifts = true :=
  ⟨B.christologyAssumption.allFiveTitlesAffirmed .motherOfGod,
   B.christologyAssumption.allFiveTitlesAffirmed .motherOfTheChurch,
   B.christologyAssumption.allFiveTitlesAffirmed .motherOfChristsMembers,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Full entailment of `CCC 975` isolating `Bridge975_CPG15NewEveTitleAndCredo`.
-/
theorem body_entails_inBrief975 (B : MaryMotherOfChurchBodyDoctrine)
    (hbr : Bridge975_CPG15NewEveTitleAndCredo B) :
    InBrief975 B :=
  have hc := body_directly_entails_inBrief975_core B
  { cpg15NewEveMotherOfChurchHeavenlyOffice :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.titlesAndIntercessionToCPG15NewEve hc.1 hc.2.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Master entailment theorem deriving `MaryMotherOfChurchInBrief B` (`B30: 973..975`),
combining direct zero-bridge `InBrief974` with explicitly bridged `973, 975`.
-/
theorem body_entails_maryMotherOfChurch_inBrief (B : MaryMotherOfChurchBodyDoctrine)
    (hbr : MaryMotherOfChurchInBriefBridges B) :
    MaryMotherOfChurchInBrief B :=
  { ib973 := body_entails_inBrief973 B hbr.b973
    ib974 := body_directly_entails_inBrief974 B
    ib975 := body_entails_inBrief975 B hbr.b975 }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessMaryEntity where
  | incarnateWordRedeemer
  | virginMaryMother
  | faithfulChurchMember
  deriving DecidableEq, Repr, BEq

private def witnessMaryCreator : CreatorDomain :=
  { label := "EternalWordCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessMaryHumanCreature : CreatureDomain :=
  { label := "CreatedHumanNature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

private def witnessMaryTrinity : TrinitarianOntology where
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
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def witnessMaryComposite : CompositeHumanNature :=
  { creatureProfile := witnessMaryHumanCreature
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

private def witnessMaryHypostaticUnion : HypostaticUnion where
  trinity := witnessMaryTrinity
  divineSpec :=
    { creator := witnessMaryCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := witnessMaryComposite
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

private def witnessMaryEcclesial : EcclesialCommunion where
  Community := Bool
  catholicChurch := true
  separatedCommunity := false
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = true
  hasRealSanctifyingElements := fun _ => True
  inVisiblePetrineCommunion := fun c => c = true
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ _ => trivial
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := trivial
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def witnessMaryEschatology : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def witnessMaryAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessMaryEntity
  isCreator := fun e => e = .incarnateWordRedeemer
  isCreature := fun e => e = .virginMaryMother ∨ e = .faithfulChurchMember
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .incarnateWordRedeemer
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

private def witnessMaryEucharistCfg : SacramentalConfig where
  sacrament := .eucharist
  matter := { kind := .eucharist, isProperMatter := true, physicalSign := "breadAndWine" }
  form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
  minister :=
    { role := .priest
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "marianFeastEucharist"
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
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Constructive inhabited model witness for `MaryMotherOfChurchBodyDoctrine` with
multi-element carriers (`|Entity| = 3`, `|Community| = 2`, `|Nature| = 2`,
`|MarianEcclesialTitle| = 5`, `|MediationMode| = 3`, `|ChristianWorshipMode| = 2`),
satisfying all Body assertions (`CCC 963..972`) while setting both unassumed
*In Brief* bridge slots (`973, 975`) strictly to `False`.
-/
def canonicalMaryMotherOfChurchWitness : MaryMotherOfChurchBodyDoctrine where
  christologyAssumption :=
    { christology := witnessMaryHypostaticUnion
      ecclesial := witnessMaryEcclesial
      eschatology := witnessMaryEschatology
      ordinaryOriginalSin :=
        { humanNature := witnessMaryComposite
          adamReceivedHolinessForAllNature := true
          transmittedByPropagation := true
          deprivedOfOriginalHolinessAndJustice := true
          sinMode := .contractedOriginalState
          analogicalSenseOfSin := true
          createdNatureRemainsGood := true
          freedomWoundedNotAnnihilated := true }
      titleHeld := fun _ => True
      christologyAndEcclesialCanonical := ⟨rfl, rfl, rfl, rfl⟩
      allFiveTitlesAffirmed := fun _ => trivial
      charityCooperatedInBirthOfBelievers := true
      inseparableUnionFromConceptionToCross := true
      givenAtCrossAsMotherToDisciple := true
      upperRoomPrayerForPentecostSpirit := true
      preservedFreeFromOriginalSinPrivilege := ⟨rfl, rfl⟩
      immaculatePreservationDistinguishesMary := true
      earthlyLifeCompletedTakenUpBodyAndSoul := true
      exaltedAsQueenConformedToConquerorSon := true
      singularResurrectionParticipationAnticipatingChristians := ⟨rfl, rfl, rfl⟩
      preeminentUniqueMemberAndTypusOfChurch := true
      eschatologicalImageAndBeginningOfPerfectedChurch := true
      shinesAsCertainHopeAndComfortToPilgrims := true }
  mediationDevotion :=
    { trinity := witnessMaryTrinity
      analogical := witnessMaryAnalogical
      marianGraceLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      marianFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      marianFeastEucharistCfg := witnessMaryEucharistCfg
      christRedeemerEntity := .incarnateWordRedeemer
      maryCreatureEntity := .virginMaryMother
      faithfulCreatureEntity := .faithfulChurchMember
      isSoleAutonomousMediator := fun e => e = .incarnateWordRedeemer
      participatesSubordinateCooperation := fun e =>
        e = .virginMaryMother ∨ e = .faithfulChurchMember
      mediationModeValid := fun _ => True
      worshipDirectedTo := fun w e =>
        match w with
        | .divineAdorationToTrinity => e = .incarnateWordRedeemer
        | .specialMarianDevotion => e = .virginMaryMother
      singularCooperationRestoringSupernaturalLife := ⟨rfl, rfl, rfl, rfl, rfl⟩
      motherInOrderOfGrace := true
      uninterruptedMotherhoodFromConsentToFulfillment := true
      heavenlyManifoldIntercessionBringsSalvationGifts := true
      uniqueChristMediationBlocksCreatureParity :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, (by intro h; cases h), rfl,
         (fun e he hsole => by
           rcases he with h1 | h2
           · rw [h1] at hsole; cases hsole
           · rw [h2] at hsole; cases hsole),
         Or.inl rfl, Or.inr rfl⟩
      salutaryInfluenceDrawsAllPowerFromChristMerits := true
      neitherObscuresNorDiminishesUniqueMediation := true
      allThreeMediationModesOrdered := fun _ => trivial
      devotionEssentiallyDistinctFromTrinitarianAdoration :=
        ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
         canonicalHypostasis_distinct.2.2, rfl,
         (fun e he hlat => by
           rcases he with h1 | h2
           · rw [h1] at hlat; cases hlat
           · rw [h2] at hlat; cases hlat),
         rfl, rfl, rfl, rfl, rfl⟩
      devotionFostersDivineAdoration := true
      liturgicalFeastsAndRosaryExpressDevotion := true }
  pastoralAnchors := maryPastoralAnchors
  annunciationFiatTermAndUniversalMysticalBodyScope := False
  cpg15NewEveTitleAndCredoConfession := False
  pastoralIdsExact := rfl
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalMaryMotherOfChurchWitness`:
1. Multi-element domain distinctness across Redeemer/Mary/Member entities, Hypostatic
   natures, Trinitarian hypostases, Worship modes, and Ecclesial communities;
2. Direct zero-bridge entailment `InBrief974` holds constructively;
3. Bridge-dependent *In Brief* conclusions (`InBrief973, InBrief975`) strictly fail
   without their explicit unassumed bridge hypotheses.
-/
theorem canonicalMaryMotherOfChurchWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalMaryMotherOfChurchWitness.mediationDevotion.analogical.Entity, e1 ≠ e2) ∧
    (canonicalMaryMotherOfChurchWitness.christologyAssumption.christology.divineNature ≠
      canonicalMaryMotherOfChurchWitness.christologyAssumption.christology.humanNature) ∧
    (canonicalMaryMotherOfChurchWitness.christologyAssumption.ecclesial.catholicChurch ≠
      canonicalMaryMotherOfChurchWitness.christologyAssumption.ecclesial.separatedCommunity) ∧
    (ChristianWorshipMode.divineAdorationToTrinity ≠ .specialMarianDevotion) ∧
    InBrief974 canonicalMaryMotherOfChurchWitness ∧
    ¬ InBrief973 canonicalMaryMotherOfChurchWitness ∧
    ¬ InBrief975 canonicalMaryMotherOfChurchWitness := by
  have hmed := marian_mediation_subordinate_and_non_additive canonicalMaryMotherOfChurchWitness
  have hw := marian_devotion_distinct_from_trinitarian_adoration
    canonicalMaryMotherOfChurchWitness false
  have hec := subsistitIn_preserves_fullness_and_outside_elements
    canonicalMaryMotherOfChurchWitness.christologyAssumption.ecclesial
  refine ⟨⟨WitnessMaryEntity.incarnateWordRedeemer,
      WitnessMaryEntity.virginMaryMother, hmed.1.1⟩,
    hmed.2.1, hec.2.2.2, hw.1,
    body_directly_entails_inBrief974 canonicalMaryMotherOfChurchWitness,
    ?_, ?_⟩
  · intro h73; exact h73.annunciationConsentAndUniversalMysticalMotherhood.2.2.2
  · intro h75; exact h75.cpg15NewEveMotherOfChurchHeavenlyOffice.2.2.2.2

end FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
