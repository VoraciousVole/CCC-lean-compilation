import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_31_ResurrectionOfTheDead`
(`CCC 988..1019`):
- Tier 2 cluster (`32/32` paragraphs: `27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
  `1 R3_DEONTIC` [`1004`], `4 R4_PASTORAL` [`1007, 1011, 1012, 1014`]; secondary registers:
  `3 R1_ONTOLOGY` [`1004, 1007, 1011`], `6 R2_SACRAMENTAL` [`994, 1000, 1002, 1003,
  1010, 1012`], `3 R3_DEONTIC` [`998, 1009, 1014`], `1 R4_PASTORAL` [`1010`]), aligned
  with `inBriefBlock_32` (`B32`: `bodyIds = 988..1014`, `inBriefIds = 1015..1019`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `4` primary `R4_PASTORAL` paragraphs
  (`1007, 1011, 1012, 1014`) via `PastoralAnchor` and `LiturgicalPrayerAnchor`, plus
  exhaustion proof over `resurrectionNodes`.
- Substantive formalization of all `32/32` paragraphs via `Kernel.CreedExt`
  (`CompositeHumanNature`, `OriginalSinTransmission`, `EschatologicalJudgment`),
  `Kernel.Ontology` (`TrinitarianOntology`, `CreatorDomain`), `Kernel.Core`
  (`SupernaturalLife`, `HumanFreedom`), `Kernel.Sacramental` (Baptismal participation
  and Eucharistic incorruptibility pledge), and `Kernel.Deontic` (`MoralAct`):
  1. Creedal summation, Trinitarian resurrection agency, bodily meaning of flesh,
     progressive OT/Maccabean/Gospel revelation, Jesus' Person as Resurrection and
     Life, and apostolic post-Easter witness (`988..995`);
  2. Refutation of spiritual-only survival, soul-body reunion, universal raising of
     just and unjust, identity and transformation of the risen body, Eucharistic pledge,
     Parousia timing, baptismal co-rising, and bodily dignity obligations (`996..1004`);
  3. Christian death as soul-body separation, sin-consequence vs. Paschal grace,
     Christ's obedient transformation of death, sacramental completion of Baptism,
     anti-reincarnation finality, and pastoral preparation (`1005..1014`).
- *In Brief* entailments (`B32: 1015..1019`): direct zero-bridge entailment for `1016`,
  paired with direct Body cores and explicit unassumed `Prop` bridges (`Bridge1015`,
  `Bridge1017`, `Bridge1018`, `Bridge1019`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 32 Structural Nodes & Register Checks (`CCC 988..1019`) -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
Cluster descriptor for `P1_31_ResurrectionOfTheDead` (`CCC 988..1019`, Tier 2).
-/
def clusterRef_P1_31 : ClusterRef :=
  { clusterId := "P1_31_ResurrectionOfTheDead"
    pillar := 1
    startId := 988
    endId := 1019
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen19 : p1Chunk19.length = 50 := p1Chunk19_len
private theorem hLen20 : p1Chunk20.length = 50 := p1Chunk20_len

private theorem mem_chunk19_valid {idx : Nat} (h : idx < p1Chunk19.length) :
    nodeValid (p1Chunk19[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk19_valid _ (List.getElem_mem h)

private theorem mem_chunk20_valid {idx : Nat} (h : idx < p1Chunk20.length) :
    nodeValid (p1Chunk20[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk20_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY -/
def node988 : ParagraphNode := p1Chunk19[37]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY -/
def node989 : ParagraphNode := p1Chunk19[38]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY -/
def node990 : ParagraphNode := p1Chunk19[39]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY -/
def node991 : ParagraphNode := p1Chunk19[40]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY -/
def node992 : ParagraphNode := p1Chunk19[41]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY -/
def node993 : ParagraphNode := p1Chunk19[42]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY -/
def node994 : ParagraphNode := p1Chunk19[43]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY -/
def node995 : ParagraphNode := p1Chunk19[44]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY -/
def node996 : ParagraphNode := p1Chunk19[45]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY -/
def node997 : ParagraphNode := p1Chunk19[46]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY -/
def node998 : ParagraphNode := p1Chunk19[47]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY -/
def node999 : ParagraphNode := p1Chunk19[48]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY -/
def node1000 : ParagraphNode := p1Chunk19[49]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY -/
def node1001 : ParagraphNode := p1Chunk20[0]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY -/
def node1002 : ParagraphNode := p1Chunk20[1]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY -/
def node1003 : ParagraphNode := p1Chunk20[2]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1004 span=0..506 register=R3_DEONTIC -/
def node1004 : ParagraphNode := p1Chunk20[3]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY -/
def node1005 : ParagraphNode := p1Chunk20[4]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY -/
def node1006 : ParagraphNode := p1Chunk20[5]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def node1007 : ParagraphNode := p1Chunk20[6]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY -/
def node1008 : ParagraphNode := p1Chunk20[7]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY -/
def node1009 : ParagraphNode := p1Chunk20[8]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY -/
def node1010 : ParagraphNode := p1Chunk20[9]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def node1011 : ParagraphNode := p1Chunk20[10]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def node1012 : ParagraphNode := p1Chunk20[11]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY -/
def node1013 : ParagraphNode := p1Chunk20[12]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def node1014 : ParagraphNode := p1Chunk20[13]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY -/
def node1015 : ParagraphNode := p1Chunk20[14]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY -/
def node1016 : ParagraphNode := p1Chunk20[15]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY -/
def node1017 : ParagraphNode := p1Chunk20[16]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY -/
def node1018 : ParagraphNode := p1Chunk20[17]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY -/
def node1019 : ParagraphNode := p1Chunk20[18]'(by rw [hLen20]; omega)

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Ordered sequence of `inBriefBlock_32` (`B32`) Body nodes (`CCC 988..1014`, `27` nodes).
-/
def b32BodyNodes : List ParagraphNode :=
  [node988, node989, node990, node991, node992, node993, node994, node995, node996,
   node997, node998, node999, node1000, node1001, node1002, node1003, node1004, node1005,
   node1006, node1007, node1008, node1009, node1010, node1011, node1012, node1013, node1014]

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_32` (`B32`) *In Brief* nodes (`CCC 1015..1019`, `5` nodes).
-/
def b32InBriefNodes : List ParagraphNode :=
  [node1015, node1016, node1017, node1018, node1019]

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Complete ordered list of all `32` structural nodes (`CCC 988..1019`) in `P1_31_ResurrectionOfTheDead`.
-/
def resurrectionNodes : List ParagraphNode :=
  b32BodyNodes ++ b32InBriefNodes

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Verification that `clusterRef_P1_31`, `inBriefBlock_32` (`B32`), and all `32` valid nodes
align with exact primary (`27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `4 R4_PASTORAL`)
and secondary (`3 R1_ONTOLOGY`, `6 R2_SACRAMENTAL`, `3 R3_DEONTIC`, `1 R4_PASTORAL`) counts.
-/
theorem clusterAndBlock_B32_consistent :
    clusterRef_P1_31.isValid = true ∧
    blockValid inBriefBlock_32 = true ∧
    resurrectionNodes.length = 32 ∧
    b32BodyNodes.map (·.cccId) = inBriefBlock_32.bodyIds ∧
    b32InBriefNodes.map (·.cccId) = inBriefBlock_32.inBriefIds ∧
    resurrectionNodes.map (·.cccId) = inBriefBlock_32.bodyIds ++ inBriefBlock_32.inBriefIds ∧
    inBriefBlock_32.inBriefIds = [1015, 1016, 1017, 1018, 1019] ∧
    resurrectionNodes.all nodeValid = true ∧
    resurrectionNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 27 ∧
    resurrectionNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    resurrectionNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    resurrectionNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 ∧
    node1004.primaryRegister = .R3_DEONTIC ∧
    node1007.primaryRegister = .R4_PASTORAL ∧
    node1011.primaryRegister = .R4_PASTORAL ∧
    node1012.primaryRegister = .R4_PASTORAL ∧
    node1014.primaryRegister = .R4_PASTORAL ∧
    resurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 3 ∧
    resurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 6 ∧
    resurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    resurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 1 ∧
    node994.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node998.secondaryRegisters = [.R3_DEONTIC] ∧
    node1000.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1002.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1003.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1004.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1007.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1009.secondaryRegisters = [.R3_DEONTIC] ∧
    node1010.secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    node1011.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1012.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1014.secondaryRegisters = [.R3_DEONTIC] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [resurrectionNodes, b32BodyNodes, b32InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node988, node989, node990, node991, node992, node993, node994, node995, node996,
    node997, node998, node999, node1000, node1001, node1002, node1003, node1004, node1005,
    node1006, node1007, node1008, node1009, node1010, node1011, node1012, node1013,
    node1014, node1015, node1016, node1017, node1018, node1019,
    mem_chunk19_valid, mem_chunk20_valid, Bool.and_self]

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Verification that zero paragraphs in `P1_31_ResurrectionOfTheDead` carry `R2_SACRAMENTAL`
as primary register (sacramental resonance enters strictly via the `6` secondary tags).
-/
theorem no_primary_sacramental_in_resurrection :
    ∀ n ∈ resurrectionNodes, n.primaryRegister ≠ .R2_SACRAMENTAL := by
  intro n hmem hsac
  have hzero : resurrectionNodes.countP (fun m => m.primaryRegister == .R2_SACRAMENTAL) = 0 := rfl
  have hnone : ∀ m ∈ resurrectionNodes, (m.primaryRegister == .R2_SACRAMENTAL) = false := by
    rw [List.countP_eq_zero] at hzero
    intro m hm
    cases hcmp : m.primaryRegister == .R2_SACRAMENTAL
    · rfl
    · exact absurd hcmp (hzero m hm)
  have hbad := hnone n hmem
  rw [hsac] at hbad
  have ht : (LogicalRegister.R2_SACRAMENTAL == .R2_SACRAMENTAL) = true := rfl
  rw [ht] at hbad
  cases hbad

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors (`CCC 1007, 1011, 1012, 1014`) -/

private def mkP1Chunk20Pastoral
    (idx : Nat) (hidx : idx < p1Chunk20.length)
    (cid clen : Nat)
    (hId : (p1Chunk20[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk20[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk20[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk20[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk20_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Genres of the `4` primary `R4_PASTORAL` paragraphs on Christian death (`1007, 1011, 1012, 1014`).
-/
inductive ChristianDeathPastoralGenre where
  | mortalityUrgencyAndCreatorRemembrance
  | filialDesireToDepartAndSeeGod
  | liturgicalPrefaceLifeChangedNotEnded
  | prayerfulVigilanceAgainstMortalSin
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Non-vacuous `Kernel.Pastoral` wrapper verifying both structural bounds and verified
scriptural/liturgical citation grounding for each `R4_PASTORAL` paragraph (`1007..1014`).
-/
structure ResurrectionPastoralAnchor where
  anchor : PastoralAnchor
  liturgicalPrayer : LiturgicalPrayerAnchor
  genre : ChristianDeathPastoralGenre
  expectedSecondary : List LogicalRegister
  secondaryMatches : anchor.node.secondaryRegisters = expectedSecondary
  crossRefs : List Nat
  crossRefsValid : crossRefs.all validParagraphId = true
  sameAnchor : liturgicalPrayer.anchor = anchor

/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def pa1007 : PastoralAnchor :=
  mkP1Chunk20Pastoral 6 (by rw [hLen20]; omega) 1007 508 rfl rfl rfl

/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def pa1011 : PastoralAnchor :=
  mkP1Chunk20Pastoral 10 (by rw [hLen20]; omega) 1011 494 rfl rfl rfl

/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def pa1012 : PastoralAnchor :=
  mkP1Chunk20Pastoral 11 (by rw [hLen20]; omega) 1012 250 rfl rfl rfl

/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def pa1014 : PastoralAnchor :=
  mkP1Chunk20Pastoral 13 (by rw [hLen20]; omega) 1014 921 rfl rfl rfl

/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def lpa1007 : LiturgicalPrayerAnchor :=
  { anchor := pa1007, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def lpa1011 : LiturgicalPrayerAnchor :=
  { anchor := pa1011, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def lpa1012 : LiturgicalPrayerAnchor :=
  { anchor := pa1012, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def lpa1014 : LiturgicalPrayerAnchor :=
  { anchor := pa1014, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Complete `Kernel.Pastoral` registry anchoring all `4` primary `R4_PASTORAL` paragraphs
(`1007, 1011, 1012, 1014`) in `P1_31_ResurrectionOfTheDead`.
-/
def resurrectionPastoralAnchors : List ResurrectionPastoralAnchor :=
  [ { anchor := pa1007
      liturgicalPrayer := lpa1007
      genre := .mortalityUrgencyAndCreatorRemembrance
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := []
      crossRefsValid := rfl
      sameAnchor := rfl }
  , { anchor := pa1011
      liturgicalPrayer := lpa1011
      genre := .filialDesireToDepartAndSeeGod
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := [1025]
      crossRefsValid := rfl
      sameAnchor := rfl }
  , { anchor := pa1012
      liturgicalPrayer := lpa1012
      genre := .liturgicalPrefaceLifeChangedNotEnded
      expectedSecondary := [.R2_SACRAMENTAL]
      secondaryMatches := rfl
      crossRefs := []
      crossRefsValid := rfl
      sameAnchor := rfl }
  , { anchor := pa1014
      liturgicalPrayer := lpa1014
      genre := .prayerfulVigilanceAgainstMortalSin
      expectedSecondary := [.R3_DEONTIC]
      secondaryMatches := rfl
      crossRefs := [2676, 2677]
      crossRefsValid := rfl
      sameAnchor := rfl } ]

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Verification of exact IDs, span bounds, liturgical/scriptural footnote presence,
and complete exhaustion of all primary `R4_PASTORAL` paragraphs in `CCC 988..1019`.
-/
theorem resurrectionPastoralAnchors_exact_and_exhaustive :
    resurrectionPastoralAnchors.map (fun a => a.anchor.node.cccId) = [1007, 1011, 1012, 1014] ∧
    (∀ a ∈ resurrectionPastoralAnchors,
      a.anchor.span.cccId = a.anchor.node.cccId ∧
      a.anchor.span.spanStart ≤ a.anchor.span.spanEnd ∧
      a.anchor.span.spanEnd ≤ a.anchor.node.charLength ∧
      a.anchor.node.primaryRegister = .R4_PASTORAL ∧
      a.liturgicalPrayer.disposesToOpenReception = true) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ resurrectionNodes →
      pa.node.cccId ∈ [1007, 1011, 1012, 1014]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    have hdis : a.liturgicalPrayer.disposesToOpenReception = true := by
      simp only [resurrectionPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨a.anchor.matches_node_id, (a.anchor.span_bounded).1, (a.anchor.span_bounded).2,
      a.anchor.isPastoral, hdis⟩
  · intro pa hmem
    have hchk :
        resurrectionNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [1007, 1011, 1012, 1014])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Doctrinal Taxonomies (`CCC 991..1014`) -/

/--
@provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY
Three progressive historical stages in the divine disclosure of resurrection hope
(`CCC 991..995`): Creator-covenant faith, Christ's own person and teaching, and
post-Easter apostolic eyewitness testimony.
-/
inductive ResurrectionRevelationStage where
  | creatorAndCovenantFidelityOT
  | christLivingGodAndPersonNT
  | apostolicEyewitnessKerygma
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
Ontological contrast between pre-Easter signs restoring mortal earthly biology and
Christ's glorified imperishable Resurrection (`CCC 994, 999`).
-/
inductive BodyRaisingMode where
  | temporalReturnToMortalLife
  | glorifiedImperishableSpiritualBody
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
Competing post-mortem anthropologies contrasted in `CCC 990, 996, 1013`: orthodox
once-for-all pilgrimage ending in bodily resurrection vs. disembodied survivalism
or successive-reincarnation cycles.
-/
inductive PostMortemExpectancyAccount where
  | catholicOnceForAllBodilyResurrection
  | disembodiedSpiritualSurvivalOnly
  | reincarnationCycleAfterDeath
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
Classifier selecting strictly the orthodox once-for-all bodily resurrection account.
-/
def isOrthodoxPostMortemAccount : PostMortemExpectancyAccount → Bool
  | .catholicOnceForAllBodilyResurrection => true
  | _ => false

/--
@provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
Structural perspectives on human mortality (`CCC 1006, 1008..1010`): natural finite
transience, sin-entered curse, and Christ's obedient Paschal transformation.
-/
inductive DeathSignificanceFacet where
  | naturalTemporalTerminus
  | sinEnteredEnemyCurse
  | christObedientPaschalGain
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine (`CCC 988..1014`) -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY
Creedal culmination, Triune resurrection causality, fleshly corporeality, and
progressive OT-to-NT revelation (`CCC 988..995`), integrating `TrinitarianOntology`,
`CompositeHumanNature`, `SupernaturalLife`, `SacramentalConfig`, and `EschatologicalJudgment`.
-/
structure CreedalResurrectionAndRevelation where
  trinity : TrinitarianOntology
  humanNature : CompositeHumanNature
  eschatology : EschatologicalJudgment
  creedalFaithLife : SupernaturalLife
  eucharistPledgeCfg : SacramentalConfig
  raisingOp : trinity.OperationAdExtra
  stageAttested : ResurrectionRevelationStage → Prop
  /-- @provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY -/
  creedCulminatesInLastDayResurrectionAndLife : Bool
  /-- @provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY -/
  triuneResurrectionAgencyWithIndwellingSpirit :
    trinity.actsAdExtra trinity.father raisingOp ∧
    trinity.actsAdExtra trinity.son raisingOp ∧
    trinity.actsAdExtra trinity.holySpirit raisingOp ∧
    creedalFaithLife.isActive = true ∧
    creedalFaithLife.hope = true ∧
    creedalFaithLife.grace.indwellingTrinity = true ∧
    eschatology.isCanonical = true
  /-- @provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY -/
  fleshDenotesWeakMortalHumanReanimated :
    humanNature.isCanonical = true ∧
    humanNature.soulIsImmortal = true ∧
    humanNature.bodyReunitedAtResurrection = true ∧
    humanNature.bodyIsGood = true
  /-- @provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY -/
  resurrectionOfDeadEssentialToKerygmaFirstfruits : Bool
  /-- @provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY -/
  creatorOfWholeManAndCovenantFidelityHope : Bool
  maccabeanMartyrsConfessCreatorRaising : Bool
  /-- @provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY -/
  jesusRefutesSadduceesAsGodOfLiving : Bool
  /-- @provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY -/
  christPersonResurrectionAndEucharisticPledge :
    eucharistPledgeCfg.sacrament = .eucharist ∧
    eucharistPledgeCfg.isValid = true ∧
    eucharistPledgeCfg.isLicit = true ∧
    eucharistPledgeCfg.isFruitful = true ∧
    BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody
  foretellsOwnThirdDaySignOfJonah : Bool
  /-- @provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY -/
  apostolicMealsWithRisenLordGroundHope : Bool
  allThreeRevelationStagesAttested : ∀ s : ResurrectionRevelationStage, stageAttested s

/--
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
What, who, how, and when of bodily rising (`996..1001`), sacramental baptismal and
Eucharistic participation (`1002..1003`), and `R3_DEONTIC` respect for human bodies
(`1004`), grounded in `CompositeHumanNature`, `EschatologicalJudgment`,
`SacramentalConfig`, `HumanFreedom`, and `MoralAct`.
-/
structure BodilyRisingAndSacramentalParticipation where
  humanNature : CompositeHumanNature
  eschatology : EschatologicalJudgment
  baptismCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  believerFreedom : HumanFreedom
  respectHumanBodyAct : MoralAct
  desecrateBodyAct : MoralAct
  expectancyHeld : PostMortemExpectancyAccount → Prop
  /-- @provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY -/
  orthodoxAccountRejectsDisembodiedOrCyclicalRivals :
    expectancyHeld .catholicOnceForAllBodilyResurrection ∧
    (∀ a : PostMortemExpectancyAccount,
      isOrthodoxPostMortemAccount a = false → ¬ expectancyHeld a)
  /-- @provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY -/
  soulSeparationAwaitsAlmightyIncorruptibleReunion :
    humanNature.isCanonical = true ∧
    humanNature.soulIsFormOfBody = true ∧
    humanNature.bodyReunitedAtResurrection = true ∧
    eschatology.soulReunitedWithOwnBody = true
  /-- @provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY -/
  universalRaisingForLifeOrJudgment :
    eschatology.isCanonical = true ∧
    eschatology.bodilyResurrectionAllDead = true ∧
    eschatology.mechanicalUniversalismRejected = true
  /-- @provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY -/
  sameBorneBodyChangedIntoImperishableSpiritualBody : Bool
  /-- @provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY -/
  modeAccessibleOnlyByFaithYetForetastedInEucharist :
    eucharistCfg.sacrament = .eucharist ∧
    eucharistCfg.isValid = true ∧
    eucharistCfg.isLicit = true ∧
    eucharistCfg.isFruitful = true
  /-- @provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY -/
  definitiveRaisingAssociatedWithParousiaLastDay :
    eschatology.generalTiming = .generalFinalAtParousia ∧
    eschatology.generalIncludesBodilyResurrection = true
  /-- @provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY -/
  baptismalCoRisingAlreadyActiveInSpirit :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    baptismCfg.isLicit = true ∧
    baptismCfg.isFruitful = true
  /-- @provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY -/
  heavenlyLifeHiddenInChristNourishedByEucharist : Bool
  /-- @provenance ccc_id=1004 span=0..506 register=R3_DEONTIC -/
  bodyDignityRequiresRespectForSelfAndSufferingNeighbor :
    believerFreedom.isAuthenticExercise = true ∧
    respectHumanBodyAct.isDeliberate = true ∧
    respectHumanBodyAct.isIntegralGood = true ∧
    respectHumanBodyAct.evaluateObjective = .morallyGood ∧
    desecrateBodyAct.isDeliberate = true ∧
    desecrateBodyAct.object.isIntrinsicallyDisordered = true

/--
@provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Dying in Christ Jesus (`1005..1014`): soul-body departure, mortality vs. sin-entered
curse (`OriginalSinTransmission`), Christ's free obedient blessing, baptismal dying
completed in grace, once-for-all pilgrimage rejecting reincarnation, and `R4_PASTORAL`
preparation anchored in `ResurrectionPastoralAnchor`.
-/
structure DyingInChristDoctrine where
  originalSin : OriginalSinTransmission
  eschatology : EschatologicalJudgment
  baptismCfg : SacramentalConfig
  graceLife : SupernaturalLife
  christObedientFreedom : HumanFreedom
  vigilantConscienceAct : MoralAct
  unrepentedMortalSinAct : MoralAct
  pastoralAnchors : List ResurrectionPastoralAnchor
  deathFacetHeld : DeathSignificanceFacet → Prop
  /-- @provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY -/
  departureSeparatesSoulUntilResurrectionReunion :
    originalSin.humanNature.soulIsImmortal = true ∧
    originalSin.humanNature.bodyReunitedAtResurrection = true
  /-- @provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY -/
  dyingInGraceSharesLordDeathAndResurrection :
    graceLife.isActive = true ∧
    graceLife.grace.sanctifyingGrace = true
  /-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
  temporalMortalityLendsUrgencyToFulfillment : Bool
  /-- @provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY -/
  deathEnteredContraryToPlanAsSinConsequence :
    originalSin.isCanonical = true ∧
    originalSin.createdNatureRemainsGood = true
  godDestinedManImmunityPriorToSin : Bool
  deathRemainsLastEnemyToBeConquered : Bool
  /-- @provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY -/
  christFreeObedientSubmissionTurnsCurseToBlessing :
    christObedientFreedom.isAuthenticExercise = true ∧
    christObedientFreedom.cooperatingWithGrace = true
  /-- @provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY -/
  baptismalDyingWithChristCompletedInGrace :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    baptismCfg.isFruitful = true
  /-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
  godCallsBelieverToLovingObedienceInDeath : Bool
  /-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
  liturgyProclaimsLifeChangedNotEnded : Bool
  /-- @provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY -/
  pilgrimageEndsOnceForAllWithoutReincarnation :
    eschatology.isCanonical = true ∧
    eschatology.particularAppliesToImmortalSoulAtDeath = true
  noReturnToRepeatedEarthlyLives : Bool
  /-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
  pastoralVigilanceClearsConscienceAndGuardsAgainstSecondDeath :
    vigilantConscienceAct.isDeliberate = true ∧
    vigilantConscienceAct.isIntegralGood = true ∧
    vigilantConscienceAct.evaluateObjective = .morallyGood ∧
    unrepentedMortalSinAct.isDeliberate = true ∧
    unrepentedMortalSinAct.object.isIntrinsicallyDisordered = true
  pastoralIdsExact :
    pastoralAnchors.map (fun a => a.anchor.node.cccId) = [1007, 1011, 1012, 1014]
  allThreeDeathFacetsHeld : ∀ f : DeathSignificanceFacet, deathFacetHeld f

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Master Body doctrine for `P1_31_ResurrectionOfTheDead` (`CCC 988..1014`), keeping
uncovered *In Brief* nuances (`1015, 1017, 1018, 1019`) isolated as unassumed `Prop` slots.
-/
structure ResurrectionBodyDoctrine where
  creedalRev : CreedalResurrectionAndRevelation
  bodilyRising : BodilyRisingAndSacramentalParticipation
  dyingInChrist : DyingInChristDoctrine
  /-- Unassumed `Prop` bridge slots for `B32` gaps (`CCC 1015, 1017, 1018, 1019`). -/
  tertullianHingeAndWordMadeFleshRedemption : Prop
  lyonsIIDS854NumericalFleshAndTombCorruptibility : Prop
  adamicOriginalSinAttributionToBodilyDeath : Prop
  paschalDeathConquersDeathAndOpensSalvationToAll : Prop
  /-- Shared eschatological and anthropological carrier coherence across sub-structures. -/
  sharedEschatologyAligned :
    creedalRev.eschatology = bodilyRising.eschatology ∧
    bodilyRising.eschatology = dyingInChrist.eschatology
  sharedHumanNatureAligned :
    creedalRev.humanNature = bodilyRising.humanNature ∧
    bodilyRising.humanNature = dyingInChrist.originalSin.humanNature
  /-- Core Body boolean assertions (`CCC 988..1014`). -/
  bodyFlagsHold :
    creedalRev.creedCulminatesInLastDayResurrectionAndLife = true ∧
    creedalRev.resurrectionOfDeadEssentialToKerygmaFirstfruits = true ∧
    creedalRev.creatorOfWholeManAndCovenantFidelityHope = true ∧
    creedalRev.maccabeanMartyrsConfessCreatorRaising = true ∧
    creedalRev.jesusRefutesSadduceesAsGodOfLiving = true ∧
    creedalRev.foretellsOwnThirdDaySignOfJonah = true ∧
    creedalRev.apostolicMealsWithRisenLordGroundHope = true ∧
    bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true ∧
    bodilyRising.heavenlyLifeHiddenInChristNourishedByEucharist = true ∧
    dyingInChrist.temporalMortalityLendsUrgencyToFulfillment = true ∧
    dyingInChrist.godDestinedManImmunityPriorToSin = true ∧
    dyingInChrist.deathRemainsLastEnemyToBeConquered = true ∧
    dyingInChrist.godCallsBelieverToLovingObedienceInDeath = true ∧
    dyingInChrist.liturgyProclaimsLifeChangedNotEnded = true ∧
    dyingInChrist.noReturnToRepeatedEarthlyLives = true

/-! ## Section 4: Substantive Ontological, Sacramental, Deontic & Eschatological Theorems -/

/--
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
Trinitarian inseparability and hylomorphic anthropology coherence (`CCC 989..990, 997, 1008`):
1. Father, Son, and Holy Spirit remain three distinct consubstantial Persons acting
   inseparably in raising the dead (`ousia_identity_does_not_collapse_hypostases`);
2. Composite human nature blocks substance dualism and affirms soul-body reunion;
3. Sin-entered death wounds without annihilating created bodily goodness (`originalSin_blocks_pelagian_and_total_depravity`).
-/
theorem resurrection_trinitarian_and_hylomorphic_coherence
    (B : ResurrectionBodyDoctrine) :
    (B.creedalRev.trinity.father ≠ B.creedalRev.trinity.son ∧
     B.creedalRev.trinity.son ≠ B.creedalRev.trinity.holySpirit ∧
     B.creedalRev.trinity.actsAdExtra B.creedalRev.trinity.father B.creedalRev.raisingOp ∧
     B.creedalRev.trinity.actsAdExtra B.creedalRev.trinity.son B.creedalRev.raisingOp ∧
     B.creedalRev.trinity.actsAdExtra B.creedalRev.trinity.holySpirit B.creedalRev.raisingOp) ∧
    (B.creedalRev.humanNature.formsSingleHumanNature = true ∧
     B.creedalRev.humanNature.soulIsFormOfBody = true ∧
     B.creedalRev.humanNature.soulOrigin = .immediateCreationByGod ∧
     B.creedalRev.humanNature.bodyReunitedAtResurrection = true) ∧
    (B.dyingInChrist.originalSin.createdNatureRemainsGood = true ∧
     B.dyingInChrist.originalSin.humanNature.bodyIsGood = true) := by
  have htri := ousia_identity_does_not_collapse_hypostases B.creedalRev.trinity
  have hact := B.creedalRev.triuneResurrectionAgencyWithIndwellingSpirit
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism
    B.creedalRev.humanNature B.creedalRev.fleshDenotesWeakMortalHumanReanimated.1
  have hsin := originalSin_privation_preserves_nature_goodness
    B.dyingInChrist.originalSin B.dyingInChrist.deathEnteredContraryToPlanAsSinConsequence.1
  exact ⟨⟨htri.2.2.1, htri.2.2.2.1, hact.1, hact.2.1, hact.2.2.1⟩,
    ⟨hhum.1, hhum.2.1, hhum.2.2.1, B.creedalRev.fleshDenotesWeakMortalHumanReanimated.2.2.1⟩,
    ⟨hsin.2.1, hsin.2.2.2⟩⟩

/--
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
Eschatological non-collapse theorem (`CCC 996, 998, 1001, 1013`):
1. Rejects both mere disembodied survivalism (`996`) and post-mortem reincarnation (`1013`);
2. Preserves distinctness of particular death-judgment vs. general Parousia resurrection;
3. Affirms universal bodily raising while refuting mechanical universalism (`eschatology_blocks_resurrection_denial_and_mechanical_universalism`).
-/
theorem resurrection_blocks_dualism_reincarnation_and_universalism
    (B : ResurrectionBodyDoctrine) :
    (B.bodilyRising.expectancyHeld .catholicOnceForAllBodilyResurrection ∧
     ¬ B.bodilyRising.expectancyHeld .disembodiedSpiritualSurvivalOnly ∧
     ¬ B.bodilyRising.expectancyHeld .reincarnationCycleAfterDeath) ∧
    (B.bodilyRising.eschatology.particularTiming ≠ B.bodilyRising.eschatology.generalTiming ∧
     B.bodilyRising.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
     B.bodilyRising.eschatology.bodilyResurrectionAllDead = true ∧
     B.bodilyRising.eschatology.soulReunitedWithOwnBody = true ∧
     ¬ (∀ diesInGrace fullyPurified : Bool,
         (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
           .eternalBeatitudeHeaven)) := by
  have hacc := B.bodilyRising.orthodoxAccountRejectsDisembodiedOrCyclicalRivals
  have hdist := particular_vs_final_judgment_distinct
    B.bodilyRising.eschatology B.bodilyRising.universalRaisingForLifeOrJudgment.1
  have hesch := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    B.bodilyRising.eschatology B.bodilyRising.universalRaisingForLifeOrJudgment.1
  exact ⟨⟨hacc.1,
    hacc.2 .disembodiedSpiritualSurvivalOnly rfl,
    hacc.2 .reincarnationCycleAfterDeath rfl⟩,
    ⟨hdist.1, hesch.1, hesch.2.1, hesch.2.2.1, hesch.2.2.2.1⟩⟩

/--
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Sacramental participation and `R3_DEONTIC` bodily ethics theorem (`CCC 994, 1000, 1002, 1004, 1014`):
1. Baptism and Eucharist remain valid *ex opere operato* independently of minister grace,
   with Baptism imprinting an indelible non-repeatable character;
2. `Kernel.Deontic` evaluates respect for one's own and neighbors' bodies (`1004`) and
   vigilant conscience preparation (`1014`) as `.morallyGood`, whereas bodily desecration
   and unrepented mortal sin evaluate `.morallyEvil`;
3. All `4` `R4_PASTORAL` anchors (`1007, 1011, 1012, 1014`) remain verified.
-/
theorem resurrection_sacramental_and_deontic_coherence
    (B : ResurrectionBodyDoctrine) (g : Bool) :
    (({ B.bodilyRising.baptismCfg with
        minister := { B.bodilyRising.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.bodilyRising.eucharistCfg with
        minister := { B.bodilyRising.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament B.bodilyRising.baptismCfg).character.indelible = true ∧
     SacramentKind.baptism.hasCharacter = true ∧
     SacramentKind.eucharist.hasCharacter = false) ∧
    (B.bodilyRising.respectHumanBodyAct.evaluateObjective = .morallyGood ∧
     B.dyingInChrist.vigilantConscienceAct.evaluateObjective = .morallyGood ∧
     B.bodilyRising.desecrateBodyAct.evaluateObjective = .morallyEvil ∧
     B.dyingInChrist.unrepentedMortalSinAct.evaluateObjective = .morallyEvil) ∧
    B.dyingInChrist.pastoralAnchors.map (fun a => a.anchor.node.cccId) = [1007, 1011, 1012, 1014] := by
  have hb := B.bodilyRising.baptismalCoRisingAlreadyActiveInSpirit
  have heu := B.bodilyRising.modeAccessibleOnlyByFaithYetForetastedInEucharist
  have hvb := valid_independent_of_minister_holiness B.bodilyRising.baptismCfg g
  have hve := valid_independent_of_minister_holiness B.bodilyRising.eucharistCfg g
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hb.1 hb.2.1
  have hbod := B.bodilyRising.bodyDignityRequiresRespectForSelfAndSufferingNeighbor
  have hvig := B.dyingInChrist.pastoralVigilanceClearsConscienceAndGuardsAgainstSecondDeath
  have hev1 := intrinsic_evil_object_never_good B.bodilyRising.desecrateBodyAct hbod.2.2.2.2.1 hbod.2.2.2.2.2
  have hev2 := intrinsic_evil_object_never_good B.dyingInChrist.unrepentedMortalSinAct hvig.2.2.2.1 hvig.2.2.2.2
  refine ⟨⟨?_, ?_, hch.2.1, rfl, rfl⟩, ⟨hbod.2.2.2.1, hvig.2.2.1, hev1, hev2⟩, B.dyingInChrist.pastoralIdsExact⟩
  · rw [hvb, hb.2.1]
  · rw [hve, heu.2.1]

/-! ## Section 5: *In Brief* `B32` Targets (`1015..1019`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
*In Brief* `CCC 1015` (`B32`): bodily flesh as salvation's hinge (Tertullian), professing
God as flesh's creator, the Word incarnate to redeem flesh, and flesh's resurrection
fulfilling both creation and redemption.
-/
structure InBrief1015 (B : ResurrectionBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY -/
  fleshCreationRedemptionAndResurrectionFulfillment :
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true ∧
    B.creedalRev.creatorOfWholeManAndCovenantFidelityHope = true ∧
    B.creedalRev.humanNature.bodyIsGood = true ∧
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true ∧
    B.tertullianHingeAndWordMadeFleshRedemption

/--
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
*In Brief* `CCC 1016` (`B32`): death separates soul from body, while at the last-day
resurrection God grants incorruptible bodily life by reuniting soul and body on the
pattern of the forever risen Christ.
-/
structure InBrief1016 (B : ResurrectionBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY -/
  soulSeparationAndLastDayIncorruptibleReunion :
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true ∧
    B.bodilyRising.humanNature.soulIsImmortal = true ∧
    B.bodilyRising.humanNature.bodyReunitedAtResurrection = true ∧
    B.bodilyRising.eschatology.soulReunitedWithOwnBody = true ∧
    B.bodilyRising.eschatology.bodilyResurrectionAllDead = true ∧
    B.bodilyRising.eschatology.generalTiming = .generalFinalAtParousia

/--
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
*In Brief* `CCC 1017` (`B32`): conciliar confession (`Lyons II DS 854`) of rising in the
presently borne flesh, transformed from tomb corruptibility into an imperishable
spiritual body (`1 Cor 15:42-44`).
-/
structure InBrief1017 (B : ResurrectionBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY -/
  numericalFleshIdentityAndSpiritualTransformation :
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true ∧
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true ∧
    B.lyonsIIDS854NumericalFleshAndTombCorruptibility

/--
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
*In Brief* `CCC 1018` (`B32`): bodily mortality as penalty stemming specifically from
original sin (`GS 18` immunity lost through primal transgression).
-/
structure InBrief1018 (B : ResurrectionBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY -/
  bodilyDeathPenaltyOfOriginalSin :
    B.dyingInChrist.originalSin.isCanonical = true ∧
    B.dyingInChrist.godDestinedManImmunityPriorToSin = true ∧
    B.adamicOriginalSinAttributionToBodilyDeath

/--
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
*In Brief* `CCC 1019` (`B32`): the Eternal Son freely endured death in complete filial
obedience, thereby conquering death and opening salvation to all humanity.
-/
structure InBrief1019 (B : ResurrectionBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY -/
  sonFreeObedientDeathConqueredDeathForAll :
    B.dyingInChrist.christObedientFreedom.isAuthenticExercise = true ∧
    B.dyingInChrist.christObedientFreedom.cooperatingWithGrace = true ∧
    B.dyingInChrist.deathRemainsLastEnemyToBeConquered = true ∧
    B.paschalDeathConquersDeathAndOpensSalvationToAll

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_32` (`B32`: `CCC 1015..1019`).
-/
structure B32InBrief (B : ResurrectionBodyDoctrine) : Prop where
  ib1015 : InBrief1015 B
  ib1016 : InBrief1016 B
  ib1017 : InBrief1017 B
  ib1018 : InBrief1018 B
  ib1019 : InBrief1019 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
Bridge `1015`: supplies Tertullian's *caro salutis est cardo* formula and the explicit
Incarnation premise (Logos assuming flesh to redeem bodily nature) bridging `988, 990, 992` to `1015`.
-/
structure Bridge1015_TertullianHingeAndWordMadeFlesh
    (B : ResurrectionBodyDoctrine) : Prop where
  creationAndResurrectionToTertullianAndIncarnation :
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true →
    B.creedalRev.creatorOfWholeManAndCovenantFidelityHope = true →
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true →
    B.tertullianHingeAndWordMadeFleshRedemption

/--
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
Bridge `1017`: supplies the explicit Council of Lyons II (`DS 854`) citation and tomb
sowing formulation (`1 Cor 15:42-44`) beyond `999`'s general `1 Cor 15` citation.
-/
structure Bridge1017_LyonsIIDS854NumericalFlesh
    (B : ResurrectionBodyDoctrine) : Prop where
  paulineTransformationToLyonsIIDS854 :
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true →
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true →
    B.lyonsIIDS854NumericalFleshAndTombCorruptibility

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
Bridge `1018`: explicitly identifies `1008`'s "man's sin" (`GS 18`) with the technical
Adamic doctrine of original sin (`CCC 376, 401` cross-referenced in `1008`'s margin).
-/
structure Bridge1018_OriginalSinDeathAttribution
    (B : ResurrectionBodyDoctrine) : Prop where
  sinConsequenceToOriginalSinAttribution :
    B.dyingInChrist.originalSin.isCanonical = true →
    B.dyingInChrist.godDestinedManImmunityPriorToSin = true →
    B.adamicOriginalSinAttributionToBodilyDeath

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Bridge `1019`: extends `1009..1010`'s curse-to-blessing obedience into universal Paschal
victory conquering death and opening salvation to all human persons.
-/
structure Bridge1019_UniversalDeathConquest
    (B : ResurrectionBodyDoctrine) : Prop where
  obedientDeathToUniversalSalvificConquest :
    B.dyingInChrist.christObedientFreedom.isAuthenticExercise = true →
    B.dyingInChrist.deathRemainsLastEnemyToBeConquered = true →
    B.paschalDeathConquersDeathAndOpensSalvationToAll

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for `B32` (`1015, 1017, 1018, 1019`).
-/
structure ResurrectionInBriefBridges
    (B : ResurrectionBodyDoctrine) : Prop where
  b1015 : Bridge1015_TertullianHingeAndWordMadeFlesh B
  b1017 : Bridge1017_LyonsIIDS854NumericalFlesh B
  b1018 : Bridge1018_OriginalSinDeathAttribution B
  b1019 : Bridge1019_UniversalDeathConquest B

/-! ### Direct Entailment (`1016`), Direct Cores (`1015, 1017..1019`) & Bridged Entailments -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
Direct Body core of `CCC 1015` (zero external bridges): last-day resurrection hope,
Creator of whole body-soul nature, bodily goodness, and fleshly reunion (`988, 990, 992`).
-/
theorem body_directly_entails_inBrief1015_core (B : ResurrectionBodyDoctrine) :
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true ∧
    B.creedalRev.creatorOfWholeManAndCovenantFidelityHope = true ∧
    B.creedalRev.humanNature.bodyIsGood = true ∧
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true :=
  ⟨B.bodyFlagsHold.1,
   B.bodyFlagsHold.2.2.1,
   B.creedalRev.fleshDenotesWeakMortalHumanReanimated.2.2.2,
   B.creedalRev.fleshDenotesWeakMortalHumanReanimated.2.2.1⟩

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
Full entailment of `CCC 1015` isolating `Bridge1015_TertullianHingeAndWordMadeFlesh`.
-/
theorem body_entails_inBrief1015 (B : ResurrectionBodyDoctrine)
    (hbr : Bridge1015_TertullianHingeAndWordMadeFlesh B) :
    InBrief1015 B :=
  have hc := body_directly_entails_inBrief1015_core B
  { fleshCreationRedemptionAndResurrectionFulfillment :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.creationAndResurrectionToTertullianAndIncarnation hc.1 hc.2.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 989, 997, 998, 1001, 1005` directly
entail `InBrief1016` (death soul-body separation followed by last-day incorruptible
reunion of all the dead patterned on Christ).
-/
theorem body_directly_entails_inBrief1016 (B : ResurrectionBodyDoctrine) :
    InBrief1016 B :=
  have h997 := B.bodilyRising.soulSeparationAwaitsAlmightyIncorruptibleReunion
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism
    B.bodilyRising.humanNature h997.1
  { soulSeparationAndLastDayIncorruptibleReunion :=
      ⟨B.bodyFlagsHold.1,
       hhum.2.2.2.2.2.2.2,
       h997.2.2.1,
       h997.2.2.2,
       B.bodilyRising.universalRaisingForLifeOrJudgment.2.1,
       B.bodilyRising.definitiveRaisingAssociatedWithParousiaLastDay.1⟩ }

/--
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
Direct Body core of `CCC 1017` (zero external bridges): bodily reunion and
transformation into an imperishable spiritual body (`990, 999`).
-/
theorem body_directly_entails_inBrief1017_core (B : ResurrectionBodyDoctrine) :
    B.creedalRev.humanNature.bodyReunitedAtResurrection = true ∧
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true :=
  ⟨B.creedalRev.fleshDenotesWeakMortalHumanReanimated.2.2.1,
   B.bodyFlagsHold.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
Full entailment of `CCC 1017` isolating `Bridge1017_LyonsIIDS854NumericalFlesh`.
-/
theorem body_entails_inBrief1017 (B : ResurrectionBodyDoctrine)
    (hbr : Bridge1017_LyonsIIDS854NumericalFlesh B) :
    InBrief1017 B :=
  have hc := body_directly_entails_inBrief1017_core B
  { numericalFleshIdentityAndSpiritualTransformation :=
      ⟨hc.1, hc.2, hbr.paulineTransformationToLyonsIIDS854 hc.1 hc.2⟩ }

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
Direct Body core of `CCC 1018` (zero external bridges): canonical original-sin
transmission and pre-lapsarian immunity from bodily death (`1008`).
-/
theorem body_directly_entails_inBrief1018_core (B : ResurrectionBodyDoctrine) :
    B.dyingInChrist.originalSin.isCanonical = true ∧
    B.dyingInChrist.godDestinedManImmunityPriorToSin = true :=
  ⟨B.dyingInChrist.deathEnteredContraryToPlanAsSinConsequence.1,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
Full entailment of `CCC 1018` isolating `Bridge1018_OriginalSinDeathAttribution`.
-/
theorem body_entails_inBrief1018 (B : ResurrectionBodyDoctrine)
    (hbr : Bridge1018_OriginalSinDeathAttribution B) :
    InBrief1018 B :=
  have hc := body_directly_entails_inBrief1018_core B
  { bodilyDeathPenaltyOfOriginalSin :=
      ⟨hc.1, hc.2, hbr.sinConsequenceToOriginalSinAttribution hc.1 hc.2⟩ }

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Direct Body core of `CCC 1019` (zero external bridges): Christ's authentic, free,
grace-cooperating submission to death and death's status as conquered enemy (`1008..1009`).
-/
theorem body_directly_entails_inBrief1019_core (B : ResurrectionBodyDoctrine) :
    B.dyingInChrist.christObedientFreedom.isAuthenticExercise = true ∧
    B.dyingInChrist.christObedientFreedom.cooperatingWithGrace = true ∧
    B.dyingInChrist.deathRemainsLastEnemyToBeConquered = true :=
  ⟨B.dyingInChrist.christFreeObedientSubmissionTurnsCurseToBlessing.1,
   B.dyingInChrist.christFreeObedientSubmissionTurnsCurseToBlessing.2,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Full entailment of `CCC 1019` isolating `Bridge1019_UniversalDeathConquest`.
-/
theorem body_entails_inBrief1019 (B : ResurrectionBodyDoctrine)
    (hbr : Bridge1019_UniversalDeathConquest B) :
    InBrief1019 B :=
  have hc := body_directly_entails_inBrief1019_core B
  { sonFreeObedientDeathConqueredDeathForAll :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.obedientDeathToUniversalSalvificConquest hc.1 hc.2.2⟩ }

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Master entailment deriving `B32InBrief B` (`CCC 1015..1019`) from `ResurrectionBodyDoctrine`
plus explicit unassumed bridge hypotheses (and zero bridges for `1016`).
-/
theorem body_entails_b32_inBrief (B : ResurrectionBodyDoctrine)
    (hbr : ResurrectionInBriefBridges B) :
    B32InBrief B :=
  { ib1015 := body_entails_inBrief1015 B hbr.b1015
    ib1016 := body_directly_entails_inBrief1016 B
    ib1017 := body_entails_inBrief1017 B hbr.b1017
    ib1018 := body_entails_inBrief1018 B hbr.b1018
    ib1019 := body_entails_inBrief1019 B hbr.b1019 }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private def witnessResurrectionCreature : CreatureDomain :=
  { label := "CompositeMortalHumanity"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessResurrectionTrinity : TrinitarianOntology where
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

private def witnessResurrectionHuman : CompositeHumanNature :=
  { creatureProfile := witnessResurrectionCreature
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

private def witnessResurrectionOriginalSin : OriginalSinTransmission :=
  { humanNature := witnessResurrectionHuman
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

private def witnessResurrectionEschatology : EschatologicalJudgment where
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

private def witnessResurrectionLife : SupernaturalLife :=
  { grace :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def mkResurrectionSacramentCfg (k : SacramentKind) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .holyOrders => .bishop
    | _ => .priest
  let signStr : String :=
    match k with
    | .baptism => "water"
    | .eucharist => "breadAndWine"
    | _ => "sacramentalSign"
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := signStr }
    form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
    minister :=
      { role := role
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "paschalParticipation"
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
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

private def mkResurrectionGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkResurrectionEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Constructive inhabited model witness for `ResurrectionBodyDoctrine` with multi-element
carriers (`|DivineHypostasis| = 3`, `|ResurrectionRevelationStage| = 3`,
`|BodyRaisingMode| = 2`, `|PostMortemExpectancyAccount| = 3`, `|DeathSignificanceFacet| = 3`,
`|JudgmentKind| = 2`, `|ParticularOutcome| = 3`, `|FinalEschatologicalState| = 2`),
satisfying all Body assertions (`CCC 988..1014`) while setting all four unassumed
*In Brief* bridge slots (`1015, 1017, 1018, 1019`) strictly to `False`.
-/
def canonicalResurrectionWitness : ResurrectionBodyDoctrine where
  creedalRev :=
    { trinity := witnessResurrectionTrinity
      humanNature := witnessResurrectionHuman
      eschatology := witnessResurrectionEschatology
      creedalFaithLife := witnessResurrectionLife
      eucharistPledgeCfg := mkResurrectionSacramentCfg .eucharist
      raisingOp := ()
      stageAttested := fun _ => True
      creedCulminatesInLastDayResurrectionAndLife := true
      triuneResurrectionAgencyWithIndwellingSpirit :=
        ⟨trivial, trivial, trivial, rfl, rfl, rfl, rfl⟩
      fleshDenotesWeakMortalHumanReanimated := ⟨rfl, rfl, rfl, rfl⟩
      resurrectionOfDeadEssentialToKerygmaFirstfruits := true
      creatorOfWholeManAndCovenantFidelityHope := true
      maccabeanMartyrsConfessCreatorRaising := true
      jesusRefutesSadduceesAsGodOfLiving := true
      christPersonResurrectionAndEucharisticPledge :=
        ⟨rfl, rfl, rfl, rfl, (by intro h; cases h)⟩
      foretellsOwnThirdDaySignOfJonah := true
      apostolicMealsWithRisenLordGroundHope := true
      allThreeRevelationStagesAttested := fun _ => trivial }
  bodilyRising :=
    { humanNature := witnessResurrectionHuman
      eschatology := witnessResurrectionEschatology
      baptismCfg := mkResurrectionSacramentCfg .baptism
      eucharistCfg := mkResurrectionSacramentCfg .eucharist
      believerFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      respectHumanBodyAct :=
        mkResurrectionGoodAct "honorOwnAndSufferingNeighborBody" "glorifyGodInBody" "templeOfSpirit"
      desecrateBodyAct :=
        mkResurrectionEvilAct "desecrateHumanBody" "rejectBodyDignity" "bodilyHarm"
      expectancyHeld := fun a => a = .catholicOnceForAllBodilyResurrection
      orthodoxAccountRejectsDisembodiedOrCyclicalRivals :=
        ⟨rfl, fun a hbad ha => by subst ha; cases hbad⟩
      soulSeparationAwaitsAlmightyIncorruptibleReunion := ⟨rfl, rfl, rfl, rfl⟩
      universalRaisingForLifeOrJudgment := ⟨rfl, rfl, rfl⟩
      sameBorneBodyChangedIntoImperishableSpiritualBody := true
      modeAccessibleOnlyByFaithYetForetastedInEucharist := ⟨rfl, rfl, rfl, rfl⟩
      definitiveRaisingAssociatedWithParousiaLastDay := ⟨rfl, rfl⟩
      baptismalCoRisingAlreadyActiveInSpirit := ⟨rfl, rfl, rfl, rfl⟩
      heavenlyLifeHiddenInChristNourishedByEucharist := true
      bodyDignityRequiresRespectForSelfAndSufferingNeighbor :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  dyingInChrist :=
    { originalSin := witnessResurrectionOriginalSin
      eschatology := witnessResurrectionEschatology
      baptismCfg := mkResurrectionSacramentCfg .baptism
      graceLife := witnessResurrectionLife
      christObedientFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      vigilantConscienceAct :=
        mkResurrectionGoodAct "clearConscienceVigilance" "dieInHolyWill" "deathPreparation"
      unrepentedMortalSinAct :=
        mkResurrectionEvilAct "persistInMortalSin" "refuseRepentance" "secondDeathRisk"
      pastoralAnchors := resurrectionPastoralAnchors
      deathFacetHeld := fun _ => True
      departureSeparatesSoulUntilResurrectionReunion := ⟨rfl, rfl⟩
      dyingInGraceSharesLordDeathAndResurrection := ⟨rfl, rfl⟩
      temporalMortalityLendsUrgencyToFulfillment := true
      deathEnteredContraryToPlanAsSinConsequence := ⟨rfl, rfl⟩
      godDestinedManImmunityPriorToSin := true
      deathRemainsLastEnemyToBeConquered := true
      christFreeObedientSubmissionTurnsCurseToBlessing := ⟨rfl, rfl⟩
      baptismalDyingWithChristCompletedInGrace := ⟨rfl, rfl, rfl⟩
      godCallsBelieverToLovingObedienceInDeath := true
      liturgyProclaimsLifeChangedNotEnded := true
      pilgrimageEndsOnceForAllWithoutReincarnation := ⟨rfl, rfl⟩
      noReturnToRepeatedEarthlyLives := true
      pastoralVigilanceClearsConscienceAndGuardsAgainstSecondDeath :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      pastoralIdsExact := rfl
      allThreeDeathFacetsHeld := fun _ => trivial }
  tertullianHingeAndWordMadeFleshRedemption := False
  lyonsIIDS854NumericalFleshAndTombCorruptibility := False
  adamicOriginalSinAttributionToBodilyDeath := False
  paschalDeathConquersDeathAndOpensSalvationToAll := False
  sharedEschatologyAligned := ⟨rfl, rfl⟩
  sharedHumanNatureAligned := ⟨rfl, rfl⟩
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalResurrectionWitness`:
1. Multi-element domain distinctness (`|D| > 1`) across Trinitarian hypostases,
   `PostMortemExpectancyAccount`, `JudgmentKind`, `ParticularOutcome`, `FinalEschatologicalState`,
   and distinct `MoralAct` values;
2. Direct *In Brief* entailment (`InBrief1016`) and all direct Body cores
   (`1015_core, 1017_core, 1018_core, 1019_core`) hold constructively with zero bridges;
3. Bridge-dependent *In Brief* conclusions (`InBrief1015, InBrief1017, InBrief1018, InBrief1019`)
   strictly fail without their explicit unassumed bridge hypotheses.
-/
theorem canonicalResurrectionWitness_nontrivial_and_unsmoothed :
    (∃ h1 h2 : canonicalResurrectionWitness.creedalRev.trinity.DivineHypostasis, h1 ≠ h2) ∧
    (PostMortemExpectancyAccount.catholicOnceForAllBodilyResurrection ≠
      .reincarnationCycleAfterDeath) ∧
    (canonicalResurrectionWitness.bodilyRising.eschatology.particularTiming ≠
      canonicalResurrectionWitness.bodilyRising.eschatology.generalTiming) ∧
    (canonicalResurrectionWitness.bodilyRising.respectHumanBodyAct ≠
      canonicalResurrectionWitness.bodilyRising.desecrateBodyAct) ∧
    InBrief1016 canonicalResurrectionWitness ∧
    (canonicalResurrectionWitness.creedalRev.humanNature.bodyIsGood = true ∧
      canonicalResurrectionWitness.dyingInChrist.originalSin.isCanonical = true ∧
      canonicalResurrectionWitness.dyingInChrist.christObedientFreedom.isAuthenticExercise = true) ∧
    ¬ InBrief1015 canonicalResurrectionWitness ∧
    ¬ InBrief1017 canonicalResurrectionWitness ∧
    ¬ InBrief1018 canonicalResurrectionWitness ∧
    ¬ InBrief1019 canonicalResurrectionWitness := by
  have htri := resurrection_trinitarian_and_hylomorphic_coherence canonicalResurrectionWitness
  have hesch := resurrection_blocks_dualism_reincarnation_and_universalism canonicalResurrectionWitness
  have hdeo := resurrection_sacramental_and_deontic_coherence canonicalResurrectionWitness false
  have hc15 := body_directly_entails_inBrief1015_core canonicalResurrectionWitness
  have hc18 := body_directly_entails_inBrief1018_core canonicalResurrectionWitness
  have hc19 := body_directly_entails_inBrief1019_core canonicalResurrectionWitness
  refine ⟨⟨canonicalResurrectionWitness.creedalRev.trinity.father,
      canonicalResurrectionWitness.creedalRev.trinity.son, htri.1.1⟩,
    (by intro h; cases h), hesch.2.1, ?_,
    body_directly_entails_inBrief1016 canonicalResurrectionWitness,
    ⟨hc15.2.2.1, hc18.1, hc19.1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro heq
    have hgood : ObjectiveMorality.morallyGood = .morallyEvil := by
      calc ObjectiveMorality.morallyGood
          = canonicalResurrectionWitness.bodilyRising.respectHumanBodyAct.evaluateObjective :=
              hdeo.2.1.1.symm
        _ = canonicalResurrectionWitness.bodilyRising.desecrateBodyAct.evaluateObjective := by
              rw [heq]
        _ = ObjectiveMorality.morallyEvil := hdeo.2.1.2.2.1
    cases hgood
  · intro h15; exact h15.fleshCreationRedemptionAndResurrectionFulfillment.2.2.2.2
  · intro h17; exact h17.numericalFleshIdentityAndSpiritualTransformation.2.2
  · intro h18; exact h18.bodilyDeathPenaltyOfOriginalSin.2.2
  · intro h19; exact h19.sonFreeObedientDeathConqueredDeathForAll.2.2.2

end FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead
