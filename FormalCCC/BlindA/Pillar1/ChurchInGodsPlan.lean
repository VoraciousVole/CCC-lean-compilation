import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_24_ChurchInGodsPlan`
(`CCC 748..780`):
- Tier 2 cluster (`33/33` paragraphs: `27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
  `0 R3_DEONTIC`, `6 R4_PASTORAL`; secondary registers: `6 R1_ONTOLOGY`
  [`753..758`], `8 R2_SACRAMENTAL` [`752, 765, 766, 774, 775, 776, 777, 780`],
  `1 R3_DEONTIC` [`768`], and `2 R4_PASTORAL` [`771, 773`]), aligned with
  `inBriefBlock_25` (`B25`: `bodyIds = 751..776`, `inBriefIds = 777..780`, plus
  Article 9 introductory frame `748..750`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `6` `R4_PASTORAL` nodes (`753..758`)
  paired with secondary `R1_ONTOLOGY` Christocentric imagery integration.
- Substantive formalization of all `27` `R1_ONTOLOGY` paragraphs via `Kernel.Core`,
  `Kernel.Ontology`, `Kernel.CreedExt` (`HypostaticUnion`, `EcclesialCommunion`,
  `PrivatioBoni`, `EschatologicalJudgment`), `Kernel.Sacramental`, and
  `Kernel.Deontic`:
  1. Christological and Pneumatological dependency plus Creedal distinction (`748..750`);
  2. Etymology (`ekklesia`/`kyriake`) and threefold ecclesial mode (`751..752`);
  3. Eternal Trinitarian plan, cosmic teleology, and sin-chaos response (`759..761`);
  4. Abrahamic and Mosaic covenant preparation vs. prophetic infidelity (`762`);
  5. Christological inauguration, little flock, Twelve/Peter, Cross birth (`763..766`);
  6. Pentecostal manifestation, charity precepts, and eschatological trials (`767..769`);
  7. Historical-transcendent mystery, human-divine hierarchy, Marian holiness,
     seven-sacrament instrumentality, and universal unity sacrament (`770..776`).
- *In Brief* entailment analysis (`B25: 777..780`): direct zero-bridge entailments
  for `779` and `780`, alongside direct Body cores and explicit unassumed `Prop`
  bridges for `777` and `778`.

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.ChurchInGodsPlan

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 33 Structural Nodes & Register Checks (`CCC 748..780`) -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
Cluster descriptor for `P1_24_ChurchInGodsPlan` (`CCC 748..780`, Tier 2).
-/
def clusterRef_P1_24 : ClusterRef :=
  { clusterId := "P1_24_ChurchInGodsPlan"
    pillar := 1
    startId := 748
    endId := 780
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen14 : p1Chunk14.length = 50 := p1Chunk14_len
private theorem hLen15 : p1Chunk15.length = 50 := p1Chunk15_len

private theorem mem_chunk14_valid {idx : Nat} (h : idx < p1Chunk14.length) :
    nodeValid (p1Chunk14[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk14_valid _ (List.getElem_mem h)

private theorem mem_chunk15_valid {idx : Nat} (h : idx < p1Chunk15.length) :
    nodeValid (p1Chunk15[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk15_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY -/
def node748 : ParagraphNode := p1Chunk14[47]'(by rw [hLen14]; omega)
/-- @provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY -/
def node749 : ParagraphNode := p1Chunk14[48]'(by rw [hLen14]; omega)
/-- @provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY -/
def node750 : ParagraphNode := p1Chunk14[49]'(by rw [hLen14]; omega)
/-- @provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY -/
def node751 : ParagraphNode := p1Chunk15[0]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY -/
def node752 : ParagraphNode := p1Chunk15[1]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=753 span=0..540 register=R4_PASTORAL -/
def node753 : ParagraphNode := p1Chunk15[2]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=754 span=0..361 register=R4_PASTORAL -/
def node754 : ParagraphNode := p1Chunk15[3]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=755 span=0..486 register=R4_PASTORAL -/
def node755 : ParagraphNode := p1Chunk15[4]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=756 span=0..858 register=R4_PASTORAL -/
def node756 : ParagraphNode := p1Chunk15[5]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=757 span=0..355 register=R4_PASTORAL -/
def node757 : ParagraphNode := p1Chunk15[6]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=758 span=0..149 register=R4_PASTORAL -/
def node758 : ParagraphNode := p1Chunk15[7]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY -/
def node759 : ParagraphNode := p1Chunk15[8]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY -/
def node760 : ParagraphNode := p1Chunk15[9]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY -/
def node761 : ParagraphNode := p1Chunk15[10]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=762 span=0..493 register=R1_ONTOLOGY -/
def node762 : ParagraphNode := p1Chunk15[11]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=763 span=0..440 register=R1_ONTOLOGY -/
def node763 : ParagraphNode := p1Chunk15[12]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY -/
def node764 : ParagraphNode := p1Chunk15[13]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY -/
def node765 : ParagraphNode := p1Chunk15[14]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY -/
def node766 : ParagraphNode := p1Chunk15[15]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY -/
def node767 : ParagraphNode := p1Chunk15[16]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY -/
def node768 : ParagraphNode := p1Chunk15[17]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY -/
def node769 : ParagraphNode := p1Chunk15[18]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY -/
def node770 : ParagraphNode := p1Chunk15[19]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY -/
def node771 : ParagraphNode := p1Chunk15[20]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=772 span=0..380 register=R1_ONTOLOGY -/
def node772 : ParagraphNode := p1Chunk15[21]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY -/
def node773 : ParagraphNode := p1Chunk15[22]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY -/
def node774 : ParagraphNode := p1Chunk15[23]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY -/
def node775 : ParagraphNode := p1Chunk15[24]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY -/
def node776 : ParagraphNode := p1Chunk15[25]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY -/
def node777 : ParagraphNode := p1Chunk15[26]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY -/
def node778 : ParagraphNode := p1Chunk15[27]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY -/
def node779 : ParagraphNode := p1Chunk15[28]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY -/
def node780 : ParagraphNode := p1Chunk15[29]'(by rw [hLen15]; omega)

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
Introductory Article 9 triad (`CCC 748..750`) framing ecclesiology in Christ and Spirit.
-/
def article9IntroNodes : List ParagraphNode :=
  [node748, node749, node750]

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
Body nodes of `inBriefBlock_25` (`CCC 751..776`, `26` nodes).
-/
def b25BodyNodes : List ParagraphNode :=
  [node751, node752, node753, node754, node755, node756, node757, node758, node759,
   node760, node761, node762, node763, node764, node765, node766, node767, node768,
   node769, node770, node771, node772, node773, node774, node775, node776]

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
*In Brief* nodes of `inBriefBlock_25` (`CCC 777..780`, `4` nodes).
-/
def b25InBriefNodes : List ParagraphNode :=
  [node777, node778, node779, node780]

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_25` (`B25`) nodes (`CCC 751..780`, `30` nodes).
-/
def b25Nodes : List ParagraphNode :=
  b25BodyNodes ++ b25InBriefNodes

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Complete ordered list of all `33` structural nodes (`CCC 748..780`) in `P1_24_ChurchInGodsPlan`.
-/
def churchInGodsPlanNodes : List ParagraphNode :=
  article9IntroNodes ++ b25Nodes

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Exact structural, block, and primary/secondary register verification for `P1_24_ChurchInGodsPlan`:
`33` valid nodes (`27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `6 R4_PASTORAL`),
aligned with `inBriefBlock_25` (`751..776` -> `777..780`) and exact secondary counts
(`6 R1_ONTOLOGY`, `8 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `2 R4_PASTORAL`).
-/
theorem clusterAndBlock_B25_consistent :
    clusterRef_P1_24.isValid = true ∧
    blockValid inBriefBlock_25 = true ∧
    churchInGodsPlanNodes.length = 33 ∧
    b25BodyNodes.map (·.cccId) = inBriefBlock_25.bodyIds ∧
    b25InBriefNodes.map (·.cccId) = inBriefBlock_25.inBriefIds ∧
    b25Nodes.map (·.cccId) = inBriefBlock_25.bodyIds ++ inBriefBlock_25.inBriefIds ∧
    inBriefBlock_25.bodyIds =
      [751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763,
       764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776] ∧
    inBriefBlock_25.inBriefIds = [777, 778, 779, 780] ∧
    churchInGodsPlanNodes.all nodeValid = true ∧
    churchInGodsPlanNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 27 ∧
    churchInGodsPlanNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    churchInGodsPlanNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    churchInGodsPlanNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 6 ∧
    churchInGodsPlanNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 6 ∧
    churchInGodsPlanNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 8 ∧
    churchInGodsPlanNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 1 ∧
    churchInGodsPlanNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 ∧
    node752.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node765.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node766.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node768.secondaryRegisters = [.R3_DEONTIC] ∧
    node771.secondaryRegisters = [.R4_PASTORAL] ∧
    node773.secondaryRegisters = [.R4_PASTORAL] ∧
    node774.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node775.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node776.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node777.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node780.secondaryRegisters = [.R2_SACRAMENTAL] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [churchInGodsPlanNodes, article9IntroNodes, b25Nodes, b25BodyNodes, b25InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node748, node749, node750, node751, node752, node753, node754, node755,
    node756, node757, node758, node759, node760, node761, node762, node763,
    node764, node765, node766, node767, node768, node769, node770, node771,
    node772, node773, node774, node775, node776, node777, node778, node779, node780,
    mem_chunk14_valid, mem_chunk15_valid, Bool.and_self]

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors (`CCC 753..758`) -/

private def mkP1Chunk15Pastoral
    (idx : Nat) (hidx : idx < p1Chunk15.length)
    (cid clen : Nat)
    (hId : (p1Chunk15[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk15[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk15[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk15[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk15_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/--
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=754 span=0..361 register=R4_PASTORAL
@provenance ccc_id=755 span=0..486 register=R4_PASTORAL
@provenance ccc_id=756 span=0..858 register=R4_PASTORAL
@provenance ccc_id=757 span=0..355 register=R4_PASTORAL
@provenance ccc_id=758 span=0..149 register=R4_PASTORAL
Genre classification for the six `R4_PASTORAL` paragraphs (`CCC 753..758`):
four scriptural image domains (pastoral, agrarian, architectural, spousal)
preceded by Christocentric figure taxonomy (`753`) and followed by historical meditation (`758`).
-/
inductive BiblicalEcclesialImageKind where
  | christocentricImageryTaxon
  | sheepfoldAndGoodShepherd
  | cultivatedFieldOliveAndVine
  | spiritualBuildingTempleNewJerusalem
  | heavenlyMotherAndSpotlessSpouse
  | trinitarianHistoryMeditationPreface
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=758 span=0..149 register=R4_PASTORAL
Structural wrapper binding a verified `Kernel.PastoralAnchor` to its imagery domain,
secondary `R1_ONTOLOGY` tag check, and valid outgoing cross-reference IDs.
-/
structure EcclesialImageryPastoralAnchor where
  anchor : PastoralAnchor
  imageKind : BiblicalEcclesialImageKind
  hasOntologicalSecondary : anchor.node.secondaryRegisters.contains .R1_ONTOLOGY = true
  crossRefs : List Nat
  crossRefsValid : crossRefs.all validParagraphId = true

/-- @provenance ccc_id=753 span=0..540 register=R4_PASTORAL -/
def pastoralAnchor_753 : PastoralAnchor :=
  mkP1Chunk15Pastoral 2 (by rw [hLen15]; omega) 753 540 rfl rfl rfl

/-- @provenance ccc_id=754 span=0..361 register=R4_PASTORAL -/
def pastoralAnchor_754 : PastoralAnchor :=
  mkP1Chunk15Pastoral 3 (by rw [hLen15]; omega) 754 361 rfl rfl rfl

/-- @provenance ccc_id=755 span=0..486 register=R4_PASTORAL -/
def pastoralAnchor_755 : PastoralAnchor :=
  mkP1Chunk15Pastoral 4 (by rw [hLen15]; omega) 755 486 rfl rfl rfl

/-- @provenance ccc_id=756 span=0..858 register=R4_PASTORAL -/
def pastoralAnchor_756 : PastoralAnchor :=
  mkP1Chunk15Pastoral 5 (by rw [hLen15]; omega) 756 858 rfl rfl rfl

/-- @provenance ccc_id=757 span=0..355 register=R4_PASTORAL -/
def pastoralAnchor_757 : PastoralAnchor :=
  mkP1Chunk15Pastoral 6 (by rw [hLen15]; omega) 757 355 rfl rfl rfl

/-- @provenance ccc_id=758 span=0..149 register=R4_PASTORAL -/
def pastoralAnchor_758 : PastoralAnchor :=
  mkP1Chunk15Pastoral 7 (by rw [hLen15]; omega) 758 149 rfl rfl rfl

/--
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=754 span=0..361 register=R4_PASTORAL
@provenance ccc_id=755 span=0..486 register=R4_PASTORAL
@provenance ccc_id=756 span=0..858 register=R4_PASTORAL
@provenance ccc_id=757 span=0..355 register=R4_PASTORAL
@provenance ccc_id=758 span=0..149 register=R4_PASTORAL
Complete `Kernel.Pastoral` registry anchoring all `6` `R4_PASTORAL` nodes (`CCC 753..758`).
-/
def churchPlanImageryAnchors : List EcclesialImageryPastoralAnchor :=
  [ { anchor := pastoralAnchor_753
      imageKind := .christocentricImageryTaxon
      hasOntologicalSecondary := rfl
      crossRefs := [781, 789]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_754
      imageKind := .sheepfoldAndGoodShepherd
      hasOntologicalSecondary := rfl
      crossRefs := [857]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_755
      imageKind := .cultivatedFieldOliveAndVine
      hasOntologicalSecondary := rfl
      crossRefs := [795]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_756
      imageKind := .spiritualBuildingTempleNewJerusalem
      hasOntologicalSecondary := rfl
      crossRefs := [797, 857, 1045]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_757
      imageKind := .heavenlyMotherAndSpotlessSpouse
      hasOntologicalSecondary := rfl
      crossRefs := [507, 796, 1616]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_758
      imageKind := .trinitarianHistoryMeditationPreface
      hasOntologicalSecondary := rfl
      crossRefs := [257]
      crossRefsValid := rfl } ]

/--
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=758 span=0..149 register=R4_PASTORAL
Verification that all `6` `R4_PASTORAL` anchors (`753..758`) carry valid spans,
secondary `R1_ONTOLOGY` tags, and exhaust every `PastoralAnchor` inside `CCC 748..780`.
-/
theorem churchPlanPastoralAnchors_exact_and_bounded :
    churchPlanImageryAnchors.map (fun a => a.anchor.node.cccId) = [753, 754, 755, 756, 757, 758] ∧
    (∀ a ∈ churchPlanImageryAnchors,
      a.anchor.span.cccId = a.anchor.node.cccId ∧
      a.anchor.span.spanStart ≤ a.anchor.span.spanEnd ∧
      a.anchor.span.spanEnd ≤ a.anchor.node.charLength ∧
      a.anchor.node.primaryRegister = .R4_PASTORAL) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ churchInGodsPlanNodes →
      pa.node.cccId ∈ [753, 754, 755, 756, 757, 758]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    exact ⟨a.anchor.matches_node_id, (a.anchor.span_bounded).1, (a.anchor.span_bounded).2,
      a.anchor.isPastoral⟩
  · intro pa hmem
    have hchk :
        churchInGodsPlanNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [753, 754, 755, 756, 757, 758])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Taxonomies & Doctrinal Subsystems (`CCC 748..752, 759..776`) -/

/--
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
Three inseparable Christian senses of Church (`CCC 752`): Eucharistic liturgical
gathering, local community, and worldwide community of believers.
-/
inductive ChurchMeaningMode where
  | liturgicalEucharisticAssembly
  | localBelievingCommunity
  | universalWorldwideCommunity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
Five successive historical stages of the Church's unfolding in the Father's plan (`CCC 759, 767, 769`).
-/
inductive EcclesialHistoryStage where
  | prefiguredFromCreation
  | preparedInIsraelOldCovenant
  | institutedInLastAgeBySon
  | manifestedAtPentecostOutpouring
  | perfectedInHeavenlyGlory
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
Three simultaneous polarities uniting visible and spiritual aspects in one complex
human-divine ecclesial reality (`CCC 771`).
-/
inductive EcclesialPolarityPair where
  | hierarchicalSocietyAndMysticalBody
  | visibleSocietyAndSpiritualCommunity
  | earthlyPilgrimAndHeavenlyRiches
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
Article 9 introductory dependency frame (`CCC 748..750`): Christological light
dependency (`748`), Pneumatological sanctifying dependency (`749`), and Creedal
distinction between Creator worship and ecclesial faith (`750`), leveraging
`HypostaticUnion`, `AnalogicalPredicationSystem`, and `EcclesialCommunion`.
-/
structure ArticleNineCredalFrame where
  christology : HypostaticUnion
  analogical : AnalogicalPredicationSystem
  ecclesial : EcclesialCommunion
  creatorTriuneEntity : analogical.Entity
  churchCreatedEntity : analogical.Entity
  memberCreatureEntity : analogical.Entity
  /-- @provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY -/
  christIsSoleLightReflectedByChurch :
    christology.isCanonical = true ∧
    christology.divineSpec.consubstantialWithFather = true ∧
    christology.actsAttributedToSonPerson = true
  ecclesiologyDependsWhollyOnChristology : Bool
  moonReflectsSunAnalogy : Bool
  /-- @provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY -/
  spiritIsSourceAndGiverOfEcclesialHoliness :
    christology.trinity.holySpirit ≠ christology.trinity.father ∧
    christology.trinity.holySpirit ≠ christology.trinity.son ∧
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  ecclesiologyDependsWhollyOnPneumatology : Bool
  /-- @provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY -/
  fourMarksInseparableFromTriuneFaith :
    ecclesial.isCanonical = true ∧
    ecclesial.marks.allFourHold = true
  credoEcclesiamDistinctFromCredoInDeum :
    analogical.isCreator creatorTriuneEntity ∧
    analogical.isCreature churchCreatedEntity ∧
    analogical.isCreature memberCreatureEntity ∧
    analogical.analogicallyGood creatorTriuneEntity ∧
    churchCreatedEntity ≠ memberCreatureEntity
  avoidsConfusingCreatorWithWork : Bool
  attributesAllEcclesialGiftsToDivineGoodness : Bool

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
Etymology of *ekklesia* and *kyriake* (`751`), threefold Christian meaning unified
by Word and Eucharist (`752`, secondary `R2_SACRAMENTAL`), and Christocentric
centering of Old Testament People-of-God imagery (`753..757`, secondary `R1_ONTOLOGY`).
-/
structure EcclesialEtymologyAndModes where
  ecclesial : EcclesialCommunion
  liturgicalEucharistCfg : SacramentalConfig
  meaningModeActive : ChurchMeaningMode → Prop
  /-- @provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY -/
  ekklesiaMeansConvocationAndSinaiHeir : Bool
  kyriakeMeansBelongingToLord : Bool
  callsTogetherPeopleFromEarthsEnds : Bool
  /-- @provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY -/
  allThreeMeaningModesInseparable : ∀ m : ChurchMeaningMode, meaningModeActive m
  drawsLifeFromWordAndEucharisticBody :
    liturgicalEucharistCfg.sacrament = .eucharist ∧
    liturgicalEucharistCfg.isValid = true ∧
    liturgicalEucharistCfg.isLicit = true ∧
    liturgicalEucharistCfg.isFruitful = true
  /-- @provenance ccc_id=753 span=0..540 register=R4_PASTORAL -/
  otPeopleImagesCenteredOnChristAsHeadOfBody : Bool

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY
@provenance ccc_id=762 span=0..493 register=R1_ONTOLOGY
Eternal Trinitarian plan (`759`), cosmic teleology ordering creation toward ecclesial
communion (`760`), gathering response to sin-chaos using `PrivatioBoni` (`761`),
and Abrahamic/Israelite covenant preparation (`762`).
-/
structure EternalPlanAndCovenantPreparation where
  divineLifeShare : SupernaturalLife
  privatio : PrivatioBoni
  intactHost : privatio.Being
  fallenCreatureHost : privatio.Being
  stageRealized : EcclesialHistoryStage → Prop
  /-- @provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY -/
  eternalFatherGratuitousWisdomPlan :
    divineLifeShare.isActive = true ∧
    divineLifeShare.adoptedFilialStatus = true
  callsAllInSonIntoHolyChurch : Bool
  allFiveHistoricalStagesHold : ∀ s : EcclesialHistoryStage, stageRealized s
  /-- @provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY -/
  worldCreatedForSakeOfChurch : Bool
  churchIsGoalOfAllThings : Bool
  sinPermittedOnlyToDisplayLoveAndPower :
    privatio.isCreatedSubstance intactHost ∧
    privatio.possessesDuePerfection intactHost ∧
    privatio.isCreatedSubstance fallenCreatureHost ∧
    privatio.isFreeCreature fallenCreatureHost ∧
    privatio.defectedFreedom fallenCreatureHost ∧
    privatio.godIsAuthorOfMoralEvil = false ∧
    privatio.providenceDrawsGoodFromEvil = true
  /-- @provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY -/
  gatheringCountersSinProvokedChaos : Bool
  hiddenReunificationAcrossAllNations : Bool
  /-- @provenance ccc_id=762 span=0..493 register=R1_ONTOLOGY -/
  remotePreparationInAbrahamCall : Bool
  immediatePreparationInIsraelElection : Bool
  prophetsDenounceInfidelityAndAnnounceNewCovenant : Bool

/--
@provenance ccc_id=763 span=0..440 register=R1_ONTOLOGY
@provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
Christological inauguration (`763..766`), Pentecostal missionary display (`767..768`),
and pilgrim trials toward heavenly consummation (`769`), integrating `EcclesialCommunion`,
`SacramentalConfig` (`766`), `MoralAct` (`768`), and `EschatologicalJudgment` (`769`).
-/
structure InstitutionMissionAndPilgrimage where
  ecclesial : EcclesialCommunion
  crossEucharistCfg : SacramentalConfig
  evangelicalCharityAct : MoralAct
  selfishRejectionAct : MoralAct
  eschatology : EschatologicalJudgment
  /-- @provenance ccc_id=763 span=0..440 register=R1_ONTOLOGY -/
  sonAccomplishesFathersPlanByPreachingReign : Bool
  churchIsReignOfChristAlreadyInMystery : Bool
  /-- @provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY -/
  kingdomShinesInWordWorksAndPresence : Bool
  littleFlockGivenNewActingWayAndPrayer : Bool
  /-- @provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY -/
  permanentStructureTwelveAndPeterHead :
    ecclesial.foundation.builtOnTwelveApostles = true ∧
    ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  twelveShareMissionPowerAndLot : Bool
  /-- @provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY -/
  bornFromCrossSelfGivingAndPiercedSide : Bool
  anticipatedInEucharistInstitution :
    crossEucharistCfg.sacrament = .eucharist ∧
    crossEucharistCfg.isValid = true ∧
    crossEucharistCfg.isLicit = true ∧
    crossEucharistCfg.isFruitful = true
  /-- @provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY -/
  pentecostSpiritSanctifiesAndDisplaysChurch : Bool
  intrinsicallyMissionaryConvocationToNations : Bool
  /-- @provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY -/
  spiritDirectsViaHierarchicAndCharismaticGifts : Bool
  seedAndBeginningOfKingdomOnEarth : Bool
  charityHumilityPreceptsEvaluatedGood :
    evangelicalCharityAct.isDeliberate = true ∧
    evangelicalCharityAct.isIntegralGood = true ∧
    evangelicalCharityAct.evaluateObjective = .morallyGood ∧
    selfishRejectionAct.isDeliberate = true ∧
    selfishRejectionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY -/
  perfectedOnlyInHeavenAfterPilgrimTrials :
    eschatology.isCanonical = true ∧
    eschatology.generalTiming = .generalFinalAtParousia ∧
    eschatology.newHeavensAndNewEarth = true
  allJustFromAbelToLastElectGathered : Bool

/--
@provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=772 span=0..380 register=R1_ONTOLOGY
@provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
The Church as Mystery and Universal Salvific Sacrament (`CCC 770..776`):
historical-transcendent duality grasped by faith (`770`), one complex human-divine
reality (`771`), Christ's nuptial mystery (`772`), Marian holiness precedence (`773`),
`mysterion`/`sacramentum` and analogical seven-sacrament mediation (`774`), and
sacrament of divine union and human-race unity (`775..776`).
-/
structure ChurchMysteryAndSacrament where
  ecclesial : EcclesialCommunion
  christology : HypostaticUnion
  polarityPresent : EcclesialPolarityPair → Prop
  sevenSacramentsGraceChannel : SacramentKind → SacramentalConfig
  /-- @provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY -/
  inHistoryYetTranscendsHistorySeenByFaith : Bool
  /-- @provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY -/
  allThreePolarityPairsHold : ∀ p : EcclesialPolarityPair, polarityPresent p
  oneComplexRealityHumanSubordinatedToDivine :
    christology.isCanonical = true ∧
    ecclesial.isCanonical = true
  /-- @provenance ccc_id=772 span=0..380 register=R1_ONTOLOGY -/
  fulfillsChristMysteryAndNuptialUnion : Bool
  /-- @provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY -/
  structureOrderedToHolinessMarianPrecedesPetrine : Bool
  /-- @provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY -/
  mysteriumAndSacramentumRootedInChrist : Bool
  allSevenSacramentsValidAndFruitfulChannels :
    ∀ k : SacramentKind,
      (sevenSacramentsGraceChannel k).sacrament = k ∧
      (sevenSacramentsGraceChannel k).isValid = true ∧
      (sevenSacramentsGraceChannel k).isFruitful = true
  churchAnalogicallyCalledSacramentContainingGrace : Bool
  /-- @provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY -/
  signAndInstrumentOfDivineUnionAndHumanUnity : Bool
  /-- @provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY -/
  universalSacramentManifestingGodsLovePlan : Bool
  humanRaceDestinedAsOnePeopleBodyAndTemple : Bool

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
Complete Body doctrine for `P1_24_ChurchInGodsPlan` (`CCC 748..776`), separating
Body-attested claims strictly from unassumed `Prop` bridge slots required by
*In Brief* summaries (`777..778`).
-/
structure ChurchInGodsPlanBodyDoctrine where
  credalFrame : ArticleNineCredalFrame
  etymology : EcclesialEtymologyAndModes
  eternalPlan : EternalPlanAndCovenantPreparation
  institution : InstitutionMissionAndPilgrimage
  mysterySacrament : ChurchMysteryAndSacrament
  /-- Unassumed `Prop` slots for *In Brief* extensions (`CCC 777, 778`). -/
  wordAsConvokingAgentAndEucharisticNourishment : Prop
  resurrectionFulfillmentAndRev14_4Assembly : Prop
  /-- Body boolean invariants for `CCC 748..753`. -/
  frameAndEtymologyFlagsHold :
    credalFrame.ecclesiologyDependsWhollyOnChristology = true ∧
    credalFrame.moonReflectsSunAnalogy = true ∧
    credalFrame.ecclesiologyDependsWhollyOnPneumatology = true ∧
    credalFrame.avoidsConfusingCreatorWithWork = true ∧
    credalFrame.attributesAllEcclesialGiftsToDivineGoodness = true ∧
    etymology.ekklesiaMeansConvocationAndSinaiHeir = true ∧
    etymology.kyriakeMeansBelongingToLord = true ∧
    etymology.callsTogetherPeopleFromEarthsEnds = true ∧
    etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  /-- Body boolean invariants for `CCC 759..762`. -/
  planFlagsHold :
    eternalPlan.callsAllInSonIntoHolyChurch = true ∧
    eternalPlan.worldCreatedForSakeOfChurch = true ∧
    eternalPlan.churchIsGoalOfAllThings = true ∧
    eternalPlan.gatheringCountersSinProvokedChaos = true ∧
    eternalPlan.hiddenReunificationAcrossAllNations = true ∧
    eternalPlan.remotePreparationInAbrahamCall = true ∧
    eternalPlan.immediatePreparationInIsraelElection = true ∧
    eternalPlan.prophetsDenounceInfidelityAndAnnounceNewCovenant = true
  /-- Body boolean invariants for `CCC 763..769`. -/
  institutionFlagsHold :
    institution.sonAccomplishesFathersPlanByPreachingReign = true ∧
    institution.churchIsReignOfChristAlreadyInMystery = true ∧
    institution.kingdomShinesInWordWorksAndPresence = true ∧
    institution.littleFlockGivenNewActingWayAndPrayer = true ∧
    institution.twelveShareMissionPowerAndLot = true ∧
    institution.bornFromCrossSelfGivingAndPiercedSide = true ∧
    institution.pentecostSpiritSanctifiesAndDisplaysChurch = true ∧
    institution.intrinsicallyMissionaryConvocationToNations = true ∧
    institution.spiritDirectsViaHierarchicAndCharismaticGifts = true ∧
    institution.seedAndBeginningOfKingdomOnEarth = true ∧
    institution.allJustFromAbelToLastElectGathered = true
  /-- Body boolean invariants for `CCC 770..776`. -/
  mysteryFlagsHold :
    mysterySacrament.inHistoryYetTranscendsHistorySeenByFaith = true ∧
    mysterySacrament.fulfillsChristMysteryAndNuptialUnion = true ∧
    mysterySacrament.structureOrderedToHolinessMarianPrecedesPetrine = true ∧
    mysterySacrament.mysteriumAndSacramentumRootedInChrist = true ∧
    mysterySacrament.churchAnalogicallyCalledSacramentContainingGrace = true ∧
    mysterySacrament.signAndInstrumentOfDivineUnionAndHumanUnity = true ∧
    mysterySacrament.universalSacramentManifestingGodsLovePlan = true ∧
    mysterySacrament.humanRaceDestinedAsOnePeopleBodyAndTemple = true

/-! ## Section 3: Substantive Ecclesial, Ontological, Sacramental & Deontic Theorems -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
Credal, Christological, and analogical coherence (`CCC 748..750, 770..771`):
1. `AnalogicalPredicationSystem` separates the Triune Creator from the created Church
   and members (`credo Ecclesiam` ≠ `credo in Deum`) and blocks univocal finitude leaks;
2. `HypostaticUnion` preserves Christ's unconfused dual natures in one Son-Hypostasis;
3. `EcclesialCommunion` preserves all four creedal marks, `catholicChurch ≠ separatedCommunity`,
   and refutes both relativist parity and rigorist exclusivism.
-/
theorem credal_analogical_distinction_and_ecclesial_marks
    (B : ChurchInGodsPlanBodyDoctrine) :
    (B.credalFrame.creatorTriuneEntity ≠ B.credalFrame.churchCreatedEntity ∧
     B.credalFrame.churchCreatedEntity ≠ B.credalFrame.memberCreatureEntity ∧
     ¬ (∀ x : B.credalFrame.analogical.Entity,
        B.credalFrame.analogical.analogicallyGood x →
        B.credalFrame.analogical.finiteSpatiotemporal x)) ∧
    (B.credalFrame.christology.divineNature ≠ B.credalFrame.christology.humanNature ∧
     B.credalFrame.christology.trinity.father ≠ B.credalFrame.christology.trinity.son ∧
     B.credalFrame.christology.trinity.son ≠ B.credalFrame.christology.trinity.holySpirit) ∧
    (B.credalFrame.ecclesial.catholicChurch ≠ B.credalFrame.ecclesial.separatedCommunity ∧
     B.credalFrame.ecclesial.marks.isOne = true ∧
     B.credalFrame.ecclesial.marks.isHoly = true ∧
     B.credalFrame.ecclesial.marks.isCatholic = true ∧
     B.credalFrame.ecclesial.marks.isApostolic = true ∧
     ¬ (∀ c : B.credalFrame.ecclesial.Community,
        B.credalFrame.ecclesial.hasRealSanctifyingElements c →
        B.credalFrame.ecclesial.hasFullnessOfMeans c)) := by
  have hcre := B.credalFrame.credoEcclesiamDistinctFromCredoInDeum
  have hdist := hypostaticUnion_distinct_natures_one_person B.credalFrame.christology
  have htr := B.credalFrame.christology.trinity.threeDistinctHypostases
  have hec := B.credalFrame.fourMarksInseparableFromTriuneFaith
  have hmk := ecclesial_four_marks_and_petrine_foundation B.credalFrame.ecclesial hec.1
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.credalFrame.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism B.credalFrame.ecclesial
  refine ⟨⟨analogical_separates_creator_and_creature B.credalFrame.analogical hcre.1 hcre.2.1,
           hcre.2.2.2.2,
           analogical_blocks_univocal_leak B.credalFrame.analogical hcre.1 hcre.2.2.2.1⟩,
          ⟨hdist.1, htr.1, htr.2.1⟩,
          ⟨hsub.2.2.2, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1, hrel.1⟩⟩

/--
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Historical-teleological, sacramental, deontic, and eschatological coherence
(`CCC 752, 760..761, 766, 768..769, 774`):
1. `PrivatioBoni` clears God from authoring evil, preserves created nature under sin,
   and separates intact from deprived hosts (`intactHost ≠ fallenCreatureHost`);
2. Eucharistic sacramental channels (`752, 766`) and all seven sacraments (`774`) remain
   valid *ex opere operato* independently of minister personal grace variation;
3. Evangelical precepts (`768`) evaluate `.morallyGood` vs. `.morallyEvil` refusal;
4. Pilgrim Church trials remain distinct from final general judgment (`769`).
-/
theorem plan_privatio_sacramental_deontic_and_eschatology
    (B : ChurchInGodsPlanBodyDoctrine) (g : Bool) :
    (B.eternalPlan.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     B.eternalPlan.privatio.godIsAuthorOfMoralEvil = false ∧
     B.eternalPlan.intactHost ≠ B.eternalPlan.fallenCreatureHost) ∧
    (({ B.etymology.liturgicalEucharistCfg with
        minister := { B.etymology.liturgicalEucharistCfg.minister with
                      isInStateOfGrace := g } }).isValid = true ∧
     ({ B.institution.crossEucharistCfg with
        minister := { B.institution.crossEucharistCfg.minister with
                      isInStateOfGrace := g } }).isValid = true ∧
     ∀ k : SacramentKind,
       ({ B.mysterySacrament.sevenSacramentsGraceChannel k with
          minister := { (B.mysterySacrament.sevenSacramentsGraceChannel k).minister with
                        isInStateOfGrace := g } }).isValid = true) ∧
    (B.institution.evangelicalCharityAct.evaluateObjective = .morallyGood ∧
     B.institution.selfishRejectionAct.evaluateObjective = .morallyEvil) ∧
    (B.institution.eschatology.particularTiming ≠ B.institution.eschatology.generalTiming ∧
     B.institution.eschatology.bodilyResurrectionAllDead = true) := by
  have hpr := B.eternalPlan.sinPermittedOnlyToDisplayLoveAndPower
  have hman := privatioBoni_blocks_manichaean_dualism B.eternalPlan.privatio
  have hdef := free_defection_preserves_created_goodness B.eternalPlan.privatio
    hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1
  have hne := privatioBoni_intact_vs_deprived_distinct B.eternalPlan.privatio hpr.2.1 hdef.2.1
  have he1 := B.etymology.drawsLifeFromWordAndEucharisticBody
  have he2 := B.institution.anticipatedInEucharistInstitution
  have hv1 := valid_independent_of_minister_holiness B.etymology.liturgicalEucharistCfg g
  have hv2 := valid_independent_of_minister_holiness B.institution.crossEucharistCfg g
  have hdeo := B.institution.charityHumilityPreceptsEvaluatedGood
  have hevil := intrinsic_evil_object_never_good B.institution.selfishRejectionAct
    hdeo.2.2.2.1 hdeo.2.2.2.2
  have hesch := B.institution.perfectedOnlyInHeavenAfterPilgrimTrials
  have hjud := particular_vs_final_judgment_distinct B.institution.eschatology hesch.1
  have hesch2 := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    B.institution.eschatology hesch.1
  refine ⟨⟨hman.1, hman.2.2.2, hne⟩, ⟨?_, ?_, ?_⟩, ⟨hdeo.2.2.1, hevil⟩, ⟨hjud.1, hesch2.2.1⟩⟩
  · rw [hv1, he1.2.1]
  · rw [hv2, he2.2.1]
  · intro k
    have hk := B.mysterySacrament.allSevenSacramentsValidAndFruitfulChannels k
    have hvk := valid_independent_of_minister_holiness
      (B.mysterySacrament.sevenSacramentsGraceChannel k) g
    rw [hvk, hk.2.1]

/-! ## Section 4: *In Brief* Targets (`B25: 777..780`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
*In Brief* `CCC 777` (`B25`, secondary `R2_SACRAMENTAL`): Church denotes the convocation
of those called together as People of God and nourished with Christ's Body to become his Body.
-/
structure InBrief777 (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  /-- @provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY -/
  convocationPeopleAndEucharisticBody :
    B.etymology.ekklesiaMeansConvocationAndSinaiHeir = true ∧
    B.etymology.callsTogetherPeopleFromEarthsEnds = true ∧
    B.etymology.liturgicalEucharistCfg.sacrament = .eucharist ∧
    B.etymology.liturgicalEucharistCfg.isValid = true ∧
    B.wordAsConvokingAgentAndEucharisticNourishment

/--
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
*In Brief* `CCC 778` (`B25`): Church as instrument and final telos of the divine design—foreshadowed
in creation, prepared in Old Covenant, founded by Christ's teaching/deeds, fulfilled by Cross
and Resurrection, displayed by Spirit, perfected in heavenly assembly of the redeemed.
-/
structure InBrief778 (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  /-- @provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY -/
  meansGoalAndSixfoldSalvificEconomy :
    B.eternalPlan.churchIsGoalOfAllThings = true ∧
    B.mysterySacrament.universalSacramentManifestingGodsLovePlan = true ∧
    (∀ s : EcclesialHistoryStage, B.eternalPlan.stageRealized s) ∧
    B.institution.kingdomShinesInWordWorksAndPresence = true ∧
    B.institution.bornFromCrossSelfGivingAndPiercedSide = true ∧
    B.institution.pentecostSpiritSanctifiesAndDisplaysChurch = true ∧
    B.institution.allJustFromAbelToLastElectGathered = true ∧
    B.resurrectionFulfillmentAndRev14_4Assembly

/--
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
*In Brief* `CCC 779` (`B25`): Church is visible and spiritual, hierarchical society
and Mystical Body, one yet composed of human and divine elements—a mystery accepted by faith.
-/
structure InBrief779 (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  /-- @provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY -/
  visibleSpiritualHierarchicalMysticalComplexFaithMystery :
    B.mysterySacrament.inHistoryYetTranscendsHistorySeenByFaith = true ∧
    (∀ p : EcclesialPolarityPair, B.mysterySacrament.polarityPresent p) ∧
    B.mysterySacrament.christology.isCanonical = true ∧
    B.mysterySacrament.ecclesial.isCanonical = true

/--
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
*In Brief* `CCC 780` (`B25`, secondary `R2_SACRAMENTAL`): earthly Church serves as
salvation's sacramental sign and unifying instrument between God and humanity.
-/
structure InBrief780 (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  /-- @provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY -/
  earthlySacramentSignAndInstrumentOfCommunion :
    B.institution.seedAndBeginningOfKingdomOnEarth = true ∧
    B.mysterySacrament.mysteriumAndSacramentumRootedInChrist = true ∧
    B.mysterySacrament.churchAnalogicallyCalledSacramentContainingGrace = true ∧
    B.mysterySacrament.signAndInstrumentOfDivineUnionAndHumanUnity = true ∧
    B.mysterySacrament.universalSacramentManifestingGodsLovePlan = true

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_25` (`B25`: `CCC 777..780`).
-/
structure ChurchInGodsPlanInBrief (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  ib777 : InBrief777 B
  ib778 : InBrief778 B
  ib779 : InBrief779 B
  ib780 : InBrief780 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
Bridge `777`: aligns `751`'s divine calling-together and `752`'s drawing life from
Word and Eucharistic Body with `777`'s formulation that God's Word specifically convokes
those nourished with Christ's Body.
-/
structure Bridge777_WordConvocationAndNourishment
    (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  callingAndLifeToWordConvocationAndNourishment :
    B.etymology.ekklesiaMeansConvocationAndSinaiHeir = true →
    B.etymology.liturgicalEucharistCfg.isValid = true →
    B.wordAsConvokingAgentAndEucharisticNourishment

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Bridge `778`: supplies Christ's Resurrection (`766` only cites Eucharist and Cross) and
the `Rev 14:4` designation of the heavenly redeemed assembly absent from `751..776`.
-/
structure Bridge778_ResurrectionAndRev14_4Assembly
    (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  crossAndAllJustToResurrectionAndRev14_4 :
    B.institution.bornFromCrossSelfGivingAndPiercedSide = true →
    B.institution.allJustFromAbelToLastElectGathered = true →
    B.resurrectionFulfillmentAndRev14_4Assembly

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Bundled explicit `Prop` bridges for deriving `ChurchInGodsPlanInBrief B` (`B25`).
-/
structure ChurchInGodsPlanInBriefBridges
    (B : ChurchInGodsPlanBodyDoctrine) : Prop where
  b777 : Bridge777_WordConvocationAndNourishment B
  b778 : Bridge778_ResurrectionAndRev14_4Assembly B

/-! ### Direct Entailments (`779, 780`), Direct Cores (`777, 778`) & Bridged Theorems -/

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
Direct Body core of `CCC 777` (zero external bridges): convocation etymology,
worldwide People gathering, and valid Eucharistic assembly (`751..752`).
-/
theorem body_directly_entails_inBrief777_core (B : ChurchInGodsPlanBodyDoctrine) :
    B.etymology.ekklesiaMeansConvocationAndSinaiHeir = true ∧
    B.etymology.callsTogetherPeopleFromEarthsEnds = true ∧
    B.etymology.liturgicalEucharistCfg.sacrament = .eucharist ∧
    B.etymology.liturgicalEucharistCfg.isValid = true :=
  ⟨B.frameAndEtymologyFlagsHold.2.2.2.2.2.1,
   B.frameAndEtymologyFlagsHold.2.2.2.2.2.2.2.1,
   B.etymology.drawsLifeFromWordAndEucharisticBody.1,
   B.etymology.drawsLifeFromWordAndEucharisticBody.2.1⟩

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
Full entailment of `CCC 777` isolating `Bridge777_WordConvocationAndNourishment`.
-/
theorem body_entails_inBrief777 (B : ChurchInGodsPlanBodyDoctrine)
    (hbr : Bridge777_WordConvocationAndNourishment B) :
    InBrief777 B :=
  have hc := body_directly_entails_inBrief777_core B
  { convocationPeopleAndEucharisticBody :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.callingAndLifeToWordConvocationAndNourishment hc.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Direct Body core of `CCC 778` (zero external bridges): telos and universal salvific
sacrament, fivefold historical unfolding, Christ's words/works/Cross, Pentecostal
Spirit outpouring, and gathering of all the just (`759..760, 764, 766..767, 769, 776`).
-/
theorem body_directly_entails_inBrief778_core (B : ChurchInGodsPlanBodyDoctrine) :
    B.eternalPlan.churchIsGoalOfAllThings = true ∧
    B.mysterySacrament.universalSacramentManifestingGodsLovePlan = true ∧
    (∀ s : EcclesialHistoryStage, B.eternalPlan.stageRealized s) ∧
    B.institution.kingdomShinesInWordWorksAndPresence = true ∧
    B.institution.bornFromCrossSelfGivingAndPiercedSide = true ∧
    B.institution.pentecostSpiritSanctifiesAndDisplaysChurch = true ∧
    B.institution.allJustFromAbelToLastElectGathered = true :=
  ⟨B.planFlagsHold.2.2.1,
   B.mysteryFlagsHold.2.2.2.2.2.2.1,
   B.eternalPlan.allFiveHistoricalStagesHold,
   B.institutionFlagsHold.2.2.1,
   B.institutionFlagsHold.2.2.2.2.2.1,
   B.institutionFlagsHold.2.2.2.2.2.2.1,
   B.institutionFlagsHold.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Full entailment of `CCC 778` isolating `Bridge778_ResurrectionAndRev14_4Assembly`.
-/
theorem body_entails_inBrief778 (B : ChurchInGodsPlanBodyDoctrine)
    (hbr : Bridge778_ResurrectionAndRev14_4Assembly B) :
    InBrief778 B :=
  have hc := body_directly_entails_inBrief778_core B
  { meansGoalAndSixfoldSalvificEconomy :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
       hbr.crossAndAllJustToResurrectionAndRev14_4 hc.2.2.2.2.1 hc.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 770..771` directly entail
`InBrief779` (visible/spiritual, hierarchical/mystical, one human-divine mystery).
-/
theorem body_directly_entails_inBrief779 (B : ChurchInGodsPlanBodyDoctrine) :
    InBrief779 B :=
  { visibleSpiritualHierarchicalMysticalComplexFaithMystery :=
      ⟨B.mysteryFlagsHold.1,
       B.mysterySacrament.allThreePolarityPairsHold,
       B.mysterySacrament.oneComplexRealityHumanSubordinatedToDivine.1,
       B.mysterySacrament.oneComplexRealityHumanSubordinatedToDivine.2⟩ }

/--
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 768, 774..776` directly entail
`InBrief780` (earthly sacramental sign and salvific instrument of divine-human communion).
-/
theorem body_directly_entails_inBrief780 (B : ChurchInGodsPlanBodyDoctrine) :
    InBrief780 B :=
  { earthlySacramentSignAndInstrumentOfCommunion :=
      ⟨B.institutionFlagsHold.2.2.2.2.2.2.2.2.2.1,
       B.mysteryFlagsHold.2.2.2.1,
       B.mysteryFlagsHold.2.2.2.2.1,
       B.mysteryFlagsHold.2.2.2.2.2.1,
       B.mysteryFlagsHold.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Master entailment theorem deriving `ChurchInGodsPlanInBrief B` (`B25`: `CCC 777..780`)
from `ChurchInGodsPlanBodyDoctrine` (`748..776`) plus explicit `Prop` bridge hypotheses.
-/
theorem body_entails_churchInGodsPlan_inBrief
    (B : ChurchInGodsPlanBodyDoctrine)
    (hbr : ChurchInGodsPlanInBriefBridges B) :
    ChurchInGodsPlanInBrief B :=
  { ib777 := body_entails_inBrief777 B hbr.b777
    ib778 := body_entails_inBrief778 B hbr.b778
    ib779 := body_directly_entails_inBrief779 B
    ib780 := body_directly_entails_inBrief780 B }

/-! ## Section 5: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessPlanEntity where
  | creatorTriuneGod
  | pilgrimChurchSociety
  | createdHumanMember
  deriving DecidableEq, Repr, BEq

private inductive WitnessPlanBeing where
  | intactCreatedBeing
  | deprivedFreeCreature
  deriving DecidableEq, Repr, BEq

private def witnessPlanCreator : CreatorDomain :=
  { label := "TriuneCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessPlanCreature : CreatureDomain :=
  { label := "CreatedHumanSubject"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessPlanTrinity : TrinitarianOntology where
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

private def witnessPlanHypostaticUnion : HypostaticUnion where
  trinity := witnessPlanTrinity
  divineSpec :=
    { creator := witnessPlanCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessPlanCreature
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

private def witnessPlanAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessPlanEntity
  isCreator := fun e => e = .creatorTriuneGod
  isCreature := fun e => e = .pilgrimChurchSociety ∨ e = .createdHumanMember
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .creatorTriuneGod
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h1 | h2
      · cases h1
      · cases h2
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

private def witnessPlanEcclesial : EcclesialCommunion where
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

private def witnessPlanPrivatio : PrivatioBoni where
  Being := WitnessPlanBeing
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .intactCreatedBeing
  suffersPrivation := fun b => b = .deprivedFreeCreature
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = .deprivedFreeCreature
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun b hb => by
    cases b
    · cases hb
    · exact ⟨trivial, fun h => by cases h⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hd => ⟨trivial, hd⟩
  godNeverAuthorsMoralEvil := rfl

private def witnessPlanEschatology : EschatologicalJudgment where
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

private def mkValidChannel (k : SacramentKind) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .baptism | .confirmation | .eucharist | .penance | .anointingOfSick | .holyOrders => .bishop
    | .matrimony => .layOrUnbaptized
  let matterLabel : String :=
    match k with
    | .baptism => "water"
    | .confirmation => "chrismOil"
    | .eucharist => "breadAndWine"
    | .penance => "contritionConfessionSatisfaction"
    | .anointingOfSick => "oilOfSick"
    | .holyOrders => "layingOnOfHands"
    | .matrimony => "mutualConsent"
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := matterLabel }
    form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
    minister :=
      { role := role
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "ecclesialGraceCommunication"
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

private def mkPlanGoodAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "charityHumilitySelfDenial"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "establishReignOfGodInLove"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := "ecclesialMission"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkPlanEvilAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := "pridefulRefusalOfCharity"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "selfExaltationOverCommunion"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := "divisiveScandal"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Constructive inhabited model witness for `ChurchInGodsPlanBodyDoctrine` with
multi-element carriers (`|Entity| = 3`, `|DivineHypostasis| = 3`, `|Nature| = 2`,
`|Will| = 2`, `|Community| = 2`, `|Being| = 2`, `|ChurchMeaningMode| = 3`,
`|EcclesialHistoryStage| = 5`, `|SacramentKind| = 7`), satisfying all Body
assertions (`CCC 748..776`) while setting both unassumed *In Brief* bridge slots
(`777, 778`) strictly to `False`.
-/
def canonicalChurchInGodsPlanWitness : ChurchInGodsPlanBodyDoctrine where
  credalFrame :=
    { christology := witnessPlanHypostaticUnion
      analogical := witnessPlanAnalogical
      ecclesial := witnessPlanEcclesial
      creatorTriuneEntity := .creatorTriuneGod
      churchCreatedEntity := .pilgrimChurchSociety
      memberCreatureEntity := .createdHumanMember
      christIsSoleLightReflectedByChurch := ⟨rfl, rfl, rfl⟩
      ecclesiologyDependsWhollyOnChristology := true
      moonReflectsSunAnalogy := true
      spiritIsSourceAndGiverOfEcclesialHoliness :=
        ⟨canonicalHypostasis_distinct.2.2.symm, canonicalHypostasis_distinct.2.1.symm, rfl⟩
      ecclesiologyDependsWhollyOnPneumatology := true
      fourMarksInseparableFromTriuneFaith := ⟨rfl, rfl⟩
      credoEcclesiamDistinctFromCredoInDeum :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, trivial, (by intro h; cases h)⟩
      avoidsConfusingCreatorWithWork := true
      attributesAllEcclesialGiftsToDivineGoodness := true }
  etymology :=
    { ecclesial := witnessPlanEcclesial
      liturgicalEucharistCfg := mkValidChannel .eucharist
      meaningModeActive := fun _ => True
      ekklesiaMeansConvocationAndSinaiHeir := true
      kyriakeMeansBelongingToLord := true
      callsTogetherPeopleFromEarthsEnds := true
      allThreeMeaningModesInseparable := fun _ => trivial
      drawsLifeFromWordAndEucharisticBody := ⟨rfl, rfl, rfl, rfl⟩
      otPeopleImagesCenteredOnChristAsHeadOfBody := true }
  eternalPlan :=
    { divineLifeShare :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      privatio := witnessPlanPrivatio
      intactHost := .intactCreatedBeing
      fallenCreatureHost := .deprivedFreeCreature
      stageRealized := fun _ => True
      eternalFatherGratuitousWisdomPlan := ⟨rfl, rfl⟩
      callsAllInSonIntoHolyChurch := true
      allFiveHistoricalStagesHold := fun _ => trivial
      worldCreatedForSakeOfChurch := true
      churchIsGoalOfAllThings := true
      sinPermittedOnlyToDisplayLoveAndPower := ⟨trivial, rfl, trivial, trivial, rfl, rfl, rfl⟩
      gatheringCountersSinProvokedChaos := true
      hiddenReunificationAcrossAllNations := true
      remotePreparationInAbrahamCall := true
      immediatePreparationInIsraelElection := true
      prophetsDenounceInfidelityAndAnnounceNewCovenant := true }
  institution :=
    { ecclesial := witnessPlanEcclesial
      crossEucharistCfg := mkValidChannel .eucharist
      evangelicalCharityAct := mkPlanGoodAct
      selfishRejectionAct := mkPlanEvilAct
      eschatology := witnessPlanEschatology
      sonAccomplishesFathersPlanByPreachingReign := true
      churchIsReignOfChristAlreadyInMystery := true
      kingdomShinesInWordWorksAndPresence := true
      littleFlockGivenNewActingWayAndPrayer := true
      permanentStructureTwelveAndPeterHead := ⟨rfl, rfl, rfl⟩
      twelveShareMissionPowerAndLot := true
      bornFromCrossSelfGivingAndPiercedSide := true
      anticipatedInEucharistInstitution := ⟨rfl, rfl, rfl, rfl⟩
      pentecostSpiritSanctifiesAndDisplaysChurch := true
      intrinsicallyMissionaryConvocationToNations := true
      spiritDirectsViaHierarchicAndCharismaticGifts := true
      seedAndBeginningOfKingdomOnEarth := true
      charityHumilityPreceptsEvaluatedGood := ⟨rfl, rfl, rfl, rfl, rfl⟩
      perfectedOnlyInHeavenAfterPilgrimTrials := ⟨rfl, rfl, rfl⟩
      allJustFromAbelToLastElectGathered := true }
  mysterySacrament :=
    { ecclesial := witnessPlanEcclesial
      christology := witnessPlanHypostaticUnion
      polarityPresent := fun _ => True
      sevenSacramentsGraceChannel := mkValidChannel
      inHistoryYetTranscendsHistorySeenByFaith := true
      allThreePolarityPairsHold := fun _ => trivial
      oneComplexRealityHumanSubordinatedToDivine := ⟨rfl, rfl⟩
      fulfillsChristMysteryAndNuptialUnion := true
      structureOrderedToHolinessMarianPrecedesPetrine := true
      mysteriumAndSacramentumRootedInChrist := true
      allSevenSacramentsValidAndFruitfulChannels := fun k => by
        cases k <;> exact ⟨rfl, rfl, rfl⟩
      churchAnalogicallyCalledSacramentContainingGrace := true
      signAndInstrumentOfDivineUnionAndHumanUnity := true
      universalSacramentManifestingGodsLovePlan := true
      humanRaceDestinedAsOnePeopleBodyAndTemple := true }
  wordAsConvokingAgentAndEucharisticNourishment := False
  resurrectionFulfillmentAndRev14_4Assembly := False
  frameAndEtymologyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  planFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  institutionFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mysteryFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalChurchInGodsPlanWitness`:
1. Multi-element domain distinctness across Creator/Church/Member entities, Hypostatic
   natures, Trinitarian hypostases, Ecclesial communities, `PrivatioBoni` hosts,
   eschatological judgments, and `MoralAct` objects;
2. Direct *In Brief* entailments (`InBrief779`, `InBrief780`) hold with zero bridges;
3. Bridge-dependent *In Brief* conclusions (`InBrief777`, `InBrief778`) strictly fail
   without their explicit unassumed bridge hypotheses.
-/
theorem canonicalChurchInGodsPlanWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalChurchInGodsPlanWitness.credalFrame.analogical.Entity, e1 ≠ e2) ∧
    (canonicalChurchInGodsPlanWitness.credalFrame.christology.divineNature ≠
      canonicalChurchInGodsPlanWitness.credalFrame.christology.humanNature) ∧
    (canonicalChurchInGodsPlanWitness.credalFrame.ecclesial.catholicChurch ≠
      canonicalChurchInGodsPlanWitness.credalFrame.ecclesial.separatedCommunity) ∧
    (canonicalChurchInGodsPlanWitness.eternalPlan.intactHost ≠
      canonicalChurchInGodsPlanWitness.eternalPlan.fallenCreatureHost) ∧
    (canonicalChurchInGodsPlanWitness.institution.eschatology.particularTiming ≠
      canonicalChurchInGodsPlanWitness.institution.eschatology.generalTiming) ∧
    (canonicalChurchInGodsPlanWitness.institution.evangelicalCharityAct ≠
      canonicalChurchInGodsPlanWitness.institution.selfishRejectionAct) ∧
    InBrief779 canonicalChurchInGodsPlanWitness ∧
    InBrief780 canonicalChurchInGodsPlanWitness ∧
    ¬ InBrief777 canonicalChurchInGodsPlanWitness ∧
    ¬ InBrief778 canonicalChurchInGodsPlanWitness := by
  have hcred := credal_analogical_distinction_and_ecclesial_marks canonicalChurchInGodsPlanWitness
  have hplan := plan_privatio_sacramental_deontic_and_eschatology canonicalChurchInGodsPlanWitness false
  refine ⟨⟨WitnessPlanEntity.creatorTriuneGod, WitnessPlanEntity.pilgrimChurchSociety, hcred.1.1⟩,
    hcred.2.1.1, hcred.2.2.1, hplan.1.2.2, hplan.2.2.2.1, ?_,
    body_directly_entails_inBrief779 canonicalChurchInGodsPlanWitness,
    body_directly_entails_inBrief780 canonicalChurchInGodsPlanWitness,
    ?_, ?_⟩
  · intro h
    have hlbl : ("charityHumilitySelfDenial" : String) = "pridefulRefusalOfCharity" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h777; exact h777.convocationPeopleAndEucharisticBody.2.2.2.2
  · intro h778; exact h778.meansGoalAndSixfoldSalvificEconomy.2.2.2.2.2.2.2

end FormalCCC.BlindA.Pillar1.ChurchInGodsPlan
