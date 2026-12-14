import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_26_FourMarksOfChurch`
(`CCC 811..870`, Tier 1, `60/60` paragraphs aligned with `inBriefBlock_27` / `B27`):
- Register composition verified directly against `p1Chunk16` and `p1Chunk17`:
  `39 R1_ONTOLOGY`, `5 R2_SACRAMENTAL` (`815, 833, 837, 861, 862`),
  `7 R3_DEONTIC` (`817, 818, 821, 848, 849, 851, 863`), and
  `9 R4_PASTORAL` (`822, 826, 828, 852, 853, 854, 855, 856, 864`), plus
  exact secondary register assignments (`15 R1`, `18 R2`, `9 R3`, `2 R4`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `9` `R4_PASTORAL` paragraphs via
  `PastoralAnchor`, `TypologicalPrefiguration`, and `FourMarksPastoralWitness`
  (with explicit proof that no `R4_PASTORAL` node carries `LITURGICAL`/`SCRIPTURE`
  footnotes required by `LiturgicalPrayerAnchor`, whereas `839` and `857` carry
  `LITURGICAL` citations in `R1_ONTOLOGY`).
- Substantive formalization of all `51` `R1..R3` paragraphs across:
  1. Creedal notes, credibility motif, and eschatological New Jerusalem (`811..812, 865`)
  2. Unity (`813..822`): Trinitarian exemplar, legitimate diversity, canonical visible bonds,
     *subsistit in* ecclesiology, sinful ruptures vs. inculpable separation, outside elements,
     indefectible unity, and ecumenical duties
  3. Holiness (`823..829`): Bridegroom/Spirit sanctification, imperfect pilgrim holiness,
     charity as soul, sinless Head vs. penitent Church embracing sinners, and Marian fullness
  4. Catholicity (`830..856`): twofold internal/missionary catholicity, local and particular
     Churches in Roman communion, anti-federalism, concentric belonging circles (Catholics,
     baptized non-Catholics/Orthodox, Jewish covenant, Muslims, other religions), Noah's ark,
     positive *extra ecclesiam* with culpable refusal vs. invincible ignorance, and Triune mission
  5. Apostolicity (`857..864`): threefold apostolicity, Christological emissary delegation,
     intransmissible eyewitness vs. permanent episcopal succession, Petrine communion, and
     universal lay/ordained apostolate
- *In Brief* block `B27` (`866..870`) without smoothing: direct zero-bridge entailments
  for `868` and `870`, direct Body cores for `866`, `867`, and `869`, and explicit
  unassumed `Prop` bridges (`Bridge866`, `Bridge867`, `Bridge869`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.FourMarksOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 60 Structural Nodes & Register Checks (`CCC 811..870`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
Cluster descriptor for `P1_26_FourMarksOfChurch` (`CCC 811..870`, Tier 1).
-/
def clusterRef_P1_26 : ClusterRef :=
  { clusterId := "P1_26_FourMarksOfChurch"
    pillar := 1
    startId := 811
    endId := 870
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen16 : p1Chunk16.length = 50 := p1Chunk16_len
private theorem hLen17 : p1Chunk17.length = 50 := p1Chunk17_len

private theorem mem_chunk16_valid {idx : Nat} (h : idx < p1Chunk16.length) :
    nodeValid (p1Chunk16[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk16_valid _ (List.getElem_mem h)

private theorem mem_chunk17_valid {idx : Nat} (h : idx < p1Chunk17.length) :
    nodeValid (p1Chunk17[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk17_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY -/
def node811 : ParagraphNode := p1Chunk16[10]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY -/
def node812 : ParagraphNode := p1Chunk16[11]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY -/
def node813 : ParagraphNode := p1Chunk16[12]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY -/
def node814 : ParagraphNode := p1Chunk16[13]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL -/
def node815 : ParagraphNode := p1Chunk16[14]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY -/
def node816 : ParagraphNode := p1Chunk16[15]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=817 span=0..707 register=R3_DEONTIC -/
def node817 : ParagraphNode := p1Chunk16[16]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=818 span=0..511 register=R3_DEONTIC -/
def node818 : ParagraphNode := p1Chunk16[17]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY -/
def node819 : ParagraphNode := p1Chunk16[18]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY -/
def node820 : ParagraphNode := p1Chunk16[19]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=821 span=0..951 register=R3_DEONTIC -/
def node821 : ParagraphNode := p1Chunk16[20]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
def node822 : ParagraphNode := p1Chunk16[21]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY -/
def node823 : ParagraphNode := p1Chunk16[22]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY -/
def node824 : ParagraphNode := p1Chunk16[23]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY -/
def node825 : ParagraphNode := p1Chunk16[24]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
def node826 : ParagraphNode := p1Chunk16[25]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY -/
def node827 : ParagraphNode := p1Chunk16[26]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
def node828 : ParagraphNode := p1Chunk16[27]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY -/
def node829 : ParagraphNode := p1Chunk16[28]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY -/
def node830 : ParagraphNode := p1Chunk16[29]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY -/
def node831 : ParagraphNode := p1Chunk16[30]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY -/
def node832 : ParagraphNode := p1Chunk16[31]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL -/
def node833 : ParagraphNode := p1Chunk16[32]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY -/
def node834 : ParagraphNode := p1Chunk16[33]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY -/
def node835 : ParagraphNode := p1Chunk16[34]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY -/
def node836 : ParagraphNode := p1Chunk16[35]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL -/
def node837 : ParagraphNode := p1Chunk16[36]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY -/
def node838 : ParagraphNode := p1Chunk16[37]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY -/
def node839 : ParagraphNode := p1Chunk16[38]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY -/
def node840 : ParagraphNode := p1Chunk16[39]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY -/
def node841 : ParagraphNode := p1Chunk16[40]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY -/
def node842 : ParagraphNode := p1Chunk16[41]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY -/
def node843 : ParagraphNode := p1Chunk16[42]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY -/
def node844 : ParagraphNode := p1Chunk16[43]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY -/
def node845 : ParagraphNode := p1Chunk16[44]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY -/
def node846 : ParagraphNode := p1Chunk16[45]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY -/
def node847 : ParagraphNode := p1Chunk16[46]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=848 span=0..263 register=R3_DEONTIC -/
def node848 : ParagraphNode := p1Chunk16[47]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=849 span=0..526 register=R3_DEONTIC -/
def node849 : ParagraphNode := p1Chunk16[48]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY -/
def node850 : ParagraphNode := p1Chunk16[49]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=851 span=0..692 register=R3_DEONTIC -/
def node851 : ParagraphNode := p1Chunk17[0]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
def node852 : ParagraphNode := p1Chunk17[1]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=853 span=0..495 register=R4_PASTORAL -/
def node853 : ParagraphNode := p1Chunk17[2]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
def node854 : ParagraphNode := p1Chunk17[3]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
def node855 : ParagraphNode := p1Chunk17[4]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=856 span=0..584 register=R4_PASTORAL -/
def node856 : ParagraphNode := p1Chunk17[5]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY -/
def node857 : ParagraphNode := p1Chunk17[6]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY -/
def node858 : ParagraphNode := p1Chunk17[7]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY -/
def node859 : ParagraphNode := p1Chunk17[8]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY -/
def node860 : ParagraphNode := p1Chunk17[9]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL -/
def node861 : ParagraphNode := p1Chunk17[10]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL -/
def node862 : ParagraphNode := p1Chunk17[11]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=863 span=0..498 register=R3_DEONTIC -/
def node863 : ParagraphNode := p1Chunk17[12]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
def node864 : ParagraphNode := p1Chunk17[13]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY -/
def node865 : ParagraphNode := p1Chunk17[14]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY -/
def node866 : ParagraphNode := p1Chunk17[15]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
def node867 : ParagraphNode := p1Chunk17[16]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY -/
def node868 : ParagraphNode := p1Chunk17[17]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY -/
def node869 : ParagraphNode := p1Chunk17[18]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY -/
def node870 : ParagraphNode := p1Chunk17[19]'(by rw [hLen17]; omega)

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Ordered sequence of all 55 Body nodes (`CCC 811..865`) in `inBriefBlock_27`.
-/
def b27BodyNodes : List ParagraphNode :=
  [node811, node812, node813, node814, node815, node816, node817, node818, node819, node820,
   node821, node822, node823, node824, node825, node826, node827, node828, node829, node830,
   node831, node832, node833, node834, node835, node836, node837, node838, node839, node840,
   node841, node842, node843, node844, node845, node846, node847, node848, node849, node850,
   node851, node852, node853, node854, node855, node856, node857, node858, node859, node860,
   node861, node862, node863, node864, node865]

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Ordered sequence of the 5 *In Brief* nodes (`CCC 866..870`) in `inBriefBlock_27`.
-/
def b27InBriefNodes : List ParagraphNode :=
  [node866, node867, node868, node869, node870]

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Complete ordered list of all 60 structural nodes (`CCC 811..870`) in `P1_26_FourMarksOfChurch`.
-/
def fourMarksNodes : List ParagraphNode :=
  b27BodyNodes ++ b27InBriefNodes

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=849 span=0..526 register=R3_DEONTIC
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Verification that `clusterRef_P1_26`, `inBriefBlock_27` (`B27`), and all 60 structural nodes
align with exact primary counts (`39 R1`, `5 R2`, `7 R3`, `9 R4`) and exact secondary counts
(`15 R1`, `18 R2`, `9 R3`, `2 R4`).
-/
theorem clusterAndBlock_B27_consistent :
    clusterRef_P1_26.isValid = true ∧
    blockValid inBriefBlock_27 = true ∧
    fourMarksNodes.length = 60 ∧
    b27BodyNodes.length = 55 ∧
    fourMarksNodes.map (·.cccId) = inBriefBlock_27.bodyIds ++ inBriefBlock_27.inBriefIds ∧
    inBriefBlock_27.inBriefIds = [866, 867, 868, 869, 870] ∧
    fourMarksNodes.all nodeValid = true ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 39 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 5 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 7 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 9 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 15 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 18 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 9 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [fourMarksNodes, b27BodyNodes, b27InBriefNodes, List.cons_append,
    List.nil_append, List.all_cons, List.all_nil,
    node811, node812, node813, node814, node815, node816, node817, node818, node819, node820,
    node821, node822, node823, node824, node825, node826, node827, node828, node829, node830,
    node831, node832, node833, node834, node835, node836, node837, node838, node839, node840,
    node841, node842, node843, node844, node845, node846, node847, node848, node849, node850,
    node851, node852, node853, node854, node855, node856, node857, node858, node859, node860,
    node861, node862, node863, node864, node865, node866, node867, node868, node869, node870,
    mem_chunk16_valid, mem_chunk17_valid, Bool.and_self]

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=849 span=0..526 register=R3_DEONTIC
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Exact secondary-register assignment checks on key multi-register nodes across `CCC 811..870`.
-/
theorem fourMarks_secondary_registers_verified :
    node815.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node816.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node817.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node818.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node821.secondaryRegisters = [.R4_PASTORAL] ∧
    node829.secondaryRegisters = [.R4_PASTORAL] ∧
    node833.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node837.secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    node846.secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    node847.secondaryRegisters = [.R3_DEONTIC] ∧
    node848.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node849.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node851.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node861.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node862.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node863.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node869.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node870.secondaryRegisters = [.R2_SACRAMENTAL] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors for All 9 `R4_PASTORAL` Nodes -/

private def mkP1Chunk16Pastoral
    (idx : Nat) (hidx : idx < p1Chunk16.length)
    (cid clen : Nat)
    (hId : (p1Chunk16[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk16[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk16[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk16[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk16_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

private def mkP1Chunk17Pastoral
    (idx : Nat) (hidx : idx < p1Chunk17.length)
    (cid clen : Nat)
    (hId : (p1Chunk17[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk17[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk17[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk17[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk17_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
def pa822 : PastoralAnchor := mkP1Chunk16Pastoral 21 (by rw [hLen16]; omega) 822 403 rfl rfl rfl
/-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
def pa826 : PastoralAnchor := mkP1Chunk16Pastoral 25 (by rw [hLen16]; omega) 826 642 rfl rfl rfl
/-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
def pa828 : PastoralAnchor := mkP1Chunk16Pastoral 27 (by rw [hLen16]; omega) 828 529 rfl rfl rfl
/-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
def pa852 : PastoralAnchor := mkP1Chunk17Pastoral 1 (by rw [hLen17]; omega) 852 586 rfl rfl rfl
/-- @provenance ccc_id=853 span=0..495 register=R4_PASTORAL -/
def pa853 : PastoralAnchor := mkP1Chunk17Pastoral 2 (by rw [hLen17]; omega) 853 495 rfl rfl rfl
/-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
def pa854 : PastoralAnchor := mkP1Chunk17Pastoral 3 (by rw [hLen17]; omega) 854 860 rfl rfl rfl
/-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
def pa855 : PastoralAnchor := mkP1Chunk17Pastoral 4 (by rw [hLen17]; omega) 855 419 rfl rfl rfl
/-- @provenance ccc_id=856 span=0..584 register=R4_PASTORAL -/
def pa856 : PastoralAnchor := mkP1Chunk17Pastoral 5 (by rw [hLen17]; omega) 856 584 rfl rfl rfl
/-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
def pa864 : PastoralAnchor := mkP1Chunk17Pastoral 13 (by rw [hLen17]; omega) 864 465 rfl rfl rfl

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
Petitionary prayer anchor for `CCC 822`: ecumenical reconciliation transcends unaided
human capacities and trusts in Christ's intercession, the Father's love, and the Spirit.
-/
def typo822 : TypologicalPrefiguration :=
  { anchor := pa822
    figureKind := .petitionaryPrayer
    fulfillmentCccIds := [813, 820, 821, 866]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Eucharistic and doxological anchor for `CCC 864`: ordained and lay apostolic
fruitfulness flows from vital union with Christ and charity drawn from the Eucharist.
-/
def typo864 : TypologicalPrefiguration :=
  { anchor := pa864
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [824, 828, 863, 1324]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Complete ordered list of all `9` `PastoralAnchor` records in `P1_26_FourMarksOfChurch`.
-/
def fourMarksPastoralAnchors : List PastoralAnchor :=
  [pa822, pa826, pa828, pa852, pa853, pa854, pa855, pa856, pa864]

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=852 span=0..586 register=R4_PASTORAL
@provenance ccc_id=853 span=0..495 register=R4_PASTORAL
@provenance ccc_id=854 span=0..860 register=R4_PASTORAL
@provenance ccc_id=855 span=0..419 register=R4_PASTORAL
@provenance ccc_id=856 span=0..584 register=R4_PASTORAL
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Verification of all `9` `R4_PASTORAL` structural anchors (`CCC 822, 826, 828, 852..856, 864`):
exact IDs, span bounds, `R4_PASTORAL` registration, and secondary register alignment.
-/
theorem fourMarksPastoralAnchors_verified :
    fourMarksPastoralAnchors.length = 9 ∧
    fourMarksPastoralAnchors.map (·.node.cccId) = [822, 826, 828, 852, 853, 854, 855, 856, 864] ∧
    (∀ pa ∈ fourMarksPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    node822.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node826.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node828.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node852.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node853.secondaryRegisters = [.R3_DEONTIC] ∧
    node854.secondaryRegisters = [] ∧
    node855.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node856.secondaryRegisters = [.R3_DEONTIC] ∧
    node864.secondaryRegisters = [.R2_SACRAMENTAL] := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pa _
  exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
No `R4_PASTORAL` node in `CCC 811..870` has a `LITURGICAL` or `SCRIPTURE` footnote category
(all `9` carry `COUNCIL`, `PAPAL`, `PATRISTIC`, or `OTHER` citations), so no
`LiturgicalPrayerAnchor` inhabits `fourMarksPastoralAnchors`, while `node839` and `node857`
carry `LITURGICAL` footnotes in `R1_ONTOLOGY`.
-/
theorem no_liturgicalPrayerAnchor_in_fourMarks :
    (∀ lpa : LiturgicalPrayerAnchor, lpa.anchor ∈ fourMarksPastoralAnchors → False) ∧
    node839.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
    node857.footnotes.any (fun f => f.category == .LITURGICAL) = true := by
  refine ⟨?_, rfl, rfl⟩
  intro lpa hmem
  have hnone :
      fourMarksPastoralAnchors.all
        (fun pa => !(pa.node.footnotes.any
          (fun f => f.category == .LITURGICAL || f.category == .SCRIPTURE))) = true := rfl
  have hfalse := List.all_eq_true.mp hnone lpa.anchor hmem
  rw [lpa.hasLiturgicalOrScripturalSource] at hfalse
  cases hfalse

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=852 span=0..586 register=R4_PASTORAL
@provenance ccc_id=853 span=0..495 register=R4_PASTORAL
@provenance ccc_id=854 span=0..860 register=R4_PASTORAL
@provenance ccc_id=855 span=0..419 register=R4_PASTORAL
@provenance ccc_id=856 span=0..584 register=R4_PASTORAL
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Non-vacuous pastoral model unifying all `9` `R4_PASTORAL` paragraphs with `SupernaturalLife`,
`SacramentalConfig` (`828, 864`), and `MoralAct` (`853, 856`).
-/
structure FourMarksPastoralWitness where
  ecumenicalHopeLife : SupernaturalLife
  charityHeartLife : SupernaturalLife
  saintsHopeEucharistCfg : SacramentalConfig
  apostolateEucharistCfg : SacramentalConfig
  pilgrimCrossPenanceAct : MoralAct
  respectfulDialogueAct : MoralAct
  /-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
  ecumenicalHopeSurpassesHumanPower :
    ecumenicalHopeLife.isActive = true ∧
    ecumenicalHopeLife.hope = true ∧
    ecumenicalHopeLife.charity = true
  unityInvolvesClergyAndLaityAlike : Bool
  /-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
  charityIsHeartDrivingAllMembers :
    charityHeartLife.isActive = true ∧ charityHeartLife.charity = true
  /-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
  canonizedSaintsSustainHopeAndRenewal :
    saintsHopeEucharistCfg.sacrament = .eucharist ∧
    saintsHopeEucharistCfg.isValid = true ∧
    saintsHopeEucharistCfg.isFruitful = true
  holinessIsHiddenSourceOfApostolicZeal : Bool
  /-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
  spiritPrincipalAgentLeadsKenoticMartyrWay : Bool
  /-- @provenance ccc_id=853 span=0..495 register=R4_PASTORAL -/
  pilgrimPenanceAndCrossOvercomesWeakness :
    pilgrimCrossPenanceAct.isDeliberate = true ∧
    pilgrimCrossPenanceAct.isIntegralGood = true ∧
    pilgrimCrossPenanceAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
  missionRequiresPatienceInculturationAndDegrees : Bool
  /-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
  christianDivisionsHinderFullCatholicExpression : Bool
  /-- @provenance ccc_id=856 span=0..584 register=R4_PASTORAL -/
  dialogueDiscernsHiddenGraceAndPurifiesError :
    respectfulDialogueAct.isDeliberate = true ∧
    respectfulDialogueAct.isIntegralGood = true ∧
    respectfulDialogueAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
  apostolicFruitfulnessFromUnionAndEucharisticCharity :
    apostolateEucharistCfg.sacrament = .eucharist ∧
    apostolateEucharistCfg.isValid = true ∧
    apostolateEucharistCfg.isLicit = true ∧
    apostolateEucharistCfg.isFruitful = true

/-! ## Section 2: Doctrinal Taxonomies (`CCC 811..865`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
The four inseparable creedal attributes of the Church (`CCC 811, 865`).
-/
inductive EcclesialNote where
  | one
  | holy
  | catholic
  | apostolic
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
Canonical taxonomy of sinful ruptures wounding visible ecclesial communion (`CCC 817`, CIC can. 751).
-/
inductive UnityRuptureKind where
  | heresy
  | apostasy
  | schism
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
Seven concrete spiritual, moral, and dialogical duties for ecumenical reconciliation (`CCC 821`).
-/
inductive EcumenicalRequirement where
  | permanentRenewal
  | heartConversion
  | commonPrayer
  | fraternalKnowledge
  | ecumenicalFormation
  | theologicalDialogue
  | charitableCollaboration
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
Two complementary senses of ecclesial catholicity (`CCC 830..831`): internal fullness of
salvific means in Christ and universal missionary sending to all humanity.
-/
inductive CatholicitySense where
  | internalFullnessOfMeans
  | universalHumanMission
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY
Concentric relationship tiers by which humanity belongs or is ordered to Catholic unity
(`CCC 836..844`).
-/
inductive ConcentricBelongingCircle where
  | catholicFull
  | baptizedSeparated
  | jewishCovenant
  | muslimMonotheism
  | otherTraditions
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
Mapping each concentric circle (`CCC 836..844`) to `Kernel.CreedExt.CommunionStatus`.
-/
def ConcentricBelongingCircle.status : ConcentricBelongingCircle → CommunionStatus
  | .catholicFull => .fullIncorporation
  | .baptizedSeparated => .imperfectEcclesialCommunion
  | .jewishCovenant => .orderedWithoutVisibleIncorporation
  | .muslimMonotheism => .orderedWithoutVisibleIncorporation
  | .otherTraditions => .orderedWithoutVisibleIncorporation

/--
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
Competing readings of *extra ecclesiam nulla salus* (`CCC 846..847`): positive Christological
mediation versus rigorist condemnation of the invincibly ignorant or relativist indifferentism.
-/
inductive EensInterpretation where
  | positiveChristBodyMediation
  | rigoristExclusiveDamnation
  | relativistIndifferentism
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY -/
def isOrthodoxEensReading : EensInterpretation → Bool
  | .positiveChristBodyMediation => true
  | _ => false

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
Three foundational modes by which the Church is apostolic (`CCC 857`).
-/
inductive ApostolicDimension where
  | eyewitnessFoundation
  | faithDepositPreservation
  | episcopalSuccessionGovernance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
Structural duality within the apostolic office (`CCC 860`): intransmissible Resurrection
eyewitness foundation versus permanent pastoral ministry transmitted to successors.
-/
inductive ApostolicOfficeAspect where
  | intransmissibleWitness
  | permanentPastoralOffice
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine (`CCC 811..865`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Foundational unity of the four creedal notes (`811`), rational credibility motif (`812`),
and eschatological consummation as New Jerusalem (`865`), anchored in `EcclesialCommunion`,
`HypostaticUnion`, and `EschatologicalJudgment`.
-/
structure FourNotesFoundationAndCredibility where
  ecclesial : EcclesialCommunion
  christology : HypostaticUnion
  eschatology : EschatologicalJudgment
  noteActive : EcclesialNote → Prop
  /-- @provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY -/
  fourMarksInseparableAndChristSpiritGiven :
    ecclesial.isCanonical = true ∧
    ecclesial.marks.allFourHold = true ∧
    christology.isCanonical = true ∧
    (∀ n : EcclesialNote, noteActive n)
  marksNotSelfDerivedCalledToRealize : Bool
  /-- @provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY -/
  faithDiscernsOriginReasonSeesCredibilitySign : Bool
  /-- @provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY -/
  kingdomAlreadyPresentAndGrowingTowardParousia : Bool
  eschatologicalBrideAndTwelveFoundations :
    eschatology.isCanonical = true ∧
    eschatology.newHeavensAndNewEarth = true ∧
    eschatology.generalRevealsCosmicMeaning = true

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
Doctrine of the Church's Unity and Ecumenism (`CCC 813..821`), uniting `TrinitarianOntology`,
`EcclesialCommunion`, `SacramentalConfig`, and `MoralAct`.
-/
structure MarkOneUnityAndEcumenism where
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  unityBaptismCfg : SacramentalConfig
  unityEucharistCfg : SacramentalConfig
  unityOrdersCfg : SacramentalConfig
  separatedBaptismCfg : SacramentalConfig
  sinfulDivisionAct : MoralAct
  bornIntoSeparationAct : MoralAct
  ecumenicalRenewalAct : MoralAct
  ruptureDistinguished : UnityRuptureKind → Prop
  ecumenicalDuty : EcumenicalRequirement → Prop
  /-- @provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY -/
  trinitarianExemplarChristCrossAndSpiritSoul :
    (∀ o : trinity.DivineOusia, o = trinity.godOusia) ∧
    trinity.father ≠ trinity.son ∧
    trinity.son ≠ trinity.holySpirit ∧
    trinity.father ≠ trinity.holySpirit ∧
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  unityEssentialToChurch : Bool
  /-- @provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY -/
  richDiversityCompatibleWithUnity : Bool
  sinConstantlyThreatensUnity : Bool
  /-- @provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL -/
  visibleBondsOfFaithSacramentsAndOrders :
    unityBaptismCfg.sacrament = .baptism ∧
    unityBaptismCfg.isValid = true ∧
    unityEucharistCfg.sacrament = .eucharist ∧
    unityEucharistCfg.isValid = true ∧
    unityEucharistCfg.isLicit = true ∧
    unityOrdersCfg.sacrament = .holyOrders ∧
    unityOrdersCfg.isValid = true ∧
    unityOrdersCfg.isLicit = true
  /-- @provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY -/
  soleChurchSubsistsInPetrineCatholicCommunion :
    ecclesial.isCanonical = true ∧
    ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  /-- @provenance ccc_id=817 span=0..707 register=R3_DEONTIC -/
  historicalRiftsInvolvedMutualBlameAndSin :
    (∀ r : UnityRuptureKind, ruptureDistinguished r) ∧
    sinfulDivisionAct.isDeliberate = true ∧
    sinfulDivisionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=818 span=0..511 register=R3_DEONTIC -/
  bornSeparatedExemptFromSinAndBaptizedBrothers :
    bornIntoSeparationAct.isDeliberate = true ∧
    bornIntoSeparationAct.object.isIntrinsicallyDisordered = true ∧
    bornIntoSeparationAct.conscience.invincibleIgnorance = true ∧
    bornIntoSeparationAct.conscience.culpableNegligence = false ∧
    separatedBaptismCfg.sacrament = .baptism ∧
    separatedBaptismCfg.isValid = true ∧
    separatedBaptismCfg.isFruitful = true
  /-- @provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY -/
  outsideElementsDerivePowerAndImpelToUnity :
    ecclesial.elementsDerivePowerFromFullness = true
  /-- @provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY -/
  indefectibleUnitySubsistsYetCallsForIncrease : Bool
  /-- @provenance ccc_id=821 span=0..951 register=R3_DEONTIC -/
  allSevenEcumenicalDutiesRequired :
    (∀ req : EcumenicalRequirement, ecumenicalDuty req) ∧
    ecumenicalRenewalAct.isDeliberate = true ∧
    ecumenicalRenewalAct.isIntegralGood = true ∧
    ecumenicalRenewalAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Doctrine of the Church's Holiness (`CCC 823..825, 827, 829`): unfailing Bridegroom-Spirit
holiness, fullness of sanctifying means, pilgrim imperfection, ongoing purification amid
sinners, and Marian spotless realization.
-/
structure MarkTwoHolinessAndPurification where
  ecclesial : EcclesialCommunion
  baptizedGraceLife : SupernaturalLife
  universalHolinessAct : MoralAct
  penanceRenewalAct : MoralAct
  /-- @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY -/
  unfailingHolinessFromChristBridegroomAndSpirit :
    ecclesial.marks.isHoly = true ∧
    baptizedGraceLife.isActive = true ∧
    baptizedGraceLife.grace.indwellingTrinity = true
  /-- @provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY -/
  sanctifiedAndSanctifyingFullnessOfMeans : Bool
  /-- @provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY -/
  realYetImperfectEarthlySanctityUniversalCall :
    universalHolinessAct.isDeliberate = true ∧
    universalHolinessAct.isIntegralGood = true ∧
    universalHolinessAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY -/
  christSinlessWhileChurchClaspsSinnersInPenance :
    ecclesial.includesSinnersWhileRemainingHoly = true ∧
    penanceRenewalAct.isDeliberate = true ∧
    penanceRenewalAct.isIntegralGood = true ∧
    penanceRenewalAct.evaluateObjective = .morallyGood
  evenMinistersAcknowledgeSinfulness : Bool
  /-- @provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY -/
  inBlessedVirginAlreadyAllHolyPerfection : Bool

/--
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
@provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY
@provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=849 span=0..526 register=R3_DEONTIC
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
Doctrine of Catholicity, Concentric Relations, *Extra Ecclesiam*, and Triune Mission
(`CCC 830..851`).
-/
structure MarkThreeCatholicityAndRelations where
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  localEucharistCfg : SacramentalConfig
  particularBishopOrdersCfg : SacramentalConfig
  fullCommunionBaptismCfg : SacramentalConfig
  nonCatholicBaptismCfg : SacramentalConfig
  greatCommissionBaptismCfg : SacramentalConfig
  implicitDesireGrace : ExtraordinaryGraceWitness
  inBodyWithoutCharityAct : MoralAct
  idolatryErrorAct : MoralAct
  knowingRefusalAct : MoralAct
  inculpableIgnoranceSeekerAct : MoralAct
  evangelizeObligationAct : MoralAct
  missionaryCharityUrgeAct : MoralAct
  catholicitySenseHolds : CatholicitySense → Prop
  circleRelated : ConcentricBelongingCircle → Prop
  eensReadingHeld : EensInterpretation → Prop
  /-- @provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY -/
  internalFullnessFromPentecostToParousia :
    catholicitySenseHolds .internalFullnessOfMeans ∧
    ecclesial.marks.isCatholic = true
  /-- @provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY -/
  universalMissionGatheringHumanityAsOnePeople :
    catholicitySenseHolds .universalHumanMission
  /-- @provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY -/
  universalChurchPresentInLocalEucharisticAssemblies :
    localEucharistCfg.sacrament = .eucharist ∧
    localEucharistCfg.isValid = true ∧
    localEucharistCfg.isLicit = true ∧
    localEucharistCfg.isFruitful = true
  /-- @provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL -/
  particularChurchInApostolicBishopCommunion :
    particularBishopOrdersCfg.sacrament = .holyOrders ∧
    particularBishopOrdersCfg.isValid = true ∧
    particularBishopOrdersCfg.isLicit = true
  /-- @provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY -/
  fullCatholicityViaCommunionWithChurchOfRome :
    ecclesial.foundation.petrinePrimacyAndSuccession = true
  /-- @provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY -/
  notFederationOfLocalsRichRiteDiversity :
    ecclesial.universalNotMereFederationOfLocals = true
  /-- @provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY -/
  allHumanityCalledOrOrderedToCatholicUnity :
    ∀ c : ConcentricBelongingCircle, circleRelated c
  /-- @provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL -/
  fullIncorporationBondsAndCharityPerseverance :
    fullCommunionBaptismCfg.sacrament = .baptism ∧
    fullCommunionBaptismCfg.isValid = true ∧
    inBodyWithoutCharityAct.isDeliberate = true ∧
    inBodyWithoutCharityAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY -/
  imperfectBaptizedCommunionAndOrthodoxCloseness :
    nonCatholicBaptismCfg.sacrament = .baptism ∧
    nonCatholicBaptismCfg.isValid = true ∧
    ConcentricBelongingCircle.baptizedSeparated.status = .imperfectEcclesialCommunion
  orthodoxProfoundEucharisticProximity : Bool
  /-- @provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY -/
  jewishPeopleIrrevocableCovenantAndGifts : Bool
  /-- @provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY -/
  christiansAwaitReturnedLordVsHiddenMessiahWait : Bool
  /-- @provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY -/
  muslimsAcknowledgeCreatorHoldAbrahamicFaith : Bool
  /-- @provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY -/
  commonHumanOriginAndDestinyAcrossAllNations : Bool
  /-- @provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY -/
  truthAndGoodnessAsPraeparatioEvangelica : Bool
  /-- @provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY -/
  religiousErrorIdolatryAndDespairDisfigureImage :
    idolatryErrorAct.isDeliberate = true ∧
    idolatryErrorAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY -/
  noahArkPrefiguresChurchReconciledWorld : Bool
  /-- @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY -/
  positiveExtraEcclesiamAndCulpableKnowingRefusal :
    eensReadingHeld .positiveChristBodyMediation ∧
    (∀ r : EensInterpretation, isOrthodoxEensReading r = false → ¬ eensReadingHeld r) ∧
    knowingRefusalAct.isDeliberate = true ∧
    knowingRefusalAct.object.isIntrinsicallyDisordered = true ∧
    knowingRefusalAct.conscience.invincibleIgnorance = false ∧
    knowingRefusalAct.conscience.culpableNegligence = true ∧
    knowingRefusalAct.circumstances.all (fun c => c.responsibilityModifier == .none) = true
  /-- @provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY -/
  invincibleIgnoranceSeekerMayAchieveSalvation :
    ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
    implicitDesireGrace.isCanonical = true ∧
    implicitDesireGrace.mode = .implicitDesire ∧
    inculpableIgnoranceSeekerAct.conscience.invincibleIgnorance = true ∧
    inculpableIgnoranceSeekerAct.conscience.culpableNegligence = false ∧
    inculpableIgnoranceSeekerAct.conscience.followsJudgmentInGoodFaith = true
  /-- @provenance ccc_id=848 span=0..263 register=R3_DEONTIC -/
  hiddenDivineWaysPreserveEvangelizationDutyAndRight :
    evangelizeObligationAct.isDeliberate = true ∧
    evangelizeObligationAct.isIntegralGood = true ∧
    evangelizeObligationAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=849 span=0..526 register=R3_DEONTIC -/
  greatCommissionUniversalSacramentAndTriuneBaptism :
    greatCommissionBaptismCfg.sacrament = .baptism ∧
    greatCommissionBaptismCfg.isValid = true ∧
    greatCommissionBaptismCfg.isLicit = true ∧
    greatCommissionBaptismCfg.form.trinitarianInvocation = true
  /-- @provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY -/
  missionOriginatesInSonAndSpiritEternalMissions :
    trinity.generates trinity.father trinity.son ∧
    trinity.spirates trinity.father trinity.son trinity.holySpirit
  /-- @provenance ccc_id=851 span=0..692 register=R3_DEONTIC -/
  universalSalvificWillUrgesTruthProclamation :
    missionaryCharityUrgeAct.isDeliberate = true ∧
    missionaryCharityUrgeAct.isIntegralGood = true ∧
    missionaryCharityUrgeAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
Doctrine of Apostolicity (`CCC 857..863`): threefold apostolic foundation, Christ's
emissary delegation, distinction of intransmissible witness from permanent pastoral
succession, divine institution of bishops with Peter, and universal Christian apostolate.
-/
structure MarkFourApostolicityAndMission where
  ecclesial : EcclesialCommunion
  apostolicOrdersCfg : SacramentalConfig
  layApostolateAct : MoralAct
  apostolateFreedom : HumanFreedom
  dimensionActive : ApostolicDimension → Prop
  aspectActive : ApostolicOfficeAspect → Prop
  /-- @provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY -/
  threefoldApostolicityHolds :
    ecclesial.marks.isApostolic = true ∧
    ecclesial.foundation.isValid = true ∧
    (∀ d : ApostolicDimension, dimensionActive d)
  /-- @provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY -/
  twelveApostlesContinueMissionFromFather : Bool
  /-- @provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY -/
  mandateAndPowerDerivedSolelyFromChrist : Bool
  /-- @provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY -/
  intransmissibleWitnessVsPermanentPastoralOffice :
    (∀ a : ApostolicOfficeAspect, aspectActive a) ∧
    ApostolicOfficeAspect.intransmissibleWitness ≠ ApostolicOfficeAspect.permanentPastoralOffice
  /-- @provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL -/
  testamentarySuccessionOfProvenShepherds :
    apostolicOrdersCfg.sacrament = .holyOrders ∧
    apostolicOrdersCfg.isValid = true ∧
    apostolicOrdersCfg.isLicit = true
  /-- @provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL -/
  permanentPetrineAndEpiscopalDivineInstitution :
    ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  /-- @provenance ccc_id=863 span=0..498 register=R3_DEONTIC -/
  christianVocationInherentlyApostolic :
    apostolateFreedom.isAuthenticExercise = true ∧
    layApostolateAct.isDeliberate = true ∧
    layApostolateAct.isIntegralGood = true ∧
    layApostolateAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Complete Body doctrine for `P1_26_FourMarksOfChurch` (`CCC 811..865`), integrating
all `46` `R1..R3` Body paragraphs and all `9` `R4_PASTORAL` anchors (`55/55` Body),
while isolating unassumed `Prop` bridge slots for *In Brief* summaries (`866, 867, 869`).
-/
structure FourMarksBodyDoctrine where
  notes : FourNotesFoundationAndCredibility
  unity : MarkOneUnityAndEcumenism
  holiness : MarkTwoHolinessAndPurification
  catholicity : MarkThreeCatholicityAndRelations
  apostolicity : MarkFourApostolicityAndMission
  pastoral : FourMarksPastoralWitness
  sharedEcclesialAlignment :
    unity.ecclesial = notes.ecclesial ∧
    holiness.ecclesial = notes.ecclesial ∧
    catholicity.ecclesial = notes.ecclesial ∧
    apostolicity.ecclesial = notes.ecclesial
  sharedTrinityAlignment :
    catholicity.trinity = unity.trinity
  /-- Unassumed `Prop` slots isolating *In Brief* doctrinal gaps (`866, 867, 869`). -/
  eph4OneHopeOvercomesAllDivisions : Prop
  sinlessOneMadeUpOfSinnersFormulation : Prop
  upheldInfalliblyInTruthClause : Prop
  /-- Body boolean invariants across `CCC 811..865`. -/
  bodyFlagsHold :
    notes.marksNotSelfDerivedCalledToRealize = true ∧
    notes.faithDiscernsOriginReasonSeesCredibilitySign = true ∧
    notes.kingdomAlreadyPresentAndGrowingTowardParousia = true ∧
    unity.unityEssentialToChurch = true ∧
    unity.richDiversityCompatibleWithUnity = true ∧
    unity.sinConstantlyThreatensUnity = true ∧
    unity.indefectibleUnitySubsistsYetCallsForIncrease = true ∧
    holiness.sanctifiedAndSanctifyingFullnessOfMeans = true ∧
    holiness.evenMinistersAcknowledgeSinfulness = true ∧
    holiness.inBlessedVirginAlreadyAllHolyPerfection = true ∧
    catholicity.orthodoxProfoundEucharisticProximity = true ∧
    catholicity.jewishPeopleIrrevocableCovenantAndGifts = true ∧
    catholicity.christiansAwaitReturnedLordVsHiddenMessiahWait = true ∧
    catholicity.muslimsAcknowledgeCreatorHoldAbrahamicFaith = true ∧
    catholicity.commonHumanOriginAndDestinyAcrossAllNations = true ∧
    catholicity.truthAndGoodnessAsPraeparatioEvangelica = true ∧
    catholicity.noahArkPrefiguresChurchReconciledWorld = true ∧
    apostolicity.twelveApostlesContinueMissionFromFather = true ∧
    apostolicity.mandateAndPowerDerivedSolelyFromChrist = true ∧
    pastoral.unityInvolvesClergyAndLaityAlike = true ∧
    pastoral.holinessIsHiddenSourceOfApostolicZeal = true ∧
    pastoral.spiritPrincipalAgentLeadsKenoticMartyrWay = true ∧
    pastoral.missionRequiresPatienceInculturationAndDegrees = true ∧
    pastoral.christianDivisionsHinderFullCatholicExpression = true

/-! ## Section 4: Substantive Cross-Register Coherence & Anti-Collapse Theorems -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
Trinitarian unity without modalist collapse and *subsistit in* ecclesial ontology
(`CCC 813, 816, 819, 850`):
1. The single indivisible `DivineOusia` preserves `father ≠ son ≠ holySpirit`;
2. Fullness of salvific means subsists in the Catholic Church (`catholicChurch ≠ separatedCommunity`);
3. Real sanctifying elements exist outside visible Petrine borders, blocking both
   relativist parity and rigorist exclusivism.
-/
theorem fourMarks_trinitarian_non_collapse_and_subsistit
    (B : FourMarksBodyDoctrine) :
    (B.unity.trinity.ousiaOf B.unity.trinity.father = B.unity.trinity.ousiaOf B.unity.trinity.son ∧
     B.unity.trinity.father ≠ B.unity.trinity.son ∧
     B.unity.trinity.son ≠ B.unity.trinity.holySpirit ∧
     ¬ (∀ x y : B.unity.trinity.DivineHypostasis, x = y)) ∧
    (B.notes.ecclesial.hasFullnessOfMeans B.notes.ecclesial.catholicChurch ∧
     B.notes.ecclesial.hasRealSanctifyingElements B.notes.ecclesial.separatedCommunity ∧
     ¬ B.notes.ecclesial.hasFullnessOfMeans B.notes.ecclesial.separatedCommunity ∧
     B.notes.ecclesial.catholicChurch ≠ B.notes.ecclesial.separatedCommunity) ∧
    (¬ (∀ c : B.notes.ecclesial.Community,
        B.notes.ecclesial.hasRealSanctifyingElements c →
        B.notes.ecclesial.hasFullnessOfMeans c) ∧
     ¬ (∀ c : B.notes.ecclesial.Community,
        B.notes.ecclesial.hasRealSanctifyingElements c →
        B.notes.ecclesial.inVisiblePetrineCommunion c)) := by
  have htr := ousia_identity_does_not_collapse_hypostases B.unity.trinity
  have hnonsol := no_hypostasis_one_element_collapse B.unity.trinity
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.notes.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism B.notes.ecclesial
  exact ⟨⟨htr.1, htr.2.2.1, htr.2.2.2.1, hnonsol⟩, hsub, hrel⟩

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
Deontic and sacramental separation in Unity (`CCC 815, 817, 818, 821`):
1. Sinful ruptures (heresy, apostasy, schism) are objectively `.morallyEvil`;
2. Christians born into separated communities lack personal culpability (`nonImputable`)
   while receiving valid, *ex opere operato* Baptism imprinting indelible character;
3. Visible sacramental bonds (`baptism, eucharist, holyOrders`) retain validity
   invariantly under minister holiness toggle `g : Bool`, and ecumenical renewal is `.morallyGood`.
-/
theorem unity_separates_sinful_ruptures_from_inculpable_baptism
    (B : FourMarksBodyDoctrine) (g : Bool) :
    B.unity.sinfulDivisionAct.evaluateObjective = .morallyEvil ∧
    (B.unity.bornIntoSeparationAct.evaluateObjective = .morallyEvil ∧
     B.unity.bornIntoSeparationAct.evaluateSubjectiveCulpability = .nonImputable) ∧
    (evaluateSacrament B.unity.separatedBaptismCfg).character.indelible = true ∧
    (evaluateSacrament B.unity.separatedBaptismCfg).character.nonRepeatable = true ∧
    ({ B.unity.unityEucharistCfg with
       minister := { B.unity.unityEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ B.unity.unityOrdersCfg with
       minister := { B.unity.unityOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    B.unity.ecumenicalRenewalAct.evaluateObjective = .morallyGood := by
  have hdiv := B.unity.historicalRiftsInvolvedMutualBlameAndSin
  have hev := intrinsic_evil_object_never_good B.unity.sinfulDivisionAct hdiv.2.1 hdiv.2.2
  have hborn := B.unity.bornSeparatedExemptFromSinAndBaptizedBrothers
  have hsep := invincible_ignorance_separates_objective_from_subjective
    B.unity.bornIntoSeparationAct hborn.1 hborn.2.1 hborn.2.2.1 hborn.2.2.2.1
  have hchar := valid_baptism_imprints_indelible_nonrepeatable_character
    hborn.2.2.2.2.1 hborn.2.2.2.2.2.1
  have hvis := B.unity.visibleBondsOfFaithSacramentsAndOrders
  have hve := valid_independent_of_minister_holiness B.unity.unityEucharistCfg g
  have hvo := valid_independent_of_minister_holiness B.unity.unityOrdersCfg g
  have hec := B.unity.allSevenEcumenicalDutiesRequired
  refine ⟨hev, hsep, hchar.2.1, hchar.2.2, ?_, ?_, hec.2.2.2⟩
  · rw [hve, hvis.2.2.2.1]
  · rw [hvo, hvis.2.2.2.2.2.2.1]

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Holiness coherence (`CCC 823..829`): the Church's unfailing holiness coexists with sinners
in her bosom through grace and ongoing penance, shining already spotless in Mary and active
in `R4_PASTORAL` charity and Eucharistic renewal.
-/
theorem holiness_reconciles_unfailing_sanctity_with_sinners_and_mary
    (B : FourMarksBodyDoctrine) :
    B.holiness.ecclesial.marks.isHoly = true ∧
    B.holiness.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    B.holiness.universalHolinessAct.evaluateObjective = .morallyGood ∧
    B.holiness.penanceRenewalAct.evaluateObjective = .morallyGood ∧
    B.holiness.inBlessedVirginAlreadyAllHolyPerfection = true ∧
    B.pastoral.saintsHopeEucharistCfg.isFruitful = true := by
  have hun := B.holiness.unfailingHolinessFromChristBridegroomAndSpirit
  have huc := B.holiness.realYetImperfectEarthlySanctityUniversalCall
  have hpen := B.holiness.christSinlessWhileChurchClaspsSinnersInPenance
  have hpas := B.pastoral.canonizedSaintsSustainHopeAndRenewal
  exact ⟨hun.1, hpen.1, huc.2.2, hpen.2.2.2, B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.1, hpas.2.2⟩

/--
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
Catholicity structural theorem (`CCC 830..844`):
1. Rejects reducing the universal Church to a mere federation of local churches;
2. Maintains distinct concentric communion tiers across Catholics, baptized non-Catholics,
   Jewish covenant, Muslims, and other seekers;
3. Incorporation in body without persevering charity fails integral moral goodness (`≠ .morallyGood`).
-/
theorem catholicity_orders_concentric_circles_and_blocks_federation
    (B : FourMarksBodyDoctrine) :
    B.catholicity.ecclesial.universalNotMereFederationOfLocals = true ∧
    B.catholicity.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    (ConcentricBelongingCircle.catholicFull.status ≠
      ConcentricBelongingCircle.baptizedSeparated.status ∧
     ConcentricBelongingCircle.baptizedSeparated.status ≠
      ConcentricBelongingCircle.jewishCovenant.status) ∧
    B.catholicity.inBodyWithoutCharityAct.isIntegralGood = false ∧
    B.catholicity.inBodyWithoutCharityAct.evaluateObjective ≠ .morallyGood ∧
    B.catholicity.localEucharistCfg.isValid = true ∧
    B.catholicity.particularBishopOrdersCfg.isValid = true := by
  have hloc := B.catholicity.universalChurchPresentInLocalEucharisticAssemblies
  have hpar := B.catholicity.particularChurchInApostolicBishopCommunion
  have hfull := B.catholicity.fullIncorporationBondsAndCharityPerseverance
  have hfail := good_end_and_consequences_cannot_redeem_intrinsic_evil
    B.catholicity.inBodyWithoutCharityAct hfull.2.2.2
  refine ⟨B.catholicity.notFederationOfLocalsRichRiteDiversity,
    B.catholicity.fullCatholicityViaCommunionWithChurchOfRome,
    ⟨?_, ?_⟩, hfail.1, hfail.2, hloc.2.1, hpar.2.1⟩ <;> intro h <;> cases h

/--
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
*Extra ecclesiam nulla salus* and Missionary Obligation (`CCC 846..851`):
1. Rejects both rigorist exclusion of the invincibly ignorant and relativist indifferentism;
2. Knowing culpable refusal evaluates to `.morallyEvil` with `.fullCulpability`;
3. Invincible ignorance admits extraordinary grace without closing evangelization duty.
-/
theorem extra_ecclesiam_blocks_rigorism_and_relativism_preserving_mission
    (B : FourMarksBodyDoctrine) :
    (¬ B.catholicity.eensReadingHeld .rigoristExclusiveDamnation ∧
     ¬ B.catholicity.eensReadingHeld .relativistIndifferentism) ∧
    (B.catholicity.knowingRefusalAct.evaluateObjective = .morallyEvil ∧
     B.catholicity.knowingRefusalAct.evaluateSubjectiveCulpability = .fullCulpability) ∧
    (B.catholicity.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
     B.catholicity.implicitDesireGrace.isSacrament = false ∧
     B.catholicity.implicitDesireGrace.confersFruitsOfBaptism = true) ∧
    (B.catholicity.evangelizeObligationAct.evaluateObjective = .morallyGood ∧
     B.catholicity.missionaryCharityUrgeAct.evaluateObjective = .morallyGood) := by
  have heens := B.catholicity.positiveExtraEcclesiamAndCulpableKnowingRefusal
  have hrej := heens.2.1
  have hknowEvil : B.catholicity.knowingRefusalAct.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good B.catholicity.knowingRefusalAct heens.2.2.1 heens.2.2.2.1
  have hculp : B.catholicity.knowingRefusalAct.evaluateSubjectiveCulpability = .fullCulpability := by
    have hinv := heens.2.2.2.2.1
    have hnone := heens.2.2.2.2.2.2
    have hnoNeg :
        B.catholicity.knowingRefusalAct.circumstances.any
          (fun c => c.responsibilityModifier == .negated) = false := by
      rw [List.any_eq_false]
      intro c hc
      have hcn := List.all_eq_true.mp hnone c hc
      cases hmod : c.responsibilityModifier <;> rw [hmod] at hcn
      · decide
      · exact absurd hcn (by decide)
      · exact absurd hcn (by decide)
    have hnoDim :
        B.catholicity.knowingRefusalAct.circumstances.any
          (fun c => c.responsibilityModifier == .diminished) = false := by
      rw [List.any_eq_false]
      intro c hc
      have hcn := List.all_eq_true.mp hnone c hc
      cases hmod : c.responsibilityModifier <;> rw [hmod] at hcn
      · decide
      · exact absurd hcn (by decide)
      · exact absurd hcn (by decide)
    simp [MoralAct.evaluateSubjectiveCulpability, hknowEvil, hinv, hnoNeg, hnoDim]
    decide
  have hign := B.catholicity.invincibleIgnoranceSeekerMayAchieveSalvation
  have himp := hign.2.1
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at himp
  have hev := B.catholicity.hiddenDivineWaysPreserveEvangelizationDutyAndRight
  have hmis := B.catholicity.universalSalvificWillUrgesTruthProclamation
  exact ⟨⟨hrej .rigoristExclusiveDamnation rfl, hrej .relativistIndifferentism rfl⟩,
    ⟨hknowEvil, hculp⟩,
    ⟨hign.1, himp.1.1.1, himp.1.1.2⟩,
    ⟨hev.2.2, hmis.2.2⟩⟩

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Apostolicity, Sacramental Orders, Lay Apostolate, and Eschatological Consummation
(`CCC 857..865`):
1. Separates intransmissible eyewitness foundation from permanent pastoral succession;
2. Verifies *ex opere operato* Holy Orders validity invariant under `g : Bool`;
3. Integrates authentic lay/ordained apostolate (`863, 864`) and eschatological distinction
   between particular and general judgment (`865`).
-/
theorem apostolicity_distinguishes_office_aspects_and_validates_orders
    (B : FourMarksBodyDoctrine) (g : Bool) :
    ApostolicOfficeAspect.intransmissibleWitness ≠ ApostolicOfficeAspect.permanentPastoralOffice ∧
    (∀ d : ApostolicDimension, B.apostolicity.dimensionActive d) ∧
    ({ B.apostolicity.apostolicOrdersCfg with
       minister := { B.apostolicity.apostolicOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    B.apostolicity.layApostolateAct.evaluateObjective = .morallyGood ∧
    B.pastoral.apostolateEucharistCfg.isFruitful = true ∧
    B.notes.eschatology.particularTiming ≠ B.notes.eschatology.generalTiming ∧
    B.notes.eschatology.newHeavensAndNewEarth = true := by
  have hap := B.apostolicity.threefoldApostolicityHolds
  have hasp := B.apostolicity.intransmissibleWitnessVsPermanentPastoralOffice
  have hord := B.apostolicity.testamentarySuccessionOfProvenShepherds
  have hvo := valid_independent_of_minister_holiness B.apostolicity.apostolicOrdersCfg g
  have hlay := B.apostolicity.christianVocationInherentlyApostolic
  have heuc := B.pastoral.apostolicFruitfulnessFromUnionAndEucharisticCharity
  have hesch := B.notes.eschatologicalBrideAndTwelveFoundations
  have hpart := particular_vs_final_judgment_distinct B.notes.eschatology hesch.1
  refine ⟨hasp.2, hap.2.2, ?_, hlay.2.2.2, heuc.2.2.2, hpart.1, hesch.2.1⟩
  rw [hvo, hord.2.1]

/-! ## Section 5: *In Brief* Block `B27` (`CCC 866..870`) & Anti-Smoothing Bridges -/

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
*In Brief* `CCC 866` (`B27`): Unity — one Lord, one faith, one Baptism, one Body, one Spirit,
and the Ephesians 4:3-5 one hope at whose fulfillment all divisions are overcome.
-/
structure InBrief866 (B : FourMarksBodyDoctrine) : Prop where
  /-- @provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY -/
  oneLordFaithBaptismBodySpiritAndEschaHope :
    B.notes.ecclesial.marks.isOne = true ∧
    B.unity.trinity.son ≠ B.unity.trinity.holySpirit ∧
    B.unity.unityBaptismCfg.sacrament = .baptism ∧
    B.unity.unityBaptismCfg.isValid = true ∧
    B.unity.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    B.eph4OneHopeOvercomesAllDivisions

/--
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
*In Brief* `CCC 867` (`B27`): Holiness — Triune author, Bridegroom self-giving, Spirit life,
holy saints, spotless perfection in Mary, and the paradoxical formula calling the Church
sinless yet composed of sinners.
-/
structure InBrief867 (B : FourMarksBodyDoctrine) : Prop where
  /-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
  triuneAuthorSaintsMaryAndSinlessFromSinners :
    B.holiness.ecclesial.marks.isHoly = true ∧
    B.holiness.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    B.holiness.baptizedGraceLife.isActive = true ∧
    B.holiness.inBlessedVirginAlreadyAllHolyPerfection = true ∧
    B.pastoral.saintsHopeEucharistCfg.sacrament = .eucharist ∧
    B.sinlessOneMadeUpOfSinnersFormulation

/--
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
*In Brief* `CCC 868` (`B27`): Catholicity — full faith proclamation, totality of salvific means,
universal sending to all peoples and ages, and intrinsically missionary nature (`AG 2`).
-/
structure InBrief868 (B : FourMarksBodyDoctrine) : Prop where
  /-- @provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY -/
  fullFaithTotalityMeansUniversalMissionaryNature :
    B.catholicity.ecclesial.marks.isCatholic = true ∧
    B.catholicity.ecclesial.hasFullnessOfMeans B.catholicity.ecclesial.catholicChurch ∧
    B.catholicity.catholicitySenseHolds .internalFullnessOfMeans ∧
    B.catholicity.catholicitySenseHolds .universalHumanMission ∧
    B.catholicity.trinity.generates B.catholicity.trinity.father B.catholicity.trinity.son ∧
    B.catholicity.trinity.spirates B.catholicity.trinity.father B.catholicity.trinity.son
      B.catholicity.trinity.holySpirit

/--
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
*In Brief* `CCC 869` (`B27`, secondary `R2_SACRAMENTAL`): Apostolicity — twelve apostolic
foundations (`Rev 21:14`), indestructibility, governance via Pope and college of bishops,
and the explicit infallible-preservation-in-truth clause.
-/
structure InBrief869 (B : FourMarksBodyDoctrine) : Prop where
  /-- @provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY -/
  twelveFoundationsIndestructiblePetrineBishopsAndInfallibility :
    B.apostolicity.ecclesial.marks.isApostolic = true ∧
    B.apostolicity.ecclesial.foundation.builtOnTwelveApostles = true ∧
    B.apostolicity.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.apostolicity.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.apostolicity.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
    B.upheldInfalliblyInTruthClause

/--
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
*In Brief* `CCC 870` (`B27`, secondary `R2_SACRAMENTAL`): *Subsistit in* — sole fourfold Church
subsisting in the Catholic Church governed by Peter's successor and bishops in communion with
him, alongside real sanctifying and truth elements outside visible borders (`LG 8`).
-/
structure InBrief870 (B : FourMarksBodyDoctrine) : Prop where
  /-- @provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY -/
  soleChurchSubsistitInAndOutsideElements :
    B.notes.ecclesial.marks.allFourHold = true ∧
    B.notes.ecclesial.hasFullnessOfMeans B.notes.ecclesial.catholicChurch ∧
    B.notes.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.notes.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.notes.ecclesial.hasRealSanctifyingElements B.notes.ecclesial.separatedCommunity ∧
    B.notes.ecclesial.catholicChurch ≠ B.notes.ecclesial.separatedCommunity

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Master *In Brief* bundle for `inBriefBlock_27` (`B27`: `CCC 866..870`).
-/
structure B27InBrief (B : FourMarksBodyDoctrine) : Prop where
  ib866 : InBrief866 B
  ib867 : InBrief867 B
  ib868 : InBrief868 B
  ib869 : InBrief869 B
  ib870 : InBrief870 B

/-! ### Explicit `Prop` Bridge Hypotheses Isolated Under Anti-Smoothing -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
Bridge `866`: supplies the `Eph 4:3-5` one-hope clause affirming that at eschatological
fulfillment all historical Christian divisions are overcome, extending `820` (hope that
unity increases until the end of time) and `827` (wheat and tares coexist until end).
-/
structure Bridge866_Eph4OneHopeAndDivisionsOvercome
    (B : FourMarksBodyDoctrine) : Prop where
  unityGrowthToEschaAllDivisionsOvercome :
    B.notes.ecclesial.marks.isOne = true →
    B.unity.indefectibleUnitySubsistsYetCallsForIncrease = true →
    B.eph4OneHopeOvercomesAllDivisions

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Bridge `867`: supplies the paradoxical patristic formula predicating sinlessness directly
of the pilgrim Church composed of sinners, bridging `827` (Christ sinless vs. Church
holy yet constantly needing penance and purification) to `867`.
-/
structure Bridge867_SinlessFromSinnersParadox
    (B : FourMarksBodyDoctrine) : Prop where
  holyPenitentChurchToSinlessParadox :
    B.holiness.ecclesial.marks.isHoly = true →
    B.holiness.ecclesial.includesSinnersWhileRemainingHoly = true →
    B.sinlessOneMadeUpOfSinnersFormulation

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Bridge `869`: supplies the explicit indefectible-infallibility-in-truth guarantee
(`CCC 888..892` in the subsequent hierarchical cluster), absent as an explicit
proposition from `CCC 811..865`.
-/
structure Bridge869_InfalliblyUpheldInTruth
    (B : FourMarksBodyDoctrine) : Prop where
  apostolicDepositToInfallibility :
    B.apostolicity.ecclesial.foundation.preservesApostolicDepositOfFaith = true →
    B.apostolicity.ecclesial.foundation.petrinePrimacyAndSuccession = true →
    B.upheldInfalliblyInTruthClause

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for deriving all `B27` (`866..870`) summaries
without smoothing over unstated Body premises.
-/
structure B27InBriefBridges (B : FourMarksBodyDoctrine) : Prop where
  b866 : Bridge866_Eph4OneHopeAndDivisionsOvercome B
  b867 : Bridge867_SinlessFromSinnersParadox B
  b869 : Bridge869_InfalliblyUpheldInTruth B

/-! ### Direct Entailments (`868, 870`), Direct Cores (`866, 867, 869`) & Bridged Theorems -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
Direct Body core of `CCC 866` (zero external bridges): one Lord, one faith, one Baptism,
one Mystical Body animated by the one Spirit (`813, 815, 818`).
-/
theorem body_directly_entails_inBrief866_core (B : FourMarksBodyDoctrine) :
    B.notes.ecclesial.marks.isOne = true ∧
    B.unity.trinity.son ≠ B.unity.trinity.holySpirit ∧
    B.unity.unityBaptismCfg.sacrament = .baptism ∧
    B.unity.unityBaptismCfg.isValid = true ∧
    B.unity.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true := by
  have hmk := ecclesial_four_marks_and_petrine_foundation
    B.notes.ecclesial B.notes.fourMarksInseparableAndChristSpiritGiven.1
  have htr := B.unity.trinitarianExemplarChristCrossAndSpiritSoul
  have hvis := B.unity.visibleBondsOfFaithSacramentsAndOrders
  exact ⟨hmk.1, htr.2.2.1, hvis.1, hvis.2.1, htr.2.2.2.2⟩

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
Full entailment of `CCC 866` isolating `Bridge866_Eph4OneHopeAndDivisionsOvercome`.
-/
theorem body_entails_inBrief866 (B : FourMarksBodyDoctrine)
    (hbr : Bridge866_Eph4OneHopeAndDivisionsOvercome B) :
    InBrief866 B :=
  have hc := body_directly_entails_inBrief866_core B
  { oneLordFaithBaptismBodySpiritAndEschaHope :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.unityGrowthToEschaAllDivisionsOvercome hc.1
         B.bodyFlagsHold.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Direct Body core of `CCC 867` (zero external bridges): unfailing holiness from Christ and
Spirit, embracing sinners, shining in saints, and perfected in Mary (`823, 827, 828, 829`).
-/
theorem body_directly_entails_inBrief867_core (B : FourMarksBodyDoctrine) :
    B.holiness.ecclesial.marks.isHoly = true ∧
    B.holiness.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    B.holiness.baptizedGraceLife.isActive = true ∧
    B.holiness.inBlessedVirginAlreadyAllHolyPerfection = true ∧
    B.pastoral.saintsHopeEucharistCfg.sacrament = .eucharist :=
  ⟨B.holiness.unfailingHolinessFromChristBridegroomAndSpirit.1,
   B.holiness.christSinlessWhileChurchClaspsSinnersInPenance.1,
   B.holiness.unfailingHolinessFromChristBridegroomAndSpirit.2.1,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.1,
   B.pastoral.canonizedSaintsSustainHopeAndRenewal.1⟩

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Full entailment of `CCC 867` isolating `Bridge867_SinlessFromSinnersParadox`.
-/
theorem body_entails_inBrief867 (B : FourMarksBodyDoctrine)
    (hbr : Bridge867_SinlessFromSinnersParadox B) :
    InBrief867 B :=
  have hc := body_directly_entails_inBrief867_core B
  { triuneAuthorSaintsMaryAndSinlessFromSinners :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.holyPenitentChurchToSinlessParadox hc.1 hc.2.1⟩ }

/--
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 830, 831, 850` directly entail `InBrief868`
(fullness of faith and means of salvation, universal sending across peoples and ages, and
intrinsically missionary nature rooted in Triune missions).
-/
theorem body_directly_entails_inBrief868 (B : FourMarksBodyDoctrine) :
    InBrief868 B :=
  have hint := B.catholicity.internalFullnessFromPentecostToParousia
  have huniv := B.catholicity.universalMissionGatheringHumanityAsOnePeople
  have hmis := B.catholicity.missionOriginatesInSonAndSpiritEternalMissions
  { fullFaithTotalityMeansUniversalMissionaryNature :=
      ⟨hint.2, B.catholicity.ecclesial.catholicHasFullness,
       hint.1, huniv, hmis.1, hmis.2⟩ }

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Direct Body core of `CCC 869` (zero external bridges): twelve apostolic foundations,
Petrine primacy, collegial episcopal succession, and apostolic deposit preservation.
-/
theorem body_directly_entails_inBrief869_core (B : FourMarksBodyDoctrine) :
    B.apostolicity.ecclesial.marks.isApostolic = true ∧
    B.apostolicity.ecclesial.foundation.builtOnTwelveApostles = true ∧
    B.apostolicity.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.apostolicity.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.apostolicity.ecclesial.foundation.preservesApostolicDepositOfFaith = true := by
  have hec := B.apostolicity.threefoldApostolicityHolds
  have hvalid := hec.2.1
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hvalid
  exact ⟨hec.1, hvalid.1.1.1.1, hvalid.1.1.1.2, hvalid.1.1.2, hvalid.1.2⟩

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Full entailment of `CCC 869` isolating `Bridge869_InfalliblyUpheldInTruth`.
-/
theorem body_entails_inBrief869 (B : FourMarksBodyDoctrine)
    (hbr : Bridge869_InfalliblyUpheldInTruth B) :
    InBrief869 B :=
  have hc := body_directly_entails_inBrief869_core B
  { twelveFoundationsIndestructiblePetrineBishopsAndInfallibility :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.apostolicDepositToInfallibility hc.2.2.2.2 hc.2.2.1⟩ }

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 811, 816, 819` directly entail `InBrief870`
(sole fourfold Church subsisting in the Petrine-episcopal Catholic Church alongside real
elements of sanctification and truth outside visible borders).
-/
theorem body_directly_entails_inBrief870 (B : FourMarksBodyDoctrine) :
    InBrief870 B :=
  have hnot := B.notes.fourMarksInseparableAndChristSpiritGiven
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.notes.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation B.notes.ecclesial hnot.1
  { soleChurchSubsistitInAndOutsideElements :=
      ⟨hnot.2.1, hsub.1, hmk.2.2.2.2.1, hmk.2.2.2.2.2.1, hsub.2.1, hsub.2.2.2⟩ }

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Combined master entailment theorem deriving `B27InBrief B` (`CCC 866..870`) from
`FourMarksBodyDoctrine` plus explicit `Prop` bridge hypotheses `B27InBriefBridges`.
-/
theorem body_entails_b27_inBrief (B : FourMarksBodyDoctrine)
    (hbr : B27InBriefBridges B) :
    B27InBrief B :=
  { ib866 := body_entails_inBrief866 B hbr.b866
    ib867 := body_entails_inBrief867 B hbr.b867
    ib868 := body_directly_entails_inBrief868 B
    ib869 := body_entails_inBrief869 B hbr.b869
    ib870 := body_directly_entails_inBrief870 B }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessCommunity where
  | catholicRomanCommunion
  | easternOrthodoxChurch
  | separatedEcclesialBody
  | nonChristianAssembly
  deriving DecidableEq, Repr, BEq

private def witnessCreator : CreatorDomain :=
  { label := "TriuneSourceCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessHumanCreature : CreatureDomain :=
  { label := "HumanPilgrimCreature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessTrinity : TrinitarianOntology where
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

private def witnessHypostaticUnion : HypostaticUnion where
  trinity := witnessTrinity
  divineSpec :=
    { creator := witnessCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessHumanCreature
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

private def witnessEcclesial : EcclesialCommunion where
  Community := WitnessCommunity
  catholicChurch := .catholicRomanCommunion
  separatedCommunity := .separatedEcclesialBody
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = .catholicRomanCommunion
  hasRealSanctifyingElements := fun c =>
    c = .catholicRomanCommunion ∨ c = .easternOrthodoxChurch ∨ c = .separatedEcclesialBody
  inVisiblePetrineCommunion := fun c => c = .catholicRomanCommunion
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ hc => by subst hc; exact Or.inl rfl
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr (Or.inr rfl)
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def witnessEschatology : EschatologicalJudgment where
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

private def mkWitnessSacrament (k : SacramentKind) (role : MinisterialRole)
    (sign : String) (tri : Bool) (endLbl : String) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := sign }
  form := { kind := k, isProperForm := true, trinitarianInvocation := tri }
  minister :=
    { role := role
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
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

private def mkGoodEcclesialAct (objLabel endLabel ctxLabel : String) : MoralAct where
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

private def mkDisorderedAct (objLabel endLabel ctxLabel : String)
    (invIgn culNeg : Bool) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := invIgn
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := invIgn
      culpableNegligence := culNeg
      followsJudgmentInGoodFaith := invIgn }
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
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

private def witnessSupernaturalLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Constructive inhabited model witness for `FourMarksBodyDoctrine` with multi-element carriers
(`|Community| = 4`, `|DivineHypostasis| = 3`, `|ConcentricBelongingCircle| = 5`,
`|ApostolicOfficeAspect| = 2`, `|JudgmentKind| = 2`), satisfying all `55` Body paragraphs
(`CCC 811..865`) while setting the three unassumed *In Brief* bridge slots (`866, 867, 869`)
strictly to `False`.
-/
def canonicalFourMarksWitness : FourMarksBodyDoctrine where
  notes :=
    { ecclesial := witnessEcclesial
      christology := witnessHypostaticUnion
      eschatology := witnessEschatology
      noteActive := fun _ => True
      fourMarksInseparableAndChristSpiritGiven := ⟨rfl, rfl, rfl, fun _ => trivial⟩
      marksNotSelfDerivedCalledToRealize := true
      faithDiscernsOriginReasonSeesCredibilitySign := true
      kingdomAlreadyPresentAndGrowingTowardParousia := true
      eschatologicalBrideAndTwelveFoundations := ⟨rfl, rfl, rfl⟩ }
  unity :=
    { trinity := witnessTrinity
      ecclesial := witnessEcclesial
      unityBaptismCfg := mkWitnessSacrament .baptism .priest "water" true "incorporateChrist"
      unityEucharistCfg := mkWitnessSacrament .eucharist .priest "breadAndWine" false "ecclesialUnity"
      unityOrdersCfg := mkWitnessSacrament .holyOrders .bishop "layingOnOfHands" false "apostolicOrders"
      separatedBaptismCfg := mkWitnessSacrament .baptism .deacon "water" true "christianInitiation"
      sinfulDivisionAct := mkDisorderedAct "culpableSchismOrHeresy" "ruptureCommunion" "ecclesialRift" false true
      bornIntoSeparationAct := mkDisorderedAct "materialSeparationFromBirth" "inheritedFaith" "familyUpbringing" true false
      ecumenicalRenewalAct := mkGoodEcclesialAct "ecumenicalConversionAndPrayer" "restoreChristianUnity" "spiritualEcumenism"
      ruptureDistinguished := fun _ => True
      ecumenicalDuty := fun _ => True
      trinitarianExemplarChristCrossAndSpiritSoul :=
        ⟨witnessTrinity.oneIndivisibleOusia, canonicalHypostasis_distinct.1,
         canonicalHypostasis_distinct.2.1, canonicalHypostasis_distinct.2.2, rfl⟩
      unityEssentialToChurch := true
      richDiversityCompatibleWithUnity := true
      sinConstantlyThreatensUnity := true
      visibleBondsOfFaithSacramentsAndOrders := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      soleChurchSubsistsInPetrineCatholicCommunion := ⟨rfl, rfl, rfl⟩
      historicalRiftsInvolvedMutualBlameAndSin := ⟨fun _ => trivial, rfl, rfl⟩
      bornSeparatedExemptFromSinAndBaptizedBrothers := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      outsideElementsDerivePowerAndImpelToUnity := rfl
      indefectibleUnitySubsistsYetCallsForIncrease := true
      allSevenEcumenicalDutiesRequired := ⟨fun _ => trivial, rfl, rfl, rfl⟩ }
  holiness :=
    { ecclesial := witnessEcclesial
      baptizedGraceLife := witnessSupernaturalLife
      universalHolinessAct := mkGoodEcclesialAct "striveForCharityPerfection" "holinessInStateOfLife" "baptismalCall"
      penanceRenewalAct := mkGoodEcclesialAct "confessSinsAndSeekRenewal" "purificationThroughChristBlood" "pilgrimChurch"
      unfailingHolinessFromChristBridegroomAndSpirit := ⟨rfl, rfl, rfl⟩
      sanctifiedAndSanctifyingFullnessOfMeans := true
      realYetImperfectEarthlySanctityUniversalCall := ⟨rfl, rfl, rfl⟩
      christSinlessWhileChurchClaspsSinnersInPenance := ⟨rfl, rfl, rfl, rfl⟩
      evenMinistersAcknowledgeSinfulness := true
      inBlessedVirginAlreadyAllHolyPerfection := true }
  catholicity :=
    { trinity := witnessTrinity
      ecclesial := witnessEcclesial
      localEucharistCfg := mkWitnessSacrament .eucharist .bishop "breadAndWine" false "localChurchGathering"
      particularBishopOrdersCfg := mkWitnessSacrament .holyOrders .bishop "impositionOfHands" false "episcopalCollege"
      fullCommunionBaptismCfg := mkWitnessSacrament .baptism .priest "water" true "fullEcclesialIncorporation"
      nonCatholicBaptismCfg := mkWitnessSacrament .baptism .deacon "water" true "baptizedCommunion"
      greatCommissionBaptismCfg := mkWitnessSacrament .baptism .priest "water" true "makeDisciplesAllNations"
      implicitDesireGrace :=
        { mode := .implicitDesire
          isSacrament := false
          confersFruitsOfBaptism := true
          imprintsCharacter := false
          divineFreedomNotBound := true }
      inBodyWithoutCharityAct := mkDisorderedAct "visibleMembershipWithoutCharity" "refusePerseveringLove" "externalProfession" false true
      idolatryErrorAct := mkDisorderedAct "worshipCreatureOverCreator" "idolatry" "darkenedReasoning" false true
      knowingRefusalAct := mkDisorderedAct "knowingRefusalToEnterChurch" "rejectKnownSalvationWay" "willfulObstinacy" false true
      inculpableIgnoranceSeekerAct :=
        { isDeliberate := true
          followedConscienceJudgment := true
          conscience :=
            { attunedToObjectiveOrder := false
              invincibleIgnorance := true
              culpableNegligence := false
              followsJudgmentInGoodFaith := true }
          object :=
            { objectLabel := "obeySincereConscienceUnderGrace"
              conformsToTrueGood := true
              intrinsicallyEvil := false
              intrinsicallyDisordered := false }
          intention :=
            { voluntary :=
                { isDeliberate := true
                  primaryEnd :=
                    { targetLabel := "seekGodWithSincereHeart"
                      conformsToTrueGood := true
                      orderedToUltimateEnd := true
                      isIntrinsicallyEvil := false }
                  secondaryEnds := []
                  directedToEcclesialAct := false } }
          circumstances :=
            [ { kind := .context
                circumstanceLabel := "inculpableIgnorance"
                isFitting := true
                hasGoodConsequence := true
                responsibilityModifier := .none } ] }
      evangelizeObligationAct := mkGoodEcclesialAct "proclaimGospelToAllNations" "shareSavingTruth" "greatCommission"
      missionaryCharityUrgeAct := mkGoodEcclesialAct "lovePromptedTruthWitness" "universalSalvationTelos" "missionaryVocation"
      catholicitySenseHolds := fun _ => True
      circleRelated := fun _ => True
      eensReadingHeld := fun r => r = .positiveChristBodyMediation
      internalFullnessFromPentecostToParousia := ⟨trivial, rfl⟩
      universalMissionGatheringHumanityAsOnePeople := trivial
      universalChurchPresentInLocalEucharisticAssemblies := ⟨rfl, rfl, rfl, rfl⟩
      particularChurchInApostolicBishopCommunion := ⟨rfl, rfl, rfl⟩
      fullCatholicityViaCommunionWithChurchOfRome := rfl
      notFederationOfLocalsRichRiteDiversity := rfl
      allHumanityCalledOrOrderedToCatholicUnity := fun _ => trivial
      fullIncorporationBondsAndCharityPerseverance := ⟨rfl, rfl, rfl, rfl⟩
      imperfectBaptizedCommunionAndOrthodoxCloseness := ⟨rfl, rfl, rfl⟩
      orthodoxProfoundEucharisticProximity := true
      jewishPeopleIrrevocableCovenantAndGifts := true
      christiansAwaitReturnedLordVsHiddenMessiahWait := true
      muslimsAcknowledgeCreatorHoldAbrahamicFaith := true
      commonHumanOriginAndDestinyAcrossAllNations := true
      truthAndGoodnessAsPraeparatioEvangelica := true
      religiousErrorIdolatryAndDespairDisfigureImage := ⟨rfl, rfl⟩
      noahArkPrefiguresChurchReconciledWorld := true
      positiveExtraEcclesiamAndCulpableKnowingRefusal :=
        ⟨rfl, (fun r hbad hr => by cases r <;> simp [isOrthodoxEensReading] at hbad hr),
         rfl, rfl, rfl, rfl, rfl⟩
      invincibleIgnoranceSeekerMayAchieveSalvation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      hiddenDivineWaysPreserveEvangelizationDutyAndRight := ⟨rfl, rfl, rfl⟩
      greatCommissionUniversalSacramentAndTriuneBaptism := ⟨rfl, rfl, rfl, rfl⟩
      missionOriginatesInSonAndSpiritEternalMissions := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      universalSalvificWillUrgesTruthProclamation := ⟨rfl, rfl, rfl⟩ }
  apostolicity :=
    { ecclesial := witnessEcclesial
      apostolicOrdersCfg := mkWitnessSacrament .holyOrders .bishop "impositionOfHands" false "episcopalSuccession"
      layApostolateAct := mkGoodEcclesialAct "baptizedMissionaryWitness" "spreadKingdomOfChrist" "layAndOrdainedApostolate"
      apostolateFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      dimensionActive := fun _ => True
      aspectActive := fun _ => True
      threefoldApostolicityHolds := ⟨rfl, rfl, fun _ => trivial⟩
      twelveApostlesContinueMissionFromFather := true
      mandateAndPowerDerivedSolelyFromChrist := true
      intransmissibleWitnessVsPermanentPastoralOffice := ⟨fun _ => trivial, by intro h; cases h⟩
      testamentarySuccessionOfProvenShepherds := ⟨rfl, rfl, rfl⟩
      permanentPetrineAndEpiscopalDivineInstitution := ⟨rfl, rfl⟩
      christianVocationInherentlyApostolic := ⟨rfl, rfl, rfl, rfl⟩ }
  pastoral :=
    { ecumenicalHopeLife := witnessSupernaturalLife
      charityHeartLife := witnessSupernaturalLife
      saintsHopeEucharistCfg := mkWitnessSacrament .eucharist .priest "breadAndWine" false "communionOfSaints"
      apostolateEucharistCfg := mkWitnessSacrament .eucharist .priest "breadAndWine" false "eucharisticApostolicCharity"
      pilgrimCrossPenanceAct := mkGoodEcclesialAct "humblePenanceAndCross" "overcomeHumanWeakness" "pilgrimChurch"
      respectfulDialogueAct := mkGoodEcclesialAct "respectfulMissionaryDialogue" "discernSeedsAndPurifyError" "interreligiousEncounter"
      ecumenicalHopeSurpassesHumanPower := ⟨rfl, rfl, rfl⟩
      unityInvolvesClergyAndLaityAlike := true
      charityIsHeartDrivingAllMembers := ⟨rfl, rfl⟩
      canonizedSaintsSustainHopeAndRenewal := ⟨rfl, rfl, rfl⟩
      holinessIsHiddenSourceOfApostolicZeal := true
      spiritPrincipalAgentLeadsKenoticMartyrWay := true
      pilgrimPenanceAndCrossOvercomesWeakness := ⟨rfl, rfl, rfl⟩
      missionRequiresPatienceInculturationAndDegrees := true
      christianDivisionsHinderFullCatholicExpression := true
      dialogueDiscernsHiddenGraceAndPurifiesError := ⟨rfl, rfl, rfl⟩
      apostolicFruitfulnessFromUnionAndEucharisticCharity := ⟨rfl, rfl, rfl, rfl⟩ }
  sharedEcclesialAlignment := ⟨rfl, rfl, rfl, rfl⟩
  sharedTrinityAlignment := rfl
  eph4OneHopeOvercomesAllDivisions := False
  sinlessOneMadeUpOfSinnersFormulation := False
  upheldInfalliblyInTruthClause := False
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalFourMarksWitness`:
1. Multi-element domain distinctness across ecclesial communities (`|Community| = 4`),
   Trinitarian Hypostases, eschatological judgments, apostolic office aspects, and
   distinct `MoralAct` objects;
2. Direct *In Brief* entailments (`InBrief868`, `InBrief870`) hold constructively with zero
   bridges;
3. Bridge-dependent *In Brief* summaries (`InBrief866, InBrief867, InBrief869`) strictly
   fail when their explicit unassumed bridge hypotheses are withheld.
-/
theorem canonicalFourMarksWitness_nontrivial_and_unsmoothed :
    (∃ c1 c2 : canonicalFourMarksWitness.notes.ecclesial.Community, c1 ≠ c2) ∧
    (canonicalFourMarksWitness.notes.ecclesial.catholicChurch ≠
      canonicalFourMarksWitness.notes.ecclesial.separatedCommunity) ∧
    (canonicalFourMarksWitness.unity.trinity.father ≠
      canonicalFourMarksWitness.unity.trinity.son) ∧
    (canonicalFourMarksWitness.notes.eschatology.particularTiming ≠
      canonicalFourMarksWitness.notes.eschatology.generalTiming) ∧
    (ApostolicOfficeAspect.intransmissibleWitness ≠
      ApostolicOfficeAspect.permanentPastoralOffice) ∧
    (canonicalFourMarksWitness.unity.sinfulDivisionAct ≠
      canonicalFourMarksWitness.unity.ecumenicalRenewalAct) ∧
    InBrief868 canonicalFourMarksWitness ∧
    InBrief870 canonicalFourMarksWitness ∧
    ¬ InBrief866 canonicalFourMarksWitness ∧
    ¬ InBrief867 canonicalFourMarksWitness ∧
    ¬ InBrief869 canonicalFourMarksWitness := by
  have hsub := fourMarks_trinitarian_non_collapse_and_subsistit canonicalFourMarksWitness
  have hap := apostolicity_distinguishes_office_aspects_and_validates_orders
    canonicalFourMarksWitness false
  refine ⟨⟨show canonicalFourMarksWitness.notes.ecclesial.Community from WitnessCommunity.catholicRomanCommunion,
      show canonicalFourMarksWitness.notes.ecclesial.Community from WitnessCommunity.separatedEcclesialBody,
      hsub.2.1.2.2.2⟩,
    hsub.2.1.2.2.2, hsub.1.2.1, hap.2.2.2.2.2.1, hap.1, ?_,
    body_directly_entails_inBrief868 canonicalFourMarksWitness,
    body_directly_entails_inBrief870 canonicalFourMarksWitness,
    ?_, ?_, ?_⟩
  · intro h
    have hlbl :
        canonicalFourMarksWitness.unity.sinfulDivisionAct.object.objectLabel =
        canonicalFourMarksWitness.unity.ecumenicalRenewalAct.object.objectLabel :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h866
    exact False.elim (by simpa [canonicalFourMarksWitness] using h866.oneLordFaithBaptismBodySpiritAndEschaHope.2.2.2.2.2)
  · intro h867
    exact False.elim (by simpa [canonicalFourMarksWitness] using h867.triuneAuthorSaintsMaryAndSinlessFromSinners.2.2.2.2.2)
  · intro h869
    exact False.elim (by simpa [canonicalFourMarksWitness] using h869.twelveFoundationsIndestructiblePetrineBishopsAndInfallibility.2.2.2.2.2)

end FormalCCC.BlindA.Pillar1.FourMarksOfChurch
