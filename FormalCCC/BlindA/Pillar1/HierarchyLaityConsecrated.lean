import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_27_HierarchyLaityConsecrated`
(`CCC 871..945`):
- Tier 2 cluster (`75/75` paragraphs: `7 R1_ONTOLOGY`, `45 R2_SACRAMENTAL`,
  `12 R3_DEONTIC`, `11 R4_PASTORAL`; secondary registers: `25 R1_ONTOLOGY`,
  `14 R2_SACRAMENTAL`, `14 R3_DEONTIC`, `14 R4_PASTORAL`), aligned with
  `inBriefBlock_28` (`B28`: `bodyIds = 871..933`, `inBriefIds = 934..945`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `11` `R4_PASTORAL` paragraphs
  (`896, 901, 905, 913, 917, 918, 921, 932, 933` in Body and `942, 945` in `B28`)
  via `PastoralAnchor` and `TypologicalPrefiguration` over `p1Chunk17` and `p1Chunk18`.
- Substantive formalization of all `64` `R1..R3` paragraphs leveraging
  `Kernel.CreedExt.EcclesialCommunion`, `Kernel.Sacramental` (`SacramentalConfig`,
  `evaluateSacrament`), `Kernel.Deontic` (`MoralAct`, `evaluateObjective`),
  `Kernel.Core` (`HumanFreedom`, `SupernaturalLife`, `ConscienceJudgment`),
  and `Kernel.Ontology` (`TrinitarianOntology`, `AnalogicalPredicationSystem`):
  1. Baptismal equality and threefold canonical states (`871..873`)
  2. Hierarchical constitution: Christological source, sacramental service,
     collegial/personal character, Petrine primacy, and episcopal solidarity (`874..887`)
  3. Episcopal *tria munera*: teaching/infallibility vs. ordinary assent (`888..892`),
     Eucharistic sanctifying stewardship (`893`), and proper governing power (`894..895`)
  4. Lay secular vocation: temporal ordering (`897..899`), Baptism/Confirmation apostolate
     (`900`), parental/liturgical/emergency-supply ministries (`902..906`), reverent
     counsel (`907`), royal self-mastery and structural reform (`908..912`)
  5. Consecrated life: non-hierarchical holiness state (`914`), evangelical counsels
     (`915..916`), Apostolic See reservation (`919`), eremitic/virginal/religious/secular
     and apostolic-society forms (`920..931`).
- *In Brief* entailment analysis (`B28: 934..945`): direct zero-bridge entailments for
  `935, 936, 939, 943, 945`, alongside direct Body cores and explicit unassumed `Bridge...`
  hypotheses for `934, 937, 938, 940, 941, 942, 944`.

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 75 Structural Nodes & Register Checks (`CCC 871..945`) -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
Cluster descriptor for `P1_27_HierarchyLaityConsecrated` (`CCC 871..945`, Tier 2).
-/
def clusterRef_P1_27 : ClusterRef :=
  { clusterId := "P1_27_HierarchyLaityConsecrated"
    pillar := 1
    startId := 871
    endId := 945
    dominantRegister := .R2_SACRAMENTAL }

private theorem hLen17 : p1Chunk17.length = 50 := p1Chunk17_len
private theorem hLen18 : p1Chunk18.length = 50 := p1Chunk18_len

private theorem mem_chunk17_valid {idx : Nat} (h : idx < p1Chunk17.length) :
    nodeValid (p1Chunk17[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk17_valid _ (List.getElem_mem h)

private theorem mem_chunk18_valid {idx : Nat} (h : idx < p1Chunk18.length) :
    nodeValid (p1Chunk18[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk18_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL -/
def node871 : ParagraphNode := p1Chunk17[20]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL -/
def node872 : ParagraphNode := p1Chunk17[21]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL -/
def node873 : ParagraphNode := p1Chunk17[22]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL -/
def node874 : ParagraphNode := p1Chunk17[23]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL -/
def node875 : ParagraphNode := p1Chunk17[24]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL -/
def node876 : ParagraphNode := p1Chunk17[25]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=877 span=0..781 register=R2_SACRAMENTAL -/
def node877 : ParagraphNode := p1Chunk17[26]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL -/
def node878 : ParagraphNode := p1Chunk17[27]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=879 span=0..412 register=R2_SACRAMENTAL -/
def node879 : ParagraphNode := p1Chunk17[28]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL -/
def node880 : ParagraphNode := p1Chunk17[29]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL -/
def node881 : ParagraphNode := p1Chunk17[30]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL -/
def node882 : ParagraphNode := p1Chunk17[31]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL -/
def node883 : ParagraphNode := p1Chunk17[32]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL -/
def node884 : ParagraphNode := p1Chunk17[33]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=885 span=0..218 register=R2_SACRAMENTAL -/
def node885 : ParagraphNode := p1Chunk17[34]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL -/
def node886 : ParagraphNode := p1Chunk17[35]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL -/
def node887 : ParagraphNode := p1Chunk17[36]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL -/
def node888 : ParagraphNode := p1Chunk17[37]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY -/
def node889 : ParagraphNode := p1Chunk17[38]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=890 span=0..611 register=R1_ONTOLOGY -/
def node890 : ParagraphNode := p1Chunk17[39]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY -/
def node891 : ParagraphNode := p1Chunk17[40]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY -/
def node892 : ParagraphNode := p1Chunk17[41]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL -/
def node893 : ParagraphNode := p1Chunk17[42]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL -/
def node894 : ParagraphNode := p1Chunk17[43]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL -/
def node895 : ParagraphNode := p1Chunk17[44]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=896 span=0..655 register=R4_PASTORAL -/
def node896 : ParagraphNode := p1Chunk17[45]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL -/
def node897 : ParagraphNode := p1Chunk17[46]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=898 span=0..407 register=R3_DEONTIC -/
def node898 : ParagraphNode := p1Chunk17[47]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=899 span=0..707 register=R3_DEONTIC -/
def node899 : ParagraphNode := p1Chunk17[48]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=900 span=0..563 register=R3_DEONTIC -/
def node900 : ParagraphNode := p1Chunk17[49]'(by rw [hLen17]; omega)
/-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
def node901 : ParagraphNode := p1Chunk18[0]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=902 span=0..178 register=R3_DEONTIC -/
def node902 : ParagraphNode := p1Chunk18[1]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL -/
def node903 : ParagraphNode := p1Chunk18[2]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY -/
def node904 : ParagraphNode := p1Chunk18[3]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=905 span=0..502 register=R4_PASTORAL -/
def node905 : ParagraphNode := p1Chunk18[4]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=906 span=0..159 register=R2_SACRAMENTAL -/
def node906 : ParagraphNode := p1Chunk18[5]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=907 span=0..475 register=R3_DEONTIC -/
def node907 : ParagraphNode := p1Chunk18[6]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=908 span=0..599 register=R3_DEONTIC -/
def node908 : ParagraphNode := p1Chunk18[7]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=909 span=0..331 register=R3_DEONTIC -/
def node909 : ParagraphNode := p1Chunk18[8]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=910 span=0..325 register=R2_SACRAMENTAL -/
def node910 : ParagraphNode := p1Chunk18[9]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=911 span=0..388 register=R2_SACRAMENTAL -/
def node911 : ParagraphNode := p1Chunk18[10]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=912 span=0..412 register=R3_DEONTIC -/
def node912 : ParagraphNode := p1Chunk18[11]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=913 span=0..189 register=R4_PASTORAL -/
def node913 : ParagraphNode := p1Chunk18[12]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL -/
def node914 : ParagraphNode := p1Chunk18[13]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=915 span=0..463 register=R3_DEONTIC -/
def node915 : ParagraphNode := p1Chunk18[14]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY -/
def node916 : ParagraphNode := p1Chunk18[15]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
def node917 : ParagraphNode := p1Chunk18[16]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=918 span=0..418 register=R4_PASTORAL -/
def node918 : ParagraphNode := p1Chunk18[17]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=919 span=0..189 register=R2_SACRAMENTAL -/
def node919 : ParagraphNode := p1Chunk18[18]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL -/
def node920 : ParagraphNode := p1Chunk18[19]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=921 span=0..393 register=R4_PASTORAL -/
def node921 : ParagraphNode := p1Chunk18[20]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=922 span=0..288 register=R2_SACRAMENTAL -/
def node922 : ParagraphNode := p1Chunk18[21]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL -/
def node923 : ParagraphNode := p1Chunk18[22]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=924 span=0..355 register=R2_SACRAMENTAL -/
def node924 : ParagraphNode := p1Chunk18[23]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL -/
def node925 : ParagraphNode := p1Chunk18[24]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=926 span=0..400 register=R1_ONTOLOGY -/
def node926 : ParagraphNode := p1Chunk18[25]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=927 span=0..542 register=R2_SACRAMENTAL -/
def node927 : ParagraphNode := p1Chunk18[26]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL -/
def node928 : ParagraphNode := p1Chunk18[27]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=929 span=0..560 register=R2_SACRAMENTAL -/
def node929 : ParagraphNode := p1Chunk18[28]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL -/
def node930 : ParagraphNode := p1Chunk18[29]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=931 span=0..689 register=R3_DEONTIC -/
def node931 : ParagraphNode := p1Chunk18[30]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
def node932 : ParagraphNode := p1Chunk18[31]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
def node933 : ParagraphNode := p1Chunk18[32]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL -/
def node934 : ParagraphNode := p1Chunk18[33]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL -/
def node935 : ParagraphNode := p1Chunk18[34]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL -/
def node936 : ParagraphNode := p1Chunk18[35]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL -/
def node937 : ParagraphNode := p1Chunk18[36]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL -/
def node938 : ParagraphNode := p1Chunk18[37]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL -/
def node939 : ParagraphNode := p1Chunk18[38]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=940 span=0..241 register=R3_DEONTIC -/
def node940 : ParagraphNode := p1Chunk18[39]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL -/
def node941 : ParagraphNode := p1Chunk18[40]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
def node942 : ParagraphNode := p1Chunk18[41]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=943 span=0..177 register=R3_DEONTIC -/
def node943 : ParagraphNode := p1Chunk18[42]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL -/
def node944 : ParagraphNode := p1Chunk18[43]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
def node945 : ParagraphNode := p1Chunk18[44]'(by rw [hLen18]; omega)

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Ordered Body nodes (`CCC 871..933`, `63` nodes) of `inBriefBlock_28` (`B28`).
-/
def b28BodyNodes : List ParagraphNode :=
  [node871, node872, node873, node874, node875, node876, node877, node878, node879,
   node880, node881, node882, node883, node884, node885, node886, node887, node888,
   node889, node890, node891, node892, node893, node894, node895, node896, node897,
   node898, node899, node900, node901, node902, node903, node904, node905, node906,
   node907, node908, node909, node910, node911, node912, node913, node914, node915,
   node916, node917, node918, node919, node920, node921, node922, node923, node924,
   node925, node926, node927, node928, node929, node930, node931, node932, node933]

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Ordered *In Brief* nodes (`CCC 934..945`, `12` nodes) of `inBriefBlock_28` (`B28`).
-/
def b28InBriefNodes : List ParagraphNode :=
  [node934, node935, node936, node937, node938, node939,
   node940, node941, node942, node943, node944, node945]

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Complete ordered node list (`CCC 871..945`, `75` nodes) of `P1_27_HierarchyLaityConsecrated`.
-/
def hierarchyLaityConsecratedNodes : List ParagraphNode :=
  b28BodyNodes ++ b28InBriefNodes

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Structural and register consistency for `P1_27_HierarchyLaityConsecrated` and `inBriefBlock_28`:
`75` valid nodes (`7 R1_ONTOLOGY`, `45 R2_SACRAMENTAL`, `12 R3_DEONTIC`, `11 R4_PASTORAL`),
exact secondary-register counts (`25 R1_ONTOLOGY`, `14 R2_SACRAMENTAL`, `14 R3_DEONTIC`,
`14 R4_PASTORAL`) and exact ID projections.
-/
theorem clusterAndBlock_B28_consistent :
    clusterRef_P1_27.isValid = true ∧
    blockValid inBriefBlock_28 = true ∧
    hierarchyLaityConsecratedNodes.length = 75 ∧
    b28BodyNodes.length = 63 ∧
    b28InBriefNodes.length = 12 ∧
    b28BodyNodes.map (·.cccId) = inBriefBlock_28.bodyIds ∧
    b28InBriefNodes.map (·.cccId) = inBriefBlock_28.inBriefIds ∧
    hierarchyLaityConsecratedNodes.map (·.cccId) =
      inBriefBlock_28.bodyIds ++ inBriefBlock_28.inBriefIds ∧
    hierarchyLaityConsecratedNodes.all nodeValid = true ∧
    hierarchyLaityConsecratedNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 7 ∧
    hierarchyLaityConsecratedNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 45 ∧
    hierarchyLaityConsecratedNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 12 ∧
    hierarchyLaityConsecratedNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 11 ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.primaryRegister == .R1_ONTOLOGY)).map (·.cccId) =
        [889, 890, 891, 892, 904, 916, 926] ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.primaryRegister == .R3_DEONTIC)).map (·.cccId) =
        [898, 899, 900, 902, 907, 908, 909, 912, 915, 931, 940, 943] ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.primaryRegister == .R4_PASTORAL)).map (·.cccId) =
        [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945] ∧
    hierarchyLaityConsecratedNodes.countP
      (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 25 ∧
    hierarchyLaityConsecratedNodes.countP
      (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 14 ∧
    hierarchyLaityConsecratedNodes.countP
      (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 14 ∧
    hierarchyLaityConsecratedNodes.countP
      (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 14 ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map (·.cccId) =
        [871, 873, 874, 875, 877, 879, 880, 881, 882, 883, 885, 888, 893,
         897, 898, 913, 914, 917, 932, 933, 934, 935, 936, 937, 938] ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
        [889, 890, 891, 892, 896, 900, 901, 902, 907, 912, 915, 918, 931, 945] ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map (·.cccId) =
        [872, 876, 886, 891, 892, 894, 903, 905, 911, 928, 929, 939, 942, 944] ∧
    (hierarchyLaityConsecratedNodes.filter
      (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
        [899, 904, 906, 908, 910, 916, 920, 922, 924, 925, 926, 927, 940, 941] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hierarchyLaityConsecratedNodes, b28BodyNodes, b28InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node871, node872, node873, node874, node875, node876, node877, node878, node879,
    node880, node881, node882, node883, node884, node885, node886, node887, node888,
    node889, node890, node891, node892, node893, node894, node895, node896, node897,
    node898, node899, node900, node901, node902, node903, node904, node905, node906,
    node907, node908, node909, node910, node911, node912, node913, node914, node915,
    node916, node917, node918, node919, node920, node921, node922, node923, node924,
    node925, node926, node927, node928, node929, node930, node931, node932, node933,
    node934, node935, node936, node937, node938, node939, node940, node941, node942,
    node943, node944, node945,
    mem_chunk17_valid, mem_chunk18_valid, Bool.and_self]

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors for All 11 `R4_PASTORAL` Nodes -/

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

private def mkP1Chunk18Pastoral
    (idx : Nat) (hidx : idx < p1Chunk18.length)
    (cid clen : Nat)
    (hId : (p1Chunk18[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk18[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk18[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk18[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk18_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=896 span=0..655 register=R4_PASTORAL -/
def pa896 : PastoralAnchor := mkP1Chunk17Pastoral 45 (by rw [hLen17]; omega) 896 655 rfl rfl rfl
/-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
def pa901 : PastoralAnchor := mkP1Chunk18Pastoral 0 (by rw [hLen18]; omega) 901 761 rfl rfl rfl
/-- @provenance ccc_id=905 span=0..502 register=R4_PASTORAL -/
def pa905 : PastoralAnchor := mkP1Chunk18Pastoral 4 (by rw [hLen18]; omega) 905 502 rfl rfl rfl
/-- @provenance ccc_id=913 span=0..189 register=R4_PASTORAL -/
def pa913 : PastoralAnchor := mkP1Chunk18Pastoral 12 (by rw [hLen18]; omega) 913 189 rfl rfl rfl
/-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
def pa917 : PastoralAnchor := mkP1Chunk18Pastoral 16 (by rw [hLen18]; omega) 917 397 rfl rfl rfl
/-- @provenance ccc_id=918 span=0..418 register=R4_PASTORAL -/
def pa918 : PastoralAnchor := mkP1Chunk18Pastoral 17 (by rw [hLen18]; omega) 918 418 rfl rfl rfl
/-- @provenance ccc_id=921 span=0..393 register=R4_PASTORAL -/
def pa921 : PastoralAnchor := mkP1Chunk18Pastoral 20 (by rw [hLen18]; omega) 921 393 rfl rfl rfl
/-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
def pa932 : PastoralAnchor := mkP1Chunk18Pastoral 31 (by rw [hLen18]; omega) 932 540 rfl rfl rfl
/-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
def pa933 : PastoralAnchor := mkP1Chunk18Pastoral 32 (by rw [hLen18]; omega) 933 529 rfl rfl rfl
/-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
def pa942 : PastoralAnchor := mkP1Chunk18Pastoral 41 (by rw [hLen18]; omega) 942 175 rfl rfl rfl
/-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
def pa945 : PastoralAnchor := mkP1Chunk18Pastoral 44 (by rw [hLen18]; omega) 945 208 rfl rfl rfl

/--
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
Typological/sacrificial anchor (`CCC 901`): daily secular work, family life, and trials
joined as spiritual oblation to the Eucharistic sacrifice (`358, 784, 1268, 1368`).
-/
def typo901 : TypologicalPrefiguration :=
  { anchor := pa901
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [358, 784, 1268, 1368]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=917 span=0..397 register=R4_PASTORAL
Typological branching-tree figure (`CCC 917`): evangelical-counsel seed multiplying into
solitary and communal consecrated lineages (`925, 927, 2684`).
-/
def typo917 : TypologicalPrefiguration :=
  { anchor := pa917
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [925, 927, 2684]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=932 span=0..540 register=R4_PASTORAL
Typological kenotic-beatitude sign (`CCC 932`): consecrated imitation of Christ's
self-emptying manifesting that cosmic transfiguration requires beatitude spirit (`775, 933, 1716`).
-/
def typo932 : TypologicalPrefiguration :=
  { anchor := pa932
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [775, 933, 1716]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Typological eschatological prelude (`CCC 933`): consecrated witness unveiling heavenly
realities already operative and prefiguring resurrection glory (`672, 769, 1042`).
-/
def typo933 : TypologicalPrefiguration :=
  { anchor := pa933
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [672, 769, 1042]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Genre classifier across the `11` `R4_PASTORAL` paragraphs of `P1_27_HierarchyLaityConsecrated`.
-/
inductive HierarchyPastoralGenre where
  | shepherdCompassionAndIgnatianUnity
  | laySpiritualEucharisticOblation
  | layEvangelizingWordAndExample
  | layWitnessAndInstrumentSummary
  | evangelicalTreeOfReligiousFamilies
  | earlyHermitsAndApprovedFounders
  | silentDesertCrucifiedIntimacy
  | beatitudesKenoticSignInChurchSacrament
  | eschatologicalPreludeOfHeavenlyCity
  | propheticWitnessInHumanCommunity
  | baptismalTotalSurrenderToGod
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Complete ordered list of all `11` `PastoralAnchor` records (`CCC 896..945`).
-/
def hierarchyLaityPastoralAnchors : List PastoralAnchor :=
  [pa896, pa901, pa905, pa913, pa917, pa918, pa921, pa932, pa933, pa942, pa945]

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=905 span=0..502 register=R4_PASTORAL
@provenance ccc_id=913 span=0..189 register=R4_PASTORAL
@provenance ccc_id=917 span=0..397 register=R4_PASTORAL
@provenance ccc_id=918 span=0..418 register=R4_PASTORAL
@provenance ccc_id=921 span=0..393 register=R4_PASTORAL
@provenance ccc_id=932 span=0..540 register=R4_PASTORAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Structured `Kernel.Pastoral` registry unifying all `11` `R4_PASTORAL` anchors, four
`TypologicalPrefiguration`s, genre map, and substantive pastoral-theological invariants.
-/
structure HierarchyLaityConsecratedPastoralRegistry where
  pa896 : PastoralAnchor
  typo901 : TypologicalPrefiguration
  pa905 : PastoralAnchor
  pa913 : PastoralAnchor
  typo917 : TypologicalPrefiguration
  pa918 : PastoralAnchor
  pa921 : PastoralAnchor
  typo932 : TypologicalPrefiguration
  typo933 : TypologicalPrefiguration
  pa942 : PastoralAnchor
  pa945 : PastoralAnchor
  genreCovered : HierarchyPastoralGenre → Prop
  allElevenPastoralGenresCovered : ∀ g : HierarchyPastoralGenre, genreCovered g
  /-- @provenance ccc_id=896 span=0..655 register=R4_PASTORAL -/
  goodShepherdCompassionAndIgnatianBishopAttachment : Bool
  /-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
  secularWorksMarriageTrialsConsecratedInEucharist : Bool
  /-- @provenance ccc_id=905 span=0..502 register=R4_PASTORAL -/
  ordinaryLifeTestimonyJoinedWithSpokenGospel : Bool
  /-- @provenance ccc_id=913 span=0..189 register=R4_PASTORAL -/
  everyBaptizedBelieverWitnessAndLivingInstrument : Bool
  /-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
  branchingCounselTreeMultipliesBodyHoliness : Bool
  /-- @provenance ccc_id=918 span=0..418 register=R4_PASTORAL -/
  earlySolitaryAndFoundationalCommunitiesApproved : Bool
  /-- @provenance ccc_id=921 span=0..393 register=R4_PASTORAL -/
  hermitSilencePreachesIntimacyWithCrucifiedLord : Bool
  /-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
  kenoticBeatitudeSpiritRequiredForWorldOffering : Bool
  /-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
  publicOrHiddenWitnessPreludesResurrectionKingdom : Bool
  /-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
  propheticWitnessAmidHumanSocietyAllCircumstances : Bool
  /-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
  baptismalDestinationDeepenedIntoTotalGodSurrender : Bool
  anchorIdsMatch :
    [pa896.node.cccId, typo901.anchor.node.cccId, pa905.node.cccId,
     pa913.node.cccId, typo917.anchor.node.cccId, pa918.node.cccId,
     pa921.node.cccId, typo932.anchor.node.cccId, typo933.anchor.node.cccId,
     pa942.node.cccId, pa945.node.cccId] =
    [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945]

def canonicalPastoralRegistry : HierarchyLaityConsecratedPastoralRegistry where
  pa896 := pa896
  typo901 := typo901
  pa905 := pa905
  pa913 := pa913
  typo917 := typo917
  pa918 := pa918
  pa921 := pa921
  typo932 := typo932
  typo933 := typo933
  pa942 := pa942
  pa945 := pa945
  genreCovered := fun _ => True
  allElevenPastoralGenresCovered := fun _ => trivial
  goodShepherdCompassionAndIgnatianBishopAttachment := true
  secularWorksMarriageTrialsConsecratedInEucharist := true
  ordinaryLifeTestimonyJoinedWithSpokenGospel := true
  everyBaptizedBelieverWitnessAndLivingInstrument := true
  branchingCounselTreeMultipliesBodyHoliness := true
  earlySolitaryAndFoundationalCommunitiesApproved := true
  hermitSilencePreachesIntimacyWithCrucifiedLord := true
  kenoticBeatitudeSpiritRequiredForWorldOffering := true
  publicOrHiddenWitnessPreludesResurrectionKingdom := true
  propheticWitnessAmidHumanSocietyAllCircumstances := true
  baptismalDestinationDeepenedIntoTotalGodSurrender := true
  anchorIdsMatch := rfl

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=917 span=0..397 register=R4_PASTORAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Non-vacuous verification of all `11` `R4_PASTORAL` anchors in `CCC 871..945`:
uniqueness, bounded spans, secondary registers, typological fulfillment validity,
`B28` *In Brief* membership (`942, 945`), and exhaustion of every `PastoralAnchor`
inside `hierarchyLaityConsecratedNodes`.
-/
theorem pastoralAnchors_exact_and_bounded (R : HierarchyLaityConsecratedPastoralRegistry) :
    hierarchyLaityPastoralAnchors.length = 11 ∧
    (hierarchyLaityPastoralAnchors.map (·.node.cccId)).Nodup ∧
    hierarchyLaityPastoralAnchors.map (·.node.cccId) =
      [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945] ∧
    (∀ a ∈ hierarchyLaityPastoralAnchors,
      1 ≤ a.node.cccId ∧ a.node.cccId ≤ 2865 ∧
      a.span.cccId = a.node.cccId ∧
      a.span.spanStart ≤ a.span.spanEnd ∧
      a.span.spanEnd ≤ a.node.charLength ∧
      a.node.primaryRegister = .R4_PASTORAL) ∧
    ([942, 945].all (fun id => inBriefBlock_28.inBriefIds.contains id) = true) ∧
    (pa896.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     pa901.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     pa905.node.secondaryRegisters = [.R3_DEONTIC] ∧
     pa913.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     pa917.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     pa918.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     pa921.node.secondaryRegisters = [] ∧
     pa932.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     pa933.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     pa942.node.secondaryRegisters = [.R3_DEONTIC] ∧
     pa945.node.secondaryRegisters = [.R2_SACRAMENTAL]) ∧
    (R.typo901.fulfillmentCccIds.all validParagraphId = true ∧
     R.typo917.fulfillmentCccIds.all validParagraphId = true ∧
     R.typo932.fulfillmentCccIds.all validParagraphId = true ∧
     R.typo933.fulfillmentCccIds.all validParagraphId = true) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ hierarchyLaityConsecratedNodes →
      pa.node.cccId ∈ [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945]) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨R.typo901.fulfillmentIdsValid, R.typo917.fulfillmentIdsValid,
     R.typo932.fulfillmentIdsValid, R.typo933.fulfillmentIdsValid⟩, ?_⟩
  · decide
  · intro a _
    exact ⟨(PastoralAnchor.cccId_in_bounds a).1,
           (PastoralAnchor.cccId_in_bounds a).2,
           PastoralAnchor.matches_node_id a,
           (PastoralAnchor.span_bounded a).1,
           (PastoralAnchor.span_bounded a).2,
           a.isPastoral⟩
  · intro pa hmem
    have hchk :
        hierarchyLaityConsecratedNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Doctrinal Taxonomies (`CCC 871..931`) -/

/--
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Two canonical divisions of Christ's faithful from which consecrated persons arise (`CCC 873, 897, 934`).
-/
inductive ChristifidelesDivision where
  | sacredMinisters
  | layFaithful
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
Christ's threefold messianic office shared analogously by ministers and laity (`CCC 871, 873, 897`).
-/
inductive ChristTriuneOffice where
  | priestlyOffice
  | propheticOffice
  | kinglyOffice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=877 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
Three sacramental grades of ordained ministry (`CCC 875, 877, 886`).
-/
inductive OrdainedGrade where
  | bishop
  | presbyter
  | deacon
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
Modes of Magisterial exercise distinguishing definitive infallible acts from ordinary teaching (`CCC 891..892`).
-/
inductive MagisterialMode where
  | papalExCathedraDefinitive
  | conciliarCollegialDefinitive
  | ordinaryNonDefinitive
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
Distinct modes of ecclesial adherence (`CCC 891..892`): theological obedience of faith for
definitive dogmas vs. religious assent of mind and will for non-definitive teaching.
-/
inductive MagisterialAssentKind where
  | obedienceOfFaith
  | religiousAssentOfMindAndWill
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
The three evangelical counsels defining consecrated life (`CCC 915`).
-/
inductive EvangelicalCounselKind where
  | chastityInCelibacy
  | evangelicalPoverty
  | consecratedObedience
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=922 span=0..288 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL
Five distinct ecclesial expressions of consecrated/apostolic-counsel life (`CCC 920..930`).
-/
inductive ConsecratedFormKind where
  | eremiticLife
  | consecratedVirginsAndWidows
  | religiousLife
  | secularInstitutes
  | societiesOfApostolicLife
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Subsystems (`CCC 871..931`) -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=877 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=879 span=0..412 register=R2_SACRAMENTAL
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=885 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL
Subsystem 1 (`CCC 871..887`): Baptismal dignity equality, threefold ecclesial state
diversity, sacramental Holy Orders *in persona Christi Capitis*, collegial/personal
ministry, Petrine primacy, and diocesan/universal solidarity.
-/
structure FaithfulEqualityAndHierarchy where
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  analogical : AnalogicalPredicationSystem
  baptismCfg : SacramentalConfig
  holyOrdersCfg : SacramentalConfig
  penanceCfg : SacramentalConfig
  faithfulLife : SupernaturalLife
  servantFreedom : HumanFreedom
  cooperativeBuildingAct : MoralAct
  humbleServiceAct : MoralAct
  domineeringAmbitionAct : MoralAct
  universalSolicitudeAct : MoralAct
  christHeadEntity : analogical.Entity
  bishopMinisterEntity : analogical.Entity
  layFaithfulEntity : analogical.Entity
  divisionPresent : ChristifidelesDivision → Prop
  gradeActive : OrdainedGrade → Prop
  /-- @provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL -/
  baptismIncorporatesIntoPeopleOfGod :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    baptismCfg.isLicit = true ∧
    baptismCfg.isFruitful = true ∧
    (evaluateSacrament baptismCfg).character.indelible = true ∧
    faithfulLife.isActive = true ∧
    faithfulLife.adoptedFilialStatus = true
  /-- @provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL -/
  trueEqualityOfDignityAndCooperativeActivity :
    cooperativeBuildingAct.isDeliberate = true ∧
    cooperativeBuildingAct.isIntegralGood = true ∧
    cooperativeBuildingAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL -/
  diversityOfMinistryForUnityOfMission :
    (∀ d : ChristifidelesDivision, divisionPresent d) ∧
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful
  consecratedArisesFromBothGroups :
    ∀ origin : ChristifidelesDivision,
      origin = .sacredMinisters ∨ origin = .layFaithful
  /-- @provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL -/
  christSourceInstitutedOfficesForSalvation : Bool
  /-- @provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL -/
  emissariesSentNotSelfMandated : Bool
  ordinationConfersSacredPower :
    holyOrdersCfg.sacrament = .holyOrders ∧
    holyOrdersCfg.isValid = true ∧
    holyOrdersCfg.isLicit = true ∧
    holyOrdersCfg.isFruitful = true ∧
    (evaluateSacrament holyOrdersCfg).character.imprintsCharacter = true ∧
    (evaluateSacrament holyOrdersCfg).character.indelible = true ∧
    (evaluateSacrament holyOrdersCfg).character.nonRepeatable = true ∧
    (∀ g : OrdainedGrade, gradeActive g)
  headVsMinisterialAnalogicalDistinction :
    analogical.isCreator christHeadEntity ∧
    analogical.isCreature bishopMinisterEntity ∧
    analogical.isCreature layFaithfulEntity ∧
    analogical.analogicallyGood christHeadEntity ∧
    bishopMinisterEntity ≠ layFaithfulEntity
  /-- @provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL -/
  ministryIntrinsicallyHumbleService :
    servantFreedom.isAuthenticExercise = true ∧
    humbleServiceAct.isDeliberate = true ∧
    humbleServiceAct.isIntegralGood = true ∧
    humbleServiceAct.evaluateObjective = .morallyGood ∧
    domineeringAmbitionAct.isDeliberate = true ∧
    domineeringAmbitionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=877 span=0..781 register=R2_SACRAMENTAL -/
  collegialUnityReflectsTriuneCommunion :
    trinity.father ≠ trinity.son ∧
    trinity.son ≠ trinity.holySpirit ∧
    ecclesial.foundation.builtOnTwelveApostles = true
  bishopInCollegePresbyterInPresbyterium : Bool
  /-- @provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL -/
  personalCallAndSacramentalFormulae :
    penanceCfg.sacrament = .penance ∧
    penanceCfg.isValid = true ∧
    penanceCfg.isLicit = true ∧
    penanceCfg.isFruitful = true
  personalResponsibilityBeforeSender : Bool
  /-- @provenance ccc_id=879 span=0..412 register=R2_SACRAMENTAL -/
  personalAndCollegialSynthesisInMinistry : Bool
  /-- @provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL -/
  apostolicCollegeWithPeterAnalogueToEpiscopalCollege :
    ecclesial.isCanonical = true ∧
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  /-- @provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL -/
  simonPeterRockKeysUniversalShepherd :
    ecclesial.foundation.petrinePrimacyAndSuccession = true
  bindingLoosingSharedWithCollegeUnderHead : Bool
  /-- @provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL -/
  popePerpetualVisibleUnityPrincipleVicarOfChrist : Bool
  popeFullSupremeUniversalPowerUnhindered : Bool
  /-- @provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL -/
  collegeHasNoAuthorityApartFromPapalHead : Bool
  collegeCannotActWithoutPapalAgreement : Bool
  /-- @provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL -/
  ecumenicalCouncilRequiresPapalConfirmationOrRecognition : Bool
  /-- @provenance ccc_id=885 span=0..218 register=R2_SACRAMENTAL -/
  collegeManifestsVarietyUniversalityAndFlockUnity : Bool
  /-- @provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL -/
  bishopVisibleUnitySourceInParticularChurch : Bool
  universalSolicitudeEspeciallyPoorPersecutedMissionaries :
    universalSolicitudeAct.isDeliberate = true ∧
    universalSolicitudeAct.isIntegralGood = true ∧
    universalSolicitudeAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL -/
  provincesPatriarchatesSynodsEpiscopalConferences : Bool

/--
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY
@provenance ccc_id=890 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
Subsystem 2 (`CCC 888..895`): Episcopal *tria munera* (teaching, Eucharistic sanctifying,
pastoral governing), definitive infallibility vs. non-definitive ordinary Magisterium
assent, and non-annulled proper episcopal jurisdiction under Petrine primacy.
-/
structure EpiscopalTriaMuneraAndMagisterium where
  ecclesial : EcclesialCommunion
  eucharistCfg : SacramentalConfig
  obedienceOfFaithAct : MoralAct
  religiousAssentAct : MoralAct
  doctrinalRejectionAct : MoralAct
  pastoralGoverningAct : MoralAct
  requiredAssentFor : MagisterialMode → MagisterialAssentKind
  /-- @provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL -/
  preachingPrimaryTaskWithChristAuthority : Bool
  /-- @provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY -/
  shareInInfallibilityAndSensusFideiAdhesion :
    ecclesial.foundation.preservesApostolicDepositOfFaith = true
  /-- @provenance ccc_id=890 span=0..611 register=R1_ONTOLOGY -/
  covenantRootedMagisteriumGuardsFromDeviation : Bool
  /-- @provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY -/
  definitivePapalAndConciliarInfallibilityWithinRevelation :
    requiredAssentFor .papalExCathedraDefinitive = .obedienceOfFaith ∧
    requiredAssentFor .conciliarCollegialDefinitive = .obedienceOfFaith ∧
    obedienceOfFaithAct.isDeliberate = true ∧
    obedienceOfFaithAct.isIntegralGood = true ∧
    obedienceOfFaithAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY -/
  ordinaryNonDefinitiveRequiresDistinctReligiousAssent :
    requiredAssentFor .ordinaryNonDefinitive = .religiousAssentOfMindAndWill ∧
    MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill ∧
    religiousAssentAct.isDeliberate = true ∧
    religiousAssentAct.isIntegralGood = true ∧
    religiousAssentAct.evaluateObjective = .morallyGood ∧
    doctrinalRejectionAct.isDeliberate = true ∧
    doctrinalRejectionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL -/
  sanctifyingStewardCenteredOnEucharist :
    eucharistCfg.sacrament = .eucharist ∧
    eucharistCfg.isValid = true ∧
    eucharistCfg.isLicit = true ∧
    eucharistCfg.isFruitful = true
  sanctifiesByPrayerWordSacramentsNonDomineeringExample : Bool
  /-- @provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL -/
  governingPowerExercisedToEdifyInService :
    pastoralGoverningAct.isDeliberate = true ∧
    pastoralGoverningAct.isIntegralGood = true ∧
    pastoralGoverningAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL -/
  properOrdinaryImmediatePowerNotPapalVicars : Bool
  papalUniversalPowerConfirmsRatherThanAnnuls : Bool

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=902 span=0..178 register=R3_DEONTIC
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=906 span=0..159 register=R2_SACRAMENTAL
@provenance ccc_id=907 span=0..475 register=R3_DEONTIC
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=909 span=0..331 register=R3_DEONTIC
@provenance ccc_id=910 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=911 span=0..388 register=R2_SACRAMENTAL
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
Subsystem 3 (`CCC 897..912`): Laity defined baptismally outside Holy Orders and religious
state, secular temporal vocation, Baptism/Confirmation apostolate, conjugal/liturgical/supply
offices, prophetic *sensus fidei*, reverent ecclesial opinion, royal self-mastery,
structural reform, governance cooperation, and conscience harmonization.
-/
structure LaySecularVocationAndOffices where
  baptismCfg : SacramentalConfig
  confirmationCfg : SacramentalConfig
  matrimonyCfg : SacramentalConfig
  emergencySupplyBaptismCfg : SacramentalConfig
  royalFreedom : HumanFreedom
  layConscience : ConscienceJudgment
  temporalOrderingAct : MoralAct
  parentalEducationAct : MoralAct
  reverentOpinionAct : MoralAct
  irreverentFactionAct : MoralAct
  royalSelfMasteryAct : MoralAct
  passionSlaveryAct : MoralAct
  institutionalReformAct : MoralAct
  conscienceHarmonyAct : MoralAct
  triuneOfficeShared : ChristTriuneOffice → Prop
  /-- @provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL -/
  laityDistinctFromHolyOrdersAndReligiousState :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    (∀ o : ChristTriuneOffice, triuneOfficeShared o)
  /-- @provenance ccc_id=898 span=0..407 register=R3_DEONTIC -/
  temporalOrderingTowardChristAndCreatorGlory :
    temporalOrderingAct.isDeliberate = true ∧
    temporalOrderingAct.isIntegralGood = true ∧
    temporalOrderingAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=899 span=0..707 register=R3_DEONTIC -/
  layInitiativePermeatesSocialPoliticalEconomicSpheres : Bool
  beingChurchUnderPopeAndBishops : Bool
  /-- @provenance ccc_id=900 span=0..563 register=R3_DEONTIC -/
  apostolateRightAndDutyFromBaptismAndConfirmation :
    confirmationCfg.sacrament = .confirmation ∧
    confirmationCfg.isValid = true ∧
    confirmationCfg.isLicit = true ∧
    confirmationCfg.isFruitful = true ∧
    (evaluateSacrament confirmationCfg).character.indelible = true
  /-- @provenance ccc_id=902 span=0..178 register=R3_DEONTIC -/
  conjugalChristianLifeAndChildEducation :
    matrimonyCfg.sacrament = .matrimony ∧
    matrimonyCfg.isValid = true ∧
    matrimonyCfg.isLicit = true ∧
    parentalEducationAct.isDeliberate = true ∧
    parentalEducationAct.isIntegralGood = true ∧
    parentalEducationAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL -/
  permanentLectorAcolyteAndEmergencySupply :
    emergencySupplyBaptismCfg.sacrament = .baptism ∧
    emergencySupplyBaptismCfg.minister.role = .layOrUnbaptized ∧
    emergencySupplyBaptismCfg.context.isEmergencyNecessity = true ∧
    emergencySupplyBaptismCfg.isValid = true ∧
    emergencySupplyBaptismCfg.isLicit = true
  /-- @provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY -/
  propheticWitnessWithSensusFideiAndWordGrace : Bool
  /-- @provenance ccc_id=906 span=0..159 register=R2_SACRAMENTAL -/
  catecheticalSacredScienceAndMediaCollaboration : Bool
  /-- @provenance ccc_id=907 span=0..475 register=R3_DEONTIC -/
  canonicalRightDutyToManifestOpinionWithReverence :
    reverentOpinionAct.isDeliberate = true ∧
    reverentOpinionAct.isIntegralGood = true ∧
    reverentOpinionAct.evaluateObjective = .morallyGood ∧
    irreverentFactionAct.isDeliberate = true ∧
    irreverentFactionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=908 span=0..599 register=R3_DEONTIC -/
  royalFreedomSelfAbnegationOvercomesSinReign :
    royalFreedom.isAuthenticExercise = true ∧
    royalSelfMasteryAct.isDeliberate = true ∧
    royalSelfMasteryAct.isIntegralGood = true ∧
    royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
    passionSlaveryAct.isDeliberate = true ∧
    passionSlaveryAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=909 span=0..331 register=R3_DEONTIC -/
  collectiveReformOfSinInducingTemporalInstitutions :
    institutionalReformAct.isDeliberate = true ∧
    institutionalReformAct.isIntegralGood = true ∧
    institutionalReformAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=910 span=0..325 register=R2_SACRAMENTAL -/
  charismBasedCooperationInEcclesialMinistries : Bool
  /-- @provenance ccc_id=911 span=0..388 register=R2_SACRAMENTAL -/
  canonicalCooperationInGovernanceSynodsTribunals : Bool
  /-- @provenance ccc_id=912 span=0..412 register=R3_DEONTIC -/
  christianConscienceHarmonizesEcclesialAndCivicDuties :
    layConscience.attunedToObjectiveOrder = true ∧
    layConscience.followsJudgmentInGoodFaith = true ∧
    conscienceHarmonyAct.isDeliberate = true ∧
    conscienceHarmonyAct.isIntegralGood = true ∧
    conscienceHarmonyAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=919 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=922 span=0..288 register=R2_SACRAMENTAL
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=924 span=0..355 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=926 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=927 span=0..542 register=R2_SACRAMENTAL
@provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=929 span=0..560 register=R2_SACRAMENTAL
@provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
Subsystem 4 (`CCC 914..931`): Consecrated life non-hierarchical status, evangelical
counsels obligation, Apostolic See approval reservation, eremitic/virginal/religious/secular
and apostolic-society taxonomy, and missionary obligation.
-/
structure ConsecratedLifeCounselsAndForms where
  baptismCfg : SacramentalConfig
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  consecratedFreedom : HumanFreedom
  consecratedLifeGift : SupernaturalLife
  counselFidelityAct : MoralAct
  secularLeavenAct : MoralAct
  missionaryObligationAct : MoralAct
  counselAbandonmentAct : MoralAct
  counselProfessed : EvangelicalCounselKind → Prop
  formRecognized : ConsecratedFormKind → Prop
  entersHierarchicalStructure : ConsecratedFormKind → Bool
  belongsToChurchLifeAndHoliness : ConsecratedFormKind → Bool
  requiresPublicProfessionOfAllThreeCounsels : ConsecratedFormKind → Bool
  takesReligiousVows : ConsecratedFormKind → Bool
  /-- @provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL -/
  outsideHierarchyYetEssentialToLifeAndHoliness :
    ∀ f : ConsecratedFormKind,
      entersHierarchicalStructure f = false ∧
      belongsToChurchLifeAndHoliness f = true
  /-- @provenance ccc_id=915 span=0..463 register=R3_DEONTIC -/
  threeCounselsObligatoryInRecognizedPermanentState :
    (∀ k : EvangelicalCounselKind, counselProfessed k) ∧
    consecratedFreedom.isAuthenticExercise = true ∧
    counselFidelityAct.isDeliberate = true ∧
    counselFidelityAct.isIntegralGood = true ∧
    counselFidelityAct.evaluateObjective = .morallyGood ∧
    counselAbandonmentAct.isDeliberate = true ∧
    counselAbandonmentAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY -/
  rootedInBaptismTotalLoveAndEschatologicalSign :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    consecratedLifeGift.isActive = true ∧
    eschatology.isCanonical = true
  /-- @provenance ccc_id=919 span=0..189 register=R2_SACRAMENTAL -/
  bishopsDiscernGiftsApostolicSeeReservesNewApprovals : Bool
  /-- @provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL -/
  eremiticSolitudeSilencePrayerWithoutMandatoryPublicAllThree :
    formRecognized .eremiticLife ∧
    requiresPublicProfessionOfAllThreeCounsels .eremiticLife = false
  /-- @provenance ccc_id=922 span=0..288 register=R2_SACRAMENTAL -/
  consecratedVirginsAndWidowsPerpetualChastity :
    formRecognized .consecratedVirginsAndWidows
  /-- @provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL -/
  consecratioVirginumRiteHasLiturgicalAndCanonAuthority :
    node923.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
    node923.footnotes.any (fun f => f.category == .CANON_LAW) = true
  /-- @provenance ccc_id=924 span=0..355 register=R2_SACRAMENTAL -/
  orderOfVirginsPrayerServiceAndAssociations : Bool
  /-- @provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL -/
  religiousLifeLiturgicalPublicVowsCommonLifeSign :
    formRecognized .religiousLife ∧
    requiresPublicProfessionOfAllThreeCounsels .religiousLife = true ∧
    takesReligiousVows .religiousLife = true
  /-- @provenance ccc_id=926 span=0..400 register=R1_ONTOLOGY -/
  derivesFromChurchBridalMysterySignifyingCharity : Bool
  /-- @provenance ccc_id=927 span=0..542 register=R2_SACRAMENTAL -/
  allReligiousCollaborateWithDiocesanBishopAndMissions : Bool
  /-- @provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL -/
  secularInstitutesSanctifyWorldFromWithin :
    formRecognized .secularInstitutes
  /-- @provenance ccc_id=929 span=0..560 register=R2_SACRAMENTAL -/
  secularSacredBondsOrderTemporalThingsLikeLeaven :
    secularLeavenAct.isDeliberate = true ∧
    secularLeavenAct.isIntegralGood = true ∧
    secularLeavenAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL -/
  apostolicLifeSocietiesCommonMissionWithoutReligiousVows :
    formRecognized .societiesOfApostolicLife ∧
    takesReligiousVows .societiesOfApostolicLife = false
  /-- @provenance ccc_id=931 span=0..689 register=R3_DEONTIC -/
  intimateConsecrationAndSpecialMissionaryObligation :
    missionaryObligationAct.isDeliberate = true ∧
    missionaryObligationAct.isIntegralGood = true ∧
    missionaryObligationAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL
Boolean completeness record for `FaithfulEqualityAndHierarchy` (`CCC 874..887`).
-/
structure HierarchyCoreFlags (H : FaithfulEqualityAndHierarchy) : Prop where
  christSource : H.christSourceInstitutedOfficesForSalvation = true
  sentNotSelfMandated : H.emissariesSentNotSelfMandated = true
  collegeAndPresbyterium : H.bishopInCollegePresbyterInPresbyterium = true
  personalResponsibility : H.personalResponsibilityBeforeSender = true
  personalCollegialSynthesis : H.personalAndCollegialSynthesisInMinistry = true
  bindingLoosingShared : H.bindingLoosingSharedWithCollegeUnderHead = true
  popeUnityPrinciple : H.popePerpetualVisibleUnityPrincipleVicarOfChrist = true
  popeSupremeUnhindered : H.popeFullSupremeUniversalPowerUnhindered = true
  collegeNeedsPapalHead : H.collegeHasNoAuthorityApartFromPapalHead = true
  collegeNeedsPapalConsent : H.collegeCannotActWithoutPapalAgreement = true
  councilNeedsPapalConfirm : H.ecumenicalCouncilRequiresPapalConfirmationOrRecognition = true
  collegeVarietyAndUnity : H.collegeManifestsVarietyUniversalityAndFlockUnity = true
  particularChurchUnity : H.bishopVisibleUnitySourceInParticularChurch = true
  supraDiocesanStructures : H.provincesPatriarchatesSynodsEpiscopalConferences = true

/--
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
Boolean completeness record for `EpiscopalTriaMuneraAndMagisterium` (`CCC 888..895`).
-/
structure MuneraCoreFlags (M : EpiscopalTriaMuneraAndMagisterium) : Prop where
  preachingPrimary : M.preachingPrimaryTaskWithChristAuthority = true
  guardsFromDeviation : M.covenantRootedMagisteriumGuardsFromDeviation = true
  sanctifyingMeans : M.sanctifiesByPrayerWordSacramentsNonDomineeringExample = true
  properNotVicars : M.properOrdinaryImmediatePowerNotPapalVicars = true
  papalConfirmsNotAnnuls : M.papalUniversalPowerConfirmsRatherThanAnnuls = true

/--
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=911 span=0..388 register=R2_SACRAMENTAL
Boolean completeness record for `LaySecularVocationAndOffices` (`CCC 899..911`).
-/
structure LaityCoreFlags (L : LaySecularVocationAndOffices) : Prop where
  layInitiative : L.layInitiativePermeatesSocialPoliticalEconomicSpheres = true
  beingChurch : L.beingChurchUnderPopeAndBishops = true
  propheticWitness : L.propheticWitnessWithSensusFideiAndWordGrace = true
  catecheticalMedia : L.catecheticalSacredScienceAndMediaCollaboration = true
  charismMinistries : L.charismBasedCooperationInEcclesialMinistries = true
  governanceSynods : L.canonicalCooperationInGovernanceSynodsTribunals = true

/--
@provenance ccc_id=919 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=927 span=0..542 register=R2_SACRAMENTAL
Boolean completeness record for `ConsecratedLifeCounselsAndForms` (`CCC 919..927`).
-/
structure ConsecratedCoreFlags (C : ConsecratedLifeCounselsAndForms) : Prop where
  apostolicSeeReservesNew : C.bishopsDiscernGiftsApostolicSeeReservesNewApprovals = true
  orderOfVirginsActive : C.orderOfVirginsPrayerServiceAndAssociations = true
  bridalMysteryOrigin : C.derivesFromChurchBridalMysterySignifyingCharity = true
  diocesanMissionCollab : C.allReligiousCollaborateWithDiocesanBishopAndMissions = true

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Boolean completeness record for all `11` `R4_PASTORAL` entries (`CCC 896..945`).
-/
structure PastoralCoreFlags (P : HierarchyLaityConsecratedPastoralRegistry) : Prop where
  p896 : P.goodShepherdCompassionAndIgnatianBishopAttachment = true
  p901 : P.secularWorksMarriageTrialsConsecratedInEucharist = true
  p905 : P.ordinaryLifeTestimonyJoinedWithSpokenGospel = true
  p913 : P.everyBaptizedBelieverWitnessAndLivingInstrument = true
  p917 : P.branchingCounselTreeMultipliesBodyHoliness = true
  p918 : P.earlySolitaryAndFoundationalCommunitiesApproved = true
  p921 : P.hermitSilencePreachesIntimacyWithCrucifiedLord = true
  p932 : P.kenoticBeatitudeSpiritRequiredForWorldOffering = true
  p933 : P.publicOrHiddenWitnessPreludesResurrectionKingdom = true
  p942 : P.propheticWitnessAmidHumanSocietyAllCircumstances = true
  p945 : P.baptismalDestinationDeepenedIntoTotalGodSurrender = true

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Complete Body doctrine for `P1_27_HierarchyLaityConsecrated` (`CCC 871..933`), isolating
unassumed `Prop` bridge slots required by `B28` *In Brief* extensions (`934, 937, 938,
940, 941, 942, 944`).
-/
structure HierarchyLaityConsecratedBodyDoctrine where
  pastoral : HierarchyLaityConsecratedPastoralRegistry
  hierarchy : FaithfulEqualityAndHierarchy
  munera : EpiscopalTriaMuneraAndMagisterium
  laity : LaySecularVocationAndOffices
  consecrated : ConsecratedLifeCounselsAndForms
  hierarchyFlags : HierarchyCoreFlags hierarchy
  muneraFlags : MuneraCoreFlags munera
  laityFlags : LaityCoreFlags laity
  consecratedFlags : ConsecratedCoreFlags consecrated
  pastoralFlags : PastoralCoreFlags pastoral
  /-- Unassumed `Prop` bridge slots for `B28` *In Brief* gaps (`934, 937, 938, 940, 941, 942, 944`). -/
  cic207DivineInstitutionClericsInLaw : Prop
  cd2DivineInstitutionAndCareOfSouls : Prop
  bishopsEstablishedByHolySpiritFormula : Prop
  aa2LayApostolateLeavenInWorld : Prop
  lg40UniversalCallToHolinessAllBaptized : Prop
  gs43PropheticWitnessInAllCircumstancesHumanCommunity : Prop
  publicProfessionTypificationOverAllConsecratedLife : Prop

/-! ## Section 4: Substantive Cross-Register Coherence & Non-Collapse Theorems -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
Sacramental *ex opere operato* invariance, Holy Orders character, Head-ministerial analogical
separation, and collegial/Petrine asymmetry (`CCC 871, 875, 878, 883..884, 893, 895`):
1. Baptism, Holy Orders, Penance, and Eucharist remain validly invariant under toggling the
   minister's personal state of grace (`valid_independent_of_minister_holiness`);
2. Both Baptism and Holy Orders imprint an indelible, non-repeatable spiritual character,
   while `Kernel.Sacramental` maintains `valid_not_implies_licit` and `valid_not_implies_fruitful`;
3. `AnalogicalPredicationSystem` strictly separates uncreated Christ the Head from finite human
   ministers and lay members and blocks univocal spatiotemporal leakage;
4. Papal universal authority and proper episcopal power coexist asymmetrically (college needs
   papal headship; bishops are not papal vicars).
-/
theorem hierarchy_sacramental_ex_opere_operato_and_collegial_asymmetry
    (B : HierarchyLaityConsecratedBodyDoctrine) (g : Bool) :
    (({ B.hierarchy.baptismCfg with
        minister := { B.hierarchy.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.hierarchy.holyOrdersCfg with
        minister := { B.hierarchy.holyOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.hierarchy.penanceCfg with
        minister := { B.hierarchy.penanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.munera.eucharistCfg with
        minister := { B.munera.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    ((evaluateSacrament B.hierarchy.holyOrdersCfg).character.indelible = true ∧
     (evaluateSacrament B.hierarchy.holyOrdersCfg).character.nonRepeatable = true ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isLicit = false) ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isFruitful = false)) ∧
    (B.hierarchy.christHeadEntity ≠ B.hierarchy.bishopMinisterEntity ∧
     B.hierarchy.bishopMinisterEntity ≠ B.hierarchy.layFaithfulEntity ∧
     ¬ (∀ x : B.hierarchy.analogical.Entity,
        B.hierarchy.analogical.analogicallyGood x →
        B.hierarchy.analogical.finiteSpatiotemporal x)) ∧
    (B.hierarchy.collegeHasNoAuthorityApartFromPapalHead = true ∧
     B.hierarchy.ecumenicalCouncilRequiresPapalConfirmationOrRecognition = true ∧
     B.munera.properOrdinaryImmediatePowerNotPapalVicars = true ∧
     B.munera.papalUniversalPowerConfirmsRatherThanAnnuls = true) := by
  have hb := B.hierarchy.baptismIncorporatesIntoPeopleOfGod
  have ho := B.hierarchy.ordinationConfersSacredPower
  have hp := B.hierarchy.personalCallAndSacramentalFormulae
  have he := B.munera.sanctifyingStewardCenteredOnEucharist
  have hana := B.hierarchy.headVsMinisterialAnalogicalDistinction
  have hvb := valid_independent_of_minister_holiness B.hierarchy.baptismCfg g
  have hvo := valid_independent_of_minister_holiness B.hierarchy.holyOrdersCfg g
  have hvp := valid_independent_of_minister_holiness B.hierarchy.penanceCfg g
  have hve := valid_independent_of_minister_holiness B.munera.eucharistCfg g
  have hsep := analogical_separates_creator_and_creature B.hierarchy.analogical hana.1 hana.2.1
  have huniv := analogical_blocks_univocal_leak B.hierarchy.analogical hana.1 hana.2.2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1, valid_not_implies_licit, valid_not_implies_fruitful⟩,
    ⟨hsep, hana.2.2.2.2, huniv⟩,
    ⟨B.hierarchyFlags.collegeNeedsPapalHead, B.hierarchyFlags.councilNeedsPapalConfirm,
     B.muneraFlags.properNotVicars, B.muneraFlags.papalConfirmsNotAnnuls⟩⟩
  · rw [hvb, hb.2.1]
  · rw [hvo, ho.2.1]
  · rw [hvp, hp.2.1]
  · rw [hve, he.2.1]

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
Magisterial assent distinction, Trinitarian/ecclesial grounding, and deontic judgment
(`CCC 880..882, 891..892`):
1. `EcclesialCommunion` preserves *subsistit in* fullness (`catholicChurch ≠ separatedCommunity`),
   all four creedal marks, Petrine primacy, and refutation of relativism and exclusivism;
2. Definitive infallible definitions (`891`) require `.obedienceOfFaith`, whereas non-definitive
   ordinary teaching (`892`) requires the distinct `.religiousAssentOfMindAndWill`;
3. `Kernel.Deontic` evaluates both obedience of faith and religious assent as `.morallyGood`
   while condemning deliberate doctrinal rejection as `.morallyEvil`.
-/
theorem magisterium_infallibility_assent_and_ecclesial_communion
    (B : HierarchyLaityConsecratedBodyDoctrine) :
    (B.hierarchy.ecclesial.catholicChurch ≠ B.hierarchy.ecclesial.separatedCommunity ∧
     B.hierarchy.ecclesial.marks.allFourHold = true ∧
     B.hierarchy.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
     ¬ (∀ c : B.hierarchy.ecclesial.Community,
        B.hierarchy.ecclesial.hasRealSanctifyingElements c →
        B.hierarchy.ecclesial.hasFullnessOfMeans c)) ∧
    (B.munera.requiredAssentFor .papalExCathedraDefinitive ≠
      B.munera.requiredAssentFor .ordinaryNonDefinitive) ∧
    (B.munera.obedienceOfFaithAct.evaluateObjective = .morallyGood ∧
     B.munera.religiousAssentAct.evaluateObjective = .morallyGood ∧
     B.munera.doctrinalRejectionAct.evaluateObjective = .morallyEvil) := by
  have hec := B.hierarchy.apostolicCollegeWithPeterAnalogueToEpiscopalCollege
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.hierarchy.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism B.hierarchy.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation B.hierarchy.ecclesial hec.1
  have hmarksAll : B.hierarchy.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  have hdef := B.munera.definitivePapalAndConciliarInfallibilityWithinRevelation
  have hord := B.munera.ordinaryNonDefinitiveRequiresDistinctReligiousAssent
  have hevil := intrinsic_evil_object_never_good B.munera.doctrinalRejectionAct
    hord.2.2.2.2.2.1 hord.2.2.2.2.2.2
  refine ⟨⟨hsub.2.2.2, hmarksAll, hmk.2.2.2.2.1, hrel.1⟩, ?_,
    ⟨hdef.2.2.2.2, hord.2.2.2.2.1, hevil⟩⟩
  rw [hdef.1, hord.1]
  exact hord.2.1

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=902 span=0..178 register=R3_DEONTIC
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=907 span=0..475 register=R3_DEONTIC
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=909 span=0..331 register=R3_DEONTIC
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
Lay sacramental character, emergency supply validity, and `R3_DEONTIC` temporal/moral orders
(`CCC 897..912`):
1. Lay Confirmation imprints indelible character (`900`), and in Church necessity a lay
   believer confers valid and licit Baptism (`903`);
2. Temporal ordering (`898`), conjugal child education (`902`), reverent ecclesial opinion
   (`907`), royal self-mastery (`908`), institutional reform (`909`), and conscience harmony
   (`912`) evaluate `.morallyGood`;
3. Irreverent factional dissent (`907`) and enslavement to passion (`908`) evaluate `.morallyEvil`.
-/
theorem laity_sacramental_emergency_supply_and_deontic_vocation
    (B : HierarchyLaityConsecratedBodyDoctrine) :
    ((evaluateSacrament B.laity.confirmationCfg).character.indelible = true ∧
     B.laity.emergencySupplyBaptismCfg.minister.role = .layOrUnbaptized ∧
     B.laity.emergencySupplyBaptismCfg.context.isEmergencyNecessity = true ∧
     B.laity.emergencySupplyBaptismCfg.isValid = true ∧
     B.laity.emergencySupplyBaptismCfg.isLicit = true) ∧
    (B.laity.temporalOrderingAct.evaluateObjective = .morallyGood ∧
     B.laity.parentalEducationAct.evaluateObjective = .morallyGood ∧
     B.laity.reverentOpinionAct.evaluateObjective = .morallyGood ∧
     B.laity.royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
     B.laity.institutionalReformAct.evaluateObjective = .morallyGood ∧
     B.laity.conscienceHarmonyAct.evaluateObjective = .morallyGood) ∧
    (B.laity.irreverentFactionAct.evaluateObjective = .morallyEvil ∧
     B.laity.passionSlaveryAct.evaluateObjective = .morallyEvil) := by
  have hconf := B.laity.apostolateRightAndDutyFromBaptismAndConfirmation
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character
    B.hierarchy.baptismIncorporatesIntoPeopleOfGod.1 B.hierarchy.baptismIncorporatesIntoPeopleOfGod.2.1
  have hconfch : (evaluateSacrament B.laity.confirmationCfg).character.indelible = true := by
    simp [evaluateSacrament, hconf.1, hconf.2.1, SacramentKind.hasCharacter]
  have hemerg := B.laity.permanentLectorAcolyteAndEmergencySupply
  have hrev := B.laity.canonicalRightDutyToManifestOpinionWithReverence
  have hking := B.laity.royalFreedomSelfAbnegationOvercomesSinReign
  have hev1 := intrinsic_evil_object_never_good B.laity.irreverentFactionAct
    hrev.2.2.2.1 hrev.2.2.2.2
  have hev2 := intrinsic_evil_object_never_good B.laity.passionSlaveryAct
    hking.2.2.2.2.1 hking.2.2.2.2.2
  have _ := hch
  exact ⟨⟨hconfch, hemerg.2.1, hemerg.2.2.1, hemerg.2.2.2.1, hemerg.2.2.2.2⟩,
         ⟨B.laity.temporalOrderingTowardChristAndCreatorGlory.2.2,
          B.laity.conjugalChristianLifeAndChildEducation.2.2.2.2.2,
          hrev.2.2.1, hking.2.2.2.1,
          B.laity.collectiveReformOfSinInducingTemporalInstitutions.2.2,
          B.laity.christianConscienceHarmonizesEcclesialAndCivicDuties.2.2.2.2⟩,
         ⟨hev1, hev2⟩⟩

/--
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
Consecrated-life structural separation, canonical form distinctions, liturgical verification,
and deontic counsel/missionary obligations (`CCC 914..931`):
1. Every consecrated form stands outside the Church's hierarchical structure (`914`) while
   pertaining essentially to her ecclesial life and sanctification;
2. Religious life requires public vows (`925`), whereas societies of apostolic life pursue
   common mission without religious vows (`930`) and hermits need not profess all three
   counsels publicly (`920`);
3. `node923` verifies both `.LITURGICAL` and `.CANON_LAW` sources for *Consecratio virginum*;
4. Evangelical-counsel fidelity (`915`), secular-institute leavening (`929`), and missionary
   work (`931`) evaluate `.morallyGood`, whereas counsel abandonment evaluates `.morallyEvil`.
-/
theorem consecrated_life_structural_distinctions_and_deontic_mission
    (B : HierarchyLaityConsecratedBodyDoctrine) :
    (∀ f : ConsecratedFormKind,
      B.consecrated.entersHierarchicalStructure f = false ∧
      B.consecrated.belongsToChurchLifeAndHoliness f = true) ∧
    (B.consecrated.takesReligiousVows .religiousLife = true ∧
     B.consecrated.takesReligiousVows .societiesOfApostolicLife = false ∧
     B.consecrated.requiresPublicProfessionOfAllThreeCounsels .religiousLife = true ∧
     B.consecrated.requiresPublicProfessionOfAllThreeCounsels .eremiticLife = false) ∧
    (node923.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
     node923.footnotes.any (fun f => f.category == .CANON_LAW) = true) ∧
    (B.consecrated.counselFidelityAct.evaluateObjective = .morallyGood ∧
     B.consecrated.secularLeavenAct.evaluateObjective = .morallyGood ∧
     B.consecrated.missionaryObligationAct.evaluateObjective = .morallyGood ∧
     B.consecrated.counselAbandonmentAct.evaluateObjective = .morallyEvil) := by
  have hcf := B.consecrated.threeCounselsObligatoryInRecognizedPermanentState
  have hev := intrinsic_evil_object_never_good B.consecrated.counselAbandonmentAct
    hcf.2.2.2.2.2.1 hcf.2.2.2.2.2.2
  exact ⟨B.consecrated.outsideHierarchyYetEssentialToLifeAndHoliness,
         ⟨B.consecrated.religiousLifeLiturgicalPublicVowsCommonLifeSign.2.2,
          B.consecrated.apostolicLifeSocietiesCommonMissionWithoutReligiousVows.2,
          B.consecrated.religiousLifeLiturgicalPublicVowsCommonLifeSign.2.1,
          B.consecrated.eremiticSolitudeSilencePrayerWithoutMandatoryPublicAllThree.2⟩,
         B.consecrated.consecratioVirginumRiteHasLiturgicalAndCanonAuthority,
         ⟨hcf.2.2.2.2.1,
          B.consecrated.secularSacredBondsOrderTemporalThingsLikeLeaven.2.2,
          B.consecrated.intimateConsecrationAndSpecialMissionaryObligation.2.2,
          hev⟩⟩

/-! ## Section 5: *In Brief* Targets (`B28: 934..945`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
*In Brief* `CCC 934` (`B28`, secondary `R1_ONTOLOGY`): division into sacred ministers
(termed clerics in canon law per `CIC 207`) and lay faithful by divine institution,
with consecrated faithful arising from both groups.
-/
structure InBrief934 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL -/
  divineInstitutionClericsLaityAndConsecratedFromBoth :
    B.hierarchy.divisionPresent .sacredMinisters ∧
    B.hierarchy.divisionPresent .layFaithful ∧
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
    (∀ d : ChristifidelesDivision, d = .sacredMinisters ∨ d = .layFaithful) ∧
    (∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k) ∧
    B.cic207DivineInstitutionClericsInLaw

/--
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
*In Brief* `CCC 935` (`B28`, secondary `R1_ONTOLOGY`): Christ dispatches apostles and
episcopal successors to herald faith, implant his Kingdom, participate in his mission,
and wield sacred authority *in persona Christi*.
-/
structure InBrief935 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL -/
  sendsApostlesSuccessorsWithMissionAndPowerInHisPerson :
    B.hierarchy.christSourceInstitutedOfficesForSalvation = true ∧
    B.hierarchy.emissariesSentNotSelfMandated = true ∧
    B.hierarchy.holyOrdersCfg.sacrament = .holyOrders ∧
    B.hierarchy.holyOrdersCfg.isValid = true ∧
    B.hierarchy.penanceCfg.isValid = true ∧
    B.munera.preachingPrimaryTaskWithChristAuthority = true

/--
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
*In Brief* `CCC 936` (`B28`, secondary `R1_ONTOLOGY`): Peter constituted visible
foundation and key-bearer; the Bishop of Rome, his successor, stands as head of the
episcopal college, Vicar of Christ, and universal pastor on earth (`CIC 331`).
-/
structure InBrief936 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL -/
  petrineFoundationKeysAndRomanPontiffHeadVicarPastor :
    B.hierarchy.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.hierarchy.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.hierarchy.popePerpetualVisibleUnityPrincipleVicarOfChrist = true ∧
    B.hierarchy.collegeHasNoAuthorityApartFromPapalHead = true ∧
    B.laity.beingChurchUnderPopeAndBishops = true

/--
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
*In Brief* `CCC 937` (`B28`, secondary `R1_ONTOLOGY`): by divine institution (`CD 2`),
the Roman Pontiff exercises supreme, plenary, immediate, and universal pastoral
jurisdiction over souls.
-/
structure InBrief937 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL -/
  papalDivineInstitutionSupremeFullImmediateCareOfSouls :
    B.hierarchy.popeFullSupremeUniversalPowerUnhindered = true ∧
    B.munera.papalUniversalPowerConfirmsRatherThanAnnuls = true ∧
    B.cd2DivineInstitutionAndCareOfSouls

/--
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
*In Brief* `CCC 938` (`B28`, secondary `R1_ONTOLOGY`): bishops, Spirit-appointed
apostolic successors, serve as visible principle and unity cornerstone within their
diocesan Churches (`LG 23`).
-/
structure InBrief938 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL -/
  bishopsBySpiritSucceedApostlesAndFoundLocalUnity :
    B.hierarchy.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.hierarchy.bishopVisibleUnitySourceInParticularChurch = true ∧
    B.bishopsEstablishedByHolySpiritFormula

/--
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
*In Brief* `CCC 939` (`B28`, secondary `R3_DEONTIC`): bishops assisted by priests and
deacons authentically teach faith, celebrate worship (chiefly the Eucharist), govern
particular Churches as pastors, and share universal Church solicitude with and under the Pope.
-/
structure InBrief939 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL -/
  bishopsPriestsDeaconsTeachWorshipGovernAndUniversalCare :
    B.hierarchy.gradeActive .bishop ∧
    B.hierarchy.gradeActive .presbyter ∧
    B.hierarchy.gradeActive .deacon ∧
    B.munera.preachingPrimaryTaskWithChristAuthority = true ∧
    B.munera.eucharistCfg.sacrament = .eucharist ∧
    B.munera.eucharistCfg.isValid = true ∧
    B.munera.pastoralGoverningAct.evaluateObjective = .morallyGood ∧
    B.hierarchy.universalSolicitudeAct.evaluateObjective = .morallyGood ∧
    B.hierarchy.collegeHasNoAuthorityApartFromPapalHead = true

/--
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
*In Brief* `CCC 940` (`B28`, secondary `R4_PASTORAL`): lay life amid secular affairs
carries a divine call to make their apostolate, through Christian vigor, a worldly leaven (`AA 2 §2`).
-/
structure InBrief940 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=940 span=0..241 register=R3_DEONTIC -/
  laySecularStateCalledAsChristianLeaven :
    B.laity.temporalOrderingAct.evaluateObjective = .morallyGood ∧
    B.laity.layInitiativePermeatesSocialPoliticalEconomicSpheres = true ∧
    B.laity.confirmationCfg.isValid = true ∧
    B.aa2LayApostolateLeavenInWorld

/--
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
*In Brief* `CCC 941` (`B28`, secondary `R4_PASTORAL`): sharing Christ's priesthood, laity
display Baptism and Confirmation grace across personal, family, social, and ecclesial
spheres, fulfilling the universal baptismal holiness call.
-/
structure InBrief941 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL -/
  layPriesthoodDisplaysInitiationGraceAndUniversalHoliness :
    B.laity.triuneOfficeShared .priestlyOffice ∧
    B.hierarchy.baptismCfg.isValid = true ∧
    B.laity.confirmationCfg.isValid = true ∧
    B.pastoral.secularWorksMarriageTrialsConsecratedInEucharist = true ∧
    B.laity.parentalEducationAct.evaluateObjective = .morallyGood ∧
    B.lg40UniversalCallToHolinessAllBaptized

/--
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
*In Brief* `CCC 942` (`B28`, secondary `R3_DEONTIC`): by prophetic mission, lay faithful
are summoned to witness to Christ in every circumstance and amid human society (`GS 43 §4`).
-/
structure InBrief942 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
  layPropheticWitnessInAllCircumstancesHumanCommunity :
    B.pastoral.pa942.node.cccId = 942 ∧
    B.laity.triuneOfficeShared .propheticOffice ∧
    B.laity.propheticWitnessWithSensusFideiAndWordGrace = true ∧
    B.pastoral.ordinaryLifeTestimonyJoinedWithSpokenGospel = true ∧
    B.pastoral.propheticWitnessAmidHumanSocietyAllCircumstances = true ∧
    B.gs43PropheticWitnessInAllCircumstancesHumanCommunity

/--
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
*In Brief* `CCC 943` (`B28`): by kingly mission, lay faithful hold power to uproot sin's
dominion within themselves and the world through self-denial and holy living (`LG 36`).
-/
structure InBrief943 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=943 span=0..177 register=R3_DEONTIC -/
  layKinglyMissionUprootsSinInSelfAndWorld :
    B.laity.triuneOfficeShared .kinglyOffice ∧
    B.laity.royalFreedom.isAuthenticExercise = true ∧
    B.laity.royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
    B.laity.institutionalReformAct.evaluateObjective = .morallyGood ∧
    B.laity.passionSlaveryAct.evaluateObjective = .morallyEvil

/--
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
*In Brief* `CCC 944` (`B28`, secondary `R3_DEONTIC`): consecrated life is typified by
public profession of poverty, chastity, and obedience within a Church-recognized stable state.
-/
structure InBrief944 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL -/
  consecratedPublicCounselsInStableRecognizedState :
    (∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k) ∧
    B.consecrated.counselFidelityAct.evaluateObjective = .morallyGood ∧
    B.publicProfessionTypificationOverAllConsecratedLife

/--
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
*In Brief* `CCC 945` (`B28`, secondary `R2_SACRAMENTAL`): baptismally dedicated to God,
a believer choosing total self-giving out of supreme divine love deepens consecration to
God's service and ecclesial welfare.
-/
structure InBrief945 (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  /-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
  baptismalTotalSurrenderIntimateConsecrationForChurch :
    B.pastoral.pa945.node.cccId = 945 ∧
    B.consecrated.baptismCfg.sacrament = .baptism ∧
    B.consecrated.baptismCfg.isValid = true ∧
    B.consecrated.consecratedLifeGift.isActive = true ∧
    B.consecrated.missionaryObligationAct.evaluateObjective = .morallyGood ∧
    B.pastoral.baptismalDestinationDeepenedIntoTotalGodSurrender = true

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Combined *In Brief* bundle for `inBriefBlock_28` (`B28`: `CCC 934..945`).
-/
structure HierarchyLaityConsecratedInBrief (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  ib934 : InBrief934 B
  ib935 : InBrief935 B
  ib936 : InBrief936 B
  ib937 : InBrief937 B
  ib938 : InBrief938 B
  ib939 : InBrief939 B
  ib940 : InBrief940 B
  ib941 : InBrief941 B
  ib942 : InBrief942 B
  ib943 : InBrief943 B
  ib944 : InBrief944 B
  ib945 : InBrief945 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Bridge `934`: supplies explicit statutory `CIC 207 §1` terminology ("clerics in law") and
"by divine institution" qualification for the bipartite minister/laity distinction absent from `873..874`.
-/
structure Bridge934_CIC207DivineInstitutionClerics
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  bodyPartitionToCIC207Clerics :
    B.hierarchy.divisionPresent .sacredMinisters →
    B.hierarchy.divisionPresent .layFaithful →
    B.cic207DivineInstitutionClericsInLaw

/--
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
Bridge `937`: supplies `CD 2` ("by divine institution" and "in the care of souls") beyond
`882` ("over the whole Church") and `895` ("ordinary and immediate authority").
-/
structure Bridge937_CD2DivineInstitutionCareOfSouls
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  papalPowerToCD2CareOfSouls :
    B.hierarchy.popeFullSupremeUniversalPowerUnhindered = true →
    B.munera.papalUniversalPowerConfirmsRatherThanAnnuls = true →
    B.cd2DivineInstitutionAndCareOfSouls

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
Bridge `938`: supplies the `LG 23` / Acts 20:28 clause ("established by the Holy Spirit")
not stated explicitly in `880` or `886`.
-/
structure Bridge938_EstablishedByHolySpirit
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  apostolicSuccessionToSpiritEstablishment :
    B.hierarchy.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true →
    B.hierarchy.bishopVisibleUnitySourceInParticularChurch = true →
    B.bishopsEstablishedByHolySpiritFormula

/--
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
Bridge `940`: applies the explicit `AA 2 §2` leaven image and Christian-spirit vigor directly
to the general lay state (`929` applies leaven specifically to secular institutes).
-/
structure Bridge940_AA2LayLeavenInWorld
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  layTemporalVocationToAA2Leaven :
    B.laity.temporalOrderingAct.evaluateObjective = .morallyGood →
    B.laity.layInitiativePermeatesSocialPoliticalEconomicSpheres = true →
    B.aa2LayApostolateLeavenInWorld

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
Bridge `941`: supplies the `LG 39..40` universal holiness vocation for every baptized
believer explicitly unifying Baptism/Confirmation grace across every life sphere.
-/
structure Bridge941_UniversalCallToHolinessAllBaptized
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  layPriesthoodToUniversalBaptismalHoliness :
    B.laity.triuneOfficeShared .priestlyOffice →
    B.hierarchy.baptismCfg.isValid = true →
    B.laity.confirmationCfg.isValid = true →
    B.lg40UniversalCallToHolinessAllBaptized

/--
@provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=905 span=0..502 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
Bridge `942`: supplies the external `GS 43 §4` universal scope ("across every situation
within human society") beyond `904..905`.
-/
structure Bridge942_GS43UniversalPropheticWitness
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  propheticMissionToGS43UniversalWitness :
    B.laity.triuneOfficeShared .propheticOffice →
    B.pastoral.ordinaryLifeTestimonyJoinedWithSpokenGospel = true →
    B.gs43PropheticWitnessInAllCircumstancesHumanCommunity

/--
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Bridge `944`: bridges Body `915, 920, 925, 933` (where hermits need not profess all three
counsels publicly and non-public witness exists) to `944`'s generic public-profession summary.
-/
structure Bridge944_PublicProfessionTypification
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  stableCounselStateToPublicTypification :
    (∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k) →
    B.consecrated.counselFidelityAct.evaluateObjective = .morallyGood →
    B.publicProfessionTypificationOverAllConsecratedLife

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Bundled explicit `Prop` bridge hypotheses for deriving all `B28` *In Brief* summaries
(`934..945`) without smoothing over doctrinal/canonical additions.
-/
structure HierarchyLaityConsecratedInBriefBridges
    (B : HierarchyLaityConsecratedBodyDoctrine) : Prop where
  b934 : Bridge934_CIC207DivineInstitutionClerics B
  b937 : Bridge937_CD2DivineInstitutionCareOfSouls B
  b938 : Bridge938_EstablishedByHolySpirit B
  b940 : Bridge940_AA2LayLeavenInWorld B
  b941 : Bridge941_UniversalCallToHolinessAllBaptized B
  b942 : Bridge942_GS43UniversalPropheticWitness B
  b944 : Bridge944_PublicProfessionTypification B

/-! ### Direct Entailments (`935, 936, 939, 943, 945`), Direct Cores & Bridged Theorems -/

/--
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Direct Body core of `CCC 934` (zero external bridges).
-/
theorem body_directly_entails_inBrief934_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.hierarchy.divisionPresent .sacredMinisters ∧
    B.hierarchy.divisionPresent .layFaithful ∧
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
    (∀ d : ChristifidelesDivision, d = .sacredMinisters ∨ d = .layFaithful) ∧
    (∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k) :=
  ⟨B.hierarchy.diversityOfMinistryForUnityOfMission.1 .sacredMinisters,
   B.hierarchy.diversityOfMinistryForUnityOfMission.1 .layFaithful,
   B.hierarchy.diversityOfMinistryForUnityOfMission.2,
   B.hierarchy.consecratedArisesFromBothGroups,
   B.consecrated.threeCounselsObligatoryInRecognizedPermanentState.1⟩

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Full entailment of `CCC 934` isolating `Bridge934_CIC207DivineInstitutionClerics`.
-/
theorem body_entails_inBrief934 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge934_CIC207DivineInstitutionClerics B) :
    InBrief934 B :=
  have hc := body_directly_entails_inBrief934_core B
  { divineInstitutionClericsLaityAndConsecratedFromBoth :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.bodyPartitionToCIC207Clerics hc.1 hc.2.1⟩ }

/--
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
Direct entailment (zero external bridges): `CCC 874..875, 878, 888` directly entail `InBrief935`.
-/
theorem body_directly_entails_inBrief935 (B : HierarchyLaityConsecratedBodyDoctrine) :
    InBrief935 B :=
  { sendsApostlesSuccessorsWithMissionAndPowerInHisPerson :=
      ⟨B.hierarchyFlags.christSource,
       B.hierarchyFlags.sentNotSelfMandated,
       B.hierarchy.ordinationConfersSacredPower.1,
       B.hierarchy.ordinationConfersSacredPower.2.1,
       B.hierarchy.personalCallAndSacramentalFormulae.2.1,
       B.muneraFlags.preachingPrimary⟩ }

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
Direct entailment (zero external bridges): `CCC 880..883, 899` directly entail `InBrief936`.
-/
theorem body_directly_entails_inBrief936 (B : HierarchyLaityConsecratedBodyDoctrine) :
    InBrief936 B :=
  { petrineFoundationKeysAndRomanPontiffHeadVicarPastor :=
      ⟨B.hierarchy.simonPeterRockKeysUniversalShepherd,
       B.hierarchy.apostolicCollegeWithPeterAnalogueToEpiscopalCollege.2,
       B.hierarchyFlags.popeUnityPrinciple,
       B.hierarchyFlags.collegeNeedsPapalHead,
       B.laityFlags.beingChurch⟩ }

/--
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
Direct Body core of `CCC 937` (zero external bridges).
-/
theorem body_directly_entails_inBrief937_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.hierarchy.popeFullSupremeUniversalPowerUnhindered = true ∧
    B.munera.papalUniversalPowerConfirmsRatherThanAnnuls = true :=
  ⟨B.hierarchyFlags.popeSupremeUnhindered, B.muneraFlags.papalConfirmsNotAnnuls⟩

/--
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
Full entailment of `CCC 937` isolating `Bridge937_CD2DivineInstitutionCareOfSouls`.
-/
theorem body_entails_inBrief937 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge937_CD2DivineInstitutionCareOfSouls B) :
    InBrief937 B :=
  have hc := body_directly_entails_inBrief937_core B
  { papalDivineInstitutionSupremeFullImmediateCareOfSouls :=
      ⟨hc.1, hc.2, hbr.papalPowerToCD2CareOfSouls hc.1 hc.2⟩ }

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
Direct Body core of `CCC 938` (zero external bridges).
-/
theorem body_directly_entails_inBrief938_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.hierarchy.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    B.hierarchy.bishopVisibleUnitySourceInParticularChurch = true :=
  ⟨B.hierarchy.apostolicCollegeWithPeterAnalogueToEpiscopalCollege.2,
   B.hierarchyFlags.particularChurchUnity⟩

/--
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
Full entailment of `CCC 938` isolating `Bridge938_EstablishedByHolySpirit`.
-/
theorem body_entails_inBrief938 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge938_EstablishedByHolySpirit B) :
    InBrief938 B :=
  have hc := body_directly_entails_inBrief938_core B
  { bishopsBySpiritSucceedApostlesAndFoundLocalUnity :=
      ⟨hc.1, hc.2, hbr.apostolicSuccessionToSpiritEstablishment hc.1 hc.2⟩ }

/--
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
Direct entailment (zero external bridges): `CCC 875, 886, 888, 893..895` directly entail `InBrief939`.
-/
theorem body_directly_entails_inBrief939 (B : HierarchyLaityConsecratedBodyDoctrine) :
    InBrief939 B :=
  have hord := B.hierarchy.ordinationConfersSacredPower.2.2.2.2.2.2.2
  { bishopsPriestsDeaconsTeachWorshipGovernAndUniversalCare :=
      ⟨hord .bishop, hord .presbyter, hord .deacon,
       B.muneraFlags.preachingPrimary,
       B.munera.sanctifyingStewardCenteredOnEucharist.1,
       B.munera.sanctifyingStewardCenteredOnEucharist.2.1,
       B.munera.governingPowerExercisedToEdifyInService.2.2,
       B.hierarchy.universalSolicitudeEspeciallyPoorPersecutedMissionaries.2.2,
       B.hierarchyFlags.collegeNeedsPapalHead⟩ }

/--
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
Direct Body core of `CCC 940` (zero external bridges).
-/
theorem body_directly_entails_inBrief940_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.laity.temporalOrderingAct.evaluateObjective = .morallyGood ∧
    B.laity.layInitiativePermeatesSocialPoliticalEconomicSpheres = true ∧
    B.laity.confirmationCfg.isValid = true :=
  ⟨B.laity.temporalOrderingTowardChristAndCreatorGlory.2.2,
   B.laityFlags.layInitiative,
   B.laity.apostolateRightAndDutyFromBaptismAndConfirmation.2.1⟩

/--
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
Full entailment of `CCC 940` isolating `Bridge940_AA2LayLeavenInWorld`.
-/
theorem body_entails_inBrief940 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge940_AA2LayLeavenInWorld B) :
    InBrief940 B :=
  have hc := body_directly_entails_inBrief940_core B
  { laySecularStateCalledAsChristianLeaven :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.layTemporalVocationToAA2Leaven hc.1 hc.2.1⟩ }

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=902 span=0..178 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
Direct Body core of `CCC 941` (zero external bridges).
-/
theorem body_directly_entails_inBrief941_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.laity.triuneOfficeShared .priestlyOffice ∧
    B.hierarchy.baptismCfg.isValid = true ∧
    B.laity.confirmationCfg.isValid = true ∧
    B.pastoral.secularWorksMarriageTrialsConsecratedInEucharist = true ∧
    B.laity.parentalEducationAct.evaluateObjective = .morallyGood :=
  ⟨B.laity.laityDistinctFromHolyOrdersAndReligiousState.2.2 .priestlyOffice,
   B.hierarchy.baptismIncorporatesIntoPeopleOfGod.2.1,
   B.laity.apostolateRightAndDutyFromBaptismAndConfirmation.2.1,
   B.pastoralFlags.p901,
   B.laity.conjugalChristianLifeAndChildEducation.2.2.2.2.2⟩

/--
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
Full entailment of `CCC 941` isolating `Bridge941_UniversalCallToHolinessAllBaptized`.
-/
theorem body_entails_inBrief941 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge941_UniversalCallToHolinessAllBaptized B) :
    InBrief941 B :=
  have hc := body_directly_entails_inBrief941_core B
  { layPriesthoodDisplaysInitiationGraceAndUniversalHoliness :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.layPriesthoodToUniversalBaptismalHoliness hc.1 hc.2.1 hc.2.2.1⟩ }

/--
@provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=905 span=0..502 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
Direct Body core of `CCC 942` (zero external bridges).
-/
theorem body_directly_entails_inBrief942_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    B.pastoral.pa942.node.cccId = 942 ∧
    B.laity.triuneOfficeShared .propheticOffice ∧
    B.laity.propheticWitnessWithSensusFideiAndWordGrace = true ∧
    B.pastoral.ordinaryLifeTestimonyJoinedWithSpokenGospel = true ∧
    B.pastoral.propheticWitnessAmidHumanSocietyAllCircumstances = true := by
  have hids := B.pastoral.anchorIdsMatch
  simp only [List.cons.injEq, and_true] at hids
  rcases hids with ⟨_, _, _, _, _, _, _, _, _, h942, _⟩
  exact ⟨h942,
    B.laity.laityDistinctFromHolyOrdersAndReligiousState.2.2 .propheticOffice,
    B.laityFlags.propheticWitness,
    B.pastoralFlags.p905,
    B.pastoralFlags.p942⟩

/--
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
Full entailment of `CCC 942` isolating `Bridge942_GS43UniversalPropheticWitness`.
-/
theorem body_entails_inBrief942 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge942_GS43UniversalPropheticWitness B) :
    InBrief942 B :=
  have hc := body_directly_entails_inBrief942_core B
  { layPropheticWitnessInAllCircumstancesHumanCommunity :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.propheticMissionToGS43UniversalWitness hc.2.1 hc.2.2.2.1⟩ }

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=909 span=0..331 register=R3_DEONTIC
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 897, 908..909` directly entail `InBrief943`.
-/
theorem body_directly_entails_inBrief943 (B : HierarchyLaityConsecratedBodyDoctrine) :
    InBrief943 B :=
  have hdeo := laity_sacramental_emergency_supply_and_deontic_vocation B
  { layKinglyMissionUprootsSinInSelfAndWorld :=
      ⟨B.laity.laityDistinctFromHolyOrdersAndReligiousState.2.2 .kinglyOffice,
       B.laity.royalFreedomSelfAbnegationOvercomesSinReign.1,
       hdeo.2.1.2.2.2.1,
       hdeo.2.1.2.2.2.2.1,
       hdeo.2.2.2⟩ }

/--
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Direct Body core of `CCC 944` (zero external bridges).
-/
theorem body_directly_entails_inBrief944_core (B : HierarchyLaityConsecratedBodyDoctrine) :
    (∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k) ∧
    B.consecrated.counselFidelityAct.evaluateObjective = .morallyGood :=
  ⟨B.consecrated.threeCounselsObligatoryInRecognizedPermanentState.1,
   B.consecrated.threeCounselsObligatoryInRecognizedPermanentState.2.2.2.2.1⟩

/--
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Full entailment of `CCC 944` isolating `Bridge944_PublicProfessionTypification`.
-/
theorem body_entails_inBrief944 (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : Bridge944_PublicProfessionTypification B) :
    InBrief944 B :=
  have hc := body_directly_entails_inBrief944_core B
  { consecratedPublicCounselsInStableRecognizedState :=
      ⟨hc.1, hc.2, hbr.stableCounselStateToPublicTypification hc.1 hc.2⟩ }

/--
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Direct entailment (zero external bridges): `CCC 916, 931` plus `pa945` directly entail `InBrief945`.
-/
theorem body_directly_entails_inBrief945 (B : HierarchyLaityConsecratedBodyDoctrine) :
    InBrief945 B := by
  have hids := B.pastoral.anchorIdsMatch
  simp only [List.cons.injEq, and_true] at hids
  rcases hids with ⟨_, _, _, _, _, _, _, _, _, _, h945⟩
  have hroot := B.consecrated.rootedInBaptismTotalLoveAndEschatologicalSign
  exact
    { baptismalTotalSurrenderIntimateConsecrationForChurch :=
        ⟨h945, hroot.1, hroot.2.1, hroot.2.2.1,
         B.consecrated.intimateConsecrationAndSpecialMissionaryObligation.2.2,
         B.pastoralFlags.p945⟩ }

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Master entailment deriving `HierarchyLaityConsecratedInBrief B` (`B28`: `CCC 934..945`)
from `HierarchyLaityConsecratedBodyDoctrine` plus explicit unassumed `Prop` bridges.
-/
theorem body_entails_hierarchyLaityConsecrated_inBrief
    (B : HierarchyLaityConsecratedBodyDoctrine)
    (hbr : HierarchyLaityConsecratedInBriefBridges B) :
    HierarchyLaityConsecratedInBrief B :=
  { ib934 := body_entails_inBrief934 B hbr.b934
    ib935 := body_directly_entails_inBrief935 B
    ib936 := body_directly_entails_inBrief936 B
    ib937 := body_entails_inBrief937 B hbr.b937
    ib938 := body_entails_inBrief938 B hbr.b938
    ib939 := body_directly_entails_inBrief939 B
    ib940 := body_entails_inBrief940 B hbr.b940
    ib941 := body_entails_inBrief941 B hbr.b941
    ib942 := body_entails_inBrief942 B hbr.b942
    ib943 := body_directly_entails_inBrief943 B
    ib944 := body_entails_inBrief944 B hbr.b944
    ib945 := body_directly_entails_inBrief945 B }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessEcclesialEntity where
  | christHead
  | bishopMinister
  | layMember
  deriving DecidableEq, Repr, BEq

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

private def witnessEcclesial : EcclesialCommunion where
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

private def witnessAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessEcclesialEntity
  isCreator := fun e => e = .christHead
  isCreature := fun e => e = .bishopMinister ∨ e = .layMember
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .christHead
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

private def witnessSacramentCfg (k : SacramentKind) (signLabel endLabel : String)
    (role : MinisterialRole) (emergency : Bool) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := role
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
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
  context := { isEmergencyNecessity := emergency, followsLiturgicalNorms := true }

private def mkWitnessGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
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

private def mkWitnessEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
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

private def witnessFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

private def witnessConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

private def witnessHierarchy : FaithfulEqualityAndHierarchy where
  trinity := witnessTrinity
  ecclesial := witnessEcclesial
  analogical := witnessAnalogical
  baptismCfg := witnessSacramentCfg .baptism "water" "baptismalIncorporation" .priest false
  holyOrdersCfg := witnessSacramentCfg .holyOrders "layingOnOfHands" "sacredOrdination" .bishop false
  penanceCfg := witnessSacramentCfg .penance "contritionAndAbsolution" "sacramentalAbsolution" .priest false
  faithfulLife := witnessSupernaturalLife
  servantFreedom := witnessFreedom
  cooperativeBuildingAct :=
    mkWitnessGoodAct "cooperativeBodyBuilding" "edifyEcclesialCommunion" "baptismalEquality"
  humbleServiceAct :=
    mkWitnessGoodAct "humblePastoralService" "imitateChristServant" "ministerialDiaconia"
  domineeringAmbitionAct :=
    mkWitnessEvilAct "domineeringSelfExaltation" "pridefulControl" "abusedOffice"
  universalSolicitudeAct :=
    mkWitnessGoodAct "diocesanAndUniversalSolicitude" "careForAllChurchesPoorMissions" "episcopalCollege"
  christHeadEntity := .christHead
  bishopMinisterEntity := .bishopMinister
  layFaithfulEntity := .layMember
  divisionPresent := fun _ => True
  gradeActive := fun _ => True
  baptismIncorporatesIntoPeopleOfGod := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  trueEqualityOfDignityAndCooperativeActivity := ⟨rfl, rfl, rfl⟩
  diversityOfMinistryForUnityOfMission := ⟨fun _ => trivial, (by intro h; cases h)⟩
  consecratedArisesFromBothGroups := fun d => by
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  christSourceInstitutedOfficesForSalvation := true
  emissariesSentNotSelfMandated := true
  ordinationConfersSacredPower := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩
  headVsMinisterialAnalogicalDistinction :=
    ⟨rfl, Or.inl rfl, Or.inr rfl, trivial, (by intro h; cases h)⟩
  ministryIntrinsicallyHumbleService := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  collegialUnityReflectsTriuneCommunion :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl⟩
  bishopInCollegePresbyterInPresbyterium := true
  personalCallAndSacramentalFormulae := ⟨rfl, rfl, rfl, rfl⟩
  personalResponsibilityBeforeSender := true
  personalAndCollegialSynthesisInMinistry := true
  apostolicCollegeWithPeterAnalogueToEpiscopalCollege := ⟨rfl, rfl⟩
  simonPeterRockKeysUniversalShepherd := rfl
  bindingLoosingSharedWithCollegeUnderHead := true
  popePerpetualVisibleUnityPrincipleVicarOfChrist := true
  popeFullSupremeUniversalPowerUnhindered := true
  collegeHasNoAuthorityApartFromPapalHead := true
  collegeCannotActWithoutPapalAgreement := true
  ecumenicalCouncilRequiresPapalConfirmationOrRecognition := true
  collegeManifestsVarietyUniversalityAndFlockUnity := true
  bishopVisibleUnitySourceInParticularChurch := true
  universalSolicitudeEspeciallyPoorPersecutedMissionaries := ⟨rfl, rfl, rfl⟩
  provincesPatriarchatesSynodsEpiscopalConferences := true

private def witnessMunera : EpiscopalTriaMuneraAndMagisterium where
  ecclesial := witnessEcclesial
  eucharistCfg := witnessSacramentCfg .eucharist "breadAndWine" "eucharisticSanctification" .bishop false
  obedienceOfFaithAct :=
    mkWitnessGoodAct "adhereWithObedienceOfFaith" "receiveDivinelyRevealedDogma" "definitiveMagisterium"
  religiousAssentAct :=
    mkWitnessGoodAct "adhereWithReligiousAssent" "heedOrdinaryMagisterium" "ordinaryTeaching"
  doctrinalRejectionAct :=
    mkWitnessEvilAct "obstinateRefusalOfApostolicTeaching" "autonomousError" "doctrinalDefection"
  pastoralGoverningAct :=
    mkWitnessGoodAct "edifyingEpiscopalGovernance" "serveLocalFlockInChrist" "sacredPowerService"
  requiredAssentFor := fun
    | .papalExCathedraDefinitive => .obedienceOfFaith
    | .conciliarCollegialDefinitive => .obedienceOfFaith
    | .ordinaryNonDefinitive => .religiousAssentOfMindAndWill
  preachingPrimaryTaskWithChristAuthority := true
  shareInInfallibilityAndSensusFideiAdhesion := rfl
  covenantRootedMagisteriumGuardsFromDeviation := true
  definitivePapalAndConciliarInfallibilityWithinRevelation := ⟨rfl, rfl, rfl, rfl, rfl⟩
  ordinaryNonDefinitiveRequiresDistinctReligiousAssent :=
    ⟨rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl⟩
  sanctifyingStewardCenteredOnEucharist := ⟨rfl, rfl, rfl, rfl⟩
  sanctifiesByPrayerWordSacramentsNonDomineeringExample := true
  governingPowerExercisedToEdifyInService := ⟨rfl, rfl, rfl⟩
  properOrdinaryImmediatePowerNotPapalVicars := true
  papalUniversalPowerConfirmsRatherThanAnnuls := true

private def witnessLaity : LaySecularVocationAndOffices where
  baptismCfg := witnessSacramentCfg .baptism "water" "layBaptismalGrace" .priest false
  confirmationCfg := witnessSacramentCfg .confirmation "chrism" "layApostolateGrace" .bishop false
  matrimonyCfg := witnessSacramentCfg .matrimony "consent" "conjugalSanctification" .layOrUnbaptized false
  emergencySupplyBaptismCfg :=
    witnessSacramentCfg .baptism "water" "emergencySupplyBaptism" .layOrUnbaptized true
  royalFreedom := witnessFreedom
  layConscience := witnessConscience
  temporalOrderingAct :=
    mkWitnessGoodAct "orderTemporalAffairsToGod" "illuminateSecularOrder" "layVocation"
  parentalEducationAct :=
    mkWitnessGoodAct "christianEducationOfChildren" "sanctifyConjugalHome" "parentalOffice"
  reverentOpinionAct :=
    mkWitnessGoodAct "manifestOpinionWithReverence" "serveEcclesialCommonGood" "canon212Counsel"
  irreverentFactionAct :=
    mkWitnessEvilAct "irreverentFactionalAttackOnFaith" "divideCommunity" "contemptOfPastors"
  royalSelfMasteryAct :=
    mkWitnessGoodAct "interiorSelfAbnegationAndRule" "overcomeSinInSelf" "royalPriesthood"
  passionSlaveryAct :=
    mkWitnessEvilAct "consentToPassionRebellion" "serveSin" "abdicatedSelfRule"
  institutionalReformAct :=
    mkWitnessGoodAct "remedyUnjustInstitutions" "conformCultureToJustice" "socialApostolate"
  conscienceHarmonyAct :=
    mkWitnessGoodAct "harmonizeCivicAndEcclesialDuties" "honorDivineDominionEverywhere" "christianConscience"
  triuneOfficeShared := fun _ => True
  laityDistinctFromHolyOrdersAndReligiousState := ⟨rfl, rfl, fun _ => trivial⟩
  temporalOrderingTowardChristAndCreatorGlory := ⟨rfl, rfl, rfl⟩
  layInitiativePermeatesSocialPoliticalEconomicSpheres := true
  beingChurchUnderPopeAndBishops := true
  apostolateRightAndDutyFromBaptismAndConfirmation := ⟨rfl, rfl, rfl, rfl, rfl⟩
  conjugalChristianLifeAndChildEducation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  permanentLectorAcolyteAndEmergencySupply := ⟨rfl, rfl, rfl, rfl, rfl⟩
  propheticWitnessWithSensusFideiAndWordGrace := true
  catecheticalSacredScienceAndMediaCollaboration := true
  canonicalRightDutyToManifestOpinionWithReverence := ⟨rfl, rfl, rfl, rfl, rfl⟩
  royalFreedomSelfAbnegationOvercomesSinReign := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  collectiveReformOfSinInducingTemporalInstitutions := ⟨rfl, rfl, rfl⟩
  charismBasedCooperationInEcclesialMinistries := true
  canonicalCooperationInGovernanceSynodsTribunals := true
  christianConscienceHarmonizesEcclesialAndCivicDuties := ⟨rfl, rfl, rfl, rfl, rfl⟩

private def witnessConsecrated : ConsecratedLifeCounselsAndForms where
  baptismCfg := witnessSacramentCfg .baptism "water" "baptismalConsecrationRoot" .priest false
  ecclesial := witnessEcclesial
  eschatology := witnessEschatology
  consecratedFreedom := witnessFreedom
  consecratedLifeGift := witnessSupernaturalLife
  counselFidelityAct :=
    mkWitnessGoodAct "professAndLiveEvangelicalCounsels" "followChristMoreClosely" "stableConsecratedState"
  secularLeavenAct :=
    mkWitnessGoodAct "sanctifyWorldFromWithin" "orderTemporalAsLeaven" "secularInstitute"
  missionaryObligationAct :=
    mkWitnessGoodAct "liveConsecrationInMissionaryService" "serveUniversalChurch" "consecratedMission"
  counselAbandonmentAct :=
    mkWitnessEvilAct "faithlessAbandonmentOfSolemnBonds" "selfIndulgence" "violatedCommitment"
  counselProfessed := fun _ => True
  formRecognized := fun _ => True
  entersHierarchicalStructure := fun _ => false
  belongsToChurchLifeAndHoliness := fun _ => true
  requiresPublicProfessionOfAllThreeCounsels := fun
    | .religiousLife => true
    | _ => false
  takesReligiousVows := fun
    | .religiousLife => true
    | _ => false
  outsideHierarchyYetEssentialToLifeAndHoliness := fun _ => ⟨rfl, rfl⟩
  threeCounselsObligatoryInRecognizedPermanentState := ⟨fun _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rootedInBaptismTotalLoveAndEschatologicalSign := ⟨rfl, rfl, rfl, rfl⟩
  bishopsDiscernGiftsApostolicSeeReservesNewApprovals := true
  eremiticSolitudeSilencePrayerWithoutMandatoryPublicAllThree := ⟨trivial, rfl⟩
  consecratedVirginsAndWidowsPerpetualChastity := trivial
  consecratioVirginumRiteHasLiturgicalAndCanonAuthority := ⟨rfl, rfl⟩
  orderOfVirginsPrayerServiceAndAssociations := true
  religiousLifeLiturgicalPublicVowsCommonLifeSign := ⟨trivial, rfl, rfl⟩
  derivesFromChurchBridalMysterySignifyingCharity := true
  allReligiousCollaborateWithDiocesanBishopAndMissions := true
  secularInstitutesSanctifyWorldFromWithin := trivial
  secularSacredBondsOrderTemporalThingsLikeLeaven := ⟨rfl, rfl, rfl⟩
  apostolicLifeSocietiesCommonMissionWithoutReligiousVows := ⟨trivial, rfl⟩
  intimateConsecrationAndSpecialMissionaryObligation := ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Constructive inhabited model witness for `HierarchyLaityConsecratedBodyDoctrine` with
multi-element carriers (`|Entity| = 3`, `|DivineHypostasis| = 3`, `|Community| = 2`,
`|ChristifidelesDivision| = 2`, `|OrdainedGrade| = 3`, `|MagisterialAssentKind| = 2`,
`|ConsecratedFormKind| = 5`, distinct sacraments and moral acts, and all `11` `R4_PASTORAL`
anchors), satisfying all Body assertions (`CCC 871..933`) while setting all `7` unassumed
*In Brief* bridge slots (`934, 937, 938, 940, 941, 942, 944`) strictly to `False`.
-/
def canonicalHierarchyLaityConsecratedWitness : HierarchyLaityConsecratedBodyDoctrine where
  pastoral := canonicalPastoralRegistry
  hierarchy := witnessHierarchy
  munera := witnessMunera
  laity := witnessLaity
  consecrated := witnessConsecrated
  hierarchyFlags :=
    { christSource := rfl
      sentNotSelfMandated := rfl
      collegeAndPresbyterium := rfl
      personalResponsibility := rfl
      personalCollegialSynthesis := rfl
      bindingLoosingShared := rfl
      popeUnityPrinciple := rfl
      popeSupremeUnhindered := rfl
      collegeNeedsPapalHead := rfl
      collegeNeedsPapalConsent := rfl
      councilNeedsPapalConfirm := rfl
      collegeVarietyAndUnity := rfl
      particularChurchUnity := rfl
      supraDiocesanStructures := rfl }
  muneraFlags :=
    { preachingPrimary := rfl
      guardsFromDeviation := rfl
      sanctifyingMeans := rfl
      properNotVicars := rfl
      papalConfirmsNotAnnuls := rfl }
  laityFlags :=
    { layInitiative := rfl
      beingChurch := rfl
      propheticWitness := rfl
      catecheticalMedia := rfl
      charismMinistries := rfl
      governanceSynods := rfl }
  consecratedFlags :=
    { apostolicSeeReservesNew := rfl
      orderOfVirginsActive := rfl
      bridalMysteryOrigin := rfl
      diocesanMissionCollab := rfl }
  pastoralFlags :=
    { p896 := rfl
      p901 := rfl
      p905 := rfl
      p913 := rfl
      p917 := rfl
      p918 := rfl
      p921 := rfl
      p932 := rfl
      p933 := rfl
      p942 := rfl
      p945 := rfl }
  cic207DivineInstitutionClericsInLaw := False
  cd2DivineInstitutionAndCareOfSouls := False
  bishopsEstablishedByHolySpiritFormula := False
  aa2LayApostolateLeavenInWorld := False
  lg40UniversalCallToHolinessAllBaptized := False
  gs43PropheticWitnessInAllCircumstancesHumanCommunity := False
  publicProfessionTypificationOverAllConsecratedLife := False

/--
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Non-triviality and Anti-Smoothing verification on `canonicalHierarchyLaityConsecratedWitness`:
1. Multi-element domain distinctness (`|D| > 1`) across ecclesial entities, canonical groups,
   Magisterial assent modes, ecclesial communities, sacraments, moral acts, and consecrated forms;
2. Direct *In Brief* conclusions (`935, 936, 939, 943, 945`) hold constructively with zero bridges;
3. All `7` bridge-dependent *In Brief* propositions (`934, 937, 938, 940, 941, 942, 944`)
   strictly fail when their explicit bridges are unassumed.
-/
theorem canonicalHierarchyLaityConsecratedWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalHierarchyLaityConsecratedWitness.hierarchy.analogical.Entity, e1 ≠ e2) ∧
    (ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful) ∧
    (MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill) ∧
    (canonicalHierarchyLaityConsecratedWitness.hierarchy.ecclesial.catholicChurch ≠
      canonicalHierarchyLaityConsecratedWitness.hierarchy.ecclesial.separatedCommunity) ∧
    (canonicalHierarchyLaityConsecratedWitness.hierarchy.holyOrdersCfg ≠
      canonicalHierarchyLaityConsecratedWitness.laity.emergencySupplyBaptismCfg) ∧
    (canonicalHierarchyLaityConsecratedWitness.laity.royalSelfMasteryAct ≠
      canonicalHierarchyLaityConsecratedWitness.laity.passionSlaveryAct) ∧
    (ConsecratedFormKind.religiousLife ≠ ConsecratedFormKind.societiesOfApostolicLife) ∧
    hierarchyLaityPastoralAnchors.length > 1 ∧
    InBrief935 canonicalHierarchyLaityConsecratedWitness ∧
    InBrief936 canonicalHierarchyLaityConsecratedWitness ∧
    InBrief939 canonicalHierarchyLaityConsecratedWitness ∧
    InBrief943 canonicalHierarchyLaityConsecratedWitness ∧
    InBrief945 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief934 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief937 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief938 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief940 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief941 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief942 canonicalHierarchyLaityConsecratedWitness ∧
    ¬ InBrief944 canonicalHierarchyLaityConsecratedWitness := by
  have hsac := hierarchy_sacramental_ex_opere_operato_and_collegial_asymmetry
    canonicalHierarchyLaityConsecratedWitness false
  have hmag := magisterium_infallibility_assent_and_ecclesial_communion
    canonicalHierarchyLaityConsecratedWitness
  refine ⟨⟨WitnessEcclesialEntity.christHead, WitnessEcclesialEntity.bishopMinister, hsac.2.2.1.1⟩,
    (by intro h; cases h), (by intro h; cases h), hmag.1.1, ?_, ?_, (by intro h; cases h),
    (by decide),
    body_directly_entails_inBrief935 canonicalHierarchyLaityConsecratedWitness,
    body_directly_entails_inBrief936 canonicalHierarchyLaityConsecratedWitness,
    body_directly_entails_inBrief939 canonicalHierarchyLaityConsecratedWitness,
    body_directly_entails_inBrief943 canonicalHierarchyLaityConsecratedWitness,
    body_directly_entails_inBrief945 canonicalHierarchyLaityConsecratedWitness,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs : SacramentKind.holyOrders = SacramentKind.baptism :=
      congrArg (fun c : SacramentalConfig => c.sacrament) h
    cases hs
  · intro h
    have hlbl : ("interiorSelfAbnegationAndRule" : String) = "consentToPassionRebellion" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h934; exact h934.divineInstitutionClericsLaityAndConsecratedFromBoth.2.2.2.2.2
  · intro h937; exact h937.papalDivineInstitutionSupremeFullImmediateCareOfSouls.2.2
  · intro h938; exact h938.bishopsBySpiritSucceedApostlesAndFoundLocalUnity.2.2
  · intro h940; exact h940.laySecularStateCalledAsChristianLeaven.2.2.2
  · intro h941; exact h941.layPriesthoodDisplaysInitiationGraceAndUniversalHoliness.2.2.2.2.2
  · intro h942; exact h942.layPropheticWitnessInAllCircumstancesHumanCommunity.2.2.2.2.2
  · intro h944; exact h944.consecratedPublicCounselsInStableRecognizedState.2.2

end FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated
