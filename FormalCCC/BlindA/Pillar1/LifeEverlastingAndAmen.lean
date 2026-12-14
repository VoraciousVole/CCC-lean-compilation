import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_32_LifeEverlastingAndAmen`
(`CCC 1020..1065`):
- Tier 2 cluster (`46/46` paragraphs covering BOTH `inBriefBlock_33` / `B33`
  [`bodyIds = 1020..1050`, `inBriefIds = 1051..1060`] AND the concluding Creedal
  *Amen* section [`1061..1065`]):
  - Primary registers: `33 R1_ONTOLOGY`, `3 R2_SACRAMENTAL` (`1020, 1032, 1055`),
    `3 R3_DEONTIC` (`1036, 1041, 1049`), `7 R4_PASTORAL` (`1027, 1058, 1061, 1062,
    1063, 1064, 1065`);
  - Secondary registers: `9 R1_ONTOLOGY` (`1027, 1032, 1036, 1049, 1055, 1058, 1062,
    1063, 1065`), `2 R2_SACRAMENTAL` (`1037, 1065`), `7 R3_DEONTIC` (`1022, 1033,
    1038, 1039, 1050, 1059, 1064`), `3 R4_PASTORAL` (`1020, 1032, 1041`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `7` primary `R4_PASTORAL` paragraphs
  (`1027, 1058, 1061..1065`) with explicit exhaustion proof over
  `lifeEverlastingAndAmenNodes`.
- Substantive formalization of all `46/46` paragraphs via `Kernel.CreedExt`
  (`EschatologicalJudgment`, `ParticularOutcome`, `FinalEschatologicalState`,
  `EcclesialCommunion`), `Kernel.Ontology` (`TrinitarianOntology`,
  `AnalogicalPredicationSystem`), `Kernel.Core` (`SupernaturalLife`, `HumanFreedom`),
  `Kernel.Sacramental` (Viaticum/Penance/Anointing at death, Eucharistic suffrages for
  the dead, Eucharistic mercy plea, and concluding Great Doxology), and `Kernel.Deontic`
  (`MoralAct`):
  1. Deathbed sacramental viaticum, immediate particular judgment, and beatific vision
     of heaven (`1020..1029`);
  2. Purgatory purification distinct from hell and Eucharistic suffrages for the dead,
     hell as free self-exclusion with zero divine predestination to damnation, and
     universal Last Judgment revealing all works and cosmic providence (`1030..1041`);
  3. New Heaven and New Earth renewal, earthly-progress distinction, cosmic liberation,
     and the fivefold concluding Creedal *Amen* (`1042..1050, 1061..1065`).
- *In Brief* entailments (`B33: 1051..1060`): direct zero-bridge entailments for `1054`,
  `1057`, and `1060`, paired with direct Body cores and explicit unassumed `Prop` bridges
  (`Bridge1051`, `Bridge1052`, `Bridge1053`, `Bridge1055`, `Bridge1056`, `Bridge1058`,
  `Bridge1059`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 46 Structural Nodes & Register Checks (`CCC 1020..1065`) -/

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
Cluster descriptor for `P1_32_LifeEverlastingAndAmen` (`CCC 1020..1065`, Tier 2).
-/
def clusterRef_P1_32 : ClusterRef :=
  { clusterId := "P1_32_LifeEverlastingAndAmen"
    pillar := 1
    startId := 1020
    endId := 1065
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen20 : p1Chunk20.length = 50 := p1Chunk20_len
private theorem hLen21 : p1Chunk21.length = 15 := p1Chunk21_len

private theorem mem_chunk20_valid {idx : Nat} (h : idx < p1Chunk20.length) :
    nodeValid (p1Chunk20[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk20_valid _ (List.getElem_mem h)

private theorem mem_chunk21_valid {idx : Nat} (h : idx < p1Chunk21.length) :
    nodeValid (p1Chunk21[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk21_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL -/
def node1020 : ParagraphNode := p1Chunk20[19]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1021 span=0..583 register=R1_ONTOLOGY -/
def node1021 : ParagraphNode := p1Chunk20[20]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY -/
def node1022 : ParagraphNode := p1Chunk20[21]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY -/
def node1023 : ParagraphNode := p1Chunk20[22]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY -/
def node1024 : ParagraphNode := p1Chunk20[23]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY -/
def node1025 : ParagraphNode := p1Chunk20[24]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY -/
def node1026 : ParagraphNode := p1Chunk20[25]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
def node1027 : ParagraphNode := p1Chunk20[26]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY -/
def node1028 : ParagraphNode := p1Chunk20[27]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY -/
def node1029 : ParagraphNode := p1Chunk20[28]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY -/
def node1030 : ParagraphNode := p1Chunk20[29]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1031 span=0..712 register=R1_ONTOLOGY -/
def node1031 : ParagraphNode := p1Chunk20[30]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL -/
def node1032 : ParagraphNode := p1Chunk20[31]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY -/
def node1033 : ParagraphNode := p1Chunk20[32]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY -/
def node1034 : ParagraphNode := p1Chunk20[33]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY -/
def node1035 : ParagraphNode := p1Chunk20[34]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1036 span=0..908 register=R3_DEONTIC -/
def node1036 : ParagraphNode := p1Chunk20[35]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY -/
def node1037 : ParagraphNode := p1Chunk20[36]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY -/
def node1038 : ParagraphNode := p1Chunk20[37]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY -/
def node1039 : ParagraphNode := p1Chunk20[38]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1040 span=0..582 register=R1_ONTOLOGY -/
def node1040 : ParagraphNode := p1Chunk20[39]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1041 span=0..375 register=R3_DEONTIC -/
def node1041 : ParagraphNode := p1Chunk20[40]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY -/
def node1042 : ParagraphNode := p1Chunk20[41]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1043 span=0..268 register=R1_ONTOLOGY -/
def node1043 : ParagraphNode := p1Chunk20[42]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY -/
def node1044 : ParagraphNode := p1Chunk20[43]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY -/
def node1045 : ParagraphNode := p1Chunk20[44]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1046 span=0..505 register=R1_ONTOLOGY -/
def node1046 : ParagraphNode := p1Chunk20[45]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY -/
def node1047 : ParagraphNode := p1Chunk20[46]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1048 span=0..385 register=R1_ONTOLOGY -/
def node1048 : ParagraphNode := p1Chunk20[47]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1049 span=0..468 register=R3_DEONTIC -/
def node1049 : ParagraphNode := p1Chunk20[48]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY -/
def node1050 : ParagraphNode := p1Chunk20[49]'(by rw [hLen20]; omega)
/-- @provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY -/
def node1051 : ParagraphNode := p1Chunk21[0]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY -/
def node1052 : ParagraphNode := p1Chunk21[1]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY -/
def node1053 : ParagraphNode := p1Chunk21[2]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY -/
def node1054 : ParagraphNode := p1Chunk21[3]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL -/
def node1055 : ParagraphNode := p1Chunk21[4]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY -/
def node1056 : ParagraphNode := p1Chunk21[5]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY -/
def node1057 : ParagraphNode := p1Chunk21[6]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def node1058 : ParagraphNode := p1Chunk21[7]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY -/
def node1059 : ParagraphNode := p1Chunk21[8]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY -/
def node1060 : ParagraphNode := p1Chunk21[9]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
def node1061 : ParagraphNode := p1Chunk21[10]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
def node1062 : ParagraphNode := p1Chunk21[11]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
def node1063 : ParagraphNode := p1Chunk21[12]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
def node1064 : ParagraphNode := p1Chunk21[13]'(by rw [hLen21]; omega)
/-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
def node1065 : ParagraphNode := p1Chunk21[14]'(by rw [hLen21]; omega)

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_33` (`B33`) Body nodes (`CCC 1020..1050`, `31` nodes).
-/
def b33BodyNodes : List ParagraphNode :=
  [node1020, node1021, node1022, node1023, node1024, node1025, node1026, node1027,
   node1028, node1029, node1030, node1031, node1032, node1033, node1034, node1035,
   node1036, node1037, node1038, node1039, node1040, node1041, node1042, node1043,
   node1044, node1045, node1046, node1047, node1048, node1049, node1050]

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_33` (`B33`) *In Brief* nodes (`CCC 1051..1060`, `10` nodes).
-/
def b33InBriefNodes : List ParagraphNode :=
  [node1051, node1052, node1053, node1054, node1055,
   node1056, node1057, node1058, node1059, node1060]

/--
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Ordered sequence of concluding Creedal *Amen* nodes (`CCC 1061..1065`, `5` nodes).
-/
def creedalAmenNodes : List ParagraphNode :=
  [node1061, node1062, node1063, node1064, node1065]

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Complete ordered list of all `46` structural nodes (`CCC 1020..1065`) in
`P1_32_LifeEverlastingAndAmen`.
-/
def lifeEverlastingAndAmenNodes : List ParagraphNode :=
  b33BodyNodes ++ b33InBriefNodes ++ creedalAmenNodes

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1041 span=0..375 register=R3_DEONTIC
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Verification of `clusterRef_P1_32`, `inBriefBlock_33` (`B33`), concluding Creedal *Amen*
(`1061..1065`), and all `46` valid nodes with exact primary (`33 R1`, `3 R2`, `3 R3`, `7 R4`)
and secondary (`9 R1`, `2 R2`, `7 R3`, `3 R4`) register counts.
-/
theorem clusterAndBlock_B33_and_Amen_consistent :
    clusterRef_P1_32.isValid = true ∧
    blockValid inBriefBlock_33 = true ∧
    lifeEverlastingAndAmenNodes.length = 46 ∧
    b33BodyNodes.map (·.cccId) = inBriefBlock_33.bodyIds ∧
    b33InBriefNodes.map (·.cccId) = inBriefBlock_33.inBriefIds ∧
    creedalAmenNodes.map (·.cccId) = [1061, 1062, 1063, 1064, 1065] ∧
    creedalAmenNodes.all (fun n => !n.isInBrief) = true ∧
    lifeEverlastingAndAmenNodes.map (·.cccId) =
      inBriefBlock_33.bodyIds ++ inBriefBlock_33.inBriefIds ++ [1061, 1062, 1063, 1064, 1065] ∧
    lifeEverlastingAndAmenNodes.all nodeValid = true ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 33 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 7 ∧
    (node1020.primaryRegister = .R2_SACRAMENTAL ∧
     node1032.primaryRegister = .R2_SACRAMENTAL ∧
     node1055.primaryRegister = .R2_SACRAMENTAL) ∧
    (node1036.primaryRegister = .R3_DEONTIC ∧
     node1041.primaryRegister = .R3_DEONTIC ∧
     node1049.primaryRegister = .R3_DEONTIC) ∧
    (node1027.primaryRegister = .R4_PASTORAL ∧
     node1058.primaryRegister = .R4_PASTORAL ∧
     node1061.primaryRegister = .R4_PASTORAL ∧
     node1062.primaryRegister = .R4_PASTORAL ∧
     node1063.primaryRegister = .R4_PASTORAL ∧
     node1064.primaryRegister = .R4_PASTORAL ∧
     node1065.primaryRegister = .R4_PASTORAL) ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 9 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 2 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 7 ∧
    lifeEverlastingAndAmenNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl⟩
  simp only [lifeEverlastingAndAmenNodes, b33BodyNodes, b33InBriefNodes, creedalAmenNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node1020, node1021, node1022, node1023, node1024, node1025, node1026, node1027,
    node1028, node1029, node1030, node1031, node1032, node1033, node1034, node1035,
    node1036, node1037, node1038, node1039, node1040, node1041, node1042, node1043,
    node1044, node1045, node1046, node1047, node1048, node1049, node1050, node1051,
    node1052, node1053, node1054, node1055, node1056, node1057, node1058, node1059,
    node1060, node1061, node1062, node1063, node1064, node1065,
    mem_chunk20_valid, mem_chunk21_valid, Bool.and_self]

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Verification of exact `secondaryRegisters` assignments across all multi-register nodes
in `CCC 1020..1065`.
-/
theorem lifeEverlasting_secondary_registers_verified :
    node1020.secondaryRegisters = [.R4_PASTORAL] ∧
    node1022.secondaryRegisters = [.R3_DEONTIC] ∧
    node1027.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1032.secondaryRegisters = [.R1_ONTOLOGY, .R4_PASTORAL] ∧
    node1033.secondaryRegisters = [.R3_DEONTIC] ∧
    node1036.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1037.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1038.secondaryRegisters = [.R3_DEONTIC] ∧
    node1039.secondaryRegisters = [.R3_DEONTIC] ∧
    node1041.secondaryRegisters = [.R4_PASTORAL] ∧
    node1049.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1050.secondaryRegisters = [.R3_DEONTIC] ∧
    node1055.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1058.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1059.secondaryRegisters = [.R3_DEONTIC] ∧
    node1062.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1063.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node1064.secondaryRegisters = [.R3_DEONTIC] ∧
    node1065.secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors (`CCC 1027, 1058, 1061..1065`) -/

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

private def mkP1Chunk21Pastoral
    (idx : Nat) (hidx : idx < p1Chunk21.length)
    (cid clen : Nat)
    (hId : (p1Chunk21[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk21[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk21[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk21[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk21_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Genres classifying all `7` primary `R4_PASTORAL` nodes (`1027, 1058, 1061..1065`).
-/
inductive LifeEverlastingPastoralGenre where
  | scripturalHeavenImageryContemplation
  | prayerForUniversalSalvationHope
  | biblicalLiturgicalAmenClosure
  | hebrewAmenEtymologicalFidelity
  | isaiahAndDominicalAmenAuthority
  | baptismalMirrorEverydayAmenExhortation
  | christologicalAmenEucharisticDoxology
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Non-vacuous `Kernel.Pastoral` wrapper verifying node/span integrity, optional
`LiturgicalPrayerAnchor` where `SCRIPTURE`/`LITURGICAL` footnotes exist, secondary
registers, and valid outgoing cross-references across all `7` `R4_PASTORAL` paragraphs.
-/
structure LifeEverlastingPastoralAnchor where
  anchor : PastoralAnchor
  liturgicalPrayer : Option LiturgicalPrayerAnchor
  genre : LifeEverlastingPastoralGenre
  expectedSecondary : List LogicalRegister
  secondaryMatches : anchor.node.secondaryRegisters = expectedSecondary
  crossRefs : List Nat
  crossRefsValid : crossRefs.all validParagraphId = true

/-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
def pa1027 : PastoralAnchor :=
  mkP1Chunk20Pastoral 26 (by rw [hLen20]; omega) 1027 369 rfl rfl rfl
/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def pa1058 : PastoralAnchor :=
  mkP1Chunk21Pastoral 7 (by rw [hLen21]; omega) 1058 252 rfl rfl rfl
/-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
def pa1061 : PastoralAnchor :=
  mkP1Chunk21Pastoral 10 (by rw [hLen21]; omega) 1061 186 rfl rfl rfl
/-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
def pa1062 : PastoralAnchor :=
  mkP1Chunk21Pastoral 11 (by rw [hLen21]; omega) 1062 229 rfl rfl rfl
/-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
def pa1063 : PastoralAnchor :=
  mkP1Chunk21Pastoral 12 (by rw [hLen21]; omega) 1063 383 rfl rfl rfl
/-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
def pa1064 : PastoralAnchor :=
  mkP1Chunk21Pastoral 13 (by rw [hLen21]; omega) 1064 513 rfl rfl rfl
/-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
def pa1065 : PastoralAnchor :=
  mkP1Chunk21Pastoral 14 (by rw [hLen21]; omega) 1065 402 rfl rfl rfl

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Complete `Kernel.Pastoral` registry anchoring all `7` primary `R4_PASTORAL` paragraphs
(`1027, 1058, 1061..1065`) inside `P1_32_LifeEverlastingAndAmen`.
-/
def lifeEverlastingPastoralAnchors : List LifeEverlastingPastoralAnchor :=
  [ { anchor := pa1027
      liturgicalPrayer := some
        { anchor := pa1027
          hasLiturgicalOrScripturalSource := rfl
          disposesToOpenReception := true }
      genre := .scripturalHeavenImageryContemplation
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := [1720, 959]
      crossRefsValid := rfl }
  , { anchor := pa1058
      liturgicalPrayer := some
        { anchor := pa1058
          hasLiturgicalOrScripturalSource := rfl
          disposesToOpenReception := true }
      genre := .prayerForUniversalSalvationHope
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := []
      crossRefsValid := rfl }
  , { anchor := pa1061
      liturgicalPrayer := some
        { anchor := pa1061
          hasLiturgicalOrScripturalSource := rfl
          disposesToOpenReception := true }
      genre := .biblicalLiturgicalAmenClosure
      expectedSecondary := []
      secondaryMatches := rfl
      crossRefs := [2856]
      crossRefsValid := rfl }
  , { anchor := pa1062
      liturgicalPrayer := none
      genre := .hebrewAmenEtymologicalFidelity
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := [214]
      crossRefsValid := rfl }
  , { anchor := pa1063
      liturgicalPrayer := some
        { anchor := pa1063
          hasLiturgicalOrScripturalSource := rfl
          disposesToOpenReception := true }
      genre := .isaiahAndDominicalAmenAuthority
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := rfl
      crossRefs := [156, 215]
      crossRefsValid := rfl }
  , { anchor := pa1064
      liturgicalPrayer := none
      genre := .baptismalMirrorEverydayAmenExhortation
      expectedSecondary := [.R3_DEONTIC]
      secondaryMatches := rfl
      crossRefs := [197, 2101]
      crossRefsValid := rfl }
  , { anchor := pa1065
      liturgicalPrayer := some
        { anchor := pa1065
          hasLiturgicalOrScripturalSource := rfl
          disposesToOpenReception := true }
      genre := .christologicalAmenEucharisticDoxology
      expectedSecondary := [.R1_ONTOLOGY, .R2_SACRAMENTAL]
      secondaryMatches := rfl
      crossRefs := []
      crossRefsValid := rfl } ]

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Exactness, boundedness, liturgical/scriptural footnote verification (`5/7` carrying
`LiturgicalPrayerAnchor`, `1062` unannotated etymology and `1064` patristic-only),
and complete exhaustion of all primary `R4_PASTORAL` paragraphs in `CCC 1020..1065`.
-/
theorem lifeEverlastingPastoralAnchors_exact_and_exhaustive :
    lifeEverlastingPastoralAnchors.map (fun a => a.anchor.node.cccId) =
      [1027, 1058, 1061, 1062, 1063, 1064, 1065] ∧
    lifeEverlastingPastoralAnchors.countP (fun a => a.liturgicalPrayer.isSome) = 5 ∧
    (node1062.footnotes = [] ∧
     node1064.footnotes = [{ footnoteNum := 649, category := .PATRISTIC }]) ∧
    (∀ a ∈ lifeEverlastingPastoralAnchors,
      a.anchor.span.cccId = a.anchor.node.cccId ∧
      a.anchor.span.spanStart ≤ a.anchor.span.spanEnd ∧
      a.anchor.span.spanEnd ≤ a.anchor.node.charLength ∧
      a.anchor.node.primaryRegister = .R4_PASTORAL) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ lifeEverlastingAndAmenNodes →
      pa.node.cccId ∈ [1027, 1058, 1061, 1062, 1063, 1064, 1065]) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro a _
    exact ⟨a.anchor.matches_node_id, (a.anchor.span_bounded).1, (a.anchor.span_bounded).2,
      a.anchor.isPastoral⟩
  · intro pa hmem
    have hchk :
        lifeEverlastingAndAmenNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [1027, 1058, 1061, 1062, 1063, 1064, 1065])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Doctrinal Taxonomies (`CCC 1020..1065`) -/

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
Three sacramental rites accompanying the dying Christian into everlasting life (`CCC 1020`).
-/
inductive ViaticumTransitionSacrament where
  | penanceAbsolution
  | anointingStrengthening
  | eucharistViaticum
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY
@provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
Essential dimensions of heavenly beatitude (`CCC 1023..1029`).
-/
inductive HeavenBeatitudeAspect where
  | unmediatedIntuitiveEssenceVision
  | triuneMaryAngelsSaintsCommunion
  | retainedPersonalIdentityInChrist
  | divinelyGrantedCapacityOfGlory
  | sharedGlorificationAndActiveReign
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
Ecclesial suffrage practices assisting souls in final purification (`CCC 1032`).
-/
inductive SuffragePracticeMode where
  | eucharisticSacrifice
  | commemorativePrayerForDead
  | almsgivingAndIndulgences
  | penitentialWorksOnBehalfOfDead
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
Competing causal accounts of eternal damnation (`CCC 1033, 1035, 1037`): orthodox free
self-exclusion by unrepented mortal sin vs. divine reprobation predestination or
mechanical automatic salvation.
-/
inductive DamnationCausalityAccount where
  | freeSelfExclusionByUnrepentedMortalSin
  | divinePredestinationToHell
  | mechanicalUniversalSalvationWithoutRepentance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
Classifier selecting strictly the orthodox account of free self-exclusion (`CCC 1033, 1037`).
-/
def isOrthodoxDamnationAccount : DamnationCausalityAccount → Bool
  | .freeSelfExclusionByUnrepentedMortalSin => true
  | _ => false

/--
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Fivefold structural meaning of the Creed's concluding *Amen* (`CCC 1061..1065`).
-/
inductive CreedalAmenDimension where
  | biblicalAndLiturgicalClosure
  | hebrewBelieveRootSolidityAndTrust
  | isaiahGodOfAmenAndJesusTruthSeal
  | livedMoralEchoOfBaptismalCredo
  | christDefinitiveAmenInGreatDoxology
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine & Concluding Creedal *Amen* (`CCC 1020..1050, 1061..1065`) -/

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1021 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY
@provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
Deathbed sacramental transition (`1020`), particular judgment at death (`1021..1022`),
and heavenly beatific vision (`1023..1029`), grounded in `SacramentalConfig`,
`EschatologicalJudgment`, `TrinitarianOntology`, `AnalogicalPredicationSystem`,
`SupernaturalLife`, `HumanFreedom`, and `MoralAct`.
-/
structure ParticularJudgmentAndHeavenDoctrine where
  eschatology : EschatologicalJudgment
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  penanceCfg : SacramentalConfig
  anointingCfg : SacramentalConfig
  viaticumEucharistCfg : SacramentalConfig
  graceLife : SupernaturalLife
  graceWindowFreedom : HumanFreedom
  loveJudgmentAct : MoralAct
  graceRejectionAct : MoralAct
  godEssenceEntity : analogical.Entity
  blessedSoulEntity : analogical.Entity
  angelicCreatureEntity : analogical.Entity
  viaticumRiteActive : ViaticumTransitionSacrament → Prop
  heavenAspectHeld : HeavenBeatitudeAspect → Prop
  /-- @provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL -/
  dyingUnitesDeathToChristWithFinalSacraments :
    penanceCfg.sacrament = .penance ∧
    penanceCfg.isValid = true ∧
    penanceCfg.isFruitful = true ∧
    anointingCfg.sacrament = .anointingOfSick ∧
    anointingCfg.isValid = true ∧
    anointingCfg.isFruitful = true ∧
    viaticumEucharistCfg.sacrament = .eucharist ∧
    viaticumEucharistCfg.isValid = true ∧
    viaticumEucharistCfg.isLicit = true ∧
    viaticumEucharistCfg.isFruitful = true
  allThreeViaticumRitesActive : ∀ r : ViaticumTransitionSacrament, viaticumRiteActive r
  /-- @provenance ccc_id=1021 span=0..583 register=R1_ONTOLOGY -/
  deathClosesTimeForAcceptingOrRejectingGrace :
    graceWindowFreedom.isAuthenticExercise = true ∧
    eschatology.isCanonical = true ∧
    eschatology.particularAppliesToImmortalSoulAtDeath = true
  lazarusAndGoodThiefAttestImmediateDifferentiatedDestiny : Bool
  /-- @provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY -/
  immediateParticularJudgmentRefersLifeToChristLove :
    eschatology.particularTiming = .particularAtDeath ∧
    eschatology.particularPrecedesGeneral = true ∧
    graceLife.isActive = true ∧
    graceLife.charity = true ∧
    loveJudgmentAct.isDeliberate = true ∧
    loveJudgmentAct.isIntegralGood = true ∧
    loveJudgmentAct.evaluateObjective = .morallyGood ∧
    graceRejectionAct.isDeliberate = true ∧
    graceRejectionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY -/
  benedictusDeusUnmediatedFaceToFaceVisionSinceAscension :
    analogical.isCreator godEssenceEntity ∧
    analogical.isCreature blessedSoulEntity ∧
    analogical.isCreature angelicCreatureEntity ∧
    analogical.analogicallyGood godEssenceEntity ∧
    blessedSoulEntity ≠ angelicCreatureEntity
  /-- @provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY -/
  heavenIsPerfectCommunionWithTrinityMaryAngelsSaints :
    trinity.father ≠ trinity.son ∧ trinity.son ≠ trinity.holySpirit
  /-- @provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY -/
  electRetainPersonalIdentityAndNameInChrist : Bool
  /-- @provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY -/
  christDeathResurrectionOpenedHeavenlyGlorification : Bool
  /-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
  scripturalImagesPointBeyondUnderstanding : Bool
  /-- @provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY -/
  transcendentGodGrantsCapacityForImmediateVision :
    creatorProfile.isInfinite = true ∧
    creatorProfile.isSimple = true ∧
    creatorProfile.isEternal = true
  /-- @provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY -/
  blessedJoyfullyFulfillGodWillAndReignWithChrist : Bool
  allFiveHeavenAspectsHeld : ∀ h : HeavenBeatitudeAspect, heavenAspectHeld h

/--
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1031 span=0..712 register=R1_ONTOLOGY
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY
@provenance ccc_id=1040 span=0..582 register=R1_ONTOLOGY
@provenance ccc_id=1041 span=0..375 register=R3_DEONTIC
Purgatory purification and Eucharistic suffrages (`1030..1032`), hell as unrepented free
self-exclusion with zero divine predestination (`1033..1037`), and universal Last Judgment
(`1038..1041`), grounded in `EschatologicalJudgment`, `SacramentalConfig`, `HumanFreedom`,
and `MoralAct`.
-/
structure PurgatoryHellAndLastJudgmentDoctrine where
  eschatology : EschatologicalJudgment
  suffrageEucharistCfg : SacramentalConfig
  mercyLiturgyEucharistCfg : SacramentalConfig
  destinyFreedom : HumanFreedom
  vigilantConversionAct : MoralAct
  neighborMercyAct : MoralAct
  unrepentedMortalSinAct : MoralAct
  suffrageModeActive : SuffragePracticeMode → Prop
  damnationAccountHeld : DamnationCausalityAccount → Prop
  /-- @provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY -/
  imperfectlyPurifiedInGraceAssuredOfSalvation :
    eschatology.isCanonical = true ∧
    eschatology.purgatoryAssuredOfSalvation = true ∧
    (particularOutcomeOf true false).isAssuredOfSalvation = true
  /-- @provenance ccc_id=1031 span=0..712 register=R1_ONTOLOGY -/
  purgatoryDistinctFromDamnedPunishmentAndCleansesLesserFaults :
    eschatology.purgatoryDistinctFromHell = true
  /-- @provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL -/
  churchOffersEucharisticSuffragesAndPenancesForDead :
    suffrageEucharistCfg.sacrament = .eucharist ∧
    suffrageEucharistCfg.isValid = true ∧
    suffrageEucharistCfg.isLicit = true ∧
    suffrageEucharistCfg.isFruitful = true ∧
    (∀ m : SuffragePracticeMode, suffrageModeActive m)
  /-- @provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY -/
  hellIsDefinitiveFreeSelfExclusionViaMortalSin :
    destinyFreedom.isAuthenticExercise = true ∧
    eschatology.selfExclusionByUnrepentedMortalSin = true ∧
    neighborMercyAct.isDeliberate = true ∧
    neighborMercyAct.isIntegralGood = true ∧
    neighborMercyAct.evaluateObjective = .morallyGood ∧
    unrepentedMortalSinAct.isDeliberate = true ∧
    unrepentedMortalSinAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY -/
  gehennaWarnsOfSoulAndBodyLossForFinalUnbelief : Bool
  /-- @provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY -/
  hellExistenceEternityAndChiefPunishmentSeparation :
    eschatology.hellIsRealPossibleState = true ∧
    (particularOutcomeOf false false).eventualFinalState = .eternalDamnationHell
  /-- @provenance ccc_id=1036 span=0..908 register=R3_DEONTIC -/
  hellWarningsDemandFreedomResponsibilityAndConstantVigilance :
    vigilantConversionAct.isDeliberate = true ∧
    vigilantConversionAct.isIntegralGood = true ∧
    vigilantConversionAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY -/
  godPredestinesNoneToHellAndChurchPraysInEucharist :
    eschatology.godPredestinesNoneToHell = true ∧
    eschatology.mechanicalUniversalismRejected = true ∧
    mercyLiturgyEucharistCfg.sacrament = .eucharist ∧
    mercyLiturgyEucharistCfg.isValid = true ∧
    mercyLiturgyEucharistCfg.isFruitful = true ∧
    damnationAccountHeld .freeSelfExclusionByUnrepentedMortalSin ∧
    (∀ a : DamnationCausalityAccount,
      isOrthodoxDamnationAccount a = false → ¬ damnationAccountHeld a)
  /-- @provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY -/
  resurrectionOfJustAndUnjustPrecedesLastJudgment :
    eschatology.generalTiming = .generalFinalAtParousia ∧
    eschatology.generalIncludesBodilyResurrection = true ∧
    eschatology.bodilyResurrectionAllDead = true ∧
    eschatology.soulReunitedWithOwnBody = true
  /-- @provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY -/
  truthOfGodRelationshipAndStewardshipLaidBare : Bool
  /-- @provenance ccc_id=1040 span=0..582 register=R1_ONTOLOGY -/
  fatherDeterminesHourAndSonPronouncesFinalCosmicMeaning :
    eschatology.generalRevealsCosmicMeaning = true
  providenceJusticeTriumphAndLoveStrongerThanDeath : Bool
  /-- @provenance ccc_id=1041 span=0..375 register=R3_DEONTIC -/
  lastJudgmentCallsToConversionHolyFearAndBlessedHope : Bool

/--
@provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=1043 span=0..268 register=R1_ONTOLOGY
@provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1046 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=1048 span=0..385 register=R1_ONTOLOGY
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Hope of the New Heaven and New Earth (`1042..1050`) and the concluding Creedal *Amen*
(`1061..1065`), uniting `EschatologicalJudgment`, `EcclesialCommunion`, `TrinitarianOntology`,
`SacramentalConfig` (Great Doxology), `MoralAct` (`1049, 1064`), and all `7` `R4_PASTORAL`
anchors (`lifeEverlastingPastoralAnchors`).
-/
structure NewCreationAndCreedalAmenDoctrine where
  eschatology : EschatologicalJudgment
  ecclesial : EcclesialCommunion
  trinity : TrinitarianOntology
  doxologyEucharistCfg : SacramentalConfig
  temporalDevelopmentAct : MoralAct
  baptismalLifeAmenAct : MoralAct
  credalContradictionAct : MoralAct
  pastoralAnchors : List LifeEverlastingPastoralAnchor
  amenDimensionHeld : CreedalAmenDimension → Prop
  /-- @provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY -/
  kingdomFullnessGlorifiesJustAndRenewsUniverse :
    eschatology.newHeavensAndNewEarth = true ∧
    eschatology.bodilyResurrectionAllDead = true
  /-- @provenance ccc_id=1043 span=0..268 register=R1_ONTOLOGY -/
  newHeavensAndNewEarthSumsUpAllInChrist : Bool
  /-- @provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY -/
  heavenlyJerusalemAbolishesDeathMourningAndPain : Bool
  /-- @provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY -/
  ecclesialSacramentOfUnityConsummatedWithoutSin :
    ecclesial.isCanonical = true ∧
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  /-- @provenance ccc_id=1046 span=0..505 register=R1_ONTOLOGY -/
  materialCreationSetFreeFromDecayWithRedeemedBodies : Bool
  /-- @provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY -/
  visibleUniverseRestoredToServiceOfJustInChrist : Bool
  /-- @provenance ccc_id=1048 span=0..385 register=R1_ONTOLOGY -/
  unknownMomentAndModePassesSinDistortedFigure : Bool
  /-- @provenance ccc_id=1049 span=0..468 register=R3_DEONTIC -/
  newEarthExpectancySpursYetDistinguishesEarthlyProgress :
    temporalDevelopmentAct.isDeliberate = true ∧
    temporalDevelopmentAct.isIntegralGood = true ∧
    temporalDevelopmentAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY -/
  cleansedEnterpriseFruitsReturnedInTriuneAllInAll :
    trinity.father ≠ trinity.son ∧
    trinity.son ≠ trinity.holySpirit ∧
    trinity.ousiaOf trinity.father = trinity.godOusia
  /-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
  creedAndApocalypseEndWithLiturgicalAmen : Bool
  /-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
  hebrewAmenRootLinksGodFidelityAndBelieverTrust : Bool
  /-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
  godOfAmenAndChristRepeatedAmenSealAuthority : Bool
  /-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
  finalAmenEchoesBaptismalCredoInEverydayObedience :
    baptismalLifeAmenAct.isDeliberate = true ∧
    baptismalLifeAmenAct.isIntegralGood = true ∧
    baptismalLifeAmenAct.evaluateObjective = .morallyGood ∧
    credalContradictionAct.isDeliberate = true ∧
    credalContradictionAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
  christIsDefinitiveAmenCompletingOurAmenInEucharist :
    doxologyEucharistCfg.sacrament = .eucharist ∧
    doxologyEucharistCfg.isValid = true ∧
    doxologyEucharistCfg.isLicit = true ∧
    doxologyEucharistCfg.isFruitful = true
  pastoralIdsExact :
    pastoralAnchors.map (fun a => a.anchor.node.cccId) =
      [1027, 1058, 1061, 1062, 1063, 1064, 1065]
  allFiveAmenDimensionsHeld : ∀ d : CreedalAmenDimension, amenDimensionHeld d

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Master Body and Creedal *Amen* doctrine for `P1_32_LifeEverlastingAndAmen`
(`CCC 1020..1050` + `1061..1065`), isolating uncovered *In Brief* nuances
(`1051, 1052, 1053, 1055, 1056, 1058, 1059`) as strictly unassumed `Prop` slots.
-/
structure LifeEverlastingAndAmenBodyDoctrine where
  particularAndHeaven : ParticularJudgmentAndHeavenDoctrine
  purgatoryHellJudgment : PurgatoryHellAndLastJudgmentDoctrine
  newCreationAndAmen : NewCreationAndCreedalAmenDoctrine
  /-- Unassumed `Prop` bridge slots for `B33` gaps (`1051..1053, 1055..1056, 1058..1059`). -/
  creedalJudgeOfLivingAndDeadTitle : Prop
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath : Prop
  cpg29ChurchOfHeavenAndAngelicGovernanceDegrees : Prop
  communionOfSaintsPrincipleForMercyCommendation : Prop
  gcd69SadAndLamentableRealityOfEternalDeath : Prop
  noSelfSalvationAndMt19_26AllThingsPossible : Prop
  lyonsIIDS859TribunalBodilyDeedsAccounting : Prop
  /-- Shared eschatological and Trinitarian alignment across sub-structures. -/
  sharedEschatologyAligned :
    particularAndHeaven.eschatology = purgatoryHellJudgment.eschatology ∧
    purgatoryHellJudgment.eschatology = newCreationAndAmen.eschatology
  sharedTrinityAligned :
    particularAndHeaven.trinity = newCreationAndAmen.trinity
  /-- Core Body & *Amen* boolean assertions (`CCC 1020..1050, 1061..1065`). -/
  bodyAndAmenFlagsHold :
    particularAndHeaven.lazarusAndGoodThiefAttestImmediateDifferentiatedDestiny = true ∧
    particularAndHeaven.electRetainPersonalIdentityAndNameInChrist = true ∧
    particularAndHeaven.christDeathResurrectionOpenedHeavenlyGlorification = true ∧
    particularAndHeaven.scripturalImagesPointBeyondUnderstanding = true ∧
    particularAndHeaven.blessedJoyfullyFulfillGodWillAndReignWithChrist = true ∧
    purgatoryHellJudgment.gehennaWarnsOfSoulAndBodyLossForFinalUnbelief = true ∧
    purgatoryHellJudgment.truthOfGodRelationshipAndStewardshipLaidBare = true ∧
    purgatoryHellJudgment.providenceJusticeTriumphAndLoveStrongerThanDeath = true ∧
    purgatoryHellJudgment.lastJudgmentCallsToConversionHolyFearAndBlessedHope = true ∧
    newCreationAndAmen.newHeavensAndNewEarthSumsUpAllInChrist = true ∧
    newCreationAndAmen.heavenlyJerusalemAbolishesDeathMourningAndPain = true ∧
    newCreationAndAmen.materialCreationSetFreeFromDecayWithRedeemedBodies = true ∧
    newCreationAndAmen.visibleUniverseRestoredToServiceOfJustInChrist = true ∧
    newCreationAndAmen.unknownMomentAndModePassesSinDistortedFigure = true ∧
    newCreationAndAmen.creedAndApocalypseEndWithLiturgicalAmen = true ∧
    newCreationAndAmen.hebrewAmenRootLinksGodFidelityAndBelieverTrust = true ∧
    newCreationAndAmen.godOfAmenAndChristRepeatedAmenSealAuthority = true

/-! ## Section 4: Substantive Eschatological, Sacramental, Analogical & Deontic Theorems -/

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1031 span=0..712 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
Eschatological non-collapse theorem (`CCC 1022, 1030..1031, 1035, 1037..1038`):
1. Immediate particular judgment and Parousia general judgment stay distinct;
2. Purgatory is assured of salvation and distinct from eternal exclusion;
3. God predestines no one to hell, mechanical universalism and divine-reprobation
   determinism both fail, and all dead rise bodily for the Last Judgment.
-/
theorem lifeEverlasting_particular_purgatory_and_non_predestination
    (B : LifeEverlastingAndAmenBodyDoctrine) :
    (B.purgatoryHellJudgment.eschatology.particularTiming ≠
      B.purgatoryHellJudgment.eschatology.generalTiming ∧
     B.purgatoryHellJudgment.eschatology.bodilyResurrectionAllDead = true ∧
     B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true ∧
     B.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true) ∧
    (ParticularOutcome.immediateBeatificVision ≠ .postMortemPurification ∧
     ParticularOutcome.postMortemPurification ≠ .eternalExclusion ∧
     (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
     (particularOutcomeOf true false).eventualFinalState ≠
       (particularOutcomeOf false false).eventualFinalState) ∧
    (¬ B.purgatoryHellJudgment.damnationAccountHeld .divinePredestinationToHell ∧
     ¬ B.purgatoryHellJudgment.damnationAccountHeld
        .mechanicalUniversalSalvationWithoutRepentance ∧
     ¬ (∀ diesInGrace fullyPurified : Bool,
         (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
           .eternalBeatitudeHeaven)) := by
  have hdist := particular_vs_final_judgment_distinct
    B.purgatoryHellJudgment.eschatology
    B.purgatoryHellJudgment.imperfectlyPurifiedInGraceAssuredOfSalvation.1
  have hesch := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    B.purgatoryHellJudgment.eschatology
    B.purgatoryHellJudgment.imperfectlyPurifiedInGraceAssuredOfSalvation.1
  have hst := eschatological_states_distinct
  have hpur := purgatory_assured_of_salvation_distinct_from_hell
  have hdam := B.purgatoryHellJudgment.godPredestinesNoneToHellAndChurchPraysInEucharist.2.2.2.2.2
  exact ⟨⟨hdist.1, hesch.2.1, hesch.2.2.1, hesch.2.2.2.2⟩,
    ⟨hst.1, hst.2.1, hpur.2.1, hpur.2.2.2⟩,
    ⟨hdam.2 .divinePredestinationToHell rfl,
     hdam.2 .mechanicalUniversalSalvationWithoutRepentance rfl,
     hesch.2.2.2.1⟩⟩

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Sacramental, analogical, and ecclesial coherence (`CCC 1020, 1023, 1028, 1032, 1045, 1065`):
1. Viaticum Eucharist (`1020`), suffrage Eucharist (`1032`), mercy-liturgy Eucharist (`1037`),
   and Great Doxology Eucharist (`1065`) alongside Penance and Anointing remain valid
   *ex opere operato* under minister grace variation;
2. `AnalogicalPredicationSystem` preserves infinite Creator transcendence (`1023, 1028`)
   over blessed creatures and blocks univocal spatiotemporal finitude leakage;
3. `EcclesialCommunion` preserves *subsistit in* fullness (`catholicChurch ≠ separatedCommunity`)
   toward the consummate Heavenly City (`1045`).
-/
theorem lifeEverlasting_sacraments_analogical_vision_and_ecclesial_consummation
    (B : LifeEverlastingAndAmenBodyDoctrine) (g : Bool) :
    (({ B.particularAndHeaven.penanceCfg with
        minister := { B.particularAndHeaven.penanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.particularAndHeaven.anointingCfg with
        minister := { B.particularAndHeaven.anointingCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.particularAndHeaven.viaticumEucharistCfg with
        minister := { B.particularAndHeaven.viaticumEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.purgatoryHellJudgment.suffrageEucharistCfg with
        minister := { B.purgatoryHellJudgment.suffrageEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.newCreationAndAmen.doxologyEucharistCfg with
        minister := { B.newCreationAndAmen.doxologyEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    (B.particularAndHeaven.godEssenceEntity ≠ B.particularAndHeaven.blessedSoulEntity ∧
     ¬ (∀ x : B.particularAndHeaven.analogical.Entity,
        B.particularAndHeaven.analogical.analogicallyGood x →
        B.particularAndHeaven.analogical.finiteSpatiotemporal x)) ∧
    (B.newCreationAndAmen.ecclesial.catholicChurch ≠
       B.newCreationAndAmen.ecclesial.separatedCommunity ∧
     B.newCreationAndAmen.ecclesial.marks.allFourHold = true) := by
  have hv := B.particularAndHeaven.dyingUnitesDeathToChristWithFinalSacraments
  have hs := B.purgatoryHellJudgment.churchOffersEucharisticSuffragesAndPenancesForDead
  have hd := B.newCreationAndAmen.christIsDefinitiveAmenCompletingOurAmenInEucharist
  have vp := valid_independent_of_minister_holiness B.particularAndHeaven.penanceCfg g
  have va := valid_independent_of_minister_holiness B.particularAndHeaven.anointingCfg g
  have vv := valid_independent_of_minister_holiness B.particularAndHeaven.viaticumEucharistCfg g
  have vs := valid_independent_of_minister_holiness B.purgatoryHellJudgment.suffrageEucharistCfg g
  have vd := valid_independent_of_minister_holiness B.newCreationAndAmen.doxologyEucharistCfg g
  have hana := B.particularAndHeaven.benedictusDeusUnmediatedFaceToFaceVisionSinceAscension
  have hec := B.newCreationAndAmen.ecclesialSacramentOfUnityConsummatedWithoutSin
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.newCreationAndAmen.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation B.newCreationAndAmen.ecclesial hec.1
  have hmarksAll : B.newCreationAndAmen.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨analogical_separates_creator_and_creature B.particularAndHeaven.analogical hana.1 hana.2.1,
     analogical_blocks_univocal_leak B.particularAndHeaven.analogical hana.1 hana.2.2.2.1⟩,
    ⟨hsub.2.2.2, hmarksAll⟩⟩
  · rw [vp, hv.2.1]
  · rw [va, hv.2.2.2.2.1]
  · rw [vv, hv.2.2.2.2.2.2.2.1]
  · rw [vs, hs.2.1]
  · rw [vd, hd.2.1]

/--
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
Deontic judgment and lived Creedal *Amen* theorem (`CCC 1033, 1036, 1049, 1064`):
1. `Kernel.Deontic` evaluates charitable mercy, vigilant conversion, responsible earthly
   development (`1049`), and lived baptismal-faith obedience (`1064`) as `.morallyGood`;
2. Unrepented mortal sin and credal-life contradiction evaluate strictly `.morallyEvil`;
3. All `7` `R4_PASTORAL` anchors (`1027, 1058, 1061..1065`) match exact verified IDs.
-/
theorem lifeEverlasting_deontic_duties_and_creedal_amen
    (B : LifeEverlastingAndAmenBodyDoctrine) :
    (B.particularAndHeaven.loveJudgmentAct.evaluateObjective = .morallyGood ∧
     B.purgatoryHellJudgment.vigilantConversionAct.evaluateObjective = .morallyGood ∧
     B.newCreationAndAmen.temporalDevelopmentAct.evaluateObjective = .morallyGood ∧
     B.newCreationAndAmen.baptismalLifeAmenAct.evaluateObjective = .morallyGood) ∧
    (B.purgatoryHellJudgment.unrepentedMortalSinAct.evaluateObjective = .morallyEvil ∧
     B.newCreationAndAmen.credalContradictionAct.evaluateObjective = .morallyEvil) ∧
    B.newCreationAndAmen.pastoralAnchors.map (fun a => a.anchor.node.cccId) =
      [1027, 1058, 1061, 1062, 1063, 1064, 1065] := by
  have hlov := B.particularAndHeaven.immediateParticularJudgmentRefersLifeToChristLove
  have hsin := B.purgatoryHellJudgment.hellIsDefinitiveFreeSelfExclusionViaMortalSin
  have hvig := B.purgatoryHellJudgment.hellWarningsDemandFreedomResponsibilityAndConstantVigilance
  have hdev := B.newCreationAndAmen.newEarthExpectancySpursYetDistinguishesEarthlyProgress
  have hamn := B.newCreationAndAmen.finalAmenEchoesBaptismalCredoInEverydayObedience
  have hev1 := intrinsic_evil_object_never_good
    B.purgatoryHellJudgment.unrepentedMortalSinAct hsin.2.2.2.2.2.1 hsin.2.2.2.2.2.2
  have hev2 := intrinsic_evil_object_never_good
    B.newCreationAndAmen.credalContradictionAct hamn.2.2.2.1 hamn.2.2.2.2
  exact ⟨⟨hlov.2.2.2.2.2.2.1, hvig.2.2, hdev.2.2, hamn.2.2.1⟩,
    ⟨hev1, hev2⟩, B.newCreationAndAmen.pastoralIdsExact⟩

/-! ## Section 5: *In Brief* `B33` Targets (`1051..1060`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
*In Brief* `CCC 1051` (`B33`): immediate particular judgment of each immortal soul at
death by Christ, the creedal judge of living and dead.
-/
structure InBrief1051 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY -/
  particularJudgmentByJudgeOfLivingAndDead :
    B.particularAndHeaven.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    B.particularAndHeaven.eschatology.particularTiming = .particularAtDeath ∧
    B.creedalJudgeOfLivingAndDeadTitle

/--
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
*In Brief* `CCC 1052` (`B33`): Paul VI's *Credo* (`CPG § 28`) confessing souls dying
in Christ's grace as the People of God beyond death awaiting bodily reunion when
death is definitively conquered.
-/
structure InBrief1052 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY -/
  peopleOfGodBeyondDeathAndBodyReunion :
    B.particularAndHeaven.graceLife.isActive = true ∧
    B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true ∧
    B.newCreationAndAmen.heavenlyJerusalemAbolishesDeathMourningAndPain = true ∧
    B.cpg28PeopleOfGodBeyondDeathAndConqueredDeath

/--
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
*In Brief* `CCC 1053` (`B33`): Paul VI's *Credo* (`CPG § 29`) confessing the Church of
heaven gathered around Jesus and Mary in beatific vision and fraternal intercessory
governance with holy angels.
-/
structure InBrief1053 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY -/
  churchOfHeavenVisionAndAngelicGovernanceDegrees :
    B.particularAndHeaven.heavenAspectHeld .unmediatedIntuitiveEssenceVision ∧
    B.particularAndHeaven.heavenAspectHeld .triuneMaryAngelsSaintsCommunion ∧
    B.particularAndHeaven.blessedJoyfullyFulfillGodWillAndReignWithChrist = true ∧
    B.cpg29ChurchOfHeavenAndAngelicGovernanceDegrees

/--
@provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY
*In Brief* `CCC 1054` (`B33`): souls dying in divine grace imperfectly purified remain
assured of salvation while undergoing post-mortem purification to enter God's joy.
-/
structure InBrief1054 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY -/
  imperfectlyPurifiedInGraceAssuredAndPurified :
    B.purgatoryHellJudgment.eschatology.purgatoryAssuredOfSalvation = true ∧
    (particularOutcomeOf true false) = .postMortemPurification ∧
    (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
    (particularOutcomeOf true false).eventualFinalState = .eternalBeatitudeHeaven

/--
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
*In Brief* `CCC 1055` (`B33`, secondary `R1_ONTOLOGY`): rooted in ecclesial solidarity
among saints, believers entrust departed souls to God's mercy via intercessions and
preeminently the Eucharistic offering.
-/
structure InBrief1055 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL -/
  communionOfSaintsEucharisticSuffragesForDead :
    B.purgatoryHellJudgment.suffrageEucharistCfg.sacrament = .eucharist ∧
    B.purgatoryHellJudgment.suffrageEucharistCfg.isValid = true ∧
    B.purgatoryHellJudgment.suffrageModeActive .eucharisticSacrifice ∧
    B.purgatoryHellJudgment.suffrageModeActive .commemorativePrayerForDead ∧
    B.communionOfSaintsPrincipleForMercyCommendation

/--
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
*In Brief* `CCC 1056` (`B33`): echoing Christ's warnings, the Church admonishes the
faithful concerning hell's sad reality (`GCD 69`).
-/
structure InBrief1056 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY -/
  christlikeEcclesialWarningOfEternalDeath :
    B.purgatoryHellJudgment.eschatology.hellIsRealPossibleState = true ∧
    B.purgatoryHellJudgment.gehennaWarnsOfSoulAndBodyLossForFinalUnbelief = true ∧
    B.gcd69SadAndLamentableRealityOfEternalDeath

/--
@provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY
*In Brief* `CCC 1057` (`B33`): hell's chief torment consists in everlasting separation
from God, humanity's sole fountain of created life and happiness.
-/
structure InBrief1057 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY -/
  eternalSeparationFromGodChiefPunishment :
    B.purgatoryHellJudgment.eschatology.hellIsRealPossibleState = true ∧
    (particularOutcomeOf false false).eventualFinalState = .eternalDamnationHell ∧
    B.purgatoryHellJudgment.eschatology.selfExclusionByUnrepentedMortalSin = true

/--
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
*In Brief* `CCC 1058` (`B33`, secondary `R1_ONTOLOGY`): liturgical plea that none be lost,
paired with human inability to self-save, God's universal salvific will (`1 Tim 2:4`),
and divine omnipotence (`Mt 19:26`).
-/
structure InBrief1058 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
  prayerForAllMenSavedAndDivineOmnipotence :
    B.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true ∧
    B.purgatoryHellJudgment.mercyLiturgyEucharistCfg.isValid = true ∧
    B.noSelfSalvationAndMt19_26AllThingsPossible

/--
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
*In Brief* `CCC 1059` (`B33`, secondary `R3_DEONTIC`): conciliar confession (Council of
Lyons II, Denzinger-Schonmetzer `859`, alongside Trent `1549`) that on Judgment Day
all humans stand bodily before Christ's judgment seat to answer for earthly conduct.
-/
structure InBrief1059 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY -/
  bodilyAppearanceBeforeChristTribunalForDeeds :
    B.purgatoryHellJudgment.eschatology.bodilyResurrectionAllDead = true ∧
    B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true ∧
    B.purgatoryHellJudgment.eschatology.generalTiming = .generalFinalAtParousia ∧
    B.purgatoryHellJudgment.truthOfGodRelationshipAndStewardshipLaidBare = true ∧
    B.lyonsIIDS859TribunalBodilyDeedsAccounting

/--
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
*In Brief* `CCC 1060` (`B33`): at time's end, God's Kingdom reaches fullness, the
righteous glorified in body and soul reign forever with Christ, the material cosmos
is transformed, and God attains universal plenitude (`1 Cor 15:28`).
-/
structure InBrief1060 (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY -/
  kingdomFullnessGlorifiedReignCosmicRenewalAndAllInAll :
    B.newCreationAndAmen.eschatology.newHeavensAndNewEarth = true ∧
    B.newCreationAndAmen.eschatology.bodilyResurrectionAllDead = true ∧
    B.newCreationAndAmen.visibleUniverseRestoredToServiceOfJustInChrist = true ∧
    B.newCreationAndAmen.trinity.ousiaOf B.newCreationAndAmen.trinity.father =
      B.newCreationAndAmen.trinity.godOusia

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_33` (`B33`: `CCC 1051..1060`).
-/
structure B33InBrief (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  ib1051 : InBrief1051 B
  ib1052 : InBrief1052 B
  ib1053 : InBrief1053 B
  ib1054 : InBrief1054 B
  ib1055 : InBrief1055 B
  ib1056 : InBrief1056 B
  ib1057 : InBrief1057 B
  ib1058 : InBrief1058 B
  ib1059 : InBrief1059 B
  ib1060 : InBrief1060 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
Bridge `1051`: supplies the explicit creedal judicial title over both living and dead
(cross-article from `CCC 668..682`) absent from `1021..1022`.
-/
structure Bridge1051_CreedalJudgeOfLivingAndDead
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  particularJudgmentToCreedalJudgeTitle :
    B.particularAndHeaven.eschatology.particularAppliesToImmortalSoulAtDeath = true →
    B.particularAndHeaven.eschatology.particularTiming = .particularAtDeath →
    B.creedalJudgeOfLivingAndDeadTitle

/--
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
Bridge `1052`: supplies Paul VI's `CPG § 28` designation of grace-filled souls
beyond earthly death and explicit linkage of bodily reunion with death's final defeat.
-/
structure Bridge1052_CPG28PeopleOfGodBeyondDeath
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  graceSoulsAndReunionToCPG28 :
    B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true →
    B.newCreationAndAmen.heavenlyJerusalemAbolishesDeathMourningAndPain = true →
    B.cpg28PeopleOfGodBeyondDeathAndConqueredDeath

/--
@provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
Bridge `1053`: supplies Paul VI's `CPG § 29` citation of the heavenly Church, graduated
angelic association in Christ's governance, and saints' intercession cross-linked to `956`.
-/
structure Bridge1053_CPG29ChurchOfHeavenAndIntercession
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  heavenCommunionAndReignToCPG29 :
    B.particularAndHeaven.heavenAspectHeld .unmediatedIntuitiveEssenceVision →
    B.particularAndHeaven.blessedJoyfullyFulfillGodWillAndReignWithChrist = true →
    B.cpg29ChurchOfHeavenAndAngelicGovernanceDegrees

/--
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
Bridge `1055`: supplies the explicit saintly-communion principle (`CCC 958`,
cross-referenced in `1032`'s margin) grounding suffrages and mercy commendation.
-/
structure Bridge1055_CommunionOfSaintsMercyCommendation
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  suffragesToCommunionOfSaintsPrinciple :
    B.purgatoryHellJudgment.suffrageEucharistCfg.isValid = true →
    B.purgatoryHellJudgment.suffrageModeActive .eucharisticSacrifice →
    B.communionOfSaintsPrincipleForMercyCommendation

/--
@provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
Bridge `1056`: supplies the explicit `GCD 69` General Catechetical Directory citation
characterizing perpetual spiritual death absent from `1033..1036`.
-/
structure Bridge1056_GCD69LamentableEternalDeath
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  hellWarningsToGCD69Formula :
    B.purgatoryHellJudgment.eschatology.hellIsRealPossibleState = true →
    B.purgatoryHellJudgment.gehennaWarnsOfSoulAndBodyLossForFinalUnbelief = true →
    B.gcd69SadAndLamentableRealityOfEternalDeath

/--
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
Bridge `1058`: supplies the prayer petition against separation, the explicit denial
of self-salvation, and `Mt 19:26` divine omnipotence beyond `1037`'s Roman Canon citation.
-/
structure Bridge1058_NoSelfSalvationAndMt19_26
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  nonPredestinationAndMercyLiturgyToMt19_26 :
    B.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true →
    B.purgatoryHellJudgment.mercyLiturgyEucharistCfg.isValid = true →
    B.noSelfSalvationAndMt19_26AllThingsPossible

/--
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Bridge `1059`: supplies the explicit conciliar citation (Lyons II `1274`, `DS 859`,
and Trent `DS 1549`) and bodily tribunal-accounting formula absent from `1038..1039`.
-/
structure Bridge1059_LyonsIIDS859TribunalAccounting
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  universalJudgmentToLyonsIIDS859 :
    B.purgatoryHellJudgment.eschatology.bodilyResurrectionAllDead = true →
    B.purgatoryHellJudgment.truthOfGodRelationshipAndStewardshipLaidBare = true →
    B.lyonsIIDS859TribunalBodilyDeedsAccounting

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for `B33` (`1051..1053, 1055..1056, 1058..1059`).
-/
structure LifeEverlastingInBriefBridges
    (B : LifeEverlastingAndAmenBodyDoctrine) : Prop where
  b1051 : Bridge1051_CreedalJudgeOfLivingAndDead B
  b1052 : Bridge1052_CPG28PeopleOfGodBeyondDeath B
  b1053 : Bridge1053_CPG29ChurchOfHeavenAndIntercession B
  b1055 : Bridge1055_CommunionOfSaintsMercyCommendation B
  b1056 : Bridge1056_GCD69LamentableEternalDeath B
  b1058 : Bridge1058_NoSelfSalvationAndMt19_26 B
  b1059 : Bridge1059_LyonsIIDS859TribunalAccounting B

/-! ### Direct Entailments (`1054, 1057, 1060`), Direct Cores, & Bridged Entailments -/

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
Direct Body core of `CCC 1051` (zero external bridges).
-/
theorem body_directly_entails_inBrief1051_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.particularAndHeaven.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    B.particularAndHeaven.eschatology.particularTiming = .particularAtDeath :=
  ⟨B.particularAndHeaven.deathClosesTimeForAcceptingOrRejectingGrace.2.2,
   B.particularAndHeaven.immediateParticularJudgmentRefersLifeToChristLove.1⟩

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
Full entailment of `CCC 1051` isolating `Bridge1051_CreedalJudgeOfLivingAndDead`.
-/
theorem body_entails_inBrief1051 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1051_CreedalJudgeOfLivingAndDead B) :
    InBrief1051 B :=
  have hc := body_directly_entails_inBrief1051_core B
  { particularJudgmentByJudgeOfLivingAndDead :=
      ⟨hc.1, hc.2, hbr.particularJudgmentToCreedalJudgeTitle hc.1 hc.2⟩ }

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
Direct Body core of `CCC 1052` (zero external bridges).
-/
theorem body_directly_entails_inBrief1052_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.particularAndHeaven.graceLife.isActive = true ∧
    B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true ∧
    B.newCreationAndAmen.heavenlyJerusalemAbolishesDeathMourningAndPain = true :=
  ⟨B.particularAndHeaven.immediateParticularJudgmentRefersLifeToChristLove.2.2.1,
   B.purgatoryHellJudgment.resurrectionOfJustAndUnjustPrecedesLastJudgment.2.2.2,
   B.bodyAndAmenFlagsHold.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
Full entailment of `CCC 1052` isolating `Bridge1052_CPG28PeopleOfGodBeyondDeath`.
-/
theorem body_entails_inBrief1052 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1052_CPG28PeopleOfGodBeyondDeath B) :
    InBrief1052 B :=
  have hc := body_directly_entails_inBrief1052_core B
  { peopleOfGodBeyondDeathAndBodyReunion :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.graceSoulsAndReunionToCPG28 hc.2.1 hc.2.2⟩ }

/--
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
Direct Body core of `CCC 1053` (zero external bridges).
-/
theorem body_directly_entails_inBrief1053_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.particularAndHeaven.heavenAspectHeld .unmediatedIntuitiveEssenceVision ∧
    B.particularAndHeaven.heavenAspectHeld .triuneMaryAngelsSaintsCommunion ∧
    B.particularAndHeaven.blessedJoyfullyFulfillGodWillAndReignWithChrist = true :=
  ⟨B.particularAndHeaven.allFiveHeavenAspectsHeld .unmediatedIntuitiveEssenceVision,
   B.particularAndHeaven.allFiveHeavenAspectsHeld .triuneMaryAngelsSaintsCommunion,
   B.bodyAndAmenFlagsHold.2.2.2.2.1⟩

/--
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
Full entailment of `CCC 1053` isolating `Bridge1053_CPG29ChurchOfHeavenAndIntercession`.
-/
theorem body_entails_inBrief1053 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1053_CPG29ChurchOfHeavenAndIntercession B) :
    InBrief1053 B :=
  have hc := body_directly_entails_inBrief1053_core B
  { churchOfHeavenVisionAndAngelicGovernanceDegrees :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.heavenCommunionAndReignToCPG29 hc.1 hc.2.2⟩ }

/--
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 1030` directly entails `InBrief1054`
(imperfectly purified souls dying in grace are assured of salvation and purified
after death to enter God's eternal joy).
-/
theorem body_directly_entails_inBrief1054 (B : LifeEverlastingAndAmenBodyDoctrine) :
    InBrief1054 B :=
  have hpur := purgatory_assured_of_salvation_distinct_from_hell
  { imperfectlyPurifiedInGraceAssuredAndPurified :=
      ⟨B.purgatoryHellJudgment.imperfectlyPurifiedInGraceAssuredOfSalvation.2.1,
       hpur.1, hpur.2.1, hpur.2.2.1⟩ }

/--
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
Direct Body core of `CCC 1055` (zero external bridges).
-/
theorem body_directly_entails_inBrief1055_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.purgatoryHellJudgment.suffrageEucharistCfg.sacrament = .eucharist ∧
    B.purgatoryHellJudgment.suffrageEucharistCfg.isValid = true ∧
    B.purgatoryHellJudgment.suffrageModeActive .eucharisticSacrifice ∧
    B.purgatoryHellJudgment.suffrageModeActive .commemorativePrayerForDead :=
  have hs := B.purgatoryHellJudgment.churchOffersEucharisticSuffragesAndPenancesForDead
  ⟨hs.1, hs.2.1, hs.2.2.2.2 .eucharisticSacrifice, hs.2.2.2.2 .commemorativePrayerForDead⟩

/--
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
Full entailment of `CCC 1055` isolating `Bridge1055_CommunionOfSaintsMercyCommendation`.
-/
theorem body_entails_inBrief1055 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1055_CommunionOfSaintsMercyCommendation B) :
    InBrief1055 B :=
  have hc := body_directly_entails_inBrief1055_core B
  { communionOfSaintsEucharisticSuffragesForDead :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.suffragesToCommunionOfSaintsPrinciple hc.2.1 hc.2.2.1⟩ }

/--
@provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
Direct Body core of `CCC 1056` (zero external bridges).
-/
theorem body_directly_entails_inBrief1056_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.purgatoryHellJudgment.eschatology.hellIsRealPossibleState = true ∧
    B.purgatoryHellJudgment.gehennaWarnsOfSoulAndBodyLossForFinalUnbelief = true :=
  ⟨B.purgatoryHellJudgment.hellExistenceEternityAndChiefPunishmentSeparation.1,
   B.bodyAndAmenFlagsHold.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
Full entailment of `CCC 1056` isolating `Bridge1056_GCD69LamentableEternalDeath`.
-/
theorem body_entails_inBrief1056 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1056_GCD69LamentableEternalDeath B) :
    InBrief1056 B :=
  have hc := body_directly_entails_inBrief1056_core B
  { christlikeEcclesialWarningOfEternalDeath :=
      ⟨hc.1, hc.2, hbr.hellWarningsToGCD69Formula hc.1 hc.2⟩ }

/--
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 1033, 1035` directly entail `InBrief1057`
(hell's principal punishment is eternal separation from God via free self-exclusion).
-/
theorem body_directly_entails_inBrief1057 (B : LifeEverlastingAndAmenBodyDoctrine) :
    InBrief1057 B :=
  have h1035 := B.purgatoryHellJudgment.hellExistenceEternityAndChiefPunishmentSeparation
  { eternalSeparationFromGodChiefPunishment :=
      ⟨h1035.1, h1035.2, B.purgatoryHellJudgment.hellIsDefinitiveFreeSelfExclusionViaMortalSin.2.1⟩ }

/--
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
Direct Body core of `CCC 1058` (zero external bridges).
-/
theorem body_directly_entails_inBrief1058_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true ∧
    B.purgatoryHellJudgment.mercyLiturgyEucharistCfg.isValid = true :=
  ⟨B.purgatoryHellJudgment.godPredestinesNoneToHellAndChurchPraysInEucharist.1,
   B.purgatoryHellJudgment.godPredestinesNoneToHellAndChurchPraysInEucharist.2.2.2.1⟩

/--
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
Full entailment of `CCC 1058` isolating `Bridge1058_NoSelfSalvationAndMt19_26`.
-/
theorem body_entails_inBrief1058 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1058_NoSelfSalvationAndMt19_26 B) :
    InBrief1058 B :=
  have hc := body_directly_entails_inBrief1058_core B
  { prayerForAllMenSavedAndDivineOmnipotence :=
      ⟨hc.1, hc.2, hbr.nonPredestinationAndMercyLiturgyToMt19_26 hc.1 hc.2⟩ }

/--
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Direct Body core of `CCC 1059` (zero external bridges).
-/
theorem body_directly_entails_inBrief1059_core (B : LifeEverlastingAndAmenBodyDoctrine) :
    B.purgatoryHellJudgment.eschatology.bodilyResurrectionAllDead = true ∧
    B.purgatoryHellJudgment.eschatology.soulReunitedWithOwnBody = true ∧
    B.purgatoryHellJudgment.eschatology.generalTiming = .generalFinalAtParousia ∧
    B.purgatoryHellJudgment.truthOfGodRelationshipAndStewardshipLaidBare = true :=
  have h38 := B.purgatoryHellJudgment.resurrectionOfJustAndUnjustPrecedesLastJudgment
  ⟨h38.2.2.1, h38.2.2.2, h38.1, B.bodyAndAmenFlagsHold.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Full entailment of `CCC 1059` isolating `Bridge1059_LyonsIIDS859TribunalAccounting`.
-/
theorem body_entails_inBrief1059 (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : Bridge1059_LyonsIIDS859TribunalAccounting B) :
    InBrief1059 B :=
  have hc := body_directly_entails_inBrief1059_core B
  { bodilyAppearanceBeforeChristTribunalForDeeds :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.universalJudgmentToLyonsIIDS859 hc.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 1042, 1047, 1050` directly entail
`InBrief1060` (end-of-time Kingdom fullness, glorified soul-body reign with Christ,
cosmic renewal, and Triune "all in all" eternity).
-/
theorem body_directly_entails_inBrief1060 (B : LifeEverlastingAndAmenBodyDoctrine) :
    InBrief1060 B :=
  { kingdomFullnessGlorifiedReignCosmicRenewalAndAllInAll :=
      ⟨B.newCreationAndAmen.kingdomFullnessGlorifiesJustAndRenewsUniverse.1,
       B.newCreationAndAmen.kingdomFullnessGlorifiesJustAndRenewsUniverse.2,
       B.bodyAndAmenFlagsHold.2.2.2.2.2.2.2.2.2.2.2.2.1,
       B.newCreationAndAmen.cleansedEnterpriseFruitsReturnedInTriuneAllInAll.2.2⟩ }

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Master entailment deriving `B33InBrief B` (`CCC 1051..1060`) from Body doctrine plus
explicit unassumed bridge hypotheses (and zero bridges for `1054, 1057, 1060`).
-/
theorem body_entails_b33_inBrief (B : LifeEverlastingAndAmenBodyDoctrine)
    (hbr : LifeEverlastingInBriefBridges B) :
    B33InBrief B :=
  { ib1051 := body_entails_inBrief1051 B hbr.b1051
    ib1052 := body_entails_inBrief1052 B hbr.b1052
    ib1053 := body_entails_inBrief1053 B hbr.b1053
    ib1054 := body_directly_entails_inBrief1054 B
    ib1055 := body_entails_inBrief1055 B hbr.b1055
    ib1056 := body_entails_inBrief1056 B hbr.b1056
    ib1057 := body_directly_entails_inBrief1057 B
    ib1058 := body_entails_inBrief1058 B hbr.b1058
    ib1059 := body_entails_inBrief1059 B hbr.b1059
    ib1060 := body_directly_entails_inBrief1060 B }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessHeavenEntity where
  | transcendentGodEssence
  | glorifiedHumanSoul
  | holyAngelWitness
  deriving DecidableEq, Repr, BEq

private def witnessHeavenAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessHeavenEntity
  isCreator := fun e => e = .transcendentGodEssence
  isCreature := fun e => e = .glorifiedHumanSoul ∨ e = .holyAngelWitness
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .transcendentGodEssence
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

private def witnessHeavenTrinity : TrinitarianOntology where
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

private def witnessHeavenEcclesial : EcclesialCommunion where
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

private def witnessHeavenEschatology : EschatologicalJudgment where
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

private def mkHeavenSacramentCfg (k : SacramentKind) (signLabel : String) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := .priest
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "eternalLifeSacrament"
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

private def mkHeavenGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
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

private def mkHeavenEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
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
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Constructive inhabited model witness for `LifeEverlastingAndAmenBodyDoctrine` with
multi-element carriers (`|WitnessHeavenEntity| = 3`, `|Community| = 2`,
`|JudgmentKind| = 2`, `|ParticularOutcome| = 3`, `|FinalEschatologicalState| = 2`,
`|ViaticumTransitionSacrament| = 3`, `|HeavenBeatitudeAspect| = 5`,
`|SuffragePracticeMode| = 4`, `|DamnationCausalityAccount| = 3`, `|CreedalAmenDimension| = 5`),
satisfying all Body and Creedal *Amen* assertions (`CCC 1020..1050, 1061..1065`) while
setting all seven unassumed *In Brief* bridge slots (`1051..1053, 1055..1056, 1058..1059`)
strictly to `False`.
-/
def canonicalLifeEverlastingWitness : LifeEverlastingAndAmenBodyDoctrine where
  particularAndHeaven :=
    { eschatology := witnessHeavenEschatology
      trinity := witnessHeavenTrinity
      analogical := witnessHeavenAnalogical
      creatorProfile :=
        { label := "EternalBeatificGodhead"
          isInfinite := true
          isSimple := true
          isEternal := true }
      penanceCfg := mkHeavenSacramentCfg .penance "contritionAndAbsolution"
      anointingCfg := mkHeavenSacramentCfg .anointingOfSick "blessedOil"
      viaticumEucharistCfg := mkHeavenSacramentCfg .eucharist "breadAndWineViaticum"
      graceLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      graceWindowFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      loveJudgmentAct :=
        mkHeavenGoodAct "supernaturalCharityLoveOfGodAndNeighbor" "beatificUnion" "deathHour"
      graceRejectionAct :=
        mkHeavenEvilAct "finalRefusalOfGrace" "selfExclusion" "endOfEarthlyTime"
      godEssenceEntity := .transcendentGodEssence
      blessedSoulEntity := .glorifiedHumanSoul
      angelicCreatureEntity := .holyAngelWitness
      viaticumRiteActive := fun _ => True
      heavenAspectHeld := fun _ => True
      dyingUnitesDeathToChristWithFinalSacraments :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      allThreeViaticumRitesActive := fun _ => trivial
      deathClosesTimeForAcceptingOrRejectingGrace := ⟨rfl, rfl, rfl⟩
      lazarusAndGoodThiefAttestImmediateDifferentiatedDestiny := true
      immediateParticularJudgmentRefersLifeToChristLove :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      benedictusDeusUnmediatedFaceToFaceVisionSinceAscension :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, trivial, (by intro h; cases h)⟩
      heavenIsPerfectCommunionWithTrinityMaryAngelsSaints :=
        ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
      electRetainPersonalIdentityAndNameInChrist := true
      christDeathResurrectionOpenedHeavenlyGlorification := true
      scripturalImagesPointBeyondUnderstanding := true
      transcendentGodGrantsCapacityForImmediateVision := ⟨rfl, rfl, rfl⟩
      blessedJoyfullyFulfillGodWillAndReignWithChrist := true
      allFiveHeavenAspectsHeld := fun _ => trivial }
  purgatoryHellJudgment :=
    { eschatology := witnessHeavenEschatology
      suffrageEucharistCfg := mkHeavenSacramentCfg .eucharist "eucharisticSuffrageOblation"
      mercyLiturgyEucharistCfg := mkHeavenSacramentCfg .eucharist "romanCanonMercyOblation"
      destinyFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      vigilantConversionAct :=
        mkHeavenGoodAct "enterNarrowGateAndWatch" "persevereInGrace" "conversionCall"
      neighborMercyAct :=
        mkHeavenGoodAct "servePoorLittleOnes" "charityInChrist" "lastJudgment"
      unrepentedMortalSinAct :=
        mkHeavenEvilAct "persistInUnrepentedMortalSin" "rejectMercy" "finalImpenitence"
      suffrageModeActive := fun _ => True
      damnationAccountHeld := fun a => a = .freeSelfExclusionByUnrepentedMortalSin
      imperfectlyPurifiedInGraceAssuredOfSalvation := ⟨rfl, rfl, rfl⟩
      purgatoryDistinctFromDamnedPunishmentAndCleansesLesserFaults := rfl
      churchOffersEucharisticSuffragesAndPenancesForDead :=
        ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
      hellIsDefinitiveFreeSelfExclusionViaMortalSin :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      gehennaWarnsOfSoulAndBodyLossForFinalUnbelief := true
      hellExistenceEternityAndChiefPunishmentSeparation := ⟨rfl, rfl⟩
      hellWarningsDemandFreedomResponsibilityAndConstantVigilance := ⟨rfl, rfl, rfl⟩
      godPredestinesNoneToHellAndChurchPraysInEucharist :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a hbad ha => by subst ha; cases hbad⟩
      resurrectionOfJustAndUnjustPrecedesLastJudgment := ⟨rfl, rfl, rfl, rfl⟩
      truthOfGodRelationshipAndStewardshipLaidBare := true
      fatherDeterminesHourAndSonPronouncesFinalCosmicMeaning := rfl
      providenceJusticeTriumphAndLoveStrongerThanDeath := true
      lastJudgmentCallsToConversionHolyFearAndBlessedHope := true }
  newCreationAndAmen :=
    { eschatology := witnessHeavenEschatology
      ecclesial := witnessHeavenEcclesial
      trinity := witnessHeavenTrinity
      doxologyEucharistCfg := mkHeavenSacramentCfg .eucharist "greatDoxologyAmen"
      temporalDevelopmentAct :=
        mkHeavenGoodAct "orderHumanSocietyJustly" "prepareCleansedCreationFruits" "earthlyPilgrimage"
      baptismalLifeAmenAct :=
        mkHeavenGoodAct "liveBaptismalFaithObediently" "sayAmenInDailyLife" "creedalMirror"
      credalContradictionAct :=
        mkHeavenEvilAct "contradictBaptismalCredoBySin" "rejectGodCommands" "unfaithfulLife"
      pastoralAnchors := lifeEverlastingPastoralAnchors
      amenDimensionHeld := fun _ => True
      kingdomFullnessGlorifiesJustAndRenewsUniverse := ⟨rfl, rfl⟩
      newHeavensAndNewEarthSumsUpAllInChrist := true
      heavenlyJerusalemAbolishesDeathMourningAndPain := true
      ecclesialSacramentOfUnityConsummatedWithoutSin := ⟨rfl, rfl⟩
      materialCreationSetFreeFromDecayWithRedeemedBodies := true
      visibleUniverseRestoredToServiceOfJustInChrist := true
      unknownMomentAndModePassesSinDistortedFigure := true
      newEarthExpectancySpursYetDistinguishesEarthlyProgress := ⟨rfl, rfl, rfl⟩
      cleansedEnterpriseFruitsReturnedInTriuneAllInAll :=
        ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl⟩
      creedAndApocalypseEndWithLiturgicalAmen := true
      hebrewAmenRootLinksGodFidelityAndBelieverTrust := true
      godOfAmenAndChristRepeatedAmenSealAuthority := true
      finalAmenEchoesBaptismalCredoInEverydayObedience := ⟨rfl, rfl, rfl, rfl, rfl⟩
      christIsDefinitiveAmenCompletingOurAmenInEucharist := ⟨rfl, rfl, rfl, rfl⟩
      pastoralIdsExact := rfl
      allFiveAmenDimensionsHeld := fun _ => trivial }
  creedalJudgeOfLivingAndDeadTitle := False
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath := False
  cpg29ChurchOfHeavenAndAngelicGovernanceDegrees := False
  communionOfSaintsPrincipleForMercyCommendation := False
  gcd69SadAndLamentableRealityOfEternalDeath := False
  noSelfSalvationAndMt19_26AllThingsPossible := False
  lyonsIIDS859TribunalBodilyDeedsAccounting := False
  sharedEschatologyAligned := ⟨rfl, rfl⟩
  sharedTrinityAligned := rfl
  bodyAndAmenFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY
@provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalLifeEverlastingWitness`:
1. Multi-element domain distinctness (`|D| > 1`) across Creator/Soul/Angel entities,
   Ecclesial communities, Judgment timings, Particular outcomes, Final states,
   `CreedalAmenDimension`, and distinct `MoralAct` objects;
2. Direct *In Brief* entailments (`InBrief1054, InBrief1057, InBrief1060`) and all
   `7` direct Body cores (`1051..1053, 1055..1056, 1058..1059`) hold constructively
   with zero bridges;
3. Bridge-dependent *In Brief* conclusions (`1051, 1052, 1053, 1055, 1056, 1058, 1059`)
   strictly fail without their explicit unassumed bridge hypotheses.
-/
theorem canonicalLifeEverlastingWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalLifeEverlastingWitness.particularAndHeaven.analogical.Entity, e1 ≠ e2) ∧
    (canonicalLifeEverlastingWitness.newCreationAndAmen.ecclesial.catholicChurch ≠
      canonicalLifeEverlastingWitness.newCreationAndAmen.ecclesial.separatedCommunity) ∧
    (canonicalLifeEverlastingWitness.purgatoryHellJudgment.eschatology.particularTiming ≠
      canonicalLifeEverlastingWitness.purgatoryHellJudgment.eschatology.generalTiming) ∧
    (CreedalAmenDimension.biblicalAndLiturgicalClosure ≠ .christDefinitiveAmenInGreatDoxology) ∧
    (canonicalLifeEverlastingWitness.newCreationAndAmen.baptismalLifeAmenAct ≠
      canonicalLifeEverlastingWitness.newCreationAndAmen.credalContradictionAct) ∧
    (InBrief1054 canonicalLifeEverlastingWitness ∧
     InBrief1057 canonicalLifeEverlastingWitness ∧
     InBrief1060 canonicalLifeEverlastingWitness) ∧
    (canonicalLifeEverlastingWitness.purgatoryHellJudgment.suffrageEucharistCfg.isValid = true ∧
      canonicalLifeEverlastingWitness.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true) ∧
    (¬ InBrief1051 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1052 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1053 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1055 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1056 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1058 canonicalLifeEverlastingWitness ∧
     ¬ InBrief1059 canonicalLifeEverlastingWitness) := by
  have hesch := lifeEverlasting_particular_purgatory_and_non_predestination
    canonicalLifeEverlastingWitness
  have hsac := lifeEverlasting_sacraments_analogical_vision_and_ecclesial_consummation
    canonicalLifeEverlastingWitness false
  have hdeo := lifeEverlasting_deontic_duties_and_creedal_amen
    canonicalLifeEverlastingWitness
  have hc55 := body_directly_entails_inBrief1055_core canonicalLifeEverlastingWitness
  have hc58 := body_directly_entails_inBrief1058_core canonicalLifeEverlastingWitness
  refine ⟨⟨WitnessHeavenEntity.transcendentGodEssence,
      WitnessHeavenEntity.glorifiedHumanSoul, hsac.2.1.1⟩,
    hsac.2.2.1, hesch.1.1, (by intro h; cases h), ?_,
    ⟨body_directly_entails_inBrief1054 canonicalLifeEverlastingWitness,
     body_directly_entails_inBrief1057 canonicalLifeEverlastingWitness,
     body_directly_entails_inBrief1060 canonicalLifeEverlastingWitness⟩,
    ⟨hc55.2.1, hc58.1⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    have hgood : ObjectiveMorality.morallyGood = .morallyEvil := by
      calc ObjectiveMorality.morallyGood
          = canonicalLifeEverlastingWitness.newCreationAndAmen.baptismalLifeAmenAct.evaluateObjective :=
              hdeo.1.2.2.2.symm
        _ = canonicalLifeEverlastingWitness.newCreationAndAmen.credalContradictionAct.evaluateObjective := by
              rw [heq]
        _ = ObjectiveMorality.morallyEvil := hdeo.2.1.2
    cases hgood
  · intro h51; exact h51.particularJudgmentByJudgeOfLivingAndDead.2.2
  · intro h52; exact h52.peopleOfGodBeyondDeathAndBodyReunion.2.2.2
  · intro h53; exact h53.churchOfHeavenVisionAndAngelicGovernanceDegrees.2.2.2
  · intro h55; exact h55.communionOfSaintsEucharisticSuffragesForDead.2.2.2.2
  · intro h56; exact h56.christlikeEcclesialWarningOfEternalDeath.2.2
  · intro h58; exact h58.prayerForAllMenSavedAndDivineOmnipotence.2.2
  · intro h59; exact h59.bodilyAppearanceBeforeChristTribunalForDeeds.2.2.2.2

end FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen
