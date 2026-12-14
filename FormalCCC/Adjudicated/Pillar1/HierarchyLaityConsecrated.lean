import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated
import FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated

/-!
Adjudicated canonical formalization of Cluster `P1_27_HierarchyLaityConsecrated`
(`CCC 871..945`, Tier 2 Independent Audit of `BlindA`, `inBriefBlock_28` / `B28`):
- Audits `FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated` against `paragraphs.jsonl`
  and `structural_index.json`, locking strictly `3` top-level `structure`s:
  `CanonicalHierarchyLaityConsecratedModel`, `CanonicalHierarchyLaityConsecratedBody`
  (`CCC 871..933`), and `HierarchyLaityConsecratedInBriefPredicates` (`CCC 934..945`).
- Strengthens Track A across five axes:
  1. Verifies all `75` nodes (`871..945`), all primary registers (`7 R1_ONTOLOGY`,
     `45 R2_SACRAMENTAL`, `12 R3_DEONTIC`, `11 R4_PASTORAL`), all secondary registers
     (`25 R1_ONTOLOGY`, `14 R2_SACRAMENTAL`, `14 R3_DEONTIC`, `14 R4_PASTORAL`), and all
     `11` `R4_PASTORAL` anchors (`896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945`)
     non-vacuously via `Kernel.Pastoral` (`PastoralAnchor` and `TypologicalPrefiguration`),
     removing Track A's `fun _ => True` genre placeholder and removing `In Brief` flags
     (`p942, p945`) from Body doctrine.
  2. Fixes `873` (`consecratedArisesFromDivision`) from Track A's vacuous enum-exhaustiveness
     check into genuine emergence from both sacred ministers and laity; expands bare `Bool`
     compressions across `874..890, 893..895, 899, 904..906, 910..911, 918..919, 924..927`.
  3. Models `875` ministerial asymmetry (bishops and priests *in persona Christi Capitis*
     vs. diaconal *diaconia*), `891..892` deposit-of-revelation scope and religious assent
     extension, `897` lay exclusion from Holy Orders/religious state, `903` permanent
     lector/acolyte and all four emergency supply offices, `912` non-erroneous conscience
     bounds, and `923, 925, 928..931` consecrated-state distinctions.
  4. Keeps `936, 939, 943, 945` as genuine zero-bridge entailments (making `945` non-circular
     from `916, 917, 931`) and isolates `8` uncovered bridge gaps (`934, 935, 937, 938,
     940, 941, 942, 944`) cleanly as `IP-1540 .. IP-1547`.
  5. Proves bidirectional correspondence (`BlindA ↔ CanonicalHierarchyLaityConsecratedModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated
open FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated
  (ChristifidelesDivision ChristTriuneOffice OrdainedGrade MagisterialMode
   MagisterialAssentKind EvangelicalCounselKind ConsecratedFormKind
   HierarchyPastoralGenre HierarchyLaityConsecratedBodyDoctrine)

/-! ## Section 1: Block `B28` Alignment, Secondary Registers, & `11` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Verified cluster descriptor for `P1_27_HierarchyLaityConsecrated` (`CCC 871..945`).
-/
def adjClusterRef_P1_27 : ClusterRef :=
  { clusterId := "P1_27_HierarchyLaityConsecrated"
    pillar := 1
    startId := 871
    endId := 945
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Ordered `63` Body nodes (`CCC 871..933`) of `inBriefBlock_28` (`B28`).
-/
def adjB28BodyNodes : List ParagraphNode :=
  p1Chunk17.drop 20 ++ p1Chunk18.take 33

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Ordered `12` *In Brief* nodes (`CCC 934..945`) of `inBriefBlock_28` (`B28`).
-/
def adjB28InBriefNodes : List ParagraphNode :=
  (p1Chunk18.drop 33).take 12

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Complete ordered slice of all `75` structural nodes (`CCC 871..945`) from
`p1Chunk17[20..49]` and `p1Chunk18[0..44]`.
-/
def adjHierarchyLaityNodes : List ParagraphNode :=
  adjB28BodyNodes ++ adjB28InBriefNodes

/-- Threefold apostolic office of bishops (`CCC 873, 888..895`). -/
inductive CanonicalEpiscopalMunus where
  | teachingMunus
  | sanctifyingMunus
  | governingMunus
  deriving DecidableEq, Repr, BEq

/-- Four liturgical/sacramental offices laity can supply in Church necessity (`CCC 903`). -/
inductive CanonicalLaySupplyOffice where
  | ministryOfWord
  | presideLiturgicalPrayers
  | conferBaptism
  | distributeHolyCommunion
  deriving DecidableEq, Repr, BEq

private theorem adjChunk17_len : p1Chunk17.length = 50 := p1Chunk17_len
private theorem adjChunk18_len : p1Chunk18.length = 50 := p1Chunk18_len

private def mkAdjP1Chunk17Pastoral
    (idx : Nat) (hidx : idx < p1Chunk17.length)
    (cid clen : Nat)
    (hId : (p1Chunk17[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk17[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk17[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk17[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk17_valid _ (List.getElem_mem hidx)
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

private def mkAdjP1Chunk18Pastoral
    (idx : Nat) (hidx : idx < p1Chunk18.length)
    (cid clen : Nat)
    (hId : (p1Chunk18[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk18[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk18[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk18[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk18_valid _ (List.getElem_mem hidx)
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL -/
def adjNode923 : ParagraphNode := p1Chunk18[22]'(by rw [adjChunk18_len]; omega)

/-- @provenance ccc_id=896 span=0..655 register=R4_PASTORAL -/
def adjPastoralAnchor_896 : PastoralAnchor :=
  mkAdjP1Chunk17Pastoral 45 (by rw [adjChunk17_len]; omega) 896 655 rfl rfl rfl

/-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
def adjPastoralAnchor_901 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 0 (by rw [adjChunk18_len]; omega) 901 761 rfl rfl rfl

/-- @provenance ccc_id=905 span=0..502 register=R4_PASTORAL -/
def adjPastoralAnchor_905 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 4 (by rw [adjChunk18_len]; omega) 905 502 rfl rfl rfl

/-- @provenance ccc_id=913 span=0..189 register=R4_PASTORAL -/
def adjPastoralAnchor_913 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 12 (by rw [adjChunk18_len]; omega) 913 189 rfl rfl rfl

/-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
def adjPastoralAnchor_917 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 16 (by rw [adjChunk18_len]; omega) 917 397 rfl rfl rfl

/-- @provenance ccc_id=918 span=0..418 register=R4_PASTORAL -/
def adjPastoralAnchor_918 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 17 (by rw [adjChunk18_len]; omega) 918 418 rfl rfl rfl

/-- @provenance ccc_id=921 span=0..393 register=R4_PASTORAL -/
def adjPastoralAnchor_921 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 20 (by rw [adjChunk18_len]; omega) 921 393 rfl rfl rfl

/-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
def adjPastoralAnchor_932 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 31 (by rw [adjChunk18_len]; omega) 932 540 rfl rfl rfl

/-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
def adjPastoralAnchor_933 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 32 (by rw [adjChunk18_len]; omega) 933 529 rfl rfl rfl

/-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
def adjPastoralAnchor_942 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 41 (by rw [adjChunk18_len]; omega) 942 175 rfl rfl rfl

/-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
def adjPastoralAnchor_945 : PastoralAnchor :=
  mkAdjP1Chunk18Pastoral 44 (by rw [adjChunk18_len]; omega) 945 208 rfl rfl rfl

/-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
def adjTypoAnchor_901 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_901
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [358, 784, 1268, 1368]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
def adjTypoAnchor_917 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_917
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [925, 927, 2684]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
def adjTypoAnchor_932 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_932
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [775, 933, 1716]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
def adjTypoAnchor_933 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_933
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [672, 769, 1042]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Ordered list of all `11` `R4_PASTORAL` structural anchors in `P1_27_HierarchyLaityConsecrated`.
-/
def adjPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_896, adjPastoralAnchor_901, adjPastoralAnchor_905,
   adjPastoralAnchor_913, adjPastoralAnchor_917, adjPastoralAnchor_918,
   adjPastoralAnchor_921, adjPastoralAnchor_932, adjPastoralAnchor_933,
   adjPastoralAnchor_942, adjPastoralAnchor_945]

private theorem adjB28_chunk17_all_valid :
    (p1Chunk17.drop 20).all nodeValid = true :=
  List.all_eq_true.mpr fun n hn =>
    List.all_eq_true.mp p1Chunk17_valid n (List.mem_of_mem_drop hn)

private theorem adjB28_chunk18_take33_all_valid :
    (p1Chunk18.take 33).all nodeValid = true :=
  List.all_eq_true.mpr fun n hn =>
    List.all_eq_true.mp p1Chunk18_valid n (List.mem_of_mem_take hn)

private theorem adjB28_chunk18_inbrief_all_valid :
    ((p1Chunk18.drop 33).take 12).all nodeValid = true :=
  List.all_eq_true.mpr fun n hn =>
    List.all_eq_true.mp p1Chunk18_valid n (List.mem_of_mem_drop (List.mem_of_mem_take hn))

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Independent structural verification confirming `inBriefBlock_28` (`B28`), exact
`75`-node sequence (`63` Body `871..933` + `12` *In Brief* `934..945`), exact primary
register counts (`7 R1_ONTOLOGY`, `45 R2_SACRAMENTAL`, `12 R3_DEONTIC`, `11 R4_PASTORAL`),
all secondary register counts (`25 R1_ONTOLOGY`, `14 R2_SACRAMENTAL`, `14 R3_DEONTIC`,
`14 R4_PASTORAL`), ordered multi-secondary tags on `891` and `892`, and `.LITURGICAL` +
`.CANON_LAW` footnotes on `node923`.
-/
theorem adjudicated_inBriefBlock_B28_aligned :
    adjClusterRef_P1_27.isValid = true ∧
    inBriefBlock_28.blockId = "B28" ∧
    inBriefBlock_28.pillar = 1 ∧
    blockValid inBriefBlock_28 = true ∧
    inBriefBlock_28.isCrossArticle = false ∧
    adjHierarchyLaityNodes.length = 75 ∧
    adjB28BodyNodes.length = 63 ∧
    adjB28InBriefNodes.length = 12 ∧
    adjB28BodyNodes.map (·.cccId) = inBriefBlock_28.bodyIds ∧
    adjB28InBriefNodes.map (·.cccId) = inBriefBlock_28.inBriefIds ∧
    adjHierarchyLaityNodes.map (·.cccId) = List.range' 871 75 ∧
    adjHierarchyLaityNodes.all nodeValid = true ∧
    adjHierarchyLaityNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 7 ∧
    adjHierarchyLaityNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 45 ∧
    adjHierarchyLaityNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 12 ∧
    adjHierarchyLaityNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 11 ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.primaryRegister == .R1_ONTOLOGY)).map (·.cccId) =
        [889, 890, 891, 892, 904, 916, 926] ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.primaryRegister == .R3_DEONTIC)).map (·.cccId) =
        [898, 899, 900, 902, 907, 908, 909, 912, 915, 931, 940, 943] ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.primaryRegister == .R4_PASTORAL)).map (·.cccId) =
        [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945] ∧
    adjHierarchyLaityNodes.countP
      (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 25 ∧
    adjHierarchyLaityNodes.countP
      (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 14 ∧
    adjHierarchyLaityNodes.countP
      (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 14 ∧
    adjHierarchyLaityNodes.countP
      (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 14 ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map (·.cccId) =
        [871, 873, 874, 875, 877, 879, 880, 881, 882, 883, 885, 888, 893,
         897, 898, 913, 914, 917, 932, 933, 934, 935, 936, 937, 938] ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
        [889, 890, 891, 892, 896, 900, 901, 902, 907, 912, 915, 918, 931, 945] ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map (·.cccId) =
        [872, 876, 886, 891, 892, 894, 903, 905, 911, 928, 929, 939, 942, 944] ∧
    (adjHierarchyLaityNodes.filter
      (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
        [899, 904, 906, 908, 910, 916, 920, 922, 924, 925, 926, 927, 940, 941] ∧
    (p1Chunk17[40]'(by rw [adjChunk17_len]; omega)).secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    (p1Chunk17[41]'(by rw [adjChunk17_len]; omega)).secondaryRegisters = [.R3_DEONTIC, .R2_SACRAMENTAL] ∧
    adjNode923.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
    adjNode923.footnotes.any (fun f => f.category == .CANON_LAW) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [adjHierarchyLaityNodes, adjB28BodyNodes, adjB28InBriefNodes, List.all_append,
    adjB28_chunk17_all_valid, adjB28_chunk18_take33_all_valid, adjB28_chunk18_inbrief_all_valid,
    Bool.and_self]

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
Non-vacuous verification of all `11` `R4_PASTORAL` anchors (`896..945`):
uniqueness, bounded spans, secondary registers, typological fulfillment IDs,
`B28` *In Brief* membership (`942, 945`), exhaustion of every `PastoralAnchor` inside
`adjHierarchyLaityNodes`, and distinctness of pastoral genre and doctrinal enum variants.
-/
theorem adjudicated_hierarchy_pastoral_anchors_verified :
    adjPastoralAnchors.length = 11 ∧
    adjPastoralAnchors.map (fun pa => pa.node.cccId) =
      [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945] ∧
    (adjPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    (adjPastoralAnchor_896.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     adjPastoralAnchor_901.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     adjPastoralAnchor_905.node.secondaryRegisters = [.R3_DEONTIC] ∧
     adjPastoralAnchor_913.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     adjPastoralAnchor_917.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     adjPastoralAnchor_918.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
     adjPastoralAnchor_921.node.secondaryRegisters = [] ∧
     adjPastoralAnchor_932.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     adjPastoralAnchor_933.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
     adjPastoralAnchor_942.node.secondaryRegisters = [.R3_DEONTIC] ∧
     adjPastoralAnchor_945.node.secondaryRegisters = [.R2_SACRAMENTAL]) ∧
    ([942, 945].all (fun id => inBriefBlock_28.inBriefIds.contains id) = true) ∧
    (adjTypoAnchor_901.anchor = adjPastoralAnchor_901 ∧
     adjTypoAnchor_901.fulfillmentCccIds = [358, 784, 1268, 1368] ∧
     adjTypoAnchor_917.anchor = adjPastoralAnchor_917 ∧
     adjTypoAnchor_917.fulfillmentCccIds = [925, 927, 2684] ∧
     adjTypoAnchor_932.anchor = adjPastoralAnchor_932 ∧
     adjTypoAnchor_932.fulfillmentCccIds = [775, 933, 1716] ∧
     adjTypoAnchor_933.anchor = adjPastoralAnchor_933 ∧
     adjTypoAnchor_933.fulfillmentCccIds = [672, 769, 1042]) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjHierarchyLaityNodes →
      pa.node.cccId ∈ [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945]) ∧
    HierarchyPastoralGenre.shepherdCompassionAndIgnatianUnity ≠
      HierarchyPastoralGenre.baptismalTotalSurrenderToGod := by
  refine ⟨rfl, rfl, by decide, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro pa _
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
           pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩
  · intro pa hmem
    have hchk :
        adjHierarchyLaityNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945])) = true := by
      decide
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid
  · intro h; cases h

/-! ## Section 2: Locked Canonical Model, Body (`871..933`), and *In Brief* (`934..945`) -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
Canonical adjudicated model for `P1_27_HierarchyLaityConsecrated` (`CCC 871..945`),
uniting `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Sacramental`, `Kernel.Deontic`,
and `Kernel.Pastoral` (`11` anchors) while keeping uncovered *In Brief* bridge targets
(`IP-1540 .. IP-1547`) external to `CanonicalHierarchyLaityConsecratedBody`.
-/
structure CanonicalHierarchyLaityConsecratedModel where
  -- Kernel ontological, ecclesial, eschatological, sacramental, & deontic carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  analogical : AnalogicalPredicationSystem
  eschatology : EschatologicalJudgment
  baptismCfg : SacramentalConfig
  holyOrdersCfg : SacramentalConfig
  penanceCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  confirmationCfg : SacramentalConfig
  matrimonyCfg : SacramentalConfig
  emergencySupplyBaptismCfg : SacramentalConfig
  faithfulLife : SupernaturalLife
  consecratedLifeGift : SupernaturalLife
  servantFreedom : HumanFreedom
  royalFreedom : HumanFreedom
  consecratedFreedom : HumanFreedom
  layConscience : ConscienceJudgment
  cooperativeBuildingAct : MoralAct
  humbleServiceAct : MoralAct
  domineeringAmbitionAct : MoralAct
  universalSolicitudeAct : MoralAct
  obedienceOfFaithAct : MoralAct
  religiousAssentAct : MoralAct
  doctrinalRejectionAct : MoralAct
  pastoralGoverningAct : MoralAct
  temporalOrderingAct : MoralAct
  parentalEducationAct : MoralAct
  reverentOpinionAct : MoralAct
  irreverentFactionAct : MoralAct
  royalSelfMasteryAct : MoralAct
  passionSlaveryAct : MoralAct
  institutionalReformAct : MoralAct
  conscienceHarmonyAct : MoralAct
  counselFidelityAct : MoralAct
  secularLeavenAct : MoralAct
  missionaryObligationAct : MoralAct
  counselAbandonmentAct : MoralAct
  -- Domain subjects & classification maps
  christHeadEntity : analogical.Entity
  bishopMinisterEntity : analogical.Entity
  layFaithfulEntity : analogical.Entity
  divisionPresent : ChristifidelesDivision → Prop
  consecratedArisesFromDivision : ChristifidelesDivision → Prop
  faithfulSharesTriuneOffice : ChristTriuneOffice → Prop
  episcopalMunusEntrusted : CanonicalEpiscopalMunus → Prop
  ordainedGradeActive : OrdainedGrade → Prop
  actsInPersonaChristiCapitis : OrdainedGrade → Prop
  servesInDiaconiaLiturgyWordCharity : OrdainedGrade → Prop
  requiredAssentFor : MagisterialMode → MagisterialAssentKind
  laySharesTriuneOffice : ChristTriuneOffice → Prop
  laySupplyOfficePermittedInNecessity : CanonicalLaySupplyOffice → Prop
  counselProfessed : EvangelicalCounselKind → Prop
  formRecognized : ConsecratedFormKind → Prop
  entersHierarchicalStructure : ConsecratedFormKind → Bool
  belongsToChurchLifeAndHoliness : ConsecratedFormKind → Bool
  requiresPublicProfessionOfAllThreeCounsels : ConsecratedFormKind → Bool
  takesReligiousVows : ConsecratedFormKind → Bool
  -- Pastoral anchors (`896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945`)
  pa896 : PastoralAnchor
  pa901 : PastoralAnchor
  pa905 : PastoralAnchor
  pa913 : PastoralAnchor
  pa917 : PastoralAnchor
  pa918 : PastoralAnchor
  pa921 : PastoralAnchor
  pa932 : PastoralAnchor
  pa933 : PastoralAnchor
  pa942 : PastoralAnchor
  pa945 : PastoralAnchor
  typo901 : TypologicalPrefiguration
  typo917 : TypologicalPrefiguration
  typo932 : TypologicalPrefiguration
  typo933 : TypologicalPrefiguration
  pastoralGenreCovered : HierarchyPastoralGenre → Prop
  /-- @provenance ccc_id=896 span=0..655 register=R4_PASTORAL -/
  goodShepherdModelAndIgnatianUnity : Prop
  /-- @provenance ccc_id=901 span=0..761 register=R4_PASTORAL -/
  secularWorksMarriageHardshipsSpiritualSacrifice : Prop
  offeredInEucharistConsecratingWorld : Prop
  /-- @provenance ccc_id=905 span=0..502 register=R4_PASTORAL -/
  evangelizationOrdinaryWorldWordAndLife : Prop
  spokenProclamationToUnbelieversAndFaithful : Prop
  /-- @provenance ccc_id=913 span=0..189 register=R4_PASTORAL -/
  everyPersonWitnessAndLivingInstrument : Prop
  /-- @provenance ccc_id=917 span=0..397 register=R4_PASTORAL -/
  counselSeedTreeMultipliesHolinessForBody : Prop
  /-- @provenance ccc_id=918 span=0..418 register=R4_PASTORAL -/
  earlyHermitsAndFoundersApprovedByChurch : Prop
  /-- @provenance ccc_id=921 span=0..393 register=R4_PASTORAL -/
  hermitSilencePreachesCrucifiedGlory : Prop
  /-- @provenance ccc_id=932 span=0..540 register=R4_PASTORAL -/
  consecratedKenoticSignAndBeatitudeSpiritForWorld : Prop
  /-- @provenance ccc_id=933 span=0..529 register=R4_PASTORAL -/
  publicOrSecretWitnessPreludesHeavenlyResurrection : Prop
  -- Subsystem 1: Faithful Equality & Sacred Hierarchy (`871..887`)
  /-- @provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL -/
  baptizedCalledToMissionByProperCondition : Prop
  /-- @provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL -/
  rebirthEstablishesEqualityOfDignityAndActivity : Prop
  /-- @provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL -/
  willedDiversityServesMissionUnity : Prop
  laityOwnAssignmentInChurchAndWorld : Prop
  /-- @provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL -/
  christSourceInstitutedChurchAndOfficesForSalvation : Prop
  sacredPowerDedicatedToBrethrenSalvation : Prop
  /-- @provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL -/
  noSelfProclamationSelfMandateOrSelfGrace : Prop
  emissaryActsByChristsAuthorityNotMereMember : Prop
  bishopsPriestsActInPersonaChristiCapitis : Prop
  deaconsDiaconiaInCommunionWithBishopAndPresbyterate : Prop
  /-- @provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL -/
  wordAndGraceNotMinistersOwnGivenForOthers : Prop
  /-- @provenance ccc_id=877 span=0..781 register=R2_SACRAMENTAL -/
  twelveChosenSentTogetherReflectingTriuneCommunion : Prop
  bishopInCollegeAndPresbyterInPresbyterium : Prop
  /-- @provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL -/
  personalCallWitnessAndResponsibilityBeforeSender : Prop
  /-- @provenance ccc_id=879 span=0..412 register=R2_SACRAMENTAL -/
  ministrySynthesizesPersonalCharacterAndCollegialForm : Prop
  particularCareComplementsUniversalSolicitude : Prop
  /-- @provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL -/
  twelvePermanentAssemblyParallelToRomanPontiffAndBishops : Prop
  /-- @provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL -/
  simonAloneRockKeysShepherdAndCollegeBindingLoosing : Prop
  apostolicPastoralOfficeContinuedUnderPapalPrimacy : Prop
  /-- @provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL -/
  popeVisibleUnitySourceOfBishopsAndAllFaithful : Prop
  popeVicarOfChristUniversalPastorUnhinderedPower : Prop
  /-- @provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL -/
  collegeHasAuthorityOnlyWithPapalHead : Prop
  collegeSupremeFullPowerRequiresPapalAgreement : Prop
  /-- @provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL -/
  ecumenicalCouncilRequiresPapalConfirmation : Prop
  /-- @provenance ccc_id=885 span=0..218 register=R2_SACRAMENTAL -/
  collegeExpressesVarietyUniversalityAndFlockUnity : Prop
  /-- @provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL -/
  bishopVisibleUnityFoundationInParticularChurch : Prop
  bishopRulesOwnChurchAsPortionForWholeMysticalBody : Prop
  /-- @provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL -/
  provincesPatriarchatesSynodsAndEpiscopalConferences : Prop
  -- Subsystem 2: Episcopal Tria Munera & Magisterium (`888..895`)
  /-- @provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL -/
  bishopsWithPriestsPreachGospelWithChristsAuthority : Prop
  /-- @provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY -/
  christTruthConfersInfallibilityShareAndSensusFidei : Prop
  /-- @provenance ccc_id=890 span=0..611 register=R1_ONTOLOGY -/
  magisteriumLinkedToCovenantGuaranteesErrorFreeFaith : Prop
  shepherdsEndowedWithInfallibilityCharismInFaithMorals : Prop
  /-- @provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY -/
  definitivePapalAndConciliarInfallibilityWithinRevelation : Prop
  infallibilityExtendsToDepositOfRevelation : Prop
  /-- @provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY -/
  ordinaryMagisteriumDivineAssistanceForRevelation : Prop
  religiousAssentDistinctYetExtensionOfFaith : Prop
  /-- @provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL -/
  eucharistCenterOfParticularChurchSanctifyingSteward : Prop
  sanctifiesByPrayerWordSacramentsAndNonDomineeringExample : Prop
  /-- @provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL -/
  bishopsVicarsLegatesOfChristGovernByCounselAndPower : Prop
  /-- @provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL -/
  properOrdinaryImmediatePowerNotPapalVicars : Prop
  papalUniversalAuthorityConfirmsAndDefendsBishops : Prop
  episcopalPowerExercisedWithWholeChurchUnderPope : Prop
  -- Subsystem 3: Lay Secular Vocation & Offices (`897..900, 902..904, 906..912`)
  /-- @provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL -/
  laityDistinctFromHolyOrdersAndApprovedReligiousState : Prop
  laityOwnPartInChurchAndWorldMission : Prop
  /-- @provenance ccc_id=898 span=0..407 register=R3_DEONTIC -/
  temporalOrderingAccordingToGodsWillAndCreatorGlory : Prop
  /-- @provenance ccc_id=899 span=0..707 register=R3_DEONTIC -/
  layInitiativePermeatesSocialPoliticalEconomicSpheres : Prop
  consciousnessOfBeingChurchUnderPopeAndBishops : Prop
  /-- @provenance ccc_id=900 span=0..563 register=R3_DEONTIC -/
  baptismConfirmationApostolateRightDutyAndUrgency : Prop
  /-- @provenance ccc_id=902 span=0..178 register=R3_DEONTIC -/
  conjugalChristianSpiritAndChildEducation : Prop
  /-- @provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL -/
  permanentAdmissionToLectorAndAcolyteMinistries : Prop
  /-- @provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY -/
  propheticSensusFideiAndGraceOfWordForEveryBeliever : Prop
  /-- @provenance ccc_id=906 span=0..159 register=R2_SACRAMENTAL -/
  catecheticalSacredSciencesAndMediaCollaboration : Prop
  /-- @provenance ccc_id=907 span=0..475 register=R3_DEONTIC -/
  manifestOpinionToPastorsAndFaithfulWithReverence : Prop
  /-- @provenance ccc_id=908 span=0..599 register=R3_DEONTIC -/
  royalFreedomFromChristsObedienceOvercomesSinReign : Prop
  /-- @provenance ccc_id=909 span=0..331 register=R3_DEONTIC -/
  remedySinInducingInstitutionsTowardJusticeAndVirtue : Prop
  /-- @provenance ccc_id=910 span=0..325 register=R2_SACRAMENTAL -/
  charismBasedCooperationInEcclesialService : Prop
  /-- @provenance ccc_id=911 span=0..388 register=R2_SACRAMENTAL -/
  canonicalCooperationInCouncilsSynodsAndTribunals : Prop
  /-- @provenance ccc_id=912 span=0..412 register=R3_DEONTIC -/
  distinguishAndHarmonizeEcclesialCivicDutiesUnderGod : Prop
  -- Subsystem 4: Consecrated Life (`914..916, 919..920, 922..931`)
  /-- @provenance ccc_id=915 span=0..463 register=R3_DEONTIC -/
  universalCharityCallEntailsCounselObligationInPermanentState : Prop
  /-- @provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY -/
  closerFollowingTotalDedicationAndWorldToComeGlory : Prop
  /-- @provenance ccc_id=919 span=0..189 register=R2_SACRAMENTAL -/
  bishopsDiscernGiftsApostolicSeeReservesNewApproval : Prop
  /-- @provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL -/
  eremiticSolitudeSilenceAssiduousPrayerAndPenance : Prop
  /-- @provenance ccc_id=922 span=0..288 register=R2_SACRAMENTAL -/
  virginsAndWidowsApprovedChastityForKingdom : Prop
  /-- @provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL -/
  consecratioVirginumMysticalBetrothalSacredPersonSign : Prop
  /-- @provenance ccc_id=924 span=0..355 register=R2_SACRAMENTAL -/
  orderOfVirginsPrayerServiceAndSupportAssociations : Prop
  /-- @provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL -/
  religiousLifeCanonicalErectionLiturgicalCommonUnionSign : Prop
  /-- @provenance ccc_id=926 span=0..400 register=R1_ONTOLOGY -/
  religiousLifeGiftFromChurchBridalCharitySign : Prop
  /-- @provenance ccc_id=927 span=0..542 register=R2_SACRAMENTAL -/
  allReligiousCollaborateWithDiocesanBishopAndMissions : Prop
  /-- @provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL -/
  secularInstitutesStriveInWorldForInnerSanctification : Prop
  /-- @provenance ccc_id=929 span=0..560 register=R2_SACRAMENTAL -/
  secularInstitutesCommitBySacredBondsAsLeaven : Prop
  /-- @provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL -/
  apostolicSocietiesCommonPurposeAndConstitutionsWithoutVows : Prop
  /-- @provenance ccc_id=931 span=0..689 register=R3_DEONTIC -/
  totalSurrenderToGodLovedAboveAllAndChurchGood : Prop
  firstMissionLiveConsecrationAndSpecialMissionaryObligation : Prop
  -- Unassumed *In Brief* bridge targets (`IP-1540 .. IP-1547`)
  /-- @provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL -/
  cic207DivineInstitutionClericsInLaw : Prop
  /-- @provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL -/
  missionToPlantChristsReign : Prop
  /-- @provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL -/
  cd2DivineInstitutionAndCareOfSouls : Prop
  /-- @provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL -/
  bishopsEstablishedByHolySpirit : Prop
  /-- @provenance ccc_id=940 span=0..241 register=R3_DEONTIC -/
  aa2LayApostolateLeavenInWorld : Prop
  /-- @provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL -/
  lg40UniversalCallToHolinessAllBaptized : Prop
  /-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
  gs43PropheticWitnessAllCircumstancesHumanCommunity : Prop
  /-- @provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL -/
  publicProfessionTypificationOverAllConsecratedLife : Prop

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=887 span=0..394 register=R2_SACRAMENTAL
Canonical Subsystem 1 predicate (`CCC 871..887`): baptismal equality, threefold state
division, non-empty emergence of consecrated faithful from both ministers and laity (`873`),
*in persona Christi Capitis* vs. diaconal *diaconia* asymmetry (`875`), collegial/personal
ministry, Petrine primacy, and diocesan/universal solidarity.
-/
def CanonicalHierarchyDoctrine (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  -- 871..873
  M.baptismCfg.sacrament = .baptism ∧
  M.baptismCfg.isValid = true ∧
  M.baptismCfg.isLicit = true ∧
  M.baptismCfg.isFruitful = true ∧
  (evaluateSacrament M.baptismCfg).character.indelible = true ∧
  M.faithfulLife.isActive = true ∧
  M.faithfulLife.grace.sanctifyingGrace = true ∧
  M.faithfulLife.adoptedFilialStatus = true ∧
  (∀ o : ChristTriuneOffice, M.faithfulSharesTriuneOffice o) ∧
  M.baptizedCalledToMissionByProperCondition ∧
  M.rebirthEstablishesEqualityOfDignityAndActivity ∧
  M.cooperativeBuildingAct.isDeliberate = true ∧
  M.cooperativeBuildingAct.isIntegralGood = true ∧
  M.cooperativeBuildingAct.evaluateObjective = .morallyGood ∧
  (∀ d : ChristifidelesDivision, M.divisionPresent d) ∧
  (∀ d : ChristifidelesDivision, M.consecratedArisesFromDivision d) ∧
  (∀ m : CanonicalEpiscopalMunus, M.episcopalMunusEntrusted m) ∧
  M.willedDiversityServesMissionUnity ∧
  M.laityOwnAssignmentInChurchAndWorld ∧
  -- 874..879
  M.christSourceInstitutedChurchAndOfficesForSalvation ∧
  M.sacredPowerDedicatedToBrethrenSalvation ∧
  M.noSelfProclamationSelfMandateOrSelfGrace ∧
  M.emissaryActsByChristsAuthorityNotMereMember ∧
  M.bishopsPriestsActInPersonaChristiCapitis ∧
  M.deaconsDiaconiaInCommunionWithBishopAndPresbyterate ∧
  M.holyOrdersCfg.sacrament = .holyOrders ∧
  M.holyOrdersCfg.isValid = true ∧
  M.holyOrdersCfg.isLicit = true ∧
  M.holyOrdersCfg.isFruitful = true ∧
  (evaluateSacrament M.holyOrdersCfg).character.imprintsCharacter = true ∧
  (evaluateSacrament M.holyOrdersCfg).character.indelible = true ∧
  (evaluateSacrament M.holyOrdersCfg).character.nonRepeatable = true ∧
  (∀ g : OrdainedGrade, M.ordainedGradeActive g) ∧
  M.actsInPersonaChristiCapitis .bishop ∧
  M.actsInPersonaChristiCapitis .presbyter ∧
  ¬ M.actsInPersonaChristiCapitis .deacon ∧
  M.servesInDiaconiaLiturgyWordCharity .deacon ∧
  M.analogical.isCreator M.christHeadEntity ∧
  M.analogical.isCreature M.bishopMinisterEntity ∧
  M.analogical.isCreature M.layFaithfulEntity ∧
  M.analogical.analogicallyGood M.christHeadEntity ∧
  M.bishopMinisterEntity ≠ M.layFaithfulEntity ∧
  M.wordAndGraceNotMinistersOwnGivenForOthers ∧
  M.servantFreedom.isAuthenticExercise = true ∧
  M.servantFreedom.cooperatingWithGrace = true ∧
  M.humbleServiceAct.isDeliberate = true ∧
  M.humbleServiceAct.isIntegralGood = true ∧
  M.humbleServiceAct.evaluateObjective = .morallyGood ∧
  M.domineeringAmbitionAct.isDeliberate = true ∧
  M.domineeringAmbitionAct.object.isIntrinsicallyDisordered = true ∧
  M.trinity.father ≠ M.trinity.son ∧
  M.trinity.son ≠ M.trinity.holySpirit ∧
  M.ecclesial.foundation.builtOnTwelveApostles = true ∧
  M.twelveChosenSentTogetherReflectingTriuneCommunion ∧
  M.bishopInCollegeAndPresbyterInPresbyterium ∧
  M.penanceCfg.sacrament = .penance ∧
  M.penanceCfg.isValid = true ∧
  M.penanceCfg.isLicit = true ∧
  M.penanceCfg.isFruitful = true ∧
  M.personalCallWitnessAndResponsibilityBeforeSender ∧
  M.ministrySynthesizesPersonalCharacterAndCollegialForm ∧
  M.particularCareComplementsUniversalSolicitude ∧
  -- 880..887
  M.ecclesial.isCanonical = true ∧
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
  M.twelvePermanentAssemblyParallelToRomanPontiffAndBishops ∧
  M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
  M.simonAloneRockKeysShepherdAndCollegeBindingLoosing ∧
  M.apostolicPastoralOfficeContinuedUnderPapalPrimacy ∧
  M.popeVisibleUnitySourceOfBishopsAndAllFaithful ∧
  M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
  M.collegeHasAuthorityOnlyWithPapalHead ∧
  M.collegeSupremeFullPowerRequiresPapalAgreement ∧
  M.ecumenicalCouncilRequiresPapalConfirmation ∧
  M.collegeExpressesVarietyUniversalityAndFlockUnity ∧
  M.bishopVisibleUnityFoundationInParticularChurch ∧
  M.bishopRulesOwnChurchAsPortionForWholeMysticalBody ∧
  M.universalSolicitudeAct.isDeliberate = true ∧
  M.universalSolicitudeAct.isIntegralGood = true ∧
  M.universalSolicitudeAct.evaluateObjective = .morallyGood ∧
  M.provincesPatriarchatesSynodsAndEpiscopalConferences

/--
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=889 span=0..313 register=R1_ONTOLOGY
@provenance ccc_id=890 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
Canonical Subsystem 2 predicate (`CCC 888..895`): episcopal *tria munera*, revelation
deposit extent of infallibility (`891`), religious assent as distinct extension of faith
(`892`), Eucharistic stewardship (`893`), and non-annulled proper episcopal governance (`895`).
-/
def CanonicalMagisteriumDoctrine (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.bishopsWithPriestsPreachGospelWithChristsAuthority ∧
  M.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
  M.christTruthConfersInfallibilityShareAndSensusFidei ∧
  M.magisteriumLinkedToCovenantGuaranteesErrorFreeFaith ∧
  M.shepherdsEndowedWithInfallibilityCharismInFaithMorals ∧
  M.requiredAssentFor .papalExCathedraDefinitive = .obedienceOfFaith ∧
  M.requiredAssentFor .conciliarCollegialDefinitive = .obedienceOfFaith ∧
  M.definitivePapalAndConciliarInfallibilityWithinRevelation ∧
  M.infallibilityExtendsToDepositOfRevelation ∧
  M.obedienceOfFaithAct.isDeliberate = true ∧
  M.obedienceOfFaithAct.isIntegralGood = true ∧
  M.obedienceOfFaithAct.evaluateObjective = .morallyGood ∧
  M.requiredAssentFor .ordinaryNonDefinitive = .religiousAssentOfMindAndWill ∧
  MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill ∧
  M.ordinaryMagisteriumDivineAssistanceForRevelation ∧
  M.religiousAssentDistinctYetExtensionOfFaith ∧
  M.religiousAssentAct.isDeliberate = true ∧
  M.religiousAssentAct.isIntegralGood = true ∧
  M.religiousAssentAct.evaluateObjective = .morallyGood ∧
  M.doctrinalRejectionAct.isDeliberate = true ∧
  M.doctrinalRejectionAct.object.isIntrinsicallyDisordered = true ∧
  M.eucharistCfg.sacrament = .eucharist ∧
  M.eucharistCfg.isValid = true ∧
  M.eucharistCfg.isLicit = true ∧
  M.eucharistCfg.isFruitful = true ∧
  M.eucharistCenterOfParticularChurchSanctifyingSteward ∧
  M.sanctifiesByPrayerWordSacramentsAndNonDomineeringExample ∧
  M.pastoralGoverningAct.isDeliberate = true ∧
  M.pastoralGoverningAct.isIntegralGood = true ∧
  M.pastoralGoverningAct.evaluateObjective = .morallyGood ∧
  M.bishopsVicarsLegatesOfChristGovernByCounselAndPower ∧
  M.properOrdinaryImmediatePowerNotPapalVicars ∧
  M.papalUniversalAuthorityConfirmsAndDefendsBishops ∧
  M.episcopalPowerExercisedWithWholeChurchUnderPope

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=907 span=0..475 register=R3_DEONTIC
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
Canonical Subsystem 3 predicate (`CCC 897..900, 902..904, 906..912`): lay exclusion from
Holy Orders/religious state (`897`), temporal vocation (`898..900`), permanent lector/acolyte
and four emergency supply offices (`903`), reverent opinion (`907`), royal freedom (`908`),
and non-erroneous Christian conscience (`912`).
-/
def CanonicalLaityDoctrine (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.laityDistinctFromHolyOrdersAndApprovedReligiousState ∧
  (∀ o : ChristTriuneOffice, M.laySharesTriuneOffice o) ∧
  M.laityOwnPartInChurchAndWorldMission ∧
  M.temporalOrderingAccordingToGodsWillAndCreatorGlory ∧
  M.temporalOrderingAct.isDeliberate = true ∧
  M.temporalOrderingAct.isIntegralGood = true ∧
  M.temporalOrderingAct.evaluateObjective = .morallyGood ∧
  M.layInitiativePermeatesSocialPoliticalEconomicSpheres ∧
  M.consciousnessOfBeingChurchUnderPopeAndBishops ∧
  M.confirmationCfg.sacrament = .confirmation ∧
  M.confirmationCfg.isValid = true ∧
  M.confirmationCfg.isLicit = true ∧
  M.confirmationCfg.isFruitful = true ∧
  (evaluateSacrament M.confirmationCfg).character.indelible = true ∧
  M.baptismConfirmationApostolateRightDutyAndUrgency ∧
  M.matrimonyCfg.sacrament = .matrimony ∧
  M.matrimonyCfg.isValid = true ∧
  M.matrimonyCfg.isLicit = true ∧
  M.conjugalChristianSpiritAndChildEducation ∧
  M.parentalEducationAct.isDeliberate = true ∧
  M.parentalEducationAct.isIntegralGood = true ∧
  M.parentalEducationAct.evaluateObjective = .morallyGood ∧
  M.permanentAdmissionToLectorAndAcolyteMinistries ∧
  (∀ s : CanonicalLaySupplyOffice, M.laySupplyOfficePermittedInNecessity s) ∧
  M.emergencySupplyBaptismCfg.sacrament = .baptism ∧
  M.emergencySupplyBaptismCfg.minister.role = .layOrUnbaptized ∧
  M.emergencySupplyBaptismCfg.context.isEmergencyNecessity = true ∧
  M.emergencySupplyBaptismCfg.isValid = true ∧
  M.emergencySupplyBaptismCfg.isLicit = true ∧
  M.propheticSensusFideiAndGraceOfWordForEveryBeliever ∧
  M.catecheticalSacredSciencesAndMediaCollaboration ∧
  M.manifestOpinionToPastorsAndFaithfulWithReverence ∧
  M.reverentOpinionAct.isDeliberate = true ∧
  M.reverentOpinionAct.isIntegralGood = true ∧
  M.reverentOpinionAct.evaluateObjective = .morallyGood ∧
  M.irreverentFactionAct.isDeliberate = true ∧
  M.irreverentFactionAct.object.isIntrinsicallyDisordered = true ∧
  M.royalFreedomFromChristsObedienceOvercomesSinReign ∧
  M.royalFreedom.isAuthenticExercise = true ∧
  M.royalFreedom.cooperatingWithGrace = true ∧
  M.royalSelfMasteryAct.isDeliberate = true ∧
  M.royalSelfMasteryAct.isIntegralGood = true ∧
  M.royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
  M.passionSlaveryAct.isDeliberate = true ∧
  M.passionSlaveryAct.object.isIntrinsicallyDisordered = true ∧
  M.remedySinInducingInstitutionsTowardJusticeAndVirtue ∧
  M.institutionalReformAct.isDeliberate = true ∧
  M.institutionalReformAct.isIntegralGood = true ∧
  M.institutionalReformAct.evaluateObjective = .morallyGood ∧
  M.charismBasedCooperationInEcclesialService ∧
  M.canonicalCooperationInCouncilsSynodsAndTribunals ∧
  M.distinguishAndHarmonizeEcclesialCivicDutiesUnderGod ∧
  M.layConscience.attunedToObjectiveOrder = true ∧
  M.layConscience.invincibleIgnorance = false ∧
  M.layConscience.culpableNegligence = false ∧
  M.layConscience.followsJudgmentInGoodFaith = true ∧
  M.conscienceHarmonyAct.isDeliberate = true ∧
  M.conscienceHarmonyAct.isIntegralGood = true ∧
  M.conscienceHarmonyAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=929 span=0..560 register=R2_SACRAMENTAL
@provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
Canonical Subsystem 4 predicate (`CCC 914..916, 919..920, 922..931`): non-hierarchical
status (`914`), evangelical counsel obligation (`915`), eschatological sign (`916`),
asymmetric vow/public-profession rules (`920, 925, 928..930`), `node923` liturgy/canon
verification, and total baptismal self-surrender (`931`).
-/
def CanonicalConsecratedDoctrine (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  (∀ f : ConsecratedFormKind,
    M.entersHierarchicalStructure f = false ∧
    M.belongsToChurchLifeAndHoliness f = true) ∧
  M.universalCharityCallEntailsCounselObligationInPermanentState ∧
  (∀ k : EvangelicalCounselKind, M.counselProfessed k) ∧
  M.consecratedFreedom.isAuthenticExercise = true ∧
  M.consecratedFreedom.cooperatingWithGrace = true ∧
  M.counselFidelityAct.isDeliberate = true ∧
  M.counselFidelityAct.isIntegralGood = true ∧
  M.counselFidelityAct.evaluateObjective = .morallyGood ∧
  M.counselAbandonmentAct.isDeliberate = true ∧
  M.counselAbandonmentAct.object.isIntrinsicallyDisordered = true ∧
  M.consecratedLifeGift.isActive = true ∧
  M.consecratedLifeGift.adoptedFilialStatus = true ∧
  M.eschatology.isCanonical = true ∧
  M.closerFollowingTotalDedicationAndWorldToComeGlory ∧
  M.bishopsDiscernGiftsApostolicSeeReservesNewApproval ∧
  M.formRecognized .eremiticLife ∧
  M.requiresPublicProfessionOfAllThreeCounsels .eremiticLife = false ∧
  M.eremiticSolitudeSilenceAssiduousPrayerAndPenance ∧
  M.formRecognized .consecratedVirginsAndWidows ∧
  M.virginsAndWidowsApprovedChastityForKingdom ∧
  adjNode923.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
  adjNode923.footnotes.any (fun f => f.category == .CANON_LAW) = true ∧
  M.consecratioVirginumMysticalBetrothalSacredPersonSign ∧
  M.orderOfVirginsPrayerServiceAndSupportAssociations ∧
  M.formRecognized .religiousLife ∧
  M.requiresPublicProfessionOfAllThreeCounsels .religiousLife = true ∧
  M.takesReligiousVows .religiousLife = true ∧
  M.religiousLifeCanonicalErectionLiturgicalCommonUnionSign ∧
  M.religiousLifeGiftFromChurchBridalCharitySign ∧
  M.allReligiousCollaborateWithDiocesanBishopAndMissions ∧
  M.formRecognized .secularInstitutes ∧
  M.takesReligiousVows .secularInstitutes = false ∧
  M.secularInstitutesStriveInWorldForInnerSanctification ∧
  M.secularInstitutesCommitBySacredBondsAsLeaven ∧
  M.secularLeavenAct.isDeliberate = true ∧
  M.secularLeavenAct.isIntegralGood = true ∧
  M.secularLeavenAct.evaluateObjective = .morallyGood ∧
  M.formRecognized .societiesOfApostolicLife ∧
  M.takesReligiousVows .societiesOfApostolicLife = false ∧
  M.apostolicSocietiesCommonPurposeAndConstitutionsWithoutVows ∧
  M.totalSurrenderToGodLovedAboveAllAndChurchGood ∧
  M.firstMissionLiveConsecrationAndSpecialMissionaryObligation ∧
  M.missionaryObligationAct.isDeliberate = true ∧
  M.missionaryObligationAct.isIntegralGood = true ∧
  M.missionaryObligationAct.evaluateObjective = .morallyGood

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
Canonical verification of all `11` `R4_PASTORAL` anchors (`896..945`), four
`TypologicalPrefiguration`s (`901, 917, 932, 933`), genre coverage, and substantive
pastoral commitments scoped strictly to Body nodes (`896..933`), without smuggling `942`
or `945` *In Brief* clauses.
-/
def CanonicalPastoralDoctrine (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.pa896.node.cccId = 896 ∧ M.pa896.node.primaryRegister = .R4_PASTORAL ∧
  M.pa901.node.cccId = 901 ∧ M.pa901.node.primaryRegister = .R4_PASTORAL ∧
  M.pa905.node.cccId = 905 ∧ M.pa905.node.primaryRegister = .R4_PASTORAL ∧
  M.pa913.node.cccId = 913 ∧ M.pa913.node.primaryRegister = .R4_PASTORAL ∧
  M.pa917.node.cccId = 917 ∧ M.pa917.node.primaryRegister = .R4_PASTORAL ∧
  M.pa918.node.cccId = 918 ∧ M.pa918.node.primaryRegister = .R4_PASTORAL ∧
  M.pa921.node.cccId = 921 ∧ M.pa921.node.primaryRegister = .R4_PASTORAL ∧
  M.pa932.node.cccId = 932 ∧ M.pa932.node.primaryRegister = .R4_PASTORAL ∧
  M.pa933.node.cccId = 933 ∧ M.pa933.node.primaryRegister = .R4_PASTORAL ∧
  M.pa942.node.cccId = 942 ∧ M.pa942.node.primaryRegister = .R4_PASTORAL ∧
  M.pa945.node.cccId = 945 ∧ M.pa945.node.primaryRegister = .R4_PASTORAL ∧
  M.typo901.anchor = M.pa901 ∧
  M.typo901.fulfillmentCccIds = [358, 784, 1268, 1368] ∧
  M.typo917.anchor = M.pa917 ∧
  M.typo917.fulfillmentCccIds = [925, 927, 2684] ∧
  M.typo932.anchor = M.pa932 ∧
  M.typo932.fulfillmentCccIds = [775, 933, 1716] ∧
  M.typo933.anchor = M.pa933 ∧
  M.typo933.fulfillmentCccIds = [672, 769, 1042] ∧
  (∀ g : HierarchyPastoralGenre, M.pastoralGenreCovered g) ∧
  M.goodShepherdModelAndIgnatianUnity ∧
  M.secularWorksMarriageHardshipsSpiritualSacrifice ∧
  M.offeredInEucharistConsecratingWorld ∧
  M.evangelizationOrdinaryWorldWordAndLife ∧
  M.spokenProclamationToUnbelieversAndFaithful ∧
  M.everyPersonWitnessAndLivingInstrument ∧
  M.counselSeedTreeMultipliesHolinessForBody ∧
  M.earlyHermitsAndFoundersApprovedByChurch ∧
  M.hermitSilencePreachesCrucifiedGlory ∧
  M.consecratedKenoticSignAndBeatitudeSpiritForWorld ∧
  M.publicOrSecretWitnessPreludesHeavenlyResurrection

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 871..933` (`63` Body nodes of `B28`),
keeping `IP-1540 .. IP-1547` external.
-/
structure CanonicalHierarchyLaityConsecratedBody
    (M : CanonicalHierarchyLaityConsecratedModel) : Prop where
  hierarchyDoctrine : CanonicalHierarchyDoctrine M
  magisteriumDoctrine : CanonicalMagisteriumDoctrine M
  laityDoctrine : CanonicalLaityDoctrine M
  consecratedDoctrine : CanonicalConsecratedDoctrine M
  pastoralAnchorsIntact : CanonicalPastoralDoctrine M

/-! ### Locked *In Brief* Target Predicates (`B28: CCC 934..945`) -/

/-- @provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL -/
def InBrief934 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.divisionPresent .sacredMinisters ∧
  M.divisionPresent .layFaithful ∧
  ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
  (∀ d : ChristifidelesDivision, M.consecratedArisesFromDivision d) ∧
  (∀ k : EvangelicalCounselKind, M.counselProfessed k) ∧
  M.cic207DivineInstitutionClericsInLaw

/-- @provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL -/
def InBrief935 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.christSourceInstitutedChurchAndOfficesForSalvation ∧
  M.emissaryActsByChristsAuthorityNotMereMember ∧
  M.holyOrdersCfg.sacrament = .holyOrders ∧
  M.holyOrdersCfg.isValid = true ∧
  M.penanceCfg.isValid = true ∧
  M.bishopsWithPriestsPreachGospelWithChristsAuthority ∧
  M.missionToPlantChristsReign

/-- @provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL -/
def InBrief936 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
  M.simonAloneRockKeysShepherdAndCollegeBindingLoosing ∧
  M.popeVisibleUnitySourceOfBishopsAndAllFaithful ∧
  M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
  M.collegeHasAuthorityOnlyWithPapalHead

/-- @provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL -/
def InBrief937 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
  M.properOrdinaryImmediatePowerNotPapalVicars ∧
  M.papalUniversalAuthorityConfirmsAndDefendsBishops ∧
  M.cd2DivineInstitutionAndCareOfSouls

/-- @provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL -/
def InBrief938 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
  M.bishopVisibleUnityFoundationInParticularChurch ∧
  M.bishopsEstablishedByHolySpirit

/-- @provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL -/
def InBrief939 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.ordainedGradeActive .bishop ∧
  M.ordainedGradeActive .presbyter ∧
  M.ordainedGradeActive .deacon ∧
  M.bishopsWithPriestsPreachGospelWithChristsAuthority ∧
  M.eucharistCfg.sacrament = .eucharist ∧
  M.eucharistCfg.isValid = true ∧
  M.pastoralGoverningAct.evaluateObjective = .morallyGood ∧
  M.universalSolicitudeAct.evaluateObjective = .morallyGood ∧
  M.episcopalPowerExercisedWithWholeChurchUnderPope

/-- @provenance ccc_id=940 span=0..241 register=R3_DEONTIC -/
def InBrief940 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.temporalOrderingAct.evaluateObjective = .morallyGood ∧
  M.layInitiativePermeatesSocialPoliticalEconomicSpheres ∧
  M.confirmationCfg.isValid = true ∧
  M.aa2LayApostolateLeavenInWorld

/-- @provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL -/
def InBrief941 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.laySharesTriuneOffice .priestlyOffice ∧
  M.baptismCfg.isValid = true ∧
  M.confirmationCfg.isValid = true ∧
  M.secularWorksMarriageHardshipsSpiritualSacrifice ∧
  M.parentalEducationAct.evaluateObjective = .morallyGood ∧
  M.lg40UniversalCallToHolinessAllBaptized

/-- @provenance ccc_id=942 span=0..175 register=R4_PASTORAL -/
def InBrief942 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.pa942.node.cccId = 942 ∧
  M.laySharesTriuneOffice .propheticOffice ∧
  M.propheticSensusFideiAndGraceOfWordForEveryBeliever ∧
  M.evangelizationOrdinaryWorldWordAndLife ∧
  M.gs43PropheticWitnessAllCircumstancesHumanCommunity

/-- @provenance ccc_id=943 span=0..177 register=R3_DEONTIC -/
def InBrief943 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.laySharesTriuneOffice .kinglyOffice ∧
  M.royalFreedom.isAuthenticExercise = true ∧
  M.royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
  M.institutionalReformAct.evaluateObjective = .morallyGood ∧
  M.passionSlaveryAct.evaluateObjective = .morallyEvil

/-- @provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL -/
def InBrief944 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  (∀ k : EvangelicalCounselKind, M.counselProfessed k) ∧
  M.counselFidelityAct.evaluateObjective = .morallyGood ∧
  M.publicProfessionTypificationOverAllConsecratedLife

/-- @provenance ccc_id=945 span=0..208 register=R4_PASTORAL -/
def InBrief945 (M : CanonicalHierarchyLaityConsecratedModel) : Prop :=
  M.pa945.node.cccId = 945 ∧
  M.baptismCfg.sacrament = .baptism ∧
  M.baptismCfg.isValid = true ∧
  M.consecratedLifeGift.isActive = true ∧
  M.totalSurrenderToGodLovedAboveAllAndChurchGood ∧
  M.missionaryObligationAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Locked *In Brief* summary bundle (`inBriefBlock_28` / `B28`: `CCC 934..945`).
-/
structure HierarchyLaityConsecratedInBriefPredicates
    (M : CanonicalHierarchyLaityConsecratedModel) : Prop where
  ib934 : InBrief934 M
  ib935 : InBrief935 M
  ib936 : InBrief936 M
  ib937 : InBrief937 M
  ib938 : InBrief938 M
  ib939 : InBrief939 M
  ib940 : InBrief940 M
  ib941 : InBrief941 M
  ib942 : InBrief942 M
  ib943 : InBrief943 M
  ib944 : InBrief944 M
  ib945 : InBrief945 M

/-! ## Section 3: Cross-Register Coherence, Non-Collapse, & Deontic Theorems -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=884 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
Sacramental *ex opere operato* invariance, threefold grade distinctness and diaconal
asymmetry (`875`), analogical Head-minister separation (`875`), non-redeemability of
domineering ambition (`876`), and Petrine/episcopal complementarity (`882..884, 895`).
-/
theorem adjudicated_hierarchy_sacramental_and_petrine_coherence
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) (g : Bool) :
    (({ M.baptismCfg with minister := { M.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.holyOrdersCfg with minister := { M.holyOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.penanceCfg with minister := { M.penanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.eucharistCfg with minister := { M.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    ((evaluateSacrament M.baptismCfg).character.indelible = true ∧
     (evaluateSacrament M.holyOrdersCfg).character.indelible = true ∧
     (evaluateSacrament M.holyOrdersCfg).character.nonRepeatable = true ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isLicit = false) ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isFruitful = false)) ∧
    (M.christHeadEntity ≠ M.bishopMinisterEntity ∧
     M.bishopMinisterEntity ≠ M.layFaithfulEntity ∧
     ¬ (∀ x : M.analogical.Entity, M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x)) ∧
    (OrdainedGrade.bishop ≠ OrdainedGrade.presbyter ∧
     OrdainedGrade.presbyter ≠ OrdainedGrade.deacon ∧
     OrdainedGrade.bishop ≠ OrdainedGrade.deacon ∧
     M.actsInPersonaChristiCapitis .bishop ∧
     M.actsInPersonaChristiCapitis .presbyter ∧
     ¬ M.actsInPersonaChristiCapitis .deacon ∧
     M.servesInDiaconiaLiturgyWordCharity .deacon) ∧
    (M.domineeringAmbitionAct.evaluateObjective = .morallyEvil ∧
     M.domineeringAmbitionAct.isIntegralGood = false) ∧
    (M.collegeHasAuthorityOnlyWithPapalHead ∧
     M.ecumenicalCouncilRequiresPapalConfirmation ∧
     M.properOrdinaryImmediatePowerNotPapalVicars ∧
     M.papalUniversalAuthorityConfirmsAndDefendsBishops) := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, hbVal, _, _, hBapCh, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, hoVal, _, _, _, hoCh, hoNonRep, _,
     hInPB, hInPP, hNotInPD, hDiacD, hCreHead, hCreBish, _, hGoodHead, hBishNeLay,
     _, _, _, _, _, _, hDomDelib, hDomDis,
     _, _, _, _, _, _, hpVal, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hColHead, _, hConcConf, _, _, _, _, _, _, _⟩
  rcases hBody.magisteriumDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, heVal, _, _, _, _, _, _, _, _, hPropEp, hPapConf, _⟩
  have hvb := valid_independent_of_minister_holiness M.baptismCfg g
  have hvo := valid_independent_of_minister_holiness M.holyOrdersCfg g
  have hvp := valid_independent_of_minister_holiness M.penanceCfg g
  have hve := valid_independent_of_minister_holiness M.eucharistCfg g
  have hsep := analogical_separates_creator_and_creature M.analogical hCreHead hCreBish
  have huniv := analogical_blocks_univocal_leak M.analogical hCreHead hGoodHead
  have hDomEvil := intrinsic_evil_object_never_good M.domineeringAmbitionAct hDomDelib hDomDis
  have hDomRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.domineeringAmbitionAct hDomDis
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨hBapCh, hoCh, hoNonRep, valid_not_implies_licit, valid_not_implies_fruitful⟩,
    ⟨hsep, hBishNeLay, huniv⟩,
    ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     hInPB, hInPP, hNotInPD, hDiacD⟩,
    ⟨hDomEvil, hDomRed.1⟩,
    ⟨hColHead, hConcConf, hPropEp, hPapConf⟩⟩
  · rw [hvb, hbVal]
  · rw [hvo, hoVal]
  · rw [hvp, hpVal]
  · rw [hve, heVal]

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
Magisterial assent differentiation (`891` definitive `.obedienceOfFaith` vs. `892`
ordinary `.religiousAssentOfMindAndWill` as extension of faith), *subsistit in* ecclesial
communion, and anti-proportionalist condemnation of doctrinal rejection (`891..892`).
-/
theorem adjudicated_magisterium_assent_and_ecclesial_coherence
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    (M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     M.ecclesial.marks.allFourHold = true ∧
     M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
     ¬ (∀ c : M.ecclesial.Community,
        M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c)) ∧
    (MagisterialMode.papalExCathedraDefinitive ≠ MagisterialMode.conciliarCollegialDefinitive ∧
     MagisterialMode.conciliarCollegialDefinitive ≠ MagisterialMode.ordinaryNonDefinitive ∧
     M.requiredAssentFor .papalExCathedraDefinitive ≠ M.requiredAssentFor .ordinaryNonDefinitive ∧
     M.infallibilityExtendsToDepositOfRevelation ∧
     M.religiousAssentDistinctYetExtensionOfFaith) ∧
    (M.obedienceOfFaithAct.evaluateObjective = .morallyGood ∧
     M.religiousAssentAct.evaluateObjective = .morallyGood ∧
     M.doctrinalRejectionAct.evaluateObjective = .morallyEvil ∧
     M.doctrinalRejectionAct.isIntegralGood = false) := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hEcCan, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.magisteriumDoctrine with
    ⟨_, _, _, _, _, hPapDef, _, _, hRevExt, _, _, hObedGood, hOrdDef, hAssNe, _,
     hRelExt, _, _, hRelGood, hRejDelib, hRejDis,
     _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hEcCan
  have hmarksAll : M.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  have hRejEvil := intrinsic_evil_object_never_good M.doctrinalRejectionAct hRejDelib hRejDis
  have hRejRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.doctrinalRejectionAct hRejDis
  refine ⟨⟨hsub.2.2.2, hmarksAll, hmk.2.2.2.2.1, hrel.1⟩,
    ⟨(by intro h; cases h), (by intro h; cases h), ?_, hRevExt, hRelExt⟩,
    ⟨hObedGood, hRelGood, hRejEvil, hRejRed.1⟩⟩
  rw [hPapDef, hOrdDef]
  exact hAssNe

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=907 span=0..475 register=R3_DEONTIC
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
Lay sacramental initiation, emergency supply Baptism validity/liceity and all four
necessity offices (`903`), objective conscience clarity (`912`), and `R3_DEONTIC` acts
(`898..912`).
-/
theorem adjudicated_laity_emergency_supply_and_deontic_coherence
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    ((evaluateSacrament M.confirmationCfg).character.indelible = true ∧
     M.laityDistinctFromHolyOrdersAndApprovedReligiousState ∧
     (∀ s : CanonicalLaySupplyOffice, M.laySupplyOfficePermittedInNecessity s) ∧
     M.emergencySupplyBaptismCfg.minister.role = .layOrUnbaptized ∧
     M.emergencySupplyBaptismCfg.context.isEmergencyNecessity = true ∧
     M.emergencySupplyBaptismCfg.isValid = true ∧
     M.emergencySupplyBaptismCfg.isLicit = true) ∧
    (M.temporalOrderingAct.evaluateObjective = .morallyGood ∧
     M.parentalEducationAct.evaluateObjective = .morallyGood ∧
     M.reverentOpinionAct.evaluateObjective = .morallyGood ∧
     M.royalSelfMasteryAct.evaluateObjective = .morallyGood ∧
     M.institutionalReformAct.evaluateObjective = .morallyGood ∧
     M.conscienceHarmonyAct.evaluateObjective = .morallyGood ∧
     M.layConscience.isInculpablyErroneous = false) ∧
    (M.irreverentFactionAct.evaluateObjective = .morallyEvil ∧
     M.passionSlaveryAct.evaluateObjective = .morallyEvil) := by
  rcases hBody.laityDoctrine with
    ⟨hLayDist, _, _, _, _, _, hTempGood, _, _, _, _, _, _, hConfCh, _,
     _, _, _, _, _, _, hParGood, _, hSupAll, _, hRole, hEmerg, hEmVal, hEmLic,
     _, _, _, _, _, hRevGood, hIrrDelib, hIrrDis, _, _, _, _, _, hRoyGood,
     hPasDelib, hPasDis, _, _, _, hInstGood, _, _, _, hAtt, _, _, _, _, _, hHarGood⟩
  have hIrrEvil := intrinsic_evil_object_never_good M.irreverentFactionAct hIrrDelib hIrrDis
  have hPasEvil := intrinsic_evil_object_never_good M.passionSlaveryAct hPasDelib hPasDis
  have hConOk : M.layConscience.isInculpablyErroneous = false := by
    simp [ConscienceJudgment.isInculpablyErroneous, hAtt]
  exact ⟨⟨hConfCh, hLayDist, hSupAll, hRole, hEmerg, hEmVal, hEmLic⟩,
         ⟨hTempGood, hParGood, hRevGood, hRoyGood, hInstGood, hHarGood, hConOk⟩,
         ⟨hIrrEvil, hPasEvil⟩⟩

/--
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=930 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
Consecrated-life structural separation (`914`), fivefold form distinctness, asymmetric
vow/public-profession status (`920, 925, 928, 930`), `node923` liturgy/canon check,
eschatological non-collapse (`916`), and `R3_DEONTIC` counsel/mission obligations.
-/
theorem adjudicated_consecrated_life_taxonomy_and_deontic_coherence
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    (∀ f : ConsecratedFormKind,
      M.entersHierarchicalStructure f = false ∧
      M.belongsToChurchLifeAndHoliness f = true) ∧
    (ConsecratedFormKind.eremiticLife ≠ ConsecratedFormKind.consecratedVirginsAndWidows ∧
     ConsecratedFormKind.consecratedVirginsAndWidows ≠ ConsecratedFormKind.religiousLife ∧
     ConsecratedFormKind.religiousLife ≠ ConsecratedFormKind.secularInstitutes ∧
     ConsecratedFormKind.secularInstitutes ≠ ConsecratedFormKind.societiesOfApostolicLife) ∧
    (M.takesReligiousVows .religiousLife = true ∧
     M.takesReligiousVows .secularInstitutes = false ∧
     M.takesReligiousVows .societiesOfApostolicLife = false ∧
     M.requiresPublicProfessionOfAllThreeCounsels .religiousLife = true ∧
     M.requiresPublicProfessionOfAllThreeCounsels .eremiticLife = false) ∧
    (adjNode923.footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
     adjNode923.footnotes.any (fun f => f.category == .CANON_LAW) = true) ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    (M.counselFidelityAct.evaluateObjective = .morallyGood ∧
     M.secularLeavenAct.evaluateObjective = .morallyGood ∧
     M.missionaryObligationAct.evaluateObjective = .morallyGood ∧
     M.counselAbandonmentAct.evaluateObjective = .morallyEvil) := by
  rcases hBody.consecratedDoctrine with
    ⟨hNonHier, _, _, _, _, _, _, hFidGood, hAbDelib, hAbDis, _, _, hEschCan, _, _,
     _, hErNoPub, _, _, _, hLit923, hCan923, _, _, _, hRelPub, hRelVow, _, _, _,
     _, hSecNoVow, _, _, _, _, hLevGood, _, hSocNoVow, _, _, _, _, _, hMisGood⟩
  have hEsch := eschatology_blocks_resurrection_denial_and_mechanical_universalism M.eschatology hEschCan
  have hAbEvil := intrinsic_evil_object_never_good M.counselAbandonmentAct hAbDelib hAbDis
  exact ⟨hNonHier,
    ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩,
    ⟨hRelVow, hSecNoVow, hSocNoVow, hRelPub, hErNoPub⟩,
    ⟨hLit923, hCan923⟩,
    hEsch.2.1,
    ⟨hFidGood, hLevGood, hMisGood, hAbEvil⟩⟩

/-! ## Section 4: Direct Zero-Bridge Entailments, Direct Cores, & `IP-1540 .. IP-1547` -/

/--
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 934`: bipartite faithful division and consecrated
emergence from both sacred ministers and laity.
-/
theorem body_directly_entails_inBrief934_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.divisionPresent .sacredMinisters ∧
    M.divisionPresent .layFaithful ∧
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
    (∀ d : ChristifidelesDivision, M.consecratedArisesFromDivision d) ∧
    (∀ k : EvangelicalCounselKind, M.counselProfessed k) :=
  ⟨hBody.hierarchyDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .sacredMinisters,
   hBody.hierarchyDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .layFaithful,
   (by intro h; cases h),
   hBody.hierarchyDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.consecratedDoctrine.2.2.1⟩

/--
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
Entailment of `InBrief934` isolating `IP-1540`
(`IP1540_CIC207DivineInstitutionAndClericsInLawBridge`).
-/
theorem body_entails_inBrief934
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1540 : IP1540_CIC207DivineInstitutionAndClericsInLawBridge
      M.ecclesial
      (M.divisionPresent .sacredMinisters ∧ M.divisionPresent .layFaithful)
      M.christSourceInstitutedChurchAndOfficesForSalvation
      M.cic207DivineInstitutionClericsInLaw) :
    InBrief934 M := by
  have hc := body_directly_entails_inBrief934_core M hBody
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hChrSrc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, hPetSucc, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    hip1540.divisionAndOfficesToCIC207Clerics hPetSucc ⟨hc.1, hc.2.1⟩ hChrSrc⟩

/--
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=878 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 935`: apostles/successors sent in Christ's person
with preaching and sacramental authority.
-/
theorem body_directly_entails_inBrief935_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.christSourceInstitutedChurchAndOfficesForSalvation ∧
    M.emissaryActsByChristsAuthorityNotMereMember ∧
    M.holyOrdersCfg.sacrament = .holyOrders ∧
    M.holyOrdersCfg.isValid = true ∧
    M.penanceCfg.isValid = true ∧
    M.bishopsWithPriestsPreachGospelWithChristsAuthority := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hChrSrc, _, _, hEmis, _, _, hHoSac, hHoVal, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPenVal, _, _, _, _, _, _⟩
  exact ⟨hChrSrc, hEmis, hHoSac, hHoVal, hPenVal, hBody.magisteriumDoctrine.1⟩

/--
@provenance ccc_id=874 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
Entailment of `InBrief935` isolating `IP-1541`
(`IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge`).
-/
theorem body_entails_inBrief935
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1541 : IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge
      M.holyOrdersCfg
      M.bishopsWithPriestsPreachGospelWithChristsAuthority
      M.christSourceInstitutedChurchAndOfficesForSalvation
      M.missionToPlantChristsReign) :
    InBrief935 M :=
  have hc := body_directly_entails_inBrief935_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1541.apostolicMissionToPlantingReign hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2 hc.1⟩

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=883 span=0..280 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
Pure direct zero-bridge entailment: `CCC 880..883` directly entail `InBrief936`.
-/
theorem body_directly_entails_inBrief936
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    InBrief936 M := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, hColPet, _, hPetSucc, hSim, _, hPopeVis, hPopeVic, hColHead, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hPetSucc, hColPet, hSim, hPopeVis, hPopeVic, hColHead⟩

/--
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 937`.
-/
theorem body_directly_entails_inBrief937_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
    M.properOrdinaryImmediatePowerNotPapalVicars ∧
    M.papalUniversalAuthorityConfirmsAndDefendsBishops := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, hPopePow, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.magisteriumDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, hProp, hConf, _⟩
  exact ⟨hPopePow, hProp, hConf⟩

/--
@provenance ccc_id=881 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
Entailment of `InBrief937` isolating `IP-1542`
(`IP1542_CD2DivineInstitutionAndCareOfSoulsBridge`).
-/
theorem body_entails_inBrief937
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1542 : IP1542_CD2DivineInstitutionAndCareOfSoulsBridge
      M.ecclesial
      (M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
       M.properOrdinaryImmediatePowerNotPapalVicars ∧
       M.papalUniversalAuthorityConfirmsAndDefendsBishops)
      M.cd2DivineInstitutionAndCareOfSouls) :
    InBrief937 M := by
  have hc := body_directly_entails_inBrief937_core M hBody
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, hPetSucc, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hc.1, hc.2.1, hc.2.2,
    hip1542.universalAuthorityToCD2CareOfSouls hPetSucc hc⟩

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 938`.
-/
theorem body_directly_entails_inBrief938_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.bishopVisibleUnityFoundationInParticularChurch := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, hColPet, _, _, _, _, _, _, _, _, _, _, hBishLoc, _, _, _, _, _⟩
  exact ⟨hColPet, hBishLoc⟩

/--
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
Entailment of `InBrief938` isolating `IP-1543`
(`IP1543_BishopsEstablishedByHolySpiritBridge`).
-/
theorem body_entails_inBrief938
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1543 : IP1543_BishopsEstablishedByHolySpiritBridge
      M.ecclesial
      M.bishopVisibleUnityFoundationInParticularChurch
      M.bishopsEstablishedByHolySpirit) :
    InBrief938 M :=
  have hc := body_directly_entails_inBrief938_core M hBody
  ⟨hc.1, hc.2, hip1543.episcopalSuccessionToSpiritEstablishment hc.1 hc.2⟩

/--
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=886 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=893 span=0..576 register=R2_SACRAMENTAL
@provenance ccc_id=894 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=895 span=0..490 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
Pure direct zero-bridge entailment: `CCC 875, 886, 888, 893..895` directly entail `InBrief939`.
-/
theorem body_directly_entails_inBrief939
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    InBrief939 M := by
  rcases hBody.hierarchyDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, hGrades, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSolGood, _⟩
  rcases hBody.magisteriumDoctrine with
    ⟨hPreach, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hEuSac, hEuVal, _, _, _, _, _, _, hGovGood, _, _, _, hWithPope⟩
  exact ⟨hGrades .bishop, hGrades .presbyter, hGrades .deacon,
    hPreach, hEuSac, hEuVal, hGovGood, hSolGood, hWithPope⟩

/--
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
Direct zero-bridge core of `CCC 940`.
-/
theorem body_directly_entails_inBrief940_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.temporalOrderingAct.evaluateObjective = .morallyGood ∧
    M.layInitiativePermeatesSocialPoliticalEconomicSpheres ∧
    M.confirmationCfg.isValid = true := by
  rcases hBody.laityDoctrine with
    ⟨_, _, _, _, _, _, hTempGood, hLayInit, _, _, hConfVal, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hTempGood, hLayInit, hConfVal⟩

/--
@provenance ccc_id=898 span=0..407 register=R3_DEONTIC
@provenance ccc_id=899 span=0..707 register=R3_DEONTIC
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
Entailment of `InBrief940` isolating `IP-1544`
(`IP1544_AA2LayStateChristianVigorLeavenBridge`).
-/
theorem body_entails_inBrief940
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1544 : IP1544_AA2LayStateChristianVigorLeavenBridge
      M.temporalOrderingAct
      M.confirmationCfg
      M.layInitiativePermeatesSocialPoliticalEconomicSpheres
      M.aa2LayApostolateLeavenInWorld) :
    InBrief940 M :=
  have hc := body_directly_entails_inBrief940_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1544.laySecularVocationToAA2Leaven hc.1 hc.2.2 hc.2.1⟩

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=902 span=0..178 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 941`.
-/
theorem body_directly_entails_inBrief941_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.laySharesTriuneOffice .priestlyOffice ∧
    M.baptismCfg.isValid = true ∧
    M.confirmationCfg.isValid = true ∧
    M.secularWorksMarriageHardshipsSpiritualSacrifice ∧
    M.parentalEducationAct.evaluateObjective = .morallyGood := by
  have hbVal := hBody.hierarchyDoctrine.2.1
  rcases hBody.laityDoctrine with
    ⟨_, hLayOff, _, _, _, _, _, _, _, _, hConfVal, _, _, _, _,
     _, _, _, _, _, _, hParGood, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, hSecSac, _, _, _, _, _, _, _, _⟩
  exact ⟨hLayOff .priestlyOffice, hbVal, hConfVal, hSecSac, hParGood⟩

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=900 span=0..563 register=R3_DEONTIC
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=902 span=0..178 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
Entailment of `InBrief941` isolating `IP-1545`
(`IP1545_UniversalBaptismalHolinessCallBridge`).
-/
theorem body_entails_inBrief941
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1545 : IP1545_UniversalBaptismalHolinessCallBridge
      M.baptismCfg
      M.confirmationCfg
      M.parentalEducationAct
      (M.laySharesTriuneOffice .priestlyOffice ∧ M.secularWorksMarriageHardshipsSpiritualSacrifice)
      M.lg40UniversalCallToHolinessAllBaptized) :
    InBrief941 M :=
  have hc := body_directly_entails_inBrief941_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1545.layPriesthoodToUniversalHolinessCall
     hc.2.1 hc.2.2.1 hc.2.2.2.2 ⟨hc.1, hc.2.2.2.1⟩⟩

/--
@provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=905 span=0..502 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
Direct zero-bridge core of `CCC 942`.
-/
theorem body_directly_entails_inBrief942_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    M.pa942.node.cccId = 942 ∧
    M.laySharesTriuneOffice .propheticOffice ∧
    M.propheticSensusFideiAndGraceOfWordForEveryBeliever ∧
    M.evangelizationOrdinaryWorldWordAndLife := by
  rcases hBody.laityDoctrine with
    ⟨_, hLayOff, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSensus, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h942, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, hEvang, _, _, _, _, _, _⟩
  exact ⟨h942, hLayOff .propheticOffice, hSensus, hEvang⟩

/--
@provenance ccc_id=904 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=905 span=0..502 register=R4_PASTORAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
Entailment of `InBrief942` isolating `IP-1546`
(`IP1546_GS43UniversalPropheticWitnessBridge`).
-/
theorem body_entails_inBrief942
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1546 : IP1546_GS43UniversalPropheticWitnessBridge
      (M.laySharesTriuneOffice .propheticOffice ∧
       M.propheticSensusFideiAndGraceOfWordForEveryBeliever)
      M.evangelizationOrdinaryWorldWordAndLife
      M.gs43PropheticWitnessAllCircumstancesHumanCommunity) :
    InBrief942 M :=
  have hc := body_directly_entails_inBrief942_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1546.ordinaryPropheticWitnessToGS43UniversalScope ⟨hc.2.1, hc.2.2.1⟩ hc.2.2.2⟩

/--
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=908 span=0..599 register=R3_DEONTIC
@provenance ccc_id=909 span=0..331 register=R3_DEONTIC
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
Pure direct zero-bridge entailment: `CCC 897, 908..909` directly entail `InBrief943`.
-/
theorem body_directly_entails_inBrief943
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    InBrief943 M := by
  have hdeo := adjudicated_laity_emergency_supply_and_deontic_coherence M hBody
  rcases hBody.laityDoctrine with
    ⟨_, hLayOff, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoyEx, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hLayOff .kinglyOffice, hRoyEx, hdeo.2.1.2.2.2.1, hdeo.2.1.2.2.2.2.1, hdeo.2.2.2⟩

/--
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 944`.
-/
theorem body_directly_entails_inBrief944_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    (∀ k : EvangelicalCounselKind, M.counselProfessed k) ∧
    M.counselFidelityAct.evaluateObjective = .morallyGood :=
  ⟨hBody.consecratedDoctrine.2.2.1,
   hBody.consecratedDoctrine.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=915 span=0..463 register=R3_DEONTIC
@provenance ccc_id=920 span=0..246 register=R2_SACRAMENTAL
@provenance ccc_id=925 span=0..359 register=R2_SACRAMENTAL
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Entailment of `InBrief944` isolating `IP-1547`
(`IP1547_PublicProfessionTypificationBridge`).
-/
theorem body_entails_inBrief944
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1547 : IP1547_PublicProfessionTypificationBridge
      M.consecratedFreedom
      M.counselFidelityAct
      (∀ k : EvangelicalCounselKind, M.counselProfessed k)
      M.publicProfessionTypificationOverAllConsecratedLife) :
    InBrief944 M :=
  have hc := body_directly_entails_inBrief944_core M hBody
  ⟨hc.1, hc.2,
   hip1547.permanentCounselStateToPublicTypification
     hBody.consecratedDoctrine.2.2.2.1 hc.2 hc.1⟩

/--
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Pure direct zero-bridge entailment: `CCC 916, 931` plus `pa945` directly and
non-circularly entail `InBrief945`.
-/
theorem body_directly_entails_inBrief945
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    InBrief945 M := by
  have hbSac := hBody.hierarchyDoctrine.1
  have hbVal := hBody.hierarchyDoctrine.2.1
  rcases hBody.consecratedDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, hGift, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hSurr, _, _, _, hMisGood⟩
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h945, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨h945, hbSac, hbVal, hGift, hSurr, hMisGood⟩

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Master *In Brief* entailment theorem deriving `HierarchyLaityConsecratedInBriefPredicates M`
(`B28: CCC 934..945`) from `CanonicalHierarchyLaityConsecratedBody M` plus `IP-1540 .. IP-1547`.
-/
theorem body_entails_hierarchyLaityConsecrated_inBrief
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1540 : IP1540_CIC207DivineInstitutionAndClericsInLawBridge
      M.ecclesial
      (M.divisionPresent .sacredMinisters ∧ M.divisionPresent .layFaithful)
      M.christSourceInstitutedChurchAndOfficesForSalvation
      M.cic207DivineInstitutionClericsInLaw)
    (hip1541 : IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge
      M.holyOrdersCfg
      M.bishopsWithPriestsPreachGospelWithChristsAuthority
      M.christSourceInstitutedChurchAndOfficesForSalvation
      M.missionToPlantChristsReign)
    (hip1542 : IP1542_CD2DivineInstitutionAndCareOfSoulsBridge
      M.ecclesial
      (M.popeVicarOfChristUniversalPastorUnhinderedPower ∧
       M.properOrdinaryImmediatePowerNotPapalVicars ∧
       M.papalUniversalAuthorityConfirmsAndDefendsBishops)
      M.cd2DivineInstitutionAndCareOfSouls)
    (hip1543 : IP1543_BishopsEstablishedByHolySpiritBridge
      M.ecclesial
      M.bishopVisibleUnityFoundationInParticularChurch
      M.bishopsEstablishedByHolySpirit)
    (hip1544 : IP1544_AA2LayStateChristianVigorLeavenBridge
      M.temporalOrderingAct
      M.confirmationCfg
      M.layInitiativePermeatesSocialPoliticalEconomicSpheres
      M.aa2LayApostolateLeavenInWorld)
    (hip1545 : IP1545_UniversalBaptismalHolinessCallBridge
      M.baptismCfg
      M.confirmationCfg
      M.parentalEducationAct
      (M.laySharesTriuneOffice .priestlyOffice ∧ M.secularWorksMarriageHardshipsSpiritualSacrifice)
      M.lg40UniversalCallToHolinessAllBaptized)
    (hip1546 : IP1546_GS43UniversalPropheticWitnessBridge
      (M.laySharesTriuneOffice .propheticOffice ∧
       M.propheticSensusFideiAndGraceOfWordForEveryBeliever)
      M.evangelizationOrdinaryWorldWordAndLife
      M.gs43PropheticWitnessAllCircumstancesHumanCommunity)
    (hip1547 : IP1547_PublicProfessionTypificationBridge
      M.consecratedFreedom
      M.counselFidelityAct
      (∀ k : EvangelicalCounselKind, M.counselProfessed k)
      M.publicProfessionTypificationOverAllConsecratedLife) :
    HierarchyLaityConsecratedInBriefPredicates M :=
  { ib934 := body_entails_inBrief934 M hBody hip1540
    ib935 := body_entails_inBrief935 M hBody hip1541
    ib936 := body_directly_entails_inBrief936 M hBody
    ib937 := body_entails_inBrief937 M hBody hip1542
    ib938 := body_entails_inBrief938 M hBody hip1543
    ib939 := body_directly_entails_inBrief939 M hBody
    ib940 := body_entails_inBrief940 M hBody hip1544
    ib941 := body_entails_inBrief941 M hBody hip1545
    ib942 := body_entails_inBrief942 M hBody hip1546
    ib943 := body_directly_entails_inBrief943 M hBody
    ib944 := body_entails_inBrief944 M hBody hip1547
    ib945 := body_directly_entails_inBrief945 M hBody }

/-! ## Section 5: Bidirectional Equivalence with `BlindA.Pillar1.HierarchyLaityConsecrated` -/

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Project `(M, hBody)` unconditionally into
`FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyLaityConsecratedBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    HierarchyLaityConsecratedBodyDoctrine :=
  let hH := hBody.hierarchyDoctrine
  let hM := hBody.magisteriumDoctrine
  let hL := hBody.laityDoctrine
  let hC := hBody.consecratedDoctrine
  let hP := hBody.pastoralAnchorsIntact
  { pastoral :=
      { pa896 := M.pa896
        typo901 := M.typo901
        pa905 := M.pa905
        pa913 := M.pa913
        typo917 := M.typo917
        pa918 := M.pa918
        pa921 := M.pa921
        typo932 := M.typo932
        typo933 := M.typo933
        pa942 := M.pa942
        pa945 := M.pa945
        genreCovered := M.pastoralGenreCovered
        allElevenPastoralGenresCovered := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
        anchorIdsMatch := by
          have hp896 := hP.1
          have hp901 := hP.2.2.1
          have hp905 := hP.2.2.2.2.1
          have hp913 := hP.2.2.2.2.2.2.1
          have hp917 := hP.2.2.2.2.2.2.2.2.1
          have hp918 := hP.2.2.2.2.2.2.2.2.2.2.1
          have hp921 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hp932 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hp933 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hp942 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hp945 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht901 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht917 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht932 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht933 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp [ht901, ht917, ht932, ht933, hp896, hp901, hp905, hp913, hp917, hp918,
            hp921, hp932, hp933, hp942, hp945] }
    hierarchy :=
      { trinity := M.trinity
        ecclesial := M.ecclesial
        analogical := M.analogical
        baptismCfg := M.baptismCfg
        holyOrdersCfg := M.holyOrdersCfg
        penanceCfg := M.penanceCfg
        faithfulLife := M.faithfulLife
        servantFreedom := M.servantFreedom
        cooperativeBuildingAct := M.cooperativeBuildingAct
        humbleServiceAct := M.humbleServiceAct
        domineeringAmbitionAct := M.domineeringAmbitionAct
        universalSolicitudeAct := M.universalSolicitudeAct
        christHeadEntity := M.christHeadEntity
        bishopMinisterEntity := M.bishopMinisterEntity
        layFaithfulEntity := M.layFaithfulEntity
        divisionPresent := M.divisionPresent
        gradeActive := M.ordainedGradeActive
        baptismIncorporatesIntoPeopleOfGod :=
          ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1⟩
        trueEqualityOfDignityAndCooperativeActivity :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        diversityOfMinistryForUnityOfMission :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (by intro h; cases h)⟩
        consecratedArisesFromBothGroups := fun origin => by
          cases origin
          · exact Or.inl rfl
          · exact Or.inr rfl
        christSourceInstitutedOfficesForSalvation := true
        emissariesSentNotSelfMandated := true
        ordinationConfersSacredPower :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        headVsMinisterialAnalogicalDistinction :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ministryIntrinsicallyHumbleService :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        collegialUnityReflectsTriuneCommunion :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        bishopInCollegePresbyterInPresbyterium := true
        personalCallAndSacramentalFormulae :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        personalResponsibilityBeforeSender := true
        personalAndCollegialSynthesisInMinistry := true
        apostolicCollegeWithPeterAnalogueToEpiscopalCollege :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        simonPeterRockKeysUniversalShepherd :=
          hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        bindingLoosingSharedWithCollegeUnderHead := true
        popePerpetualVisibleUnityPrincipleVicarOfChrist := true
        popeFullSupremeUniversalPowerUnhindered := true
        collegeHasNoAuthorityApartFromPapalHead := true
        collegeCannotActWithoutPapalAgreement := true
        ecumenicalCouncilRequiresPapalConfirmationOrRecognition := true
        collegeManifestsVarietyUniversalityAndFlockUnity := true
        bishopVisibleUnitySourceInParticularChurch := true
        universalSolicitudeEspeciallyPoorPersecutedMissionaries :=
          ⟨hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        provincesPatriarchatesSynodsEpiscopalConferences := true }
    munera :=
      { ecclesial := M.ecclesial
        eucharistCfg := M.eucharistCfg
        obedienceOfFaithAct := M.obedienceOfFaithAct
        religiousAssentAct := M.religiousAssentAct
        doctrinalRejectionAct := M.doctrinalRejectionAct
        pastoralGoverningAct := M.pastoralGoverningAct
        requiredAssentFor := M.requiredAssentFor
        preachingPrimaryTaskWithChristAuthority := true
        shareInInfallibilityAndSensusFideiAdhesion := hM.2.1
        covenantRootedMagisteriumGuardsFromDeviation := true
        definitivePapalAndConciliarInfallibilityWithinRevelation :=
          ⟨hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ordinaryNonDefinitiveRequiresDistinctReligiousAssent :=
          ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        sanctifyingStewardCenteredOnEucharist :=
          ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        sanctifiesByPrayerWordSacramentsNonDomineeringExample := true
        governingPowerExercisedToEdifyInService :=
          ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        properOrdinaryImmediatePowerNotPapalVicars := true
        papalUniversalPowerConfirmsRatherThanAnnuls := true }
    laity :=
      { baptismCfg := M.baptismCfg
        confirmationCfg := M.confirmationCfg
        matrimonyCfg := M.matrimonyCfg
        emergencySupplyBaptismCfg := M.emergencySupplyBaptismCfg
        royalFreedom := M.royalFreedom
        layConscience := M.layConscience
        temporalOrderingAct := M.temporalOrderingAct
        parentalEducationAct := M.parentalEducationAct
        reverentOpinionAct := M.reverentOpinionAct
        irreverentFactionAct := M.irreverentFactionAct
        royalSelfMasteryAct := M.royalSelfMasteryAct
        passionSlaveryAct := M.passionSlaveryAct
        institutionalReformAct := M.institutionalReformAct
        conscienceHarmonyAct := M.conscienceHarmonyAct
        triuneOfficeShared := M.laySharesTriuneOffice
        laityDistinctFromHolyOrdersAndReligiousState :=
          ⟨hH.1, hH.2.1, hL.2.1⟩
        temporalOrderingTowardChristAndCreatorGlory :=
          ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1⟩
        layInitiativePermeatesSocialPoliticalEconomicSpheres := true
        beingChurchUnderPopeAndBishops := true
        apostolateRightAndDutyFromBaptismAndConfirmation :=
          ⟨hL.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        conjugalChristianLifeAndChildEducation :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        permanentLectorAcolyteAndEmergencySupply :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        propheticWitnessWithSensusFideiAndWordGrace := true
        catecheticalSacredScienceAndMediaCollaboration := true
        canonicalRightDutyToManifestOpinionWithReverence :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        royalFreedomSelfAbnegationOvercomesSinReign :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        collectiveReformOfSinInducingTemporalInstitutions :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        charismBasedCooperationInEcclesialMinistries := true
        canonicalCooperationInGovernanceSynodsTribunals := true
        christianConscienceHarmonizesEcclesialAndCivicDuties :=
          ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
    consecrated :=
      { baptismCfg := M.baptismCfg
        ecclesial := M.ecclesial
        eschatology := M.eschatology
        consecratedFreedom := M.consecratedFreedom
        consecratedLifeGift := M.consecratedLifeGift
        counselFidelityAct := M.counselFidelityAct
        secularLeavenAct := M.secularLeavenAct
        missionaryObligationAct := M.missionaryObligationAct
        counselAbandonmentAct := M.counselAbandonmentAct
        counselProfessed := M.counselProfessed
        formRecognized := M.formRecognized
        entersHierarchicalStructure := M.entersHierarchicalStructure
        belongsToChurchLifeAndHoliness := M.belongsToChurchLifeAndHoliness
        requiresPublicProfessionOfAllThreeCounsels := M.requiresPublicProfessionOfAllThreeCounsels
        takesReligiousVows := M.takesReligiousVows
        outsideHierarchyYetEssentialToLifeAndHoliness := hC.1
        threeCounselsObligatoryInRecognizedPermanentState :=
          ⟨hC.2.2.1, hC.2.2.2.1,
           hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1⟩
        rootedInBaptismTotalLoveAndEschatologicalSign :=
          ⟨hH.1, hH.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        bishopsDiscernGiftsApostolicSeeReservesNewApprovals := true
        eremiticSolitudeSilencePrayerWithoutMandatoryPublicAllThree :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        consecratedVirginsAndWidowsPerpetualChastity :=
          hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        consecratioVirginumRiteHasLiturgicalAndCanonAuthority :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        orderOfVirginsPrayerServiceAndAssociations := true
        religiousLifeLiturgicalPublicVowsCommonLifeSign :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        derivesFromChurchBridalMysterySignifyingCharity := true
        allReligiousCollaborateWithDiocesanBishopAndMissions := true
        secularInstitutesSanctifyWorldFromWithin :=
          hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        secularSacredBondsOrderTemporalThingsLikeLeaven :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        apostolicLifeSocietiesCommonMissionWithoutReligiousVows :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        intimateConsecrationAndSpecialMissionaryObligation :=
          ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
    hierarchyFlags :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    muneraFlags := ⟨rfl, rfl, rfl, rfl, rfl⟩
    laityFlags := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    consecratedFlags := ⟨rfl, rfl, rfl, rfl⟩
    pastoralFlags := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cic207DivineInstitutionClericsInLaw := M.cic207DivineInstitutionClericsInLaw
    cd2DivineInstitutionAndCareOfSouls := M.cd2DivineInstitutionAndCareOfSouls
    bishopsEstablishedByHolySpiritFormula := M.bishopsEstablishedByHolySpirit
    aa2LayApostolateLeavenInWorld := M.aa2LayApostolateLeavenInWorld
    lg40UniversalCallToHolinessAllBaptized := M.lg40UniversalCallToHolinessAllBaptized
    gs43PropheticWitnessInAllCircumstancesHumanCommunity :=
      M.gs43PropheticWitnessAllCircumstancesHumanCommunity
    publicProfessionTypificationOverAllConsecratedLife :=
      M.publicProfessionTypificationOverAllConsecratedLife }

/--
Lift `BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyLaityConsecratedBodyDoctrine`
into `CanonicalHierarchyLaityConsecratedModel`. Note `missionToPlantChristsReign` stays
`False` here because Track A omitted the `CCC 935` reign-planting target.
-/
def blindAToCanonical
    (B : HierarchyLaityConsecratedBodyDoctrine) :
    CanonicalHierarchyLaityConsecratedModel where
  trinity := B.hierarchy.trinity
  ecclesial := B.hierarchy.ecclesial
  analogical := B.hierarchy.analogical
  eschatology := B.consecrated.eschatology
  baptismCfg := B.hierarchy.baptismCfg
  holyOrdersCfg := B.hierarchy.holyOrdersCfg
  penanceCfg := B.hierarchy.penanceCfg
  eucharistCfg := B.munera.eucharistCfg
  confirmationCfg := B.laity.confirmationCfg
  matrimonyCfg := B.laity.matrimonyCfg
  emergencySupplyBaptismCfg := B.laity.emergencySupplyBaptismCfg
  faithfulLife := B.hierarchy.faithfulLife
  consecratedLifeGift := B.consecrated.consecratedLifeGift
  servantFreedom := B.hierarchy.servantFreedom
  royalFreedom := B.laity.royalFreedom
  consecratedFreedom := B.consecrated.consecratedFreedom
  layConscience := B.laity.layConscience
  cooperativeBuildingAct := B.hierarchy.cooperativeBuildingAct
  humbleServiceAct := B.hierarchy.humbleServiceAct
  domineeringAmbitionAct := B.hierarchy.domineeringAmbitionAct
  universalSolicitudeAct := B.hierarchy.universalSolicitudeAct
  obedienceOfFaithAct := B.munera.obedienceOfFaithAct
  religiousAssentAct := B.munera.religiousAssentAct
  doctrinalRejectionAct := B.munera.doctrinalRejectionAct
  pastoralGoverningAct := B.munera.pastoralGoverningAct
  temporalOrderingAct := B.laity.temporalOrderingAct
  parentalEducationAct := B.laity.parentalEducationAct
  reverentOpinionAct := B.laity.reverentOpinionAct
  irreverentFactionAct := B.laity.irreverentFactionAct
  royalSelfMasteryAct := B.laity.royalSelfMasteryAct
  passionSlaveryAct := B.laity.passionSlaveryAct
  institutionalReformAct := B.laity.institutionalReformAct
  conscienceHarmonyAct := B.laity.conscienceHarmonyAct
  counselFidelityAct := B.consecrated.counselFidelityAct
  secularLeavenAct := B.consecrated.secularLeavenAct
  missionaryObligationAct := B.consecrated.missionaryObligationAct
  counselAbandonmentAct := B.consecrated.counselAbandonmentAct
  christHeadEntity := B.hierarchy.christHeadEntity
  bishopMinisterEntity := B.hierarchy.bishopMinisterEntity
  layFaithfulEntity := B.hierarchy.layFaithfulEntity
  divisionPresent := B.hierarchy.divisionPresent
  consecratedArisesFromDivision := fun d =>
    B.hierarchy.divisionPresent d ∧ ∀ k : EvangelicalCounselKind, B.consecrated.counselProfessed k
  faithfulSharesTriuneOffice := B.laity.triuneOfficeShared
  episcopalMunusEntrusted := fun _ =>
    B.hierarchy.christSourceInstitutedOfficesForSalvation = true ∧
    B.munera.preachingPrimaryTaskWithChristAuthority = true
  ordainedGradeActive := B.hierarchy.gradeActive
  actsInPersonaChristiCapitis := fun
    | .bishop | .presbyter => B.hierarchy.emissariesSentNotSelfMandated = true
    | .deacon => False
  servesInDiaconiaLiturgyWordCharity := fun
    | .deacon => B.hierarchy.emissariesSentNotSelfMandated = true
    | _ => False
  requiredAssentFor := B.munera.requiredAssentFor
  laySharesTriuneOffice := B.laity.triuneOfficeShared
  laySupplyOfficePermittedInNecessity := fun _ =>
    B.laity.emergencySupplyBaptismCfg.isValid = true ∧
    B.laity.emergencySupplyBaptismCfg.isLicit = true
  counselProfessed := B.consecrated.counselProfessed
  formRecognized := B.consecrated.formRecognized
  entersHierarchicalStructure := B.consecrated.entersHierarchicalStructure
  belongsToChurchLifeAndHoliness := B.consecrated.belongsToChurchLifeAndHoliness
  requiresPublicProfessionOfAllThreeCounsels := B.consecrated.requiresPublicProfessionOfAllThreeCounsels
  takesReligiousVows := B.consecrated.takesReligiousVows
  pa896 := B.pastoral.pa896
  pa901 := B.pastoral.typo901.anchor
  pa905 := B.pastoral.pa905
  pa913 := B.pastoral.pa913
  pa917 := B.pastoral.typo917.anchor
  pa918 := B.pastoral.pa918
  pa921 := B.pastoral.pa921
  pa932 := B.pastoral.typo932.anchor
  pa933 := B.pastoral.typo933.anchor
  pa942 := B.pastoral.pa942
  pa945 := B.pastoral.pa945
  typo901 := B.pastoral.typo901
  typo917 := B.pastoral.typo917
  typo932 := B.pastoral.typo932
  typo933 := B.pastoral.typo933
  pastoralGenreCovered := B.pastoral.genreCovered
  goodShepherdModelAndIgnatianUnity :=
    B.pastoral.goodShepherdCompassionAndIgnatianBishopAttachment = true
  secularWorksMarriageHardshipsSpiritualSacrifice :=
    B.pastoral.secularWorksMarriageTrialsConsecratedInEucharist = true
  offeredInEucharistConsecratingWorld :=
    B.pastoral.secularWorksMarriageTrialsConsecratedInEucharist = true
  evangelizationOrdinaryWorldWordAndLife :=
    B.pastoral.ordinaryLifeTestimonyJoinedWithSpokenGospel = true
  spokenProclamationToUnbelieversAndFaithful :=
    B.pastoral.ordinaryLifeTestimonyJoinedWithSpokenGospel = true
  everyPersonWitnessAndLivingInstrument :=
    B.pastoral.everyBaptizedBelieverWitnessAndLivingInstrument = true
  counselSeedTreeMultipliesHolinessForBody :=
    B.pastoral.branchingCounselTreeMultipliesBodyHoliness = true
  earlyHermitsAndFoundersApprovedByChurch :=
    B.pastoral.earlySolitaryAndFoundationalCommunitiesApproved = true
  hermitSilencePreachesCrucifiedGlory :=
    B.pastoral.hermitSilencePreachesIntimacyWithCrucifiedLord = true
  consecratedKenoticSignAndBeatitudeSpiritForWorld :=
    B.pastoral.kenoticBeatitudeSpiritRequiredForWorldOffering = true
  publicOrSecretWitnessPreludesHeavenlyResurrection :=
    B.pastoral.publicOrHiddenWitnessPreludesResurrectionKingdom = true
  baptizedCalledToMissionByProperCondition :=
    B.hierarchy.faithfulLife.adoptedFilialStatus = true
  rebirthEstablishesEqualityOfDignityAndActivity :=
    B.hierarchy.cooperativeBuildingAct.isIntegralGood = true
  willedDiversityServesMissionUnity :=
    B.hierarchy.divisionPresent .sacredMinisters ∧ B.hierarchy.divisionPresent .layFaithful
  laityOwnAssignmentInChurchAndWorld :=
    B.laity.temporalOrderingAct.isIntegralGood = true
  christSourceInstitutedChurchAndOfficesForSalvation :=
    B.hierarchy.christSourceInstitutedOfficesForSalvation = true
  sacredPowerDedicatedToBrethrenSalvation :=
    B.hierarchy.christSourceInstitutedOfficesForSalvation = true
  noSelfProclamationSelfMandateOrSelfGrace :=
    B.hierarchy.emissariesSentNotSelfMandated = true
  emissaryActsByChristsAuthorityNotMereMember :=
    B.hierarchy.emissariesSentNotSelfMandated = true
  bishopsPriestsActInPersonaChristiCapitis :=
    B.hierarchy.holyOrdersCfg.isValid = true
  deaconsDiaconiaInCommunionWithBishopAndPresbyterate :=
    B.hierarchy.gradeActive .deacon
  wordAndGraceNotMinistersOwnGivenForOthers :=
    B.hierarchy.humbleServiceAct.isIntegralGood = true
  twelveChosenSentTogetherReflectingTriuneCommunion :=
    B.hierarchy.ecclesial.foundation.builtOnTwelveApostles = true
  bishopInCollegeAndPresbyterInPresbyterium :=
    B.hierarchy.bishopInCollegePresbyterInPresbyterium = true
  personalCallWitnessAndResponsibilityBeforeSender :=
    B.hierarchy.personalResponsibilityBeforeSender = true
  ministrySynthesizesPersonalCharacterAndCollegialForm :=
    B.hierarchy.personalAndCollegialSynthesisInMinistry = true
  particularCareComplementsUniversalSolicitude :=
    B.hierarchy.personalAndCollegialSynthesisInMinistry = true
  twelvePermanentAssemblyParallelToRomanPontiffAndBishops :=
    B.hierarchy.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  simonAloneRockKeysShepherdAndCollegeBindingLoosing :=
    B.hierarchy.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.hierarchy.bindingLoosingSharedWithCollegeUnderHead = true
  apostolicPastoralOfficeContinuedUnderPapalPrimacy :=
    B.hierarchy.ecclesial.foundation.petrinePrimacyAndSuccession = true
  popeVisibleUnitySourceOfBishopsAndAllFaithful :=
    B.hierarchy.popePerpetualVisibleUnityPrincipleVicarOfChrist = true
  popeVicarOfChristUniversalPastorUnhinderedPower :=
    B.hierarchy.popeFullSupremeUniversalPowerUnhindered = true
  collegeHasAuthorityOnlyWithPapalHead :=
    B.hierarchy.collegeHasNoAuthorityApartFromPapalHead = true
  collegeSupremeFullPowerRequiresPapalAgreement :=
    B.hierarchy.collegeCannotActWithoutPapalAgreement = true
  ecumenicalCouncilRequiresPapalConfirmation :=
    B.hierarchy.ecumenicalCouncilRequiresPapalConfirmationOrRecognition = true
  collegeExpressesVarietyUniversalityAndFlockUnity :=
    B.hierarchy.collegeManifestsVarietyUniversalityAndFlockUnity = true
  bishopVisibleUnityFoundationInParticularChurch :=
    B.hierarchy.bishopVisibleUnitySourceInParticularChurch = true
  bishopRulesOwnChurchAsPortionForWholeMysticalBody :=
    B.hierarchy.universalSolicitudeAct.isIntegralGood = true
  provincesPatriarchatesSynodsAndEpiscopalConferences :=
    B.hierarchy.provincesPatriarchatesSynodsEpiscopalConferences = true
  bishopsWithPriestsPreachGospelWithChristsAuthority :=
    B.munera.preachingPrimaryTaskWithChristAuthority = true
  christTruthConfersInfallibilityShareAndSensusFidei :=
    B.munera.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  magisteriumLinkedToCovenantGuaranteesErrorFreeFaith :=
    B.munera.covenantRootedMagisteriumGuardsFromDeviation = true
  shepherdsEndowedWithInfallibilityCharismInFaithMorals :=
    B.munera.covenantRootedMagisteriumGuardsFromDeviation = true
  definitivePapalAndConciliarInfallibilityWithinRevelation :=
    B.munera.obedienceOfFaithAct.evaluateObjective = .morallyGood
  infallibilityExtendsToDepositOfRevelation :=
    B.munera.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  ordinaryMagisteriumDivineAssistanceForRevelation :=
    B.munera.religiousAssentAct.evaluateObjective = .morallyGood
  religiousAssentDistinctYetExtensionOfFaith :=
    MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill
  eucharistCenterOfParticularChurchSanctifyingSteward :=
    B.munera.eucharistCfg.isValid = true
  sanctifiesByPrayerWordSacramentsAndNonDomineeringExample :=
    B.munera.sanctifiesByPrayerWordSacramentsNonDomineeringExample = true
  bishopsVicarsLegatesOfChristGovernByCounselAndPower :=
    B.munera.pastoralGoverningAct.isIntegralGood = true
  properOrdinaryImmediatePowerNotPapalVicars :=
    B.munera.properOrdinaryImmediatePowerNotPapalVicars = true
  papalUniversalAuthorityConfirmsAndDefendsBishops :=
    B.munera.papalUniversalPowerConfirmsRatherThanAnnuls = true
  episcopalPowerExercisedWithWholeChurchUnderPope :=
    B.hierarchy.collegeHasNoAuthorityApartFromPapalHead = true
  laityDistinctFromHolyOrdersAndApprovedReligiousState :=
    B.laity.baptismCfg.isValid = true
  laityOwnPartInChurchAndWorldMission :=
    B.laity.temporalOrderingAct.isIntegralGood = true
  temporalOrderingAccordingToGodsWillAndCreatorGlory :=
    B.laity.temporalOrderingAct.evaluateObjective = .morallyGood
  layInitiativePermeatesSocialPoliticalEconomicSpheres :=
    B.laity.layInitiativePermeatesSocialPoliticalEconomicSpheres = true
  consciousnessOfBeingChurchUnderPopeAndBishops :=
    B.laity.beingChurchUnderPopeAndBishops = true
  baptismConfirmationApostolateRightDutyAndUrgency :=
    B.laity.confirmationCfg.isValid = true
  conjugalChristianSpiritAndChildEducation :=
    B.laity.matrimonyCfg.isLicit = true ∧
    B.laity.parentalEducationAct.evaluateObjective = .morallyGood
  permanentAdmissionToLectorAndAcolyteMinistries :=
    B.laity.emergencySupplyBaptismCfg.isValid = true
  propheticSensusFideiAndGraceOfWordForEveryBeliever :=
    B.laity.propheticWitnessWithSensusFideiAndWordGrace = true
  catecheticalSacredSciencesAndMediaCollaboration :=
    B.laity.catecheticalSacredScienceAndMediaCollaboration = true
  manifestOpinionToPastorsAndFaithfulWithReverence :=
    B.laity.reverentOpinionAct.evaluateObjective = .morallyGood
  royalFreedomFromChristsObedienceOvercomesSinReign :=
    B.laity.royalFreedom.isAuthenticExercise = true
  remedySinInducingInstitutionsTowardJusticeAndVirtue :=
    B.laity.institutionalReformAct.evaluateObjective = .morallyGood
  charismBasedCooperationInEcclesialService :=
    B.laity.charismBasedCooperationInEcclesialMinistries = true
  canonicalCooperationInCouncilsSynodsAndTribunals :=
    B.laity.canonicalCooperationInGovernanceSynodsTribunals = true
  distinguishAndHarmonizeEcclesialCivicDutiesUnderGod :=
    B.laity.conscienceHarmonyAct.evaluateObjective = .morallyGood
  universalCharityCallEntailsCounselObligationInPermanentState :=
    B.consecrated.counselFidelityAct.evaluateObjective = .morallyGood
  closerFollowingTotalDedicationAndWorldToComeGlory :=
    B.consecrated.eschatology.isCanonical = true
  bishopsDiscernGiftsApostolicSeeReservesNewApproval :=
    B.consecrated.bishopsDiscernGiftsApostolicSeeReservesNewApprovals = true
  eremiticSolitudeSilenceAssiduousPrayerAndPenance :=
    B.consecrated.formRecognized .eremiticLife
  virginsAndWidowsApprovedChastityForKingdom :=
    B.consecrated.formRecognized .consecratedVirginsAndWidows
  consecratioVirginumMysticalBetrothalSacredPersonSign :=
    B.consecrated.formRecognized .consecratedVirginsAndWidows
  orderOfVirginsPrayerServiceAndSupportAssociations :=
    B.consecrated.orderOfVirginsPrayerServiceAndAssociations = true
  religiousLifeCanonicalErectionLiturgicalCommonUnionSign :=
    B.consecrated.takesReligiousVows .religiousLife = true
  religiousLifeGiftFromChurchBridalCharitySign :=
    B.consecrated.derivesFromChurchBridalMysterySignifyingCharity = true
  allReligiousCollaborateWithDiocesanBishopAndMissions :=
    B.consecrated.allReligiousCollaborateWithDiocesanBishopAndMissions = true
  secularInstitutesStriveInWorldForInnerSanctification :=
    B.consecrated.formRecognized .secularInstitutes
  secularInstitutesCommitBySacredBondsAsLeaven :=
    B.consecrated.secularLeavenAct.evaluateObjective = .morallyGood
  apostolicSocietiesCommonPurposeAndConstitutionsWithoutVows :=
    B.consecrated.takesReligiousVows .societiesOfApostolicLife = false
  totalSurrenderToGodLovedAboveAllAndChurchGood :=
    B.consecrated.consecratedLifeGift.isActive = true
  firstMissionLiveConsecrationAndSpecialMissionaryObligation :=
    B.consecrated.missionaryObligationAct.evaluateObjective = .morallyGood
  cic207DivineInstitutionClericsInLaw := B.cic207DivineInstitutionClericsInLaw
  missionToPlantChristsReign := False
  cd2DivineInstitutionAndCareOfSouls := B.cd2DivineInstitutionAndCareOfSouls
  bishopsEstablishedByHolySpirit := B.bishopsEstablishedByHolySpiritFormula
  aa2LayApostolateLeavenInWorld := B.aa2LayApostolateLeavenInWorld
  lg40UniversalCallToHolinessAllBaptized := B.lg40UniversalCallToHolinessAllBaptized
  gs43PropheticWitnessAllCircumstancesHumanCommunity :=
    B.gs43PropheticWitnessInAllCircumstancesHumanCommunity
  publicProfessionTypificationOverAllConsecratedLife :=
    B.publicProfessionTypificationOverAllConsecratedLife

/--
@provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=876 span=0..438 register=R2_SACRAMENTAL
@provenance ccc_id=901 span=0..761 register=R4_PASTORAL
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL
Every `BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyLaityConsecratedBodyDoctrine`
satisfying the audited grace-cooperation, non-erroneous conscience, secular-vow, and
typological fulfillment checks lifts into `CanonicalHierarchyLaityConsecratedBody`.
-/
theorem blindA_withAuditCoherence_implies_canonicalBody
    (B : HierarchyLaityConsecratedBodyDoctrine)
    (hGraceAudit :
      B.hierarchy.faithfulLife.grace.sanctifyingGrace = true ∧
      B.hierarchy.servantFreedom.cooperatingWithGrace = true ∧
      B.laity.royalFreedom.cooperatingWithGrace = true ∧
      B.consecrated.consecratedFreedom.cooperatingWithGrace = true ∧
      B.consecrated.consecratedLifeGift.adoptedFilialStatus = true)
    (hConscAudit :
      B.laity.layConscience.invincibleIgnorance = false ∧
      B.laity.layConscience.culpableNegligence = false)
    (hSecAudit :
      B.consecrated.takesReligiousVows .secularInstitutes = false)
    (hTypoAudit :
      B.pastoral.typo901.fulfillmentCccIds = [358, 784, 1268, 1368] ∧
      B.pastoral.typo917.fulfillmentCccIds = [925, 927, 2684] ∧
      B.pastoral.typo932.fulfillmentCccIds = [775, 933, 1716] ∧
      B.pastoral.typo933.fulfillmentCccIds = [672, 769, 1042]) :
    CanonicalHierarchyLaityConsecratedBody (blindAToCanonical B) := by
  have hbap := B.hierarchy.baptismIncorporatesIntoPeopleOfGod
  have heq := B.hierarchy.trueEqualityOfDignityAndCooperativeActivity
  have hdiv := B.hierarchy.diversityOfMinistryForUnityOfMission
  have hord := B.hierarchy.ordinationConfersSacredPower
  have hana := B.hierarchy.headVsMinisterialAnalogicalDistinction
  have hser := B.hierarchy.ministryIntrinsicallyHumbleService
  have htri := B.hierarchy.collegialUnityReflectsTriuneCommunion
  have hpen := B.hierarchy.personalCallAndSacramentalFormulae
  have hec := B.hierarchy.apostolicCollegeWithPeterAnalogueToEpiscopalCollege
  have hsol := B.hierarchy.universalSolicitudeEspeciallyPoorPersecutedMissionaries
  have hfl := B.hierarchyFlags
  have hmf := B.muneraFlags
  have hlf := B.laityFlags
  have hcf := B.consecratedFlags
  have hpf := B.pastoralFlags
  have hdef := B.munera.definitivePapalAndConciliarInfallibilityWithinRevelation
  have hordm := B.munera.ordinaryNonDefinitiveRequiresDistinctReligiousAssent
  have heuc := B.munera.sanctifyingStewardCenteredOnEucharist
  have hgov := B.munera.governingPowerExercisedToEdifyInService
  have hlay := B.laity.laityDistinctFromHolyOrdersAndReligiousState
  have htem := B.laity.temporalOrderingTowardChristAndCreatorGlory
  have hcon := B.laity.apostolateRightAndDutyFromBaptismAndConfirmation
  have hmat := B.laity.conjugalChristianLifeAndChildEducation
  have hsup := B.laity.permanentLectorAcolyteAndEmergencySupply
  have hrev := B.laity.canonicalRightDutyToManifestOpinionWithReverence
  have hroy := B.laity.royalFreedomSelfAbnegationOvercomesSinReign
  have href := B.laity.collectiveReformOfSinInducingTemporalInstitutions
  have hhar := B.laity.christianConscienceHarmonizesEcclesialAndCivicDuties
  have hcs := B.consecrated.threeCounselsObligatoryInRecognizedPermanentState
  have hrt := B.consecrated.rootedInBaptismTotalLoveAndEschatologicalSign
  have her := B.consecrated.eremiticSolitudeSilencePrayerWithoutMandatoryPublicAllThree
  have h923 := B.consecrated.consecratioVirginumRiteHasLiturgicalAndCanonAuthority
  have hrel := B.consecrated.religiousLifeLiturgicalPublicVowsCommonLifeSign
  have hscl := B.consecrated.secularSacredBondsOrderTemporalThingsLikeLeaven
  have hsoc := B.consecrated.apostolicLifeSocietiesCommonMissionWithoutReligiousVows
  have hmis := B.consecrated.intimateConsecrationAndSpecialMissionaryObligation
  have hids := B.pastoral.anchorIdsMatch
  simp only [List.cons.injEq, and_true] at hids
  rcases hids with ⟨id896, id901, id905, id913, id917, id918, id921, id932, id933, id942, id945⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hbap.1, hbap.2.1, hbap.2.2.1, hbap.2.2.2.1, hbap.2.2.2.2.1,
      hbap.2.2.2.2.2.1, hGraceAudit.1, hbap.2.2.2.2.2.2,
      hlay.2.2, hbap.2.2.2.2.2.2, heq.2.1, heq.1, heq.2.1, heq.2.2,
      hdiv.1, fun d => ⟨hdiv.1 d, hcs.1⟩, fun _ => ⟨hfl.christSource, hmf.preachingPrimary⟩,
      ⟨hdiv.1 .sacredMinisters, hdiv.1 .layFaithful⟩, htem.2.1,
      hfl.christSource, hfl.christSource, hfl.sentNotSelfMandated, hfl.sentNotSelfMandated,
      hord.2.1, hord.2.2.2.2.2.2.2 .deacon,
      hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1,
      hord.2.2.2.2.2.1, hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2,
      hfl.sentNotSelfMandated, hfl.sentNotSelfMandated, id, hfl.sentNotSelfMandated,
      hana.1, hana.2.1, hana.2.2.1, hana.2.2.2.1, hana.2.2.2.2,
      hser.2.2.1, hser.1, hGraceAudit.2.1, hser.2.1, hser.2.2.1, hser.2.2.2.1,
      hser.2.2.2.2.1, hser.2.2.2.2.2,
      htri.1, htri.2.1, htri.2.2, htri.2.2, hfl.collegeAndPresbyterium,
      hpen.1, hpen.2.1, hpen.2.2.1, hpen.2.2.2,
      hfl.personalResponsibility, hfl.personalCollegialSynthesis, hfl.personalCollegialSynthesis,
      hec.1, hec.2, hec.2,
      B.hierarchy.simonPeterRockKeysUniversalShepherd,
      ⟨B.hierarchy.simonPeterRockKeysUniversalShepherd, hfl.bindingLoosingShared⟩,
      B.hierarchy.simonPeterRockKeysUniversalShepherd,
      hfl.popeUnityPrinciple, hfl.popeSupremeUnhindered,
      hfl.collegeNeedsPapalHead, hfl.collegeNeedsPapalConsent, hfl.councilNeedsPapalConfirm,
      hfl.collegeVarietyAndUnity, hfl.particularChurchUnity,
      hsol.2.1, hsol.1, hsol.2.1, hsol.2.2, hfl.supraDiocesanStructures⟩
  · have hDep : B.hierarchy.ecclesial.foundation.preservesApostolicDepositOfFaith = true := by
      have hv := hec.1
      simp only [EcclesialCommunion.isCanonical, PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hv
      exact hv.1.1.1.1.2.1.2
    refine ⟨hmf.preachingPrimary, hDep,
      B.munera.shareInInfallibilityAndSensusFideiAdhesion,
      hmf.guardsFromDeviation, hmf.guardsFromDeviation,
      hdef.1, hdef.2.1, hdef.2.2.2.2, B.munera.shareInInfallibilityAndSensusFideiAdhesion,
      hdef.2.2.1, hdef.2.2.2.1, hdef.2.2.2.2,
      hordm.1, hordm.2.1, hordm.2.2.2.2.1, hordm.2.1,
      hordm.2.2.1, hordm.2.2.2.1, hordm.2.2.2.2.1, hordm.2.2.2.2.2.1, hordm.2.2.2.2.2.2,
      heuc.1, heuc.2.1, heuc.2.2.1, heuc.2.2.2, heuc.2.1, hmf.sanctifyingMeans,
      hgov.1, hgov.2.1, hgov.2.2, hgov.2.1,
      hmf.properNotVicars, hmf.papalConfirmsNotAnnuls, hfl.collegeNeedsPapalHead⟩
  · refine ⟨hlay.2.1, hlay.2.2, htem.2.1, htem.2.2, htem.1, htem.2.1, htem.2.2,
      hlf.layInitiative, hlf.beingChurch,
      hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hcon.2.1,
      hmat.1, hmat.2.1, hmat.2.2.1, ⟨hmat.2.2.1, hmat.2.2.2.2.2⟩,
      hmat.2.2.2.1, hmat.2.2.2.2.1, hmat.2.2.2.2.2,
      hsup.2.2.2.1, fun _ => ⟨hsup.2.2.2.1, hsup.2.2.2.2⟩,
      hsup.1, hsup.2.1, hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2,
      hlf.propheticWitness, hlf.catecheticalMedia,
      hrev.2.2.1, hrev.1, hrev.2.1, hrev.2.2.1, hrev.2.2.2.1, hrev.2.2.2.2,
      hroy.1, hroy.1, hGraceAudit.2.2.1, hroy.2.1, hroy.2.2.1, hroy.2.2.2.1,
      hroy.2.2.2.2.1, hroy.2.2.2.2.2,
      href.2.2, href.1, href.2.1, href.2.2,
      hlf.charismMinistries, hlf.governanceSynods,
      hhar.2.2.2.2, hhar.1, hConscAudit.1, hConscAudit.2, hhar.2.1,
      hhar.2.2.1, hhar.2.2.2.1, hhar.2.2.2.2⟩
  · refine ⟨B.consecrated.outsideHierarchyYetEssentialToLifeAndHoliness,
      hcs.2.2.2.2.1, hcs.1, hcs.2.1, hGraceAudit.2.2.2.1,
      hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, hcs.2.2.2.2.2.2,
      hrt.2.2.1, hGraceAudit.2.2.2.2, hrt.2.2.2, hrt.2.2.2,
      hcf.apostolicSeeReservesNew,
      her.1, her.2, her.1,
      B.consecrated.consecratedVirginsAndWidowsPerpetualChastity,
      B.consecrated.consecratedVirginsAndWidowsPerpetualChastity,
      h923.1, h923.2,
      B.consecrated.consecratedVirginsAndWidowsPerpetualChastity,
      hcf.orderOfVirginsActive,
      hrel.1, hrel.2.1, hrel.2.2, hrel.2.2, hcf.bridalMysteryOrigin, hcf.diocesanMissionCollab,
      B.consecrated.secularInstitutesSanctifyWorldFromWithin, hSecAudit,
      B.consecrated.secularInstitutesSanctifyWorldFromWithin,
      hscl.2.2, hscl.1, hscl.2.1, hscl.2.2,
      hsoc.1, hsoc.2, hsoc.2,
      hrt.2.2.1, hmis.2.2, hmis.1, hmis.2.1, hmis.2.2⟩
  · refine ⟨id896, B.pastoral.pa896.isPastoral,
      id901, B.pastoral.typo901.anchor.isPastoral,
      id905, B.pastoral.pa905.isPastoral,
      id913, B.pastoral.pa913.isPastoral,
      id917, B.pastoral.typo917.anchor.isPastoral,
      id918, B.pastoral.pa918.isPastoral,
      id921, B.pastoral.pa921.isPastoral,
      id932, B.pastoral.typo932.anchor.isPastoral,
      id933, B.pastoral.typo933.anchor.isPastoral,
      id942, B.pastoral.pa942.isPastoral,
      id945, B.pastoral.pa945.isPastoral,
      rfl, hTypoAudit.1, rfl, hTypoAudit.2.1, rfl, hTypoAudit.2.2.1, rfl, hTypoAudit.2.2.2,
      B.pastoral.allElevenPastoralGenresCovered,
      hpf.p896, hpf.p901, hpf.p901, hpf.p905, hpf.p905, hpf.p913, hpf.p917, hpf.p918,
      hpf.p921, hpf.p932, hpf.p933⟩

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Exact unconditional `↔` equivalence for `InBrief934` and `936..945`, and
modulo `M.missionToPlantChristsReign` for `InBrief935`, between
`CanonicalHierarchyLaityConsecratedModel` and `BlindA` under `toBlindADoctrine`.
-/
theorem canonical_inBrief_iff_blindA_core
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief934 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief934 A) ∧
    (InBrief935 M ↔
      (FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief935 A ∧
       M.missionToPlantChristsReign)) ∧
    (InBrief936 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief936 A) ∧
    (InBrief937 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief937 A) ∧
    (InBrief938 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief938 A) ∧
    (InBrief939 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief939 A) ∧
    (InBrief940 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief940 A) ∧
    (InBrief941 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief941 A) ∧
    (InBrief942 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief942 A) ∧
    (InBrief943 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief943 A) ∧
    (InBrief944 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief944 A) ∧
    (InBrief945 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief945 A) := by
  intro A
  have hc34 := body_directly_entails_inBrief934_core M hBody
  have hc35 := body_directly_entails_inBrief935_core M hBody
  have hc36 := body_directly_entails_inBrief936 M hBody
  have hc37 := body_directly_entails_inBrief937_core M hBody
  have hc38 := body_directly_entails_inBrief938_core M hBody
  have hc39 := body_directly_entails_inBrief939 M hBody
  have hc40 := body_directly_entails_inBrief940_core M hBody
  have hc41 := body_directly_entails_inBrief941_core M hBody
  have hc42 := body_directly_entails_inBrief942_core M hBody
  have hc43 := body_directly_entails_inBrief943 M hBody
  have hc44 := body_directly_entails_inBrief944_core M hBody
  have hc45 := body_directly_entails_inBrief945 M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨hc34.1, hc34.2.1, hc34.2.2.1,
        (fun d => match d with | .sacredMinisters => Or.inl rfl | .layFaithful => Or.inr rfl),
        hc34.2.2.2.2, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc34.1, hc34.2.1, hc34.2.2.1, hc34.2.2.2.1, hc34.2.2.2.2,
        h.divineInstitutionClericsLaityAndConsecratedFromBoth.2.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨⟨rfl, rfl, hc35.2.2.1, hc35.2.2.2.1, hc35.2.2.2.2.1, rfl⟩⟩, h.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc35.1, hc35.2.1, hc35.2.2.1, hc35.2.2.2.1, hc35.2.2.2.2.1, hc35.2.2.2.2.2, h.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.body_directly_entails_inBrief936 A
    · intro _
      exact hc36
  · constructor
    · intro h
      exact ⟨⟨rfl, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc37.1, hc37.2.1, hc37.2.2,
        h.papalDivineInstitutionSupremeFullImmediateCareOfSouls.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc38.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨hc38.1, hc38.2, h.bishopsBySpiritSucceedApostlesAndFoundLocalUnity.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.body_directly_entails_inBrief939 A
    · intro _
      exact hc39
  · constructor
    · intro h
      exact ⟨⟨hc40.1, rfl, hc40.2.2, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc40.1, hc40.2.1, hc40.2.2, h.laySecularStateCalledAsChristianLeaven.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc41.1, hc41.2.1, hc41.2.2.1, rfl, hc41.2.2.2.2, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc41.1, hc41.2.1, hc41.2.2.1, hc41.2.2.2.1, hc41.2.2.2.2,
        h.layPriesthoodDisplaysInitiationGraceAndUniversalHoliness.2.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc42.1, hc42.2.1, rfl, rfl, rfl, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc42.1, hc42.2.1, hc42.2.2.1, hc42.2.2.2,
        h.layPropheticWitnessInAllCircumstancesHumanCommunity.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.body_directly_entails_inBrief943 A
    · intro _
      exact hc43
  · constructor
    · intro h
      exact ⟨⟨hc44.1, hc44.2, h.2.2⟩⟩
    · intro h
      exact ⟨hc44.1, hc44.2, h.consecratedPublicCounselsInStableRecognizedState.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.body_directly_entails_inBrief945 A
    · intro _
      exact hc45

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Pairwise `↔` equivalence across all `12` *In Brief* propositions (`CCC 934..945`)
between `CanonicalHierarchyLaityConsecratedModel` and `BlindA`, parameterized by
`IP-1541`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalHierarchyLaityConsecratedModel)
    (hBody : CanonicalHierarchyLaityConsecratedBody M)
    (hip1541 : IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge
      M.holyOrdersCfg
      M.bishopsWithPriestsPreachGospelWithChristsAuthority
      M.christSourceInstitutedChurchAndOfficesForSalvation
      M.missionToPlantChristsReign) :
    let A := toBlindADoctrine M hBody
    (InBrief934 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief934 A) ∧
    (InBrief935 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief935 A) ∧
    (InBrief936 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief936 A) ∧
    (InBrief937 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief937 A) ∧
    (InBrief938 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief938 A) ∧
    (InBrief939 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief939 A) ∧
    (InBrief940 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief940 A) ∧
    (InBrief941 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief941 A) ∧
    (InBrief942 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief942 A) ∧
    (InBrief943 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief943 A) ∧
    (InBrief944 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief944 A) ∧
    (InBrief945 M ↔ FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief945 A) := by
  have hcore := canonical_inBrief_iff_blindA_core M hBody
  have hc35 := body_directly_entails_inBrief935_core M hBody
  have hReign := hip1541.apostolicMissionToPlantingReign
    hc35.2.2.1 hc35.2.2.2.1 hc35.2.2.2.2.2 hc35.1
  refine ⟨hcore.1, ?_, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2⟩
  constructor
  · intro h; exact (hcore.2.1.mp h).1
  · intro h; exact hcore.2.1.mpr ⟨h, hReign⟩

end FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated
