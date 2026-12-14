import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen
import FormalCCC.ImplicitPremises.Pillar1.LifeEverlastingAndAmen

/-!
Adjudicated canonical formalization of Cluster `P1_32_LifeEverlastingAndAmen`
(`CCC 1020..1065`, Tier 2, `inBriefBlock_33` / `B33` over body `1020..1050` plus
concluding non-In-Brief Creedal Amen `1061..1065`):
- Independently audits `BlindA.Pillar1.LifeEverlastingAndAmen` against
  `paragraphs.jsonl` and `structural_index.json`, locking
  `CanonicalLifeEverlastingAndAmenModel`, `CanonicalLifeEverlastingAndAmenBody`
  (`CCC 1020..1050` + `1061..1065`), and `LifeEverlastingAndAmenInBriefPredicates`
  (`CCC 1051..1060`).
- Strengthens Track A by:
  1. Verifying all `46` structural nodes (`1020..1065`), primary counts (`33 R1`,
     `3 R2`, `3 R3`, `7 R4`), all `19` secondary-register nodes (`9 R1`, `2 R2`,
     `7 R3`, `3 R4`), and verifying inside Body that `1061..1065` carry
     `isInBrief = false` and `summarizedByInBriefIds = []`;
  2. Anchoring all `7` `R4_PASTORAL` nodes (`1027, 1058, 1061..1065`) via
     `PastoralAnchor` (`5` carrying `LiturgicalPrayerAnchor`), enforcing
     `disposesToOpenReception = true` and exact footnote profiles inside Body;
  3. Strengthening sacramental liceity on `1020` and `1037`, checking all three
     `particularOutcomeOf` branches (`true true`, `true false`, `false false`),
     and modeling full `R3_DEONTIC` `MoralAct` pairs on `1033, 1038..1039, 1041,
     1049, 1050, 1064` with `good_end_and_consequences_cannot_redeem_intrinsic_evil`;
  4. De-compressing Track A's `17` `Bool` flags across `1021..1063`, enforcing
     full pairwise injectivity across all cluster taxonomies, and restoring
     `1035` separation/happiness clauses in zero-bridge `InBrief1057` alongside
     `1042, 1050` glorified reign and 1 Cor 15:28 clauses in zero-bridge `InBrief1060`;
  5. Splitting `1053` atomically into `IP-1642` (`CPG 29` heavenly Church/angels)
     and `IP-1643` (`CCC 956` saintly intercession/concern) and splitting `1058` into
     `IP-1646` (no self-salvation/parting prayer) and `IP-1647` (`1 Tim 2:4` & `Mt 19:26`),
     alongside `IP-1640, 1641, 1644, 1645, 1648`.
- Proves bidirectional correspondence (`BlindA ↔ CanonicalLifeEverlastingAndAmenModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.LifeEverlastingAndAmen
open FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen
  (LifeEverlastingPastoralGenre LifeEverlastingPastoralAnchor
   ViaticumTransitionSacrament HeavenBeatitudeAspect SuffragePracticeMode
   DamnationCausalityAccount isOrthodoxDamnationAccount CreedalAmenDimension
   LifeEverlastingAndAmenBodyDoctrine)

/-! ## Section 1: Block `B33` + Creedal *Amen* Alignment & `7` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Verified cluster descriptor for `P1_32_LifeEverlastingAndAmen` (`CCC 1020..1065`).
-/
def adjClusterRef_P1_32 : ClusterRef :=
  { clusterId := "P1_32_LifeEverlastingAndAmen"
    pillar := 1
    startId := 1020
    endId := 1065
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Ordered slice of all `46` structural nodes (`CCC 1020..1065`) from `p1Chunk20[19..49]`
and `p1Chunk21[0..14]`.
-/
def adjLifeEverlastingNodes : List ParagraphNode :=
  p1Chunk20.drop 19 ++ p1Chunk21.take 15

private theorem hLen20_adj : p1Chunk20.length = 50 := p1Chunk20_len
private theorem hLen21_adj : p1Chunk21.length = 15 := p1Chunk21_len

private theorem mem_chunk20_adj_valid {idx : Nat} (h : idx < p1Chunk20.length) :
    nodeValid (p1Chunk20[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk20_valid _ (List.getElem_mem h)

private theorem mem_chunk21_adj_valid {idx : Nat} (h : idx < p1Chunk21.length) :
    nodeValid (p1Chunk21[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk21_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
def adjNode1027 : ParagraphNode := p1Chunk20[26]'(by rw [hLen20_adj]; omega)
/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def adjNode1058 : ParagraphNode := p1Chunk21[7]'(by rw [hLen21_adj]; omega)
/-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
def adjNode1061 : ParagraphNode := p1Chunk21[10]'(by rw [hLen21_adj]; omega)
/-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
def adjNode1062 : ParagraphNode := p1Chunk21[11]'(by rw [hLen21_adj]; omega)
/-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
def adjNode1063 : ParagraphNode := p1Chunk21[12]'(by rw [hLen21_adj]; omega)
/-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
def adjNode1064 : ParagraphNode := p1Chunk21[13]'(by rw [hLen21_adj]; omega)
/-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
def adjNode1065 : ParagraphNode := p1Chunk21[14]'(by rw [hLen21_adj]; omega)

private def mkAdjChunk20Pastoral
    (idx : Nat) (hidx : idx < p1Chunk20.length)
    (cid clen : Nat)
    (hId : (p1Chunk20[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk20[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk20[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk20[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk20_adj_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

private def mkAdjChunk21Pastoral
    (idx : Nat) (hidx : idx < p1Chunk21.length)
    (cid clen : Nat)
    (hId : (p1Chunk21[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk21[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk21[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk21[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk21_adj_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
def adjPastoralAnchor_1027 : PastoralAnchor :=
  mkAdjChunk20Pastoral 26 (by rw [hLen20_adj]; omega) 1027 369 rfl rfl rfl
/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def adjPastoralAnchor_1058 : PastoralAnchor :=
  mkAdjChunk21Pastoral 7 (by rw [hLen21_adj]; omega) 1058 252 rfl rfl rfl
/-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
def adjPastoralAnchor_1061 : PastoralAnchor :=
  mkAdjChunk21Pastoral 10 (by rw [hLen21_adj]; omega) 1061 186 rfl rfl rfl
/-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
def adjPastoralAnchor_1062 : PastoralAnchor :=
  mkAdjChunk21Pastoral 11 (by rw [hLen21_adj]; omega) 1062 229 rfl rfl rfl
/-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
def adjPastoralAnchor_1063 : PastoralAnchor :=
  mkAdjChunk21Pastoral 12 (by rw [hLen21_adj]; omega) 1063 383 rfl rfl rfl
/-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
def adjPastoralAnchor_1064 : PastoralAnchor :=
  mkAdjChunk21Pastoral 13 (by rw [hLen21_adj]; omega) 1064 513 rfl rfl rfl
/-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
def adjPastoralAnchor_1065 : PastoralAnchor :=
  mkAdjChunk21Pastoral 14 (by rw [hLen21_adj]; omega) 1065 402 rfl rfl rfl

/-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1027 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1027, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1058 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1058, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1061 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1061, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1063 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1063, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1065 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1065, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Ordered list of all `7` `R4_PASTORAL` anchors (`1027, 1058, 1061..1065`).
-/
def adjLifeEverlastingPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_1027, adjPastoralAnchor_1058, adjPastoralAnchor_1061,
   adjPastoralAnchor_1062, adjPastoralAnchor_1063, adjPastoralAnchor_1064,
   adjPastoralAnchor_1065]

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
Structural alignment theorem verifying `inBriefBlock_33` (`B33`), non-*In Brief*
Creedal *Amen* (`1061..1065`), exact `46`-node sequence (`1020..1065`), exact primary
(`33 R1`, `3 R2`, `3 R3`, `7 R4`) and secondary (`9 R1`, `2 R2`, `7 R3`, `3 R4`) register
counts across all `19` multi-register nodes, and universal node validity.
-/
theorem adjudicated_inBriefBlock_B33_and_Amen_aligned :
    adjClusterRef_P1_32.isValid = true ∧
    inBriefBlock_33.blockId = "B33" ∧
    inBriefBlock_33.pillar = 1 ∧
    blockValid inBriefBlock_33 = true ∧
    inBriefBlock_33.isCrossArticle = false ∧
    inBriefBlock_33.bodyIds = List.range' 1020 31 ∧
    inBriefBlock_33.inBriefIds = List.range' 1051 10 ∧
    adjLifeEverlastingNodes.length = 46 ∧
    adjLifeEverlastingNodes.map (·.cccId) = List.range' 1020 46 ∧
    (adjNode1061.isInBrief = false ∧ adjNode1061.summarizedByInBriefIds = []) ∧
    (adjNode1062.isInBrief = false ∧ adjNode1062.summarizedByInBriefIds = []) ∧
    (adjNode1063.isInBrief = false ∧ adjNode1063.summarizedByInBriefIds = []) ∧
    (adjNode1064.isInBrief = false ∧ adjNode1064.summarizedByInBriefIds = []) ∧
    (adjNode1065.isInBrief = false ∧ adjNode1065.summarizedByInBriefIds = []) ∧
    adjLifeEverlastingNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 33 ∧
    adjLifeEverlastingNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjLifeEverlastingNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    adjLifeEverlastingNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 7 ∧
    adjLifeEverlastingNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 9 ∧
    adjLifeEverlastingNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 2 ∧
    adjLifeEverlastingNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 7 ∧
    adjLifeEverlastingNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 3 ∧
    (p1Chunk20[19]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk20[21]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk20[26]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[31]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY, .R4_PASTORAL] ∧
    (p1Chunk20[32]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk20[35]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[36]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk20[37]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk20[38]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk20[40]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk20[48]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[49]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk21[4]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk21[7]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk21[8]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk21[11]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk21[12]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk21[13]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk21[14]'(by rw [hLen21_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] ∧
    adjLifeEverlastingNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl⟩

/--
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Non-vacuous verification of all `7` `R4_PASTORAL` anchors (`1027, 1058, 1061..1065`),
`5` open-reception `LiturgicalPrayerAnchor`s, exact footnote metadata on `1062` and `1064`,
complete exhaustion over `adjLifeEverlastingNodes`, and distinctness of taxonomic constructors.
-/
theorem adjudicated_lifeEverlasting_pastoral_anchors_verified :
    adjLifeEverlastingPastoralAnchors.length = 7 ∧
    adjLifeEverlastingPastoralAnchors.map (fun pa => pa.node.cccId) =
      [1027, 1058, 1061, 1062, 1063, 1064, 1065] ∧
    (adjLifeEverlastingPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjLifeEverlastingPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_1027.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1058.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1061.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1063.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1065.disposesToOpenReception = true ∧
    (adjNode1062.footnotes = [] ∧
     adjNode1064.footnotes = [{ footnoteNum := 649, category := .PATRISTIC }]) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjLifeEverlastingNodes →
      pa.node.cccId ∈ [1027, 1058, 1061, 1062, 1063, 1064, 1065]) ∧
    ViaticumTransitionSacrament.penanceAbsolution ≠ .eucharistViaticum ∧
    HeavenBeatitudeAspect.unmediatedIntuitiveEssenceVision ≠ .sharedGlorificationAndActiveReign ∧
    SuffragePracticeMode.eucharisticSacrifice ≠ .penitentialWorksOnBehalfOfDead ∧
    DamnationCausalityAccount.freeSelfExclusionByUnrepentedMortalSin ≠ .divinePredestinationToHell ∧
    CreedalAmenDimension.biblicalAndLiturgicalClosure ≠ .christDefinitiveAmenInGreatDoxology := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_,
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), (by intro h; cases h)⟩
  · intro pa _
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
           pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩
  · intro pa hmem
    have hchk :
        adjLifeEverlastingNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [1027, 1058, 1061, 1062, 1063, 1064, 1065])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Frozen Canonical Structures (`CanonicalLifeEverlastingAndAmenModel`, `CanonicalLifeEverlastingAndAmenBody`, `LifeEverlastingAndAmenInBriefPredicates`) -/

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
@provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=1043 span=0..268 register=R1_ONTOLOGY
@provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1046 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=1048 span=0..385 register=R1_ONTOLOGY
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Canonical adjudicated model for `P1_32_LifeEverlastingAndAmen` (`CCC 1020..1065`),
integrating shared Kernel carriers (`EschatologicalJudgment`, `TrinitarianOntology`,
`AnalogicalPredicationSystem`, `CreatorDomain`, `EcclesialCommunion`, `SupernaturalLife`,
`SacramentalConfig`, `HumanFreedom`, `MoralAct`, and all `7` `R4_PASTORAL` anchors)
while isolating uncovered `B33` bridge targets (`IP-1640 .. IP-1648`) outside
`CanonicalLifeEverlastingAndAmenBody`.
-/
structure CanonicalLifeEverlastingAndAmenModel where
  -- Shared Kernel carriers
  eschatology : EschatologicalJudgment
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  ecclesial : EcclesialCommunion
  godEssenceEntity : analogical.Entity
  blessedSoulEntity : analogical.Entity
  angelicCreatureEntity : analogical.Entity
  penanceCfg : SacramentalConfig
  anointingCfg : SacramentalConfig
  viaticumEucharistCfg : SacramentalConfig
  suffrageEucharistCfg : SacramentalConfig
  mercyLiturgyEucharistCfg : SacramentalConfig
  doxologyEucharistCfg : SacramentalConfig
  graceLife : SupernaturalLife
  graceWindowFreedom : HumanFreedom
  destinyFreedom : HumanFreedom
  conversionFreedom : HumanFreedom
  loveJudgmentAct : MoralAct
  graceRejectionAct : MoralAct
  neighborMercyAct : MoralAct
  neglectNeedyPoorAct : MoralAct
  unrepentedMortalSinAct : MoralAct
  vigilantConversionAct : MoralAct
  goodStewardshipAct : MoralAct
  neglectedStewardshipAct : MoralAct
  kingdomJusticeConversionAct : MoralAct
  temporalDevelopmentAct : MoralAct
  neglectEarthlyDutyAct : MoralAct
  baptismalLifeAmenAct : MoralAct
  credalContradictionAct : MoralAct
  -- Pastoral anchors (`1027, 1058, 1061..1065`)
  pa1027 : PastoralAnchor
  pa1058 : PastoralAnchor
  pa1061 : PastoralAnchor
  pa1062 : PastoralAnchor
  pa1063 : PastoralAnchor
  pa1064 : PastoralAnchor
  pa1065 : PastoralAnchor
  lpa1027 : LiturgicalPrayerAnchor
  lpa1058 : LiturgicalPrayerAnchor
  lpa1061 : LiturgicalPrayerAnchor
  lpa1063 : LiturgicalPrayerAnchor
  lpa1065 : LiturgicalPrayerAnchor
  -- Taxonomies & pairwise distinctness witnesses
  viaticumRiteActive : ViaticumTransitionSacrament → Prop
  viaticumWitness : ViaticumTransitionSacrament → Nat
  heavenAspectHeld : HeavenBeatitudeAspect → Prop
  heavenAspectWitness : HeavenBeatitudeAspect → Nat
  suffrageModeActive : SuffragePracticeMode → Prop
  suffrageWitness : SuffragePracticeMode → Nat
  damnationAccountHeld : DamnationCausalityAccount → Prop
  damnationWitness : DamnationCausalityAccount → Nat
  amenDimensionHeld : CreedalAmenDimension → Prop
  amenWitness : CreedalAmenDimension → Nat
  -- Deathbed Viaticum, Particular Judgment, & Beatific Vision (`1020..1029`)
  /-- @provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL -/
  dyingChristianUnitesDeathToJesusAndOCFCommendation : Prop
  /-- @provenance ccc_id=1021 span=0..583 register=R1_ONTOLOGY -/
  deathClosesGraceTimeLazarusAndGoodThiefDifferentiatedDestiny : Prop
  /-- @provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY -/
  immediateParticularJudgmentRetributionRefersLifeToChristLove : Prop
  /-- @provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY -/
  benedictusDeusUnmediatedEssenceVisionSinceAscension : Prop
  /-- @provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY -/
  heavenIsPerfectCommunionWithTrinityMaryAngelsSaints : Prop
  /-- @provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY -/
  electLiveInChristRetainingPersonalIdentityAndOwnName : Prop
  /-- @provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY -/
  paschalVictoryOpenedHeavenAndIncorporatesFaithful : Prop
  /-- @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL -/
  scripturalHeavenImagesPointBeyondComprehension1Cor2_9 : Prop
  /-- @provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY -/
  transcendentGodOpensMysteryAndGrantsBeatificCapacity : Prop
  /-- @provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY -/
  blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning : Prop
  -- Purgatory, Hell, & Last Judgment (`1030..1041`)
  /-- @provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY -/
  imperfectlyPurifiedInGraceAssuredAndPurifiedToEnterJoy : Prop
  /-- @provenance ccc_id=1031 span=0..712 register=R1_ONTOLOGY -/
  purgatoryCleansesLesserFaultsDistinctFromDamnedFlorenceTrent : Prop
  /-- @provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL -/
  churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 : Prop
  /-- @provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY -/
  hellIsDefinitiveFreeSelfExclusionFromLoveAndPoor : Prop
  /-- @provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY -/
  christGehennaWarningsOfSoulAndBodyLossInEternalFire : Prop
  /-- @provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY -/
  hellChiefPunishmentIsEternalSeparationFromSoleSourceOfLifeAndHappiness : Prop
  /-- @provenance ccc_id=1036 span=0..908 register=R3_DEONTIC -/
  hellWarningsDemandFreedomResponsibilityAndVigilance : Prop
  /-- @provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY -/
  godPredestinesNoneToHellWishingRepentance2Pet3_9 : Prop
  churchImploresMercyInEucharistAgainstDamnation : Prop
  /-- @provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY -/
  resurrectionOfJustAndUnjustPrecedesLastJudgmentSheepGoats : Prop
  /-- @provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY -/
  truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare : Prop
  /-- @provenance ccc_id=1040 span=0..582 register=R1_ONTOLOGY -/
  fatherFixesHourSonPronouncesCosmicMeaningJusticeAndLove : Prop
  /-- @provenance ccc_id=1041 span=0..375 register=R3_DEONTIC -/
  lastJudgmentCallsToConversionHolyFearKingdomJusticeAndHope : Prop
  -- New Creation & Concluding Creedal *Amen* (`1042..1050, 1061..1065`)
  /-- @provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY -/
  kingdomFullnessGlorifiedJustReignForeverInBodyAndSoul : Prop
  universeRenewedAndReestablishedInChrist : Prop
  /-- @provenance ccc_id=1043 span=0..268 register=R1_ONTOLOGY -/
  newHeavensAndNewEarthSumsUpAllInChristEph1_10 : Prop
  /-- @provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY -/
  heavenlyJerusalemAbolishesDeathMourningCryingAndPain : Prop
  /-- @provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY -/
  ecclesialSacramentOfUnityConsummatedWithoutSinOrSelfLove : Prop
  /-- @provenance ccc_id=1046 span=0..505 register=R1_ONTOLOGY -/
  materialCreationSetFreeFromDecayWithRedeemedBodies : Prop
  /-- @provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY -/
  visibleUniverseRestoredToServiceOfJustInChrist : Prop
  /-- @provenance ccc_id=1048 span=0..385 register=R1_ONTOLOGY -/
  unknownMomentAndModePassesSinDistortedWorld : Prop
  /-- @provenance ccc_id=1049 span=0..468 register=R3_DEONTIC -/
  newEarthSpursYetDistinguishesEarthlyProgressFromKingdomGrowth : Prop
  /-- @provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY -/
  cleansedEnterpriseFruitsReturnedAndGodAllInAll1Cor15_28 : Prop
  fatherThroughSonInSpiritPoursGiftsInEternalLife : Prop
  /-- @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL -/
  creedAndScriptureAndChurchPrayersEndWithAmenRev22_21 : Prop
  /-- @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL -/
  hebrewAmenBelieveRootExpressesGodFidelityAndOurTrust : Prop
  /-- @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL -/
  isaiahGodOfAmenAndJesusRepeatedAmenSealAuthority : Prop
  /-- @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL -/
  finalAmenMirrorsBaptismalCredoInEverydayObedience : Prop
  /-- @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL -/
  christDefinitiveAmenCompletesOurAmenInGreatDoxology : Prop
  -- Unassumed *In Brief* bridge targets (`IP-1640 .. IP-1648`)
  /-- @provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY -/
  christJudgeOfLivingAndDeadTitle : Prop
  /-- @provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY -/
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath : Prop
  /-- @provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY -/
  cpg29ChurchOfHeavenAndAngelicGovernance : Prop
  /-- @provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY -/
  cpg29SaintsIntercessionAndFraternalConcern : Prop
  /-- @provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL -/
  communionOfSaintsMercyCommendation : Prop
  /-- @provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY -/
  gcd69SadAndLamentableEternalDeath : Prop
  /-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
  noSelfSalvationAndPartingPrayer : Prop
  /-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
  universalSalvificWill1Tim2_4AndMt19_26 : Prop
  /-- @provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY -/
  lyonsIIDS859TribunalBodilyDeedsAccounting : Prop

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1041 span=0..375 register=R3_DEONTIC
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Canonical Body and concluding Creedal *Amen* doctrine scoped strictly to
`CCC 1020..1050` plus `1061..1065`, keeping `IP-1640 .. IP-1648` unassumed.
-/
structure CanonicalLifeEverlastingAndAmenBody
    (M : CanonicalLifeEverlastingAndAmenModel) : Prop where
  /-- @provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY -/
  carrierCoherence :
    M.eschatology.isCanonical = true ∧
    M.ecclesial.isCanonical = true ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true ∧
    M.creatorProfile.isEternal = true ∧
    M.analogical.isCreator M.godEssenceEntity ∧
    M.analogical.isCreature M.blessedSoulEntity ∧
    M.analogical.isCreature M.angelicCreatureEntity ∧
    M.analogical.analogicallyGood M.godEssenceEntity ∧
    M.blessedSoulEntity ≠ M.angelicCreatureEntity ∧
    M.graceLife.isActive = true ∧
    M.graceLife.grace.gratuitouslyGiven = true ∧
    M.graceLife.charity = true
  /--
  @provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
  @provenance ccc_id=1021 span=0..583 register=R1_ONTOLOGY
  @provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
  @provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
  @provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
  @provenance ccc_id=1025 span=0..224 register=R1_ONTOLOGY
  @provenance ccc_id=1026 span=0..391 register=R1_ONTOLOGY
  @provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY
  @provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
  -/
  particularJudgmentAndHeaven :
    M.dyingChristianUnitesDeathToJesusAndOCFCommendation ∧
    M.penanceCfg.sacrament = .penance ∧
    M.penanceCfg.isValid = true ∧
    M.penanceCfg.isLicit = true ∧
    M.penanceCfg.isFruitful = true ∧
    M.anointingCfg.sacrament = .anointingOfSick ∧
    M.anointingCfg.isValid = true ∧
    M.anointingCfg.isLicit = true ∧
    M.anointingCfg.isFruitful = true ∧
    M.viaticumEucharistCfg.sacrament = .eucharist ∧
    M.viaticumEucharistCfg.isValid = true ∧
    M.viaticumEucharistCfg.isLicit = true ∧
    M.viaticumEucharistCfg.isFruitful = true ∧
    (∀ r : ViaticumTransitionSacrament, M.viaticumRiteActive r) ∧
    (∀ r1 r2 : ViaticumTransitionSacrament, r1 ≠ r2 → M.viaticumWitness r1 ≠ M.viaticumWitness r2) ∧
    M.deathClosesGraceTimeLazarusAndGoodThiefDifferentiatedDestiny ∧
    M.graceWindowFreedom.isAuthenticExercise = true ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    M.immediateParticularJudgmentRetributionRefersLifeToChristLove ∧
    M.eschatology.particularTiming = .particularAtDeath ∧
    M.eschatology.particularPrecedesGeneral = true ∧
    particularOutcomeOf true true = .immediateBeatificVision ∧
    particularOutcomeOf true false = .postMortemPurification ∧
    particularOutcomeOf false false = .eternalExclusion ∧
    M.loveJudgmentAct.isDeliberate = true ∧
    M.loveJudgmentAct.isIntegralGood = true ∧
    M.loveJudgmentAct.evaluateObjective = .morallyGood ∧
    M.graceRejectionAct.isDeliberate = true ∧
    M.graceRejectionAct.object.isIntrinsicallyDisordered = true ∧
    M.benedictusDeusUnmediatedEssenceVisionSinceAscension ∧
    M.heavenIsPerfectCommunionWithTrinityMaryAngelsSaints ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.electLiveInChristRetainingPersonalIdentityAndOwnName ∧
    M.paschalVictoryOpenedHeavenAndIncorporatesFaithful ∧
    M.transcendentGodOpensMysteryAndGrantsBeatificCapacity ∧
    M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning ∧
    (∀ h : HeavenBeatitudeAspect, M.heavenAspectHeld h) ∧
    (∀ h1 h2 : HeavenBeatitudeAspect, h1 ≠ h2 → M.heavenAspectWitness h1 ≠ M.heavenAspectWitness h2)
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
  -/
  purgatoryHellAndLastJudgment :
    M.imperfectlyPurifiedInGraceAssuredAndPurifiedToEnterJoy ∧
    M.eschatology.purgatoryAssuredOfSalvation = true ∧
    (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
    M.purgatoryCleansesLesserFaultsDistinctFromDamnedFlorenceTrent ∧
    M.eschatology.purgatoryDistinctFromHell = true ∧
    M.churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 ∧
    M.suffrageEucharistCfg.sacrament = .eucharist ∧
    M.suffrageEucharistCfg.isValid = true ∧
    M.suffrageEucharistCfg.isLicit = true ∧
    M.suffrageEucharistCfg.isFruitful = true ∧
    (∀ m : SuffragePracticeMode, M.suffrageModeActive m) ∧
    (∀ m1 m2 : SuffragePracticeMode, m1 ≠ m2 → M.suffrageWitness m1 ≠ M.suffrageWitness m2) ∧
    M.hellIsDefinitiveFreeSelfExclusionFromLoveAndPoor ∧
    M.destinyFreedom.isAuthenticExercise = true ∧
    M.eschatology.selfExclusionByUnrepentedMortalSin = true ∧
    M.neighborMercyAct.isDeliberate = true ∧
    M.neighborMercyAct.isIntegralGood = true ∧
    M.neighborMercyAct.evaluateObjective = .morallyGood ∧
    M.neglectNeedyPoorAct.isDeliberate = true ∧
    M.neglectNeedyPoorAct.object.isIntrinsicallyDisordered = true ∧
    M.unrepentedMortalSinAct.isDeliberate = true ∧
    M.unrepentedMortalSinAct.object.isIntrinsicallyDisordered = true ∧
    M.christGehennaWarningsOfSoulAndBodyLossInEternalFire ∧
    M.hellChiefPunishmentIsEternalSeparationFromSoleSourceOfLifeAndHappiness ∧
    M.eschatology.hellIsRealPossibleState = true ∧
    (particularOutcomeOf false false).eventualFinalState = .eternalDamnationHell ∧
    M.hellWarningsDemandFreedomResponsibilityAndVigilance ∧
    M.conversionFreedom.isAuthenticExercise = true ∧
    M.vigilantConversionAct.isDeliberate = true ∧
    M.vigilantConversionAct.isIntegralGood = true ∧
    M.vigilantConversionAct.evaluateObjective = .morallyGood ∧
    M.godPredestinesNoneToHellWishingRepentance2Pet3_9 ∧
    M.churchImploresMercyInEucharistAgainstDamnation ∧
    M.eschatology.godPredestinesNoneToHell = true ∧
    M.eschatology.mechanicalUniversalismRejected = true ∧
    M.mercyLiturgyEucharistCfg.sacrament = .eucharist ∧
    M.mercyLiturgyEucharistCfg.isValid = true ∧
    M.mercyLiturgyEucharistCfg.isLicit = true ∧
    M.mercyLiturgyEucharistCfg.isFruitful = true ∧
    M.damnationAccountHeld .freeSelfExclusionByUnrepentedMortalSin ∧
    (∀ a : DamnationCausalityAccount,
      isOrthodoxDamnationAccount a = false → ¬ M.damnationAccountHeld a) ∧
    (∀ a1 a2 : DamnationCausalityAccount, a1 ≠ a2 → M.damnationWitness a1 ≠ M.damnationWitness a2) ∧
    M.resurrectionOfJustAndUnjustPrecedesLastJudgmentSheepGoats ∧
    M.eschatology.generalTiming = .generalFinalAtParousia ∧
    M.eschatology.generalIncludesBodilyResurrection = true ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare ∧
    M.goodStewardshipAct.isDeliberate = true ∧
    M.goodStewardshipAct.isIntegralGood = true ∧
    M.goodStewardshipAct.evaluateObjective = .morallyGood ∧
    M.neglectedStewardshipAct.isDeliberate = true ∧
    M.neglectedStewardshipAct.object.isIntrinsicallyDisordered = true ∧
    M.fatherFixesHourSonPronouncesCosmicMeaningJusticeAndLove ∧
    M.eschatology.generalRevealsCosmicMeaning = true ∧
    M.lastJudgmentCallsToConversionHolyFearKingdomJusticeAndHope ∧
    M.kingdomJusticeConversionAct.isDeliberate = true ∧
    M.kingdomJusticeConversionAct.isIntegralGood = true ∧
    M.kingdomJusticeConversionAct.evaluateObjective = .morallyGood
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
  -/
  newCreationDoctrine :
    M.kingdomFullnessGlorifiedJustReignForeverInBodyAndSoul ∧
    M.universeRenewedAndReestablishedInChrist ∧
    M.eschatology.newHeavensAndNewEarth = true ∧
    M.newHeavensAndNewEarthSumsUpAllInChristEph1_10 ∧
    M.heavenlyJerusalemAbolishesDeathMourningCryingAndPain ∧
    M.ecclesialSacramentOfUnityConsummatedWithoutSinOrSelfLove ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.materialCreationSetFreeFromDecayWithRedeemedBodies ∧
    M.visibleUniverseRestoredToServiceOfJustInChrist ∧
    M.unknownMomentAndModePassesSinDistortedWorld ∧
    M.newEarthSpursYetDistinguishesEarthlyProgressFromKingdomGrowth ∧
    M.temporalDevelopmentAct.isDeliberate = true ∧
    M.temporalDevelopmentAct.isIntegralGood = true ∧
    M.temporalDevelopmentAct.evaluateObjective = .morallyGood ∧
    M.neglectEarthlyDutyAct.isDeliberate = true ∧
    M.neglectEarthlyDutyAct.object.isIntrinsicallyDisordered = true ∧
    M.cleansedEnterpriseFruitsReturnedAndGodAllInAll1Cor15_28 ∧
    M.fatherThroughSonInSpiritPoursGiftsInEternalLife ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.godOusia
  /--
  @provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
  @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
  @provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
  @provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
  @provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
  @provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
  @provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
  -/
  pastoralAndCreedalAmenAnchorsIntact :
    M.pa1027.node.cccId = 1027 ∧ M.pa1027.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1027.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.lpa1027.anchor = M.pa1027 ∧ M.lpa1027.disposesToOpenReception = true ∧
    M.scripturalHeavenImagesPointBeyondComprehension1Cor2_9 ∧
    M.pa1058.node.cccId = 1058 ∧ M.pa1058.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1058.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.lpa1058.anchor = M.pa1058 ∧ M.lpa1058.disposesToOpenReception = true ∧
    M.pa1061.node.cccId = 1061 ∧ M.pa1061.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1061.node.isInBrief = false ∧ M.pa1061.node.summarizedByInBriefIds = [] ∧
    M.pa1061.node.secondaryRegisters = [] ∧
    M.lpa1061.anchor = M.pa1061 ∧ M.lpa1061.disposesToOpenReception = true ∧
    M.creedAndScriptureAndChurchPrayersEndWithAmenRev22_21 ∧
    M.pa1062.node.cccId = 1062 ∧ M.pa1062.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1062.node.isInBrief = false ∧ M.pa1062.node.summarizedByInBriefIds = [] ∧
    M.pa1062.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.hebrewAmenBelieveRootExpressesGodFidelityAndOurTrust ∧
    M.pa1063.node.cccId = 1063 ∧ M.pa1063.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1063.node.isInBrief = false ∧ M.pa1063.node.summarizedByInBriefIds = [] ∧
    M.pa1063.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.lpa1063.anchor = M.pa1063 ∧ M.lpa1063.disposesToOpenReception = true ∧
    M.isaiahGodOfAmenAndJesusRepeatedAmenSealAuthority ∧
    M.pa1064.node.cccId = 1064 ∧ M.pa1064.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1064.node.isInBrief = false ∧ M.pa1064.node.summarizedByInBriefIds = [] ∧
    M.pa1064.node.secondaryRegisters = [.R3_DEONTIC] ∧
    M.finalAmenMirrorsBaptismalCredoInEverydayObedience ∧
    M.baptismalLifeAmenAct.isDeliberate = true ∧
    M.baptismalLifeAmenAct.isIntegralGood = true ∧
    M.baptismalLifeAmenAct.evaluateObjective = .morallyGood ∧
    M.credalContradictionAct.isDeliberate = true ∧
    M.credalContradictionAct.object.isIntrinsicallyDisordered = true ∧
    M.pa1065.node.cccId = 1065 ∧ M.pa1065.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1065.node.isInBrief = false ∧ M.pa1065.node.summarizedByInBriefIds = [] ∧
    M.pa1065.node.secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] ∧
    M.lpa1065.anchor = M.pa1065 ∧ M.lpa1065.disposesToOpenReception = true ∧
    M.christDefinitiveAmenCompletesOurAmenInGreatDoxology ∧
    M.doxologyEucharistCfg.sacrament = .eucharist ∧
    M.doxologyEucharistCfg.isValid = true ∧
    M.doxologyEucharistCfg.isLicit = true ∧
    M.doxologyEucharistCfg.isFruitful = true ∧
    (∀ d : CreedalAmenDimension, M.amenDimensionHeld d) ∧
    (∀ d1 d2 : CreedalAmenDimension, d1 ≠ d2 → M.amenWitness d1 ≠ M.amenWitness d2)

/-! ### Locked *In Brief* Target Predicates (`B33: CCC 1051..1060`) -/

/-- @provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY -/
def InBrief1051 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.immediateParticularJudgmentRetributionRefersLifeToChristLove ∧
  M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
  M.eschatology.particularTiming = .particularAtDeath ∧
  M.christJudgeOfLivingAndDeadTitle

/-- @provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY -/
def InBrief1052 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.graceLife.isActive = true ∧
  M.eschatology.soulReunitedWithOwnBody = true ∧
  M.heavenlyJerusalemAbolishesDeathMourningCryingAndPain ∧
  M.cpg28PeopleOfGodBeyondDeathAndConqueredDeath

/-- @provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY -/
def InBrief1053 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.heavenAspectHeld .unmediatedIntuitiveEssenceVision ∧
  M.heavenAspectHeld .triuneMaryAngelsSaintsCommunion ∧
  M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning ∧
  M.cpg29ChurchOfHeavenAndAngelicGovernance ∧
  M.cpg29SaintsIntercessionAndFraternalConcern

/-- @provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY -/
def InBrief1054 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.imperfectlyPurifiedInGraceAssuredAndPurifiedToEnterJoy ∧
  M.eschatology.purgatoryAssuredOfSalvation = true ∧
  (particularOutcomeOf true false) = .postMortemPurification ∧
  (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
  (particularOutcomeOf true false).eventualFinalState = .eternalBeatitudeHeaven

/-- @provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL -/
def InBrief1055 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 ∧
  M.suffrageEucharistCfg.sacrament = .eucharist ∧
  M.suffrageEucharistCfg.isValid = true ∧
  M.suffrageModeActive .eucharisticSacrifice ∧
  M.suffrageModeActive .commemorativePrayerForDead ∧
  M.communionOfSaintsMercyCommendation

/-- @provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY -/
def InBrief1056 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.eschatology.hellIsRealPossibleState = true ∧
  M.christGehennaWarningsOfSoulAndBodyLossInEternalFire ∧
  M.gcd69SadAndLamentableEternalDeath

/-- @provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY -/
def InBrief1057 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.hellChiefPunishmentIsEternalSeparationFromSoleSourceOfLifeAndHappiness ∧
  M.eschatology.hellIsRealPossibleState = true ∧
  (particularOutcomeOf false false).eventualFinalState = .eternalDamnationHell ∧
  M.eschatology.selfExclusionByUnrepentedMortalSin = true

/-- @provenance ccc_id=1058 span=0..252 register=R4_PASTORAL -/
def InBrief1058 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.eschatology.godPredestinesNoneToHell = true ∧
  M.mercyLiturgyEucharistCfg.isValid = true ∧
  M.noSelfSalvationAndPartingPrayer ∧
  M.universalSalvificWill1Tim2_4AndMt19_26

/-- @provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY -/
def InBrief1059 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.eschatology.bodilyResurrectionAllDead = true ∧
  M.eschatology.soulReunitedWithOwnBody = true ∧
  M.eschatology.generalTiming = .generalFinalAtParousia ∧
  M.truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare ∧
  M.lyonsIIDS859TribunalBodilyDeedsAccounting

/-- @provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY -/
def InBrief1060 (M : CanonicalLifeEverlastingAndAmenModel) : Prop :=
  M.eschatology.newHeavensAndNewEarth = true ∧
  M.eschatology.bodilyResurrectionAllDead = true ∧
  M.kingdomFullnessGlorifiedJustReignForeverInBodyAndSoul ∧
  M.visibleUniverseRestoredToServiceOfJustInChrist ∧
  M.cleansedEnterpriseFruitsReturnedAndGodAllInAll1Cor15_28 ∧
  M.trinity.ousiaOf M.trinity.father = M.trinity.godOusia

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_33` / `B33`: `CCC 1051..1060`).
-/
structure LifeEverlastingAndAmenInBriefPredicates
    (M : CanonicalLifeEverlastingAndAmenModel) : Prop where
  ib1051 : InBrief1051 M
  ib1052 : InBrief1052 M
  ib1053 : InBrief1053 M
  ib1054 : InBrief1054 M
  ib1055 : InBrief1055 M
  ib1056 : InBrief1056 M
  ib1057 : InBrief1057 M
  ib1058 : InBrief1058 M
  ib1059 : InBrief1059 M
  ib1060 : InBrief1060 M

/-! ## Section 3: Master Coherence, Sacramental, Analogical, & Deontic Theorem -/

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1028 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1036 span=0..908 register=R3_DEONTIC
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY
@provenance ccc_id=1041 span=0..375 register=R3_DEONTIC
@provenance ccc_id=1045 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1049 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Master eschatological, sacramental, analogical, ecclesial, and `R3_DEONTIC`
coherence theorem for `P1_32_LifeEverlastingAndAmen`.
-/
theorem adjudicated_lifeEverlasting_master_coherence
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (g : Bool) :
    (M.eschatology.particularTiming ≠ M.eschatology.generalTiming ∧
     M.eschatology.bodilyResurrectionAllDead = true ∧
     M.eschatology.godPredestinesNoneToHell = true ∧
     ¬ M.damnationAccountHeld .divinePredestinationToHell ∧
     ¬ M.damnationAccountHeld .mechanicalUniversalSalvationWithoutRepentance ∧
     ¬ (∀ diesInGrace fullyPurified : Bool,
         (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
           .eternalBeatitudeHeaven)) ∧
    (({ M.penanceCfg with minister := { M.penanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.anointingCfg with minister := { M.anointingCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.viaticumEucharistCfg with minister := { M.viaticumEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.suffrageEucharistCfg with minister := { M.suffrageEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.mercyLiturgyEucharistCfg with minister := { M.mercyLiturgyEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.doxologyEucharistCfg with minister := { M.doxologyEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    (M.godEssenceEntity ≠ M.blessedSoulEntity ∧
     ¬ (∀ x : M.analogical.Entity, M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity) ∧
    (M.loveJudgmentAct.evaluateObjective = .morallyGood ∧
     M.neighborMercyAct.evaluateObjective = .morallyGood ∧
     M.vigilantConversionAct.evaluateObjective = .morallyGood ∧
     M.goodStewardshipAct.evaluateObjective = .morallyGood ∧
     M.kingdomJusticeConversionAct.evaluateObjective = .morallyGood ∧
     M.temporalDevelopmentAct.evaluateObjective = .morallyGood ∧
     M.baptismalLifeAmenAct.evaluateObjective = .morallyGood ∧
     M.neglectNeedyPoorAct.evaluateObjective = .morallyEvil ∧
     M.neglectNeedyPoorAct.isIntegralGood = false ∧
     M.unrepentedMortalSinAct.evaluateObjective = .morallyEvil ∧
     M.unrepentedMortalSinAct.isIntegralGood = false ∧
     M.neglectedStewardshipAct.evaluateObjective = .morallyEvil ∧
     M.neglectedStewardshipAct.isIntegralGood = false ∧
     M.neglectEarthlyDutyAct.evaluateObjective = .morallyEvil ∧
     M.neglectEarthlyDutyAct.isIntegralGood = false ∧
     M.credalContradictionAct.evaluateObjective = .morallyEvil ∧
     M.credalContradictionAct.isIntegralGood = false) := by
  rcases hBody.carrierCoherence with
    ⟨hEschCan, hEcclCan, _, _, _, hAnaGod, hAnaSoul, _, hAnaGood, _, _, _, _⟩
  rcases hBody.particularJudgmentAndHeaven with
    ⟨_, _, hPenVal, _, _, _, hAnoVal, _, _, _, hViaVal, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, hLoveGood, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.purgatoryHellAndLastJudgment with
    ⟨_, _, _, _, _, _, _, hSufVal, _, _, _, _, _, _, _, _, _, hNeiGood,
     hNegPoorDel, hNegPoorDis, hMortDel, hMortDis, _, _, _, _, _, _, _, _, hVigGood,
     _, _, _, _, _, hMerVal, _, _, _, hdam, _, _, _, _, _, _, _, _, _, hStewGood,
     hStewNegDel, hStewNegDis, _, _, _, _, _, hKingGood⟩
  rcases hBody.newCreationDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDevGood, hNegEarthDel, hNegEarthDis, _, _, _⟩
  rcases hBody.pastoralAndCreedalAmenAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, hBapAmenGood, hCredConDel, hCredConDis, _, _, _, _, _, _, _, _,
     _, hDoxVal, _, _, _, _⟩
  have hdist := particular_vs_final_judgment_distinct M.eschatology hEschCan
  have hesch := eschatology_blocks_resurrection_denial_and_mechanical_universalism M.eschatology hEschCan
  have hanaSep := analogical_separates_creator_and_creature M.analogical hAnaGod hAnaSoul
  have hanaLeak := analogical_blocks_univocal_leak M.analogical hAnaGod hAnaGood
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have vp := valid_independent_of_minister_holiness M.penanceCfg g
  have va := valid_independent_of_minister_holiness M.anointingCfg g
  have vv := valid_independent_of_minister_holiness M.viaticumEucharistCfg g
  have vs := valid_independent_of_minister_holiness M.suffrageEucharistCfg g
  have vm := valid_independent_of_minister_holiness M.mercyLiturgyEucharistCfg g
  have vd := valid_independent_of_minister_holiness M.doxologyEucharistCfg g
  have hnEv := intrinsic_evil_object_never_good M.neglectNeedyPoorAct hNegPoorDel hNegPoorDis
  have hnRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.neglectNeedyPoorAct hNegPoorDis
  have hmEv := intrinsic_evil_object_never_good M.unrepentedMortalSinAct hMortDel hMortDis
  have hmRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.unrepentedMortalSinAct hMortDis
  have hsEv := intrinsic_evil_object_never_good M.neglectedStewardshipAct hStewNegDel hStewNegDis
  have hsRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.neglectedStewardshipAct hStewNegDis
  have heEv := intrinsic_evil_object_never_good M.neglectEarthlyDutyAct hNegEarthDel hNegEarthDis
  have heRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.neglectEarthlyDutyAct hNegEarthDis
  have hcEv := intrinsic_evil_object_never_good M.credalContradictionAct hCredConDel hCredConDis
  have hcRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.credalContradictionAct hCredConDis
  refine ⟨⟨hdist.1, hesch.2.1, hesch.2.2.2.2,
      hdam .divinePredestinationToHell rfl,
      hdam .mechanicalUniversalSalvationWithoutRepentance rfl,
      hesch.2.2.2.1⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hanaSep, hanaLeak, hsub.2.2.2⟩,
    ⟨hLoveGood, hNeiGood, hVigGood, hStewGood, hKingGood, hDevGood, hBapAmenGood,
     hnEv, hnRed.1, hmEv, hmRed.1, hsEv, hsRed.1, heEv, heRed.1, hcEv, hcRed.1⟩⟩
  · rw [vp, hPenVal]
  · rw [va, hAnoVal]
  · rw [vv, hViaVal]
  · rw [vs, hSufVal]
  · rw [vm, hMerVal]
  · rw [vd, hDoxVal]

/-! ## Section 4: Zero-Bridge Entailments (`1054, 1057, 1060`), Direct Cores, & Bridges (`IP-1640 .. IP-1648`) -/

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1051`.
-/
theorem body_directly_entails_inBrief1051_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.immediateParticularJudgmentRetributionRefersLifeToChristLove ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    M.eschatology.particularTiming = .particularAtDeath :=
  ⟨hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
Entailment of `InBrief1051` isolating `IP-1640` (`IP1640_CreedalJudgeOfLivingAndDeadBridge`).
-/
theorem body_entails_inBrief1051
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1640 : IP1640_CreedalJudgeOfLivingAndDeadBridge
      M.eschatology M.immediateParticularJudgmentRetributionRefersLifeToChristLove
      M.christJudgeOfLivingAndDeadTitle) :
    InBrief1051 M :=
  have hc := body_directly_entails_inBrief1051_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2, hip1640.particularJudgmentToCreedalJudgeTitle hc.2.1 hc.2.2 hc.1⟩

/--
@provenance ccc_id=1022 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1044 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1052`.
-/
theorem body_directly_entails_inBrief1052_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.graceLife.isActive = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.heavenlyJerusalemAbolishesDeathMourningCryingAndPain :=
  ⟨hBody.carrierCoherence.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.newCreationDoctrine.2.2.2.2.1⟩

/--
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
Entailment of `InBrief1052` isolating `IP-1641` (`IP1641_CPG28PeopleOfGodBeyondDeathBridge`).
-/
theorem body_entails_inBrief1052
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1641 : IP1641_CPG28PeopleOfGodBeyondDeathBridge
      M.graceLife M.eschatology
      M.heavenlyJerusalemAbolishesDeathMourningCryingAndPain
      M.cpg28PeopleOfGodBeyondDeathAndConqueredDeath) :
    InBrief1052 M :=
  have hc := body_directly_entails_inBrief1052_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2, hip1641.graceSoulsAndReunionToCPG28 hc.1 hc.2.1 hc.2.2⟩

/--
@provenance ccc_id=1023 span=0..1041 register=R1_ONTOLOGY
@provenance ccc_id=1024 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=1029 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1053`.
-/
theorem body_directly_entails_inBrief1053_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.heavenAspectHeld .unmediatedIntuitiveEssenceVision ∧
    M.heavenAspectHeld .triuneMaryAngelsSaintsCommunion ∧
    M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning :=
  ⟨hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      .unmediatedIntuitiveEssenceVision,
   hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      .triuneMaryAngelsSaintsCommunion,
   hBody.particularJudgmentAndHeaven.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
Entailment of `InBrief1053` isolating `IP-1642` (`IP1642_CPG29ChurchOfHeavenAndAngelicGovernanceBridge`)
and `IP-1643` (`IP1643_HeavenlySaintsIntercessionAndFraternalConcernBridge`).
-/
theorem body_entails_inBrief1053
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1642 : IP1642_CPG29ChurchOfHeavenAndAngelicGovernanceBridge
      (M.heavenAspectHeld .unmediatedIntuitiveEssenceVision)
      (M.heavenAspectHeld .triuneMaryAngelsSaintsCommunion)
      M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning
      M.cpg29ChurchOfHeavenAndAngelicGovernance)
    (hip1643 : IP1643_HeavenlySaintsIntercessionAndFraternalConcernBridge
      M.ecclesial M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning
      M.cpg29SaintsIntercessionAndFraternalConcern) :
    InBrief1053 M :=
  have hc := body_directly_entails_inBrief1053_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1642.heavenCommunionAndReignToCPG29 hc.1 hc.2.1 hc.2.2,
   hip1643.communionToHeavenlyIntercession hBody.carrierCoherence.2.1 hc.2.2⟩

/--
@provenance ccc_id=1030 span=0..232 register=R1_ONTOLOGY
@provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY
Direct zero-bridge entailment: `CCC 1030` directly entails `InBrief1054`.
-/
theorem body_directly_entails_inBrief1054
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    InBrief1054 M :=
  have hpur := purgatory_assured_of_salvation_distinct_from_hell
  ⟨hBody.purgatoryHellAndLastJudgment.1,
   hBody.purgatoryHellAndLastJudgment.2.1,
   hpur.1, hpur.2.1, hpur.2.2.1⟩

/--
@provenance ccc_id=1032 span=0..781 register=R2_SACRAMENTAL
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 1055`.
-/
theorem body_directly_entails_inBrief1055_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 ∧
    M.suffrageEucharistCfg.sacrament = .eucharist ∧
    M.suffrageEucharistCfg.isValid = true ∧
    M.suffrageModeActive .eucharisticSacrifice ∧
    M.suffrageModeActive .commemorativePrayerForDead :=
  have hpu := hBody.purgatoryHellAndLastJudgment
  ⟨hpu.2.2.2.2.2.1,
   hpu.2.2.2.2.2.2.1,
   hpu.2.2.2.2.2.2.2.1,
   hpu.2.2.2.2.2.2.2.2.2.2.1 .eucharisticSacrifice,
   hpu.2.2.2.2.2.2.2.2.2.2.1 .commemorativePrayerForDead⟩

/--
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
Entailment of `InBrief1055` isolating `IP-1644` (`IP1644_CommunionOfSaintsMercyCommendationBridge`).
-/
theorem body_entails_inBrief1055
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1644 : IP1644_CommunionOfSaintsMercyCommendationBridge
      M.ecclesial M.suffrageEucharistCfg
      M.churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46
      M.communionOfSaintsMercyCommendation) :
    InBrief1055 M :=
  have hc := body_directly_entails_inBrief1055_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1644.suffragesToCommunionOfSaintsPrinciple hBody.carrierCoherence.2.1 hc.2.1 hc.2.2.1 hc.1⟩

/--
@provenance ccc_id=1034 span=0..418 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1056`.
-/
theorem body_directly_entails_inBrief1056_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.eschatology.hellIsRealPossibleState = true ∧
    M.christGehennaWarningsOfSoulAndBodyLossInEternalFire :=
  ⟨hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
Entailment of `InBrief1056` isolating `IP-1645` (`IP1645_GCD69LamentableEternalDeathBridge`).
-/
theorem body_entails_inBrief1056
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1645 : IP1645_GCD69LamentableEternalDeathBridge
      M.eschatology M.christGehennaWarningsOfSoulAndBodyLossInEternalFire
      M.gcd69SadAndLamentableEternalDeath) :
    InBrief1056 M :=
  have hc := body_directly_entails_inBrief1056_core M hBody
  ⟨hc.1, hc.2, hip1645.hellWarningsToGCD69Formula hc.1 hc.2⟩

/--
@provenance ccc_id=1033 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1035 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY
Direct zero-bridge entailment: `CCC 1033, 1035` directly entail `InBrief1057`
(including eternal separation as chief punishment and God as sole source of created life and happiness).
-/
theorem body_directly_entails_inBrief1057
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    InBrief1057 M :=
  ⟨hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
Direct zero-bridge core of `CCC 1058`.
-/
theorem body_directly_entails_inBrief1058_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.eschatology.godPredestinesNoneToHell = true ∧
    M.mercyLiturgyEucharistCfg.isValid = true ∧
    M.godPredestinesNoneToHellWishingRepentance2Pet3_9 :=
  ⟨hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
Entailment of `InBrief1058` isolating `IP-1646` (`IP1646_NoSelfSalvationAndLiturgicalPartingPrayerBridge`)
and `IP-1647` (`IP1647_UniversalSalvificWill1Tim2_4AndMt19_26Bridge`).
-/
theorem body_entails_inBrief1058
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1646 : IP1646_NoSelfSalvationAndLiturgicalPartingPrayerBridge
      M.mercyLiturgyEucharistCfg M.graceLife
      (M.eschatology.godPredestinesNoneToHell = true)
      M.noSelfSalvationAndPartingPrayer)
    (hip1647 : IP1647_UniversalSalvificWill1Tim2_4AndMt19_26Bridge
      M.godPredestinesNoneToHellWishingRepentance2Pet3_9
      M.noSelfSalvationAndPartingPrayer
      M.universalSalvificWill1Tim2_4AndMt19_26) :
    InBrief1058 M :=
  have hc := body_directly_entails_inBrief1058_core M hBody
  have hno := hip1646.graceLiturgyToNoSelfSalvationAndParting
    hc.2.1 hBody.carrierCoherence.2.2.2.2.2.2.2.2.2.2.2.1 hc.1
  ⟨hc.1, hc.2.1, hno, hip1647.repentanceWishTo1Tim2_4AndMt19_26 hc.2.2 hno⟩

/--
@provenance ccc_id=1038 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=1039 span=0..935 register=R1_ONTOLOGY
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1059`.
-/
theorem body_directly_entails_inBrief1059_core
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.eschatology.generalTiming = .generalFinalAtParousia ∧
    M.truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare :=
  ⟨hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
Entailment of `InBrief1059` isolating `IP-1648` (`IP1648_LyonsIIDS859TribunalAccountingBridge`).
-/
theorem body_entails_inBrief1059
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1648 : IP1648_LyonsIIDS859TribunalAccountingBridge
      M.eschatology M.goodStewardshipAct M.neglectedStewardshipAct
      M.truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare
      M.lyonsIIDS859TribunalBodilyDeedsAccounting) :
    InBrief1059 M :=
  have hc := body_directly_entails_inBrief1059_core M hBody
  have hcoh := adjudicated_lifeEverlasting_master_coherence M hBody false
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1648.universalJudgmentAndStewardshipToLyonsIIDS859
     hc.1 hc.2.1 hcoh.2.2.2.2.2.2.1 hcoh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2⟩

/--
@provenance ccc_id=1042 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=1047 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=1050 span=0..612 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Direct zero-bridge entailment: `CCC 1042, 1047, 1050` directly entail `InBrief1060`
(including Kingdom fullness, glorified just reigning forever, material universe renewal,
and God "all in all" `1 Cor 15:28`).
-/
theorem body_directly_entails_inBrief1060
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    InBrief1060 M :=
  ⟨hBody.newCreationDoctrine.2.2.1,
   hBody.purgatoryHellAndLastJudgment.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.newCreationDoctrine.1,
   hBody.newCreationDoctrine.2.2.2.2.2.2.2.2.1,
   hBody.newCreationDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.newCreationDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Master *In Brief* entailment deriving `LifeEverlastingAndAmenInBriefPredicates M`
(`B33: CCC 1051..1060`) from `CanonicalLifeEverlastingAndAmenBody M` plus `IP-1640 .. IP-1648`
(and zero bridges for `1054, 1057, 1060`).
-/
theorem body_entails_lifeEverlasting_inBrief
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M)
    (hip1640 : IP1640_CreedalJudgeOfLivingAndDeadBridge
      M.eschatology M.immediateParticularJudgmentRetributionRefersLifeToChristLove
      M.christJudgeOfLivingAndDeadTitle)
    (hip1641 : IP1641_CPG28PeopleOfGodBeyondDeathBridge
      M.graceLife M.eschatology
      M.heavenlyJerusalemAbolishesDeathMourningCryingAndPain
      M.cpg28PeopleOfGodBeyondDeathAndConqueredDeath)
    (hip1642 : IP1642_CPG29ChurchOfHeavenAndAngelicGovernanceBridge
      (M.heavenAspectHeld .unmediatedIntuitiveEssenceVision)
      (M.heavenAspectHeld .triuneMaryAngelsSaintsCommunion)
      M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning
      M.cpg29ChurchOfHeavenAndAngelicGovernance)
    (hip1643 : IP1643_HeavenlySaintsIntercessionAndFraternalConcernBridge
      M.ecclesial M.blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning
      M.cpg29SaintsIntercessionAndFraternalConcern)
    (hip1644 : IP1644_CommunionOfSaintsMercyCommendationBridge
      M.ecclesial M.suffrageEucharistCfg
      M.churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46
      M.communionOfSaintsMercyCommendation)
    (hip1645 : IP1645_GCD69LamentableEternalDeathBridge
      M.eschatology M.christGehennaWarningsOfSoulAndBodyLossInEternalFire
      M.gcd69SadAndLamentableEternalDeath)
    (hip1646 : IP1646_NoSelfSalvationAndLiturgicalPartingPrayerBridge
      M.mercyLiturgyEucharistCfg M.graceLife
      (M.eschatology.godPredestinesNoneToHell = true)
      M.noSelfSalvationAndPartingPrayer)
    (hip1647 : IP1647_UniversalSalvificWill1Tim2_4AndMt19_26Bridge
      M.godPredestinesNoneToHellWishingRepentance2Pet3_9
      M.noSelfSalvationAndPartingPrayer
      M.universalSalvificWill1Tim2_4AndMt19_26)
    (hip1648 : IP1648_LyonsIIDS859TribunalAccountingBridge
      M.eschatology M.goodStewardshipAct M.neglectedStewardshipAct
      M.truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare
      M.lyonsIIDS859TribunalBodilyDeedsAccounting) :
    LifeEverlastingAndAmenInBriefPredicates M :=
  { ib1051 := body_entails_inBrief1051 M hBody hip1640
    ib1052 := body_entails_inBrief1052 M hBody hip1641
    ib1053 := body_entails_inBrief1053 M hBody hip1642 hip1643
    ib1054 := body_directly_entails_inBrief1054 M hBody
    ib1055 := body_entails_inBrief1055 M hBody hip1644
    ib1056 := body_entails_inBrief1056 M hBody hip1645
    ib1057 := body_directly_entails_inBrief1057 M hBody
    ib1058 := body_entails_inBrief1058 M hBody hip1646 hip1647
    ib1059 := body_entails_inBrief1059 M hBody hip1648
    ib1060 := body_directly_entails_inBrief1060 M hBody }

/-! ## Section 5: Bidirectional Correspondence with Blind Track A (`BlindA ↔ Canonical`) -/

private def mkAdjLifeEverlastingPastoralList
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) : List LifeEverlastingPastoralAnchor :=
  let ham := hBody.pastoralAndCreedalAmenAnchorsIntact
  [ { anchor := M.pa1027
      liturgicalPrayer := some M.lpa1027
      genre := .scripturalHeavenImageryContemplation
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := ham.2.2.1
      crossRefs := [1720, 959]
      crossRefsValid := rfl }
  , { anchor := M.pa1058
      liturgicalPrayer := some M.lpa1058
      genre := .prayerForUniversalSalvationHope
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := ham.2.2.2.2.2.2.2.2.1
      crossRefs := []
      crossRefsValid := rfl }
  , { anchor := M.pa1061
      liturgicalPrayer := some M.lpa1061
      genre := .biblicalLiturgicalAmenClosure
      expectedSecondary := []
      secondaryMatches := ham.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := [2856]
      crossRefsValid := rfl }
  , { anchor := M.pa1062
      liturgicalPrayer := none
      genre := .hebrewAmenEtymologicalFidelity
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := ham.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := [214]
      crossRefsValid := rfl }
  , { anchor := M.pa1063
      liturgicalPrayer := some M.lpa1063
      genre := .isaiahAndDominicalAmenAuthority
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := ham.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := [156, 215]
      crossRefsValid := rfl }
  , { anchor := M.pa1064
      liturgicalPrayer := none
      genre := .baptismalMirrorEverydayAmenExhortation
      expectedSecondary := [.R3_DEONTIC]
      secondaryMatches := ham.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := [197, 2101]
      crossRefsValid := rfl }
  , { anchor := M.pa1065
      liturgicalPrayer := some M.lpa1065
      genre := .christologicalAmenEucharisticDoxology
      expectedSecondary := [.R1_ONTOLOGY, .R2_SACRAMENTAL]
      secondaryMatches := ham.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := []
      crossRefsValid := rfl } ]

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Unconditional projection of `(M, hBody)` into
`FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.LifeEverlastingAndAmenBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    LifeEverlastingAndAmenBodyDoctrine where
  particularAndHeaven :=
    { eschatology := M.eschatology
      trinity := M.trinity
      analogical := M.analogical
      creatorProfile := M.creatorProfile
      penanceCfg := M.penanceCfg
      anointingCfg := M.anointingCfg
      viaticumEucharistCfg := M.viaticumEucharistCfg
      graceLife := M.graceLife
      graceWindowFreedom := M.graceWindowFreedom
      loveJudgmentAct := M.loveJudgmentAct
      graceRejectionAct := M.graceRejectionAct
      godEssenceEntity := M.godEssenceEntity
      blessedSoulEntity := M.blessedSoulEntity
      angelicCreatureEntity := M.angelicCreatureEntity
      viaticumRiteActive := M.viaticumRiteActive
      heavenAspectHeld := M.heavenAspectHeld
      dyingUnitesDeathToChristWithFinalSacraments := by
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, hPenSac, hPenVal, _, hPenFru, hAnoSac, hAnoVal, _, hAnoFru,
           hViaSac, hViaVal, hViaLic, hViaFru, _⟩
        exact ⟨hPenSac, hPenVal, hPenFru, hAnoSac, hAnoVal, hAnoFru, hViaSac, hViaVal, hViaLic, hViaFru⟩
      allThreeViaticumRitesActive := by
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hViaAll, _⟩
        exact hViaAll
      deathClosesTimeForAcceptingOrRejectingGrace := by
        rcases hBody.carrierCoherence with ⟨hEschCan, _⟩
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGraceWin, hPartSoul, _⟩
        exact ⟨hGraceWin, hEschCan, hPartSoul⟩
      lazarusAndGoodThiefAttestImmediateDifferentiatedDestiny := true
      immediateParticularJudgmentRefersLifeToChristLove := by
        rcases hBody.carrierCoherence with ⟨_, _, _, _, _, _, _, _, _, _, hGraceAct, _, hGraceChar⟩
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPartTim, hPartPrec,
           _, _, _, hLoveDel, hLoveInt, hLoveGood, hRejDel, hRejDis, _⟩
        exact ⟨hPartTim, hPartPrec, hGraceAct, hGraceChar,
          hLoveDel, hLoveInt, hLoveGood, hRejDel, hRejDis⟩
      benedictusDeusUnmediatedFaceToFaceVisionSinceAscension := by
        rcases hBody.carrierCoherence with ⟨_, _, _, _, _, hAnaGod, hAnaSoul, hAnaAng, hAnaGood, hSoulNeAng, _⟩
        exact ⟨hAnaGod, hAnaSoul, hAnaAng, hAnaGood, hSoulNeAng⟩
      heavenIsPerfectCommunionWithTrinityMaryAngelsSaints := by
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, hTriFS, hTriSS, _⟩
        exact ⟨hTriFS, hTriSS⟩
      electRetainPersonalIdentityAndNameInChrist := true
      christDeathResurrectionOpenedHeavenlyGlorification := true
      scripturalImagesPointBeyondUnderstanding := true
      transcendentGodGrantsCapacityForImmediateVision := by
        rcases hBody.carrierCoherence with ⟨_, _, hCreInf, hCreSim, hCreEte, _⟩
        exact ⟨hCreInf, hCreSim, hCreEte⟩
      blessedJoyfullyFulfillGodWillAndReignWithChrist := true
      allFiveHeavenAspectsHeld := by
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHeavAll, _⟩
        exact hHeavAll }
  purgatoryHellJudgment :=
    { eschatology := M.eschatology
      suffrageEucharistCfg := M.suffrageEucharistCfg
      mercyLiturgyEucharistCfg := M.mercyLiturgyEucharistCfg
      destinyFreedom := M.destinyFreedom
      vigilantConversionAct := M.vigilantConversionAct
      neighborMercyAct := M.neighborMercyAct
      unrepentedMortalSinAct := M.unrepentedMortalSinAct
      suffrageModeActive := M.suffrageModeActive
      damnationAccountHeld := M.damnationAccountHeld
      imperfectlyPurifiedInGraceAssuredOfSalvation := by
        rcases hBody.carrierCoherence with ⟨hEschCan, _⟩
        rcases hBody.purgatoryHellAndLastJudgment with ⟨_, hPurAss, hOutAss, _⟩
        exact ⟨hEschCan, hPurAss, hOutAss⟩
      purgatoryDistinctFromDamnedPunishmentAndCleansesLesserFaults := by
        rcases hBody.purgatoryHellAndLastJudgment with ⟨_, _, _, _, hPurDist, _⟩
        exact hPurDist
      churchOffersEucharisticSuffragesAndPenancesForDead := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, hSufSac, hSufVal, hSufLic, hSufFru, hSufAll, _⟩
        exact ⟨hSufSac, hSufVal, hSufLic, hSufFru, hSufAll⟩
      hellIsDefinitiveFreeSelfExclusionViaMortalSin := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDestFree, hSelfExcl,
           hNeiDel, hNeiInt, hNeiGood, _, _, hMortDel, hMortDis, _⟩
        exact ⟨hDestFree, hSelfExcl, hNeiDel, hNeiInt, hNeiGood, hMortDel, hMortDis⟩
      gehennaWarnsOfSoulAndBodyLossForFinalUnbelief := true
      hellExistenceEternityAndChiefPunishmentSeparation := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHellReal, hOutHell, _⟩
        exact ⟨hHellReal, hOutHell⟩
      hellWarningsDemandFreedomResponsibilityAndConstantVigilance := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, hVigDel, hVigInt, hVigGood, _⟩
        exact ⟨hVigDel, hVigInt, hVigGood⟩
      godPredestinesNoneToHellAndChurchPraysInEucharist := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, hNoPred, hMechRej, hMerSac, hMerVal, _, hMerFru, hDamOrth, hDamNot, _⟩
        exact ⟨hNoPred, hMechRej, hMerSac, hMerVal, hMerFru, hDamOrth, hDamNot⟩
      resurrectionOfJustAndUnjustPrecedesLastJudgment := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGenTim, hGenBod, hBodAll, hSoulReun, _⟩
        exact ⟨hGenTim, hGenBod, hBodAll, hSoulReun⟩
      truthOfGodRelationshipAndStewardshipLaidBare := true
      fatherDeterminesHourAndSonPronouncesFinalCosmicMeaning := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGenCosm, _⟩
        exact hGenCosm
      providenceJusticeTriumphAndLoveStrongerThanDeath := true
      lastJudgmentCallsToConversionHolyFearAndBlessedHope := true }
  newCreationAndAmen :=
    { eschatology := M.eschatology
      ecclesial := M.ecclesial
      trinity := M.trinity
      doxologyEucharistCfg := M.doxologyEucharistCfg
      temporalDevelopmentAct := M.temporalDevelopmentAct
      baptismalLifeAmenAct := M.baptismalLifeAmenAct
      credalContradictionAct := M.credalContradictionAct
      pastoralAnchors := mkAdjLifeEverlastingPastoralList M hBody
      amenDimensionHeld := M.amenDimensionHeld
      kingdomFullnessGlorifiesJustAndRenewsUniverse := by
        rcases hBody.purgatoryHellAndLastJudgment with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBodAll, _⟩
        rcases hBody.newCreationDoctrine with ⟨_, _, hNewH, _⟩
        exact ⟨hNewH, hBodAll⟩
      newHeavensAndNewEarthSumsUpAllInChrist := true
      heavenlyJerusalemAbolishesDeathMourningAndPain := true
      ecclesialSacramentOfUnityConsummatedWithoutSin := by
        rcases hBody.carrierCoherence with ⟨_, hEcclCan, _⟩
        rcases hBody.newCreationDoctrine with ⟨_, _, _, _, _, _, hMystAnim, _⟩
        exact ⟨hEcclCan, hMystAnim⟩
      materialCreationSetFreeFromDecayWithRedeemedBodies := true
      visibleUniverseRestoredToServiceOfJustInChrist := true
      unknownMomentAndModePassesSinDistortedFigure := true
      newEarthExpectancySpursYetDistinguishesEarthlyProgress := by
        rcases hBody.newCreationDoctrine with ⟨_, _, _, _, _, _, _, _, _, _, _, hTempDel, hTempInt, hDevGood, _⟩
        exact ⟨hTempDel, hTempInt, hDevGood⟩
      cleansedEnterpriseFruitsReturnedInTriuneAllInAll := by
        rcases hBody.particularJudgmentAndHeaven with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, hTriFS, hTriSS, _⟩
        rcases hBody.newCreationDoctrine with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTriOus⟩
        exact ⟨hTriFS, hTriSS, hTriOus⟩
      creedAndApocalypseEndWithLiturgicalAmen := true
      hebrewAmenRootLinksGodFidelityAndBelieverTrust := true
      godOfAmenAndChristRepeatedAmenSealAuthority := true
      finalAmenEchoesBaptismalCredoInEverydayObedience := by
        rcases hBody.pastoralAndCreedalAmenAnchorsIntact with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, hBapAmenDel, hBapAmenInt, hBapAmenGood, hCredConDel, hCredConDis, _⟩
        exact ⟨hBapAmenDel, hBapAmenInt, hBapAmenGood, hCredConDel, hCredConDis⟩
      christIsDefinitiveAmenCompletingOurAmenInEucharist := by
        rcases hBody.pastoralAndCreedalAmenAnchorsIntact with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDoxSac, hDoxVal, hDoxLic, hDoxFru, _⟩
        exact ⟨hDoxSac, hDoxVal, hDoxLic, hDoxFru⟩
      pastoralIdsExact := by
        rcases hBody.pastoralAndCreedalAmenAnchorsIntact with
          ⟨hId1027, _, _, _, _, _, hId1058, _, _, _, _, hId1061, _, _, _, _, _, _, _,
           hId1062, _, _, _, _, _, hId1063, _, _, _, _, _, _, _, hId1064, _, _, _, _, _,
           _, _, _, _, _, hId1065, _⟩
        simp [mkAdjLifeEverlastingPastoralList,
          hId1027, hId1058, hId1061, hId1062, hId1063, hId1064, hId1065]
      allFiveAmenDimensionsHeld := by
        rcases hBody.pastoralAndCreedalAmenAnchorsIntact with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAmenAll, _⟩
        exact hAmenAll }
  creedalJudgeOfLivingAndDeadTitle := M.christJudgeOfLivingAndDeadTitle
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath := M.cpg28PeopleOfGodBeyondDeathAndConqueredDeath
  cpg29ChurchOfHeavenAndAngelicGovernanceDegrees :=
    M.cpg29ChurchOfHeavenAndAngelicGovernance ∧ M.cpg29SaintsIntercessionAndFraternalConcern
  communionOfSaintsPrincipleForMercyCommendation := M.communionOfSaintsMercyCommendation
  gcd69SadAndLamentableRealityOfEternalDeath := M.gcd69SadAndLamentableEternalDeath
  noSelfSalvationAndMt19_26AllThingsPossible :=
    M.noSelfSalvationAndPartingPrayer ∧ M.universalSalvificWill1Tim2_4AndMt19_26
  lyonsIIDS859TribunalBodilyDeedsAccounting := M.lyonsIIDS859TribunalBodilyDeedsAccounting
  sharedEschatologyAligned := ⟨rfl, rfl⟩
  sharedTrinityAligned := rfl
  bodyAndAmenFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def mkAdjEschatologyGoodAct (lbl endLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := lbl
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances := []

private def mkAdjEschatologyEvilAct (lbl endLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := lbl
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Lift `BlindA.Pillar1.LifeEverlastingAndAmen.LifeEverlastingAndAmenBodyDoctrine` into
`CanonicalLifeEverlastingAndAmenModel`.
-/
def blindAToCanonical (B : LifeEverlastingAndAmenBodyDoctrine) :
    CanonicalLifeEverlastingAndAmenModel where
  eschatology := B.particularAndHeaven.eschatology
  trinity := B.particularAndHeaven.trinity
  analogical := B.particularAndHeaven.analogical
  creatorProfile := B.particularAndHeaven.creatorProfile
  ecclesial := B.newCreationAndAmen.ecclesial
  godEssenceEntity := B.particularAndHeaven.godEssenceEntity
  blessedSoulEntity := B.particularAndHeaven.blessedSoulEntity
  angelicCreatureEntity := B.particularAndHeaven.angelicCreatureEntity
  penanceCfg := B.particularAndHeaven.penanceCfg
  anointingCfg := B.particularAndHeaven.anointingCfg
  viaticumEucharistCfg := B.particularAndHeaven.viaticumEucharistCfg
  suffrageEucharistCfg := B.purgatoryHellJudgment.suffrageEucharistCfg
  mercyLiturgyEucharistCfg := B.purgatoryHellJudgment.mercyLiturgyEucharistCfg
  doxologyEucharistCfg := B.newCreationAndAmen.doxologyEucharistCfg
  graceLife := B.particularAndHeaven.graceLife
  graceWindowFreedom := B.particularAndHeaven.graceWindowFreedom
  destinyFreedom := B.purgatoryHellJudgment.destinyFreedom
  conversionFreedom := B.purgatoryHellJudgment.destinyFreedom
  loveJudgmentAct := B.particularAndHeaven.loveJudgmentAct
  graceRejectionAct := B.particularAndHeaven.graceRejectionAct
  neighborMercyAct := B.purgatoryHellJudgment.neighborMercyAct
  neglectNeedyPoorAct := mkAdjEschatologyEvilAct "neglectNeedyPoor" "selfExclusion"
  unrepentedMortalSinAct := B.purgatoryHellJudgment.unrepentedMortalSinAct
  vigilantConversionAct := B.purgatoryHellJudgment.vigilantConversionAct
  goodStewardshipAct := mkAdjEschatologyGoodAct "faithfulStewardshipMercy" "serveLittleOnes"
  neglectedStewardshipAct := mkAdjEschatologyEvilAct "neglectStewardship" "withholdMercy"
  kingdomJusticeConversionAct := mkAdjEschatologyGoodAct "pursueKingdomJustice" "blessedHope"
  temporalDevelopmentAct := B.newCreationAndAmen.temporalDevelopmentAct
  neglectEarthlyDutyAct := mkAdjEschatologyEvilAct "neglectEarthlyOrdering" "abandonCreationDuty"
  baptismalLifeAmenAct := B.newCreationAndAmen.baptismalLifeAmenAct
  credalContradictionAct := B.newCreationAndAmen.credalContradictionAct
  pa1027 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | a0 :: _ => a0.anchor
    | _ => adjPastoralAnchor_1027
  pa1058 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: a1 :: _ => a1.anchor
    | _ => adjPastoralAnchor_1058
  pa1061 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: a2 :: _ => a2.anchor
    | _ => adjPastoralAnchor_1061
  pa1062 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: a3 :: _ => a3.anchor
    | _ => adjPastoralAnchor_1062
  pa1063 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: _ :: a4 :: _ => a4.anchor
    | _ => adjPastoralAnchor_1063
  pa1064 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: _ :: _ :: a5 :: _ => a5.anchor
    | _ => adjPastoralAnchor_1064
  pa1065 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: _ :: _ :: _ :: a6 :: _ => a6.anchor
    | _ => adjPastoralAnchor_1065
  lpa1027 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | a0 :: _ =>
      match a0.liturgicalPrayer with
      | some lp => lp
      | none => adjLiturgicalAnchor_1027
    | _ => adjLiturgicalAnchor_1027
  lpa1058 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: a1 :: _ =>
      match a1.liturgicalPrayer with
      | some lp => lp
      | none => adjLiturgicalAnchor_1058
    | _ => adjLiturgicalAnchor_1058
  lpa1061 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: a2 :: _ =>
      match a2.liturgicalPrayer with
      | some lp => lp
      | none => adjLiturgicalAnchor_1061
    | _ => adjLiturgicalAnchor_1061
  lpa1063 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: _ :: a4 :: _ =>
      match a4.liturgicalPrayer with
      | some lp => lp
      | none => adjLiturgicalAnchor_1063
    | _ => adjLiturgicalAnchor_1063
  lpa1065 :=
    match B.newCreationAndAmen.pastoralAnchors with
    | _ :: _ :: _ :: _ :: _ :: _ :: a6 :: _ =>
      match a6.liturgicalPrayer with
      | some lp => lp
      | none => adjLiturgicalAnchor_1065
    | _ => adjLiturgicalAnchor_1065
  viaticumRiteActive := B.particularAndHeaven.viaticumRiteActive
  viaticumWitness := fun
    | .penanceAbsolution => 0
    | .anointingStrengthening => 1
    | .eucharistViaticum => 2
  heavenAspectHeld := B.particularAndHeaven.heavenAspectHeld
  heavenAspectWitness := fun
    | .unmediatedIntuitiveEssenceVision => 0
    | .triuneMaryAngelsSaintsCommunion => 1
    | .retainedPersonalIdentityInChrist => 2
    | .divinelyGrantedCapacityOfGlory => 3
    | .sharedGlorificationAndActiveReign => 4
  suffrageModeActive := B.purgatoryHellJudgment.suffrageModeActive
  suffrageWitness := fun
    | .eucharisticSacrifice => 0
    | .commemorativePrayerForDead => 1
    | .almsgivingAndIndulgences => 2
    | .penitentialWorksOnBehalfOfDead => 3
  damnationAccountHeld := B.purgatoryHellJudgment.damnationAccountHeld
  damnationWitness := fun
    | .freeSelfExclusionByUnrepentedMortalSin => 0
    | .divinePredestinationToHell => 1
    | .mechanicalUniversalSalvationWithoutRepentance => 2
  amenDimensionHeld := B.newCreationAndAmen.amenDimensionHeld
  amenWitness := fun
    | .biblicalAndLiturgicalClosure => 0
    | .hebrewBelieveRootSolidityAndTrust => 1
    | .isaiahGodOfAmenAndJesusTruthSeal => 2
    | .livedMoralEchoOfBaptismalCredo => 3
    | .christDefinitiveAmenInGreatDoxology => 4
  dyingChristianUnitesDeathToJesusAndOCFCommendation :=
    B.particularAndHeaven.penanceCfg.isValid = true
  deathClosesGraceTimeLazarusAndGoodThiefDifferentiatedDestiny :=
    B.particularAndHeaven.lazarusAndGoodThiefAttestImmediateDifferentiatedDestiny = true
  immediateParticularJudgmentRetributionRefersLifeToChristLove :=
    B.particularAndHeaven.eschatology.particularTiming = .particularAtDeath
  benedictusDeusUnmediatedEssenceVisionSinceAscension :=
    B.particularAndHeaven.analogical.isCreator B.particularAndHeaven.godEssenceEntity
  heavenIsPerfectCommunionWithTrinityMaryAngelsSaints :=
    B.particularAndHeaven.trinity.father ≠ B.particularAndHeaven.trinity.son
  electLiveInChristRetainingPersonalIdentityAndOwnName :=
    B.particularAndHeaven.electRetainPersonalIdentityAndNameInChrist = true
  paschalVictoryOpenedHeavenAndIncorporatesFaithful :=
    B.particularAndHeaven.christDeathResurrectionOpenedHeavenlyGlorification = true
  scripturalHeavenImagesPointBeyondComprehension1Cor2_9 :=
    B.particularAndHeaven.scripturalImagesPointBeyondUnderstanding = true
  transcendentGodOpensMysteryAndGrantsBeatificCapacity :=
    B.particularAndHeaven.creatorProfile.isInfinite = true
  blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning :=
    B.particularAndHeaven.blessedJoyfullyFulfillGodWillAndReignWithChrist = true
  imperfectlyPurifiedInGraceAssuredAndPurifiedToEnterJoy :=
    B.purgatoryHellJudgment.eschatology.purgatoryAssuredOfSalvation = true
  purgatoryCleansesLesserFaultsDistinctFromDamnedFlorenceTrent :=
    B.purgatoryHellJudgment.eschatology.purgatoryDistinctFromHell = true
  churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 :=
    B.purgatoryHellJudgment.suffrageEucharistCfg.isValid = true
  hellIsDefinitiveFreeSelfExclusionFromLoveAndPoor :=
    B.purgatoryHellJudgment.eschatology.selfExclusionByUnrepentedMortalSin = true
  christGehennaWarningsOfSoulAndBodyLossInEternalFire :=
    B.purgatoryHellJudgment.gehennaWarnsOfSoulAndBodyLossForFinalUnbelief = true
  hellChiefPunishmentIsEternalSeparationFromSoleSourceOfLifeAndHappiness :=
    B.purgatoryHellJudgment.eschatology.hellIsRealPossibleState = true
  hellWarningsDemandFreedomResponsibilityAndVigilance :=
    B.purgatoryHellJudgment.vigilantConversionAct.evaluateObjective = .morallyGood
  godPredestinesNoneToHellWishingRepentance2Pet3_9 :=
    B.purgatoryHellJudgment.eschatology.godPredestinesNoneToHell = true
  churchImploresMercyInEucharistAgainstDamnation :=
    B.purgatoryHellJudgment.mercyLiturgyEucharistCfg.isValid = true
  resurrectionOfJustAndUnjustPrecedesLastJudgmentSheepGoats :=
    B.purgatoryHellJudgment.eschatology.bodilyResurrectionAllDead = true
  truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare :=
    B.purgatoryHellJudgment.truthOfGodRelationshipAndStewardshipLaidBare = true
  fatherFixesHourSonPronouncesCosmicMeaningJusticeAndLove :=
    B.purgatoryHellJudgment.providenceJusticeTriumphAndLoveStrongerThanDeath = true
  lastJudgmentCallsToConversionHolyFearKingdomJusticeAndHope :=
    B.purgatoryHellJudgment.lastJudgmentCallsToConversionHolyFearAndBlessedHope = true
  kingdomFullnessGlorifiedJustReignForeverInBodyAndSoul :=
    B.newCreationAndAmen.eschatology.newHeavensAndNewEarth = true
  universeRenewedAndReestablishedInChrist :=
    B.newCreationAndAmen.eschatology.bodilyResurrectionAllDead = true
  newHeavensAndNewEarthSumsUpAllInChristEph1_10 :=
    B.newCreationAndAmen.newHeavensAndNewEarthSumsUpAllInChrist = true
  heavenlyJerusalemAbolishesDeathMourningCryingAndPain :=
    B.newCreationAndAmen.heavenlyJerusalemAbolishesDeathMourningAndPain = true
  ecclesialSacramentOfUnityConsummatedWithoutSinOrSelfLove :=
    B.newCreationAndAmen.ecclesial.isCanonical = true
  materialCreationSetFreeFromDecayWithRedeemedBodies :=
    B.newCreationAndAmen.materialCreationSetFreeFromDecayWithRedeemedBodies = true
  visibleUniverseRestoredToServiceOfJustInChrist :=
    B.newCreationAndAmen.visibleUniverseRestoredToServiceOfJustInChrist = true
  unknownMomentAndModePassesSinDistortedWorld :=
    B.newCreationAndAmen.unknownMomentAndModePassesSinDistortedFigure = true
  newEarthSpursYetDistinguishesEarthlyProgressFromKingdomGrowth :=
    B.newCreationAndAmen.temporalDevelopmentAct.evaluateObjective = .morallyGood
  cleansedEnterpriseFruitsReturnedAndGodAllInAll1Cor15_28 :=
    B.newCreationAndAmen.trinity.ousiaOf B.newCreationAndAmen.trinity.father =
      B.newCreationAndAmen.trinity.godOusia
  fatherThroughSonInSpiritPoursGiftsInEternalLife :=
    B.newCreationAndAmen.trinity.father ≠ B.newCreationAndAmen.trinity.son
  creedAndScriptureAndChurchPrayersEndWithAmenRev22_21 :=
    B.newCreationAndAmen.creedAndApocalypseEndWithLiturgicalAmen = true
  hebrewAmenBelieveRootExpressesGodFidelityAndOurTrust :=
    B.newCreationAndAmen.hebrewAmenRootLinksGodFidelityAndBelieverTrust = true
  isaiahGodOfAmenAndJesusRepeatedAmenSealAuthority :=
    B.newCreationAndAmen.godOfAmenAndChristRepeatedAmenSealAuthority = true
  finalAmenMirrorsBaptismalCredoInEverydayObedience :=
    B.newCreationAndAmen.baptismalLifeAmenAct.evaluateObjective = .morallyGood
  christDefinitiveAmenCompletesOurAmenInGreatDoxology :=
    B.newCreationAndAmen.doxologyEucharistCfg.isValid = true
  christJudgeOfLivingAndDeadTitle := B.creedalJudgeOfLivingAndDeadTitle
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath := B.cpg28PeopleOfGodBeyondDeathAndConqueredDeath
  cpg29ChurchOfHeavenAndAngelicGovernance := B.cpg29ChurchOfHeavenAndAngelicGovernanceDegrees
  cpg29SaintsIntercessionAndFraternalConcern := B.cpg29ChurchOfHeavenAndAngelicGovernanceDegrees
  communionOfSaintsMercyCommendation := B.communionOfSaintsPrincipleForMercyCommendation
  gcd69SadAndLamentableEternalDeath := B.gcd69SadAndLamentableRealityOfEternalDeath
  noSelfSalvationAndPartingPrayer := B.noSelfSalvationAndMt19_26AllThingsPossible
  universalSalvificWill1Tim2_4AndMt19_26 := B.noSelfSalvationAndMt19_26AllThingsPossible
  lyonsIIDS859TribunalBodilyDeedsAccounting := B.lyonsIIDS859TribunalBodilyDeedsAccounting

/--
@provenance ccc_id=1020 span=0..1028 register=R2_SACRAMENTAL
@provenance ccc_id=1027 span=0..369 register=R4_PASTORAL
@provenance ccc_id=1037 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1061 span=0..186 register=R4_PASTORAL
@provenance ccc_id=1062 span=0..229 register=R4_PASTORAL
@provenance ccc_id=1063 span=0..383 register=R4_PASTORAL
@provenance ccc_id=1064 span=0..513 register=R4_PASTORAL
@provenance ccc_id=1065 span=0..402 register=R4_PASTORAL
Every `BlindA.Pillar1.LifeEverlastingAndAmen.LifeEverlastingAndAmenBodyDoctrine` satisfying
gratuitous grace, sacramental liceity on `1020`/`1037`, and full pastoral/Amen audit checks
(`isInBrief = false` on `1061..1065`, exact secondary registers, and open-reception liturgical
anchors) lifts cleanly into `CanonicalLifeEverlastingAndAmenBody`.
-/
theorem blindA_withAuditCoherence_implies_canonicalBody
    (B : LifeEverlastingAndAmenBodyDoctrine)
    (hGraceGratuitous : B.particularAndHeaven.graceLife.grace.gratuitouslyGiven = true)
    (hSacLicit :
      B.particularAndHeaven.penanceCfg.isLicit = true ∧
      B.particularAndHeaven.anointingCfg.isLicit = true ∧
      B.purgatoryHellJudgment.mercyLiturgyEucharistCfg.isLicit = true)
    (hPastAudit : ∀ a ∈ B.newCreationAndAmen.pastoralAnchors,
      (a.anchor.node.cccId = 1027 →
        a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
        ∃ lp, a.liturgicalPrayer = some lp ∧ lp.anchor = a.anchor ∧ lp.disposesToOpenReception = true) ∧
      (a.anchor.node.cccId = 1058 →
        a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
        ∃ lp, a.liturgicalPrayer = some lp ∧ lp.anchor = a.anchor ∧ lp.disposesToOpenReception = true) ∧
      (a.anchor.node.cccId = 1061 →
        a.anchor.node.isInBrief = false ∧ a.anchor.node.summarizedByInBriefIds = [] ∧
        a.anchor.node.secondaryRegisters = [] ∧
        ∃ lp, a.liturgicalPrayer = some lp ∧ lp.anchor = a.anchor ∧ lp.disposesToOpenReception = true) ∧
      (a.anchor.node.cccId = 1062 →
        a.anchor.node.isInBrief = false ∧ a.anchor.node.summarizedByInBriefIds = [] ∧
        a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY]) ∧
      (a.anchor.node.cccId = 1063 →
        a.anchor.node.isInBrief = false ∧ a.anchor.node.summarizedByInBriefIds = [] ∧
        a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
        ∃ lp, a.liturgicalPrayer = some lp ∧ lp.anchor = a.anchor ∧ lp.disposesToOpenReception = true) ∧
      (a.anchor.node.cccId = 1064 →
        a.anchor.node.isInBrief = false ∧ a.anchor.node.summarizedByInBriefIds = [] ∧
        a.anchor.node.secondaryRegisters = [.R3_DEONTIC]) ∧
      (a.anchor.node.cccId = 1065 →
        a.anchor.node.isInBrief = false ∧ a.anchor.node.summarizedByInBriefIds = [] ∧
        a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] ∧
        ∃ lp, a.liturgicalPrayer = some lp ∧ lp.anchor = a.anchor ∧ lp.disposesToOpenReception = true)) :
    CanonicalLifeEverlastingAndAmenBody (blindAToCanonical B) := by
  have hf := B.bodyAndAmenFlagsHold
  have hsac := B.particularAndHeaven.dyingUnitesDeathToChristWithFinalSacraments
  have hcl := B.particularAndHeaven.deathClosesTimeForAcceptingOrRejectingGrace
  have him := B.particularAndHeaven.immediateParticularJudgmentRefersLifeToChristLove
  have hbe := B.particularAndHeaven.benedictusDeusUnmediatedFaceToFaceVisionSinceAscension
  have hhc := B.particularAndHeaven.heavenIsPerfectCommunionWithTrinityMaryAngelsSaints
  have htg := B.particularAndHeaven.transcendentGodGrantsCapacityForImmediateVision
  have himp := B.purgatoryHellJudgment.imperfectlyPurifiedInGraceAssuredOfSalvation
  have hpur := B.purgatoryHellJudgment.purgatoryDistinctFromDamnedPunishmentAndCleansesLesserFaults
  have hsuf := B.purgatoryHellJudgment.churchOffersEucharisticSuffragesAndPenancesForDead
  have hhel := B.purgatoryHellJudgment.hellIsDefinitiveFreeSelfExclusionViaMortalSin
  have hsep := B.purgatoryHellJudgment.hellExistenceEternityAndChiefPunishmentSeparation
  have hwrn := B.purgatoryHellJudgment.hellWarningsDemandFreedomResponsibilityAndConstantVigilance
  have hnop := B.purgatoryHellJudgment.godPredestinesNoneToHellAndChurchPraysInEucharist
  have hres := B.purgatoryHellJudgment.resurrectionOfJustAndUnjustPrecedesLastJudgment
  have hcos := B.purgatoryHellJudgment.fatherDeterminesHourAndSonPronouncesFinalCosmicMeaning
  have hkg := B.newCreationAndAmen.kingdomFullnessGlorifiesJustAndRenewsUniverse
  have hec := B.newCreationAndAmen.ecclesialSacramentOfUnityConsummatedWithoutSin
  have hpr := B.newCreationAndAmen.newEarthExpectancySpursYetDistinguishesEarthlyProgress
  have hall := B.newCreationAndAmen.cleansedEnterpriseFruitsReturnedInTriuneAllInAll
  have hfa := B.newCreationAndAmen.finalAmenEchoesBaptismalCredoInEverydayObedience
  have hdx := B.newCreationAndAmen.christIsDefinitiveAmenCompletingOurAmenInEucharist
  have hpids := B.newCreationAndAmen.pastoralIdsExact
  have hshE := B.sharedEschatologyAligned
  have hshT := B.sharedTrinityAligned
  have hViInj : ∀ r1 r2 : ViaticumTransitionSacrament, r1 ≠ r2 →
      (blindAToCanonical B).viaticumWitness r1 ≠ (blindAToCanonical B).viaticumWitness r2 := by
    intro r1 r2 hne; cases r1 <;> cases r2 <;> simp [blindAToCanonical] at hne ⊢
  have hHeInj : ∀ h1 h2 : HeavenBeatitudeAspect, h1 ≠ h2 →
      (blindAToCanonical B).heavenAspectWitness h1 ≠ (blindAToCanonical B).heavenAspectWitness h2 := by
    intro h1 h2 hne; cases h1 <;> cases h2 <;> simp [blindAToCanonical] at hne ⊢
  have hSuInj : ∀ m1 m2 : SuffragePracticeMode, m1 ≠ m2 →
      (blindAToCanonical B).suffrageWitness m1 ≠ (blindAToCanonical B).suffrageWitness m2 := by
    intro m1 m2 hne; cases m1 <;> cases m2 <;> simp [blindAToCanonical] at hne ⊢
  have hDaInj : ∀ a1 a2 : DamnationCausalityAccount, a1 ≠ a2 →
      (blindAToCanonical B).damnationWitness a1 ≠ (blindAToCanonical B).damnationWitness a2 := by
    intro a1 a2 hne; cases a1 <;> cases a2 <;> simp [blindAToCanonical] at hne ⊢
  have hAmInj : ∀ d1 d2 : CreedalAmenDimension, d1 ≠ d2 →
      (blindAToCanonical B).amenWitness d1 ≠ (blindAToCanonical B).amenWitness d2 := by
    intro d1 d2 hne; cases d1 <;> cases d2 <;> simp [blindAToCanonical] at hne ⊢
  have hPurOut := purgatory_assured_of_salvation_distinct_from_hell
  rcases hlist : B.newCreationAndAmen.pastoralAnchors with _ | ⟨a0, t1⟩
  · rw [hlist] at hpids; cases hpids
  rcases t1 with _ | ⟨a1, t2⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2
  rcases t2 with _ | ⟨a2, t3⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2
  rcases t3 with _ | ⟨a3, t4⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2.2
  rcases t4 with _ | ⟨a4, t5⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2.2.2
  rcases t5 with _ | ⟨a5, t6⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2.2.2.2
  rcases t6 with _ | ⟨a6, t7⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2.2.2.2.2
  rw [hlist] at hpids
  simp only [List.map_cons, List.cons.injEq] at hpids
  rcases hpids with ⟨hid0, hid1, hid2, hid3, hid4, hid5, hid6, _⟩
  have ha0 := (hPastAudit a0 (by rw [hlist]; simp)).1 hid0
  have ha1 := (hPastAudit a1 (by rw [hlist]; simp)).2.1 hid1
  have ha2 := (hPastAudit a2 (by rw [hlist]; simp)).2.2.1 hid2
  have ha3 := (hPastAudit a3 (by rw [hlist]; simp)).2.2.2.1 hid3
  have ha4 := (hPastAudit a4 (by rw [hlist]; simp)).2.2.2.2.1 hid4
  have ha5 := (hPastAudit a5 (by rw [hlist]; simp)).2.2.2.2.2.1 hid5
  have ha6 := (hPastAudit a6 (by rw [hlist]; simp)).2.2.2.2.2.2 hid6
  rcases ha0 with ⟨hsec0, lp0, hlp0, hanc0, hdisp0⟩
  rcases ha1 with ⟨hsec1, lp1, hlp1, hanc1, hdisp1⟩
  rcases ha2 with ⟨hnotib2, hsum2, hsec2, lp2, hlp2, hanc2, hdisp2⟩
  rcases ha3 with ⟨hnotib3, hsum3, hsec3⟩
  rcases ha4 with ⟨hnotib4, hsum4, hsec4, lp4, hlp4, hanc4, hdisp4⟩
  rcases ha5 with ⟨hnotib5, hsum5, hsec5⟩
  rcases ha6 with ⟨hnotib6, hsum6, hsec6, lp6, hlp6, hanc6, hdisp6⟩
  refine
    { carrierCoherence :=
        ⟨hcl.2.1, hec.1, htg.1, htg.2.1, htg.2.2, hbe.1, hbe.2.1, hbe.2.2.1,
         hbe.2.2.2.1, hbe.2.2.2.2, him.2.2.1, hGraceGratuitous, him.2.2.2.1⟩
      particularJudgmentAndHeaven :=
        ⟨hsac.2.1, hsac.1, hsac.2.1, hSacLicit.1, hsac.2.2.1,
         hsac.2.2.2.1, hsac.2.2.2.2.1, hSacLicit.2.1, hsac.2.2.2.2.2.1,
         hsac.2.2.2.2.2.2.1, hsac.2.2.2.2.2.2.2.1, hsac.2.2.2.2.2.2.2.2.1,
         hsac.2.2.2.2.2.2.2.2.2,
         B.particularAndHeaven.allThreeViaticumRitesActive, hViInj,
         hf.1, hcl.1, hcl.2.2, him.1, him.1, him.2.1, rfl, hPurOut.1, rfl,
         him.2.2.2.2.1, him.2.2.2.2.2.1, him.2.2.2.2.2.2.1,
         him.2.2.2.2.2.2.2.1, him.2.2.2.2.2.2.2.2,
         hbe.1, hhc.1, hhc.1, hhc.2,
         hf.2.1, hf.2.2.1, htg.1, hf.2.2.2.2.1,
         B.particularAndHeaven.allFiveHeavenAspectsHeld, hHeInj⟩
      purgatoryHellAndLastJudgment :=
        ⟨himp.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact himp.2.1,
         hPurOut.2.1,
         hpur,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hpur,
         hsuf.2.1, hsuf.1, hsuf.2.1, hsuf.2.2.1, hsuf.2.2.2.1, hsuf.2.2.2.2, hSuInj,
         hhel.2.1,
         hhel.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hhel.2.1,
         hhel.2.2.1, hhel.2.2.2.1, hhel.2.2.2.2.1, rfl, rfl,
         hhel.2.2.2.2.2.1, hhel.2.2.2.2.2.2,
         hf.2.2.2.2.2.1,
         hsep.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hsep.1,
         hsep.2, hwrn.2.2, hhel.1, hwrn.1, hwrn.2.1, hwrn.2.2,
         hnop.1,
         hnop.2.2.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hnop.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hnop.2.1,
         hnop.2.2.1, hnop.2.2.2.1, hSacLicit.2.2, hnop.2.2.2.2.1,
         hnop.2.2.2.2.2.1, hnop.2.2.2.2.2.2, hDaInj,
         hres.2.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hres.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hres.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hres.2.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hres.2.2.2,
         hf.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl,
         hf.2.2.2.2.2.2.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hcos,
         hf.2.2.2.2.2.2.2.2.1, rfl, rfl, rfl⟩
      newCreationDoctrine :=
        ⟨hkg.1,
         hkg.2,
         by dsimp only [blindAToCanonical]; rw [hshE.1, hshE.2]; exact hkg.1,
         hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.1,
         hec.1, hec.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpr.2.2, hpr.1, hpr.2.1, hpr.2.2, rfl, rfl,
         hall.2.2,
         hall.1,
         by dsimp only [blindAToCanonical]; rw [hshT]; exact hall.2.2⟩
      pastoralAndCreedalAmenAnchorsIntact := ?_ }
  dsimp only [blindAToCanonical]
  rw [hlist]
  dsimp only
  rw [hlp0, hlp1, hlp2, hlp4, hlp6]
  dsimp only
  exact ⟨hid0, a0.anchor.isPastoral, hsec0, hanc0, hdisp0,
    hf.2.2.2.1,
    hid1, a1.anchor.isPastoral, hsec1, hanc1, hdisp1,
    hid2, a2.anchor.isPastoral, hnotib2, hsum2, hsec2, hanc2, hdisp2,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid3, a3.anchor.isPastoral, hnotib3, hsum3, hsec3,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid4, a4.anchor.isPastoral, hnotib4, hsum4, hsec4, hanc4, hdisp4,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hid5, a5.anchor.isPastoral, hnotib5, hsum5, hsec5,
    hfa.2.2.1, hfa.1, hfa.2.1, hfa.2.2.1, hfa.2.2.2.1, hfa.2.2.2.2,
    hid6, a6.anchor.isPastoral, hnotib6, hsum6, hsec6, hanc6, hdisp6,
    hdx.2.1, hdx.1, hdx.2.1, hdx.2.2.1, hdx.2.2.2,
    B.newCreationAndAmen.allFiveAmenDimensionsHeld, hAmInj⟩

/--
@provenance ccc_id=1051 span=0..165 register=R1_ONTOLOGY
@provenance ccc_id=1052 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=1053 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=1054 span=0..220 register=R1_ONTOLOGY
@provenance ccc_id=1055 span=0..172 register=R2_SACRAMENTAL
@provenance ccc_id=1056 span=0..145 register=R1_ONTOLOGY
@provenance ccc_id=1057 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1058 span=0..252 register=R4_PASTORAL
@provenance ccc_id=1059 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=1060 span=0..256 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `10` *In Brief* propositions
(`B33: CCC 1051..1060`) between `CanonicalLifeEverlastingAndAmenModel` and `BlindA`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalLifeEverlastingAndAmenModel)
    (hBody : CanonicalLifeEverlastingAndAmenBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief1051 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1051 A) ∧
    (InBrief1052 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1052 A) ∧
    (InBrief1053 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1053 A) ∧
    (InBrief1054 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1054 A) ∧
    (InBrief1055 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1055 A) ∧
    (InBrief1056 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1056 A) ∧
    (InBrief1057 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1057 A) ∧
    (InBrief1058 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1058 A) ∧
    (InBrief1059 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1059 A) ∧
    (InBrief1060 M ↔ FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.InBrief1060 A) := by
  intro A
  have hc51 := body_directly_entails_inBrief1051_core M hBody
  have hc52 := body_directly_entails_inBrief1052_core M hBody
  have hc53 := body_directly_entails_inBrief1053_core M hBody
  have h54 := body_directly_entails_inBrief1054 M hBody
  have hc55 := body_directly_entails_inBrief1055_core M hBody
  have hc56 := body_directly_entails_inBrief1056_core M hBody
  have h57 := body_directly_entails_inBrief1057 M hBody
  have hc58 := body_directly_entails_inBrief1058_core M hBody
  have hc59 := body_directly_entails_inBrief1059_core M hBody
  have h60 := body_directly_entails_inBrief1060 M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨hc51.2.1, hc51.2.2, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc51.1, hc51.2.1, hc51.2.2,
        h.particularJudgmentByJudgeOfLivingAndDead.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc52.1, hc52.2.1, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc52.1, hc52.2.1, hc52.2.2,
        h.peopleOfGodBeyondDeathAndBodyReunion.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc53.1, hc53.2.1, rfl, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hc53.1, hc53.2.1, hc53.2.2,
        h.churchOfHeavenVisionAndAngelicGovernanceDegrees.2.2.2.1,
        h.churchOfHeavenVisionAndAngelicGovernanceDegrees.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.body_directly_entails_inBrief1054 A
    · intro _
      exact h54
  · constructor
    · intro h
      exact ⟨⟨hc55.2.1, hc55.2.2.1, hc55.2.2.2.1, hc55.2.2.2.2, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc55.1, hc55.2.1, hc55.2.2.1, hc55.2.2.2.1, hc55.2.2.2.2,
        h.communionOfSaintsEucharisticSuffragesForDead.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc56.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨hc56.1, hc56.2, h.christlikeEcclesialWarningOfEternalDeath.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.body_directly_entails_inBrief1057 A
    · intro _
      exact h57
  · constructor
    · intro h
      exact ⟨⟨hc58.1, hc58.2.1, ⟨h.2.2.1, h.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hc58.1, hc58.2.1,
        h.prayerForAllMenSavedAndDivineOmnipotence.2.2.1,
        h.prayerForAllMenSavedAndDivineOmnipotence.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc59.1, hc59.2.1, hc59.2.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc59.1, hc59.2.1, hc59.2.2.1, hc59.2.2.2,
        h.bodilyAppearanceBeforeChristTribunalForDeeds.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.body_directly_entails_inBrief1060 A
    · intro _
      exact h60

end FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen
