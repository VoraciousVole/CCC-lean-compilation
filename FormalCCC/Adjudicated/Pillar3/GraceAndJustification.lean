import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.CreedExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.GraceAndJustification
import FormalCCC.BlindB.Pillar3.GraceAndJustification
import FormalCCC.ImplicitPremises.Pillar3.GraceAndJustification

/-!
Adjudicated canonical formalization of Cluster `P3_14_GraceAndJustification`
(`CCC 1987..2029`, Tier 1 dual-blind reconciliation, `inBriefBlock_58` / `B58`):
- Reconciles `FormalCCC.BlindA.Pillar3.GraceAndJustification` and
  `FormalCCC.BlindB.Pillar3.GraceAndJustification` against
  `data/graph/structural_index.json`, `FormalCCC.Kernel.Pastoral`, and
  `FormalCCC.Kernel.MoralLawExt`.
- Covers all `43 / 43` paragraphs (`1987..2016` body + `2017..2029` *In Brief*;
  `40 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `3 R4_PASTORAL`).
- Anchors all three `R4_PASTORAL` paragraphs (`2015, 2028, 2029`) via
  `Kernel.PastoralAnchor` (with `LiturgicalPrayerAnchor` on `2015` and `2029`
  backed by `SCRIPTURE` footnotes, and Council/Patristic metadata verified on
  `2028`) with zero vacuous `True` theorems.
- Key dual-blind adjudications (`DIV-P3-1401 .. DIV-P3-1408`):
  1. Separates unconstrained `CanonicalGraceAndJustificationModel : Type 1` from
     frozen `CanonicalGraceAndJustificationBody : Prop` for upfront
     counterfeit-satisfiability in Stage 3 mutant testing.
  2. Catalogs all seven uncovered `B58` bridge premises as `IP-2220 .. IP-2226`
     in `FormalCCC.ImplicitPremises.Pillar3.GraceAndJustification` (isolating
     `BlindA`'s six explicit bridges plus `2010 -> 2027` suitability-to-necessity
     and repairing `BlindB`'s folded `1994 -> 2020`, `2002 -> 2022`,
     `2015 -> 2028`, and `2015 -> 2029` links).
  3. Exposes `Ω₀`-compatible singleton fields (`justificationOrder`, `grace`,
     `life`, `cooperation`, `freedom`, `beatitudeTeleology`, `virtueHabit`,
     `trinity`, `creator`, `creature`, `hypostaticUnion`, `ecclesial`, `Person`,
     `Act`, `toKernelAct`) plus decoupled `personIsBaptized` vs.
     `personHasSanctifyingGrace` predicates for exact `= rfl` alignment over
     `Ω₀` in Stage 3.
  4. Proves lossless projections into BOTH `BlindA` and `BlindB` structures.
-/

namespace FormalCCC.Adjudicated.Pillar3.GraceAndJustification

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.GraceAndJustification

/-! ## Section 0: Re-Exported Unified Taxonomies (`BlindA` & `BlindB`) -/

abbrev GraceKind := FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceKind
abbrev ConversionPolarity := FormalCCC.BlindA.Pillar3.GraceAndJustification.ConversionPolarity
abbrev JusticeClaimKind := FormalCCC.BlindA.Pillar3.GraceAndJustification.JusticeClaimKind
abbrev MeritTarget := FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget
abbrev EpistemicGraceAccess := FormalCCC.BlindA.Pillar3.GraceAndJustification.EpistemicGraceAccess
abbrev SanctificationPhase := FormalCCC.BlindA.Pillar3.GraceAndJustification.SanctificationPhase
abbrev JustificationScopeKind := FormalCCC.BlindB.Pillar3.GraceAndJustification.JustificationScopeKind
abbrev DivineWorkRank := FormalCCC.BlindB.Pillar3.GraceAndJustification.DivineWorkRank
abbrev VocationOrderKind := FormalCCC.BlindB.Pillar3.GraceAndJustification.VocationOrderKind
abbrev GraceModalityKind := FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceModalityKind
abbrev EcclesialGraceSpecies := FormalCCC.BlindB.Pillar3.GraceAndJustification.EcclesialGraceSpecies
abbrev GraceKnowledgeMode := FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceKnowledgeMode
abbrev MeritRightKind := FormalCCC.BlindB.Pillar3.GraceAndJustification.MeritRightKind
abbrev SalvificStage := FormalCCC.BlindB.Pillar3.GraceAndJustification.SalvificStage

/-! ## Section 1: Block `B58` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Verified cluster descriptor for `P3_14_GraceAndJustification` (`CCC 1987..2029`).
-/
def adjClusterRef_P3_14 : ClusterRef :=
  { clusterId := "P3_14_GraceAndJustification"
    pillar := 3
    startId := 1987
    endId := 2029
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Ordered slice of all `43` structural nodes (`CCC 1987..2029`) across
`p3Chunk05[46..49]` and `p3Chunk06[0..38]`.
-/
def adjGraceNodes : List ParagraphNode :=
  p3Chunk05.drop 46 ++ p3Chunk06.take 39

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY
@provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY
@provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY
@provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY
@provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY
@provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY
@provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Full structural verification of `inBriefBlock_58` (`B58`), exact `43`-node IDs,
primary register counts (`40 R1, 0 R2, 0 R3, 3 R4`), all `43`
`secondaryRegisters`, and all `27` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B58_aligned :
    adjClusterRef_P3_14.isValid = true ∧
    inBriefBlock_58.blockId = "B58" ∧
    inBriefBlock_58.pillar = 3 ∧
    blockValid inBriefBlock_58 = true ∧
    inBriefBlock_58.isCrossArticle = false ∧
    inBriefBlock_58.bodyIds = List.range' 1987 30 ∧
    inBriefBlock_58.inBriefIds = List.range' 2017 13 ∧
    adjGraceNodes.length = 43 ∧
    adjGraceNodes.map (·.cccId) = List.range' 1987 43 ∧
    adjGraceNodes.all nodeValid = true ∧
    adjGraceNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 40 ∧
    adjGraceNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjGraceNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjGraceNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    (p3Chunk05[46]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk05[47]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk05[48]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk05[49]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[0]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[1]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[2]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[3]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[4]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[5]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[6]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[7]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[8]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[9]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[10]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[11]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[12]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[13]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[14]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk06[15]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[16]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[17]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[18]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[19]'(by decide)).secondaryRegisters = [.R3_DEONTIC, .R4_PASTORAL] ∧
    (p3Chunk06[20]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk06[21]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[22]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[23]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    (p3Chunk06[24]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk06[25]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk06[26]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[27]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[28]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[29]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk06[30]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[31]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[32]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[33]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk06[34]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[35]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[36]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk06[37]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk06[38]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    (p3Chunk05[46]'(by decide)).marginCrossRefs = [734] ∧
    (p3Chunk05[47]'(by decide)).marginCrossRefs = [460, 654] ∧
    (p3Chunk05[48]'(by decide)).marginCrossRefs = [1427] ∧
    (p3Chunk05[49]'(by decide)).marginCrossRefs = [1446, 1733] ∧
    (p3Chunk06[0]'(by decide)).marginCrossRefs = [1812] ∧
    (p3Chunk06[1]'(by decide)).marginCrossRefs = [1266, 294, 617] ∧
    (p3Chunk06[2]'(by decide)).marginCrossRefs = [2008, 2068] ∧
    (p3Chunk06[3]'(by decide)).marginCrossRefs = [312, 412] ∧
    (p3Chunk06[4]'(by decide)).marginCrossRefs = [741] ∧
    (p3Chunk06[5]'(by decide)).marginCrossRefs = [153] ∧
    (p3Chunk06[6]'(by decide)).marginCrossRefs = [260, 375] ∧
    (p3Chunk06[7]'(by decide)).marginCrossRefs = [1719] ∧
    (p3Chunk06[8]'(by decide)).marginCrossRefs = [1966] ∧
    (p3Chunk06[10]'(by decide)).marginCrossRefs = [490] ∧
    (p3Chunk06[11]'(by decide)).marginCrossRefs = [1742, 2550] ∧
    (p3Chunk06[12]'(by decide)).marginCrossRefs = [1108, 1127] ∧
    (p3Chunk06[15]'(by decide)).marginCrossRefs = [1723, 1807] ∧
    (p3Chunk06[16]'(by decide)).marginCrossRefs = [42] ∧
    (p3Chunk06[17]'(by decide)).marginCrossRefs = [155, 306, 970] ∧
    (p3Chunk06[18]'(by decide)).marginCrossRefs = [604] ∧
    (p3Chunk06[19]'(by decide)).marginCrossRefs = [1998] ∧
    (p3Chunk06[20]'(by decide)).marginCrossRefs = [1460, 492] ∧
    (p3Chunk06[21]'(by decide)).marginCrossRefs = [459] ∧
    (p3Chunk06[22]'(by decide)).marginCrossRefs = [2545, 825, 915] ∧
    (p3Chunk06[23]'(by decide)).marginCrossRefs = [774] ∧
    (p3Chunk06[24]'(by decide)).marginCrossRefs = [1438, 2725, 407] ∧
    (p3Chunk06[25]'(by decide)).marginCrossRefs = [1274, 162, 1821] := by
  exact ⟨by decide, rfl, rfl, inBriefBlock_58_valid, rfl, rfl, rfl,
    rfl, rfl, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=2015 span=0..385 register=R4_PASTORAL -/
def adjNode2015 : ParagraphNode := p3Chunk06[24]'(by decide)

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
def adjNode2028 : ParagraphNode := p3Chunk06[37]'(by decide)

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
def adjNode2029 : ParagraphNode := p3Chunk06[38]'(by decide)

/-- @provenance ccc_id=2015 span=0..385 register=R4_PASTORAL -/
def adjPastoralAnchor_2015 : PastoralAnchor :=
  { node := adjNode2015
    span := { cccId := 2015, spanStart := 0, spanEnd := 385, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2015 span=0..385 register=R4_PASTORAL -/
def adjScripturalAnchor_2015 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_2015
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
def adjPastoralAnchor_2028 : PastoralAnchor :=
  { node := adjNode2028
    span := { cccId := 2028, spanStart := 0, spanEnd := 223, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
def adjPastoralAnchor_2029 : PastoralAnchor :=
  { node := adjNode2029
    span := { cccId := 2029, spanStart := 0, spanEnd := 102, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
def adjScripturalAnchor_2029 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_2029
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
All three `R4_PASTORAL` anchors are pairwise distinct verified nodes with valid
span bounds and authentic footnote categories (scriptural for `2015` and `2029`;
conciliar and patristic for `2028`).
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_2015.node.cccId = 2015 ∧
    adjPastoralAnchor_2028.node.cccId = 2028 ∧
    adjPastoralAnchor_2029.node.cccId = 2029 ∧
    adjPastoralAnchor_2015.node.cccId ≠ adjPastoralAnchor_2028.node.cccId ∧
    adjPastoralAnchor_2028.node.cccId ≠ adjPastoralAnchor_2029.node.cccId ∧
    adjPastoralAnchor_2015.node.cccId ≠ adjPastoralAnchor_2029.node.cccId ∧
    adjPastoralAnchor_2015.span.spanEnd = 385 ∧
    adjPastoralAnchor_2028.span.spanEnd = 223 ∧
    adjPastoralAnchor_2029.span.spanEnd = 102 ∧
    adjPastoralAnchor_2015.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2028.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2029.node.primaryRegister = .R4_PASTORAL ∧
    adjScripturalAnchor_2015.disposesToOpenReception = true ∧
    adjScripturalAnchor_2029.disposesToOpenReception = true ∧
    adjPastoralAnchor_2028.node.footnotes.any (fun f => f.category == FootnoteCategory.COUNCIL) = true ∧
    adjPastoralAnchor_2028.node.footnotes.any (fun f => f.category == FootnoteCategory.PATRISTIC) = true := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Unconstrained canonical carrier model for `P3_14_GraceAndJustification`.
Contains NO doctrinal proof obligations so Stage 3 mutant refutations can
instantiate explicit counterfeit `M_heretic` models without
`CanonicalGraceAndJustificationBody`. Singletons and carriers align with `Ω₀`
by `= rfl`, and `personIsBaptized` is decoupled from `personHasSanctifyingGrace`
for exact `Ω₀.personLedger` compatibility.
-/
structure CanonicalGraceAndJustificationModel : Type 1 where
  -- Shared `Ω₀` singletons (`= rfl` projection in Stage 3)
  justificationOrder : JustificationOrder
  grace : GraceGift
  life : SupernaturalLife
  cooperation : GraceFreeWillCooperation
  freedom : HumanFreedom
  beatitudeTeleology : BeatitudeTeleology
  virtueHabit : VirtueHabit
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  -- Shared `Ω₀` carriers & decoupled person/act predicates
  Person : Type
  exemplarJustified : Person
  exemplarUnjustified : Person
  personIsJustified : Person → Prop
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personHasFaithInChrist : Person → Prop
  personIsAdoptedChild : Person → Prop
  personHasIndwellingCharity : Person → Prop
  personMovedBySpirit : Person → Prop
  personCanRejectGrace : Person → Prop
  personIsPassiveAutomaton : Person → Prop
  personConversionPolarity : Person → ConversionPolarity
  personReceivesGrace : GraceKind → Person → Prop
  personAtPhase : SanctificationPhase → Person → Prop
  personCalledToHoliness : Person → Prop
  personCalledToIntimateUnion : Person → Prop
  personGrantedExtraordinarySigns : Person → Prop
  personWalksWayOfCross : Person → Prop
  personHopesFinalPerseverance : Person → Prop
  personClaimBeforeGod : Person → JusticeClaimKind
  personFruitsGiveEncouragingSign : Person → Prop
  Act : Type
  exemplarAct : Act
  toKernelAct : Act → MoralAct
  actMeritPrimarySourceIsGrace : Act → Prop
  actMeritSecondarySourceIsFreedom : Act → Prop
  actMeritProceedsFromChristCharity : Act → Prop
  -- Verified `R4_PASTORAL` anchors (`2015, 2028, 2029`)
  anchor2015 : PastoralAnchor
  scripturalAnchor2015 : LiturgicalPrayerAnchor
  anchor2028 : PastoralAnchor
  anchor2029 : PastoralAnchor
  scripturalAnchor2029 : LiturgicalPrayerAnchor
  -- Body doctrine discriminants (unconstrained here; locked in `CanonicalGraceAndJustificationBody`)
  justificationScope : JustificationScopeKind
  supremeDivineWork : DivineWorkRank
  vocationOrder : VocationOrderKind
  habitualModality : GraceModalityKind
  actualModality : GraceModalityKind
  primaryEcclesialSpecies : EcclesialGraceSpecies
  sacramentalEcclesialSpecies : EcclesialGraceSpecies
  charismEcclesialSpecies : EcclesialGraceSpecies
  epistemicKnowledgeMode : GraceKnowledgeMode
  meritRightMode : MeritRightKind
  -- Body doctrine `Prop` assertions (`1987..2016`)
  conversionIsFirstSpiritWork : Prop
  remissionIncludesSanctification : Prop
  meritedByPassionConferredInBaptism : Prop
  conformsToRighteousnessAimsGloryEternalLife : Prop
  greatestWorkOfDivineLove : Prop
  surpassesAngelsInMercy : Prop
  spiritBirthsInnerManWholeBeingSanctified : Prop
  graceEntersTrinitarianIntimacyAndBuildsChurch : Prop
  supernaturalVocationSurpassesCreatedPower : Prop
  sanctifyingGraceInfusedHealsAndSanctifies : Prop
  habitualIsPermanentDisposition : Prop
  servesCommonGood : GraceKind → Prop
  epistemicClaimCertain : EpistemicGraceAccess → Prop
  generalMeritRelativeToEqualityJustice : Prop
  unboundedAscentIn2015 : Prop
  meritsTemporalGoodsByDivineWisdom : Prop
  -- Lossless `BlindB` boolean flags (unconstrained here; locked in `Body`)
  blindBPneumatic : FormalCCC.BlindB.Pillar3.GraceAndJustification.PneumaticJustification
  blindBTheosis : FormalCCC.BlindB.Pillar3.GraceAndJustification.PaschalTheosis
  blindBHealing : FormalCCC.BlindB.Pillar3.GraceAndJustification.JustificationHealing
  blindBRighteousness : FormalCCC.BlindB.Pillar3.GraceAndJustification.RighteousnessInfusion
  blindBCauses : FormalCCC.BlindB.Pillar3.GraceAndJustification.JustificationCauses
  blindBWholeBeing : FormalCCC.BlindB.Pillar3.GraceAndJustification.WholeBeingSanctification
  blindBTrinitarianGrace : FormalCCC.BlindB.Pillar3.GraceAndJustification.TrinitarianGrace
  blindBPrevenientConsequent : FormalCCC.BlindB.Pillar3.GraceAndJustification.PrevenientAndConsequentGrace
  blindBGraceOfState : FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceOfState
  blindBGeneralMerit : FormalCCC.BlindB.Pillar3.GraceAndJustification.GeneralMeritNotion
  blindBMeritAttribution : FormalCCC.BlindB.Pillar3.GraceAndJustification.MeritAttributionOrder
  blindBFilialMerit : FormalCCC.BlindB.Pillar3.GraceAndJustification.FilialGratuitousMerit
  blindBInitialVsSubsequent : FormalCCC.BlindB.Pillar3.GraceAndJustification.InitialVsSubsequentMerit
  blindBUniversalHoliness : FormalCCC.BlindB.Pillar3.GraceAndJustification.UniversalHolinessCall
  blindBMysticalUnion : FormalCCC.BlindB.Pillar3.GraceAndJustification.MysticalUnionOrder
  blindBFinalPerseverance : FormalCCC.BlindB.Pillar3.GraceAndJustification.FinalPerseveranceHope
  blindBAffirmsAssentOfFaith : Bool
  blindBAffirmsCharityCooperation : Bool
  blindBAffirmsSpiritPrecedes : Bool
  blindBAffirmsCanReject : Bool
  blindBAffirmsUnableSelfMove : Bool
  -- Unconstrained `B58` extension predicates (NOT locked in `Body`; reached via `IP-2220 .. IP-2226`)
  justificationSharesTwofoldConversionAnalogy : Prop
  supremeWorkOfDivineMercy : Prop
  graceAnswersAndPerfectsFreedom : Prop
  sanctifyingGraceMakesPleasingToGod : Prop
  perfectionHasNoUpperLimit : Prop
  mt1624SelfDenialDiscipleship : Prop
  meritsNecessaryTemporalGoods : Prop

/-! ## Section 3: Frozen Canonical Body (`CCC 1987..2016`) -/

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Frozen canonical Body specification for `P3_14_GraceAndJustification`.
None of the seven `B58` extension predicates are constrained here; every
`IP-2220 .. IP-2226` premise remains strictly non-redundant.
-/
structure CanonicalGraceAndJustificationBody
    (M : CanonicalGraceAndJustificationModel) : Prop where
  -- Kernel singleton canonicality
  kernelOrderCanonical : M.justificationOrder.isCanonical = true
  graceGratuitous : M.grace.gratuitouslyGiven = true
  lifeActive : M.life.isActive = true
  cooperationInitiative : M.cooperation.precedingDivineInitiative = true
  cooperationMeritOrder : M.cooperation.meritOrderEstablished = true
  freedomConsent : M.freedom.freeConsent = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  virtueCanonical : M.virtueHabit.isCanonical = true
  -- Verified `R4_PASTORAL` anchor bindings
  anchor2015Id : M.anchor2015.node.cccId = 2015
  anchor2028Id : M.anchor2028.node.cccId = 2028
  anchor2029Id : M.anchor2029.node.cccId = 2029
  scripturalAnchor2029Id : M.scripturalAnchor2029.anchor.node.cccId = 2029
  scripturalAnchor2029Open : M.scripturalAnchor2029.disposesToOpenReception = true
  -- Non-degenerate subject domain exemplars
  distinctPersons : M.exemplarJustified ≠ M.exemplarUnjustified
  exemplarJustifiedHolds : M.personIsJustified M.exemplarJustified
  exemplarUnjustifiedHolds : ¬ M.personIsJustified M.exemplarUnjustified
  exemplarMovedBySpirit : M.personMovedBySpirit M.exemplarJustified
  exemplarBaptized : M.personIsBaptized M.exemplarJustified
  exemplarHasGrace : M.personHasSanctifyingGrace M.exemplarJustified
  exemplarFaith : M.personHasFaithInChrist M.exemplarJustified
  exemplarAdopted : M.personIsAdoptedChild M.exemplarJustified
  exemplarCharity : M.personHasIndwellingCharity M.exemplarJustified
  exemplarReceivesHabitual : M.personReceivesGrace .sanctifyingHabitual M.exemplarJustified
  exemplarReceivesActual : M.personReceivesGrace .actualIntervention M.exemplarJustified
  exemplarPredestined : M.personAtPhase .foreknownPredestined M.exemplarJustified
  exemplarWalksCross : M.personWalksWayOfCross M.exemplarJustified
  exemplarNotExtraordinary : ¬ M.personGrantedExtraordinarySigns M.exemplarJustified
  -- Discriminant invariants (blocking six major doctrinal errors)
  scopeRemissionAndRenewal : M.justificationScope = .remissionAndInteriorRenewal
  supremeWorkMercy : M.supremeDivineWork = .sinnerJustificationMercy
  vocationSupernatural : M.vocationOrder = .supernaturalDivineGift
  habitualModalityEq : M.habitualModality = .habitualSanctifying
  actualModalityEq : M.actualModality = .actualIntervention
  primarySpeciesEq : M.primaryEcclesialSpecies = .sanctifyingCore
  sacramentalSpeciesEq : M.sacramentalEcclesialSpecies = .sacramentalProper
  charismSpeciesEq : M.charismEcclesialSpecies = .charismSpecial
  epistemicModeFaith : M.epistemicKnowledgeMode = .faithAndTrustfulPoverty
  meritRightGratuitous : M.meritRightMode = .noStrictRightGratuitous
  -- Paragraph-indexed body constraints (`1987..2016`)
  spiritJustifiesClearsSin :
    ∀ p, M.personIsJustified p →
      M.personMovedBySpirit p ∧ M.personHasFaithInChrist p ∧ M.personIsBaptized p
  deadToSinAliveInChrist :
    ∀ p, M.personIsJustified p → M.personConversionPolarity p = .turnedTowardGodAwayFromSin
  sharesPaschalMysteryAndDivineNature :
    ∀ p, M.personMovedBySpirit p → M.personIsBaptized p → M.personIsAdoptedChild p
  conversionIsFirstSpiritWorkHolds : M.conversionIsFirstSpiritWork
  remissionIncludesSanctificationHolds : M.remissionIncludesSanctification
  justificationReconcilesHealsAndFrees :
    ∀ p, M.personIsJustified p →
      M.personConversionPolarity p = .turnedTowardGodAwayFromSin ∧ M.personMovedBySpirit p
  righteousnessInfusesTheologicalVirtues :
    ∀ p, M.personIsJustified p → M.personHasIndwellingCharity p ∧ M.personHasFaithInChrist p
  meritedByPassionConferredInBaptismHolds : M.meritedByPassionConferredInBaptism
  conformsToRighteousnessAimsGloryEternalLifeHolds : M.conformsToRighteousnessAimsGloryEternalLife
  cooperationNotInactiveCanReject :
    ∀ p, M.personMovedBySpirit p → ¬ M.personIsPassiveAutomaton p ∧ M.personCanRejectGrace p
  cannotMoveTowardJusticeWithoutGrace :
    ∀ p, M.personIsJustified p → M.personMovedBySpirit p
  greatestWorkOfDivineLoveHolds : M.greatestWorkOfDivineLove
  surpassesAngelsInMercyHolds : M.surpassesAngelsInMercy
  spiritBirthsInnerManWholeBeingSanctifiedHolds : M.spiritBirthsInnerManWholeBeingSanctified
  graceIsFreeUndeservedHelpToAdoption :
    ∀ p, M.personReceivesGrace .sanctifyingHabitual p → M.personIsAdoptedChild p
  graceEntersTrinitarianIntimacyAndBuildsChurchHolds : M.graceEntersTrinitarianIntimacyAndBuildsChurch
  supernaturalVocationSurpassesCreatedPowerHolds : M.supernaturalVocationSurpassesCreatedPower
  sanctifyingGraceInfusedHealsAndSanctifiesHolds : M.sanctifyingGraceInfusedHealsAndSanctifies
  habitualIsPermanentDispositionHolds : M.habitualIsPermanentDisposition
  habitualDistinctFromActualGrace :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceKind.isPermanentDisposition .sanctifyingHabitual = true ∧
    FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceKind.isPermanentDisposition .actualIntervention = false
  charismsServeCommonGood : M.servesCommonGood .charismSpecial
  gracesOfStateServeCommonGood : M.servesCommonGood .graceOfState
  epistemicAccessOnlyByFaith :
    M.epistemicClaimCertain .byFaithAlone ∧
    ¬ M.epistemicClaimCertain .bySubjectiveFeeling ∧
    ¬ M.epistemicClaimCertain .byAccumulatedWorks
  fruitsOfferGuaranteeOfWorkingGrace :
    ∀ p, M.personIsJustified p → M.personFruitsGiveEncouragingSign p
  generalMeritRelativeToEqualityJusticeHolds : M.generalMeritRelativeToEqualityJustice
  noStrictHumanClaimOverGod :
    ∀ p, M.personClaimBeforeGod p ≠ .strictCommutativeEquality
  meritDueFirstToGraceSecondToCollaboration :
    ∀ a, M.actMeritPrimarySourceIsGrace a ∧ M.actMeritSecondarySourceIsFreedom a
  adoptionGrantsTrueMeritGratuitousJustice :
    ∀ p, M.personIsAdoptedChild p → M.personClaimBeforeGod p = .gratuitousFilialRight
  cannotMeritInitialGrace :
    ∀ (t : MeritTarget), t = .initialConversionGrace →
      FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace t = false
  canMeritSubsequentGracesAndEternalLife :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .sanctificationAndGraceIncrease = true ∧
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .attainmentOfEternalLife = true ∧
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .fittingTemporalGoods = true
  meritsTemporalGoodsByDivineWisdomHolds : M.meritsTemporalGoodsByDivineWisdom
  charityOfChristIsSourceOfAllMerit :
    ∀ a, M.actMeritProceedsFromChristCharity a
  predestinedCalls :
    ∀ p, M.personAtPhase .foreknownPredestined p → M.personAtPhase .called p
  calledJustifies :
    ∀ p, M.personAtPhase .called p → M.personAtPhase .justified p
  justifiedGlorifies :
    ∀ p, M.personAtPhase .justified p → M.personAtPhase .glorified p
  universalCallToHoliness : ∀ p, M.personCalledToHoliness p
  universalCallToIntimateUnionNotExtraordinarySigns :
    (∀ p, M.personCalledToIntimateUnion p) ∧
    (∃ p, M.personCalledToIntimateUnion p ∧ ¬ M.personGrantedExtraordinarySigns p)
  holinessPassesThroughCross : ∀ p, M.personIsJustified p → M.personWalksWayOfCross p
  unboundedAscentIn2015Holds : M.unboundedAscentIn2015
  justifiedHopeFinalPerseverance : ∀ p, M.personIsJustified p → M.personHopesFinalPerseverance p
  -- Canonicality of `BlindB` boolean sub-records
  blindBPneumaticCanonical : M.blindBPneumatic.isCanonical = true
  blindBTheosisCanonical : M.blindBTheosis.isCanonical = true
  blindBHealingCanonical : M.blindBHealing.isCanonical = true
  blindBRighteousnessCanonical : M.blindBRighteousness.isCanonical = true
  blindBCausesCanonical : M.blindBCauses.isCanonical = true
  blindBWholeBeingCanonical : M.blindBWholeBeing.isCanonical = true
  blindBTrinitarianGraceCanonical : M.blindBTrinitarianGrace.isCanonical = true
  blindBPrevenientConsequentCanonical : M.blindBPrevenientConsequent.isCanonical = true
  blindBGraceOfStateCanonical : M.blindBGraceOfState.isCanonical = true
  blindBGeneralMeritCanonical : M.blindBGeneralMerit.isCanonical = true
  blindBMeritAttributionCanonical : M.blindBMeritAttribution.isCanonical = true
  blindBFilialMeritCanonical : M.blindBFilialMerit.isCanonical = true
  blindBInitialVsSubsequentCanonical : M.blindBInitialVsSubsequent.isCanonical = true
  blindBUniversalHolinessCanonical : M.blindBUniversalHoliness.isCanonical = true
  blindBMysticalUnionCanonical : M.blindBMysticalUnion.isCanonical = true
  blindBFinalPerseveranceCanonical : M.blindBFinalPerseverance.isCanonical = true
  blindBCoopFlagsTrue :
    M.blindBAffirmsAssentOfFaith = true ∧
    M.blindBAffirmsCharityCooperation = true ∧
    M.blindBAffirmsSpiritPrecedes = true ∧
    M.blindBAffirmsCanReject = true ∧
    M.blindBAffirmsUnableSelfMove = true

/-! ## Section 4: Adjudicated Doctrinal Synthesis Theorems -/

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
Delegates to `Kernel.justification_blocks_pelagianism_and_semipelagianism` and
`Kernel.merit_requires_preceding_grace_and_free_consent`.
-/
theorem adjudicated_blocks_pelagianism_and_semipelagianism
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M) :
    M.justificationOrder.firstGraceStrictlyUnmerited = true ∧
    M.justificationOrder.precedingGraceInitiatesConversion = true ∧
    M.justificationOrder.noStrictClaimOverGod = true ∧
    M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = true ∧
    M.justificationOrder.cooperation.precedingDivineInitiative = true ∧
    M.justificationOrder.cooperation.freedom.freeConsent = true := by
  have hb := justification_blocks_pelagianism_and_semipelagianism M.justificationOrder hBody.kernelOrderCanonical
  have hm := merit_requires_preceding_grace_and_free_consent M.justificationOrder hBody.kernelOrderCanonical
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hm.1, hm.2.2⟩

/--
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
Simultaneously excludes forensic-only imputation, naturalism, habitual/actual
collapse, infallible feeling certainty, strict debt claim, and cosmic reduction.
-/
theorem adjudicated_blocks_six_doctrinal_errors
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M) :
    M.justificationScope ≠ .forensicOnlyImputation ∧
    M.vocationOrder ≠ .purelyNaturalCapacity ∧
    M.habitualModality ≠ M.actualModality ∧
    M.epistemicKnowledgeMode ≠ .infallibleFeelingCertainty ∧
    M.meritRightMode ≠ .strictDebtClaim ∧
    M.supremeDivineWork ≠ .cosmosCreation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBody.scopeRemissionAndRenewal]; intro h; cases h
  · rw [hBody.vocationSupernatural]; intro h; cases h
  · rw [hBody.habitualModalityEq, hBody.actualModalityEq]; intro h; cases h
  · rw [hBody.epistemicModeFaith]; intro h; cases h
  · rw [hBody.meritRightGratuitous]; intro h; cases h
  · rw [hBody.supremeWorkMercy]; intro h; cases h

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
Full profile of any justified subject, preserving free capacity to reject grace.
-/
theorem adjudicated_justified_subject_full_profile
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M)
    (p : M.Person) (hj : M.personIsJustified p) :
    M.personMovedBySpirit p ∧
    M.personHasFaithInChrist p ∧
    M.personIsBaptized p ∧
    M.personConversionPolarity p = .turnedTowardGodAwayFromSin ∧
    M.personIsAdoptedChild p ∧
    M.personHasIndwellingCharity p ∧
    ¬ M.personIsPassiveAutomaton p ∧
    M.personCanRejectGrace p := by
  have h1 := hBody.spiritJustifiesClearsSin p hj
  have h2 := hBody.justificationReconcilesHealsAndFrees p hj
  have h3 := hBody.sharesPaschalMysteryAndDivineNature p h1.1 h1.2.2
  have h4 := hBody.righteousnessInfusesTheologicalVirtues p hj
  have h5 := hBody.cooperationNotInactiveCanReject p h1.1
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h3, h4.1, h5.1, h5.2⟩

/--
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
Asymmetric merit order, gratuitous filial right, and Creator-creature distinction.
-/
theorem adjudicated_merit_asymmetry_and_filial_right
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M)
    (p : M.Person) (a : M.Act) (hadopt : M.personIsAdoptedChild p) :
    DomainSubject.divine M.creator ≠ DomainSubject.creature M.creature ∧
    M.personClaimBeforeGod p ≠ .strictCommutativeEquality ∧
    M.personClaimBeforeGod p = .gratuitousFilialRight ∧
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .initialConversionGrace = false ∧
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .attainmentOfEternalLife = true ∧
    M.actMeritPrimarySourceIsGrace a ∧
    M.actMeritSecondarySourceIsFreedom a ∧
    M.actMeritProceedsFromChristCharity a :=
  ⟨creator_ne_creature M.creator M.creature,
   hBody.noStrictHumanClaimOverGod p,
   hBody.adoptionGrantsTrueMeritGratuitousJustice p hadopt,
   hBody.cannotMeritInitialGrace .initialConversionGrace rfl,
   hBody.canMeritSubsequentGracesAndEternalLife.2.1,
   (hBody.meritDueFirstToGraceSecondToCollaboration a).1,
   (hBody.meritDueFirstToGraceSecondToCollaboration a).2,
   hBody.charityOfChristIsSourceOfAllMerit a⟩

/--
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
Transitive progression through the Pauline salvific sequence.
-/
theorem adjudicated_golden_chain_reaches_glory
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M)
    (p : M.Person) (hp : M.personAtPhase .foreknownPredestined p) :
    M.personAtPhase .called p ∧
    M.personAtPhase .justified p ∧
    M.personAtPhase .glorified p := by
  have hc := hBody.predestinedCalls p hp
  have hj := hBody.calledJustifies p hc
  have hg := hBody.justifiedGlorifies p hj
  exact ⟨hc, hj, hg⟩

/--
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
Epistemic humility theorem excluding certainty from feelings or counted works.
-/
theorem adjudicated_epistemic_humility
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M)
    (p : M.Person) (hj : M.personIsJustified p) :
    M.epistemicClaimCertain .byFaithAlone ∧
    ¬ M.epistemicClaimCertain .bySubjectiveFeeling ∧
    ¬ M.epistemicClaimCertain .byAccumulatedWorks ∧
    M.personFruitsGiveEncouragingSign p :=
  ⟨hBody.epistemicAccessOnlyByFaith.1,
   hBody.epistemicAccessOnlyByFaith.2.1,
   hBody.epistemicAccessOnlyByFaith.2.2,
   hBody.fruitsOfferGuaranteeOfWorkingGrace p hj⟩

/--
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Universal holiness without extraordinary signs, cross-bearing path, and hope of perseverance.
-/
theorem adjudicated_universal_holiness_and_cross
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M)
    (p : M.Person) (hj : M.personIsJustified p) :
    (∀ q, M.personCalledToHoliness q) ∧
    (∃ q, M.personCalledToIntimateUnion q ∧ ¬ M.personGrantedExtraordinarySigns q) ∧
    M.anchor2015.node.cccId = 2015 ∧
    M.personWalksWayOfCross p ∧
    M.personHopesFinalPerseverance p :=
  ⟨hBody.universalCallToHoliness,
   hBody.universalCallToIntimateUnionNotExtraordinarySigns.2,
   hBody.anchor2015Id,
   hBody.holinessPassesThroughCross p hj,
   hBody.justifiedHopeFinalPerseverance p hj⟩

/-! ## Section 5: Frozen *In Brief* Block `B58` Signatures & Entailments (`CCC 2017..2029`) -/

/-- @provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY -/
structure InBrief2017 (M : CanonicalGraceAndJustificationModel) : Prop where
  spiritConfersRighteousness : M.personMovedBySpirit M.exemplarJustified
  faithAndBaptismUnited :
    M.personHasFaithInChrist M.exemplarJustified ∧ M.personIsBaptized M.exemplarJustified
  adoptedSharerInLife : M.personIsAdoptedChild M.exemplarJustified

/-- @provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY -/
structure InBrief2018_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  movedBySpirit : M.personMovedBySpirit M.exemplarJustified
  turnsTowardGodAwayFromSin :
    M.personConversionPolarity M.exemplarJustified = .turnedTowardGodAwayFromSin

/-- @provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY -/
structure InBrief2018_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2018_Core M
  twofoldConversionAnalogy : M.justificationSharesTwofoldConversionAnalogy

/-- @provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY -/
structure InBrief2019 (M : CanonicalGraceAndJustificationModel) : Prop where
  remissionAndSanctification : M.remissionIncludesSanctification
  innerManRenewed : M.spiritBirthsInnerManWholeBeingSanctified

/-- @provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY -/
structure InBrief2020_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  meritedByPassionAndBaptism : M.meritedByPassionConferredInBaptism
  aimsAtGloryAndEternalLife : M.conformsToRighteousnessAimsGloryEternalLife

/-- @provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY -/
structure InBrief2020_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2020_Core M
  supremeWorkOfMercy : M.supremeWorkOfDivineMercy

/-- @provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY -/
structure InBrief2021 (M : CanonicalGraceAndJustificationModel) : Prop where
  adoptedByGrace : M.personIsAdoptedChild M.exemplarJustified
  entersTrinitarianIntimacy : M.graceEntersTrinitarianIntimacyAndBuildsChurch

/-- @provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY -/
structure InBrief2022_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  precedingGraceInitiates : M.justificationOrder.precedingGraceInitiatesConversion = true
  freeConsent : M.justificationOrder.cooperation.freedom.freeConsent = true
  cooperatesWithoutPelagianism :
    M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = true

/-- @provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY -/
structure InBrief2022_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2022_Core M
  gracePerfectsFreedom : M.graceAnswersAndPerfectsFreedom

/-- @provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY -/
structure InBrief2023 (M : CanonicalGraceAndJustificationModel) : Prop where
  infusedHealsSanctifies : M.sanctifyingGraceInfusedHealsAndSanctifies
  gratuitouslyGiven : M.justificationOrder.cooperation.grace.gratuitouslyGiven = true

/-- @provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY -/
structure InBrief2024_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  charismsServeCommonGood : M.servesCommonGood .charismSpecial
  habitualPermanent :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceKind.isPermanentDisposition .sanctifyingHabitual = true
  actualDistinct :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceKind.isPermanentDisposition .actualIntervention = false

/-- @provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY -/
structure InBrief2024_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2024_Core M
  pleasingToGod : M.sanctifyingGraceMakesPleasingToGod

/-- @provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY -/
structure InBrief2025 (M : CanonicalGraceAndJustificationModel) : Prop where
  primarySourceIsGrace : M.actMeritPrimarySourceIsGrace M.exemplarAct
  secondarySourceIsFreedom : M.actMeritSecondarySourceIsFreedom M.exemplarAct
  noStrictClaim : M.justificationOrder.noStrictClaimOverGod = true

/-- @provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY -/
structure InBrief2026 (M : CanonicalGraceAndJustificationModel) : Prop where
  gratuitousFilialRight : M.personClaimBeforeGod M.exemplarJustified = .gratuitousFilialRight
  charityIsSource : M.actMeritProceedsFromChristCharity M.exemplarAct

/-- @provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY -/
structure InBrief2027_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  initialUnmeritable :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .initialConversionGrace = false
  sanctificationMeritable :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .sanctificationAndGraceIncrease = true
  eternalLifeMeritable :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.MeritTarget.meritableAfterInitialGrace .attainmentOfEternalLife = true
  wisdomTemporalGoods : M.meritsTemporalGoodsByDivineWisdom

/-- @provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY -/
structure InBrief2027_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2027_Core M
  necessaryTemporalGoods : M.meritsNecessaryTemporalGoods

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
structure InBrief2028_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  anchorId : M.anchor2028.node.cccId = 2028
  inBlockB58 : 2028 ∈ inBriefBlock_58.inBriefIds
  allCalledToHoliness : ∀ p, M.personCalledToHoliness p

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
structure InBrief2028_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2028_Core M
  limitlessPerfection : M.perfectionHasNoUpperLimit

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
structure InBrief2029_Core (M : CanonicalGraceAndJustificationModel) : Prop where
  anchorId : M.anchor2029.node.cccId = 2029
  scripturalOpen : M.scripturalAnchor2029.disposesToOpenReception = true
  inBlockB58 : 2029 ∈ inBriefBlock_58.inBriefIds
  walksWayOfCross : M.personWalksWayOfCross M.exemplarJustified

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
structure InBrief2029_Full (M : CanonicalGraceAndJustificationModel) : Prop where
  core : InBrief2029_Core M
  mt1624Discipleship : M.mt1624SelfDenialDiscipleship

/-- Complete *In Brief* block `B58` predicate bundle (`CCC 2017..2029`). -/
structure GraceAndJustificationInBriefPredicates (M : CanonicalGraceAndJustificationModel) : Prop where
  ib2017 : InBrief2017 M
  ib2018 : InBrief2018_Full M
  ib2019 : InBrief2019 M
  ib2020 : InBrief2020_Full M
  ib2021 : InBrief2021 M
  ib2022 : InBrief2022_Full M
  ib2023 : InBrief2023 M
  ib2024 : InBrief2024_Full M
  ib2025 : InBrief2025 M
  ib2026 : InBrief2026 M
  ib2027 : InBrief2027_Full M
  ib2028 : InBrief2028_Full M
  ib2029 : InBrief2029_Full M

-- Direct entailments (zero extra bridges)

/-- @provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2017
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2017 M := by
  have h := adjudicated_justified_subject_full_profile M hBody M.exemplarJustified hBody.exemplarJustifiedHolds
  exact ⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2.2.1⟩

/-- @provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2018_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2018_Core M := by
  have h := hBody.justificationReconcilesHealsAndFrees M.exemplarJustified hBody.exemplarJustifiedHolds
  exact ⟨h.2, h.1⟩

/-- @provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2019
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2019 M :=
  ⟨hBody.remissionIncludesSanctificationHolds, hBody.spiritBirthsInnerManWholeBeingSanctifiedHolds⟩

/-- @provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2020_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2020_Core M :=
  ⟨hBody.meritedByPassionConferredInBaptismHolds,
   hBody.conformsToRighteousnessAimsGloryEternalLifeHolds⟩

/-- @provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2021
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2021 M :=
  ⟨hBody.graceIsFreeUndeservedHelpToAdoption M.exemplarJustified hBody.exemplarReceivesHabitual,
   hBody.graceEntersTrinitarianIntimacyAndBuildsChurchHolds⟩

/-- @provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2022_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2022_Core M := by
  have h := adjudicated_blocks_pelagianism_and_semipelagianism M hBody
  exact ⟨h.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

/-- @provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2023
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2023 M :=
  ⟨hBody.sanctifyingGraceInfusedHealsAndSanctifiesHolds,
   (merit_requires_preceding_grace_and_free_consent M.justificationOrder hBody.kernelOrderCanonical).2.1⟩

/-- @provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2024_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2024_Core M :=
  ⟨hBody.charismsServeCommonGood,
   hBody.habitualDistinctFromActualGrace.1,
   hBody.habitualDistinctFromActualGrace.2⟩

/-- @provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2025
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2025 M :=
  ⟨(hBody.meritDueFirstToGraceSecondToCollaboration M.exemplarAct).1,
   (hBody.meritDueFirstToGraceSecondToCollaboration M.exemplarAct).2,
   (adjudicated_blocks_pelagianism_and_semipelagianism M hBody).2.2.1⟩

/-- @provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2026
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2026 M :=
  ⟨hBody.adoptionGrantsTrueMeritGratuitousJustice M.exemplarJustified hBody.exemplarAdopted,
   hBody.charityOfChristIsSourceOfAllMerit M.exemplarAct⟩

/-- @provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY -/
theorem body_directly_entails_inBrief2027_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2027_Core M :=
  ⟨hBody.cannotMeritInitialGrace .initialConversionGrace rfl,
   hBody.canMeritSubsequentGracesAndEternalLife.1,
   hBody.canMeritSubsequentGracesAndEternalLife.2.1,
   hBody.meritsTemporalGoodsByDivineWisdomHolds⟩

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
theorem body_directly_entails_inBrief2028_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2028_Core M :=
  ⟨hBody.anchor2028Id, by decide, hBody.universalCallToHoliness⟩

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
theorem body_directly_entails_inBrief2029_core
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M) :
    InBrief2029_Core M :=
  ⟨hBody.anchor2029Id, hBody.scripturalAnchor2029Open, by decide,
   hBody.holinessPassesThroughCross M.exemplarJustified hBody.exemplarJustifiedHolds⟩

-- Bridged entailments (consuming explicit `IP-2220 .. IP-2226` hypotheses)

/-- @provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2018
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2220 : IP2220_ConversionTwofoldAnalogyBridge
      (M.personConversionPolarity M.exemplarJustified = .turnedTowardGodAwayFromSin)
      M.conversionIsFirstSpiritWork
      M.justificationSharesTwofoldConversionAnalogy) :
    InBrief2018_Full M := by
  have hc := body_directly_entails_inBrief2018_core M hBody
  exact ⟨hc, ip2220.equateTwofoldMovementOfConversionAndJustification
    hc.turnsTowardGodAwayFromSin hBody.conversionIsFirstSpiritWorkHolds⟩

/-- @provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2020
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2221 : IP2221_LoveManifestAsMercyBridge
      M.greatestWorkOfDivineLove
      M.surpassesAngelsInMercy
      M.supremeWorkOfDivineMercy) :
    InBrief2020_Full M :=
  ⟨body_directly_entails_inBrief2020_core M hBody,
   ip2221.compressLoveAndMercySupremacy
     hBody.greatestWorkOfDivineLoveHolds hBody.surpassesAngelsInMercyHolds⟩

/-- @provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2022
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2222 : IP2222_GracePerfectsFreedomBridge
      (M.justificationOrder.precedingGraceInitiatesConversion = true)
      (M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = true)
      M.graceAnswersAndPerfectsFreedom) :
    InBrief2022_Full M := by
  have hc := body_directly_entails_inBrief2022_core M hBody
  exact ⟨hc, ip2222.cooperatingGracePerfectsFreedom
    hc.precedingGraceInitiates hc.cooperatesWithoutPelagianism⟩

/-- @provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2024
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2223 : IP2223_GratiaGratumFaciensBridge
      M.sanctifyingGraceInfusedHealsAndSanctifies
      M.habitualIsPermanentDisposition
      M.sanctifyingGraceMakesPleasingToGod) :
    InBrief2024_Full M :=
  ⟨body_directly_entails_inBrief2024_core M hBody,
   ip2223.sanctifyingGraceConfersPleasingness
     hBody.sanctifyingGraceInfusedHealsAndSanctifiesHolds hBody.habitualIsPermanentDispositionHolds⟩

/-- @provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2027
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2226 : IP2226_TemporalGoodsWisdomToNecessityBridge
      M.meritsTemporalGoodsByDivineWisdom
      M.meritsNecessaryTemporalGoods) :
    InBrief2027_Full M :=
  ⟨body_directly_entails_inBrief2027_core M hBody,
   ip2226.wisdomOrderedTemporalGoodsIncludeNecessary hBody.meritsTemporalGoodsByDivineWisdomHolds⟩

/-- @provenance ccc_id=2028 span=0..223 register=R4_PASTORAL -/
theorem body_entails_inBrief2028
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2224 : IP2224_NyssaLimitlessPerfectionBridge
      M.anchor2028
      (∀ p, M.personCalledToHoliness p)
      M.unboundedAscentIn2015
      M.perfectionHasNoUpperLimit) :
    InBrief2028_Full M := by
  have hc := body_directly_entails_inBrief2028_core M hBody
  exact ⟨hc, ip2224.nyssaMaximExtendsUniversalHoliness
    hc.anchorId hc.allCalledToHoliness hBody.unboundedAscentIn2015Holds⟩

/-- @provenance ccc_id=2029 span=0..102 register=R4_PASTORAL -/
theorem body_entails_inBrief2029
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2225 : IP2225_CrossWayDiscipleshipBridge
      M.scripturalAnchor2029
      (M.personWalksWayOfCross M.exemplarJustified)
      M.mt1624SelfDenialDiscipleship) :
    InBrief2029_Full M := by
  have hc := body_directly_entails_inBrief2029_core M hBody
  exact ⟨hc, ip2225.crossAscesisFulfilsGospelDiscipleship
    hBody.scripturalAnchor2029Id hc.scripturalOpen hc.walksWayOfCross⟩

/--
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Complete *In Brief* block `B58` entailment consuming all seven cataloged
bridge premises `IP-2220 .. IP-2226`.
-/
theorem body_entails_grace_justification_inBrief
    (M : CanonicalGraceAndJustificationModel) (hBody : CanonicalGraceAndJustificationBody M)
    (ip2220 : IP2220_ConversionTwofoldAnalogyBridge
      (M.personConversionPolarity M.exemplarJustified = .turnedTowardGodAwayFromSin)
      M.conversionIsFirstSpiritWork
      M.justificationSharesTwofoldConversionAnalogy)
    (ip2221 : IP2221_LoveManifestAsMercyBridge
      M.greatestWorkOfDivineLove
      M.surpassesAngelsInMercy
      M.supremeWorkOfDivineMercy)
    (ip2222 : IP2222_GracePerfectsFreedomBridge
      (M.justificationOrder.precedingGraceInitiatesConversion = true)
      (M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = true)
      M.graceAnswersAndPerfectsFreedom)
    (ip2223 : IP2223_GratiaGratumFaciensBridge
      M.sanctifyingGraceInfusedHealsAndSanctifies
      M.habitualIsPermanentDisposition
      M.sanctifyingGraceMakesPleasingToGod)
    (ip2224 : IP2224_NyssaLimitlessPerfectionBridge
      M.anchor2028
      (∀ p, M.personCalledToHoliness p)
      M.unboundedAscentIn2015
      M.perfectionHasNoUpperLimit)
    (ip2225 : IP2225_CrossWayDiscipleshipBridge
      M.scripturalAnchor2029
      (M.personWalksWayOfCross M.exemplarJustified)
      M.mt1624SelfDenialDiscipleship)
    (ip2226 : IP2226_TemporalGoodsWisdomToNecessityBridge
      M.meritsTemporalGoodsByDivineWisdom
      M.meritsNecessaryTemporalGoods) :
    GraceAndJustificationInBriefPredicates M :=
  ⟨body_directly_entails_inBrief2017 M hBody,
   body_entails_inBrief2018 M hBody ip2220,
   body_directly_entails_inBrief2019 M hBody,
   body_entails_inBrief2020 M hBody ip2221,
   body_directly_entails_inBrief2021 M hBody,
   body_entails_inBrief2022 M hBody ip2222,
   body_directly_entails_inBrief2023 M hBody,
   body_entails_inBrief2024 M hBody ip2223,
   body_directly_entails_inBrief2025 M hBody,
   body_directly_entails_inBrief2026 M hBody,
   body_entails_inBrief2027 M hBody ip2226,
   body_entails_inBrief2028 M hBody ip2224,
   body_entails_inBrief2029 M hBody ip2225⟩

/-! ## Section 6: Lossless Projections into `BlindA` and `BlindB` -/

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Lossless projection from the adjudicated canonical model and body into
`FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceJustificationTheory`.
-/
def canonical_to_blindA_theory
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M) :
    FormalCCC.BlindA.Pillar3.GraceAndJustification.GraceJustificationTheory :=
  { kernelOrder := M.justificationOrder
    kernelOrderCanonical := hBody.kernelOrderCanonical
    Person := M.Person
    Act := M.Act
    exemplarJustified := M.exemplarJustified
    exemplarUnjustified := M.exemplarUnjustified
    distinctPersons := hBody.distinctPersons
    isJustified := M.personIsJustified
    isBaptized := M.personIsBaptized
    hasFaithInChrist := M.personHasFaithInChrist
    receivesGrace := M.personReceivesGrace
    conversionPolarity := M.personConversionPolarity
    movedBySpirit := M.personMovedBySpirit
    canRejectGrace := M.personCanRejectGrace
    isPassiveAutomaton := M.personIsPassiveAutomaton
    isAdoptedChild := M.personIsAdoptedChild
    hasIndwellingCharity := M.personHasIndwellingCharity
    servesCommonGood := M.servesCommonGood
    atPhase := M.personAtPhase
    calledToHoliness := M.personCalledToHoliness
    calledToIntimateUnion := M.personCalledToIntimateUnion
    grantedExtraordinarySigns := M.personGrantedExtraordinarySigns
    walksWayOfCross := M.personWalksWayOfCross
    hopesFinalPerseverance := M.personHopesFinalPerseverance
    claimBeforeGod := M.personClaimBeforeGod
    meritPrimarySourceIsGrace := M.actMeritPrimarySourceIsGrace
    meritSecondarySourceIsFreedom := M.actMeritSecondarySourceIsFreedom
    meritProceedsFromChristCharity := M.actMeritProceedsFromChristCharity
    epistemicClaimCertain := M.epistemicClaimCertain
    fruitsGiveEncouragingSign := M.personFruitsGiveEncouragingSign
    crossAnchor2015 := M.anchor2015
    crossAnchor2015Id := hBody.anchor2015Id
    exemplarJustifiedHolds := hBody.exemplarJustifiedHolds
    exemplarUnjustifiedHolds := hBody.exemplarUnjustifiedHolds
    exemplarMovedBySpirit := hBody.exemplarMovedBySpirit
    exemplarBaptized := hBody.exemplarBaptized
    exemplarFaith := hBody.exemplarFaith
    exemplarAdopted := hBody.exemplarAdopted
    exemplarCharity := hBody.exemplarCharity
    exemplarReceivesHabitual := hBody.exemplarReceivesHabitual
    exemplarReceivesActual := hBody.exemplarReceivesActual
    exemplarPredestined := hBody.exemplarPredestined
    exemplarWalksCross := hBody.exemplarWalksCross
    exemplarNotExtraordinary := hBody.exemplarNotExtraordinary
    spiritJustifiesClearsSin := hBody.spiritJustifiesClearsSin
    deadToSinAliveInChrist := hBody.deadToSinAliveInChrist
    sharesPaschalMysteryAndDivineNature := hBody.sharesPaschalMysteryAndDivineNature
    remissionIncludesSanctificationAndRenewal := M.remissionIncludesSanctification
    remissionIncludesSanctificationHolds := hBody.remissionIncludesSanctificationHolds
    justificationReconcilesHealsAndFrees := hBody.justificationReconcilesHealsAndFrees
    righteousnessInfusesTheologicalVirtues := hBody.righteousnessInfusesTheologicalVirtues
    meritedByPassionConferredInBaptism := M.meritedByPassionConferredInBaptism
    meritedByPassionConferredInBaptismHolds := hBody.meritedByPassionConferredInBaptismHolds
    justificationConformsAndAimsAtGloryAndEternalLife := M.conformsToRighteousnessAimsGloryEternalLife
    justificationConformsAndAimsAtGloryAndEternalLifeHolds :=
      hBody.conformsToRighteousnessAimsGloryEternalLifeHolds
    cooperationNotInactiveCanReject := hBody.cooperationNotInactiveCanReject
    cannotMoveTowardJusticeWithoutGrace := hBody.cannotMoveTowardJusticeWithoutGrace
    justificationGreatestWorkOfDivineLove := M.greatestWorkOfDivineLove
    justificationGreatestWorkOfDivineLoveHolds := hBody.greatestWorkOfDivineLoveHolds
    spiritBirthsInnerManWholeBeingSanctified := M.spiritBirthsInnerManWholeBeingSanctified
    spiritBirthsInnerManWholeBeingSanctifiedHolds :=
      hBody.spiritBirthsInnerManWholeBeingSanctifiedHolds
    graceIsFreeUndeservedHelpToAdoption := hBody.graceIsFreeUndeservedHelpToAdoption
    graceEntersTrinitarianIntimacyAndBuildsChurch := M.graceEntersTrinitarianIntimacyAndBuildsChurch
    graceEntersTrinitarianIntimacyAndBuildsChurchHolds :=
      hBody.graceEntersTrinitarianIntimacyAndBuildsChurchHolds
    supernaturalVocationSurpassesCreatedPower := M.supernaturalVocationSurpassesCreatedPower
    supernaturalVocationSurpassesCreatedPowerHolds :=
      hBody.supernaturalVocationSurpassesCreatedPowerHolds
    sanctifyingGraceInfusedHealsAndSanctifies := M.sanctifyingGraceInfusedHealsAndSanctifies
    sanctifyingGraceInfusedHealsAndSanctifiesHolds :=
      hBody.sanctifyingGraceInfusedHealsAndSanctifiesHolds
    habitualDistinctFromActualGrace := hBody.habitualDistinctFromActualGrace
    preparationIsWorkOfPrecedingGrace :=
      (justification_blocks_pelagianism_and_semipelagianism M.justificationOrder hBody.kernelOrderCanonical).2.1
    initiativeElicitsFreeResponseForLonging :=
      (justification_blocks_pelagianism_and_semipelagianism M.justificationOrder hBody.kernelOrderCanonical).2.2.2
    charismsOrientedToSanctifyingGraceAndCommonGood := hBody.charismsServeCommonGood
    gracesOfStateSupportMinistriesAndDuties := hBody.gracesOfStateServeCommonGood
    epistemicAccessOnlyByFaith := hBody.epistemicAccessOnlyByFaith
    fruitsOfferGuaranteeOfWorkingGrace := hBody.fruitsOfferGuaranteeOfWorkingGrace
    generalMeritRelativeToEqualityJustice := M.generalMeritRelativeToEqualityJustice
    generalMeritRelativeToEqualityJusticeHolds := hBody.generalMeritRelativeToEqualityJusticeHolds
    noStrictHumanClaimOverGod := hBody.noStrictHumanClaimOverGod
    meritDueFirstToGraceSecondToCollaboration := hBody.meritDueFirstToGraceSecondToCollaboration
    adoptionGrantsTrueMeritGratuitousJustice := hBody.adoptionGrantsTrueMeritGratuitousJustice
    cannotMeritInitialGrace := hBody.cannotMeritInitialGrace
    canMeritSubsequentGracesAndEternalLife := hBody.canMeritSubsequentGracesAndEternalLife
    charityOfChristIsSourceOfAllMerit := hBody.charityOfChristIsSourceOfAllMerit
    predestinedCalls := hBody.predestinedCalls
    calledJustifies := hBody.calledJustifies
    justifiedGlorifies := hBody.justifiedGlorifies
    universalCallToHolinessAndPerfectionOfCharity := hBody.universalCallToHoliness
    universalCallToIntimateUnionNotExtraordinarySigns :=
      hBody.universalCallToIntimateUnionNotExtraordinarySigns
    holinessPassesThroughCross := hBody.holinessPassesThroughCross
    justifiedHopeFinalPerseverance := hBody.justifiedHopeFinalPerseverance }

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Lossless projection from the adjudicated canonical model and body into
`FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceAndJustificationSystem`.
-/
def canonical_to_blindB_system
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M) :
    FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceAndJustificationSystem :=
  { pneumatic := M.blindBPneumatic
    theosis := M.blindBTheosis
    conversion :=
      { conversionIsFirstSpiritWork := true
        movedByGraceTurnsTowardGod := true
        movedByGraceTurnsAwayFromSin := true
        acceptsForgivenessAndRighteousness := true
        scope := M.justificationScope
        interiorRenewalIncluded := hBody.scopeRemissionAndRenewal
        sanctifiesInteriorPerson := true }
    healing := M.blindBHealing
    righteousness := M.blindBRighteousness
    causes := M.blindBCauses
    cooperation :=
      { order := M.justificationOrder
        assentOfFaithToWord := M.blindBAffirmsAssentOfFaith
        cooperationOfCharityWithSpirit := M.blindBAffirmsCharityCooperation
        spiritPrecedesAndPreservesAssent := M.blindBAffirmsSpiritPrecedes
        humanAbleToRejectInspiration := M.blindBAffirmsCanReject
        unableToSelfMoveToJusticeWithoutGrace := M.blindBAffirmsUnableSelfMove }
    excellency :=
      { mostExcellentWorkOfLove := true
        manifestInChristGrantedBySpirit := true
        surpassesCosmosEndurance := true
        surpassesAngelsInMercy := true
        supremeWork := M.supremeDivineWork
        isSupreme := hBody.supremeWorkMercy }
    wholeBeing := M.blindBWholeBeing
    graceFavor :=
      { gift := M.grace
        justificationComesFromGrace := true
        freeUndeservedHelp := true
        enablesResponseToAdoptiveCall := true
        partakersOfDivineNatureAndEternalLife := true }
    trinitarian := M.blindBTrinitarianGrace
    supernatural :=
      { order := M.vocationOrder
        isSupernatural := hBody.vocationSupernatural
        dependsSolelyOnDivineInitiative := true
        godAloneRevealsAndGivesSelf := true
        surpassesEveryCreatedPower := true }
    sanctifying :=
      { life := M.life
        infusedBySpiritIntoSoul := true
        healsAndSanctifiesSoul := true
        receivedInBaptism := true
        sourceOfSanctification := true
        establishesNewCreationAndReconciliation := true }
    habitualVsActual :=
      { habitualKind := M.habitualModality
        actualKind := M.actualModality
        distinctModalities := by
          rw [hBody.habitualModalityEq, hBody.actualModalityEq]
          intro h; cases h
        habitualIsHabitual := hBody.habitualModalityEq
        actualIsActual := hBody.actualModalityEq
        habitualIsPermanentDisposition := true
        actualIsDivineIntervention := true }
    prevenientConsequent := M.blindBPrevenientConsequent
    freedomResponse :=
      { beatitude := M.beatitudeTeleology
        initiativePrecedesPreparesElicits := true
        freedomGroundedInImagoDei := true
        soulEntersLoveCommunionFreely := true
        graceAnswersAndPerfectsFreedom := true
        longingSatisfiedByGodAlone := true }
    sacramentalCharism :=
      { primarySpecies := M.primaryEcclesialSpecies
        sacramentalSpecies := M.sacramentalEcclesialSpecies
        charismSpecies := M.charismEcclesialSpecies
        speciesPairwiseDistinct := by
          rw [hBody.primarySpeciesEq, hBody.sacramentalSpeciesEq, hBody.charismSpeciesEq]
          exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
        charismsOrientedToSanctifyingGrace := true
        charismsOrderedToCommonGood := true
        charismsServeCharityBuildingChurch := true }
    graceOfState := M.blindBGraceOfState
    epistemicLimit :=
      { knowledgeMode := M.epistemicKnowledgeMode
        knownByFaithNotExperience := hBody.epistemicModeFaith
        cannotConcludeFromFeelingsAlone := true
        cannotConcludeFromWorksAlone := true
        fruitsOfferHopefulSign := true
        trustfulPovertyAttitude := true }
    generalMerit := M.blindBGeneralMerit
    noStrictMerit :=
      { creator := M.creator
        creature := M.creature
        rightKind := M.meritRightMode
        noStrictRight := hBody.meritRightGratuitous
        immeasurableInequality := true
        everythingReceivedFromCreator := true }
    meritAttribution := M.blindBMeritAttribution
    filialMerit := M.blindBFilialMerit
    initialVsSubsequent := M.blindBInitialVsSubsequent
    charityMerit :=
      { virtue := M.virtueHabit
        christsCharityIsSourceOfAllMerit := true
        unionInActiveLoveGivesSupernaturalQuality := true
        saintsAcknowledgeMeritsAsPureGrace := true }
    predestination :=
      { worksForGoodWithLoversOfGod := true
        conformsToImageOfSon := true
        stageProgressionOrdered := ⟨by decide, by decide, by decide, by decide⟩ }
    universalHoliness := M.blindBUniversalHoliness
    mysticalUnion := M.blindBMysticalUnion
    crossWay :=
      { anchor := M.anchor2015
        passesByWayOfCross := true
        requiresRenunciationAndBattle := true
        ascesisLeadsToBeatitudePeace := true
        unboundedProgressFromBeginningToBeginning := true }
    finalPerseverance := M.blindBFinalPerseverance }

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Every canonical adjudicated instance projects to a canonical `BlindB` system.
-/
theorem canonical_to_blindB_isCanonical
    (M : CanonicalGraceAndJustificationModel)
    (hBody : CanonicalGraceAndJustificationBody M) :
    (canonical_to_blindB_system M hBody).isCanonical = true := by
  have hcf := hBody.blindBCoopFlagsTrue
  simp only [FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceAndJustificationSystem.isCanonical,
    canonical_to_blindB_system,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.ConversionJustification.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.JustificationCooperation.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.JustificationExcellency.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceFavorDefinition.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.SupernaturalVocation.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.SanctifyingDeifyingGrace.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.HabitualVsActualGrace.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceAndFreedomResponse.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.SacramentalAndCharismGrace.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.GraceEpistemicLimit.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.NoStrictMeritClaim.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.CharityMeritSource.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.PredestinationChain.isCanonical,
    FormalCCC.BlindB.Pillar3.GraceAndJustification.CrossWayAscesis.isCanonical,
    hBody.blindBPneumaticCanonical,
    hBody.blindBTheosisCanonical,
    hBody.blindBHealingCanonical,
    hBody.blindBRighteousnessCanonical,
    hBody.blindBCausesCanonical,
    hBody.kernelOrderCanonical,
    hBody.blindBWholeBeingCanonical,
    hBody.graceGratuitous,
    hBody.blindBTrinitarianGraceCanonical,
    hBody.lifeActive,
    hBody.blindBPrevenientConsequentCanonical,
    hBody.beatitudeCanonical,
    hBody.blindBGraceOfStateCanonical,
    hBody.blindBGeneralMeritCanonical,
    hBody.blindBMeritAttributionCanonical,
    hBody.blindBFilialMeritCanonical,
    hBody.blindBInitialVsSubsequentCanonical,
    hBody.virtueCanonical,
    hBody.blindBUniversalHolinessCanonical,
    hBody.blindBMysticalUnionCanonical,
    hBody.blindBFinalPerseveranceCanonical,
    hBody.scopeRemissionAndRenewal,
    hBody.supremeWorkMercy,
    hBody.vocationSupernatural,
    hBody.habitualModalityEq,
    hBody.actualModalityEq,
    hBody.primarySpeciesEq,
    hBody.sacramentalSpeciesEq,
    hBody.charismSpeciesEq,
    hBody.epistemicModeFaith,
    hBody.meritRightGratuitous,
    hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2]
  rfl

end FormalCCC.Adjudicated.Pillar3.GraceAndJustification
