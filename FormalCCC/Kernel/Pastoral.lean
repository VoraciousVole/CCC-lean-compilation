import FormalCCC.Kernel.Core

/-!
Non-vacuous structural, typological, and liturgical/prayer anchoring types
for `R4_PASTORAL` paragraphs (`AGENTS.md` §5: never fabricate vacuous `True`
theorems for liturgical/homiletic prose).
-/

namespace FormalCCC.Kernel

open FormalCCC.Structure

/-!
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2566 span=0..462 register=R4_PASTORAL
-/

/-- Verified structural anchor binding an `R4_PASTORAL` paragraph to its `ParagraphNode` and span. -/
structure PastoralAnchor where
  node : ParagraphNode
  span : ProvenanceSpan
  isPastoral : node.primaryRegister = LogicalRegister.R4_PASTORAL
  validNode : nodeValid node = true
  validSpan : span.fitsNode node = true

/-- Classification of Old Testament prefigurations and liturgical prayer genres. -/
inductive TypologicalFigureKind where
  | creationWaters
  | floodArk
  | redSeaCrossing
  | jordanCrossing
  | liturgicalDoxology
  | petitionaryPrayer
  deriving DecidableEq, Repr, BEq

/-- Structural anchor for typological prefigurations pointing to New Covenant fulfillment paragraphs. -/
structure TypologicalPrefiguration where
  anchor : PastoralAnchor
  figureKind : TypologicalFigureKind
  fulfillmentCccIds : List Nat
  fulfillmentIdsValid : fulfillmentCccIds.all validParagraphId = true

/--
Structural anchor for liturgical/prayer texts (`Part Two` blessings and `Part Four` prayer)
recording verified liturgical/scriptural footnotes and receptive disposition linkage
without reducing doxological prose to vacuous `True` propositions.
-/
structure LiturgicalPrayerAnchor where
  anchor : PastoralAnchor
  hasLiturgicalOrScripturalSource :
    anchor.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true
  disposesToOpenReception : Bool

theorem PastoralAnchor.cccId_in_bounds (pa : PastoralAnchor) :
    1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 := by
  have hv := pa.validNode
  simp only [nodeValid, validParagraphId, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1.1.1.1.1.1.1

theorem PastoralAnchor.span_bounded (pa : PastoralAnchor) :
    pa.span.spanStart ≤ pa.span.spanEnd ∧ pa.span.spanEnd ≤ pa.node.charLength := by
  have hb := ProvenanceSpan.fitsNode_bounds pa.validSpan
  exact ⟨hb.2.1, hb.2.2⟩

theorem PastoralAnchor.matches_node_id (pa : PastoralAnchor) :
    pa.span.cccId = pa.node.cccId :=
  (ProvenanceSpan.fitsNode_bounds pa.validSpan).1

end FormalCCC.Kernel
