import FormalCCC.Structure.Types

/-!
Core shared foundations, provenance span helpers, and cross-pillar voluntary
intention, grace, freedom, and conscience interfaces for `FormalCCC.Kernel`.

Imports strictly `FormalCCC.Structure.Types` (without dragging `Pillar1..4`
node literals into the shared Kernel).
-/

namespace FormalCCC.Kernel

open FormalCCC.Structure

/-- Structured provenance anchor linking a formal declaration to a normalized CCC span. -/
structure ProvenanceSpan where
  cccId : Nat
  spanStart : Nat
  spanEnd : Nat
  register : LogicalRegister
  deriving DecidableEq, Repr, BEq

/-- Check structural validity of a provenance span's paragraph ID and bounds. -/
def ProvenanceSpan.isWellFormed (s : ProvenanceSpan) : Bool :=
  validParagraphId s.cccId && s.spanStart <= s.spanEnd

/-- Check that a provenance span matches a specific `ParagraphNode` and its byte length. -/
def ProvenanceSpan.fitsNode (s : ProvenanceSpan) (n : ParagraphNode) : Bool :=
  s.cccId == n.cccId &&
  s.spanStart <= s.spanEnd &&
  s.spanEnd <= n.charLength &&
  (s.register == n.primaryRegister || n.secondaryRegisters.contains s.register)

theorem ProvenanceSpan.fitsNode_bounds {s : ProvenanceSpan} {n : ParagraphNode}
    (h : s.fitsNode n = true) :
    s.cccId = n.cccId ∧ s.spanStart ≤ s.spanEnd ∧ s.spanEnd ≤ n.charLength := by
  simp only [ProvenanceSpan.fitsNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- Reference descriptor for a thematic Catechism cluster bounded by pillar range. -/
structure ClusterRef where
  clusterId : String
  pillar : Nat
  startId : Nat
  endId : Nat
  dominantRegister : LogicalRegister
  deriving DecidableEq, Repr, BEq

/-- Check that a cluster reference stays within its pillar's canonical paragraph range. -/
def ClusterRef.isValid (c : ClusterRef) : Bool :=
  inRangeForPillar c.pillar c.startId &&
  inRangeForPillar c.pillar c.endId &&
  c.startId <= c.endId

/-!
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1256 span=248..327 register=R2_SACRAMENTAL
Shared voluntary intention representation bridging sacramental ministerial intention
(CCC 1256 -> 1752) and moral-action intentionality (CCC 1752).
-/

/-- An end aimed at by the acting subject's will (CCC 1752). -/
structure IntentionEnd where
  targetLabel : String
  conformsToTrueGood : Bool
  orderedToUltimateEnd : Bool
  isIntrinsicallyEvil : Bool
  deriving DecidableEq, Repr, BEq

/-- Check whether an individual end of intention is morally ordered. -/
def IntentionEnd.isGood (e : IntentionEnd) : Bool :=
  e.conformsToTrueGood && !e.isIntrinsicallyEvil

/-- Voluntary movement of the will supporting primary and simultaneous secondary ends. -/
structure VoluntaryIntention where
  isDeliberate : Bool
  primaryEnd : IntentionEnd
  secondaryEnds : List IntentionEnd
  directedToEcclesialAct : Bool
  deriving DecidableEq, Repr, BEq

/-- All ends motivating a single voluntary act (primary plus simultaneous secondary ends). -/
def VoluntaryIntention.allEnds (vi : VoluntaryIntention) : List IntentionEnd :=
  vi.primaryEnd :: vi.secondaryEnds

/-- Integral goodness of intention requires every motivating end to conform to true good. -/
def VoluntaryIntention.allEndsGood (vi : VoluntaryIntention) : Bool :=
  vi.isDeliberate && vi.allEnds.all IntentionEnd.isGood

/-- True iff at least one motivating end fails conformity with true good or is intrinsically evil. -/
def VoluntaryIntention.hasAnyEvilEnd (vi : VoluntaryIntention) : Bool :=
  vi.allEnds.any (fun e => !e.isGood)

/-- Minimal sacramental ministerial intention: deliberately willing to do what the Church does. -/
def VoluntaryIntention.satisfiesChurchIntention (vi : VoluntaryIntention) : Bool :=
  vi.isDeliberate && vi.directedToEcclesialAct

theorem VoluntaryIntention.allEndsGood_iff_no_evil (vi : VoluntaryIntention)
    (hdelib : vi.isDeliberate = true) :
    vi.allEndsGood = true ↔ vi.hasAnyEvilEnd = false := by
  simp only [VoluntaryIntention.allEndsGood, VoluntaryIntention.hasAnyEvilEnd, hdelib,
    Bool.true_and, List.all_eq_true, List.any_eq_false, Bool.not_eq_true']
  constructor
  · intro h x hx
    have hxGood := h x hx
    simp [hxGood]
  · intro h x hx
    have hxNotBad := h x hx
    cases hxg : x.isGood
    · simp [hxg] at hxNotBad
    · rfl

theorem VoluntaryIntention.secondary_bad_end_corrupts (vi : VoluntaryIntention)
    {e : IntentionEnd} (hmem : e ∈ vi.secondaryEnds)
    (hbad : e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) :
    vi.allEndsGood = false := by
  cases hdel : vi.isDeliberate with
  | false => simp [VoluntaryIntention.allEndsGood, hdel]
  | true =>
    have hall : e ∈ vi.allEnds := List.mem_cons_of_mem vi.primaryEnd hmem
    have hegood : e.isGood = false := by
      rcases hbad with h1 | h2
      · simp [IntentionEnd.isGood, h1]
      · simp [IntentionEnd.isGood, h2]
    cases hg : vi.allEndsGood with
    | false => rfl
    | true =>
      simp only [VoluntaryIntention.allEndsGood, hdel, Bool.true_and, List.all_eq_true] at hg
      have hcontr := hg e hall
      rw [hegood] at hcontr
      contradiction

/-!
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1776 span=0..225 register=R3_DEONTIC
Cross-pillar grace, supernatural life, human freedom, and conscience abstractions.
-/

/-- Free supernatural help and habitual gift of divine life (CCC 1996). -/
structure GraceGift where
  sanctifyingGrace : Bool
  actualGrace : Bool
  gratuitouslyGiven : Bool
  indwellingTrinity : Bool
  deriving DecidableEq, Repr, BEq

/-- Organism of Christian supernatural life rooted in grace and theological virtues. -/
structure SupernaturalLife where
  grace : GraceGift
  faith : Bool
  hope : Bool
  charity : Bool
  adoptedFilialStatus : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff sanctifying grace is active with gratuitous divine gift and charity. -/
def SupernaturalLife.isActive (s : SupernaturalLife) : Bool :=
  s.grace.sanctifyingGrace && s.grace.gratuitouslyGiven && s.charity

/-- Human rational freedom enabling responsible choice and cooperation with grace (CCC 1731). -/
structure HumanFreedom where
  hasReasonAndWill : Bool
  freeConsent : Bool
  cooperatingWithGrace : Bool
  coercedOrCompelled : Bool
  deriving DecidableEq, Repr, BEq

/-- Authentic deliberate exercise of human freedom requires reason, will, and absence of coercion. -/
def HumanFreedom.isAuthenticExercise (f : HumanFreedom) : Bool :=
  f.hasReasonAndWill && f.freeConsent && !f.coercedOrCompelled

/-- Judgment of practical reason recognizing moral order and potential invincible ignorance. -/
structure ConscienceJudgment where
  attunedToObjectiveOrder : Bool
  invincibleIgnorance : Bool
  culpableNegligence : Bool
  followsJudgmentInGoodFaith : Bool
  deriving DecidableEq, Repr, BEq

/-- A conscience judgment in invincible ignorance lacks culpable negligence. -/
def ConscienceJudgment.isInculpablyErroneous (c : ConscienceJudgment) : Bool :=
  !c.attunedToObjectiveOrder && c.invincibleIgnorance && !c.culpableNegligence

end FormalCCC.Kernel
