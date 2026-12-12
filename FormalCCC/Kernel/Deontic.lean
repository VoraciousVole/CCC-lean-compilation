import FormalCCC.Kernel.Core

/-!
Moral-action and deontic calculus foundations for `FormalCCC.Kernel`
(`CCC 1749..1756, 1793, 2263`).

Implements:
- The triad of moral sources: `MoralObject`, `MoralIntention` (wrapping
  `Core.VoluntaryIntention` with multi-intention support per `1752`), and
  `MoralCircumstance` (explicitly classifying consequences and responsibility
  modifiers per `1754`).
- Integral goodness (*bonum ex integra causa*, `1755`) and concrete bivalence (`1749`).
- Intrinsic evil by object (`1753`, `1755`, `1756`), rejecting proportionalism.
- Strict separation between objective moral evaluation and subjective culpability (`1754`, `1793`).
- `DoubleEffectBoundary` separating chosen evil means (`1753`) from collateral
  unintended effects (`2263`).
-/

namespace FormalCCC.Kernel

/-!
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
-/

/-- The chosen object (*matter* / *finis operis*) specifying a human act (`CCC 1751, 1755`). -/
structure MoralObject where
  objectLabel : String
  conformsToTrueGood : Bool
  intrinsicallyEvil : Bool
  intrinsicallyDisordered : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the chosen object conforms to the true good and carries no intrinsic disorder. -/
def MoralObject.isGood (o : MoralObject) : Bool :=
  o.conformsToTrueGood && !o.intrinsicallyEvil && !o.intrinsicallyDisordered

/-- True iff the chosen object is intrinsically disordered/evil independently of intent/consequences. -/
def MoralObject.isIntrinsicallyDisordered (o : MoralObject) : Bool :=
  o.intrinsicallyEvil || o.intrinsicallyDisordered

/-- Acting subject's intention (*finis operantis*), backed by `Core.VoluntaryIntention` (`CCC 1752`). -/
structure MoralIntention where
  voluntary : VoluntaryIntention
  deriving DecidableEq, Repr, BEq

/-- Integral goodness of intention across primary and all simultaneous secondary ends (`CCC 1752..1753`). -/
def MoralIntention.isGood (i : MoralIntention) : Bool :=
  i.voluntary.allEndsGood

/-- Classification of secondary elements of a moral act (`CCC 1754`: incl. consequences). -/
inductive CircumstanceKind where
  | context
  | consequence
  | pressureOrDuress
  | degreeModifier
  deriving DecidableEq, Repr, BEq

/-- Modifier affecting agent imputability without altering intrinsic moral species (`CCC 1754, 1793`). -/
inductive ResponsibilityModifier where
  | none
  | diminished
  | negated
  deriving DecidableEq, Repr, BEq

/-- Secondary circumstantial factor of a moral act (`CCC 1754`). -/
structure MoralCircumstance where
  kind : CircumstanceKind
  circumstanceLabel : String
  isFitting : Bool
  hasGoodConsequence : Bool
  responsibilityModifier : ResponsibilityModifier
  deriving DecidableEq, Repr, BEq

/-- Concrete moral-act structure unifying conscience, object, intention, and circumstances (`CCC 1749..1754`). -/
structure MoralAct where
  isDeliberate : Bool
  followedConscienceJudgment : Bool
  conscience : ConscienceJudgment
  object : MoralObject
  intention : MoralIntention
  circumstances : List MoralCircumstance
  deriving DecidableEq, Repr, BEq

/-- Objective moral species of an act (`CCC 1749, 1755`). -/
inductive ObjectiveMorality where
  | morallyGood
  | morallyEvil
  | nonDeliberate
  deriving DecidableEq, Repr, BEq

/-- Agent-side subjective culpability/imputability (`CCC 1754, 1793`). -/
inductive SubjectiveCulpability where
  | nonImputable
  | diminishedImputability
  | fullCulpability
  deriving DecidableEq, Repr, BEq

/-- Combined objective and subjective moral evaluation result. -/
structure MoralActEvaluation where
  objectiveMorality : ObjectiveMorality
  subjectiveCulpability : SubjectiveCulpability
  integralGoodness : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all circumstances of the act are fitting. -/
def MoralAct.allCircumstancesFitting (a : MoralAct) : Bool :=
  a.circumstances.all (·.isFitting)

/--
*Bonum ex integra causa* (`CCC 1755, 1760`): a deliberate human act is morally good
if and only if object, all ends of intention, and circumstances are good together.
-/
def MoralAct.isIntegralGood (a : MoralAct) : Bool :=
  a.isDeliberate &&
  a.object.isGood &&
  a.intention.isGood &&
  a.allCircumstancesFitting

/-- Objective moral evaluation of a human act (`CCC 1749, 1755`). -/
def MoralAct.evaluateObjective (a : MoralAct) : ObjectiveMorality :=
  if !a.isDeliberate then .nonDeliberate
  else if a.isIntegralGood then .morallyGood
  else .morallyEvil

/-- Subjective imputability / culpability evaluation (`CCC 1754, 1793`). -/
def MoralAct.evaluateSubjectiveCulpability (a : MoralAct) : SubjectiveCulpability :=
  if a.evaluateObjective != .morallyEvil then .nonImputable
  else if a.conscience.invincibleIgnorance && !a.conscience.culpableNegligence then .nonImputable
  else if a.circumstances.any (fun c => c.responsibilityModifier == .negated) then .nonImputable
  else if a.circumstances.any (fun c => c.responsibilityModifier == .diminished) then .diminishedImputability
  else .fullCulpability

/-- Full moral-act evaluator returning objective morality, subjective culpability, and integral flag. -/
def evaluateMoralAct (a : MoralAct) : MoralActEvaluation :=
  { objectiveMorality := a.evaluateObjective
    subjectiveCulpability := a.evaluateSubjectiveCulpability
    integralGoodness := a.isIntegralGood }

/--
Boundary record separating chosen evil means (`CCC 1753`) from collateral
unintended side effects (`CCC 2263`, Phase 3 double-effect calculus).
-/
structure DoubleEffectBoundary where
  chosenObjectGoodOrNeutral : Bool
  evilEffectUnintendedSideEffect : Bool
  goodEffectNotViaEvilMeans : Bool
  proportionatelyGraveReason : Bool
  deriving DecidableEq, Repr, BEq

/-- Double effect admissibility requires all four conditions simultaneously. -/
def DoubleEffectBoundary.isAdmissible (d : DoubleEffectBoundary) : Bool :=
  d.chosenObjectGoodOrNeutral &&
  d.evilEffectUnintendedSideEffect &&
  d.goodEffectNotViaEvilMeans &&
  d.proportionatelyGraveReason

theorem DoubleEffectBoundary.chosen_evil_means_inadmissible (d : DoubleEffectBoundary)
    (hbad : d.chosenObjectGoodOrNeutral = false ∨ d.goodEffectNotViaEvilMeans = false) :
    d.isAdmissible = false := by
  rcases hbad with h1 | h2
  · simp [DoubleEffectBoundary.isAdmissible, h1]
  · simp [DoubleEffectBoundary.isAdmissible, h2]

/-- Concrete bivalence theorem (`CCC 1749`): every deliberate human act is either good or evil. -/
theorem deliberate_act_bivalent (a : MoralAct) (hdelib : a.isDeliberate = true) :
    a.evaluateObjective = .morallyGood ∨ a.evaluateObjective = .morallyEvil := by
  simp only [MoralAct.evaluateObjective, hdelib, Bool.not_true, Bool.false_eq_true, ite_false]
  cases a.isIntegralGood
  · right; rfl
  · left; rfl

theorem intrinsic_disorder_not_good_object {o : MoralObject}
    (hdis : o.isIntrinsicallyDisordered = true) :
    o.isGood = false := by
  simp only [MoralObject.isIntrinsicallyDisordered, Bool.or_eq_true] at hdis
  rcases hdis with h1 | h2
  · simp [MoralObject.isGood, h1]
  · simp [MoralObject.isGood, h2]

/--
Anti-Proportionalism theorem (`CCC 1753, 1754, 1755, 1756`):
an intrinsically disordered chosen object makes the deliberate act objectively evil
regardless of any good intentions or favorable consequences in circumstances.
-/
theorem intrinsic_evil_object_never_good (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    a.evaluateObjective = .morallyEvil := by
  have ho : a.object.isGood = false := intrinsic_disorder_not_good_object hdis
  simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdelib, ho]

/--
Means-end asymmetry (`CCC 1753, 1754`): good intentions and good consequences
never render an intrinsically disordered object integrally good.
-/
theorem good_end_and_consequences_cannot_redeem_intrinsic_evil (a : MoralAct)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    a.isIntegralGood = false ∧ a.evaluateObjective ≠ .morallyGood := by
  have ho : a.object.isGood = false := intrinsic_disorder_not_good_object hdis
  have hint : a.isIntegralGood = false := by
    simp [MoralAct.isIntegralGood, ho]
  refine ⟨hint, ?_⟩
  cases hdel : a.isDeliberate with
  | false => simp [MoralAct.evaluateObjective, hdel]
  | true => simp [MoralAct.evaluateObjective, hdel, hint]

/--
Multi-intention corruption (`CCC 1752, 1753, 1755`): an added evil secondary end
corrupts a deliberate act even if the object and primary intention are good.
-/
theorem evil_secondary_intention_corrupts_act (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    {e : IntentionEnd} (hmem : e ∈ a.intention.voluntary.secondaryEnds)
    (hbad : e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) :
    a.evaluateObjective = .morallyEvil := by
  have hcorrupt : a.intention.voluntary.allEndsGood = false :=
    VoluntaryIntention.secondary_bad_end_corrupts a.intention.voluntary hmem hbad
  have hi : a.intention.isGood = false := hcorrupt
  simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdelib, hi]

/--
Objective evil vs. subjective culpability separation (`CCC 1754, 1756, 1793`):
non-culpable invincible ignorance removes subjective imputability without
changing the act's objective moral disorder.
-/
theorem invincible_ignorance_separates_objective_from_subjective (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hign : a.conscience.invincibleIgnorance = true)
    (hnonneg : a.conscience.culpableNegligence = false) :
    a.evaluateObjective = .morallyEvil ∧ a.evaluateSubjectiveCulpability = .nonImputable := by
  have hev : a.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good a hdelib hdis
  refine ⟨hev, ?_⟩
  simp [MoralAct.evaluateSubjectiveCulpability, hev, hign, hnonneg]

end FormalCCC.Kernel
