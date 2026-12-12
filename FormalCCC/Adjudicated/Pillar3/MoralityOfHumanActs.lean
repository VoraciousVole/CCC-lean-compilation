import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.MoralityOfHumanActs
import FormalCCC.BlindB.Pillar3.MoralityOfHumanActs
import FormalCCC.ImplicitPremises.MoralityOfHumanActs

/-!
Adjudicated canonical formalization of Pilot 3 (`P3_05_MoralityOfHumanActs`):
- Body doctrine: `CCC 1749..1756`
- *In Brief* summary propositions: `CCC 1757..1761` (`inBriefBlock_49` / `B49`)
- Explicit Scholastic and cross-cluster bridge premises: `IP-040 .. IP-048`
  from `FormalCCC.ImplicitPremises.MoralityOfHumanActs`
- Dual-blind reconciliation and lifting: `BlindA ↔ CanonicalMoralActsModel ↔ BlindB`

Strictly respects the Anti-Smoothing Rule:
`CanonicalMoralActsModel` encodes only literal `CCC 1749..1756` assertions (keeping
`1755`/`1760` strictly one-way, keeping `objectConformsToTrueGood` distinct from
`objectJudgedGood`/`objectJudgedEvil`, and keeping `CCC 1793`, `2263`, and `1256`
cross-cluster bridges isolated via explicit hypotheses `IP-040 .. IP-048`).
-/

namespace FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.MoralityOfHumanActs

/-! ## Section 1: Phase 1 Block Parity (`inBriefBlock_49` / `B49`) -/

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Structural parity check binding Pilot 3 to Phase 1 `inBriefBlock_49` (`B49`).
-/
theorem adjudicated_block49_parity :
    FormalCCC.Structure.inBriefBlock_49.bodyIds = [1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756] ∧
    FormalCCC.Structure.inBriefBlock_49.inBriefIds = [1757, 1758, 1759, 1760, 1761] ∧
    FormalCCC.Structure.blockValid FormalCCC.Structure.inBriefBlock_49 = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 2: Frozen Canonical Semantic Model (`CanonicalMoralActsModel`) -/

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Canonical adjudicated model uniting Blind Track A (`MoralActsBodyDoctrine`) and
Blind Track B (`MoralActionSystem` / `MoralityBody`) over literal `CCC 1749..1756`
body laws, together with Kernel action, intention, double-effect, and sacramental
bridges (`IP-040 .. IP-048` kept strictly outside body axioms).
-/
structure CanonicalMoralActsModel : Type 1 where
  -- Carriers
  Act : Type
  Object : Type
  End : Type
  Circumstance : Type
  -- Agency, freedom, and deliberateness (`1749`)
  isDeliberate : Act → Prop
  freelyChosenFromConscience : Act → Prop
  freedomMakesMoralSubject : FormalCCC.Kernel.HumanFreedom → Prop
  isHumanAct : FormalCCC.Kernel.HumanFreedom → Act → Prop
  isAuthorOfActs : FormalCCC.Kernel.HumanFreedom → Act → Prop
  -- Moral triad projections and evaluation (`1750..1755`)
  actObject : Act → Object
  actPrimaryEnd : Act → End
  actEnds : Act → List End
  actCircumstances : Act → List Circumstance
  isMorallyGood : Act → Prop
  isMorallyEvil : Act → Prop
  -- Chosen object predicates and rational order (`1751, 1755`)
  objectConformsToTrueGood : Object → Prop
  reasonJudgesObjectConforms : Object → Bool → Prop
  objectJudgedGood : Object → Prop
  objectJudgedEvil : Object → Prop
  objectSpecifyingAct : Object → Act → Prop
  objectIsGoodInItself : Object → Prop
  objectIsIntrinsicallyDisordered : Object → Prop
  objectiveNormsExpressRationalOrder : Prop
  conscienceAttestsRationalOrder : FormalCCC.Kernel.ConscienceJudgment → Prop
  -- Intention and end ordering (`1752`)
  endIsGood : End → Prop
  allEndsGood : Act → Prop
  intentionResidesInSubject : Act → Prop
  intentionOrientsMultipleActsToUltimateEnd : List Act → End → Prop
  endOrderedToUltimateEnd : End → Prop
  -- Circumstances, consequences, degree, and culpability (`1754`)
  circumstanceIsFitting : Circumstance → Prop
  circumstanceIncludesConsequence : Circumstance → Prop
  allCircumstancesFitting : Act → Prop
  degreeEffectOfCircumstances :
    List Circumstance → FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralDegreeModifier
  agentResponsibility : Act → FormalCCC.Kernel.ResponsibilityModifier
  -- Sources, absolute prohibitions, and deontic means-end predicates (`1750, 1753..1756`)
  isMoralSource : FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.MoralSourceKind → Prop
  alwaysWrongToChoose : Object → Prop
  entailsWillDisorder : Object → Prop
  alwaysGravelyIllicitByObject : Object → Prop
  actPermittedAsMeansToGoodResult : Act → End → Prop
  actionJustifiedByGoodIntention : Act → Prop
  judgeSolelyByIntentionOrCircumstancesValid : Prop
  -- Kernel and cross-pillar bridges (`1752, 1754, 1793, 2263, 1256`)
  toKernelAct : Act → FormalCCC.Kernel.MoralAct
  actIntention : Act → FormalCCC.Kernel.VoluntaryIntention
  actDoubleEffect : Act → FormalCCC.Kernel.DoubleEffectBoundary
  hasValidBaptismMatterAndForm : Act → Prop
  isBaptismSacramentValid : Act → Prop
  -- Literal body laws (`CCC 1749..1756`)
  /-- @provenance ccc_id=1749 span=107..225 register=R3_DEONTIC -/
  deliberateImpliesChosenFromConscience :
    ∀ a : Act, isDeliberate a → freelyChosenFromConscience a
  /-- @provenance ccc_id=1749 span=225..255 register=R3_DEONTIC -/
  deliberateBivalent :
    ∀ a : Act, isDeliberate a →
      (isMorallyGood a ∨ isMorallyEvil a) ∧ ¬ (isMorallyGood a ∧ isMorallyEvil a)
  /-- @provenance ccc_id=1749 span=0..34 register=R3_DEONTIC -/
  freedomFoundsSubject :
    ∀ f : FormalCCC.Kernel.HumanFreedom, f.hasReasonAndWill = true → freedomMakesMoralSubject f
  /-- @provenance ccc_id=1749 span=35..106 register=R3_DEONTIC -/
  deliberateAuthorship :
    ∀ f : FormalCCC.Kernel.HumanFreedom, ∀ a : Act,
      isDeliberate a → f.isAuthenticExercise = true → isAuthorOfActs f a
  /-- @provenance ccc_id=1749 span=107..225 register=R3_DEONTIC -/
  humanActRequiresFreedomAndConscience :
    ∀ f : FormalCCC.Kernel.HumanFreedom, ∀ a : Act,
      isHumanAct f a →
      f.isAuthenticExercise = true ∧
      (toKernelAct a).isDeliberate = true ∧
      (toKernelAct a).followedConscienceJudgment = true ∧
      (toKernelAct a).conscience.followsJudgmentInGoodFaith = true
  /-- @provenance ccc_id=1750 span=0..261 register=R3_DEONTIC -/
  threeSourcesAreConstitutive :
    ∀ k : FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.MoralSourceKind, isMoralSource k
  /-- @provenance ccc_id=1751 span=111..264 register=R3_DEONTIC -/
  objectReasonJudgmentConformity :
    ∀ a : Act, isDeliberate a →
      (reasonJudgesObjectConforms (actObject a) true ↔ objectConformsToTrueGood (actObject a)) ∧
      (reasonJudgesObjectConforms (actObject a) false ↔ ¬ objectConformsToTrueGood (actObject a))
  /-- @provenance ccc_id=1751 span=0..264 register=R3_DEONTIC -/
  objectSpecifiesActOfWill :
    ∀ a : Act, isDeliberate a → objectSpecifyingAct (actObject a) a
  /-- @provenance ccc_id=1751 span=111..364 register=R3_DEONTIC -/
  nonConformingObjectBlocksGoodAct :
    ∀ a : Act, isDeliberate a → ¬ objectConformsToTrueGood (actObject a) → ¬ isMorallyGood a
  /-- @provenance ccc_id=1751 span=265..364 register=R3_DEONTIC -/
  rationalOrderAttestedByConscience :
    objectiveNormsExpressRationalOrder ∧
    ∀ c : FormalCCC.Kernel.ConscienceJudgment,
      c.attunedToObjectiveOrder = true → conscienceAttestsRationalOrder c
  /-- @provenance ccc_id=1752 span=226..481 register=R3_DEONTIC -/
  primaryEndInActEnds :
    ∀ a : Act, actPrimaryEnd a ∈ actEnds a
  /-- @provenance ccc_id=1752 span=481..963 register=R3_DEONTIC -/
  allEndsGoodCharacterization :
    ∀ a : Act, isDeliberate a → (allEndsGood a ↔ (∀ e ∈ actEnds a, endIsGood e))
  /-- @provenance ccc_id=1752 span=817..963 register=R3_DEONTIC -/
  multipleSimultaneousIntentionsPossible :
    ∃ a : Act, isDeliberate a ∧ (actEnds a).length > 1
  /-- @provenance ccc_id=1752 span=0..817 register=R3_DEONTIC -/
  intentionSubjectAndUltimateEnd :
    (∀ a : Act, isDeliberate a → intentionResidesInSubject a) ∧
    (∀ acts : List Act, ∀ e : End,
      endOrderedToUltimateEnd e → intentionOrientsMultipleActsToUltimateEnd acts e)
  /-- @provenance ccc_id=1753 span=0..160 register=R3_DEONTIC -/
  goodIntentionCannotRedeemDisorderedObject :
    ∀ a : Act, isDeliberate a →
      objectIsIntrinsicallyDisordered (actObject a) →
      endIsGood (actPrimaryEnd a) →
      isMorallyEvil a
  /-- @provenance ccc_id=1753 span=160..304 register=R3_DEONTIC -/
  endDoesNotJustifyMeans :
    ∀ a : Act, isDeliberate a →
      objectIsIntrinsicallyDisordered (actObject a) →
      ∀ goodEnd : End, endIsGood goodEnd → ¬ isMorallyGood a
  /-- @provenance ccc_id=1753 span=304..442 register=R3_DEONTIC -/
  addedBadIntentionCorruptsGoodObject :
    ∀ a : Act, ∀ e : End, isDeliberate a →
      objectIsGoodInItself (actObject a) →
      e ∈ actEnds a →
      ¬ endIsGood e →
      isMorallyEvil a
  /-- @provenance ccc_id=1754 span=0..85 register=R3_DEONTIC -/
  circumstancesIncludeConsequences :
    ∃ c : Circumstance, circumstanceIncludesConsequence c
  /-- @provenance ccc_id=1754 span=86..209 register=R3_DEONTIC -/
  circumstancesModulateDegree :
    ∃ cs1 cs2 : List Circumstance,
      degreeEffectOfCircumstances cs1 ≠ degreeEffectOfCircumstances cs2
  /-- @provenance ccc_id=1754 span=85..312 register=R3_DEONTIC -/
  circumstancesModifyResponsibilityWithoutChangingObject :
    ∃ a1 a2 : Act, isDeliberate a1 ∧ isDeliberate a2 ∧
      actObject a1 = actObject a2 ∧
      agentResponsibility a1 ≠ agentResponsibility a2
  /-- @provenance ccc_id=1754 span=312..463 register=R3_DEONTIC -/
  circumstancesCannotRedeemIntrinsicEvil :
    ∀ a : Act, isDeliberate a →
      objectIsIntrinsicallyDisordered (actObject a) →
      allCircumstancesFitting a →
      isMorallyEvil a
  /-- @provenance ccc_id=1755 span=0..102 register=R3_DEONTIC -/
  goodActRequiresAllThreeSources :
    ∀ a : Act, isDeliberate a → isMorallyGood a →
      objectIsGoodInItself (actObject a) ∧ allEndsGood a ∧ allCircumstancesFitting a
  /-- @provenance ccc_id=1755 span=102..234 register=R3_DEONTIC -/
  evilEndCorruptsGoodObject :
    ∀ a : Act, isDeliberate a →
      objectIsGoodInItself (actObject a) →
      ¬ allEndsGood a →
      isMorallyEvil a
  /-- @provenance ccc_id=1755 span=234..304 register=R3_DEONTIC -/
  disorderedObjectVitiatesAct :
    ∀ a : Act, isDeliberate a →
      objectIsIntrinsicallyDisordered (actObject a) →
      isMorallyEvil a
  /-- @provenance ccc_id=1755 span=304..469 register=R3_DEONTIC -/
  alwaysWrongConcreteActsEntailWillDisorder :
    (∃ o : Object, alwaysWrongToChoose o ∧ entailsWillDisorder o ∧ objectIsIntrinsicallyDisordered o) ∧
    (∀ o : Object, objectIsIntrinsicallyDisordered o →
      alwaysWrongToChoose o ∧ entailsWillDisorder o ∧ ¬ objectIsGoodInItself o)
  /-- @provenance ccc_id=1756 span=0..220 register=R3_DEONTIC -/
  errorToJudgeSolelyByIntentionOrCircumstances :
    ¬ judgeSolelyByIntentionOrCircumstancesValid
  /-- @provenance ccc_id=1756 span=220..417 register=R3_DEONTIC -/
  alwaysGravelyIllicitByObjectActsExist :
    ∃ o : Object, alwaysGravelyIllicitByObject o ∧
      alwaysWrongToChoose o ∧
      entailsWillDisorder o ∧
      objectIsIntrinsicallyDisordered o ∧
      (∀ a : Act, isDeliberate a → actObject a = o → isMorallyEvil a)
  /-- @provenance ccc_id=1756 span=220..417 register=R3_DEONTIC -/
  gravelyIllicitObjectsAreAlwaysEvil :
    ∀ a : Act, isDeliberate a →
      (alwaysGravelyIllicitByObject (actObject a) ∨
       objectIsIntrinsicallyDisordered (actObject a)) →
      isMorallyEvil a
  /-- @provenance ccc_id=1756 span=417..470 register=R3_DEONTIC -/
  neverDoEvilSoGoodMayResult :
    ∀ a : Act, ∀ goodEnd : End,
      isDeliberate a → isMorallyEvil a → endIsGood goodEnd →
      ¬ actPermittedAsMeansToGoodResult a goodEnd

/-! ## Section 3: Frozen *In Brief* Propositions (`CCC 1757..1761`) -/

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
Frozen *In Brief* `CCC 1757` proposition: object, intention, and circumstances as
the three constitutive moral sources.
-/
def InBrief1757 (M : CanonicalMoralActsModel) : Prop :=
  M.isMoralSource .objectChosen ∧
  M.isMoralSource .intentionEnd ∧
  M.isMoralSource .circumstances

/--
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Frozen *In Brief* `CCC 1758` proposition: chosen object specifies willing under
reason's good-or-evil judgment.
-/
def InBrief1758 (M : CanonicalMoralActsModel) : Prop :=
  (∀ a : M.Act, M.isDeliberate a → M.objectSpecifyingAct (M.actObject a) a) ∧
  (∀ a : M.Act, M.isDeliberate a →
    (M.reasonJudgesObjectConforms (M.actObject a) true → M.objectJudgedGood (M.actObject a)) ∧
    (M.reasonJudgesObjectConforms (M.actObject a) false → M.objectJudgedEvil (M.actObject a)) ∧
    (M.objectJudgedGood (M.actObject a) ∨ M.objectJudgedEvil (M.actObject a)) ∧
    ¬ (M.objectJudgedGood (M.actObject a) ∧ M.objectJudgedEvil (M.actObject a)))

/--
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Frozen *In Brief* `CCC 1759` proposition: objective moral evil resists validation
via good intent, blocking means-end redemption.
-/
def InBrief1759 (M : CanonicalMoralActsModel) : Prop :=
  (∀ a : M.Act, M.isDeliberate a → M.isMorallyEvil a →
    ∀ e : M.End, e ∈ M.actEnds a → M.endIsGood e →
      ¬ M.actionJustifiedByGoodIntention a ∧ ¬ M.isMorallyGood a) ∧
  (∀ a : M.Act, M.isDeliberate a →
    M.objectIsIntrinsicallyDisordered (M.actObject a) →
    ∀ goodEnd : M.End, M.endIsGood goodEnd →
      ¬ M.isMorallyGood a ∧ ¬ M.actionJustifiedByGoodIntention a)

/--
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
Frozen *In Brief* `CCC 1760` proposition: a morally good act requires goodness of
object, end, and circumstances together.
-/
def InBrief1760 (M : CanonicalMoralActsModel) : Prop :=
  ∀ a : M.Act, M.isDeliberate a → M.isMorallyGood a →
    M.objectIsGoodInItself (M.actObject a) ∧ M.allEndsGood a ∧ M.allCircumstancesFitting a

/--
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Frozen *In Brief* `CCC 1761` proposition: concrete acts always wrong to choose
entail will disorder; evil may not be done as a means to good.
-/
def InBrief1761 (M : CanonicalMoralActsModel) : Prop :=
  (∃ o : M.Object, M.alwaysWrongToChoose o ∧ M.entailsWillDisorder o ∧
    (∀ a : M.Act, M.isDeliberate a → M.actObject a = o → M.isMorallyEvil a)) ∧
  (∀ a : M.Act, ∀ goodEnd : M.End,
    M.isDeliberate a → M.isMorallyEvil a → M.endIsGood goodEnd →
    ¬ M.actPermittedAsMeansToGoodResult a goodEnd)

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Bundled *In Brief* predicate record for `CCC 1757..1761`.
-/
structure MoralActsInBriefPredicates (M : CanonicalMoralActsModel) : Prop where
  /-- @provenance ccc_id=1757 span=0..107 register=R3_DEONTIC -/
  ib1757 : InBrief1757 M
  /-- @provenance ccc_id=1758 span=0..115 register=R3_DEONTIC -/
  ib1758 : InBrief1758 M
  /-- @provenance ccc_id=1759 span=0..146 register=R3_DEONTIC -/
  ib1759 : InBrief1759 M
  /-- @provenance ccc_id=1760 span=0..102 register=R3_DEONTIC -/
  ib1760 : InBrief1760 M
  /-- @provenance ccc_id=1761 span=0..184 register=R3_DEONTIC -/
  ib1761 : InBrief1761 M

/-! ## Section 4: Adjudicated *In Brief* Entailment Theorems (`CCC 1757..1761`) -/

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
Direct zero-bridge entailment of `InBrief1757` from `1750`.
-/
theorem adjudicated_entails_inBrief1757 (M : CanonicalMoralActsModel) :
    InBrief1757 M :=
  ⟨M.threeSourcesAreConstitutive .objectChosen,
   M.threeSourcesAreConstitutive .intentionEnd,
   M.threeSourcesAreConstitutive .circumstances⟩

/--
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Entailment of `InBrief1758` explicitly isolating `IP-040` (`ObjectConformityGoodEvilBridge`).
-/
theorem adjudicated_entails_inBrief1758 (M : CanonicalMoralActsModel)
    (hIP040 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectConformityGoodEvilBridge
      M.Object M.objectConformsToTrueGood M.objectJudgedGood M.objectJudgedEvil) :
    InBrief1758 M := by
  refine ⟨M.objectSpecifiesActOfWill, ?_⟩
  intro a hdel
  have hjud := M.objectReasonJudgmentConformity a hdel
  have hpart := hIP040.partition (M.actObject a)
  exact
    ⟨fun ht => hIP040.conformityJudgedGood (M.actObject a) (hjud.1.mp ht),
     fun hf => hIP040.nonConformityJudgedEvil (M.actObject a) (hjud.2.mp hf),
     hpart.1,
     hpart.2⟩

/--
@provenance ccc_id=1749 span=225..255 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=312..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Entailment of `InBrief1759` explicitly requiring `IP-041` (`EvilActionTaxonomyBridge`,
closing *malum ex quocumque defectu* completeness across any defective source) and
`IP-042` (`ObjectiveJustificationCoherenceBridge`, separating objective justification
from subjective culpability mitigation).
-/
theorem adjudicated_entails_inBrief1759 (M : CanonicalMoralActsModel)
    (hIP041 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.EvilActionTaxonomyBridge
      M.Act M.Object M.isDeliberate M.actObject M.objectIsGoodInItself
      M.allEndsGood M.allCircumstancesFitting M.isMorallyEvil)
    (hIP042 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectiveJustificationCoherenceBridge
      M.Act M.isMorallyGood M.actionJustifiedByGoodIntention) :
    InBrief1759 M := by
  let _ := hIP041.defectInAnySourceYieldsEvil
  refine ⟨?_, ?_⟩
  · intro a hdel hevil _ _ _
    have hnotgood : ¬ M.isMorallyGood a := fun hg =>
      (M.deliberateBivalent a hdel).2 ⟨hg, hevil⟩
    have hnotjust : ¬ M.actionJustifiedByGoodIntention a := fun hjust =>
      hnotgood (hIP042.objectiveJustificationRequiresGoodAct a hjust)
    exact ⟨hnotjust, hnotgood⟩
  · intro a hdel hdis goodEnd hend
    have hnotgood : ¬ M.isMorallyGood a :=
      M.endDoesNotJustifyMeans a hdel hdis goodEnd hend
    have hnotjust : ¬ M.actionJustifiedByGoodIntention a := fun hjust =>
      hnotgood (hIP042.objectiveJustificationRequiresGoodAct a hjust)
    exact ⟨hnotgood, hnotjust⟩

/--
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Direct source-defect application of `IP-041` (*malum ex quocumque defectu*)
and `IP-042`: any deliberate act lacking integral goodness across object, end,
or circumstances incurs moral evil and fails objective validation by intent.
-/
theorem adjudicated_source_defect_not_justified (M : CanonicalMoralActsModel)
    (hIP041 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.EvilActionTaxonomyBridge
      M.Act M.Object M.isDeliberate M.actObject M.objectIsGoodInItself
      M.allEndsGood M.allCircumstancesFitting M.isMorallyEvil)
    (hIP042 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectiveJustificationCoherenceBridge
      M.Act M.isMorallyGood M.actionJustifiedByGoodIntention)
    (a : M.Act) (hdel : M.isDeliberate a)
    (hdef : ¬ M.objectIsGoodInItself (M.actObject a) ∨
      ¬ M.allEndsGood a ∨ ¬ M.allCircumstancesFitting a) :
    M.isMorallyEvil a ∧ ¬ M.actionJustifiedByGoodIntention a ∧ ¬ M.isMorallyGood a := by
  have hevil := hIP041.defectInAnySourceYieldsEvil a hdel hdef
  have hnotgood : ¬ M.isMorallyGood a := fun hg =>
    (M.deliberateBivalent a hdel).2 ⟨hg, hevil⟩
  have hnotjust : ¬ M.actionJustifiedByGoodIntention a := fun hjust =>
    hnotgood (hIP042.objectiveJustificationRequiresGoodAct a hjust)
  exact ⟨hevil, hnotjust, hnotgood⟩

/--
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
Direct zero-bridge one-way entailment of `InBrief1760` from `1755`.
-/
theorem adjudicated_entails_inBrief1760 (M : CanonicalMoralActsModel) :
    InBrief1760 M :=
  M.goodActRequiresAllThreeSources

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
Upgrades `1755`/`1760`'s one-way necessity to a full biconditional via `IP-043`
(`BonumExIntegraCausaSufficiencyBridge`).
-/
theorem adjudicated_integral_goodness_biconditional (M : CanonicalMoralActsModel)
    (hIP043 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.BonumExIntegraCausaSufficiencyBridge
      M.Act M.Object M.isDeliberate M.actObject M.objectIsGoodInItself
      M.allEndsGood M.allCircumstancesFitting M.isMorallyGood)
    (a : M.Act) (hdelib : M.isDeliberate a) :
    M.isMorallyGood a ↔
      (M.objectIsGoodInItself (M.actObject a) ∧ M.allEndsGood a ∧ M.allCircumstancesFitting a) :=
  BonumExIntegraCausaSufficiencyBridge.iffOfNecessity
    M.goodActRequiresAllThreeSources hIP043 a hdelib

/--
@provenance ccc_id=1755 span=304..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=220..470 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Direct zero-bridge entailment of `InBrief1761` from `1755` and `1756`.
-/
theorem adjudicated_entails_inBrief1761 (M : CanonicalMoralActsModel) :
    InBrief1761 M := by
  rcases M.alwaysGravelyIllicitByObjectActsExist with ⟨o, _, hwrong, hdis, _, hev⟩
  exact ⟨⟨o, hwrong, hdis, hev⟩, M.neverDoEvilSoGoodMayResult⟩

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Master *In Brief* bundle entailment for `CCC 1757..1761` (`B49`) parameterized
explicitly by `IP-040`, `IP-041`, and `IP-042`.
-/
theorem adjudicated_entails_moralActsInBrief (M : CanonicalMoralActsModel)
    (hIP040 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectConformityGoodEvilBridge
      M.Object M.objectConformsToTrueGood M.objectJudgedGood M.objectJudgedEvil)
    (hIP041 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.EvilActionTaxonomyBridge
      M.Act M.Object M.isDeliberate M.actObject M.objectIsGoodInItself
      M.allEndsGood M.allCircumstancesFitting M.isMorallyEvil)
    (hIP042 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectiveJustificationCoherenceBridge
      M.Act M.isMorallyGood M.actionJustifiedByGoodIntention) :
    MoralActsInBriefPredicates M :=
  { ib1757 := adjudicated_entails_inBrief1757 M
    ib1758 := adjudicated_entails_inBrief1758 M hIP040
    ib1759 := adjudicated_entails_inBrief1759 M hIP041 hIP042
    ib1760 := adjudicated_entails_inBrief1760 M
    ib1761 := adjudicated_entails_inBrief1761 M }

/-! ## Section 5: Implicit-Premise & Cross-Cluster Bridge Theorems (`IP-044 .. IP-048`) -/

/--
@provenance ccc_id=1749 span=225..255 register=R3_DEONTIC
@provenance ccc_id=1751 span=111..364 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..304 register=R3_DEONTIC
Concrete anti-indifference theorem via `IP-044` (`ConcreteActIndividuationBridge`):
every concrete deliberate act is exclusively good or evil, and concrete object
goodness aligns with true-good conformity.
-/
theorem concrete_act_no_moral_indifference (M : CanonicalMoralActsModel)
    (hIP044 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ConcreteActIndividuationBridge
      M.Object M.objectConformsToTrueGood M.objectIsGoodInItself M.objectIsIntrinsicallyDisordered)
    (a : M.Act) (hdelib : M.isDeliberate a) :
    (M.isMorallyGood a ∨ M.isMorallyEvil a) ∧
    ¬ (M.isMorallyGood a ∧ M.isMorallyEvil a) ∧
    (M.objectIsGoodInItself (M.actObject a) ↔ M.objectConformsToTrueGood (M.actObject a)) := by
  have hbiv := M.deliberateBivalent a hdelib
  exact ⟨hbiv.1, hbiv.2, hIP044.goodObjectIffConformsToTrueGood (M.actObject a)⟩

/--
@provenance ccc_id=1753 span=160..304 register=R3_DEONTIC
@provenance ccc_id=1756 span=417..470 register=R3_DEONTIC
@provenance ccc_id=1761 span=131..184 register=R3_DEONTIC
Deontic means-end prohibition theorem via `IP-045`
(`CircumstantialMeansEndProhibitionBridge`).
-/
theorem evil_means_deontic_prohibition (M : CanonicalMoralActsModel)
    (hIP045 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.CircumstantialMeansEndProhibitionBridge
      M.Act M.End M.isDeliberate M.isMorallyGood M.endIsGood M.actPermittedAsMeansToGoodResult)
    (a : M.Act) (e : M.End) (hdelib : M.isDeliberate a) (hevil : M.isMorallyEvil a)
    (hend : M.endIsGood e) :
    ¬ M.actPermittedAsMeansToGoodResult a e :=
  CircumstantialMeansEndProhibitionBridge.forbidsEvilMeans
    hIP045 (fun x hx => (M.deliberateBivalent x hx).2) a e hdelib hevil hend

/--
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Cross-cluster imputability separation theorem via `IP-046`
(`InvincibleIgnoranceImputabilityBridge`): non-culpable invincible ignorance
negates subjective culpability without removing objective moral evil.
-/
theorem objective_evil_with_invincible_ignorance_non_imputable (M : CanonicalMoralActsModel)
    (hIP046 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.InvincibleIgnoranceImputabilityBridge
      M.Act M.isDeliberate M.isMorallyEvil M.agentResponsibility M.toKernelAct)
    (a : M.Act) (hdelib : M.isDeliberate a)
    (hdis : M.objectIsIntrinsicallyDisordered (M.actObject a))
    (hign : (M.toKernelAct a).conscience.invincibleIgnorance = true)
    (hnonneg : (M.toKernelAct a).conscience.culpableNegligence = false) :
    M.isMorallyEvil a ∧ M.agentResponsibility a = .negated ∧
      (M.toKernelAct a).evaluateSubjectiveCulpability = .nonImputable := by
  have hevil := M.disorderedObjectVitiatesAct a hdelib hdis
  have himp := hIP046.inculpableIgnoranceNegatesImputability a hdelib hevil hign hnonneg
  exact ⟨hevil, himp.1, himp.2⟩

/--
@provenance ccc_id=1753 span=160..304 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..85 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Cross-cluster double-effect boundary theorem via `IP-047`
(`DoubleEffectCircumstanceBoundaryBridge`): an admissible double-effect boundary
with good ends preserves object goodness, fitting circumstances, and act goodness.
-/
theorem double_effect_boundary_reconciliation (M : CanonicalMoralActsModel)
    (hIP047 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.DoubleEffectCircumstanceBoundaryBridge
      M.Act M.Object M.isDeliberate M.actObject M.objectIsGoodInItself
      M.allEndsGood M.allCircumstancesFitting M.isMorallyGood M.actDoubleEffect)
    (a : M.Act) (hdelib : M.isDeliberate a)
    (hadm : (M.actDoubleEffect a).isAdmissible = true)
    (hends : M.allEndsGood a) :
    M.objectIsGoodInItself (M.actObject a) ∧ M.allCircumstancesFitting a ∧ M.isMorallyGood a := by
  have hsrc := hIP047.admissibleDoubleEffectImpliesFittingSources a hadm hdelib
  have hgood := hIP047.admissibleDoubleEffectPreservesGoodness a hadm hdelib hends
  exact ⟨hsrc.1, hsrc.2, hgood⟩

/--
@provenance ccc_id=1752 span=817..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=304..442 register=R3_DEONTIC
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Cross-pillar `1752 <-> 1256` ministerial intention theorem via `IP-048`
(`MinisterialIntentionActionTheoryBridge`): ecclesial intention with valid matter
and form yields a valid Baptism even while corrupt secondary ends render the
minister's personal act morally evil.
-/
theorem ministerial_intention_coheres_with_1752_1256 (M : CanonicalMoralActsModel)
    (hIP048 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.MinisterialIntentionActionTheoryBridge
      M.Act M.isDeliberate M.isMorallyEvil M.actIntention
      M.hasValidBaptismMatterAndForm M.isBaptismSacramentValid)
    (a : M.Act) (e : FormalCCC.Kernel.IntentionEnd)
    (hmf : M.hasValidBaptismMatterAndForm a)
    (hchurch : (M.actIntention a).satisfiesChurchIntention = true)
    (hmem : e ∈ (M.actIntention a).secondaryEnds)
    (hbad : e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) :
    M.isBaptismSacramentValid a ∧ M.isMorallyEvil a :=
  hIP048.validSacramentWithCorruptSecondaryEnd a e hmf hchurch hmem hbad

/-! ## Section 6: `BlindA ↔ BlindB ↔ CanonicalMoralActsModel` Equivalence & Lifting -/

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Project `CanonicalMoralActsModel` into Blind Track A's `MoralActsBodyDoctrine`.
-/
def canonicalToBlindA (M : CanonicalMoralActsModel) :
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.MoralActsBodyDoctrine where
  Act := M.Act
  Object := M.Object
  End := M.End
  Circumstance := M.Circumstance
  isDeliberate := M.isDeliberate
  freelyChosenFromConscience := M.freelyChosenFromConscience
  actObject := M.actObject
  actPrimaryEnd := M.actPrimaryEnd
  actEnds := M.actEnds
  actCircumstances := M.actCircumstances
  isMorallyGood := M.isMorallyGood
  isMorallyEvil := M.isMorallyEvil
  objectConformsToTrueGood := M.objectConformsToTrueGood
  reasonJudgesObjectConforms := M.reasonJudgesObjectConforms
  objectJudgedGood := M.objectJudgedGood
  objectJudgedEvil := M.objectJudgedEvil
  objectSpecifyingAct := M.objectSpecifyingAct
  objectIsGoodInItself := M.objectIsGoodInItself
  objectIsIntrinsicallyDisordered := M.objectIsIntrinsicallyDisordered
  endIsGood := M.endIsGood
  allEndsGood := M.allEndsGood
  circumstanceIsFitting := M.circumstanceIsFitting
  allCircumstancesFitting := M.allCircumstancesFitting
  agentResponsibility := M.agentResponsibility
  isMoralSource := M.isMoralSource
  alwaysWrongToChoose := M.alwaysWrongToChoose
  entailsWillDisorder := M.entailsWillDisorder
  alwaysGravelyIllicitByObject := M.alwaysGravelyIllicitByObject
  actPermittedAsMeansToGoodResult := M.actPermittedAsMeansToGoodResult
  judgeSolelyByIntentionOrCircumstancesValid := M.judgeSolelyByIntentionOrCircumstancesValid
  deliberateImpliesChosenFromConscience := M.deliberateImpliesChosenFromConscience
  deliberateBivalent := M.deliberateBivalent
  threeSourcesAreConstitutive := M.threeSourcesAreConstitutive
  objectReasonJudgmentConformity := M.objectReasonJudgmentConformity
  objectSpecifiesActOfWill := M.objectSpecifiesActOfWill
  nonConformingObjectBlocksGoodAct := M.nonConformingObjectBlocksGoodAct
  primaryEndInActEnds := M.primaryEndInActEnds
  allEndsGoodCharacterization := M.allEndsGoodCharacterization
  multipleSimultaneousIntentionsPossible := M.multipleSimultaneousIntentionsPossible
  goodIntentionCannotRedeemDisorderedObject := M.goodIntentionCannotRedeemDisorderedObject
  endDoesNotJustifyMeans := M.endDoesNotJustifyMeans
  addedBadIntentionCorruptsGoodObject := M.addedBadIntentionCorruptsGoodObject
  circumstancesCannotRedeemIntrinsicEvil := M.circumstancesCannotRedeemIntrinsicEvil
  circumstancesModifyResponsibilityWithoutChangingObject :=
    M.circumstancesModifyResponsibilityWithoutChangingObject
  goodActRequiresAllThreeSources := M.goodActRequiresAllThreeSources
  evilEndCorruptsGoodObject := M.evilEndCorruptsGoodObject
  disorderedObjectVitiatesAct := M.disorderedObjectVitiatesAct
  alwaysWrongConcreteActsEntailWillDisorder := M.alwaysWrongConcreteActsEntailWillDisorder.1
  errorToJudgeSolelyByIntentionOrCircumstances := M.errorToJudgeSolelyByIntentionOrCircumstances
  alwaysGravelyIllicitByObjectActsExist := M.alwaysGravelyIllicitByObjectActsExist
  neverDoEvilSoGoodMayResult := M.neverDoEvilSoGoodMayResult

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
`CanonicalMoralActsModel` directly entails Blind Track A's *In Brief* propositions
`1757`, `1759`, `1760`, and `1761`.
-/
theorem canonical_entails_blindA (M : CanonicalMoralActsModel) :
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1757 (canonicalToBlindA M) ∧
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1759 (canonicalToBlindA M) ∧
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1760 (canonicalToBlindA M) ∧
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1761 (canonicalToBlindA M) :=
  ⟨FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.body_directly_entails_inBrief1757 (canonicalToBlindA M),
   FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.body_directly_entails_inBrief1759 (canonicalToBlindA M),
   FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.body_directly_entails_inBrief1760 (canonicalToBlindA M),
   FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.body_directly_entails_inBrief1761 (canonicalToBlindA M)⟩

/--
@provenance ccc_id=1751 span=111..264 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
`CanonicalMoralActsModel` plus `IP-040` entails Blind Track A's `InBrief1758`.
-/
theorem canonical_entails_blindA_inBrief1758 (M : CanonicalMoralActsModel)
    (hIP040 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectConformityGoodEvilBridge
      M.Object M.objectConformsToTrueGood M.objectJudgedGood M.objectJudgedEvil) :
    FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1758 (canonicalToBlindA M) :=
  FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.body_entails_inBrief1758 (canonicalToBlindA M)
    { conformityJudgedGood := hIP040.conformityJudgedGood
      nonConformityJudgedEvil := hIP040.nonConformityJudgedEvil }

private def adjGoodConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def adjGoodEnd : IntentionEnd :=
  { targetLabel := "helpNeighbor"
    conformsToTrueGood := true
    orderedToUltimateEnd := true
    isIntrinsicallyEvil := false }

private def adjVaingloryEnd : IntentionEnd :=
  { targetLabel := "boastBeforeMen"
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := false }

private def adjAlmsgivingObject : MoralObject :=
  { objectLabel := "almsgiving"
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def adjCalumnyObject : MoralObject :=
  { objectLabel := "calumnyOrCondemningInnocent"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def adjTheftObject : MoralObject :=
  { objectLabel := "theft"
    conformsToTrueGood := false
    intrinsicallyEvil := false
    intrinsicallyDisordered := true }

private def adjFittingContext : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "ordinaryNeed"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def adjConsequenceContext : MoralCircumstance :=
  { kind := .consequence
    circumstanceLabel := "collateralOutcome"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def adjFearOfDeathDuress : MoralCircumstance :=
  { kind := .pressureOrDuress
    circumstanceLabel := "fearOfDeath"
    isFitting := false
    hasGoodConsequence := false
    responsibilityModifier := .diminished }

private def adjMixedIntentionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := adjGoodConscience
    object := adjAlmsgivingObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := adjGoodEnd
            secondaryEnds := [adjVaingloryEnd]
            directedToEcclesialAct := false } }
    circumstances := [adjFittingContext] }

private def adjTheftUnpressuredAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := adjGoodConscience
    object := adjTheftObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := adjVaingloryEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [adjFittingContext] }

private def adjTheftUnderDuressAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := adjGoodConscience
    object := adjTheftObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := adjVaingloryEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [adjFearOfDeathDuress] }

private def adjProbeActForObject (o : MoralObject) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := adjGoodConscience
    object := o
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := adjGoodEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [adjFittingContext] }

private theorem kernelModifiesAgentResponsibility (a : MoralAct) (hev : a.evaluateObjective = .morallyEvil) :
    (a.circumstances.any (fun c => c.responsibilityModifier == .negated) = true →
      a.evaluateSubjectiveCulpability ≠ .fullCulpability) ∧
    (a.circumstances.any (fun c => c.responsibilityModifier == .diminished) = true →
      a.evaluateSubjectiveCulpability ≠ .fullCulpability) := by
  have hbne : (ObjectiveMorality.morallyEvil != ObjectiveMorality.morallyEvil) = false := rfl
  refine ⟨?_, ?_⟩
  · intro hmem hfull
    simp only [MoralAct.evaluateSubjectiveCulpability, hev, hbne,
      Bool.false_eq_true, ite_false] at hfull
    cases hign : a.conscience.invincibleIgnorance && !a.conscience.culpableNegligence
    · simp [hign, hmem] at hfull
    · simp [hign] at hfull
  · intro hmem hfull
    simp only [MoralAct.evaluateSubjectiveCulpability, hev, hbne,
      Bool.false_eq_true, ite_false] at hfull
    cases hign : a.conscience.invincibleIgnorance && !a.conscience.culpableNegligence
    · cases hneg : a.circumstances.any (fun c => c.responsibilityModifier == .negated)
      · simp [hign, hneg, hmem] at hfull
      · simp [hign, hneg] at hfull
    · simp [hign] at hfull

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Lift Blind Track B's `(MoralActionSystem, MoralityBody S)` together with `IP-045`
and baptismal validity predicates into `CanonicalMoralActsModel`.
-/
def blindBToCanonical
    (S : FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralActionSystem)
    (hB : FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralityBody S)
    (actPermitted : FormalCCC.Kernel.MoralAct → FormalCCC.Kernel.IntentionEnd → Prop)
    (hIP045 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.CircumstantialMeansEndProhibitionBridge
      FormalCCC.Kernel.MoralAct FormalCCC.Kernel.IntentionEnd
      (fun a => a.isDeliberate = true ∧ a.intention.voluntary.isDeliberate = true)
      (fun a => a.evaluateObjective = .morallyGood)
      (fun e => e.isGood = true)
      actPermitted)
    (hasValidBMF : FormalCCC.Kernel.MoralAct → Prop)
    (isBapValid : FormalCCC.Kernel.MoralAct → Prop) :
    CanonicalMoralActsModel where
  Act := FormalCCC.Kernel.MoralAct
  Object := FormalCCC.Kernel.MoralObject
  End := FormalCCC.Kernel.IntentionEnd
  Circumstance := FormalCCC.Kernel.MoralCircumstance
  isDeliberate := fun a => a.isDeliberate = true ∧ a.intention.voluntary.isDeliberate = true
  freelyChosenFromConscience := fun a => a.isDeliberate = true
  freedomMakesMoralSubject := S.freedomMakesMoralSubject
  isHumanAct := S.isHumanAct
  isAuthorOfActs := S.isAuthorOfActs
  actObject := fun a => a.object
  actPrimaryEnd := fun a => a.intention.voluntary.primaryEnd
  actEnds := fun a => a.intention.voluntary.allEnds
  actCircumstances := fun a => a.circumstances
  isMorallyGood := fun a => a.evaluateObjective = .morallyGood
  isMorallyEvil := fun a => a.evaluateObjective = .morallyEvil
  objectConformsToTrueGood := fun o => o.conformsToTrueGood = true
  reasonJudgesObjectConforms := fun o b => S.reasonJudgesConformityWithTrueGood o = b
  objectJudgedGood := fun o => S.reasonJudgesObjectGoodOrEvil o = true
  objectJudgedEvil := fun o => S.reasonJudgesObjectGoodOrEvil o = false
  objectSpecifyingAct := fun o a =>
    S.willDirectsToObject a o ∧
    S.objectSpecifiesWilling a (S.reasonJudgesConformityWithTrueGood o)
  objectIsGoodInItself := fun o => o.isGood = true
  objectIsIntrinsicallyDisordered := fun o => o.isIntrinsicallyDisordered = true
  objectiveNormsExpressRationalOrder := S.objectiveNormsExpressRationalOrder
  conscienceAttestsRationalOrder := S.conscienceAttestsRationalOrder
  endIsGood := fun e => e.isGood = true
  allEndsGood := fun a => a.intention.isGood = true
  intentionResidesInSubject := fun a => S.intentionResidesInSubject a.intention
  intentionOrientsMultipleActsToUltimateEnd := S.intentionOrientsMultipleActsToUltimateEnd
  endOrderedToUltimateEnd := fun e => e.orderedToUltimateEnd = true
  circumstanceIsFitting := fun c => c.isFitting = true
  circumstanceIncludesConsequence := S.circumstanceIncludesConsequences
  allCircumstancesFitting := fun a => a.allCircumstancesFitting = true
  degreeEffectOfCircumstances := S.degreeEffectOfCircumstances
  agentResponsibility := fun a =>
    match a.evaluateSubjectiveCulpability with
    | .nonImputable => .negated
    | .diminishedImputability => .diminished
    | .fullCulpability => .none
  isMoralSource := fun _ => S.threeSourcesAreConstitutive
  alwaysWrongToChoose := fun o => o.isIntrinsicallyDisordered = true
  entailsWillDisorder := S.choosingIntrinsicEvilEntailsWillDisorder
  alwaysGravelyIllicitByObject := fun o => o.intrinsicallyEvil = true
  actPermittedAsMeansToGoodResult := actPermitted
  actionJustifiedByGoodIntention := S.actionJustifiedByGoodIntention
  judgeSolelyByIntentionOrCircumstancesValid := ¬ S.rejectsProportionalismAndSituationalism
  toKernelAct := id
  actIntention := fun a => a.intention.voluntary
  actDoubleEffect := fun a =>
    { chosenObjectGoodOrNeutral := a.object.isGood
      evilEffectUnintendedSideEffect := a.allCircumstancesFitting
      goodEffectNotViaEvilMeans := !a.object.isIntrinsicallyDisordered
      proportionatelyGraveReason := a.intention.isGood }
  hasValidBaptismMatterAndForm := hasValidBMF
  isBaptismSacramentValid := isBapValid
  deliberateImpliesChosenFromConscience := fun _ h => h.1
  deliberateBivalent := fun a h => by
    refine ⟨deliberate_act_bivalent a h.1, ?_⟩
    intro ⟨hg, he⟩
    rw [hg] at he
    cases he
  freedomFoundsSubject := hB.subject.freedomFoundsSubject
  deliberateAuthorship := fun f a ha hf => hB.subject.deliberateAuthorship f a ha.1 hf
  humanActRequiresFreedomAndConscience := hB.subject.humanActRequiresFreedomAndConscience
  threeSourcesAreConstitutive := fun _ => hB.sourcesAndObject.sourcesConstituteMorality
  objectReasonJudgmentConformity := fun a _ => by
    have hspec := (hB.sourcesAndObject.objectSpecifiesWillingByTrueGoodConformity a).1
    refine ⟨⟨fun ht => by rw [← hspec, ht], fun hc => by rw [hspec, hc]⟩, ⟨?_, ?_⟩⟩
    · intro hf htrue
      rw [hspec, htrue] at hf
      cases hf
    · intro hntrue
      cases hc : a.object.conformsToTrueGood
      · rw [hspec, hc]
      · exact False.elim (hntrue hc)
  objectSpecifiesActOfWill := fun a hdel =>
    ⟨hB.sourcesAndObject.willDirectsToChosenObject a hdel.1,
     (hB.sourcesAndObject.objectSpecifiesWillingByTrueGoodConformity a).2⟩
  nonConformingObjectBlocksGoodAct := fun a hdel hnon hg => by
    simp only [MoralAct.evaluateObjective, hdel.1, Bool.not_true, Bool.false_eq_true, ite_false] at hg
    split at hg
    · rename_i hint
      simp only [MoralAct.isIntegralGood, MoralObject.isGood, Bool.and_eq_true] at hint
      exact hnon hint.1.1.2.1.1
    · cases hg
  rationalOrderAttestedByConscience := hB.sourcesAndObject.rationalOrderAttestedByConscience
  primaryEndInActEnds := fun _ => List.mem_cons_self
  allEndsGoodCharacterization := fun a hdel => by
    simp only [MoralIntention.isGood, VoluntaryIntention.allEndsGood, hdel.2, Bool.true_and,
      List.all_eq_true]
  multipleSimultaneousIntentionsPossible := by
    refine ⟨adjMixedIntentionAct, ⟨rfl, rfl⟩, ?_⟩
    decide
  intentionSubjectAndUltimateEnd :=
    ⟨fun a _ => hB.intentionAndMeans.residesInSubject a.intention,
     hB.intentionAndMeans.orientsMultipleActsToUltimateEnd⟩
  goodIntentionCannotRedeemDisorderedObject := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good a hdel.1 hdis
  endDoesNotJustifyMeans := fun a hdel hdis _ _ hg => by
    have hev := intrinsic_evil_object_never_good a hdel.1 hdis
    rw [hev] at hg
    cases hg
  addedBadIntentionCorruptsGoodObject := fun a e hdel _ hmem hbad => by
    have hnot : e.isGood = false := by
      cases he : e.isGood
      · rfl
      · exact False.elim (hbad he)
    have hallFalse : a.intention.voluntary.allEndsGood = false := by
      cases heq : a.intention.voluntary.allEndsGood
      · rfl
      · have htrue := List.all_eq_true.mp (by
          simpa [VoluntaryIntention.allEndsGood, hdel.2] using heq) e hmem
        rw [hnot] at htrue
        cases htrue
    have hi : a.intention.isGood = false := hallFalse
    simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel.1, hi]
  circumstancesIncludeConsequences :=
    ⟨adjConsequenceContext, (hB.circumstances.circumstancesSecondaryWithConsequences adjConsequenceContext).2 rfl⟩
  circumstancesModulateDegree := hB.circumstances.modifiesMoralDegree
  circumstancesModifyResponsibilityWithoutChangingObject := by
    refine ⟨adjTheftUnpressuredAct, adjTheftUnderDuressAct, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ?_⟩
    decide
  circumstancesCannotRedeemIntrinsicEvil := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good a hdel.1 hdis
  goodActRequiresAllThreeSources := fun a _ hg =>
    hB.integralAndIntrinsic.goodActRequiresAllThreeTogether a hg
  evilEndCorruptsGoodObject := fun a hdel hobj hnotEnds => by
    have hi : a.intention.isGood = false := by
      cases hg : a.intention.isGood
      · rfl
      · exact False.elim (hnotEnds hg)
    exact hB.integralAndIntrinsic.evilEndCorruptsGoodObject a hdel.1 hobj hi
  disorderedObjectVitiatesAct := fun a hdel hdis =>
    intrinsic_evil_object_never_good a hdel.1 hdis
  alwaysWrongConcreteActsEntailWillDisorder := by
    rcases hB.integralAndIntrinsic.concreteAlwaysWrongActsEntailWillDisorder with ⟨⟨o, ho⟩, hall⟩
    refine ⟨⟨o, ho, (hall o ho).1, ho⟩, ?_⟩
    intro o' ho'
    have hpair := hall o' ho'
    refine ⟨ho', hpair.1, ?_⟩
    intro htrue
    rw [htrue] at hpair
    cases hpair.2
  errorToJudgeSolelyByIntentionOrCircumstances := fun hnot =>
    hnot hB.integralAndIntrinsic.errorToJudgeByIntentionOrCircumstancesOnly
  alwaysGravelyIllicitByObjectActsExist := by
    have hall := hB.integralAndIntrinsic.concreteAlwaysWrongActsEntailWillDisorder.2 adjCalumnyObject rfl
    refine ⟨adjCalumnyObject, rfl, rfl, hall.1, rfl, ?_⟩
    intro a hdel hobj
    apply hB.integralAndIntrinsic.gravelyIllicitByObjectIndependentlyOfContext a hdel.1
    rw [hobj]
    rfl
  gravelyIllicitObjectsAreAlwaysEvil := fun a hdel hor => by
    apply hB.integralAndIntrinsic.gravelyIllicitByObjectIndependentlyOfContext a hdel.1
    rcases hor with hevil | hdis
    · simp [MoralObject.isIntrinsicallyDisordered, hevil]
    · exact hdis
  neverDoEvilSoGoodMayResult := fun a goodEnd hdel hevil hend hperm => by
    have hgood := hIP045.permittedAsMeansRequiresMorallyGood a goodEnd hdel hend hperm
    rw [hgood] at hevil
    cases hevil

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Bidirectional coincidence between Blind B's *In Brief* bundle (`InBrief1757..1761 S`)
and `CanonicalMoralActsModel`'s *In Brief* bundle (`InBrief1757..1761 C`) under
`blindBToCanonical` and `hBridgeB`.
-/
theorem blindB_and_blindA_coincide_on_inBrief
    (S : FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralActionSystem)
    (hB : FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralityBody S)
    (actPermitted : FormalCCC.Kernel.MoralAct → FormalCCC.Kernel.IntentionEnd → Prop)
    (hIP045 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.CircumstantialMeansEndProhibitionBridge
      FormalCCC.Kernel.MoralAct FormalCCC.Kernel.IntentionEnd
      (fun a => a.isDeliberate = true ∧ a.intention.voluntary.isDeliberate = true)
      (fun a => a.evaluateObjective = .morallyGood)
      (fun e => e.isGood = true)
      actPermitted)
    (hasValidBMF : FormalCCC.Kernel.MoralAct → Prop)
    (isBapValid : FormalCCC.Kernel.MoralAct → Prop)
    (hBridgeB : S.objectiveNormsExpressRationalOrder →
      ∀ o : FormalCCC.Kernel.MoralObject,
        S.reasonJudgesObjectGoodOrEvil o = S.reasonJudgesConformityWithTrueGood o) :
    let C := blindBToCanonical S hB actPermitted hIP045 hasValidBMF isBapValid
    (FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.InBrief1757 S ∧
     FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.InBrief1758 S ∧
     FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.InBrief1759 S ∧
     FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.InBrief1760 S ∧
     FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.InBrief1761 S) ↔
    (InBrief1757 C ∧ InBrief1758 C ∧ InBrief1759 C ∧ InBrief1760 C ∧ InBrief1761 C) := by
  intro C
  have hB1757 := FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.body_entails_inBrief_1757 S hB
  have hB1758 := FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.body_entails_inBrief_1758 S hB hBridgeB
  have hB1759 := FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.body_entails_inBrief_1759 S hB
  have hB1760 := FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.body_entails_inBrief_1760 S hB
  have hB1761 := FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.body_entails_inBrief_1761 S hB
  have hIP040_C : ObjectConformityGoodEvilBridge
      FormalCCC.Kernel.MoralObject
      (fun o : MoralObject => o.conformsToTrueGood = true)
      (fun o : MoralObject => S.reasonJudgesObjectGoodOrEvil o = true)
      (fun o : MoralObject => S.reasonJudgesObjectGoodOrEvil o = false) :=
    { conformityJudgedGood := fun o hc => by
        have heq := hBridgeB hB.sourcesAndObject.rationalOrderAttestedByConscience.1 o
        have hspec := (hB.sourcesAndObject.objectSpecifiesWillingByTrueGoodConformity (adjProbeActForObject o)).1
        rw [heq]
        change S.reasonJudgesConformityWithTrueGood (adjProbeActForObject o).object = true
        rw [hspec]
        exact hc
      nonConformityJudgedEvil := fun o hnc => by
        have heq := hBridgeB hB.sourcesAndObject.rationalOrderAttestedByConscience.1 o
        have hspec := (hB.sourcesAndObject.objectSpecifiesWillingByTrueGoodConformity (adjProbeActForObject o)).1
        rw [heq]
        change S.reasonJudgesConformityWithTrueGood (adjProbeActForObject o).object = false
        rw [hspec]
        cases hconf : o.conformsToTrueGood
        · exact hconf
        · exact False.elim (hnc hconf)
      goodEvilExclusive := fun o ⟨h1, h2⟩ => by
        rw [h1] at h2
        cases h2 }
  have hIP041_C : EvilActionTaxonomyBridge
      FormalCCC.Kernel.MoralAct FormalCCC.Kernel.MoralObject
      (fun a : MoralAct => a.isDeliberate = true ∧ a.intention.voluntary.isDeliberate = true)
      (fun a : MoralAct => a.object)
      (fun o : MoralObject => o.isGood = true)
      (fun a : MoralAct => a.intention.isGood = true)
      (fun a : MoralAct => a.allCircumstancesFitting = true)
      (fun a : MoralAct => a.evaluateObjective = .morallyEvil) :=
    { defectInAnySourceYieldsEvil := fun a hdel hdef => by
        have ho : a.object.isGood = false ∨ a.intention.isGood = false ∨ a.allCircumstancesFitting = false := by
          rcases hdef with h1 | h2 | h3
          · left
            cases hb : a.object.isGood
            · rfl
            · exact False.elim (h1 hb)
          · right; left
            cases hb : a.intention.isGood
            · rfl
            · exact False.elim (h2 hb)
          · right; right
            cases hb : a.allCircumstancesFitting
            · rfl
            · exact False.elim (h3 hb)
        rcases ho with h1 | h2 | h3
        · simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel.1, h1]
        · simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel.1, h2]
        · simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel.1, h3] }
  have hIP042_C : ObjectiveJustificationCoherenceBridge
      FormalCCC.Kernel.MoralAct
      (fun a : MoralAct => a.evaluateObjective = .morallyGood)
      S.actionJustifiedByGoodIntention :=
    { objectiveJustificationRequiresGoodAct :=
        hB.integralAndIntrinsic.objectiveJustificationRequiresGoodness }
  have hC1757 := adjudicated_entails_inBrief1757 C
  have hC1758 := adjudicated_entails_inBrief1758 C hIP040_C
  have hC1759 := adjudicated_entails_inBrief1759 C hIP041_C hIP042_C
  have hC1760 := adjudicated_entails_inBrief1760 C
  have hC1761 := adjudicated_entails_inBrief1761 C
  exact
    ⟨fun _ => ⟨hC1757, hC1758, hC1759, hC1760, hC1761⟩,
     fun _ => ⟨hB1757, hB1758, hB1759, hB1760, hB1761⟩⟩

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Embed `CanonicalMoralActsModel` along `ofKernel : MoralAct → M.Act` into Blind
Track B's `MoralActionSystem`.
-/
def canonicalToBlindBSystem (M : CanonicalMoralActsModel)
    (ofKernel : FormalCCC.Kernel.MoralAct → M.Act) :
    FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralActionSystem where
  freedomMakesMoralSubject := M.freedomMakesMoralSubject
  isHumanAct := fun f a =>
    M.isHumanAct f (ofKernel a) ∧
    f.isAuthenticExercise = true ∧
    a.isDeliberate = true ∧
    a.followedConscienceJudgment = true ∧
    a.conscience.followsJudgmentInGoodFaith = true
  isAuthorOfActs := fun f a => M.isAuthorOfActs f (ofKernel a)
  moralityDependsOnThreeSources := fun a s =>
    (a.isDeliberate = true → M.isMorallyGood (ofKernel a) ∨ M.isMorallyEvil (ofKernel a)) ∧
    s = FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.sourcesOfAct a
  threeSourcesAreConstitutive :=
    ∀ k : FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.MoralSourceKind, M.isMoralSource k
  objectIsMatterOfAct := fun o => o.objectLabel = o.objectLabel
  willDirectsToObject := fun a o => M.isDeliberate (ofKernel a) ∧ o = a.object
  reasonJudgesConformityWithTrueGood := fun o => o.conformsToTrueGood
  reasonJudgesObjectGoodOrEvil := fun o => o.conformsToTrueGood
  objectSpecifiesWilling := fun a b => b = a.object.conformsToTrueGood
  objectiveNormsExpressRationalOrder := M.objectiveNormsExpressRationalOrder
  conscienceAttestsRationalOrder := M.conscienceAttestsRationalOrder
  intentionResidesInSubject := fun i => i = i
  intentionVoluntarySourceByEnd := fun i => i = i
  intentionAimsAtAnticipatedGood := fun e => e = e
  intentionOrientsMultipleActsToUltimateEnd := fun _ e => e.orderedToUltimateEnd = true
  supportsMultipleIntentions := fun a => !a.intention.voluntary.secondaryEnds.isEmpty = true
  circumstancesAreSecondary := fun c => c = c
  circumstanceIncludesConsequences := fun c => c.kind = .consequence
  degreeEffectOfCircumstances := fun cs =>
    if cs.isEmpty then .neutral
    else if cs.all (·.isFitting) then .increases
    else .diminishes
  rejectsProportionalismAndSituationalism := ¬ M.judgeSolelyByIntentionOrCircumstancesValid
  choosingIntrinsicEvilEntailsWillDisorder := fun o => o.isIntrinsicallyDisordered = true
  actionJustifiedByGoodIntention := fun a => M.actionJustifiedByGoodIntention (ofKernel a)

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Any `CanonicalMoralActsModel` aligned with `Kernel.Deontic.MoralAct` along
`ofKernel` and equipped with `IP-042` (`ObjectiveJustificationCoherenceBridge`)
satisfies Blind Track B's full `MoralityBody`.
-/
theorem canonical_kernel_entails_blindB (M : CanonicalMoralActsModel)
    (ofKernel : FormalCCC.Kernel.MoralAct → M.Act)
    (halign : ∀ a : FormalCCC.Kernel.MoralAct,
      (M.isMorallyGood (ofKernel a) ↔ a.evaluateObjective = .morallyGood) ∧
      (M.isMorallyEvil (ofKernel a) ↔ a.evaluateObjective = .morallyEvil) ∧
      (a.isDeliberate = true → M.isDeliberate (ofKernel a)))
    (hIP042 : FormalCCC.ImplicitPremises.MoralityOfHumanActs.ObjectiveJustificationCoherenceBridge
      M.Act M.isMorallyGood M.actionJustifiedByGoodIntention) :
    FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralityBody
      (canonicalToBlindBSystem M ofKernel) :=
  { subject :=
      { freedomFoundsSubject := M.freedomFoundsSubject
        deliberateAuthorship := fun f a ha hf =>
          M.deliberateAuthorship f (ofKernel a) ((halign a).2.2 ha) hf
        humanActRequiresFreedomAndConscience := fun _ _ h => h.2
        humanActsEitherGoodOrEvil := deliberate_act_bivalent }
    sourcesAndObject :=
      { moralityDependsOnSources := fun a =>
          ⟨fun ha => (M.deliberateBivalent (ofKernel a) ((halign a).2.2 ha)).1, rfl⟩
        sourcesConstituteMorality := M.threeSourcesAreConstitutive
        willDirectsToChosenObject := fun a ha => ⟨(halign a).2.2 ha, rfl⟩
        objectIsMatter := fun _ => rfl
        objectSpecifiesWillingByTrueGoodConformity := fun _ => ⟨rfl, rfl⟩
        rationalOrderAttestedByConscience := M.rationalOrderAttestedByConscience }
    intentionAndMeans :=
      { residesInSubject := fun _ => rfl
        voluntarySourceByEnd := fun _ => rfl
        aimsAtAnticipatedGood := fun _ => rfl
        orientsMultipleActsToUltimateEnd := fun _ _ he => he
        multipleIntentionsPossible := fun _ hm => hm
        goodIntentionCannotJustifyDisorderedObject := fun a hdel hdis _ => by
          have hev := intrinsic_evil_object_never_good a hdel hdis
          refine ⟨hev, ?_⟩
          intro hjust
          have hgood : a.evaluateObjective = .morallyGood :=
            (halign a).1.mp (hIP042.objectiveJustificationRequiresGoodAct (ofKernel a) hjust)
          rw [hev] at hgood
          cases hgood
        endDoesNotJustifyMeans := DoubleEffectBoundary.chosen_evil_means_inadmissible
        innocentCondemnationNeverJustifiedByGoodOutcome := fun a hdel hdis _ =>
          intrinsic_evil_object_never_good a hdel hdis
        addedBadIntentionCorruptsGoodAct := fun a _ hmem hdel hbad =>
          evil_secondary_intention_corrupts_act a hdel hmem hbad }
    circumstances :=
      { circumstancesSecondaryWithConsequences := fun _ => ⟨rfl, fun h => h⟩
        modifiesMoralDegree := by
          refine ⟨[], [adjFittingContext], ?_⟩
          simp [canonicalToBlindBSystem, adjFittingContext]
        modifiesAgentResponsibility := kernelModifiesAgentResponsibility
        circumstancesCannotMakeEvilGood := fun a hdel hdis _ =>
          intrinsic_evil_object_never_good a hdel hdis }
    integralAndIntrinsic :=
      { goodActRequiresAllThreeTogether := fun a hgood => by
          cases hdel : a.isDeliberate with
          | false => simp [MoralAct.evaluateObjective, hdel] at hgood
          | true =>
            simp only [MoralAct.evaluateObjective, hdel, Bool.not_true,
              Bool.false_eq_true, ite_false] at hgood
            cases hint : a.isIntegralGood with
            | false => simp [hint] at hgood
            | true =>
              simp only [MoralAct.isIntegralGood, hdel, Bool.true_and,
                Bool.and_eq_true] at hint
              exact ⟨hint.1.1, hint.1.2, hint.2⟩
        evilEndCorruptsGoodObject := fun a hdel _ hbad => by
          simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel, hbad]
        objectAloneCanVitiateAct := fun a hdel hbad => by
          simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel, hbad]
        concreteAlwaysWrongActsEntailWillDisorder :=
          ⟨⟨adjCalumnyObject, rfl⟩,
           fun _ hdis => ⟨hdis, intrinsic_disorder_not_good_object hdis⟩⟩
        errorToJudgeByIntentionOrCircumstancesOnly :=
          M.errorToJudgeSolelyByIntentionOrCircumstances
        gravelyIllicitByObjectIndependentlyOfContext := fun a hdel hdis =>
          intrinsic_evil_object_never_good a hdel hdis
        neverDoEvilForGoodResult := fun a hdel hdis _ _ =>
          intrinsic_evil_object_never_good a hdel hdis
        objectiveJustificationRequiresGoodness := fun a hjust =>
          (halign a).1.mp (hIP042.objectiveJustificationRequiresGoodAct (ofKernel a) hjust) } }

end FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs
