import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic

/-!
Blind Autoformalizer A (`Track A`) formalization of Pilot 3 (`P3_05_MoralityOfHumanActs`):
- Body doctrine: `CCC 1749..1756`
- *In Brief* summary propositions: `CCC 1757..1761`

Epistemically isolated from Track B and Adjudicated modules.
Grounded in `FormalCCC.Kernel.Core` and `FormalCCC.Kernel.Deontic` with explicit
bridge parameters wherever *In Brief* summaries or cross-cluster principles
(e.g., object conformity-to-goodness bivalence, *bonum ex integra causa* sufficiency,
`CCC 1793` invincible ignorance, or `CCC 2263` double effect) go beyond the literal
Body assertions of `CCC 1749..1756`.
-/

namespace FormalCCC.BlindA.Pillar3.MoralityOfHumanActs

open FormalCCC.Kernel
open FormalCCC.Structure

/--
@provenance ccc_id=1750 span=39..261 register=R3_DEONTIC
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
The three constitutive sources of the morality of human acts (`CCC 1750, 1757`).
-/
inductive MoralSourceKind where
  | objectChosen
  | intentionEnd
  | circumstances
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Body doctrine structure for `P3_05_MoralityOfHumanActs` (`CCC 1749..1756`).
Strictly records only what `1749..1756` states (e.g., `1755` states that a morally
good act *requires* goodness of all three sources, without quietly baking in the
converse sufficiency claim or equating `1751`'s conformity-to-true-good wording
with `1758`'s object-good/evil phrasing).
-/
structure MoralActsBodyDoctrine where
  Act : Type
  Object : Type
  End : Type
  Circumstance : Type
  isDeliberate : Act → Prop
  freelyChosenFromConscience : Act → Prop
  actObject : Act → Object
  actPrimaryEnd : Act → End
  actEnds : Act → List End
  actCircumstances : Act → List Circumstance
  isMorallyGood : Act → Prop
  isMorallyEvil : Act → Prop
  objectConformsToTrueGood : Object → Prop
  reasonJudgesObjectConforms : Object → Bool → Prop
  objectJudgedGood : Object → Prop
  objectJudgedEvil : Object → Prop
  objectSpecifyingAct : Object → Act → Prop
  objectIsGoodInItself : Object → Prop
  objectIsIntrinsicallyDisordered : Object → Prop
  endIsGood : End → Prop
  allEndsGood : Act → Prop
  circumstanceIsFitting : Circumstance → Prop
  allCircumstancesFitting : Act → Prop
  agentResponsibility : Act → ResponsibilityModifier
  isMoralSource : MoralSourceKind → Prop
  alwaysWrongToChoose : Object → Prop
  entailsWillDisorder : Object → Prop
  alwaysGravelyIllicitByObject : Object → Prop
  actPermittedAsMeansToGoodResult : Act → End → Prop
  judgeSolelyByIntentionOrCircumstancesValid : Prop
  /-- @provenance ccc_id=1749 span=0..225 register=R3_DEONTIC -/
  deliberateImpliesChosenFromConscience :
    ∀ a : Act, isDeliberate a → freelyChosenFromConscience a
  /-- @provenance ccc_id=1749 span=225..255 register=R3_DEONTIC -/
  deliberateBivalent :
    ∀ a : Act, isDeliberate a →
      (isMorallyGood a ∨ isMorallyEvil a) ∧ ¬ (isMorallyGood a ∧ isMorallyEvil a)
  /-- @provenance ccc_id=1750 span=0..261 register=R3_DEONTIC -/
  threeSourcesAreConstitutive :
    ∀ k : MoralSourceKind, isMoralSource k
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
  /-- @provenance ccc_id=1752 span=226..481 register=R3_DEONTIC -/
  primaryEndInActEnds :
    ∀ a : Act, actPrimaryEnd a ∈ actEnds a
  /-- @provenance ccc_id=1752 span=481..963 register=R3_DEONTIC -/
  allEndsGoodCharacterization :
    ∀ a : Act, isDeliberate a → (allEndsGood a ↔ (∀ e ∈ actEnds a, endIsGood e))
  /-- @provenance ccc_id=1752 span=817..963 register=R3_DEONTIC -/
  multipleSimultaneousIntentionsPossible :
    ∃ a : Act, isDeliberate a ∧ (actEnds a).length > 1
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
  /-- @provenance ccc_id=1754 span=312..463 register=R3_DEONTIC -/
  circumstancesCannotRedeemIntrinsicEvil :
    ∀ a : Act, isDeliberate a →
      objectIsIntrinsicallyDisordered (actObject a) →
      allCircumstancesFitting a →
      isMorallyEvil a
  /-- @provenance ccc_id=1754 span=85..312 register=R3_DEONTIC -/
  circumstancesModifyResponsibilityWithoutChangingObject :
    ∃ a1 a2 : Act, isDeliberate a1 ∧ isDeliberate a2 ∧
      actObject a1 = actObject a2 ∧
      agentResponsibility a1 ≠ agentResponsibility a2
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
    ∃ o : Object, alwaysWrongToChoose o ∧ entailsWillDisorder o ∧ objectIsIntrinsicallyDisordered o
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
  /-- @provenance ccc_id=1756 span=417..470 register=R3_DEONTIC -/
  neverDoEvilSoGoodMayResult :
    ∀ a : Act, ∀ goodEnd : End,
      isDeliberate a → isMorallyEvil a → endIsGood goodEnd →
      ¬ actPermittedAsMeansToGoodResult a goodEnd

/-!
### *In Brief* Target Propositions (`CCC 1757..1761`)
-/

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
*In Brief* predicate specification (`CCC 1757`): asserts that `M.isMoralSource`
holds for each constitutive determinant (`objectChosen`, `intentionEnd`, `circumstances`).
-/
structure InBrief1757 (M : MoralActsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1757 span=0..107 register=R3_DEONTIC -/
  objectIsSource : M.isMoralSource .objectChosen
  /-- @provenance ccc_id=1757 span=0..107 register=R3_DEONTIC -/
  intentionIsSource : M.isMoralSource .intentionEnd
  /-- @provenance ccc_id=1757 span=0..107 register=R3_DEONTIC -/
  circumstancesAreSource : M.isMoralSource .circumstances

/--
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
*In Brief* predicate specification (`CCC 1758`): for any deliberate act `a`,
`M.actObject a` specifies `a`, and rational conformity verdicts yield exhaustive
`objectJudgedGood` / `objectJudgedEvil` classification.
-/
structure InBrief1758 (M : MoralActsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1758 span=0..115 register=R3_DEONTIC -/
  objectSpecifiesAct :
    ∀ a : M.Act, M.isDeliberate a → M.objectSpecifyingAct (M.actObject a) a
  /-- @provenance ccc_id=1758 span=55..115 register=R3_DEONTIC -/
  reasonJudgesObjectGoodOrEvil :
    ∀ a : M.Act, M.isDeliberate a →
      (M.reasonJudgesObjectConforms (M.actObject a) true → M.objectJudgedGood (M.actObject a)) ∧
      (M.reasonJudgesObjectConforms (M.actObject a) false → M.objectJudgedEvil (M.actObject a)) ∧
      (M.objectJudgedGood (M.actObject a) ∨ M.objectJudgedEvil (M.actObject a))

/--
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
*In Brief* predicate specification (`CCC 1759`): neither possessing an `endIsGood`
witness nor appealing to a worthy purpose renders a morally evil or intrinsically
disordered deliberate act `isMorallyGood`.
-/
structure InBrief1759 (M : MoralActsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1759 span=0..110 register=R3_DEONTIC -/
  evilActionCannotBeJustifiedByGoodIntention :
    ∀ a : M.Act, M.isDeliberate a → M.isMorallyEvil a →
      ∀ e : M.End, M.endIsGood e → ¬ M.isMorallyGood a
  /-- @provenance ccc_id=1759 span=110..146 register=R3_DEONTIC -/
  endDoesNotJustifyMeans :
    ∀ a : M.Act, M.isDeliberate a →
      M.objectIsIntrinsicallyDisordered (M.actObject a) →
      ∀ goodEnd : M.End, M.endIsGood goodEnd → ¬ M.isMorallyGood a

/--
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
*In Brief* predicate specification (`CCC 1760`): any deliberate act satisfying
`M.isMorallyGood` must jointly satisfy `objectIsGoodInItself`, `allEndsGood`, and
`allCircumstancesFitting`.
-/
structure InBrief1760 (M : MoralActsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1760 span=0..102 register=R3_DEONTIC -/
  requiresObjectEndAndCircumstancesGood :
    ∀ a : M.Act, M.isDeliberate a → M.isMorallyGood a →
      M.objectIsGoodInItself (M.actObject a) ∧
      M.allEndsGood a ∧
      M.allCircumstancesFitting a

/--
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
*In Brief* predicate specification (`CCC 1761`): witnesses a prohibited moral object
(`alwaysWrongToChoose`, `entailsWillDisorder`, making deliberate instances `isMorallyEvil`)
and bars `actPermittedAsMeansToGoodResult` for any evil act.
-/
structure InBrief1761 (M : MoralActsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1761 span=0..131 register=R3_DEONTIC -/
  concreteAlwaysWrongActsEntailWillDisorder :
    ∃ o : M.Object, M.alwaysWrongToChoose o ∧ M.entailsWillDisorder o ∧
      (∀ a : M.Act, M.isDeliberate a → M.actObject a = o → M.isMorallyEvil a)
  /-- @provenance ccc_id=1761 span=131..184 register=R3_DEONTIC -/
  mayNotDoEvilSoGoodMayResult :
    ∀ a : M.Act, ∀ goodEnd : M.End,
      M.isDeliberate a → M.isMorallyEvil a → M.endIsGood goodEnd →
      ¬ M.actPermittedAsMeansToGoodResult a goodEnd

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Combined *In Brief* doctrinal summary bundle for `CCC 1757..1761`.
-/
structure MoralActsInBrief (M : MoralActsBodyDoctrine) : Prop where
  ib1757 : InBrief1757 M
  ib1758 : InBrief1758 M
  ib1759 : InBrief1759 M
  ib1760 : InBrief1760 M
  ib1761 : InBrief1761 M

/-!
### Explicit Bridge Premises Isolated Under the Anti-Smoothing Rule
-/

/--
@provenance ccc_id=1751 span=111..264 register=R3_DEONTIC
@provenance ccc_id=1758 span=55..115 register=R3_DEONTIC
Lexical/Scholastic bridge for `CCC 1758`: equates `1751`'s rational judgment of
"conformity / non-conformity with the true good" with `1758`'s judgment of
the chosen object as "good or evil" (blocking morally indifferent concrete chosen objects).
-/
structure ObjectConformityIsGoodOrEvilBridge (M : MoralActsBodyDoctrine) : Prop where
  conformityJudgedGood :
    ∀ o : M.Object, M.objectConformsToTrueGood o → M.objectJudgedGood o
  nonConformityJudgedEvil :
    ∀ o : M.Object, ¬ M.objectConformsToTrueGood o → M.objectJudgedEvil o

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
Scholastic *bonum ex integra causa* sufficiency bridge: upgrades `1755`'s one-way
necessary condition (`good → obj ∧ ends ∧ circ`) to a two-way equivalence
(`obj ∧ ends ∧ circ → good` for deliberate acts), matching `Kernel.MoralAct.isIntegralGood`.
-/
structure IntegralGoodnessSufficiencyBridge (M : MoralActsBodyDoctrine) : Prop where
  allThreeSourcesSufficeForGoodAct :
    ∀ a : M.Act, M.isDeliberate a →
      M.objectIsGoodInItself (M.actObject a) →
      M.allEndsGood a →
      M.allCircumstancesFitting a →
      M.isMorallyGood a

/--
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Cross-cluster conscience/culpability bridge (`CCC 1793`): links `1754` subjective
responsibility modification with `1793` inculpable invincible ignorance removing
subjective imputability without altering objective evil.
-/
structure InvincibleIgnoranceCrossClusterBridge (M : MoralActsBodyDoctrine) : Prop where
  inculpableIgnoranceNegatesImputability :
    ∀ (ka : MoralAct) (a : M.Act),
      M.isDeliberate a →
      M.isMorallyEvil a →
      ka.conscience.invincibleIgnorance = true →
      ka.conscience.culpableNegligence = false →
      M.agentResponsibility a = .negated

/--
@provenance ccc_id=1753 span=160..304 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..85 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Cross-cluster double-effect bridge (`CCC 2263`): distinguishes forbidden evil means
(`1753`) from collateral unintended side effects classified under circumstances (`1754`).
-/
structure DoubleEffectCrossClusterBridge (M : MoralActsBodyDoctrine) : Prop where
  collateralSideEffectDoesNotCorruptGoodObject :
    ∀ (d : DoubleEffectBoundary) (a : M.Act),
      d.isAdmissible = true →
      M.isDeliberate a →
      M.objectIsGoodInItself (M.actObject a) →
      M.allEndsGood a →
      M.allCircumstancesFitting a →
      M.isMorallyGood a

/-!
### Direct and Bridge-Parameterized *In Brief* Entailment Theorems
-/

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 1750` directly entails `1757`.
-/
theorem body_directly_entails_inBrief1757 (M : MoralActsBodyDoctrine) :
    InBrief1757 M :=
  { objectIsSource := M.threeSourcesAreConstitutive .objectChosen
    intentionIsSource := M.threeSourcesAreConstitutive .intentionEnd
    circumstancesAreSource := M.threeSourcesAreConstitutive .circumstances }

/--
@provenance ccc_id=1751 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Direct specification core of `CCC 1758`: the object chosen specifies the act of
willing by rational judgment of conformity vs. non-conformity to the true good.
-/
theorem body_directly_entails_inBrief1758_core (M : MoralActsBodyDoctrine) :
    (∀ a : M.Act, M.isDeliberate a → M.objectSpecifyingAct (M.actObject a) a) ∧
    (∀ a : M.Act, M.isDeliberate a →
      M.reasonJudgesObjectConforms (M.actObject a) true ∨
      M.reasonJudgesObjectConforms (M.actObject a) false) := by
  refine ⟨M.objectSpecifiesActOfWill, ?_⟩
  intro a hdel
  have hjud := M.objectReasonJudgmentConformity a hdel
  by_cases hc : M.objectConformsToTrueGood (M.actObject a)
  · left; exact hjud.1.mpr hc
  · right; exact hjud.2.mpr hc

/--
@provenance ccc_id=1751 span=111..264 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Full entailment of `CCC 1758`, explicitly isolating `ObjectConformityIsGoodOrEvilBridge`.
-/
theorem body_entails_inBrief1758 (M : MoralActsBodyDoctrine)
    (hbr : ObjectConformityIsGoodOrEvilBridge M) :
    InBrief1758 M := by
  refine { objectSpecifiesAct := M.objectSpecifiesActOfWill, reasonJudgesObjectGoodOrEvil := ?_ }
  intro a hdel
  have hjud := M.objectReasonJudgmentConformity a hdel
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    exact hbr.conformityJudgedGood (M.actObject a) (hjud.1.mp ht)
  · intro hf
    exact hbr.nonConformityJudgedEvil (M.actObject a) (hjud.2.mp hf)
  · by_cases hc : M.objectConformsToTrueGood (M.actObject a)
    · left; exact hbr.conformityJudgedGood (M.actObject a) hc
    · right; exact hbr.nonConformityJudgedEvil (M.actObject a) hc

/--
@provenance ccc_id=1749 span=225..255 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Direct entailment (zero external bridges) of `CCC 1759` from `1749` bivalence,
`1753` means-end asymmetry, and `1755` integral goodness.
-/
theorem body_directly_entails_inBrief1759 (M : MoralActsBodyDoctrine) :
    InBrief1759 M :=
  { evilActionCannotBeJustifiedByGoodIntention := fun a hdel hevil _ _ hgood =>
      (M.deliberateBivalent a hdel).2 ⟨hgood, hevil⟩
    endDoesNotJustifyMeans := M.endDoesNotJustifyMeans }

/--
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=312..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..304 register=R3_DEONTIC
Explicit source-level corollary of `CCC 1759`: neither a good intention nor fitting
circumstances can redeem an act whose object is intrinsically disordered or that retains
any evil secondary end or unfitting circumstance.
-/
theorem source_defects_never_redeemed_by_good_intention (M : MoralActsBodyDoctrine)
    (a : M.Act) (hdel : M.isDeliberate a) :
    (M.objectIsIntrinsicallyDisordered (M.actObject a) →
      M.isMorallyEvil a ∧ ¬ M.isMorallyGood a) ∧
    (¬ M.allEndsGood a → ¬ M.isMorallyGood a) ∧
    (¬ M.allCircumstancesFitting a → ¬ M.isMorallyGood a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdis
    have hev := M.disorderedObjectVitiatesAct a hdel hdis
    exact ⟨hev, fun hg => (M.deliberateBivalent a hdel).2 ⟨hg, hev⟩⟩
  · intro hbadEnd hgood
    exact hbadEnd (M.goodActRequiresAllThreeSources a hdel hgood).2.1
  · intro hbadCirc hgood
    exact hbadCirc (M.goodActRequiresAllThreeSources a hdel hgood).2.2

/--
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 1755` directly entails `1760`.
-/
theorem body_directly_entails_inBrief1760 (M : MoralActsBodyDoctrine) :
    InBrief1760 M :=
  { requiresObjectEndAndCircumstancesGood := M.goodActRequiresAllThreeSources }

/--
@provenance ccc_id=1755 span=304..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=220..470 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 1755..1756` directly entail `1761`.
-/
theorem body_directly_entails_inBrief1761 (M : MoralActsBodyDoctrine) :
    InBrief1761 M := by
  rcases M.alwaysGravelyIllicitByObjectActsExist with ⟨o, _, hwrong, hdis, _, hev⟩
  exact
    { concreteAlwaysWrongActsEntailWillDisorder := ⟨o, hwrong, hdis, hev⟩
      mayNotDoEvilSoGoodMayResult := M.neverDoEvilSoGoodMayResult }

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Master entailment theorem deriving `MoralActsInBrief M` (`CCC 1757..1761`) from
`MoralActsBodyDoctrine` (`CCC 1749..1756`) plus `ObjectConformityIsGoodOrEvilBridge`.
-/
theorem body_entails_moralActs_inBrief (M : MoralActsBodyDoctrine)
    (hbr : ObjectConformityIsGoodOrEvilBridge M) :
    MoralActsInBrief M :=
  { ib1757 := body_directly_entails_inBrief1757 M
    ib1758 := body_entails_inBrief1758 M hbr
    ib1759 := body_directly_entails_inBrief1759 M
    ib1760 := body_directly_entails_inBrief1760 M
    ib1761 := body_directly_entails_inBrief1761 M }

/-!
### Constructive Non-Trivial Model Witness Grounded in `Kernel.Deontic.MoralAct`
Proves `MoralActsBodyDoctrine` is constructively consistent and non-degenerate
(`|MoralAct| > 1`), while showing that `ObjectConformityIsGoodOrEvilBridge` is
genuinely unbaked when `objectJudgedGood` / `objectJudgedEvil` are left independent.
-/

private def sampleGoodConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def sampleGoodEnd : IntentionEnd :=
  { targetLabel := "helpNeighbor"
    conformsToTrueGood := true
    orderedToUltimateEnd := true
    isIntrinsicallyEvil := false }

private def sampleVaingloryEnd : IntentionEnd :=
  { targetLabel := "boastBeforeMen"
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := false }

private def sampleAlmsgivingObject : MoralObject :=
  { objectLabel := "almsgiving"
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def sampleCalumnyObject : MoralObject :=
  { objectLabel := "calumnyOrCondemningInnocent"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def sampleTheftObject : MoralObject :=
  { objectLabel := "theft"
    conformsToTrueGood := false
    intrinsicallyEvil := false
    intrinsicallyDisordered := true }

private def sampleFittingContext : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "ordinaryNeed"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def sampleFearOfDeathDuress : MoralCircumstance :=
  { kind := .pressureOrDuress
    circumstanceLabel := "fearOfDeath"
    isFitting := false
    hasGoodConsequence := false
    responsibilityModifier := .diminished }

private def witnessGoodAlmsgivingAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleGoodConscience
    object := sampleAlmsgivingObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := sampleGoodEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [sampleFittingContext] }

private def witnessMixedIntentionAlmsgivingAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleGoodConscience
    object := sampleAlmsgivingObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := sampleGoodEnd
            secondaryEnds := [sampleVaingloryEnd]
            directedToEcclesialAct := false } }
    circumstances := [sampleFittingContext] }

private def witnessCalumnyWithGoodEndAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := sampleGoodConscience
    object := sampleCalumnyObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := sampleGoodEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [sampleFittingContext] }

private def witnessTheftUnpressuredAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := sampleGoodConscience
    object := sampleTheftObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := sampleVaingloryEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [sampleFittingContext] }

private def witnessTheftUnderDuressAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := sampleGoodConscience
    object := sampleTheftObject
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd := sampleVaingloryEnd
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [sampleFearOfDeathDuress] }

private def kernelObjectConformity (o : MoralObject) : Prop :=
  o.conformsToTrueGood = true ∧ o.intrinsicallyEvil = false ∧ o.intrinsicallyDisordered = false

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Constructive inhabited model witness proving `MoralActsBodyDoctrine` is consistent
with `Kernel.Deontic.MoralAct` and non-trivial (`witnessGoodAlmsgivingAct ≠
witnessCalumnyWithGoodEndAct`), while leaving `InBrief1758` object-good/evil
terminology strictly unsmoothed (`False` when unbridged).
-/
def canonicalMoralActsBodyWitness : MoralActsBodyDoctrine where
  Act := MoralAct
  Object := MoralObject
  End := IntentionEnd
  Circumstance := MoralCircumstance
  isDeliberate := fun a => a.isDeliberate = true ∧ a.intention.voluntary.isDeliberate = true
  freelyChosenFromConscience := fun a => a.isDeliberate = true
  actObject := fun a => a.object
  actPrimaryEnd := fun a => a.intention.voluntary.primaryEnd
  actEnds := fun a => a.intention.voluntary.allEnds
  actCircumstances := fun a => a.circumstances
  isMorallyGood := fun a => a.evaluateObjective = .morallyGood
  isMorallyEvil := fun a => a.evaluateObjective = .morallyEvil
  objectConformsToTrueGood := kernelObjectConformity
  reasonJudgesObjectConforms := fun o b =>
    if b then kernelObjectConformity o else ¬ kernelObjectConformity o
  objectJudgedGood := fun _ => False
  objectJudgedEvil := fun _ => False
  objectSpecifyingAct := fun o a => a.object = o
  objectIsGoodInItself := fun o => o.isGood = true
  objectIsIntrinsicallyDisordered := fun o => o.isIntrinsicallyDisordered = true
  endIsGood := fun e => e.isGood = true
  allEndsGood := fun a => a.intention.isGood = true
  circumstanceIsFitting := fun c => c.isFitting = true
  allCircumstancesFitting := fun a => a.allCircumstancesFitting = true
  agentResponsibility := fun a =>
    match a.evaluateSubjectiveCulpability with
    | .nonImputable => .negated
    | .diminishedImputability => .diminished
    | .fullCulpability => .none
  isMoralSource := fun k =>
    k = .objectChosen ∨ k = .intentionEnd ∨ k = .circumstances
  alwaysWrongToChoose := fun o => o.isIntrinsicallyDisordered = true
  entailsWillDisorder := fun o => o.isIntrinsicallyDisordered = true
  alwaysGravelyIllicitByObject := fun o => o.intrinsicallyEvil = true
  actPermittedAsMeansToGoodResult := fun a _ => a.evaluateObjective = .morallyGood
  judgeSolelyByIntentionOrCircumstancesValid :=
    ∀ a : MoralAct,
      a.isDeliberate = true →
      a.intention.isGood = true →
      a.allCircumstancesFitting = true →
      a.evaluateObjective = .morallyGood
  deliberateImpliesChosenFromConscience := fun _ h => h.1
  deliberateBivalent := fun a h => by
    refine ⟨deliberate_act_bivalent a h.1, ?_⟩
    intro ⟨hg, he⟩
    rw [hg] at he
    cases he
  threeSourcesAreConstitutive := fun k => by
    cases k
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  objectReasonJudgmentConformity := fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  objectSpecifiesActOfWill := fun _ _ => rfl
  nonConformingObjectBlocksGoodAct := fun a hdel hnon hg => by
    simp only [MoralAct.evaluateObjective, hdel.1, Bool.not_true, Bool.false_eq_true, ite_false] at hg
    split at hg
    · rename_i hint
      simp only [MoralAct.isIntegralGood, MoralObject.isGood, Bool.and_eq_true,
        Bool.not_eq_true'] at hint
      exact hnon ⟨hint.1.1.2.1.1, hint.1.1.2.1.2, hint.1.1.2.2⟩
    · cases hg
  primaryEndInActEnds := fun _ => List.mem_cons_self
  allEndsGoodCharacterization := fun a hdel => by
    simp only [MoralIntention.isGood, VoluntaryIntention.allEndsGood, hdel.2, Bool.true_and,
      List.all_eq_true]
  multipleSimultaneousIntentionsPossible := by
    refine ⟨witnessMixedIntentionAlmsgivingAct, ⟨rfl, rfl⟩, ?_⟩
    decide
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
  circumstancesCannotRedeemIntrinsicEvil := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good a hdel.1 hdis
  circumstancesModifyResponsibilityWithoutChangingObject := by
    refine ⟨witnessTheftUnpressuredAct, witnessTheftUnderDuressAct,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ?_⟩
    decide
  goodActRequiresAllThreeSources := fun a hdel hg => by
    simp only [MoralAct.evaluateObjective, hdel.1, Bool.not_true, Bool.false_eq_true, ite_false] at hg
    split at hg
    · rename_i hint
      simp only [MoralAct.isIntegralGood, Bool.and_eq_true] at hint
      exact ⟨hint.1.1.2, hint.1.2, hint.2⟩
    · cases hg
  evilEndCorruptsGoodObject := fun a hdel _ hnotEnds => by
    have hi : a.intention.isGood = false := by
      cases hg : a.intention.isGood
      · rfl
      · exact False.elim (hnotEnds hg)
    simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdel.1, hi]
  disorderedObjectVitiatesAct := fun a hdel hdis =>
    intrinsic_evil_object_never_good a hdel.1 hdis
  alwaysWrongConcreteActsEntailWillDisorder := by
    refine ⟨sampleCalumnyObject, ?_, ?_, ?_⟩ <;> decide
  errorToJudgeSolelyByIntentionOrCircumstances := by
    intro hprop
    have hbad := hprop witnessCalumnyWithGoodEndAct rfl rfl rfl
    have hev : witnessCalumnyWithGoodEndAct.evaluateObjective = .morallyEvil :=
      intrinsic_evil_object_never_good witnessCalumnyWithGoodEndAct rfl rfl
    rw [hev] at hbad
    cases hbad
  alwaysGravelyIllicitByObjectActsExist := by
    refine ⟨sampleCalumnyObject, rfl, rfl, rfl, rfl, ?_⟩
    intro a hdel hobj
    apply intrinsic_evil_object_never_good a hdel.1
    rw [hobj]
    decide
  neverDoEvilSoGoodMayResult := fun a _ _ hev _ hperm => by
    rw [hev] at hperm
    cases hperm

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Non-triviality and Anti-Smoothing check on `canonicalMoralActsBodyWitness`:
distinct good, object-evil, mixed-intention-evil, and duress-diminished acts coexist;
direct *In Brief* propositions `1757`, `1759`, `1760`, `1761` hold constructively, while
`InBrief1758` fails without `ObjectConformityIsGoodOrEvilBridge`.
-/
theorem canonicalMoralActsBodyWitness_nontrivial_and_unsmoothed :
    witnessGoodAlmsgivingAct ≠ witnessCalumnyWithGoodEndAct ∧
    witnessGoodAlmsgivingAct.evaluateObjective = .morallyGood ∧
    witnessCalumnyWithGoodEndAct.evaluateObjective = .morallyEvil ∧
    witnessMixedIntentionAlmsgivingAct.evaluateObjective = .morallyEvil ∧
    witnessTheftUnderDuressAct.evaluateSubjectiveCulpability = .diminishedImputability ∧
    (InBrief1757 canonicalMoralActsBodyWitness ∧
     InBrief1759 canonicalMoralActsBodyWitness ∧
     InBrief1760 canonicalMoralActsBodyWitness ∧
     InBrief1761 canonicalMoralActsBodyWitness) ∧
    ¬ InBrief1758 canonicalMoralActsBodyWitness := by
  refine ⟨?_, rfl, rfl, rfl, rfl,
    ⟨body_directly_entails_inBrief1757 canonicalMoralActsBodyWitness,
     body_directly_entails_inBrief1759 canonicalMoralActsBodyWitness,
     body_directly_entails_inBrief1760 canonicalMoralActsBodyWitness,
     body_directly_entails_inBrief1761 canonicalMoralActsBodyWitness⟩, ?_⟩
  · intro h
    have hobj := congrArg (·.object.intrinsicallyEvil) h
    cases hobj
  · intro h1758
    have hjud := (h1758.reasonJudgesObjectGoodOrEvil witnessGoodAlmsgivingAct ⟨rfl, rfl⟩).2.2
    rcases hjud with hg | he
    · exact hg
    · exact he

end FormalCCC.BlindA.Pillar3.MoralityOfHumanActs
