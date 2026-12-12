import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic

/-!
Catalog of explicit Scholastic, lexical, and cross-cluster implicit background
premises uncovered during dual-blind adjudication of Pilot 3
(`P3_05_MoralityOfHumanActs`: `CCC 1749..1761`).

Reserved ID range for Pilot 3: `IP-040 .. IP-049` (populated `IP-040 .. IP-048`).
Every premise is declared as an explicit hypothesis `structure` (never a global
Lean `axiom`), and each is independently verified non-redundant via Z3
countermodels and consumed explicitly in `FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs`.
-/

namespace FormalCCC.ImplicitPremises.MoralityOfHumanActs

open FormalCCC.Kernel

/-! @implicit_premise id=IP-040 tradition="Aristotelian-Thomistic" bridges_ccc=[1751->1758] required_by=[MoralActsInBrief1758] rationale="CCC 1751 characterizes reason's judgment of the chosen object via conformity or non-conformity with the true good, whereas In Brief CCC 1758 summarizes this as judging the object good or evil; closing 1751->1758 requires mapping true-good conformity bijectively onto the good/evil partition without an indifferent middle." -/
structure ObjectConformityGoodEvilBridge
    (Object : Type)
    (conformsToTrueGood : Object → Prop)
    (objectJudgedGood : Object → Prop)
    (objectJudgedEvil : Object → Prop) : Prop where
  conformityJudgedGood :
    ∀ o : Object, conformsToTrueGood o → objectJudgedGood o
  nonConformityJudgedEvil :
    ∀ o : Object, ¬ conformsToTrueGood o → objectJudgedEvil o
  goodEvilExclusive :
    ∀ o : Object, ¬ (objectJudgedGood o ∧ objectJudgedEvil o)

/-- Derived bivalent partition of rational object judgment from `IP-040`. -/
theorem ObjectConformityGoodEvilBridge.partition
    {Object : Type}
    {conformsToTrueGood objectJudgedGood objectJudgedEvil : Object → Prop}
    (hbr : ObjectConformityGoodEvilBridge Object conformsToTrueGood objectJudgedGood objectJudgedEvil)
    (o : Object) :
    (objectJudgedGood o ∨ objectJudgedEvil o) ∧ ¬ (objectJudgedGood o ∧ objectJudgedEvil o) := by
  refine ⟨?_, hbr.goodEvilExclusive o⟩
  by_cases hc : conformsToTrueGood o
  · left; exact hbr.conformityJudgedGood o hc
  · right; exact hbr.nonConformityJudgedEvil o hc

/-! @implicit_premise id=IP-041 tradition="Aristotelian-Thomistic" bridges_ccc=[1749,1750,1753,1754,1755->1759] required_by=[MoralActsInBrief1759,CanonicalMoralActsModel] rationale="CCC 1753 bars good intentions from redeeming intrinsically disordered objects and 1755 enumerates evil ends and disordered objects, whereas In Brief CCC 1759 quantifies universally over every evil action. Closing the universal scope over actions evil by any source defect (including unfitting circumstances or consequences) requires Scholastic malum ex quocumque defectu completeness." -/
structure EvilActionTaxonomyBridge
    (Act Object : Type)
    (isDeliberate : Act → Prop)
    (actObject : Act → Object)
    (objectIsGoodInItself : Object → Prop)
    (allEndsGood : Act → Prop)
    (allCircumstancesFitting : Act → Prop)
    (isMorallyEvil : Act → Prop) : Prop where
  defectInAnySourceYieldsEvil :
    ∀ a : Act, isDeliberate a →
      (¬ objectIsGoodInItself (actObject a) ∨ ¬ allEndsGood a ∨ ¬ allCircumstancesFitting a) →
      isMorallyEvil a

/-! @implicit_premise id=IP-042 tradition="Aristotelian-Thomistic" bridges_ccc=[1753,1754,1756->1759] required_by=[MoralActsInBrief1759,BlindABlindBEquivalence] rationale="CCC 1759 excludes redeeming an objectively disordered act through a benevolent intention, whereas CCC 1754 distinguishes objective moral disorder from reduced subjective imputability. Closing 1759 without collapsing subjective mitigation into objective justification requires equating objective justification via good intention with objective moral goodness." -/
structure ObjectiveJustificationCoherenceBridge
    (Act : Type)
    (isMorallyGood : Act → Prop)
    (actionJustifiedByGoodIntention : Act → Prop) : Prop where
  objectiveJustificationRequiresGoodAct :
    ∀ a : Act, actionJustifiedByGoodIntention a → isMorallyGood a

/-- Combined with bivalence exclusivity, `IP-042` bars good intention from justifying any evil act. -/
theorem ObjectiveJustificationCoherenceBridge.evilNotJustified
    {Act : Type}
    {isMorallyGood isMorallyEvil actionJustifiedByGoodIntention : Act → Prop}
    (hbr : ObjectiveJustificationCoherenceBridge Act isMorallyGood actionJustifiedByGoodIntention)
    (hdisj : ∀ a : Act, ¬ (isMorallyGood a ∧ isMorallyEvil a))
    (a : Act) (hevil : isMorallyEvil a) :
    ¬ actionJustifiedByGoodIntention a := by
  intro hjust
  exact hdisj a ⟨hbr.objectiveJustificationRequiresGoodAct a hjust, hevil⟩

/-! @implicit_premise id=IP-043 tradition="Aristotelian-Thomistic" bridges_ccc=[1750,1755->1760] required_by=[MoralActsInBrief1760Biconditional,BlindABlindBEquivalence] rationale="CCC 1755 and 1760 state literally only the one-way necessary condition that a morally good act requires goodness of object, end, and circumstances together. Upgrading this to the Kernel.Deontic.MoralAct.isIntegralGood biconditional (BlindB) requires the Scholastic completeness principle bonum ex integra causa (Pseudo-Dionysius / Aquinas ST I-II q.18 a.4): goodness of all three sources suffices for a deliberate act to be morally good." -/
structure BonumExIntegraCausaSufficiencyBridge
    (Act Object : Type)
    (isDeliberate : Act → Prop)
    (actObject : Act → Object)
    (objectIsGoodInItself : Object → Prop)
    (allEndsGood : Act → Prop)
    (allCircumstancesFitting : Act → Prop)
    (isMorallyGood : Act → Prop) : Prop where
  allThreeSourcesSufficeForGoodAct :
    ∀ a : Act, isDeliberate a →
      objectIsGoodInItself (actObject a) →
      allEndsGood a →
      allCircumstancesFitting a →
      isMorallyGood a

/-- Derived biconditional equivalence for integral goodness when `1755` necessity is combined with `IP-043`. -/
theorem BonumExIntegraCausaSufficiencyBridge.iffOfNecessity
    {Act Object : Type}
    {isDeliberate : Act → Prop}
    {actObject : Act → Object}
    {objectIsGoodInItself : Object → Prop}
    {allEndsGood allCircumstancesFitting isMorallyGood : Act → Prop}
    (hnec : ∀ a : Act, isDeliberate a → isMorallyGood a →
      objectIsGoodInItself (actObject a) ∧ allEndsGood a ∧ allCircumstancesFitting a)
    (hsuff : BonumExIntegraCausaSufficiencyBridge Act Object isDeliberate actObject
      objectIsGoodInItself allEndsGood allCircumstancesFitting isMorallyGood)
    (a : Act) (hdelib : isDeliberate a) :
    isMorallyGood a ↔
      (objectIsGoodInItself (actObject a) ∧ allEndsGood a ∧ allCircumstancesFitting a) := by
  constructor
  · exact hnec a hdelib
  · intro ⟨ho, he, hc⟩
    exact hsuff.allThreeSourcesSufficeForGoodAct a hdelib ho he hc

/-! @implicit_premise id=IP-044 tradition="Aristotelian-Thomistic" bridges_ccc=[1749,1751,1752,1755] required_by=[ConcreteMoralIndifferenceRefutation,BlindABlindBEquivalence] rationale="CCC 1749 teaches every concrete deliberate human act is either good or evil (ruling out concrete moral indifference), while 1751 defines the object by conformity with true good and 1755 distinguishes objects good in themselves from disordered objects. Reconciling abstract act-species neutrality with concrete bivalence (Aquinas ST I-II q.18 a.8-9) requires identifying concrete object goodness-in-itself with conformity to true good and blocking disordered objects from conforming." -/
structure ConcreteActIndividuationBridge
    (Object : Type)
    (conformsToTrueGood : Object → Prop)
    (objectIsGoodInItself : Object → Prop)
    (objectIsIntrinsicallyDisordered : Object → Prop) : Prop where
  goodObjectIffConformsToTrueGood :
    ∀ o : Object, objectIsGoodInItself o ↔ conformsToTrueGood o
  disorderedObjectNotConforming :
    ∀ o : Object, objectIsIntrinsicallyDisordered o → ¬ conformsToTrueGood o

/-! @implicit_premise id=IP-045 tradition="Aristotelian-Thomistic" bridges_ccc=[1753,1754,1756->1761] required_by=[MoralActsInBrief1761,BlindABlindBEquivalence] rationale="CCC 1756 and In Brief 1761 prohibit doing any evil so that good may result, whereas BlindB restricts 1761 to intrinsically disordered objects and lacks a deontic permission-as-means relation. Bridging axiological moral evil across all three sources to deontic impermissibility as a means requires that permission as a means to a good end entails objective moral goodness." -/
structure CircumstantialMeansEndProhibitionBridge
    (Act End : Type)
    (isDeliberate : Act → Prop)
    (isMorallyGood : Act → Prop)
    (endIsGood : End → Prop)
    (actPermittedAsMeansToGoodResult : Act → End → Prop) : Prop where
  permittedAsMeansRequiresMorallyGood :
    ∀ a : Act, ∀ e : End,
      isDeliberate a → endIsGood e → actPermittedAsMeansToGoodResult a e → isMorallyGood a

/-- Derived universal prohibition on using any morally evil act as a means to a good end via `IP-045`. -/
theorem CircumstantialMeansEndProhibitionBridge.forbidsEvilMeans
    {Act End : Type}
    {isDeliberate isMorallyGood isMorallyEvil : Act → Prop}
    {endIsGood : End → Prop}
    {actPermittedAsMeansToGoodResult : Act → End → Prop}
    (hbr : CircumstantialMeansEndProhibitionBridge Act End isDeliberate isMorallyGood
      endIsGood actPermittedAsMeansToGoodResult)
    (hdisj : ∀ a : Act, isDeliberate a → ¬ (isMorallyGood a ∧ isMorallyEvil a))
    (a : Act) (e : End) (hdelib : isDeliberate a) (hevil : isMorallyEvil a)
    (hend : endIsGood e) :
    ¬ actPermittedAsMeansToGoodResult a e := by
  intro hperm
  exact hdisj a hdelib ⟨hbr.permittedAsMeansRequiresMorallyGood a e hdelib hend hperm, hevil⟩

/-! @implicit_premise id=IP-046 tradition="Aristotelian-Thomistic" bridges_ccc=[1754->1793] required_by=[SubjectiveCulpabilitySeparation,BlindABlindBEquivalence] rationale="CCC 1754 states circumstances modulate agent responsibility without altering objective moral species, whereas CCC 1793 (outside 1749..1756) specifies that non-culpable invincible ignorance completely removes subjective imputability. Isolates this cross-cluster imputability bridge explicitly from the Pilot 3 body cluster." -/
structure InvincibleIgnoranceImputabilityBridge
    (Act : Type)
    (isDeliberate : Act → Prop)
    (isMorallyEvil : Act → Prop)
    (agentResponsibility : Act → ResponsibilityModifier)
    (toKernelAct : Act → MoralAct) : Prop where
  inculpableIgnoranceNegatesImputability :
    ∀ a : Act,
      isDeliberate a →
      isMorallyEvil a →
      (toKernelAct a).conscience.invincibleIgnorance = true →
      (toKernelAct a).conscience.culpableNegligence = false →
      agentResponsibility a = .negated ∧
      (toKernelAct a).evaluateSubjectiveCulpability = .nonImputable

/-! @implicit_premise id=IP-047 tradition="Aristotelian-Thomistic" bridges_ccc=[1753,1754->2263] required_by=[DoubleEffectCrossClusterCoherence,BlindABlindBEquivalence] rationale="CCC 1753 forbids choosing evil means and 1754 places consequences inside circumstances without stating the positive four-condition Principle of Double Effect (CCC 2263). Bridges Kernel.DoubleEffectBoundary admissibility to fitting circumstances and non-disordered object, reconciling BlindA's direct-act reading with BlindB's DoubleEffectBoundary encoding of 1753/1759." -/
structure DoubleEffectCircumstanceBoundaryBridge
    (Act Object : Type)
    (isDeliberate : Act → Prop)
    (actObject : Act → Object)
    (objectIsGoodInItself : Object → Prop)
    (allEndsGood : Act → Prop)
    (allCircumstancesFitting : Act → Prop)
    (isMorallyGood : Act → Prop)
    (actDoubleEffect : Act → DoubleEffectBoundary) : Prop where
  admissibleDoubleEffectImpliesFittingSources :
    ∀ a : Act,
      (actDoubleEffect a).isAdmissible = true →
      isDeliberate a →
      objectIsGoodInItself (actObject a) ∧ allCircumstancesFitting a
  admissibleDoubleEffectPreservesGoodness :
    ∀ a : Act,
      (actDoubleEffect a).isAdmissible = true →
      isDeliberate a →
      allEndsGood a →
      isMorallyGood a

/-! @implicit_premise id=IP-048 tradition="Scholastic-Sacramental" bridges_ccc=[1752->1256] required_by=[CrossPillarSacramentalDeonticBridge] rationale="CCC 1256 explicitly cross-references CCC 1752 on ministerial intention (willing to do what the Church does). Formalizes the cross-pillar bridge that ecclesial sacramental intention is a genuine deliberate primary intention aimed at a true good, yet permits simultaneous corrupt secondary ends (vainglory, 1752/1753) to render the minister's personal human act morally evil without invalidating ex opere operato Baptism." -/
structure MinisterialIntentionActionTheoryBridge
    (Act : Type)
    (isDeliberate : Act → Prop)
    (isMorallyEvil : Act → Prop)
    (actIntention : Act → VoluntaryIntention)
    (hasValidBaptismMatterAndForm : Act → Prop)
    (isBaptismSacramentValid : Act → Prop) : Prop where
  ecclesialIntentionSatisfiesPrimaryGoodOrder :
    ∀ a : Act,
      (actIntention a).satisfiesChurchIntention = true →
      isDeliberate a ∧ (actIntention a).primaryEnd.isGood = true
  corruptSecondaryEndCorruptsPersonalAct :
    ∀ a : Act, ∀ e : IntentionEnd,
      (actIntention a).satisfiesChurchIntention = true →
      e ∈ (actIntention a).secondaryEnds →
      (e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) →
      (actIntention a).allEndsGood = false ∧ isMorallyEvil a
  validSacramentIndependentOfSecondarySin :
    ∀ a : Act,
      hasValidBaptismMatterAndForm a →
      (actIntention a).satisfiesChurchIntention = true →
      isBaptismSacramentValid a

/-- Cross-pillar `1752 <-> 1256` corollary: a valid Baptism minister harboring a corrupt
secondary end performs a valid sacrament while incurring personal moral evil. -/
theorem MinisterialIntentionActionTheoryBridge.validSacramentWithCorruptSecondaryEnd
    {Act : Type}
    {isDeliberate isMorallyEvil : Act → Prop}
    {actIntention : Act → VoluntaryIntention}
    {hasValidBaptismMatterAndForm isBaptismSacramentValid : Act → Prop}
    (hbr : MinisterialIntentionActionTheoryBridge Act isDeliberate isMorallyEvil
      actIntention hasValidBaptismMatterAndForm isBaptismSacramentValid)
    (a : Act) (e : IntentionEnd)
    (hmf : hasValidBaptismMatterAndForm a)
    (hchurch : (actIntention a).satisfiesChurchIntention = true)
    (hmem : e ∈ (actIntention a).secondaryEnds)
    (hbad : e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) :
    isBaptismSacramentValid a ∧ isMorallyEvil a :=
  ⟨hbr.validSacramentIndependentOfSecondarySin a hmf hchurch,
   (hbr.corruptSecondaryEndCorruptsPersonalAct a e hchurch hmem hbad).2⟩

end FormalCCC.ImplicitPremises.MoralityOfHumanActs
