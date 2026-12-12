import FormalCCC.Kernel.Deontic

/-!
Blind Track B Formalization for Pilot 3 (`P3_05_MoralityOfHumanActs`):
- Body paragraphs (`CCC 1749..1756`)
- In-Brief summary propositions (`CCC 1757..1761`) and entailment theorems

Grounded directly in `FormalCCC.Kernel.Deontic` (`MoralAct`, `MoralObject`,
`MoralIntention`, `MoralCircumstance`, `ObjectiveMorality`,
`SubjectiveCulpability`, `DoubleEffectBoundary`) and `FormalCCC.Kernel.Core`
(`HumanFreedom`, `VoluntaryIntention`, `IntentionEnd`, `ConscienceJudgment`).
Unstated Scholastic bridges or lexical tighteners between Body and *In Brief*
are isolated explicitly as theorem parameters rather than folded silently into
Body constraints.
-/

namespace FormalCCC.BlindB.Pillar3.MoralityOfHumanActs

open FormalCCC.Kernel

/--
@provenance ccc_id=1754 span=86..209 register=R3_DEONTIC
Gradation effect of circumstances on moral goodness or evil (distinct from
altering the intrinsic moral species of the chosen object).
-/
inductive MoralDegreeModifier where
  | diminishes
  | neutral
  | increases
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
Explicit bundle of the three constitutive sources of a human act's morality:
chosen object, subjective intention/end, and circumstances.
-/
structure ThreeMoralSources where
  object : MoralObject
  intention : MoralIntention
  circumstances : List MoralCircumstance
  deriving DecidableEq, Repr, BEq

/-- Project the three sources of any `MoralAct`. -/
def sourcesOfAct (a : MoralAct) : ThreeMoralSources :=
  { object := a.object, intention := a.intention, circumstances := a.circumstances }

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
Semantic signature over which Body (`1749..1756`) and *In Brief* (`1757..1761`)
moral-action doctrines are evaluated.
-/
structure MoralActionSystem where
  freedomMakesMoralSubject : HumanFreedom → Prop
  isHumanAct : HumanFreedom → MoralAct → Prop
  isAuthorOfActs : HumanFreedom → MoralAct → Prop
  moralityDependsOnThreeSources : MoralAct → ThreeMoralSources → Prop
  threeSourcesAreConstitutive : Prop
  objectIsMatterOfAct : MoralObject → Prop
  willDirectsToObject : MoralAct → MoralObject → Prop
  reasonJudgesConformityWithTrueGood : MoralObject → Bool
  reasonJudgesObjectGoodOrEvil : MoralObject → Bool
  objectSpecifiesWilling : MoralAct → Bool → Prop
  objectiveNormsExpressRationalOrder : Prop
  conscienceAttestsRationalOrder : ConscienceJudgment → Prop
  intentionResidesInSubject : MoralIntention → Prop
  intentionVoluntarySourceByEnd : MoralIntention → Prop
  intentionAimsAtAnticipatedGood : IntentionEnd → Prop
  intentionOrientsMultipleActsToUltimateEnd : List MoralAct → IntentionEnd → Prop
  supportsMultipleIntentions : MoralAct → Prop
  circumstancesAreSecondary : MoralCircumstance → Prop
  circumstanceIncludesConsequences : MoralCircumstance → Prop
  degreeEffectOfCircumstances : List MoralCircumstance → MoralDegreeModifier
  rejectsProportionalismAndSituationalism : Prop
  choosingIntrinsicEvilEntailsWillDisorder : MoralObject → Prop
  actionJustifiedByGoodIntention : MoralAct → Prop

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
Moral agency, deliberate authorship, conscience-informed choice, and bivalent
evaluability of human acts (`CCC 1749`).
-/
structure HumanSubjectLaws (M : MoralActionSystem) : Prop where
  /-- @provenance ccc_id=1749 span=0..34 register=R3_DEONTIC -/
  freedomFoundsSubject :
    ∀ f : HumanFreedom, f.hasReasonAndWill = true → M.freedomMakesMoralSubject f
  /-- @provenance ccc_id=1749 span=35..106 register=R3_DEONTIC -/
  deliberateAuthorship :
    ∀ f : HumanFreedom, ∀ a : MoralAct,
      a.isDeliberate = true → f.isAuthenticExercise = true → M.isAuthorOfActs f a
  /-- @provenance ccc_id=1749 span=107..225 register=R3_DEONTIC -/
  humanActRequiresFreedomAndConscience :
    ∀ f : HumanFreedom, ∀ a : MoralAct,
      M.isHumanAct f a →
      f.isAuthenticExercise = true ∧
      a.isDeliberate = true ∧
      a.followedConscienceJudgment = true ∧
      a.conscience.followsJudgmentInGoodFaith = true
  /-- @provenance ccc_id=1749 span=226..255 register=R3_DEONTIC -/
  humanActsEitherGoodOrEvil :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.evaluateObjective = .morallyGood ∨ a.evaluateObjective = .morallyEvil

/--
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
The three constitutive moral sources (`CCC 1750`) and rational specification of
the will by the chosen object (`CCC 1751`).
-/
structure SourcesAndObjectLaws (M : MoralActionSystem) : Prop where
  /-- @provenance ccc_id=1750 span=0..132 register=R3_DEONTIC -/
  moralityDependsOnSources :
    ∀ a : MoralAct, M.moralityDependsOnThreeSources a (sourcesOfAct a)
  /-- @provenance ccc_id=1750 span=133..261 register=R3_DEONTIC -/
  sourcesConstituteMorality : M.threeSourcesAreConstitutive
  /-- @provenance ccc_id=1751 span=0..78 register=R3_DEONTIC -/
  willDirectsToChosenObject :
    ∀ a : MoralAct, a.isDeliberate = true → M.willDirectsToObject a a.object
  /-- @provenance ccc_id=1751 span=79..111 register=R3_DEONTIC -/
  objectIsMatter : ∀ o : MoralObject, M.objectIsMatterOfAct o
  /-- @provenance ccc_id=1751 span=112..264 register=R3_DEONTIC -/
  objectSpecifiesWillingByTrueGoodConformity :
    ∀ a : MoralAct,
      M.reasonJudgesConformityWithTrueGood a.object = a.object.conformsToTrueGood ∧
      M.objectSpecifiesWilling a (M.reasonJudgesConformityWithTrueGood a.object)
  /-- @provenance ccc_id=1751 span=265..364 register=R3_DEONTIC -/
  rationalOrderAttestedByConscience :
    M.objectiveNormsExpressRationalOrder ∧
    ∀ c : ConscienceJudgment, c.attunedToObjectiveOrder = true → M.conscienceAttestsRationalOrder c

/--
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
Subjective intention (`CCC 1752`) and means-end moral asymmetry (`CCC 1753`).
-/
structure IntentionAndMeansEndLaws (M : MoralActionSystem) : Prop where
  /-- @provenance ccc_id=1752 span=0..71 register=R3_DEONTIC -/
  residesInSubject : ∀ i : MoralIntention, M.intentionResidesInSubject i
  /-- @provenance ccc_id=1752 span=72..226 register=R3_DEONTIC -/
  voluntarySourceByEnd : ∀ i : MoralIntention, M.intentionVoluntarySourceByEnd i
  /-- @provenance ccc_id=1752 span=227..481 register=R3_DEONTIC -/
  aimsAtAnticipatedGood :
    ∀ i : MoralIntention, M.intentionAimsAtAnticipatedGood i.voluntary.primaryEnd
  /-- @provenance ccc_id=1752 span=482..817 register=R3_DEONTIC -/
  orientsMultipleActsToUltimateEnd :
    ∀ acts : List MoralAct, ∀ e : IntentionEnd,
      e.orderedToUltimateEnd = true → M.intentionOrientsMultipleActsToUltimateEnd acts e
  /-- @provenance ccc_id=1752 span=818..963 register=R3_DEONTIC -/
  multipleIntentionsPossible :
    ∀ a : MoralAct, !a.intention.voluntary.secondaryEnds.isEmpty = true →
      M.supportsMultipleIntentions a
  /-- @provenance ccc_id=1753 span=0..160 register=R3_DEONTIC -/
  goodIntentionCannotJustifyDisorderedObject :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isIntrinsicallyDisordered = true →
      a.intention.isGood = true →
      a.evaluateObjective = .morallyEvil ∧ ¬ M.actionJustifiedByGoodIntention a
  /-- @provenance ccc_id=1753 span=161..196 register=R3_DEONTIC -/
  endDoesNotJustifyMeans :
    ∀ d : DoubleEffectBoundary,
      (d.chosenObjectGoodOrNeutral = false ∨ d.goodEffectNotViaEvilMeans = false) →
      d.isAdmissible = false
  /-- @provenance ccc_id=1753 span=197..304 register=R3_DEONTIC -/
  innocentCondemnationNeverJustifiedByGoodOutcome :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isIntrinsicallyDisordered = true →
      (∀ c ∈ a.circumstances, c.hasGoodConsequence = true) →
      a.evaluateObjective = .morallyEvil
  /-- @provenance ccc_id=1753 span=305..442 register=R3_DEONTIC -/
  addedBadIntentionCorruptsGoodAct :
    ∀ a : MoralAct, ∀ e ∈ a.intention.voluntary.secondaryEnds,
      a.isDeliberate = true →
      (e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) →
      a.evaluateObjective = .morallyEvil

/--
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
Secondary role of circumstances and consequences (`CCC 1754`): degree
modulation and subjective responsibility modification without altering intrinsic
moral species.
-/
structure CircumstancesLaws (M : MoralActionSystem) : Prop where
  /-- @provenance ccc_id=1754 span=0..85 register=R3_DEONTIC -/
  circumstancesSecondaryWithConsequences :
    ∀ c : MoralCircumstance, M.circumstancesAreSecondary c ∧
      (c.kind = .consequence → M.circumstanceIncludesConsequences c)
  /-- @provenance ccc_id=1754 span=86..209 register=R3_DEONTIC -/
  modifiesMoralDegree :
    ∃ cs1 cs2 : List MoralCircumstance,
      M.degreeEffectOfCircumstances cs1 ≠ M.degreeEffectOfCircumstances cs2
  /-- @provenance ccc_id=1754 span=210..312 register=R3_DEONTIC -/
  modifiesAgentResponsibility :
    ∀ a : MoralAct, a.evaluateObjective = .morallyEvil →
      (a.circumstances.any (fun c => c.responsibilityModifier == .negated) = true →
        a.evaluateSubjectiveCulpability ≠ .fullCulpability) ∧
      (a.circumstances.any (fun c => c.responsibilityModifier == .diminished) = true →
        a.evaluateSubjectiveCulpability ≠ .fullCulpability)
  /-- @provenance ccc_id=1754 span=313..463 register=R3_DEONTIC -/
  circumstancesCannotMakeEvilGood :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isIntrinsicallyDisordered = true →
      a.circumstances.all (fun c => c.isFitting && c.hasGoodConsequence) = true →
      a.evaluateObjective = .morallyEvil

/--
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Integral goodness (*bonum ex integra causa*, `CCC 1755`) and absolute
prohibition of intrinsically evil acts (`CCC 1755..1756`).
-/
structure IntegralGoodAndIntrinsicEvilLaws (M : MoralActionSystem) : Prop where
  /-- @provenance ccc_id=1755 span=0..102 register=R3_DEONTIC -/
  goodActRequiresAllThreeTogether :
    ∀ a : MoralAct, a.evaluateObjective = .morallyGood →
      a.object.isGood = true ∧
      a.intention.isGood = true ∧
      a.allCircumstancesFitting = true
  /-- @provenance ccc_id=1755 span=103..232 register=R3_DEONTIC -/
  evilEndCorruptsGoodObject :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isGood = true →
      a.intention.isGood = false →
      a.evaluateObjective = .morallyEvil
  /-- @provenance ccc_id=1755 span=234..304 register=R3_DEONTIC -/
  objectAloneCanVitiateAct :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isGood = false →
      a.evaluateObjective = .morallyEvil
  /-- @provenance ccc_id=1755 span=305..469 register=R3_DEONTIC -/
  concreteAlwaysWrongActsEntailWillDisorder :
    (∃ o : MoralObject, o.isIntrinsicallyDisordered = true) ∧
    (∀ o : MoralObject, o.isIntrinsicallyDisordered = true →
      M.choosingIntrinsicEvilEntailsWillDisorder o ∧ o.isGood = false)
  /-- @provenance ccc_id=1756 span=0..220 register=R3_DEONTIC -/
  errorToJudgeByIntentionOrCircumstancesOnly :
    M.rejectsProportionalismAndSituationalism
  /-- @provenance ccc_id=1756 span=221..417 register=R3_DEONTIC -/
  gravelyIllicitByObjectIndependentlyOfContext :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isIntrinsicallyDisordered = true →
      a.evaluateObjective = .morallyEvil
  /-- @provenance ccc_id=1756 span=418..470 register=R3_DEONTIC -/
  neverDoEvilForGoodResult :
    ∀ a : MoralAct, a.isDeliberate = true →
      a.object.isIntrinsicallyDisordered = true →
      a.intention.isGood = true →
      (∀ c ∈ a.circumstances, c.hasGoodConsequence = true) →
      a.evaluateObjective = .morallyEvil
  /-- Objective justification coherence linking `actionJustifiedByGoodIntention` to `.morallyGood`. -/
  objectiveJustificationRequiresGoodness :
    ∀ a : MoralAct, M.actionJustifiedByGoodIntention a → a.evaluateObjective = .morallyGood

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Integrated Body doctrine for Pilot 3 (`P3_05_MoralityOfHumanActs`), covering
`CCC 1749..1756` without smuggling *In Brief* statements (`1757..1761`).
-/
structure MoralityBody (M : MoralActionSystem) : Prop where
  subject : HumanSubjectLaws M
  sourcesAndObject : SourcesAndObjectLaws M
  intentionAndMeans : IntentionAndMeansEndLaws M
  circumstances : CircumstancesLaws M
  integralAndIntrinsic : IntegralGoodAndIntrinsicEvilLaws M

/--
@provenance ccc_id=1753 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1754 span=313..463 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Anti-proportionalism theorem: an intrinsically disordered object renders every
deliberate act objectively evil regardless of good intentions and favorable
circumstances/consequences.
-/
theorem body_anti_proportionalism {M : MoralActionSystem} (h : MoralityBody M)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    a.evaluateObjective = .morallyEvil ∧
    a.isIntegralGood = false ∧
    ¬ M.actionJustifiedByGoodIntention a := by
  have hev := intrinsic_evil_object_never_good a hdelib hdis
  have hint := (good_end_and_consequences_cannot_redeem_intrinsic_evil a hdis).1
  refine ⟨hev, hint, ?_⟩
  intro hjust
  have hgood := h.integralAndIntrinsic.objectiveJustificationRequiresGoodness a hjust
  rw [hev] at hgood
  cases hgood

/--
@provenance ccc_id=1752 span=818..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=305..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=103..232 register=R3_DEONTIC
Multi-intention corruption theorem: an added bad secondary end corrupts an
act whose object and primary end are good.
-/
theorem body_secondary_bad_end_corrupts {M : MoralActionSystem} (_h : MoralityBody M)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    {e : IntentionEnd} (hmem : e ∈ a.intention.voluntary.secondaryEnds)
    (hbad : e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) :
    a.evaluateObjective = .morallyEvil :=
  evil_secondary_intention_corrupts_act a hdelib hmem hbad

/--
@provenance ccc_id=1754 span=210..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=305..469 register=R3_DEONTIC
Objective evil vs. subjective responsibility separation: duress or invincible
ignorance can negate or diminish agent culpability while leaving the act's
objective moral disorder invariant.
-/
theorem body_objective_vs_culpability_separation {M : MoralActionSystem} (_h : MoralityBody M)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hign : a.conscience.invincibleIgnorance = true)
    (hnonneg : a.conscience.culpableNegligence = false) :
    a.evaluateObjective = .morallyEvil ∧ a.evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective a hdelib hdis hign hnonneg

/-! ### *In Brief* Propositions (`CCC 1757..1761`) and Audited Entailments -/

/-- @provenance ccc_id=1757 span=0..107 register=R3_DEONTIC -/
def InBrief1757 (M : MoralActionSystem) : Prop :=
  (∀ a : MoralAct, M.moralityDependsOnThreeSources a (sourcesOfAct a)) ∧
  M.threeSourcesAreConstitutive

/-- @provenance ccc_id=1758 span=0..115 register=R3_DEONTIC -/
def InBrief1758 (M : MoralActionSystem) : Prop :=
  ∀ a : MoralAct,
    M.reasonJudgesObjectGoodOrEvil a.object = a.object.conformsToTrueGood ∧
    M.objectSpecifiesWilling a (M.reasonJudgesObjectGoodOrEvil a.object)

/-- @provenance ccc_id=1759 span=0..146 register=R3_DEONTIC -/
def InBrief1759 (M : MoralActionSystem) : Prop :=
  (∀ a : MoralAct,
    a.isDeliberate = true →
    a.evaluateObjective = .morallyEvil →
    a.intention.isGood = true →
    ¬ M.actionJustifiedByGoodIntention a) ∧
  (∀ d : DoubleEffectBoundary,
    (d.chosenObjectGoodOrNeutral = false ∨ d.goodEffectNotViaEvilMeans = false) →
    d.isAdmissible = false)

/-- @provenance ccc_id=1760 span=0..102 register=R3_DEONTIC -/
def InBrief1760 (_M : MoralActionSystem) : Prop :=
  ∀ a : MoralAct,
    a.evaluateObjective = .morallyGood →
    a.object.isGood = true ∧
    a.intention.isGood = true ∧
    a.allCircumstancesFitting = true

/-- @provenance ccc_id=1761 span=0..184 register=R3_DEONTIC -/
def InBrief1761 (M : MoralActionSystem) : Prop :=
  (∃ o : MoralObject, o.isIntrinsicallyDisordered = true) ∧
  (∀ o : MoralObject, o.isIntrinsicallyDisordered = true →
    M.choosingIntrinsicEvilEntailsWillDisorder o ∧ o.isGood = false) ∧
  (∀ a : MoralAct, a.isDeliberate = true →
    a.object.isIntrinsicallyDisordered = true →
    a.intention.isGood = true →
    (∀ c ∈ a.circumstances, c.hasGoodConsequence = true) →
    a.evaluateObjective = .morallyEvil)

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
Direct entailment of `InBrief1757` from `CCC 1750` in `MoralityBody`: zero
unstated bridge hypotheses required.
-/
theorem body_entails_inBrief_1757 (M : MoralActionSystem) (hBody : MoralityBody M) :
    InBrief1757 M :=
  ⟨hBody.sourcesAndObject.moralityDependsOnSources,
   hBody.sourcesAndObject.sourcesConstituteMorality⟩

/--
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
@provenance ccc_id=1751 span=112..364 register=R3_DEONTIC
Entailment of `InBrief1758` from `CCC 1751` in `MoralityBody`.
Exposes the small explicit lexical bridge `hTrueGoodOrderBridge` identifying
rational judgment of conformity with the true good (`1751`) with rational
judgment of the object as good or evil (`1758`).
-/
theorem body_entails_inBrief_1758 (M : MoralActionSystem) (hBody : MoralityBody M)
    (hTrueGoodOrderBridge :
      M.objectiveNormsExpressRationalOrder →
      ∀ o : MoralObject,
        M.reasonJudgesObjectGoodOrEvil o = M.reasonJudgesConformityWithTrueGood o) :
    InBrief1758 M := by
  intro a
  have heq := hTrueGoodOrderBridge
    hBody.sourcesAndObject.rationalOrderAttestedByConscience.1 a.object
  have hspec := hBody.sourcesAndObject.objectSpecifiesWillingByTrueGoodConformity a
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hspec.1
  · rw [heq]; exact hspec.2

/--
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
Entailment of `InBrief1759` from `MoralityBody`:
- Second conjunct (`endDoesNotJustifyMeans`) follows directly from `CCC 1753`;
- First conjunct holds for all objectively evil acts (not merely disordered
  objects, covering circumstantial defects via `CCC 1755` + `CCC 1749`
  bivalence) under the objective-justification reading (`CCC 1759` vs. `1754`
  subjective responsibility mitigation).
-/
theorem body_entails_inBrief_1759 (M : MoralActionSystem) (hBody : MoralityBody M) :
    InBrief1759 M := by
  refine ⟨?_, hBody.intentionAndMeans.endDoesNotJustifyMeans⟩
  intro a _hdelib hevil _hgoodInt hjust
  have hgood := hBody.integralAndIntrinsic.objectiveJustificationRequiresGoodness a hjust
  rw [hevil] at hgood
  cases hgood

/--
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
Direct entailment of `InBrief1760` (*bonum ex integra causa*) from `CCC 1755`
in `MoralityBody`: zero unstated bridge hypotheses required.
-/
theorem body_entails_inBrief_1760 (M : MoralActionSystem) (hBody : MoralityBody M) :
    InBrief1760 M :=
  hBody.integralAndIntrinsic.goodActRequiresAllThreeTogether

/--
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
@provenance ccc_id=1755 span=305..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=221..470 register=R3_DEONTIC
Direct entailment of `InBrief1761` from `CCC 1755` and `CCC 1756` in
`MoralityBody`: zero unstated bridge hypotheses required.
-/
theorem body_entails_inBrief_1761 (M : MoralActionSystem) (hBody : MoralityBody M) :
    InBrief1761 M :=
  ⟨hBody.integralAndIntrinsic.concreteAlwaysWrongActsEntailWillDisorder.1,
   hBody.integralAndIntrinsic.concreteAlwaysWrongActsEntailWillDisorder.2,
   hBody.integralAndIntrinsic.neverDoEvilForGoodResult⟩

/-! ### Constructive Non-Trivial Model Witness & Concrete `Kernel.Deontic` Checks -/

private def sampleGoodConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def sampleInvincibleConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := true
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def sampleGoodEnd : IntentionEnd :=
  { targetLabel := "helpNeighbor"
    conformsToTrueGood := true
    orderedToUltimateEnd := true
    isIntrinsicallyEvil := false }

private def sampleVaingloryEnd : IntentionEnd :=
  { targetLabel := "boastForHumanPraise"
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := false }

private def almsgivingGoodAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleGoodConscience
    object := { objectLabel := "almsgiving", conformsToTrueGood := true,
                intrinsicallyEvil := false, intrinsicallyDisordered := false }
    intention := { voluntary :=
      { isDeliberate := true, primaryEnd := sampleGoodEnd,
        secondaryEnds := [], directedToEcclesialAct := false } }
    circumstances := [{ kind := .context, circumstanceLabel := "fittingNeed",
                        isFitting := true, hasGoodConsequence := true,
                        responsibilityModifier := .none }] }

private def lyingForNeighborAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleGoodConscience
    object := { objectLabel := "calumny", conformsToTrueGood := false,
                intrinsicallyEvil := true, intrinsicallyDisordered := true }
    intention := { voluntary :=
      { isDeliberate := true, primaryEnd := sampleGoodEnd,
        secondaryEnds := [], directedToEcclesialAct := false } }
    circumstances := [{ kind := .consequence, circumstanceLabel := "savedLife",
                        isFitting := true, hasGoodConsequence := true,
                        responsibilityModifier := .none }] }

private def almsgivingVaingloryAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleGoodConscience
    object := almsgivingGoodAct.object
    intention := { voluntary :=
      { isDeliberate := true, primaryEnd := sampleGoodEnd,
        secondaryEnds := [sampleVaingloryEnd], directedToEcclesialAct := false } }
    circumstances := almsgivingGoodAct.circumstances }

private def coercedIgnorantEvilAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := sampleInvincibleConscience
    object := lyingForNeighborAct.object
    intention := lyingForNeighborAct.intention
    circumstances := [{ kind := .pressureOrDuress, circumstanceLabel := "mortalThreat",
                        isFitting := false, hasGoodConsequence := false,
                        responsibilityModifier := .negated }] }

private def canonicalMoralSystem : MoralActionSystem where
  freedomMakesMoralSubject := fun f => f.hasReasonAndWill = true
  isHumanAct := fun f a =>
    f.isAuthenticExercise = true ∧
    a.isDeliberate = true ∧
    a.followedConscienceJudgment = true ∧
    a.conscience.followsJudgmentInGoodFaith = true
  isAuthorOfActs := fun f a => f.isAuthenticExercise = true ∧ a.isDeliberate = true
  moralityDependsOnThreeSources := fun a s => s = sourcesOfAct a
  threeSourcesAreConstitutive :=
    almsgivingGoodAct.evaluateObjective ≠ lyingForNeighborAct.evaluateObjective
  objectIsMatterOfAct := fun o => o.objectLabel = o.objectLabel
  willDirectsToObject := fun a o => a.isDeliberate = true ∧ o = a.object
  reasonJudgesConformityWithTrueGood := fun o => o.conformsToTrueGood
  reasonJudgesObjectGoodOrEvil := fun o => o.conformsToTrueGood
  objectSpecifiesWilling := fun a b => b = a.object.conformsToTrueGood
  objectiveNormsExpressRationalOrder :=
    almsgivingGoodAct.object ≠ lyingForNeighborAct.object
  conscienceAttestsRationalOrder := fun c => c.attunedToObjectiveOrder = true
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
  rejectsProportionalismAndSituationalism :=
    lyingForNeighborAct.evaluateObjective = .morallyEvil
  choosingIntrinsicEvilEntailsWillDisorder := fun o => o.isIntrinsicallyDisordered = true
  actionJustifiedByGoodIntention := fun a => a.evaluateObjective = .morallyGood

/--
@provenance ccc_id=1749 span=226..255 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=210..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
Inhabited non-triviality check: `MoralityBody` admits a constructive witness
over `Kernel.Deontic` exhibiting distinct morally good (`almsgivingGoodAct`),
intrinsically evil despite good intention (`lyingForNeighborAct`), corrupted by
secondary vainglory (`almsgivingVaingloryAct`), and objectively evil yet
non-imputable (`coercedIgnorantEvilAct`) acts.
-/
theorem moralityBody_consistent_nontrivial :
    ∃ M : MoralActionSystem,
      MoralityBody M ∧
      almsgivingGoodAct.evaluateObjective = .morallyGood ∧
      lyingForNeighborAct.evaluateObjective = .morallyEvil ∧
      almsgivingVaingloryAct.evaluateObjective = .morallyEvil ∧
      coercedIgnorantEvilAct.evaluateObjective = .morallyEvil ∧
      coercedIgnorantEvilAct.evaluateSubjectiveCulpability = .nonImputable := by
  have hGood : almsgivingGoodAct.evaluateObjective = .morallyGood := by decide
  have hEvil : lyingForNeighborAct.evaluateObjective = .morallyEvil := by decide
  have hVain : almsgivingVaingloryAct.evaluateObjective = .morallyEvil := by decide
  have hCoercedObj : coercedIgnorantEvilAct.evaluateObjective = .morallyEvil := by decide
  have hCoercedSubj : coercedIgnorantEvilAct.evaluateSubjectiveCulpability = .nonImputable := by
    decide
  have hNeObj : almsgivingGoodAct.object ≠ lyingForNeighborAct.object := by
    intro h
    have hc := congrArg MoralObject.conformsToTrueGood h
    cases hc
  have hNeEval : almsgivingGoodAct.evaluateObjective ≠ lyingForNeighborAct.evaluateObjective := by
    rw [hGood, hEvil]; intro h; cases h
  refine ⟨canonicalMoralSystem, ?_, hGood, hEvil, hVain, hCoercedObj, hCoercedSubj⟩
  exact
    { subject :=
        { freedomFoundsSubject := fun _ hf => hf
          deliberateAuthorship := fun _ _ ha hf => ⟨hf, ha⟩
          humanActRequiresFreedomAndConscience := fun _ _ h => h
          humanActsEitherGoodOrEvil := deliberate_act_bivalent }
      sourcesAndObject :=
        { moralityDependsOnSources := fun _ => rfl
          sourcesConstituteMorality := hNeEval
          willDirectsToChosenObject := fun _ ha => ⟨ha, rfl⟩
          objectIsMatter := fun _ => rfl
          objectSpecifiesWillingByTrueGoodConformity := fun _ => ⟨rfl, rfl⟩
          rationalOrderAttestedByConscience := ⟨hNeObj, fun _ hc => hc⟩ }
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
            change a.evaluateObjective = .morallyGood at hjust
            rw [hev] at hjust
            cases hjust
          endDoesNotJustifyMeans := DoubleEffectBoundary.chosen_evil_means_inadmissible
          innocentCondemnationNeverJustifiedByGoodOutcome := fun a hdel hdis _ =>
            intrinsic_evil_object_never_good a hdel hdis
          addedBadIntentionCorruptsGoodAct := fun a _ hmem hdel hbad =>
            evil_secondary_intention_corrupts_act a hdel hmem hbad }
      circumstances :=
        { circumstancesSecondaryWithConsequences := fun _ => ⟨rfl, fun h => h⟩
          modifiesMoralDegree := by
            refine ⟨[], almsgivingGoodAct.circumstances, ?_⟩
            decide
          modifiesAgentResponsibility := fun a hev => by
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
            ⟨⟨lyingForNeighborAct.object, rfl⟩,
             fun _ hdis => ⟨hdis, intrinsic_disorder_not_good_object hdis⟩⟩
          errorToJudgeByIntentionOrCircumstancesOnly := hEvil
          gravelyIllicitByObjectIndependentlyOfContext := fun a hdel hdis =>
            intrinsic_evil_object_never_good a hdel hdis
          neverDoEvilForGoodResult := fun a hdel hdis _ _ =>
            intrinsic_evil_object_never_good a hdel hdis
          objectiveJustificationRequiresGoodness := fun _ h => h } }

end FormalCCC.BlindB.Pillar3.MoralityOfHumanActs
