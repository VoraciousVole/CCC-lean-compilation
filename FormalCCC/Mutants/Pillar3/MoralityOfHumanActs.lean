import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.ImplicitPremises.MoralityOfHumanActs
import FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

/-!
Adversarial Red-Team Mutant Suite for Pilot 3 (`P3_05_MoralityOfHumanActs`):
- Morality of Human Acts (`CCC 1749..1756`, *In Brief* `1757..1761`)
- Cross-cluster subjective culpability separation (`CCC 1793`)

Each counter-position (`MUT-040 .. MUT-044`) is encoded as a formal predicate
`Mutant_<Name>` over `CanonicalMoralActsModel` (paired with `Kernel.VoluntaryIntention`
and `Kernel.MoralAct` invariants where applicable) and positively refuted with zero
`sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar3.MoralityOfHumanActs

open FormalCCC.Kernel
open FormalCCC.ImplicitPremises.MoralityOfHumanActs
open FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

/--
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=312..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=234..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=220..470 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Moral proportionalism mutant (`CCC 1753..1756, 1759, 1761`): asserts that a
deliberate act with an intrinsically disordered chosen object and a good primary
end is morally good, non-evil, or permitted as a means to achieve a good result.
-/
def Mutant_MoralProportionalism (M : CanonicalMoralActsModel) : Prop :=
  (∃ a : M.Act, M.isDeliberate a ∧
    M.objectIsIntrinsicallyDisordered (M.actObject a) ∧
    M.endIsGood (M.actPrimaryEnd a) ∧
    (M.isMorallyGood a ∨ ¬ M.isMorallyEvil a)) ∨
  (∃ a : M.Act, ∃ goodEnd : M.End, M.isDeliberate a ∧
    M.objectIsIntrinsicallyDisordered (M.actObject a) ∧
    M.endIsGood goodEnd ∧
    M.actPermittedAsMeansToGoodResult a goodEnd)

/-- @mutant id=MUT-040 target=MoralProportionalism target_ccc=[1753,1754,1755,1756,1759,1761] -/
theorem refutes_moral_proportionalism
    (M : CanonicalMoralActsModel) :
    ¬ Mutant_MoralProportionalism M := by
  intro hMut
  rcases hMut with ⟨a, hdel, hdis, hend, hres⟩ | ⟨a, goodEnd, hdel, hdis, hend, hperm⟩
  · have hevil : M.isMorallyEvil a :=
      M.goodIntentionCannotRedeemDisorderedObject a hdel hdis hend
    rcases hres with hgood | hnotevil
    · exact M.endDoesNotJustifyMeans a hdel hdis (M.actPrimaryEnd a) hend hgood
    · exact hnotevil hevil
  · have hevil : M.isMorallyEvil a :=
      M.disorderedObjectVitiatesAct a hdel hdis
    exact M.neverDoEvilSoGoodMayResult a goodEnd hdel hevil hend hperm

/--
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..220 register=R3_DEONTIC
Consequentialism and situationalism mutant (`CCC 1754, 1756`): asserts that judging
morality solely by intention or circumstances/consequences is valid, or that fitting
circumstances (including favorable consequences) render a deliberate act with an
intrinsically disordered object non-evil or morally good.
-/
def Mutant_Consequentialism (M : CanonicalMoralActsModel) : Prop :=
  M.judgeSolelyByIntentionOrCircumstancesValid ∨
  (∃ a : M.Act, M.isDeliberate a ∧
    M.objectIsIntrinsicallyDisordered (M.actObject a) ∧
    M.allCircumstancesFitting a ∧
    (¬ M.isMorallyEvil a ∨ M.isMorallyGood a))

/-- @mutant id=MUT-041 target=Consequentialism target_ccc=[1754,1756] -/
theorem refutes_consequentialism
    (M : CanonicalMoralActsModel) :
    ¬ Mutant_Consequentialism M := by
  intro hMut
  rcases hMut with hvalid | ⟨a, hdel, hdis, hfit, hres⟩
  · exact M.errorToJudgeSolelyByIntentionOrCircumstances hvalid
  · have hevil : M.isMorallyEvil a :=
      M.circumstancesCannotRedeemIntrinsicEvil a hdel hdis hfit
    rcases hres with hnotevil | hgood
    · exact hnotevil hevil
    · exact (M.deliberateBivalent a hdel).2 ⟨hgood, hevil⟩

/--
@provenance ccc_id=1752 span=481..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=304..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=102..234 register=R3_DEONTIC
Evil secondary-end immunity mutant (`CCC 1752, 1753, 1755`): asserts that a good
primary end prevents an added evil or non-conforming secondary end from corrupting
a good-object deliberate act across `CanonicalMoralActsModel` or `Kernel.VoluntaryIntention`
and `Kernel.MoralAct`.
-/
def Mutant_EvilSecondaryEndImmunity (M : CanonicalMoralActsModel) : Prop :=
  (∃ a : M.Act, ∃ e : M.End,
    M.isDeliberate a ∧
    M.objectIsGoodInItself (M.actObject a) ∧
    M.endIsGood (M.actPrimaryEnd a) ∧
    e ∈ M.actEnds a ∧
    ¬ M.endIsGood e ∧
    (¬ M.isMorallyEvil a ∨ M.isMorallyGood a ∨ M.allEndsGood a)) ∨
  (∃ vi : FormalCCC.Kernel.VoluntaryIntention, ∃ e : FormalCCC.Kernel.IntentionEnd,
    vi.isDeliberate = true ∧
    vi.primaryEnd.isGood = true ∧
    e ∈ vi.secondaryEnds ∧
    (e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) ∧
    vi.allEndsGood = true) ∨
  (∃ ka : FormalCCC.Kernel.MoralAct, ∃ e : FormalCCC.Kernel.IntentionEnd,
    ka.isDeliberate = true ∧
    ka.object.isGood = true ∧
    ka.intention.voluntary.primaryEnd.isGood = true ∧
    e ∈ ka.intention.voluntary.secondaryEnds ∧
    (e.conformsToTrueGood = false ∨ e.isIntrinsicallyEvil = true) ∧
    (ka.evaluateObjective = .morallyGood ∨ ka.evaluateObjective ≠ .morallyEvil))

/-- @mutant id=MUT-042 target=EvilSecondaryEndImmunity target_ccc=[1752,1753,1755] -/
theorem refutes_evil_secondary_end_immunity
    (M : CanonicalMoralActsModel) :
    ¬ Mutant_EvilSecondaryEndImmunity M := by
  intro hMut
  rcases hMut with
      ⟨a, e, hdel, hobj, _, hmem, hbad, hres⟩
    | ⟨vi, e, _, _, hmem, hbad, hall⟩
    | ⟨ka, e, hdel, _, _, hmem, hbad, hres⟩
  · have hevil : M.isMorallyEvil a :=
      M.addedBadIntentionCorruptsGoodObject a e hdel hobj hmem hbad
    rcases hres with hnotevil | hgood | hall
    · exact hnotevil hevil
    · exact (M.deliberateBivalent a hdel).2 ⟨hgood, hevil⟩
    · exact hbad ((M.allEndsGoodCharacterization a hdel).mp hall e hmem)
  · have hfalse : vi.allEndsGood = false :=
      VoluntaryIntention.secondary_bad_end_corrupts vi hmem hbad
    rw [hall] at hfalse
    cases hfalse
  · have hevil : ka.evaluateObjective = .morallyEvil :=
      evil_secondary_intention_corrupts_act ka hdel hmem hbad
    rcases hres with hgood | hnotevil
    · rw [hevil] at hgood
      cases hgood
    · exact hnotevil hevil

/--
@provenance ccc_id=1749 span=225..255 register=R3_DEONTIC
Concrete moral indifference mutant (`CCC 1749`): asserts the existence of a
concrete deliberate human act that is neither morally good nor morally evil.
-/
def Mutant_ConcreteMoralIndifference (M : CanonicalMoralActsModel) : Prop :=
  ∃ a : M.Act, M.isDeliberate a ∧ ¬ M.isMorallyGood a ∧ ¬ M.isMorallyEvil a

/-- @mutant id=MUT-043 target=ConcreteMoralIndifference target_ccc=[1749] -/
theorem refutes_concrete_moral_indifference
    (M : CanonicalMoralActsModel) :
    ¬ Mutant_ConcreteMoralIndifference M := by
  intro hMut
  rcases hMut with ⟨a, hdel, hnotgood, hnotevil⟩
  rcases (M.deliberateBivalent a hdel).1 with hgood | hevil
  · exact hnotgood hgood
  · exact hnotevil hevil

/--
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
@provenance ccc_id=1755 span=234..304 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Invincible ignorance subjectivism mutant (`CCC 1754, 1755, 1793`): asserts that
non-culpable invincible ignorance makes an intrinsically disordered deliberate act
objectively morally good or non-evil.
-/
def Mutant_InvincibleIgnoranceChangesObjectiveEvil (M : CanonicalMoralActsModel) : Prop :=
  (∃ a : M.Act, M.isDeliberate a ∧
    M.objectIsIntrinsicallyDisordered (M.actObject a) ∧
    (M.toKernelAct a).conscience.invincibleIgnorance = true ∧
    (M.toKernelAct a).conscience.culpableNegligence = false ∧
    (M.isMorallyGood a ∨ ¬ M.isMorallyEvil a)) ∨
  (∃ ka : FormalCCC.Kernel.MoralAct, ka.isDeliberate = true ∧
    ka.object.isIntrinsicallyDisordered = true ∧
    ka.conscience.invincibleIgnorance = true ∧
    ka.conscience.culpableNegligence = false ∧
    (ka.evaluateObjective = .morallyGood ∨ ka.evaluateObjective ≠ .morallyEvil))

/-- @mutant id=MUT-044 target=InvincibleIgnoranceChangesObjectiveEvil target_ccc=[1754,1755,1793] -/
theorem refutes_invincible_ignorance_changes_objective_evil
    (M : CanonicalMoralActsModel) :
    ¬ Mutant_InvincibleIgnoranceChangesObjectiveEvil M := by
  intro hMut
  rcases hMut with
      ⟨a, hdel, hdis, _, _, hres⟩
    | ⟨ka, hdel, hdis, hign, hnonneg, hres⟩
  · have hevil : M.isMorallyEvil a :=
      M.disorderedObjectVitiatesAct a hdel hdis
    rcases hres with hgood | hnotevil
    · exact (M.deliberateBivalent a hdel).2 ⟨hgood, hevil⟩
    · exact hnotevil hevil
  · have ⟨hev, _⟩ :=
      invincible_ignorance_separates_objective_from_subjective ka hdel hdis hign hnonneg
    rcases hres with hgood | hnotevil
    · rw [hev] at hgood
      cases hgood
    · exact hnotevil hev

end FormalCCC.Mutants.Pillar3.MoralityOfHumanActs
