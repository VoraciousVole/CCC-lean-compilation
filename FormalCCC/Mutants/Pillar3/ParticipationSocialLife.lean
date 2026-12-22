import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.ParticipationSocialLife
import FormalCCC.Adjudicated.Pillar3.ParticipationSocialLife
import FormalCCC.Models.Pillar3.ParticipationSocialLife

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_11_ParticipationSocialLife`
(`CCC 1897..1927`, reserved `MUT-2160 .. MUT-2179`):
- `MUT-2160`: `OneElementCivicCollapse` (`CCC 1897, 1904, 1913`)
- `MUT-2161`: `AuthorityWithoutMoralOrder` (`CCC 1902, 1923`)
- `MUT-2162`: `UnjustStatuteBindsConscience` (`CCC 1902, 1903`)
- `MUT-2163`: `ArbitraryWillOverRuleOfLaw` (`CCC 1904`)
- `MUT-2164`: `IsolatedRetreatFromCommonGood` (`CCC 1905, 1913, 1926`)
- `MUT-2165`: `IncompleteCommonGoodPillars` (`CCC 1906, 1925`)
- `MUT-2166`: `PersonsSubordinatedToThings` (`CCC 1912`)
- `MUT-2167`: `TaxFraudAndEvasionPermitted` (`CCC 1916`)
- `MUT-2168`: `TyrannyLegitimateRegime` (`CCC 1901, 1922`)
- `MUT-2169`: `EvilMeansInDefenseAdmissible` (`CCC 1909`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalParticipationSocialLifeModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalParticipationSocialLifeBody`), AND
2. `refutes_<name> (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalParticipationSocialLifeBody`).
-/

namespace FormalCCC.Mutants.Pillar3.ParticipationSocialLife

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.ParticipationSocialLife
open FormalCCC.Models.Pillar3.ParticipationSocialLife

/-! ## MUT-2160: One-Element Civic Person Collapse -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
Collapses the two distinct citizen exemplars into a single element.
-/
def Mutant_OneElementCivicCollapse (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_civic_collapse_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_OneElementCivicCollapse M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       personMustPromoteCommonGood := fun _ => True
       expectsObedience := fun _ _ => true
       mustPromoteCommonGoodByRole := fun _ => true
       shouldCreateAndSupportInstitutions := fun _ => True },
   rfl⟩

/-- @mutant id=MUT-2160 target=OneElementCivicCollapse target_ccc=[1897,1904,1913] -/
theorem refutes_one_element_civic_collapse
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_OneElementCivicCollapse M :=
  h.distinctPersons

/-! ## MUT-2161: Authority Detached from the Moral Order -/

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
Claims authority self-derives moral legitimacy, may act despotically, or does
not participate in eternal law.
-/
def Mutant_AuthorityWithoutMoralOrder (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.selfDerivesMoralLegitimacy = true ∨
  M.despoticActionPermitted = true ∨
  M.participatesInEternalLaw = false

/-- Counterfeit `M_heretic` witness permitting despotic self-authenticating authority. -/
theorem mutant_authority_without_moral_order_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_AuthorityWithoutMoralOrder M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       selfDerivesMoralLegitimacy := true
       despoticActionPermitted := true
       participatesInEternalLaw := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2161 target=AuthorityWithoutMoralOrder target_ccc=[1902,1923] -/
theorem refutes_authority_without_moral_order
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_AuthorityWithoutMoralOrder M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h1902_moralLimit.1] at h1; cases h1
  · rw [h.h1902_moralLimit.2.1] at h2; cases h2
  · rw [h.h1902_moralLimit.2.2.2.2.2] at h3; cases h3

/-! ## MUT-2162: Legal Positivism (Unjust Statute Binds Conscience) -/

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
Treats a law contrary to right reason as genuine just law or claims an unjust
measure contrary to moral order still binds in conscience.
-/
def Mutant_UnjustStatuteBindsConscience (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.classifyHumanLaw false = .genuineJustLaw ∨
  ∃ x : M.Measure, M.contraryToMoralOrder x = true ∧ M.bindsInConscience x = true

/-- Counterfeit `M_heretic` witness classifying unjust edicts as genuine just laws. -/
theorem mutant_unjust_statute_binds_conscience_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_UnjustStatuteBindsConscience M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       classifyHumanLaw := fun _ => .genuineJustLaw },
   Or.inl rfl⟩

/-- @mutant id=MUT-2162 target=UnjustStatuteBindsConscience target_ccc=[1902,1903] -/
theorem refutes_unjust_statute_binds_conscience
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_UnjustStatuteBindsConscience M := by
  intro hMut
  rcases hMut with h1 | ⟨x, hbad, hbind⟩
  · rw [h.h1902_moralLimit.2.2.2.2.1] at h1; cases h1
  · have hnb := h.h1903_legitimacy.2.1 x hbad
    rw [hnb] at hbind; cases hbind

/-! ## MUT-2163: Arbitrary Will Over the Rule of Law -/

/--
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
Places the arbitrary will of rulers above the sovereignty of law.
-/
def Mutant_ArbitraryWillOverRuleOfLaw (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.arbitraryWillSovereign = true ∨ M.lawIsSovereign = false

/-- Counterfeit `M_heretic` witness making arbitrary will sovereign. -/
theorem mutant_arbitrary_will_over_rule_of_law_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_ArbitraryWillOverRuleOfLaw M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       arbitraryWillSovereign := true
       lawIsSovereign := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2163 target=ArbitraryWillOverRuleOfLaw target_ccc=[1904] -/
theorem refutes_arbitrary_will_over_rule_of_law
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_ArbitraryWillOverRuleOfLaw M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h1904_ruleOfLaw.2.2.2.2.2] at h1; cases h1
  · rw [h.h1904_ruleOfLaw.2.2.2.2.1] at h2; cases h2

/-! ## MUT-2164: Isolated Retreat from the Common Good -/

/--
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
Permits citizens to seek their private good in isolation or exempts persons
from promoting the common good.
-/
def Mutant_IsolatedRetreatFromCommonGood (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.isolatedRetreatPermitted = true ∨
  ¬ (∀ p : M.Person, M.personMustPromoteCommonGood p)

/-- Counterfeit `M_heretic` witness permitting isolated retreat from the common good. -/
theorem mutant_isolated_retreat_from_common_good_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_IsolatedRetreatFromCommonGood M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       isolatedRetreatPermitted := true },
   Or.inl rfl⟩

/-- @mutant id=MUT-2164 target=IsolatedRetreatFromCommonGood target_ccc=[1905,1913,1926] -/
theorem refutes_isolated_retreat_from_common_good
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_IsolatedRetreatFromCommonGood M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h1905_individual.2.2.1] at h1; cases h1
  · exact h2 h.h1913_participation.2.2.1

/-! ## MUT-2165: Incomplete Common Good Pillars -/

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
Drops essential pillars of the common good or denies that it covers both
groups and individuals.
-/
def Mutant_IncompleteCommonGoodPillars (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.essentialElements.length ≠ 3 ∨ M.coversBothGroupsAndIndividuals = false

/-- Counterfeit `M_heretic` witness omitting essential elements of the common good. -/
theorem mutant_incomplete_common_good_pillars_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_IncompleteCommonGoodPillars M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       essentialElements := [.respectForPerson] },
   Or.inl (by simp)⟩

/-- @mutant id=MUT-2165 target=IncompleteCommonGoodPillars target_ccc=[1906,1925] -/
theorem refutes_incomplete_common_good_pillars
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_IncompleteCommonGoodPillars M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h1906_commonGood.2.2.2.2.2.2.2.2
  · rw [h.h1906_commonGood.2.1] at h2; cases h2

/-! ## MUT-2166: Persons Subordinated to Things -/

/--
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
Inverts the personalist social order by subordinating persons to material things.
-/
def Mutant_PersonsSubordinatedToThings (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.personsSubordinateToThings = true ∨ M.thingsSubordinateToPersons = false

/-- Counterfeit `M_heretic` witness subordinating persons to things. -/
theorem mutant_persons_subordinated_to_things_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_PersonsSubordinatedToThings M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       personsSubordinateToThings := true
       thingsSubordinateToPersons := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2166 target=PersonsSubordinatedToThings target_ccc=[1912] -/
theorem refutes_persons_subordinated_to_things
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_PersonsSubordinatedToThings M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h1912_personalist.2.2.1] at h1; cases h1
  · rw [h.h1912_personalist.2.1] at h2; cases h2

/-! ## MUT-2167: Fiscal Fraud and Evasion Permitted -/

/--
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Declares fraud and tax evasion compatible with justice.
-/
def Mutant_TaxFraudAndEvasionPermitted (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.compatibleWithJustice .fraudAndEvasion = true ∨ M.condemnsFraudAndEvasion = false

/-- Counterfeit `M_heretic` witness declaring fraud compatible with justice. -/
theorem mutant_tax_fraud_and_evasion_permitted_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_TaxFraudAndEvasionPermitted M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       compatibleWithJustice := fun _ => true
       condemnsFraudAndEvasion := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2167 target=TaxFraudAndEvasionPermitted target_ccc=[1916] -/
theorem refutes_tax_fraud_and_evasion_permitted
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_TaxFraudAndEvasionPermitted M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h1916_antiFraud.2.2.1] at h1; cases h1
  · rw [h.h1916_antiFraud.2.2.2.1] at h2; cases h2

/-! ## MUT-2168: Coercive Tyranny Declared Morally Acceptable -/

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1922 span=0..104 register=R3_DEONTIC
Declares a coercive tyranny morally acceptable even while failing to serve the
legitimate common good.
-/
def Mutant_TyrannyLegitimateRegime (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.regimeMorallyAcceptable .coerciveTyranny ∧
  M.servesLegitimateGood .coerciveTyranny = false

/-- Counterfeit `M_heretic` witness accepting coercive tyranny. -/
theorem mutant_tyranny_legitimate_regime_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_TyrannyLegitimateRegime M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       regimeMorallyAcceptable := fun _ => True },
   ⟨trivial, rfl⟩⟩

/-- @mutant id=MUT-2168 target=TyrannyLegitimateRegime target_ccc=[1901,1922] -/
theorem refutes_tyranny_legitimate_regime
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_TyrannyLegitimateRegime M := by
  intro hMut
  have hsrv := (h.h1901_regimes.2.1 .coerciveTyranny).mp hMut.1
  rw [hMut.2] at hsrv
  cases hsrv

/-! ## MUT-2169: Evil Means Admissible in Legitimate Defense -/

/--
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Allows legitimate defense via an intrinsically evil chosen object or evil means,
violating the double-effect boundary.
-/
def Mutant_EvilMeansInDefenseAdmissible (M : CanonicalParticipationSocialLifeModel) : Prop :=
  M.defenseDoubleEffect.chosenObjectGoodOrNeutral = false ∨
  M.defenseDoubleEffect.goodEffectNotViaEvilMeans = false

/-- Counterfeit `M_heretic` witness choosing an evil object in defense. -/
theorem mutant_evil_means_in_defense_admissible_counterfeit_sat :
    ∃ M : CanonicalParticipationSocialLifeModel, Mutant_EvilMeansInDefenseAdmissible M :=
  ⟨{ canonicalParticipationSocialLifeModel with
       defenseDoubleEffect :=
         { chosenObjectGoodOrNeutral := false
           evilEffectUnintendedSideEffect := true
           goodEffectNotViaEvilMeans := true
           proportionatelyGraveReason := true } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2169 target=EvilMeansInDefenseAdmissible target_ccc=[1909] -/
theorem refutes_evil_means_in_defense_admissible
    (M : CanonicalParticipationSocialLifeModel) (h : CanonicalParticipationSocialLifeBody M) :
    ¬ Mutant_EvilMeansInDefenseAdmissible M := by
  intro hMut
  have hadm : M.defenseDoubleEffect.isAdmissible = true := h.h1909_peace.2.2.2.2
  have hbad : M.defenseDoubleEffect.isAdmissible = false :=
    DoubleEffectBoundary.chosen_evil_means_inadmissible M.defenseDoubleEffect hMut
  rw [hbad] at hadm
  cases hadm

end FormalCCC.Mutants.Pillar3.ParticipationSocialLife
