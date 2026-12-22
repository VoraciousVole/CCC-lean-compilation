import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.MoralLaw
import FormalCCC.BlindB.Pillar3.MoralLaw
import FormalCCC.Adjudicated.Pillar3.MoralLaw
import FormalCCC.Models.Pillar3.MoralLaw

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_13_MoralLaw`
(`CCC 1949..1986`, reserved `MUT-2200 .. MUT-2219`):
- `MUT-2200`: `OneElementMoralLawCollapse` (`CCC 1952, 1959`)
- `MUT-2201`: `MoralPositivismEternalLawDecoupling` (`CCC 1951, 1952, 1954`)
- `MUT-2202`: `MutableRelativistNaturalLaw` (`CCC 1956, 1957, 1958`)
- `MUT-2203`: `BiologisticNaturalLawReduction` (`CCC 1955`)
- `MUT-2204`: `UnjustCivilLawClaimsBinding` (`CCC 1956, 1959`)
- `MUT-2205`: `MarcioniteRejectionOfOldLawContinuity` (`CCC 1961, 1962, 1963, 1968`)
- `MUT-2206`: `LegalismNewLawWithoutGrace` (`CCC 1965, 1966, 1972`)
- `MUT-2207`: `AntinomianDecalogueRejection` (`CCC 1955, 1962, 1970`)
- `MUT-2208`: `PelagianSelfJustificationAndSecularBeatitude` (`CCC 1949, 1953, 1966`)
- `MUT-2209`: `MandatoryAllCounselsOrDisplayReligion` (`CCC 1969, 1973, 1974`)
- `MUT-2210`: `ProportionalistExceptionToNegativePrecepts` (`CCC 1956, 1959`)

Every mutant exports BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalMoralLawModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalMoralLawBody`), AND
2. `refutes_<name> (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) : ¬ Mutant_<Name> M`
   (genuinely requiring `CanonicalMoralLawBody`).

All prose uses original paraphrased wording.
-/

namespace FormalCCC.Mutants.Pillar3.MoralLaw

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.MoralLaw
open FormalCCC.Models.Pillar3.MoralLaw

/-! ## MUT-2200: One-Element Moral Law Domain Collapse -/

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
Collapses distinct civil statutes, human exemplars, or moral act exemplars into
a single element.
-/
def Mutant_OneElementMoralLawCollapse (M : CanonicalMoralLawModel) : Prop :=
  M.justCivilSample = M.unjustCivilSample ∨
  M.primaryPerson = M.otherPerson ∨
  M.virtuousAct = M.mortalSinAct

/-- Counterfeit `M_heretic` witness collapsing `Statute` to `Unit`. -/
theorem mutant_one_element_moral_law_collapse_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_OneElementMoralLawCollapse M :=
  ⟨{ canonicalMoralLawModel with
       Statute := Unit
       justCivilSample := ()
       unjustCivilSample := ()
       derivationOf := fun _ => .conclusionByReflection
       consistentWithNatural := fun _ => true
       morallyBinding := fun _ => true
       refusalActOf := fun _ => .virtuousPrudenceAct },
   Or.inl rfl⟩

/-- @mutant id=MUT-2200 target=OneElementMoralLawCollapse target_ccc=[1952,1959] -/
theorem refutes_one_element_moral_law_collapse
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_OneElementMoralLawCollapse M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h.distinctCivilSamples h1
  · exact h.distinctPersons h2
  · exact h.distinctVirtuousVsMortal h3

/-! ## MUT-2201: Moral Positivism / Natural Law Decoupled from Eternal Law -/

/--
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
Decouples moral law and natural law from eternal law, divine wisdom, and
rational participation in providence.
-/
def Mutant_MoralPositivismEternalLawDecoupling (M : CanonicalMoralLawModel) : Prop :=
  M.rootedInEternalLawTruth = false ∨
  M.eternalLawIsUltimateSource = false ∨
  M.participatesInCreatorWisdomGoodness = false ∨
  M.lawHierarchy.naturalParticipatesInEternal = false

/-- Counterfeit `M_heretic` witness setting `rootedInEternalLawTruth := false`. -/
theorem mutant_moral_positivism_eternal_law_decoupling_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_MoralPositivismEternalLawDecoupling M :=
  ⟨{ canonicalMoralLawModel with rootedInEternalLawTruth := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2201 target=MoralPositivismEternalLawDecoupling target_ccc=[1951,1952,1954] -/
theorem refutes_moral_positivism_eternal_law_decoupling
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_MoralPositivismEternalLawDecoupling M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c1951_eternalTruth] at h1; cases h1
  · rw [h.c1952_eternalSource] at h2; cases h2
  · rw [h.c1954_participates] at h3; cases h3
  · have hc := h.lawHierarchyCanonical
    simp only [LawHierarchy.isCanonical, Bool.and_eq_true] at hc
    rw [hc.1.1.1.1] at h4; cases h4

/-! ## MUT-2202: Mutable / Relativist Natural Law -/

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
Asserts that natural law is historically mutable, abrogable, effaceable from
the heart, or stripped of common binding principles.
-/
def Mutant_MutableRelativistNaturalLaw (M : CanonicalMoralLawModel) : Prop :=
  M.cannotBeReplacedOrAbrogated = false ∨
  M.retainsCommonBindingPrinciples = false ∨
  M.immutableAcrossHistory = false ∨
  M.rulesRemainSubstantiallyValid = false ∨
  M.cannotBeEffacedFromHeart = false

/-- Counterfeit `M_heretic` witness setting `immutableAcrossHistory := false`. -/
theorem mutant_mutable_relativist_natural_law_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_MutableRelativistNaturalLaw M :=
  ⟨{ canonicalMoralLawModel with immutableAcrossHistory := false },
   Or.inr (Or.inr (Or.inl rfl))⟩

/-- @mutant id=MUT-2202 target=MutableRelativistNaturalLaw target_ccc=[1956,1957,1958] -/
theorem refutes_mutable_relativist_natural_law
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_MutableRelativistNaturalLaw M := by
  intro hMut
  have hi := natural_law_immutable_and_non_abrogable M h
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · rw [hi.2.2.1] at h1; cases h1
  · rw [hi.2.1] at h2; cases h2
  · rw [hi.2.2.2.1] at h3; cases h3
  · rw [hi.2.2.2.2.1] at h4; cases h4
  · rw [hi.2.2.2.2.2] at h5; cases h5

/-! ## MUT-2203: Biologistic Natural Law Reduction -/

/--
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
Reduces natural law to irrational biological instinct instead of rational human
nature.
-/
def Mutant_BiologisticNaturalLawReduction (M : CanonicalMoralLawModel) : Prop :=
  M.natureReference = .irrationalBiologicalNature ∨
  M.belongsToHumanRationalNature = false

/-- Counterfeit `M_heretic` witness switching `natureReference` to `.irrationalBiologicalNature`. -/
theorem mutant_biologistic_natural_law_reduction_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_BiologisticNaturalLawReduction M :=
  ⟨{ canonicalMoralLawModel with natureReference := .irrationalBiologicalNature },
   Or.inl rfl⟩

/-- @mutant id=MUT-2203 target=BiologisticNaturalLawReduction target_ccc=[1955] -/
theorem refutes_biologistic_natural_law_reduction
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_BiologisticNaturalLawReduction M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact natural_law_excludes_biologistic_reduction M h h1
  · rw [h.c1955_rationalNature] at h2; cases h2

/-! ## MUT-2204: Unjust Civil Law Claiming Conscience Binding -/

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
Claims that an unjust positive statute contrary to natural law remains morally
binding in conscience.
-/
def Mutant_UnjustCivilLawClaimsBinding (M : CanonicalMoralLawModel) : Prop :=
  M.morallyBinding M.unjustCivilSample = true ∨
  M.contraryStatuteForbidden = false ∨
  M.lawHierarchy.humanLawBindingIffConsistentWithNatural = false

/-- Counterfeit `M_heretic` witness declaring all statutes morally binding. -/
theorem mutant_unjust_civil_law_claims_binding_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_UnjustCivilLawClaimsBinding M :=
  ⟨{ canonicalMoralLawModel with morallyBinding := fun _ => true },
   Or.inl rfl⟩

/-- @mutant id=MUT-2204 target=UnjustCivilLawClaimsBinding target_ccc=[1956,1959] -/
theorem refutes_unjust_civil_law_claims_binding
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_UnjustCivilLawClaimsBinding M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · have hunjust := (unjust_civil_statute_not_binding M h).1
    rw [hunjust] at h1; cases h1
  · rw [h.c1956_contraryForbidden] at h2; cases h2
  · have hc := h.lawHierarchyCanonical
    simp only [LawHierarchy.isCanonical, Bool.and_eq_true] at hc
    rw [hc.2] at h3; cases h3

/-! ## MUT-2205: Marcionite Rejection of Old Law Continuity -/

/--
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
Denies the holiness or enduring value of the Old Law or asserts that the New Law
abolishes Old Law moral precepts.
-/
def Mutant_MarcioniteRejectionOfOldLawContinuity (M : CanonicalMoralLawModel) : Prop :=
  M.isHolySpiritualGoodYetImperfect = false ∨
  M.enduringTeachingLikeGodsWord = false ∨
  M.doesNotAbolishOldMoralPrecepts = false ∨
  M.authenticatedWithinSalvationCovenant = false

/-- Counterfeit `M_heretic` witness claiming the New Law abolishes Old Law precepts. -/
theorem mutant_marcionite_rejection_of_old_law_continuity_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_MarcioniteRejectionOfOldLawContinuity M :=
  ⟨{ canonicalMoralLawModel with doesNotAbolishOldMoralPrecepts := false },
   Or.inr (Or.inr (Or.inl rfl))⟩

/-- @mutant id=MUT-2205 target=MarcioniteRejectionOfOldLawContinuity target_ccc=[1961,1962,1963,1968] -/
theorem refutes_marcionite_rejection_of_old_law_continuity
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_MarcioniteRejectionOfOldLawContinuity M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c1963_holyImperfect] at h1; cases h1
  · rw [h.c1963_enduring] at h2; cases h2
  · rw [h.c1968_noAbolish] at h3; cases h3
  · rw [h.c1961_authenticated] at h4; cases h4

/-! ## MUT-2206: Legalism Reducing New Law to External Statute Without Grace -/

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
Reduces the New Law to external legal statutes stripped of interior Spirit-grace,
charity, sacramental communication, or filial love.
-/
def Mutant_LegalismNewLawWithoutGrace (M : CanonicalMoralLawModel) : Prop :=
  M.interiorLawWrittenOnHearts = false ∨
  M.graceOfSpiritViaFaithInChrist = false ∨
  M.operatesThroughCharity = false ∨
  M.sacramentsCommunicateGrace = false ∨
  M.actsFromLoveNotServileFear = false

/-- Counterfeit `M_heretic` witness denying interior Spirit-grace in the New Law. -/
theorem mutant_legalism_new_law_without_grace_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_LegalismNewLawWithoutGrace M :=
  ⟨{ canonicalMoralLawModel with graceOfSpiritViaFaithInChrist := false },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-2206 target=LegalismNewLawWithoutGrace target_ccc=[1965,1966,1972] -/
theorem refutes_legalism_new_law_without_grace
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_LegalismNewLawWithoutGrace M := by
  intro hMut
  have hn := new_law_interior_grace_and_filial_freedom M h
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · rw [hn.1] at h1; cases h1
  · rw [hn.2.1] at h2; cases h2
  · rw [hn.2.2.1] at h3; cases h3
  · rw [hn.2.2.2.1] at h4; cases h4
  · rw [hn.2.2.2.2.1] at h5; cases h5

/-! ## MUT-2207: Antinomian Rejection of Decalogue & Love Commandment -/

/--
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
Rejects the binding role of the Decalogue, the Golden Rule, or the New
Commandment of Love.
-/
def Mutant_AntinomianDecalogueRejection (M : CanonicalMoralLawModel) : Prop :=
  M.principalPreceptsInDecalogue = false ∨
  M.summedUpInDecalogue = false ∨
  M.summedInGoldenRule = false ∨
  M.containedInNewCommandmentOfLove = false

/-- Counterfeit `M_heretic` witness denying `summedUpInDecalogue`. -/
theorem mutant_antinomian_decalogue_rejection_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_AntinomianDecalogueRejection M :=
  ⟨{ canonicalMoralLawModel with summedUpInDecalogue := false },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-2207 target=AntinomianDecalogueRejection target_ccc=[1955,1962,1970] -/
theorem refutes_antinomian_decalogue_rejection
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_AntinomianDecalogueRejection M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c1955_decalogue] at h1; cases h1
  · rw [h.c1962_decalogue] at h2; cases h2
  · rw [h.c1970_goldenRule] at h3; cases h3
  · rw [h.c1970_newCommand] at h4; cases h4

/-! ## MUT-2208: Pelagian Self-Justification & Secular Beatitude Reduction -/

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
Allows unassisted self-justification, strict merit claims over God, or finite
created goods satisfying the infinite desire for beatitude.
-/
def Mutant_PelagianSelfJustificationAndSecularBeatitude (M : CanonicalMoralLawModel) : Prop :=
  M.justificationOrder.firstGraceStrictlyUnmerited = false ∨
  M.justificationOrder.precedingGraceInitiatesConversion = false ∨
  M.justificationOrder.noStrictClaimOverGod = false ∨
  M.beatitudeTeleology.satisfiesInfiniteDesire M.beatitudeTeleology.createdGoodEnd

/-- Counterfeit `M_heretic` witness allowing self-initiated first grace. -/
theorem mutant_pelagian_self_justification_and_secular_beatitude_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_PelagianSelfJustificationAndSecularBeatitude M :=
  ⟨{ canonicalMoralLawModel with
       justificationOrder :=
         { Ω₀.justificationOrder with firstGraceStrictlyUnmerited := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2208 target=PelagianSelfJustificationAndSecularBeatitude target_ccc=[1949,1953,1966] -/
theorem refutes_pelagian_self_justification_and_secular_beatitude
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_PelagianSelfJustificationAndSecularBeatitude M := by
  intro hMut
  have hb := moralLaw_blocks_pelagian_and_secular_reduction M h
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hb.2.2.1] at h1; cases h1
  · rw [hb.2.2.2.1] at h2; cases h2
  · rw [hb.2.2.2.2.1] at h3; cases h3
  · exact hb.1 h4

/-! ## MUT-2209: Mandatory All Counsels or Display-Oriented Religion -/

/--
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Compels every person to keep all evangelical counsels, collapses precept and
counsel aims, or directs New Law religious acts to human praise.
-/
def Mutant_MandatoryAllCounselsOrDisplayReligion (M : CanonicalMoralLawModel) : Prop :=
  M.everyPersonRequiredToKeepAllCounsels = true ∨
  M.preceptAim = M.counselAim ∨
  M.intendedAudience = .humanPraiseDisplay

/-- Counterfeit `M_heretic` witness requiring all persons to keep all counsels. -/
theorem mutant_mandatory_all_counsels_or_display_religion_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_MandatoryAllCounselsOrDisplayReligion M :=
  ⟨{ canonicalMoralLawModel with everyPersonRequiredToKeepAllCounsels := true },
   Or.inl rfl⟩

/-- @mutant id=MUT-2209 target=MandatoryAllCounselsOrDisplayReligion target_ccc=[1969,1973,1974] -/
theorem refutes_mandatory_all_counsels_or_display_religion
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_MandatoryAllCounselsOrDisplayReligion M := by
  intro hMut
  have hp := precepts_counsels_distinct_under_charity M h
  rcases hMut with h1 | h2 | h3
  · rw [hp.2.1] at h1; cases h1
  · exact hp.1 h2
  · rw [h.c1969_audience] at h3; cases h3

/-! ## MUT-2210: Proportionalist Exception to Negative Universal Precepts -/

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
Allows proportionate exceptions to universal negative moral precepts or removes
their permanent exceptionless binding force.
-/
def Mutant_ProportionalistExceptionToNegativePrecepts (M : CanonicalMoralLawModel) : Prop :=
  (M.toKernelAct M.mortalSinAct).evaluateObjective ≠ .morallyEvil ∨
  M.contraryStatuteForbidden = false ∨
  M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = false ∨
  M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = false

/-- Counterfeit `M_heretic` witness evaluating `mortalSinAct` as `.morallyGood`. -/
theorem mutant_proportionalist_exception_to_negative_precepts_counterfeit_sat :
    ∃ M : CanonicalMoralLawModel, Mutant_ProportionalistExceptionToNegativePrecepts M :=
  ⟨{ canonicalMoralLawModel with
       toKernelAct := fun _ => Ω₀.toKernelAct .virtuousPrudenceAct },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-2210 target=ProportionalistExceptionToNegativePrecepts target_ccc=[1956,1959] -/
theorem refutes_proportionalist_exception_to_negative_precepts
    (M : CanonicalMoralLawModel) (h : CanonicalMoralLawBody M) :
    ¬ Mutant_ProportionalistExceptionToNegativePrecepts M := by
  intro hMut
  have hnb := M.moralPreceptPolarity.negativeAlwaysBinding
  rcases hMut with h1 | h2 | h3 | h4
  · exact h1 h.mortalSinActEvil
  · rw [h.c1956_contraryForbidden] at h2; cases h2
  · rw [hnb.1] at h3; cases h3
  · rw [hnb.2] at h4; cases h4

end FormalCCC.Mutants.Pillar3.MoralLaw
