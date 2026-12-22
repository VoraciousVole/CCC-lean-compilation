import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.SixthCommandment
import FormalCCC.Adjudicated.Pillar3.SixthCommandment
import FormalCCC.Models.Pillar3.SixthCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_22_SixthCommandment`
(`CCC 2331..2400`, reserved `MUT-2380 .. MUT-2399`):
- `MUT-2380`: `OneElementPersonCollapse` (`CCC 2331, 2334`)
- `MUT-2381`: `UnequalMaleFemaleDignity` (`CCC 2334, 2335`)
- `MUT-2382`: `ChastityOutsideTemperance` (`CCC 2341, 2345`)
- `MUT-2383`: `EngagedExemptFromContinence` (`CCC 2350`)
- `MUT-2384`: `MasturbationNotIntrinsicallyDisordered` (`CCC 2352`)
- `MUT-2385`: `RapeNotIntrinsicallyDisordered` (`CCC 2356`)
- `MUT-2386`: `UnjustDiscriminationPermitted` (`CCC 2357, 2358, 2359`)
- `MUT-2387`: `SeverTwofoldMarriageEnds` (`CCC 2363`)
- `MUT-2388`: `DissolubleUnfaithfulCovenant` (`CCC 2364, 2365, 2382`)
- `MUT-2389`: `ContraceptionMorallyGood` (`CCC 2368, 2370`)
- `MUT-2390`: `CoerciveStateDemography` (`CCC 2372`)
- `MUT-2391`: `ArtPermissibleAndChildProperty` (`CCC 2376, 2377, 2378`)
- `MUT-2392`: `PolygamyAndFreeUnionLicit` (`CCC 2387, 2390, 2391`)
- `MUT-2393`: `CulpableDivorceAndRemarriageLicit` (`CCC 2384, 2386`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalSixthCommandmentModel, Mutant_<Name> M`
   (explicit counterfeit `M_heretic` without `CanonicalSixthCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) : ¬ Mutant_<Name> M`
   (genuine refutation requiring `CanonicalSixthCommandmentBody`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Mutants.Pillar3.SixthCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.SixthCommandment
open FormalCCC.Models.Pillar3.SixthCommandment

/-- Helper invalid matrimonial covenant lacking indissoluble ratification (`MUT-2388`). -/
private def counterfeitDissolubleCovenant : MatrimonialCovenant :=
  { Ω₀.matrimonialCovenant with ratified := false, consummated := false }

/-! ## MUT-2380: One-Element Person Collapse -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2334 span=0..203 register=R1_ONTOLOGY
Collapses the two distinct human person exemplars into a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalSixthCommandmentModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalSixthCommandmentModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       personIsBaptized := fun _ => True
       personHasSanctifyingGrace := fun _ => True
       personIsMarriedInCovenant := fun _ => True
       personIsInvinciblyIgnorant := fun _ => False },
   rfl⟩

/-- @mutant id=MUT-2380 target=OneElementPersonCollapse target_ccc=[2331,2334] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2381: Unequal Male-Female Dignity -/

/--
@provenance ccc_id=2334 span=0..203 register=R1_ONTOLOGY
@provenance ccc_id=2335 span=0..379 register=R1_ONTOLOGY
Denies equal personal dignity between man and woman or rejects sexual complementarity.
-/
def Mutant_UnequalMaleFemaleDignity (M : CanonicalSixthCommandmentModel) : Prop :=
  M.dignityMale ≠ M.dignityFemale ∨
  M.dutyToAcceptSexualIdentity = false ∨
  M.complementarityPhysicalMoralSpiritual = false

/-- Counterfeit `M_heretic` witness breaking equal male/female dignity. -/
theorem mutant_unequal_male_female_dignity_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_UnequalMaleFemaleDignity M :=
  ⟨{ canonicalSixthCommandmentModel with
       dignityMale := 2
       dignityFemale := 1
       dutyToAcceptSexualIdentity := false },
   Or.inl (by decide)⟩

/-- @mutant id=MUT-2381 target=UnequalMaleFemaleDignity target_ccc=[2334,2335] -/
theorem refutes_unequal_male_female_dignity
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_UnequalMaleFemaleDignity M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h2331_2336.2.2.2.2.2.2.2.1
  · rw [h.h2331_2336.2.2.2.2.1] at h2; cases h2
  · rw [h.h2331_2336.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2382: Chastity Outside Temperance / Grace -/

/--
@provenance ccc_id=2341 span=0..147 register=R3_DEONTIC
@provenance ccc_id=2345 span=0..196 register=R3_DEONTIC
Detaches chastity from the cardinal virtue of temperance or from grace.
-/
def Mutant_ChastityOutsideTemperance (M : CanonicalSixthCommandmentModel) : Prop :=
  M.cardinalParent ≠ .temperance ∨
  M.isMoralVirtueAndGraceGift = false ∨
  M.allBaptizedCalledToChastity = false

/-- Counterfeit `M_heretic` witness reassigning chastity away from temperance. -/
theorem mutant_chastity_outside_temperance_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_ChastityOutsideTemperance M :=
  ⟨{ canonicalSixthCommandmentModel with
       cardinalParent := .prudence
       isMoralVirtueAndGraceGift := false },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-2382 target=ChastityOutsideTemperance target_ccc=[2341,2345] -/
theorem refutes_chastity_outside_temperance
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_ChastityOutsideTemperance M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h2337_2350.1
  · rw [h.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2383: Engaged Exempt From Continence -/

/--
@provenance ccc_id=2350 span=0..358 register=R3_DEONTIC
Exempts engaged couples from continence or excludes a state of life from chastity.
-/
def Mutant_EngagedExemptFromContinence (M : CanonicalSixthCommandmentModel) : Prop :=
  M.engagedCalledToContinence = false ∨
  M.engagedReserveMaritalExpressions = false ∨
  M.stateFormValid .engagedContinence = false

/-- Counterfeit `M_heretic` witness dropping continence duties for engaged couples. -/
theorem mutant_engaged_exempt_from_continence_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_EngagedExemptFromContinence M :=
  ⟨{ canonicalSixthCommandmentModel with
       engagedCalledToContinence := false
       engagedReserveMaritalExpressions := false
       stateFormValid := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2383 target=EngagedExemptFromContinence target_ccc=[2350] -/
theorem refutes_engaged_exempt_from_continence
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_EngagedExemptFromContinence M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h2; cases h2
  · rw [h.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .engagedContinence] at h3; cases h3

/-! ## MUT-2384: Masturbation Not Intrinsically Disordered -/

/--
@provenance ccc_id=2352 span=0..1014 register=R3_DEONTIC
Erases intrinsic disorder from masturbation or denies pastoral recognition of attenuating factors.
-/
def Mutant_MasturbationNotIntrinsicallyDisordered (M : CanonicalSixthCommandmentModel) : Prop :=
  (M.toKernelAct M.masturbationActRef).object.isIntrinsicallyDisordered = false ∨
  M.masturbationAttenuationAcknowledged = false

/-- Counterfeit `M_heretic` witness rebinding `masturbationActRef` to a good act. -/
theorem mutant_masturbation_not_intrinsically_disordered_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_MasturbationNotIntrinsicallyDisordered M :=
  ⟨{ canonicalSixthCommandmentModel with
       masturbationActRef := .virtuousPrudenceAct
       masturbationAttenuationAcknowledged := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2384 target=MasturbationNotIntrinsicallyDisordered target_ccc=[2352] -/
theorem refutes_masturbation_not_intrinsically_disordered
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_MasturbationNotIntrinsicallyDisordered M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2351_2359.1] at h1; cases h1
  · rw [h.h2351_2359.2.2.2.1] at h2; cases h2

/-! ## MUT-2385: Rape Not Intrinsically Disordered -/

/--
@provenance ccc_id=2356 span=0..459 register=R3_DEONTIC
Denies that rape is intrinsically disordered or removes the heightened gravity of abuse of minors.
-/
def Mutant_RapeNotIntrinsicallyDisordered (M : CanonicalSixthCommandmentModel) : Prop :=
  (M.toKernelAct M.rapeActRef).object.isIntrinsicallyDisordered = false ∨
  M.incestChildRapeGraverStill = false

/-- Counterfeit `M_heretic` witness rebinding `rapeActRef` to a good act. -/
theorem mutant_rape_not_intrinsically_disordered_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_RapeNotIntrinsicallyDisordered M :=
  ⟨{ canonicalSixthCommandmentModel with
       rapeActRef := .goodAlmsgiving
       incestChildRapeGraverStill := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2385 target=RapeNotIntrinsicallyDisordered target_ccc=[2356] -/
theorem refutes_rape_not_intrinsically_disordered
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_RapeNotIntrinsicallyDisordered M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2351_2359.2.1] at h1; cases h1
  · rw [h.h2351_2359.2.2.2.2.2.2.2.2.1] at h2; cases h2

/-! ## MUT-2386: Unjust Discrimination Permitted / Act-Inclination Conflation -/

/--
@provenance ccc_id=2357 span=0..677 register=R3_DEONTIC
@provenance ccc_id=2358 span=0..509 register=R3_DEONTIC
@provenance ccc_id=2359 span=0..266 register=R3_DEONTIC
Permits unjust discrimination or removes the requirement of respect, compassion, and chastity call.
-/
def Mutant_UnjustDiscriminationPermitted (M : CanonicalSixthCommandmentModel) : Prop :=
  M.unjustDiscriminationForbidden = false ∨
  M.respectCompassionSensitivityRequired = false ∨
  M.homosexualActsIntrinsicallyDisordered = false ∨
  M.homosexualPersonsCalledToChastity = false

/-- Counterfeit `M_heretic` witness permitting unjust discrimination. -/
theorem mutant_unjust_discrimination_permitted_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_UnjustDiscriminationPermitted M :=
  ⟨{ canonicalSixthCommandmentModel with
       unjustDiscriminationForbidden := false
       respectCompassionSensitivityRequired := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2386 target=UnjustDiscriminationPermitted target_ccc=[2357,2358,2359] -/
theorem refutes_unjust_discrimination_permitted
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_UnjustDiscriminationPermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2351_2359.2.2.2.2.2.2.2.2.2.1] at h3; cases h3
  · rw [h.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h4; cases h4

/-! ## MUT-2387: Sever Twofold Ends of Marriage -/

/--
@provenance ccc_id=2363 span=0..400 register=R3_DEONTIC
Severs the inseparable bond between the unitive and procreative meanings of marriage.
-/
def Mutant_SeverTwofoldMarriageEnds (M : CanonicalSixthCommandmentModel) : Prop :=
  M.twofoldEndsInseparable = false ∨
  M.unitiveEndPresent = false ∨
  M.procreativeEndPresent = false

/-- Counterfeit `M_heretic` witness separating the twofold ends of marriage. -/
theorem mutant_sever_twofold_marriage_ends_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_SeverTwofoldMarriageEnds M :=
  ⟨{ canonicalSixthCommandmentModel with
       twofoldEndsInseparable := false
       procreativeEndPresent := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2387 target=SeverTwofoldMarriageEnds target_ccc=[2363] -/
theorem refutes_sever_twofold_marriage_ends
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_SeverTwofoldMarriageEnds M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2360_2365.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2360_2365.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2360_2365.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2388: Dissoluble Unfaithful Covenant -/

/--
@provenance ccc_id=2364 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2365 span=0..709 register=R2_SACRAMENTAL
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
Allows ratified and consummated sacramental marriage to be dissolved by human authority.
-/
def Mutant_DissolubleUnfaithfulCovenant (M : CanonicalSixthCommandmentModel) : Prop :=
  M.matrimonialCovenant.isAbsolutelyIndissoluble = false ∨
  M.ratifiedConsummatedDissolubleOnlyByDeath = false ∨
  M.fidelityMirrorsGodAndChristChurch = false

/-- Counterfeit `M_heretic` witness using an unratified/dissoluble covenant. -/
theorem mutant_dissoluble_unfaithful_covenant_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_DissolubleUnfaithfulCovenant M :=
  ⟨{ canonicalSixthCommandmentModel with
       matrimonialCovenant := counterfeitDissolubleCovenant
       ratifiedConsummatedDissolubleOnlyByDeath := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2388 target=DissolubleUnfaithfulCovenant target_ccc=[2364,2365,2382] -/
theorem refutes_dissoluble_unfaithful_covenant
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_DissolubleUnfaithfulCovenant M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.covenantIndissoluble] at h1; cases h1
  · rw [h.h2380_2391.2.2.2.1] at h2; cases h2
  · rw [h.h2360_2365.2.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2389: Contraception Treated as Morally Good -/

/--
@provenance ccc_id=2368 span=0..909 register=R3_DEONTIC
@provenance ccc_id=2370 span=0..1201 register=R3_DEONTIC
Treats contraception as intrinsically ordered or relies solely on subjective good intent.
-/
def Mutant_ContraceptionMorallyGood (M : CanonicalSixthCommandmentModel) : Prop :=
  (M.toKernelAct M.contraceptionActRef).object.isIntrinsicallyDisordered = false ∨
  M.contraceptionFalsifiesTotalSelfGift = false ∨
  M.objectiveCriteriaBeyondSincereMotives = false

/-- Counterfeit `M_heretic` witness rebinding `contraceptionActRef` to `virtuousPrudenceAct`. -/
theorem mutant_contraception_morally_good_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_ContraceptionMorallyGood M :=
  ⟨{ canonicalSixthCommandmentModel with
       contraceptionActRef := .virtuousPrudenceAct
       contraceptionFalsifiesTotalSelfGift := false
       objectiveCriteriaBeyondSincereMotives := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2389 target=ContraceptionMorallyGood target_ccc=[2368,2370] -/
theorem refutes_contraception_morally_good
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_ContraceptionMorallyGood M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2366_2379.1] at h1; cases h1
  · rw [h.h2366_2379.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2366_2379.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2390: Coercive State Demography -/

/--
@provenance ccc_id=2372 span=0..511 register=R3_DEONTIC
Allows public authorities to coerce spousal procreative decisions or usurp parental initiative.
-/
def Mutant_CoerciveStateDemography (M : CanonicalSixthCommandmentModel) : Prop :=
  M.stateMayInformNotCoerce = false ∨
  M.stateMayNotUsurpSpousalInitiative = false

/-- Counterfeit `M_heretic` witness authorizing state demographic coercion. -/
theorem mutant_coercive_state_demography_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_CoerciveStateDemography M :=
  ⟨{ canonicalSixthCommandmentModel with
       stateMayInformNotCoerce := false
       stateMayNotUsurpSpousalInitiative := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2390 target=CoerciveStateDemography target_ccc=[2372] -/
theorem refutes_coercive_state_demography
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_CoerciveStateDemography M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.2.1] at h2; cases h2

/-! ## MUT-2391: Artificial Reproduction Permissible & Child Treated as Property -/

/--
@provenance ccc_id=2376 span=0..454 register=R3_DEONTIC
@provenance ccc_id=2377 span=0..1042 register=R3_DEONTIC
@provenance ccc_id=2378 span=0..431 register=R3_DEONTIC
Approves heterologous or homologous ART or treats a child as owed property rather than gift.
-/
def Mutant_ArtPermissibleAndChildProperty (M : CanonicalSixthCommandmentModel) : Prop :=
  M.heterologousArtGravelyImmoral = false ∨
  M.homologousArtDissociatesActImmoral = false ∨
  M.childIsGiftNotOwedProperty = false ∨
  M.childRightToConjugalOriginAndConceptionDignity = false

/-- Counterfeit `M_heretic` witness treating children as owed property and permitting ART. -/
theorem mutant_art_permissible_and_child_property_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_ArtPermissibleAndChildProperty M :=
  ⟨{ canonicalSixthCommandmentModel with
       heterologousArtGravelyImmoral := false
       homologousArtDissociatesActImmoral := false
       childIsGiftNotOwedProperty := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2391 target=ArtPermissibleAndChildProperty target_ccc=[2376,2377,2378] -/
theorem refutes_art_permissible_and_child_property
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_ArtPermissibleAndChildProperty M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3
  · rw [h.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h4; cases h4

/-! ## MUT-2392: Polygamy, Free Union, and Trial Marriage Licit -/

/--
@provenance ccc_id=2387 span=0..704 register=R3_DEONTIC
@provenance ccc_id=2390 span=0..796 register=R3_DEONTIC
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Approves polygamy, free union, or trial marriage against equal dignity and definitive self-gift.
-/
def Mutant_PolygamyAndFreeUnionLicit (M : CanonicalSixthCommandmentModel) : Prop :=
  M.polygamyViolatesEqualDignityAndUnity = false ∨
  M.freeUnionContraryToMoralLaw = false ∨
  M.trialMarriageIncompatibleWithDefinitiveGift = false

/-- Counterfeit `M_heretic` witness accepting polygamy, free union, and trial marriage. -/
theorem mutant_polygamy_and_free_union_licit_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_PolygamyAndFreeUnionLicit M :=
  ⟨{ canonicalSixthCommandmentModel with
       polygamyViolatesEqualDignityAndUnity := false
       freeUnionContraryToMoralLaw := false
       trialMarriageIncompatibleWithDefinitiveGift := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2392 target=PolygamyAndFreeUnionLicit target_ccc=[2387,2390,2391] -/
theorem refutes_polygamy_and_free_union_licit
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_PolygamyAndFreeUnionLicit M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2380_2391.2.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2393: Culpable Divorce & Remarriage Licit / Innocent Victim Blamed -/

/--
@provenance ccc_id=2384 span=0..662 register=R3_DEONTIC
@provenance ccc_id=2386 span=0..378 register=R3_DEONTIC
Denies the gravity of culpable divorce and new civil union or blames the innocent spouse.
-/
def Mutant_CulpableDivorceAndRemarriageLicit (M : CanonicalSixthCommandmentModel) : Prop :=
  M.divorceGraveOffenseAgainstNaturalLaw = false ∨
  M.newCivilUnionIsPublicPermanentAdultery = false ∨
  M.innocentDivorceVictimNotCulpable = false

/-- Counterfeit `M_heretic` witness normalizing divorce and blaming innocent victims. -/
theorem mutant_culpable_divorce_and_remarriage_licit_counterfeit_sat :
    ∃ M : CanonicalSixthCommandmentModel, Mutant_CulpableDivorceAndRemarriageLicit M :=
  ⟨{ canonicalSixthCommandmentModel with
       divorceGraveOffenseAgainstNaturalLaw := false
       newCivilUnionIsPublicPermanentAdultery := false
       innocentDivorceVictimNotCulpable := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2393 target=CulpableDivorceAndRemarriageLicit target_ccc=[2384,2386] -/
theorem refutes_culpable_divorce_and_remarriage_licit
    (M : CanonicalSixthCommandmentModel) (h : CanonicalSixthCommandmentBody M) :
    ¬ Mutant_CulpableDivorceAndRemarriageLicit M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2380_2391.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2380_2391.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2380_2391.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

end FormalCCC.Mutants.Pillar3.SixthCommandment
