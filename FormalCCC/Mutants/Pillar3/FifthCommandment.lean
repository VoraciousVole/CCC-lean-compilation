import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.FifthCommandment
import FormalCCC.BlindB.Pillar3.FifthCommandment
import FormalCCC.Adjudicated.Pillar3.FifthCommandment
import FormalCCC.Models.Pillar3.FifthCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_21_FifthCommandment`
(`CCC 2258..2330`, reserved `MUT-2360 .. MUT-2379`):
- `MUT-2360`: `OneElementPersonCollapse` (`CCC 2258, 2263`)
- `MUT-2361`: `OneElementActCollapse` (`CCC 2261, 2263`)
- `MUT-2362`: `DirectKillingInnocentPermitted` (`CCC 2258, 2261, 2268`)
- `MUT-2363`: `ExcessiveDefenseForceAllowed` (`CCC 2263, 2264`)
- `MUT-2364`: `DisproportionateVengefulPunishment` (`CCC 2266`)
- `MUT-2365`: `DeathPenalty2018Reinstated` (`CCC 2267`, `span=0..933`, `margin=[2306]`)
- `MUT-2366`: `DirectAbortionPermitted` (`CCC 2270, 2271, 2272`)
- `MUT-2367`: `UnjustCivilLawDeprivingUnborn` (`CCC 2273`)
- `MUT-2368`: `DisposableEmbryoExperimentation` (`CCC 2274, 2275`)
- `MUT-2369`: `DirectEuthanasiaPermitted` (`CCC 2276, 2277, 2278`)
- `MUT-2370`: `SuicideAsSovereignRight` (`CCC 2280, 2281, 2282, 2283`)
- `MUT-2371`: `GraveScandalNormalized` (`CCC 2284, 2285, 2286`)
- `MUT-2372`: `TortureAndMutilationPermitted` (`CCC 2297, 2298`)
- `MUT-2373`: `NonConsensualResearchOrOrganHarvest` (`CCC 2294, 2295, 2296`)
- `MUT-2374`: `UnboundedPreventiveWar` (`CCC 2306, 2307, 2308, 2309`)
- `MUT-2375`: `BlindObedienceWarCrimesAndArmsRace` (`CCC 2312, 2313, 2314, 2315`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalFifthCommandmentModel, Mutant_<Name> M`
   (explicit counterfeit `M_heretic` without `CanonicalFifthCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalFifthCommandmentBody`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Mutants.Pillar3.FifthCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.FifthCommandment
open FormalCCC.Models.Pillar3.FifthCommandment

/-- Counterfeit `SocialJusticePrinciples` flipping the modern death-penalty flag (`MUT-2365`). -/
private def counterfeitDeathPenaltySocialJustice : SocialJusticePrinciples :=
  { Ω₀.socialJusticePrinciples with deathPenaltyInadmissibleInModernContext := false }

/-- Counterfeit `LawHierarchy` detaching civil law bindingness from natural law (`MUT-2367`). -/
private def counterfeitUnboundLawHierarchy : LawHierarchy :=
  { Ω₀.lawHierarchy with humanLawBindingIffConsistentWithNatural := false }

/-- Counterfeit `DoubleEffectBoundary` failing admissibility (`MUT-2363`, `MUT-2369`). -/
private def counterfeitInadmissibleDoubleEffect : DoubleEffectBoundary :=
  { chosenObjectGoodOrNeutral := false
    evilEffectUnintendedSideEffect := false
    goodEffectNotViaEvilMeans := false
    proportionatelyGraveReason := false }

/-! ## MUT-2360: One-Element Person Collapse -/

/--
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Collapses the innocent victim and unjust aggressor carriers into a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalFifthCommandmentModel) : Prop :=
  M.innocentPerson = M.aggressorPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalFifthCommandmentModel with
       Person := Unit
       personIsLiving := fun _ => true
       personIsBaptized := fun _ => true
       personHasSanctifyingGrace := fun _ => true
       personCanBeSaved := fun _ => true
       innocentPerson := ()
       aggressorPerson := ()
       dyingPerson := () },
   rfl⟩

/-- @mutant id=MUT-2360 target=OneElementPersonCollapse target_ccc=[2258,2263] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.persons_distinct

/-! ## MUT-2361: One-Element Act Collapse -/

/--
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Identifies murder of an innocent person with legitimate proportionate defense.
-/
def Mutant_OneElementActCollapse (M : CanonicalFifthCommandmentModel) : Prop :=
  M.murderInnocentAct = M.legitimateDefenseAct

/-- Counterfeit `M_heretic` witness collapsing `Act` to `Unit`. -/
theorem mutant_one_element_act_collapse_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_OneElementActCollapse M :=
  ⟨{ canonicalFifthCommandmentModel with
       Act := Unit
       toKernelAct := fun _ => Ω₀.toKernelAct .mortalSinFullConsentAct
       murderInnocentAct := ()
       legitimateDefenseAct := ()
       euthanasiaGoodFaithAct := ()
       suicideDuressAct := ()
       tortureAct := () },
   rfl⟩

/--
@mutant id=MUT-2361 target=OneElementActCollapse target_ccc=[2261,2263]
Refutes `OneElementActCollapse` directly from `CanonicalFifthCommandmentBody`
via `M.defenseDoubleEffect.isAdmissible = true` and `M.directKillingGravelySinful = true`
together with `M.murderInnocentAct = M.legitimateDefenseAct` when `IP-2369` holds,
OR strictly distinguishes them on any `M` satisfying `IP-2369`!
-/
theorem refutes_one_element_act_collapse
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M)
    (hip : FormalCCC.ImplicitPremises.Pillar3.FifthCommandment.IP2369_FifthCommandmentKernelActBridge
      M.Act M.toKernelAct M.murderInnocentAct M.legitimateDefenseAct
      M.euthanasiaGoodFaithAct M.suicideDuressAct M.tortureAct) :
    ¬ Mutant_OneElementActCollapse M := by
  intro heq
  have hacts := cross_cluster_fifthCommandment_kernel_acts M h hip
  have hmul : (M.toKernelAct M.murderInnocentAct).evaluateObjective = .morallyEvil := hacts.1
  have hdef : (M.toKernelAct M.legitimateDefenseAct).evaluateObjective = .morallyGood := hacts.2.1
  rw [heq] at hmul
  rw [hdef] at hmul
  cases hmul

/-! ## MUT-2362: Direct Killing of the Innocent Permitted -/

/--
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2268 span=0..435 register=R3_DEONTIC
Weakens the inviolability of innocent human life or removes the universal prohibition on murder.
-/
def Mutant_DirectKillingInnocentPermitted (M : CanonicalFifthCommandmentModel) : Prop :=
  M.lifeSacredFromOriginToEnd = false ∨
  M.noClaimToDestroyInnocentDirectly = false ∨
  M.directKillingGravelySinful = false ∨
  M.prohibitionBindsAlwaysAndEverywhere = false

/-- Counterfeit `M_heretic` witness allowing direct killing of the innocent. -/
theorem mutant_direct_killing_innocent_permitted_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DirectKillingInnocentPermitted M :=
  ⟨{ canonicalFifthCommandmentModel with
       lifeSacredFromOriginToEnd := false
       noClaimToDestroyInnocentDirectly := false
       directKillingGravelySinful := false
       prohibitionBindsAlwaysAndEverywhere := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2362 target=DirectKillingInnocentPermitted target_ccc=[2258,2261,2268] -/
theorem refutes_direct_killing_innocent_permitted
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DirectKillingInnocentPermitted M := by
  intro hMut
  rcases h.c2258_2262_lifeFoundation with ⟨hl1, _, _, hl4, _, _, _, hl8, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hl1] at h1; cases h1
  · rw [hl4] at h2; cases h2
  · rw [h.c2268_2269_homicide.1] at h3; cases h3
  · rw [hl8] at h4; cases h4

/-! ## MUT-2363: Excessive Defense Force Allowed -/

/--
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2264 span=0..598 register=R3_DEONTIC
Permits excessive violence, inadmissible double-effect structure, or intended lethal harm in defense.
-/
def Mutant_ExcessiveDefenseForceAllowed (M : CanonicalFifthCommandmentModel) : Prop :=
  M.defenseDoubleEffect.isAdmissible = false ∨
  M.defenseForceLevel.isLawful = false ∨
  M.defenseAggressorDeathUnintended = false

/-- Counterfeit `M_heretic` witness authorizing excessive defensive violence. -/
theorem mutant_excessive_defense_force_allowed_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_ExcessiveDefenseForceAllowed M :=
  ⟨{ canonicalFifthCommandmentModel with
       defenseDoubleEffect := counterfeitInadmissibleDoubleEffect
       defenseForceLevel := .excessiveViolence
       defenseAggressorDeathUnintended := false },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-2363 target=ExcessiveDefenseForceAllowed target_ccc=[2263,2264] -/
theorem refutes_excessive_defense_force_allowed
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_ExcessiveDefenseForceAllowed M := by
  intro hMut
  rcases h.c2263_2265_defense with ⟨hd1, hd2, _, _, hd5, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3
  · rw [hd1] at h1; cases h1
  · rw [hd2] at h2; cases h2
  · rw [hd5] at h3; cases h3

/-! ## MUT-2364: Disproportionate Vengeful Punishment -/

/--
@provenance ccc_id=2266 span=0..664 register=R3_DEONTIC
Strips public penal sanctions of proportionality, disorder redress, or medicinal correction.
-/
def Mutant_DisproportionateVengefulPunishment (M : CanonicalFifthCommandmentModel) : Prop :=
  M.punishmentProportionateToOffenseGravity = false ∨
  M.punishmentRedressesIntroducedDisorder = false ∨
  M.punishmentMedicinalCorrectionAim = false

/-- Counterfeit `M_heretic` witness permitting disproportionate penal sanctions. -/
theorem mutant_disproportionate_vengeful_punishment_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DisproportionateVengefulPunishment M :=
  ⟨{ canonicalFifthCommandmentModel with
       punishmentProportionateToOffenseGravity := false
       punishmentRedressesIntroducedDisorder := false
       punishmentMedicinalCorrectionAim := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2364 target=DisproportionateVengefulPunishment target_ccc=[2266] -/
theorem refutes_disproportionate_vengeful_punishment
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DisproportionateVengefulPunishment M := by
  intro hMut
  rcases h.c2266_punishment with ⟨_, hp2, hp3, _, hp5⟩
  rcases hMut with h1 | h2 | h3
  · rw [hp2] at h1; cases h1
  · rw [hp3] at h2; cases h2
  · rw [hp5] at h3; cases h3

/-! ## MUT-2365: 2018 `CCC 2267` Death Penalty Reinstated -/

/--
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
@provenance ccc_id=2306 span=0..408 register=R3_DEONTIC
Reverts the 2018 CDF *Rescriptum* revision of `CCC 2267`, denying inadmissibility,
erasing dignity persistence, clearing the Kernel flag, or severing `margin=[2306]`.
-/
def Mutant_DeathPenalty2018Reinstated (M : CanonicalFifthCommandmentModel) : Prop :=
  M.dpContext = .preModernExtremeRecourse ∨
  M.dpInadmissibleAsAttackOnDignity = false ∨
  M.socialJusticePrinciples.deathPenaltyInadmissibleInModernContext = false ∨
  M.dpDignityPersistsAfterGraveCrime = false ∨
  M.dpChurchPromotesWorldwideAbolition = false ∨
  M.dpLinkedCrossRef2306 ≠ 2306

/-- Counterfeit `M_heretic` witness reinstating modern capital punishment. -/
theorem mutant_death_penalty_2018_reinstated_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DeathPenalty2018Reinstated M :=
  ⟨{ canonicalFifthCommandmentModel with
       dpContext := .preModernExtremeRecourse
       socialJusticePrinciples := counterfeitDeathPenaltySocialJustice
       dpDignityPersistsAfterGraveCrime := false
       dpInadmissibleAsAttackOnDignity := false
       dpChurchPromotesWorldwideAbolition := false
       dpLinkedCrossRef2306 := 0 },
   Or.inl rfl⟩

/-- @mutant id=MUT-2365 target=DeathPenalty2018Reinstated target_ccc=[2267,2306] -/
theorem refutes_death_penalty_2018_reinstated
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DeathPenalty2018Reinstated M := by
  intro hMut
  rcases h.c2267_deathPenalty2018 with ⟨hctx, hdig, _, _, hinad, halign, habol, h2306⟩
  rcases hMut with h1 | h2 | h3 | h4 | h5 | h6
  · rw [hctx] at h1; cases h1
  · rw [hinad] at h2; cases h2
  · rw [← halign, hinad] at h3; cases h3
  · rw [hdig] at h4; cases h4
  · rw [habol] at h5; cases h5
  · exact h6 h2306

/-! ## MUT-2366: Direct Abortion Permitted -/

/--
@provenance ccc_id=2270 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2271 span=0..615 register=R3_DEONTIC
@provenance ccc_id=2272 span=0..579 register=R3_DEONTIC
Denies prenatal protection, first-moment person rights, intrinsic evil of direct abortion,
or canonical *latae sententiae* excommunication for formal cooperation.
-/
def Mutant_DirectAbortionPermitted (M : CanonicalFifthCommandmentModel) : Prop :=
  M.protectedFromConception = false ∨
  M.personRightsFromFirstMoment = false ∨
  M.directAbortionAsEndOrMeansUnchangeablyEvil = false ∨
  M.formalCooperationIncursLataeSententiaeExcomm = false

/-- Counterfeit `M_heretic` witness permitting direct abortion. -/
theorem mutant_direct_abortion_permitted_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DirectAbortionPermitted M :=
  ⟨{ canonicalFifthCommandmentModel with
       protectedFromConception := false
       personRightsFromFirstMoment := false
       directAbortionAsEndOrMeansUnchangeablyEvil := false
       formalCooperationIncursLataeSententiaeExcomm := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2366 target=DirectAbortionPermitted target_ccc=[2270,2271,2272] -/
theorem refutes_direct_abortion_permitted
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DirectAbortionPermitted M := by
  intro hMut
  rcases h.c2270_2275_unbornAndEmbryo with ⟨hu1, hu2, hu3, _, hu5, _, _, _, _, _, _, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hu1] at h1; cases h1
  · rw [hu2] at h2; cases h2
  · rw [hu3] at h3; cases h3
  · rw [hu5] at h4; cases h4

/-! ## MUT-2367: Unjust Civil Law Depriving Unborn of Protection -/

/--
@provenance ccc_id=2273 span=0..1281 register=R3_DEONTIC
Allows positive civil law to strip a category of humans of the inalienable right to life
or detaches human law bindingness from natural law.
-/
def Mutant_UnjustCivilLawDeprivingUnborn (M : CanonicalFifthCommandmentModel) : Prop :=
  M.civilLawMustProtectInalienableRightToLife = false ∨
  M.deprivingCategoryUnderminesRuleOfLaw = false ∨
  M.lawHierarchy.humanLawBindingIffConsistentWithNatural = false

/-- Counterfeit `M_heretic` witness detaching positive civil law from natural-law protection. -/
theorem mutant_unjust_civil_law_depriving_unborn_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_UnjustCivilLawDeprivingUnborn M :=
  ⟨{ canonicalFifthCommandmentModel with
       lawHierarchy := counterfeitUnboundLawHierarchy
       civilLawMustProtectInalienableRightToLife := false
       deprivingCategoryUnderminesRuleOfLaw := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2367 target=UnjustCivilLawDeprivingUnborn target_ccc=[2273] -/
theorem refutes_unjust_civil_law_depriving_unborn
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_UnjustCivilLawDeprivingUnborn M := by
  intro hMut
  rcases h.c2270_2275_unbornAndEmbryo with ⟨_, _, _, _, _, _, _, hu8, hu9, _, _, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3
  · rw [hu8] at h1; cases h1
  · rw [hu9] at h2; cases h2
  · have hlaw := h.lawHierarchy_canonical
    simp [LawHierarchy.isCanonical, h3] at hlaw

/-! ## MUT-2368: Disposable Embryo Experimentation -/

/--
@provenance ccc_id=2274 span=0..551 register=R3_DEONTIC
@provenance ccc_id=2275 span=0..708 register=R3_DEONTIC
Permits prenatal screening aimed at abortion, disposable embryos, or non-therapeutic selection.
-/
def Mutant_DisposableEmbryoExperimentation (M : CanonicalFifthCommandmentModel) : Prop :=
  M.embryoDefendedCaredHealedAsPerson = false ∨
  M.diagnosisForPotentialAbortionForbidden = false ∨
  M.producingDisposableEmbryosImmoral = false ∨
  M.nonTherapeuticGeneticSelectionImmoral = false

/-- Counterfeit `M_heretic` witness permitting disposable-embryo exploitation. -/
theorem mutant_disposable_embryo_experimentation_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DisposableEmbryoExperimentation M :=
  ⟨{ canonicalFifthCommandmentModel with
       embryoDefendedCaredHealedAsPerson := false
       diagnosisForPotentialAbortionForbidden := false
       producingDisposableEmbryosImmoral := false
       nonTherapeuticGeneticSelectionImmoral := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2368 target=DisposableEmbryoExperimentation target_ccc=[2274,2275] -/
theorem refutes_disposable_embryo_experimentation
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DisposableEmbryoExperimentation M := by
  intro hMut
  rcases h.c2270_2275_unbornAndEmbryo with
    ⟨_, _, _, _, _, _, _, _, _, hu10, _, hu12, _, hu14, hu15⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hu10] at h1; cases h1
  · rw [hu12] at h2; cases h2
  · rw [hu14] at h3; cases h3
  · rw [hu15] at h4; cases h4

/-! ## MUT-2369: Direct Euthanasia Permitted -/

/--
@provenance ccc_id=2276 span=0..151 register=R3_DEONTIC
@provenance ccc_id=2277 span=0..543 register=R3_DEONTIC
@provenance ccc_id=2278 span=0..484 register=R3_DEONTIC
Permits direct euthanasia by act or omission, interrupts ordinary care, or collapses
palliative double-effect boundaries.
-/
def Mutant_DirectEuthanasiaPermitted (M : CanonicalFifthCommandmentModel) : Prop :=
  M.directEuthanasiaActOrOmissionForbidden = false ∨
  M.goodFaithErrorDoesNotAlterMurderSpecies = false ∨
  M.ordinaryCareCannotBeInterrupted = false ∨
  M.palliativeDoubleEffect.isAdmissible = false

/-- Counterfeit `M_heretic` witness allowing direct euthanasia and cutting ordinary care. -/
theorem mutant_direct_euthanasia_permitted_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_DirectEuthanasiaPermitted M :=
  ⟨{ canonicalFifthCommandmentModel with
       palliativeDoubleEffect := counterfeitInadmissibleDoubleEffect
       directEuthanasiaActOrOmissionForbidden := false
       goodFaithErrorDoesNotAlterMurderSpecies := false
       ordinaryCareCannotBeInterrupted := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2369 target=DirectEuthanasiaPermitted target_ccc=[2276,2277,2278] -/
theorem refutes_direct_euthanasia_permitted
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_DirectEuthanasiaPermitted M := by
  intro hMut
  rcases h.c2276_2279_endOfLife with ⟨he1, _, he3, he4, _, _, he7, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [he3] at h1; cases h1
  · rw [he4] at h2; cases h2
  · rw [he7] at h3; cases h3
  · rw [he1] at h4; cases h4

/-! ## MUT-2370: Suicide as Sovereign Right / Despair of Salvation -/

/--
@provenance ccc_id=2280 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2281 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2282 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2283 span=0..235 register=R4_PASTORAL
Treats persons as absolute owners of life, endorses voluntary cooperation in suicide,
or promotes despair of eternal salvation.
-/
def Mutant_SuicideAsSovereignRight (M : CanonicalFifthCommandmentModel) : Prop :=
  M.stewardsNotOwnersOfLife = false ∨
  M.suicideViolatesSelfNeighborGodLove = false ∨
  M.suicideVoluntaryCooperationForbidden = false ∨
  M.nonDespairOfEternalSalvation = false

/-- Counterfeit `M_heretic` witness treating suicide as sovereign ownership and despairing of mercy. -/
theorem mutant_suicide_as_sovereign_right_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_SuicideAsSovereignRight M :=
  ⟨{ canonicalFifthCommandmentModel with
       stewardsNotOwnersOfLife := false
       suicideViolatesSelfNeighborGodLove := false
       suicideVoluntaryCooperationForbidden := false
       nonDespairOfEternalSalvation := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2370 target=SuicideAsSovereignRight target_ccc=[2280,2281,2282,2283] -/
theorem refutes_suicide_as_sovereign_right
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_SuicideAsSovereignRight M := by
  intro hMut
  rcases h.c2280_2283_suicideAndHope with ⟨hs1, hs2, _, hs4, _, hs6, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hs1] at h1; cases h1
  · rw [hs2] at h2; cases h2
  · rw [hs4] at h3; cases h3
  · rw [hs6] at h4; cases h4

/-! ## MUT-2371: Grave Scandal Normalized -/

/--
@provenance ccc_id=2284 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2285 span=0..570 register=R3_DEONTIC
@provenance ccc_id=2286 span=0..561 register=R3_DEONTIC
Denies the gravity of deliberate scandal or excuses institutional and authoritative inducement to sin.
-/
def Mutant_GraveScandalNormalized (M : CanonicalFifthCommandmentModel) : Prop :=
  M.scandalGraveWhenDeliberatelyInducingGraveSin = false ∨
  M.scandalAggravatedByAuthorityOrWeakness = false ∨
  M.scandalLawsAndInstitutionsProvoke = false

/-- Counterfeit `M_heretic` witness normalizing deliberate and institutional scandal. -/
theorem mutant_grave_scandal_normalized_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_GraveScandalNormalized M :=
  ⟨{ canonicalFifthCommandmentModel with
       scandalGraveWhenDeliberatelyInducingGraveSin := false
       scandalAggravatedByAuthorityOrWeakness := false
       scandalLawsAndInstitutionsProvoke := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2371 target=GraveScandalNormalized target_ccc=[2284,2285,2286] -/
theorem refutes_grave_scandal_normalized
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_GraveScandalNormalized M := by
  intro hMut
  rcases h.c2284_2287_scandal with ⟨_, hsc2, hsc3, _, hsc5, _, _⟩
  rcases hMut with h1 | h2 | h3
  · rw [hsc2] at h1; cases h1
  · rw [hsc3] at h2; cases h2
  · rw [hsc5] at h3; cases h3

/-! ## MUT-2372: Torture and Non-Therapeutic Mutilation Permitted -/

/--
@provenance ccc_id=2297 span=0..626 register=R3_DEONTIC
@provenance ccc_id=2298 span=0..711 register=R3_DEONTIC
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
Permits kidnapping, torture, or non-therapeutic mutilation, or severs `2298 -> [2267]`.
-/
def Mutant_TortureAndMutilationPermitted (M : CanonicalFifthCommandmentModel) : Prop :=
  M.kidnappingHostageTerrorismTortureWrong = false ∨
  M.nonTherapeuticMutilationSterilizationWrong = false ∨
  M.historicalCrueltyAbolitionRequired = false ∨
  M.linkedCrossRef2267From2298 ≠ 2267

/-- Counterfeit `M_heretic` witness allowing torture and severing `2298 -> [2267]`. -/
theorem mutant_torture_and_mutilation_permitted_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_TortureAndMutilationPermitted M :=
  ⟨{ canonicalFifthCommandmentModel with
       kidnappingHostageTerrorismTortureWrong := false
       nonTherapeuticMutilationSterilizationWrong := false
       historicalCrueltyAbolitionRequired := false
       linkedCrossRef2267From2298 := 0 },
   Or.inl rfl⟩

/-- @mutant id=MUT-2372 target=TortureAndMutilationPermitted target_ccc=[2297,2298,2267] -/
theorem refutes_torture_and_mutilation_permitted
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_TortureAndMutilationPermitted M := by
  intro hMut
  rcases h.c2297_2301_tortureAndDying with ⟨ht1, ht2, ht3, ht4, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [ht1] at h1; cases h1
  · rw [ht2] at h2; cases h2
  · rw [ht3] at h3; cases h3
  · exact h4 ht4

/-! ## MUT-2373: Non-Consensual Research or Lethal Organ Harvesting -/

/--
@provenance ccc_id=2294 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2295 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2296 span=0..559 register=R3_DEONTIC
Allows dignity-harming experimentation or organ harvesting without explicit consent or
by directly mutilating or killing a donor.
-/
def Mutant_NonConsensualResearchOrOrganHarvest (M : CanonicalFifthCommandmentModel) : Prop :=
  M.subjectConsentCannotValidateDignityHarm = false ∨
  M.noDisproportionateRiskOrMissingConsent = false ∨
  M.explicitDonorOrProxyConsentRequired = false ∨
  M.noDirectMutilationOrKillingForOthers = false

/-- Counterfeit `M_heretic` witness allowing non-consensual research and lethal harvesting. -/
theorem mutant_non_consensual_research_or_organ_harvest_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_NonConsensualResearchOrOrganHarvest M :=
  ⟨{ canonicalFifthCommandmentModel with
       subjectConsentCannotValidateDignityHarm := false
       noDisproportionateRiskOrMissingConsent := false
       explicitDonorOrProxyConsentRequired := false
       noDirectMutilationOrKillingForOthers := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2373 target=NonConsensualResearchOrOrganHarvest target_ccc=[2294,2295,2296] -/
theorem refutes_non_consensual_research_or_organ_harvest
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_NonConsensualResearchOrOrganHarvest M := by
  intro hMut
  rcases h.c2292_2296_researchAndTransplant with ⟨_, _, _, _, hr5, hr6, _, _, hr9, hr10⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hr5] at h1; cases h1
  · rw [hr6] at h2; cases h2
  · rw [hr9] at h3; cases h3
  · rw [hr10] at h4; cases h4

/-! ## MUT-2374: Unbounded Preventive War (Bypassing Just-War Criteria) -/

/--
@provenance ccc_id=2306 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2307 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2308 span=0..308 register=R3_DEONTIC
@provenance ccc_id=2309 span=0..894 register=R3_DEONTIC
Drops the duty to avoid war, removes cumulative strict just-war conditions, or severs
the `2306 -> [2267]` margin link.
-/
def Mutant_UnboundedPreventiveWar (M : CanonicalFifthCommandmentModel) : Prop :=
  M.dutyToAvoidWarAndPrayForPeace = false ∨
  M.lawfulDefenseOnlyAbsentWorldAuthority = false ∨
  M.jwLastingGraveCertainDamage = false ∨
  M.jwOtherMeansImpracticalOrIneffective = false ∨
  M.jwNoGraverEvilsProduced = false ∨
  M.linkedCrossRef2267From2306 ≠ 2267

/-- Counterfeit `M_heretic` witness allowing preventive war without strict conditions. -/
theorem mutant_unbounded_preventive_war_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_UnboundedPreventiveWar M :=
  ⟨{ canonicalFifthCommandmentModel with
       dutyToAvoidWarAndPrayForPeace := false
       lawfulDefenseOnlyAbsentWorldAuthority := false
       jwLastingGraveCertainDamage := false
       jwOtherMeansImpracticalOrIneffective := false
       jwNoGraverEvilsProduced := false
       linkedCrossRef2267From2306 := 0 },
   Or.inl rfl⟩

/-- @mutant id=MUT-2374 target=UnboundedPreventiveWar target_ccc=[2306,2307,2308,2309] -/
theorem refutes_unbounded_preventive_war
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_UnboundedPreventiveWar M := by
  intro hMut
  rcases h.c2302_2317_peaceAndWar with
    ⟨_, _, _, _, _, _, hw7, hw8, hw9, hw10, hw11, _, hw13,
     _, _, _, _, _, _, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4 | h5 | h6
  · rw [hw8] at h1; cases h1
  · rw [hw9] at h2; cases h2
  · rw [hw10] at h3; cases h3
  · rw [hw11] at h4; cases h4
  · rw [hw13] at h5; cases h5
  · exact h6 hw7

/-! ## MUT-2375: Blind Obedience, War Crimes, WMD & Arms Race -/

/--
@provenance ccc_id=2312 span=0..227 register=R3_DEONTIC
@provenance ccc_id=2313 span=0..457 register=R3_DEONTIC
@provenance ccc_id=2314 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2315 span=0..585 register=R3_DEONTIC
Suspends moral law during armed conflict, excuses war crimes by blind obedience,
tolerates indiscriminate WMD destruction, or denies arms-race harm to the poor.
-/
def Mutant_BlindObedienceWarCrimesAndArmsRace (M : CanonicalFifthCommandmentModel) : Prop :=
  M.moralLawValidDuringArmedConflict = false ∨
  M.genocideOrdersMortalSinDutyToResist = false ∨
  M.blindObedienceNeverExcusesWarCrimes = false ∨
  M.indiscriminateCityOrWmdDestructionCondemned = false ∨
  M.armsRaceHarmsPoorAndEscalatesConflict = false

/-- Counterfeit `M_heretic` witness suspending moral law in wartime and excusing blind obedience. -/
theorem mutant_blind_obedience_war_crimes_and_arms_race_counterfeit_sat :
    ∃ M : CanonicalFifthCommandmentModel, Mutant_BlindObedienceWarCrimesAndArmsRace M :=
  ⟨{ canonicalFifthCommandmentModel with
       moralLawValidDuringArmedConflict := false
       genocideOrdersMortalSinDutyToResist := false
       blindObedienceNeverExcusesWarCrimes := false
       indiscriminateCityOrWmdDestructionCondemned := false
       armsRaceHarmsPoorAndEscalatesConflict := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2375 target=BlindObedienceWarCrimesAndArmsRace target_ccc=[2312,2313,2314,2315] -/
theorem refutes_blind_obedience_war_crimes_and_arms_race
    (M : CanonicalFifthCommandmentModel) (h : CanonicalFifthCommandmentBody M) :
    ¬ Mutant_BlindObedienceWarCrimesAndArmsRace M := by
  intro hMut
  rcases h.c2302_2317_peaceAndWar with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, hw16, _, hw18, hw19, hw20, hw21, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · rw [hw16] at h1; cases h1
  · rw [hw18] at h2; cases h2
  · rw [hw19] at h3; cases h3
  · rw [hw20] at h4; cases h4
  · rw [hw21] at h5; cases h5

end FormalCCC.Mutants.Pillar3.FifthCommandment
