import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.TenthCommandment
import FormalCCC.BlindB.Pillar3.TenthCommandment
import FormalCCC.Adjudicated.Pillar3.TenthCommandment
import FormalCCC.Models.Pillar3.TenthCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_26_TenthCommandment`
(`CCC 2534..2557`, reserved `MUT-2460 .. MUT-2479`):
- `MUT-2460`: `OneElementLawGraceCollapse` (`CCC 2541, 2542, 2543`)
- `MUT-2461`: `OneElementTenthActCollapse` (`CCC 2536, 2537, 2539`)
- `MUT-2462`: `OldLawJustifiesByItself` (`CCC 2541, 2542, 2543`)
- `MUT-2463`: `AvariceAndGreedPermitted` (`CCC 2536`)
- `MUT-2464`: `CommercialProfiteeringExcused` (`CCC 2537`)
- `MUT-2465`: `AllDesireOfNeighborsGoodsForbidden` (`CCC 2535, 2537`)
- `MUT-2466`: `EnvyNotCapitalSin` (`CCC 2538, 2539`)
- `MUT-2467`: `GraveEnvyNeverMortal` (`CCC 2539`)
- `MUT-2468`: `VenialEnvyTreatedAsMortal` (`CCC 2539`)
- `MUT-2469`: `BaptismalEnvyRemedyDisabled` (`CCC 2540`)
- `MUT-2470`: `FiniteGoodSatisfiesInfiniteDesire` (`CCC 2548, 2550, 2557`)
- `MUT-2471`: `EvangelicalDetachmentRejected` (`CCC 2544, 2545, 2546`)
- `MUT-2472`: `DecalogueInteriorLinkSevered` (`CCC 2534`)
- `MUT-2473`: `SpiritLedGraceDropsPassionDiscipline` (`CCC 2543, 2555`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalTenthCommandmentModel, Mutant_<Name> M`
   (explicit counterfeit `M_heretic` without `CanonicalTenthCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalTenthCommandmentBody`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Mutants.Pillar3.TenthCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.TenthCommandment
open FormalCCC.Models.Pillar3.TenthCommandment
open FormalCCC.BlindA.Pillar3.TenthCommandment
  (isLegitimateDesireForNeighborsGood profileOfOccupationalKind
   EnvyEvaluation EnvyRemedyProfile EvangelicalDetachmentProfile)
open FormalCCC.BlindB.Pillar3.TenthCommandment
  (evaluateSensitiveAppetite hasCriminalDesirePattern classifyEnvy
   evaluatePovertyDisposition)

/-! ## MUT-2460: One-Element Law-Grace State Collapse -/

/--
@provenance ccc_id=2541 span=0..385 register=R1_ONTOLOGY
@provenance ccc_id=2542 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=2543 span=0..353 register=R1_ONTOLOGY
Collapses unassisted Old Law conflict and Spirit-led grace righteousness to one state.
-/
def Mutant_OneElementLawGraceCollapse (M : CanonicalTenthCommandmentModel) : Prop :=
  M.unassistedLawState = M.spiritLedGraceState

/-- Counterfeit `M_heretic` witness collapsing `LawGraceState` to `Unit`. -/
theorem mutant_one_element_law_grace_collapse_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_OneElementLawGraceCollapse M :=
  ⟨{ canonicalTenthCommandmentModel with
       LawGraceState := Unit
       unassistedLawState := ()
       spiritLedGraceState := ()
       justifiesByItself := fun _ => false
       revealsDisorderedLust := fun _ => true
       isSpiritLedJustified := fun _ => true },
   rfl⟩

/-- @mutant id=MUT-2460 target=OneElementLawGraceCollapse target_ccc=[2541,2542,2543] -/
theorem refutes_one_element_law_grace_collapse
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_OneElementLawGraceCollapse M :=
  h.distinctLawGraceStates

/-! ## MUT-2461: One-Element Action Collapse -/

/--
@provenance ccc_id=2536 span=0..525 register=R3_DEONTIC
@provenance ccc_id=2537 span=0..720 register=R3_DEONTIC
@provenance ccc_id=2539 span=0..393 register=R3_DEONTIC
Collapses covetousness or mortal envy into just acquisition.
-/
def Mutant_OneElementTenthActCollapse (M : CanonicalTenthCommandmentModel) : Prop :=
  M.covetousAct = M.justAcquisitionAct ∨ M.envyMortalAct = M.justAcquisitionAct

/-- Counterfeit `M_heretic` witness collapsing `Act` to `Unit`. -/
theorem mutant_one_element_tenth_act_collapse_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_OneElementTenthActCollapse M :=
  ⟨{ canonicalTenthCommandmentModel with
       Act := Unit
       toKernelAct := fun _ => Ω₀.toKernelAct .justWagePaymentAct
       covetousAct := ()
       justAcquisitionAct := ()
       envyMortalAct := () },
   Or.inl rfl⟩

/-- @mutant id=MUT-2461 target=OneElementTenthActCollapse target_ccc=[2536,2537,2539] -/
theorem refutes_one_element_tenth_act_collapse
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_OneElementTenthActCollapse M := by
  intro hMut
  have hs := body_acts_separated M h
  rcases hMut with h1 | h2
  · have := hs.1
    rw [h1, hs.2.1] at this
    cases this
  · have := hs.2.2
    rw [h2, hs.2.1] at this
    cases this

/-! ## MUT-2462: Old Law Justifies by Itself -/

/--
@provenance ccc_id=2541 span=0..385 register=R1_ONTOLOGY
@provenance ccc_id=2542 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=2543 span=0..353 register=R1_ONTOLOGY
Claims the unassisted Old Law justifies without grace or faith in Christ.
-/
def Mutant_OldLawJustifiesByItself (M : CanonicalTenthCommandmentModel) : Prop :=
  M.justifiesByItself M.unassistedLawState = true ∨
  M.blindBOldLawEconomy.righteousnessByFaithInChrist = true

/-- Counterfeit `M_heretic` witness claiming self-justification under the Old Law. -/
theorem mutant_old_law_justifies_by_itself_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_OldLawJustifiesByItself M :=
  ⟨{ canonicalTenthCommandmentModel with
       justifiesByItself := fun _ => true
       blindBOldLawEconomy := { canonicalOldLawEconomy with righteousnessByFaithInChrist := true } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2462 target=OldLawJustifiesByItself target_ccc=[2541,2542,2543] -/
theorem refutes_old_law_justifies_by_itself
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_OldLawJustifiesByItself M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.oldLawCannotJustify] at h1; cases h1
  · rw [h.blindBOldLaw_ok] at h2; cases h2

/-! ## MUT-2463: Avarice and Greed Permitted -/

/--
@provenance ccc_id=2536 span=0..525 register=R3_DEONTIC
Removes intrinsic disorder from covetousness or denies unbounded accumulation in greed.
-/
def Mutant_AvariceAndGreedPermitted (M : CanonicalTenthCommandmentModel) : Prop :=
  (M.toKernelAct M.covetousAct).object.isIntrinsicallyDisordered = false ∨
  M.disorderedMerchantProfile.aimsUnboundedAccumulation = false

/-- Counterfeit `M_heretic` witness treating covetousness as ordered. -/
theorem mutant_avarice_and_greed_permitted_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_AvariceAndGreedPermitted M :=
  ⟨{ canonicalTenthCommandmentModel with
       covetousAct := .justWagePaymentAct
       disorderedMerchantProfile := profileOfOccupationalKind .ordinaryFairExchange },
   Or.inl rfl⟩

/-- @mutant id=MUT-2463 target=AvariceAndGreedPermitted target_ccc=[2536] -/
theorem refutes_avarice_and_greed_permitted
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_AvariceAndGreedPermitted M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.covetousActDisordered] at h1; cases h1
  · rw [h.merchantAccumulates] at h2; cases h2

/-! ## MUT-2464: Commercial Profiteering Excused -/

/--
@provenance ccc_id=2537 span=0..720 register=R3_DEONTIC
Excuses exploitative profiteering attitudes or invalidates ordinary fair exchange.
-/
def Mutant_CommercialProfiteeringExcused (M : CanonicalTenthCommandmentModel) : Prop :=
  hasCriminalDesirePattern M.commercialProfiteeringSample = false ∨
  isLegitimateDesireForNeighborsGood M.fairExchangeProfile = false

/-- Counterfeit `M_heretic` witness replacing profiteering with a clean profile. -/
theorem mutant_commercial_profiteering_excused_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_CommercialProfiteeringExcused M :=
  ⟨{ canonicalTenthCommandmentModel with
       commercialProfiteeringSample := canonicalCleanCommercial },
   Or.inl rfl⟩

/-- @mutant id=MUT-2464 target=CommercialProfiteeringExcused target_ccc=[2537] -/
theorem refutes_commercial_profiteering_excused
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_CommercialProfiteeringExcused M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.commercialProfiteeringDetected] at h1; cases h1
  · rw [h.fairExchangeLegitimate] at h2; cases h2

/-! ## MUT-2465: All Desire of Neighbor's Goods Forbidden -/

/--
@provenance ccc_id=2535 span=0..326 register=R3_DEONTIC
@provenance ccc_id=2537 span=0..720 register=R3_DEONTIC
Misclassifies licit just trade or natural vital appetite as disordered covetousness.
-/
def Mutant_AllDesireOfNeighborsGoodsForbidden (M : CanonicalTenthCommandmentModel) : Prop :=
  evaluateSensitiveAppetite M.justTradeAppetiteSample = .disorderedCovetousDesire ∨
  evaluateSensitiveAppetite M.naturalAppetiteSample = .disorderedCovetousDesire

/-- Counterfeit `M_heretic` witness collapsing just trade into disordered appetite. -/
theorem mutant_all_desire_of_neighbors_goods_forbidden_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_AllDesireOfNeighborsGoodsForbidden M :=
  ⟨{ canonicalTenthCommandmentModel with
       justTradeAppetiteSample := canonicalDisorderedAppetite },
   Or.inl rfl⟩

/-- @mutant id=MUT-2465 target=AllDesireOfNeighborsGoodsForbidden target_ccc=[2535,2537] -/
theorem refutes_all_desire_of_neighbors_goods_forbidden
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_AllDesireOfNeighborsGoodsForbidden M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.justTradeAppetiteLicit] at h1; cases h1
  · rw [h.naturalAppetiteOrdered] at h2; cases h2

/-! ## MUT-2466: Envy Not a Capital Sin -/

/--
@provenance ccc_id=2538 span=0..735 register=R3_DEONTIC
@provenance ccc_id=2539 span=0..393 register=R3_DEONTIC
Denies that envy is a capital sin or omits core daughter vices such as hatred and calumny.
-/
def Mutant_EnvyNotCapitalSin (M : CanonicalTenthCommandmentModel) : Prop :=
  M.isCapitalSin = false ∨
  .hatred ∉ M.daughterVices ∨
  .calumny ∉ M.daughterVices

/-- Counterfeit `M_heretic` witness stripping envy's capital status and daughter vices. -/
theorem mutant_envy_not_capital_sin_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_EnvyNotCapitalSin M :=
  ⟨{ canonicalTenthCommandmentModel with
       isCapitalSin := false
       daughterVices := [] },
   Or.inl rfl⟩

/-- @mutant id=MUT-2466 target=EnvyNotCapitalSin target_ccc=[2538,2539] -/
theorem refutes_envy_not_capital_sin
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_EnvyNotCapitalSin M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.isCapitalSin_ok] at h1; cases h1
  · exact h2 h.coversAllFiveDaughters.1
  · exact h3 h.coversAllFiveDaughters.2.2.1

/-! ## MUT-2467: Grave Envy Never Mortal -/

/--
@provenance ccc_id=2539 span=0..393 register=R3_DEONTIC
Blocks deliberate grave envy from being classified as mortal sin.
-/
def Mutant_GraveEnvyNeverMortal (M : CanonicalTenthCommandmentModel) : Prop :=
  classifyEnvy M.blindBMortalEnvy ≠ .mortal ∨
  classifySinGravity M.sampleMortalEnvy.toSinInput ≠ .mortal

/-- Counterfeit `M_heretic` witness downgrading mortal envy to venial. -/
theorem mutant_grave_envy_never_mortal_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_GraveEnvyNeverMortal M :=
  ⟨{ canonicalTenthCommandmentModel with
       blindBMortalEnvy := canonicalBlindBVenialEnvy
       sampleMortalEnvy := canonicalNonGraveEnvy },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-2467 target=GraveEnvyNeverMortal target_ccc=[2539] -/
theorem refutes_grave_envy_never_mortal
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_GraveEnvyNeverMortal M := by
  intro hMut
  have he := body_envy_mortal_vs_venial M h
  rcases hMut with h1 | h2
  · exact h1 he.1
  · exact h2 he.2.2.1

/-! ## MUT-2468: Venial Envy Treated as Mortal -/

/--
@provenance ccc_id=2539 span=0..393 register=R3_DEONTIC
Collapses non-grave envy (without wish for grave harm) into mortal sin.
-/
def Mutant_VenialEnvyTreatedAsMortal (M : CanonicalTenthCommandmentModel) : Prop :=
  classifyEnvy M.blindBVenialEnvy = .mortal ∨
  classifySinGravity M.sampleNonGraveEnvy.toSinInput = .mortal

/-- Counterfeit `M_heretic` witness promoting venial envy to mortal. -/
theorem mutant_venial_envy_treated_as_mortal_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_VenialEnvyTreatedAsMortal M :=
  ⟨{ canonicalTenthCommandmentModel with
       blindBVenialEnvy := canonicalBlindBMortalEnvy
       sampleNonGraveEnvy := canonicalMortalEnvy },
   Or.inl rfl⟩

/-- @mutant id=MUT-2468 target=VenialEnvyTreatedAsMortal target_ccc=[2539] -/
theorem refutes_venial_envy_treated_as_mortal
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_VenialEnvyTreatedAsMortal M := by
  intro hMut
  have he := body_envy_mortal_vs_venial M h
  rcases hMut with h1 | h2
  · rw [he.2.1] at h1; cases h1
  · exact he.2.2.2 h2

/-! ## MUT-2469: Baptismal Envy Remedy Disabled -/

/--
@provenance ccc_id=2540 span=0..458 register=R3_DEONTIC
Disables goodwill, humility, and providence as active remedies against envy.
-/
def Mutant_BaptismalEnvyRemedyDisabled (M : CanonicalTenthCommandmentModel) : Prop :=
  M.remedyProfile.isActiveCounter = false ∨
  M.remedyProfile.givesGloryToGod = false ∨
  M.baptizedCalledToStruggle = false

/-- Counterfeit `M_heretic` witness disabling baptismal remedies for envy. -/
theorem mutant_baptismal_envy_remedy_disabled_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_BaptismalEnvyRemedyDisabled M :=
  ⟨{ canonicalTenthCommandmentModel with
       remedyProfile := { canonicalEnvyRemedy with practicesGoodWill := false, givesGloryToGod := false }
       baptizedCalledToStruggle := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2469 target=BaptismalEnvyRemedyDisabled target_ccc=[2540] -/
theorem refutes_baptismal_envy_remedy_disabled
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_BaptismalEnvyRemedyDisabled M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.remedyActive.1] at h1; cases h1
  · rw [h.remedyActive.2] at h2; cases h2
  · rw [h.baptizedCalledToStruggle_ok] at h3; cases h3

/-! ## MUT-2470: Finite Good Satisfies Infinite Desire -/

/--
@provenance ccc_id=2548 span=0..334 register=R4_PASTORAL
@provenance ccc_id=2550 span=0..969 register=R4_PASTORAL
@provenance ccc_id=2557 span=0..124 register=R4_PASTORAL
Redirects heart focus or ultimate detachment preference away from beatific vision.
-/
def Mutant_FiniteGoodSatisfiesInfiniteDesire (M : CanonicalTenthCommandmentModel) : Prop :=
  M.detachment.preferredEnd ≠ .beatificVisionGod ∨
  M.heartFocus ≠ .beatificVisionGod

/-- Counterfeit `M_heretic` witness substituting a finite created good for beatific vision. -/
theorem mutant_finite_good_satisfies_infinite_desire_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_FiniteGoodSatisfiesInfiniteDesire M :=
  ⟨{ canonicalTenthCommandmentModel with
       heartFocus := .finiteCreatedGood
       detachment := { canonicalDetachmentProfile with preferredEnd := .finiteCreatedGood } },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-2470 target=FiniteGoodSatisfiesInfiniteDesire target_ccc=[2548,2550,2557] -/
theorem refutes_finite_good_satisfies_infinite_desire
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_FiniteGoodSatisfiesInfiniteDesire M := by
  intro hMut
  have hpref := body_detachment_preferred_end_is_beatific M h
  rcases hMut with h1 | h2
  · exact h1 hpref
  · exact h2 (h.heartFocus_eq_preferred.trans hpref)

/-! ## MUT-2471: Evangelical Detachment Rejected -/

/--
@provenance ccc_id=2544 span=0..387 register=R4_PASTORAL
@provenance ccc_id=2545 span=0..236 register=R4_PASTORAL
@provenance ccc_id=2546 span=0..339 register=R4_PASTORAL
Rejects detachment ordered to the Kingdom or collapses poverty of spirit into attachment.
-/
def Mutant_EvangelicalDetachmentRejected (M : CanonicalTenthCommandmentModel) : Prop :=
  M.detachment.isOrderedToKingdom = false ∨
  evaluatePovertyDisposition M.blindBDetachedProfile ≠ .evangelicalDetachment

/-- Counterfeit `M_heretic` witness replacing evangelical detachment with worldly attachment. -/
theorem mutant_evangelical_detachment_rejected_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_EvangelicalDetachmentRejected M :=
  ⟨{ canonicalTenthCommandmentModel with
       detachment := { canonicalDetachmentProfile with renouncesAbsoluteAttachment := false }
       blindBDetachedProfile :=
         { canonicalBlindBDetachedProfile with findsConsolationOnlyInRiches := true } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2471 target=EvangelicalDetachmentRejected target_ccc=[2544,2545,2546] -/
theorem refutes_evangelical_detachment_rejected
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_EvangelicalDetachmentRejected M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.detachmentOrdered] at h1; cases h1
  · exact h2 h.blindBDetached_ok

/-! ## MUT-2472: Decalogue Interior Link Severed -/

/--
@provenance ccc_id=2534 span=0..549 register=R3_DEONTIC
Severs the Tenth Commandment's link to the ninth, seventh, or fifth precepts and heart intentions.
-/
def Mutant_DecalogueInteriorLinkSevered (M : CanonicalTenthCommandmentModel) : Prop :=
  M.completesNinthPrecept = false ∨
  M.blocksRootOfSeventh = false ∨
  M.blocksRootOfFifth = false ∨
  M.governsInteriorIntentions = false

/-- Counterfeit `M_heretic` witness severing interior Decalogue linkages. -/
theorem mutant_decalogue_interior_link_severed_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_DecalogueInteriorLinkSevered M :=
  ⟨{ canonicalTenthCommandmentModel with
       completesNinthPrecept := false
       blocksRootOfSeventh := false
       blocksRootOfFifth := false
       governsInteriorIntentions := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2472 target=DecalogueInteriorLinkSevered target_ccc=[2534] -/
theorem refutes_decalogue_interior_link_severed
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_DecalogueInteriorLinkSevered M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.completesNinthPrecept_ok] at h1; cases h1
  · rw [h.blocksRootOfSeventh_ok] at h2; cases h2
  · rw [h.blocksRootOfFifth_ok] at h3; cases h3
  · rw [h.governsInteriorIntentions_ok] at h4; cases h4

/-! ## MUT-2473: Spirit-Led Grace Drops Passion Discipline -/

/--
@provenance ccc_id=2543 span=0..353 register=R1_ONTOLOGY
@provenance ccc_id=2555 span=0..137 register=R4_PASTORAL
Decouples life in the Spirit from crucifying disordered passions and forming spiritual desire.
-/
def Mutant_SpiritLedGraceDropsPassionDiscipline (M : CanonicalTenthCommandmentModel) : Prop :=
  M.crucifiesDisorderedPassions = false ∨
  M.instructsInSpiritDesires = false ∨
  M.isSpiritLedJustified M.spiritLedGraceState = false

/-- Counterfeit `M_heretic` witness dropping passion discipline under grace. -/
theorem mutant_spirit_led_grace_drops_passion_discipline_counterfeit_sat :
    ∃ M : CanonicalTenthCommandmentModel, Mutant_SpiritLedGraceDropsPassionDiscipline M :=
  ⟨{ canonicalTenthCommandmentModel with
       crucifiesDisorderedPassions := false
       instructsInSpiritDesires := false
       isSpiritLedJustified := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2473 target=SpiritLedGraceDropsPassionDiscipline target_ccc=[2543,2555] -/
theorem refutes_spirit_led_grace_drops_passion_discipline
    (M : CanonicalTenthCommandmentModel) (h : CanonicalTenthCommandmentBody M) :
    ¬ Mutant_SpiritLedGraceDropsPassionDiscipline M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.crucifiesDisorderedPassions_ok] at h1; cases h1
  · rw [h.instructsInSpiritDesires_ok] at h2; cases h2
  · rw [h.graceJustifiesThroughFaith] at h3; cases h3

end FormalCCC.Mutants.Pillar3.TenthCommandment
