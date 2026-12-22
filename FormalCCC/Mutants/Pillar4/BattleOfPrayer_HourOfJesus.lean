import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.Adjudicated.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.Models.Pillar4.BattleOfPrayer_HourOfJesus

/-!
Adversarial Red-Team Mutant Suite for Pillar 4 Cluster
`P4_08_BattleOfPrayer_HourOfJesus` (`CCC 2725..2758`, reserved `MUT-2620 .. MUT-2639`):
- `MUT-2620`: `OneElementPersonCollapse` (`CCC 2725, 2733`)
- `MUT-2621`: `OneElementPrayerActCollapse` (`CCC 2725, 2733`)
- `MUT-2622`: `GraceFreeQuietismOrPelagianEffort` (`CCC 2725, 2744`)
- `MUT-2623`: `SpiritualCombatDenied` (`CCC 2725, 2752`)
- `MUT-2624`: `WorldlyMentalityAccepted` (`CCC 2727, 2753`)
- `MUT-2625`: `AcediaSlothPermitted` (`CCC 2733, 2755`)
- `MUT-2626`: `PresumptionSelfSufficiency` (`CCC 2732, 2733`)
- `MUT-2627`: `DrynessDespairAndUncheckedDistraction` (`CCC 2729, 2730, 2754`)
- `MUT-2628`: `FatalisticQuietismPetition` (`CCC 2736, 2744`)
- `MUT-2629`: `MagicalCoercionPetition` (`CCC 2737, 2744`)
- `MUT-2630`: `UnforgivingPetitionAccepted` (`CCC 2737, 2745`)
- `MUT-2631`: `PrayerDivorcedFromLife` (`CCC 2725, 2745, 2757`)
- `MUT-2632`: `UnceasingPrayerImpossibleInOrdinaryLife` (`CCC 2743, 2744, 2757`)
- `MUT-2633`: `B78CrossArticleAnchorBroken` (`CCC 2746, 2750, 2758`)

Every mutant proves BOTH:
- `mutant_*_counterfeit_sat : ∃ M : CanonicalBattleOfPrayerModel, Mutant_* M`
  (strictly **without** `CanonicalBattleOfPrayerBody`), AND
- `theorem refutes_* (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) : ¬ Mutant_* M`.
-/

namespace FormalCCC.Mutants.Pillar4.BattleOfPrayer_HourOfJesus

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar4.BattleOfPrayer_HourOfJesus
open FormalCCC.Models.Pillar4.BattleOfPrayer_HourOfJesus

/-! ## MUT-2620: One-Element Person Collapse -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
Collapses persevering and acedia persons into one point.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.perseveringPerson = M.acediaPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalBattleOfPrayerModel with
       Person := Unit
       perseveringPerson := ()
       acediaPerson := ()
       personOpenToGrace := fun _ => False },
   rfl⟩

/-- @mutant id=MUT-2620 target=OneElementPersonCollapse target_ccc=[2725,2733] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2621: One-Element PrayerAct Collapse -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
Collapses persevering prayer acts with acedia or presumption.
-/
def Mutant_OneElementPrayerActCollapse (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.perseveringAct = M.acediaAct ∨ M.perseveringAct = M.presumptuousAct

/-- Counterfeit `M_heretic` witness collapsing `PrayerAct` to `Unit`. -/
theorem mutant_one_element_prayer_act_collapse_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_OneElementPrayerActCollapse M :=
  ⟨{ canonicalBattleOfPrayerModel with
       PrayerAct := Unit
       toKernelPrayerAct := fun _ => Ω₀.toKernelPrayerAct .perseveringPrayerAct
       perseveringAct := ()
       presumptuousAct := ()
       acediaAct := () },
   Or.inl rfl⟩

/-- @mutant id=MUT-2621 target=OneElementPrayerActCollapse target_ccc=[2725,2733] -/
theorem refutes_one_element_prayer_act_collapse
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_OneElementPrayerActCollapse M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h.distinctActs.1 h1
  · exact h.distinctActs.2 h2

/-! ## MUT-2622: Grace-Free Quietism or Pelagian Effort -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
Denies either the synergy of grace and effort or preceding divine grace initiative.
-/
def Mutant_GraceFreeQuietismOrPelagianEffort (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.graceGiftAndDeterminedEffort = false ∨
  M.prayerPerseverance.cooperation.precedingDivineInitiative = false

/-- Counterfeit `M_heretic` witness removing grace-and-effort synergy. -/
theorem mutant_grace_free_quietism_or_pelagian_effort_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_GraceFreeQuietismOrPelagianEffort M :=
  ⟨{ canonicalBattleOfPrayerModel with graceGiftAndDeterminedEffort := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2622 target=GraceFreeQuietismOrPelagianEffort target_ccc=[2725,2744] -/
theorem refutes_grace_free_quietism_or_pelagian_effort
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_GraceFreeQuietismOrPelagianEffort M := by
  have hgi := prayerPerseverance_requires_grace_initiative h.perseveranceCanonical
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.graceAndEffort] at h1; cases h1
  · rw [hgi.1] at h2; cases h2

/-! ## MUT-2623: Denial of Spiritual Combat -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2752 span=0..260 register=R3_DEONTIC
Denies that prayer requires resistance against the disordered self and tempter.
-/
def Mutant_SpiritualCombatDenied (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.enemyResisted .wilesOfTempter = false ∨
  M.enemyResisted .disorderedSelf = false

/-- Counterfeit `M_heretic` witness denying combat against the tempter. -/
theorem mutant_spiritual_combat_denied_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_SpiritualCombatDenied M :=
  ⟨{ canonicalBattleOfPrayerModel with enemyResisted := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2623 target=SpiritualCombatDenied target_ccc=[2725,2752] -/
theorem refutes_spiritual_combat_denied
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_SpiritualCombatDenied M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.enemiesAll .wilesOfTempter] at h1; cases h1
  · rw [h.enemiesAll .disorderedSelf] at h2; cases h2

/-! ## MUT-2624: Acceptance of Secularized Worldly Mentalities -/

/--
@provenance ccc_id=2727 span=0..794 register=R3_DEONTIC
@provenance ccc_id=2753 span=0..283 register=R3_DEONTIC
Accepts utilitarian productivism or scientistic verificationism as norms of prayer.
-/
def Mutant_WorldlyMentalityAccepted (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.rejectsWorldlyError .utilitarianProductivism = false ∨
  M.rejectsWorldlyError .scientisticVerificationism = false

/-- Counterfeit `M_heretic` witness adopting worldly mentality errors. -/
theorem mutant_worldly_mentality_accepted_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_WorldlyMentalityAccepted M :=
  ⟨{ canonicalBattleOfPrayerModel with rejectsWorldlyError := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2624 target=WorldlyMentalityAccepted target_ccc=[2727,2753] -/
theorem refutes_worldly_mentality_accepted
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_WorldlyMentalityAccepted M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.worldlyErrorsAll .utilitarianProductivism] at h1; cases h1
  · rw [h.worldlyErrorsAll .scientisticVerificationism] at h2; cases h2

/-! ## MUT-2625: Acedia (Spiritual Sloth) Permitted -/

/--
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
@provenance ccc_id=2755 span=0..156 register=R3_DEONTIC
Permits acedia or denies that presumption opens the door to spiritual sloth.
-/
def Mutant_AcediaSlothPermitted (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.prayerPerseverance.resistsAcedia = false ∨
  M.presumptionOpensToAcedia = false

/-- Counterfeit `M_heretic` witness dropping resistance to acedia. -/
theorem mutant_acedia_sloth_permitted_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_AcediaSlothPermitted M :=
  ⟨{ canonicalBattleOfPrayerModel with
       prayerPerseverance := { Ω₀.prayerPerseverance with resistsAcedia := false }
       presumptionOpensToAcedia := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2625 target=AcediaSlothPermitted target_ccc=[2733,2755] -/
theorem refutes_acedia_sloth_permitted
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_AcediaSlothPermitted M := by
  have ha := prayerPerseverance_blocks_combat_failure h.perseveranceCanonical .acediaSloth
  intro hMut
  rcases hMut with h1 | h2
  · simp [PrayerPerseverance.hasCombatFailure, h1] at ha
  · rw [h.presumptionAcedia] at h2; cases h2

/-! ## MUT-2626: Presumption and Self-Sufficiency -/

/--
@provenance ccc_id=2732 span=0..607 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
Abandons humility or denies that apart from Christ nothing can be accomplished in prayer.
-/
def Mutant_PresumptionSelfSufficiency (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.prayerPerseverance.humilityPreserved = false ∨
  M.apartFromChristNothingAdmitted = false

/-- Counterfeit `M_heretic` witness asserting presumptuous self-sufficiency. -/
theorem mutant_presumption_self_sufficiency_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_PresumptionSelfSufficiency M :=
  ⟨{ canonicalBattleOfPrayerModel with
       prayerPerseverance := { Ω₀.prayerPerseverance with humilityPreserved := false }
       apartFromChristNothingAdmitted := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2626 target=PresumptionSelfSufficiency target_ccc=[2732,2733] -/
theorem refutes_presumption_self_sufficiency
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_PresumptionSelfSufficiency M := by
  have hp := prayerPerseverance_blocks_combat_failure h.perseveranceCanonical .presumptionSelfSufficiency
  intro hMut
  rcases hMut with h1 | h2
  · simp [PrayerPerseverance.hasCombatFailure, h1] at hp
  · rw [h.apartFromChrist] at h2; cases h2

/-! ## MUT-2627: Dryness Despair and Unchecked Distraction -/

/--
@provenance ccc_id=2729 span=0..642 register=R3_DEONTIC
@provenance ccc_id=2730 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2754 span=0..143 register=R3_DEONTIC
Surrenders to despair in dryness or abandons vigilance against distraction.
-/
def Mutant_DrynessDespairAndUncheckedDistraction (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.prayerPerseverance.perseveresThroughDryness = false ∨
  M.prayerPerseverance.vigilanceAgainstDistraction = false

/-- Counterfeit `M_heretic` witness yielding to dryness despair. -/
theorem mutant_dryness_despair_and_unchecked_distraction_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_DrynessDespairAndUncheckedDistraction M :=
  ⟨{ canonicalBattleOfPrayerModel with
       prayerPerseverance :=
         { Ω₀.prayerPerseverance with
             perseveresThroughDryness := false
             vigilanceAgainstDistraction := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2627 target=DrynessDespairAndUncheckedDistraction target_ccc=[2729,2730,2754] -/
theorem refutes_dryness_despair_and_unchecked_distraction
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_DrynessDespairAndUncheckedDistraction M := by
  have hd := prayerPerseverance_blocks_combat_failure h.perseveranceCanonical .drynessDespair
  have hv := prayerPerseverance_blocks_combat_failure h.perseveranceCanonical .distractionUnchecked
  intro hMut
  rcases hMut with h1 | h2
  · simp [PrayerPerseverance.hasCombatFailure, h1] at hd
  · simp [PrayerPerseverance.hasCombatFailure, h2] at hv

/-! ## MUT-2628: Fatalistic Quietism Rejecting Petition -/

/--
@provenance ccc_id=2736 span=0..331 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
Accepts fatalistic quietism or denies the Father invites free filial petition.
-/
def Mutant_FatalisticQuietismPetition (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.filialPetitionOrder.rejectsFatalisticQuietism = false ∨
  M.fatherAwaitsPetitionForFilialFreedom = false

/-- Counterfeit `M_heretic` witness adopting fatalistic quietism. -/
theorem mutant_fatalistic_quietism_petition_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_FatalisticQuietismPetition M :=
  ⟨{ canonicalBattleOfPrayerModel with
       filialPetitionOrder := { Ω₀.filialPetitionOrder with rejectsFatalisticQuietism := false }
       fatherAwaitsPetitionForFilialFreedom := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2628 target=FatalisticQuietismPetition target_ccc=[2736,2744] -/
theorem refutes_fatalistic_quietism_petition
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_FatalisticQuietismPetition M := by
  have hf := filialPetitionOrder_no_violations h.petitionOrderCanonical .fatalisticRejectionOfPetition
  intro hMut
  rcases hMut with h1 | h2
  · simp [FilialPetitionOrder.hasViolation, h1] at hf
  · rw [h.fatherAwaitsFreedom] at h2; cases h2

/-! ## MUT-2629: Magical Coercion in Petitionary Prayer -/

/--
@provenance ccc_id=2737 span=0..753 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
Treats petition as mechanically coercing God's will.
-/
def Mutant_MagicalCoercionPetition (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.filialPetitionOrder.rejectsMagicalCoercion = false ∨
  M.prayerMediation.mediationMode = .mechanicalMagicFormula

/-- Counterfeit `M_heretic` witness permitting magical coercion. -/
theorem mutant_magical_coercion_petition_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_MagicalCoercionPetition M :=
  ⟨{ canonicalBattleOfPrayerModel with
       filialPetitionOrder := { Ω₀.filialPetitionOrder with rejectsMagicalCoercion := false }
       prayerMediation := { Ω₀.prayerMediation with mediationMode := .mechanicalMagicFormula } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2629 target=MagicalCoercionPetition target_ccc=[2737,2744] -/
theorem refutes_magical_coercion_petition
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_MagicalCoercionPetition M := by
  have hmc := filialPetitionOrder_no_violations h.petitionOrderCanonical .magicalCoercionOfGod
  have hm := prayerMediation_rejects_magic_or_pelagian h.mediationCanonical
  intro hMut
  rcases hMut with h1 | h2
  · simp [FilialPetitionOrder.hasViolation, h1] at hmc
  · exact hm.1 h2

/-! ## MUT-2630: Unforgiving Petition Accepted -/

/--
@provenance ccc_id=2737 span=0..753 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Drops the forgiveness condition from persevering filial petition.
-/
def Mutant_UnforgivingPetitionAccepted (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.filialPetitionOrder.respectsForgivenessCondition = false ∨
  M.prayerPerseverance.forgivesOffenders = false

/-- Counterfeit `M_heretic` witness allowing unforgiving resentment in petition. -/
theorem mutant_unforgiving_petition_accepted_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_UnforgivingPetitionAccepted M :=
  ⟨{ canonicalBattleOfPrayerModel with
       filialPetitionOrder := { Ω₀.filialPetitionOrder with respectsForgivenessCondition := false }
       prayerPerseverance := { Ω₀.prayerPerseverance with forgivesOffenders := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2630 target=UnforgivingPetitionAccepted target_ccc=[2737,2745] -/
theorem refutes_unforgiving_petition_accepted
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_UnforgivingPetitionAccepted M := by
  have hfg1 := filialPetitionOrder_no_violations h.petitionOrderCanonical .refusalToForgiveOthers
  have hfg2 := prayerPerseverance_blocks_combat_failure h.perseveranceCanonical .unforgivingResentment
  intro hMut
  rcases hMut with h1 | h2
  · simp [FilialPetitionOrder.hasViolation, h1] at hfg1
  · simp [PrayerPerseverance.hasCombatFailure, h2] at hfg2

/-! ## MUT-2631: Prayer Divorced from Christian Life -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
Separates prayer from good works and lived conformity to Christ.
-/
def Mutant_PrayerDivorcedFromLife (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.prayerUnitedWithGoodWorks = false ∨
  M.sameLoveAndConformityInLifeAndPrayer = false

/-- Counterfeit `M_heretic` witness separating prayer from lived charity. -/
theorem mutant_prayer_divorced_from_life_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_PrayerDivorcedFromLife M :=
  ⟨{ canonicalBattleOfPrayerModel with prayerUnitedWithGoodWorks := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2631 target=PrayerDivorcedFromLife target_ccc=[2725,2745,2757] -/
theorem refutes_prayer_divorced_from_life
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_PrayerDivorcedFromLife M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.unitedWithWorks] at h1; cases h1
  · rw [h.sameLoveConformity] at h2; cases h2

/-! ## MUT-2632: Unceasing Prayer Impossible in Ordinary Life -/

/--
@provenance ccc_id=2743 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
Denies that prayer is possible in ordinary daily settings or vitally necessary.
-/
def Mutant_UnceasingPrayerImpossibleInOrdinaryLife (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.possibleInSituation .domesticCooking = false ∨
  M.vitalNecessityMaximAcknowledged = false

/-- Counterfeit `M_heretic` witness denying feasibility of prayer in ordinary work. -/
theorem mutant_unceasing_prayer_impossible_in_ordinary_life_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_UnceasingPrayerImpossibleInOrdinaryLife M :=
  ⟨{ canonicalBattleOfPrayerModel with possibleInSituation := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2632 target=UnceasingPrayerImpossibleInOrdinaryLife target_ccc=[2743,2744,2757] -/
theorem refutes_unceasing_prayer_impossible_in_ordinary_life
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_UnceasingPrayerImpossibleInOrdinaryLife M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.situationsAll .domesticCooking] at h1; cases h1
  · rw [h.vitalNecessityMaxim] at h2; cases h2

/-! ## MUT-2633: Broken Cross-Article `B78*` Priestly-Hour Anchor -/

/--
@provenance ccc_id=2746 span=0..336 register=R4_PASTORAL
@provenance ccc_id=2750 span=0..372 register=R4_PASTORAL
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Breaks the `B78*` cross-article link between `PrayerPerseverance` and Article 3 (`2750`).
-/
def Mutant_B78CrossArticleAnchorBroken (M : CanonicalBattleOfPrayerModel) : Prop :=
  M.prayerPerseverance.liturgicalAnchor.anchor.node.cccId ≠ 2750 ∨
  M.prayerPerseverance.unitedWithHourOfJesus = false

/-- Counterfeit `M_heretic` witness detaching perseverance from the Hour of Jesus. -/
theorem mutant_b78_cross_article_anchor_broken_counterfeit_sat :
    ∃ M : CanonicalBattleOfPrayerModel, Mutant_B78CrossArticleAnchorBroken M :=
  ⟨{ canonicalBattleOfPrayerModel with
       prayerPerseverance := { Ω₀.prayerPerseverance with unitedWithHourOfJesus := false } },
   Or.inr rfl⟩

/-- @mutant id=MUT-2633 target=B78CrossArticleAnchorBroken target_ccc=[2746,2750,2758] -/
theorem refutes_b78_cross_article_anchor_broken
    (M : CanonicalBattleOfPrayerModel) (h : CanonicalBattleOfPrayerBody M) :
    ¬ Mutant_B78CrossArticleAnchorBroken M := by
  have hpp := h.perseveranceCanonical
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at hpp
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.perseveranceAnchor2750
  · rw [hpp.1.2] at h2; cases h2

end FormalCCC.Mutants.Pillar4.BattleOfPrayer_HourOfJesus
