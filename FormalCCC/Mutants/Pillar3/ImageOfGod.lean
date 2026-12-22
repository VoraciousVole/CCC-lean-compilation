import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.ImageOfGod
import FormalCCC.Adjudicated.Pillar3.ImageOfGod
import FormalCCC.Models.Pillar3.ImageOfGod

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_02_ImageOfGod`
(`CCC 1701..1715`, reserved `MUT-1980 .. MUT-1999`):
- `MUT-1980`: `OneElementPersonCollapse` (`CCC 1702`)
- `MUT-1981`: `PelagianDenialOfOriginalSinWound` (`CCC 1707, 1714`)
- `MUT-1982`: `GnosticBodySoulDualism` (`CCC 1703`)
- `MUT-1983`: `DenialOfSoulImmortalityOrBeatitudeEnd` (`CCC 1703, 1711`)
- `MUT-1984`: `ManichaeanTotalDepravity` (`CCC 1707`)
- `MUT-1985`: `LossOfUniversalHumanDignity` (`CCC 1702, 1703`)
- `MUT-1986`: `MoralRelativismConscienceDenial` (`CCC 1706, 1713`)
- `MUT-1987`: `AutonomousSelfRedemptionGraceDenial` (`CCC 1701, 1708, 1715`)
- `MUT-1988`: `ContractedAsPersonalSinOrAdoptionDenial` (`CCC 1707, 1709`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalImageOfGodModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalImageOfGodBody`), AND
2. `refutes_<name> (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalImageOfGodBody`).
-/

namespace FormalCCC.Mutants.Pillar3.ImageOfGod

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.ImageOfGod
open FormalCCC.Models.Pillar3.ImageOfGod

/-! ## MUT-1980: One-Element Human Person Collapse -/

/--
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
Collapses the two distinct human person exemplars into a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalImageOfGodModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalImageOfGodModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       inCommunionWith := fun _ _ => True
       personIsBeliever := fun _ => False
       personIsBaptized := fun _ => False
       personHasSanctifyingGrace := fun _ => False
       personHasOriginalSinWound := fun _ => False
       createdInChristImageAndLikeness := fun _ => True
       hasDivineImage := fun _ => True
       imageShinesInCommunionLikeTrinity := fun _ _ => True
       hasSpiritualImmortalSoul := fun _ => True
       onlyEarthlyCreatureWilledForOwnSake := fun _ => True
       destinedForEternalBeatitudeFromConception := fun _ => True
       orderedToGodFromConception := fun _ => True
       sharesInDivineSpiritLightAndPower := fun _ => True
       hasFaculty := fun _ _ => True
       reasonUnderstandsCreatedOrder := fun _ => True
       freeWillDirectsTowardTrueGood := fun _ => True
       findsPerfectionInSeekingLovingTrueGood := fun _ => True
       pursuesPerfectionInSeekingLovingTrueGood := fun _ => True
       endowedWithFreedom := fun _ => True
       freedomIsOutstandingSignOfImage := fun _ => True
       recognizesDivineVoiceByReason := fun _ => True
       obligedToFollowLaw := fun _ _ => True
       lawHeardInConscience := fun _ _ => True
       moralLifeWitnessesPersonalDignity := fun _ => True
       stillDesiresGood := fun _ => True
       bearsWoundOfOriginalSin := fun _ => True
       inclinedToEvil := fun _ => True
       subjectToError := fun _ => True
       interiorlyDivided := fun _ => True
       woundedInExercisingFreedom := fun _ _ => True
       becomesChildOfGodByAdoption := fun _ => True
       hasRedemptiveGift := fun _ _ => True
       maturedInGraceBlossomsIntoEternalGlory := fun _ => True
       moralLifeIncreasedAndToReachFulfillment := fun _ => True },
   rfl⟩

/-- @mutant id=MUT-1980 target=OneElementPersonCollapse target_ccc=[1702] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-1981: Pelagian Denial of Original Sin Wound -/

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
Denies the inherited wound of original sin, inclination to evil, or privation of
original holiness and justice.
-/
def Mutant_PelagianDenialOfOriginalSinWound (M : CanonicalImageOfGodModel) : Prop :=
  ¬ (∀ p, M.bearsWoundOfOriginalSin p) ∨
  ¬ (∀ p, M.inclinedToEvil p) ∨
  M.originalSin.deprivedOfOriginalHolinessAndJustice = false

/-- Counterfeit `M_heretic` witness denying `bearsWoundOfOriginalSin`. -/
theorem mutant_pelagian_denial_of_original_sin_wound_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_PelagianDenialOfOriginalSinWound M :=
  ⟨{ canonicalImageOfGodModel with bearsWoundOfOriginalSin := fun _ => False },
   Or.inl (fun hall => hall canonicalFirstPerson)⟩

/-- @mutant id=MUT-1981 target=PelagianDenialOfOriginalSinWound target_ccc=[1707,1714] -/
theorem refutes_pelagian_denial_of_original_sin_wound
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_PelagianDenialOfOriginalSinWound M := by
  intro hMut
  have hw := adjudicated_original_sin_wound_preserves_goodness M h
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h1707_primalFallAndWound.2.2.2.1
  · exact h2 h.h1707_primalFallAndWound.2.2.2.2.1
  · rw [hw.1] at h3; cases h3

/-! ## MUT-1982: Gnostic Body-Soul Dualism -/

/--
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
Rejects the unity of human nature, the goodness of the material body, or the
immediate creation of the spiritual soul by God.
-/
def Mutant_GnosticBodySoulDualism (M : CanonicalImageOfGodModel) : Prop :=
  M.humanNature.formsSingleHumanNature = false ∨
  M.humanNature.bodyIsGood = false ∨
  M.humanNature.soulOrigin ≠ .immediateCreationByGod

/-- Counterfeit `M_heretic` witness setting `bodyIsGood := false`. -/
theorem mutant_gnostic_body_soul_dualism_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_GnosticBodySoulDualism M :=
  ⟨{ canonicalImageOfGodModel with
       humanNature := { Ω₀.humanNature with bodyIsGood := false } },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-1982 target=GnosticBodySoulDualism target_ccc=[1703] -/
theorem refutes_gnostic_body_soul_dualism
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_GnosticBodySoulDualism M := by
  intro hMut
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanNature h.humanNatureCanonical
  rcases hMut with h1 | h2 | h3
  · rw [hcomp.1] at h1; cases h1
  · have hbg : M.humanNature.bodyIsGood = true := by
      have hc := h.humanNatureCanonical
      simp only [CompositeHumanNature.isCanonical, Bool.and_eq_true] at hc
      exact hc.2
    rw [hbg] at h2; cases h2
  · exact h3 hcomp.2.2.1

/-! ## MUT-1983: Denial of Soul Immortality or Beatitude Destiny -/

/--
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
Denies the immortality of the spiritual soul or human destiny to eternal beatitude
from conception.
-/
def Mutant_DenialOfSoulImmortalityOrBeatitudeEnd (M : CanonicalImageOfGodModel) : Prop :=
  M.humanNature.soulIsImmortal = false ∨
  ¬ (∀ p, M.hasSpiritualImmortalSoul p) ∨
  ¬ (∀ p, M.destinedForEternalBeatitudeFromConception p)

/-- Counterfeit `M_heretic` witness denying `hasSpiritualImmortalSoul`. -/
theorem mutant_denial_of_soul_immortality_or_beatitude_end_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_DenialOfSoulImmortalityOrBeatitudeEnd M :=
  ⟨{ canonicalImageOfGodModel with hasSpiritualImmortalSoul := fun _ => False },
   Or.inr (Or.inl (fun hall => hall canonicalFirstPerson))⟩

/-- @mutant id=MUT-1983 target=DenialOfSoulImmortalityOrBeatitudeEnd target_ccc=[1703,1711] -/
theorem refutes_denial_of_soul_immortality_or_beatitude_end
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_DenialOfSoulImmortalityOrBeatitudeEnd M := by
  intro hMut
  have hs := adjudicated_spiritual_soul_and_beatitude_end M h
  rcases hMut with h1 | h2 | h3
  · rw [hs.2.1] at h1; cases h1
  · exact h2 h.h1703_spiritualImmortalSoul.1
  · exact h3 h.h1703_spiritualImmortalSoul.2.2

/-! ## MUT-1984: Manichaean Total Depravity -/

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
Claims original sin destroys created human goodness, annihilates freedom, or
extinguishes the human desire for the good.
-/
def Mutant_ManichaeanTotalDepravity (M : CanonicalImageOfGodModel) : Prop :=
  M.originalSin.createdNatureRemainsGood = false ∨
  M.originalSin.freedomWoundedNotAnnihilated = false ∨
  ¬ (∀ p, M.stillDesiresGood p)

/-- Counterfeit `M_heretic` witness denying `stillDesiresGood`. -/
theorem mutant_manichaean_total_depravity_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_ManichaeanTotalDepravity M :=
  ⟨{ canonicalImageOfGodModel with stillDesiresGood := fun _ => False },
   Or.inr (Or.inr (fun hall => hall canonicalFirstPerson))⟩

/-- @mutant id=MUT-1984 target=ManichaeanTotalDepravity target_ccc=[1707] -/
theorem refutes_manichaean_total_depravity
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_ManichaeanTotalDepravity M := by
  intro hMut
  have hw := adjudicated_original_sin_wound_preserves_goodness M h
  rcases hMut with h1 | h2 | h3
  · rw [hw.2.1] at h1; cases h1
  · rw [hw.2.2.1] at h2; cases h2
  · exact h3 h.h1707_primalFallAndWound.2.2.1

/-! ## MUT-1985: Loss of Universal Human Dignity -/

/--
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
Denies that every human person bears the divine image or is the sole earthly
creature willed for its own sake.
-/
def Mutant_LossOfUniversalHumanDignity (M : CanonicalImageOfGodModel) : Prop :=
  ¬ (∀ p, M.hasDivineImage p) ∨
  ¬ (∀ p, M.onlyEarthlyCreatureWilledForOwnSake p)

/-- Counterfeit `M_heretic` witness denying `hasDivineImage`. -/
theorem mutant_loss_of_universal_human_dignity_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_LossOfUniversalHumanDignity M :=
  ⟨{ canonicalImageOfGodModel with hasDivineImage := fun _ => False },
   Or.inl (fun hall => hall canonicalFirstPerson)⟩

/-- @mutant id=MUT-1985 target=LossOfUniversalHumanDignity target_ccc=[1702,1703] -/
theorem refutes_loss_of_universal_human_dignity
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_LossOfUniversalHumanDignity M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h1702_universalImageAndCommunion.1
  · exact h2 h.h1703_spiritualImmortalSoul.2.1

/-! ## MUT-1986: Moral Relativism / Conscience Law Denial -/

/--
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
Denies the objective divine voice urging good, moral obligation, or conscience
perception of that inner law.
-/
def Mutant_MoralRelativismConscienceDenial (M : CanonicalImageOfGodModel) : Prop :=
  ¬ M.lawUrgesGoodAndAvoidEvil .divineVoiceUrgingGood ∨
  ¬ (∀ p, M.obligedToFollowLaw p .divineVoiceUrgingGood) ∨
  ¬ (∀ p, M.lawHeardInConscience p .divineVoiceUrgingGood)

/-- Counterfeit `M_heretic` witness denying `lawUrgesGoodAndAvoidEvil`. -/
theorem mutant_moral_relativism_conscience_denial_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_MoralRelativismConscienceDenial M :=
  ⟨{ canonicalImageOfGodModel with lawUrgesGoodAndAvoidEvil := fun _ => False },
   Or.inl id⟩

/-- @mutant id=MUT-1986 target=MoralRelativismConscienceDenial target_ccc=[1706,1713] -/
theorem refutes_moral_relativism_conscience_denial
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_MoralRelativismConscienceDenial M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h1706_moralVoiceAndConscience.2.1
  · exact h2 h.h1706_moralVoiceAndConscience.2.2.1
  · exact h3 h.h1706_moralVoiceAndConscience.2.2.2.1

/-! ## MUT-1987: Autonomous Self-Redemption / Grace Denial -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Denies that Christ restores the divine image by grace, merits new life in the
Spirit, or repairs damaged human nature.
-/
def Mutant_AutonomousSelfRedemptionGraceDenial (M : CanonicalImageOfGodModel) : Prop :=
  ¬ M.christRestoresAndEnnoblesImageByGrace ∨
  ¬ M.graceRestoresDamagedNature ∨
  ¬ M.passionMeritsNewSpiritLifeForUs

/-- Counterfeit `M_heretic` witness denying `graceRestoresDamagedNature`. -/
theorem mutant_autonomous_self_redemption_grace_denial_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_AutonomousSelfRedemptionGraceDenial M :=
  ⟨{ canonicalImageOfGodModel with graceRestoresDamagedNature := False },
   Or.inr (Or.inl id)⟩

/-- @mutant id=MUT-1987 target=AutonomousSelfRedemptionGraceDenial target_ccc=[1701,1708,1715] -/
theorem refutes_autonomous_self_redemption_grace_denial
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_AutonomousSelfRedemptionGraceDenial M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h1701_christologicalImage.2.2.2.2
  · exact h2 h.h1708_redemptivePassion.2.2
  · exact h3 h.h1708_redemptivePassion.2.1

/-! ## MUT-1988: Contracted-as-Personal Sin Conflation or Adoption Denial -/

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Collapses contracted original sin into a personally committed act, or denies
that believers receive filial adoption in Christ.
-/
def Mutant_ContractedAsPersonalSinOrAdoptionDenial (M : CanonicalImageOfGodModel) : Prop :=
  M.originalSin.sinMode = .committedPersonalAct ∨
  ¬ (∀ p, M.personIsBeliever p → M.becomesChildOfGodByAdoption p)

/-- Counterfeit `M_heretic` witness denying `becomesChildOfGodByAdoption`. -/
theorem mutant_contracted_as_personal_sin_or_adoption_denial_counterfeit_sat :
    ∃ M : CanonicalImageOfGodModel, Mutant_ContractedAsPersonalSinOrAdoptionDenial M :=
  ⟨{ canonicalImageOfGodModel with becomesChildOfGodByAdoption := fun _ => False },
   Or.inr (fun hall => hall canonicalFirstPerson (Or.inl rfl))⟩

/-- @mutant id=MUT-1988 target=ContractedAsPersonalSinOrAdoptionDenial target_ccc=[1707,1709] -/
theorem refutes_contracted_as_personal_sin_or_adoption_denial
    (M : CanonicalImageOfGodModel) (h : CanonicalImageOfGodBody M) :
    ¬ Mutant_ContractedAsPersonalSinOrAdoptionDenial M := by
  intro hMut
  have hw := adjudicated_original_sin_wound_preserves_goodness M h
  rcases hMut with h1 | h2
  · exact hw.2.2.2.2 h1
  · exact h2 h.h1709_filialAdoptionAndHoliness.1

end FormalCCC.Mutants.Pillar3.ImageOfGod
