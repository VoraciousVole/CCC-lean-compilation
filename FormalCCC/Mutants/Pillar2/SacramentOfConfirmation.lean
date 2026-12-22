import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
import FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation
import FormalCCC.Models.Pillar2.SacramentOfConfirmation

/-!
Adversarial Red-Team Mutant Suite for Cluster `P2_08_SacramentOfConfirmation`
(`CCC 1285..1321`, reserved `MUT-1800..MUT-1819`):
- `MUT-1800`: `OneElementRiteCollapse` (`CCC 1290, 1300, 1312`)
- `MUT-1801`: `MissingChrismHandsOrBaptismValid` (`CCC 1299..1300, 1306`)
- `MUT-1802`: `UnauthorizedMinisterValid` (`CCC 1312..1314`)
- `MUT-1803`: `RepeatableConfirmation` (`CCC 1304..1305, 1317`)
- `MUT-1804`: `DonatistMinisterHolinessDependency` (`CCC 1310, 1314`)
- `MUT-1805`: `AgeEqualsSpiritualMaturityOrRatificationism` (`CCC 1306, 1308`)
- `MUT-1806`: `UnfruitfulConflationOrCharacterMismatch` (`CCC 1304, 1310`)

Every mutant admits an explicit counterfeit `M_heretic : CanonicalConfirmationModel`
witness without `CanonicalConfirmationBody` and is machine-checked refuted (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar2.SacramentOfConfirmation

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation
open FormalCCC.Models.Pillar2.SacramentOfConfirmation

/-! ## MUT-1800: One-Element Rite and Person Collapse -/

/--
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
Collapses Latin vs. Eastern rite traditions or collapses distinct pre-Confirmation,
post-Confirmation, and unbaptized person states into a single point.
-/
def Mutant_OneElementRiteCollapse (M : CanonicalConfirmationModel) : Prop :=
  M.latinRite = M.easternRite ∨
  M.preConfirmPerson = M.postConfirmPerson ∨
  M.preConfirmPerson = M.unbaptizedPerson

/-- @mutant id=MUT-1800 target=OneElementRiteCollapse target_ccc=[1290,1300,1312] -/
theorem refutes_one_element_rite_collapse
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_OneElementRiteCollapse M := by
  intro hMut
  have ho := hBody.ontologicalAndPersonIntegrity
  rcases hMut with h1 | h2 | h3
  · exact ho.2.2.1 h1
  · exact ho.2.2.2.1 h2
  · exact ho.2.2.2.2.1 h3

/-- Counterfeit `M_heretic` witness collapsing `RiteCarrier` and `Person` to `Unit`. -/
theorem counterfeit_satisfies_one_element_rite_collapse :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_OneElementRiteCollapse M_heretic :=
  ⟨{ canonicalConfirmationModel with
       RiteCarrier := Unit
       latinRite := ()
       easternRite := ()
       Person := Unit
       preConfirmPerson := ()
       postConfirmPerson := ()
       unbaptizedPerson := ()
       personIsBaptized := fun _ => false
       personHasSanctifyingGrace := fun _ => false
       personHasConfirmCharacter := fun _ => false
       personReachedAgeOfReason := fun _ => false
       confirmandPersonalIntention := fun _ => False },
   Or.inl rfl⟩

/-! ## MUT-1801: Missing Chrism, Hands, or Baptism Treated as Valid -/

/--
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
Accepts Confirmation as valid without sacred chrism anointing, laying on of hands,
or prior Baptism.
-/
def Mutant_MissingChrismHandsOrBaptismValid (M : CanonicalConfirmationModel) : Prop :=
  M.missingChrismCfg.isValid = true ∨
  M.missingHandsCfg.isValid = true ∨
  M.unbaptizedAttemptCfg.isValid = true

/-- @mutant id=MUT-1801 target=MissingChrismHandsOrBaptismValid target_ccc=[1299,1300,1306] -/
theorem refutes_missing_chrism_hands_or_baptism_valid
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_MissingChrismHandsOrBaptismValid M := by
  intro hMut
  have he := confirmation_ex_opere_operato_and_character_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [he.2.2.2.2.2.2.1] at h1; cases h1
  · rw [he.2.2.2.2.2.2.2.1] at h2; cases h2
  · rw [he.2.2.2.2.1] at h3; cases h3

/-- Counterfeit `M_heretic` witness replacing `missingChrismCfg` with a valid config. -/
theorem counterfeit_satisfies_missing_chrism_hands_or_baptism_valid :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_MissingChrismHandsOrBaptismValid M_heretic :=
  ⟨{ canonicalConfirmationModel with missingChrismCfg := Ω₀.confirmationConfig }, Or.inl rfl⟩

/-! ## MUT-1802: Unauthorized Minister Treated as Valid -/

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Treats Confirmation attempted by a priest without faculty, a deacon, or a layperson
outside danger of death as valid.
-/
def Mutant_UnauthorizedMinisterValid (M : CanonicalConfirmationModel) : Prop :=
  M.noFacultyPriestCfg.isValid = true ∨
  M.deaconAttemptCfg.isValid = true ∨
  M.layAttemptCfg.isValid = true

/-- @mutant id=MUT-1802 target=UnauthorizedMinisterValid target_ccc=[1312,1313,1314] -/
theorem refutes_unauthorized_minister_valid
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_UnauthorizedMinisterValid M := by
  intro hMut
  have hm := confirmation_minister_separation_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [hm.2.2.2.2.1] at h1; cases h1
  · rw [hm.2.2.2.2.2.1] at h2; cases h2
  · rw [hm.2.2.2.2.2.2] at h3; cases h3

/-- Counterfeit `M_heretic` witness replacing `noFacultyPriestCfg` with a valid config. -/
theorem counterfeit_satisfies_unauthorized_minister_valid :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_UnauthorizedMinisterValid M_heretic :=
  ⟨{ canonicalConfirmationModel with noFacultyPriestCfg := Ω₀.confirmationConfig }, Or.inl rfl⟩

/-! ## MUT-1803: Repeatable Confirmation / Character Denial -/

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Allows valid re-confirmation or denies the indelible spiritual character imprinted on the soul.
-/
def Mutant_RepeatableConfirmation (M : CanonicalConfirmationModel) : Prop :=
  M.confirmationIsRepeatable = true ∨
  M.reconfirmAttemptCfg.isValid = true ∨
  M.givenOnlyOnce = false ∨
  M.imprintsIndelibleCharacterOnSoul = false

/-- @mutant id=MUT-1803 target=RepeatableConfirmation target_ccc=[1304,1305,1317] -/
theorem refutes_repeatable_confirmation
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_RepeatableConfirmation M := by
  intro hMut
  have h1317 := adjudicated_entails_1317 M hBody
  have he := confirmation_ex_opere_operato_and_character_under_body hBody
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h1317.2.2.2.1] at h1; cases h1
  · rw [he.2.2.2.2.2.1] at h2; cases h2
  · rw [h1317.2.1] at h3; cases h3
  · rw [h1317.1] at h4; cases h4

/-- Counterfeit `M_heretic` witness setting `confirmationIsRepeatable := true`. -/
theorem counterfeit_satisfies_repeatable_confirmation :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_RepeatableConfirmation M_heretic :=
  ⟨{ canonicalConfirmationModel with confirmationIsRepeatable := true }, Or.inl rfl⟩

/-! ## MUT-1804: Donatist Minister Holiness Dependency -/

/--
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Makes *ex opere operato* validity of Confirmation depend on the minister's personal
holiness or rejects valid emergency Confirmation by an ungraced priest.
-/
def Mutant_DonatistMinisterHolinessDependency (M : CanonicalConfirmationModel) : Prop :=
  M.exOpereOperatoDependsOnMinisterHoliness = true ∨
  M.dangerOfDeathPriestCfg.isValid = false ∨
  M.dangerOfDeathPriestCfg.baseConfig.minister.isInStateOfGrace = true

/-- @mutant id=MUT-1804 target=DonatistMinisterHolinessDependency target_ccc=[1310,1314] -/
theorem refutes_donatist_minister_holiness_dependency
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_DonatistMinisterHolinessDependency M := by
  intro hMut
  have he := confirmation_ex_opere_operato_and_character_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [he.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [he.1] at h2; cases h2
  · rw [he.2.1] at h3; cases h3

/-- Counterfeit `M_heretic` witness setting `exOpereOperatoDependsOnMinisterHoliness := true`. -/
theorem counterfeit_satisfies_donatist_minister_holiness_dependency :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_DonatistMinisterHolinessDependency M_heretic :=
  ⟨{ canonicalConfirmationModel with exOpereOperatoDependsOnMinisterHoliness := true }, Or.inl rfl⟩

/-! ## MUT-1805: Biological Age = Spiritual Maturity or Baptismal Ratificationism -/

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
Equates biological adulthood with spiritual maturity or treats Baptism as incomplete
or invalid until ratified by Confirmation.
-/
def Mutant_AgeEqualsSpiritualMaturityOrRatificationism (M : CanonicalConfirmationModel) : Prop :=
  M.biologicalAgeEqualsSpiritualMaturity = true ∨
  M.baptismalGraceNeedsRatification = true ∨
  M.baptismValidWithoutConfirmation = false

/-- @mutant id=MUT-1805 target=AgeEqualsSpiritualMaturityOrRatificationism target_ccc=[1306,1308] -/
theorem refutes_age_equals_spiritual_maturity_or_ratificationism
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_AgeEqualsSpiritualMaturityOrRatificationism M := by
  intro hMut
  have hm := confirmation_maturity_distinct_from_age_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [hm.1] at h1; cases h1
  · rw [hm.2.1] at h2; cases h2
  · rw [hBody.recipientsAndMinistersValid.2.2.1] at h3; cases h3

/-- Counterfeit `M_heretic` witness setting `biologicalAgeEqualsSpiritualMaturity := true`. -/
theorem counterfeit_satisfies_age_equals_spiritual_maturity_or_ratificationism :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_AgeEqualsSpiritualMaturityOrRatificationism M_heretic :=
  ⟨{ canonicalConfirmationModel with biologicalAgeEqualsSpiritualMaturity := true }, Or.inl rfl⟩

/-! ## MUT-1806: Unfruitful Conflation or Pre/Post Character Mismatch -/

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
Conflates sacramental validity with fruitfulness, or breaks pre/post-Confirmation
character and sanctifying-grace state predicates.
-/
def Mutant_UnfruitfulConflationOrCharacterMismatch (M : CanonicalConfirmationModel) : Prop :=
  M.unfruitfulCfg.isFruitful = true ∨
  M.unfruitfulCfg.isValid = false ∨
  M.personHasConfirmCharacter M.preConfirmPerson = true ∨
  M.personHasConfirmCharacter M.postConfirmPerson = false ∨
  M.personHasSanctifyingGrace M.preConfirmPerson = false

/-- @mutant id=MUT-1806 target=UnfruitfulConflationOrCharacterMismatch target_ccc=[1304,1310] -/
theorem refutes_unfruitful_conflation_or_character_mismatch
    (M : CanonicalConfirmationModel)
    (hBody : CanonicalConfirmationBody M) :
    ¬ Mutant_UnfruitfulConflationOrCharacterMismatch M := by
  intro hMut
  have he := confirmation_ex_opere_operato_and_character_under_body hBody
  have hm := confirmation_maturity_distinct_from_age_under_body hBody
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · rw [he.2.2.2.1] at h1; cases h1
  · rw [he.2.2.1] at h2; cases h2
  · rw [hm.2.2.2.2.1] at h3; cases h3
  · rw [hm.2.2.2.2.2] at h4; cases h4
  · rw [hm.2.2.1] at h5; cases h5

/-- Counterfeit `M_heretic` witness setting `unfruitfulCfg := Ω₀.confirmationConfig`. -/
theorem counterfeit_satisfies_unfruitful_conflation_or_character_mismatch :
    ∃ M_heretic : CanonicalConfirmationModel,
      Mutant_UnfruitfulConflationOrCharacterMismatch M_heretic :=
  ⟨{ canonicalConfirmationModel with unfruitfulCfg := Ω₀.confirmationConfig }, Or.inl rfl⟩

end FormalCCC.Mutants.Pillar2.SacramentOfConfirmation
