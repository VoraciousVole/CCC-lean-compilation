import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.SecondCommandment
import FormalCCC.Adjudicated.Pillar3.SecondCommandment
import FormalCCC.Models.Pillar3.SecondCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_18_SecondCommandment`
(`CCC 2142..2167`, reserved `MUT-2300 .. MUT-2319`):
- `MUT-2300`: `OneElementPersonCollapse` (`CCC 2158`)
- `MUT-2301`: `IdenticalPersonalNamesCollapse` (`CCC 2158`)
- `MUT-2302`: `BlasphemyAsVenialOrTrivial` (`CCC 2148, 2162`)
- `MUT-2303`: `BlasphemyObjectivelyPermissible` (`CCC 2148`)
- `MUT-2304`: `MagicalUseOfDivineNameAllowed` (`CCC 2149`)
- `MUT-2305`: `PerjuryAndFalseOathsPermitted` (`CCC 2150..2152, 2163`)
- `MUT-2306`: `UnjustAuthorityOathRefusalDenied` (`CCC 2155`)
- `MUT-2307`: `ForeignBaptismalNamePermitted` (`CCC 2156, 2165`)
- `MUT-2308`: `NonTrinitarianBaptismForm` (`CCC 2156, 2166`)
- `MUT-2309`: `TemporalOnlyPersonalName` (`CCC 2159`)
- `MUT-2310`: `CharacterWithoutBaptismLedgerViolation` (`CCC 2156`)
- `MUT-2311`: `ProtectedSacredTargetsOmission` (`CCC 2146, 2162`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalSecondCommandmentModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalSecondCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalSecondCommandmentBody`).
-/

namespace FormalCCC.Mutants.Pillar3.SecondCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.SecondCommandment
open FormalCCC.Models.Pillar3.SecondCommandment

/-! ## MUT-2300: One-Element Human Person Collapse -/

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
Collapses the two distinct human person exemplars into a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalSecondCommandmentModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalSecondCommandmentModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       personIsChild := fun _ => false
       personIsLiving := fun _ => true
       personIsBaptized := fun _ => false
       personHasSanctifyingGrace := fun _ => false
       personHasIndelibleBaptismalCharacter := fun _ => false
       nameOf := fun _ => "Unnamed"
       calledByGod := fun _ => True },
   rfl⟩

/-- @mutant id=MUT-2300 target=OneElementPersonCollapse target_ccc=[2158] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2301: Identical Personal Names Collapse -/

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
Assigns the exact same name to both distinct human person exemplars.
-/
def Mutant_IdenticalPersonalNamesCollapse (M : CanonicalSecondCommandmentModel) : Prop :=
  M.nameOf M.firstPerson = M.nameOf M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing all personal names to one constant. -/
theorem mutant_identical_personal_names_collapse_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_IdenticalPersonalNamesCollapse M :=
  ⟨{ canonicalSecondCommandmentModel with
       nameOf := fun _ => "Same" },
   rfl⟩

/-- @mutant id=MUT-2301 target=IdenticalPersonalNamesCollapse target_ccc=[2158] -/
theorem refutes_identical_personal_names_collapse
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_IdenticalPersonalNamesCollapse M :=
  h.distinctNames

/-! ## MUT-2302: Blasphemy Reduced to Venial or Trivial Offense -/

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
Denies that blasphemy is grave matter by nature or excludes inward/outward scope.
-/
def Mutant_BlasphemyAsVenialOrTrivial (M : CanonicalSecondCommandmentModel) : Prop :=
  M.blasphemyIsGraveMatter = false ∨ M.blasphemyInwardOrOutward = false

/-- Counterfeit `M_heretic` witness downgrading blasphemy from grave matter. -/
theorem mutant_blasphemy_as_venial_or_trivial_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_BlasphemyAsVenialOrTrivial M :=
  ⟨{ canonicalSecondCommandmentModel with
       blasphemyIsGraveMatter := false
       blasphemyInwardOrOutward := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2302 target=BlasphemyAsVenialOrTrivial target_ccc=[2148,2162] -/
theorem refutes_blasphemy_as_venial_or_trivial
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_BlasphemyAsVenialOrTrivial M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2148_blasphemy.2.2.1] at h1; cases h1
  · rw [h.h2148_blasphemy.2.1] at h2; cases h2

/-! ## MUT-2303: Blasphemy Treated as Objectively Permissible -/

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Routes `blasphemyAct` to an act lacking either deliberation or intrinsic disorder.
-/
def Mutant_BlasphemyObjectivelyPermissible (M : CanonicalSecondCommandmentModel) : Prop :=
  (M.toKernelAct M.blasphemyAct).object.isIntrinsicallyDisordered = false ∨
  (M.toKernelAct M.blasphemyAct).isDeliberate = false

/-- Counterfeit `M_heretic` witness pointing `blasphemyAct` to `.virtuousPrudenceAct`. -/
theorem mutant_blasphemy_objectively_permissible_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_BlasphemyObjectivelyPermissible M :=
  ⟨{ canonicalSecondCommandmentModel with
       blasphemyAct := .virtuousPrudenceAct },
   Or.inl rfl⟩

/-- @mutant id=MUT-2303 target=BlasphemyObjectivelyPermissible target_ccc=[2148] -/
theorem refutes_blasphemy_objectively_permissible
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_BlasphemyObjectivelyPermissible M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2148_blasphemy.2.2.2.2] at h1; cases h1
  · rw [h.h2148_blasphemy.2.2.2.1] at h2; cases h2

/-! ## MUT-2304: Magical Use of the Divine Name Allowed -/

/--
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
Lifts the prohibition against magical invocation of God's name.
-/
def Mutant_MagicalUseOfDivineNameAllowed (M : CanonicalSecondCommandmentModel) : Prop :=
  M.nonBlasphemousUse.forbidsMagicalUse = false

/-- Counterfeit `M_heretic` witness disabling `forbidsMagicalUse`. -/
theorem mutant_magical_use_of_divine_name_allowed_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_MagicalUseOfDivineNameAllowed M :=
  ⟨{ canonicalSecondCommandmentModel with
       nonBlasphemousUse :=
         { canonicalSecondCommandmentModel.nonBlasphemousUse with
             forbidsMagicalUse := false } },
   rfl⟩

/-- @mutant id=MUT-2304 target=MagicalUseOfDivineNameAllowed target_ccc=[2149] -/
theorem refutes_magical_use_of_divine_name_allowed
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_MagicalUseOfDivineNameAllowed M := by
  intro hMut
  unfold Mutant_MagicalUseOfDivineNameAllowed at hMut
  have hnb := FormalCCC.BlindA.Pillar3.SecondCommandment.non_blasphemous_misuse_remains_improper
    M.nonBlasphemousUse h.h2149_nonBlasphemous
  rw [hnb.2.2.1] at hMut
  cases hMut

/-! ## MUT-2305: Perjury and False Oaths Permitted -/

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
Permits false oaths, downgrades perjury, or validates oaths to perform evil deeds.
-/
def Mutant_PerjuryAndFalseOathsPermitted (M : CanonicalSecondCommandmentModel) : Prop :=
  M.forbidsFalseOaths = false ∨
  M.perjuryIsGraveOffense = false ∨
  M.evilDeedOathContraryToHoliness = false

/-- Counterfeit `M_heretic` witness permitting false oaths and perjury. -/
theorem mutant_perjury_and_false_oaths_permitted_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_PerjuryAndFalseOathsPermitted M :=
  ⟨{ canonicalSecondCommandmentModel with
       forbidsFalseOaths := false
       perjuryIsGraveOffense := false
       evilDeedOathContraryToHoliness := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2305 target=PerjuryAndFalseOathsPermitted target_ccc=[2150,2152,2163] -/
theorem refutes_perjury_and_false_oaths_permitted
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_PerjuryAndFalseOathsPermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2150_h2151_oathTruth.1] at h1; cases h1
  · rw [h.h2152_perjury.1] at h2; cases h2
  · rw [h.h2152_perjury.2.2] at h3; cases h3

/-! ## MUT-2306: Denial of Right to Refuse Unjust Oaths -/

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Requires compliance with illegitimate authorities demanding oaths against dignity.
-/
def Mutant_UnjustAuthorityOathRefusalDenied (M : CanonicalSecondCommandmentModel) : Prop :=
  M.allowsRefusalOfIllegitimateAuthority = false ∨
  M.mandatesRefusalAgainstDignityOrCommunion = false

/-- Counterfeit `M_heretic` witness denying refusal of illegitimate oaths. -/
theorem mutant_unjust_authority_oath_refusal_denied_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_UnjustAuthorityOathRefusalDenied M :=
  ⟨{ canonicalSecondCommandmentModel with
       allowsRefusalOfIllegitimateAuthority := false
       mandatesRefusalAgainstDignityOrCommunion := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2306 target=UnjustAuthorityOathRefusalDenied target_ccc=[2155] -/
theorem refutes_unjust_authority_oath_refusal_denied
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_UnjustAuthorityOathRefusalDenied M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2155_trivialAndRefusal.2.1] at h1; cases h1
  · rw [h.h2155_trivialAndRefusal.2.2] at h2; cases h2

/-! ## MUT-2307: Foreign Baptismal Name Permitted -/

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
Allows baptismal names foreign to Christian sentiment.
-/
def Mutant_ForeignBaptismalNamePermitted (M : CanonicalSecondCommandmentModel) : Prop :=
  M.baptismalNameKind = .foreignToChristianSentiment ∨
  M.parentsSponsorsPastorPreventForeignName = false

/-- Counterfeit `M_heretic` witness assigning a foreign baptismal name. -/
theorem mutant_foreign_baptismal_name_permitted_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_ForeignBaptismalNamePermitted M :=
  ⟨{ canonicalSecondCommandmentModel with
       baptismalNameKind := .foreignToChristianSentiment
       parentsSponsorsPastorPreventForeignName := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2307 target=ForeignBaptismalNamePermitted target_ccc=[2156,2165] -/
theorem refutes_foreign_baptismal_name_permitted
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_ForeignBaptismalNamePermitted M := by
  intro hMut
  rcases hMut with h1 | h2
  · have hfit := h.h2156_baptismalNaming.2.2.2.1
    rw [h1] at hfit
    cases hfit
  · rw [h.h2156_baptismalNaming.2.2.2.2.2.2.2.2] at h2; cases h2

/-! ## MUT-2308: Non-Trinitarian or Invalid Baptism Form -/

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Uses an invalid non-Trinitarian baptismal configuration.
-/
def Mutant_NonTrinitarianBaptismForm (M : CanonicalSecondCommandmentModel) : Prop :=
  (M.toSacramentalConfig M.baptismEvent).form.trinitarianInvocation = false ∨
  (M.toSacramentalConfig M.baptismEvent).isValid = false

/-- Counterfeit `M_heretic` witness pointing `baptismEvent` to `.invalidNonTrinitarianBaptism`. -/
theorem mutant_non_trinitarian_baptism_form_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_NonTrinitarianBaptismForm M :=
  ⟨{ canonicalSecondCommandmentModel with
       baptismEvent := .invalidNonTrinitarianBaptism },
   Or.inl rfl⟩

/-- @mutant id=MUT-2308 target=NonTrinitarianBaptismForm target_ccc=[2156,2166] -/
theorem refutes_non_trinitarian_baptism_form
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_NonTrinitarianBaptismForm M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2156_baptismalNaming.2.2.1] at h1; cases h1
  · rw [h.h2156_baptismalNaming.2.1] at h2; cases h2

/-! ## MUT-2309: Temporal-Only Personal Name -/

/--
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Reduces the God-given personal name to a merely temporal label.
-/
def Mutant_TemporalOnlyPersonalName (M : CanonicalSecondCommandmentModel) : Prop :=
  M.nameDuration = .temporalOnly ∨ M.markedWithGodsNameInKingdom = false

/-- Counterfeit `M_heretic` witness setting `nameDuration := .temporalOnly`. -/
theorem mutant_temporal_only_personal_name_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_TemporalOnlyPersonalName M :=
  ⟨{ canonicalSecondCommandmentModel with
       nameDuration := .temporalOnly
       markedWithGodsNameInKingdom := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2309 target=TemporalOnlyPersonalName target_ccc=[2159] -/
theorem refutes_temporal_only_personal_name
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_TemporalOnlyPersonalName M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2159_eternalName.1] at h1; cases h1
  · rw [h.h2159_eternalName.2.1] at h2; cases h2

/-! ## MUT-2310: Baptismal Character Without Baptism Ledger Violation -/

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Breaks the `personLedger` invariant by assigning indelible baptismal character to
an unbaptized person.
-/
def Mutant_CharacterWithoutBaptismLedgerViolation (M : CanonicalSecondCommandmentModel) : Prop :=
  ∃ p : M.Person, M.personHasIndelibleBaptismalCharacter p = true ∧ M.personIsBaptized p = false

/-- Counterfeit `M_heretic` witness breaking `baptismalCharacterImpliesBaptized`. -/
theorem mutant_character_without_baptism_ledger_violation_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_CharacterWithoutBaptismLedgerViolation M :=
  ⟨{ canonicalSecondCommandmentModel with
       personHasIndelibleBaptismalCharacter := fun _ => true
       personIsBaptized := fun _ => false },
   ⟨canonicalFirstPerson, rfl, rfl⟩⟩

/-- @mutant id=MUT-2310 target=CharacterWithoutBaptismLedgerViolation target_ccc=[2156] -/
theorem refutes_character_without_baptism_ledger_violation
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_CharacterWithoutBaptismLedgerViolation M := by
  rintro ⟨p, hchar, hunbap⟩
  have hbap := h.baptismalCharacterImpliesBaptized p hchar
  rw [hbap] at hunbap
  cases hunbap

/-! ## MUT-2311: Protected Sacred Targets Omission -/

/--
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
Drops protected holy names or lifts the ban on improper use.
-/
def Mutant_ProtectedSacredTargetsOmission (M : CanonicalSecondCommandmentModel) : Prop :=
  M.protectedTargets.contains .virginMaryName = false ∨
  M.protectedTargets.contains .divineName = false ∨
  M.forbidsImproperUseOfHolyNames = false

/-- Counterfeit `M_heretic` witness emptying `protectedTargets`. -/
theorem mutant_protected_sacred_targets_omission_counterfeit_sat :
    ∃ M : CanonicalSecondCommandmentModel, Mutant_ProtectedSacredTargetsOmission M :=
  ⟨{ canonicalSecondCommandmentModel with
       protectedTargets := []
       forbidsImproperUseOfHolyNames := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2311 target=ProtectedSacredTargetsOmission target_ccc=[2146,2162] -/
theorem refutes_protected_sacred_targets_omission
    (M : CanonicalSecondCommandmentModel) (h : CanonicalSecondCommandmentBody M) :
    ¬ Mutant_ProtectedSacredTargetsOmission M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2146_protectedTargets.2.2.2.1] at h1; cases h1
  · rw [h.h2146_protectedTargets.2.1] at h2; cases h2
  · rw [h.h2146_protectedTargets.1] at h3; cases h3

end FormalCCC.Mutants.Pillar3.SecondCommandment
