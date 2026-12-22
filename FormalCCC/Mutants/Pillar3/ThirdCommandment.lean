import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.ThirdCommandment
import FormalCCC.Adjudicated.Pillar3.ThirdCommandment
import FormalCCC.Models.Pillar3.ThirdCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_19_ThirdCommandment`
(`CCC 2168..2195`, reserved `MUT-2320 .. MUT-2339`):
- `MUT-2320`: `OneElementPersonCollapse` (`CCC 2180`)
- `MUT-2321`: `UnexcusedSundayNeglectGood` (`CCC 2181`)
- `MUT-2322`: `ExcusedSundayAbsenceEvil` (`CCC 2181`)
- `MUT-2323`: `SundayConflatedWithSabbath` (`CCC 2175, 2190`)
- `MUT-2324`: `DeliberateMassNeglectNotGrave` (`CCC 2180, 2181, 2192`)
- `MUT-2325`: `SeriousExcuseDenied` (`CCC 2181`)
- `MUT-2326`: `InvalidOrNonEucharistSundayEvent` (`CCC 2177, 2180`)
- `MUT-2327`: `UniversalHolyDayOmitted` (`CCC 2177`)
- `MUT-2328`: `SabbathForManInverted` (`CCC 2173`)
- `MUT-2329`: `RestDeniesMercyOrCharityNeed` (`CCC 2185`)
- `MUT-2330`: `EucharistWithoutBaptismLedgerViolation` (`CCC 2177, 2180`)
- `MUT-2331`: `NaturalWorshipCommandAbrogated` (`CCC 2176, 2190`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalThirdCommandmentModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalThirdCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalThirdCommandmentBody`).
-/

namespace FormalCCC.Mutants.Pillar3.ThirdCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.ThirdCommandment
open FormalCCC.Models.Pillar3.ThirdCommandment

/-! ## MUT-2320: One-Element Human Person Collapse -/

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Collapses the two distinct human person exemplars into a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalThirdCommandmentModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalThirdCommandmentModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       personIsChild := fun _ => false
       personIsLiving := fun _ => true
       personIsBaptized := fun _ => false
       personHasSanctifyingGrace := fun _ => false
       personHasIndelibleBaptismalCharacter := fun _ => false
       personHasReceivedEucharist := fun _ => false },
   rfl⟩

/-- @mutant id=MUT-2320 target=OneElementPersonCollapse target_ccc=[2180] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2321: Unexcused Sunday Neglect Treated as Morally Good -/

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Evaluates unexcused deliberate Sunday Mass neglect as objectively morally good.
-/
def Mutant_UnexcusedSundayNeglectGood (M : CanonicalThirdCommandmentModel) : Prop :=
  (M.toKernelAct M.unexcusedSundayNeglectAct).evaluateObjective = .morallyGood

/-- Counterfeit `M_heretic` witness routing `unexcusedSundayNeglectAct` to `.virtuousPrudenceAct`. -/
theorem mutant_unexcused_sunday_neglect_good_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_UnexcusedSundayNeglectGood M :=
  ⟨{ canonicalThirdCommandmentModel with
       unexcusedSundayNeglectAct := .virtuousPrudenceAct },
   rfl⟩

/-- @mutant id=MUT-2321 target=UnexcusedSundayNeglectGood target_ccc=[2181] -/
theorem refutes_unexcused_sunday_neglect_good
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_UnexcusedSundayNeglectGood M := by
  intro hMut
  unfold Mutant_UnexcusedSundayNeglectGood at hMut
  rw [h.neglectActEvil] at hMut
  cases hMut

/-! ## MUT-2322: Excused Sunday Absence Treated as Morally Evil -/

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Evaluates seriously excused Sunday Mass absence as objectively morally evil.
-/
def Mutant_ExcusedSundayAbsenceEvil (M : CanonicalThirdCommandmentModel) : Prop :=
  (M.toKernelAct M.excusedSundayAbsenceAct).evaluateObjective = .morallyEvil

/-- Counterfeit `M_heretic` witness routing `excusedSundayAbsenceAct` to `.mortalSinFullConsentAct`. -/
theorem mutant_excused_sunday_absence_evil_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_ExcusedSundayAbsenceEvil M :=
  ⟨{ canonicalThirdCommandmentModel with
       excusedSundayAbsenceAct := .mortalSinFullConsentAct },
   rfl⟩

/-- @mutant id=MUT-2322 target=ExcusedSundayAbsenceEvil target_ccc=[2181] -/
theorem refutes_excused_sunday_absence_evil
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_ExcusedSundayAbsenceEvil M := by
  intro hMut
  unfold Mutant_ExcusedSundayAbsenceEvil at hMut
  rw [h.excusedActGood] at hMut
  cases hMut

/-! ## MUT-2323: Sunday Conflated with Old Covenant Ceremonial Sabbath -/

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Denies that Sunday is expressly distinct from the Sabbath or replaces its
ceremonial observance.
-/
def Mutant_SundayConflatedWithSabbath (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.sundayExpresslyDistinctFromSabbath ∨
  ¬ M.ceremonialObservanceReplacedBySunday

/-- Counterfeit `M_heretic` witness falsifying Sabbath/Sunday distinction. -/
theorem mutant_sunday_conflated_with_sabbath_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_SundayConflatedWithSabbath M :=
  ⟨{ canonicalThirdCommandmentModel with
       sundayExpresslyDistinctFromSabbath := False
       ceremonialObservanceReplacedBySunday := False },
   Or.inl id⟩

/-- @mutant id=MUT-2323 target=SundayConflatedWithSabbath target_ccc=[2175,2190] -/
theorem refutes_sunday_conflated_with_sabbath
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_SundayConflatedWithSabbath M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h2175.1
  · exact h2 h.h2175.2.2.1

/-! ## MUT-2324: Deliberate Sunday Mass Neglect Denied as Grave Sin -/

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
Abrogates the Sunday Mass obligation or denies that deliberate failure is grave sin.
-/
def Mutant_DeliberateMassNeglectNotGrave (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.deliberateFailureIsGraveSin ∨ ¬ M.faithfulBoundToParticipateInMass

/-- Counterfeit `M_heretic` witness denying grave culpability for deliberate neglect. -/
theorem mutant_deliberate_mass_neglect_not_grave_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_DeliberateMassNeglectNotGrave M :=
  ⟨{ canonicalThirdCommandmentModel with
       deliberateFailureIsGraveSin := False
       faithfulBoundToParticipateInMass := False },
   Or.inl id⟩

/-- @mutant id=MUT-2324 target=DeliberateMassNeglectNotGrave target_ccc=[2180,2181,2192] -/
theorem refutes_deliberate_mass_neglect_not_grave
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_DeliberateMassNeglectNotGrave M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h2181.2.2.2.2
  · exact h2 h.h2180.1

/-! ## MUT-2325: Serious Excuses and Pastoral Dispensation Denied -/

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Denies excusal for illness, care of infants, or pastoral dispensation.
-/
def Mutant_SeriousExcuseDenied (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.excusedBySeriousReason .illness ∨
  ¬ M.excusedBySeriousReason .careOfInfants ∨
  ¬ M.dispensableByOwnPastor

/-- Counterfeit `M_heretic` witness rejecting all serious excuses and dispensation. -/
theorem mutant_serious_excuse_denied_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_SeriousExcuseDenied M :=
  ⟨{ canonicalThirdCommandmentModel with
       excusedBySeriousReason := fun _ => False
       dispensableByOwnPastor := False },
   Or.inl id⟩

/-- @mutant id=MUT-2325 target=SeriousExcuseDenied target_ccc=[2181] -/
theorem refutes_serious_excuse_denied
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_SeriousExcuseDenied M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h2181.2.1
  · exact h2 h.h2181.2.2.1
  · exact h3 h.h2181.2.2.2.1

/-! ## MUT-2326: Invalid or Non-Eucharistic Sunday Celebration -/

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Substitutes an invalid or non-Eucharistic event for the Sunday Eucharist.
-/
def Mutant_InvalidOrNonEucharistSundayEvent (M : CanonicalThirdCommandmentModel) : Prop :=
  (M.toSacramentalConfig M.sundayEucharistEvent).sacrament ≠ .eucharist ∨
  (M.toSacramentalConfig M.sundayEucharistEvent).isValid = false

/-- Counterfeit `M_heretic` witness pointing `sundayEucharistEvent` to `.invalidEucharistDeacon`. -/
theorem mutant_invalid_or_non_eucharist_sunday_event_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_InvalidOrNonEucharistSundayEvent M :=
  ⟨{ canonicalThirdCommandmentModel with
       sundayEucharistEvent := .invalidEucharistDeacon },
   Or.inr rfl⟩

/-- @mutant id=MUT-2326 target=InvalidOrNonEucharistSundayEvent target_ccc=[2177,2180] -/
theorem refutes_invalid_or_non_eucharist_sunday_event
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_InvalidOrNonEucharistSundayEvent M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.eucharistConfigIsEucharist
  · rw [h.eucharistConfigValid] at h2; cases h2

/-! ## MUT-2327: Universal Holy Day of Obligation Omitted -/

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
Drops at least one universal holy day of obligation from Church observance.
-/
def Mutant_UniversalHolyDayOmitted (M : CanonicalThirdCommandmentModel) : Prop :=
  ∃ d : UniversalHolyDay, ¬ M.observesUniversalHolyDay d

/-- Counterfeit `M_heretic` witness omitting `.epiphany`. -/
theorem mutant_universal_holy_day_omitted_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_UniversalHolyDayOmitted M :=
  ⟨{ canonicalThirdCommandmentModel with
       observesUniversalHolyDay := fun d => d ≠ .epiphany },
   ⟨.epiphany, fun h => h rfl⟩⟩

/-- @mutant id=MUT-2327 target=UniversalHolyDayOmitted target_ccc=[2177] -/
theorem refutes_universal_holy_day_omitted
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_UniversalHolyDayOmitted M := by
  rintro ⟨d, hnot⟩
  exact hnot (h.h2177.2.2 d)

/-! ## MUT-2328: Inversion of Christ's Sabbath Mercy Criterion -/

/--
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
Denies that the Sabbath was made for man or that the Son of Man is Lord of it.
-/
def Mutant_SabbathForManInverted (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.sabbathMadeForManNotManForSabbath ∨ ¬ M.sonOfManLordOfSabbath

/-- Counterfeit `M_heretic` witness inverting Christ's Sabbath lordship. -/
theorem mutant_sabbath_for_man_inverted_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_SabbathForManInverted M :=
  ⟨{ canonicalThirdCommandmentModel with
       sabbathMadeForManNotManForSabbath := False
       sonOfManLordOfSabbath := False },
   Or.inl id⟩

/-- @mutant id=MUT-2328 target=SabbathForManInverted target_ccc=[2173] -/
theorem refutes_sabbath_for_man_inverted
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_SabbathForManInverted M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h2173.2.1
  · exact h2 h.h2173.2.2.2

/-! ## MUT-2329: Sunday Rest Denies Mercy and Necessary Social Service -/

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
Forbids family need, important social service, or charitable necessity on Sunday.
-/
def Mutant_RestDeniesMercyOrCharityNeed (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.restExcusedByNeed .familyNeed ∨
  ¬ M.restExcusedByNeed .importantSocialService ∨
  ¬ M.charitySeeksLeisureAcceptsJustWork

/-- Counterfeit `M_heretic` witness disallowing all rest exemptions. -/
theorem mutant_rest_denies_mercy_or_charity_need_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_RestDeniesMercyOrCharityNeed M :=
  ⟨{ canonicalThirdCommandmentModel with
       restExcusedByNeed := fun _ => False
       charitySeeksLeisureAcceptsJustWork := False },
   Or.inl id⟩

/-- @mutant id=MUT-2329 target=RestDeniesMercyOrCharityNeed target_ccc=[2185] -/
theorem refutes_rest_denies_mercy_or_charity_need
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_RestDeniesMercyOrCharityNeed M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.h2185.2.2.1
  · exact h2 h.h2185.2.2.2.1
  · exact h3 h.h2185.2.2.2.2.2

/-! ## MUT-2330: Eucharist Without Baptism Ledger Violation -/

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Breaks the `personLedger` invariant by recording Eucharist reception for an
unbaptized person.
-/
def Mutant_EucharistWithoutBaptismLedgerViolation (M : CanonicalThirdCommandmentModel) : Prop :=
  ∃ p : M.Person, M.personHasReceivedEucharist p = true ∧ M.personIsBaptized p = false

/-- Counterfeit `M_heretic` witness breaking `eucharistImpliesBaptized`. -/
theorem mutant_eucharist_without_baptism_ledger_violation_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_EucharistWithoutBaptismLedgerViolation M :=
  ⟨{ canonicalThirdCommandmentModel with
       personHasReceivedEucharist := fun _ => true
       personIsBaptized := fun _ => false },
   ⟨canonicalFirstPerson, rfl, rfl⟩⟩

/-- @mutant id=MUT-2330 target=EucharistWithoutBaptismLedgerViolation target_ccc=[2177,2180] -/
theorem refutes_eucharist_without_baptism_ledger_violation
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_EucharistWithoutBaptismLedgerViolation M := by
  rintro ⟨p, heuch, hunbap⟩
  have hbap := h.eucharistImpliesBaptized p heuch
  rw [hbap] at hunbap
  cases hunbap

/-! ## MUT-2331: Natural Moral Worship Command Abrogated -/

/--
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Claims Sunday cancels the natural moral duty of outward, visible, public, regular worship.
-/
def Mutant_NaturalWorshipCommandAbrogated (M : CanonicalThirdCommandmentModel) : Prop :=
  ¬ M.fulfillsNaturalMoralWorshipCommand ∨ ¬ M.worshipIsOutwardVisiblePublicRegular

/-- Counterfeit `M_heretic` witness abrogating the natural moral worship command. -/
theorem mutant_natural_worship_command_abrogated_counterfeit_sat :
    ∃ M : CanonicalThirdCommandmentModel, Mutant_NaturalWorshipCommandAbrogated M :=
  ⟨{ canonicalThirdCommandmentModel with
       fulfillsNaturalMoralWorshipCommand := False
       worshipIsOutwardVisiblePublicRegular := False },
   Or.inl id⟩

/-- @mutant id=MUT-2331 target=NaturalWorshipCommandAbrogated target_ccc=[2176,2190] -/
theorem refutes_natural_worship_command_abrogated
    (M : CanonicalThirdCommandmentModel) (h : CanonicalThirdCommandmentBody M) :
    ¬ Mutant_NaturalWorshipCommandAbrogated M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h1 h.h2176.1
  · exact h2 h.h2176.2.1

end FormalCCC.Mutants.Pillar3.ThirdCommandment
