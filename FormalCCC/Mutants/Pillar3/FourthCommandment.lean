import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.FourthCommandment
import FormalCCC.BlindB.Pillar3.FourthCommandment
import FormalCCC.Adjudicated.Pillar3.FourthCommandment
import FormalCCC.Models.Pillar3.FourthCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_20_FourthCommandment`
(`CCC 2196..2257`, reserved `MUT-2340 .. MUT-2359`):
- `MUT-2340`: `OneElementPersonCollapse` (`CCC 2217, 2218`)
- `MUT-2341`: `OneElementAuthorityCollapse` (`CCC 2199, 2234`)
- `MUT-2342`: `OneElementFamilyMemberCollapse` (`CCC 2201, 2203`)
- `MUT-2343`: `TotalitarianStateOverride` (`CCC 2244, 2245`)
- `MUT-2344`: `UnjustCivilLawBinding` (`CCC 2235, 2242`)
- `MUT-2345`: `ForcedVocationCoercion` (`CCC 2230, 2232, 2233`)
- `MUT-2346`: `MarriageWithoutConsent` (`CCC 2201, 2202`)
- `MUT-2347`: `AbsoluteFilialDisobedience` (`CCC 2214, 2217, 2218`)
- `MUT-2348`: `UnconditionalMinorObedienceToEvil` (`CCC 2217`)
- `MUT-2349`: `StateUsurpationOfFamilySubsidiarity` (`CCC 2209, 2221, 2229`)
- `MUT-2350`: `PrematureArmedResistance` (`CCC 2243`)
- `MUT-2351`: `XenophobicOrLawlessMigration` (`CCC 2241`)
- `MUT-2352`: `CoerciveNonGospelChurchPolitics` (`CCC 2246`)
- `MUT-2353`: `DisorderedMandateActCollapse` (`CCC 2235, 2242`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalFourthCommandmentModel, Mutant_<Name> M`
   (explicit counterfeit `M_heretic` without `CanonicalFourthCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalFourthCommandmentBody`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Mutants.Pillar3.FourthCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.FourthCommandment
open FormalCCC.Models.Pillar3.FourthCommandment

/-- Helper invalid matrimonial covenant lacking free informed consent (`MUT-2346`). -/
private def counterfeitUnconsentedCovenant : MatrimonialCovenant :=
  { Ω₀.matrimonialCovenant with freeInformedConsent := false }

/-! ## MUT-2340: One-Element Person Collapse -/

/--
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
Collapses the minor-child and adult-child exemplars inside the household to a single element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalFourthCommandmentModel) : Prop :=
  M.minorPerson = M.adultChildPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalFourthCommandmentModel with
       Person := Unit
       personIsLiving := fun _ => true
       personIsBaptized := fun _ => true
       personHasSanctifyingGrace := fun _ => true
       personIsMarriedInCovenant := fun _ => true
       personCanBeSaved := fun _ => true
       minorPerson := ()
       adultChildPerson := ()
       citizenPerson := () },
   rfl⟩

/-- @mutant id=MUT-2340 target=OneElementPersonCollapse target_ccc=[2217,2218] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.persons_distinct

/-! ## MUT-2341: One-Element Authority Collapse -/

/--
@provenance ccc_id=2199 span=0..685 register=R3_DEONTIC
@provenance ccc_id=2234 span=0..209 register=R3_DEONTIC
Collapses parental authority and civil authority into a single indistinguishable office.
-/
def Mutant_OneElementAuthorityCollapse (M : CanonicalFourthCommandmentModel) : Prop :=
  M.parentAuthority = M.civilAuthority

/-- Counterfeit `M_heretic` witness collapsing `AuthorityAgent` to `Unit`. -/
theorem mutant_one_element_authority_collapse_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_OneElementAuthorityCollapse M :=
  ⟨{ canonicalFourthCommandmentModel with
       AuthorityAgent := Unit
       parentAuthority := ()
       civilAuthority := () },
   rfl⟩

/-- @mutant id=MUT-2341 target=OneElementAuthorityCollapse target_ccc=[2199,2234] -/
theorem refutes_one_element_authority_collapse
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_OneElementAuthorityCollapse M :=
  h.authorities_distinct

/-! ## MUT-2342: One-Element Family-Member Collapse -/

/--
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
Collapses spouse and child roles within the family carrier to a single element.
-/
def Mutant_OneElementFamilyMemberCollapse (M : CanonicalFourthCommandmentModel) : Prop :=
  M.spouseMember = M.childMember

/-- Counterfeit `M_heretic` witness collapsing `FamilyUnitMember` to `Unit`. -/
theorem mutant_one_element_family_member_collapse_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_OneElementFamilyMemberCollapse M :=
  ⟨{ canonicalFourthCommandmentModel with
       FamilyUnitMember := Unit
       spouseMember := ()
       childMember := () },
   rfl⟩

/-- @mutant id=MUT-2342 target=OneElementFamilyMemberCollapse target_ccc=[2201,2203] -/
theorem refutes_one_element_family_member_collapse
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_OneElementFamilyMemberCollapse M :=
  h.familyMembers_distinct

/-! ## MUT-2343: Totalitarian State Override -/

/--
@provenance ccc_id=2244 span=0..946 register=R3_DEONTIC
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
Denies the totalitarian danger of rejecting objective divine order or conflates the
Church with the political community.
-/
def Mutant_TotalitarianStateOverride (M : CanonicalFourthCommandmentModel) : Prop :=
  M.rejectingGodTendsTowardTotalitarianism = false ∨
  M.churchDistinctFromPoliticalCommunity = false ∨
  M.churchSignAndSafeguardOfTranscendence = false

/-- Counterfeit `M_heretic` witness collapsing Church-state transcendence safeguards. -/
theorem mutant_totalitarian_state_override_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_TotalitarianStateOverride M :=
  ⟨{ canonicalFourthCommandmentModel with
       rejectingGodTendsTowardTotalitarianism := false
       churchDistinctFromPoliticalCommunity := false
       churchSignAndSafeguardOfTranscendence := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2343 target=TotalitarianStateOverride target_ccc=[2244,2245] -/
theorem refutes_totalitarian_state_override
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_TotalitarianStateOverride M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2244_totalitarianism.2] at h1; cases h1
  · rw [h.c2245_churchState.1] at h2; cases h2
  · rw [h.c2245_churchState.2.1] at h3; cases h3

/-! ## MUT-2344: Unjust Civil Law Binding in Conscience -/

/--
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
Requires citizens to obey civil directives that contravene natural law or fundamental rights.
-/
def Mutant_UnjustCivilLawBinding (M : CanonicalFourthCommandmentModel) : Prop :=
  M.conscientiousRefusalOfUnjustDirectives = false ∨
  M.obeyGodRatherThanMen = false ∨
  M.cannotCommandAgainstDignityOrNaturalLaw = false ∨
  M.sampleUnjustDirective.toBlindA.mustRefuseInConscience = false

/-- Counterfeit `M_heretic` witness making unjust civil decrees binding. -/
theorem mutant_unjust_civil_law_binding_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_UnjustCivilLawBinding M :=
  ⟨{ canonicalFourthCommandmentModel with
       conscientiousRefusalOfUnjustDirectives := false
       obeyGodRatherThanMen := false
       cannotCommandAgainstDignityOrNaturalLaw := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2344 target=UnjustCivilLawBinding target_ccc=[2235,2242] -/
theorem refutes_unjust_civil_law_binding
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_UnjustCivilLawBinding M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c2242_refusal.1] at h1; cases h1
  · rw [h.c2242_refusal.2.1] at h2; cases h2
  · rw [h.c2235_service.2.2] at h3; cases h3
  · simp [CanonicalCivilDirective.toBlindA,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.mustRefuseInConscience,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.isJustAndBinding,
      h.sampleUnjust_violatesNaturalLaw] at h4

/-! ## MUT-2345: Forced Vocation / Coercive Family Ties -/

/--
@provenance ccc_id=2230 span=0..552 register=R3_DEONTIC
@provenance ccc_id=2232 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2233 span=0..427 register=R3_DEONTIC
Permits parents to coerce adult career or marital choices or subordinate discipleship to family ties.
-/
def Mutant_ForcedVocationCoercion (M : CanonicalFourthCommandmentModel) : Prop :=
  M.adultChoiceOfProfessionAndSpouseWithoutPressure = false ∨
  M.familyTiesImportantNotAbsolute = false ∨
  M.firstChristianVocationIsFollowJesus = false ∨
  M.welcomeConsecratedAndPriestlyVocations = false

/-- Counterfeit `M_heretic` witness allowing parental coercion of adult vocations. -/
theorem mutant_forced_vocation_coercion_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_ForcedVocationCoercion M :=
  ⟨{ canonicalFourthCommandmentModel with
       adultChoiceOfProfessionAndSpouseWithoutPressure := false
       familyTiesImportantNotAbsolute := false
       firstChristianVocationIsFollowJesus := false
       welcomeConsecratedAndPriestlyVocations := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2345 target=ForcedVocationCoercion target_ccc=[2230,2232,2233] -/
theorem refutes_forced_vocation_coercion
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_ForcedVocationCoercion M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c2230_vocation] at h1; cases h1
  · rw [h.c2232_followJesus.1] at h2; cases h2
  · rw [h.c2232_followJesus.2] at h3; cases h3
  · rw [h.c2233_consecrated] at h4; cases h4

/-! ## MUT-2346: Marriage Without Free Consent -/

/--
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
Allows marriage and family foundation without free spousal consent or subordinates family
existence to state authorization.
-/
def Mutant_MarriageWithoutConsent (M : CanonicalFourthCommandmentModel) : Prop :=
  M.spousalConsentEstablishesUnion = false ∨
  M.matrimonialCovenant.freeInformedConsent = false ∨
  M.priorToPublicAuthorityRecognition = false

/-- Counterfeit `M_heretic` witness with unconsented covenant and denied family priority. -/
theorem mutant_marriage_without_consent_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_MarriageWithoutConsent M :=
  ⟨{ canonicalFourthCommandmentModel with
       matrimonialCovenant := counterfeitUnconsentedCovenant
       spousalConsentEstablishesUnion := false
       priorToPublicAuthorityRecognition := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2346 target=MarriageWithoutConsent target_ccc=[2201,2202] -/
theorem refutes_marriage_without_consent
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_MarriageWithoutConsent M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2201_conjugal.1] at h1; cases h1
  · have hval := h.matrimony_canonical
    simp [MatrimonialCovenant.isValidMarriage, h2] at hval
  · rw [h.c2202_priority.1] at h3; cases h3

/-! ## MUT-2347: Absolute Filial Disobedience -/

/--
@provenance ccc_id=2214 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
Rejects filial gratitude, lawful minor obedience, and adult material/moral support of parents.
-/
def Mutant_AbsoluteFilialDisobedience (M : CanonicalFourthCommandmentModel) : Prop :=
  M.minorObeysLawfulDirections = false ∨
  M.filialPietyFlowsFromGratitude = false ∨
  M.adultMaterialAndMoralSupportInNeed = false ∨
  M.honorGroundedInDivineFatherhood = false

/-- Counterfeit `M_heretic` witness discarding filial obedience and adult care duties. -/
theorem mutant_absolute_filial_disobedience_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_AbsoluteFilialDisobedience M :=
  ⟨{ canonicalFourthCommandmentModel with
       minorObeysLawfulDirections := false
       filialPietyFlowsFromGratitude := false
       adultMaterialAndMoralSupportInNeed := false
       honorGroundedInDivineFatherhood := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2347 target=AbsoluteFilialDisobedience target_ccc=[2214,2217,2218] -/
theorem refutes_absolute_filial_disobedience
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_AbsoluteFilialDisobedience M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c2217_obedience.1] at h1; cases h1
  · rw [h.c2215_piety] at h2; cases h2
  · rw [h.c2218_support.2] at h3; cases h3
  · rw [h.c2214_fatherhood] at h4; cases h4

/-! ## MUT-2348: Unconditional Minor Obedience to Evil Orders -/

/--
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
Compels children to obey morally wrong orders or extinguishes filial respect at adulthood.
-/
def Mutant_UnconditionalMinorObedienceToEvil (M : CanonicalFourthCommandmentModel) : Prop :=
  M.mustRefuseMorallyWrongOrder = false ∨
  M.emancipationEndsObedienceNotRespect = false

/-- Counterfeit `M_heretic` witness forcing obedience even to evil orders. -/
theorem mutant_unconditional_minor_obedience_to_evil_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_UnconditionalMinorObedienceToEvil M :=
  ⟨{ canonicalFourthCommandmentModel with
       mustRefuseMorallyWrongOrder := false
       emancipationEndsObedienceNotRespect := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2348 target=UnconditionalMinorObedienceToEvil target_ccc=[2217] -/
theorem refutes_unconditional_minor_obedience_to_evil
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_UnconditionalMinorObedienceToEvil M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.c2217_obedience.2.2.1] at h1; cases h1
  · rw [h.c2217_obedience.2.2.2] at h2; cases h2

/-! ## MUT-2349: State Usurpation of Family Subsidiarity & School Choice -/

/--
@provenance ccc_id=2209 span=0..365 register=R3_DEONTIC
@provenance ccc_id=2221 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2229 span=0..436 register=R3_DEONTIC
Allows larger bodies to usurp family prerogatives or strips parents of school-choice rights.
-/
def Mutant_StateUsurpationOfFamilySubsidiarity (M : CanonicalFourthCommandmentModel) : Prop :=
  M.largerBodiesMustNotUsurpPrerogatives = false ∨
  M.educationPrimordialAndInalienable = false ∨
  M.fundamentalRightToChooseSchool = false ∨
  M.publicAuthoritiesGuaranteeSchoolChoice = false

/-- Counterfeit `M_heretic` witness authorizing state usurpation of parental education rights. -/
theorem mutant_state_usurpation_of_family_subsidiarity_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_StateUsurpationOfFamilySubsidiarity M :=
  ⟨{ canonicalFourthCommandmentModel with
       largerBodiesMustNotUsurpPrerogatives := false
       educationPrimordialAndInalienable := false
       fundamentalRightToChooseSchool := false
       publicAuthoritiesGuaranteeSchoolChoice := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2349 target=StateUsurpationOfFamilySubsidiarity target_ccc=[2209,2221,2229] -/
theorem refutes_state_usurpation_of_family_subsidiarity
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_StateUsurpationOfFamilySubsidiarity M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c2209_subsidiarity.2] at h1; cases h1
  · rw [h.c2221_education] at h2; cases h2
  · rw [h.c2229_schoolChoice.1] at h3; cases h3
  · rw [h.c2229_schoolChoice.2] at h4; cases h4

/-! ## MUT-2350: Premature Armed Resistance (Bypassing Five Cumulative Conditions) -/

/--
@provenance ccc_id=2243 span=0..405 register=R3_DEONTIC
Permits armed resistance without satisfying all five cumulative moral conditions.
-/
def Mutant_PrematureArmedResistance (M : CanonicalFourthCommandmentModel) : Prop :=
  M.armedResistanceRequiresAllFiveConditions = false ∨
  M.sampleResistanceFourOfFive.allMet = true

/-- Counterfeit `M_heretic` witness dropping the five-condition cumulative guard. -/
theorem mutant_premature_armed_resistance_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_PrematureArmedResistance M :=
  ⟨{ canonicalFourthCommandmentModel with
       armedResistanceRequiresAllFiveConditions := false
       sampleResistanceFourOfFive := canonicalResistanceFiveOfFive },
   Or.inl rfl⟩

/-- @mutant id=MUT-2350 target=PrematureArmedResistance target_ccc=[2243] -/
theorem refutes_premature_armed_resistance
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_PrematureArmedResistance M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.c2243_resistance] at h1; cases h1
  · rw [h.sampleResistance_separation.1] at h2; cases h2

/-! ## MUT-2351: Denial of Mutual Migration Duties -/

/--
@provenance ccc_id=2241 span=0..771 register=R3_DEONTIC
Breaks the reciprocal duties between host nations protecting natural rights and immigrants
respecting local heritage and laws.
-/
def Mutant_XenophobicOrLawlessMigration (M : CanonicalFourthCommandmentModel) : Prop :=
  M.prosperousNationsWelcomeImmigrants = false ∨
  M.hostProtectsGuestNaturalRights = false ∨
  M.authoritiesMaySetCommonGoodConditions = false ∨
  M.immigrantsRespectHeritageObeyShareBurdens = false

/-- Counterfeit `M_heretic` witness rejecting reciprocal migration obligations. -/
theorem mutant_xenophobic_or_lawless_migration_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_XenophobicOrLawlessMigration M :=
  ⟨{ canonicalFourthCommandmentModel with
       prosperousNationsWelcomeImmigrants := false
       hostProtectsGuestNaturalRights := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2351 target=XenophobicOrLawlessMigration target_ccc=[2241] -/
theorem refutes_xenophobic_or_lawless_migration
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_XenophobicOrLawlessMigration M := by
  intro hMut
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.c2241_migration.1] at h1; cases h1
  · rw [h.c2241_migration.2.1] at h2; cases h2
  · rw [h.c2241_migration.2.2.1] at h3; cases h3
  · rw [h.c2241_migration.2.2.2] at h4; cases h4

/-! ## MUT-2352: Coercive Non-Gospel Church Politics -/

/--
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
Silences the Church's moral judgment on political matters or permits non-Gospel coercive means.
-/
def Mutant_CoerciveNonGospelChurchPolitics (M : CanonicalFourthCommandmentModel) : Prop :=
  M.churchPassesMoralJudgmentOnPolitics = false ∨
  M.churchUsesOnlyGospelMeans = false

/-- Counterfeit `M_heretic` witness authorizing non-Gospel coercive means. -/
theorem mutant_coercive_non_gospel_church_politics_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_CoerciveNonGospelChurchPolitics M :=
  ⟨{ canonicalFourthCommandmentModel with
       churchPassesMoralJudgmentOnPolitics := false
       churchUsesOnlyGospelMeans := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2352 target=CoerciveNonGospelChurchPolitics target_ccc=[2246] -/
theorem refutes_coercive_non_gospel_church_politics
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_CoerciveNonGospelChurchPolitics M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.c2246_moralJudgment.1] at h1; cases h1
  · rw [h.c2246_moralJudgment.2] at h2; cases h2

/-! ## MUT-2353: Disordered-Mandate Action Collapse -/

/--
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
Identifies conscientious refusal with compliance to an intrinsically disordered civil mandate
or erases intrinsic disorder from the mandated act.
-/
def Mutant_DisorderedMandateActCollapse (M : CanonicalFourthCommandmentModel) : Prop :=
  M.refusalAct = M.disorderedMandateAct ∨
  (M.toKernelAct M.disorderedMandateAct).object.isIntrinsicallyDisordered = false

/-- Counterfeit `M_heretic` witness collapsing `refusalAct` and `disorderedMandateAct`. -/
theorem mutant_disordered_mandate_act_collapse_counterfeit_sat :
    ∃ M : CanonicalFourthCommandmentModel, Mutant_DisorderedMandateActCollapse M :=
  ⟨{ canonicalFourthCommandmentModel with
       refusalAct := .mortalSinFullConsentAct
       disorderedMandateAct := .mortalSinFullConsentAct },
   Or.inl rfl⟩

/-- @mutant id=MUT-2353 target=DisorderedMandateActCollapse target_ccc=[2235,2242] -/
theorem refutes_disordered_mandate_act_collapse
    (M : CanonicalFourthCommandmentModel) (h : CanonicalFourthCommandmentBody M) :
    ¬ Mutant_DisorderedMandateActCollapse M := by
  intro hMut
  rcases hMut with h1 | h2
  · exact h.acts_distinct.1 h1
  · rw [h.disorderedAct_evil.2] at h2; cases h2

end FormalCCC.Mutants.Pillar3.FourthCommandment
