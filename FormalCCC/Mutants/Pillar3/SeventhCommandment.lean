import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.SeventhCommandment
import FormalCCC.BlindB.Pillar3.SeventhCommandment
import FormalCCC.Adjudicated.Pillar3.SeventhCommandment
import FormalCCC.Models.Pillar3.SeventhCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_23_SeventhCommandment`
(`CCC 2401..2463`, reserved `MUT-2400 .. MUT-2419`):
- `MUT-2400`: `OneElementPersonCollapse` (`CCC 2434, 2444`)
- `MUT-2401`: `OneElementPropertyUnitCollapse` (`CCC 2405`)
- `MUT-2402`: `OneElementJusticeActorCollapse` (`CCC 2442`)
- `MUT-2403`: `UnboundedAbsolutePrivateProperty` (`CCC 2402, 2403, 2406`)
- `MUT-2404`: `CollectivistDenialOfPrivateProperty` (`CCC 2401, 2403`)
- `MUT-2405`: `TheftAndNecessityCollapse` (`CCC 2408`)
- `MUT-2406`: `RestitutionAndJusticeTriadCollapse` (`CCC 2411, 2412`)
- `MUT-2407`: `PermittedHumanEnslavement` (`CCC 2414`)
- `MUT-2408`: `AbsoluteEcologicalDominionAndCruelty` (`CCC 2415, 2418`)
- `MUT-2409`: `TotalitarianOrUnbridledMarketRegime` (`CCC 2424, 2425`)
- `MUT-2410`: `UnjustWageByMereAgreement` (`CCC 2434`)
- `MUT-2411`: `WithholdingSocialSecurityPermitted` (`CCC 2436`, `span=0..269`, `T1-F11-03`)
- `MUT-2412`: `DirectAidOnlyOrClericalPolitics` (`CCC 2440, 2442`)
- `MUT-2413`: `CharityReplacesJusticeDebt` (`CCC 2446, 2447, 2408`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalSeventhCommandmentModel, Mutant_<Name> M`
   (explicit counterfeit `M_heretic` without `CanonicalSeventhCommandmentBody`), AND
2. `refutes_<name> (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalSeventhCommandmentBody`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Mutants.Pillar3.SeventhCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.SeventhCommandment
open FormalCCC.Models.Pillar3.SeventhCommandment
open FormalCCC.BlindB.Pillar3.SeventhCommandment
  (WageAgreementCase SocialSecurityAndUnemploymentRecord isJustWage)

/-- Counterfeit wage record agreeing bilaterally without covering dignified livelihood (`MUT-2410`). -/
private def counterfeitUnjustWageRecord : WageAgreementCase :=
  { canonicalWageAgreementCase with coversDignifiedPersonalAndFamilyLivelihood := false }

/-- Counterfeit social-security record claiming unpaid contribution as paid (`MUT-2411`). -/
private def counterfeitPaidUnjustSocialSec : SocialSecurityAndUnemploymentRecord :=
  { canonicalSocialSecUnjustRecord with contributionPaid := true }

/-! ## MUT-2400: One-Element Person Collapse -/

/--
@provenance ccc_id=2434 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2444 span=0..402 register=R3_DEONTIC
Collapses the worker and poor-neighbor exemplars to a single indistinguishable element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.workerPerson = M.poorNeighborPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalSeventhCommandmentModel with
       Person := Unit
       personIsLiving := fun _ => true
       personIsBaptized := fun _ => true
       personHasSanctifyingGrace := fun _ => true
       personCanBeSaved := fun _ => true
       stewardOwnerPerson := ()
       workerPerson := ()
       poorNeighborPerson := () },
   rfl⟩

/-- @mutant id=MUT-2400 target=OneElementPersonCollapse target_ccc=[2434,2444] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.persons_distinct

/-! ## MUT-2401: One-Element Property-Unit Collapse -/

/--
@provenance ccc_id=2405 span=0..330 register=R3_DEONTIC
Collapses productive goods and consumptive goods inside the property carrier into one unit.
-/
def Mutant_OneElementPropertyUnitCollapse (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.productiveGood = M.consumptiveGood

/-- Counterfeit `M_heretic` witness collapsing `PropertyUnit` to `Unit`. -/
theorem mutant_one_element_property_unit_collapse_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_OneElementPropertyUnitCollapse M :=
  ⟨{ canonicalSeventhCommandmentModel with
       PropertyUnit := Unit
       productiveGood := ()
       consumptiveGood := () },
   rfl⟩

/-- @mutant id=MUT-2401 target=OneElementPropertyUnitCollapse target_ccc=[2405] -/
theorem refutes_one_element_property_unit_collapse
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_OneElementPropertyUnitCollapse M :=
  h.propertyUnits_distinct

/-! ## MUT-2402: One-Element Justice-Actor Collapse -/

/--
@provenance ccc_id=2442 span=0..587 register=R3_DEONTIC
Collapses pastoral and lay social actors into a single indistinguishable element.
-/
def Mutant_OneElementJusticeActorCollapse (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.pastorActor = M.layActor

/-- Counterfeit `M_heretic` witness collapsing `JusticeActor` to `Unit`. -/
theorem mutant_one_element_justice_actor_collapse_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_OneElementJusticeActorCollapse M :=
  ⟨{ canonicalSeventhCommandmentModel with
       JusticeActor := Unit
       pastorActor := ()
       layActor := () },
   rfl⟩

/-- @mutant id=MUT-2402 target=OneElementJusticeActorCollapse target_ccc=[2442] -/
theorem refutes_one_element_justice_actor_collapse
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_OneElementJusticeActorCollapse M :=
  h.justiceActors_distinct

/-! ## MUT-2403: Unbounded Absolute Private Property -/

/--
@provenance ccc_id=2402 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2403 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2406 span=0..137 register=R3_DEONTIC
Treats private ownership as absolute, abolishing primordial universal destination and
public regulation for the common good.
-/
def Mutant_UnboundedAbsolutePrivateProperty (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.economicMode = .absolutePropertyUnbounded ∨
  M.universalDestinationRemainsPrimordial = false ∨
  M.authorityHasRightToRegulate = false

/-- Counterfeit `M_heretic` witness asserting unbounded absolute ownership. -/
theorem mutant_unbounded_absolute_private_property_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_UnboundedAbsolutePrivateProperty M :=
  ⟨{ canonicalSeventhCommandmentModel with
       economicMode := .absolutePropertyUnbounded
       universalDestinationRemainsPrimordial := false
       authorityHasRightToRegulate := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2403 target=UnboundedAbsolutePrivateProperty target_ccc=[2402,2403,2406] -/
theorem refutes_unbounded_absolute_private_property
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_UnboundedAbsolutePrivateProperty M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2403_subordination.1] at h1; cases h1
  · rw [h.c2403_subordination.2.2.1] at h2; cases h2
  · rw [h.c2406_regulation.1] at h3; cases h3

/-! ## MUT-2404: Collectivist Denial of Private Property -/

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2403 span=0..309 register=R3_DEONTIC
Rejects the legitimate right to private ownership in favor of pure collectivism.
-/
def Mutant_CollectivistDenialOfPrivateProperty (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.respectsPrivatePropertyRight = false ∨
  M.economicMode = .universalDestination

/-- Counterfeit `M_heretic` witness abolishing private ownership rights. -/
theorem mutant_collectivist_denial_of_private_property_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_CollectivistDenialOfPrivateProperty M :=
  ⟨{ canonicalSeventhCommandmentModel with
       respectsPrivatePropertyRight := false
       economicMode := .universalDestination },
   Or.inl rfl⟩

/-- @mutant id=MUT-2404 target=CollectivistDenialOfPrivateProperty target_ccc=[2401,2403] -/
theorem refutes_collectivist_denial_of_private_property
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_CollectivistDenialOfPrivateProperty M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.c2401_overview.2.2.2.2.1] at h1; cases h1
  · rw [h.c2403_subordination.1] at h2; cases h2

/-! ## MUT-2405: Theft and Urgent-Necessity Collapse -/

/--
@provenance ccc_id=2408 span=0..437 register=R3_DEONTIC
Collapses forbidden usurpation with lawful urgent-necessity taking or permits theft
against an owner's reasonable will.
-/
def Mutant_TheftAndNecessityCollapse (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.theftKind = M.necessityKind ∨
  M.urgentEssentialNeedPermitsUse = false ∨
  M.forbidsUsurpationAgainstReasonableWill = false

/-- Counterfeit `M_heretic` witness conflating theft and urgent necessity. -/
theorem mutant_theft_and_necessity_collapse_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_TheftAndNecessityCollapse M :=
  ⟨{ canonicalSeventhCommandmentModel with
       theftKind := .usurpationTheft
       necessityKind := .usurpationTheft
       urgentEssentialNeedPermitsUse := false
       forbidsUsurpationAgainstReasonableWill := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2405 target=TheftAndNecessityCollapse target_ccc=[2408] -/
theorem refutes_theft_and_necessity_collapse
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_TheftAndNecessityCollapse M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h.takingKinds_distinct h1
  · rw [h.c2408_theftAndNecessity.2.2.2] at h2; cases h2
  · rw [h.c2408_theftAndNecessity.1] at h3; cases h3

/-! ## MUT-2406: Restitution and Justice-Triad Collapse -/

/--
@provenance ccc_id=2411 span=0..627 register=R3_DEONTIC
@provenance ccc_id=2412 span=0..818 register=R3_DEONTIC
Conflates commutative and distributive justice or eliminates mandatory restitution of
stolen goods and legitimate lost profits.
-/
def Mutant_RestitutionAndJusticeTriadCollapse (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.justiceCommutative = M.justiceDistributive ∨
  M.stolenGoodsOrEquivalentReturned = false ∨
  M.legitimateLostProfitCompensated = false

/-- Counterfeit `M_heretic` witness collapsing justice forms and dropping restitution. -/
theorem mutant_restitution_and_justice_triad_collapse_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_RestitutionAndJusticeTriadCollapse M :=
  ⟨{ canonicalSeventhCommandmentModel with
       justiceCommutative := .distributive
       justiceDistributive := .distributive
       stolenGoodsOrEquivalentReturned := false
       legitimateLostProfitCompensated := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2406 target=RestitutionAndJusticeTriadCollapse target_ccc=[2411,2412] -/
theorem refutes_restitution_and_justice_triad_collapse
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_RestitutionAndJusticeTriadCollapse M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h.justiceTriad_distinct.2.2 h1
  · rw [h.c2412_restitution.1] at h2; cases h2
  · rw [h.c2412_restitution.2.1] at h3; cases h3

/-! ## MUT-2407: Permitted Human Enslavement -/

/--
@provenance ccc_id=2414 span=0..593 register=R3_DEONTIC
Authorizes enslaving, trafficking, or reducing human beings to commercial profit instruments.
-/
def Mutant_PermittedHumanEnslavement (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.forbidsEnslavementForAnyMotive = false ∨
  M.forbidsBuyingSellingExchangingHumans = false ∨
  M.forbidsReducingPersonsToProfitOrProduction = false

/-- Counterfeit `M_heretic` witness removing anti-slavery prohibitions. -/
theorem mutant_permitted_human_enslavement_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_PermittedHumanEnslavement M :=
  ⟨{ canonicalSeventhCommandmentModel with
       forbidsEnslavementForAnyMotive := false
       forbidsBuyingSellingExchangingHumans := false
       forbidsReducingPersonsToProfitOrProduction := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2407 target=PermittedHumanEnslavement target_ccc=[2414] -/
theorem refutes_permitted_human_enslavement
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_PermittedHumanEnslavement M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2414_antiSlavery.1] at h1; cases h1
  · rw [h.c2414_antiSlavery.2.1] at h2; cases h2
  · rw [h.c2414_antiSlavery.2.2.1] at h3; cases h3

/-! ## MUT-2408: Absolute Ecological Dominion and Animal Cruelty -/

/--
@provenance ccc_id=2415 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2418 span=0..271 register=R3_DEONTIC
Asserts unbounded dominion over creation without duty toward posterity or permits needless
suffering and death of animals.
-/
def Mutant_AbsoluteEcologicalDominionAndCruelty (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.dominionNotAbsolute = false ∨
  M.boundedByNeighborAndFutureGenerations = false ∨
  M.forbidsNeedlessSufferingOrDeath = false

/-- Counterfeit `M_heretic` witness endorsing absolute ecological dominion and cruelty. -/
theorem mutant_absolute_ecological_dominion_and_cruelty_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_AbsoluteEcologicalDominionAndCruelty M :=
  ⟨{ canonicalSeventhCommandmentModel with
       dominionNotAbsolute := false
       boundedByNeighborAndFutureGenerations := false
       forbidsNeedlessSufferingOrDeath := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2408 target=AbsoluteEcologicalDominionAndCruelty target_ccc=[2415,2418] -/
theorem refutes_absolute_ecological_dominion_and_cruelty
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_AbsoluteEcologicalDominionAndCruelty M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2415_creation.2.1] at h1; cases h1
  · rw [h.c2415_creation.2.2.1] at h2; cases h2
  · rw [h.c2418_animalPriority.1] at h3; cases h3

/-! ## MUT-2409: Totalitarian or Unbridled Market Regime -/

/--
@provenance ccc_id=2424 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2425 span=0..679 register=R3_DEONTIC
Endorses collectivist central planning, unregulated market individualism, or profit as the
sole final norm of economic activity.
-/
def Mutant_TotalitarianOrUnbridledMarketRegime (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.endorsedRegime = .collectivistCentralPlanning ∨
  M.endorsedRegime = .unregulatedMarketIndividualism ∨
  M.rejectsProfitAsExclusiveNormOrFinalEnd = false

/-- Counterfeit `M_heretic` witness endorsing collectivist central planning. -/
theorem mutant_totalitarian_or_unbridled_market_regime_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_TotalitarianOrUnbridledMarketRegime M :=
  ⟨{ canonicalSeventhCommandmentModel with
       endorsedRegime := .collectivistCentralPlanning
       rejectsProfitAsExclusiveNormOrFinalEnd := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2409 target=TotalitarianOrUnbridledMarketRegime target_ccc=[2424,2425] -/
theorem refutes_totalitarian_or_unbridled_market_regime
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_TotalitarianOrUnbridledMarketRegime M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.endorsedRegime_eq] at h1; cases h1
  · rw [h.endorsedRegime_eq] at h2; cases h2
  · rw [h.c2424_profitCritique.1] at h3; cases h3

/-! ## MUT-2410: Unjust Wage Sanitized by Mere Agreement -/

/--
@provenance ccc_id=2434 span=0..586 register=R3_DEONTIC
Treats mere bilateral consent as sufficient to justify a wage denying dignified livelihood.
-/
def Mutant_UnjustWageByMereAgreement (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.merePartyAgreementInsufficient = false ∨
  M.justWageIsLegitimateFruitOfWork = false ∨
  isJustWage M.wageAgreementCase = false

/-- Counterfeit `M_heretic` witness accepting an unfair consented wage. -/
theorem mutant_unjust_wage_by_mere_agreement_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_UnjustWageByMereAgreement M :=
  ⟨{ canonicalSeventhCommandmentModel with
       merePartyAgreementInsufficient := false
       justWageIsLegitimateFruitOfWork := false
       wageAgreementCase := counterfeitUnjustWageRecord },
   Or.inl rfl⟩

/-- @mutant id=MUT-2410 target=UnjustWageByMereAgreement target_ccc=[2434] -/
theorem refutes_unjust_wage_by_mere_agreement
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_UnjustWageByMereAgreement M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2434_justWage.2.2.2.2] at h1; cases h1
  · rw [h.c2434_justWage.1] at h2; cases h2
  · rw [h.wageAgreement_canonical] at h3; cases h3

/-! ## MUT-2411: Withholding Mandatory Social Security Permitted (`CCC 2436`) -/

/--
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Denies the injustice of withholding legally mandated social-security contributions or
denies the personal dignity harm of unemployment (`T1-F11-03`).
-/
def Mutant_WithholdingSocialSecurityPermitted (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.withholdingMandatorySocialSecurityIsUnjust = false ∨
  M.unemploymentWoundsHumanDignity = false ∨
  M.socialSecUnjustRecord.contributionPaid = true

/-- Counterfeit `M_heretic` witness excusing unpaid social-security contributions. -/
theorem mutant_withholding_social_security_permitted_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_WithholdingSocialSecurityPermitted M :=
  ⟨{ canonicalSeventhCommandmentModel with
       withholdingMandatorySocialSecurityIsUnjust := false
       unemploymentWoundsHumanDignity := false
       socialSecUnjustRecord := counterfeitPaidUnjustSocialSec },
   Or.inl rfl⟩

/-- @mutant id=MUT-2411 target=WithholdingSocialSecurityPermitted target_ccc=[2436] -/
theorem refutes_withholding_social_security_permitted
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_WithholdingSocialSecurityPermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2436_socialSecurityAndUnemployment.2.2.2.1] at h1; cases h1
  · rw [h.c2436_socialSecurityAndUnemployment.2.2.2.2.1] at h2; cases h2
  · rw [h.c2436_socialSecurityAndUnemployment.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2412: Direct Aid Only or Clerical Political Structuring -/

/--
@provenance ccc_id=2440 span=0..673 register=R3_DEONTIC
@provenance ccc_id=2442 span=0..587 register=R3_DEONTIC
Treats emergency direct aid as sufficient without structural reform or collapses pastoral
and lay roles in political structuring.
-/
def Mutant_DirectAidOnlyOrClericalPolitics (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.directAidAloneInsufficientForLastingSolution = false ∨
  M.pastorsAvoidDirectPoliticalStructuring = false ∨
  M.pastorRole = M.laityRole

/-- Counterfeit `M_heretic` witness dropping reform duties and merging ecclesial roles. -/
theorem mutant_direct_aid_only_or_clerical_politics_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_DirectAidOnlyOrClericalPolitics M :=
  ⟨{ canonicalSeventhCommandmentModel with
       directAidAloneInsufficientForLastingSolution := false
       pastorsAvoidDirectPoliticalStructuring := false
       pastorRole := .pastoralMoralJudgment
       laityRole := .pastoralMoralJudgment },
   Or.inl rfl⟩

/-- @mutant id=MUT-2412 target=DirectAidOnlyOrClericalPolitics target_ccc=[2440,2442] -/
theorem refutes_direct_aid_only_or_clerical_politics
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_DirectAidOnlyOrClericalPolitics M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2440_aidReform.2.1] at h1; cases h1
  · rw [h.c2442_layVocation.1] at h2; cases h2
  · exact h.ecclesialRoles_distinct h3

/-! ## MUT-2413: Charity Replacing Justice Debt & Theft Disorder Erasure -/

/--
@provenance ccc_id=2408 span=0..437 register=R3_DEONTIC
@provenance ccc_id=2446 span=0..478 register=R3_DEONTIC
@provenance ccc_id=2447 span=0..945 register=R3_DEONTIC
Allows gift-charity to bypass unsatisfied justice debts, denies that almsgiving is a work
of justice, or erases intrinsic disorder from the theft exemplar act.
-/
def Mutant_CharityReplacesJusticeDebt (M : CanonicalSeventhCommandmentModel) : Prop :=
  M.justiceMustBeSatisfiedBeforeGiftCharity = false ∨
  M.almsgivingIsWorkOfJustice = false ∨
  (M.toKernelAct M.theftAct).object.isIntrinsicallyDisordered = false

/-- Counterfeit `M_heretic` witness substituting optional charity for justice debts. -/
theorem mutant_charity_replaces_justice_debt_counterfeit_sat :
    ∃ M : CanonicalSeventhCommandmentModel, Mutant_CharityReplacesJusticeDebt M :=
  ⟨{ canonicalSeventhCommandmentModel with
       justiceMustBeSatisfiedBeforeGiftCharity := false
       almsgivingIsWorkOfJustice := false
       theftAct := .goodAlmsgiving },
   Or.inl rfl⟩

/-- @mutant id=MUT-2413 target=CharityReplacesJusticeDebt target_ccc=[2408,2446,2447] -/
theorem refutes_charity_replaces_justice_debt
    (M : CanonicalSeventhCommandmentModel) (h : CanonicalSeventhCommandmentBody M) :
    ¬ Mutant_CharityReplacesJusticeDebt M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.c2446_debtOfJustice.2.1] at h1; cases h1
  · rw [h.c2447_worksOfMercy.2.2.2] at h2; cases h2
  · rw [h.theftAct_disordered.2] at h3; cases h3

end FormalCCC.Mutants.Pillar3.SeventhCommandment
