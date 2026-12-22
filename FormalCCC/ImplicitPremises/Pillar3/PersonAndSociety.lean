import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of unstated scope-generalization, semantic-equivalence, subsidiarity,
virtue-teleology, charity-reform, and Magisterial bridge premises
(`IP-2140 .. IP-2146`, reserved block `2140..2159`) isolated during dual-blind
adjudication of Cluster `P3_10_PersonAndSociety` (`CCC 1877..1889 -> 1890..1896`,
`inBriefBlock_54` / `B54`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a
global postulate or hidden assumption), paired with a constructive non-redundancy
countermodel theorem proving that omitting the bridge leaves its summary target
unprovable even when every literal Body hypothesis holds.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.PersonAndSociety

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2140 tradition="Institutional-Ontology" bridges_ccc=[1881->1892] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1892,body_entails_personAndSociety_inBrief] rationale="Body 1881 states the personalist foundation for social institutions, whereas summary 1892 (citing GS 25 § 1) generalizes the domain to every social organization; projecting arbitrary organizations into institutions requires an explicit domain-inclusion bridge." -/
structure IP2140_OrganizationsAsInstitutionsBridge
    (Organization Institution : Type)
    (asInstitution : Organization → Institution)
    (personalistFoundation : Institution → Prop)
    (personalistInOrganization : Organization → Prop) : Prop where
  organizationInheritsPersonalistFoundation :
    (∀ i : Institution, personalistFoundation i) →
    ∀ o : Organization, personalistInOrganization o

/-! @implicit_premise id=IP-2141 tradition="Conceptual-Equivalence" bridges_ccc=[1881->1892] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1892,body_entails_personAndSociety_inBrief] rationale="Body 1881 describes the human person as the end of social institutions, while summary 1892 renders the third term as object of every social organization; identifying normative end-goal with institutional object is isolated as an explicit semantic bridge." -/
structure IP2141_EndEncompassesObjectBridge
    (personIsEndOfInstitution : Prop)
    (personIsObjectOfOrganization : Prop) : Prop where
  endEntailsObject :
    personIsEndOfInstitution →
    personIsObjectOfOrganization

/-! @implicit_premise id=IP-2142 tradition="Social-Ethics" bridges_ccc=[1882->1893] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1893,body_entails_personAndSociety_inBrief] rationale="Body 1882 mandates encouraging the creation of voluntary associations to foster broader civic life, whereas summary 1893 directly prescribes encouraging widespread participation in such associations and institutions." -/
structure IP2142_AssociationCreationToParticipationBridge
    (encouragesCreationOfVoluntaryAssociations : Prop)
    (voluntaryAssociationsAreFree : Prop)
    (widespreadParticipationEncouraged : Prop) : Prop where
  encouragingCreationEntailsParticipation :
    encouragesCreationOfVoluntaryAssociations →
    voluntaryAssociationsAreFree →
    widespreadParticipationEncouraged

/-! @implicit_premise id=IP-2143 tradition="Catholic-Social-Teaching" bridges_ccc=[1883,1885->1894] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1894,body_entails_personAndSociety_inBrief] rationale="Body 1883 forbids higher-order communities from usurping lower-order functions and 1885 limits state intervention; summary 1894 explicitly forbids either the state or any larger society from substituting for both individuals and intermediary bodies." -/
structure IP2143_SubsidiarityNoSubstitutionBridge
    (stateNoUsurpLowerCommunity : Prop)
    (stateLimitsIntervention : Prop)
    (stateNoSubstituteIndividual : Prop)
    (stateNoSubstituteIntermediary : Prop)
    (largerSocietyNoSubstituteIntermediary : Prop) : Prop where
  lowerCommunityExtendsToNoSubstitution :
    stateNoUsurpLowerCommunity →
    stateLimitsIntervention →
    stateNoSubstituteIndividual ∧
    stateNoSubstituteIntermediary ∧
    largerSocietyNoSubstituteIntermediary

/-! @implicit_premise id=IP-2144 tradition="Aristotelian-Thomistic" bridges_ccc=[1886,1888->1895] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1895,body_entails_personAndSociety_inBrief] rationale="Body 1886 places spiritual goods above physical instincts and 1888 orders reformed institutions to advance the good rather than hinder it; summary 1895 translates this into actively promoting and not obstructing the exercise of virtue." -/
structure IP2144_SpiritualGoodPromotesVirtueBridge
    (materialSubordinatedToSpiritual : Prop)
    (institutionsAdvanceGoodNotHinder : Prop)
    (promotesExerciseOfVirtue : Prop)
    (obstructsExerciseOfVirtue : Prop) : Prop where
  orderedGoodCultivatesVirtueWithoutObstruction :
    materialSubordinatedToSpiritual →
    institutionsAdvanceGoodNotHinder →
    promotesExerciseOfVirtue ∧ ¬ obstructsExerciseOfVirtue

/-! @implicit_premise id=IP-2145 tradition="Magisterial-Social-Doctrine" bridges_ccc=[1888,1889->1896] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1896,body_entails_personAndSociety_inBrief] rationale="Summary 1896 introduces the Centesimus Annus 3, 5 thesis that no solution to the social question exists apart from the Gospel; Bodies 1888 and 1889 establish conversion, grace, and charity enabling justice without stating that explicit exclusivity thesis." -/
structure IP2145_GospelUniqueSocialSolutionBridge
    (charityAloneEnablesJustice : Prop)
    (graceGratuitouslyGiven : Prop)
    (withoutGraceCannotDiscernNarrowPath : Prop)
    (noSocialSolutionApartFromGospel : Prop) : Prop where
  graceAndCharityGroundGospelExclusivity :
    charityAloneEnablesJustice →
    graceGratuitouslyGiven →
    withoutGraceCannotDiscernNarrowPath →
    noSocialSolutionApartFromGospel

/-! @implicit_premise id=IP-2146 tradition="Moral-Theology" bridges_ccc=[1888,1889->1896] required_by=[PersonAndSocietyInBriefPredicates,body_entails_inBrief1896,body_entails_personAndSociety_inBrief] rationale="Body 1888 obliges institutional remediation and 1889 teaches that charity requires practicing justice; summary 1896 combines these into the active claim that charity itself urges just reforms." -/
structure IP2146_CharityUrgesJustReformsBridge
    (institutionalRemedyObligatory : Prop)
    (charityRequiresPracticeOfJustice : Prop)
    (charityUrgesJustReforms : Prop) : Prop where
  justiceRequirementAndRemedyYieldUrging :
    institutionalRemedyObligatory →
    charityRequiresPracticeOfJustice →
    charityUrgesJustReforms

/-! ### Non-Redundancy Countermodels (`IP-2140 .. IP-2146`) -/

/-- Countermodel proving `IP-2140` is non-redundant relative to Body `1881`. -/
theorem ip2140_non_redundant :
    ∃ (Org Inst : Type) (f : Org → Inst) (pInst : Inst → Prop) (pOrg : Org → Prop),
      (∀ i : Inst, pInst i) ∧
      ¬ (∀ o : Org, pOrg o) ∧
      ¬ IP2140_OrganizationsAsInstitutionsBridge Org Inst f pInst pOrg := by
  refine ⟨Bool, Bool, id, fun _ => True, fun _ => False, fun _ => trivial, ?_, ?_⟩
  · intro hall
    exact hall true
  · intro hbr
    exact hbr.organizationInheritsPersonalistFoundation (fun _ => trivial) true

/-- Countermodel proving `IP-2141` is non-redundant relative to Body `1881`. -/
theorem ip2141_non_redundant :
    ∃ (isEnd isObj : Prop),
      isEnd ∧ ¬ isObj ∧
      ¬ IP2141_EndEncompassesObjectBridge isEnd isObj := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.endEntailsObject trivial

/-- Countermodel proving `IP-2142` is non-redundant relative to Body `1882`. -/
theorem ip2142_non_redundant :
    ∃ (create free part : Prop),
      create ∧ free ∧ ¬ part ∧
      ¬ IP2142_AssociationCreationToParticipationBridge create free part := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.encouragingCreationEntailsParticipation trivial trivial

/-- Countermodel proving `IP-2143` is non-redundant relative to Body `1883, 1885`. -/
theorem ip2143_non_redundant :
    ∃ (noUsurp limits noSubInd noSubInt noSubLarge : Prop),
      noUsurp ∧ limits ∧ ¬ (noSubInd ∧ noSubInt ∧ noSubLarge) ∧
      ¬ IP2143_SubsidiarityNoSubstitutionBridge
          noUsurp limits noSubInd noSubInt noSubLarge := by
  refine ⟨True, True, False, True, True, trivial, trivial, (fun h => h.1), ?_⟩
  intro h
  exact (h.lowerCommunityExtendsToNoSubstitution trivial trivial).1

/-- Countermodel proving `IP-2144` is non-redundant relative to Body `1886, 1888`. -/
theorem ip2144_non_redundant :
    ∃ (subord adv prom obstr : Prop),
      subord ∧ adv ∧ ¬ (prom ∧ ¬ obstr) ∧
      ¬ IP2144_SpiritualGoodPromotesVirtueBridge subord adv prom obstr := by
  refine ⟨True, True, False, True, trivial, trivial, (fun h => h.1), ?_⟩
  intro h
  exact (h.orderedGoodCultivatesVirtueWithoutObstruction trivial trivial).1

/-- Countermodel proving `IP-2145` is non-redundant relative to Body `1888, 1889`. -/
theorem ip2145_non_redundant :
    ∃ (charEnab graceGrat noDisc gospel : Prop),
      charEnab ∧ graceGrat ∧ noDisc ∧ ¬ gospel ∧
      ¬ IP2145_GospelUniqueSocialSolutionBridge charEnab graceGrat noDisc gospel := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.graceAndCharityGroundGospelExclusivity trivial trivial trivial

/-- Countermodel proving `IP-2146` is non-redundant relative to Body `1888, 1889`. -/
theorem ip2146_non_redundant :
    ∃ (rem charJust urges : Prop),
      rem ∧ charJust ∧ ¬ urges ∧
      ¬ IP2146_CharityUrgesJustReformsBridge rem charJust urges := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.justiceRequirementAndRemedyYieldUrging trivial trivial

end FormalCCC.ImplicitPremises.Pillar3.PersonAndSociety
