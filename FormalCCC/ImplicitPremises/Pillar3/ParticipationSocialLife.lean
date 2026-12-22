import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of unstated civic-teleological, natural-law, scope-specialization,
political-authority, goods-expansion, universal-distribution, and
international-order bridge premises (`IP-2160 .. IP-2166`, reserved block
`2160..2179`) isolated during independent Stage 2 adjudication of Cluster
`P3_11_ParticipationSocialLife` (`CCC 1897..1917 -> 1918..1927`,
`inBriefBlock_55` / `B55`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a
global postulate or hidden assumption), paired with a constructive non-redundancy
countermodel theorem proving that omitting the bridge leaves its summary target
unprovable even when every literal Body hypothesis holds.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.ParticipationSocialLife

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2160 tradition="Civic-Teleology" bridges_ccc=[1898->1919] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1919,body_entails_participation_inBrief] rationale="Body 1898 states that communities require authority for unity and the common good, while summary 1919 characterizes that purpose teleologically as enabling every community to endure and develop." -/
structure IP2160_UnityCommonGoodToEndureDevelopBridge
    (necessaryForUnity : Prop)
    (ensuresCommonGood : Prop)
    (enablesEndureAndDevelop : Prop) : Prop where
  unityAndGoodEnableEnduranceAndDevelopment :
    necessaryForUnity →
    ensuresCommonGood →
    enablesEndureAndDevelop

/-! @implicit_premise id=IP-2161 tradition="NaturalLaw-GaudiumEtSpes" bridges_ccc=[1898,1901->1920] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1920,body_entails_participation_inBrief] rationale="Body 1898 grounds community authority in human nature and Body 1901 situates authority in the order established by God; summary 1920 (GS 74 § 3) draws the explicit inferential link binding both political community and public authority to divine order via human nature." -/
structure IP2161_PublicAuthorityHumanNatureDivineOrderBridge
    (communityAuthorityInHumanNature : Prop)
    (authorityInGodEstablishedOrder : Prop)
    (politicalCommunityAndPublicAuthorityInDivineOrder : Prop) : Prop where
  humanNatureGroundsDivineOrderForPolity :
    communityAuthorityInHumanNature →
    authorityInGodEstablishedOrder →
    politicalCommunityAndPublicAuthorityInDivineOrder

/-! @implicit_premise id=IP-2162 tradition="Scope-Specialization" bridges_ccc=[1903->1921] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1921,body_entails_participation_inBrief] rationale="Body 1903 formulates legitimate authority with respect to the group concerned, whereas summary 1921 phrases the criterion directly for the common good of society; specializing group to society is isolated as an explicit scope bridge." -/
structure IP2162_GroupToSocietyCommonGoodBridge
    (Group : Type)
    (societyRef : Group)
    (commitsToGroupCommonGood : Group → Prop)
    (commitsToSocietyCommonGood : Prop) : Prop where
  groupCriterionAppliesToSociety :
    commitsToGroupCommonGood societyRef →
    commitsToSocietyCommonGood

/-! @implicit_premise id=IP-2163 tradition="NaturalLaw-Constitutional" bridges_ccc=[1902,1907->1923] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1923,body_entails_participation_inBrief] rationale="Body 1902 states moral-order limits for authority generally and Body 1907 addresses conditions for natural freedoms; summary 1923 binds political authority specifically to both moral-order limits and freedom guarantees." -/
structure IP2163_PoliticalAuthorityMoralLimitsFreedomBridge
    (generalAuthorityRejectsDespotism : Prop)
    (generalAuthorityActsWithinMoralOrder : Prop)
    (commonGoodSecuresNaturalFreedoms : Prop)
    (politicalAuthorityBoundedAndGuaranteesFreedom : Prop) : Prop where
  generalLimitsBindPoliticalAuthority :
    generalAuthorityRejectsDespotism →
    generalAuthorityActsWithinMoralOrder →
    commonGoodSecuresNaturalFreedoms →
    politicalAuthorityBoundedAndGuaranteesFreedom

/-! @implicit_premise id=IP-2164 tradition="Catholic-Social-Teaching" bridges_ccc=[1906,1907,1908,1909->1925] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1925,body_entails_participation_inBrief] rationale="Body 1907 states respect for rights and 1908 enumerates human-life essentials; summary 1925 adds active promotion of rights and frames the second element explicitly as prosperity covering both spiritual and temporal goods." -/
structure IP2164_DevelopmentSpiritualAndTemporalBridge
    (respectsFundamentalRights : Prop)
    (requiresGroupWellBeingAndDevelopment : Prop)
    (promotesRightsAndSpiritualTemporalGoods : Prop) : Prop where
  rightsAndDevelopmentCoverSpiritualTemporalProsperity :
    respectsFundamentalRights →
    requiresGroupWellBeingAndDevelopment →
    promotesRightsAndSpiritualTemporalGoods

/-! @implicit_premise id=IP-2165 tradition="Universal-Participation" bridges_ccc=[1913,1916->1926] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1926,body_entails_participation_inBrief] rationale="Body 1913 binds everyone to pursue the common good and 1916 urges care in promoting life-improving institutions; summary 1926 distributes the obligation to create and support such institutions universally to every person." -/
structure IP2165_EveryoneCreatesSupportsInstitutionsBridge
    (Person : Type)
    (mustPromoteCommonGood : Person → Prop)
    (promotesLifeImprovingInstitutions : Prop)
    (shouldCreateAndSupportInstitutions : Person → Prop) : Prop where
  distributeInstitutionalDutyToAll :
    (∀ p : Person, mustPromoteCommonGood p) →
    promotesLifeImprovingInstitutions →
    ∀ p : Person, shouldCreateAndSupportInstitutions p

/-! @implicit_premise id=IP-2166 tradition="International-Common-Good" bridges_ccc=[1910,1911->1927] required_by=[ParticipationSocialLifeInBriefPredicates,body_entails_inBrief1927,body_entails_participation_inBrief] rationale="Body 1911 calls for organizing the community of nations to serve universal human needs; summary 1927 renders that institutional requirement explicitly as an organization of society at the international level." -/
structure IP2166_CommunityOfNationsInternationalLevelBridge
    (callsForCommunityOfNationsOrg : Prop)
    (callsForInternationalLevelSocietyOrg : Prop) : Prop where
  communityOfNationsIsInternationalLevel :
    callsForCommunityOfNationsOrg →
    callsForInternationalLevelSocietyOrg

/-! ### Non-Redundancy Countermodels (`IP-2160 .. IP-2166`) -/

/-- Countermodel proving `IP-2160` is non-redundant relative to Body `1898`. -/
theorem ip2160_non_redundant :
    ∃ (unity good endure : Prop),
      unity ∧ good ∧ ¬ endure ∧
      ¬ IP2160_UnityCommonGoodToEndureDevelopBridge unity good endure := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.unityAndGoodEnableEnduranceAndDevelopment trivial trivial

/-- Countermodel proving `IP-2161` is non-redundant relative to Body `1898, 1901`. -/
theorem ip2161_non_redundant :
    ∃ (nat divOrd polDiv : Prop),
      nat ∧ divOrd ∧ ¬ polDiv ∧
      ¬ IP2161_PublicAuthorityHumanNatureDivineOrderBridge nat divOrd polDiv := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.humanNatureGroundsDivineOrderForPolity trivial trivial

/-- Countermodel proving `IP-2162` is non-redundant relative to Body `1903`. -/
theorem ip2162_non_redundant :
    ∃ (G : Type) (soc : G) (pGrp : G → Prop) (pSoc : Prop),
      pGrp soc ∧ ¬ pSoc ∧
      ¬ IP2162_GroupToSocietyCommonGoodBridge G soc pGrp pSoc := by
  refine ⟨Bool, true, fun _ => True, False, trivial, id, ?_⟩
  intro h
  exact h.groupCriterionAppliesToSociety trivial

/-- Countermodel proving `IP-2163` is non-redundant relative to Body `1902, 1907`. -/
theorem ip2163_non_redundant :
    ∃ (noDesp moral free polBound : Prop),
      noDesp ∧ moral ∧ free ∧ ¬ polBound ∧
      ¬ IP2163_PoliticalAuthorityMoralLimitsFreedomBridge noDesp moral free polBound := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.generalLimitsBindPoliticalAuthority trivial trivial trivial

/-- Countermodel proving `IP-2164` is non-redundant relative to Body `1906..1909`. -/
theorem ip2164_non_redundant :
    ∃ (resp dev spTemp : Prop),
      resp ∧ dev ∧ ¬ spTemp ∧
      ¬ IP2164_DevelopmentSpiritualAndTemporalBridge resp dev spTemp := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.rightsAndDevelopmentCoverSpiritualTemporalProsperity trivial trivial

/-- Countermodel proving `IP-2165` is non-redundant relative to Body `1913, 1916`. -/
theorem ip2165_non_redundant :
    ∃ (P : Type) (pCG : P → Prop) (pInst : Prop) (pCreate : P → Prop),
      (∀ p : P, pCG p) ∧ pInst ∧ ¬ (∀ p : P, pCreate p) ∧
      ¬ IP2165_EveryoneCreatesSupportsInstitutionsBridge P pCG pInst pCreate := by
  refine ⟨Bool, fun _ => True, True, fun _ => False, fun _ => trivial, trivial, ?_, ?_⟩
  · intro hall
    exact hall true
  · intro h
    exact h.distributeInstitutionalDutyToAll (fun _ => trivial) trivial true

/-- Countermodel proving `IP-2166` is non-redundant relative to Body `1910, 1911`. -/
theorem ip2166_non_redundant :
    ∃ (nations intl : Prop),
      nations ∧ ¬ intl ∧
      ¬ IP2166_CommunityOfNationsInternationalLevelBridge nations intl := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.communityOfNationsIsInternationalLevel trivial

end FormalCCC.ImplicitPremises.Pillar3.ParticipationSocialLife
