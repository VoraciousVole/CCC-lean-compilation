import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.ParticipationSocialLife
import FormalCCC.ImplicitPremises.Pillar3.ParticipationSocialLife

/-!
Adjudicated canonical formalization of Cluster `P3_11_ParticipationSocialLife`
(`CCC 1897..1927`, Tier 2 single-track independent audit, `inBriefBlock_55` / `B55`):
- Independently audits `FormalCCC.BlindA.Pillar3.ParticipationSocialLife` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.Deontic`, and `FormalCCC.Kernel.MoralLawExt`.
- Covers all `31 / 31` paragraphs (`1897..1917` body + `1918..1927` *In Brief*;
  `0 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `31 R3_DEONTIC`, `0 R4_PASTORAL`).
- Notes `CCC 1900` carries primary register `R3_DEONTIC` with secondary
  `R4_PASTORAL` (quoting Pope St. Clement's ancient civic intercession) and
  captures its four petitions deontically without mislabeling its register.
- Key independent adjudications (`DIV-P3-1101 .. DIV-P3-1106`):
  1. Separates unconstrained `CanonicalParticipationSocialLifeModel : Type 1`
     from frozen `CanonicalParticipationSocialLifeBody : Prop` for upfront
     counterfeit-satisfiability in Stage 3 mutants.
  2. Replaces `BlindA`'s always-`true` `LegitimateExercise1903.isCanonical`
     stub with explicit substantive constraints in `CanonicalParticipationSocialLifeBody`.
  3. Promotes all seven `B55` bridge premises (which `BlindA` left as dummy
     `Prop`-returning fields in `BridgePremisesB55`) to cataloged
     `IP-2160 .. IP-2166` structures in
     `FormalCCC.ImplicitPremises.Pillar3.ParticipationSocialLife` with
     constructive non-redundancy countermodels.
  4. Verifies all `31` `secondaryRegisters` entries and all `17` non-empty
     `marginCrossRefs` lists against `FormalCCC/Structure/Pillar3.lean`.
  5. Exposes `Ω₀`-compatible singleton fields (`socialJusticePrinciples`,
     `lawHierarchy`, `freedom`, `conscience`, `creator`, `creature`,
     `humanNature`, `Person`, `Act`, `toKernelAct`) for `= rfl` Stage 3
     instantiation and proves lossless projection into `BlindA`.
-/

namespace FormalCCC.Adjudicated.Pillar3.ParticipationSocialLife

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.ParticipationSocialLife

/-! ## Section 0: Re-Exported Unified Taxonomies (`BlindA`) -/

abbrev GovernanceRegimeKind :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.GovernanceRegimeKind
abbrev HumanLawQuality :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.HumanLawQuality
abbrev CivicPrayerPetition :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CivicPrayerPetition
abbrev CommonGoodPillar :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CommonGoodPillar
abbrev NaturalFreedomKind :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.NaturalFreedomKind
abbrev EssentialLifeGood :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.EssentialLifeGood
abbrev GlobalAidDomain :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.GlobalAidDomain
abbrev SocialOrderFoundation :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.SocialOrderFoundation
abbrev ParticipationSphere :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ParticipationSphere
abbrev CivicComplianceMode :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CivicComplianceMode
abbrev CivicFormationChannel :=
  FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CivicFormationChannel

/-! ## Section 1: Structural Alignment & Block `B55` Metadata Verification -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Verified cluster descriptor for `P3_11_ParticipationSocialLife` (`CCC 1897..1927`).
-/
def adjClusterRef_P3_11 : ClusterRef :=
  { clusterId := "P3_11_ParticipationSocialLife"
    pillar := 3
    startId := 1897
    endId := 1927
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Ordered slice of all `31` structural nodes (`CCC 1897..1927`) from `p3Chunk04[6..36]`.
-/
def adjParticipationNodes : List ParagraphNode :=
  (p3Chunk04.drop 6).take 31

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
@provenance ccc_id=1899 span=0..327 register=R3_DEONTIC
@provenance ccc_id=1900 span=0..763 register=R3_DEONTIC
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1914 span=0..258 register=R3_DEONTIC
@provenance ccc_id=1915 span=0..318 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1919 span=0..72 register=R3_DEONTIC
@provenance ccc_id=1920 span=0..141 register=R3_DEONTIC
@provenance ccc_id=1921 span=0..141 register=R3_DEONTIC
@provenance ccc_id=1922 span=0..104 register=R3_DEONTIC
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
@provenance ccc_id=1924 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Full structural verification of `inBriefBlock_55` (`B55`), exact `31`-node IDs,
primary register counts (`0 R1, 0 R2, 31 R3, 0 R4`), all `31` `secondaryRegisters`,
and all `17` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B55_aligned :
    adjClusterRef_P3_11.isValid = true ∧
    inBriefBlock_55.blockId = "B55" ∧
    inBriefBlock_55.pillar = 3 ∧
    blockValid inBriefBlock_55 = true ∧
    inBriefBlock_55.isCrossArticle = false ∧
    inBriefBlock_55.bodyIds = List.range' 1897 21 ∧
    inBriefBlock_55.inBriefIds = List.range' 1918 10 ∧
    adjParticipationNodes.length = 31 ∧
    adjParticipationNodes.map (·.cccId) = List.range' 1897 31 ∧
    adjParticipationNodes.all nodeValid = true ∧
    adjParticipationNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjParticipationNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjParticipationNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 31 ∧
    adjParticipationNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (p3Chunk04[6]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[7]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[8]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[9]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk04[10]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[11]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[12]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[13]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[14]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[15]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[16]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[17]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[18]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[19]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[20]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[21]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[22]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[23]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[24]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[25]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[26]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk04[27]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[28]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[29]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[30]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[31]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[32]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[33]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[34]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[35]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk04[36]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk04[6]'(by decide)).marginCrossRefs = [2234] ∧
    (p3Chunk04[8]'(by decide)).marginCrossRefs = [2235] ∧
    (p3Chunk04[9]'(by decide)).marginCrossRefs = [2238, 2240] ∧
    (p3Chunk04[10]'(by decide)).marginCrossRefs = [2242] ∧
    (p3Chunk04[11]'(by decide)).marginCrossRefs = [1930, 1951] ∧
    (p3Chunk04[12]'(by decide)).marginCrossRefs = [2242] ∧
    (p3Chunk04[14]'(by decide)).marginCrossRefs = [1881, 801] ∧
    (p3Chunk04[16]'(by decide)).marginCrossRefs = [1929, 2106] ∧
    (p3Chunk04[17]'(by decide)).marginCrossRefs = [2441] ∧
    (p3Chunk04[18]'(by decide)).marginCrossRefs = [2304, 2310] ∧
    (p3Chunk04[19]'(by decide)).marginCrossRefs = [2244] ∧
    (p3Chunk04[20]'(by decide)).marginCrossRefs = [2438] ∧
    (p3Chunk04[21]'(by decide)).marginCrossRefs = [1881] ∧
    (p3Chunk04[23]'(by decide)).marginCrossRefs = [1734] ∧
    (p3Chunk04[24]'(by decide)).marginCrossRefs = [2239] ∧
    (p3Chunk04[25]'(by decide)).marginCrossRefs = [1888, 2409] ∧
    (p3Chunk04[26]'(by decide)).marginCrossRefs = [1818] := by
  repeat (first | apply And.intro | decide)

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Unconstrained canonical carrier model for `P3_11_ParticipationSocialLife`.
Contains NO doctrinal proof obligations so Stage 3 mutant refutations can
instantiate explicit counterfeit `M_heretic` models without
`CanonicalParticipationSocialLifeBody`. Shared singletons and carriers
align with `Ω₀` by `= rfl`.
-/
structure CanonicalParticipationSocialLifeModel : Type 1 where
  -- Shared `Ω₀` singletons
  socialJusticePrinciples : SocialJusticePrinciples
  lawHierarchy : LawHierarchy
  freedom : HumanFreedom
  conscience : ConscienceJudgment
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  -- Shared `Ω₀` carriers & person predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personMustPromoteCommonGood : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Domain carriers for Authority & Rule of Law
  Holder : Type
  primaryHolder : Holder
  secondaryHolder : Holder
  Community : Type
  societyRef : Community
  Measure : Type
  PowerBranch : Type
  branchA : PowerBranch
  branchB : PowerBranch
  -- 1897: Authority definition & necessity
  requiresLegitimateAuthorityForOrder : Bool
  requiresLegitimateAuthorityForProsperity : Bool
  preservesInstitutions : Holder → Bool
  caresForGoodOfAll : Holder → Bool
  canEnactLaws : Holder → Bool
  canIssueDirectives : Holder → Bool
  expectsObedience : Holder → Person → Bool
  -- 1898: Community authority grounded in human nature
  everyCommunityNeedsAuthority : Community → Prop
  groundedInHumanNature : Bool
  necessaryForStateUnity : Bool
  roleEnsuresCommonGood : Bool
  -- 1899: Divine origin of authority
  derivesFromGod : Bool
  institutedByGod : Bool
  subjectionRequiredForMoralOrder : Bool
  resistingLegitimateOrdinanceIncursJudgment : Bool
  -- 1900: Duty of obedience & Pope St. Clement's civic intercession
  owesDueHonor : Bool
  owesRespectToOfficeholders : Bool
  owesMeritedGratitudeAndGoodwill : Bool
  prayerPetitions : List CivicPrayerPetition
  -- 1901: Political regimes
  citizensFreelyChooseRegimeAndRulers : Bool
  servesLegitimateGood : GovernanceRegimeKind → Bool
  respectsNaturalLaw : GovernanceRegimeKind → Bool
  respectsPublicOrder : GovernanceRegimeKind → Bool
  respectsFundamentalRights : GovernanceRegimeKind → Bool
  regimeMorallyAcceptable : GovernanceRegimeKind → Prop
  canAchieveCommonGood : GovernanceRegimeKind → Prop
  authorityInGodEstablishedOrder : Bool
  -- 1902: Moral limit & just law
  selfDerivesMoralLegitimacy : Bool
  despoticActionPermitted : Bool
  actsAsMoralForceOfFreedomAndResponsibility : Bool
  classifyHumanLaw : Bool → HumanLawQuality
  participatesInEternalLaw : Bool
  -- 1903: Legitimate exercise of authority
  seeksCommonGoodOfGroup : Measure → Community → Bool
  usesMorallyLicitMeans : Measure → Bool
  contraryToMoralOrder : Measure → Bool
  isLegitimateExercise : Measure → Community → Prop
  bindsInConscience : Measure → Bool
  resultsInAbuse : Measure → Prop
  -- 1904: Rule of law balance of powers
  balancedByOtherPowers : PowerBranch → Bool
  boundedSphereOfResponsibility : PowerBranch → Bool
  lawIsSovereign : Bool
  arbitraryWillSovereign : Bool
  -- 1905: Individual & common good
  individualGoodLinkedToCommonGood : Bool
  commonGoodDefinedRelativeToPerson : Bool
  isolatedRetreatPermitted : Bool
  callsForJointPursuit : Bool
  -- 1906: Common good definition & three pillars
  socialConditionsForFulfillment : Bool
  coversBothGroupsAndIndividuals : Bool
  concernsLifeOfAll : Bool
  callsForPrudenceFromEach : Bool
  callsForGreaterPrudenceFromAuthority : Bool
  essentialElements : List CommonGoodPillar
  -- 1907: Respect for the person
  presupposesRespectForPerson : Bool
  authoritiesRespectFundamentalRights : Bool
  permitsVocationFulfillment : Bool
  protectedFreedoms : List NaturalFreedomKind
  guaranteesConditionsForNaturalFreedoms : Bool
  -- 1908: Social development & essentials
  requiresGroupWellBeingAndDevelopment : Bool
  developmentEpitomeOfSocialDuties : Bool
  authorityArbitratesParticularInterests : Bool
  accessibleGoods : List EssentialLifeGood
  -- 1909: Peace & legitimate defense
  requiresJustOrderStabilityAndSecurity : Bool
  securityViaMorallyAcceptableMeans : Bool
  groundsPersonalDefenseRight : Bool
  groundsCollectiveDefenseRight : Bool
  defenseDoubleEffect : DoubleEffectBoundary
  -- 1910: Political community role
  eachCommunityPossessesCommonGood : Bool
  mostCompleteInPoliticalCommunity : Bool
  stateDefendsAndPromotesCivilSocietyGood : Bool
  protectsCitizens : Bool
  protectsIntermediateBodies : Bool
  -- 1911: Universal common good
  globalInterdependenceIncreasing : Bool
  humanFamilyUnitedWithEqualDignity : Bool
  impliesUniversalCommonGood : Bool → Bool → Bool
  callsForCommunityOfNationsOrganization : Bool
  addressedDomains : List GlobalAidDomain
  -- 1912: Personalist orientation
  orientedTowardProgressOfPersons : Bool
  thingsSubordinateToPersons : Bool
  personsSubordinateToThings : Bool
  socialOrderFoundations : List SocialOrderFoundation
  -- 1913: Participation duty
  voluntaryGenerousEngagement : Bool
  mustPromoteCommonGoodByRole : Person → Bool
  inherentInPersonalDignity : Bool
  -- 1914: Personal responsibility spheres
  firstViaPersonalResponsibility : Bool
  initialSpheres : List ParticipationSphere
  servesOthersAndSociety : Bool
  -- 1915: Active public participation
  activePublicRoleAsFarAsPossible : Bool
  variesByCountryAndCulture : Bool
  commendsBroadFreeParticipationSystems : Bool
  requiresGenuineFreedomClimate : Bool
  -- 1916: Conversion & anti-fraud
  requiresRenewedConversion : Bool
  compatibleWithJustice : CivicComplianceMode → Bool
  condemnsFraudAndEvasion : Bool
  promotesLifeImprovingInstitutions : Bool
  -- 1917: Confidence & education
  authorityStrengthensConfidenceValues : Bool
  encouragesServiceOfOthers : Bool
  formationChannels : List CivicFormationChannel
  -- Unsmoothed *In Brief* `B55` extension predicates (NOT locked in Body!)
  authorityEnablesEndureAndDevelop : Prop
  politicalCommunityAndPublicAuthorityInDivineOrder : Prop
  legitimateForCommonGoodOfSociety : Measure → Prop
  politicalAuthorityBoundedAndGuaranteesFreedom : Prop
  promotesRightsAndSpiritualTemporalGoods : Prop
  shouldCreateAndSupportInstitutions : Person → Prop
  callsForInternationalLevelSocietyOrg : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 1897..1917`) -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Frozen doctrinal body constraints covering every literal claim in
`CCC 1897..1917`, fixing `BlindA`'s always-`true`
`LegitimateExercise1903.isCanonical` gap by enforcing all substantive `1903`
biconditionals and consequences. Deliberately leaves all seven *In Brief*
`B55` extension predicates unconstrained so `IP-2160 .. IP-2166` remain
non-redundant.
-/
structure CanonicalParticipationSocialLifeBody
    (M : CanonicalParticipationSocialLifeModel) : Prop where
  -- Kernel & singleton coherence
  socialJusticeCanonical : M.socialJusticePrinciples.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  humanNatureCreatureMatch : M.humanNature.creatureProfile = M.creature
  creatorInfinite : M.creator.isInfinite = true
  creatureFinite : M.creature.isFinite = true
  defenseSyncedWithKernel :
    M.defenseDoubleEffect = M.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect
  -- Non-degenerate carriers
  distinctHolders : M.primaryHolder ≠ M.secondaryHolder
  distinctBranches : M.branchA ≠ M.branchB
  distinctPersons : M.firstPerson ≠ M.secondPerson
  -- 1897: Authority definition
  h1897_authority :
    M.requiresLegitimateAuthorityForOrder = true ∧
    M.requiresLegitimateAuthorityForProsperity = true ∧
    M.preservesInstitutions M.primaryHolder = true ∧
    M.caresForGoodOfAll M.primaryHolder = true ∧
    M.canEnactLaws M.primaryHolder = true ∧
    M.canIssueDirectives M.primaryHolder = true
  -- 1898: Community authority
  h1898_community :
    (∀ c : M.Community, M.everyCommunityNeedsAuthority c) ∧
    M.groundedInHumanNature = true ∧
    M.necessaryForStateUnity = true ∧
    M.roleEnsuresCommonGood = true
  -- 1899: Divine origin
  h1899_divineOrigin :
    M.derivesFromGod = true ∧
    M.institutedByGod = true ∧
    M.subjectionRequiredForMoralOrder = true ∧
    M.resistingLegitimateOrdinanceIncursJudgment = true
  -- 1900: Obedience & ancient prayer petitions
  h1900_obedience :
    M.owesDueHonor = true ∧
    M.owesRespectToOfficeholders = true ∧
    M.owesMeritedGratitudeAndGoodwill = true ∧
    .healthAndStability ∈ M.prayerPetitions ∧
    .peaceAndConcord ∈ M.prayerPetitions ∧
    .blamelessExercise ∈ M.prayerPetitions ∧
    .pleasingCounsel ∈ M.prayerPetitions
  -- 1901: Political regimes
  h1901_regimes :
    M.citizensFreelyChooseRegimeAndRulers = true ∧
    (∀ r : GovernanceRegimeKind,
      M.regimeMorallyAcceptable r ↔ M.servesLegitimateGood r = true) ∧
    (∀ r : GovernanceRegimeKind,
      (M.respectsNaturalLaw r = false ∨
       M.respectsPublicOrder r = false ∨
       M.respectsFundamentalRights r = false) →
      ¬ M.canAchieveCommonGood r) ∧
    M.authorityInGodEstablishedOrder = true
  -- 1902: Moral limit & just law
  h1902_moralLimit :
    M.selfDerivesMoralLegitimacy = false ∧
    M.despoticActionPermitted = false ∧
    M.actsAsMoralForceOfFreedomAndResponsibility = true ∧
    M.classifyHumanLaw true = .genuineJustLaw ∧
    M.classifyHumanLaw false = .unjustViolentEdict ∧
    M.participatesInEternalLaw = true
  -- 1903: Legitimate exercise (replaces BlindA's always-true stub!)
  h1903_legitimacy :
    (∀ (x : M.Measure) (g : M.Community),
      M.isLegitimateExercise x g ↔
        M.seeksCommonGoodOfGroup x g = true ∧ M.usesMorallyLicitMeans x = true) ∧
    (∀ x : M.Measure, M.contraryToMoralOrder x = true → M.bindsInConscience x = false) ∧
    (∀ x : M.Measure, M.contraryToMoralOrder x = true → M.resultsInAbuse x) ∧
    (∀ x : M.Measure, M.contraryToMoralOrder x = true → M.usesMorallyLicitMeans x = false)
  -- 1904: Rule of law
  h1904_ruleOfLaw :
    M.balancedByOtherPowers M.branchA = true ∧
    M.balancedByOtherPowers M.branchB = true ∧
    M.boundedSphereOfResponsibility M.branchA = true ∧
    M.boundedSphereOfResponsibility M.branchB = true ∧
    M.lawIsSovereign = true ∧
    M.arbitraryWillSovereign = false
  -- 1905: Individual & common good
  h1905_individual :
    M.individualGoodLinkedToCommonGood = true ∧
    M.commonGoodDefinedRelativeToPerson = true ∧
    M.isolatedRetreatPermitted = false ∧
    M.callsForJointPursuit = true
  -- 1906: Common good definition
  h1906_commonGood :
    M.socialConditionsForFulfillment = true ∧
    M.coversBothGroupsAndIndividuals = true ∧
    M.concernsLifeOfAll = true ∧
    M.callsForPrudenceFromEach = true ∧
    M.callsForGreaterPrudenceFromAuthority = true ∧
    .respectForPerson ∈ M.essentialElements ∧
    .socialDevelopment ∈ M.essentialElements ∧
    .peaceAndJustSecurity ∈ M.essentialElements ∧
    M.essentialElements.length = 3
  -- 1907: Respect for the person
  h1907_respect :
    M.presupposesRespectForPerson = true ∧
    M.authoritiesRespectFundamentalRights = true ∧
    M.permitsVocationFulfillment = true ∧
    .soundConscienceAction ∈ M.protectedFreedoms ∧
    .personalPrivacy ∈ M.protectedFreedoms ∧
    .rightfulReligiousLiberty ∈ M.protectedFreedoms ∧
    M.guaranteesConditionsForNaturalFreedoms = true
  -- 1908: Social development
  h1908_development :
    M.requiresGroupWellBeingAndDevelopment = true ∧
    M.developmentEpitomeOfSocialDuties = true ∧
    M.authorityArbitratesParticularInterests = true ∧
    .food ∈ M.accessibleGoods ∧
    .clothing ∈ M.accessibleGoods ∧
    .health ∈ M.accessibleGoods ∧
    .work ∈ M.accessibleGoods ∧
    .educationAndCulture ∈ M.accessibleGoods ∧
    .suitableInformation ∈ M.accessibleGoods ∧
    .familyFoundation ∈ M.accessibleGoods
  -- 1909: Peace & legitimate defense
  h1909_peace :
    M.requiresJustOrderStabilityAndSecurity = true ∧
    M.securityViaMorallyAcceptableMeans = true ∧
    M.groundsPersonalDefenseRight = true ∧
    M.groundsCollectiveDefenseRight = true ∧
    M.defenseDoubleEffect.isAdmissible = true
  -- 1910: Political community role
  h1910_politicalRole :
    M.eachCommunityPossessesCommonGood = true ∧
    M.mostCompleteInPoliticalCommunity = true ∧
    M.stateDefendsAndPromotesCivilSocietyGood = true ∧
    M.protectsCitizens = true ∧
    M.protectsIntermediateBodies = true
  -- 1911: Universal common good
  h1911_universal :
    M.globalInterdependenceIncreasing = true ∧
    M.humanFamilyUnitedWithEqualDignity = true ∧
    M.impliesUniversalCommonGood M.globalInterdependenceIncreasing
      M.humanFamilyUnitedWithEqualDignity = true ∧
    M.callsForCommunityOfNationsOrganization = true ∧
    .nutrition ∈ M.addressedDomains ∧
    .hygiene ∈ M.addressedDomains ∧
    .schooling ∈ M.addressedDomains ∧
    .refugeeRelief ∈ M.addressedDomains ∧
    .migrantFamilySupport ∈ M.addressedDomains
  -- 1912: Personalist orientation
  h1912_personalist :
    M.orientedTowardProgressOfPersons = true ∧
    M.thingsSubordinateToPersons = true ∧
    M.personsSubordinateToThings = false ∧
    .truth ∈ M.socialOrderFoundations ∧
    .justice ∈ M.socialOrderFoundations ∧
    .love ∈ M.socialOrderFoundations
  -- 1913: Participation duty
  h1913_participation :
    M.voluntaryGenerousEngagement = true ∧
    (∀ p : M.Person, M.mustPromoteCommonGoodByRole p = true) ∧
    (∀ p : M.Person, M.personMustPromoteCommonGood p) ∧
    M.inherentInPersonalDignity = true
  -- 1914: Personal responsibility spheres
  h1914_spheres :
    M.firstViaPersonalResponsibility = true ∧
    .familyEducation ∈ M.initialSpheres ∧
    .conscientiousWork ∈ M.initialSpheres ∧
    M.servesOthersAndSociety = true
  -- 1915: Active public participation
  h1915_public :
    M.activePublicRoleAsFarAsPossible = true ∧
    M.variesByCountryAndCulture = true ∧
    M.commendsBroadFreeParticipationSystems = true ∧
    M.requiresGenuineFreedomClimate = true
  -- 1916: Conversion & anti-fraud
  h1916_antiFraud :
    M.requiresRenewedConversion = true ∧
    M.compatibleWithJustice .lawfulContribution = true ∧
    M.compatibleWithJustice .fraudAndEvasion = false ∧
    M.condemnsFraudAndEvasion = true ∧
    M.promotesLifeImprovingInstitutions = true
  -- 1917: Confidence & education
  h1917_education :
    M.authorityStrengthensConfidenceValues = true ∧
    M.encouragesServiceOfOthers = true ∧
    .education ∈ M.formationChannels ∧
    .culture ∈ M.formationChannels ∧
    .reasonsForHope ∈ M.formationChannels

/-! ## Section 4: Frozen *In Brief* `B55` Predicates (`CCC 1918..1927`) -/

/-- @provenance ccc_id=1918 span=0..113 register=R3_DEONTIC -/
structure InBrief1918 (M : CanonicalParticipationSocialLifeModel) : Prop where
  derivesFromGod : M.derivesFromGod = true
  institutedByGod : M.institutedByGod = true

/-- @provenance ccc_id=1919 span=0..72 register=R3_DEONTIC -/
structure InBrief1919_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  everyCommunityNeeds : ∀ c : M.Community, M.everyCommunityNeedsAuthority c
  ensuresCommonGood : M.roleEnsuresCommonGood = true
  necessaryForUnity : M.necessaryForStateUnity = true

/-- @provenance ccc_id=1919 span=0..72 register=R3_DEONTIC -/
structure InBrief1919_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1919_Core M where
  enablesEndureAndDevelop : M.authorityEnablesEndureAndDevelop

/-- @provenance ccc_id=1920 span=0..141 register=R3_DEONTIC -/
structure InBrief1920_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  groundedInNature : M.groundedInHumanNature = true
  inDivineOrder : M.authorityInGodEstablishedOrder = true

/-- @provenance ccc_id=1920 span=0..141 register=R3_DEONTIC -/
structure InBrief1920_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1920_Core M where
  polityAndPublicAuthorityInDivineOrder : M.politicalCommunityAndPublicAuthorityInDivineOrder

/-- @provenance ccc_id=1921 span=0..141 register=R3_DEONTIC -/
structure InBrief1921_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  groupLegitimacyIff :
    ∀ (x : M.Measure) (g : M.Community),
      M.isLegitimateExercise x g ↔
        M.seeksCommonGoodOfGroup x g = true ∧ M.usesMorallyLicitMeans x = true

/-- @provenance ccc_id=1921 span=0..141 register=R3_DEONTIC -/
structure InBrief1921_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1921_Core M where
  societyCriterion :
    ∀ x : M.Measure, M.isLegitimateExercise x M.societyRef → M.legitimateForCommonGoodOfSociety x

/-- @provenance ccc_id=1922 span=0..104 register=R3_DEONTIC -/
structure InBrief1922 (M : CanonicalParticipationSocialLifeModel) : Prop where
  diversityAcceptableIff :
    ∀ r : GovernanceRegimeKind,
      M.regimeMorallyAcceptable r ↔ M.servesLegitimateGood r = true

/-- @provenance ccc_id=1923 span=0..137 register=R3_DEONTIC -/
structure InBrief1923_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  notDespotic : M.despoticActionPermitted = false
  moralForce : M.actsAsMoralForceOfFreedomAndResponsibility = true
  freedomConditions : M.guaranteesConditionsForNaturalFreedoms = true

/-- @provenance ccc_id=1923 span=0..137 register=R3_DEONTIC -/
structure InBrief1923_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1923_Core M where
  politicalAuthorityBounded : M.politicalAuthorityBoundedAndGuaranteesFreedom

/-- @provenance ccc_id=1924 span=0..183 register=R3_DEONTIC -/
structure InBrief1924 (M : CanonicalParticipationSocialLifeModel) : Prop where
  socialConditions : M.socialConditionsForFulfillment = true
  groupsAndIndividuals : M.coversBothGroupsAndIndividuals = true

/-- @provenance ccc_id=1925 span=0..255 register=R3_DEONTIC -/
structure InBrief1925_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  threeElements : M.essentialElements.length = 3
  respectsRights : M.authoritiesRespectFundamentalRights = true
  groupDevelopment : M.requiresGroupWellBeingAndDevelopment = true
  peaceAndSecurity : M.requiresJustOrderStabilityAndSecurity = true

/-- @provenance ccc_id=1925 span=0..255 register=R3_DEONTIC -/
structure InBrief1925_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1925_Core M where
  promotesRightsAndSpiritualTemporal : M.promotesRightsAndSpiritualTemporalGoods

/-- @provenance ccc_id=1926 span=0..179 register=R3_DEONTIC -/
structure InBrief1926_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  dignityRequiresPursuit : M.inherentInPersonalDignity = true
  allMustPromote : ∀ p : M.Person, M.mustPromoteCommonGoodByRole p = true
  promotesInstitutions : M.promotesLifeImprovingInstitutions = true

/-- @provenance ccc_id=1926 span=0..179 register=R3_DEONTIC -/
structure InBrief1926_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1926_Core M where
  everyoneCreatesSupports : ∀ p : M.Person, M.shouldCreateAndSupportInstitutions p

/-- @provenance ccc_id=1927 span=0..190 register=R3_DEONTIC -/
structure InBrief1927_Core (M : CanonicalParticipationSocialLifeModel) : Prop where
  stateDefendsCivilSociety : M.stateDefendsAndPromotesCivilSocietyGood = true
  communityOfNations : M.callsForCommunityOfNationsOrganization = true

/-- @provenance ccc_id=1927 span=0..190 register=R3_DEONTIC -/
structure InBrief1927_Full (M : CanonicalParticipationSocialLifeModel) : Prop extends InBrief1927_Core M where
  internationalLevelSocietyOrg : M.callsForInternationalLevelSocietyOrg

/--
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Joint *In Brief* `B55` summary bundle (`CCC 1918..1927`).
-/
structure ParticipationSocialLifeInBriefPredicates
    (M : CanonicalParticipationSocialLifeModel) : Prop where
  ib1918 : InBrief1918 M
  ib1919 : InBrief1919_Full M
  ib1920 : InBrief1920_Full M
  ib1921 : InBrief1921_Full M
  ib1922 : InBrief1922 M
  ib1923 : InBrief1923_Full M
  ib1924 : InBrief1924 M
  ib1925 : InBrief1925_Full M
  ib1926 : InBrief1926_Full M
  ib1927 : InBrief1927_Full M

/-! ## Section 5: Direct & `IP`-Bridged `B55` Entailment Theorems -/

/--
@provenance ccc_id=1899 span=0..327 register=R3_DEONTIC
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
Direct entailment of `CCC 1918` from `1899`.
-/
theorem body_directly_entails_inBrief1918
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    InBrief1918 M :=
  { derivesFromGod := hB.h1899_divineOrigin.1
    institutedByGod := hB.h1899_divineOrigin.2.1 }

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
@provenance ccc_id=1919 span=0..72 register=R3_DEONTIC
Full `CCC 1919` derived via `IP-2160`.
-/
theorem body_entails_inBrief1919
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2160 : IP2160_UnityCommonGoodToEndureDevelopBridge
      (M.necessaryForStateUnity = true)
      (M.roleEnsuresCommonGood = true)
      M.authorityEnablesEndureAndDevelop) :
    InBrief1919_Full M :=
  { everyCommunityNeeds := hB.h1898_community.1
    ensuresCommonGood := hB.h1898_community.2.2.2
    necessaryForUnity := hB.h1898_community.2.2.1
    enablesEndureAndDevelop :=
      hip2160.unityAndGoodEnableEnduranceAndDevelopment
        hB.h1898_community.2.2.1 hB.h1898_community.2.2.2 }

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1920 span=0..141 register=R3_DEONTIC
Full `CCC 1920` derived via `IP-2161` (*GS 74 § 3*).
-/
theorem body_entails_inBrief1920
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2161 : IP2161_PublicAuthorityHumanNatureDivineOrderBridge
      (M.groundedInHumanNature = true)
      (M.authorityInGodEstablishedOrder = true)
      M.politicalCommunityAndPublicAuthorityInDivineOrder) :
    InBrief1920_Full M :=
  { groundedInNature := hB.h1898_community.2.1
    inDivineOrder := hB.h1901_regimes.2.2.2
    polityAndPublicAuthorityInDivineOrder :=
      hip2161.humanNatureGroundsDivineOrderForPolity
        hB.h1898_community.2.1 hB.h1901_regimes.2.2.2 }

/--
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
@provenance ccc_id=1921 span=0..141 register=R3_DEONTIC
Full `CCC 1921` derived via `IP-2162` (group-to-society specialization).
-/
theorem body_entails_inBrief1921
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2162 : ∀ x : M.Measure,
      IP2162_GroupToSocietyCommonGoodBridge
        M.Community M.societyRef
        (fun g => M.isLegitimateExercise x g)
        (M.legitimateForCommonGoodOfSociety x)) :
    InBrief1921_Full M :=
  { groupLegitimacyIff := hB.h1903_legitimacy.1
    societyCriterion := fun x hx => (hip2162 x).groupCriterionAppliesToSociety hx }

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1922 span=0..104 register=R3_DEONTIC
Direct entailment of `CCC 1922` from `1901`.
-/
theorem body_directly_entails_inBrief1922
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    InBrief1922 M :=
  { diversityAcceptableIff := hB.h1901_regimes.2.1 }

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
Full `CCC 1923` derived via `IP-2163`.
-/
theorem body_entails_inBrief1923
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2163 : IP2163_PoliticalAuthorityMoralLimitsFreedomBridge
      (M.despoticActionPermitted = false)
      (M.actsAsMoralForceOfFreedomAndResponsibility = true)
      (M.guaranteesConditionsForNaturalFreedoms = true)
      M.politicalAuthorityBoundedAndGuaranteesFreedom) :
    InBrief1923_Full M :=
  { notDespotic := hB.h1902_moralLimit.2.1
    moralForce := hB.h1902_moralLimit.2.2.1
    freedomConditions := hB.h1907_respect.2.2.2.2.2.2
    politicalAuthorityBounded :=
      hip2163.generalLimitsBindPoliticalAuthority
        hB.h1902_moralLimit.2.1
        hB.h1902_moralLimit.2.2.1
        hB.h1907_respect.2.2.2.2.2.2 }

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1924 span=0..183 register=R3_DEONTIC
Direct entailment of `CCC 1924` from `1906`.
-/
theorem body_directly_entails_inBrief1924
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    InBrief1924 M :=
  { socialConditions := hB.h1906_commonGood.1
    groupsAndIndividuals := hB.h1906_commonGood.2.1 }

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
Full `CCC 1925` derived via `IP-2164`.
-/
theorem body_entails_inBrief1925
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2164 : IP2164_DevelopmentSpiritualAndTemporalBridge
      (M.authoritiesRespectFundamentalRights = true)
      (M.requiresGroupWellBeingAndDevelopment = true)
      M.promotesRightsAndSpiritualTemporalGoods) :
    InBrief1925_Full M :=
  { threeElements := hB.h1906_commonGood.2.2.2.2.2.2.2.2
    respectsRights := hB.h1907_respect.2.1
    groupDevelopment := hB.h1908_development.1
    peaceAndSecurity := hB.h1909_peace.1
    promotesRightsAndSpiritualTemporal :=
      hip2164.rightsAndDevelopmentCoverSpiritualTemporalProsperity
        hB.h1907_respect.2.1 hB.h1908_development.1 }

/--
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
Full `CCC 1926` derived via `IP-2165`.
-/
theorem body_entails_inBrief1926
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2165 : IP2165_EveryoneCreatesSupportsInstitutionsBridge
      M.Person
      M.personMustPromoteCommonGood
      (M.promotesLifeImprovingInstitutions = true)
      M.shouldCreateAndSupportInstitutions) :
    InBrief1926_Full M :=
  { dignityRequiresPursuit := hB.h1913_participation.2.2.2
    allMustPromote := hB.h1913_participation.2.1
    promotesInstitutions := hB.h1916_antiFraud.2.2.2.2
    everyoneCreatesSupports :=
      hip2165.distributeInstitutionalDutyToAll
        hB.h1913_participation.2.2.1
        hB.h1916_antiFraud.2.2.2.2 }

/--
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Full `CCC 1927` derived via `IP-2166`.
-/
theorem body_entails_inBrief1927
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2166 : IP2166_CommunityOfNationsInternationalLevelBridge
      (M.callsForCommunityOfNationsOrganization = true)
      M.callsForInternationalLevelSocietyOrg) :
    InBrief1927_Full M :=
  { stateDefendsCivilSociety := hB.h1910_politicalRole.2.2.1
    communityOfNations := hB.h1911_universal.2.2.2.1
    internationalLevelSocietyOrg :=
      hip2166.communityOfNationsIsInternationalLevel hB.h1911_universal.2.2.2.1 }

/--
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Joint entailment of all ten `B55` *In Brief* summaries (`1918..1927`) under
explicit cataloged premises `IP-2160 .. IP-2166`.
-/
theorem body_entails_participation_inBrief
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hip2160 : IP2160_UnityCommonGoodToEndureDevelopBridge
      (M.necessaryForStateUnity = true)
      (M.roleEnsuresCommonGood = true)
      M.authorityEnablesEndureAndDevelop)
    (hip2161 : IP2161_PublicAuthorityHumanNatureDivineOrderBridge
      (M.groundedInHumanNature = true)
      (M.authorityInGodEstablishedOrder = true)
      M.politicalCommunityAndPublicAuthorityInDivineOrder)
    (hip2162 : ∀ x : M.Measure,
      IP2162_GroupToSocietyCommonGoodBridge
        M.Community M.societyRef
        (fun g => M.isLegitimateExercise x g)
        (M.legitimateForCommonGoodOfSociety x))
    (hip2163 : IP2163_PoliticalAuthorityMoralLimitsFreedomBridge
      (M.despoticActionPermitted = false)
      (M.actsAsMoralForceOfFreedomAndResponsibility = true)
      (M.guaranteesConditionsForNaturalFreedoms = true)
      M.politicalAuthorityBoundedAndGuaranteesFreedom)
    (hip2164 : IP2164_DevelopmentSpiritualAndTemporalBridge
      (M.authoritiesRespectFundamentalRights = true)
      (M.requiresGroupWellBeingAndDevelopment = true)
      M.promotesRightsAndSpiritualTemporalGoods)
    (hip2165 : IP2165_EveryoneCreatesSupportsInstitutionsBridge
      M.Person
      M.personMustPromoteCommonGood
      (M.promotesLifeImprovingInstitutions = true)
      M.shouldCreateAndSupportInstitutions)
    (hip2166 : IP2166_CommunityOfNationsInternationalLevelBridge
      (M.callsForCommunityOfNationsOrganization = true)
      M.callsForInternationalLevelSocietyOrg) :
    ParticipationSocialLifeInBriefPredicates M :=
  { ib1918 := body_directly_entails_inBrief1918 M hB
    ib1919 := body_entails_inBrief1919 M hB hip2160
    ib1920 := body_entails_inBrief1920 M hB hip2161
    ib1921 := body_entails_inBrief1921 M hB hip2162
    ib1922 := body_directly_entails_inBrief1922 M hB
    ib1923 := body_entails_inBrief1923 M hB hip2163
    ib1924 := body_directly_entails_inBrief1924 M hB
    ib1925 := body_entails_inBrief1925 M hB hip2164
    ib1926 := body_entails_inBrief1926 M hB hip2165
    ib1927 := body_entails_inBrief1927 M hB hip2166 }

/-! ## Section 6: Adjudicated Kernel-Coherence & Anti-Collapse Theorems -/

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
An unjust measure violating moral order is non-binding in conscience (linked
to `LawHierarchy.unjust_human_law_not_morally_binding`), classifies as violence,
cannot be legitimate, and results in abuse.
-/
theorem adjudicated_unjust_statute_not_binding
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (x : M.Measure) (g : M.Community)
    (hunjust : M.contraryToMoralOrder x = true)
    (kernelBinding : Bool)
    (hlink : kernelBinding = true →
      M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      false = true) :
    kernelBinding = false ∧
    M.classifyHumanLaw false = .unjustViolentEdict ∧
    M.bindsInConscience x = false ∧
    ¬ M.isLegitimateExercise x g ∧
    M.resultsInAbuse x := by
  have hkern : kernelBinding = false :=
    unjust_human_law_not_morally_binding M.lawHierarchy hB.lawHierarchyCanonical
      false kernelBinding hlink rfl
  have hnoLicit : M.usesMorallyLicitMeans x = false :=
    hB.h1903_legitimacy.2.2.2 x hunjust
  refine ⟨hkern, hB.h1902_moralLimit.2.2.2.2.1,
    hB.h1903_legitimacy.2.1 x hunjust, ?_,
    hB.h1903_legitimacy.2.2.1 x hunjust⟩
  intro hleg
  have hlic := (hB.h1903_legitimacy.1 x g).mp hleg
  rw [hnoLicit] at hlic
  cases hlic.2

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Conjunctive kernel coherence blocking despotism, isolation, inversion, fraud,
and unbounded property while enforcing double-effect limits on defense.
-/
theorem adjudicated_blocks_civic_errors
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    M.selfDerivesMoralLegitimacy = false ∧
    M.despoticActionPermitted = false ∧
    M.arbitraryWillSovereign = false ∧
    M.isolatedRetreatPermitted = false ∧
    M.personsSubordinateToThings = false ∧
    M.compatibleWithJustice .fraudAndEvasion = false ∧
    M.socialJusticePrinciples.propertyMode ≠ .absolutePropertyUnbounded ∧
    M.socialJusticePrinciples.propertyMode ≠ .universalDestination ∧
    M.socialJusticePrinciples.justWageOwedInJustice = true ∧
    M.socialJusticePrinciples.subsidiarityProtectsLowerCommunities = true ∧
    M.defenseDoubleEffect.isAdmissible = true ∧
    M.primaryHolder ≠ M.secondaryHolder ∧
    M.branchA ≠ M.branchB ∧
    M.firstPerson ≠ M.secondPerson := by
  have hblk := socialJustice_blocks_absolute_property_and_collectivism M.socialJusticePrinciples
  have hjw := socialJustice_justWage_and_subsidiarity M.socialJusticePrinciples hB.socialJusticeCanonical
  refine ⟨hB.h1902_moralLimit.1, hB.h1902_moralLimit.2.1,
    hB.h1904_ruleOfLaw.2.2.2.2.2, hB.h1905_individual.2.2.1,
    hB.h1912_personalist.2.2.1, hB.h1916_antiFraud.2.2.1,
    hblk.1, hblk.2, hjw.1, hjw.2.1, ?_,
    hB.distinctHolders, hB.distinctBranches, hB.distinctPersons⟩
  rw [hB.defenseSyncedWithKernel]
  exact hjw.2.2

/--
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Chosen evil means render legitimate defense inadmissible under
`DoubleEffectBoundary.chosen_evil_means_inadmissible`.
-/
theorem adjudicated_defense_forbids_evil_means
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M)
    (hbad : M.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect.chosenObjectGoodOrNeutral = false ∨
      M.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect.goodEffectNotViaEvilMeans = false) :
    M.defenseDoubleEffect.isAdmissible = false := by
  rw [hB.defenseSyncedWithKernel]
  exact DoubleEffectBoundary.chosen_evil_means_inadmissible
    M.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect hbad

/-! ## Section 7: Lossless Projection into `BlindA` -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Lossless projection from the adjudicated canonical model into `BlindA`'s
`ParticipationSocialLifeBody`.
-/
def canonical_to_blindA_body
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ParticipationSocialLifeBody :=
  { socialJustice := M.socialJusticePrinciples
    authority1897 :=
      { Holder := M.Holder
        Citizen := M.Person
        primaryHolder := M.primaryHolder
        secondaryHolder := M.secondaryHolder
        distinctHolders := hB.distinctHolders
        requiresLegitimateAuthorityForOrder := M.requiresLegitimateAuthorityForOrder
        requiresLegitimateAuthorityForProsperity := M.requiresLegitimateAuthorityForProsperity
        preservesInstitutions := M.preservesInstitutions
        caresForGoodOfAll := M.caresForGoodOfAll
        canEnactLaws := M.canEnactLaws
        canIssueDirectives := M.canIssueDirectives
        expectsObedience := M.expectsObedience
        holderExercisesFullCompetence :=
          ⟨hB.h1897_authority.2.2.1, hB.h1897_authority.2.2.2.1,
           hB.h1897_authority.2.2.2.2.1, hB.h1897_authority.2.2.2.2.2⟩ }
    community1898 :=
      { Community := M.Community
        everyCommunityNeedsAuthority := M.everyCommunityNeedsAuthority
        authorityRequiredForAll := hB.h1898_community.1
        groundedInHumanNature := M.groundedInHumanNature
        necessaryForStateUnity := M.necessaryForStateUnity
        roleEnsuresCommonGood := M.roleEnsuresCommonGood }
    divineOrigin1899 :=
      { derivesFromGod := M.derivesFromGod
        institutedByGod := M.institutedByGod
        subjectionRequiredForMoralOrder := M.subjectionRequiredForMoralOrder
        resistingLegitimateOrdinanceIncursJudgment := M.resistingLegitimateOrdinanceIncursJudgment }
    obedience1900 :=
      { owesDueHonor := M.owesDueHonor
        owesRespectToOfficeholders := M.owesRespectToOfficeholders
        owesMeritedGratitudeAndGoodwill := M.owesMeritedGratitudeAndGoodwill
        prayerPetitions := M.prayerPetitions
        includesHealthStability := hB.h1900_obedience.2.2.2.1
        includesPeaceConcord := hB.h1900_obedience.2.2.2.2.1
        includesBlamelessExercise := hB.h1900_obedience.2.2.2.2.2.1
        includesPleasingCounsel := hB.h1900_obedience.2.2.2.2.2.2 }
    regimes1901 :=
      { citizensFreelyChooseRegimeAndRulers := M.citizensFreelyChooseRegimeAndRulers
        servesLegitimateGood := M.servesLegitimateGood
        respectsNaturalLaw := M.respectsNaturalLaw
        respectsPublicOrder := M.respectsPublicOrder
        respectsFundamentalRights := M.respectsFundamentalRights
        regimeMorallyAcceptable := M.regimeMorallyAcceptable
        acceptabilityCondition := hB.h1901_regimes.2.1
        canAchieveCommonGood := M.canAchieveCommonGood
        oppressiveRegimeBlocked := hB.h1901_regimes.2.2.1
        authorityInGodEstablishedOrder := M.authorityInGodEstablishedOrder }
    moralLimit1902 :=
      { lawHierarchy := M.lawHierarchy
        selfDerivesMoralLegitimacy := M.selfDerivesMoralLegitimacy
        notSelfAuthenticating := hB.h1902_moralLimit.1
        despoticActionPermitted := M.despoticActionPermitted
        forbidsDespotism := hB.h1902_moralLimit.2.1
        actsAsMoralForceOfFreedomAndResponsibility := M.actsAsMoralForceOfFreedomAndResponsibility
        classifyHumanLaw := M.classifyHumanLaw
        conformsToRightReasonIsLaw := hB.h1902_moralLimit.2.2.2.1
        contraryToRightReasonIsViolence := hB.h1902_moralLimit.2.2.2.2.1
        participatesInEternalLaw := M.participatesInEternalLaw }
    legitimacy1903 :=
      { Group := M.Community
        Measure := M.Measure
        seeksCommonGoodOfGroup := M.seeksCommonGoodOfGroup
        usesMorallyLicitMeans := M.usesMorallyLicitMeans
        contraryToMoralOrder := M.contraryToMoralOrder
        isLegitimateExercise := M.isLegitimateExercise
        legitimateIff := hB.h1903_legitimacy.1
        bindsInConscience := M.bindsInConscience
        unjustMeasureNotBinding := hB.h1903_legitimacy.2.1
        resultsInAbuse := M.resultsInAbuse
        unjustMeasureCausesAbuse := hB.h1903_legitimacy.2.2.1
        immoralImpliesNoLicitMeans := hB.h1903_legitimacy.2.2.2 }
    ruleOfLaw1904 :=
      { PowerBranch := M.PowerBranch
        branchA := M.branchA
        branchB := M.branchB
        distinctBranches := hB.distinctBranches
        balancedByOtherPowers := M.balancedByOtherPowers
        boundedSphereOfResponsibility := M.boundedSphereOfResponsibility
        branchesBalanced := ⟨hB.h1904_ruleOfLaw.1, hB.h1904_ruleOfLaw.2.1⟩
        branchesBounded := ⟨hB.h1904_ruleOfLaw.2.2.1, hB.h1904_ruleOfLaw.2.2.2.1⟩
        lawIsSovereign := M.lawIsSovereign
        arbitraryWillSovereign := M.arbitraryWillSovereign
        rejectsArbitraryWill := hB.h1904_ruleOfLaw.2.2.2.2.2 }
    individualLink1905 :=
      { individualGoodLinkedToCommonGood := M.individualGoodLinkedToCommonGood
        commonGoodDefinedRelativeToPerson := M.commonGoodDefinedRelativeToPerson
        isolatedRetreatPermitted := M.isolatedRetreatPermitted
        forbidsIsolation := hB.h1905_individual.2.2.1
        callsForJointPursuit := M.callsForJointPursuit }
    commonGood1906 :=
      { socialConditionsForFulfillment := M.socialConditionsForFulfillment
        coversBothGroupsAndIndividuals := M.coversBothGroupsAndIndividuals
        concernsLifeOfAll := M.concernsLifeOfAll
        callsForPrudenceFromEach := M.callsForPrudenceFromEach
        callsForGreaterPrudenceFromAuthority := M.callsForGreaterPrudenceFromAuthority
        essentialElements := M.essentialElements
        hasRespectElement := hB.h1906_commonGood.2.2.2.2.2.1
        hasDevelopmentElement := hB.h1906_commonGood.2.2.2.2.2.2.1
        hasPeaceElement := hB.h1906_commonGood.2.2.2.2.2.2.2.1
        exactlyThreeElements := hB.h1906_commonGood.2.2.2.2.2.2.2.2 }
    respect1907 :=
      { presupposesRespectForPerson := M.presupposesRespectForPerson
        authoritiesRespectFundamentalRights := M.authoritiesRespectFundamentalRights
        permitsVocationFulfillment := M.permitsVocationFulfillment
        protectedFreedoms := M.protectedFreedoms
        protectsConscience := hB.h1907_respect.2.2.2.1
        protectsPrivacy := hB.h1907_respect.2.2.2.2.1
        protectsReligion := hB.h1907_respect.2.2.2.2.2.1
        guaranteesConditionsForNaturalFreedoms := M.guaranteesConditionsForNaturalFreedoms }
    development1908 :=
      { requiresGroupWellBeingAndDevelopment := M.requiresGroupWellBeingAndDevelopment
        developmentEpitomeOfSocialDuties := M.developmentEpitomeOfSocialDuties
        authorityArbitratesParticularInterests := M.authorityArbitratesParticularInterests
        accessibleGoods := M.accessibleGoods
        includesFood := hB.h1908_development.2.2.2.1
        includesClothing := hB.h1908_development.2.2.2.2.1
        includesHealth := hB.h1908_development.2.2.2.2.2.1
        includesWork := hB.h1908_development.2.2.2.2.2.2.1
        includesEducation := hB.h1908_development.2.2.2.2.2.2.2.1
        includesInformation := hB.h1908_development.2.2.2.2.2.2.2.2.1
        includesFamilyRight := hB.h1908_development.2.2.2.2.2.2.2.2.2 }
    peace1909 :=
      { requiresJustOrderStabilityAndSecurity := M.requiresJustOrderStabilityAndSecurity
        securityViaMorallyAcceptableMeans := M.securityViaMorallyAcceptableMeans
        groundsPersonalDefenseRight := M.groundsPersonalDefenseRight
        groundsCollectiveDefenseRight := M.groundsCollectiveDefenseRight
        defenseDoubleEffect := M.defenseDoubleEffect }
    politicalRole1910 :=
      { eachCommunityPossessesCommonGood := M.eachCommunityPossessesCommonGood
        mostCompleteInPoliticalCommunity := M.mostCompleteInPoliticalCommunity
        stateDefendsAndPromotesCivilSocietyGood := M.stateDefendsAndPromotesCivilSocietyGood
        protectsCitizens := M.protectsCitizens
        protectsIntermediateBodies := M.protectsIntermediateBodies }
    universalGood1911 :=
      { globalInterdependenceIncreasing := M.globalInterdependenceIncreasing
        humanFamilyUnitedWithEqualDignity := M.humanFamilyUnitedWithEqualDignity
        impliesUniversalCommonGood := M.impliesUniversalCommonGood
        universalGoodAffirmed := hB.h1911_universal.2.2.1
        callsForCommunityOfNationsOrganization := M.callsForCommunityOfNationsOrganization
        addressedDomains := M.addressedDomains
        coversNutrition := hB.h1911_universal.2.2.2.2.1
        coversHygiene := hB.h1911_universal.2.2.2.2.2.1
        coversSchooling := hB.h1911_universal.2.2.2.2.2.2.1
        coversRefugees := hB.h1911_universal.2.2.2.2.2.2.2.1
        coversMigrantFamilies := hB.h1911_universal.2.2.2.2.2.2.2.2 }
    personalist1912 :=
      { orientedTowardProgressOfPersons := M.orientedTowardProgressOfPersons
        thingsSubordinateToPersons := M.thingsSubordinateToPersons
        personsSubordinateToThings := M.personsSubordinateToThings
        rejectsInversion := hB.h1912_personalist.2.2.1
        foundations := M.socialOrderFoundations
        foundedOnTruth := hB.h1912_personalist.2.2.2.1
        builtInJustice := hB.h1912_personalist.2.2.2.2.1
        animatedByLove := hB.h1912_personalist.2.2.2.2.2 }
    participation1913 :=
      { Person := M.Person
        memberA := M.firstPerson
        memberB := M.secondPerson
        distinctMembers := hB.distinctPersons
        voluntaryGenerousEngagement := M.voluntaryGenerousEngagement
        mustPromoteCommonGoodByRole := M.mustPromoteCommonGoodByRole
        allBoundToParticipate := hB.h1913_participation.2.1
        inherentInPersonalDignity := M.inherentInPersonalDignity }
    personalSpheres1914 :=
      { firstViaPersonalResponsibility := M.firstViaPersonalResponsibility
        initialSpheres := M.initialSpheres
        includesFamilyEducation := hB.h1914_spheres.2.1
        includesConscientiousWork := hB.h1914_spheres.2.2.1
        servesOthersAndSociety := M.servesOthersAndSociety }
    publicActive1915 :=
      { activePublicRoleAsFarAsPossible := M.activePublicRoleAsFarAsPossible
        variesByCountryAndCulture := M.variesByCountryAndCulture
        commendsBroadFreeParticipationSystems := M.commendsBroadFreeParticipationSystems
        requiresGenuineFreedomClimate := M.requiresGenuineFreedomClimate }
    antiFraud1916 :=
      { requiresRenewedConversion := M.requiresRenewedConversion
        compatibleWithJustice := M.compatibleWithJustice
        lawfulModeJust := hB.h1916_antiFraud.2.1
        fraudViolatesJustice := hB.h1916_antiFraud.2.2.1
        condemnsFraudAndEvasion := M.condemnsFraudAndEvasion
        promotesLifeImprovingInstitutions := M.promotesLifeImprovingInstitutions }
    education1917 :=
      { authorityStrengthensConfidenceValues := M.authorityStrengthensConfidenceValues
        encouragesServiceOfOthers := M.encouragesServiceOfOthers
        channels := M.formationChannels
        startsWithEducation := hB.h1917_education.2.2.1
        startsWithCulture := hB.h1917_education.2.2.2.1
        providesReasonsForHope := hB.h1917_education.2.2.2.2 }
    defenseSyncedWithKernel := hB.defenseSyncedWithKernel }

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Every canonical adjudicated model projects into a canonical `BlindA` body.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalParticipationSocialLifeModel) (hB : CanonicalParticipationSocialLifeBody M) :
    (canonical_to_blindA_body M hB).isCanonical = true := by
  simp [FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ParticipationSocialLifeBody.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.AuthorityDefinition1897.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CommunityAuthority1898.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.DivineOriginAuthority1899.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ObedienceAndCivicPrayer1900.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.PoliticalRegimes1901.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.MoralLimitAndJustLaw1902.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.LegitimateExercise1903.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.RuleOfLawBalance1904.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.IndividualAndCommonGood1905.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.CommonGoodDefinition1906.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.RespectForPerson1907.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.SocialDevelopment1908.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.PeaceAndDefense1909.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.PoliticalCommunityRole1910.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.UniversalCommonGood1911.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.PersonalistOrientation1912.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ParticipationDuty1913.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.PersonalResponsibilitySpheres1914.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ActivePublicParticipation1915.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ConversionAndAntiFraud1916.isCanonical,
    FormalCCC.BlindA.Pillar3.ParticipationSocialLife.ConfidenceAndEducation1917.isCanonical,
    canonical_to_blindA_body,
    hB.socialJusticeCanonical, hB.lawHierarchyCanonical,
    hB.h1897_authority, hB.h1898_community, hB.h1899_divineOrigin, hB.h1900_obedience,
    hB.h1901_regimes, hB.h1902_moralLimit, hB.h1904_ruleOfLaw, hB.h1905_individual,
    hB.h1906_commonGood, hB.h1907_respect, hB.h1908_development, hB.h1909_peace,
    hB.h1910_politicalRole, hB.h1911_universal, hB.h1912_personalist,
    hB.h1913_participation, hB.h1914_spheres, hB.h1915_public, hB.h1916_antiFraud,
    hB.h1917_education]

end FormalCCC.Adjudicated.Pillar3.ParticipationSocialLife
