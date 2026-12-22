import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster
`P3_11_ParticipationSocialLife` (`CCC 1897..1927`, 31 paragraphs:
all `R3_DEONTIC`; *In Brief* block `B55`: `1918..1927`):
- Authority (`CCC 1897..1904`): institutional necessity, human-nature root,
  divine origin, dutiful honor and ancient prayer posture, regime diversity
  within natural law, Aquinas-aligned rejection of unjust statutes, moral
  legitimacy conditions, and rule-of-law balance of powers.
- Common Good (`CCC 1905..1912`): personalist link defeating individualism,
  three essential elements (rights, development, just peace/defense),
  political community role, global interdependence and universal common good,
  and subordination of things to persons.
- Responsibility and Participation (`CCC 1913..1917`): dignity-rooted duty
  of engagement, household and work spheres, active civic involvement,
  conversion and condemnation of fraud, and educational stewardship.
- *In Brief* block `B55` entailments (`CCC 1918..1927`): explicit proofs
  from body (`1897..1917`), isolating unstated bridge assumptions inside
  `BridgePremisesB55`.

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*`
and `FormalCCC.Structure.*`.
-/

namespace FormalCCC.BlindA.Pillar3.ParticipationSocialLife

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural Node Projections (`CCC 1897..1927`, Block `B55`) -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
Projected structural node for `CCC 1897` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1897 : ParagraphNode := p3Chunk04[6]'(by decide)

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
Projected structural node for `CCC 1898` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1898 : ParagraphNode := p3Chunk04[7]'(by decide)

/--
@provenance ccc_id=1899 span=0..327 register=R3_DEONTIC
Projected structural node for `CCC 1899` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1899 : ParagraphNode := p3Chunk04[8]'(by decide)

/--
@provenance ccc_id=1900 span=0..763 register=R3_DEONTIC
Projected structural node for `CCC 1900` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1900 : ParagraphNode := p3Chunk04[9]'(by decide)

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
Projected structural node for `CCC 1901` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1901 : ParagraphNode := p3Chunk04[10]'(by decide)

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
Projected structural node for `CCC 1902` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1902 : ParagraphNode := p3Chunk04[11]'(by decide)

/--
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
Projected structural node for `CCC 1903` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1903 : ParagraphNode := p3Chunk04[12]'(by decide)

/--
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
Projected structural node for `CCC 1904` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1904 : ParagraphNode := p3Chunk04[13]'(by decide)

/--
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
Projected structural node for `CCC 1905` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1905 : ParagraphNode := p3Chunk04[14]'(by decide)

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
Projected structural node for `CCC 1906` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1906 : ParagraphNode := p3Chunk04[15]'(by decide)

/--
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
Projected structural node for `CCC 1907` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1907 : ParagraphNode := p3Chunk04[16]'(by decide)

/--
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
Projected structural node for `CCC 1908` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1908 : ParagraphNode := p3Chunk04[17]'(by decide)

/--
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Projected structural node for `CCC 1909` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1909 : ParagraphNode := p3Chunk04[18]'(by decide)

/--
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
Projected structural node for `CCC 1910` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1910 : ParagraphNode := p3Chunk04[19]'(by decide)

/--
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
Projected structural node for `CCC 1911` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1911 : ParagraphNode := p3Chunk04[20]'(by decide)

/--
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
Projected structural node for `CCC 1912` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1912 : ParagraphNode := p3Chunk04[21]'(by decide)

/--
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
Projected structural node for `CCC 1913` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1913 : ParagraphNode := p3Chunk04[22]'(by decide)

/--
@provenance ccc_id=1914 span=0..258 register=R3_DEONTIC
Projected structural node for `CCC 1914` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1914 : ParagraphNode := p3Chunk04[23]'(by decide)

/--
@provenance ccc_id=1915 span=0..318 register=R3_DEONTIC
Projected structural node for `CCC 1915` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1915 : ParagraphNode := p3Chunk04[24]'(by decide)

/--
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Projected structural node for `CCC 1916` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1916 : ParagraphNode := p3Chunk04[25]'(by decide)

/--
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Projected structural node for `CCC 1917` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1917 : ParagraphNode := p3Chunk04[26]'(by decide)

/--
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
Projected structural node for `CCC 1918` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1918 : ParagraphNode := p3Chunk04[27]'(by decide)

/--
@provenance ccc_id=1919 span=0..72 register=R3_DEONTIC
Projected structural node for `CCC 1919` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1919 : ParagraphNode := p3Chunk04[28]'(by decide)

/--
@provenance ccc_id=1920 span=0..141 register=R3_DEONTIC
Projected structural node for `CCC 1920` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1920 : ParagraphNode := p3Chunk04[29]'(by decide)

/--
@provenance ccc_id=1921 span=0..141 register=R3_DEONTIC
Projected structural node for `CCC 1921` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1921 : ParagraphNode := p3Chunk04[30]'(by decide)

/--
@provenance ccc_id=1922 span=0..104 register=R3_DEONTIC
Projected structural node for `CCC 1922` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1922 : ParagraphNode := p3Chunk04[31]'(by decide)

/--
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
Projected structural node for `CCC 1923` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1923 : ParagraphNode := p3Chunk04[32]'(by decide)

/--
@provenance ccc_id=1924 span=0..183 register=R3_DEONTIC
Projected structural node for `CCC 1924` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1924 : ParagraphNode := p3Chunk04[33]'(by decide)

/--
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
Projected structural node for `CCC 1925` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1925 : ParagraphNode := p3Chunk04[34]'(by decide)

/--
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
Projected structural node for `CCC 1926` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1926 : ParagraphNode := p3Chunk04[35]'(by decide)

/--
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Projected structural node for `CCC 1927` from `FormalCCC.Structure.p3Chunk04`.
-/
def node1927 : ParagraphNode := p3Chunk04[36]'(by decide)

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Structural consistency theorem aligning the projected `CCC 1897..1927` nodes with
`FormalCCC.Structure.inBriefBlock_55`.
-/
theorem blockB55_nodes_match :
    blockValid inBriefBlock_55 = true ∧
    inBriefBlock_55.blockId = "B55" ∧
    inBriefBlock_55.pillar = 3 ∧
    inBriefBlock_55.bodyIds =
      [node1897, node1898, node1899, node1900, node1901, node1902, node1903,
       node1904, node1905, node1906, node1907, node1908, node1909, node1910,
       node1911, node1912, node1913, node1914, node1915, node1916, node1917].map (·.cccId) ∧
    inBriefBlock_55.inBriefIds =
      [node1918, node1919, node1920, node1921, node1922,
       node1923, node1924, node1925, node1926, node1927].map (·.cccId) := by
  exact ⟨inBriefBlock_55_valid, rfl, rfl, by decide, by decide⟩

/-! ### 2. Domain Vocabularies for Authority, Common Good, and Participation -/

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
Representative constitutional arrangements evaluated against natural law and human rights.
-/
inductive GovernanceRegimeKind where
  | constitutionalRepublic
  | parliamentaryMonarchy
  | participatoryFederation
  | coerciveTyranny
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
Classification of a human statute relative to right reason and eternal law.
-/
inductive HumanLawQuality where
  | genuineJustLaw
  | unjustViolentEdict
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1900 span=0..763 register=R3_DEONTIC
Petitions emphasized in ancient Christian intercession for civic officeholders.
-/
inductive CivicPrayerPetition where
  | healthAndStability
  | peaceAndConcord
  | blamelessExercise
  | pleasingCounsel
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
The three constitutive pillars of the common good.
-/
inductive CommonGoodPillar where
  | respectForPerson
  | socialDevelopment
  | peaceAndJustSecurity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
Core natural freedoms safeguarded by public authorities for personal vocation.
-/
inductive NaturalFreedomKind where
  | soundConscienceAction
  | personalPrivacy
  | rightfulReligiousLiberty
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
Material and cultural essentials required for genuinely human life.
-/
inductive EssentialLifeGood where
  | food
  | clothing
  | health
  | work
  | educationAndCulture
  | suitableInformation
  | familyFoundation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
Global social domains calling for coordinated international responsibility.
-/
inductive GlobalAidDomain where
  | nutrition
  | hygiene
  | schooling
  | refugeeRelief
  | migrantFamilySupport
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
Foundational triad anchoring a personalist social order.
-/
inductive SocialOrderFoundation where
  | truth
  | justice
  | love
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1914 span=0..258 register=R3_DEONTIC
@provenance ccc_id=1915 span=0..318 register=R3_DEONTIC
Spheres in which persons exercise active social and civic engagement.
-/
inductive ParticipationSphere where
  | familyEducation
  | conscientiousWork
  | localCivicLife
  | publicGovernance
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Distinction between justice-compatible contribution and unlawful evasion.
-/
inductive CivicComplianceMode where
  | lawfulContribution
  | fraudAndEvasion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Formative channels preparing future generations for generous service.
-/
inductive CivicFormationChannel where
  | education
  | culture
  | reasonsForHope
  deriving DecidableEq, Repr, BEq

/-! ### 3. Part I — Authority (`CCC 1897..1904`) -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
Necessity of legitimate governance for social order and flourishing, defining
authority as the recognized competence of persons or bodies to issue laws and
directives expecting compliance.
-/
structure AuthorityDefinition1897 where
  Holder : Type
  Citizen : Type
  primaryHolder : Holder
  secondaryHolder : Holder
  distinctHolders : primaryHolder ≠ secondaryHolder
  requiresLegitimateAuthorityForOrder : Bool
  requiresLegitimateAuthorityForProsperity : Bool
  preservesInstitutions : Holder → Bool
  caresForGoodOfAll : Holder → Bool
  canEnactLaws : Holder → Bool
  canIssueDirectives : Holder → Bool
  expectsObedience : Holder → Citizen → Bool
  holderExercisesFullCompetence :
    preservesInstitutions primaryHolder = true ∧
    caresForGoodOfAll primaryHolder = true ∧
    canEnactLaws primaryHolder = true ∧
    canIssueDirectives primaryHolder = true

/-- Canonical check for `AuthorityDefinition1897`. -/
def AuthorityDefinition1897.isCanonical (a : AuthorityDefinition1897) : Bool :=
  a.requiresLegitimateAuthorityForOrder &&
  a.requiresLegitimateAuthorityForProsperity

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
Every human group requires governing direction grounded in human nature,
safeguarding political cohesion and advancing the shared good.
-/
structure CommunityAuthority1898 where
  Community : Type
  everyCommunityNeedsAuthority : Community → Prop
  authorityRequiredForAll : ∀ c : Community, everyCommunityNeedsAuthority c
  groundedInHumanNature : Bool
  necessaryForStateUnity : Bool
  roleEnsuresCommonGood : Bool

/-- Canonical check for `CommunityAuthority1898`. -/
def CommunityAuthority1898.isCanonical (c : CommunityAuthority1898) : Bool :=
  c.groundedInHumanNature &&
  c.necessaryForStateUnity &&
  c.roleEnsuresCommonGood

/--
@provenance ccc_id=1899 span=0..327 register=R3_DEONTIC
Authority demanded by the moral order originates in God; governing offices
belong to divine ordinance, grounding conscientious submission.
-/
structure DivineOriginAuthority1899 where
  derivesFromGod : Bool
  institutedByGod : Bool
  subjectionRequiredForMoralOrder : Bool
  resistingLegitimateOrdinanceIncursJudgment : Bool

/-- Canonical check for `DivineOriginAuthority1899`. -/
def DivineOriginAuthority1899.isCanonical (d : DivineOriginAuthority1899) : Bool :=
  d.derivesFromGod &&
  d.institutedByGod &&
  d.subjectionRequiredForMoralOrder &&
  d.resistingLegitimateOrdinanceIncursJudgment

/--
@provenance ccc_id=1900 span=0..763 register=R3_DEONTIC
Duties of honor, respect, and merited goodwill toward officeholders, paired
with the early Roman intercession asking health, harmony, and devout rule.
-/
structure ObedienceAndCivicPrayer1900 where
  owesDueHonor : Bool
  owesRespectToOfficeholders : Bool
  owesMeritedGratitudeAndGoodwill : Bool
  prayerPetitions : List CivicPrayerPetition
  includesHealthStability : .healthAndStability ∈ prayerPetitions
  includesPeaceConcord : .peaceAndConcord ∈ prayerPetitions
  includesBlamelessExercise : .blamelessExercise ∈ prayerPetitions
  includesPleasingCounsel : .pleasingCounsel ∈ prayerPetitions

/-- Canonical check for `ObedienceAndCivicPrayer1900`. -/
def ObedienceAndCivicPrayer1900.isCanonical (o : ObedienceAndCivicPrayer1900) : Bool :=
  o.owesDueHonor &&
  o.owesRespectToOfficeholders &&
  o.owesMeritedGratitudeAndGoodwill

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
Civic freedom to select political forms and officials; regime plurality is
acceptable only while serving community welfare, whereas systems violating
natural law, public order, or basic rights cannot realize the common good.
-/
structure PoliticalRegimes1901 where
  citizensFreelyChooseRegimeAndRulers : Bool
  servesLegitimateGood : GovernanceRegimeKind → Bool
  respectsNaturalLaw : GovernanceRegimeKind → Bool
  respectsPublicOrder : GovernanceRegimeKind → Bool
  respectsFundamentalRights : GovernanceRegimeKind → Bool
  regimeMorallyAcceptable : GovernanceRegimeKind → Prop
  acceptabilityCondition :
    ∀ r : GovernanceRegimeKind,
      regimeMorallyAcceptable r ↔ servesLegitimateGood r = true
  canAchieveCommonGood : GovernanceRegimeKind → Prop
  oppressiveRegimeBlocked :
    ∀ r : GovernanceRegimeKind,
      (respectsNaturalLaw r = false ∨
       respectsPublicOrder r = false ∨
       respectsFundamentalRights r = false) →
      ¬ canAchieveCommonGood r
  authorityInGodEstablishedOrder : Bool

/-- Canonical check for `PoliticalRegimes1901`. -/
def PoliticalRegimes1901.isCanonical (p : PoliticalRegimes1901) : Bool :=
  p.citizensFreelyChooseRegimeAndRulers &&
  p.authorityInGodEstablishedOrder

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
Authority does not supply its own moral title; opposing despotism, it acts
through freedom and accountability. Human statutes possess true legal force
only insofar as they agree with right reason and eternal law.
-/
structure MoralLimitAndJustLaw1902 where
  lawHierarchy : LawHierarchy
  selfDerivesMoralLegitimacy : Bool
  notSelfAuthenticating : selfDerivesMoralLegitimacy = false
  despoticActionPermitted : Bool
  forbidsDespotism : despoticActionPermitted = false
  actsAsMoralForceOfFreedomAndResponsibility : Bool
  classifyHumanLaw : Bool → HumanLawQuality
  conformsToRightReasonIsLaw : classifyHumanLaw true = .genuineJustLaw
  contraryToRightReasonIsViolence : classifyHumanLaw false = .unjustViolentEdict
  participatesInEternalLaw : Bool

/-- Canonical check for `MoralLimitAndJustLaw1902`. -/
def MoralLimitAndJustLaw1902.isCanonical (m : MoralLimitAndJustLaw1902) : Bool :=
  m.lawHierarchy.isCanonical &&
  !m.selfDerivesMoralLegitimacy &&
  !m.despoticActionPermitted &&
  m.actsAsMoralForceOfFreedomAndResponsibility &&
  m.participatesInEternalLaw

/--
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
Legitimate exercise demands both orientation toward the group's shared good
and morally permissible means; contrary statutes neither bind conscience nor
preserve genuine authority, sliding instead into abuse.
-/
structure LegitimateExercise1903 where
  Group : Type
  Measure : Type
  seeksCommonGoodOfGroup : Measure → Group → Bool
  usesMorallyLicitMeans : Measure → Bool
  contraryToMoralOrder : Measure → Bool
  isLegitimateExercise : Measure → Group → Prop
  legitimateIff :
    ∀ (m : Measure) (g : Group),
      isLegitimateExercise m g ↔
        seeksCommonGoodOfGroup m g = true ∧ usesMorallyLicitMeans m = true
  bindsInConscience : Measure → Bool
  unjustMeasureNotBinding :
    ∀ m : Measure, contraryToMoralOrder m = true → bindsInConscience m = false
  resultsInAbuse : Measure → Prop
  unjustMeasureCausesAbuse :
    ∀ m : Measure, contraryToMoralOrder m = true → resultsInAbuse m
  immoralImpliesNoLicitMeans :
    ∀ m : Measure, contraryToMoralOrder m = true → usesMorallyLicitMeans m = false

/-- Canonical check for `LegitimateExercise1903`. -/
def LegitimateExercise1903.isCanonical (_ : LegitimateExercise1903) : Bool := true

/--
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
Balanced distribution of powers and bounded jurisdictions establish the rule
of law, keeping law supreme above arbitrary personal fiat.
-/
structure RuleOfLawBalance1904 where
  PowerBranch : Type
  branchA : PowerBranch
  branchB : PowerBranch
  distinctBranches : branchA ≠ branchB
  balancedByOtherPowers : PowerBranch → Bool
  boundedSphereOfResponsibility : PowerBranch → Bool
  branchesBalanced :
    balancedByOtherPowers branchA = true ∧ balancedByOtherPowers branchB = true
  branchesBounded :
    boundedSphereOfResponsibility branchA = true ∧ boundedSphereOfResponsibility branchB = true
  lawIsSovereign : Bool
  arbitraryWillSovereign : Bool
  rejectsArbitraryWill : arbitraryWillSovereign = false

/-- Canonical check for `RuleOfLawBalance1904`. -/
def RuleOfLawBalance1904.isCanonical (r : RuleOfLawBalance1904) : Bool :=
  r.lawIsSovereign && !r.arbitraryWillSovereign

/-! ### 4. Part II — The Common Good (`CCC 1905..1912`) -/

/--
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
Because humans are social by nature, personal flourishing connects inseparably
to the shared good, which is intelligible strictly relative to persons and
forbids self-absorbed isolation.
-/
structure IndividualAndCommonGood1905 where
  individualGoodLinkedToCommonGood : Bool
  commonGoodDefinedRelativeToPerson : Bool
  isolatedRetreatPermitted : Bool
  forbidsIsolation : isolatedRetreatPermitted = false
  callsForJointPursuit : Bool

/-- Canonical check for `IndividualAndCommonGood1905`. -/
def IndividualAndCommonGood1905.isCanonical (i : IndividualAndCommonGood1905) : Bool :=
  i.individualGoodLinkedToCommonGood &&
  i.commonGoodDefinedRelativeToPerson &&
  !i.isolatedRetreatPermitted &&
  i.callsForJointPursuit

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
Total network of social conditions enabling communities and members to attain
fulfillment more readily and completely; spans everyone, requires civic and
governing prudence, and comprises three essential pillars.
-/
structure CommonGoodDefinition1906 where
  socialConditionsForFulfillment : Bool
  coversBothGroupsAndIndividuals : Bool
  concernsLifeOfAll : Bool
  callsForPrudenceFromEach : Bool
  callsForGreaterPrudenceFromAuthority : Bool
  essentialElements : List CommonGoodPillar
  hasRespectElement : .respectForPerson ∈ essentialElements
  hasDevelopmentElement : .socialDevelopment ∈ essentialElements
  hasPeaceElement : .peaceAndJustSecurity ∈ essentialElements
  exactlyThreeElements : essentialElements.length = 3

/-- Canonical check for `CommonGoodDefinition1906`. -/
def CommonGoodDefinition1906.isCanonical (c : CommonGoodDefinition1906) : Bool :=
  c.socialConditionsForFulfillment &&
  c.coversBothGroupsAndIndividuals &&
  c.concernsLifeOfAll &&
  c.callsForPrudenceFromEach &&
  c.callsForGreaterPrudenceFromAuthority

/--
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
First pillar: honoring the person as such; public powers must safeguard
fundamental, inalienable rights, vocational fulfillment, and core natural
freedoms (conscience, privacy, rightful religious freedom).
-/
structure RespectForPerson1907 where
  presupposesRespectForPerson : Bool
  authoritiesRespectFundamentalRights : Bool
  permitsVocationFulfillment : Bool
  protectedFreedoms : List NaturalFreedomKind
  protectsConscience : .soundConscienceAction ∈ protectedFreedoms
  protectsPrivacy : .personalPrivacy ∈ protectedFreedoms
  protectsReligion : .rightfulReligiousLiberty ∈ protectedFreedoms
  guaranteesConditionsForNaturalFreedoms : Bool

/-- Canonical check for `RespectForPerson1907`. -/
def RespectForPerson1907.isCanonical (r : RespectForPerson1907) : Bool :=
  r.presupposesRespectForPerson &&
  r.authoritiesRespectFundamentalRights &&
  r.permitsVocationFulfillment &&
  r.guaranteesConditionsForNaturalFreedoms

/--
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
Second pillar: social well-being and development; authorities arbitrate among
competing particular interests while securing access to essentials needed for
a truly human life.
-/
structure SocialDevelopment1908 where
  requiresGroupWellBeingAndDevelopment : Bool
  developmentEpitomeOfSocialDuties : Bool
  authorityArbitratesParticularInterests : Bool
  accessibleGoods : List EssentialLifeGood
  includesFood : .food ∈ accessibleGoods
  includesClothing : .clothing ∈ accessibleGoods
  includesHealth : .health ∈ accessibleGoods
  includesWork : .work ∈ accessibleGoods
  includesEducation : .educationAndCulture ∈ accessibleGoods
  includesInformation : .suitableInformation ∈ accessibleGoods
  includesFamilyRight : .familyFoundation ∈ accessibleGoods

/-- Canonical check for `SocialDevelopment1908`. -/
def SocialDevelopment1908.isCanonical (s : SocialDevelopment1908) : Bool :=
  s.requiresGroupWellBeingAndDevelopment &&
  s.developmentEpitomeOfSocialDuties &&
  s.authorityArbitratesParticularInterests

/--
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Third pillar: peace as the stability and security of a just order, secured
through morally permissible measures and grounding personal and collective
self-defense constrained by double-effect boundaries.
-/
structure PeaceAndDefense1909 where
  requiresJustOrderStabilityAndSecurity : Bool
  securityViaMorallyAcceptableMeans : Bool
  groundsPersonalDefenseRight : Bool
  groundsCollectiveDefenseRight : Bool
  defenseDoubleEffect : DoubleEffectBoundary

/-- Canonical check for `PeaceAndDefense1909`. -/
def PeaceAndDefense1909.isCanonical (p : PeaceAndDefense1909) : Bool :=
  p.requiresJustOrderStabilityAndSecurity &&
  p.securityViaMorallyAcceptableMeans &&
  p.groundsPersonalDefenseRight &&
  p.groundsCollectiveDefenseRight &&
  p.defenseDoubleEffect.isAdmissible

/--
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
Every human grouping holds a recognizable shared good, realized most fully
within the political community where the state protects civil society,
citizens, and intermediary associations.
-/
structure PoliticalCommunityRole1910 where
  eachCommunityPossessesCommonGood : Bool
  mostCompleteInPoliticalCommunity : Bool
  stateDefendsAndPromotesCivilSocietyGood : Bool
  protectsCitizens : Bool
  protectsIntermediateBodies : Bool

/-- Canonical check for `PoliticalCommunityRole1910`. -/
def PoliticalCommunityRole1910.isCanonical (p : PoliticalCommunityRole1910) : Bool :=
  p.eachCommunityPossessesCommonGood &&
  p.mostCompleteInPoliticalCommunity &&
  p.stateDefendsAndPromotesCivilSocietyGood &&
  p.protectsCitizens &&
  p.protectsIntermediateBodies

/--
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
Growing planetary interdependence and equal natural dignity across one human
family entail a universal common good, calling for global institutional
coordination across humanitarian needs.
-/
structure UniversalCommonGood1911 where
  globalInterdependenceIncreasing : Bool
  humanFamilyUnitedWithEqualDignity : Bool
  impliesUniversalCommonGood : Bool → Bool → Bool
  universalGoodAffirmed :
    impliesUniversalCommonGood globalInterdependenceIncreasing
      humanFamilyUnitedWithEqualDignity = true
  callsForCommunityOfNationsOrganization : Bool
  addressedDomains : List GlobalAidDomain
  coversNutrition : .nutrition ∈ addressedDomains
  coversHygiene : .hygiene ∈ addressedDomains
  coversSchooling : .schooling ∈ addressedDomains
  coversRefugees : .refugeeRelief ∈ addressedDomains
  coversMigrantFamilies : .migrantFamilySupport ∈ addressedDomains

/-- Canonical check for `UniversalCommonGood1911`. -/
def UniversalCommonGood1911.isCanonical (u : UniversalCommonGood1911) : Bool :=
  u.globalInterdependenceIncreasing &&
  u.humanFamilyUnitedWithEqualDignity &&
  u.callsForCommunityOfNationsOrganization

/--
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
The common good serves the advancement of persons: things remain subordinate
to persons, never inverted, within an order resting on truth, justice, and love.
-/
structure PersonalistOrientation1912 where
  orientedTowardProgressOfPersons : Bool
  thingsSubordinateToPersons : Bool
  personsSubordinateToThings : Bool
  rejectsInversion : personsSubordinateToThings = false
  foundations : List SocialOrderFoundation
  foundedOnTruth : .truth ∈ foundations
  builtInJustice : .justice ∈ foundations
  animatedByLove : .love ∈ foundations

/-- Canonical check for `PersonalistOrientation1912`. -/
def PersonalistOrientation1912.isCanonical (p : PersonalistOrientation1912) : Bool :=
  p.orientedTowardProgressOfPersons &&
  p.thingsSubordinateToPersons &&
  !p.personsSubordinateToThings

/-! ### 5. Part III — Responsibility and Participation (`CCC 1913..1917`) -/

/--
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
Voluntary and generous involvement in social exchange; obligatory for every
person according to station and role, stemming directly from human dignity.
-/
structure ParticipationDuty1913 where
  Person : Type
  memberA : Person
  memberB : Person
  distinctMembers : memberA ≠ memberB
  voluntaryGenerousEngagement : Bool
  mustPromoteCommonGoodByRole : Person → Bool
  allBoundToParticipate : ∀ p : Person, mustPromoteCommonGoodByRole p = true
  inherentInPersonalDignity : Bool

/-- Canonical check for `ParticipationDuty1913`. -/
def ParticipationDuty1913.isCanonical (p : ParticipationDuty1913) : Bool :=
  p.voluntaryGenerousEngagement && p.inherentInPersonalDignity

/--
@provenance ccc_id=1914 span=0..258 register=R3_DEONTIC
Primary locus of participation lies in fulfilling one's personal spheres of
accountability such as family education and diligent labor.
-/
structure PersonalResponsibilitySpheres1914 where
  firstViaPersonalResponsibility : Bool
  initialSpheres : List ParticipationSphere
  includesFamilyEducation : .familyEducation ∈ initialSpheres
  includesConscientiousWork : .conscientiousWork ∈ initialSpheres
  servesOthersAndSociety : Bool

/-- Canonical check for `PersonalResponsibilitySpheres1914`. -/
def PersonalResponsibilitySpheres1914.isCanonical
    (p : PersonalResponsibilitySpheres1914) : Bool :=
  p.firstViaPersonalResponsibility && p.servesOthersAndSociety

/--
@provenance ccc_id=1915 span=0..318 register=R3_DEONTIC
Citizens ought to engage actively in public affairs whenever feasible; forms
vary culturally, honoring systems that enable broad free participation.
-/
structure ActivePublicParticipation1915 where
  activePublicRoleAsFarAsPossible : Bool
  variesByCountryAndCulture : Bool
  commendsBroadFreeParticipationSystems : Bool
  requiresGenuineFreedomClimate : Bool

/-- Canonical check for `ActivePublicParticipation1915`. -/
def ActivePublicParticipation1915.isCanonical
    (a : ActivePublicParticipation1915) : Bool :=
  a.activePublicRoleAsFarAsPossible &&
  a.variesByCountryAndCulture &&
  a.commendsBroadFreeParticipationSystems &&
  a.requiresGenuineFreedomClimate

/--
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Universal participation calls for ongoing interior renewal of social actors;
fraud and legal evasion violate justice and are condemned, while institutions
improving human living conditions merit active promotion.
-/
structure ConversionAndAntiFraud1916 where
  requiresRenewedConversion : Bool
  compatibleWithJustice : CivicComplianceMode → Bool
  lawfulModeJust : compatibleWithJustice .lawfulContribution = true
  fraudViolatesJustice : compatibleWithJustice .fraudAndEvasion = false
  condemnsFraudAndEvasion : Bool
  promotesLifeImprovingInstitutions : Bool

/-- Canonical check for `ConversionAndAntiFraud1916`. -/
def ConversionAndAntiFraud1916.isCanonical (c : ConversionAndAntiFraud1916) : Bool :=
  c.requiresRenewedConversion &&
  c.condemnsFraudAndEvasion &&
  c.promotesLifeImprovingInstitutions

/--
@provenance ccc_id=1917 span=0..409 register=R3_DEONTIC
Officeholders foster values building communal trust and mutual service;
participation starts in schooling and culture, entrusting humanity's future
to those imparting reasons for life and hope.
-/
structure ConfidenceAndEducation1917 where
  authorityStrengthensConfidenceValues : Bool
  encouragesServiceOfOthers : Bool
  channels : List CivicFormationChannel
  startsWithEducation : .education ∈ channels
  startsWithCulture : .culture ∈ channels
  providesReasonsForHope : .reasonsForHope ∈ channels

/-- Canonical check for `ConfidenceAndEducation1917`. -/
def ConfidenceAndEducation1917.isCanonical (c : ConfidenceAndEducation1917) : Bool :=
  c.authorityStrengthensConfidenceValues && c.encouragesServiceOfOthers

/-! ### 6. Unified Cluster Model (`CCC 1897..1917`) -/

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
Complete body model for `P3_11_ParticipationSocialLife` anchored on
`FormalCCC.Kernel.SocialJusticePrinciples` and `FormalCCC.Kernel.LawHierarchy`.
-/
structure ParticipationSocialLifeBody where
  socialJustice : SocialJusticePrinciples
  authority1897 : AuthorityDefinition1897
  community1898 : CommunityAuthority1898
  divineOrigin1899 : DivineOriginAuthority1899
  obedience1900 : ObedienceAndCivicPrayer1900
  regimes1901 : PoliticalRegimes1901
  moralLimit1902 : MoralLimitAndJustLaw1902
  legitimacy1903 : LegitimateExercise1903
  ruleOfLaw1904 : RuleOfLawBalance1904
  individualLink1905 : IndividualAndCommonGood1905
  commonGood1906 : CommonGoodDefinition1906
  respect1907 : RespectForPerson1907
  development1908 : SocialDevelopment1908
  peace1909 : PeaceAndDefense1909
  politicalRole1910 : PoliticalCommunityRole1910
  universalGood1911 : UniversalCommonGood1911
  personalist1912 : PersonalistOrientation1912
  participation1913 : ParticipationDuty1913
  personalSpheres1914 : PersonalResponsibilitySpheres1914
  publicActive1915 : ActivePublicParticipation1915
  antiFraud1916 : ConversionAndAntiFraud1916
  education1917 : ConfidenceAndEducation1917
  defenseSyncedWithKernel :
    peace1909.defenseDoubleEffect = socialJustice.legitimateDefenseBoundedByDoubleEffect

/-- Canonical predicate across all 21 body sections and the shared kernel singleton. -/
def ParticipationSocialLifeBody.isCanonical (m : ParticipationSocialLifeBody) : Bool :=
  m.socialJustice.isCanonical &&
  m.authority1897.isCanonical &&
  m.community1898.isCanonical &&
  m.divineOrigin1899.isCanonical &&
  m.obedience1900.isCanonical &&
  m.regimes1901.isCanonical &&
  m.moralLimit1902.isCanonical &&
  m.legitimacy1903.isCanonical &&
  m.ruleOfLaw1904.isCanonical &&
  m.individualLink1905.isCanonical &&
  m.commonGood1906.isCanonical &&
  m.respect1907.isCanonical &&
  m.development1908.isCanonical &&
  m.peace1909.isCanonical &&
  m.politicalRole1910.isCanonical &&
  m.universalGood1911.isCanonical &&
  m.personalist1912.isCanonical &&
  m.participation1913.isCanonical &&
  m.personalSpheres1914.isCanonical &&
  m.publicActive1915.isCanonical &&
  m.antiFraud1916.isCanonical &&
  m.education1917.isCanonical

/-! ### 7. Substantive Body & Kernel-Coherence Theorems -/

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
An unjust human statute violating natural law / moral order carries no binding
force in conscience (linking `LawHierarchy.unjust_human_law_not_morally_binding`),
classifies as violence rather than genuine law, and causes breakdown into abuse.
-/
theorem unjust_statute_not_binding_and_abuses_authority
    (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true)
    (x : m.legitimacy1903.Measure)
    (g : m.legitimacy1903.Group)
    (hunjust : m.legitimacy1903.contraryToMoralOrder x = true)
    (kernelBinding : Bool)
    (hlink : kernelBinding = true →
      m.moralLimit1902.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      false = true) :
    kernelBinding = false ∧
    m.moralLimit1902.classifyHumanLaw false = .unjustViolentEdict ∧
    m.legitimacy1903.bindsInConscience x = false ∧
    ¬ m.legitimacy1903.isLegitimateExercise x g ∧
    m.legitimacy1903.resultsInAbuse x := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have hml : m.moralLimit1902.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [MoralLimitAndJustLaw1902.isCanonical, Bool.and_eq_true] at hml
  have hkern : kernelBinding = false :=
    unjust_human_law_not_morally_binding m.moralLimit1902.lawHierarchy
      hml.1.1.1.1 false kernelBinding hlink rfl
  have hnoLicit : m.legitimacy1903.usesMorallyLicitMeans x = false :=
    m.legitimacy1903.immoralImpliesNoLicitMeans x hunjust
  refine ⟨hkern, m.moralLimit1902.contraryToRightReasonIsViolence,
    m.legitimacy1903.unjustMeasureNotBinding x hunjust, ?_,
    m.legitimacy1903.unjustMeasureCausesAbuse x hunjust⟩
  intro hleg
  have hlic := (m.legitimacy1903.legitimateIff x g).mp hleg
  rw [hnoLicit] at hlic
  cases hlic.2

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
Any regime violating natural law, public order, or fundamental personal rights
fails to realize the common good.
-/
theorem oppressive_regime_cannot_achieve_common_good
    (m : ParticipationSocialLifeBody)
    (r : GovernanceRegimeKind)
    (hbad : m.regimes1901.respectsNaturalLaw r = false ∨
      m.regimes1901.respectsPublicOrder r = false ∨
      m.regimes1901.respectsFundamentalRights r = false) :
    ¬ m.regimes1901.canAchieveCommonGood r :=
  m.regimes1901.oppressiveRegimeBlocked r hbad

/--
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Legitimate defense under `PeaceAndDefense1909` strictly rejects chosen evil
means via `DoubleEffectBoundary.chosen_evil_means_inadmissible` and synchronizes
with `SocialJusticePrinciples`.
-/
theorem legitimate_defense_forbids_evil_means
    (m : ParticipationSocialLifeBody)
    (hbad : m.socialJustice.legitimateDefenseBoundedByDoubleEffect.chosenObjectGoodOrNeutral = false ∨
      m.socialJustice.legitimateDefenseBoundedByDoubleEffect.goodEffectNotViaEvilMeans = false) :
    m.peace1909.defenseDoubleEffect.isAdmissible = false := by
  rw [m.defenseSyncedWithKernel]
  exact DoubleEffectBoundary.chosen_evil_means_inadmissible
    m.socialJustice.legitimateDefenseBoundedByDoubleEffect hbad

/--
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
@provenance ccc_id=1912 span=0..239 register=R3_DEONTIC
The social order forbids isolated individualism and strictly subordinates
material goods to human persons.
-/
theorem common_good_subordinates_things_to_persons_and_rejects_isolation
    (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) :
    m.individualLink1905.isolatedRetreatPermitted = false ∧
    m.personalist1912.thingsSubordinateToPersons = true ∧
    m.personalist1912.personsSubordinateToThings = false := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have hp : m.personalist1912.isCanonical = true := hcanon.1.1.1.1.1.2
  simp only [PersonalistOrientation1912.isCanonical, Bool.and_eq_true] at hp
  exact ⟨m.individualLink1905.forbidsIsolation, hp.1.2, m.personalist1912.rejectsInversion⟩

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1904 span=0..246 register=R3_DEONTIC
Rule of law holds sovereign law above arbitrary human will, rejecting despotism
and self-authenticating authority.
-/
theorem rule_of_law_rejects_despotism_and_arbitrary_will
    (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) :
    m.moralLimit1902.selfDerivesMoralLegitimacy = false ∧
    m.moralLimit1902.despoticActionPermitted = false ∧
    m.ruleOfLaw1904.lawIsSovereign = true ∧
    m.ruleOfLaw1904.arbitraryWillSovereign = false ∧
    m.ruleOfLaw1904.branchA ≠ m.ruleOfLaw1904.branchB := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have hrl : m.ruleOfLaw1904.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [RuleOfLawBalance1904.isCanonical, Bool.and_eq_true] at hrl
  exact ⟨m.moralLimit1902.notSelfAuthenticating, m.moralLimit1902.forbidsDespotism,
    hrl.1, m.ruleOfLaw1904.rejectsArbitraryWill, m.ruleOfLaw1904.distinctBranches⟩

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
Kernel coherence connecting `ParticipationSocialLifeBody` to
`SocialJusticePrinciples` property bounds, just wage, subsidiarity, and defense.
-/
theorem social_justice_kernel_coherence
    (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) :
    m.socialJustice.propertyMode ≠ .absolutePropertyUnbounded ∧
    m.socialJustice.propertyMode ≠ .universalDestination ∧
    m.socialJustice.justWageOwedInJustice = true ∧
    m.socialJustice.subsidiarityProtectsLowerCommunities = true ∧
    m.peace1909.defenseDoubleEffect.isAdmissible = true := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have hsj : m.socialJustice.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hblk := socialJustice_blocks_absolute_property_and_collectivism m.socialJustice
  have hjw := socialJustice_justWage_and_subsidiarity m.socialJustice hsj
  refine ⟨hblk.1, hblk.2, hjw.1, hjw.2.1, ?_⟩
  rw [m.defenseSyncedWithKernel]
  exact hjw.2.2

/--
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
Every member is bound to advance the common good according to role, while
fraud and evasion of societal duty are incompatible with justice.
-/
theorem fraud_violates_justice_in_participation
    (m : ParticipationSocialLifeBody)
    (p : m.participation1913.Person) :
    m.participation1913.mustPromoteCommonGoodByRole p = true ∧
    m.antiFraud1916.compatibleWithJustice .lawfulContribution = true ∧
    m.antiFraud1916.compatibleWithJustice .fraudAndEvasion = false :=
  ⟨m.participation1913.allBoundToParticipate p,
   m.antiFraud1916.lawfulModeJust,
   m.antiFraud1916.fraudViolatesJustice⟩

/--
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
Equal natural dignity and planetary interdependence yield a universal common
good requiring coordinated organization across the community of nations.
-/
theorem universal_common_good_follows_from_equal_dignity_and_interdependence
    (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) :
    m.universalGood1911.impliesUniversalCommonGood true true = true ∧
    m.universalGood1911.callsForCommunityOfNationsOrganization = true := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have hu : m.universalGood1911.isCanonical = true := hcanon.1.1.1.1.1.1.2
  simp only [UniversalCommonGood1911.isCanonical, Bool.and_eq_true] at hu
  have haff := m.universalGood1911.universalGoodAffirmed
  rw [hu.1.1, hu.1.2] at haff
  exact ⟨haff, hu.2⟩

/-! ### 8. *In Brief* Block `B55` (`CCC 1918..1927`) Entailments & Explicit Bridge Premises -/

/--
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
Summary propositions corresponding strictly to *In Brief* paragraphs `1918..1927`.
-/
def ib1918_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.divineOrigin1899.derivesFromGod = true ∧ m.divineOrigin1899.institutedByGod = true

/-- Summary proposition for `CCC 1919`. -/
def ib1919_prop (m : ParticipationSocialLifeBody) : Prop :=
  (∀ c : m.community1898.Community, m.community1898.everyCommunityNeedsAuthority c) ∧
  m.community1898.roleEnsuresCommonGood = true ∧
  m.community1898.necessaryForStateUnity = true

/-- Summary proposition for `CCC 1920`. -/
def ib1920_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.community1898.groundedInHumanNature = true ∧
  m.regimes1901.authorityInGodEstablishedOrder = true

/-- Summary proposition for `CCC 1921`. -/
def ib1921_prop (m : ParticipationSocialLifeBody) : Prop :=
  ∀ (x : m.legitimacy1903.Measure) (g : m.legitimacy1903.Group),
    m.legitimacy1903.isLegitimateExercise x g ↔
      m.legitimacy1903.seeksCommonGoodOfGroup x g = true ∧
      m.legitimacy1903.usesMorallyLicitMeans x = true

/-- Summary proposition for `CCC 1922`. -/
def ib1922_prop (m : ParticipationSocialLifeBody) : Prop :=
  ∀ r : GovernanceRegimeKind,
    m.regimes1901.regimeMorallyAcceptable r ↔ m.regimes1901.servesLegitimateGood r = true

/-- Summary proposition for `CCC 1923`. -/
def ib1923_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.moralLimit1902.despoticActionPermitted = false ∧
  m.moralLimit1902.actsAsMoralForceOfFreedomAndResponsibility = true ∧
  m.respect1907.guaranteesConditionsForNaturalFreedoms = true

/-- Summary proposition for `CCC 1924`. -/
def ib1924_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.commonGood1906.socialConditionsForFulfillment = true ∧
  m.commonGood1906.coversBothGroupsAndIndividuals = true

/-- Summary proposition for `CCC 1925`. -/
def ib1925_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.commonGood1906.essentialElements.length = 3 ∧
  m.respect1907.authoritiesRespectFundamentalRights = true ∧
  m.development1908.requiresGroupWellBeingAndDevelopment = true ∧
  m.peace1909.requiresJustOrderStabilityAndSecurity = true

/-- Summary proposition for `CCC 1926`. -/
def ib1926_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.participation1913.inherentInPersonalDignity = true ∧
  (∀ p : m.participation1913.Person, m.participation1913.mustPromoteCommonGoodByRole p = true) ∧
  m.antiFraud1916.promotesLifeImprovingInstitutions = true

/-- Summary proposition for `CCC 1927`. -/
def ib1927_prop (m : ParticipationSocialLifeBody) : Prop :=
  m.politicalRole1910.stateDefendsAndPromotesCivilSocietyGood = true ∧
  m.universalGood1911.callsForCommunityOfNationsOrganization = true

/--
@provenance ccc_id=1919 span=0..72 register=R3_DEONTIC
@provenance ccc_id=1920 span=0..141 register=R3_DEONTIC
@provenance ccc_id=1921 span=0..141 register=R3_DEONTIC
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Explicitly isolated unstated background links surfacing subtle phrasing shifts
between body `1897..1917` and *In Brief* block `B55` (`1918..1927`).
-/
structure BridgePremisesB55 (m : ParticipationSocialLifeBody) where
  bp1919_endureAndDevelopFromUnityAndCommonGood :
    m.community1898.necessaryForStateUnity = true →
    m.community1898.roleEnsuresCommonGood = true →
    Prop
  bp1919_holds :
    ∀ h1 h2, bp1919_endureAndDevelopFromUnityAndCommonGood h1 h2
  bp1920_publicAuthoritySharesHumanNatureOrigin :
    m.community1898.groundedInHumanNature = true →
    m.regimes1901.authorityInGodEstablishedOrder = true →
    Prop
  bp1920_holds :
    ∀ h1 h2, bp1920_publicAuthoritySharesHumanNatureOrigin h1 h2
  bp1921_groupConcernedSpecializesToSociety :
    m.legitimacy1903.Group → Prop
  bp1923_politicalAuthorityBoundByGeneralMoralLimits :
    m.moralLimit1902.despoticActionPermitted = false →
    m.respect1907.guaranteesConditionsForNaturalFreedoms = true →
    Prop
  bp1923_holds :
    ∀ h1 h2, bp1923_politicalAuthorityBoundByGeneralMoralLimits h1 h2
  bp1925_developmentCoversSpiritualAndTemporalGoods :
    m.development1908.requiresGroupWellBeingAndDevelopment = true →
    Prop
  bp1925_holds :
    ∀ h, bp1925_developmentCoversSpiritualAndTemporalGoods h
  bp1926_institutionalPromotionDistributedToEveryone :
    m.antiFraud1916.promotesLifeImprovingInstitutions = true →
    ∀ _ : m.participation1913.Person, Prop
  bp1926_holds :
    ∀ h p, bp1926_institutionalPromotionDistributedToEveryone h p
  bp1927_communityOfNationsMeansInternationalLevel :
    m.universalGood1911.callsForCommunityOfNationsOrganization = true →
    Prop
  bp1927_holds :
    ∀ h, bp1927_communityOfNationsMeansInternationalLevel h

/--
@provenance ccc_id=1899 span=0..327 register=R3_DEONTIC
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
Direct entailment of `CCC 1918` from `CCC 1899` (no bridge premise needed).
-/
theorem entailment_ib1918 (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) : ib1918_prop m := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1899 : m.divineOrigin1899.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [DivineOriginAuthority1899.isCanonical, Bool.and_eq_true] at h1899
  exact ⟨h1899.1.1.1, h1899.1.1.2⟩

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
@provenance ccc_id=1919 span=0..72 register=R3_DEONTIC
Entailment of `CCC 1919` from `CCC 1898` with explicit bridge premise `bp1919`.
-/
theorem entailment_ib1919 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1919_prop m ∧
    bp.bp1919_endureAndDevelopFromUnityAndCommonGood
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1898 := hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        simp only [CommunityAuthority1898.isCanonical, Bool.and_eq_true] at h1898
        exact h1898.1.2)
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1898 := hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        simp only [CommunityAuthority1898.isCanonical, Bool.and_eq_true] at h1898
        exact h1898.2) := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1898 : m.community1898.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [CommunityAuthority1898.isCanonical, Bool.and_eq_true] at h1898
  exact ⟨⟨m.community1898.authorityRequiredForAll, h1898.2, h1898.1.2⟩,
    bp.bp1919_holds h1898.1.2 h1898.2⟩

/--
@provenance ccc_id=1898 span=0..226 register=R3_DEONTIC
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1920 span=0..141 register=R3_DEONTIC
Entailment of `CCC 1920` from `CCC 1898` and `CCC 1901` with explicit bridge premise `bp1920`.
-/
theorem entailment_ib1920 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1920_prop m ∧
    bp.bp1920_publicAuthoritySharesHumanNatureOrigin
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1898 := hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        simp only [CommunityAuthority1898.isCanonical, Bool.and_eq_true] at h1898
        exact h1898.1.1)
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1901 := hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        simp only [PoliticalRegimes1901.isCanonical, Bool.and_eq_true] at h1901
        exact h1901.2) := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1898 : m.community1898.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h1901 : m.regimes1901.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [CommunityAuthority1898.isCanonical, Bool.and_eq_true] at h1898
  simp only [PoliticalRegimes1901.isCanonical, Bool.and_eq_true] at h1901
  exact ⟨⟨h1898.1.1, h1901.2⟩, bp.bp1920_holds h1898.1.1 h1901.2⟩

/--
@provenance ccc_id=1903 span=0..363 register=R3_DEONTIC
@provenance ccc_id=1921 span=0..141 register=R3_DEONTIC
Entailment of `CCC 1921` directly from `CCC 1903` (bridge `bp1921` notes society specialization).
-/
theorem entailment_ib1921 (m : ParticipationSocialLifeBody) : ib1921_prop m :=
  m.legitimacy1903.legitimateIff

/--
@provenance ccc_id=1901 span=0..496 register=R3_DEONTIC
@provenance ccc_id=1922 span=0..104 register=R3_DEONTIC
Direct entailment of `CCC 1922` from `CCC 1901` (no bridge premise needed).
-/
theorem entailment_ib1922 (m : ParticipationSocialLifeBody) : ib1922_prop m :=
  m.regimes1901.acceptabilityCondition

/--
@provenance ccc_id=1902 span=0..468 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1923 span=0..137 register=R3_DEONTIC
Entailment of `CCC 1923` from `CCC 1902` and `CCC 1907` with explicit bridge premise `bp1923`.
-/
theorem entailment_ib1923 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1923_prop m ∧
    bp.bp1923_politicalAuthorityBoundByGeneralMoralLimits
      m.moralLimit1902.forbidsDespotism
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1907 := hcanon.1.1.1.1.1.1.1.1.1.1.2
        simp only [RespectForPerson1907.isCanonical, Bool.and_eq_true] at h1907
        exact h1907.2) := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1902 : m.moralLimit1902.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h1907 : m.respect1907.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.2
  simp only [MoralLimitAndJustLaw1902.isCanonical, Bool.and_eq_true] at h1902
  simp only [RespectForPerson1907.isCanonical, Bool.and_eq_true] at h1907
  exact ⟨⟨m.moralLimit1902.forbidsDespotism, h1902.1.2, h1907.2⟩,
    bp.bp1923_holds m.moralLimit1902.forbidsDespotism h1907.2⟩

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1924 span=0..183 register=R3_DEONTIC
Direct entailment of `CCC 1924` from `CCC 1906` (no bridge premise needed).
-/
theorem entailment_ib1924 (m : ParticipationSocialLifeBody)
    (hcanon : m.isCanonical = true) : ib1924_prop m := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1906 : m.commonGood1906.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [CommonGoodDefinition1906.isCanonical, Bool.and_eq_true] at h1906
  exact ⟨h1906.1.1.1.1, h1906.1.1.1.2⟩

/--
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1925 span=0..255 register=R3_DEONTIC
Entailment of `CCC 1925` from `CCC 1906..1909` with explicit bridge premise `bp1925`
marking the spiritual-and-temporal goods expansion.
-/
theorem entailment_ib1925 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1925_prop m ∧
    bp.bp1925_developmentCoversSpiritualAndTemporalGoods
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1908 := hcanon.1.1.1.1.1.1.1.1.1.2
        simp only [SocialDevelopment1908.isCanonical, Bool.and_eq_true] at h1908
        exact h1908.1.1) := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1907 : m.respect1907.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.1.2
  have h1908 : m.development1908.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.1.2
  have h1909 : m.peace1909.isCanonical = true :=
    hcanon.1.1.1.1.1.1.1.1.2
  simp only [RespectForPerson1907.isCanonical, Bool.and_eq_true] at h1907
  simp only [SocialDevelopment1908.isCanonical, Bool.and_eq_true] at h1908
  simp only [PeaceAndDefense1909.isCanonical, Bool.and_eq_true] at h1909
  exact ⟨⟨m.commonGood1906.exactlyThreeElements, h1907.1.1.2, h1908.1.1, h1909.1.1.1.1⟩,
    bp.bp1925_holds h1908.1.1⟩

/--
@provenance ccc_id=1913 span=0..264 register=R3_DEONTIC
@provenance ccc_id=1916 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1926 span=0..179 register=R3_DEONTIC
Entailment of `CCC 1926` from `CCC 1913` and `CCC 1916` with explicit bridge premise `bp1926`
distributing institutional creation/support to every person.
-/
theorem entailment_ib1926 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1926_prop m ∧
    ∀ p : m.participation1913.Person,
      bp.bp1926_institutionalPromotionDistributedToEveryone
        (by
          simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
          have h1916 := hcanon.1.2
          simp only [ConversionAndAntiFraud1916.isCanonical, Bool.and_eq_true] at h1916
          exact h1916.2) p := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1913 : m.participation1913.isCanonical = true := hcanon.1.1.1.1.2
  have h1916 : m.antiFraud1916.isCanonical = true := hcanon.1.2
  simp only [ParticipationDuty1913.isCanonical, Bool.and_eq_true] at h1913
  simp only [ConversionAndAntiFraud1916.isCanonical, Bool.and_eq_true] at h1916
  exact ⟨⟨h1913.2, m.participation1913.allBoundToParticipate, h1916.2⟩,
    fun p => bp.bp1926_holds h1916.2 p⟩

/--
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
@provenance ccc_id=1911 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Entailment of `CCC 1927` from `CCC 1910` and `CCC 1911` with explicit bridge premise `bp1927`.
-/
theorem entailment_ib1927 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1927_prop m ∧
    bp.bp1927_communityOfNationsMeansInternationalLevel
      (by
        simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
        have h1911 := hcanon.1.1.1.1.1.1.2
        simp only [UniversalCommonGood1911.isCanonical, Bool.and_eq_true] at h1911
        exact h1911.2) := by
  simp only [ParticipationSocialLifeBody.isCanonical, Bool.and_eq_true] at hcanon
  have h1910 : m.politicalRole1910.isCanonical = true := hcanon.1.1.1.1.1.1.1.2
  have h1911 : m.universalGood1911.isCanonical = true := hcanon.1.1.1.1.1.1.2
  simp only [PoliticalCommunityRole1910.isCanonical, Bool.and_eq_true] at h1910
  simp only [UniversalCommonGood1911.isCanonical, Bool.and_eq_true] at h1911
  exact ⟨⟨h1910.1.1.2, h1911.2⟩, bp.bp1927_holds h1911.2⟩

/--
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Aggregate *In Brief* block `B55` entailment joining all ten summaries `1918..1927`.
-/
theorem entailment_block_B55 (m : ParticipationSocialLifeBody)
    (bp : BridgePremisesB55 m)
    (hcanon : m.isCanonical = true) :
    ib1918_prop m ∧ ib1919_prop m ∧ ib1920_prop m ∧ ib1921_prop m ∧ ib1922_prop m ∧
    ib1923_prop m ∧ ib1924_prop m ∧ ib1925_prop m ∧ ib1926_prop m ∧ ib1927_prop m :=
  ⟨entailment_ib1918 m hcanon,
   (entailment_ib1919 m bp hcanon).1,
   (entailment_ib1920 m bp hcanon).1,
   entailment_ib1921 m,
   entailment_ib1922 m,
   (entailment_ib1923 m bp hcanon).1,
   entailment_ib1924 m hcanon,
   (entailment_ib1925 m bp hcanon).1,
   (entailment_ib1926 m bp hcanon).1,
   (entailment_ib1927 m bp hcanon).1⟩

/-! ### 9. Non-Degenerate Constructive Satisfiability Witness -/

private inductive SampleOfficeHolder where
  | legislature
  | judiciary
  deriving DecidableEq, Repr

private inductive SampleCitizen where
  | citizenOne
  | citizenTwo
  deriving DecidableEq, Repr

private inductive SampleCommunity where
  | familyUnit
  | municipality
  | civilNation
  deriving DecidableEq, Repr

private inductive SampleMeasure where
  | justStatute
  | unjustDecree
  deriving DecidableEq, Repr

private inductive SampleBranch where
  | executive
  | legislative
  deriving DecidableEq, Repr

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel
    eternalLaw := .eternalLaw
    naturalLaw := .naturalLaw
    oldLaw := .oldLaw
    newLaw := .newLaw
    eternalNeNatural := by intro h; cases h
    naturalNeOld := by intro h; cases h
    oldNeNew := by intro h; cases h
    eternalNeOld := by intro h; cases h
    eternalNeNew := by intro h; cases h
    naturalNeNew := by intro h; cases h
    naturalParticipatesInEternal := true
    naturalUniversalImmutable := true
    newLawFulfilsOldLaw := true
    newLawIsLawOfGraceAndCharity := true
    humanLawBindingIffConsistentWithNatural := true }

private def sampleSocialJustice : SocialJusticePrinciples :=
  { commonGoodHasThreeElements := true
    subsidiarityProtectsLowerCommunities := true
    solidarityUnitesHumanFamily := true
    authorityDerivesFromMoralOrder := true
    propertyMode := .privatePropertySubordinated
    propertySubordinatedToUniversalDestination := rfl
    privatePropertyLegitimateYetNotAbsolute := true
    deathPenaltyInadmissibleInModernContext := true
    justWageOwedInJustice := true
    legitimateDefenseBoundedByDoubleEffect :=
      { chosenObjectGoodOrNeutral := true
        evilEffectUnintendedSideEffect := true
        goodEffectNotViaEvilMeans := true
        proportionatelyGraveReason := true } }

/--
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1918 span=0..113 register=R3_DEONTIC
@provenance ccc_id=1927 span=0..190 register=R3_DEONTIC
Constructive non-degenerate satisfiability witness for `ParticipationSocialLifeBody`
and all ten *In Brief* block `B55` summary propositions.
-/
theorem participationSocialLifeBody_satisfiable :
    ∃ m : ParticipationSocialLifeBody,
      Nonempty (BridgePremisesB55 m) ∧
      m.isCanonical = true ∧
      m.authority1897.primaryHolder ≠ m.authority1897.secondaryHolder ∧
      m.ruleOfLaw1904.branchA ≠ m.ruleOfLaw1904.branchB ∧
      m.participation1913.memberA ≠ m.participation1913.memberB ∧
      m.socialJustice.propertyMode ≠ .absolutePropertyUnbounded ∧
      (ib1918_prop m ∧ ib1919_prop m ∧ ib1920_prop m ∧ ib1921_prop m ∧ ib1922_prop m ∧
       ib1923_prop m ∧ ib1924_prop m ∧ ib1925_prop m ∧ ib1926_prop m ∧ ib1927_prop m) := by
  let m : ParticipationSocialLifeBody :=
    { socialJustice := sampleSocialJustice
      authority1897 :=
        { Holder := SampleOfficeHolder
          Citizen := SampleCitizen
          primaryHolder := .legislature
          secondaryHolder := .judiciary
          distinctHolders := by intro h; cases h
          requiresLegitimateAuthorityForOrder := true
          requiresLegitimateAuthorityForProsperity := true
          preservesInstitutions := fun _ => true
          caresForGoodOfAll := fun _ => true
          canEnactLaws := fun | .legislature => true | .judiciary => false
          canIssueDirectives := fun _ => true
          expectsObedience := fun _ _ => true
          holderExercisesFullCompetence := ⟨rfl, rfl, rfl, rfl⟩ }
      community1898 :=
        { Community := SampleCommunity
          everyCommunityNeedsAuthority := fun c =>
            c = .familyUnit ∨ c = .municipality ∨ c = .civilNation
          authorityRequiredForAll := by
            intro c
            cases c <;> simp
          groundedInHumanNature := true
          necessaryForStateUnity := true
          roleEnsuresCommonGood := true }
      divineOrigin1899 :=
        { derivesFromGod := true
          institutedByGod := true
          subjectionRequiredForMoralOrder := true
          resistingLegitimateOrdinanceIncursJudgment := true }
      obedience1900 :=
        { owesDueHonor := true
          owesRespectToOfficeholders := true
          owesMeritedGratitudeAndGoodwill := true
          prayerPetitions :=
            [.healthAndStability, .peaceAndConcord, .blamelessExercise, .pleasingCounsel]
          includesHealthStability := by simp
          includesPeaceConcord := by simp
          includesBlamelessExercise := by simp
          includesPleasingCounsel := by simp }
      regimes1901 :=
        { citizensFreelyChooseRegimeAndRulers := true
          servesLegitimateGood := fun
            | .coerciveTyranny => false
            | _ => true
          respectsNaturalLaw := fun
            | .coerciveTyranny => false
            | _ => true
          respectsPublicOrder := fun
            | .coerciveTyranny => false
            | _ => true
          respectsFundamentalRights := fun
            | .coerciveTyranny => false
            | _ => true
          regimeMorallyAcceptable := fun r => r ≠ .coerciveTyranny
          acceptabilityCondition := by
            intro r
            cases r <;> simp
          canAchieveCommonGood := fun r => r ≠ .coerciveTyranny
          oppressiveRegimeBlocked := by
            intro r hbad hcan
            cases r <;> simp at hbad hcan
          authorityInGodEstablishedOrder := true }
      moralLimit1902 :=
        { lawHierarchy := sampleLawHierarchy
          selfDerivesMoralLegitimacy := false
          notSelfAuthenticating := rfl
          despoticActionPermitted := false
          forbidsDespotism := rfl
          actsAsMoralForceOfFreedomAndResponsibility := true
          classifyHumanLaw := fun
            | true => .genuineJustLaw
            | false => .unjustViolentEdict
          conformsToRightReasonIsLaw := rfl
          contraryToRightReasonIsViolence := rfl
          participatesInEternalLaw := true }
      legitimacy1903 :=
        { Group := SampleCommunity
          Measure := SampleMeasure
          seeksCommonGoodOfGroup := fun
            | .justStatute, _ => true
            | .unjustDecree, _ => false
          usesMorallyLicitMeans := fun
            | .justStatute => true
            | .unjustDecree => false
          contraryToMoralOrder := fun
            | .justStatute => false
            | .unjustDecree => true
          isLegitimateExercise := fun x _ => x = .justStatute
          legitimateIff := by
            intro x g
            cases x <;> simp
          bindsInConscience := fun
            | .justStatute => true
            | .unjustDecree => false
          unjustMeasureNotBinding := by
            intro x h
            cases x <;> simp at h ⊢
          resultsInAbuse := fun x => x = .unjustDecree
          unjustMeasureCausesAbuse := by
            intro x h
            cases x <;> simp at h ⊢
          immoralImpliesNoLicitMeans := by
            intro x h
            cases x <;> simp at h ⊢ }
      ruleOfLaw1904 :=
        { PowerBranch := SampleBranch
          branchA := .executive
          branchB := .legislative
          distinctBranches := by intro h; cases h
          balancedByOtherPowers := fun _ => true
          boundedSphereOfResponsibility := fun _ => true
          branchesBalanced := ⟨rfl, rfl⟩
          branchesBounded := ⟨rfl, rfl⟩
          lawIsSovereign := true
          arbitraryWillSovereign := false
          rejectsArbitraryWill := rfl }
      individualLink1905 :=
        { individualGoodLinkedToCommonGood := true
          commonGoodDefinedRelativeToPerson := true
          isolatedRetreatPermitted := false
          forbidsIsolation := rfl
          callsForJointPursuit := true }
      commonGood1906 :=
        { socialConditionsForFulfillment := true
          coversBothGroupsAndIndividuals := true
          concernsLifeOfAll := true
          callsForPrudenceFromEach := true
          callsForGreaterPrudenceFromAuthority := true
          essentialElements := [.respectForPerson, .socialDevelopment, .peaceAndJustSecurity]
          hasRespectElement := by simp
          hasDevelopmentElement := by simp
          hasPeaceElement := by simp
          exactlyThreeElements := rfl }
      respect1907 :=
        { presupposesRespectForPerson := true
          authoritiesRespectFundamentalRights := true
          permitsVocationFulfillment := true
          protectedFreedoms :=
            [.soundConscienceAction, .personalPrivacy, .rightfulReligiousLiberty]
          protectsConscience := by simp
          protectsPrivacy := by simp
          protectsReligion := by simp
          guaranteesConditionsForNaturalFreedoms := true }
      development1908 :=
        { requiresGroupWellBeingAndDevelopment := true
          developmentEpitomeOfSocialDuties := true
          authorityArbitratesParticularInterests := true
          accessibleGoods :=
            [.food, .clothing, .health, .work, .educationAndCulture,
             .suitableInformation, .familyFoundation]
          includesFood := by simp
          includesClothing := by simp
          includesHealth := by simp
          includesWork := by simp
          includesEducation := by simp
          includesInformation := by simp
          includesFamilyRight := by simp }
      peace1909 :=
        { requiresJustOrderStabilityAndSecurity := true
          securityViaMorallyAcceptableMeans := true
          groundsPersonalDefenseRight := true
          groundsCollectiveDefenseRight := true
          defenseDoubleEffect := sampleSocialJustice.legitimateDefenseBoundedByDoubleEffect }
      politicalRole1910 :=
        { eachCommunityPossessesCommonGood := true
          mostCompleteInPoliticalCommunity := true
          stateDefendsAndPromotesCivilSocietyGood := true
          protectsCitizens := true
          protectsIntermediateBodies := true }
      universalGood1911 :=
        { globalInterdependenceIncreasing := true
          humanFamilyUnitedWithEqualDignity := true
          impliesUniversalCommonGood := fun a b => a && b
          universalGoodAffirmed := rfl
          callsForCommunityOfNationsOrganization := true
          addressedDomains :=
            [.nutrition, .hygiene, .schooling, .refugeeRelief, .migrantFamilySupport]
          coversNutrition := by simp
          coversHygiene := by simp
          coversSchooling := by simp
          coversRefugees := by simp
          coversMigrantFamilies := by simp }
      personalist1912 :=
        { orientedTowardProgressOfPersons := true
          thingsSubordinateToPersons := true
          personsSubordinateToThings := false
          rejectsInversion := rfl
          foundations := [.truth, .justice, .love]
          foundedOnTruth := by simp
          builtInJustice := by simp
          animatedByLove := by simp }
      participation1913 :=
        { Person := SampleCitizen
          memberA := .citizenOne
          memberB := .citizenTwo
          distinctMembers := by intro h; cases h
          voluntaryGenerousEngagement := true
          mustPromoteCommonGoodByRole := fun _ => true
          allBoundToParticipate := fun _ => rfl
          inherentInPersonalDignity := true }
      personalSpheres1914 :=
        { firstViaPersonalResponsibility := true
          initialSpheres := [.familyEducation, .conscientiousWork]
          includesFamilyEducation := by simp
          includesConscientiousWork := by simp
          servesOthersAndSociety := true }
      publicActive1915 :=
        { activePublicRoleAsFarAsPossible := true
          variesByCountryAndCulture := true
          commendsBroadFreeParticipationSystems := true
          requiresGenuineFreedomClimate := true }
      antiFraud1916 :=
        { requiresRenewedConversion := true
          compatibleWithJustice := fun
            | .lawfulContribution => true
            | .fraudAndEvasion => false
          lawfulModeJust := rfl
          fraudViolatesJustice := rfl
          condemnsFraudAndEvasion := true
          promotesLifeImprovingInstitutions := true }
      education1917 :=
        { authorityStrengthensConfidenceValues := true
          encouragesServiceOfOthers := true
          channels := [.education, .culture, .reasonsForHope]
          startsWithEducation := by simp
          startsWithCulture := by simp
          providesReasonsForHope := by simp }
      defenseSyncedWithKernel := rfl }
  let bp : BridgePremisesB55 m :=
    { bp1919_endureAndDevelopFromUnityAndCommonGood := fun _ _ =>
        m.community1898.necessaryForStateUnity = true ∧
        m.community1898.roleEnsuresCommonGood = true
      bp1919_holds := fun h1 h2 => ⟨h1, h2⟩
      bp1920_publicAuthoritySharesHumanNatureOrigin := fun _ _ =>
        m.community1898.groundedInHumanNature = true ∧
        m.regimes1901.authorityInGodEstablishedOrder = true
      bp1920_holds := fun h1 h2 => ⟨h1, h2⟩
      bp1921_groupConcernedSpecializesToSociety := fun g => g = .civilNation
      bp1923_politicalAuthorityBoundByGeneralMoralLimits := fun _ _ =>
        m.moralLimit1902.despoticActionPermitted = false ∧
        m.respect1907.guaranteesConditionsForNaturalFreedoms = true
      bp1923_holds := fun h1 h2 => ⟨h1, h2⟩
      bp1925_developmentCoversSpiritualAndTemporalGoods := fun _ =>
        m.development1908.requiresGroupWellBeingAndDevelopment = true
      bp1925_holds := fun h => h
      bp1926_institutionalPromotionDistributedToEveryone := fun _ p =>
        m.antiFraud1916.promotesLifeImprovingInstitutions = true ∧
        m.participation1913.mustPromoteCommonGoodByRole p = true
      bp1926_holds := fun h p => ⟨h, m.participation1913.allBoundToParticipate p⟩
      bp1927_communityOfNationsMeansInternationalLevel := fun _ =>
        m.universalGood1911.callsForCommunityOfNationsOrganization = true
      bp1927_holds := fun h => h }
  have hcoherence := social_justice_kernel_coherence m rfl
  exact ⟨m, ⟨bp⟩, rfl, m.authority1897.distinctHolders, m.ruleOfLaw1904.distinctBranches,
    m.participation1913.distinctMembers, hcoherence.1, entailment_block_B55 m bp rfl⟩

end FormalCCC.BlindA.Pillar3.ParticipationSocialLife
