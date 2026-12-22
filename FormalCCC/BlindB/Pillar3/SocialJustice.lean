import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track B independent formalization of Pillar 3, Chapter 2, Article 3:
Social Justice (paragraphs 1928..1948; summary block B56: 1943..1948).

Formalizes social-justice prerequisites, creature-grounded human rights and moral
legitimacy, neighbor-respect and enemy-love distinctions, personal equality vs.
prohibited discrimination, providential diversity vs. sinful disparity,
multi-tiered solidarity, a non-vacuous structural anchor for pastoral paragraph
1942, and summary entailments over B56 with explicit bridge premises.
-/

namespace FormalCCC.BlindB.Pillar3.SocialJustice

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Enumerated Domains and Cardinality Facts -/

/-! @provenance ccc_id=1928 span=0..251 register=R3_DEONTIC -/
/-- Bearers eligible to receive what corresponds to their nature and calling. -/
inductive SocialSubject where
  | individualPerson
  | intermediateAssociation
  deriving DecidableEq, Repr, BEq

theorem socialSubject_distinct :
    SocialSubject.individualPerson ≠ SocialSubject.intermediateAssociation := by
  intro h; cases h

/-! @provenance ccc_id=1930 span=0..590 register=R3_DEONTIC -/
/-- Basis upon which civic power claims obedience from subjects. -/
inductive AuthorityBasis where
  | creatureDignityRights
  | coercionAndViolence
  deriving DecidableEq, Repr, BEq

theorem authorityBasis_distinct :
    AuthorityBasis.creatureDignityRights ≠ AuthorityBasis.coercionAndViolence := by
  intro h; cases h

/-- Distinguishes authentic creature-rooted entitlements from spurious demands. -/
inductive RightClaimKind where
  | authenticCreatureRight
  | spuriousClaim
  deriving DecidableEq, Repr, BEq

theorem rightClaimKind_distinct :
    RightClaimKind.authenticCreatureRight ≠ RightClaimKind.spuriousClaim := by
  intro h; cases h

/-! @provenance ccc_id=1931 span=0..517 register=R3_DEONTIC -/
/-! @provenance ccc_id=1932 span=0..240 register=R3_DEONTIC -/
/-! @provenance ccc_id=1933 span=0..382 register=R3_DEONTIC -/
/-- Scope of persons encompassed by fraternal neighbor-service duties. -/
inductive NeighborCategory where
  | ordinaryNeighbor
  | disadvantagedLeast
  | differingConviction
  | offendingEnemy
  deriving DecidableEq, Repr, BEq

def allNeighborCategories : List NeighborCategory :=
  [.ordinaryNeighbor, .disadvantagedLeast, .differingConviction, .offendingEnemy]

theorem allNeighborCategories_length : allNeighborCategories.length = 4 := rfl

theorem allNeighborCategories_nodup : allNeighborCategories.Nodup := by decide

/-- Stances toward an adversary separating person-love from evil-rejection. -/
inductive EnemyStance where
  | forgiveAndLovePerson
  | opposeEvilDeed
  | hatePerson
  deriving DecidableEq, Repr, BEq

/-- Compatibility with Gospel liberation: person-hatred is excluded, rejecting evil is permitted. -/
def EnemyStance.compatibleWithGospel : EnemyStance → Bool
  | .forgiveAndLovePerson => true
  | .opposeEvilDeed => true
  | .hatePerson => false

theorem enemyStance_pairwise_distinct :
    EnemyStance.forgiveAndLovePerson ≠ .opposeEvilDeed ∧
    EnemyStance.opposeEvilDeed ≠ .hatePerson ∧
    EnemyStance.forgiveAndLovePerson ≠ .hatePerson := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY -/
/-- Ontological and salvific pillars grounding equal dignity across humanity. -/
inductive EqualityFoundation where
  | divineImageCreation
  | rationalSoulEndowment
  | sharedNatureAndOrigin
  | christRedemptiveSacrifice
  | sharedBeatitudeVocation
  deriving DecidableEq, Repr, BEq

def allEqualityFoundations : List EqualityFoundation :=
  [ .divineImageCreation, .rationalSoulEndowment, .sharedNatureAndOrigin
  , .christRedemptiveSacrifice, .sharedBeatitudeVocation ]

theorem allEqualityFoundations_length : allEqualityFoundations.length = 5 := rfl

theorem allEqualityFoundations_nodup : allEqualityFoundations.Nodup := by decide

/-! @provenance ccc_id=1935 span=0..320 register=R3_DEONTIC -/
/-- Six social/cultural axes along which rights-discrimination is prohibited. -/
inductive DiscriminationAxis where
  | sexAxis
  | raceAxis
  | colorAxis
  | socialConditionAxis
  | languageAxis
  | religionAxis
  deriving DecidableEq, Repr, BEq

def allDiscriminationAxes : List DiscriminationAxis :=
  [.sexAxis, .raceAxis, .colorAxis, .socialConditionAxis, .languageAxis, .religionAxis]

theorem allDiscriminationAxes_length : allDiscriminationAxes.length = 6 := rfl

theorem allDiscriminationAxes_nodup : allDiscriminationAxes.Nodup := by decide

/-! @provenance ccc_id=1936 span=0..336 register=R3_DEONTIC -/
/-- Five domains of unequal endowment manifesting human interdependence. -/
inductive TalentDifferenceAxis where
  | ageStage
  | bodilyCapacity
  | intellectualMoralAptitude
  | socialCommerceBenefit
  | wealthAllocation
  deriving DecidableEq, Repr, BEq

def allTalentDifferenceAxes : List TalentDifferenceAxis :=
  [ .ageStage, .bodilyCapacity, .intellectualMoralAptitude
  , .socialCommerceBenefit, .wealthAllocation ]

theorem allTalentDifferenceAxes_length : allTalentDifferenceAxes.length = 5 := rfl

theorem allTalentDifferenceAxes_nodup : allTalentDifferenceAxes.Nodup := by decide

/-! @provenance ccc_id=1937 span=0..947 register=R3_DEONTIC -/
/-! @provenance ccc_id=1938 span=0..436 register=R3_DEONTIC -/
/-- Moral taxonomy separating willed diversity from unjust or sinful disparity. -/
inductive InequalityKind where
  | providentialDiversity
  | excessiveDisparity
  | sinfulInequality
  deriving DecidableEq, Repr, BEq

/-- True iff the disparity belongs to God's design inviting mutual stewardship. -/
def InequalityKind.belongsToDivinePlan : InequalityKind → Bool
  | .providentialDiversity => true
  | .excessiveDisparity => false
  | .sinfulInequality => false

/-- True iff the disparity contradicts Gospel justice and demands corrective action. -/
def InequalityKind.requiresRemediation : InequalityKind → Bool
  | .providentialDiversity => false
  | .excessiveDisparity => true
  | .sinfulInequality => true

theorem inequalityKind_pairwise_distinct :
    InequalityKind.providentialDiversity ≠ .excessiveDisparity ∧
    InequalityKind.excessiveDisparity ≠ .sinfulInequality ∧
    InequalityKind.providentialDiversity ≠ .sinfulInequality := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1940 span=0..255 register=R3_DEONTIC -/
/-- Concrete practices expressing solidarity inside economic and civic life. -/
inductive SolidarityPractice where
  | goodsDistribution
  | workRemuneration
  | tensionReduction
  | conflictNegotiation
  deriving DecidableEq, Repr, BEq

def allSolidarityPractices : List SolidarityPractice :=
  [.goodsDistribution, .workRemuneration, .tensionReduction, .conflictNegotiation]

theorem allSolidarityPractices_length : allSolidarityPractices.length = 4 := rfl

theorem allSolidarityPractices_nodup : allSolidarityPractices.Nodup := by decide

/-! @provenance ccc_id=1941 span=0..369 register=R3_DEONTIC -/
/-- Five indispensable solidarity spheres for resolving socioeconomic crises. -/
inductive SolidarityScope where
  | poorAmongPoor
  | richWithPoor
  | workersAmongWorkers
  | employersWithEmployees
  | nationsAndPeoples
  deriving DecidableEq, Repr, BEq

def allSolidarityScopes : List SolidarityScope :=
  [ .poorAmongPoor, .richWithPoor, .workersAmongWorkers
  , .employersWithEmployees, .nationsAndPeoples ]

theorem allSolidarityScopes_length : allSolidarityScopes.length = 5 := rfl

theorem allSolidarityScopes_nodup : allSolidarityScopes.Nodup := by decide

/-! @provenance ccc_id=1948 span=0..118 register=R3_DEONTIC -/
/-- Two classes of sharable goods ordered within Christian solidarity. -/
inductive SharedGoodTier where
  | spiritualGoods
  | materialGoods
  deriving DecidableEq, Repr, BEq

theorem sharedGoodTier_distinct :
    SharedGoodTier.spiritualGoods ≠ SharedGoodTier.materialGoods := by
  intro h; cases h

/-! ### 2. Paragraph-Level Doctrinal Structures (Body 1928..1941) -/

/-! @provenance ccc_id=1928 span=0..251 register=R3_DEONTIC -/
/-- Social justice ensures conditions enabling subjects to attain what is due. -/
structure SocialJusticeCoreDef where
  providesDueConditionsFor : SocialSubject → Bool
  honorsNatureAndVocation : Bool
  linkedToCommonGood : Bool
  linkedToAuthorityExercise : Bool

def SocialJusticeCoreDef.isCanonical (d : SocialJusticeCoreDef) : Bool :=
  d.providesDueConditionsFor .individualPerson &&
  d.providesDueConditionsFor .intermediateAssociation &&
  d.honorsNatureAndVocation &&
  d.linkedToCommonGood &&
  d.linkedToAuthorityExercise

/-! @provenance ccc_id=1929 span=0..376 register=R3_DEONTIC -/
/-- Transcendent personal dignity as society's normative goal and historical debt. -/
structure TranscendentDignityOrder where
  creator : CreatorDomain
  respectsTranscendentDignity : Bool
  personIsUltimateEndOfSociety : Bool
  societyOrderedToPerson : Bool
  defenseEntrustedByCreator : Bool
  strictHistoricalResponsibilityDebt : Bool

def TranscendentDignityOrder.isCanonical (t : TranscendentDignityOrder) : Bool :=
  t.creator.isInfinite &&
  t.respectsTranscendentDignity &&
  t.personIsUltimateEndOfSociety &&
  t.societyOrderedToPerson &&
  t.defenseEntrustedByCreator &&
  t.strictHistoricalResponsibilityDebt

/-! @provenance ccc_id=1930 span=0..590 register=R3_DEONTIC -/
/-- Creaturely rights precede society and ground moral legitimacy of civic rule. -/
structure CreatureRightsLegitimacy where
  rightsFlowFromCreatureDignity : Bool
  rightsPriorToSociety : Bool
  societyMustRecognizeRights : Bool
  positiveLawRecognizesRights : Bool
  floutingRightsUnderminesLegitimacy : Bool
  churchRemindsOfAuthenticRights : Bool
  distinguishesAuthenticFromSpurious : RightClaimKind → Bool
  basisWhenRecognized : Bool → AuthorityBasis
  recognizedUsesMoralRights : basisWhenRecognized true = .creatureDignityRights
  floutedFallsBackToCoercion : basisWhenRecognized false = .coercionAndViolence

def CreatureRightsLegitimacy.isCanonical (r : CreatureRightsLegitimacy) : Bool :=
  r.rightsFlowFromCreatureDignity &&
  r.rightsPriorToSociety &&
  r.societyMustRecognizeRights &&
  r.positiveLawRecognizesRights &&
  r.floutingRightsUnderminesLegitimacy &&
  r.churchRemindsOfAuthenticRights &&
  r.distinguishesAuthenticFromSpurious .authenticCreatureRight &&
  !r.distinguishesAuthenticFromSpurious .spuriousClaim

/-! @provenance ccc_id=1931 span=0..517 register=R3_DEONTIC -/
/-- Viewing every neighbor as equal self; statutes alone cannot heal division. -/
structure NeighborEqualityEthic where
  treatsNeighborWithoutExceptionAsSelf : Bool
  protectsLifeAndDignifiedMeans : Bool
  legislationAloneSuffices : Bool
  charityOvercomesFearPrejudicePrideSelfishness : Bool

def NeighborEqualityEthic.isCanonical (n : NeighborEqualityEthic) : Bool :=
  n.treatsNeighborWithoutExceptionAsSelf &&
  n.protectsLifeAndDignifiedMeans &&
  !n.legislationAloneSuffices &&
  n.charityOvercomesFearPrejudicePrideSelfishness

/-! @provenance ccc_id=1932 span=0..240 register=R3_DEONTIC -/
/-- Heightened active obligation toward disadvantaged persons identified with Christ. -/
structure DisadvantagedServiceDuty where
  activeNeighborService : Bool
  heightenedUrgencyForDisadvantaged : Bool
  serviceToLeastIdentifiedWithChrist : Bool

def DisadvantagedServiceDuty.isCanonical (d : DisadvantagedServiceDuty) : Bool :=
  d.activeNeighborService &&
  d.heightenedUrgencyForDisadvantaged &&
  d.serviceToLeastIdentifiedWithChrist

/-! @provenance ccc_id=1933 span=0..382 register=R3_DEONTIC -/
/-- Extension of neighbor-duty to differing persons and enemies with forgiveness. -/
structure EnemyLoveDistinction where
  extendsToDifferingConvictions : Bool
  requiresForgivenessOfOffenses : Bool
  newLawCoversAllEnemies : Bool
  stanceAllowed : EnemyStance → Bool
  allowsPersonLove : stanceAllowed .forgiveAndLovePerson = true
  allowsEvilRejection : stanceAllowed .opposeEvilDeed = true
  forbidsPersonHatred : stanceAllowed .hatePerson = false

def EnemyLoveDistinction.isCanonical (e : EnemyLoveDistinction) : Bool :=
  e.extendsToDifferingConvictions &&
  e.requiresForgivenessOfOffenses &&
  e.newLawCoversAllEnemies &&
  e.stanceAllowed .forgiveAndLovePerson &&
  e.stanceAllowed .opposeEvilDeed &&
  !e.stanceAllowed .hatePerson

/-! @provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY -/
/-- Ontological equality anchored in creation, rational soul, redemption, beatitude. -/
structure EqualPersonalOntology where
  creator : CreatorDomain
  beatitude : BeatitudeTeleology
  foundationHolds : EqualityFoundation → Bool
  allEnjoyEqualDignity : Bool

def EqualPersonalOntology.isCanonical (o : EqualPersonalOntology) : Bool :=
  o.creator.isInfinite &&
  o.beatitude.isCanonical &&
  allEqualityFoundations.all o.foundationHolds &&
  o.allEnjoyEqualDignity

/-! @provenance ccc_id=1935 span=0..320 register=R3_DEONTIC -/
/-- Equality of personal dignity barring rights-discrimination on six axes. -/
structure AntiDiscriminationMandate where
  restsOnPersonalDignityAndRights : Bool
  discriminationProhibited : DiscriminationAxis → Bool
  incompatibleWithDivineDesign : Bool

def AntiDiscriminationMandate.isCanonical (a : AntiDiscriminationMandate) : Bool :=
  a.restsOnPersonalDignityAndRights &&
  allDiscriminationAxes.all a.discriminationProhibited &&
  a.incompatibleWithDivineDesign

/-! @provenance ccc_id=1936 span=0..336 register=R3_DEONTIC -/
/-- Human neediness at birth and unequal distribution of endowments and talents. -/
structure HumanInterdependence where
  notSelfSufficientAtBirth : Bool
  requiresOthersForBodilyAndSpiritualGrowth : Bool
  differenceOccursOnAxis : TalentDifferenceAxis → Bool
  talentsUnequallyDistributed : Bool

def HumanInterdependence.isCanonical (h : HumanInterdependence) : Bool :=
  h.notSelfSufficientAtBirth &&
  h.requiresOthersForBodilyAndSpiritualGrowth &&
  allTalentDifferenceAxes.all h.differenceOccursOnAxis &&
  h.talentsUnequallyDistributed

/-! @provenance ccc_id=1937 span=0..947 register=R3_DEONTIC -/
/-- Providential ordering of diverse gifts to elicit generosity, sharing, and charity. -/
structure ProvidentialDiversityPlan where
  differencesBelongToGodsPlan : Bool
  mutualReceptionWilledByGod : Bool
  talentHoldersShareWithNeedy : Bool
  fostersGenerosityKindnessAndSharing : Bool
  enrichesCulturesMutually : Bool
  spiritualAndTemporalGiftsDiverselyGiven : Bool
  obligesCharityPractice : Bool
  ministersOfDivineGifts : Bool

def ProvidentialDiversityPlan.isCanonical (p : ProvidentialDiversityPlan) : Bool :=
  p.differencesBelongToGodsPlan &&
  p.mutualReceptionWilledByGod &&
  p.talentHoldersShareWithNeedy &&
  p.fostersGenerosityKindnessAndSharing &&
  p.enrichesCulturesMutually &&
  p.spiritualAndTemporalGiftsDiverselyGiven &&
  p.obligesCharityPractice &&
  p.ministersOfDivineGifts

/-! @provenance ccc_id=1938 span=0..436 register=R3_DEONTIC -/
/-- Moral rejection of excessive disparity and sinful inequalities violating Gospel peace. -/
structure SinfulInequalityCritique where
  sinfulInequalitiesExist : Bool
  contradictsGospel : Bool
  demandsFairerHumaneConditions : Bool
  excessiveDisparityCausesScandal : Bool
  opposesJusticeEquityDignityPeace : Bool
  classifiesInequality : InequalityKind → Bool
  diversityIsWilled : classifiesInequality .providentialDiversity = true
  sinfulRejected : classifiesInequality .sinfulInequality = false
  excessiveRejected : classifiesInequality .excessiveDisparity = false

def SinfulInequalityCritique.isCanonical (s : SinfulInequalityCritique) : Bool :=
  s.sinfulInequalitiesExist &&
  s.contradictsGospel &&
  s.demandsFairerHumaneConditions &&
  s.excessiveDisparityCausesScandal &&
  s.opposesJusticeEquityDignityPeace &&
  s.classifiesInequality .providentialDiversity &&
  !s.classifiesInequality .excessiveDisparity &&
  !s.classifiesInequality .sinfulInequality

/-! @provenance ccc_id=1939 span=0..529 register=R3_DEONTIC -/
/-- Solidarity as social friendship grounded in shared origin, nature, and Cross. -/
structure SolidarityPrinciple where
  alsoCalledFriendshipOrSocialCharity : Bool
  directDemandOfHumanChristianBrotherhood : Bool
  condemnsDisregardOfSolidarityLaw : Bool
  groundedInCommonOriginAndRationalNature : Bool
  sealedByChristsRedemptiveCross : Bool

def SolidarityPrinciple.isCanonical (s : SolidarityPrinciple) : Bool :=
  s.alsoCalledFriendshipOrSocialCharity &&
  s.directDemandOfHumanChristianBrotherhood &&
  s.condemnsDisregardOfSolidarityLaw &&
  s.groundedInCommonOriginAndRationalNature &&
  s.sealedByChristsRedemptiveCross

/-! @provenance ccc_id=1940 span=0..255 register=R3_DEONTIC -/
/-- Concrete expression of solidarity in goods allocation, fair pay, and negotiation. -/
structure EconomicSolidarityOrder where
  practiceActive : SolidarityPractice → Bool
  prioritizesDistributionAndRemuneration : Bool
  seeksJusterSocialOrder : Bool

def EconomicSolidarityOrder.isCanonical (e : EconomicSolidarityOrder) : Bool :=
  allSolidarityPractices.all e.practiceActive &&
  e.prioritizesDistributionAndRemuneration &&
  e.seeksJusterSocialOrder

/-! @provenance ccc_id=1941 span=0..369 register=R3_DEONTIC -/
/-- Resolution of socioeconomic issues requiring all five solidarity spheres. -/
structure GlobalSolidarityForms where
  scopeActive : SolidarityScope → Bool
  allScopesNecessaryForResolution : Bool
  internationalSolidarityMoralRequirement : Bool
  supportsWorldPeace : Bool

def GlobalSolidarityForms.isCanonical (g : GlobalSolidarityForms) : Bool :=
  allSolidarityScopes.all g.scopeActive &&
  g.allScopesNecessaryForResolution &&
  g.internationalSolidarityMoralRequirement &&
  g.supportsWorldPeace

/-! ### 3. Unified Article 3 Doctrine & Key Body Theorems -/

/-- Integrated Track B formal specification of Article 3 (CCC 1928..1941) over the kernel. -/
structure SocialJusticeDoctrine where
  kernelPrinciples : SocialJusticePrinciples
  def1928 : SocialJusticeCoreDef
  dignity1929 : TranscendentDignityOrder
  rights1930 : CreatureRightsLegitimacy
  neighbor1931 : NeighborEqualityEthic
  least1932 : DisadvantagedServiceDuty
  enemy1933 : EnemyLoveDistinction
  ontology1934 : EqualPersonalOntology
  antiDiscrim1935 : AntiDiscriminationMandate
  interdep1936 : HumanInterdependence
  diversity1937 : ProvidentialDiversityPlan
  inequality1938 : SinfulInequalityCritique
  solidarity1939 : SolidarityPrinciple
  economic1940 : EconomicSolidarityOrder
  globalForms1941 : GlobalSolidarityForms
  sharedCreator : dignity1929.creator = ontology1934.creator
  creatorMatchesBeatitude : ontology1934.creator = ontology1934.beatitude.creator
  commonGoodAligned : def1928.linkedToCommonGood = kernelPrinciples.commonGoodHasThreeElements
  authorityAligned : def1928.linkedToAuthorityExercise = kernelPrinciples.authorityDerivesFromMoralOrder
  solidarityAligned : solidarity1939.directDemandOfHumanChristianBrotherhood = kernelPrinciples.solidarityUnitesHumanFamily
  justWageAligned : economic1940.practiceActive .workRemuneration = kernelPrinciples.justWageOwedInJustice

/-- Canonical validity predicate requiring kernel and all 14 R1/R3 body records. -/
def SocialJusticeDoctrine.isCanonical (d : SocialJusticeDoctrine) : Bool :=
  d.kernelPrinciples.isCanonical &&
  d.def1928.isCanonical &&
  d.dignity1929.isCanonical &&
  d.rights1930.isCanonical &&
  d.neighbor1931.isCanonical &&
  d.least1932.isCanonical &&
  d.enemy1933.isCanonical &&
  d.ontology1934.isCanonical &&
  d.antiDiscrim1935.isCanonical &&
  d.interdep1936.isCanonical &&
  d.diversity1937.isCanonical &&
  d.inequality1938.isCanonical &&
  d.solidarity1939.isCanonical &&
  d.economic1940.isCanonical &&
  d.globalForms1941.isCanonical

/-- Canonical social justice connects due conditions with common good and moral authority. -/
theorem socialJustice_links_commonGood_and_authority (d : SocialJusticeDoctrine)
    (hcanon : d.isCanonical = true) :
    d.def1928.providesDueConditionsFor .individualPerson = true ∧
    d.def1928.providesDueConditionsFor .intermediateAssociation = true ∧
    d.kernelPrinciples.commonGoodHasThreeElements = true ∧
    d.kernelPrinciples.authorityDerivesFromMoralOrder = true := by
  simp only [SocialJusticeDoctrine.isCanonical, SocialJusticeCoreDef.isCanonical,
    SocialJusticePrinciples.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hd⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hd.1.1.1.1, hd.1.1.1.2, hk.1.1.1.1.1.1.1.1, hk.1.1.1.1.1.2⟩

/-- When creaturely rights are flouted, civic power loses moral basis and relies on coercion. -/
theorem flouting_rights_forces_coercion_only (r : CreatureRightsLegitimacy) :
    r.basisWhenRecognized true = .creatureDignityRights ∧
    r.basisWhenRecognized false = .coercionAndViolence ∧
    r.basisWhenRecognized true ≠ r.basisWhenRecognized false := by
  refine ⟨r.recognizedUsesMoralRights, r.floutedFallsBackToCoercion, ?_⟩
  rw [r.recognizedUsesMoralRights, r.floutedFallsBackToCoercion]
  exact authorityBasis_distinct

/-- Legislation alone never suffices to produce fraternal social harmony without charity. -/
theorem legislation_alone_cannot_heal_division (n : NeighborEqualityEthic)
    (hcanon : n.isCanonical = true) :
    n.legislationAloneSuffices = false ∧
    n.charityOvercomesFearPrejudicePrideSelfishness = true := by
  simp only [NeighborEqualityEthic.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcanon
  exact ⟨hcanon.1.2, hcanon.2⟩

/-- Gospel liberation distinguishes love of an adversary as person from opposition to evil acts. -/
theorem gospel_liberation_separates_person_from_evil (e : EnemyLoveDistinction) :
    e.stanceAllowed .forgiveAndLovePerson = true ∧
    e.stanceAllowed .opposeEvilDeed = true ∧
    e.stanceAllowed .hatePerson = false :=
  ⟨e.allowsPersonLove, e.allowsEvilRejection, e.forbidsPersonHatred⟩

/-- Equal dignity grounded in God prohibits rights-discrimination across all six axes. -/
theorem equal_dignity_forbids_all_discrimination (d : SocialJusticeDoctrine)
    (hcanon : d.isCanonical = true) :
    (∀ f : EqualityFoundation, d.ontology1934.foundationHolds f = true) ∧
    (∀ ax : DiscriminationAxis, d.antiDiscrim1935.discriminationProhibited ax = true) := by
  simp only [SocialJusticeDoctrine.isCanonical, EqualPersonalOntology.isCanonical,
    AntiDiscriminationMandate.isCanonical, Bool.and_eq_true, List.all_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hont⟩, had⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨?_, ?_⟩
  · intro f
    apply hont.1.2
    cases f <;> simp [allEqualityFoundations]
  · intro ax
    apply had.1.2
    cases ax <;> simp [allDiscriminationAxes]

/-- Providential diversity is sharply distinguished from excessive and sinful inequalities. -/
theorem providential_diversity_distinct_from_sinful_inequality (s : SinfulInequalityCritique) :
    s.classifiesInequality .providentialDiversity = true ∧
    s.classifiesInequality .excessiveDisparity = false ∧
    s.classifiesInequality .sinfulInequality = false ∧
    InequalityKind.providentialDiversity.belongsToDivinePlan = true ∧
    InequalityKind.sinfulInequality.requiresRemediation = true :=
  ⟨s.diversityIsWilled, s.excessiveRejected, s.sinfulRejected, rfl, rfl⟩

/-- Economic solidarity aligns just remuneration with kernel property subordination and double effect. -/
theorem economic_solidarity_kernel_alignment (d : SocialJusticeDoctrine)
    (hcanon : d.isCanonical = true) :
    d.economic1940.practiceActive .workRemuneration = true ∧
    d.kernelPrinciples.justWageOwedInJustice = true ∧
    d.kernelPrinciples.propertyMode ≠ .absolutePropertyUnbounded ∧
    d.kernelPrinciples.propertyMode ≠ .universalDestination := by
  simp only [SocialJusticeDoctrine.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hjw := (socialJustice_justWage_and_subsidiarity d.kernelPrinciples hk).1
  have hblk := socialJustice_blocks_absolute_property_and_collectivism d.kernelPrinciples
  refine ⟨?_, hjw, hblk.1, hblk.2⟩
  rw [d.justWageAligned, hjw]

/-- All five solidarity spheres hold simultaneously in canonical global solidarity. -/
theorem all_five_solidarity_scopes_hold (g : GlobalSolidarityForms)
    (hcanon : g.isCanonical = true) :
    (∀ sc : SolidarityScope, g.scopeActive sc = true) ∧
    g.internationalSolidarityMoralRequirement = true ∧
    g.supportsWorldPeace = true := by
  simp only [GlobalSolidarityForms.isCanonical, Bool.and_eq_true, List.all_eq_true] at hcanon
  refine ⟨?_, hcanon.1.2, hcanon.2⟩
  intro sc
  apply hcanon.1.1.1
  cases sc <;> simp [allSolidarityScopes]

/-! ### 4. Non-Vacuous Pastoral Anchor (CCC 1942, R4_PASTORAL) -/

/-! @provenance ccc_id=1942 span=0..778 register=R4_PASTORAL -/
/-- Structural node for pastoral paragraph 1942 (historical fruits of Christian solidarity). -/
def pastoralNode1942 : ParagraphNode := p3Chunk05[1]'(by decide)

theorem pastoralNode1942_id : pastoralNode1942.cccId = 1942 := rfl

def pastoralSpan1942 : ProvenanceSpan :=
  { cccId := 1942, spanStart := 0, spanEnd := 778, register := .R4_PASTORAL }

/-- Non-vacuous `PastoralAnchor` binding paragraph 1942 to its verified node and span. -/
def pastoralAnchor1942 : PastoralAnchor :=
  { node := pastoralNode1942
    span := pastoralSpan1942
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Scriptural/papal source anchor verifying footnote 47 (`.SCRIPTURE`) on paragraph 1942. -/
def solidarityScripturalAnchor1942 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1942
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- Categories of historical temporal works sparked by faith-driven charity in 1942. -/
inductive HistoricalCharityFruit where
  | monasticAgriculture
  | captiveLiberation
  | careOfSick
  | faithAndCultureTransmission
  deriving DecidableEq, Repr, BEq

/-- Typed historical witness record referencing `pastoralAnchor1942` without vacuous `True`. -/
structure PastoralSolidarityWitness where
  anchor : PastoralAnchor
  sourceAnchor : LiturgicalPrayerAnchor
  sameAnchor : sourceAnchor.anchor = anchor
  fruits : List HistoricalCharityFruit
  allFruitsPresent : fruits.length = 4 ∧ fruits.Nodup

def witnessPastoral1942 : PastoralSolidarityWitness :=
  { anchor := pastoralAnchor1942
    sourceAnchor := solidarityScripturalAnchor1942
    sameAnchor := rfl
    fruits :=
      [ .monasticAgriculture, .captiveLiberation
      , .careOfSick, .faithAndCultureTransmission ]
    allFruitsPresent := ⟨rfl, by decide⟩ }

theorem pastoral1942_structural_properties :
    pastoralAnchor1942.node.cccId = 1942 ∧
    pastoralAnchor1942.node.primaryRegister = .R4_PASTORAL ∧
    pastoralAnchor1942.span.spanStart = 0 ∧
    pastoralAnchor1942.span.spanEnd = 778 ∧
    pastoralAnchor1942.node.marginCrossRefs = [1887, 2632] ∧
    pastoralAnchor1942.node.footnotes.length = 2 ∧
    solidarityScripturalAnchor1942.hasLiturgicalOrScripturalSource = rfl ∧
    witnessPastoral1942.fruits.length = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5. In Brief (B56: 1943..1948) Entailments and Explicit Bridge Premises -/

/-- Explicit unstated bridge hypotheses required to entail every clause of B56 (1943..1948). -/
structure SocialJusticeBridgeHypotheses (d : SocialJusticeDoctrine) where
  /-- Bridge for 1944: creaturely dignity rights in 1930 entail intrinsic-dignity presupposition. -/
  bridge1944_intrinsicDignityPresupposed :
    d.rights1930.rightsFlowFromCreatureDignity = true →
    d.neighbor1931.treatsNeighborWithoutExceptionAsSelf = true →
    d.rights1930.societyMustRecognizeRights = true
  /-- Bridge for 1946: mutual-reception plan in 1937 entails concise need-based charity encouragement. -/
  bridge1946_mutualNeedSpursCharity :
    d.interdep1936.requiresOthersForBodilyAndSpiritualGrowth = true →
    d.diversity1937.mutualReceptionWilledByGod = true →
    d.diversity1937.obligesCharityPractice = true
  /-- Bridge for 1947: Gospel contradiction in 1938 entails urgent elimination of sinful inequality. -/
  bridge1947_urgencyToEliminateSinfulDisparity :
    d.ontology1934.allEnjoyEqualDignity = true →
    d.inequality1938.contradictsGospel = true →
    d.inequality1938.demandsFairerHumaneConditions = true →
    d.inequality1938.classifiesInequality .sinfulInequality = false
  /-- Bridge for 1948: spiritual goods going beyond material (1942) yields strict sharing priority. -/
  bridge1948_spiritualPriorityOverMaterial :
    d.solidarity1939.directDemandOfHumanChristianBrotherhood = true →
    pastoralAnchor1942.node.cccId = 1942 →
    ∃ rank : SharedGoodTier → Nat, rank .spiritualGoods > rank .materialGoods

/-! @provenance ccc_id=1943 span=0..119 register=R3_DEONTIC -/
/-- Summary 1943: social justice provides due conditions for associations and individuals. -/
structure InBrief1943Proposition (d : SocialJusticeDoctrine) : Prop where
  allowsAssociationsDue : d.def1928.providesDueConditionsFor .intermediateAssociation = true
  allowsIndividualsDue : d.def1928.providesDueConditionsFor .individualPerson = true

theorem entail_1943_from_body (d : SocialJusticeDoctrine) (hcanon : d.isCanonical = true) :
    InBrief1943Proposition d := by
  have h := socialJustice_links_commonGood_and_authority d hcanon
  exact ⟨h.2.1, h.1⟩

/-! @provenance ccc_id=1944 span=0..166 register=R3_DEONTIC -/
/-- Summary 1944: neighbor-respect sees another self and presupposes intrinsic-dignity rights. -/
structure InBrief1944Proposition (d : SocialJusticeDoctrine) : Prop where
  seesOtherAsSelf : d.neighbor1931.treatsNeighborWithoutExceptionAsSelf = true
  rightsFromDignity : d.rights1930.rightsFlowFromCreatureDignity = true
  rightsRecognitionRequired : d.rights1930.societyMustRecognizeRights = true

theorem entail_1944_from_body (d : SocialJusticeDoctrine)
    (b : SocialJusticeBridgeHypotheses d)
    (hcanon : d.isCanonical = true) :
    InBrief1944Proposition d := by
  simp only [SocialJusticeDoctrine.isCanonical, CreatureRightsLegitimacy.isCanonical,
    NeighborEqualityEthic.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hr⟩, hn⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hflow : d.rights1930.rightsFlowFromCreatureDignity = true := hr.1.1.1.1.1.1.1
  have hself : d.neighbor1931.treatsNeighborWithoutExceptionAsSelf = true := hn.1.1.1
  exact ⟨hself, hflow, b.bridge1944_intrinsicDignityPresupposed hflow hself⟩

/-! @provenance ccc_id=1945 span=0..87 register=R3_DEONTIC -/
/-- Summary 1945: equality concerns personal dignity and the rights issuing from it. -/
structure InBrief1945Proposition (d : SocialJusticeDoctrine) : Prop where
  equalPersonalDignity : d.ontology1934.allEnjoyEqualDignity = true
  equalityRestsOnDignityAndRights : d.antiDiscrim1935.restsOnPersonalDignityAndRights = true
  noAxisDiscrimination : ∀ ax : DiscriminationAxis, d.antiDiscrim1935.discriminationProhibited ax = true

theorem entail_1945_from_body (d : SocialJusticeDoctrine) (hcanon : d.isCanonical = true) :
    InBrief1945Proposition d := by
  have hall := (equal_dignity_forbids_all_discrimination d hcanon).2
  simp only [SocialJusticeDoctrine.isCanonical, EqualPersonalOntology.isCanonical,
    AntiDiscriminationMandate.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ho⟩, ha⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨ho.2, ha.1.1, hall⟩

/-! @provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY -/
/-- Summary 1946: personal differences belong to divine providence and invite mutual charity. -/
structure InBrief1946Proposition (d : SocialJusticeDoctrine) : Prop where
  inDivinePlan : d.diversity1937.differencesBelongToGodsPlan = true
  mutualNeed : d.interdep1936.requiresOthersForBodilyAndSpiritualGrowth = true
  encouragesCharity : d.diversity1937.obligesCharityPractice = true

theorem entail_1946_from_body (d : SocialJusticeDoctrine)
    (b : SocialJusticeBridgeHypotheses d)
    (hcanon : d.isCanonical = true) :
    InBrief1946Proposition d := by
  simp only [SocialJusticeDoctrine.isCanonical, HumanInterdependence.isCanonical,
    ProvidentialDiversityPlan.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hi⟩, hdiv⟩, _⟩, _⟩, _⟩, _⟩
  have hplan : d.diversity1937.differencesBelongToGodsPlan = true := hdiv.1.1.1.1.1.1.1
  have hneed : d.interdep1936.requiresOthersForBodilyAndSpiritualGrowth = true := hi.1.1.2
  have hrec : d.diversity1937.mutualReceptionWilledByGod = true := hdiv.1.1.1.1.1.1.2
  exact ⟨hplan, hneed, b.bridge1946_mutualNeedSpursCharity hneed hrec⟩

/-! @provenance ccc_id=1947 span=0..168 register=R3_DEONTIC -/
/-- Summary 1947: equal dignity demands reducing excessive and removing sinful inequalities. -/
structure InBrief1947Proposition (d : SocialJusticeDoctrine) : Prop where
  fairerConditionsDemanded : d.inequality1938.demandsFairerHumaneConditions = true
  excessiveDisparityRejected : d.inequality1938.classifiesInequality .excessiveDisparity = false
  sinfulInequalityEliminated : d.inequality1938.classifiesInequality .sinfulInequality = false

theorem entail_1947_from_body (d : SocialJusticeDoctrine)
    (b : SocialJusticeBridgeHypotheses d)
    (hcanon : d.isCanonical = true) :
    InBrief1947Proposition d := by
  simp only [SocialJusticeDoctrine.isCanonical, EqualPersonalOntology.isCanonical,
    SinfulInequalityCritique.isCanonical, Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ho⟩, _⟩, _⟩, _⟩, hs⟩, _⟩, _⟩, _⟩
  have hdig : d.ontology1934.allEnjoyEqualDignity = true := ho.2
  have hcontra : d.inequality1938.contradictsGospel = true := hs.1.1.1.1.1.1.2
  have hfair : d.inequality1938.demandsFairerHumaneConditions = true := hs.1.1.1.1.1.2
  exact ⟨hfair, d.inequality1938.excessiveRejected,
    b.bridge1947_urgencyToEliminateSinfulDisparity hdig hcontra hfair⟩

/-! @provenance ccc_id=1948 span=0..118 register=R3_DEONTIC -/
/-- Summary 1948: Christian solidarity prioritizes spiritual-goods sharing above material ones. -/
structure InBrief1948Proposition (d : SocialJusticeDoctrine) : Prop where
  isChristianVirtueDemand : d.solidarity1939.directDemandOfHumanChristianBrotherhood = true
  spiritualExceedsMaterial :
    ∃ rank : SharedGoodTier → Nat, rank .spiritualGoods > rank .materialGoods

theorem entail_1948_from_body (d : SocialJusticeDoctrine)
    (b : SocialJusticeBridgeHypotheses d)
    (hcanon : d.isCanonical = true) :
    InBrief1948Proposition d := by
  simp only [SocialJusticeDoctrine.isCanonical, SolidarityPrinciple.isCanonical,
    Bool.and_eq_true] at hcanon
  rcases hcanon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hsol⟩, _⟩, _⟩
  have hbr : d.solidarity1939.directDemandOfHumanChristianBrotherhood = true := hsol.1.1.1.2
  exact ⟨hbr, b.bridge1948_spiritualPriorityOverMaterial hbr rfl⟩

/-- Combined entailment covering all six In Brief entries in block B56 (1943..1948). -/
theorem inBrief_B56_full_entailment (d : SocialJusticeDoctrine)
    (b : SocialJusticeBridgeHypotheses d)
    (hcanon : d.isCanonical = true) :
    InBrief1943Proposition d ∧
    InBrief1944Proposition d ∧
    InBrief1945Proposition d ∧
    InBrief1946Proposition d ∧
    InBrief1947Proposition d ∧
    InBrief1948Proposition d :=
  ⟨ entail_1943_from_body d hcanon
  , entail_1944_from_body d b hcanon
  , entail_1945_from_body d hcanon
  , entail_1946_from_body d b hcanon
  , entail_1947_from_body d b hcanon
  , entail_1948_from_body d b hcanon ⟩

/-- Structural verification linking summary block B56 to 1943..1948 over 1928..1942. -/
theorem b56_summary_block_verified :
    blockValid inBriefBlock_56 = true ∧
    inBriefBlock_56.blockId = "B56" ∧
    inBriefBlock_56.inBriefIds.length = 6 ∧
    inBriefBlock_56.bodyIds.length = 15 :=
  ⟨inBriefBlock_56_valid, rfl, rfl, rfl⟩

/-! ### 6. Constructive Non-Degenerate Consistency Witness -/

private def witnessCreator : CreatorDomain :=
  { label := "GodCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessBeatitude : BeatitudeTeleology :=
  { creator := witnessCreator
    ultimateEndKind := .beatificVisionGod
    End := BeatitudeEndKind
    godUltimateEnd := .beatificVisionGod
    createdGoodEnd := .finiteCreatedGood
    distinctEnds := by intro h; cases h
    satisfiesInfiniteDesire := fun e => e = .beatificVisionGod
    godAloneSatisfies := fun _ => Iff.rfl
    orderedToCharity := true
    transcendsEarthlyProsperity := true
    giftOfGraceNotSelfAchieved := true }

private def witnessKernelSocial : SocialJusticePrinciples :=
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

/-- Canonical inhabited model proving internal consistency of `SocialJusticeDoctrine`. -/
def canonicalSocialJusticeWitness : SocialJusticeDoctrine :=
  { kernelPrinciples := witnessKernelSocial
    def1928 :=
      { providesDueConditionsFor := fun _ => true
        honorsNatureAndVocation := true
        linkedToCommonGood := true
        linkedToAuthorityExercise := true }
    dignity1929 :=
      { creator := witnessCreator
        respectsTranscendentDignity := true
        personIsUltimateEndOfSociety := true
        societyOrderedToPerson := true
        defenseEntrustedByCreator := true
        strictHistoricalResponsibilityDebt := true }
    rights1930 :=
      { rightsFlowFromCreatureDignity := true
        rightsPriorToSociety := true
        societyMustRecognizeRights := true
        positiveLawRecognizesRights := true
        floutingRightsUnderminesLegitimacy := true
        churchRemindsOfAuthenticRights := true
        distinguishesAuthenticFromSpurious := fun
          | .authenticCreatureRight => true
          | .spuriousClaim => false
        basisWhenRecognized := fun
          | true => .creatureDignityRights
          | false => .coercionAndViolence
        recognizedUsesMoralRights := rfl
        floutedFallsBackToCoercion := rfl }
    neighbor1931 :=
      { treatsNeighborWithoutExceptionAsSelf := true
        protectsLifeAndDignifiedMeans := true
        legislationAloneSuffices := false
        charityOvercomesFearPrejudicePrideSelfishness := true }
    least1932 :=
      { activeNeighborService := true
        heightenedUrgencyForDisadvantaged := true
        serviceToLeastIdentifiedWithChrist := true }
    enemy1933 :=
      { extendsToDifferingConvictions := true
        requiresForgivenessOfOffenses := true
        newLawCoversAllEnemies := true
        stanceAllowed := EnemyStance.compatibleWithGospel
        allowsPersonLove := rfl
        allowsEvilRejection := rfl
        forbidsPersonHatred := rfl }
    ontology1934 :=
      { creator := witnessCreator
        beatitude := witnessBeatitude
        foundationHolds := fun _ => true
        allEnjoyEqualDignity := true }
    antiDiscrim1935 :=
      { restsOnPersonalDignityAndRights := true
        discriminationProhibited := fun _ => true
        incompatibleWithDivineDesign := true }
    interdep1936 :=
      { notSelfSufficientAtBirth := true
        requiresOthersForBodilyAndSpiritualGrowth := true
        differenceOccursOnAxis := fun _ => true
        talentsUnequallyDistributed := true }
    diversity1937 :=
      { differencesBelongToGodsPlan := true
        mutualReceptionWilledByGod := true
        talentHoldersShareWithNeedy := true
        fostersGenerosityKindnessAndSharing := true
        enrichesCulturesMutually := true
        spiritualAndTemporalGiftsDiverselyGiven := true
        obligesCharityPractice := true
        ministersOfDivineGifts := true }
    inequality1938 :=
      { sinfulInequalitiesExist := true
        contradictsGospel := true
        demandsFairerHumaneConditions := true
        excessiveDisparityCausesScandal := true
        opposesJusticeEquityDignityPeace := true
        classifiesInequality := InequalityKind.belongsToDivinePlan
        diversityIsWilled := rfl
        sinfulRejected := rfl
        excessiveRejected := rfl }
    solidarity1939 :=
      { alsoCalledFriendshipOrSocialCharity := true
        directDemandOfHumanChristianBrotherhood := true
        condemnsDisregardOfSolidarityLaw := true
        groundedInCommonOriginAndRationalNature := true
        sealedByChristsRedemptiveCross := true }
    economic1940 :=
      { practiceActive := fun _ => true
        prioritizesDistributionAndRemuneration := true
        seeksJusterSocialOrder := true }
    globalForms1941 :=
      { scopeActive := fun _ => true
        allScopesNecessaryForResolution := true
        internationalSolidarityMoralRequirement := true
        supportsWorldPeace := true }
    sharedCreator := rfl
    creatorMatchesBeatitude := rfl
    commonGoodAligned := rfl
    authorityAligned := rfl
    solidarityAligned := rfl
    justWageAligned := rfl }

/-- Constructive witness discharging all explicit B56 bridge hypotheses. -/
theorem canonicalBridgeWitness : SocialJusticeBridgeHypotheses canonicalSocialJusticeWitness :=
  { bridge1944_intrinsicDignityPresupposed := fun _ _ => rfl
    bridge1946_mutualNeedSpursCharity := fun _ _ => rfl
    bridge1947_urgencyToEliminateSinfulDisparity := fun _ _ _ => rfl
    bridge1948_spiritualPriorityOverMaterial := fun _ _ =>
      ⟨fun
        | .spiritualGoods => 2
        | .materialGoods => 1, by decide⟩ }

/-- Consistency, non-degeneracy, and B56 entailment witness theorem for Article 3. -/
theorem socialJusticeDoctrine_satisfiable_and_nondegenerate :
    canonicalSocialJusticeWitness.isCanonical = true ∧
    canonicalSocialJusticeWitness.kernelPrinciples.propertyMode ≠ .absolutePropertyUnbounded ∧
    canonicalSocialJusticeWitness.kernelPrinciples.propertyMode ≠ .universalDestination ∧
    canonicalSocialJusticeWitness.rights1930.basisWhenRecognized true ≠
      canonicalSocialJusticeWitness.rights1930.basisWhenRecognized false ∧
    canonicalSocialJusticeWitness.inequality1938.classifiesInequality .providentialDiversity ≠
      canonicalSocialJusticeWitness.inequality1938.classifiesInequality .sinfulInequality ∧
    canonicalSocialJusticeWitness.enemy1933.stanceAllowed .forgiveAndLovePerson ≠
      canonicalSocialJusticeWitness.enemy1933.stanceAllowed .hatePerson ∧
    InBrief1943Proposition canonicalSocialJusticeWitness ∧
    InBrief1944Proposition canonicalSocialJusticeWitness ∧
    InBrief1945Proposition canonicalSocialJusticeWitness ∧
    InBrief1946Proposition canonicalSocialJusticeWitness ∧
    InBrief1947Proposition canonicalSocialJusticeWitness ∧
    InBrief1948Proposition canonicalSocialJusticeWitness := by
  have hcanon : canonicalSocialJusticeWitness.isCanonical = true := by decide
  have hblk := socialJustice_blocks_absolute_property_and_collectivism
    canonicalSocialJusticeWitness.kernelPrinciples
  have hib := inBrief_B56_full_entailment
    canonicalSocialJusticeWitness canonicalBridgeWitness hcanon
  refine ⟨hcanon, hblk.1, hblk.2, ?_, ?_, ?_, hib.1, hib.2.1, hib.2.2.1,
    hib.2.2.2.1, hib.2.2.2.2.1, hib.2.2.2.2.2⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

end FormalCCC.BlindB.Pillar3.SocialJustice
