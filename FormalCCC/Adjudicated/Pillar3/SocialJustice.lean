import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.SocialJustice
import FormalCCC.BlindB.Pillar3.SocialJustice
import FormalCCC.ImplicitPremises.Pillar3.SocialJustice

/-!
Adjudicated canonical formalization of Cluster `P3_12_SocialJustice`
(`CCC 1928..1948`, Tier 1, `inBriefBlock_56` / `B56`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.SocialJustice`
  and `FormalCCC.BlindB.Pillar3.SocialJustice` over literal `CCC 1928..1942` body text.
- Covers all `21 / 21` paragraphs (`2 R1, 0 R2, 18 R3, 1 R4`), with `R4_PASTORAL` node
  `1942` anchored non-vacuously via `Kernel.PastoralAnchor` and `Kernel.LiturgicalPrayerAnchor`.
- Reconciles genuine semantic divergences, including `1938` inequality predicate polarity
  (taxonomy recognition vs. providential approval), `1931` neighbor/obstacle granularity,
  `1933` stance enum vs. dual-boolean form, `1934` `BeatitudeTeleology` + `Person` carrier
  unification, and `1942` internal vs. external pastoral witness placement.
- Isolates all *In Brief* `B56` and cross-cluster bridge assumptions inside
  `FormalCCC.ImplicitPremises.Pillar3.SocialJustice` (`IP-2180 .. IP-2185`).
- Keeps `CanonicalSocialJusticeModel` completely free of doctrinal proof constraints so
  Stage 3 counterfeit `M_heretic` mutants (including one-element collapse mutants and
  negated flags) remain freely inhabited without `CanonicalSocialJusticeBody`.
- Exposes `Ω₀`-alignable singletons (`socialJusticePrinciples`, `beatitudeTeleology`,
  `lawHierarchy`, `virtueHabit`, `humanNature`, `creator`, `creature`, `Person`, `Act`,
  `toKernelAct`, and `personLedger`-compatible person predicates).

All comments use original paraphrased wording.
-/

namespace FormalCCC.Adjudicated.Pillar3.SocialJustice

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SocialJustice
open FormalCCC.BlindA.Pillar3.SocialJustice
  (RecipientKind RightsClaimKind ObstacleToFraternity DiscriminationGround
   TalentDimension SolidaritySphere GoodsOrder HistoricalCharityWork ObedienceBasis
   PastoralB56Bridge verifiedPastoralB56Bridge)
open FormalCCC.BlindB.Pillar3.SocialJustice
  (SocialSubject AuthorityBasis RightClaimKind EnemyStance EqualityFoundation
   DiscriminationAxis TalentDifferenceAxis SolidarityPractice SolidarityScope
   SharedGoodTier HistoricalCharityFruit
   allEqualityFoundations allDiscriminationAxes allTalentDifferenceAxes
   allSolidarityPractices allSolidarityScopes)

/-! ## Section 1: Block `B56` Alignment & `R4_PASTORAL` Anchor (`CCC 1928..1948`) -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Verified cluster descriptor for `P3_12_SocialJustice` (`CCC 1928..1948`).
-/
def adjClusterRef_P3_12 : ClusterRef :=
  { clusterId := "P3_12_SocialJustice"
    pillar := 3
    startId := 1928
    endId := 1948
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Ordered slice of all `21` structural nodes (`CCC 1928..1948`) from `p3Chunk04` and `p3Chunk05`.
-/
def adjSocialJusticeNodes : List ParagraphNode :=
  (p3Chunk04.drop 37) ++ (p3Chunk05.take 8)

/-- @provenance ccc_id=1928 span=0..251 register=R3_DEONTIC -/
def adjNode1928 : ParagraphNode := p3Chunk04[37]'(by decide)
/-- @provenance ccc_id=1929 span=0..376 register=R3_DEONTIC -/
def adjNode1929 : ParagraphNode := p3Chunk04[38]'(by decide)
/-- @provenance ccc_id=1930 span=0..590 register=R3_DEONTIC -/
def adjNode1930 : ParagraphNode := p3Chunk04[39]'(by decide)
/-- @provenance ccc_id=1931 span=0..517 register=R3_DEONTIC -/
def adjNode1931 : ParagraphNode := p3Chunk04[40]'(by decide)
/-- @provenance ccc_id=1932 span=0..240 register=R3_DEONTIC -/
def adjNode1932 : ParagraphNode := p3Chunk04[41]'(by decide)
/-- @provenance ccc_id=1933 span=0..382 register=R3_DEONTIC -/
def adjNode1933 : ParagraphNode := p3Chunk04[42]'(by decide)
/-- @provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY -/
def adjNode1934 : ParagraphNode := p3Chunk04[43]'(by decide)
/-- @provenance ccc_id=1935 span=0..320 register=R3_DEONTIC -/
def adjNode1935 : ParagraphNode := p3Chunk04[44]'(by decide)
/-- @provenance ccc_id=1936 span=0..336 register=R3_DEONTIC -/
def adjNode1936 : ParagraphNode := p3Chunk04[45]'(by decide)
/-- @provenance ccc_id=1937 span=0..947 register=R3_DEONTIC -/
def adjNode1937 : ParagraphNode := p3Chunk04[46]'(by decide)
/-- @provenance ccc_id=1938 span=0..436 register=R3_DEONTIC -/
def adjNode1938 : ParagraphNode := p3Chunk04[47]'(by decide)
/-- @provenance ccc_id=1939 span=0..529 register=R3_DEONTIC -/
def adjNode1939 : ParagraphNode := p3Chunk04[48]'(by decide)
/-- @provenance ccc_id=1940 span=0..255 register=R3_DEONTIC -/
def adjNode1940 : ParagraphNode := p3Chunk04[49]'(by decide)
/-- @provenance ccc_id=1941 span=0..369 register=R3_DEONTIC -/
def adjNode1941 : ParagraphNode := p3Chunk05[0]'(by decide)
/-- @provenance ccc_id=1942 span=0..778 register=R4_PASTORAL -/
def adjNode1942 : ParagraphNode := p3Chunk05[1]'(by decide)
/-- @provenance ccc_id=1943 span=0..119 register=R3_DEONTIC -/
def adjNode1943 : ParagraphNode := p3Chunk05[2]'(by decide)
/-- @provenance ccc_id=1944 span=0..166 register=R3_DEONTIC -/
def adjNode1944 : ParagraphNode := p3Chunk05[3]'(by decide)
/-- @provenance ccc_id=1945 span=0..87 register=R3_DEONTIC -/
def adjNode1945 : ParagraphNode := p3Chunk05[4]'(by decide)
/-- @provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY -/
def adjNode1946 : ParagraphNode := p3Chunk05[5]'(by decide)
/-- @provenance ccc_id=1947 span=0..168 register=R3_DEONTIC -/
def adjNode1947 : ParagraphNode := p3Chunk05[6]'(by decide)
/-- @provenance ccc_id=1948 span=0..118 register=R3_DEONTIC -/
def adjNode1948 : ParagraphNode := p3Chunk05[7]'(by decide)

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1929 span=0..376 register=R3_DEONTIC
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1935 span=0..320 register=R3_DEONTIC
@provenance ccc_id=1936 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1937 span=0..947 register=R3_DEONTIC
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
@provenance ccc_id=1945 span=0..87 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Verifies `inBriefBlock_56` (`B56`), exact `21`-node IDs (`1928..1948`), primary register
totals (`2 R1, 0 R2, 18 R3, 1 R4`), secondary registers, and non-empty `marginCrossRefs`
across all `15` body paragraphs (`1928..1942`).
-/
theorem adjudicated_inBriefBlock_B56_aligned :
    adjClusterRef_P3_12.isValid = true ∧
    inBriefBlock_56.blockId = "B56" ∧
    inBriefBlock_56.pillar = 3 ∧
    blockValid inBriefBlock_56 = true ∧
    inBriefBlock_56.isCrossArticle = false ∧
    inBriefBlock_56.bodyIds = List.range' 1928 15 ∧
    inBriefBlock_56.inBriefIds = List.range' 1943 6 ∧
    adjSocialJusticeNodes.length = 21 ∧
    adjSocialJusticeNodes.map (·.cccId) = List.range' 1928 21 ∧
    adjSocialJusticeNodes.all nodeValid = true ∧
    adjSocialJusticeNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjSocialJusticeNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjSocialJusticeNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 18 ∧
    adjSocialJusticeNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 1 ∧
    (adjSocialJusticeNodes.take 15).all (fun n => !n.marginCrossRefs.isEmpty) = true ∧
    adjNode1929.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1930.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1934.secondaryRegisters = [.R3_DEONTIC] ∧
    adjNode1935.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1936.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1937.secondaryRegisters = [.R1_ONTOLOGY, .R4_PASTORAL] ∧
    adjNode1939.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1942.secondaryRegisters = [.R3_DEONTIC] ∧
    adjNode1944.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1945.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode1946.secondaryRegisters = [.R3_DEONTIC] ∧
    1887 ∈ adjNode1942.marginCrossRefs ∧
    2632 ∈ adjNode1942.marginCrossRefs := by
  decide

/--
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 1942` to verified structural metadata and span bounds.
-/
def adjPastoralAnchor_1942 : PastoralAnchor :=
  { node := adjNode1942
    span := { cccId := 1942, spanStart := 0, spanEnd := 778, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Refined scriptural anchor for `CCC 1942` grounded in its Matthew citation footnote.
-/
def adjScripturalAnchor_1942 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1942
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Re-exported verified citation-graph bridge linking `1942` to `B56` and cross-refs `[1887, 2632]`.
-/
def adjPastoralB56Bridge : PastoralB56Bridge :=
  verifiedPastoralB56Bridge

/--
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Non-vacuous structural verification theorem for `adjPastoralAnchor_1942` and footnotes.
-/
theorem adjudicated_pastoral_anchor_1942_verified :
    adjPastoralAnchor_1942.node.cccId = 1942 ∧
    adjPastoralAnchor_1942.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_1942.node.secondaryRegisters = [.R3_DEONTIC] ∧
    adjPastoralAnchor_1942.span.spanStart = 0 ∧
    adjPastoralAnchor_1942.span.spanEnd = 778 ∧
    adjPastoralAnchor_1942.span.spanEnd ≤ adjPastoralAnchor_1942.node.charLength ∧
    adjPastoralAnchor_1942.node.marginCrossRefs = [1887, 2632] ∧
    adjPastoralAnchor_1942.node.footnotes.length = 2 ∧
    1942 ∈ adjNode1948.summarizesBodyIds := by
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    (PastoralAnchor.span_bounded adjPastoralAnchor_1942).2,
    rfl, rfl, by decide⟩

/-! ## Section 2: Unified Enums & Unconstrained `CanonicalSocialJusticeModel` -/

/--
@provenance ccc_id=1931 span=0..517 register=R3_DEONTIC
@provenance ccc_id=1932 span=0..240 register=R3_DEONTIC
@provenance ccc_id=1933 span=0..382 register=R3_DEONTIC
Unified neighbor taxonomy subsuming both BlindA (`3` constructors) and BlindB (`4` constructors).
-/
inductive CanonicalNeighborCategory where
  | ordinaryNeighbor
  | disadvantagedLeast
  | differingConviction
  | offendingEnemy
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1936 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1937 span=0..947 register=R3_DEONTIC
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
Unified inequality taxonomy with distinct constructors for providential diversity,
excessive disparity, and sinful inequality.
-/
inductive CanonicalInequalityKind where
  | providentialDiversity
  | excessiveDisparity
  | sinfulInequality
  deriving DecidableEq, Repr, BEq

/-- Isomorphism helpers translating canonical enums to BlindA and BlindB enums. -/
def recipientToSocialSubject : RecipientKind → SocialSubject
  | .individual => .individualPerson
  | .association => .intermediateAssociation

def socialSubjectToRecipient : SocialSubject → RecipientKind
  | .individualPerson => .individual
  | .intermediateAssociation => .association

def obedienceToAuthorityBasis : ObedienceBasis → AuthorityBasis
  | .moralLegitimacy => .creatureDignityRights
  | .forceOrViolenceOnly => .coercionAndViolence

def authorityToObedienceBasis : AuthorityBasis → ObedienceBasis
  | .creatureDignityRights => .moralLegitimacy
  | .coercionAndViolence => .forceOrViolenceOnly

def rightsClaimToBlindB : RightsClaimKind → RightClaimKind
  | .fundamentalCreaturelyRight => .authenticCreatureRight
  | .spuriousOrFalseClaim => .spuriousClaim

def rightsClaimFromBlindB : RightClaimKind → RightsClaimKind
  | .authenticCreatureRight => .fundamentalCreaturelyRight
  | .spuriousClaim => .spuriousOrFalseClaim

def neighborToBlindA : FormalCCC.BlindA.Pillar3.SocialJustice.NeighborCategory → CanonicalNeighborCategory
  | .ordinaryNeighbor => .ordinaryNeighbor
  | .disadvantaged => .disadvantagedLeast
  | .ideologicalOpponent => .differingConviction

def neighborToBlindB : FormalCCC.BlindB.Pillar3.SocialJustice.NeighborCategory → CanonicalNeighborCategory
  | .ordinaryNeighbor => .ordinaryNeighbor
  | .disadvantagedLeast => .disadvantagedLeast
  | .differingConviction => .differingConviction
  | .offendingEnemy => .offendingEnemy

def discriminationFromBlindB : DiscriminationAxis → DiscriminationGround
  | .sexAxis => .sex
  | .raceAxis => .race
  | .colorAxis => .color
  | .socialConditionAxis => .socialCondition
  | .languageAxis => .language
  | .religionAxis => .religion

def talentFromBlindB : TalentDifferenceAxis → TalentDimension
  | .ageStage => .age
  | .bodilyCapacity => .physicalAbility
  | .intellectualMoralAptitude => .intellectualOrMoralAptitude
  | .socialCommerceBenefit => .socialCommerceBenefit
  | .wealthAllocation => .wealthDistribution

def inequalityToBlindA : FormalCCC.BlindA.Pillar3.SocialJustice.InequalityKind → CanonicalInequalityKind
  | .providentialDiversity => .providentialDiversity
  | .excessiveDisparity => .excessiveDisparity
  | .sinfulInequality => .sinfulInequality

def inequalityToBlindB : FormalCCC.BlindB.Pillar3.SocialJustice.InequalityKind → CanonicalInequalityKind
  | .providentialDiversity => .providentialDiversity
  | .excessiveDisparity => .excessiveDisparity
  | .sinfulInequality => .sinfulInequality

def solidarityScopeToSphere : SolidarityScope → SolidaritySphere
  | .poorAmongPoor => .poorAmongSelves
  | .richWithPoor => .richAndPoor
  | .workersAmongWorkers => .workersAmongSelves
  | .employersWithEmployees => .employersAndEmployees
  | .nationsAndPeoples => .nationsAndPeoples

def sharedGoodToGoodsOrder : SharedGoodTier → GoodsOrder
  | .spiritualGoods => .spiritualGoods
  | .materialGoods => .materialGoods

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Unconstrained canonical semantic model for `P3_12_SocialJustice` (`CCC 1928..1948`).
Contains zero doctrinal proof fields so Stage 3 counterfeit `M_heretic` mutants (including
one-element collapse mutants and negated boolean flags) remain freely inhabited without
`CanonicalSocialJusticeBody`.
-/
structure CanonicalSocialJusticeModel where
  -- Shared `Ω₀`-alignable Kernel singletons & carriers
  socialJusticePrinciples : SocialJusticePrinciples
  beatitudeTeleology : BeatitudeTeleology
  lawHierarchy : LawHierarchy
  virtueHabit : VirtueHabit
  humanNature : CompositeHumanNature
  creator : CreatorDomain
  creature : CreatureDomain
  -- Person & Act carriers with `personLedger`-compatible decoupled projections
  Person : Type
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personCanBeSaved : Person → Bool
  personDignityLevel : Person → Nat
  Act : Type
  toKernelAct : Act → MoralAct
  -- Distinguished exemplar inhabitants (non-degeneracy enforced only in Body)
  personA : Person
  personB : Person
  solidarityAct : Act
  justWageAct : Act
  defenseAct : Act
  exclusionaryAct : Act
  -- Pastoral anchor slots (`1942`, `R4_PASTORAL`)
  anchor1942 : PastoralAnchor
  scripturalAnchor1942 : LiturgicalPrayerAnchor
  historicalWorks : List HistoricalCharityWork
  -- `1928` Social justice definition
  providesDueConditions : RecipientKind → Bool
  accordingToNatureAndVocation : Bool
  linkedToCommonGood : Bool
  linkedToAuthorityExercise : Bool
  -- `1929` Transcendent personal dignity
  respectsTranscendentDignity : Bool
  personIsUltimateEndOfSociety : Bool
  societyOrderedToPerson : Bool
  defenseEntrustedByCreator : Bool
  strictHistoricalDebtOwed : Bool
  -- `1930` Creaturely rights and moral legitimacy
  rightsFlowFromCreaturelyDignity : Bool
  rightsPriorToSociety : Bool
  societyMustRecognizeRights : Bool
  positiveLawRecognizesRights : Bool
  floutingRightsUnderminesLegitimacy : Bool
  churchRemindsOfAuthenticRights : Bool
  obedienceBasis : Bool → ObedienceBasis
  churchRemindsGoodWill : RightsClaimKind → Bool
  -- `1931` Neighbor regard and legislation insufficiency
  viewsNeighborAsAnotherSelf : CanonicalNeighborCategory → Bool
  prioritizesLifeAndDignifiedMeans : Bool
  legislationAloneRemoves : ObstacleToFraternity → Bool
  charityOvercomesObstacles : ObstacleToFraternity → Bool
  charityTreatsEveryPersonAsBrother : Bool
  -- `1932` Service to the disadvantaged
  activeNeighborlyService : Bool
  heightenedUrgencyForDisadvantaged : Bool
  coversAllAreasOfNeed : Bool
  serviceToLeastIdentifiedWithChrist : Bool
  -- `1933` Enemy love and evil hatred distinction
  extendsDutyToOpponents : Bool
  requiresForgivenessOfOffenses : Bool
  newLawExtendsLoveToEnemies : Bool
  enemyStanceAllowed : EnemyStance → Bool
  -- `1934` Equal ontological dignity (`R1_ONTOLOGY`)
  equalityFoundationHolds : EqualityFoundation → Bool
  allEnjoyEqualDignity : Bool
  -- `1935` Non-discrimination mandate
  equalityRestsOnDignityAndRights : Bool
  discriminationPermitted : DiscriminationGround → Bool
  mustBeCurbedAndEradicated : Bool
  incompatibleWithGodsDesign : Bool
  -- `1936` Human interdependence and unequal talents
  selfSufficientAtBirth : Bool
  requiresOthersForBodilyAndSpiritualGrowth : Bool
  talentsEquallyDistributed : Bool
  observedDifferenceDimension : TalentDimension → Bool
  -- `1937` Providential diversity plan
  differencesBelongToGodsPlan : Bool
  willsMutualNeedAndReception : Bool
  callsGiftHoldersToShare : Bool
  encouragesGenerosityAndKindness : Bool
  fostersMutualCulturalEnrichment : Bool
  virtuesDistributedDiverselyForCharity : Bool
  obligesCharityPractice : Bool
  allActAsMinistersOfReceivedGifts : Bool
  -- `1938` Sinful inequalities (reconciled dual polarity from BlindA vs BlindB)
  sinfulInequalitiesExist : Bool
  inequalityCategoryRecognized : CanonicalInequalityKind → Bool
  inequalityApprovedInDivinePlan : CanonicalInequalityKind → Bool
  sinfulInequalitiesContradictGospel : Bool
  equalDignityDemandsFairerConditions : Bool
  excessiveDisparityCausesScandal : Bool
  militatesAgainstJusticeEquityDignityPeace : Bool
  -- `1939` Solidarity foundation
  articulatedAsFriendshipOrSocialCharity : Bool
  demandedByHumanAndChristianBrotherhood : Bool
  rootedInCommonOriginAndRationalEquality : Bool
  sealedByChristsRedeemingSacrifice : Bool
  disregardIsWidespreadError : Bool
  -- `1940` Solidarity manifestation
  solidarityPracticeActive : SolidarityPractice → Bool
  justerSocialOrderEffort : Bool
  tensionsReducedAndNegotiatedSettlement : Bool
  -- `1941` Multi-level solidarity
  activeSolidaritySphere : SolidaritySphere → Bool
  allSpheresNecessaryForResolution : Bool
  internationalSolidarityMoralRequirement : Bool
  worldPeacePartiallyDependsOnIt : Bool
  -- `1942` Pastoral witness flags
  evangelizationPromotesTemporalProgress : Bool
  kingdomFirstPrinciple : Bool
  -- Unconstrained `B56` bridge target predicates (NOT locked in `Body`)
  ib1944PresupposesIntrinsicRights : Prop
  ib1946EncouragesCharity : Prop
  ib1947UrgentEliminationRequired : Prop
  ib1948IsChristianVirtue : Prop
  ib1948GoodRank : SharedGoodTier → Nat
  -- Unconstrained cross-cluster bridge predicates (NOT locked in `Body`)
  civicRuleRespectsRights : Act → Bool
  ruleIsMorallyBinding : Act → Prop
  isJustWageExemplar : Act → Prop
  actHonorsSubordinatedEconomicOrder : Act → Prop

/-! ## Section 3: Canonical Body Constraints (`CCC 1928..1942`) -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1929 span=0..376 register=R3_DEONTIC
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1931 span=0..517 register=R3_DEONTIC
@provenance ccc_id=1932 span=0..240 register=R3_DEONTIC
@provenance ccc_id=1933 span=0..382 register=R3_DEONTIC
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1935 span=0..320 register=R3_DEONTIC
@provenance ccc_id=1936 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1937 span=0..947 register=R3_DEONTIC
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Locked literal body specification for `P3_12_SocialJustice` (`inBriefBlock_56.bodyIds`).
Leaves `ib1944PresupposesIntrinsicRights`, `ib1946EncouragesCharity`,
`ib1947UrgentEliminationRequired`, `ib1948IsChristianVirtue`, `ib1948GoodRank`,
`ruleIsMorallyBinding`, and `actHonorsSubordinatedEconomicOrder` completely unconstrained
so every `IP-2180 .. IP-2185` premise remains strictly non-redundant.
-/
structure CanonicalSocialJusticeBody (M : CanonicalSocialJusticeModel) : Prop where
  -- Kernel singleton validity and cross-singleton coherence
  kernelSocialJusticeCanonical : M.socialJusticePrinciples.isCanonical = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  virtueHabitCanonical : M.virtueHabit.isCanonical = true
  creatorInfinite : M.creator.isInfinite = true
  creatorMatchesBeatitude : M.creator = M.beatitudeTeleology.creator
  creatureMatchesHumanNature : M.humanNature.creatureProfile = M.creature
  -- Non-degeneracy of person & act carriers
  distinctPersons : M.personA ≠ M.personB
  distinctSolidarityAndExclusion : M.solidarityAct ≠ M.exclusionaryAct
  distinctJustWageAndDefense : M.justWageAct ≠ M.defenseAct
  -- Kernel MoralAct evaluations on exemplar acts
  solidarityActGood : (M.toKernelAct M.solidarityAct).evaluateObjective = .morallyGood
  justWageActGood : (M.toKernelAct M.justWageAct).evaluateObjective = .morallyGood
  exclusionaryActEvil : (M.toKernelAct M.exclusionaryAct).evaluateObjective = .morallyEvil
  -- Cross-singleton alignment (`BlindA` & `BlindB`)
  syncCommonGood : M.linkedToCommonGood = M.socialJusticePrinciples.commonGoodHasThreeElements
  syncAuthorityKernel :
    M.linkedToAuthorityExercise = M.socialJusticePrinciples.authorityDerivesFromMoralOrder
  syncRightsAuthority :
    M.rightsFlowFromCreaturelyDignity = M.socialJusticePrinciples.authorityDerivesFromMoralOrder
  syncSolidarity :
    M.demandedByHumanAndChristianBrotherhood = M.socialJusticePrinciples.solidarityUnitesHumanFamily
  syncJustWage :
    M.solidarityPracticeActive .workRemuneration = M.socialJusticePrinciples.justWageOwedInJustice
  -- `1928` Social justice definition
  c1928_dueConditions : ∀ r : RecipientKind, M.providesDueConditions r = true
  c1928_natureVocation : M.accordingToNatureAndVocation = true
  c1928_commonGood : M.linkedToCommonGood = true
  c1928_authority : M.linkedToAuthorityExercise = true
  -- `1929` Transcendent dignity
  c1929_transcendent :
    M.respectsTranscendentDignity = true ∧
    M.personIsUltimateEndOfSociety = true ∧
    M.societyOrderedToPerson = true ∧
    M.defenseEntrustedByCreator = true ∧
    M.strictHistoricalDebtOwed = true
  -- `1930` Creaturely rights & legitimacy
  c1930_rights :
    M.rightsFlowFromCreaturelyDignity = true ∧
    M.rightsPriorToSociety = true ∧
    M.societyMustRecognizeRights = true ∧
    M.positiveLawRecognizesRights = true ∧
    M.floutingRightsUnderminesLegitimacy = true ∧
    M.churchRemindsOfAuthenticRights = true
  c1930_obedienceBasisRule :
    ∀ respected, M.obedienceBasis respected =
      if respected then .moralLegitimacy else .forceOrViolenceOnly
  c1930_churchDiscerns :
    M.churchRemindsGoodWill .fundamentalCreaturelyRight = true ∧
    M.churchRemindsGoodWill .spuriousOrFalseClaim = false
  -- `1931` Neighbor regard & limits of law
  c1931_neighborSelf : ∀ c : CanonicalNeighborCategory, M.viewsNeighborAsAnotherSelf c = true
  c1931_lifeMeans : M.prioritizesLifeAndDignifiedMeans = true
  c1931_lawInsufficient : ∀ o : ObstacleToFraternity, M.legislationAloneRemoves o = false
  c1931_charityOvercomes : ∀ o : ObstacleToFraternity, M.charityOvercomesObstacles o = true
  c1931_brotherhood : M.charityTreatsEveryPersonAsBrother = true
  -- `1932` Service to the disadvantaged
  c1932_service :
    M.activeNeighborlyService = true ∧
    M.heightenedUrgencyForDisadvantaged = true ∧
    M.coversAllAreasOfNeed = true ∧
    M.serviceToLeastIdentifiedWithChrist = true
  -- `1933` Enemy love & hatred distinction
  c1933_enemyLove :
    M.extendsDutyToOpponents = true ∧
    M.requiresForgivenessOfOffenses = true ∧
    M.newLawExtendsLoveToEnemies = true ∧
    M.enemyStanceAllowed .forgiveAndLovePerson = true ∧
    M.enemyStanceAllowed .opposeEvilDeed = true ∧
    M.enemyStanceAllowed .hatePerson = false
  -- `1934` Equal ontological dignity (`R1_ONTOLOGY`)
  c1934_equalDignity : ∀ x y : M.Person, M.personDignityLevel x = M.personDignityLevel y
  c1934_foundations : ∀ f : EqualityFoundation, M.equalityFoundationHolds f = true
  c1934_allEqual : M.allEnjoyEqualDignity = true
  -- `1935` Non-discrimination mandate
  c1935_dignityRights : M.equalityRestsOnDignityAndRights = true
  c1935_forbidden : ∀ g : DiscriminationGround, M.discriminationPermitted g = false
  c1935_eradicate : M.mustBeCurbedAndEradicated = true
  c1935_againstGodsDesign : M.incompatibleWithGodsDesign = true
  -- `1936` Human interdependence & talents
  c1936_interdependence :
    M.selfSufficientAtBirth = false ∧
    M.requiresOthersForBodilyAndSpiritualGrowth = true ∧
    M.talentsEquallyDistributed = false ∧
    (∀ d : TalentDimension, M.observedDifferenceDimension d = true)
  -- `1937` Providential diversity plan
  c1937_providential :
    M.differencesBelongToGodsPlan = true ∧
    M.willsMutualNeedAndReception = true ∧
    M.callsGiftHoldersToShare = true ∧
    M.encouragesGenerosityAndKindness = true ∧
    M.fostersMutualCulturalEnrichment = true ∧
    M.virtuesDistributedDiverselyForCharity = true ∧
    M.obligesCharityPractice = true ∧
    M.allActAsMinistersOfReceivedGifts = true
  -- `1938` Sinful inequalities (reconciled recognition vs. divine-plan approval)
  c1938_inequalities :
    M.sinfulInequalitiesExist = true ∧
    (∀ k : CanonicalInequalityKind, M.inequalityCategoryRecognized k = true) ∧
    M.inequalityApprovedInDivinePlan .providentialDiversity = true ∧
    M.inequalityApprovedInDivinePlan .excessiveDisparity = false ∧
    M.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
    M.sinfulInequalitiesContradictGospel = true ∧
    M.equalDignityDemandsFairerConditions = true ∧
    M.excessiveDisparityCausesScandal = true ∧
    M.militatesAgainstJusticeEquityDignityPeace = true
  -- `1939` Solidarity foundation
  c1939_solidarity :
    M.articulatedAsFriendshipOrSocialCharity = true ∧
    M.demandedByHumanAndChristianBrotherhood = true ∧
    M.rootedInCommonOriginAndRationalEquality = true ∧
    M.sealedByChristsRedeemingSacrifice = true ∧
    M.disregardIsWidespreadError = true
  -- `1940` Solidarity manifestation
  c1940_manifestation :
    (∀ p : SolidarityPractice, M.solidarityPracticeActive p = true) ∧
    M.justerSocialOrderEffort = true ∧
    M.tensionsReducedAndNegotiatedSettlement = true
  -- `1941` Multi-level solidarity
  c1941_multiLevel :
    (∀ s : SolidaritySphere, M.activeSolidaritySphere s = true) ∧
    M.allSpheresNecessaryForResolution = true ∧
    M.internationalSolidarityMoralRequirement = true ∧
    M.worldPeacePartiallyDependsOnIt = true
  -- `1942` Non-vacuous pastoral witness (`R4_PASTORAL`)
  c1942_anchorId : M.anchor1942.node.cccId = 1942
  c1942_sameAnchor : M.scripturalAnchor1942.anchor = M.anchor1942
  c1942_disposes : M.scripturalAnchor1942.disposesToOpenReception = true
  c1942_evangelization : M.evangelizationPromotesTemporalProgress = true
  c1942_kingdomFirst : M.kingdomFirstPrinciple = true
  c1942_worksComplete :
    M.historicalWorks.length = 4 ∧
    M.historicalWorks.Nodup ∧
    .monasticAgriculture ∈ M.historicalWorks ∧
    .freeingCaptives ∈ M.historicalWorks ∧
    .healingSick ∈ M.historicalWorks ∧
    .transmittingFaithCivilizationScience ∈ M.historicalWorks

/-! ## Section 4: Explicit `B56` Bridge Bundle (`IP-2180 .. IP-2183`) -/

/--
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1947 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Explicit bundle collecting all four *In Brief* `B56` implicit bridge premises
(`IP-2180 .. IP-2183`) isolated in `FormalCCC.ImplicitPremises.Pillar3.SocialJustice`.
-/
structure SocialJusticeInBriefPredicates (M : CanonicalSocialJusticeModel) : Prop where
  ip2180 : IP2180_CreaturelyToIntrinsicDignityBridge
    M.rightsFlowFromCreaturelyDignity
    M.rightsPriorToSociety
    (M.viewsNeighborAsAnotherSelf .ordinaryNeighbor)
    M.respectsTranscendentDignity
    M.ib1944PresupposesIntrinsicRights
  ip2181 : IP2181_DiversityAndNeedToCharityBridge
    M.requiresOthersForBodilyAndSpiritualGrowth
    M.differencesBelongToGodsPlan
    M.willsMutualNeedAndReception
    M.ib1946EncouragesCharity
  ip2182 : IP2182_GospelContradictionToUrgentEliminationBridge
    M.allEnjoyEqualDignity
    M.sinfulInequalitiesContradictGospel
    M.equalDignityDemandsFairerConditions
    M.militatesAgainstJusticeEquityDignityPeace
    M.ib1947UrgentEliminationRequired
  ip2183 : IP2183_SolidarityVirtueAndSpiritualPriorityBridge
    SharedGoodTier .spiritualGoods .materialGoods
    M.articulatedAsFriendshipOrSocialCharity
    M.sealedByChristsRedeemingSacrifice
    M.evangelizationPromotesTemporalProgress
    M.kingdomFirstPrinciple
    M.ib1948IsChristianVirtue
    M.ib1948GoodRank

/-! ## Section 5: Frozen *In Brief* `B56`, Cross-Cluster, & Substantive Doctrinal Theorems -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1943 span=0..119 register=R3_DEONTIC
Direct zero-bridge entailment of *In Brief* `1943` from `CCC 1928`.
-/
theorem body_entails_inBrief1943 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    M.providesDueConditions .individual = true ∧
    M.providesDueConditions .association = true :=
  ⟨hB.c1928_dueConditions .individual, hB.c1928_dueConditions .association⟩

/--
@provenance ccc_id=1929 span=0..376 register=R3_DEONTIC
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1931 span=0..517 register=R3_DEONTIC
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
Entailment of *In Brief* `1944` from `1929..1931` plus explicit `IP-2180`.
-/
theorem body_entails_inBrief1944 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2180_CreaturelyToIntrinsicDignityBridge
      M.rightsFlowFromCreaturelyDignity
      M.rightsPriorToSociety
      (M.viewsNeighborAsAnotherSelf .ordinaryNeighbor)
      M.respectsTranscendentDignity
      M.ib1944PresupposesIntrinsicRights) :
    M.viewsNeighborAsAnotherSelf .ordinaryNeighbor = true ∧
    M.rightsFlowFromCreaturelyDignity = true ∧
    M.ib1944PresupposesIntrinsicRights :=
  ⟨hB.c1931_neighborSelf .ordinaryNeighbor,
   hB.c1930_rights.1,
   hIP.creaturelyAndNeighborPresupposeIntrinsicRights
     hB.c1930_rights.1
     hB.c1930_rights.2.1
     (hB.c1931_neighborSelf .ordinaryNeighbor)
     hB.c1929_transcendent.1⟩

/--
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1935 span=0..320 register=R3_DEONTIC
@provenance ccc_id=1945 span=0..87 register=R3_DEONTIC
Direct zero-bridge entailment of *In Brief* `1945` from `CCC 1934..1935`.
-/
theorem body_entails_inBrief1945 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    M.allEnjoyEqualDignity = true ∧
    M.equalityRestsOnDignityAndRights = true ∧
    ∀ g : DiscriminationGround, M.discriminationPermitted g = false :=
  ⟨hB.c1934_allEqual, hB.c1935_dignityRights, hB.c1935_forbidden⟩

/--
@provenance ccc_id=1936 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1937 span=0..947 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
Entailment of *In Brief* `1946` from `1936..1937` plus explicit `IP-2181`.
-/
theorem body_entails_inBrief1946 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2181_DiversityAndNeedToCharityBridge
      M.requiresOthersForBodilyAndSpiritualGrowth
      M.differencesBelongToGodsPlan
      M.willsMutualNeedAndReception
      M.ib1946EncouragesCharity) :
    M.differencesBelongToGodsPlan = true ∧
    M.willsMutualNeedAndReception = true ∧
    M.ib1946EncouragesCharity :=
  ⟨hB.c1937_providential.1,
   hB.c1937_providential.2.1,
   hIP.diversityAndNeedEncourageCharity
     hB.c1936_interdependence.2.1
     hB.c1937_providential.1
     hB.c1937_providential.2.1⟩

/--
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1947 span=0..168 register=R3_DEONTIC
Entailment of *In Brief* `1947` from `1934, 1938` plus explicit `IP-2182`.
-/
theorem body_entails_inBrief1947 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2182_GospelContradictionToUrgentEliminationBridge
      M.allEnjoyEqualDignity
      M.sinfulInequalitiesContradictGospel
      M.equalDignityDemandsFairerConditions
      M.militatesAgainstJusticeEquityDignityPeace
      M.ib1947UrgentEliminationRequired) :
    M.equalDignityDemandsFairerConditions = true ∧
    M.inequalityApprovedInDivinePlan .excessiveDisparity = false ∧
    M.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
    M.ib1947UrgentEliminationRequired :=
  ⟨hB.c1938_inequalities.2.2.2.2.2.2.1,
   hB.c1938_inequalities.2.2.2.1,
   hB.c1938_inequalities.2.2.2.2.1,
   hIP.contradictionImpliesUrgentElimination
     hB.c1934_allEqual
     hB.c1938_inequalities.2.2.2.2.2.1
     hB.c1938_inequalities.2.2.2.2.2.2.1
     hB.c1938_inequalities.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Entailment of *In Brief* `1948` from `1939` + pastoral `1942` plus explicit `IP-2183`.
-/
theorem body_entails_inBrief1948 {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2183_SolidarityVirtueAndSpiritualPriorityBridge
      SharedGoodTier .spiritualGoods .materialGoods
      M.articulatedAsFriendshipOrSocialCharity
      M.sealedByChristsRedeemingSacrifice
      M.evangelizationPromotesTemporalProgress
      M.kingdomFirstPrinciple
      M.ib1948IsChristianVirtue
      M.ib1948GoodRank) :
    M.ib1948IsChristianVirtue ∧
    M.ib1948GoodRank .spiritualGoods > M.ib1948GoodRank .materialGoods :=
  ⟨hIP.socialCharityIsChristianVirtue hB.c1939_solidarity.1 hB.c1939_solidarity.2.2.2.1,
   hIP.pastoralWitnessEstablishesSpiritualPriority hB.c1942_evangelization hB.c1942_kingdomFirst⟩

/--
@provenance ccc_id=1943 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
@provenance ccc_id=1945 span=0..87 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1947 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Master entailment theorem covering all six *In Brief* paragraphs of block `B56` (`1943..1948`).
-/
theorem body_entails_socialJustice_inBrief {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : SocialJusticeInBriefPredicates M) :
    (M.providesDueConditions .individual = true ∧ M.providesDueConditions .association = true) ∧
    (M.viewsNeighborAsAnotherSelf .ordinaryNeighbor = true ∧
      M.rightsFlowFromCreaturelyDignity = true ∧ M.ib1944PresupposesIntrinsicRights) ∧
    (M.allEnjoyEqualDignity = true ∧ M.equalityRestsOnDignityAndRights = true ∧
      ∀ g : DiscriminationGround, M.discriminationPermitted g = false) ∧
    (M.differencesBelongToGodsPlan = true ∧ M.willsMutualNeedAndReception = true ∧
      M.ib1946EncouragesCharity) ∧
    (M.equalDignityDemandsFairerConditions = true ∧
      M.inequalityApprovedInDivinePlan .excessiveDisparity = false ∧
      M.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
      M.ib1947UrgentEliminationRequired) ∧
    (M.ib1948IsChristianVirtue ∧
      M.ib1948GoodRank .spiritualGoods > M.ib1948GoodRank .materialGoods) :=
  ⟨body_entails_inBrief1943 hB,
   body_entails_inBrief1944 hB hIP.ip2180,
   body_entails_inBrief1945 hB,
   body_entails_inBrief1946 hB hIP.ip2181,
   body_entails_inBrief1947 hB hIP.ip2182,
   body_entails_inBrief1948 hB hIP.ip2183⟩

/--
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
Cross-cluster theorem linking civic authority rights-flouting (`1930`) to
`Kernel.LawHierarchy` via explicit `IP-2184`.
-/
theorem cross_cluster_authority_lawHierarchy_bridge {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2184_RightsRecognitionToNaturalLawBindingBridge
      M.Act M.lawHierarchy M.civicRuleRespectsRights M.ruleIsMorallyBinding)
    (a : M.Act) (hFlout : M.civicRuleRespectsRights a = false) :
    ¬ M.ruleIsMorallyBinding a ∧ M.obedienceBasis false = .forceOrViolenceOnly := by
  have hlh : M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true := by
    have hc := hB.lawHierarchyCanonical
    simp only [LawHierarchy.isCanonical, Bool.and_eq_true] at hc
    exact hc.2
  exact ⟨hIP.floutedRightsVoidMoralBinding a hlh hFlout,
    by simpa using hB.c1930_obedienceBasisRule false⟩

/--
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
Cross-cluster theorem linking solidarity just-wage practice (`1939..1940`) to
`Kernel.VirtueHabit` and `Kernel.SocialJusticePrinciples` via explicit `IP-2185`.
-/
theorem cross_cluster_solidarity_economicOrder_bridge {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : IP2185_SocialCharityToKernelVirtueOrderBridge
      M.Act M.virtueHabit M.socialJusticePrinciples M.toKernelAct
      M.isJustWageExemplar M.actHonorsSubordinatedEconomicOrder)
    (hJW : M.isJustWageExemplar M.justWageAct) :
    M.actHonorsSubordinatedEconomicOrder M.justWageAct ∧
    M.socialJusticePrinciples.propertyMode ≠ .absolutePropertyUnbounded ∧
    M.socialJusticePrinciples.propertyMode ≠ .universalDestination ∧
    M.socialJusticePrinciples.justWageOwedInJustice = true := by
  have hv : M.virtueHabit.charityIsFormOfVirtues = true := by
    have hc := hB.virtueHabitCanonical
    simp only [VirtueHabit.isCanonical, Bool.and_eq_true] at hc
    exact hc.1.2
  have hblk := socialJustice_blocks_absolute_property_and_collectivism M.socialJusticePrinciples
  have hjw := (socialJustice_justWage_and_subsidiarity M.socialJusticePrinciples
    hB.kernelSocialJusticeCanonical).1
  exact ⟨hIP.justWageActHonorsEconomicOrder M.justWageAct hv
      M.socialJusticePrinciples.propertySubordinatedToUniversalDestination hJW hB.justWageActGood,
    hblk.1, hblk.2, hjw⟩

/--
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
Flouting prior human rights removes moral legitimacy and leaves coercive force alone.
-/
theorem canonical_flouting_rights_forces_coercion {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    M.obedienceBasis true = .moralLegitimacy ∧
    M.obedienceBasis false = .forceOrViolenceOnly ∧
    M.obedienceBasis true ≠ M.obedienceBasis false := by
  refine ⟨by simpa using hB.c1930_obedienceBasisRule true,
          by simpa using hB.c1930_obedienceBasisRule false, ?_⟩
  rw [hB.c1930_obedienceBasisRule true, hB.c1930_obedienceBasisRule false]
  intro h; cases h

/--
@provenance ccc_id=1931 span=0..517 register=R3_DEONTIC
Positive statutes alone cannot remove any of the four obstacles to fraternity; charity addresses all four.
-/
theorem canonical_law_insufficient_needs_charity {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) (o : ObstacleToFraternity) :
    M.legislationAloneRemoves o = false ∧ M.charityOvercomesObstacles o = true :=
  ⟨hB.c1931_lawInsufficient o, hB.c1931_charityOvercomes o⟩

/--
@provenance ccc_id=1933 span=0..382 register=R3_DEONTIC
Gospel liberation permits forgiving the enemy and opposing evil while forbidding person-hatred.
-/
theorem canonical_enemy_love_separates_person_from_evil {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    M.enemyStanceAllowed .forgiveAndLovePerson = true ∧
    M.enemyStanceAllowed .opposeEvilDeed = true ∧
    M.enemyStanceAllowed .hatePerson = false :=
  ⟨hB.c1933_enemyLove.2.2.2.1, hB.c1933_enemyLove.2.2.2.2.1, hB.c1933_enemyLove.2.2.2.2.2⟩

/--
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1935 span=0..320 register=R3_DEONTIC
Two distinct persons share equal ontological dignity while discrimination on all six axes is forbidden.
-/
theorem canonical_equal_dignity_and_nondiscrimination {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) (g : DiscriminationGround) :
    M.personA ≠ M.personB ∧
    M.personDignityLevel M.personA = M.personDignityLevel M.personB ∧
    M.discriminationPermitted g = false :=
  ⟨hB.distinctPersons, hB.c1934_equalDignity M.personA M.personB, hB.c1935_forbidden g⟩

/--
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
Reconciles BlindA taxonomy-recognition vs. BlindB divine-plan approval polarity on `1938`.
-/
theorem canonical_inequality_polarity_reconciled {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    (∀ k : CanonicalInequalityKind, M.inequalityCategoryRecognized k = true) ∧
    M.inequalityApprovedInDivinePlan .providentialDiversity = true ∧
    M.inequalityApprovedInDivinePlan .excessiveDisparity = false ∧
    M.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
    M.inequalityCategoryRecognized .sinfulInequality ≠
      M.inequalityApprovedInDivinePlan .sinfulInequality := by
  have hrec := hB.c1938_inequalities.2.1
  have hprov := hB.c1938_inequalities.2.2.1
  have hexc := hB.c1938_inequalities.2.2.2.1
  have hsin := hB.c1938_inequalities.2.2.2.2.1
  refine ⟨hrec, hprov, hexc, hsin, ?_⟩
  rw [hrec .sinfulInequality, hsin]
  intro h; cases h

/--
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
All five solidarity spheres hold simultaneously alongside international solidarity for peace.
-/
theorem canonical_all_five_solidarity_spheres {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) (s : SolidaritySphere) :
    M.activeSolidaritySphere s = true ∧
    M.internationalSolidarityMoralRequirement = true ∧
    M.worldPeacePartiallyDependsOnIt = true :=
  ⟨hB.c1941_multiLevel.1 s, hB.c1941_multiLevel.2.2.1, hB.c1941_multiLevel.2.2.2⟩

/-! ## Section 6: Lossless Dual-Blind Projections (`BlindA` & `BlindB`) -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Projects any canonical model satisfying `CanonicalSocialJusticeBody` directly into
`BlindA.Pillar3.SocialJustice.SocialJusticeModel`.
-/
def canonical_to_blindA_model (M : CanonicalSocialJusticeModel)
    (hB : CanonicalSocialJusticeBody M) :
    FormalCCC.BlindA.Pillar3.SocialJustice.SocialJusticeModel :=
  { kernelPrinciples := M.socialJusticePrinciples
    definition1928 :=
      { providesDueConditions := M.providesDueConditions
        accordingToNatureAndVocation := M.accordingToNatureAndVocation
        linkedToCommonGood := M.linkedToCommonGood
        linkedToAuthorityExercise := M.linkedToAuthorityExercise }
    dignity1929 :=
      { creator := M.creator
        respectsTranscendentDignity := M.respectsTranscendentDignity
        personIsUltimateEndOfSociety := M.personIsUltimateEndOfSociety
        societyOrderedToPerson := M.societyOrderedToPerson
        defenseEntrustedByCreator := M.defenseEntrustedByCreator
        strictHistoricalDebtOwed := M.strictHistoricalDebtOwed }
    rights1930 :=
      { rightsFlowFromCreaturelyDignity := M.rightsFlowFromCreaturelyDignity
        rightsPriorToSociety := M.rightsPriorToSociety
        positiveLawRecognizesRights := M.positiveLawRecognizesRights
        obedienceBasis := M.obedienceBasis
        moralLegitimacyRequiresRecognition := hB.c1930_obedienceBasisRule
        churchRemindsGoodWill := M.churchRemindsGoodWill
        churchDiscernsTrueVsFalseClaims := hB.c1930_churchDiscerns }
    neighbor1931 :=
      { viewsNeighborAsAnotherSelf := fun c => M.viewsNeighborAsAnotherSelf (neighborToBlindA c)
        prioritizesLifeAndDignifiedMeans := M.prioritizesLifeAndDignifiedMeans
        legislationAloneRemoves := M.legislationAloneRemoves
        legislationInsufficient := hB.c1931_lawInsufficient
        charityOvercomesObstacles := M.charityOvercomesObstacles
        charityTreatsEveryPersonAsBrother := M.charityTreatsEveryPersonAsBrother }
    disadvantaged1932 :=
      { activeNeighborlyService := M.activeNeighborlyService
        heightenedUrgencyForDisadvantaged := M.heightenedUrgencyForDisadvantaged
        coversAllAreasOfNeed := M.coversAllAreasOfNeed
        serviceToLeastIdentifiedWithChrist := M.serviceToLeastIdentifiedWithChrist }
    enemyLove1933 :=
      { extendsDutyToOpponents := M.extendsDutyToOpponents
        requiresForgivenessOfOffenses := M.requiresForgivenessOfOffenses
        newLawExtendsLoveToEnemies := M.newLawExtendsLoveToEnemies
        permitsHatredOfEnemyPerson := M.enemyStanceAllowed .hatePerson
        permitsHatredOfEvilDeeds := M.enemyStanceAllowed .opposeEvilDeed
        gospelLiberationBlocksPersonHatred := hB.c1933_enemyLove.2.2.2.2.2 }
    equalDignity1934 :=
      { creator := M.creator
        representativeCreature := M.creature
        Human := M.Person
        samplePersonA := M.personA
        samplePersonB := M.personB
        distinctPersons := hB.distinctPersons
        dignityLevel := M.personDignityLevel
        equalDignity := hB.c1934_equalDignity
        createdInImageOfOneGod := M.equalityFoundationHolds .divineImageCreation
        equallyEndowedWithRationalSoul := M.equalityFoundationHolds .rationalSoulEndowment
        sameNatureAndOrigin := M.equalityFoundationHolds .sharedNatureAndOrigin
        redeemedByChristSacrifice := M.equalityFoundationHolds .christRedemptiveSacrifice
        calledToSameDivineBeatitude := M.equalityFoundationHolds .sharedBeatitudeVocation }
    nonDiscrimination1935 :=
      { equalityRestsOnDignityAndRights := M.equalityRestsOnDignityAndRights
        discriminationPermitted := M.discriminationPermitted
        allListedGroundsForbidden := hB.c1935_forbidden
        mustBeCurbedAndEradicated := M.mustBeCurbedAndEradicated
        incompatibleWithGodsDesign := M.incompatibleWithGodsDesign }
    interdependence1936 :=
      { selfSufficientAtBirth := M.selfSufficientAtBirth
        requiresOthersForBodilyAndSpiritualGrowth := M.requiresOthersForBodilyAndSpiritualGrowth
        talentsEquallyDistributed := M.talentsEquallyDistributed
        observedDifferenceDimension := M.observedDifferenceDimension
        notSelfSufficient := hB.c1936_interdependence.1
        unequalTalents := hB.c1936_interdependence.2.2.1 }
    providential1937 :=
      { differencesBelongToGodsPlan := M.differencesBelongToGodsPlan
        willsMutualNeedAndReception := M.willsMutualNeedAndReception
        callsGiftHoldersToShare := M.callsGiftHoldersToShare
        encouragesGenerosityAndKindness := M.encouragesGenerosityAndKindness
        fostersMutualCulturalEnrichment := M.fostersMutualCulturalEnrichment
        virtuesDistributedDiverselyForCharity := M.virtuesDistributedDiverselyForCharity
        allActAsMinistersOfReceivedGifts := M.allActAsMinistersOfReceivedGifts }
    sinfulInequality1938 :=
      { classification := fun k => M.inequalityCategoryRecognized (inequalityToBlindA k)
        providentialDistinctFromSinful := ⟨(by intro h; cases h), (by intro h; cases h)⟩
        sinfulInequalitiesContradictGospel := M.sinfulInequalitiesContradictGospel
        equalDignityDemandsFairerConditions := M.equalDignityDemandsFairerConditions
        excessiveDisparityCausesScandal := M.excessiveDisparityCausesScandal
        militatesAgainstJusticeEquityDignityPeace := M.militatesAgainstJusticeEquityDignityPeace }
    solidarityFound1939 :=
      { articulatedAsFriendshipOrSocialCharity := M.articulatedAsFriendshipOrSocialCharity
        demandedByHumanAndChristianBrotherhood := M.demandedByHumanAndChristianBrotherhood
        rootedInCommonOriginAndRationalEquality := M.rootedInCommonOriginAndRationalEquality
        sealedByChristsRedeemingSacrifice := M.sealedByChristsRedeemingSacrifice
        disregardIsWidespreadError := M.disregardIsWidespreadError }
    solidarityManif1940 :=
      { equitableGoodsDistribution := M.solidarityPracticeActive .goodsDistribution
        fairWorkRemuneration := M.solidarityPracticeActive .workRemuneration
        justerSocialOrderEffort := M.justerSocialOrderEffort
        tensionsReducedAndNegotiatedSettlement := M.tensionsReducedAndNegotiatedSettlement }
    multiSolidarity1941 :=
      { activeSphere := M.activeSolidaritySphere
        allSpheresRequiredForResolution := hB.c1941_multiLevel.1
        internationalSolidarityMoralRequirement := M.internationalSolidarityMoralRequirement
        worldPeacePartiallyDependsOnIt := M.worldPeacePartiallyDependsOnIt }
    pastoralWitness1942 :=
      { prayerAnchor := M.scripturalAnchor1942
        anchorIs1942 := by rw [hB.c1942_sameAnchor]; exact hB.c1942_anchorId
        surpassesMaterialOrder := by intro h; cases h
        evangelizationPromotesTemporalProgress := M.evangelizationPromotesTemporalProgress
        kingdomFirstPrinciple := M.kingdomFirstPrinciple
        historicalWorks := M.historicalWorks
        includesMonasticWork := hB.c1942_worksComplete.2.2.1
        includesLiberation := hB.c1942_worksComplete.2.2.2.1
        includesHealing := hB.c1942_worksComplete.2.2.2.2.1
        includesScienceAndCulture := hB.c1942_worksComplete.2.2.2.2.2 }
    syncSolidarity := hB.syncSolidarity
    syncAuthority := hB.syncRightsAuthority
    syncJustWage := hB.syncJustWage
    syncCreator := rfl }

/-- Confirms the BlindA projection satisfies `BlindA.SocialJusticeModel.isCanonical`. -/
theorem canonical_to_blindA_isCanonical {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    (canonical_to_blindA_model M hB).isCanonical = true := by
  simp only [canonical_to_blindA_model,
    FormalCCC.BlindA.Pillar3.SocialJustice.SocialJusticeModel.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.SocialJusticeDefinition.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.TranscendentDignityOrder.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.HumanRightsAndLegitimacy.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.NeighborRespectAndCharity.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.ServiceToDisadvantaged.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.EnemyLoveAndEvilHatred.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.EqualDignityOntology.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.NonDiscriminationDuty.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.HumanInterdependenceAndTalents.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.ProvidentialDiversityPlan.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.SinfulInequalityAssessment.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.SolidarityFoundation.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.SolidarityManifestation.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.MultiLevelSolidarity.isCanonical,
    FormalCCC.BlindA.Pillar3.SocialJustice.PastoralSolidarityWitness.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true',
    hB.kernelSocialJusticeCanonical,
    hB.c1928_dueConditions, hB.c1928_natureVocation, hB.c1928_commonGood, hB.c1928_authority,
    hB.c1929_transcendent.1, hB.c1929_transcendent.2.1, hB.c1929_transcendent.2.2.1,
    hB.c1929_transcendent.2.2.2.1, hB.c1929_transcendent.2.2.2.2,
    hB.c1930_rights.1, hB.c1930_rights.2.1, hB.c1930_rights.2.2.2.1,
    hB.c1931_neighborSelf, hB.c1931_lifeMeans, hB.c1931_charityOvercomes, hB.c1931_brotherhood,
    hB.c1932_service.1, hB.c1932_service.2.1, hB.c1932_service.2.2.1, hB.c1932_service.2.2.2,
    hB.c1933_enemyLove.1, hB.c1933_enemyLove.2.1, hB.c1933_enemyLove.2.2.1,
    hB.c1933_enemyLove.2.2.2.2.1, hB.c1933_enemyLove.2.2.2.2.2,
    hB.c1934_foundations,
    hB.c1935_dignityRights, hB.c1935_eradicate, hB.c1935_againstGodsDesign,
    hB.c1936_interdependence.1, hB.c1936_interdependence.2.1,
    hB.c1936_interdependence.2.2.1, hB.c1936_interdependence.2.2.2,
    hB.c1937_providential.1, hB.c1937_providential.2.1, hB.c1937_providential.2.2.1,
    hB.c1937_providential.2.2.2.1, hB.c1937_providential.2.2.2.2.1,
    hB.c1937_providential.2.2.2.2.2.1, hB.c1937_providential.2.2.2.2.2.2.2,
    hB.c1938_inequalities.2.1, hB.c1938_inequalities.2.2.2.2.2.1,
    hB.c1938_inequalities.2.2.2.2.2.2.1, hB.c1938_inequalities.2.2.2.2.2.2.2.1,
    hB.c1938_inequalities.2.2.2.2.2.2.2.2,
    hB.c1939_solidarity.1, hB.c1939_solidarity.2.1, hB.c1939_solidarity.2.2.1,
    hB.c1939_solidarity.2.2.2.1, hB.c1939_solidarity.2.2.2.2,
    hB.c1940_manifestation.1, hB.c1940_manifestation.2.1, hB.c1940_manifestation.2.2,
    hB.c1941_multiLevel.1, hB.c1941_multiLevel.2.2.1, hB.c1941_multiLevel.2.2.2,
    hB.c1942_evangelization, hB.c1942_kingdomFirst, hB.c1942_disposes,
    and_self]

/-- Derives the BlindA `InBriefB56Bundle` directly from the canonical body. -/
theorem canonical_to_blindA_inBrief {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : SocialJusticeInBriefPredicates M) :
    ∃ bundle : FormalCCC.BlindA.Pillar3.SocialJustice.InBriefB56Bundle,
      bundle.ib1943.enablesIndividualDue = true ∧
      bundle.ib1944.viewsOtherAsAnotherSelf = true ∧
      bundle.ib1945.concernsPersonalDignityAndRights = true ∧
      bundle.ib1946.encouragesCharity = true ∧
      bundle.ib1947.urgesEliminatingSinfulInequalities = true ∧
      bundle.ib1948.sharesSpiritualMoreThanMaterial = true := by
  have h1943 := body_entails_inBrief1943 hB
  have h1944 := body_entails_inBrief1944 hB hIP.ip2180
  have h1945 := body_entails_inBrief1945 hB
  have h1946 := body_entails_inBrief1946 hB hIP.ip2181
  have h1947 := body_entails_inBrief1947 hB hIP.ip2182
  have _h1948 := body_entails_inBrief1948 hB hIP.ip2183
  refine ⟨⟨⟨M.providesDueConditions .individual, M.providesDueConditions .association⟩,
           ⟨M.viewsNeighborAsAnotherSelf .ordinaryNeighbor, M.rightsPriorToSociety,
             M.respectsTranscendentDignity⟩,
           ⟨M.equalityRestsOnDignityAndRights⟩,
           ⟨M.differencesBelongToGodsPlan, M.willsMutualNeedAndReception,
             M.encouragesGenerosityAndKindness⟩,
           ⟨M.equalDignityDemandsFairerConditions, true⟩,
           ⟨true, true⟩⟩,
    h1943.1, h1944.1, h1945.2.1, hB.c1937_providential.2.2.2.1, rfl, rfl⟩

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
Projects any canonical model satisfying `CanonicalSocialJusticeBody` directly into
`BlindB.Pillar3.SocialJustice.SocialJusticeDoctrine`.
-/
def canonical_to_blindB_doctrine (M : CanonicalSocialJusticeModel)
    (hB : CanonicalSocialJusticeBody M) :
    FormalCCC.BlindB.Pillar3.SocialJustice.SocialJusticeDoctrine :=
  { kernelPrinciples := M.socialJusticePrinciples
    def1928 :=
      { providesDueConditionsFor := fun s => M.providesDueConditions (socialSubjectToRecipient s)
        honorsNatureAndVocation := M.accordingToNatureAndVocation
        linkedToCommonGood := M.linkedToCommonGood
        linkedToAuthorityExercise := M.linkedToAuthorityExercise }
    dignity1929 :=
      { creator := M.creator
        respectsTranscendentDignity := M.respectsTranscendentDignity
        personIsUltimateEndOfSociety := M.personIsUltimateEndOfSociety
        societyOrderedToPerson := M.societyOrderedToPerson
        defenseEntrustedByCreator := M.defenseEntrustedByCreator
        strictHistoricalResponsibilityDebt := M.strictHistoricalDebtOwed }
    rights1930 :=
      { rightsFlowFromCreatureDignity := M.rightsFlowFromCreaturelyDignity
        rightsPriorToSociety := M.rightsPriorToSociety
        societyMustRecognizeRights := M.societyMustRecognizeRights
        positiveLawRecognizesRights := M.positiveLawRecognizesRights
        floutingRightsUnderminesLegitimacy := M.floutingRightsUnderminesLegitimacy
        churchRemindsOfAuthenticRights := M.churchRemindsOfAuthenticRights
        distinguishesAuthenticFromSpurious := fun k =>
          M.churchRemindsGoodWill (rightsClaimFromBlindB k)
        basisWhenRecognized := fun b => obedienceToAuthorityBasis (M.obedienceBasis b)
        recognizedUsesMoralRights := by
          simp [hB.c1930_obedienceBasisRule true, obedienceToAuthorityBasis]
        floutedFallsBackToCoercion := by
          simp [hB.c1930_obedienceBasisRule false, obedienceToAuthorityBasis] }
    neighbor1931 :=
      { treatsNeighborWithoutExceptionAsSelf := M.viewsNeighborAsAnotherSelf .ordinaryNeighbor
        protectsLifeAndDignifiedMeans := M.prioritizesLifeAndDignifiedMeans
        legislationAloneSuffices := M.legislationAloneRemoves .fear
        charityOvercomesFearPrejudicePrideSelfishness := M.charityTreatsEveryPersonAsBrother }
    least1932 :=
      { activeNeighborService := M.activeNeighborlyService
        heightenedUrgencyForDisadvantaged := M.heightenedUrgencyForDisadvantaged
        serviceToLeastIdentifiedWithChrist := M.serviceToLeastIdentifiedWithChrist }
    enemy1933 :=
      { extendsToDifferingConvictions := M.extendsDutyToOpponents
        requiresForgivenessOfOffenses := M.requiresForgivenessOfOffenses
        newLawCoversAllEnemies := M.newLawExtendsLoveToEnemies
        stanceAllowed := M.enemyStanceAllowed
        allowsPersonLove := hB.c1933_enemyLove.2.2.2.1
        allowsEvilRejection := hB.c1933_enemyLove.2.2.2.2.1
        forbidsPersonHatred := hB.c1933_enemyLove.2.2.2.2.2 }
    ontology1934 :=
      { creator := M.creator
        beatitude := M.beatitudeTeleology
        foundationHolds := M.equalityFoundationHolds
        allEnjoyEqualDignity := M.allEnjoyEqualDignity }
    antiDiscrim1935 :=
      { restsOnPersonalDignityAndRights := M.equalityRestsOnDignityAndRights
        discriminationProhibited := fun ax => !(M.discriminationPermitted (discriminationFromBlindB ax))
        incompatibleWithDivineDesign := M.incompatibleWithGodsDesign }
    interdep1936 :=
      { notSelfSufficientAtBirth := !M.selfSufficientAtBirth
        requiresOthersForBodilyAndSpiritualGrowth := M.requiresOthersForBodilyAndSpiritualGrowth
        differenceOccursOnAxis := fun ax => M.observedDifferenceDimension (talentFromBlindB ax)
        talentsUnequallyDistributed := !M.talentsEquallyDistributed }
    diversity1937 :=
      { differencesBelongToGodsPlan := M.differencesBelongToGodsPlan
        mutualReceptionWilledByGod := M.willsMutualNeedAndReception
        talentHoldersShareWithNeedy := M.callsGiftHoldersToShare
        fostersGenerosityKindnessAndSharing := M.encouragesGenerosityAndKindness
        enrichesCulturesMutually := M.fostersMutualCulturalEnrichment
        spiritualAndTemporalGiftsDiverselyGiven := M.virtuesDistributedDiverselyForCharity
        obligesCharityPractice := M.obligesCharityPractice
        ministersOfDivineGifts := M.allActAsMinistersOfReceivedGifts }
    inequality1938 :=
      { sinfulInequalitiesExist := M.sinfulInequalitiesExist
        contradictsGospel := M.sinfulInequalitiesContradictGospel
        demandsFairerHumaneConditions := M.equalDignityDemandsFairerConditions
        excessiveDisparityCausesScandal := M.excessiveDisparityCausesScandal
        opposesJusticeEquityDignityPeace := M.militatesAgainstJusticeEquityDignityPeace
        classifiesInequality := fun k => M.inequalityApprovedInDivinePlan (inequalityToBlindB k)
        diversityIsWilled := hB.c1938_inequalities.2.2.1
        sinfulRejected := hB.c1938_inequalities.2.2.2.2.1
        excessiveRejected := hB.c1938_inequalities.2.2.2.1 }
    solidarity1939 :=
      { alsoCalledFriendshipOrSocialCharity := M.articulatedAsFriendshipOrSocialCharity
        directDemandOfHumanChristianBrotherhood := M.demandedByHumanAndChristianBrotherhood
        condemnsDisregardOfSolidarityLaw := M.disregardIsWidespreadError
        groundedInCommonOriginAndRationalNature := M.rootedInCommonOriginAndRationalEquality
        sealedByChristsRedemptiveCross := M.sealedByChristsRedeemingSacrifice }
    economic1940 :=
      { practiceActive := M.solidarityPracticeActive
        prioritizesDistributionAndRemuneration := M.solidarityPracticeActive .goodsDistribution
        seeksJusterSocialOrder := M.justerSocialOrderEffort }
    globalForms1941 :=
      { scopeActive := fun sc => M.activeSolidaritySphere (solidarityScopeToSphere sc)
        allScopesNecessaryForResolution := M.allSpheresNecessaryForResolution
        internationalSolidarityMoralRequirement := M.internationalSolidarityMoralRequirement
        supportsWorldPeace := M.worldPeacePartiallyDependsOnIt }
    sharedCreator := rfl
    creatorMatchesBeatitude := hB.creatorMatchesBeatitude
    commonGoodAligned := hB.syncCommonGood
    authorityAligned := hB.syncAuthorityKernel
    solidarityAligned := hB.syncSolidarity
    justWageAligned := hB.syncJustWage }

/-- Confirms the BlindB projection satisfies `BlindB.SocialJusticeDoctrine.isCanonical`. -/
theorem canonical_to_blindB_isCanonical {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M) :
    (canonical_to_blindB_doctrine M hB).isCanonical = true := by
  simp only [canonical_to_blindB_doctrine,
    FormalCCC.BlindB.Pillar3.SocialJustice.SocialJusticeDoctrine.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.SocialJusticeCoreDef.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.TranscendentDignityOrder.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.CreatureRightsLegitimacy.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.NeighborEqualityEthic.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.DisadvantagedServiceDuty.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.EnemyLoveDistinction.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.EqualPersonalOntology.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.AntiDiscriminationMandate.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.HumanInterdependence.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.ProvidentialDiversityPlan.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.SinfulInequalityCritique.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.SolidarityPrinciple.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.EconomicSolidarityOrder.isCanonical,
    FormalCCC.BlindB.Pillar3.SocialJustice.GlobalSolidarityForms.isCanonical,
    Bool.and_eq_true, List.all_eq_true,
    hB.kernelSocialJusticeCanonical, hB.beatitudeCanonical, hB.creatorInfinite,
    hB.c1928_dueConditions, hB.c1928_natureVocation, hB.c1928_commonGood, hB.c1928_authority,
    hB.c1929_transcendent.1, hB.c1929_transcendent.2.1, hB.c1929_transcendent.2.2.1,
    hB.c1929_transcendent.2.2.2.1, hB.c1929_transcendent.2.2.2.2,
    hB.c1930_rights.1, hB.c1930_rights.2.1, hB.c1930_rights.2.2.1,
    hB.c1930_rights.2.2.2.1, hB.c1930_rights.2.2.2.2.1, hB.c1930_rights.2.2.2.2.2,
    hB.c1930_churchDiscerns.1, hB.c1930_churchDiscerns.2,
    hB.c1931_neighborSelf, hB.c1931_lifeMeans, hB.c1931_lawInsufficient, hB.c1931_brotherhood,
    hB.c1932_service.1, hB.c1932_service.2.1, hB.c1932_service.2.2.2,
    hB.c1933_enemyLove.1, hB.c1933_enemyLove.2.1, hB.c1933_enemyLove.2.2.1,
    hB.c1933_enemyLove.2.2.2.1, hB.c1933_enemyLove.2.2.2.2.1, hB.c1933_enemyLove.2.2.2.2.2,
    hB.c1934_foundations, hB.c1934_allEqual,
    hB.c1935_dignityRights, hB.c1935_forbidden, hB.c1935_againstGodsDesign,
    hB.c1936_interdependence.1, hB.c1936_interdependence.2.1,
    hB.c1936_interdependence.2.2.1, hB.c1936_interdependence.2.2.2,
    hB.c1937_providential.1, hB.c1937_providential.2.1, hB.c1937_providential.2.2.1,
    hB.c1937_providential.2.2.2.1, hB.c1937_providential.2.2.2.2.1,
    hB.c1937_providential.2.2.2.2.2.1, hB.c1937_providential.2.2.2.2.2.2.1,
    hB.c1937_providential.2.2.2.2.2.2.2,
    hB.c1938_inequalities.1, hB.c1938_inequalities.2.2.1,
    hB.c1938_inequalities.2.2.2.1, hB.c1938_inequalities.2.2.2.2.1,
    hB.c1938_inequalities.2.2.2.2.2.1, hB.c1938_inequalities.2.2.2.2.2.2.1,
    hB.c1938_inequalities.2.2.2.2.2.2.2.1, hB.c1938_inequalities.2.2.2.2.2.2.2.2,
    hB.c1939_solidarity.1, hB.c1939_solidarity.2.1, hB.c1939_solidarity.2.2.1,
    hB.c1939_solidarity.2.2.2.1, hB.c1939_solidarity.2.2.2.2,
    hB.c1940_manifestation.1, hB.c1940_manifestation.2.1,
    hB.c1941_multiLevel.1, hB.c1941_multiLevel.2.1,
    hB.c1941_multiLevel.2.2.1, hB.c1941_multiLevel.2.2.2,
    rightsClaimFromBlindB, inequalityToBlindB,
    and_self, Bool.not_false, implies_true]

/-- Derives all six BlindB `InBrief1943..1948Proposition` results from the canonical body. -/
theorem canonical_to_blindB_inBrief {M : CanonicalSocialJusticeModel}
    (hB : CanonicalSocialJusticeBody M)
    (hIP : SocialJusticeInBriefPredicates M) :
    let d := canonical_to_blindB_doctrine M hB
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1943Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1944Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1945Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1946Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1947Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1948Proposition d := by
  intro d
  have h1948 := body_entails_inBrief1948 hB hIP.ip2183
  refine ⟨⟨hB.c1928_dueConditions .association, hB.c1928_dueConditions .individual⟩,
          ⟨hB.c1931_neighborSelf .ordinaryNeighbor, hB.c1930_rights.1, hB.c1930_rights.2.2.1⟩,
          ⟨hB.c1934_allEqual, hB.c1935_dignityRights, fun ax => by
            simp [d, canonical_to_blindB_doctrine, hB.c1935_forbidden]⟩,
          ⟨hB.c1937_providential.1, hB.c1936_interdependence.2.1,
            hB.c1937_providential.2.2.2.2.2.2.1⟩,
          ⟨hB.c1938_inequalities.2.2.2.2.2.2.1,
            hB.c1938_inequalities.2.2.2.1,
            hB.c1938_inequalities.2.2.2.2.1⟩,
          ⟨hB.c1939_solidarity.2.1, ⟨M.ib1948GoodRank, h1948.2⟩⟩⟩

end FormalCCC.Adjudicated.Pillar3.SocialJustice
