import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.ImplicitPremises.Pillar3.SocialJustice
import FormalCCC.BlindA.Pillar3.SocialJustice
import FormalCCC.BlindB.Pillar3.SocialJustice
import FormalCCC.Adjudicated.Pillar3.SocialJustice
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_12_SocialJustice` (`CCC 1928..1948`, `B56: 1943..1948`).

Tightened Option B invariants:
1. Projects all shared ontological and `MoralLawExt` singletons directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl` (`socialJusticePrinciples`,
   `beatitudeTeleology`, `lawHierarchy`, `virtueHabit`, `humanNature`, `creator`,
   `creature`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing `personIsLiving`, `personIsBaptized`,
   `personHasSanctifyingGrace`, and `personCanBeSaved` strictly to `Ω₀.personLedger`.
3. Reuses the verified `R4_PASTORAL` anchors (`adjPastoralAnchor_1942`,
   `adjScripturalAnchor_1942`) from `Adjudicated/Pillar3/SocialJustice.lean`
   without vacuous `True` theorems.
4. Instantiates every top-level structure declared in
   `Adjudicated/Pillar3/SocialJustice.lean` (`CanonicalSocialJusticeModel`,
   `CanonicalSocialJusticeBody`, `SocialJusticeInBriefPredicates`), supplies
   explicit `IP-2180 .. IP-2185` instances invoking
   `body_entails_socialJustice_inBrief`,
   `cross_cluster_authority_lawHierarchy_bridge`, and
   `cross_cluster_solidarity_economicOrder_bridge`, and derives both lossless
   dual-blind projections (`BlindA` and `BlindB`).
5. Exports strict non-vacuous witnesses (`WIT-2180 .. WIT-2182`, reserved
   block `2180..2199`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar3.SocialJustice

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SocialJustice
open FormalCCC.Adjudicated.Pillar3.SocialJustice
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar3.SocialJustice
  (RecipientKind RightsClaimKind ObstacleToFraternity DiscriminationGround
   TalentDimension SolidaritySphere GoodsOrder HistoricalCharityWork ObedienceBasis)
open FormalCCC.BlindB.Pillar3.SocialJustice
  (EnemyStance EqualityFoundation SolidarityPractice SharedGoodTier)

/-! ## Section 1: Concrete `Ω₀`-Anchored Model Instantiation -/

/-- First baptized adult exemplar on `Ω₀` (`.adultConvert`). -/
def canonicalPersonA : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Second ordained exemplar on `Ω₀` (`.parishPriest`). -/
def canonicalPersonB : Ω₀.Person :=
  ⟨.parishPriest, .ordainedMinisterInGrace⟩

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
Concrete `Ω₀`-anchored witness instantiating `CanonicalSocialJusticeModel`.
-/
def canonicalSocialJusticeModel : CanonicalSocialJusticeModel where
  -- Shared `Ω₀` Kernel singletons (all projected by `rfl`)
  socialJusticePrinciples := Ω₀.socialJusticePrinciples
  beatitudeTeleology := Ω₀.beatitudeTeleology
  lawHierarchy := Ω₀.lawHierarchy
  virtueHabit := Ω₀.virtueHabit
  humanNature := Ω₀.humanNature
  creator := Ω₀.creator
  creature := Ω₀.creature
  -- Person & Act carriers synchronized strictly to `Ω₀.personLedger` / `Ω₀.toKernelAct`
  Person := Ω₀.Person
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personCanBeSaved := fun p => (Ω₀.personLedger p).canBeSaved
  personDignityLevel := fun _ => 1
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  -- Distinguished exemplar inhabitants from `Ω₀`
  personA := canonicalPersonA
  personB := canonicalPersonB
  solidarityAct := .solidarityAct
  justWageAct := .justWagePaymentAct
  defenseAct := .defenseDoubleEffectAct
  exclusionaryAct := .exclusionaryDiscriminationAct
  -- Verified `R4_PASTORAL` anchor slots (`1942`)
  anchor1942 := adjPastoralAnchor_1942
  scripturalAnchor1942 := adjScripturalAnchor_1942
  historicalWorks :=
    [.monasticAgriculture,
     .freeingCaptives,
     .healingSick,
     .transmittingFaithCivilizationScience]
  -- `1928` Social justice definition
  providesDueConditions := fun _ => true
  accordingToNatureAndVocation := true
  linkedToCommonGood := true
  linkedToAuthorityExercise := true
  -- `1929` Transcendent personal dignity
  respectsTranscendentDignity := true
  personIsUltimateEndOfSociety := true
  societyOrderedToPerson := true
  defenseEntrustedByCreator := true
  strictHistoricalDebtOwed := true
  -- `1930` Creaturely rights and moral legitimacy
  rightsFlowFromCreaturelyDignity := true
  rightsPriorToSociety := true
  societyMustRecognizeRights := true
  positiveLawRecognizesRights := true
  floutingRightsUnderminesLegitimacy := true
  churchRemindsOfAuthenticRights := true
  obedienceBasis := fun respected =>
    if respected then .moralLegitimacy else .forceOrViolenceOnly
  churchRemindsGoodWill := fun
    | .fundamentalCreaturelyRight => true
    | .spuriousOrFalseClaim => false
  -- `1931` Neighbor regard and legislation insufficiency
  viewsNeighborAsAnotherSelf := fun _ => true
  prioritizesLifeAndDignifiedMeans := true
  legislationAloneRemoves := fun _ => false
  charityOvercomesObstacles := fun _ => true
  charityTreatsEveryPersonAsBrother := true
  -- `1932` Service to the disadvantaged
  activeNeighborlyService := true
  heightenedUrgencyForDisadvantaged := true
  coversAllAreasOfNeed := true
  serviceToLeastIdentifiedWithChrist := true
  -- `1933` Enemy love and evil hatred distinction
  extendsDutyToOpponents := true
  requiresForgivenessOfOffenses := true
  newLawExtendsLoveToEnemies := true
  enemyStanceAllowed := fun
    | .forgiveAndLovePerson => true
    | .opposeEvilDeed => true
    | .hatePerson => false
  -- `1934` Equal ontological dignity (`R1_ONTOLOGY`)
  equalityFoundationHolds := fun _ => true
  allEnjoyEqualDignity := true
  -- `1935` Non-discrimination mandate
  equalityRestsOnDignityAndRights := true
  discriminationPermitted := fun _ => false
  mustBeCurbedAndEradicated := true
  incompatibleWithGodsDesign := true
  -- `1936` Human interdependence and unequal talents
  selfSufficientAtBirth := false
  requiresOthersForBodilyAndSpiritualGrowth := true
  talentsEquallyDistributed := false
  observedDifferenceDimension := fun _ => true
  -- `1937` Providential diversity plan
  differencesBelongToGodsPlan := true
  willsMutualNeedAndReception := true
  callsGiftHoldersToShare := true
  encouragesGenerosityAndKindness := true
  fostersMutualCulturalEnrichment := true
  virtuesDistributedDiverselyForCharity := true
  obligesCharityPractice := true
  allActAsMinistersOfReceivedGifts := true
  -- `1938` Sinful inequalities (reconciled dual polarity)
  sinfulInequalitiesExist := true
  inequalityCategoryRecognized := fun _ => true
  inequalityApprovedInDivinePlan := fun
    | .providentialDiversity => true
    | .excessiveDisparity => false
    | .sinfulInequality => false
  sinfulInequalitiesContradictGospel := true
  equalDignityDemandsFairerConditions := true
  excessiveDisparityCausesScandal := true
  militatesAgainstJusticeEquityDignityPeace := true
  -- `1939` Solidarity foundation
  articulatedAsFriendshipOrSocialCharity := true
  demandedByHumanAndChristianBrotherhood := true
  rootedInCommonOriginAndRationalEquality := true
  sealedByChristsRedeemingSacrifice := true
  disregardIsWidespreadError := true
  -- `1940` Solidarity manifestation
  solidarityPracticeActive := fun _ => true
  justerSocialOrderEffort := true
  tensionsReducedAndNegotiatedSettlement := true
  -- `1941` Multi-level solidarity
  activeSolidaritySphere := fun _ => true
  allSpheresNecessaryForResolution := true
  internationalSolidarityMoralRequirement := true
  worldPeacePartiallyDependsOnIt := true
  -- `1942` Pastoral witness flags
  evangelizationPromotesTemporalProgress := true
  kingdomFirstPrinciple := true
  -- Unconstrained `B56` bridge target predicates
  ib1944PresupposesIntrinsicRights := True
  ib1946EncouragesCharity := True
  ib1947UrgentEliminationRequired := True
  ib1948IsChristianVirtue := True
  ib1948GoodRank := fun
    | .spiritualGoods => 2
    | .materialGoods => 1
  -- Unconstrained cross-cluster bridge predicates
  civicRuleRespectsRights := fun
    | .unjustLawRefusalAct => false
    | .exclusionaryDiscriminationAct => false
    | _ => true
  ruleIsMorallyBinding := fun a =>
    (match a with
      | .unjustLawRefusalAct => false
      | .exclusionaryDiscriminationAct => false
      | _ => true) = true
  isJustWageExemplar := fun a => a = .justWagePaymentAct
  actHonorsSubordinatedEconomicOrder := fun a =>
    (Ω₀.toKernelAct a).evaluateObjective = .morallyGood

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Proves all seven shared Kernel singletons, `Person`, `Act`, `toKernelAct`,
all four `personLedger`-synchronized predicates, and the `1942` pastoral anchors
project directly from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_socialJustice :
    canonicalSocialJusticeModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples ∧
    canonicalSocialJusticeModel.beatitudeTeleology = Ω₀.beatitudeTeleology ∧
    canonicalSocialJusticeModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalSocialJusticeModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalSocialJusticeModel.humanNature = Ω₀.humanNature ∧
    canonicalSocialJusticeModel.creator = Ω₀.creator ∧
    canonicalSocialJusticeModel.creature = Ω₀.creature ∧
    canonicalSocialJusticeModel.Person = Ω₀.Person ∧
    canonicalSocialJusticeModel.Act = Ω₀.Act ∧
    canonicalSocialJusticeModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalSocialJusticeModel.personIsLiving =
      (fun p => (Ω₀.personLedger p).isLiving) ∧
    canonicalSocialJusticeModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalSocialJusticeModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalSocialJusticeModel.personCanBeSaved =
      (fun p => (Ω₀.personLedger p).canBeSaved) ∧
    canonicalSocialJusticeModel.anchor1942 = adjPastoralAnchor_1942 ∧
    canonicalSocialJusticeModel.scripturalAnchor1942 = adjScripturalAnchor_1942 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Body, `IP-2180..2185`, `B56` Entailments, & Dual-Blind Projections -/

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1934 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=1938 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Proves `canonicalSocialJusticeModel` satisfies `CanonicalSocialJusticeBody`.
-/
theorem canonicalSocialJusticeBody :
    CanonicalSocialJusticeBody canonicalSocialJusticeModel where
  kernelSocialJusticeCanonical := rfl
  beatitudeCanonical := rfl
  lawHierarchyCanonical := rfl
  virtueHabitCanonical := rfl
  creatorInfinite := rfl
  creatorMatchesBeatitude := rfl
  creatureMatchesHumanNature := rfl
  distinctPersons := by intro h; cases h
  distinctSolidarityAndExclusion := by intro h; cases h
  distinctJustWageAndDefense := by intro h; cases h
  solidarityActGood := rfl
  justWageActGood := rfl
  exclusionaryActEvil := rfl
  syncCommonGood := rfl
  syncAuthorityKernel := rfl
  syncRightsAuthority := rfl
  syncSolidarity := rfl
  syncJustWage := rfl
  c1928_dueConditions := fun _ => rfl
  c1928_natureVocation := rfl
  c1928_commonGood := rfl
  c1928_authority := rfl
  c1929_transcendent := ⟨rfl, rfl, rfl, rfl, rfl⟩
  c1930_rights := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  c1930_obedienceBasisRule := fun _ => rfl
  c1930_churchDiscerns := ⟨rfl, rfl⟩
  c1931_neighborSelf := fun _ => rfl
  c1931_lifeMeans := rfl
  c1931_lawInsufficient := fun _ => rfl
  c1931_charityOvercomes := fun _ => rfl
  c1931_brotherhood := rfl
  c1932_service := ⟨rfl, rfl, rfl, rfl⟩
  c1933_enemyLove := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  c1934_equalDignity := fun _ _ => rfl
  c1934_foundations := fun _ => rfl
  c1934_allEqual := rfl
  c1935_dignityRights := rfl
  c1935_forbidden := fun _ => rfl
  c1935_eradicate := rfl
  c1935_againstGodsDesign := rfl
  c1936_interdependence := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  c1937_providential := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  c1938_inequalities := ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  c1939_solidarity := ⟨rfl, rfl, rfl, rfl, rfl⟩
  c1940_manifestation := ⟨fun _ => rfl, rfl, rfl⟩
  c1941_multiLevel := ⟨fun _ => rfl, rfl, rfl, rfl⟩
  c1942_anchorId := rfl
  c1942_sameAnchor := rfl
  c1942_disposes := rfl
  c1942_evangelization := rfl
  c1942_kingdomFirst := rfl
  c1942_worksComplete := by
    refine ⟨rfl, ?_, by simp [canonicalSocialJusticeModel],
      by simp [canonicalSocialJusticeModel],
      by simp [canonicalSocialJusticeModel],
      by simp [canonicalSocialJusticeModel]⟩
    decide

/--
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1947 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Concrete instantiation of `SocialJusticeInBriefPredicates` supplying explicit
`IP-2180 .. IP-2183` bridge instances on `canonicalSocialJusticeModel`.
-/
theorem canonicalSocialJusticeInBrief :
    SocialJusticeInBriefPredicates canonicalSocialJusticeModel where
  ip2180 := ⟨fun _ _ _ _ => trivial⟩
  ip2181 := ⟨fun _ _ _ => trivial⟩
  ip2182 := ⟨fun _ _ _ _ => trivial⟩
  ip2183 := ⟨fun _ _ => trivial, fun _ _ => Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

/--
@provenance ccc_id=1943 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1944 span=0..166 register=R3_DEONTIC
@provenance ccc_id=1945 span=0..87 register=R3_DEONTIC
@provenance ccc_id=1946 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1947 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1948 span=0..118 register=R3_DEONTIC
Invokes the adjudicated master *In Brief* `B56` entailment on `canonicalSocialJusticeModel`.
-/
theorem canonicalSocialJusticeB56Entailed :
    (canonicalSocialJusticeModel.providesDueConditions .individual = true ∧
      canonicalSocialJusticeModel.providesDueConditions .association = true) ∧
    (canonicalSocialJusticeModel.viewsNeighborAsAnotherSelf .ordinaryNeighbor = true ∧
      canonicalSocialJusticeModel.rightsFlowFromCreaturelyDignity = true ∧
      canonicalSocialJusticeModel.ib1944PresupposesIntrinsicRights) ∧
    (canonicalSocialJusticeModel.allEnjoyEqualDignity = true ∧
      canonicalSocialJusticeModel.equalityRestsOnDignityAndRights = true ∧
      ∀ g : DiscriminationGround, canonicalSocialJusticeModel.discriminationPermitted g = false) ∧
    (canonicalSocialJusticeModel.differencesBelongToGodsPlan = true ∧
      canonicalSocialJusticeModel.willsMutualNeedAndReception = true ∧
      canonicalSocialJusticeModel.ib1946EncouragesCharity) ∧
    (canonicalSocialJusticeModel.equalDignityDemandsFairerConditions = true ∧
      canonicalSocialJusticeModel.inequalityApprovedInDivinePlan .excessiveDisparity = false ∧
      canonicalSocialJusticeModel.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
      canonicalSocialJusticeModel.ib1947UrgentEliminationRequired) ∧
    (canonicalSocialJusticeModel.ib1948IsChristianVirtue ∧
      canonicalSocialJusticeModel.ib1948GoodRank .spiritualGoods >
        canonicalSocialJusticeModel.ib1948GoodRank .materialGoods) :=
  body_entails_socialJustice_inBrief canonicalSocialJusticeBody canonicalSocialJusticeInBrief

/--
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
Explicit `IP-2184` bridge instance linking rights-flouting civic rules to non-binding force.
-/
theorem canonicalIP2184 :
    IP2184_RightsRecognitionToNaturalLawBindingBridge
      canonicalSocialJusticeModel.Act
      canonicalSocialJusticeModel.lawHierarchy
      canonicalSocialJusticeModel.civicRuleRespectsRights
      canonicalSocialJusticeModel.ruleIsMorallyBinding where
  floutedRightsVoidMoralBinding := by
    intro a _ hFalse hBind
    change canonicalSocialJusticeModel.civicRuleRespectsRights a = true at hBind
    rw [hFalse] at hBind
    cases hBind

/--
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
Explicit `IP-2185` bridge instance linking `justWagePaymentAct` to the subordinated property order.
-/
theorem canonicalIP2185 :
    IP2185_SocialCharityToKernelVirtueOrderBridge
      canonicalSocialJusticeModel.Act
      canonicalSocialJusticeModel.virtueHabit
      canonicalSocialJusticeModel.socialJusticePrinciples
      canonicalSocialJusticeModel.toKernelAct
      canonicalSocialJusticeModel.isJustWageExemplar
      canonicalSocialJusticeModel.actHonorsSubordinatedEconomicOrder where
  justWageActHonorsEconomicOrder := fun _ _ _ _ hGood => hGood

/--
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
Applies `cross_cluster_authority_lawHierarchy_bridge` (`IP-2184`) on `.unjustLawRefusalAct`.
-/
theorem canonicalAuthorityLawHierarchyCrossCluster :
    ¬ canonicalSocialJusticeModel.ruleIsMorallyBinding .unjustLawRefusalAct ∧
    canonicalSocialJusticeModel.obedienceBasis false = .forceOrViolenceOnly :=
  cross_cluster_authority_lawHierarchy_bridge
    canonicalSocialJusticeBody canonicalIP2184 .unjustLawRefusalAct rfl

/--
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
Applies `cross_cluster_solidarity_economicOrder_bridge` (`IP-2185`) on `.justWagePaymentAct`.
-/
theorem canonicalSolidarityEconomicOrderCrossCluster :
    canonicalSocialJusticeModel.actHonorsSubordinatedEconomicOrder
      canonicalSocialJusticeModel.justWageAct ∧
    canonicalSocialJusticeModel.socialJusticePrinciples.propertyMode ≠
      .absolutePropertyUnbounded ∧
    canonicalSocialJusticeModel.socialJusticePrinciples.propertyMode ≠
      .universalDestination ∧
    canonicalSocialJusticeModel.socialJusticePrinciples.justWageOwedInJustice = true :=
  cross_cluster_solidarity_economicOrder_bridge
    canonicalSocialJusticeBody canonicalIP2185 rfl

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
Lossless projection to `BlindA`'s `SocialJusticeModel`.
-/
def canonical_socialJustice_blindA_model :
    FormalCCC.BlindA.Pillar3.SocialJustice.SocialJusticeModel :=
  canonical_to_blindA_model canonicalSocialJusticeModel canonicalSocialJusticeBody

/-- Confirms the projected `BlindA` model satisfies `isCanonical = true`. -/
theorem canonical_socialJustice_blindA_isCanonical :
    canonical_socialJustice_blindA_model.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalSocialJusticeBody

/-- Confirms the projected `BlindA` `InBriefB56Bundle` holds. -/
theorem canonical_socialJustice_blindA_inBrief :
    ∃ bundle : FormalCCC.BlindA.Pillar3.SocialJustice.InBriefB56Bundle,
      bundle.ib1943.enablesIndividualDue = true ∧
      bundle.ib1944.viewsOtherAsAnotherSelf = true ∧
      bundle.ib1945.concernsPersonalDignityAndRights = true ∧
      bundle.ib1946.encouragesCharity = true ∧
      bundle.ib1947.urgesEliminatingSinfulInequalities = true ∧
      bundle.ib1948.sharesSpiritualMoreThanMaterial = true :=
  canonical_to_blindA_inBrief canonicalSocialJusticeBody canonicalSocialJusticeInBrief

/--
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
Lossless projection to `BlindB`'s `SocialJusticeDoctrine`.
-/
def canonical_socialJustice_blindB_doctrine :
    FormalCCC.BlindB.Pillar3.SocialJustice.SocialJusticeDoctrine :=
  canonical_to_blindB_doctrine canonicalSocialJusticeModel canonicalSocialJusticeBody

/-- Confirms the projected `BlindB` doctrine satisfies `isCanonical = true`. -/
theorem canonical_socialJustice_blindB_isCanonical :
    canonical_socialJustice_blindB_doctrine.isCanonical = true :=
  canonical_to_blindB_isCanonical canonicalSocialJusticeBody

/-- Confirms all six projected `BlindB` *In Brief* `1943..1948` propositions hold. -/
theorem canonical_socialJustice_blindB_inBrief :
    let d := canonical_to_blindB_doctrine canonicalSocialJusticeModel canonicalSocialJusticeBody
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1943Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1944Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1945Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1946Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1947Proposition d ∧
    FormalCCC.BlindB.Pillar3.SocialJustice.InBrief1948Proposition d :=
  canonical_to_blindB_inBrief canonicalSocialJusticeBody canonicalSocialJusticeInBrief

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2180 .. WIT-2182`) -/

/--
@non_trivial_witness id=WIT-2180 register=R1_ONTOLOGY
Proves distinct `Ω₀.Person` exemplars (`canonicalPersonA ≠ canonicalPersonB`) sharing
equal ontological dignity, identity-preserving mortal-sin/penance transitions on
`.adultConvert` toggling `personHasSanctifyingGrace` as `true → false → true`,
distinct `beatitudeTeleology` ends, and distinct `EqualityFoundation` constructors.
-/
theorem witness_socialJustice_persons_equal_dignity_and_lifecycle :
    let p0 := canonicalSocialJusticeModel.personA
    let p1 := Ω₀.stepAct p0 .mortalSinFullConsentAct
    let p2 := Ω₀.stepSacrament p1 .validPenanceAbsolution
    canonicalSocialJusticeModel.personA ≠ canonicalSocialJusticeModel.personB ∧
    canonicalSocialJusticeModel.personDignityLevel canonicalSocialJusticeModel.personA =
      canonicalSocialJusticeModel.personDignityLevel canonicalSocialJusticeModel.personB ∧
    p0 ≠ p1 ∧ p1 ≠ p2 ∧
    p0.id = p1.id ∧ p1.id = p2.id ∧
    canonicalSocialJusticeModel.personHasSanctifyingGrace p0 = true ∧
    canonicalSocialJusticeModel.personHasSanctifyingGrace p1 = false ∧
    canonicalSocialJusticeModel.personHasSanctifyingGrace p2 = true ∧
    canonicalSocialJusticeModel.beatitudeTeleology.godUltimateEnd ≠
      canonicalSocialJusticeModel.beatitudeTeleology.createdGoodEnd ∧
    EqualityFoundation.divineImageCreation ≠ EqualityFoundation.rationalSoulEndowment ∧
    EqualityFoundation.christRedemptiveSacrifice ≠ EqualityFoundation.sharedBeatitudeVocation := by
  refine ⟨?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
    Ω₀.beatitudeTeleology.distinctEnds, ?_, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2181 register=R3_DEONTIC
Proves non-degeneracy of `Ω₀.Act` exemplars and opposite `ObjectiveMorality` evaluations,
distinct `obedienceBasis` outcomes when rights are honored vs. flouted, reconciled `1938`
recognition-vs.-approval polarity, strict spiritual-over-material `ib1948GoodRank` ordering,
and non-degeneracy of `lawHierarchy` and `virtueHabit`.
-/
theorem witness_socialJustice_acts_polarity_and_solidarity :
    canonicalSocialJusticeModel.solidarityAct ≠ canonicalSocialJusticeModel.exclusionaryAct ∧
    canonicalSocialJusticeModel.justWageAct ≠ canonicalSocialJusticeModel.defenseAct ∧
    (canonicalSocialJusticeModel.toKernelAct canonicalSocialJusticeModel.solidarityAct).evaluateObjective =
      .morallyGood ∧
    (canonicalSocialJusticeModel.toKernelAct canonicalSocialJusticeModel.justWageAct).evaluateObjective =
      .morallyGood ∧
    (canonicalSocialJusticeModel.toKernelAct canonicalSocialJusticeModel.exclusionaryAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalSocialJusticeModel.toKernelAct canonicalSocialJusticeModel.solidarityAct).evaluateObjective ≠
      (canonicalSocialJusticeModel.toKernelAct canonicalSocialJusticeModel.exclusionaryAct).evaluateObjective ∧
    canonicalSocialJusticeModel.obedienceBasis true = .moralLegitimacy ∧
    canonicalSocialJusticeModel.obedienceBasis false = .forceOrViolenceOnly ∧
    canonicalSocialJusticeModel.obedienceBasis true ≠
      canonicalSocialJusticeModel.obedienceBasis false ∧
    canonicalSocialJusticeModel.inequalityCategoryRecognized .sinfulInequality = true ∧
    canonicalSocialJusticeModel.inequalityApprovedInDivinePlan .sinfulInequality = false ∧
    canonicalSocialJusticeModel.inequalityCategoryRecognized .sinfulInequality ≠
      canonicalSocialJusticeModel.inequalityApprovedInDivinePlan .sinfulInequality ∧
    canonicalSocialJusticeModel.ib1948GoodRank .spiritualGoods >
      canonicalSocialJusticeModel.ib1948GoodRank .materialGoods ∧
    canonicalSocialJusticeModel.lawHierarchy.eternalLaw ≠
      canonicalSocialJusticeModel.lawHierarchy.naturalLaw ∧
    canonicalSocialJusticeModel.lawHierarchy.naturalLaw ≠
      canonicalSocialJusticeModel.lawHierarchy.oldLaw ∧
    canonicalSocialJusticeModel.lawHierarchy.oldLaw ≠
      canonicalSocialJusticeModel.lawHierarchy.newLaw ∧
    canonicalSocialJusticeModel.virtueHabit.cardinalExemplar ≠
      canonicalSocialJusticeModel.virtueHabit.theologicalExemplar := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_,
    Nat.succ_lt_succ (Nat.zero_lt_succ 0),
    Ω₀.lawHierarchy.eternalNeNatural,
    Ω₀.lawHierarchy.naturalNeOld,
    Ω₀.lawHierarchy.oldNeNew,
    Ω₀.virtueHabit.distinctVirtueOrders⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2182 register=R4_PASTORAL
Proves non-vacuous `R4_PASTORAL` anchor metadata for `CCC 1942` (cross-refs `[1887, 2632]`),
four distinct historical charity works, and `canonical_socialJustice_blindB_isCanonical`.
-/
theorem witness_socialJustice_pastoral_anchor_and_works :
    canonicalSocialJusticeModel.anchor1942.node.cccId = 1942 ∧
    canonicalSocialJusticeModel.anchor1942.node.primaryRegister = .R4_PASTORAL ∧
    canonicalSocialJusticeModel.anchor1942.node.marginCrossRefs = [1887, 2632] ∧
    canonicalSocialJusticeModel.historicalWorks.length = 4 ∧
    HistoricalCharityWork.monasticAgriculture ≠ HistoricalCharityWork.freeingCaptives ∧
    HistoricalCharityWork.freeingCaptives ≠ HistoricalCharityWork.healingSick ∧
    HistoricalCharityWork.healingSick ≠ HistoricalCharityWork.transmittingFaithCivilizationScience ∧
    canonical_socialJustice_blindA_model.isCanonical = true ∧
    canonical_socialJustice_blindB_doctrine.isCanonical = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    canonical_socialJustice_blindA_isCanonical,
    canonical_socialJustice_blindB_isCanonical⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.SocialJustice
