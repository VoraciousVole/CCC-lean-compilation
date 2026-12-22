import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.SeventhCommandment
import FormalCCC.BlindB.Pillar3.SeventhCommandment
import FormalCCC.ImplicitPremises.Pillar3.SeventhCommandment

/-!
Adjudicated canonical formalization of Tier 1 Cluster `P3_23_SeventhCommandment`
(`CCC 2401..2463`, `63` paragraphs: `R1=1, R2=0, R3=60, R4=2`, `inBriefBlock_67` / `B67`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.SeventhCommandment`
  and `FormalCCC.BlindB.Pillar3.SeventhCommandment` over literal `CCC 2401..2449` body text.
- Covers all `63 / 63` paragraphs (`1 R1, 0 R2, 60 R3, 2 R4`), verifying primary registers,
  secondary registers (`15` non-empty nodes), margin cross-references (`36` non-empty nodes,
  `65` outgoing edges), and restored `CCC 2436` (`span=0..269`, `T1-F11-03`).
- Anchors BOTH `R4_PASTORAL` paragraphs (`2416` and `2463`) via `PastoralAnchor` with zero
  vacuous `True` theorems.
- Keeps `CanonicalSeventhCommandmentModel` completely free of doctrinal proof fields so Stage 3
  counterfeit `M_heretic` mutants (including one-element collapse mutants and negated flags)
  remain freely inhabited without `CanonicalSeventhCommandmentBody`.
- Exposes `Ω₀`-alignable singletons (`creator`, `creature`, `creationGoodness`, `originalSin`,
  `socialJusticePrinciples`, `sinGravity`, `lawHierarchy`, `life`, `virtueHabit`,
  `moralPreceptPolarity`, `Person`, `Act`, `toKernelAct`, `theftAct`, `necessityAct`,
  `unjustWageAct`, `almsgivingAct`) and decoupled `personLedger` boolean predicates.
- Isolates every unstated `B67` and cross-cluster bridge premise inside
  `FormalCCC.ImplicitPremises.Pillar3.SeventhCommandment` (`IP-2400 .. IP-2414`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Adjudicated.Pillar3.SeventhCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SeventhCommandment
open FormalCCC.BlindA.Pillar3.SeventhCommandment
  (PropertyGoodKind UnjustPropertyOffense JusticeFormKind RestitutionActorKind
   CreationDomainKind MacroEconomicRegime SocialPartnerKind EmploymentEqualityGround
   EcclesialSocialRole PovertyScopeKind SpiritualMercyKind CorporalMercyKind
   GlobalAidMeasure TakingLegitimacyKind)
open FormalCCC.BlindB.Pillar3.SeventhCommandment
  (PropertyClaimInput OwnershipClaimVerdict evaluatePropertyClaim
   AppropriationCase AppropriationVerdict classifyAppropriation
   RestitutionRecord evaluateRestitution
   GamblingCase classifyGambling
   HumanTreatmentCase
   ResourceStewardshipCase
   AnimalUseCase evaluateAnimalUse
   EconomicSystemProfile evaluateEconomicSystem
   WageAgreementCase isJustWage
   StrikeCase evaluateStrike
   SocialSecurityAndUnemploymentRecord evaluateSocialSecurity hasUnemploymentHarmProfile
   GlobalDevelopmentCase meetsRichNationObligation meetsStructuralDevelopmentDuty
   CharityAndJusticeCase isAuthenticLoveForPoor
   EcclesialActorRole mayDirectlyStructurePoliticalOrder)

/-! ## Section 1: Block `B67` Structural Alignment & Pastoral Anchors (`CCC 2401..2463`) -/

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Verified cluster descriptor for `P3_23_SeventhCommandment` (`CCC 2401..2463`).
-/
def adjClusterRef_P3_23 : ClusterRef :=
  { clusterId := "P3_23_SeventhCommandment"
    pillar := 3
    startId := 2401
    endId := 2463
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Ordered slice of all `63` structural nodes (`CCC 2401..2463`) from `p3Chunk14` and `p3Chunk15`.
-/
def adjSeventhCommandmentNodes : List ParagraphNode :=
  p3Chunk14.drop 10 ++ p3Chunk15.take 23

/-- @provenance ccc_id=2416 span=0..274 register=R4_PASTORAL -/
def adjNode2416 : ParagraphNode := p3Chunk14[25]'(by decide)

/--
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Restored *Editio Typica* structural node for `CCC 2436` (`T1-F11-03`): sentence 1 on
mandated social-security contributions plus sentences 2–3 on unemployment harms.
-/
def adjNode2436 : ParagraphNode := p3Chunk14[45]'(by decide)

/-- @provenance ccc_id=2463 span=0..274 register=R4_PASTORAL -/
def adjNode2463 : ParagraphNode := p3Chunk15[22]'(by decide)

/--
@provenance ccc_id=2416 span=0..274 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` for `CCC 2416` (providential care and kindness toward animals).
-/
def adjPastoralAnchor2416 : PastoralAnchor :=
  { node := adjNode2416
    span := { cccId := 2416, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` for *In Brief* `CCC 2463` (Lazarus and Mt 25:45 recognition).
-/
def adjPastoralAnchor2463 : PastoralAnchor :=
  { node := adjNode2463
    span := { cccId := 2463, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2416 span=0..274 register=R4_PASTORAL
@provenance ccc_id=2425 span=0..679 register=R3_DEONTIC
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
@provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC
@provenance ccc_id=2450 span=0..141 register=R3_DEONTIC
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Verifies `inBriefBlock_67` (`B67`), exact `63`-node IDs (`2401..2463`), primary registers
(`1 R1, 0 R2, 60 R3, 2 R4`), secondary register distributions (`15` non-empty nodes),
margin cross-references (`36` non-empty nodes, `65` total outgoing edges), restored
`editionNote` flags on `2425` and `2436` (`charLength = 269`), and distinct `PastoralAnchor`s.
-/
theorem adjudicated_inBriefBlock_B67_aligned :
    adjClusterRef_P3_23.isValid = true ∧
    inBriefBlock_67.blockId = "B67" ∧
    inBriefBlock_67.pillar = 3 ∧
    blockValid inBriefBlock_67 = true ∧
    inBriefBlock_67.isCrossArticle = false ∧
    inBriefBlock_67.bodyIds = List.range' 2401 49 ∧
    inBriefBlock_67.inBriefIds = List.range' 2450 14 ∧
    adjSeventhCommandmentNodes.length = 63 ∧
    adjSeventhCommandmentNodes.map (·.cccId) = List.range' 2401 63 ∧
    adjSeventhCommandmentNodes.all nodeValid = true ∧
    adjSeventhCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 1 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 60 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 ∧
    adjSeventhCommandmentNodes.countP (fun n => !n.secondaryRegisters.isEmpty) = 15 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 8 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 2 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    adjSeventhCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 6 ∧
    adjSeventhCommandmentNodes.countP (fun n => !n.marginCrossRefs.isEmpty) = 36 ∧
    (adjSeventhCommandmentNodes.flatMap nodeEdges).length = 65 ∧
    (adjSeventhCommandmentNodes.filter (fun n => 2401 ≤ n.cccId && n.cccId ≤ 2449)).countP
      (fun n => !n.marginCrossRefs.isEmpty) = 36 ∧
    (p3Chunk14[34]'(by decide)).editionNote.isSome = true ∧
    adjNode2436.editionNote.isSome = true ∧
    adjNode2436.charLength = 269 ∧
    adjPastoralAnchor2416.node.cccId = 2416 ∧
    adjPastoralAnchor2463.node.cccId = 2463 ∧
    adjPastoralAnchor2416.node.cccId ≠ adjPastoralAnchor2463.node.cccId := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`CanonicalSeventhCommandmentModel`) -/

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2402 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2403 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2404 span=0..379 register=R3_DEONTIC
@provenance ccc_id=2405 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2406 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2407 span=0..476 register=R3_DEONTIC
@provenance ccc_id=2408 span=0..437 register=R3_DEONTIC
@provenance ccc_id=2409 span=0..887 register=R3_DEONTIC
@provenance ccc_id=2410 span=0..368 register=R3_DEONTIC
@provenance ccc_id=2411 span=0..627 register=R3_DEONTIC
@provenance ccc_id=2412 span=0..818 register=R3_DEONTIC
@provenance ccc_id=2413 span=0..442 register=R3_DEONTIC
@provenance ccc_id=2414 span=0..593 register=R3_DEONTIC
@provenance ccc_id=2415 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2416 span=0..274 register=R4_PASTORAL
@provenance ccc_id=2417 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2418 span=0..271 register=R3_DEONTIC
@provenance ccc_id=2419 span=0..416 register=R3_DEONTIC
@provenance ccc_id=2420 span=0..476 register=R3_DEONTIC
@provenance ccc_id=2421 span=0..502 register=R3_DEONTIC
@provenance ccc_id=2422 span=0..363 register=R3_DEONTIC
@provenance ccc_id=2423 span=0..276 register=R3_DEONTIC
@provenance ccc_id=2424 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2425 span=0..679 register=R3_DEONTIC
@provenance ccc_id=2426 span=0..508 register=R3_DEONTIC
@provenance ccc_id=2427 span=0..743 register=R3_DEONTIC
@provenance ccc_id=2428 span=0..349 register=R3_DEONTIC
@provenance ccc_id=2429 span=0..297 register=R3_DEONTIC
@provenance ccc_id=2430 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2431 span=0..797 register=R3_DEONTIC
@provenance ccc_id=2432 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2433 span=0..248 register=R3_DEONTIC
@provenance ccc_id=2434 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2435 span=0..318 register=R3_DEONTIC
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
@provenance ccc_id=2437 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2438 span=0..666 register=R3_DEONTIC
@provenance ccc_id=2439 span=0..371 register=R3_DEONTIC
@provenance ccc_id=2440 span=0..673 register=R3_DEONTIC
@provenance ccc_id=2441 span=0..355 register=R3_DEONTIC
@provenance ccc_id=2442 span=0..587 register=R3_DEONTIC
@provenance ccc_id=2443 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2444 span=0..402 register=R3_DEONTIC
@provenance ccc_id=2445 span=0..738 register=R3_DEONTIC
@provenance ccc_id=2446 span=0..478 register=R3_DEONTIC
@provenance ccc_id=2447 span=0..945 register=R3_DEONTIC
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
@provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC
Unconstrained canonical semantic model for `P3_23_SeventhCommandment` (`CCC 2401..2463`).
Contains zero doctrinal proof fields so Stage 3 counterfeit `M_heretic` mutants (including
one-element collapse mutants and negated flags) remain freely inhabited without
`CanonicalSeventhCommandmentBody`.
-/
structure CanonicalSeventhCommandmentModel where
  -- Shared `Ω₀`-alignable Kernel singletons
  creator : CreatorDomain
  creature : CreatureDomain
  creationGoodness : CreationGoodness
  originalSin : OriginalSinTransmission
  socialJusticePrinciples : SocialJusticePrinciples
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  life : SupernaturalLife
  virtueHabit : VirtueHabit
  moralPreceptPolarity : MoralPreceptPolarity
  -- Shared `Ω₀`-alignable Person carrier & decoupled `personLedger` predicates
  Person : Type
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personCanBeSaved : Person → Bool
  stewardOwnerPerson : Person
  workerPerson : Person
  poorNeighborPerson : Person
  -- Shared `Ω₀`-alignable Act carrier & `toKernelAct` factorization
  Act : Type
  toKernelAct : Act → MoralAct
  theftAct : Act
  necessityAct : Act
  unjustWageAct : Act
  almsgivingAct : Act
  -- Non-Kernel cluster carriers (unconstrained for collapse-mutant testing)
  PropertyUnit : Type
  productiveGood : PropertyUnit
  consumptiveGood : PropertyUnit
  JusticeActor : Type
  pastorActor : JusticeActor
  layActor : JusticeActor
  -- Discriminants & Track B flat records
  economicMode : EconomicOrderMode
  propertyGoodKind : PropertyGoodKind
  theftKind : TakingLegitimacyKind
  necessityKind : TakingLegitimacyKind
  justiceCommutative : JusticeFormKind
  justiceLegal : JusticeFormKind
  justiceDistributive : JusticeFormKind
  endorsedRegime : MacroEconomicRegime
  pastorRole : EcclesialSocialRole
  laityRole : EcclesialSocialRole
  socialSecNode : ParagraphNode
  anchor2416 : PastoralAnchor
  anchor2463 : PastoralAnchor
  propertyClaim : PropertyClaimInput
  appropriationTheftCase : AppropriationCase
  appropriationNecessityCase : AppropriationCase
  restitutionCase : RestitutionRecord
  gamblingCase : GamblingCase
  humanTreatmentCase : HumanTreatmentCase
  resourceStewardshipCase : ResourceStewardshipCase
  animalUseCase : AnimalUseCase
  economicSystemProfile : EconomicSystemProfile
  wageAgreementCase : WageAgreementCase
  strikeCase : StrikeCase
  socialSecCompliantRecord : SocialSecurityAndUnemploymentRecord
  socialSecUnjustRecord : SocialSecurityAndUnemploymentRecord
  globalDevelopmentCase : GlobalDevelopmentCase
  charityAndJusticeCase : CharityAndJusticeCase
  -- Universal destination & private property (`CCC 2401..2406`)
  forbidsUnjustTakingOrKeeping : Bool
  forbidsAnyWrongInGoods : Bool
  commandsJusticeAndCharityInGoods : Bool
  respectsUniversalDestination : Bool
  respectsPrivatePropertyRight : Bool
  ordersGoodsToGodAndCharity : Bool
  entrustedToCommonStewardship : Bool
  destinedForAllHumanity : Bool
  divisionSecuresLifeAgainstPovertyAndViolence : Bool
  appropriationSafeguardsFreedomAndDignity : Bool
  enablesBasicAndDependentNeeds : Bool
  fostersNaturalSolidarity : Bool
  justlyAcquiredPreservesOriginalCommonGift : Bool
  universalDestinationRemainsPrimordial : Bool
  commonGoodRequiresRespectingPropertyExercise : Bool
  regardsGoodsAsBenefitingOthersToo : Bool
  ownerActsAsStewardOfProvidence : Bool
  makesPropertyFruitful : Bool
  communicatesBenefitsToFamilyFirst : Bool
  productiveGoodsServeGreatestNumber : Bool
  consumptionGoodsUsedWithModeration : Bool
  reservesBetterPartForGuestsSickPoor : Bool
  authorityHasRightToRegulate : Bool
  authorityHasDutyToRegulate : Bool
  regulationServesCommonGood : Bool
  -- Respect for persons & goods (`CCC 2407..2414`)
  temperanceModeratesAttachment : Bool
  justiceRendersNeighborsDue : Bool
  solidarityAppliesGoldenRuleAndChristGenerosity : Bool
  forbidsUsurpationAgainstReasonableWill : Bool
  noTheftIfConsentPresumed : Bool
  noTheftIfRefusalContraryToReasonAndDestination : Bool
  urgentEssentialNeedPermitsUse : Bool
  prohibitsEvenOutsideCivilLaw : Bool
  offenseForbidden : UnjustPropertyOffense → Bool
  willfulDamageRequiresReparation : Bool
  promisesMustBeKeptWhenJust : Bool
  morallyJustContractsStrictlyObserved : Bool
  coversCommercialRentalAndLaborContracts : Bool
  agreedAndExecutedInGoodFaith : Bool
  commutativeRegulatesStrictExchangeRights : Bool
  commutativeEnablesOtherJusticeForms : Bool
  legalConcernsCitizenToCommunity : Bool
  distributiveConcernsCommunityToCitizens : Bool
  stolenGoodsOrEquivalentReturned : Bool
  legitimateLostProfitCompensated : Bool
  actorObliged : RestitutionActorKind → Bool
  gamblingNotIntrinsicallyAgainstJustice : Bool
  gamblingIllicitWhenDeprivingEssentialNeeds : Bool
  gamblingPassionRisksEnslavement : Bool
  gamblingCheatingGraveUnlessSlight : Bool
  forbidsEnslavementForAnyMotive : Bool
  forbidsBuyingSellingExchangingHumans : Bool
  forbidsReducingPersonsToProfitOrProduction : Bool
  affirmsBrotherlyPersonalDignity : Bool
  -- Integrity of creation & animals (`CCC 2415..2418`)
  resourcesDestined : CreationDomainKind → Bool
  dominionNotAbsolute : Bool
  boundedByNeighborAndFutureGenerations : Bool
  requiresReligiousRespectForCreation : Bool
  animalsAreGodsCreaturesUnderProvidence : Bool
  owedHumanKindness : Bool
  saintlyGentlenessExemplified : Bool
  entrustedToImageBearers : Bool
  lawfulForFoodClothingWorkLeisure : Bool
  experimentationAcceptableWithinLimitsForHumanLife : Bool
  forbidsNeedlessSufferingOrDeath : Bool
  humanMiseryReliefOutranksExcessAnimalSpending : Bool
  affectionDueOnlyToPersonsNotAnimals : Bool
  -- Social doctrine & economic systems (`CCC 2419..2426`)
  revelationIlluminatesSocialLaws : Bool
  proclaimsHumanDignityAndCommunionVocation : Bool
  teachesJusticeAndPeaceInDivineWisdom : Bool
  judgesEconomyWhenRightsOrSalvationRequire : Bool
  distinctFromPoliticalAuthority : Bool
  ordersTemporalCommonGoodToSovereignGood : Bool
  inspiresRightAttitudeTowardGoods : Bool
  emergedEncounteringIndustrialSociety : Bool
  addressesStateLaborOwnershipConsumerStructures : Bool
  attestsPermanentValueAndLivingTradition : Bool
  interpretsHistoryUnderHolySpiritAndRevelation : Bool
  moreAcceptedWhenFaithfulFollowIt : Bool
  proposesReflectionPrinciples : Bool
  providesJudgmentCriteria : Bool
  givesActionGuidelines : Bool
  rejectsEconomicDeterminismOfPersons : Bool
  rejectsProfitAsExclusiveNormOrFinalEnd : Bool
  warnsMoneyIdolatryFuelsConflictAndAtheism : Bool
  rejectsSubordinatingRightsToCollectiveProduction : Bool
  forbidsReducingPersonsToProfitMeans : Bool
  rejectsCommunismSocialismTotalitarianism : Bool
  rejectsCapitalistIndividualismAndMarketAbsolutism : Bool
  marketCannotSatisfyAllHumanNeeds : Bool
  commendsReasonableMarketRegulationForCommonGood : Bool
  orderedToHumanNeedsNotMereGrowth : Bool
  servesWholePersonAndWholeCommunity : Bool
  operatesByProperMethodsWithinMoralLimits : Bool
  -- Human work, just wage, strikes & restored `CCC 2436` (`CCC 2427..2436`)
  proceedsFromImagoDeiPersons : Bool
  prolongsCreationAndConstitutesDuty : Bool
  honorsCreatorGiftsAndTalents : Bool
  canBeRedemptiveInUnionWithChrist : Bool
  meansOfSanctification : Bool
  primordialValueFromHumanAuthorBeneficiary : Bool
  workIsForManNotManForWork : Bool
  providesMeansForSelfFamilyAndCommunity : Bool
  everyoneHasRightOfInitiative : Bool
  usesTalentsForSharedAbundanceAndJustFruit : Bool
  observesLegitimateCommonGoodRegulations : Bool
  partnerIncluded : SocialPartnerKind → Bool
  reducesConflictsThroughNegotiation : Bool
  requiresJuridicalInstitutionalFramework : Bool
  guaranteesFreedomPropertyCurrencyServices : Bool
  overseesHumanRightsInEconomy : Bool
  primaryResponsibilityInIndividualsAndGroups : Bool
  accountableForEconomicAndEcologicalEffects : Bool
  considersGoodOfPersonsNotOnlyProfit : Bool
  profitsNecessaryForInvestmentAndJobs : Bool
  noUnjustDiscrimination : EmploymentEqualityGround → Bool
  societyAssistsFindingEmployment : Bool
  justWageIsLegitimateFruitOfWork : Bool
  refusalOrWithholdingCanBeGraveInjustice : Bool
  accountsForNeedsAndContributions : Bool
  supportsDignifiedFamilyLivelihood : Bool
  merePartyAgreementInsufficient : Bool
  strikeLegitimateWhenUnavoidableForProportionateGood : Bool
  strikeUnacceptableIfViolent : Bool
  strikeUnacceptableIfNonWorkOrAntiCommonGoodGoals : Bool
  withholdingMandatorySocialSecurityIsUnjust : Bool
  unemploymentWoundsHumanDignity : Bool
  unemploymentThreatensLifeEquilibrium : Bool
  unemploymentEntailsRisksForFamily : Bool
  -- International solidarity & love for the poor (`CCC 2437..2449`)
  recognizesGlobalCapabilityAndResourceGap : Bool
  growthVsDebtAsymmetryNoted : Bool
  socialQuestionHasWorldwideDimension : Bool
  dismantlesPerverseDevelopmentMechanisms : Bool
  measureAdopted : GlobalAidMeasure → Bool
  redefinesPrioritiesAndValueHierarchy : Bool
  graveDutyTowardDevelopingNations : Bool
  dutyInSolidarityAndCharity : Bool
  dutyInJusticeWhenResourcesUnderpaid : Bool
  directAidAppropriateForImmediateCrises : Bool
  directAidAloneInsufficientForLastingSolution : Bool
  requiresInternationalInstitutionalReform : Bool
  supportsPoorNationsAndAgriculturalWorkers : Bool
  senseOfGodAndSelfAwarenessFundamental : Bool
  putsMaterialGoodsAtServiceOfFreedom : Bool
  reducesPovertyAndExploitation : Bool
  fostersCulturalRespectAndTranscendence : Bool
  pastorsAvoidDirectPoliticalStructuring : Bool
  laityAnimateTemporalOrderWithGospel : Bool
  orderedToCommonGoodAndChurchTeaching : Bool
  blessesAidersAndRebukesIndifference : Bool
  treatmentOfPoorCriterionOfJudgment : Bool
  preachingToPoorSignsChristsPresence : Bool
  constantTraditionRootedInBeatitudes : Bool
  motivatesDutyToWorkToShare : Bool
  povertyScopeCovered : PovertyScopeKind → Bool
  incompatibleWithImmoderateLoveOfRiches : Bool
  fraudulentlyWithheldLaborerWagesCryOut : Bool
  luxuryAmidOppressionCondemned : Bool
  denyingSurplusShareWrongsPoor : Bool
  justiceMustBeSatisfiedBeforeGiftCharity : Bool
  aidingWantPaysDebtOfJustice : Bool
  spiritualMercyIncluded : SpiritualMercyKind → Bool
  corporalMercyIncluded : CorporalMercyKind → Bool
  almsgivingIsChiefCharityWitness : Bool
  almsgivingIsWorkOfJustice : Bool
  miserySignsInheritedFrailtyAndSalvationNeed : Bool
  christIdentifiedWithLeastBrethren : Bool
  churchHoldsPreferentialLoveForPoor : Bool
  worksOfCharityRemainAlwaysIndispensable : Bool
  otProtectionsJubileeNoUsuryTitheGlean : Bool
  jesusAffirmsPresenceInSufferingPoor : Bool
  servingPoorAndSickServesJesus : Bool
  -- Unconstrained `In Brief` block `B67` target propositions (`2450..2463`)
  inBrief2450_theftExcludesFromKingdom : Prop
  inBrief2451_enjoinsJusticeAndCharityInGoodsAndLabor : Prop
  inBrief2452_privatePropertyDoesNotAbolishDestination : Prop
  inBrief2454_commutativeJusticeDemandsRestitution : Prop
  inBrief2455_forbidsCommoditizingHumansInAllSystems : Prop
  inBrief2456_dominionInseparableFromMoralAndFutureDuties : Prop
  inBrief2457_animalsEntrustedWithKindnessAndJustUse : Prop
  inBrief2458_churchExercisesMoralJudgmentForUltimateEnd : Prop
  inBrief2459_goodsMustReachAllViaJusticeAndCharity : Prop
  inBrief2460_workHasPrimordialCreationAndRedemptiveValue : Prop
  inBrief2461_trueDevelopmentIncreasesVocationResponse : Prop
  inBrief2462_almsgivingIsWorkOfJusticePleasingToGod : Prop
  inBrief2463_pastoralRecognitionOfChristInPoor : Prop

/-! ## Section 3: Frozen Doctrinal Body (`CanonicalSeventhCommandmentBody`) -/

/--
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
@provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC
Frozen canonical body constraints for `CCC 2401..2449` over `CanonicalSeventhCommandmentModel`.
Locks Kernel alignment, non-degeneracy, decoupled `personLedger` status, Track B evaluators,
restored `CCC 2436` (`span=0..269`, `T1-F11-03`), and `toKernelAct` objective evaluations while
leaving all `inBrief2450_* .. inBrief2463_*` target propositions unconstrained.
-/
structure CanonicalSeventhCommandmentBody (M : CanonicalSeventhCommandmentModel) : Prop where
  -- Kernel singleton canonicality & cross-singleton alignments
  creationGoodness_canonical : M.creationGoodness.isCanonical = true
  originalSin_canonical : M.originalSin.isCanonical = true
  socialJustice_canonical : M.socialJusticePrinciples.isCanonical = true
  sinGravity_canonical : M.sinGravity.isCanonical = true
  lawHierarchy_canonical : M.lawHierarchy.isCanonical = true
  life_active : M.life.isActive = true
  virtueHabit_canonical : M.virtueHabit.isCanonical = true
  syncLife : M.virtueHabit.rootedInSupernaturalLife = M.life
  moralPreceptPolarity_canonical : M.moralPreceptPolarity.isCanonical = true
  syncCreator : M.creationGoodness.primaryCause.creator = M.creator
  syncCreature : M.originalSin.humanNature.creatureProfile = M.creature
  syncPropertyMode : M.socialJusticePrinciples.propertyMode = M.economicMode
  syncJustWage : M.socialJusticePrinciples.justWageOwedInJustice = M.justWageIsLegitimateFruitOfWork
  -- Non-degeneracy of cluster carriers & discriminants
  propertyUnits_distinct : M.productiveGood ≠ M.consumptiveGood
  justiceActors_distinct : M.pastorActor ≠ M.layActor
  persons_distinct : M.workerPerson ≠ M.poorNeighborPerson
  takingKinds_distinct : M.theftKind ≠ M.necessityKind
  justiceTriad_distinct :
    M.justiceCommutative ≠ M.justiceLegal ∧
    M.justiceLegal ≠ M.justiceDistributive ∧
    M.justiceCommutative ≠ M.justiceDistributive
  ecclesialRoles_distinct : M.pastorRole ≠ M.laityRole
  endorsedRegime_eq : M.endorsedRegime = .regulatedMarketForCommonGood
  -- Decoupled `personLedger` status
  steward_living : M.personIsLiving M.stewardOwnerPerson = true
  worker_living_and_baptized :
    M.personIsLiving M.workerPerson = true ∧ M.personIsBaptized M.workerPerson = true
  poor_living_and_saveable :
    M.personIsLiving M.poorNeighborPerson = true ∧ M.personCanBeSaved M.poorNeighborPerson = true
  -- Pastoral anchors (`2416` and `2463`)
  anchor2416_eq : M.anchor2416.node.cccId = 2416
  anchor2463_eq : M.anchor2463.node.cccId = 2463
  -- `toKernelAct` objective evaluations (`CCC 2408, 2434, 2436, 2447`)
  theftAct_disordered :
    (M.toKernelAct M.theftAct).isDeliberate = true ∧
    (M.toKernelAct M.theftAct).object.isIntrinsicallyDisordered = true
  necessityAct_good :
    (M.toKernelAct M.necessityAct).isDeliberate = true ∧
    (M.toKernelAct M.necessityAct).isIntegralGood = true
  unjustWageAct_disordered :
    (M.toKernelAct M.unjustWageAct).isDeliberate = true ∧
    (M.toKernelAct M.unjustWageAct).object.isIntrinsicallyDisordered = true
  almsgivingAct_good :
    (M.toKernelAct M.almsgivingAct).isDeliberate = true ∧
    (M.toKernelAct M.almsgivingAct).isIntegralGood = true
  -- Body `CCC 2401..2406`: Universal destination & subordinated private property
  c2401_overview :
    M.forbidsUnjustTakingOrKeeping = true ∧
    M.forbidsAnyWrongInGoods = true ∧
    M.commandsJusticeAndCharityInGoods = true ∧
    M.respectsUniversalDestination = true ∧
    M.respectsPrivatePropertyRight = true ∧
    M.ordersGoodsToGodAndCharity = true
  c2402_destination :
    M.entrustedToCommonStewardship = true ∧
    M.destinedForAllHumanity = true ∧
    M.divisionSecuresLifeAgainstPovertyAndViolence = true ∧
    M.appropriationSafeguardsFreedomAndDignity = true ∧
    M.enablesBasicAndDependentNeeds = true ∧
    M.fostersNaturalSolidarity = true
  c2403_subordination :
    M.economicMode = .privatePropertySubordinated ∧
    M.justlyAcquiredPreservesOriginalCommonGift = true ∧
    M.universalDestinationRemainsPrimordial = true ∧
    M.commonGoodRequiresRespectingPropertyExercise = true
  c2404_stewardship :
    M.regardsGoodsAsBenefitingOthersToo = true ∧
    M.ownerActsAsStewardOfProvidence = true ∧
    M.makesPropertyFruitful = true ∧
    M.communicatesBenefitsToFamilyFirst = true
  c2405_allocation :
    M.productiveGoodsServeGreatestNumber = true ∧
    M.consumptionGoodsUsedWithModeration = true ∧
    M.reservesBetterPartForGuestsSickPoor = true
  c2406_regulation :
    M.authorityHasRightToRegulate = true ∧
    M.authorityHasDutyToRegulate = true ∧
    M.regulationServesCommonGood = true
  -- Body `CCC 2407..2414`: Respect for persons & goods
  c2407_virtues :
    M.temperanceModeratesAttachment = true ∧
    M.justiceRendersNeighborsDue = true ∧
    M.solidarityAppliesGoldenRuleAndChristGenerosity = true
  c2408_theftAndNecessity :
    M.forbidsUsurpationAgainstReasonableWill = true ∧
    M.noTheftIfConsentPresumed = true ∧
    M.noTheftIfRefusalContraryToReasonAndDestination = true ∧
    M.urgentEssentialNeedPermitsUse = true
  c2409_unjustForms :
    M.prohibitsEvenOutsideCivilLaw = true ∧
    (∀ o, M.offenseForbidden o = true) ∧
    M.willfulDamageRequiresReparation = true
  c2410_contracts :
    M.promisesMustBeKeptWhenJust = true ∧
    M.morallyJustContractsStrictlyObserved = true ∧
    M.coversCommercialRentalAndLaborContracts = true ∧
    M.agreedAndExecutedInGoodFaith = true
  c2411_justiceTriad :
    M.commutativeRegulatesStrictExchangeRights = true ∧
    M.commutativeEnablesOtherJusticeForms = true ∧
    M.legalConcernsCitizenToCommunity = true ∧
    M.distributiveConcernsCommunityToCitizens = true
  c2412_restitution :
    M.stolenGoodsOrEquivalentReturned = true ∧
    M.legitimateLostProfitCompensated = true ∧
    (∀ a, M.actorObliged a = true)
  c2413_gambling :
    M.gamblingNotIntrinsicallyAgainstJustice = true ∧
    M.gamblingIllicitWhenDeprivingEssentialNeeds = true ∧
    M.gamblingPassionRisksEnslavement = true ∧
    M.gamblingCheatingGraveUnlessSlight = true
  c2414_antiSlavery :
    M.forbidsEnslavementForAnyMotive = true ∧
    M.forbidsBuyingSellingExchangingHumans = true ∧
    M.forbidsReducingPersonsToProfitOrProduction = true ∧
    M.affirmsBrotherlyPersonalDignity = true
  -- Body `CCC 2415..2418`: Integrity of creation & animals
  c2415_creation :
    (∀ d, M.resourcesDestined d = true) ∧
    M.dominionNotAbsolute = true ∧
    M.boundedByNeighborAndFutureGenerations = true ∧
    M.requiresReligiousRespectForCreation = true
  c2416_animalPastoral :
    M.animalsAreGodsCreaturesUnderProvidence = true ∧
    M.owedHumanKindness = true ∧
    M.saintlyGentlenessExemplified = true
  c2417_animalStewardship :
    M.entrustedToImageBearers = true ∧
    M.lawfulForFoodClothingWorkLeisure = true ∧
    M.experimentationAcceptableWithinLimitsForHumanLife = true
  c2418_animalPriority :
    M.forbidsNeedlessSufferingOrDeath = true ∧
    M.humanMiseryReliefOutranksExcessAnimalSpending = true ∧
    M.affectionDueOnlyToPersonsNotAnimals = true
  -- Body `CCC 2419..2426`: Social doctrine & economic systems
  c2419_gospelLight :
    M.revelationIlluminatesSocialLaws = true ∧
    M.proclaimsHumanDignityAndCommunionVocation = true ∧
    M.teachesJusticeAndPeaceInDivineWisdom = true
  c2420_churchJudgment :
    M.judgesEconomyWhenRightsOrSalvationRequire = true ∧
    M.distinctFromPoliticalAuthority = true ∧
    M.ordersTemporalCommonGoodToSovereignGood = true ∧
    M.inspiresRightAttitudeTowardGoods = true
  c2421_doctrineDev :
    M.emergedEncounteringIndustrialSociety = true ∧
    M.addressesStateLaborOwnershipConsumerStructures = true ∧
    M.attestsPermanentValueAndLivingTradition = true
  c2422_doctrineArtic :
    M.interpretsHistoryUnderHolySpiritAndRevelation = true ∧
    M.moreAcceptedWhenFaithfulFollowIt = true
  c2423_teachingTriad :
    M.proposesReflectionPrinciples = true ∧
    M.providesJudgmentCriteria = true ∧
    M.givesActionGuidelines = true ∧
    M.rejectsEconomicDeterminismOfPersons = true
  c2424_profitCritique :
    M.rejectsProfitAsExclusiveNormOrFinalEnd = true ∧
    M.warnsMoneyIdolatryFuelsConflictAndAtheism = true ∧
    M.rejectsSubordinatingRightsToCollectiveProduction = true ∧
    M.forbidsReducingPersonsToProfitMeans = true
  c2425_ideologyCritique :
    M.rejectsCommunismSocialismTotalitarianism = true ∧
    M.rejectsCapitalistIndividualismAndMarketAbsolutism = true ∧
    M.marketCannotSatisfyAllHumanNeeds = true ∧
    M.commendsReasonableMarketRegulationForCommonGood = true
  c2426_serviceToPersons :
    M.orderedToHumanNeedsNotMereGrowth = true ∧
    M.servesWholePersonAndWholeCommunity = true ∧
    M.operatesByProperMethodsWithinMoralLimits = true
  -- Body `CCC 2427..2436`: Human work, just wage, strikes & restored `CCC 2436`
  c2427_humanWork :
    M.proceedsFromImagoDeiPersons = true ∧
    M.prolongsCreationAndConstitutesDuty = true ∧
    M.honorsCreatorGiftsAndTalents = true ∧
    M.canBeRedemptiveInUnionWithChrist = true ∧
    M.meansOfSanctification = true
  c2428_workForMan :
    M.primordialValueFromHumanAuthorBeneficiary = true ∧
    M.workIsForManNotManForWork = true ∧
    M.providesMeansForSelfFamilyAndCommunity = true
  c2429_initiative :
    M.everyoneHasRightOfInitiative = true ∧
    M.usesTalentsForSharedAbundanceAndJustFruit = true ∧
    M.observesLegitimateCommonGoodRegulations = true
  c2430_negotiation :
    (∀ p, M.partnerIncluded p = true) ∧
    M.reducesConflictsThroughNegotiation = true
  c2431_stateTask :
    M.requiresJuridicalInstitutionalFramework = true ∧
    M.guaranteesFreedomPropertyCurrencyServices = true ∧
    M.overseesHumanRightsInEconomy = true ∧
    M.primaryResponsibilityInIndividualsAndGroups = true
  c2432_enterprise :
    M.accountableForEconomicAndEcologicalEffects = true ∧
    M.considersGoodOfPersonsNotOnlyProfit = true ∧
    M.profitsNecessaryForInvestmentAndJobs = true
  c2433_employment :
    (∀ g, M.noUnjustDiscrimination g = true) ∧
    M.societyAssistsFindingEmployment = true
  c2434_justWage :
    M.justWageIsLegitimateFruitOfWork = true ∧
    M.refusalOrWithholdingCanBeGraveInjustice = true ∧
    M.accountsForNeedsAndContributions = true ∧
    M.supportsDignifiedFamilyLivelihood = true ∧
    M.merePartyAgreementInsufficient = true
  c2435_strike :
    M.strikeLegitimateWhenUnavoidableForProportionateGood = true ∧
    M.strikeUnacceptableIfViolent = true ∧
    M.strikeUnacceptableIfNonWorkOrAntiCommonGoodGoals = true
  /-- Restored `CCC 2436` (`span=0..269`, `T1-F11-03`): social security & unemployment harms. -/
  c2436_socialSecurityAndUnemployment :
    M.socialSecNode.cccId = 2436 ∧
    M.socialSecNode.editionNote.isSome = true ∧
    M.socialSecNode.charLength = 269 ∧
    M.withholdingMandatorySocialSecurityIsUnjust = true ∧
    M.unemploymentWoundsHumanDignity = true ∧
    M.unemploymentThreatensLifeEquilibrium = true ∧
    M.unemploymentEntailsRisksForFamily = true ∧
    M.socialSecCompliantRecord.requiredByLegitimateAuthority = true ∧
    M.socialSecCompliantRecord.contributionPaid = true ∧
    M.socialSecUnjustRecord.requiredByLegitimateAuthority = true ∧
    M.socialSecUnjustRecord.contributionPaid = false ∧
    M.socialSecUnjustRecord.isUnemployed = true ∧
    M.socialSecUnjustRecord.woundsPersonalDignity = true ∧
    M.socialSecUnjustRecord.threatensLifeEquilibrium = true ∧
    M.socialSecUnjustRecord.exposesFamilyToRisks = true ∧
    M.socialSecUnjustRecord.isDeliberate = true
  -- Body `CCC 2437..2449`: International solidarity & love for the poor
  c2437_intlGap :
    M.recognizesGlobalCapabilityAndResourceGap = true ∧
    M.growthVsDebtAsymmetryNoted = true
  c2438_globalSolidarity :
    M.socialQuestionHasWorldwideDimension = true ∧
    M.dismantlesPerverseDevelopmentMechanisms = true ∧
    (∀ m, M.measureAdopted m = true) ∧
    M.redefinesPrioritiesAndValueHierarchy = true
  c2439_richNations :
    M.graveDutyTowardDevelopingNations = true ∧
    M.dutyInSolidarityAndCharity = true ∧
    M.dutyInJusticeWhenResourcesUnderpaid = true
  c2440_aidReform :
    M.directAidAppropriateForImmediateCrises = true ∧
    M.directAidAloneInsufficientForLastingSolution = true ∧
    M.requiresInternationalInstitutionalReform = true ∧
    M.supportsPoorNationsAndAgriculturalWorkers = true
  c2441_development :
    M.senseOfGodAndSelfAwarenessFundamental = true ∧
    M.putsMaterialGoodsAtServiceOfFreedom = true ∧
    M.reducesPovertyAndExploitation = true ∧
    M.fostersCulturalRespectAndTranscendence = true
  c2442_layVocation :
    M.pastorsAvoidDirectPoliticalStructuring = true ∧
    M.laityAnimateTemporalOrderWithGospel = true ∧
    M.orderedToCommonGoodAndChurchTeaching = true
  c2443_poorBlessing :
    M.blessesAidersAndRebukesIndifference = true ∧
    M.treatmentOfPoorCriterionOfJudgment = true ∧
    M.preachingToPoorSignsChristsPresence = true
  c2444_loveForPoor :
    M.constantTraditionRootedInBeatitudes = true ∧
    M.motivatesDutyToWorkToShare = true ∧
    (∀ s, M.povertyScopeCovered s = true)
  c2445_wealthWarning :
    M.incompatibleWithImmoderateLoveOfRiches = true ∧
    M.fraudulentlyWithheldLaborerWagesCryOut = true ∧
    M.luxuryAmidOppressionCondemned = true
  c2446_debtOfJustice :
    M.denyingSurplusShareWrongsPoor = true ∧
    M.justiceMustBeSatisfiedBeforeGiftCharity = true ∧
    M.aidingWantPaysDebtOfJustice = true
  c2447_worksOfMercy :
    (∀ s, M.spiritualMercyIncluded s = true) ∧
    (∀ c, M.corporalMercyIncluded c = true) ∧
    M.almsgivingIsChiefCharityWitness = true ∧
    M.almsgivingIsWorkOfJustice = true
  c2448_miseryOntology :
    M.miserySignsInheritedFrailtyAndSalvationNeed = true ∧
    M.christIdentifiedWithLeastBrethren = true ∧
    M.churchHoldsPreferentialLoveForPoor = true ∧
    M.worksOfCharityRemainAlwaysIndispensable = true
  c2449_biblicalMeasures :
    M.otProtectionsJubileeNoUsuryTitheGlean = true ∧
    M.jesusAffirmsPresenceInSufferingPoor = true ∧
    M.servingPoorAndSickServesJesus = true
  -- Track B evaluator alignment constraints
  propertyClaim_canonical : evaluatePropertyClaim M.propertyClaim = .legitimateStewardship
  appropriationTheft_canonical : classifyAppropriation M.appropriationTheftCase = .forbiddenTheft
  appropriationNecessity_canonical :
    classifyAppropriation M.appropriationNecessityCase = .excusedExtremeNecessity
  restitutionDirect_canonical : M.restitutionCase.role = .directTaker
  gamblingFair_canonical : classifyGambling M.gamblingCase = .licitRecreation
  treatmentRespectful_canonical :
    M.humanTreatmentCase.reducesPersonToMerchandise = false ∧
    M.humanTreatmentCase.usesViolenceForProfit = false ∧
    M.humanTreatmentCase.purpose = .noneRespectsDignity
  resourceStewardship_canonical : M.resourceStewardshipCase.isPermissible = true
  animalUse_canonical : evaluateAnimalUse M.animalUseCase = .legitimateStewardship
  economicSystem_canonical : evaluateEconomicSystem M.economicSystemProfile = .commendedOrderedEconomy
  wageAgreement_canonical : isJustWage M.wageAgreementCase = true
  strike_canonical : evaluateStrike M.strikeCase = .morallyLegitimate
  globalDev_canonical :
    meetsRichNationObligation M.globalDevelopmentCase = true ∧
    meetsStructuralDevelopmentDuty M.globalDevelopmentCase = true
  charityJustice_canonical : isAuthenticLoveForPoor M.charityAndJusticeCase = true

/-! ## Section 4: Explicit `implicit-premise` Bridges & `B67` Entailments -/

/-- Bundles all `13` `B67` summary bridge structures (`IP-2400 .. IP-2412`). -/
structure SeventhCommandmentInBriefPredicates (M : CanonicalSeventhCommandmentModel) : Prop where
  ip2400 :
    IP2400_TheftKingdomExclusionBridge
      M.forbidsUsurpationAgainstReasonableWill
      M.prohibitsEvenOutsideCivilLaw
      M.sinGravity.mortalDestroysSanctifyingGrace
      M.inBrief2450_theftExcludesFromKingdom
  ip2401 :
    IP2401_GoodsAndLaborAdministrationBridge
      M.commandsJusticeAndCharityInGoods
      M.justiceRendersNeighborsDue
      M.inBrief2451_enjoinsJusticeAndCharityInGoodsAndLabor
  ip2402 :
    IP2402_UniversalDestinationRetentionBridge
      M.destinedForAllHumanity
      M.universalDestinationRemainsPrimordial
      M.inBrief2452_privatePropertyDoesNotAbolishDestination
  ip2403 :
    IP2403_InjusticeReparationRestitutionBridge
      M.prohibitsEvenOutsideCivilLaw
      M.willfulDamageRequiresReparation
      M.stolenGoodsOrEquivalentReturned
      M.inBrief2454_commutativeJusticeDemandsRestitution
  ip2404 :
    IP2404_EnslavementCommercialTotalitarianBridge
      M.forbidsEnslavementForAnyMotive
      M.forbidsBuyingSellingExchangingHumans
      M.forbidsReducingPersonsToProfitOrProduction
      M.inBrief2455_forbidsCommoditizingHumansInAllSystems
  ip2405 :
    IP2405_IntergenerationalDominionBridge
      M.dominionNotAbsolute
      M.boundedByNeighborAndFutureGenerations
      M.inBrief2456_dominionInseparableFromMoralAndFutureDuties
  ip2406 :
    IP2406_AnimalKindnessAndUseBridge
      M.owedHumanKindness
      M.lawfulForFoodClothingWorkLeisure
      M.inBrief2457_animalsEntrustedWithKindnessAndJustUse
  ip2407 :
    IP2407_ChurchEconomicCompetenceBridge
      M.judgesEconomyWhenRightsOrSalvationRequire
      M.ordersTemporalCommonGoodToSovereignGood
      M.inBrief2458_churchExercisesMoralJudgmentForUltimateEnd
  ip2408 :
    IP2408_GoodsReachAllJusticeCharityBridge
      M.destinedForAllHumanity
      M.servesWholePersonAndWholeCommunity
      M.inBrief2459_goodsMustReachAllViaJusticeAndCharity
  ip2409 :
    IP2409_WorkPrimordialAndRedemptiveBridge
      M.prolongsCreationAndConstitutesDuty
      M.primordialValueFromHumanAuthorBeneficiary
      M.canBeRedemptiveInUnionWithChrist
      M.inBrief2460_workHasPrimordialCreationAndRedemptiveValue
  ip2410 :
    IP2410_IntegralDevelopmentVocationBridge
      M.senseOfGodAndSelfAwarenessFundamental
      M.putsMaterialGoodsAtServiceOfFreedom
      M.inBrief2461_trueDevelopmentIncreasesVocationResponse
  ip2411 :
    IP2411_AlmsgivingJusticeWorkBridge
      M.aidingWantPaysDebtOfJustice
      M.almsgivingIsChiefCharityWitness
      M.almsgivingIsWorkOfJustice
      M.inBrief2462_almsgivingIsWorkOfJusticePleasingToGod
  ip2412 :
    IP2412_LazarusPoorRecognitionBridge
      M.christIdentifiedWithLeastBrethren
      M.servingPoorAndSickServesJesus
      M.anchor2463.node.cccId
      M.inBrief2463_pastoralRecognitionOfChristInPoor

/-- @provenance ccc_id=2453 span=0..123 register=R3_DEONTIC -/
theorem body_entails_inBrief2453_direct
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    M.forbidsUsurpationAgainstReasonableWill = true ∧
    M.urgentEssentialNeedPermitsUse = true :=
  ⟨hB.c2408_theftAndNecessity.1, hB.c2408_theftAndNecessity.2.2.2⟩

/-- @provenance ccc_id=2450 span=0..141 register=R3_DEONTIC -/
theorem body_entails_inBrief2450
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2450_theftExcludesFromKingdom := by
  have hsg := hB.sinGravity_canonical
  simp only [SinGravity.isCanonical, Bool.and_eq_true] at hsg
  exact hIP.ip2400.mortalTheftExclusion
    hB.c2408_theftAndNecessity.1 hB.c2409_unjustForms.1 hsg.1.1.1

/-- @provenance ccc_id=2451 span=0..137 register=R3_DEONTIC -/
theorem body_entails_inBrief2451
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2451_enjoinsJusticeAndCharityInGoodsAndLabor :=
  hIP.ip2401.goodsScopeExtendsToLaborFruits
    hB.c2401_overview.2.2.1 hB.c2407_virtues.2.1

/-- @provenance ccc_id=2452 span=0..144 register=R3_DEONTIC -/
theorem body_entails_inBrief2452
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2452_privatePropertyDoesNotAbolishDestination :=
  hIP.ip2402.subordinatedPropertyRetainsCommonGift
    hB.c2402_destination.2.1 hB.c2403_subordination.2.2.1

/-- @provenance ccc_id=2454 span=0..207 register=R3_DEONTIC -/
theorem body_entails_inBrief2454
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2454_commutativeJusticeDemandsRestitution :=
  hIP.ip2403.reparationRequiresCommutativeRestitution
    hB.c2409_unjustForms.1 hB.c2409_unjustForms.2.2 hB.c2412_restitution.1

/-- @provenance ccc_id=2455 span=0..177 register=R3_DEONTIC -/
theorem body_entails_inBrief2455
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2455_forbidsCommoditizingHumansInAllSystems :=
  hIP.ip2404.universalAntiSlaveryCondemnsCommoditization
    hB.c2414_antiSlavery.1 hB.c2414_antiSlavery.2.1 hB.c2414_antiSlavery.2.2.1

/-- @provenance ccc_id=2456 span=0..201 register=R3_DEONTIC -/
theorem body_entails_inBrief2456
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2456_dominionInseparableFromMoralAndFutureDuties :=
  hIP.ip2405.boundedDominionEntailsPosterityDuty
    hB.c2415_creation.2.1 hB.c2415_creation.2.2.1

/-- @provenance ccc_id=2457 span=0..135 register=R3_DEONTIC -/
theorem body_entails_inBrief2457
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2457_animalsEntrustedWithKindnessAndJustUse :=
  hIP.ip2406.providentialKindnessCombinesWithLawfulUse
    hB.c2416_animalPastoral.2.1 hB.c2417_animalStewardship.2.1

/-- @provenance ccc_id=2458 span=0..264 register=R3_DEONTIC -/
theorem body_entails_inBrief2458
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2458_churchExercisesMoralJudgmentForUltimateEnd :=
  hIP.ip2407.rightsAndSalvationGroundUltimateOrdering
    hB.c2420_churchJudgment.1 hB.c2420_churchJudgment.2.2.1

/-- @provenance ccc_id=2459 span=0..247 register=R3_DEONTIC -/
theorem body_entails_inBrief2459
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2459_goodsMustReachAllViaJusticeAndCharity :=
  hIP.ip2408.destinationAndServiceEntailConcreteReach
    hB.c2402_destination.2.1 hB.c2426_serviceToPersons.2.1

/-- @provenance ccc_id=2460 span=0..186 register=R3_DEONTIC -/
theorem body_entails_inBrief2460
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2460_workHasPrimordialCreationAndRedemptiveValue :=
  hIP.ip2409.workDimensionsUnifyInSummary
    hB.c2427_humanWork.2.1 hB.c2428_workForMan.1 hB.c2427_humanWork.2.2.2.1

/-- @provenance ccc_id=2461 span=0..158 register=R3_DEONTIC -/
theorem body_entails_inBrief2461
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2461_trueDevelopmentIncreasesVocationResponse :=
  hIP.ip2410.integralDevelopmentEnablesVocation
    hB.c2441_development.1 hB.c2441_development.2.1

/-- @provenance ccc_id=2462 span=0..104 register=R3_DEONTIC -/
theorem body_entails_inBrief2462
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2462_almsgivingIsWorkOfJusticePleasingToGod :=
  hIP.ip2411.charityAndJusticeEntailAlmsgivingPleasingToGod
    hB.c2446_debtOfJustice.2.2 hB.c2447_worksOfMercy.2.2.1 hB.c2447_worksOfMercy.2.2.2

/-- @provenance ccc_id=2463 span=0..274 register=R4_PASTORAL -/
theorem body_entails_inBrief2463
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2463_pastoralRecognitionOfChristInPoor :=
  hIP.ip2412.leastBrethrenAndAnchorYieldRecognition
    hB.c2448_miseryOntology.2.1 hB.c2449_biblicalMeasures.2.2 hB.anchor2463_eq

/-- Master entailment covering all 14 *In Brief* summaries of block `B67` (`CCC 2450..2463`). -/
theorem body_entails_seventhCommandment_inBrief
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    M.inBrief2450_theftExcludesFromKingdom ∧
    M.inBrief2451_enjoinsJusticeAndCharityInGoodsAndLabor ∧
    M.inBrief2452_privatePropertyDoesNotAbolishDestination ∧
    (M.forbidsUsurpationAgainstReasonableWill = true ∧ M.urgentEssentialNeedPermitsUse = true) ∧
    M.inBrief2454_commutativeJusticeDemandsRestitution ∧
    M.inBrief2455_forbidsCommoditizingHumansInAllSystems ∧
    M.inBrief2456_dominionInseparableFromMoralAndFutureDuties ∧
    M.inBrief2457_animalsEntrustedWithKindnessAndJustUse ∧
    M.inBrief2458_churchExercisesMoralJudgmentForUltimateEnd ∧
    M.inBrief2459_goodsMustReachAllViaJusticeAndCharity ∧
    M.inBrief2460_workHasPrimordialCreationAndRedemptiveValue ∧
    M.inBrief2461_trueDevelopmentIncreasesVocationResponse ∧
    M.inBrief2462_almsgivingIsWorkOfJusticePleasingToGod ∧
    M.inBrief2463_pastoralRecognitionOfChristInPoor :=
  ⟨body_entails_inBrief2450 M hB hIP,
   body_entails_inBrief2451 M hB hIP,
   body_entails_inBrief2452 M hB hIP,
   body_entails_inBrief2453_direct M hB,
   body_entails_inBrief2454 M hB hIP,
   body_entails_inBrief2455 M hB hIP,
   body_entails_inBrief2456 M hB hIP,
   body_entails_inBrief2457 M hB hIP,
   body_entails_inBrief2458 M hB hIP,
   body_entails_inBrief2459 M hB hIP,
   body_entails_inBrief2460 M hB hIP,
   body_entails_inBrief2461 M hB hIP,
   body_entails_inBrief2462 M hB hIP,
   body_entails_inBrief2463 M hB hIP⟩

/--
@provenance ccc_id=2434 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Cross-cluster theorem instantiating `IP-2413` from `CanonicalSeventhCommandmentBody`.
-/
theorem cross_cluster_seventh_commandment_kernel_act_bridge
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    IP2413_SeventhCommandmentKernelActBridge
      M.Act M.toKernelAct M.theftAct M.necessityAct M.unjustWageAct M.almsgivingAct ∧
    (M.toKernelAct M.theftAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.unjustWageAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.necessityAct).evaluateObjective = .morallyGood ∧
    (M.toKernelAct M.almsgivingAct).evaluateObjective = .morallyGood := by
  have htheft : (M.toKernelAct M.theftAct).evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good (M.toKernelAct M.theftAct)
      hB.theftAct_disordered.1 hB.theftAct_disordered.2
  have hwage : (M.toKernelAct M.unjustWageAct).evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good (M.toKernelAct M.unjustWageAct)
      hB.unjustWageAct_disordered.1 hB.unjustWageAct_disordered.2
  have hnec : (M.toKernelAct M.necessityAct).evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective, hB.necessityAct_good.1, hB.necessityAct_good.2]
  have halms : (M.toKernelAct M.almsgivingAct).evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective, hB.almsgivingAct_good.1, hB.almsgivingAct_good.2]
  exact ⟨⟨hB.theftAct_disordered, hnec, hB.unjustWageAct_disordered, halms⟩,
    htheft, hwage, hnec, halms⟩

/--
@provenance ccc_id=2402 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
Cross-pillar ontology theorem instantiating `IP-2414` from `CanonicalSeventhCommandmentBody`.
-/
theorem cross_cluster_creation_and_original_sin_ontology_bridge
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    IP2414_CreationAndOriginalSinOntologyBridge
      M.creator M.creature M.creationGoodness M.originalSin :=
  ⟨hB.syncCreator, hB.syncCreature, ⟨hB.creationGoodness_canonical, hB.originalSin_canonical⟩⟩

/-! ## Section 5: Lossless Dual-Blind Projections & Reconciliation Theorems -/

/-- Lossless projection from `CanonicalSeventhCommandmentModel` to Track A's `SeventhCommandmentModel`. -/
def canonical_to_blindA_model
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel :=
  { kernelSocial := M.socialJusticePrinciples
    kernelSinGravity := M.sinGravity
    kernelLawHierarchy := M.lawHierarchy
    kernelCreator := M.creator
    kernelCreature := M.creature
    theftMoralAct := M.toKernelAct M.theftAct
    urgentNecessityMoralAct := M.toKernelAct M.necessityAct
    unjustWageOrContributionAct := M.toKernelAct M.unjustWageAct
    almsgivingMoralAct := M.toKernelAct M.almsgivingAct
    overview2401 :=
      { forbidsUnjustTakingOrKeeping := M.forbidsUnjustTakingOrKeeping
        forbidsAnyWrongInGoods := M.forbidsAnyWrongInGoods
        commandsJusticeAndCharityInGoods := M.commandsJusticeAndCharityInGoods
        respectsUniversalDestination := M.respectsUniversalDestination
        respectsPrivatePropertyRight := M.respectsPrivatePropertyRight
        ordersGoodsToGodAndCharity := M.ordersGoodsToGodAndCharity }
    destination2402 :=
      { creationGoodness := M.creationGoodness
        entrustedToCommonStewardship := M.entrustedToCommonStewardship
        destinedForAllHumanity := M.destinedForAllHumanity
        divisionSecuresLifeAgainstPovertyAndViolence := M.divisionSecuresLifeAgainstPovertyAndViolence
        appropriationSafeguardsFreedomAndDignity := M.appropriationSafeguardsFreedomAndDignity
        enablesBasicAndDependentNeeds := M.enablesBasicAndDependentNeeds
        fostersNaturalSolidarity := M.fostersNaturalSolidarity }
    subordination2403 :=
      { economicMode := M.economicMode
        justlyAcquiredPreservesOriginalCommonGift := M.justlyAcquiredPreservesOriginalCommonGift
        universalDestinationRemainsPrimordial := M.universalDestinationRemainsPrimordial
        commonGoodRequiresRespectingPropertyExercise := M.commonGoodRequiresRespectingPropertyExercise
        subordinatedMode := hB.c2403_subordination.1 }
    stewardship2404 :=
      { regardsGoodsAsBenefitingOthersToo := M.regardsGoodsAsBenefitingOthersToo
        ownerActsAsStewardOfProvidence := M.ownerActsAsStewardOfProvidence
        makesPropertyFruitful := M.makesPropertyFruitful
        communicatesBenefitsToFamilyFirst := M.communicatesBenefitsToFamilyFirst }
    allocation2405 :=
      { goodKind := M.propertyGoodKind
        productiveGoodsServeGreatestNumber := M.productiveGoodsServeGreatestNumber
        consumptionGoodsUsedWithModeration := M.consumptionGoodsUsedWithModeration
        reservesBetterPartForGuestsSickPoor := M.reservesBetterPartForGuestsSickPoor }
    regulation2406 :=
      { authorityHasRightToRegulate := M.authorityHasRightToRegulate
        authorityHasDutyToRegulate := M.authorityHasDutyToRegulate
        regulationServesCommonGood := M.regulationServesCommonGood }
    virtues2407 :=
      { temperanceModeratesAttachment := M.temperanceModeratesAttachment
        justiceRendersNeighborsDue := M.justiceRendersNeighborsDue
        solidarityAppliesGoldenRuleAndChristGenerosity := M.solidarityAppliesGoldenRuleAndChristGenerosity }
    theft2408 :=
      { forbidsUsurpationAgainstReasonableWill := M.forbidsUsurpationAgainstReasonableWill
        noTheftIfConsentPresumed := M.noTheftIfConsentPresumed
        noTheftIfRefusalContraryToReasonAndDestination := M.noTheftIfRefusalContraryToReasonAndDestination
        urgentEssentialNeedPermitsUse := M.urgentEssentialNeedPermitsUse
        theftKind := M.theftKind
        necessityKind := M.necessityKind
        distinctFromTheft := hB.takingKinds_distinct }
    unjustForms2409 :=
      { prohibitsEvenOutsideCivilLaw := M.prohibitsEvenOutsideCivilLaw
        offenseForbidden := M.offenseForbidden
        allListedOffensesForbidden := hB.c2409_unjustForms.2.1
        willfulDamageRequiresReparation := M.willfulDamageRequiresReparation }
    contracts2410 :=
      { promisesMustBeKeptWhenJust := M.promisesMustBeKeptWhenJust
        morallyJustContractsStrictlyObserved := M.morallyJustContractsStrictlyObserved
        coversCommercialRentalAndLaborContracts := M.coversCommercialRentalAndLaborContracts
        agreedAndExecutedInGoodFaith := M.agreedAndExecutedInGoodFaith }
    justiceTriad2411 :=
      { commutative := M.justiceCommutative
        legal := M.justiceLegal
        distributive := M.justiceDistributive
        commutativeNeLegal := hB.justiceTriad_distinct.1
        legalNeDistributive := hB.justiceTriad_distinct.2.1
        commutativeNeDistributive := hB.justiceTriad_distinct.2.2
        commutativeRegulatesStrictExchangeRights := M.commutativeRegulatesStrictExchangeRights
        commutativeEnablesOtherJusticeForms := M.commutativeEnablesOtherJusticeForms
        legalConcernsCitizenToCommunity := M.legalConcernsCitizenToCommunity
        distributiveConcernsCommunityToCitizens := M.distributiveConcernsCommunityToCitizens }
    restitution2412 :=
      { stolenGoodsOrEquivalentReturned := M.stolenGoodsOrEquivalentReturned
        legitimateLostProfitCompensated := M.legitimateLostProfitCompensated
        actorObliged := M.actorObliged
        allParticipantsObligedProportionally := hB.c2412_restitution.2.2 }
    gambling2413 :=
      { notIntrinsicallyAgainstJustice := M.gamblingNotIntrinsicallyAgainstJustice
        illicitWhenDeprivingEssentialNeeds := M.gamblingIllicitWhenDeprivingEssentialNeeds
        passionRisksEnslavement := M.gamblingPassionRisksEnslavement
        cheatingOrUnfairWagersGraveUnlessSlight := M.gamblingCheatingGraveUnlessSlight }
    antiSlavery2414 :=
      { forbidsEnslavementForAnyMotive := M.forbidsEnslavementForAnyMotive
        forbidsBuyingSellingExchangingHumans := M.forbidsBuyingSellingExchangingHumans
        forbidsReducingPersonsToProfitOrProduction := M.forbidsReducingPersonsToProfitOrProduction
        affirmsBrotherlyPersonalDignity := M.affirmsBrotherlyPersonalDignity }
    creation2415 :=
      { resourcesDestinedForPastPresentFuture := M.resourcesDestined
        allResourcesForCommonGood := hB.c2415_creation.1
        dominionNotAbsolute := M.dominionNotAbsolute
        boundedByNeighborAndFutureGenerations := M.boundedByNeighborAndFutureGenerations
        requiresReligiousRespectForCreation := M.requiresReligiousRespectForCreation }
    animalPastoral2416 :=
      { anchor := M.anchor2416
        anchorMatches2416 := hB.anchor2416_eq
        animalsAreGodsCreaturesUnderProvidence := M.animalsAreGodsCreaturesUnderProvidence
        owedHumanKindness := M.owedHumanKindness
        saintlyGentlenessExemplified := M.saintlyGentlenessExemplified }
    animalStewardship2417 :=
      { entrustedToImageBearers := M.entrustedToImageBearers
        lawfulForFoodClothingWorkLeisure := M.lawfulForFoodClothingWorkLeisure
        experimentationAcceptableWithinLimitsForHumanLife := M.experimentationAcceptableWithinLimitsForHumanLife }
    animalPriority2418 :=
      { forbidsNeedlessSufferingOrDeath := M.forbidsNeedlessSufferingOrDeath
        humanMiseryReliefOutranksExcessAnimalSpending := M.humanMiseryReliefOutranksExcessAnimalSpending
        affectionDueOnlyToPersonsNotAnimals := M.affectionDueOnlyToPersonsNotAnimals }
    gospelLight2419 :=
      { revelationIlluminatesSocialLaws := M.revelationIlluminatesSocialLaws
        proclaimsHumanDignityAndCommunionVocation := M.proclaimsHumanDignityAndCommunionVocation
        teachesJusticeAndPeaceInDivineWisdom := M.teachesJusticeAndPeaceInDivineWisdom }
    churchJudgment2420 :=
      { judgesEconomyWhenRightsOrSalvationRequire := M.judgesEconomyWhenRightsOrSalvationRequire
        distinctFromPoliticalAuthority := M.distinctFromPoliticalAuthority
        ordersTemporalCommonGoodToSovereignGood := M.ordersTemporalCommonGoodToSovereignGood
        inspiresRightAttitudeTowardGoods := M.inspiresRightAttitudeTowardGoods }
    doctrineDev2421 :=
      { emergedEncounteringIndustrialSociety := M.emergedEncounteringIndustrialSociety
        addressesStateLaborOwnershipConsumerStructures := M.addressesStateLaborOwnershipConsumerStructures
        attestsPermanentValueAndLivingTradition := M.attestsPermanentValueAndLivingTradition }
    doctrineArtic2422 :=
      { interpretsHistoryUnderHolySpiritAndRevelation := M.interpretsHistoryUnderHolySpiritAndRevelation
        moreAcceptedWhenFaithfulFollowIt := M.moreAcceptedWhenFaithfulFollowIt }
    teachingTriad2423 :=
      { proposesReflectionPrinciples := M.proposesReflectionPrinciples
        providesJudgmentCriteria := M.providesJudgmentCriteria
        givesActionGuidelines := M.givesActionGuidelines
        rejectsEconomicDeterminismOfPersons := M.rejectsEconomicDeterminismOfPersons }
    profitCritique2424 :=
      { rejectsProfitAsExclusiveNormOrFinalEnd := M.rejectsProfitAsExclusiveNormOrFinalEnd
        warnsMoneyIdolatryFuelsConflictAndAtheism := M.warnsMoneyIdolatryFuelsConflictAndAtheism
        rejectsSubordinatingRightsToCollectiveProduction := M.rejectsSubordinatingRightsToCollectiveProduction
        forbidsReducingPersonsToProfitMeans := M.forbidsReducingPersonsToProfitMeans }
    ideologyCritique2425 :=
      { endorsedRegime := M.endorsedRegime
        endorsedIsRegulatedMarket := hB.endorsedRegime_eq
        rejectsCommunismSocialismTotalitarianism := M.rejectsCommunismSocialismTotalitarianism
        rejectsCapitalistIndividualismAndMarketAbsolutism := M.rejectsCapitalistIndividualismAndMarketAbsolutism
        marketCannotSatisfyAllHumanNeeds := M.marketCannotSatisfyAllHumanNeeds
        commendsReasonableMarketRegulationForCommonGood := M.commendsReasonableMarketRegulationForCommonGood }
    serviceToPersons2426 :=
      { orderedToHumanNeedsNotMereGrowth := M.orderedToHumanNeedsNotMereGrowth
        servesWholePersonAndWholeCommunity := M.servesWholePersonAndWholeCommunity
        operatesByProperMethodsWithinMoralLimits := M.operatesByProperMethodsWithinMoralLimits }
    humanWork2427 :=
      { proceedsFromImagoDeiPersons := M.proceedsFromImagoDeiPersons
        prolongsCreationAndConstitutesDuty := M.prolongsCreationAndConstitutesDuty
        honorsCreatorGiftsAndTalents := M.honorsCreatorGiftsAndTalents
        canBeRedemptiveInUnionWithChrist := M.canBeRedemptiveInUnionWithChrist
        meansOfSanctification := M.meansOfSanctification }
    workForMan2428 :=
      { primordialValueFromHumanAuthorBeneficiary := M.primordialValueFromHumanAuthorBeneficiary
        workIsForManNotManForWork := M.workIsForManNotManForWork
        providesMeansForSelfFamilyAndCommunity := M.providesMeansForSelfFamilyAndCommunity }
    initiative2429 :=
      { everyoneHasRightOfInitiative := M.everyoneHasRightOfInitiative
        usesTalentsForSharedAbundanceAndJustFruit := M.usesTalentsForSharedAbundanceAndJustFruit
        observesLegitimateCommonGoodRegulations := M.observesLegitimateCommonGoodRegulations }
    negotiation2430 :=
      { partnerIncluded := M.partnerIncluded
        allPartnersRespectRightsAndDuties := hB.c2430_negotiation.1
        reducesConflictsThroughNegotiation := M.reducesConflictsThroughNegotiation }
    stateTask2431 :=
      { requiresJuridicalInstitutionalFramework := M.requiresJuridicalInstitutionalFramework
        guaranteesFreedomPropertyCurrencyServices := M.guaranteesFreedomPropertyCurrencyServices
        overseesHumanRightsInEconomy := M.overseesHumanRightsInEconomy
        primaryResponsibilityInIndividualsAndGroups := M.primaryResponsibilityInIndividualsAndGroups }
    enterprise2432 :=
      { accountableForEconomicAndEcologicalEffects := M.accountableForEconomicAndEcologicalEffects
        considersGoodOfPersonsNotOnlyProfit := M.considersGoodOfPersonsNotOnlyProfit
        profitsNecessaryForInvestmentAndJobs := M.profitsNecessaryForInvestmentAndJobs }
    employment2433 :=
      { noUnjustDiscrimination := M.noUnjustDiscrimination
        allGroundsProtected := hB.c2433_employment.1
        societyAssistsFindingEmployment := M.societyAssistsFindingEmployment }
    justWage2434 :=
      { justWageIsLegitimateFruitOfWork := M.justWageIsLegitimateFruitOfWork
        refusalOrWithholdingCanBeGraveInjustice := M.refusalOrWithholdingCanBeGraveInjustice
        accountsForNeedsAndContributions := M.accountsForNeedsAndContributions
        supportsDignifiedFamilyLivelihood := M.supportsDignifiedFamilyLivelihood
        merePartyAgreementInsufficient := M.merePartyAgreementInsufficient }
    strike2435 :=
      { legitimateWhenUnavoidableForProportionateGood := M.strikeLegitimateWhenUnavoidableForProportionateGood
        unacceptableIfViolent := M.strikeUnacceptableIfViolent
        unacceptableIfNonWorkOrAntiCommonGoodGoals := M.strikeUnacceptableIfNonWorkOrAntiCommonGoodGoals }
    socialSec2436 :=
      { anchorNode := M.socialSecNode
        anchorIs2436 := hB.c2436_socialSecurityAndUnemployment.1
        restoredEditionPresent := hB.c2436_socialSecurityAndUnemployment.2.1
        spanMatches269 := hB.c2436_socialSecurityAndUnemployment.2.2.1
        withholdingMandatorySocialSecurityIsUnjust := M.withholdingMandatorySocialSecurityIsUnjust
        unemploymentWoundsHumanDignity := M.unemploymentWoundsHumanDignity
        unemploymentThreatensLifeEquilibrium := M.unemploymentThreatensLifeEquilibrium
        unemploymentEntailsRisksForFamily := M.unemploymentEntailsRisksForFamily }
    intlGap2437 :=
      { recognizesGlobalCapabilityAndResourceGap := M.recognizesGlobalCapabilityAndResourceGap
        growthVsDebtAsymmetryNoted := M.growthVsDebtAsymmetryNoted }
    globalSolidarity2438 :=
      { socialQuestionHasWorldwideDimension := M.socialQuestionHasWorldwideDimension
        dismantlesPerverseDevelopmentMechanisms := M.dismantlesPerverseDevelopmentMechanisms
        measureAdopted := M.measureAdopted
        allReformMeasuresIncluded := hB.c2438_globalSolidarity.2.2.1
        redefinesPrioritiesAndValueHierarchy := M.redefinesPrioritiesAndValueHierarchy }
    richNations2439 :=
      { graveDutyTowardDevelopingNations := M.graveDutyTowardDevelopingNations
        dutyInSolidarityAndCharity := M.dutyInSolidarityAndCharity
        dutyInJusticeWhenResourcesUnderpaid := M.dutyInJusticeWhenResourcesUnderpaid }
    aidReform2440 :=
      { directAidAppropriateForImmediateCrises := M.directAidAppropriateForImmediateCrises
        directAidAloneInsufficientForLastingSolution := M.directAidAloneInsufficientForLastingSolution
        requiresInternationalInstitutionalReform := M.requiresInternationalInstitutionalReform
        supportsPoorNationsAndAgriculturalWorkers := M.supportsPoorNationsAndAgriculturalWorkers }
    development2441 :=
      { senseOfGodAndSelfAwarenessFundamental := M.senseOfGodAndSelfAwarenessFundamental
        putsMaterialGoodsAtServiceOfFreedom := M.putsMaterialGoodsAtServiceOfFreedom
        reducesPovertyAndExploitation := M.reducesPovertyAndExploitation
        fostersCulturalRespectAndTranscendence := M.fostersCulturalRespectAndTranscendence }
    layVocation2442 :=
      { pastorRole := M.pastorRole
        laityRole := M.laityRole
        rolesDistinct := hB.ecclesialRoles_distinct
        pastorsAvoidDirectPoliticalStructuring := M.pastorsAvoidDirectPoliticalStructuring
        laityAnimateTemporalOrderWithGospel := M.laityAnimateTemporalOrderWithGospel
        orderedToCommonGoodAndChurchTeaching := M.orderedToCommonGoodAndChurchTeaching }
    poorBlessing2443 :=
      { blessesAidersAndRebukesIndifference := M.blessesAidersAndRebukesIndifference
        treatmentOfPoorCriterionOfJudgment := M.treatmentOfPoorCriterionOfJudgment
        preachingToPoorSignsChristsPresence := M.preachingToPoorSignsChristsPresence }
    loveForPoor2444 :=
      { constantTraditionRootedInBeatitudes := M.constantTraditionRootedInBeatitudes
        motivatesDutyToWorkToShare := M.motivatesDutyToWorkToShare
        scopeCovered := M.povertyScopeCovered
        coversAllPovertyDimensions := hB.c2444_loveForPoor.2.2 }
    wealthWarning2445 :=
      { incompatibleWithImmoderateLoveOfRiches := M.incompatibleWithImmoderateLoveOfRiches
        fraudulentlyWithheldLaborerWagesCryOut := M.fraudulentlyWithheldLaborerWagesCryOut
        luxuryAmidOppressionCondemned := M.luxuryAmidOppressionCondemned }
    debtOfJustice2446 :=
      { denyingSurplusShareWrongsPoor := M.denyingSurplusShareWrongsPoor
        justiceMustBeSatisfiedBeforeGiftCharity := M.justiceMustBeSatisfiedBeforeGiftCharity
        aidingWantPaysDebtOfJustice := M.aidingWantPaysDebtOfJustice }
    worksOfMercy2447 :=
      { spiritualIncluded := M.spiritualMercyIncluded
        allSpiritualWorksIncluded := hB.c2447_worksOfMercy.1
        corporalIncluded := M.corporalMercyIncluded
        allCorporalWorksIncluded := hB.c2447_worksOfMercy.2.1
        almsgivingIsChiefCharityWitness := M.almsgivingIsChiefCharityWitness
        almsgivingIsWorkOfJustice := M.almsgivingIsWorkOfJustice }
    misery2448 :=
      { originalSin := M.originalSin
        miserySignsInheritedFrailtyAndSalvationNeed := M.miserySignsInheritedFrailtyAndSalvationNeed
        christIdentifiedWithLeastBrethren := M.christIdentifiedWithLeastBrethren
        churchHoldsPreferentialLoveForPoor := M.churchHoldsPreferentialLoveForPoor
        worksOfCharityRemainAlwaysIndispensable := M.worksOfCharityRemainAlwaysIndispensable }
    biblicalMeasures2449 :=
      { otProtectionsJubileeNoUsuryTitheGlean := M.otProtectionsJubileeNoUsuryTitheGlean
        jesusAffirmsPresenceInSufferingPoor := M.jesusAffirmsPresenceInSufferingPoor
        servingPoorAndSickServesJesus := M.servingPoorAndSickServesJesus }
    syncPropertyMode := hB.syncPropertyMode
    syncJustWage := hB.syncJustWage
    syncCreator := hB.syncCreator.symm
    syncCreature := hB.syncCreature.symm
    theftActDisordered := hB.theftAct_disordered
    necessityActGood := hB.necessityAct_good
    wageActDisordered := hB.unjustWageAct_disordered
    almsActGood := hB.almsgivingAct_good }

/-- The Track A projection satisfies `BlindA.SeventhCommandmentModel.isCanonical = true`. -/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    (canonical_to_blindA_model M hB).isCanonical = true := by
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.isCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.kernelCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.propertyCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.goodsCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.creationCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.socialDoctrineCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.workCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.nationsCanonical
  unfold FormalCCC.BlindA.Pillar3.SeventhCommandment.SeventhCommandmentModel.poorCanonical
  simp [canonical_to_blindA_model,
    hB.socialJustice_canonical, hB.sinGravity_canonical, hB.lawHierarchy_canonical,
    hB.creationGoodness_canonical, hB.originalSin_canonical,
    hB.c2401_overview, hB.c2402_destination, hB.c2403_subordination, hB.c2404_stewardship,
    hB.c2405_allocation, hB.c2406_regulation, hB.c2407_virtues, hB.c2408_theftAndNecessity,
    hB.c2409_unjustForms, hB.c2410_contracts, hB.c2411_justiceTriad, hB.c2412_restitution,
    hB.c2413_gambling, hB.c2414_antiSlavery, hB.c2415_creation, hB.c2416_animalPastoral,
    hB.c2417_animalStewardship, hB.c2418_animalPriority, hB.c2419_gospelLight,
    hB.c2420_churchJudgment, hB.c2421_doctrineDev, hB.c2422_doctrineArtic,
    hB.c2423_teachingTriad, hB.c2424_profitCritique, hB.c2425_ideologyCritique,
    hB.c2426_serviceToPersons, hB.c2427_humanWork, hB.c2428_workForMan,
    hB.c2429_initiative, hB.c2430_negotiation, hB.c2431_stateTask, hB.c2432_enterprise,
    hB.c2433_employment, hB.c2434_justWage, hB.c2435_strike,
    hB.c2436_socialSecurityAndUnemployment, hB.c2437_intlGap, hB.c2438_globalSolidarity,
    hB.c2439_richNations, hB.c2440_aidReform, hB.c2441_development, hB.c2442_layVocation,
    hB.c2443_poorBlessing, hB.c2444_loveForPoor, hB.c2445_wealthWarning,
    hB.c2446_debtOfJustice, hB.c2447_worksOfMercy, hB.c2448_miseryOntology,
    hB.c2449_biblicalMeasures]

/-- Soundness of Track A's complete `B67` entailment and restored `CCC 2436` theorem on the projection. -/
theorem canonical_to_blindA_inBrief_sound
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    let mA := canonical_to_blindA_model M hB
    mA.isCanonical = true ∧
    mA.socialSec2436.anchorNode.cccId = 2436 ∧
    mA.socialSec2436.anchorNode.charLength = 269 ∧
    mA.socialSec2436.withholdingMandatorySocialSecurityIsUnjust = true ∧
    ∃ bundle : FormalCCC.BlindA.Pillar3.SeventhCommandment.InBriefB67Bundle,
      bundle.ib2450.prohibitsStealing = true ∧
      bundle.ib2452.privatePropertyDoesNotAbolishDestination = true ∧
      bundle.ib2459.goodsMustReachAllViaJusticeAndCharity = true ∧
      bundle.ib2461.increasesAbilityToAnswerDivineVocation = true ∧
      bundle.ib2463.anchor.node.cccId = 2463 := by
  intro mA
  have hcan := canonical_to_blindA_isCanonical M hB
  have h2436 := FormalCCC.BlindA.Pillar3.SeventhCommandment.restored_2436_verified mA hcan
  have b2450 : FormalCCC.BlindA.Pillar3.SeventhCommandment.IB2450Bridge mA :=
    { mortalTheftExcludesFromKingdom := fun _ _ => hB.c2409_unjustForms.1 }
  let b2459 : FormalCCC.BlindA.Pillar3.SeventhCommandment.IB2459Bridge mA :=
    { goodsReachEveryoneViaJusticeAndCharity := true
      destinationAndPersonsEntailReachAll := fun _ _ => rfl }
  let b2461 : FormalCCC.BlindA.Pillar3.SeventhCommandment.IB2461Bridge mA :=
    { increasesVocationResponse := true
      developmentEnablesVocation := fun _ => rfl }
  have b2463 : FormalCCC.BlindA.Pillar3.SeventhCommandment.IB2463Bridge mA :=
    { pastoralIdentificationWithLeast := fun _ _ => rfl }
  obtain ⟨bundle, h⟩ :=
    FormalCCC.BlindA.Pillar3.SeventhCommandment.inBriefB67_complete_entailment
      mA hcan b2450 b2459 b2461 b2463
  exact ⟨hcan, h2436.1, h2436.2.2.1, h2436.2.2.2.1, bundle,
    h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Flat bundle of all Track B evaluator input records projected from `CanonicalSeventhCommandmentModel`. -/
structure BlindBSeventhCommandmentProjection where
  propertyClaim : PropertyClaimInput
  appropriationTheftCase : AppropriationCase
  appropriationNecessityCase : AppropriationCase
  restitutionCase : RestitutionRecord
  gamblingCase : GamblingCase
  humanTreatmentCase : HumanTreatmentCase
  resourceStewardshipCase : ResourceStewardshipCase
  animalUseCase : AnimalUseCase
  economicSystemProfile : EconomicSystemProfile
  wageAgreementCase : WageAgreementCase
  strikeCase : StrikeCase
  socialSecCompliantRecord : SocialSecurityAndUnemploymentRecord
  socialSecUnjustRecord : SocialSecurityAndUnemploymentRecord
  globalDevelopmentCase : GlobalDevelopmentCase
  charityAndJusticeCase : CharityAndJusticeCase
  socialJustice : SocialJusticePrinciples
  lawHierarchy : LawHierarchy
  creationGoodness : CreationGoodness
  originalSin : OriginalSinTransmission

/-- Lossless projection from `CanonicalSeventhCommandmentModel` to Track B's evaluator bundle. -/
def canonical_to_blindB_records (M : CanonicalSeventhCommandmentModel) :
    BlindBSeventhCommandmentProjection :=
  { propertyClaim := M.propertyClaim
    appropriationTheftCase := M.appropriationTheftCase
    appropriationNecessityCase := M.appropriationNecessityCase
    restitutionCase := M.restitutionCase
    gamblingCase := M.gamblingCase
    humanTreatmentCase := M.humanTreatmentCase
    resourceStewardshipCase := M.resourceStewardshipCase
    animalUseCase := M.animalUseCase
    economicSystemProfile := M.economicSystemProfile
    wageAgreementCase := M.wageAgreementCase
    strikeCase := M.strikeCase
    socialSecCompliantRecord := M.socialSecCompliantRecord
    socialSecUnjustRecord := M.socialSecUnjustRecord
    globalDevelopmentCase := M.globalDevelopmentCase
    charityAndJusticeCase := M.charityAndJusticeCase
    socialJustice := M.socialJusticePrinciples
    lawHierarchy := M.lawHierarchy
    creationGoodness := M.creationGoodness
    originalSin := M.originalSin }

/-- Soundness of every Track B evaluator and restored `CCC 2436` check on the canonical projection. -/
theorem canonical_to_blindB_evaluators_sound
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    let pB := canonical_to_blindB_records M
    evaluatePropertyClaim pB.propertyClaim = .legitimateStewardship ∧
    classifyAppropriation pB.appropriationTheftCase = .forbiddenTheft ∧
    classifyAppropriation pB.appropriationNecessityCase = .excusedExtremeNecessity ∧
    evaluateRestitution pB.restitutionCase =
      (if pB.restitutionCase.originalGoodsExist
       then .returnOriginalPlusLostProfit else .returnEquivalentPlusLostProfit) ∧
    classifyGambling pB.gamblingCase = .licitRecreation ∧
    pB.resourceStewardshipCase.isPermissible = true ∧
    evaluateAnimalUse pB.animalUseCase = .legitimateStewardship ∧
    evaluateEconomicSystem pB.economicSystemProfile = .commendedOrderedEconomy ∧
    isJustWage pB.wageAgreementCase = true ∧
    evaluateStrike pB.strikeCase = .morallyLegitimate ∧
    evaluateSocialSecurity pB.socialSecCompliantRecord = .compliantPaid ∧
    evaluateSocialSecurity pB.socialSecUnjustRecord = .unjustWithholding ∧
    hasUnemploymentHarmProfile pB.socialSecUnjustRecord = true ∧
    pB.socialSecUnjustRecord.toMoralAct.evaluateObjective = .morallyEvil ∧
    meetsRichNationObligation pB.globalDevelopmentCase = true ∧
    meetsStructuralDevelopmentDuty pB.globalDevelopmentCase = true ∧
    isAuthenticLoveForPoor pB.charityAndJusticeCase = true ∧
    mayDirectlyStructurePoliticalOrder .pastorOfChurch true true = false := by
  intro pB
  have h2436 := hB.c2436_socialSecurityAndUnemployment
  have hrest :
      evaluateRestitution pB.restitutionCase =
        (if pB.restitutionCase.originalGoodsExist
         then .returnOriginalPlusLostProfit else .returnEquivalentPlusLostProfit) := by
    simp [evaluateRestitution, pB, canonical_to_blindB_records, hB.restitutionDirect_canonical]
  have hcomp : evaluateSocialSecurity pB.socialSecCompliantRecord = .compliantPaid := by
    simp [evaluateSocialSecurity, pB, canonical_to_blindB_records,
      h2436.2.2.2.2.2.2.2.1, h2436.2.2.2.2.2.2.2.2.1]
  have hunj : evaluateSocialSecurity pB.socialSecUnjustRecord = .unjustWithholding :=
    FormalCCC.BlindB.Pillar3.SeventhCommandment.ccc2436_withholding_mandated_social_security_unjust
      pB.socialSecUnjustRecord
      h2436.2.2.2.2.2.2.2.2.2.1
      h2436.2.2.2.2.2.2.2.2.2.2.1
  have hharm : hasUnemploymentHarmProfile pB.socialSecUnjustRecord = true := by
    simp [hasUnemploymentHarmProfile, pB, canonical_to_blindB_records,
      h2436.2.2.2.2.2.2.2.2.2.2.2.1,
      h2436.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2436.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2436.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hevil : pB.socialSecUnjustRecord.toMoralAct.evaluateObjective = .morallyEvil :=
    FormalCCC.BlindB.Pillar3.SeventhCommandment.ccc2436_toMoralAct_withholding_is_evil
      pB.socialSecUnjustRecord
      h2436.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      h2436.2.2.2.2.2.2.2.2.2.1
      h2436.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hB.propertyClaim_canonical, hB.appropriationTheft_canonical,
    hB.appropriationNecessity_canonical, hrest, hB.gamblingFair_canonical,
    hB.resourceStewardship_canonical, hB.animalUse_canonical, hB.economicSystem_canonical,
    hB.wageAgreement_canonical, hB.strike_canonical, hcomp, hunj, hharm, hevil,
    hB.globalDev_canonical.1, hB.globalDev_canonical.2, hB.charityJustice_canonical, rfl⟩

/-- Exact soundness of Track B's *In Brief* `B67` bridge entailments on the canonical projection. -/
theorem canonical_to_blindB_inBrief_sound
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M)
    (hIP : SeventhCommandmentInBriefPredicates M) :
    let pB := canonical_to_blindB_records M
    let br : FormalCCC.BlindB.Pillar3.SeventhCommandment.InBriefB67Bridges :=
      { bridge2450_kingdomExclusion := M.inBrief2450_theftExcludesFromKingdom
        bridge2451_administrationScope := M.inBrief2451_enjoinsJusticeAndCharityInGoodsAndLabor
        bridge2452_destinationRetention := M.inBrief2452_privatePropertyDoesNotAbolishDestination
        bridge2453_theftDefinitionEq := M.forbidsUsurpationAgainstReasonableWill = true
        bridge2454_reparationMeansRestitution := M.inBrief2454_commutativeJusticeDemandsRestitution
        bridge2455_enslavementCommercialTotalitarian := M.inBrief2455_forbidsCommoditizingHumansInAllSystems
        bridge2456_intergenerationalDominion := M.inBrief2456_dominionInseparableFromMoralAndFutureDuties
        bridge2457_kindnessFromProvidence := M.inBrief2457_animalsEntrustedWithKindnessAndJustUse
        bridge2458_churchCompetenceToUltimateEnd := M.inBrief2458_churchExercisesMoralJudgmentForUltimateEnd
        bridge2459_goodsActuallyReachEveryone := M.inBrief2459_goodsMustReachAllViaJusticeAndCharity
        bridge2460_workPrimordialValue := M.inBrief2460_workHasPrimordialCreationAndRedemptiveValue
        bridge2461_integralDevelopmentVocation := M.inBrief2461_trueDevelopmentIncreasesVocationResponse
        bridge2462_almsgivingJusticePleasingGod := M.inBrief2462_almsgivingIsWorkOfJusticePleasingToGod }
    pB.socialJustice.propertyMode ≠ .absolutePropertyUnbounded ∧
    pB.appropriationTheftCase.takesAnotherProperty = true ∧
    pB.restitutionCase.amountDue =
      pB.restitutionCase.principalUnits + pB.restitutionCase.lostLegitimateProfitUnits ∧
    pB.resourceStewardshipCase.protectsFutureGenerations = true ∧
    pB.economicSystemProfile.orderedToWholePersonAndCommunity = true ∧
    pB.globalDevelopmentCase.fostersOpennessToGodAndSelfAwareness = true ∧
    pB.charityAndJusticeCase.givesAlmsFromSuperfluous = true ∧
    br.bridge2450_kingdomExclusion ∧
    br.bridge2459_goodsActuallyReachEveryone ∧
    br.bridge2461_integralDevelopmentVocation ∧
    br.bridge2462_almsgivingJusticePleasingGod := by
  intro pB br
  have h2452 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2452 (B := br)
    pB.socialJustice (body_entails_inBrief2452 M hB hIP)
  have h2453 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2453 (B := br)
    hB.appropriationTheft_canonical hB.c2408_theftAndNecessity.1
  have h2454 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2454 (B := br)
    hB.restitutionDirect_canonical (body_entails_inBrief2454 M hB hIP)
  have h2456 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2456 (B := br)
    hB.resourceStewardship_canonical (body_entails_inBrief2456 M hB hIP)
  have h2459 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2459 (B := br)
    hB.economicSystem_canonical (body_entails_inBrief2459 M hB hIP)
  have h2461 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2461 (B := br)
    hB.globalDev_canonical.2 (body_entails_inBrief2461 M hB hIP)
  have h2462 := FormalCCC.BlindB.Pillar3.SeventhCommandment.entails_2462 (B := br)
    hB.charityJustice_canonical (body_entails_inBrief2462 M hB hIP)
  exact ⟨h2452.1, h2453.1, h2454.1, h2456.2.1, h2459.1, h2461.1, h2462.1,
    body_entails_inBrief2450 M hB hIP, h2459.2, h2461.2, h2462.2⟩

/-- Exact singleton agreement between Track A and Track B projections on every shared Kernel singleton. -/
theorem canonical_projections_share_kernel_singletons
    (M : CanonicalSeventhCommandmentModel) (hB : CanonicalSeventhCommandmentBody M) :
    let mA := canonical_to_blindA_model M hB
    let pB := canonical_to_blindB_records M
    mA.kernelSocial = pB.socialJustice ∧
    mA.kernelLawHierarchy = pB.lawHierarchy ∧
    mA.destination2402.creationGoodness = pB.creationGoodness ∧
    mA.misery2448.originalSin = pB.originalSin ∧
    mA.kernelCreator = pB.creationGoodness.primaryCause.creator ∧
    mA.kernelCreature = pB.originalSin.humanNature.creatureProfile :=
  ⟨rfl, rfl, rfl, rfl, hB.syncCreator.symm, hB.syncCreature.symm⟩

end FormalCCC.Adjudicated.Pillar3.SeventhCommandment
