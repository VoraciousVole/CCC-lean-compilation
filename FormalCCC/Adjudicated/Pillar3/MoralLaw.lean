import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.MoralLaw
import FormalCCC.BlindB.Pillar3.MoralLaw
import FormalCCC.ImplicitPremises.Pillar3.MoralLaw

/-!
Adjudicated canonical formalization of Cluster `P3_13_MoralLaw`
(`CCC 1949..1986`, Tier 1, `inBriefBlock_57` / `B57`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.MoralLaw`
  and `FormalCCC.BlindB.Pillar3.MoralLaw` across all `38 / 38` paragraphs
  (`17 R1_ONTOLOGY, 0 R2_SACRAMENTAL, 18 R3_DEONTIC, 3 R4_PASTORAL`).
- Anchors all three `R4_PASTORAL` paragraphs (`1964`, `1967`, `1982`) non-vacuously
  via `Kernel.PastoralAnchor`, `Kernel.LiturgicalPrayerAnchor` (Scripture-footnoted
  `1967`), and `OldLawPedagogyAnchor` (`1964`, linked to summary `1982`).
- Verifies `adjudicated_inBriefBlock_B57_aligned` across all `38` structural nodes,
  primary registers, `secondaryRegisters`, and non-empty `marginCrossRefs` against
  `FormalCCC/Structure/Pillar3.lean`.
- Isolates all *In Brief* `B57` and cross-cluster bridge assumptions inside
  `FormalCCC.ImplicitPremises.Pillar3.MoralLaw` (`IP-2200 .. IP-2208`).
- Decouples `CanonicalMoralLawModel` (zero doctrinal proof fields) from
  `CanonicalMoralLawBody : Prop` so Stage 3 counterfeit `M_heretic` mutants
  (including one-element collapse mutants) remain freely inhabited without `Body`.
- Exposes `Ω₀`-alignable singletons (`creator`, `creature`, `humanNature`, `grace`,
  `life`, `freedom`, `cooperation`, `beatitudeTeleology`, `virtueHabit`,
  `lawHierarchy`, `justificationOrder`, `moralPreceptPolarity`, `Person`, `Act`,
  `toKernelAct`, `personHasSanctifyingGrace`, `personIsAdoptedChild`).

All comments use original paraphrased wording.
-/

namespace FormalCCC.Adjudicated.Pillar3.MoralLaw

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.MoralLaw

private abbrev TrackA := FormalCCC.BlindA.Pillar3.MoralLaw.MoralLawArticle
private abbrev TrackB := FormalCCC.BlindB.Pillar3.MoralLaw.MoralLawDoctrine

open FormalCCC.BlindA.Pillar3.MoralLaw
  (LawExpressionKind CivilLawDerivationMode ReligiousActKind NewLawDesignation
   GospelNormKind OldLawPedagogyAnchor MoralLawFoundation NaturalMoralLawSystem
   OldLawSystem NewLawSystem MoralLawArticle allLawExpressions allReligiousActs
   allLawExpressions_complete_and_nodup three_religious_acts_nodup
   precept_vs_counsel_distinct)
open FormalCCC.BlindB.Pillar3.MoralLaw
  (NatureReferenceKind OldLawRoleKind OldLawTypologyFeature ActOfReligionKind
   ReligiousActAudience GospelTwoWays ApostolicCatechesisTheme NewLawTitleKind
   BelieverLegalStatus GospelNormAim BeatitudesFulfillmentAnchor
   OldLawPreparationLink allOldLawRoles allActsOfReligion allApostolicThemes allNewLawTitles
   precept_and_counsel_aims_distinct)

/-! ## Section 1: Block `B57` Alignment & Non-Vacuous `R4_PASTORAL` Anchors (`1964`, `1967`, `1982`) -/

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Verified cluster descriptor for `P3_13_MoralLaw` (`CCC 1949..1986`).
-/
def adjClusterRef_P3_13 : ClusterRef :=
  { clusterId := "P3_13_MoralLaw"
    pillar := 3
    startId := 1949
    endId := 1986
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Ordered slice of all `38` structural nodes (`CCC 1949..1986`) from `p3Chunk05`.
-/
def adjMoralLawNodes : List ParagraphNode :=
  (p3Chunk05.drop 8).take 38

/-- @provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL -/
def adjNode1964 : ParagraphNode := p3Chunk05[23]'(by decide)

/-- @provenance ccc_id=1967 span=0..435 register=R4_PASTORAL -/
def adjNode1967 : ParagraphNode := p3Chunk05[26]'(by decide)

/-- @provenance ccc_id=1982 span=0..44 register=R4_PASTORAL -/
def adjNode1982 : ParagraphNode := p3Chunk05[41]'(by decide)

/-- @provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY -/
def adjNode1966 : ParagraphNode := p3Chunk05[25]'(by decide)

/-- @provenance ccc_id=1970 span=0..381 register=R3_DEONTIC -/
def adjNode1970 : ParagraphNode := p3Chunk05[29]'(by decide)

/-- @provenance ccc_id=1973 span=0..420 register=R3_DEONTIC -/
def adjNode1973 : ParagraphNode := p3Chunk05[32]'(by decide)

/-- @provenance ccc_id=1974 span=0..762 register=R3_DEONTIC -/
def adjNode1974 : ParagraphNode := p3Chunk05[33]'(by decide)

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Verifies `inBriefBlock_57` (`B57`), exact `38`-node IDs (`1949..1986`), primary register
totals (`17 R1, 0 R2, 18 R3, 3 R4`), secondary register distributions (`35` nodes carrying
secondary registers: `14 R1, 3 R2, 18 R3, 4 R4`), and all `23` non-empty `marginCrossRefs`
entries against `FormalCCC/Structure/Pillar3.lean`.
-/
theorem adjudicated_inBriefBlock_B57_aligned :
    adjClusterRef_P3_13.isValid = true ∧
    inBriefBlock_57.blockId = "B57" ∧
    inBriefBlock_57.pillar = 3 ∧
    blockValid inBriefBlock_57 = true ∧
    inBriefBlock_57.isCrossArticle = false ∧
    inBriefBlock_57.bodyIds = List.range' 1950 25 ∧
    inBriefBlock_57.inBriefIds = List.range' 1975 12 ∧
    1949 ∉ inBriefBlock_57.bodyIds ∧
    adjMoralLawNodes.length = 38 ∧
    adjMoralLawNodes.map (·.cccId) = List.range' 1949 38 ∧
    adjMoralLawNodes.all nodeValid = true ∧
    adjMoralLawNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 17 ∧
    adjMoralLawNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjMoralLawNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 18 ∧
    adjMoralLawNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjMoralLawNodes.countP (fun n => !n.secondaryRegisters.isEmpty) = 35 ∧
    adjMoralLawNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 14 ∧
    adjMoralLawNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 3 ∧
    adjMoralLawNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 18 ∧
    adjMoralLawNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 4 ∧
    adjMoralLawNodes.countP (fun n => !n.marginCrossRefs.isEmpty) = 23 ∧
    adjNode1964.marginCrossRefs = [122, 1828] ∧
    adjNode1966.marginCrossRefs = [1999] ∧
    adjNode1967.marginCrossRefs = [577] ∧
    adjNode1970.marginCrossRefs = [1696, 1789, 1823] ∧
    adjNode1973.marginCrossRefs = [2053, 915] ∧
    adjNode1974.marginCrossRefs = [2013] ∧
    adjNode1982.marginCrossRefs = [] := by
  decide

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 1964` (Old Law pedagogy and typology).
-/
def adjPastoralAnchor_1964 : PastoralAnchor :=
  { node := adjNode1964
    span := { cccId := 1964, spanStart := 0, spanEnd := 1091, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Canonical `OldLawPedagogyAnchor` for `CCC 1964` pointing to fulfillment paragraphs `1965..1968`.
-/
def adjOldLawPedagogyAnchor_1964 : OldLawPedagogyAnchor :=
  { anchor := adjPastoralAnchor_1964
    fulfillmentCccIds := [1965, 1966, 1967, 1968]
    fulfillmentIdsValid := by decide
    preparesGospelLiberation := true
    suppliesTypesAndSymbols := true
    completedByWisdomAndProphets := true
    oldRegimenHadCharityLongers := true
    newRegimenStillHasCarnalFear := true
    oldLawDidNotBestowHolySpirit := true }

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 1967` (Beatitudes fulfilling divine promises).
-/
def adjPastoralAnchor_1967 : PastoralAnchor :=
  { node := adjNode1967
    span := { cccId := 1967, spanStart := 0, spanEnd := 435, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Scripture-backed `LiturgicalPrayerAnchor` for `CCC 1967` (cross-ref `577`, footnote 21).
-/
def adjScriptureAnchor_1967 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1967
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Typed Beatitudinal fulfillment anchor linking `adjScriptureAnchor_1967` to heavenly orientation.
-/
def adjBeatitudesFulfillment_1967 : BeatitudesFulfillmentAnchor :=
  { scripturalAnchor := adjScriptureAnchor_1967
    fulfillsAndRefinesOldLaw := true
    orientsPromisesToHeavenlyKingdom := true
    addressedToFaithfulReceptiveHearts := true }

/--
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding *In Brief* pastoral paragraph `CCC 1982`.
-/
def adjPastoralAnchor_1982 : PastoralAnchor :=
  { node := adjNode1982
    span := { cccId := 1982, spanStart := 0, spanEnd := 44, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Structural pairing linking pastoral summary `1982` to body pedagogy anchor `1964`.
-/
def adjOldLawPreparation_1982 : OldLawPreparationLink :=
  { summaryAnchor := adjPastoralAnchor_1982
    bodyPedagogy :=
      { anchor := adjPastoralAnchor_1964
        fulfillmentCccIds := [1965, 1966, 1968]
        fulfillmentIdsValid := by decide
        featureActive := fun _ => true
        prescribesCharityWithoutGivingSpirit := true }
    linksToBodyId := rfl }

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Verifies distinctness, exact span bounds, scriptural citation metadata, and cross-references
across all three `R4_PASTORAL` anchors in `P3_13_MoralLaw`.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_1964.node.cccId = 1964 ∧
    adjPastoralAnchor_1967.node.cccId = 1967 ∧
    adjPastoralAnchor_1982.node.cccId = 1982 ∧
    adjPastoralAnchor_1964.node.cccId ≠ adjPastoralAnchor_1967.node.cccId ∧
    adjPastoralAnchor_1967.node.cccId ≠ adjPastoralAnchor_1982.node.cccId ∧
    adjPastoralAnchor_1964.node.cccId ≠ adjPastoralAnchor_1982.node.cccId ∧
    adjPastoralAnchor_1964.span.spanEnd = 1091 ∧
    adjPastoralAnchor_1967.span.spanEnd = 435 ∧
    adjPastoralAnchor_1982.span.spanEnd = 44 ∧
    adjPastoralAnchor_1964.node.marginCrossRefs = [122, 1828] ∧
    adjPastoralAnchor_1967.node.marginCrossRefs = [577] ∧
    adjPastoralAnchor_1982.node.isInBrief = true ∧
    adjOldLawPedagogyAnchor_1964.isCanonical = true ∧
    adjScriptureAnchor_1967.disposesToOpenReception = true ∧
    adjOldLawPreparation_1982.bodyPedagogy.anchor.node.cccId = 1964 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Unconstrained `CanonicalMoralLawModel`, `CanonicalMoralLawBody`, & `MoralLawInBriefPredicates` -/

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
@provenance ccc_id=1971 span=0..745 register=R3_DEONTIC
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Unconstrained canonical semantic model for `P3_13_MoralLaw` (`CCC 1949..1986`).
Contains zero doctrinal proof fields so Stage 3 counterfeit `M_heretic` mutants
(including one-element collapse mutants and negated boolean flags) remain freely
inhabited without `CanonicalMoralLawBody`.
-/
structure CanonicalMoralLawModel where
  -- Shared `Ω₀`-alignable Kernel singletons & carriers
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  grace : GraceGift
  life : SupernaturalLife
  freedom : HumanFreedom
  cooperation : GraceFreeWillCooperation
  beatitudeTeleology : BeatitudeTeleology
  virtueHabit : VirtueHabit
  lawHierarchy : LawHierarchy
  justificationOrder : JustificationOrder
  moralPreceptPolarity : MoralPreceptPolarity
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  personIsAdoptedChild : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Non-Kernel Article 1 carriers (unconstrained for collapse-mutant testing)
  Statute : Type
  justCivilSample : Statute
  unjustCivilSample : Statute
  derivationOf : Statute → CivilLawDerivationMode
  consistentWithNatural : Statute → Bool
  morallyBinding : Statute → Bool
  refusalActOf : Statute → Act
  primaryPerson : Person
  otherPerson : Person
  virtuousAct : Act
  unjustLawRefusalAct : Act
  mortalSinAct : Act
  -- Pastoral anchor slots (`1964`, `1967`, `1982`)
  anchor1964 : PastoralAnchor
  pedagogy1964 : OldLawPedagogyAnchor
  anchor1967 : PastoralAnchor
  liturgical1967 : LiturgicalPrayerAnchor
  beatitudes1967 : BeatitudesFulfillmentAnchor
  anchor1982 : PastoralAnchor
  -- Foundations (`1949..1953`)
  calledToBeatitudeWoundedBySin : Bool
  needsSalvationViaLawAndGraceInChrist : Bool
  isWorkOfDivineWisdom : Bool
  isPaternalPedagogy : Bool
  prescribesPathsToBeatitude : Bool
  proscribesWaysOfEvil : Bool
  firmPreceptsAndLovablePromises : Bool
  ruleOfConductForCommonGood : Bool
  enactedByCompetentAuthority : Bool
  presupposesCreatedRationalOrder : Bool
  rootedInEternalLawTruth : Bool
  reasonParticipatesInProvidence : Bool
  uniqueRationalAnimalCapableOfLaw : Bool
  governsByReasonAndFreedomInObedience : Bool
  expressions : List LawExpressionKind
  includesExpression : LawExpressionKind → Bool
  interrelatedUnity : Bool
  eternalLawIsUltimateSource : Bool
  revealedComprisesOldAndNew : Bool
  christIsFullnessAndUnityOfLaw : Bool
  christIsWayOfPerfection : Bool
  christAloneTeachesAndBestowsJustice : Bool
  justificationThroughFaithInChrist : Bool
  -- Natural Moral Law (`1954..1960`)
  participatesInCreatorWisdomGoodness : Bool
  grantsMasteryAndSelfGovernance : Bool
  discernsGoodEvilAndTruthLie : Bool
  inscribedInEveryHumanSoul : Bool
  hasBindingForceOfLaw : Bool
  humanReasonInterpretsHigherReason : Bool
  showsWayToGoodAndFinalEnd : Bool
  hingesOnDesireForGodAndEqualOther : Bool
  principalPreceptsInDecalogue : Bool
  belongsToHumanRationalNature : Bool
  natureReference : NatureReferenceKind
  lightOfUnderstandingGivenAtCreation : Bool
  universalAcrossAllPersons : Bool
  establishedByReason : Bool
  expressesDignityAndGroundsRightsDuties : Bool
  contraryStatuteForbidden : Bool
  cannotBeReplacedOrAbrogated : Bool
  applicationVariesByContext : Bool
  considersPlaceTimeCircumstances : Bool
  retainsCommonBindingPrinciples : Bool
  immutableAcrossHistory : Bool
  subsistsUnderCustomFlux : Bool
  rulesRemainSubstantiallyValid : Bool
  cannotBeEffacedFromHeart : Bool
  reemergesEvenAfterRejection : Bool
  groundsMoralRules : Bool
  groundsHumanCommunity : Bool
  groundsCivilLaw : Bool
  civilDerivationModes : List CivilLawDerivationMode
  supportsDerivationMode : CivilLawDerivationMode → Bool
  notAlwaysPerceivedClearly : Bool
  sinfulHumanNeedsGraceAndRevelation : Bool
  enablesFacilityCertaintyNoError : Bool
  preparesGroundForRevealedLaw : Bool
  -- Old Law (`1961..1964`)
  godChoseIsraelPreparingChrist : Bool
  containsNaturallyAccessibleTruths : Bool
  authenticatedWithinSalvationCovenant : Bool
  isFirstStageOfRevealedLaw : Bool
  summedUpInDecalogue : Bool
  groundsImagoDeiVocation : Bool
  protectsLoveOfGodAndNeighbor : Bool
  offersLightAndProtectionToConscience : Bool
  inscribedWhatHeartsFailedToRead : Bool
  oldLawRolePresent : OldLawRoleKind → Bool
  isHolySpiritualGoodYetImperfect : Bool
  showsDutyWithoutGivingSpiritGrace : Bool
  cannotRemoveSinRemainsBondage : Bool
  disclosesConcupiscence : Bool
  disposesTowardConversionAndFaith : Bool
  enduringTeachingLikeGodsWord : Bool
  -- New Law (`1965..1974`)
  isPerfectionOfDivineLawOnEarth : Bool
  workOfChristAndHolySpirit : Bool
  expressedInSermonOnMount : Bool
  interiorLawWrittenOnHearts : Bool
  graceOfSpiritViaFaithInChrist : Bool
  operatesThroughCharity : Bool
  sermonTeachesConduct : Bool
  sacramentsCommunicateGrace : Bool
  fulfillsAndSurpassesOldLaw : Bool
  beatitudesOrientPromisesToKingdom : Bool
  doesNotAbolishOldMoralPrecepts : Bool
  revealsDivineAndHumanTruth : Bool
  reformsHeartRootOfHumanActs : Bool
  formsFaithHopeCharityAndVirtues : Bool
  imitatesHeavenlyFatherPerfection : Bool
  callsToMercyAndEnemyForgiveness : Bool
  religiousActs : List ReligiousActKind
  practicesAct : ActOfReligionKind → Bool
  intendedAudience : ReligiousActAudience
  directedToHiddenFatherNotDisplay : Bool
  modelPrayerIsOurFather : Bool
  requiresDecisiveTwoWaysChoice : Bool
  chosenWay : GospelTwoWays
  requiresPracticingLordsWords : Bool
  summedInGoldenRule : Bool
  containedInNewCommandmentOfLove : Bool
  includesApostolicMoralCatechesis : Bool
  apostolicThemeIncluded : ApostolicCatechesisTheme → Bool
  virtuesFlowFromFaithAnimatedByCharity : Bool
  guidesConscienceInChristAndChurch : Bool
  designations : List NewLawDesignation
  hasTitle : NewLawTitleKind → Bool
  actsFromLoveNotServileFear : Bool
  confersStrengthByFaithAndSacraments : Bool
  freedFromOldRitualJuridicalObservances : Bool
  inclinesSpontaneouslyViaCharity : Bool
  elevatesServantToFriendAndChild : Bool
  priorStatus : BelieverLegalStatus
  elevatedStatus : BelieverLegalStatus
  includesEvangelicalCounsels : Bool
  preceptAim : GospelNormAim
  counselAim : GospelNormAim
  preceptRemovesIncompatibility : Bool
  counselRemovesGrowthHindrance : Bool
  perfectionConsistsInCharityPrecepts : Bool
  counselsOfferDirecterVocationMeans : Bool
  everyPersonRequiredToKeepAllCounsels : Bool
  adaptedToDiversePersonsAndStrengths : Bool
  charityOrdersAsQueenOfAllLaws : Bool
  -- Unconstrained `B57` bridge-target predicates (NOT locked in `CanonicalMoralLawBody`)
  framedAccordingToScripture1975 : Prop
  promulgatedByCommunityHead1976 : Prop
  imagoDeiLinksParticipationToDignity1978 : Prop
  revealedBecauseNeglectedInHeart1981 : Prop
  oldLawPreparesGospelSummary1982 : Prop
  gospelFulfillsAndSurpassesOldLaw1984 : Prop
  fostersHolinessOfChurch1986 : Prop
  -- Cross-cluster predicate for `IP-2208`
  receivesNewLawGrace : Person → Prop

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
@provenance ccc_id=1971 span=0..745 register=R3_DEONTIC
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Canonical body predicate constraining all literal `CCC 1949..1974` doctrinal claims,
non-degeneracy, Kernel singleton coherence, `R4_PASTORAL` anchors, and positive-law
derivation laws, while leaving all seven `B57` bridge-target predicates unconstrained.
-/
structure CanonicalMoralLawBody (M : CanonicalMoralLawModel) : Prop where
  -- Non-degeneracy across cluster carriers
  distinctCivilSamples : M.justCivilSample ≠ M.unjustCivilSample
  distinctPersons : M.primaryPerson ≠ M.otherPerson
  distinctVirtuousVsMortal : M.virtuousAct ≠ M.mortalSinAct
  distinctRefusalVsMortal : M.unjustLawRefusalAct ≠ M.mortalSinAct
  distinctStatuses : M.priorStatus ≠ M.elevatedStatus
  -- Kernel singleton & action alignment
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  virtueCanonical : M.virtueHabit.isCanonical = true
  justificationCanonical : M.justificationOrder.isCanonical = true
  preceptPolarityCanonical : M.moralPreceptPolarity.isCanonical = true
  beatitudeCreatorEq : M.beatitudeTeleology.creator = M.creator
  virtueLifeEq : M.virtueHabit.rootedInSupernaturalLife = M.life
  justificationCooperationEq : M.justificationOrder.cooperation = M.cooperation
  justificationLifeEq : M.justificationOrder.life = M.life
  humanNatureCreatureEq : M.humanNature.creatureProfile = M.creature
  lifeGraceEq : M.life.grace = M.grace
  cooperationGraceEq : M.cooperation.grace = M.grace
  cooperationFreedomEq : M.cooperation.freedom = M.freedom
  lifeActive : M.life.isActive = true
  cooperationMerit : M.cooperation.isAuthenticMerit = true
  virtuousActGood : (M.toKernelAct M.virtuousAct).evaluateObjective = .morallyGood
  unjustRefusalActGood : (M.toKernelAct M.unjustLawRefusalAct).evaluateObjective = .morallyGood
  mortalSinActEvil : (M.toKernelAct M.mortalSinAct).evaluateObjective = .morallyEvil
  -- `R4_PASTORAL` anchors (`1964`, `1967`, `1982`)
  anchor1964Id : M.anchor1964.node.cccId = 1964
  pedagogy1964Matches : M.pedagogy1964.anchor.node.cccId = 1964
  pedagogy1964Canonical : M.pedagogy1964.isCanonical = true
  anchor1967Id : M.anchor1967.node.cccId = 1967
  liturgical1967Matches : M.liturgical1967.anchor.node.cccId = 1967
  liturgical1967Open : M.liturgical1967.disposesToOpenReception = true
  beatitudes1967Kingdom : M.beatitudes1967.orientsPromisesToHeavenlyKingdom = true
  anchor1982Id : M.anchor1982.node.cccId = 1982
  anchor1982InBrief : M.anchor1982.node.isInBrief = true
  -- Foundations (`1949..1953`)
  c1949_called : M.calledToBeatitudeWoundedBySin = true
  c1949_needsSalvation : M.needsSalvationViaLawAndGraceInChrist = true
  c1950_wisdom : M.isWorkOfDivineWisdom = true
  c1950_pedagogy : M.isPaternalPedagogy = true
  c1950_beatitude : M.prescribesPathsToBeatitude = true
  c1950_proscribesEvil : M.proscribesWaysOfEvil = true
  c1950_firmLovable : M.firmPreceptsAndLovablePromises = true
  c1951_commonGood : M.ruleOfConductForCommonGood = true
  c1951_authority : M.enactedByCompetentAuthority = true
  c1951_rationalOrder : M.presupposesCreatedRationalOrder = true
  c1951_eternalTruth : M.rootedInEternalLawTruth = true
  c1951_providence : M.reasonParticipatesInProvidence = true
  c1951_rationalAnimal : M.uniqueRationalAnimalCapableOfLaw = true
  c1951_reasonFreedom : M.governsByReasonAndFreedomInObedience = true
  c1952_expressionsComplete : M.expressions.length = 6 ∧ M.expressions.Nodup
  c1952_allExpressions : allLawExpressions.all M.includesExpression = true
  c1952_interrelated : M.interrelatedUnity = true
  c1952_eternalSource : M.eternalLawIsUltimateSource = true
  c1952_revealedPair : M.revealedComprisesOldAndNew = true
  c1953_christFullness : M.christIsFullnessAndUnityOfLaw = true
  c1953_christWay : M.christIsWayOfPerfection = true
  c1953_christJustice : M.christAloneTeachesAndBestowsJustice = true
  c1953_justificationFaith : M.justificationThroughFaithInChrist = true
  -- Natural Moral Law (`1954..1960`)
  c1954_participates : M.participatesInCreatorWisdomGoodness = true
  c1954_mastery : M.grantsMasteryAndSelfGovernance = true
  c1954_discerns : M.discernsGoodEvilAndTruthLie = true
  c1954_inscribed : M.inscribedInEveryHumanSoul = true
  c1954_force : M.hasBindingForceOfLaw = true
  c1954_interprets : M.humanReasonInterpretsHigherReason = true
  c1954_forceRequiresReason :
    M.hasBindingForceOfLaw = true → M.humanReasonInterpretsHigherReason = true
  c1955_showsWay : M.showsWayToGoodAndFinalEnd = true
  c1955_hinges : M.hingesOnDesireForGodAndEqualOther = true
  c1955_decalogue : M.principalPreceptsInDecalogue = true
  c1955_rationalNature : M.belongsToHumanRationalNature = true
  c1955_natureIsRational : M.natureReference = .rationalHumanNature
  c1955_creationLight : M.lightOfUnderstandingGivenAtCreation = true
  c1956_universal : M.universalAcrossAllPersons = true
  c1956_establishedReason : M.establishedByReason = true
  c1956_dignityRights : M.expressesDignityAndGroundsRightsDuties = true
  c1956_contraryForbidden : M.contraryStatuteForbidden = true
  c1956_nonAbrogable : M.cannotBeReplacedOrAbrogated = true
  c1957_varies : M.applicationVariesByContext = true
  c1957_contextFactors : M.considersPlaceTimeCircumstances = true
  c1957_commonPrinciples : M.retainsCommonBindingPrinciples = true
  c1958_immutable : M.immutableAcrossHistory = true
  c1958_customFlux : M.subsistsUnderCustomFlux = true
  c1958_substantiallyValid : M.rulesRemainSubstantiallyValid = true
  c1958_indelible : M.cannotBeEffacedFromHeart = true
  c1958_reemerges : M.reemergesEvenAfterRejection = true
  c1959_groundsRules : M.groundsMoralRules = true
  c1959_groundsCommunity : M.groundsHumanCommunity = true
  c1959_groundsCivil : M.groundsCivilLaw = true
  c1959_modesList :
    .conclusionByReflection ∈ M.civilDerivationModes ∧
    .positiveJuridicalAddition ∈ M.civilDerivationModes
  c1959_modesPred :
    M.supportsDerivationMode .conclusionByReflection = true ∧
    M.supportsDerivationMode .positiveJuridicalAddition = true
  c1959_justConsistent : M.consistentWithNatural M.justCivilSample = true
  c1959_justBinding : M.morallyBinding M.justCivilSample = true
  c1959_unjustViolates : M.consistentWithNatural M.unjustCivilSample = false
  c1959_bindingImpliesConsistent :
    ∀ s : M.Statute, M.morallyBinding s = true → M.consistentWithNatural s = true
  c1960_notAlwaysClear : M.notAlwaysPerceivedClearly = true
  c1960_needsRevelation : M.sinfulHumanNeedsGraceAndRevelation = true
  c1960_facilityCertainty : M.enablesFacilityCertaintyNoError = true
  c1960_preparesRevealed : M.preparesGroundForRevealedLaw = true
  -- Old Law (`1961..1963`)
  c1961_israelChosen : M.godChoseIsraelPreparingChrist = true
  c1961_naturalTruths : M.containsNaturallyAccessibleTruths = true
  c1961_authenticated : M.authenticatedWithinSalvationCovenant = true
  c1962_firstStage : M.isFirstStageOfRevealedLaw = true
  c1962_decalogue : M.summedUpInDecalogue = true
  c1962_imagoVocation : M.groundsImagoDeiVocation = true
  c1962_protectsLove : M.protectsLoveOfGodAndNeighbor = true
  c1962_lightConscience : M.offersLightAndProtectionToConscience = true
  c1962_unheededHeart : M.inscribedWhatHeartsFailedToRead = true
  c1963_allRoles : allOldLawRoles.all M.oldLawRolePresent = true
  c1963_holyImperfect : M.isHolySpiritualGoodYetImperfect = true
  c1963_noSpiritGrace : M.showsDutyWithoutGivingSpiritGrace = true
  c1963_cannotRemoveSin : M.cannotRemoveSinRemainsBondage = true
  c1963_concupiscence : M.disclosesConcupiscence = true
  c1963_conversion : M.disposesTowardConversionAndFaith = true
  c1963_enduring : M.enduringTeachingLikeGodsWord = true
  -- New Law (`1965..1974`)
  c1965_perfection : M.isPerfectionOfDivineLawOnEarth = true
  c1965_workChristSpirit : M.workOfChristAndHolySpirit = true
  c1965_sermon : M.expressedInSermonOnMount = true
  c1965_interior : M.interiorLawWrittenOnHearts = true
  c1966_spiritGrace : M.graceOfSpiritViaFaithInChrist = true
  c1966_charity : M.operatesThroughCharity = true
  c1966_sermonConduct : M.sermonTeachesConduct = true
  c1966_sacraments : M.sacramentsCommunicateGrace = true
  c1967_fulfills : M.fulfillsAndSurpassesOldLaw = true
  c1967_beatitudes : M.beatitudesOrientPromisesToKingdom = true
  c1968_noAbolish : M.doesNotAbolishOldMoralPrecepts = true
  c1968_revealsTruth : M.revealsDivineAndHumanTruth = true
  c1968_reformsHeart : M.reformsHeartRootOfHumanActs = true
  c1968_virtues : M.formsFaithHopeCharityAndVirtues = true
  c1968_imitatesFather : M.imitatesHeavenlyFatherPerfection = true
  c1968_mercyEnemies : M.callsToMercyAndEnemyForgiveness = true
  c1969_actsComplete : M.religiousActs.length = 3 ∧ M.religiousActs.Nodup
  c1969_allActs : allActsOfReligion.all M.practicesAct = true
  c1969_audience : M.intendedAudience = .secretFatherInHeaven
  c1969_hiddenFather : M.directedToHiddenFatherNotDisplay = true
  c1969_ourFather : M.modelPrayerIsOurFather = true
  c1970_twoWays : M.requiresDecisiveTwoWaysChoice = true
  c1970_chosenLife : M.chosenWay = .wayOfLifeAndCharity
  c1970_practiceWords : M.requiresPracticingLordsWords = true
  c1970_goldenRule : M.summedInGoldenRule = true
  c1970_newCommand : M.containedInNewCommandmentOfLove = true
  c1971_apostolic : M.includesApostolicMoralCatechesis = true
  c1971_allThemes : allApostolicThemes.all M.apostolicThemeIncluded = true
  c1971_virtuesFaith : M.virtuesFlowFromFaithAnimatedByCharity = true
  c1971_conscienceChurch : M.guidesConscienceInChristAndChurch = true
  c1972_designations :
    .lawOfLove ∈ M.designations ∧
    .lawOfGrace ∈ M.designations ∧
    .lawOfFreedom ∈ M.designations
  c1972_allTitles : allNewLawTitles.all M.hasTitle = true
  c1972_loveNotFear : M.actsFromLoveNotServileFear = true
  c1972_strengthSacraments : M.confersStrengthByFaithAndSacraments = true
  c1972_freedRitual : M.freedFromOldRitualJuridicalObservances = true
  c1972_spontaneousCharity : M.inclinesSpontaneouslyViaCharity = true
  c1972_friendChild : M.elevatesServantToFriendAndChild = true
  c1972_elevatedStatus : M.elevatedStatus = .adoptedSonAndHeir
  c1973_includesCounsels : M.includesEvangelicalCounsels = true
  c1973_preceptAim : M.preceptAim = .removeIncompatibilityWithCharity
  c1973_counselAim : M.counselAim = .removeHindranceToCharityGrowth
  c1973_preceptIncompat : M.preceptRemovesIncompatibility = true
  c1973_counselHindrance : M.counselRemovesGrowthHindrance = true
  c1974_charityPerfection : M.perfectionConsistsInCharityPrecepts = true
  c1974_readierMeans : M.counselsOfferDirecterVocationMeans = true
  c1974_notAllRequired : M.everyPersonRequiredToKeepAllCounsels = false
  c1974_diversePersons : M.adaptedToDiversePersonsAndStrengths = true
  c1974_charityQueen : M.charityOrdersAsQueenOfAllLaws = true

/--
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
@provenance ccc_id=1976 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=1981 span=0..138 register=R1_ONTOLOGY
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
@provenance ccc_id=1984 span=0..214 register=R3_DEONTIC
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Explicit bundle of all seven cataloged *In Brief* bridge premises (`IP-2200 .. IP-2206`)
for summary block `B57`.
-/
structure MoralLawInBriefPredicates (M : CanonicalMoralLawModel) : Prop where
  ip2200 :
    IP2200_ScripturalFramingAttributionBridge
      (M.isPaternalPedagogy = true)
      (M.prescribesPathsToBeatitude = true)
      (M.proscribesWaysOfEvil = true)
      M.framedAccordingToScripture1975
  ip2201 :
    IP2201_PromulgationAquinasBridge
      (M.reasonParticipatesInProvidence = true)
      (M.ruleOfConductForCommonGood = true)
      (M.enactedByCompetentAuthority = true)
      M.promulgatedByCommunityHead1976
  ip2202 :
    IP2202_ImagoDeiParticipationToDignityBridge
      (M.participatesInCreatorWisdomGoodness = true)
      (M.expressesDignityAndGroundsRightsDuties = true)
      M.imagoDeiLinksParticipationToDignity1978
  ip2203 :
    IP2203_MosaicRevelationHeartNeglectBridge
      (M.containsNaturallyAccessibleTruths = true)
      (M.inscribedWhatHeartsFailedToRead = true)
      M.revealedBecauseNeglectedInHeart1981
  ip2204 :
    IP2204_BeatitudesAndHeartFulfillmentBridge
      (M.beatitudesOrientPromisesToKingdom = true)
      (M.reformsHeartRootOfHumanActs = true)
      M.gospelFulfillsAndSurpassesOldLaw1984
  ip2205 :
    IP2205_LumenGentiumEcclesialHolinessBridge
      (M.includesEvangelicalCounsels = true)
      (M.counselsOfferDirecterVocationMeans = true)
      M.fostersHolinessOfChurch1986
  ip2206 :
    IP2206_OldLawPedagogySummaryBridge
      M.pedagogy1964.preparesGospelLiberation
      M.pedagogy1964.suppliesTypesAndSymbols
      M.pedagogy1964.completedByWisdomAndProphets
      M.oldLawPreparesGospelSummary1982

/-! ## Section 3: Substantive Adjudicated Theorems -/

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
All four foundational law strata in `Kernel.LawHierarchy` are pairwise distinct, and
all six expressions of moral law remain non-duplicated.
-/
theorem moralLaw_strata_and_expressions_distinct
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.lawHierarchy.eternalLaw ≠ M.lawHierarchy.naturalLaw ∧
    M.lawHierarchy.naturalLaw ≠ M.lawHierarchy.oldLaw ∧
    M.lawHierarchy.oldLaw ≠ M.lawHierarchy.newLaw ∧
    M.lawHierarchy.eternalLaw ≠ M.lawHierarchy.oldLaw ∧
    M.lawHierarchy.eternalLaw ≠ M.lawHierarchy.newLaw ∧
    M.lawHierarchy.naturalLaw ≠ M.lawHierarchy.newLaw ∧
    M.expressions.length = 6 ∧
    M.expressions.Nodup := by
  have hd := lawHierarchy_distinct_levels M.lawHierarchy
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
    hbody.c1952_expressionsComplete.1, hbody.c1952_expressionsComplete.2⟩

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
An unjust civil statute contrary to natural law carries zero binding moral authority,
whereas the just sample remains both consistent and morally binding.
-/
theorem unjust_civil_statute_not_binding
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.morallyBinding M.unjustCivilSample = false ∧
    M.consistentWithNatural M.justCivilSample = true ∧
    M.morallyBinding M.justCivilSample = true := by
  have hunjust : M.morallyBinding M.unjustCivilSample = false :=
    unjust_human_law_not_morally_binding M.lawHierarchy hbody.lawHierarchyCanonical
      (M.consistentWithNatural M.unjustCivilSample)
      (M.morallyBinding M.unjustCivilSample)
      (fun hm _ => hbody.c1959_bindingImpliesConsistent _ hm)
      hbody.c1959_unjustViolates
  exact ⟨hunjust, hbody.c1959_justConsistent, hbody.c1959_justBinding⟩

/--
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
Natural law refers strictly to rational human nature, never irrational biological instinct.
-/
theorem natural_law_excludes_biologistic_reduction
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.natureReference ≠ .irrationalBiologicalNature := by
  rw [hbody.c1955_natureIsRational]
  intro h; cases h

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
Contextual prudential application never abrogates natural law or erases its immutable core.
-/
theorem natural_law_immutable_and_non_abrogable
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.applicationVariesByContext = true ∧
    M.retainsCommonBindingPrinciples = true ∧
    M.cannotBeReplacedOrAbrogated = true ∧
    M.immutableAcrossHistory = true ∧
    M.rulesRemainSubstantiallyValid = true ∧
    M.cannotBeEffacedFromHeart = true :=
  ⟨hbody.c1957_varies, hbody.c1957_commonPrinciples, hbody.c1956_nonAbrogable,
   hbody.c1958_immutable, hbody.c1958_substantiallyValid, hbody.c1958_indelible⟩

/--
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
Under post-lapsarian conditions, unassisted reason does not always perceive natural law
clearly, establishing the need for grace and revelation.
-/
theorem post_fall_reason_needs_revelation
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.notAlwaysPerceivedClearly = true ∧
    M.sinfulHumanNeedsGraceAndRevelation = true ∧
    M.preparesGroundForRevealedLaw = true :=
  ⟨hbody.c1960_notAlwaysClear, hbody.c1960_needsRevelation, hbody.c1960_preparesRevealed⟩

/--
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
The Old Law is holy and enduring yet cannot confer internal Spirit-grace or remove sin alone.
-/
theorem old_law_holy_yet_cannot_confer_spirit
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.isHolySpiritualGoodYetImperfect = true ∧
    M.showsDutyWithoutGivingSpiritGrace = true ∧
    M.cannotRemoveSinRemainsBondage = true ∧
    M.pedagogy1964.oldLawDidNotBestowHolySpirit = true ∧
    M.pedagogy1964.preparesGospelLiberation = true := by
  have hp := hbody.pedagogy1964Canonical
  simp only [OldLawPedagogyAnchor.isCanonical, Bool.and_eq_true] at hp
  exact ⟨hbody.c1963_holyImperfect, hbody.c1963_noSpiritGrace, hbody.c1963_cannotRemoveSin,
    hp.2, hp.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
The New Law operates through interior Spirit-grace and charity, freeing believers from
old ritual servitude and elevating them to filial status.
-/
theorem new_law_interior_grace_and_filial_freedom
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.interiorLawWrittenOnHearts = true ∧
    M.graceOfSpiritViaFaithInChrist = true ∧
    M.operatesThroughCharity = true ∧
    M.sacramentsCommunicateGrace = true ∧
    M.actsFromLoveNotServileFear = true ∧
    M.freedFromOldRitualJuridicalObservances = true ∧
    M.elevatedStatus = .adoptedSonAndHeir ∧
    M.priorStatus ≠ M.elevatedStatus :=
  ⟨hbody.c1965_interior, hbody.c1966_spiritGrace, hbody.c1966_charity,
   hbody.c1966_sacraments, hbody.c1972_loveNotFear, hbody.c1972_freedRitual,
   hbody.c1972_elevatedStatus, hbody.distinctStatuses⟩

/--
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
The Gospel Law fulfills rather than abolishes Old Law moral precepts, reforming the heart
and summing itself in the new commandment of love.
-/
theorem new_law_fulfills_without_abolishing
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.doesNotAbolishOldMoralPrecepts = true ∧
    M.fulfillsAndSurpassesOldLaw = true ∧
    M.reformsHeartRootOfHumanActs = true ∧
    M.containedInNewCommandmentOfLove = true :=
  ⟨hbody.c1968_noAbolish, hbody.c1967_fulfills, hbody.c1968_reformsHeart, hbody.c1970_newCommand⟩

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Precepts and evangelical counsels remain distinct in operational aim while ordered under
charity as queen, without compelling every person to keep all counsels.
-/
theorem precepts_counsels_distinct_under_charity
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.preceptAim ≠ M.counselAim ∧
    M.everyPersonRequiredToKeepAllCounsels = false ∧
    M.charityOrdersAsQueenOfAllLaws = true := by
  refine ⟨?_, hbody.c1974_notAllRequired, hbody.c1974_charityQueen⟩
  rw [hbody.c1973_preceptAim, hbody.c1973_counselAim]
  exact precept_and_counsel_aims_distinct

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
Blocks secular reduction of ultimate beatitude, Pelagian self-acquisition of infused virtue,
and Pelagian/Semi-Pelagian self-justification.
-/
theorem moralLaw_blocks_pelagian_and_secular_reduction
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    ¬ M.beatitudeTeleology.satisfiesInfiniteDesire M.beatitudeTeleology.createdGoodEnd ∧
    M.virtueHabit.originOf M.virtueHabit.theologicalExemplar ≠ .acquiredByHumanEffort ∧
    M.justificationOrder.firstGraceStrictlyUnmerited = true ∧
    M.justificationOrder.precedingGraceInitiatesConversion = true ∧
    M.justificationOrder.noStrictClaimOverGod = true ∧
    M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = true := by
  have hj := justification_blocks_pelagianism_and_semipelagianism
    M.justificationOrder hbody.justificationCanonical
  exact ⟨beatitude_blocks_secular_reduction M.beatitudeTeleology,
    virtue_blocks_pelagian_infused_acquisition M.virtueHabit,
    hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
Negative universal moral precepts bind without exception against proportionalist override.
-/
theorem moralLaw_negative_precepts_exceptionless
    (M : CanonicalMoralLawModel) (a : M.Act)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hdis : (M.toKernelAct a).object.isIntrinsicallyDisordered = true) :
    M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    (M.toKernelAct a).evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism M.moralPreceptPolarity (M.toKernelAct a) hdelib hdis

/--
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
Acts of religion under the New Law remain oriented toward the hidden Father, not outward display.
-/
theorem moralLaw_new_law_religious_acts_hidden_father
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.religiousActs.length = 3 ∧
    M.religiousActs.Nodup ∧
    M.intendedAudience = .secretFatherInHeaven ∧
    M.directedToHiddenFatherNotDisplay = true ∧
    M.modelPrayerIsOurFather = true :=
  ⟨hbody.c1969_actsComplete.1, hbody.c1969_actsComplete.2, hbody.c1969_audience,
   hbody.c1969_hiddenFather, hbody.c1969_ourFather⟩

/-! ## Section 4: Block `B57` (`1975..1986`) Entailments & Cross-Cluster Bridges -/

/--
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
Bridge-parameterized entailment `1950 -> 1975` using `IP-2200`.
-/
theorem body_entails_inBrief1975
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2200_ScripturalFramingAttributionBridge
      (M.isPaternalPedagogy = true)
      (M.prescribesPathsToBeatitude = true)
      (M.proscribesWaysOfEvil = true)
      M.framedAccordingToScripture1975) :
    M.isPaternalPedagogy = true ∧
    M.prescribesPathsToBeatitude = true ∧
    M.proscribesWaysOfEvil = true ∧
    M.framedAccordingToScripture1975 :=
  ⟨hbody.c1950_pedagogy, hbody.c1950_beatitude, hbody.c1950_proscribesEvil,
   hip.pedagogyAttributedToScripture hbody.c1950_pedagogy hbody.c1950_beatitude
     hbody.c1950_proscribesEvil⟩

/--
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1976 span=0..148 register=R3_DEONTIC
Bridge-parameterized entailment `1951 -> 1976` using `IP-2201`.
-/
theorem body_entails_inBrief1976
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2201_PromulgationAquinasBridge
      (M.reasonParticipatesInProvidence = true)
      (M.ruleOfConductForCommonGood = true)
      (M.enactedByCompetentAuthority = true)
      M.promulgatedByCommunityHead1976) :
    M.reasonParticipatesInProvidence = true ∧
    M.ruleOfConductForCommonGood = true ∧
    M.enactedByCompetentAuthority = true ∧
    M.promulgatedByCommunityHead1976 :=
  ⟨hbody.c1951_providence, hbody.c1951_commonGood, hbody.c1951_authority,
   hip.competentAuthorityImpliesPromulgation hbody.c1951_providence hbody.c1951_commonGood
     hbody.c1951_authority⟩

/--
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=1977 span=0..92 register=R1_ONTOLOGY
Direct zero-bridge entailment `1953 -> 1977`: Christ is law's fullness and uniquely confers justice.
-/
theorem body_entails_inBrief1977
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.christIsFullnessAndUnityOfLaw = true ∧
    M.christAloneTeachesAndBestowsJustice = true :=
  ⟨hbody.c1953_christFullness, hbody.c1953_christJustice⟩

/--
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY
Bridge-parameterized entailment `1954,1956 -> 1978` using `IP-2202`.
-/
theorem body_entails_inBrief1978
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2202_ImagoDeiParticipationToDignityBridge
      (M.participatesInCreatorWisdomGoodness = true)
      (M.expressesDignityAndGroundsRightsDuties = true)
      M.imagoDeiLinksParticipationToDignity1978) :
    M.participatesInCreatorWisdomGoodness = true ∧
    M.expressesDignityAndGroundsRightsDuties = true ∧
    M.imagoDeiLinksParticipationToDignity1978 :=
  ⟨hbody.c1954_participates, hbody.c1956_dignityRights,
   hip.participationAndDignityYieldImagoLink hbody.c1954_participates hbody.c1956_dignityRights⟩

/--
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1979 span=0..189 register=R3_DEONTIC
Direct zero-bridge entailment `1958,1959 -> 1979`: immutability and grounding of moral/civil rules.
-/
theorem body_entails_inBrief1979
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.immutableAcrossHistory = true ∧
    M.rulesRemainSubstantiallyValid = true ∧
    M.groundsMoralRules = true ∧
    M.groundsCivilLaw = true :=
  ⟨hbody.c1958_immutable, hbody.c1958_substantiallyValid,
   hbody.c1959_groundsRules, hbody.c1959_groundsCivil⟩

/--
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1980 span=0..110 register=R3_DEONTIC
Direct zero-bridge entailment `1962 -> 1980`: Old Law is first revealed stage, summed in Decalogue.
-/
theorem body_entails_inBrief1980
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.isFirstStageOfRevealedLaw = true ∧
    M.summedUpInDecalogue = true :=
  ⟨hbody.c1962_firstStage, hbody.c1962_decalogue⟩

/--
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1981 span=0..138 register=R1_ONTOLOGY
Bridge-parameterized entailment `1961,1962 -> 1981` using `IP-2203`.
-/
theorem body_entails_inBrief1981
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2203_MosaicRevelationHeartNeglectBridge
      (M.containsNaturallyAccessibleTruths = true)
      (M.inscribedWhatHeartsFailedToRead = true)
      M.revealedBecauseNeglectedInHeart1981) :
    M.containsNaturallyAccessibleTruths = true ∧
    M.inscribedWhatHeartsFailedToRead = true ∧
    M.revealedBecauseNeglectedInHeart1981 :=
  ⟨hbody.c1961_naturalTruths, hbody.c1962_unheededHeart,
   hip.rationalTruthsAndNeglectYieldCausalClaim hbody.c1961_naturalTruths hbody.c1962_unheededHeart⟩

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Bridge-parameterized pastoral entailment `1964 -> 1982` using `IP-2206`.
-/
theorem body_entails_inBrief1982
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2206_OldLawPedagogySummaryBridge
      M.pedagogy1964.preparesGospelLiberation
      M.pedagogy1964.suppliesTypesAndSymbols
      M.pedagogy1964.completedByWisdomAndProphets
      M.oldLawPreparesGospelSummary1982) :
    M.anchor1982.node.cccId = 1982 ∧
    M.pedagogy1964.anchor.node.cccId = 1964 ∧
    M.oldLawPreparesGospelSummary1982 := by
  have hp := hbody.pedagogy1964Canonical
  simp only [OldLawPedagogyAnchor.isCanonical, Bool.and_eq_true] at hp
  exact ⟨hbody.anchor1982Id, hbody.pedagogy1964Matches,
    hip.pedagogyAnchorSufficesForSummary hp.1.1.1.1.1.2 hp.1.1.1.1.2 hp.1.1.1.2⟩

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1983 span=0..215 register=R1_ONTOLOGY
Direct zero-bridge entailment `1965,1966 -> 1983`: Spirit-grace via faith, charity, Sermon, sacraments.
-/
theorem body_entails_inBrief1983
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    M.graceOfSpiritViaFaithInChrist = true ∧
    M.operatesThroughCharity = true ∧
    M.expressedInSermonOnMount = true ∧
    M.sacramentsCommunicateGrace = true :=
  ⟨hbody.c1966_spiritGrace, hbody.c1966_charity, hbody.c1965_sermon, hbody.c1966_sacraments⟩

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1984 span=0..214 register=R3_DEONTIC
Bridge-parameterized cross-register entailment `1967,1968 -> 1984` using `IP-2204`.
-/
theorem body_entails_inBrief1984
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2204_BeatitudesAndHeartFulfillmentBridge
      (M.beatitudesOrientPromisesToKingdom = true)
      (M.reformsHeartRootOfHumanActs = true)
      M.gospelFulfillsAndSurpassesOldLaw1984) :
    M.beatitudesOrientPromisesToKingdom = true ∧
    M.reformsHeartRootOfHumanActs = true ∧
    M.gospelFulfillsAndSurpassesOldLaw1984 :=
  ⟨hbody.c1967_beatitudes, hbody.c1968_reformsHeart,
   hip.promisesAndHeartReformFulfillOldLaw hbody.c1967_beatitudes hbody.c1968_reformsHeart⟩

/--
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1985 span=0..63 register=R1_ONTOLOGY
Direct zero-bridge entailment `1972 -> 1985`: threefold title of love, grace, and freedom.
-/
theorem body_entails_inBrief1985
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    .lawOfLove ∈ M.designations ∧
    .lawOfGrace ∈ M.designations ∧
    .lawOfFreedom ∈ M.designations :=
  hbody.c1972_designations

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Bridge-parameterized entailment `1973,1974 -> 1986` using `IP-2205` (*Lumen Gentium* 42 § 2).
-/
theorem body_entails_inBrief1986
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2205_LumenGentiumEcclesialHolinessBridge
      (M.includesEvangelicalCounsels = true)
      (M.counselsOfferDirecterVocationMeans = true)
      M.fostersHolinessOfChurch1986) :
    M.includesEvangelicalCounsels = true ∧
    M.counselsOfferDirecterVocationMeans = true ∧
    M.fostersHolinessOfChurch1986 :=
  ⟨hbody.c1973_includesCounsels, hbody.c1974_readierMeans,
   hip.counselsFosterEcclesialHoliness hbody.c1973_includesCounsels hbody.c1974_readierMeans⟩

/--
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Master Block `B57` entailment theorem establishing all `12` *In Brief* summaries
(`CCC 1975..1986`) from `CanonicalMoralLawBody` and `MoralLawInBriefPredicates`.
-/
theorem body_entails_moralLaw_inBrief
    (M : CanonicalMoralLawModel)
    (hbody : CanonicalMoralLawBody M)
    (hbr : MoralLawInBriefPredicates M) :
    (M.isPaternalPedagogy = true ∧ M.prescribesPathsToBeatitude = true ∧
      M.proscribesWaysOfEvil = true ∧ M.framedAccordingToScripture1975) ∧
    (M.reasonParticipatesInProvidence = true ∧ M.ruleOfConductForCommonGood = true ∧
      M.enactedByCompetentAuthority = true ∧ M.promulgatedByCommunityHead1976) ∧
    (M.christIsFullnessAndUnityOfLaw = true ∧ M.christAloneTeachesAndBestowsJustice = true) ∧
    (M.participatesInCreatorWisdomGoodness = true ∧
      M.expressesDignityAndGroundsRightsDuties = true ∧
      M.imagoDeiLinksParticipationToDignity1978) ∧
    (M.immutableAcrossHistory = true ∧ M.rulesRemainSubstantiallyValid = true ∧
      M.groundsMoralRules = true ∧ M.groundsCivilLaw = true) ∧
    (M.isFirstStageOfRevealedLaw = true ∧ M.summedUpInDecalogue = true) ∧
    (M.containsNaturallyAccessibleTruths = true ∧ M.inscribedWhatHeartsFailedToRead = true ∧
      M.revealedBecauseNeglectedInHeart1981) ∧
    (M.anchor1982.node.cccId = 1982 ∧ M.pedagogy1964.anchor.node.cccId = 1964 ∧
      M.oldLawPreparesGospelSummary1982) ∧
    (M.graceOfSpiritViaFaithInChrist = true ∧ M.operatesThroughCharity = true ∧
      M.expressedInSermonOnMount = true ∧ M.sacramentsCommunicateGrace = true) ∧
    (M.beatitudesOrientPromisesToKingdom = true ∧ M.reformsHeartRootOfHumanActs = true ∧
      M.gospelFulfillsAndSurpassesOldLaw1984) ∧
    (.lawOfLove ∈ M.designations ∧ .lawOfGrace ∈ M.designations ∧ .lawOfFreedom ∈ M.designations) ∧
    (M.includesEvangelicalCounsels = true ∧ M.counselsOfferDirecterVocationMeans = true ∧
      M.fostersHolinessOfChurch1986) :=
  ⟨ body_entails_inBrief1975 M hbody hbr.ip2200
  , body_entails_inBrief1976 M hbody hbr.ip2201
  , body_entails_inBrief1977 M hbody
  , body_entails_inBrief1978 M hbody hbr.ip2202
  , body_entails_inBrief1979 M hbody
  , body_entails_inBrief1980 M hbody
  , body_entails_inBrief1981 M hbody hbr.ip2203
  , body_entails_inBrief1982 M hbody hbr.ip2206
  , body_entails_inBrief1983 M hbody
  , body_entails_inBrief1984 M hbody hbr.ip2204
  , body_entails_inBrief1985 M hbody
  , body_entails_inBrief1986 M hbody hbr.ip2205 ⟩

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
Cross-cluster theorem applying `IP-2207`: any statute violating natural law is non-binding
under `Kernel.LawHierarchy` and its refusal act evaluates as `.morallyGood` under `Kernel.MoralAct`.
-/
theorem cross_cluster_civil_law_binding_bridge
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2207_CivilStatuteKernelBindingBridge M.Statute M.Act M.lawHierarchy
      M.consistentWithNatural M.morallyBinding M.refusalActOf M.toKernelAct)
    (s : M.Statute) (hunjust : M.consistentWithNatural s = false) :
    M.morallyBinding s = false ∧
    (M.toKernelAct (M.refusalActOf s)).evaluateObjective = .morallyGood := by
  have hnb := unjust_human_law_not_morally_binding M.lawHierarchy hbody.lawHierarchyCanonical
    (M.consistentWithNatural s) (M.morallyBinding s)
    (fun hm hrule => hip.bindingRespectsKernelRule s hrule hm) hunjust
  exact ⟨hnb, hip.unjustRefusalIsObjectivelyGood s hunjust⟩

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
Cross-cluster theorem applying `IP-2208`: receiving New Law grace yields sanctifying grace
and adopted filial status on the shared `Person` carrier.
-/
theorem cross_cluster_newlaw_grace_justification_bridge
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M)
    (hip : IP2208_NewLawGraceJustificationBridge M.Person M.justificationOrder
      M.receivesNewLawGrace M.personHasSanctifyingGrace M.personIsAdoptedChild)
    (p : M.Person) (hrec : M.receivesNewLawGrace p) :
    M.personHasSanctifyingGrace p ∧ M.personIsAdoptedChild p :=
  hip.newLawGraceImpliesSanctifyingGraceAndAdoption p hbody.justificationCanonical hrec

/-! ## Section 5: Lossless Dual-Blind Equivalence Projections (`BlindA` & `BlindB`) -/

/-- Converts `BlindA.CivilLawDerivationMode` to `BlindB.CivilLawDerivationMode`. -/
def mapDerivationModeToB :
    FormalCCC.BlindA.Pillar3.MoralLaw.CivilLawDerivationMode →
    FormalCCC.BlindB.Pillar3.MoralLaw.CivilLawDerivationMode
  | .conclusionByReflection => .conclusionFromPrinciples
  | .positiveJuridicalAddition => .positiveJuridicalAddition

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Lossless projection from `(M, CanonicalMoralLawBody M)` to `BlindA.MoralLawArticle`.
-/
def canonical_to_blindA
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) : TrackA :=
  { kernelHierarchy := M.lawHierarchy
    beatitudeRef := M.beatitudeTeleology
    virtueRef := M.virtueHabit
    foundations :=
      { calledToBeatitudeWoundedBySin := M.calledToBeatitudeWoundedBySin
        needsSalvationViaLawAndGraceInChrist := M.needsSalvationViaLawAndGraceInChrist
        isWorkOfDivineWisdom := M.isWorkOfDivineWisdom
        isPaternalPedagogy := M.isPaternalPedagogy
        prescribesPathsToBeatitude := M.prescribesPathsToBeatitude
        proscribesWaysOfEvil := M.proscribesWaysOfEvil
        firmPreceptsAndLovablePromises := M.firmPreceptsAndLovablePromises
        ruleOfConductForCommonGood := M.ruleOfConductForCommonGood
        enactedByCompetentAuthority := M.enactedByCompetentAuthority
        presupposesCreatedRationalOrder := M.presupposesCreatedRationalOrder
        rootedInEternalLawTruth := M.rootedInEternalLawTruth
        reasonParticipatesInProvidence := M.reasonParticipatesInProvidence
        uniqueRationalAnimalCapableOfLaw := M.uniqueRationalAnimalCapableOfLaw
        expressions := M.expressions
        expressionsCoverAllSix := hbody.c1952_expressionsComplete
        christIsFullnessAndUnityOfLaw := M.christIsFullnessAndUnityOfLaw
        christIsWayOfPerfection := M.christIsWayOfPerfection
        christAloneTeachesAndBestowsJustice := M.christAloneTeachesAndBestowsJustice }
    naturalLaw :=
      { participatesInCreatorWisdomGoodness := M.participatesInCreatorWisdomGoodness
        grantsMasteryAndSelfGovernance := M.grantsMasteryAndSelfGovernance
        discernsGoodEvilAndTruthLie := M.discernsGoodEvilAndTruthLie
        humanReasonInterpretsHigherReason := M.humanReasonInterpretsHigherReason
        hingesOnDesireForGodAndEqualOther := M.hingesOnDesireForGodAndEqualOther
        principalPreceptsInDecalogue := M.principalPreceptsInDecalogue
        belongsToHumanRationalNature := M.belongsToHumanRationalNature
        lightOfUnderstandingGivenAtCreation := M.lightOfUnderstandingGivenAtCreation
        universalAcrossAllPersons := M.universalAcrossAllPersons
        expressesDignityAndGroundsRightsDuties := M.expressesDignityAndGroundsRightsDuties
        cannotBeReplacedOrAbrogated := M.cannotBeReplacedOrAbrogated
        applicationVariesByContext := M.applicationVariesByContext
        retainsCommonBindingPrinciples := M.retainsCommonBindingPrinciples
        immutableAcrossHistory := M.immutableAcrossHistory
        rulesRemainSubstantiallyValid := M.rulesRemainSubstantiallyValid
        cannotBeEffacedFromHeart := M.cannotBeEffacedFromHeart
        groundsMoralRules := M.groundsMoralRules
        groundsHumanCommunity := M.groundsHumanCommunity
        groundsCivilLaw := M.groundsCivilLaw
        civilDerivationModes := M.civilDerivationModes
        civilModesCoverBoth := hbody.c1959_modesList
        notAlwaysPerceivedClearly := M.notAlwaysPerceivedClearly
        sinfulHumanNeedsGraceAndRevelation := M.sinfulHumanNeedsGraceAndRevelation
        preparesGroundForRevealedLaw := M.preparesGroundForRevealedLaw }
    oldLaw :=
      { godChoseIsraelPreparingChrist := M.godChoseIsraelPreparingChrist
        containsNaturallyAccessibleTruths := M.containsNaturallyAccessibleTruths
        authenticatedWithinSalvationCovenant := M.authenticatedWithinSalvationCovenant
        isFirstStageOfRevealedLaw := M.isFirstStageOfRevealedLaw
        summedUpInDecalogue := M.summedUpInDecalogue
        protectsLoveOfGodAndNeighbor := M.protectsLoveOfGodAndNeighbor
        inscribedWhatHeartsFailedToRead := M.inscribedWhatHeartsFailedToRead
        isHolySpiritualGoodYetImperfect := M.isHolySpiritualGoodYetImperfect
        showsDutyWithoutGivingSpiritGrace := M.showsDutyWithoutGivingSpiritGrace
        cannotRemoveSinRemainsBondage := M.cannotRemoveSinRemainsBondage
        disclosesConcupiscence := M.disclosesConcupiscence
        disposesTowardConversionAndFaith := M.disposesTowardConversionAndFaith
        enduringTeachingLikeGodsWord := M.enduringTeachingLikeGodsWord
        pedagogyAnchor := M.pedagogy1964
        anchorMatches1964 := hbody.pedagogy1964Matches }
    newLaw :=
      { isPerfectionOfDivineLawOnEarth := M.isPerfectionOfDivineLawOnEarth
        workOfChristAndHolySpirit := M.workOfChristAndHolySpirit
        expressedInSermonOnMount := M.expressedInSermonOnMount
        interiorLawWrittenOnHearts := M.interiorLawWrittenOnHearts
        graceOfSpiritViaFaithInChrist := M.graceOfSpiritViaFaithInChrist
        operatesThroughCharity := M.operatesThroughCharity
        sermonTeachesConduct := M.sermonTeachesConduct
        sacramentsCommunicateGrace := M.sacramentsCommunicateGrace
        beatitudesAnchor := M.liturgical1967
        anchorMatches1967 := hbody.liturgical1967Matches
        fulfillsAndSurpassesOldLaw := M.fulfillsAndSurpassesOldLaw
        beatitudesOrientPromisesToKingdom := M.beatitudesOrientPromisesToKingdom
        doesNotAbolishOldMoralPrecepts := M.doesNotAbolishOldMoralPrecepts
        reformsHeartRootOfHumanActs := M.reformsHeartRootOfHumanActs
        formsFaithHopeCharityAndVirtues := M.formsFaithHopeCharityAndVirtues
        callsToMercyAndEnemyForgiveness := M.callsToMercyAndEnemyForgiveness
        religiousActs := M.religiousActs
        religiousActsComplete := hbody.c1969_actsComplete
        directedToHiddenFatherNotDisplay := M.directedToHiddenFatherNotDisplay
        modelPrayerIsOurFather := M.modelPrayerIsOurFather
        requiresDecisiveTwoWaysChoice := M.requiresDecisiveTwoWaysChoice
        summedInGoldenRule := M.summedInGoldenRule
        containedInNewCommandmentOfLove := M.containedInNewCommandmentOfLove
        includesApostolicMoralCatechesis := M.includesApostolicMoralCatechesis
        virtuesFlowFromFaithAnimatedByCharity := M.virtuesFlowFromFaithAnimatedByCharity
        guidesConscienceInChristAndChurch := M.guidesConscienceInChristAndChurch
        designations := M.designations
        hasAllThreeDesignations := hbody.c1972_designations
        actsFromLoveNotServileFear := M.actsFromLoveNotServileFear
        freedFromOldRitualJuridicalObservances := M.freedFromOldRitualJuridicalObservances
        elevatesServantToFriendAndChild := M.elevatesServantToFriendAndChild
        includesEvangelicalCounsels := M.includesEvangelicalCounsels
        preceptRemovesIncompatibility := M.preceptRemovesIncompatibility
        counselRemovesGrowthHindrance := M.counselRemovesGrowthHindrance
        perfectionConsistsInCharityPrecepts := M.perfectionConsistsInCharityPrecepts
        counselsOfferDirecterVocationMeans := M.counselsOfferDirecterVocationMeans
        adaptedToDiversePersonsAndStrengths := M.adaptedToDiversePersonsAndStrengths
        charityOrdersAsQueenOfAllLaws := M.charityOrdersAsQueenOfAllLaws } }

/-- Confirms `canonical_to_blindA` satisfies `BlindA.MoralLawArticle.isCanonical = true`. -/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    (canonical_to_blindA M hbody).isCanonical = true := by
  simp only [canonical_to_blindA, MoralLawArticle.isCanonical,
    MoralLawFoundation.isCanonical, NaturalMoralLawSystem.isCanonical,
    OldLawSystem.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hbody.lawHierarchyCanonical, hbody.beatitudeCanonical⟩,
    hbody.virtueCanonical⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [hbody.c1949_called, hbody.c1949_needsSalvation, hbody.c1950_wisdom,
      hbody.c1950_pedagogy, hbody.c1950_beatitude, hbody.c1950_proscribesEvil,
      hbody.c1950_firmLovable, hbody.c1951_commonGood, hbody.c1951_authority,
      hbody.c1951_rationalOrder, hbody.c1951_eternalTruth, hbody.c1951_providence,
      hbody.c1951_rationalAnimal, hbody.c1953_christFullness, hbody.c1953_christWay,
      hbody.c1953_christJustice]
  · simp [hbody.c1954_participates, hbody.c1954_mastery, hbody.c1954_discerns,
      hbody.c1954_interprets, hbody.c1955_hinges, hbody.c1955_decalogue,
      hbody.c1955_rationalNature, hbody.c1955_creationLight, hbody.c1956_universal,
      hbody.c1956_dignityRights, hbody.c1956_nonAbrogable, hbody.c1957_varies,
      hbody.c1957_commonPrinciples, hbody.c1958_immutable, hbody.c1958_substantiallyValid,
      hbody.c1958_indelible, hbody.c1959_groundsRules, hbody.c1959_groundsCommunity,
      hbody.c1959_groundsCivil, hbody.c1960_notAlwaysClear, hbody.c1960_needsRevelation,
      hbody.c1960_preparesRevealed]
  · simp [hbody.c1961_israelChosen, hbody.c1961_naturalTruths, hbody.c1961_authenticated,
      hbody.c1962_firstStage, hbody.c1962_decalogue, hbody.c1962_protectsLove,
      hbody.c1962_unheededHeart, hbody.c1963_holyImperfect, hbody.c1963_noSpiritGrace,
      hbody.c1963_cannotRemoveSin, hbody.c1963_concupiscence, hbody.c1963_conversion,
      hbody.c1963_enduring, hbody.pedagogy1964Canonical]
  · simp [hbody.c1965_perfection, hbody.c1965_workChristSpirit, hbody.c1965_sermon,
      hbody.c1965_interior, hbody.c1966_spiritGrace, hbody.c1966_charity,
      hbody.c1966_sermonConduct, hbody.c1966_sacraments, hbody.liturgical1967Open,
      hbody.c1967_fulfills, hbody.c1967_beatitudes, hbody.c1968_noAbolish,
      hbody.c1968_reformsHeart, hbody.c1968_virtues, hbody.c1968_mercyEnemies,
      hbody.c1969_hiddenFather, hbody.c1969_ourFather, hbody.c1970_twoWays,
      hbody.c1970_goldenRule, hbody.c1970_newCommand, hbody.c1971_apostolic,
      hbody.c1971_virtuesFaith, hbody.c1971_conscienceChurch, hbody.c1972_loveNotFear,
      hbody.c1972_freedRitual, hbody.c1972_friendChild, hbody.c1973_includesCounsels,
      hbody.c1973_preceptIncompat, hbody.c1973_counselHindrance, hbody.c1974_charityPerfection,
      hbody.c1974_readierMeans, hbody.c1974_diversePersons, hbody.c1974_charityQueen]

/-- Derives the full `BlindA` `InBriefB57Summary` package directly via `canonical_to_blindA`. -/
def canonical_entails_blindA_inBrief
    (M : CanonicalMoralLawModel)
    (hbody : CanonicalMoralLawBody M)
    (hbr : MoralLawInBriefPredicates M) :
    FormalCCC.BlindA.Pillar3.MoralLaw.InBriefB57Summary
      (canonical_to_blindA M hbody)
      M.framedAccordingToScripture1975
      M.promulgatedByCommunityHead1976
      M.imagoDeiLinksParticipationToDignity1978
      M.fostersHolinessOfChurch1986 :=
  FormalCCC.BlindA.Pillar3.MoralLaw.inBrief_B57_all_entailed
    (canonical_to_blindA M hbody)
    (canonical_to_blindA_isCanonical M hbody)
    M.framedAccordingToScripture1975
    M.promulgatedByCommunityHead1976
    M.imagoDeiLinksParticipationToDignity1978
    M.fostersHolinessOfChurch1986
    (body_entails_inBrief1975 M hbody hbr.ip2200).2.2.2
    (body_entails_inBrief1976 M hbody hbr.ip2201).2.2.2
    (body_entails_inBrief1978 M hbody hbr.ip2202).2.2
    (body_entails_inBrief1986 M hbody hbr.ip2205).2.2

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Lossless projection from `(M, CanonicalMoralLawBody M)` to `BlindB.MoralLawDoctrine`.
-/
def canonical_to_blindB
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) : TrackB :=
  { kernelJustification := M.justificationOrder
    kernelPrecepts := M.moralPreceptPolarity
    opener :=
      { calledToBeatitude := M.calledToBeatitudeWoundedBySin
        woundedBySin := M.calledToBeatitudeWoundedBySin
        requiresDivineSalvation := M.needsSalvationViaLawAndGraceInChrist
        helpedInChristByGuidingLaw := M.needsSalvationViaLawAndGraceInChrist
        sustainedByGrace := M.needsSalvationViaLawAndGraceInChrist
        cooperation := M.cooperation }
    pedagogy :=
      { workOfDivineWisdom := M.isWorkOfDivineWisdom
        isFatherlyInstruction := M.isPaternalPedagogy
        prescribesPathsToBeatitude := M.prescribesPathsToBeatitude
        proscribesPathsOfEvil := M.proscribesWaysOfEvil
        firmInPrecepts := M.firmPreceptsAndLovablePromises
        lovableInPromises := M.firmPreceptsAndLovablePromises }
    ordinance :=
      { enactedByCompetentAuthority := M.enactedByCompetentAuthority
        directedToCommonGood := M.ruleOfConductForCommonGood
        presupposesRationalOrderOfCreation := M.presupposesCreatedRationalOrder
        ultimateTruthInEternalLaw := M.rootedInEternalLawTruth
        declaredByReasonAsProvidenceParticipation := M.reasonParticipatesInProvidence
        distinguishesRationalSubjectsFromAnimals := M.uniqueRationalAnimalCapableOfLaw
        governsByReasonAndFreedomInObedience := M.governsByReasonAndFreedomInObedience }
    expressions :=
      { includesExpression := fun
          | .eternal => M.includesExpression .eternal
          | .natural => M.includesExpression .natural
          | .oldRevealed => M.includesExpression .oldRevealed
          | .newGospel => M.includesExpression .newGospel
          | .civilPositive => M.includesExpression .civilPositive
          | .ecclesiasticalPositive => M.includesExpression .ecclesiasticalPositive
        interrelatedUnity := M.interrelatedUnity
        eternalLawIsUltimateSource := M.eternalLawIsUltimateSource
        revealedComprisesOldAndNew := M.revealedComprisesOldAndNew
        kernelHierarchy := M.lawHierarchy }
    christUnity :=
      { fullnessAndUnityInChrist := M.christIsFullnessAndUnityOfLaw
        christIsPersonalWayOfPerfection := M.christIsWayOfPerfection
        christIsEndOfLaw := M.christIsFullnessAndUnityOfLaw
        soleTeacherAndBestowerOfJustice := M.christAloneTeachesAndBestowsJustice
        justificationThroughFaithInChrist := M.justificationThroughFaithInChrist }
    natParticipation :=
      { participatesInCreatorWisdomAndGoodness := M.participatesInCreatorWisdomGoodness
        grantsMasteryAndSelfGovernance := M.grantsMasteryAndSelfGovernance
        discernsGoodFromEvilAndTruthFromLie := M.discernsGoodEvilAndTruthLie
        inscribedInEveryHumanSoul := M.inscribedInEveryHumanSoul
        hasBindingForceOfLaw := M.hasBindingForceOfLaw
        interpretsHigherDivineReason := M.humanReasonInterpretsHigherReason
        forceRequiresHigherReason := hbody.c1954_forceRequiresReason }
    natFirstPrecepts :=
      { showsWayToGoodAndFinalEnd := M.showsWayToGoodAndFinalEnd
        statesFirstEssentialPrecepts := M.principalPreceptsInDecalogue
        hingesOnDesireAndSubmissionToGod := M.hingesOnDesireForGodAndEqualOther
        hingesOnEqualityOfNeighbor := M.hingesOnDesireForGodAndEqualOther
        principalPreceptsInDecalogue := M.principalPreceptsInDecalogue
        natureReference := M.natureReference
        natureIsRationalHuman := hbody.c1955_natureIsRational
        lightPlacedByGodAtCreation := M.lightOfUnderstandingGivenAtCreation }
    natUniversality :=
      { presentInEveryHeart := M.universalAcrossAllPersons
        establishedByReason := M.establishedByReason
        preceptsUniversalOverAllPersons := M.universalAcrossAllPersons
        expressesPersonDignity := M.expressesDignityAndGroundsRightsDuties
        determinesFundamentalRightsAndDuties := M.expressesDignityAndGroundsRightsDuties
        contraryStatuteForbidden := M.contraryStatuteForbidden
        cannotBeAbrogated := M.cannotBeReplacedOrAbrogated }
    natApplication :=
      { applicationVariesByContext := M.applicationVariesByContext
        considersPlaceTimeCircumstances := M.considersPlaceTimeCircumstances
        remainsCommonBindingRuleAcrossCultures := M.retainsCommonBindingPrinciples
        imposesCommonPrinciplesBeyondDifferences := M.retainsCommonBindingPrinciples }
    natImmutability :=
      { immutableAcrossHistory := M.immutableAcrossHistory
        subsistsUnderCustomFlux := M.subsistsUnderCustomFlux
        rulesRemainSubstantiallyValid := M.rulesRemainSubstantiallyValid
        cannotBeDestroyedFromHeart := M.cannotBeEffacedFromHeart
        reemergesEvenAfterRejection := M.reemergesEvenAfterRejection }
    natSocialFoundation :=
      { Statute := M.Statute
        justCivilSample := M.justCivilSample
        unjustCivilSample := M.unjustCivilSample
        distinctCivilSamples := hbody.distinctCivilSamples
        derivationOf := fun s => mapDerivationModeToB (M.derivationOf s)
        consistentWithNatural := M.consistentWithNatural
        morallyBinding := M.morallyBinding
        groundsPersonalMoralRules := M.groundsMoralRules
        groundsHumanCommunity := M.groundsHumanCommunity
        groundsCivilLaw := M.groundsCivilLaw
        supportsDerivationMode := fun
          | .conclusionFromPrinciples => M.supportsDerivationMode .conclusionByReflection
          | .positiveJuridicalAddition => M.supportsDerivationMode .positiveJuridicalAddition
        justSampleConsistent := hbody.c1959_justConsistent
        justSampleBinding := hbody.c1959_justBinding
        unjustSampleViolatesNatural := hbody.c1959_unjustViolates
        bindingImpliesConsistent := hbody.c1959_bindingImpliesConsistent }
    natEpistemic :=
      { perceivedClearlyByAllWithoutAid := !M.notAlwaysPerceivedClearly
        sinfulHumanityNeedsGraceAndRevelation := M.sinfulHumanNeedsGraceAndRevelation
        enablesFacilityCertaintyNoError := M.enablesFacilityCertaintyNoError
        preparesFoundationForRevealedLawAndGrace := M.preparesGroundForRevealedLaw }
    oldOrigin :=
      { israelChosenForLawRevelation := M.godChoseIsraelPreparingChrist
        preparesComingOfChrist := M.godChoseIsraelPreparingChrist
        containsNaturallyAccessibleTruths := M.containsNaturallyAccessibleTruths
        authenticatedWithinSalvationCovenant := M.authenticatedWithinSalvationCovenant }
    decalogue :=
      { isFirstStageOfRevealedLaw := M.isFirstStageOfRevealedLaw
        summedUpInTenCommandments := M.summedUpInDecalogue
        groundsImagoDeiVocation := M.groundsImagoDeiVocation
        prohibitsOppositionToGodNeighborLove := M.protectsLoveOfGodAndNeighbor
        prescribesEssentialsOfLove := M.protectsLoveOfGodAndNeighbor
        offersLightAndProtectionToConscience := M.offersLightAndProtectionToConscience
        writtenBecauseUnheededInHeart := M.inscribedWhatHeartsFailedToRead }
    oldLimit :=
      { rolePresent := M.oldLawRolePresent
        holySpiritualAndGood := M.isHolySpiritualGoodYetImperfect
        remainsImperfect := M.isHolySpiritualGoodYetImperfect
        givesSpiritGraceToFulfill := !M.showsDutyWithoutGivingSpiritGrace
        removesSinByItself := !M.cannotRemoveSinRemainsBondage
        disclosesConcupiscence := M.disclosesConcupiscence
        preparesConversionAndFaith := M.disposesTowardConversionAndFaith
        enduringTeaching := M.enduringTeachingLikeGodsWord }
    newInterior :=
      { perfectsNaturalAndRevealedLawOnEarth := M.isPerfectionOfDivineLawOnEarth
        workOfChrist := M.workOfChristAndHolySpirit
        expressedInSermonOnMount := M.expressedInSermonOnMount
        workOfHolySpirit := M.workOfChristAndHolySpirit
        interiorLawOfCharityInHeart := M.interiorLawWrittenOnHearts }
    newGrace :=
      { isGraceOfHolySpirit := M.graceOfSpiritViaFaithInChrist
        receivedByFaithInChrist := M.graceOfSpiritViaFaithInChrist
        operatesThroughCharity := M.operatesThroughCharity
        teachesViaSermonOnMount := M.sermonTeachesConduct
        communicatesGraceViaSacraments := M.sacramentsCommunicateGrace
        life := M.life }
    sermonFulfillment :=
      { abolishesOldMoralPrecepts := !M.doesNotAbolishOldMoralPrecepts
        fulfillsAndReleasesHiddenPotential := M.fulfillsAndSurpassesOldLaw
        revealsDivineAndHumanTruth := M.revealsDivineAndHumanTruth
        reformsHeartRootOfHumanActs := M.reformsHeartRootOfHumanActs
        formsFaithHopeCharityAndVirtues := M.formsFaithHopeCharityAndVirtues
        imitatesHeavenlyFatherPerfection := M.imitatesHeavenlyFatherPerfection
        enjoinsEnemyForgivenessAndPrayer := M.callsToMercyAndEnemyForgiveness }
    religiousActs :=
      { practicesAct := M.practicesAct
        intendedAudience := M.intendedAudience
        directedToSecretFather := hbody.c1969_audience
        lordsPrayerIsItsPrayer := M.modelPrayerIsOurFather }
    choiceAndRule :=
      { demandsChoiceBetweenTwoWays := M.requiresDecisiveTwoWaysChoice
        chosenWay := M.chosenWay
        choosesLifeWay := hbody.c1970_chosenLife
        requiresPracticingLordsWords := M.requiresPracticingLordsWords
        summedUpInGoldenRule := M.summedInGoldenRule
        containedInNewCommandmentOfLove := M.containedInNewCommandmentOfLove }
    apostolicCatechesis :=
      { supplementsSermonWithApostolicAuthority := M.includesApostolicMoralCatechesis
        themeIncluded := M.apostolicThemeIncluded
        anchorsConscienceCasesInChristAndChurch := M.guidesConscienceInChristAndChurch }
    threeTitles :=
      { hasTitle := M.hasTitle
        actsFromInfusedLoveNotFear := M.actsFromLoveNotServileFear
        confersStrengthByFaithAndSacraments := M.confersStrengthByFaithAndSacraments
        freesFromOldRitualObservances := M.freedFromOldRitualJuridicalObservances
        inclinesSpontaneouslyViaCharity := M.inclinesSpontaneouslyViaCharity
        priorStatus := M.priorStatus
        elevatedStatus := M.elevatedStatus
        distinctStatuses := hbody.distinctStatuses
        elevatedIsSonAndHeir := hbody.c1972_elevatedStatus }
    preceptCounsel :=
      { includesEvangelicalCounsels := M.includesEvangelicalCounsels
        preceptAim := M.preceptAim
        counselAim := M.counselAim
        preceptAimCorrect := hbody.c1973_preceptAim
        counselAimCorrect := hbody.c1973_counselAim
        distinguishedByRelationToCharity := M.preceptRemovesIncompatibility && M.counselRemovesGrowthHindrance }
    counselsVocation :=
      { manifestsFullnessAndVitalityOfCharity := M.perfectionConsistsInCharityPrecepts
        perfectionConsistsInLovePrecepts := M.perfectionConsistsInCharityPrecepts
        counselsAreReadierMeans := M.counselsOfferDirecterVocationMeans
        everyPersonRequiredToKeepAllCounsels := M.everyPersonRequiredToKeepAllCounsels
        adaptedToPersonalVocationAndStrength := M.adaptedToDiversePersonsAndStrengths
        charityOrdersRankTimeAndValue := M.charityOrdersAsQueenOfAllLaws } }

/-- Confirms `canonical_to_blindB` satisfies `BlindB.MoralLawDoctrine.isCanonical = true`. -/
theorem canonical_to_blindB_isCanonical
    (M : CanonicalMoralLawModel) (hbody : CanonicalMoralLawBody M) :
    (canonical_to_blindB M hbody).isCanonical = true := by
  have he := hbody.c1952_allExpressions
  simp only [allLawExpressions, List.all_cons, List.all_nil, Bool.and_eq_true] at he
  have hunjust := (unjust_civil_statute_not_binding M hbody).1
  have h1963 := hbody.c1963_allRoles
  have h1969 := hbody.c1969_allActs
  have h1971 := hbody.c1971_allThemes
  have h1972 := hbody.c1972_allTitles
  rw [List.all_eq_true] at h1963 h1969 h1971 h1972
  simp [canonical_to_blindB,
    FormalCCC.BlindB.Pillar3.MoralLaw.MoralLawDoctrine.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.ChapterOpeningNeed.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.DivinePedagogyLaw.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.LawOrdinanceSpec.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.LawExpressionSystem.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.ChristologicalLawUnity.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawParticipation.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawFirstPrecepts.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawUniversality.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawApplication.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawImmutability.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawSocialFoundation.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NaturalLawEpistemicCondition.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.OldLawCovenantOrigin.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.DecalogueOldLawSummary.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.OldLawPedagogicalLimit.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NewLawInteriorNature.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NewLawGraceDefinition.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.SermonFulfillmentSpec.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NewLawReligiousPractice.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.GospelChoiceAndRule.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.ApostolicCatechesisSpec.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.NewLawThreefoldTitles.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.PreceptCounselDistinction.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.EvangelicalCounselsVocation.isCanonical,
    FormalCCC.BlindB.Pillar3.MoralLaw.allLawExpressions,
    hbody.justificationCanonical, hbody.preceptPolarityCanonical,
    hbody.lawHierarchyCanonical, hbody.cooperationMerit, hbody.lifeActive,
    hbody.c1949_called, hbody.c1949_needsSalvation, hbody.c1950_wisdom,
    hbody.c1950_pedagogy, hbody.c1950_beatitude, hbody.c1950_proscribesEvil,
    hbody.c1950_firmLovable, hbody.c1951_authority, hbody.c1951_commonGood,
    hbody.c1951_rationalOrder, hbody.c1951_eternalTruth, hbody.c1951_providence,
    hbody.c1951_rationalAnimal, hbody.c1951_reasonFreedom,
    he, hbody.c1952_interrelated, hbody.c1952_eternalSource, hbody.c1952_revealedPair,
    hbody.c1953_christFullness, hbody.c1953_christWay, hbody.c1953_christJustice,
    hbody.c1953_justificationFaith, hbody.c1954_participates, hbody.c1954_mastery,
    hbody.c1954_discerns, hbody.c1954_inscribed, hbody.c1954_force, hbody.c1954_interprets,
    hbody.c1955_showsWay, hbody.c1955_decalogue, hbody.c1955_hinges,
    hbody.c1955_natureIsRational, hbody.c1955_creationLight,
    hbody.c1956_universal, hbody.c1956_establishedReason, hbody.c1956_dignityRights,
    hbody.c1956_contraryForbidden, hbody.c1956_nonAbrogable,
    hbody.c1957_varies, hbody.c1957_contextFactors, hbody.c1957_commonPrinciples,
    hbody.c1958_immutable, hbody.c1958_customFlux, hbody.c1958_substantiallyValid,
    hbody.c1958_indelible, hbody.c1958_reemerges,
    hbody.c1959_groundsRules, hbody.c1959_groundsCommunity, hbody.c1959_groundsCivil,
    hbody.c1959_modesPred, hbody.c1959_justConsistent, hbody.c1959_justBinding,
    hunjust,
    hbody.c1960_notAlwaysClear, hbody.c1960_needsRevelation,
    hbody.c1960_facilityCertainty, hbody.c1960_preparesRevealed,
    hbody.c1961_israelChosen, hbody.c1961_naturalTruths, hbody.c1961_authenticated,
    hbody.c1962_firstStage, hbody.c1962_decalogue, hbody.c1962_imagoVocation,
    hbody.c1962_protectsLove, hbody.c1962_lightConscience, hbody.c1962_unheededHeart,
    hbody.c1963_holyImperfect, hbody.c1963_noSpiritGrace,
    hbody.c1963_cannotRemoveSin, hbody.c1963_concupiscence, hbody.c1963_conversion,
    hbody.c1963_enduring,
    hbody.c1965_perfection, hbody.c1965_workChristSpirit, hbody.c1965_sermon,
    hbody.c1965_interior, hbody.c1966_spiritGrace, hbody.c1966_charity,
    hbody.c1966_sermonConduct, hbody.c1966_sacraments,
    hbody.c1968_noAbolish, hbody.c1967_fulfills, hbody.c1968_revealsTruth,
    hbody.c1968_reformsHeart, hbody.c1968_virtues, hbody.c1968_imitatesFather,
    hbody.c1968_mercyEnemies,
    hbody.c1969_audience, hbody.c1969_ourFather,
    hbody.c1970_twoWays, hbody.c1970_chosenLife, hbody.c1970_practiceWords,
    hbody.c1970_goldenRule, hbody.c1970_newCommand,
    hbody.c1971_apostolic, hbody.c1971_conscienceChurch,
    hbody.c1972_loveNotFear, hbody.c1972_strengthSacraments,
    hbody.c1972_freedRitual, hbody.c1972_spontaneousCharity, hbody.c1972_elevatedStatus,
    hbody.c1973_includesCounsels, hbody.c1973_preceptAim, hbody.c1973_counselAim,
    hbody.c1973_preceptIncompat, hbody.c1973_counselHindrance,
    hbody.c1974_charityPerfection, hbody.c1974_readierMeans,
    hbody.c1974_notAllRequired, hbody.c1974_diversePersons, hbody.c1974_charityQueen]
  exact ⟨⟨⟨⟨⟨⟨by decide, h1963⟩, ⟨h1969, by decide⟩⟩, by decide⟩, h1971⟩, ⟨h1972, by decide⟩⟩,
    ⟨by decide, by decide⟩⟩

/-- Derives the complete `BlindB` `B57` entailment package via `canonical_to_blindB`. -/
theorem canonical_to_blindB_inBrief_sound
    (M : CanonicalMoralLawModel)
    (hbody : CanonicalMoralLawBody M)
    (bp : FormalCCC.BlindB.Pillar3.MoralLaw.B57BridgePack) :
    let mB := canonical_to_blindB M hbody
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1975 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1976 mB bp.b1976 ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1977 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1978 mB bp.b1978 ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1979 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1980 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1981 mB bp.b1981 ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1982
      FormalCCC.BlindB.Pillar3.MoralLaw.oldLawPreparation1982 ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1983 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1984 mB bp.b1984 ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1985 mB ∧
    FormalCCC.BlindB.Pillar3.MoralLaw.InBrief1986 mB bp.b1986 :=
  FormalCCC.BlindB.Pillar3.MoralLaw.inBrief_B57_complete_entailment
    (canonical_to_blindB M hbody) bp (canonical_to_blindB_isCanonical M hbody)

end FormalCCC.Adjudicated.Pillar3.MoralLaw
