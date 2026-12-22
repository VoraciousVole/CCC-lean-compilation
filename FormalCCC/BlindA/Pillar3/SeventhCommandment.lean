import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3 Cluster
`P3_23_SeventhCommandment` (`CCC 2401..2463`, Part Three, Section Two,
Chapter 2, Article 7: The Seventh Commandment):
- Universal destination of earthly goods and subordination of private ownership (`2401..2406`)
- Respect for persons and property: theft, urgent necessity, fraud, contracts,
  justice triad, restitution, gambling, and prohibition of enslavement (`2407..2414`)
- Integrity of creation, non-absolute dominion, and animal stewardship (`2415..2418`, incl. `R4` `2416`)
- Church social doctrine and critique of profit-idolatry, collectivism, and
  unregulated market individualism (`2419..2426`)
- Human work, initiative, social partners, state role, enterprise duty, access to work,
  just wage, strikes, and restored `CCC 2436` on social security & unemployment (`2427..2436`)
- International justice, global solidarity, reform, integral development, and lay vocation (`2437..2442`)
- Love for the poor, debt of justice, works of mercy, original-sin frailty (`R1` `2448`),
  and biblical juridical protections (`2443..2449`)
- *In Brief* block `B67` (`2450..2463`, incl. `R4` `2463`) with explicit bridge premises

Epistemically isolated Track A formalization grounded solely in
`FormalCCC.Kernel.{Core,Ontology,CreedExt,Deontic,MoralLawExt,Pastoral}` and
`FormalCCC.Structure.{Pillar3,InBriefMap}`.
-/

namespace FormalCCC.BlindA.Pillar3.SeventhCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural Nodes, Block Checks, and Pastoral Anchors (`CCC 2401..2463`) -/

/-- @provenance ccc_id=2401 span=0..456 register=R3_DEONTIC -/
def node2401 : ParagraphNode := p3Chunk14[10]'(by decide)
/-- @provenance ccc_id=2402 span=0..608 register=R3_DEONTIC -/
def node2402 : ParagraphNode := p3Chunk14[11]'(by decide)
/-- @provenance ccc_id=2403 span=0..309 register=R3_DEONTIC -/
def node2403 : ParagraphNode := p3Chunk14[12]'(by decide)
/-- @provenance ccc_id=2404 span=0..379 register=R3_DEONTIC -/
def node2404 : ParagraphNode := p3Chunk14[13]'(by decide)
/-- @provenance ccc_id=2405 span=0..330 register=R3_DEONTIC -/
def node2405 : ParagraphNode := p3Chunk14[14]'(by decide)
/-- @provenance ccc_id=2406 span=0..137 register=R3_DEONTIC -/
def node2406 : ParagraphNode := p3Chunk14[15]'(by decide)
/-- @provenance ccc_id=2407 span=0..476 register=R3_DEONTIC -/
def node2407 : ParagraphNode := p3Chunk14[16]'(by decide)
/-- @provenance ccc_id=2408 span=0..437 register=R3_DEONTIC -/
def node2408 : ParagraphNode := p3Chunk14[17]'(by decide)
/-- @provenance ccc_id=2409 span=0..887 register=R3_DEONTIC -/
def node2409 : ParagraphNode := p3Chunk14[18]'(by decide)
/-- @provenance ccc_id=2410 span=0..368 register=R3_DEONTIC -/
def node2410 : ParagraphNode := p3Chunk14[19]'(by decide)
/-- @provenance ccc_id=2411 span=0..627 register=R3_DEONTIC -/
def node2411 : ParagraphNode := p3Chunk14[20]'(by decide)
/-- @provenance ccc_id=2412 span=0..818 register=R3_DEONTIC -/
def node2412 : ParagraphNode := p3Chunk14[21]'(by decide)
/-- @provenance ccc_id=2413 span=0..442 register=R3_DEONTIC -/
def node2413 : ParagraphNode := p3Chunk14[22]'(by decide)
/-- @provenance ccc_id=2414 span=0..593 register=R3_DEONTIC -/
def node2414 : ParagraphNode := p3Chunk14[23]'(by decide)
/-- @provenance ccc_id=2415 span=0..572 register=R3_DEONTIC -/
def node2415 : ParagraphNode := p3Chunk14[24]'(by decide)
/-- @provenance ccc_id=2416 span=0..274 register=R4_PASTORAL -/
def node2416 : ParagraphNode := p3Chunk14[25]'(by decide)
/-- @provenance ccc_id=2417 span=0..381 register=R3_DEONTIC -/
def node2417 : ParagraphNode := p3Chunk14[26]'(by decide)
/-- @provenance ccc_id=2418 span=0..271 register=R3_DEONTIC -/
def node2418 : ParagraphNode := p3Chunk14[27]'(by decide)
/-- @provenance ccc_id=2419 span=0..416 register=R3_DEONTIC -/
def node2419 : ParagraphNode := p3Chunk14[28]'(by decide)
/-- @provenance ccc_id=2420 span=0..476 register=R3_DEONTIC -/
def node2420 : ParagraphNode := p3Chunk14[29]'(by decide)
/-- @provenance ccc_id=2421 span=0..502 register=R3_DEONTIC -/
def node2421 : ParagraphNode := p3Chunk14[30]'(by decide)
/-- @provenance ccc_id=2422 span=0..363 register=R3_DEONTIC -/
def node2422 : ParagraphNode := p3Chunk14[31]'(by decide)
/-- @provenance ccc_id=2423 span=0..276 register=R3_DEONTIC -/
def node2423 : ParagraphNode := p3Chunk14[32]'(by decide)
/-- @provenance ccc_id=2424 span=0..598 register=R3_DEONTIC -/
def node2424 : ParagraphNode := p3Chunk14[33]'(by decide)
/-- @provenance ccc_id=2425 span=0..679 register=R3_DEONTIC -/
def node2425 : ParagraphNode := p3Chunk14[34]'(by decide)
/-- @provenance ccc_id=2426 span=0..508 register=R3_DEONTIC -/
def node2426 : ParagraphNode := p3Chunk14[35]'(by decide)
/-- @provenance ccc_id=2427 span=0..743 register=R3_DEONTIC -/
def node2427 : ParagraphNode := p3Chunk14[36]'(by decide)
/-- @provenance ccc_id=2428 span=0..349 register=R3_DEONTIC -/
def node2428 : ParagraphNode := p3Chunk14[37]'(by decide)
/-- @provenance ccc_id=2429 span=0..297 register=R3_DEONTIC -/
def node2429 : ParagraphNode := p3Chunk14[38]'(by decide)
/-- @provenance ccc_id=2430 span=0..411 register=R3_DEONTIC -/
def node2430 : ParagraphNode := p3Chunk14[39]'(by decide)
/-- @provenance ccc_id=2431 span=0..797 register=R3_DEONTIC -/
def node2431 : ParagraphNode := p3Chunk14[40]'(by decide)
/-- @provenance ccc_id=2432 span=0..359 register=R3_DEONTIC -/
def node2432 : ParagraphNode := p3Chunk14[41]'(by decide)
/-- @provenance ccc_id=2433 span=0..248 register=R3_DEONTIC -/
def node2433 : ParagraphNode := p3Chunk14[42]'(by decide)
/-- @provenance ccc_id=2434 span=0..586 register=R3_DEONTIC -/
def node2434 : ParagraphNode := p3Chunk14[43]'(by decide)
/-- @provenance ccc_id=2435 span=0..318 register=R3_DEONTIC -/
def node2435 : ParagraphNode := p3Chunk14[44]'(by decide)
/--
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Restored Editio Typica sentence 1 on social security obligations plus dignity impact
of unemployment (`T1-F11-03`).
-/
def node2436 : ParagraphNode := p3Chunk14[45]'(by decide)
/-- @provenance ccc_id=2437 span=0..260 register=R3_DEONTIC -/
def node2437 : ParagraphNode := p3Chunk14[46]'(by decide)
/-- @provenance ccc_id=2438 span=0..666 register=R3_DEONTIC -/
def node2438 : ParagraphNode := p3Chunk14[47]'(by decide)
/-- @provenance ccc_id=2439 span=0..371 register=R3_DEONTIC -/
def node2439 : ParagraphNode := p3Chunk14[48]'(by decide)
/-- @provenance ccc_id=2440 span=0..673 register=R3_DEONTIC -/
def node2440 : ParagraphNode := p3Chunk14[49]'(by decide)
/-- @provenance ccc_id=2441 span=0..355 register=R3_DEONTIC -/
def node2441 : ParagraphNode := p3Chunk15[0]'(by decide)
/-- @provenance ccc_id=2442 span=0..587 register=R3_DEONTIC -/
def node2442 : ParagraphNode := p3Chunk15[1]'(by decide)
/-- @provenance ccc_id=2443 span=0..398 register=R3_DEONTIC -/
def node2443 : ParagraphNode := p3Chunk15[2]'(by decide)
/-- @provenance ccc_id=2444 span=0..402 register=R3_DEONTIC -/
def node2444 : ParagraphNode := p3Chunk15[3]'(by decide)
/-- @provenance ccc_id=2445 span=0..738 register=R3_DEONTIC -/
def node2445 : ParagraphNode := p3Chunk15[4]'(by decide)
/-- @provenance ccc_id=2446 span=0..478 register=R3_DEONTIC -/
def node2446 : ParagraphNode := p3Chunk15[5]'(by decide)
/-- @provenance ccc_id=2447 span=0..945 register=R3_DEONTIC -/
def node2447 : ParagraphNode := p3Chunk15[6]'(by decide)
/-- @provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY -/
def node2448 : ParagraphNode := p3Chunk15[7]'(by decide)
/-- @provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC -/
def node2449 : ParagraphNode := p3Chunk15[8]'(by decide)
/-- @provenance ccc_id=2450 span=0..141 register=R3_DEONTIC -/
def node2450 : ParagraphNode := p3Chunk15[9]'(by decide)
/-- @provenance ccc_id=2451 span=0..137 register=R3_DEONTIC -/
def node2451 : ParagraphNode := p3Chunk15[10]'(by decide)
/-- @provenance ccc_id=2452 span=0..144 register=R3_DEONTIC -/
def node2452 : ParagraphNode := p3Chunk15[11]'(by decide)
/-- @provenance ccc_id=2453 span=0..123 register=R3_DEONTIC -/
def node2453 : ParagraphNode := p3Chunk15[12]'(by decide)
/-- @provenance ccc_id=2454 span=0..207 register=R3_DEONTIC -/
def node2454 : ParagraphNode := p3Chunk15[13]'(by decide)
/-- @provenance ccc_id=2455 span=0..177 register=R3_DEONTIC -/
def node2455 : ParagraphNode := p3Chunk15[14]'(by decide)
/-- @provenance ccc_id=2456 span=0..201 register=R3_DEONTIC -/
def node2456 : ParagraphNode := p3Chunk15[15]'(by decide)
/-- @provenance ccc_id=2457 span=0..135 register=R3_DEONTIC -/
def node2457 : ParagraphNode := p3Chunk15[16]'(by decide)
/-- @provenance ccc_id=2458 span=0..264 register=R3_DEONTIC -/
def node2458 : ParagraphNode := p3Chunk15[17]'(by decide)
/-- @provenance ccc_id=2459 span=0..247 register=R3_DEONTIC -/
def node2459 : ParagraphNode := p3Chunk15[18]'(by decide)
/-- @provenance ccc_id=2460 span=0..186 register=R3_DEONTIC -/
def node2460 : ParagraphNode := p3Chunk15[19]'(by decide)
/-- @provenance ccc_id=2461 span=0..158 register=R3_DEONTIC -/
def node2461 : ParagraphNode := p3Chunk15[20]'(by decide)
/-- @provenance ccc_id=2462 span=0..104 register=R3_DEONTIC -/
def node2462 : ParagraphNode := p3Chunk15[21]'(by decide)
/-- @provenance ccc_id=2463 span=0..274 register=R4_PASTORAL -/
def node2463 : ParagraphNode := p3Chunk15[22]'(by decide)

/-- Ordered list of all 63 structural nodes in `P3_23_SeventhCommandment`. -/
def clusterNodes : List ParagraphNode :=
  [ node2401, node2402, node2403, node2404, node2405, node2406, node2407, node2408, node2409, node2410,
    node2411, node2412, node2413, node2414, node2415, node2416, node2417, node2418, node2419, node2420,
    node2421, node2422, node2423, node2424, node2425, node2426, node2427, node2428, node2429, node2430,
    node2431, node2432, node2433, node2434, node2435, node2436, node2437, node2438, node2439, node2440,
    node2441, node2442, node2443, node2444, node2445, node2446, node2447, node2448, node2449, node2450,
    node2451, node2452, node2453, node2454, node2455, node2456, node2457, node2458, node2459, node2460,
    node2461, node2462, node2463 ]

theorem clusterNodes_len : clusterNodes.length = 63 := rfl
theorem clusterNodes_consecutive : isConsecutiveFrom 2401 clusterNodes = true := rfl
theorem clusterNodes_valid : clusterNodes.all nodeValid = true := rfl

theorem clusterNodes_register_counts :
    clusterNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 1 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 60 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem inBriefBlock_67_structure :
    inBriefBlock_67.blockId = "B67" ∧
    inBriefBlock_67.pillar = 3 ∧
    inBriefBlock_67.inBriefIds.length = 14 ∧
    inBriefBlock_67.bodyIds.length = 49 ∧
    inBriefBlock_67.inBriefIds.length + inBriefBlock_67.bodyIds.length = 63 ∧
    blockValid inBriefBlock_67 = true ∧
    inBriefBlock_67.isCrossArticle = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, inBriefBlock_67_valid, rfl⟩

theorem key_marginCrossRefs_verified :
    node2401.marginCrossRefs = [1807, 952] ∧
    node2402.marginCrossRefs = [1939, 226] ∧
    node2412.marginCrossRefs = [1459, 2487] ∧
    node2415.marginCrossRefs = [226, 358, 373, 378] ∧
    node2416.marginCrossRefs = [344] ∧
    node2418.marginCrossRefs = [2446] ∧
    node2420.marginCrossRefs = [2032, 2246] ∧
    node2425.marginCrossRefs = [1886, 676] ∧
    node2431.marginCrossRefs = [1883, 1908] ∧
    node2436.marginCrossRefs = [] ∧
    node2442.marginCrossRefs = [899] ∧
    node2443.marginCrossRefs = [2544, 2545, 2546, 2547, 525, 544, 786, 853] ∧
    node2448.marginCrossRefs = [1586, 386] ∧
    node2449.marginCrossRefs = [1397, 786] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem restored_edition_notes_present :
    node2425.editionNote.isSome = true ∧
    node2436.editionNote.isSome = true ∧
    node2436.charLength = 269 :=
  ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=2416 span=0..274 register=R4_PASTORAL
Non-vacuous structural anchor for `CCC 2416` (providential care and kindness toward animals).
-/
def animalProvidentialCareAnchor2416 : PastoralAnchor :=
  { node := node2416
    span := { cccId := 2416, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Non-vacuous structural anchor for `CCC 2463` (*In Brief* Lazarus and Mt 25:45 recognition).
-/
def lazarusPoorRecognitionAnchor2463 : PastoralAnchor :=
  { node := node2463
    span := { cccId := 2463, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

theorem pastoral_anchors_2416_2463_verified :
    animalProvidentialCareAnchor2416.node.cccId = 2416 ∧
    animalProvidentialCareAnchor2416.span.spanEnd = 274 ∧
    animalProvidentialCareAnchor2416.node.footnotes.length = 3 ∧
    lazarusPoorRecognitionAnchor2463.node.cccId = 2463 ∧
    lazarusPoorRecognitionAnchor2463.span.spanEnd = 274 ∧
    lazarusPoorRecognitionAnchor2463.node.footnotes.length = 2 ∧
    lazarusPoorRecognitionAnchor2463.node.isInBrief = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Domain Taxonomies for `CCC 2401..2463` -/

/-- Categories of goods governing stewardship duties (`CCC 2405`). -/
inductive PropertyGoodKind where
  | productiveMaterial
  | productiveImmaterial
  | consumptionOrUse
  deriving DecidableEq, Repr, BEq

/-- Forms of unjust taking, fraud, or property harm (`CCC 2409`). -/
inductive UnjustPropertyOffense where
  | retainedLoanOrLostItem
  | commercialFraud
  | unjustWagePayment
  | hardshipPriceGouging
  | artificialPriceManipulation
  | decisionCorruption
  | enterpriseAssetMisuse
  | poorlyExecutedWork
  | taxEvasion
  | documentForgery
  | excessiveWaste
  | willfulPropertyDamage
  deriving DecidableEq, Repr, BEq

/-- Classical triad of justice (`CCC 2411`). -/
inductive JusticeFormKind where
  | commutative
  | legal
  | distributive
  deriving DecidableEq, Repr, BEq

/-- Parties obliged to make proportional restitution (`CCC 2412`). -/
inductive RestitutionActorKind where
  | directTaker
  | orderer
  | accomplice
  | knowingReceiver
  | knowingBeneficiary
  deriving DecidableEq, Repr, BEq

/-- Natural resource domains subject to intergenerational moral limits (`CCC 2415`). -/
inductive CreationDomainKind where
  | mineral
  | vegetable
  | animal
  deriving DecidableEq, Repr, BEq

/-- Contrasted macro-economic regimes (`CCC 2424..2425`). -/
inductive MacroEconomicRegime where
  | regulatedMarketForCommonGood
  | profitAsExclusiveUltimateEnd
  | collectivistCentralPlanning
  | unregulatedMarketIndividualism
  deriving DecidableEq, Repr, BEq

/-- Social partners in economic negotiation (`CCC 2430`). -/
inductive SocialPartnerKind where
  | businessLeadership
  | workerRepresentatives
  | publicAuthority
  deriving DecidableEq, Repr, BEq

/-- Protected equality grounds for access to work (`CCC 2433`). -/
inductive EmploymentEqualityGround where
  | sex
  | healthOrDisability
  | nativeOrImmigrantStatus
  deriving DecidableEq, Repr, BEq

/-- Core dimensions of human labor (`CCC 2427..2428, 2460`). -/
inductive HumanWorkDimension where
  | imagoDeiCreationContinuation
  | dutyAndFamilyLivelihood
  | redemptiveUnionWithCross
  | sanctificationOfTemporalOrder
  deriving DecidableEq, Repr, BEq

/-- Distinct roles of Church pastors and lay faithful in social order (`CCC 2420, 2442`). -/
inductive EcclesialSocialRole where
  | pastoralMoralJudgment
  | layPoliticalStructuring
  deriving DecidableEq, Repr, BEq

/-- Modes of poverty addressed by ecclesial charity (`CCC 2444`). -/
inductive PovertyScopeKind where
  | materialPoverty
  | culturalPoverty
  | religiousPoverty
  deriving DecidableEq, Repr, BEq

/-- Spiritual works of mercy (`CCC 2447`). -/
inductive SpiritualMercyKind where
  | instruct
  | advise
  | console
  | comfort
  | forgive
  | bearWrongsPatiently
  deriving DecidableEq, Repr, BEq

/-- Corporal works of mercy (`CCC 2447`). -/
inductive CorporalMercyKind where
  | feedHungry
  | shelterHomeless
  | clotheNaked
  | visitSick
  | visitImprisoned
  | buryDead
  deriving DecidableEq, Repr, BEq

/-- International development measures (`CCC 2438..2440`). -/
inductive GlobalAidMeasure where
  | emergencyDirectAid
  | financialInstitutionReform
  | equitableTradeTerms
  | armsRaceCurbing
  | agriculturalLaborSupport
  deriving DecidableEq, Repr, BEq

/-- Representative binary carrier distinguishing lawful vs. unlawful property takings. -/
inductive TakingLegitimacyKind where
  | usurpationTheft
  | urgentNecessityUse
  deriving DecidableEq, Repr, BEq

/-! ### 3. Body Paragraph Sub-Structures (`CCC 2401..2449`) -/

/-! #### 3.1 Universal Destination & Private Property (`CCC 2401..2406`) -/

/-- @provenance ccc_id=2401 span=0..456 register=R3_DEONTIC -/
structure Overview2401 where
  forbidsUnjustTakingOrKeeping : Bool
  forbidsAnyWrongInGoods : Bool
  commandsJusticeAndCharityInGoods : Bool
  respectsUniversalDestination : Bool
  respectsPrivatePropertyRight : Bool
  ordersGoodsToGodAndCharity : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2402 span=0..608 register=R3_DEONTIC -/
structure UniversalDestination2402 where
  creationGoodness : CreationGoodness
  entrustedToCommonStewardship : Bool
  destinedForAllHumanity : Bool
  divisionSecuresLifeAgainstPovertyAndViolence : Bool
  appropriationSafeguardsFreedomAndDignity : Bool
  enablesBasicAndDependentNeeds : Bool
  fostersNaturalSolidarity : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2403 span=0..309 register=R3_DEONTIC -/
structure PropertySubordination2403 where
  economicMode : EconomicOrderMode
  justlyAcquiredPreservesOriginalCommonGift : Bool
  universalDestinationRemainsPrimordial : Bool
  commonGoodRequiresRespectingPropertyExercise : Bool
  subordinatedMode : economicMode = .privatePropertySubordinated

/-- @provenance ccc_id=2404 span=0..379 register=R3_DEONTIC -/
structure StewardshipUse2404 where
  regardsGoodsAsBenefitingOthersToo : Bool
  ownerActsAsStewardOfProvidence : Bool
  makesPropertyFruitful : Bool
  communicatesBenefitsToFamilyFirst : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2405 span=0..330 register=R3_DEONTIC -/
structure GoodsAllocation2405 where
  goodKind : PropertyGoodKind
  productiveGoodsServeGreatestNumber : Bool
  consumptionGoodsUsedWithModeration : Bool
  reservesBetterPartForGuestsSickPoor : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2406 span=0..137 register=R3_DEONTIC -/
structure PoliticalRegulation2406 where
  authorityHasRightToRegulate : Bool
  authorityHasDutyToRegulate : Bool
  regulationServesCommonGood : Bool
  deriving DecidableEq, Repr, BEq

/-! #### 3.2 Respect for Persons and Their Goods (`CCC 2407..2414`) -/

/-- @provenance ccc_id=2407 span=0..476 register=R3_DEONTIC -/
structure EconomicVirtues2407 where
  temperanceModeratesAttachment : Bool
  justiceRendersNeighborsDue : Bool
  solidarityAppliesGoldenRuleAndChristGenerosity : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2408 span=0..437 register=R3_DEONTIC -/
structure TheftAndNecessity2408 where
  forbidsUsurpationAgainstReasonableWill : Bool
  noTheftIfConsentPresumed : Bool
  noTheftIfRefusalContraryToReasonAndDestination : Bool
  urgentEssentialNeedPermitsUse : Bool
  theftKind : TakingLegitimacyKind
  necessityKind : TakingLegitimacyKind
  distinctFromTheft : theftKind ≠ necessityKind

/-- @provenance ccc_id=2409 span=0..887 register=R3_DEONTIC -/
structure UnjustTakingForms2409 where
  prohibitsEvenOutsideCivilLaw : Bool
  offenseForbidden : UnjustPropertyOffense → Bool
  allListedOffensesForbidden : ∀ o, offenseForbidden o = true
  willfulDamageRequiresReparation : Bool

/-- @provenance ccc_id=2410 span=0..368 register=R3_DEONTIC -/
structure ContractsGoodFaith2410 where
  promisesMustBeKeptWhenJust : Bool
  morallyJustContractsStrictlyObserved : Bool
  coversCommercialRentalAndLaborContracts : Bool
  agreedAndExecutedInGoodFaith : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2411 span=0..627 register=R3_DEONTIC -/
structure JusticeTriad2411 where
  commutative : JusticeFormKind
  legal : JusticeFormKind
  distributive : JusticeFormKind
  commutativeNeLegal : commutative ≠ legal
  legalNeDistributive : legal ≠ distributive
  commutativeNeDistributive : commutative ≠ distributive
  commutativeRegulatesStrictExchangeRights : Bool
  commutativeEnablesOtherJusticeForms : Bool
  legalConcernsCitizenToCommunity : Bool
  distributiveConcernsCommunityToCitizens : Bool

/-- @provenance ccc_id=2412 span=0..818 register=R3_DEONTIC -/
structure RestitutionDuty2412 where
  stolenGoodsOrEquivalentReturned : Bool
  legitimateLostProfitCompensated : Bool
  actorObliged : RestitutionActorKind → Bool
  allParticipantsObligedProportionally : ∀ a, actorObliged a = true

/-- @provenance ccc_id=2413 span=0..442 register=R3_DEONTIC -/
structure GamblingEthics2413 where
  notIntrinsicallyAgainstJustice : Bool
  illicitWhenDeprivingEssentialNeeds : Bool
  passionRisksEnslavement : Bool
  cheatingOrUnfairWagersGraveUnlessSlight : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2414 span=0..593 register=R3_DEONTIC -/
structure AntiSlavery2414 where
  forbidsEnslavementForAnyMotive : Bool
  forbidsBuyingSellingExchangingHumans : Bool
  forbidsReducingPersonsToProfitOrProduction : Bool
  affirmsBrotherlyPersonalDignity : Bool
  deriving DecidableEq, Repr, BEq

/-! #### 3.3 Integrity of Creation and Animals (`CCC 2415..2418`) -/

/-- @provenance ccc_id=2415 span=0..572 register=R3_DEONTIC -/
structure CreationIntegrity2415 where
  resourcesDestinedForPastPresentFuture : CreationDomainKind → Bool
  allResourcesForCommonGood : ∀ d, resourcesDestinedForPastPresentFuture d = true
  dominionNotAbsolute : Bool
  boundedByNeighborAndFutureGenerations : Bool
  requiresReligiousRespectForCreation : Bool

/-- @provenance ccc_id=2416 span=0..274 register=R4_PASTORAL -/
structure AnimalPastoral2416 where
  anchor : PastoralAnchor
  anchorMatches2416 : anchor.node.cccId = 2416
  animalsAreGodsCreaturesUnderProvidence : Bool
  owedHumanKindness : Bool
  saintlyGentlenessExemplified : Bool

/-- @provenance ccc_id=2417 span=0..381 register=R3_DEONTIC -/
structure AnimalStewardship2417 where
  entrustedToImageBearers : Bool
  lawfulForFoodClothingWorkLeisure : Bool
  experimentationAcceptableWithinLimitsForHumanLife : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2418 span=0..271 register=R3_DEONTIC -/
structure AnimalCrueltyAndPriority2418 where
  forbidsNeedlessSufferingOrDeath : Bool
  humanMiseryReliefOutranksExcessAnimalSpending : Bool
  affectionDueOnlyToPersonsNotAnimals : Bool
  deriving DecidableEq, Repr, BEq

/-! #### 3.4 Social Doctrine and Economic Activity (`CCC 2419..2426`) -/

/-- @provenance ccc_id=2419 span=0..416 register=R3_DEONTIC -/
structure GospelSocialLight2419 where
  revelationIlluminatesSocialLaws : Bool
  proclaimsHumanDignityAndCommunionVocation : Bool
  teachesJusticeAndPeaceInDivineWisdom : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2420 span=0..476 register=R3_DEONTIC -/
structure ChurchMoralJudgment2420 where
  judgesEconomyWhenRightsOrSalvationRequire : Bool
  distinctFromPoliticalAuthority : Bool
  ordersTemporalCommonGoodToSovereignGood : Bool
  inspiresRightAttitudeTowardGoods : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2421 span=0..502 register=R3_DEONTIC -/
structure SocialDoctrineDevelopment2421 where
  emergedEncounteringIndustrialSociety : Bool
  addressesStateLaborOwnershipConsumerStructures : Bool
  attestsPermanentValueAndLivingTradition : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2422 span=0..363 register=R3_DEONTIC -/
structure DoctrineArticulation2422 where
  interpretsHistoryUnderHolySpiritAndRevelation : Bool
  moreAcceptedWhenFaithfulFollowIt : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2423 span=0..276 register=R3_DEONTIC -/
structure SocialTeachingTriad2423 where
  proposesReflectionPrinciples : Bool
  providesJudgmentCriteria : Bool
  givesActionGuidelines : Bool
  rejectsEconomicDeterminismOfPersons : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2424 span=0..598 register=R3_DEONTIC -/
structure ProfitAndCollectivismCritique2424 where
  rejectsProfitAsExclusiveNormOrFinalEnd : Bool
  warnsMoneyIdolatryFuelsConflictAndAtheism : Bool
  rejectsSubordinatingRightsToCollectiveProduction : Bool
  forbidsReducingPersonsToProfitMeans : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2425 span=0..679 register=R3_DEONTIC -/
structure IdeologyCritique2425 where
  endorsedRegime : MacroEconomicRegime
  endorsedIsRegulatedMarket : endorsedRegime = .regulatedMarketForCommonGood
  rejectsCommunismSocialismTotalitarianism : Bool
  rejectsCapitalistIndividualismAndMarketAbsolutism : Bool
  marketCannotSatisfyAllHumanNeeds : Bool
  commendsReasonableMarketRegulationForCommonGood : Bool

/-- @provenance ccc_id=2426 span=0..508 register=R3_DEONTIC -/
structure EconomicServiceToPersons2426 where
  orderedToHumanNeedsNotMereGrowth : Bool
  servesWholePersonAndWholeCommunity : Bool
  operatesByProperMethodsWithinMoralLimits : Bool
  deriving DecidableEq, Repr, BEq

/-! #### 3.5 Human Work, Just Wage, Strikes, Social Security & Unemployment (`CCC 2427..2436`) -/

/-- @provenance ccc_id=2427 span=0..743 register=R3_DEONTIC -/
structure HumanWork2427 where
  proceedsFromImagoDeiPersons : Bool
  prolongsCreationAndConstitutesDuty : Bool
  honorsCreatorGiftsAndTalents : Bool
  canBeRedemptiveInUnionWithChrist : Bool
  meansOfSanctification : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2428 span=0..349 register=R3_DEONTIC -/
structure WorkForMan2428 where
  primordialValueFromHumanAuthorBeneficiary : Bool
  workIsForManNotManForWork : Bool
  providesMeansForSelfFamilyAndCommunity : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2429 span=0..297 register=R3_DEONTIC -/
structure EconomicInitiative2429 where
  everyoneHasRightOfInitiative : Bool
  usesTalentsForSharedAbundanceAndJustFruit : Bool
  observesLegitimateCommonGoodRegulations : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2430 span=0..411 register=R3_DEONTIC -/
structure SocialPartnerNegotiation2430 where
  partnerIncluded : SocialPartnerKind → Bool
  allPartnersRespectRightsAndDuties : ∀ p, partnerIncluded p = true
  reducesConflictsThroughNegotiation : Bool

/-- @provenance ccc_id=2431 span=0..797 register=R3_DEONTIC -/
structure StateEconomicTask2431 where
  requiresJuridicalInstitutionalFramework : Bool
  guaranteesFreedomPropertyCurrencyServices : Bool
  overseesHumanRightsInEconomy : Bool
  primaryResponsibilityInIndividualsAndGroups : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2432 span=0..359 register=R3_DEONTIC -/
structure EnterpriseResponsibility2432 where
  accountableForEconomicAndEcologicalEffects : Bool
  considersGoodOfPersonsNotOnlyProfit : Bool
  profitsNecessaryForInvestmentAndJobs : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2433 span=0..248 register=R3_DEONTIC -/
structure OpenEmployment2433 where
  noUnjustDiscrimination : EmploymentEqualityGround → Bool
  allGroundsProtected : ∀ g, noUnjustDiscrimination g = true
  societyAssistsFindingEmployment : Bool

/-- @provenance ccc_id=2434 span=0..586 register=R3_DEONTIC -/
structure JustWage2434 where
  justWageIsLegitimateFruitOfWork : Bool
  refusalOrWithholdingCanBeGraveInjustice : Bool
  accountsForNeedsAndContributions : Bool
  supportsDignifiedFamilyLivelihood : Bool
  merePartyAgreementInsufficient : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2435 span=0..318 register=R3_DEONTIC -/
structure StrikeEthics2435 where
  legitimateWhenUnavoidableForProportionateGood : Bool
  unacceptableIfViolent : Bool
  unacceptableIfNonWorkOrAntiCommonGoodGoals : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Substantive formalization of restored `CCC 2436` (`T1-F11-03`, Editio Typica sentence 1
plus sentences 2–3): withholding legally mandated social security contributions is
unjust, and unemployment wounds personal dignity, destabilizes life balance, and
endangers the worker's family.
-/
structure SocialSecurityAndUnemployment2436 where
  anchorNode : ParagraphNode
  anchorIs2436 : anchorNode.cccId = 2436
  restoredEditionPresent : anchorNode.editionNote.isSome = true
  spanMatches269 : anchorNode.charLength = 269
  withholdingMandatorySocialSecurityIsUnjust : Bool
  unemploymentWoundsHumanDignity : Bool
  unemploymentThreatensLifeEquilibrium : Bool
  unemploymentEntailsRisksForFamily : Bool

/-! #### 3.6 Justice and Solidarity Among Nations (`CCC 2437..2442`) -/

/-- @provenance ccc_id=2437 span=0..260 register=R3_DEONTIC -/
structure InternationalGap2437 where
  recognizesGlobalCapabilityAndResourceGap : Bool
  growthVsDebtAsymmetryNoted : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2438 span=0..666 register=R3_DEONTIC -/
structure GlobalSolidarity2438 where
  socialQuestionHasWorldwideDimension : Bool
  dismantlesPerverseDevelopmentMechanisms : Bool
  measureAdopted : GlobalAidMeasure → Bool
  allReformMeasuresIncluded : ∀ m, measureAdopted m = true
  redefinesPrioritiesAndValueHierarchy : Bool

/-- @provenance ccc_id=2439 span=0..371 register=R3_DEONTIC -/
structure RichNationsDuty2439 where
  graveDutyTowardDevelopingNations : Bool
  dutyInSolidarityAndCharity : Bool
  dutyInJusticeWhenResourcesUnderpaid : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2440 span=0..673 register=R3_DEONTIC -/
structure DirectAidAndReform2440 where
  directAidAppropriateForImmediateCrises : Bool
  directAidAloneInsufficientForLastingSolution : Bool
  requiresInternationalInstitutionalReform : Bool
  supportsPoorNationsAndAgriculturalWorkers : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2441 span=0..355 register=R3_DEONTIC -/
structure IntegralDevelopment2441 where
  senseOfGodAndSelfAwarenessFundamental : Bool
  putsMaterialGoodsAtServiceOfFreedom : Bool
  reducesPovertyAndExploitation : Bool
  fostersCulturalRespectAndTranscendence : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2442 span=0..587 register=R3_DEONTIC -/
structure LayTemporalVocation2442 where
  pastorRole : EcclesialSocialRole
  laityRole : EcclesialSocialRole
  rolesDistinct : pastorRole ≠ laityRole
  pastorsAvoidDirectPoliticalStructuring : Bool
  laityAnimateTemporalOrderWithGospel : Bool
  orderedToCommonGoodAndChurchTeaching : Bool

/-! #### 3.7 Love for the Poor & Works of Mercy (`CCC 2443..2449`) -/

/-- @provenance ccc_id=2443 span=0..398 register=R3_DEONTIC -/
structure GospelPoorBlessing2443 where
  blessesAidersAndRebukesIndifference : Bool
  treatmentOfPoorCriterionOfJudgment : Bool
  preachingToPoorSignsChristsPresence : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2444 span=0..402 register=R3_DEONTIC -/
structure EcclesialLoveForPoor2444 where
  constantTraditionRootedInBeatitudes : Bool
  motivatesDutyToWorkToShare : Bool
  scopeCovered : PovertyScopeKind → Bool
  coversAllPovertyDimensions : ∀ s, scopeCovered s = true

/-- @provenance ccc_id=2445 span=0..738 register=R3_DEONTIC -/
structure SelfishWealthWarning2445 where
  incompatibleWithImmoderateLoveOfRiches : Bool
  fraudulentlyWithheldLaborerWagesCryOut : Bool
  luxuryAmidOppressionCondemned : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2446 span=0..478 register=R3_DEONTIC -/
structure DebtOfJusticeToPoor2446 where
  denyingSurplusShareWrongsPoor : Bool
  justiceMustBeSatisfiedBeforeGiftCharity : Bool
  aidingWantPaysDebtOfJustice : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2447 span=0..945 register=R3_DEONTIC -/
structure WorksOfMercy2447 where
  spiritualIncluded : SpiritualMercyKind → Bool
  allSpiritualWorksIncluded : ∀ s, spiritualIncluded s = true
  corporalIncluded : CorporalMercyKind → Bool
  allCorporalWorksIncluded : ∀ c, corporalIncluded c = true
  almsgivingIsChiefCharityWitness : Bool
  almsgivingIsWorkOfJustice : Bool

/--
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
Ontological anchor linking human misery to inherited frailty from original sin
(`CreedExt.OriginalSinTransmission`), Christ's compassion, and preferential love.
-/
structure MiseryAndOriginalSin2448 where
  originalSin : OriginalSinTransmission
  miserySignsInheritedFrailtyAndSalvationNeed : Bool
  christIdentifiedWithLeastBrethren : Bool
  churchHoldsPreferentialLoveForPoor : Bool
  worksOfCharityRemainAlwaysIndispensable : Bool

/-- @provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC -/
structure BiblicalJuridicalMeasures2449 where
  otProtectionsJubileeNoUsuryTitheGlean : Bool
  jesusAffirmsPresenceInSufferingPoor : Bool
  servingPoorAndSickServesJesus : Bool
  deriving DecidableEq, Repr, BEq

/-! ### 4. Unified `SeventhCommandmentModel` and Core Doctrinal Theorems -/

/-- Unified cluster model synchronizing all 49 body paragraphs with `FormalCCC.Kernel`. -/
structure SeventhCommandmentModel where
  kernelSocial : SocialJusticePrinciples
  kernelSinGravity : SinGravity
  kernelLawHierarchy : LawHierarchy
  kernelCreator : CreatorDomain
  kernelCreature : CreatureDomain
  theftMoralAct : MoralAct
  urgentNecessityMoralAct : MoralAct
  unjustWageOrContributionAct : MoralAct
  almsgivingMoralAct : MoralAct
  overview2401 : Overview2401
  destination2402 : UniversalDestination2402
  subordination2403 : PropertySubordination2403
  stewardship2404 : StewardshipUse2404
  allocation2405 : GoodsAllocation2405
  regulation2406 : PoliticalRegulation2406
  virtues2407 : EconomicVirtues2407
  theft2408 : TheftAndNecessity2408
  unjustForms2409 : UnjustTakingForms2409
  contracts2410 : ContractsGoodFaith2410
  justiceTriad2411 : JusticeTriad2411
  restitution2412 : RestitutionDuty2412
  gambling2413 : GamblingEthics2413
  antiSlavery2414 : AntiSlavery2414
  creation2415 : CreationIntegrity2415
  animalPastoral2416 : AnimalPastoral2416
  animalStewardship2417 : AnimalStewardship2417
  animalPriority2418 : AnimalCrueltyAndPriority2418
  gospelLight2419 : GospelSocialLight2419
  churchJudgment2420 : ChurchMoralJudgment2420
  doctrineDev2421 : SocialDoctrineDevelopment2421
  doctrineArtic2422 : DoctrineArticulation2422
  teachingTriad2423 : SocialTeachingTriad2423
  profitCritique2424 : ProfitAndCollectivismCritique2424
  ideologyCritique2425 : IdeologyCritique2425
  serviceToPersons2426 : EconomicServiceToPersons2426
  humanWork2427 : HumanWork2427
  workForMan2428 : WorkForMan2428
  initiative2429 : EconomicInitiative2429
  negotiation2430 : SocialPartnerNegotiation2430
  stateTask2431 : StateEconomicTask2431
  enterprise2432 : EnterpriseResponsibility2432
  employment2433 : OpenEmployment2433
  justWage2434 : JustWage2434
  strike2435 : StrikeEthics2435
  socialSec2436 : SocialSecurityAndUnemployment2436
  intlGap2437 : InternationalGap2437
  globalSolidarity2438 : GlobalSolidarity2438
  richNations2439 : RichNationsDuty2439
  aidReform2440 : DirectAidAndReform2440
  development2441 : IntegralDevelopment2441
  layVocation2442 : LayTemporalVocation2442
  poorBlessing2443 : GospelPoorBlessing2443
  loveForPoor2444 : EcclesialLoveForPoor2444
  wealthWarning2445 : SelfishWealthWarning2445
  debtOfJustice2446 : DebtOfJusticeToPoor2446
  worksOfMercy2447 : WorksOfMercy2447
  misery2448 : MiseryAndOriginalSin2448
  biblicalMeasures2449 : BiblicalJuridicalMeasures2449
  syncPropertyMode : kernelSocial.propertyMode = subordination2403.economicMode
  syncJustWage : kernelSocial.justWageOwedInJustice = justWage2434.justWageIsLegitimateFruitOfWork
  syncCreator : kernelCreator = destination2402.creationGoodness.primaryCause.creator
  syncCreature : kernelCreature = misery2448.originalSin.humanNature.creatureProfile
  theftActDisordered :
    theftMoralAct.isDeliberate = true ∧ theftMoralAct.object.isIntrinsicallyDisordered = true
  necessityActGood :
    urgentNecessityMoralAct.isDeliberate = true ∧ urgentNecessityMoralAct.isIntegralGood = true
  wageActDisordered :
    unjustWageOrContributionAct.isDeliberate = true ∧
    unjustWageOrContributionAct.object.isIntrinsicallyDisordered = true
  almsActGood :
    almsgivingMoralAct.isDeliberate = true ∧ almsgivingMoralAct.isIntegralGood = true

/-- Canonical check for the embedded `FormalCCC.Kernel` sub-structures. -/
def SeventhCommandmentModel.kernelCanonical (m : SeventhCommandmentModel) : Bool :=
  m.kernelSocial.isCanonical &&
  m.kernelSinGravity.isCanonical &&
  m.kernelLawHierarchy.isCanonical &&
  m.destination2402.creationGoodness.isCanonical &&
  m.misery2448.originalSin.isCanonical

/-- Canonical check for universal destination and property subordination (`CCC 2401..2406`). -/
def SeventhCommandmentModel.propertyCanonical (m : SeventhCommandmentModel) : Bool :=
  m.overview2401.forbidsUnjustTakingOrKeeping &&
  m.overview2401.commandsJusticeAndCharityInGoods &&
  m.overview2401.respectsUniversalDestination &&
  m.overview2401.respectsPrivatePropertyRight &&
  m.overview2401.ordersGoodsToGodAndCharity &&
  m.destination2402.destinedForAllHumanity &&
  m.destination2402.appropriationSafeguardsFreedomAndDignity &&
  m.subordination2403.justlyAcquiredPreservesOriginalCommonGift &&
  m.subordination2403.universalDestinationRemainsPrimordial &&
  m.subordination2403.commonGoodRequiresRespectingPropertyExercise &&
  m.stewardship2404.ownerActsAsStewardOfProvidence &&
  m.allocation2405.productiveGoodsServeGreatestNumber &&
  m.regulation2406.authorityHasRightToRegulate &&
  m.regulation2406.authorityHasDutyToRegulate &&
  m.regulation2406.regulationServesCommonGood

/-- Canonical check for respect for persons and goods (`CCC 2407..2414`). -/
def SeventhCommandmentModel.goodsCanonical (m : SeventhCommandmentModel) : Bool :=
  m.virtues2407.justiceRendersNeighborsDue &&
  m.theft2408.forbidsUsurpationAgainstReasonableWill &&
  m.theft2408.urgentEssentialNeedPermitsUse &&
  m.unjustForms2409.prohibitsEvenOutsideCivilLaw &&
  m.unjustForms2409.willfulDamageRequiresReparation &&
  m.contracts2410.morallyJustContractsStrictlyObserved &&
  m.justiceTriad2411.commutativeRegulatesStrictExchangeRights &&
  m.justiceTriad2411.commutativeEnablesOtherJusticeForms &&
  m.restitution2412.stolenGoodsOrEquivalentReturned &&
  m.gambling2413.notIntrinsicallyAgainstJustice &&
  m.gambling2413.illicitWhenDeprivingEssentialNeeds &&
  m.antiSlavery2414.forbidsEnslavementForAnyMotive &&
  m.antiSlavery2414.forbidsBuyingSellingExchangingHumans

/-- Canonical check for creation integrity and animal stewardship (`CCC 2415..2418`). -/
def SeventhCommandmentModel.creationCanonical (m : SeventhCommandmentModel) : Bool :=
  m.creation2415.dominionNotAbsolute &&
  m.creation2415.boundedByNeighborAndFutureGenerations &&
  m.animalPastoral2416.animalsAreGodsCreaturesUnderProvidence &&
  m.animalPastoral2416.owedHumanKindness &&
  m.animalStewardship2417.entrustedToImageBearers &&
  m.animalStewardship2417.lawfulForFoodClothingWorkLeisure &&
  m.animalPriority2418.forbidsNeedlessSufferingOrDeath &&
  m.animalPriority2418.humanMiseryReliefOutranksExcessAnimalSpending

/-- Canonical check for social doctrine and economic regimes (`CCC 2419..2426`). -/
def SeventhCommandmentModel.socialDoctrineCanonical (m : SeventhCommandmentModel) : Bool :=
  m.gospelLight2419.revelationIlluminatesSocialLaws &&
  m.churchJudgment2420.judgesEconomyWhenRightsOrSalvationRequire &&
  m.churchJudgment2420.distinctFromPoliticalAuthority &&
  m.churchJudgment2420.ordersTemporalCommonGoodToSovereignGood &&
  m.doctrineDev2421.attestsPermanentValueAndLivingTradition &&
  m.doctrineArtic2422.interpretsHistoryUnderHolySpiritAndRevelation &&
  m.teachingTriad2423.rejectsEconomicDeterminismOfPersons &&
  m.profitCritique2424.rejectsProfitAsExclusiveNormOrFinalEnd &&
  m.profitCritique2424.rejectsSubordinatingRightsToCollectiveProduction &&
  m.ideologyCritique2425.rejectsCommunismSocialismTotalitarianism &&
  m.ideologyCritique2425.rejectsCapitalistIndividualismAndMarketAbsolutism &&
  m.ideologyCritique2425.commendsReasonableMarketRegulationForCommonGood &&
  m.serviceToPersons2426.servesWholePersonAndWholeCommunity

/-- Canonical check for work, just wage, strikes, and restored `CCC 2436` (`CCC 2427..2436`). -/
def SeventhCommandmentModel.workCanonical (m : SeventhCommandmentModel) : Bool :=
  m.humanWork2427.proceedsFromImagoDeiPersons &&
  m.humanWork2427.prolongsCreationAndConstitutesDuty &&
  m.humanWork2427.canBeRedemptiveInUnionWithChrist &&
  m.workForMan2428.primordialValueFromHumanAuthorBeneficiary &&
  m.workForMan2428.workIsForManNotManForWork &&
  m.initiative2429.everyoneHasRightOfInitiative &&
  m.negotiation2430.reducesConflictsThroughNegotiation &&
  m.stateTask2431.overseesHumanRightsInEconomy &&
  m.enterprise2432.considersGoodOfPersonsNotOnlyProfit &&
  m.employment2433.societyAssistsFindingEmployment &&
  m.justWage2434.justWageIsLegitimateFruitOfWork &&
  m.justWage2434.refusalOrWithholdingCanBeGraveInjustice &&
  m.justWage2434.merePartyAgreementInsufficient &&
  m.strike2435.unacceptableIfViolent &&
  m.socialSec2436.withholdingMandatorySocialSecurityIsUnjust &&
  m.socialSec2436.unemploymentWoundsHumanDignity &&
  m.socialSec2436.unemploymentThreatensLifeEquilibrium &&
  m.socialSec2436.unemploymentEntailsRisksForFamily

/-- Canonical check for justice and solidarity among nations (`CCC 2437..2442`). -/
def SeventhCommandmentModel.nationsCanonical (m : SeventhCommandmentModel) : Bool :=
  m.intlGap2437.recognizesGlobalCapabilityAndResourceGap &&
  m.globalSolidarity2438.socialQuestionHasWorldwideDimension &&
  m.richNations2439.dutyInJusticeWhenResourcesUnderpaid &&
  m.aidReform2440.directAidAloneInsufficientForLastingSolution &&
  m.development2441.senseOfGodAndSelfAwarenessFundamental &&
  m.layVocation2442.pastorsAvoidDirectPoliticalStructuring &&
  m.layVocation2442.laityAnimateTemporalOrderWithGospel

/-- Canonical check for love of the poor and works of mercy (`CCC 2443..2449`). -/
def SeventhCommandmentModel.poorCanonical (m : SeventhCommandmentModel) : Bool :=
  m.poorBlessing2443.treatmentOfPoorCriterionOfJudgment &&
  m.loveForPoor2444.constantTraditionRootedInBeatitudes &&
  m.wealthWarning2445.fraudulentlyWithheldLaborerWagesCryOut &&
  m.debtOfJustice2446.aidingWantPaysDebtOfJustice &&
  m.worksOfMercy2447.almsgivingIsChiefCharityWitness &&
  m.worksOfMercy2447.almsgivingIsWorkOfJustice &&
  m.misery2448.miserySignsInheritedFrailtyAndSalvationNeed &&
  m.misery2448.christIdentifiedWithLeastBrethren &&
  m.misery2448.churchHoldsPreferentialLoveForPoor &&
  m.biblicalMeasures2449.servingPoorAndSickServesJesus

/-- Canonical validity predicate over all 49 body paragraphs and Kernel sub-structures. -/
def SeventhCommandmentModel.isCanonical (m : SeventhCommandmentModel) : Bool :=
  m.kernelCanonical &&
  m.propertyCanonical &&
  m.goodsCanonical &&
  m.creationCanonical &&
  m.socialDoctrineCanonical &&
  m.workCanonical &&
  m.nationsCanonical &&
  m.poorCanonical

private theorem unpack_isCanonical {m : SeventhCommandmentModel} (h : m.isCanonical = true) :
    m.kernelCanonical = true ∧
    m.propertyCanonical = true ∧
    m.goodsCanonical = true ∧
    m.creationCanonical = true ∧
    m.socialDoctrineCanonical = true ∧
    m.workCanonical = true ∧
    m.nationsCanonical = true ∧
    m.poorCanonical = true := by
  simp only [SeventhCommandmentModel.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Rejects both property absolutism and pure collectivism (`CCC 2402..2406`). -/
theorem seventh_blocks_absolutism_and_collectivism (m : SeventhCommandmentModel) :
    m.kernelSocial.propertyMode ≠ .absolutePropertyUnbounded ∧
    m.kernelSocial.propertyMode ≠ .universalDestination ∧
    m.subordination2403.economicMode = .privatePropertySubordinated :=
  ⟨(socialJustice_blocks_absolute_property_and_collectivism m.kernelSocial).1,
   (socialJustice_blocks_absolute_property_and_collectivism m.kernelSocial).2,
   m.subordination2403.subordinatedMode⟩

/-- Theft is objectively evil while urgent-necessity taking is integrally good (`CCC 2408`). -/
theorem theft_vs_urgent_necessity_separated (m : SeventhCommandmentModel) :
    m.theftMoralAct.evaluateObjective = .morallyEvil ∧
    m.urgentNecessityMoralAct.evaluateObjective = .morallyGood ∧
    m.theft2408.theftKind ≠ m.theft2408.necessityKind := by
  refine ⟨intrinsic_evil_object_never_good m.theftMoralAct m.theftActDisordered.1 m.theftActDisordered.2,
    ?_, m.theft2408.distinctFromTheft⟩
  simp [MoralAct.evaluateObjective, m.necessityActGood.1, m.necessityActGood.2]

/-- Withholding just wages or mandated social security contributions is objectively evil (`CCC 2434, 2436`). -/
theorem unjust_wage_and_contribution_objectively_evil (m : SeventhCommandmentModel) :
    m.unjustWageOrContributionAct.evaluateObjective = .morallyEvil ∧
    m.almsgivingMoralAct.evaluateObjective = .morallyGood ∧
    m.unjustWageOrContributionAct.evaluateObjective ≠ m.almsgivingMoralAct.evaluateObjective := by
  have hev := intrinsic_evil_object_never_good m.unjustWageOrContributionAct
    m.wageActDisordered.1 m.wageActDisordered.2
  have hgd : m.almsgivingMoralAct.evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective, m.almsActGood.1, m.almsActGood.2]
  refine ⟨hev, hgd, ?_⟩
  rw [hev, hgd]
  intro h
  cases h

/-- Three-condition mortal sin check applies to grave deliberate withholding of wages (`CCC 2434, 1857`). -/
theorem grave_wage_withholding_is_mortal_when_full_conditions :
    classifySinGravity
      { graveMatter := true
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := true } = .mortal := by
  exact (mortal_iff_three_conditions _).mpr ⟨rfl, rfl, rfl⟩

/-- Lacking full knowledge or deliberate consent prevents mortal classification (`CCC 1857`). -/
theorem wage_error_without_full_knowledge_not_mortal :
    classifySinGravity
      { graveMatter := true
        fullKnowledge := false
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := false } ≠ .mortal :=
  missing_any_condition_not_mortal _ (Or.inr (Or.inl rfl))

/-- Unjust economic statutes violating natural law carry zero binding moral obligation (`CCC 1956, 2409`). -/
theorem unjust_economic_statute_not_binding (m : SeventhCommandmentModel)
    (hcanon : m.kernelLawHierarchy.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      m.kernelLawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    morallyBinding = false :=
  unjust_human_law_not_morally_binding m.kernelLawHierarchy hcanon
    consistentWithNatural morallyBinding hlink hunjust

/-- Restored `CCC 2436` verification tying structural node (`span=0..269`) to substantive claims. -/
theorem restored_2436_verified (m : SeventhCommandmentModel)
    (hcanon : m.isCanonical = true) :
    m.socialSec2436.anchorNode.cccId = 2436 ∧
    m.socialSec2436.anchorNode.editionNote.isSome = true ∧
    m.socialSec2436.anchorNode.charLength = 269 ∧
    m.socialSec2436.withholdingMandatorySocialSecurityIsUnjust = true ∧
    m.socialSec2436.unemploymentWoundsHumanDignity = true ∧
    m.socialSec2436.unemploymentThreatensLifeEquilibrium = true ∧
    m.socialSec2436.unemploymentEntailsRisksForFamily = true ∧
    m.kernelSocial.justWageOwedInJustice = true := by
  have hu := unpack_isCanonical hcanon
  have hk := hu.1
  have hw := hu.2.2.2.2.2.1
  simp only [SeventhCommandmentModel.kernelCanonical, Bool.and_eq_true] at hk
  simp only [SeventhCommandmentModel.workCanonical, Bool.and_eq_true] at hw
  have hjw : m.kernelSocial.justWageOwedInJustice = true :=
    (socialJustice_justWage_and_subsidiarity m.kernelSocial hk.1.1.1.1).1
  exact ⟨m.socialSec2436.anchorIs2436, m.socialSec2436.restoredEditionPresent,
    m.socialSec2436.spanMatches269, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2, hjw⟩

/-- Pairwise distinctness of commutative, legal, and distributive justice (`CCC 2411`). -/
theorem justice_triad_pairwise_distinct (m : SeventhCommandmentModel) :
    m.justiceTriad2411.commutative ≠ m.justiceTriad2411.legal ∧
    m.justiceTriad2411.legal ≠ m.justiceTriad2411.distributive ∧
    m.justiceTriad2411.commutative ≠ m.justiceTriad2411.distributive :=
  ⟨m.justiceTriad2411.commutativeNeLegal,
   m.justiceTriad2411.legalNeDistributive,
   m.justiceTriad2411.commutativeNeDistributive⟩

/-- Rejects both collectivist central planning and unbridled market individualism (`CCC 2425`). -/
theorem ideology_critique_rejects_extremes (m : SeventhCommandmentModel)
    (hcanon : m.isCanonical = true) :
    m.ideologyCritique2425.endorsedRegime ≠ .collectivistCentralPlanning ∧
    m.ideologyCritique2425.endorsedRegime ≠ .unregulatedMarketIndividualism ∧
    m.ideologyCritique2425.endorsedRegime ≠ .profitAsExclusiveUltimateEnd ∧
    m.ideologyCritique2425.commendsReasonableMarketRegulationForCommonGood = true := by
  have hs := (unpack_isCanonical hcanon).2.2.2.2.1
  simp only [SeventhCommandmentModel.socialDoctrineCanonical, Bool.and_eq_true] at hs
  rw [m.ideologyCritique2425.endorsedIsRegulatedMarket]
  refine ⟨?_, ?_, ?_, hs.1.2⟩ <;> intro h <;> cases h

/-- Pastors and lay faithful carry distinct non-overlapping roles in social order (`CCC 2442`). -/
theorem pastors_and_laity_distinct_roles (m : SeventhCommandmentModel) :
    m.layVocation2442.pastorRole ≠ m.layVocation2442.laityRole :=
  m.layVocation2442.rolesDistinct

/-- Mere contractual consent never suffices morally to validate an unfair wage (`CCC 2434`). -/
theorem contract_consent_alone_insufficient_for_just_wage (m : SeventhCommandmentModel)
    (hcanon : m.isCanonical = true) :
    m.justWage2434.merePartyAgreementInsufficient = true ∧
    m.justWage2434.refusalOrWithholdingCanBeGraveInjustice = true := by
  have hw := (unpack_isCanonical hcanon).2.2.2.2.2.1
  simp only [SeventhCommandmentModel.workCanonical, Bool.and_eq_true] at hw
  exact ⟨hw.1.1.1.1.1.2, hw.1.1.1.1.1.1.2⟩

/-! ### 5. *In Brief* Block `B67` (`CCC 2450..2463`) & Explicit Bridge Premises -/

/-- @provenance ccc_id=2450 span=0..141 register=R3_DEONTIC -/
structure IB2450 where
  prohibitsStealing : Bool
  thievesGreedyRobbersExcludedFromKingdom : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2451 span=0..137 register=R3_DEONTIC -/
structure IB2451 where
  enjoinsJusticeAndCharityInGoodsAndLabor : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2452 span=0..144 register=R3_DEONTIC -/
structure IB2452 where
  creationGoodsForWholeHumanRace : Bool
  privatePropertyDoesNotAbolishDestination : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2453 span=0..123 register=R3_DEONTIC -/
structure IB2453 where
  forbidsTheftAsUsurpationAgainstReasonableWill : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2454 span=0..207 register=R3_DEONTIC -/
structure IB2454 where
  forbidsEveryUnjustTakingAndUse : Bool
  injusticeRequiresReparation : Bool
  commutativeJusticeRequiresRestitution : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2455 span=0..177 register=R3_DEONTIC -/
structure IB2455 where
  forbidsEnslavementAndHumanCommoditization : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2456 span=0..201 register=R3_DEONTIC -/
structure IB2456 where
  dominionInseparableFromMoralAndFutureDuties : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2457 span=0..135 register=R3_DEONTIC -/
structure IB2457 where
  animalsEntrustedWithKindnessDuty : Bool
  lawfulForJustSatisfactionOfNeeds : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2458 span=0..264 register=R3_DEONTIC -/
structure IB2458 where
  churchJudgesEconomicMattersForRightsOrSalvation : Bool
  temporalCommonGoodOrderedToSovereignGood : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2459 span=0..247 register=R3_DEONTIC -/
structure IB2459 where
  personIsAuthorCenterGoalOfEconomicLife : Bool
  goodsMustReachAllViaJusticeAndCharity : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2460 span=0..186 register=R3_DEONTIC -/
structure IB2460 where
  primordialValueFromPersonAuthorBeneficiary : Bool
  participatesInCreation : Bool
  canBeRedemptiveInChrist : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2461 span=0..158 register=R3_DEONTIC -/
structure IB2461 where
  trueDevelopmentConcernsWholePerson : Bool
  increasesAbilityToAnswerDivineVocation : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2462 span=0..104 register=R3_DEONTIC -/
structure IB2462 where
  almsgivingWitnessesFraternalCharity : Bool
  almsgivingIsWorkOfJusticePleasingToGod : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2463 span=0..274 register=R4_PASTORAL -/
structure IB2463 where
  anchor : PastoralAnchor
  anchorIs2463 : anchor.node.cccId = 2463
  recognizesChristInSufferingPoor : Bool

/-- Bundled representation of all 14 *In Brief* summaries in block `B67`. -/
structure InBriefB67Bundle where
  ib2450 : IB2450
  ib2451 : IB2451
  ib2452 : IB2452
  ib2453 : IB2453
  ib2454 : IB2454
  ib2455 : IB2455
  ib2456 : IB2456
  ib2457 : IB2457
  ib2458 : IB2458
  ib2459 : IB2459
  ib2460 : IB2460
  ib2461 : IB2461
  ib2462 : IB2462
  ib2463 : IB2463

/--
Explicit bridge premise isolating the scriptural eschatological sanction (`1 Cor 6:10` /
mortal sin loss of grace) used to summarize the Decalogue prohibition in `CCC 2450`.
-/
structure IB2450Bridge (m : SeventhCommandmentModel) : Prop where
  mortalTheftExcludesFromKingdom :
    m.kernelSinGravity.mortalDestroysSanctifyingGrace = true →
    m.theft2408.forbidsUsurpationAgainstReasonableWill = true →
    m.unjustForms2409.prohibitsEvenOutsideCivilLaw = true

/--
Explicit bridge premise specifying how economic development serves the whole person's
ability to respond to God's vocation (`CCC 2461`, citing `CA 29`).
-/
structure IB2461Bridge (m : SeventhCommandmentModel) where
  increasesVocationResponse : Bool
  developmentEnablesVocation :
    m.development2441.senseOfGodAndSelfAwarenessFundamental = true →
    increasesVocationResponse = true

/--
Explicit bridge premise capturing the *In Brief* `2459` summary thesis that created goods
must concretely reach every person through justice assisted by charity.
-/
structure IB2459Bridge (m : SeventhCommandmentModel) where
  goodsReachEveryoneViaJusticeAndCharity : Bool
  destinationAndPersonsEntailReachAll :
    m.destination2402.destinedForAllHumanity = true →
    m.serviceToPersons2426.servesWholePersonAndWholeCommunity = true →
    goodsReachEveryoneViaJusticeAndCharity = true

/--
Explicit bridge premise connecting `R4_PASTORAL` Lazarus / Mt 25:45 anchor (`CCC 2463`)
to the body's identification of Christ with the least brethren (`CCC 2443, 2448, 2449`).
-/
structure IB2463Bridge (m : SeventhCommandmentModel) : Prop where
  pastoralIdentificationWithLeast :
    m.misery2448.christIdentifiedWithLeastBrethren = true →
    m.biblicalMeasures2449.servingPoorAndSickServesJesus = true →
    lazarusPoorRecognitionAnchor2463.node.cccId = 2463

/--
Complete *In Brief* `B67` (`CCC 2450..2463`) entailment theorem grounded in
`SeventhCommandmentModel`, canonical validity, and explicit named bridge premises.
-/
theorem inBriefB67_complete_entailment (m : SeventhCommandmentModel)
    (hcanon : m.isCanonical = true)
    (b2450 : IB2450Bridge m)
    (b2459 : IB2459Bridge m)
    (b2461 : IB2461Bridge m)
    (b2463 : IB2463Bridge m) :
    ∃ bundle : InBriefB67Bundle,
      bundle.ib2450.prohibitsStealing = true ∧
      bundle.ib2450.thievesGreedyRobbersExcludedFromKingdom = true ∧
      bundle.ib2451.enjoinsJusticeAndCharityInGoodsAndLabor = true ∧
      bundle.ib2452.creationGoodsForWholeHumanRace = true ∧
      bundle.ib2452.privatePropertyDoesNotAbolishDestination = true ∧
      bundle.ib2453.forbidsTheftAsUsurpationAgainstReasonableWill = true ∧
      bundle.ib2454.forbidsEveryUnjustTakingAndUse = true ∧
      bundle.ib2454.injusticeRequiresReparation = true ∧
      bundle.ib2454.commutativeJusticeRequiresRestitution = true ∧
      bundle.ib2455.forbidsEnslavementAndHumanCommoditization = true ∧
      bundle.ib2456.dominionInseparableFromMoralAndFutureDuties = true ∧
      bundle.ib2457.animalsEntrustedWithKindnessDuty = true ∧
      bundle.ib2457.lawfulForJustSatisfactionOfNeeds = true ∧
      bundle.ib2458.churchJudgesEconomicMattersForRightsOrSalvation = true ∧
      bundle.ib2458.temporalCommonGoodOrderedToSovereignGood = true ∧
      bundle.ib2459.personIsAuthorCenterGoalOfEconomicLife = true ∧
      bundle.ib2459.goodsMustReachAllViaJusticeAndCharity = true ∧
      bundle.ib2460.primordialValueFromPersonAuthorBeneficiary = true ∧
      bundle.ib2460.participatesInCreation = true ∧
      bundle.ib2460.canBeRedemptiveInChrist = true ∧
      bundle.ib2461.trueDevelopmentConcernsWholePerson = true ∧
      bundle.ib2461.increasesAbilityToAnswerDivineVocation = true ∧
      bundle.ib2462.almsgivingWitnessesFraternalCharity = true ∧
      bundle.ib2462.almsgivingIsWorkOfJusticePleasingToGod = true ∧
      bundle.ib2463.anchor.node.cccId = 2463 ∧
      bundle.ib2463.recognizesChristInSufferingPoor = true := by
  rcases unpack_isCanonical hcanon with ⟨hk, hp, hg, hcr, hs, hw, hn, hpo⟩
  simp only [SeventhCommandmentModel.kernelCanonical, Bool.and_eq_true] at hk
  simp only [SeventhCommandmentModel.propertyCanonical, Bool.and_eq_true] at hp
  simp only [SeventhCommandmentModel.goodsCanonical, Bool.and_eq_true] at hg
  simp only [SeventhCommandmentModel.creationCanonical, Bool.and_eq_true] at hcr
  simp only [SeventhCommandmentModel.socialDoctrineCanonical, Bool.and_eq_true] at hs
  simp only [SeventhCommandmentModel.workCanonical, Bool.and_eq_true] at hw
  simp only [SeventhCommandmentModel.nationsCanonical, Bool.and_eq_true] at hn
  simp only [SeventhCommandmentModel.poorCanonical, Bool.and_eq_true] at hpo
  have hsg : m.kernelSinGravity.isCanonical = true := hk.1.1.1.2
  simp only [SinGravity.isCanonical, Bool.and_eq_true] at hsg
  have hMortalDestr : m.kernelSinGravity.mortalDestroysSanctifyingGrace = true := hsg.1.1.1
  have h2401Cmd : m.overview2401.commandsJusticeAndCharityInGoods = true := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2402Dest : m.destination2402.destinedForAllHumanity = true := hp.1.1.1.1.1.1.1.1.1.2
  have h2403Gift : m.subordination2403.justlyAcquiredPreservesOriginalCommonGift = true := hp.1.1.1.1.1.1.1.2
  have h2408Forb : m.theft2408.forbidsUsurpationAgainstReasonableWill = true := hg.1.1.1.1.1.1.1.1.1.1.1.2
  have h2409Rep : m.unjustForms2409.willfulDamageRequiresReparation = true := hg.1.1.1.1.1.1.1.1.2
  have h2412Rest : m.restitution2412.stolenGoodsOrEquivalentReturned = true := hg.1.1.1.1.2
  have h2414Slav : m.antiSlavery2414.forbidsBuyingSellingExchangingHumans = true := hg.2
  have h2415Dom : m.creation2415.boundedByNeighborAndFutureGenerations = true := hcr.1.1.1.1.1.1.2
  have h2416Kind : m.animalPastoral2416.owedHumanKindness = true := hcr.1.1.1.1.2
  have h2417Use : m.animalStewardship2417.lawfulForFoodClothingWorkLeisure = true := hcr.1.1.2
  have h2420Judg : m.churchJudgment2420.judgesEconomyWhenRightsOrSalvationRequire = true := hs.1.1.1.1.1.1.1.1.1.1.1.2
  have h2420Sov : m.churchJudgment2420.ordersTemporalCommonGoodToSovereignGood = true := hs.1.1.1.1.1.1.1.1.1.2
  have h2426Serv : m.serviceToPersons2426.servesWholePersonAndWholeCommunity = true := hs.2
  have h2427Prol : m.humanWork2427.prolongsCreationAndConstitutesDuty = true := hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2427Red : m.humanWork2427.canBeRedemptiveInUnionWithChrist = true := hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2428Prim : m.workForMan2428.primordialValueFromHumanAuthorBeneficiary = true := hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2441Sense : m.development2441.senseOfGodAndSelfAwarenessFundamental = true := hn.1.1.2
  have h2447Char : m.worksOfMercy2447.almsgivingIsChiefCharityWitness = true := hpo.1.1.1.1.1.2
  have h2447Just : m.worksOfMercy2447.almsgivingIsWorkOfJustice = true := hpo.1.1.1.1.2
  have h2448Christ : m.misery2448.christIdentifiedWithLeastBrethren = true := hpo.1.1.2
  have h2449Serv : m.biblicalMeasures2449.servingPoorAndSickServesJesus = true := hpo.2
  have h2450g : m.unjustForms2409.prohibitsEvenOutsideCivilLaw = true :=
    b2450.mortalTheftExcludesFromKingdom hMortalDestr h2408Forb
  have h2459g : b2459.goodsReachEveryoneViaJusticeAndCharity = true :=
    b2459.destinationAndPersonsEntailReachAll h2402Dest h2426Serv
  have h2461g : b2461.increasesVocationResponse = true :=
    b2461.developmentEnablesVocation h2441Sense
  have h2463id : lazarusPoorRecognitionAnchor2463.node.cccId = 2463 :=
    b2463.pastoralIdentificationWithLeast h2448Christ h2449Serv
  refine ⟨
    { ib2450 := { prohibitsStealing := m.theft2408.forbidsUsurpationAgainstReasonableWill
                  thievesGreedyRobbersExcludedFromKingdom := m.kernelSinGravity.mortalDestroysSanctifyingGrace }
      ib2451 := { enjoinsJusticeAndCharityInGoodsAndLabor := m.overview2401.commandsJusticeAndCharityInGoods }
      ib2452 := { creationGoodsForWholeHumanRace := m.destination2402.destinedForAllHumanity
                  privatePropertyDoesNotAbolishDestination := m.subordination2403.justlyAcquiredPreservesOriginalCommonGift }
      ib2453 := { forbidsTheftAsUsurpationAgainstReasonableWill := m.theft2408.forbidsUsurpationAgainstReasonableWill }
      ib2454 := { forbidsEveryUnjustTakingAndUse := m.unjustForms2409.prohibitsEvenOutsideCivilLaw
                  injusticeRequiresReparation := m.unjustForms2409.willfulDamageRequiresReparation
                  commutativeJusticeRequiresRestitution := m.restitution2412.stolenGoodsOrEquivalentReturned }
      ib2455 := { forbidsEnslavementAndHumanCommoditization := m.antiSlavery2414.forbidsBuyingSellingExchangingHumans }
      ib2456 := { dominionInseparableFromMoralAndFutureDuties := m.creation2415.boundedByNeighborAndFutureGenerations }
      ib2457 := { animalsEntrustedWithKindnessDuty := m.animalPastoral2416.owedHumanKindness
                  lawfulForJustSatisfactionOfNeeds := m.animalStewardship2417.lawfulForFoodClothingWorkLeisure }
      ib2458 := { churchJudgesEconomicMattersForRightsOrSalvation := m.churchJudgment2420.judgesEconomyWhenRightsOrSalvationRequire
                  temporalCommonGoodOrderedToSovereignGood := m.churchJudgment2420.ordersTemporalCommonGoodToSovereignGood }
      ib2459 := { personIsAuthorCenterGoalOfEconomicLife := m.serviceToPersons2426.servesWholePersonAndWholeCommunity
                  goodsMustReachAllViaJusticeAndCharity := b2459.goodsReachEveryoneViaJusticeAndCharity }
      ib2460 := { primordialValueFromPersonAuthorBeneficiary := m.workForMan2428.primordialValueFromHumanAuthorBeneficiary
                  participatesInCreation := m.humanWork2427.prolongsCreationAndConstitutesDuty
                  canBeRedemptiveInChrist := m.humanWork2427.canBeRedemptiveInUnionWithChrist }
      ib2461 := { trueDevelopmentConcernsWholePerson := m.serviceToPersons2426.servesWholePersonAndWholeCommunity
                  increasesAbilityToAnswerDivineVocation := b2461.increasesVocationResponse }
      ib2462 := { almsgivingWitnessesFraternalCharity := m.worksOfMercy2447.almsgivingIsChiefCharityWitness
                  almsgivingIsWorkOfJusticePleasingToGod := m.worksOfMercy2447.almsgivingIsWorkOfJustice }
      ib2463 := { anchor := lazarusPoorRecognitionAnchor2463
                  anchorIs2463 := h2463id
                  recognizesChristInSufferingPoor := m.biblicalMeasures2449.servingPoorAndSickServesJesus } },
    h2408Forb, hMortalDestr, h2401Cmd, h2402Dest, h2403Gift, h2408Forb, h2450g, h2409Rep,
    h2412Rest, h2414Slav, h2415Dom, h2416Kind, h2417Use, h2420Judg, h2420Sov, h2426Serv,
    h2459g, h2428Prim, h2427Prol, h2427Red, h2426Serv, h2461g, h2447Char, h2447Just,
    h2463id, h2449Serv⟩

/-! ### 6. Non-Degenerate Constructive Satisfiability Witness -/

private def sampleCreator : CreatorDomain :=
  { label := "GodCreator", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "HumanPerson", isFinite := true, isComposite := true, isTemporal := true,
    isSexDifferentiated := true, isFallible := true }

private def samplePrimaryCause : PrimaryCausality :=
  { creator := sampleCreator, exNihilo := true, sustainsInBeing := true,
    movesWithoutViolatingFreedom := true }

private def sampleCreationGoodness : CreationGoodness :=
  { primaryCause := samplePrimaryCause
    creatureNature := sampleCreature
    orderedByDivineWisdom := true
    everyCreatedNatureGood := true
    inStateOfJourneying := true
    permitsFreeConsentAndTrial := true }

private def sampleHumanNature : CompositeHumanNature :=
  { creatureProfile := sampleCreature
    hasMaterialBody := true
    hasSpiritualSoul := true
    soulIsFormOfBody := true
    formsSingleHumanNature := true
    soulOrigin := .immediateCreationByGod
    soulIsImmortal := true
    bodyReunitedAtResurrection := true
    spiritOrderedToSupernaturalEnd := true
    noDualityInSoul := true
    bodyIsGood := true }

private def sampleOriginalSin : OriginalSinTransmission :=
  { humanNature := sampleHumanNature
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

private def sampleMoralAct (lbl : String) (isEvil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isEvil
    conscience :=
      { attunedToObjectiveOrder := !isEvil
        invincibleIgnorance := false
        culpableNegligence := isEvil
        followsJudgmentInGoodFaith := !isEvil }
    object :=
      { objectLabel := lbl
        conformsToTrueGood := !isEvil
        intrinsicallyEvil := isEvil
        intrinsicallyDisordered := isEvil }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := lbl
                conformsToTrueGood := !isEvil
                orderedToUltimateEnd := !isEvil
                isIntrinsicallyEvil := isEvil }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def sampleSocialPrinciples : SocialJusticePrinciples :=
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

private def sampleSinGravity : SinGravity :=
  { Act := SinGravityKind
    mortalSample := .mortal
    venialSample := .venial
    distinctGravities := by intro h; cases h
    gravityOf := id
    mortalCheck := rfl
    venialCheck := rfl
    mortalDestroysSanctifyingGrace := true
    venialWoundsNotDestroysCharity := true
    mortalRequiresPenanceForOrdinaryRestoration := true
    noSinBeyondGodsMercyIfRepented := true
    kernelEval := fun
      | .mortal => sampleMoralAct "graveTheft" true
      | .venial => sampleMoralAct "slightWaste" false
      | .none => sampleMoralAct "honestLabor" false }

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

/-- Concrete non-degenerate witness inhabiting `SeventhCommandmentModel`. -/
def canonicalSeventhCommandmentModel : SeventhCommandmentModel :=
  { kernelSocial := sampleSocialPrinciples
    kernelSinGravity := sampleSinGravity
    kernelLawHierarchy := sampleLawHierarchy
    kernelCreator := sampleCreator
    kernelCreature := sampleCreature
    theftMoralAct := sampleMoralAct "theftUsurpation" true
    urgentNecessityMoralAct := sampleMoralAct "urgentSustenance" false
    unjustWageOrContributionAct := sampleMoralAct "withheldWageOrSocialSec" true
    almsgivingMoralAct := sampleMoralAct "almsgivingJustice" false
    overview2401 :=
      { forbidsUnjustTakingOrKeeping := true
        forbidsAnyWrongInGoods := true
        commandsJusticeAndCharityInGoods := true
        respectsUniversalDestination := true
        respectsPrivatePropertyRight := true
        ordersGoodsToGodAndCharity := true }
    destination2402 :=
      { creationGoodness := sampleCreationGoodness
        entrustedToCommonStewardship := true
        destinedForAllHumanity := true
        divisionSecuresLifeAgainstPovertyAndViolence := true
        appropriationSafeguardsFreedomAndDignity := true
        enablesBasicAndDependentNeeds := true
        fostersNaturalSolidarity := true }
    subordination2403 :=
      { economicMode := .privatePropertySubordinated
        justlyAcquiredPreservesOriginalCommonGift := true
        universalDestinationRemainsPrimordial := true
        commonGoodRequiresRespectingPropertyExercise := true
        subordinatedMode := rfl }
    stewardship2404 :=
      { regardsGoodsAsBenefitingOthersToo := true
        ownerActsAsStewardOfProvidence := true
        makesPropertyFruitful := true
        communicatesBenefitsToFamilyFirst := true }
    allocation2405 :=
      { goodKind := .productiveMaterial
        productiveGoodsServeGreatestNumber := true
        consumptionGoodsUsedWithModeration := true
        reservesBetterPartForGuestsSickPoor := true }
    regulation2406 :=
      { authorityHasRightToRegulate := true
        authorityHasDutyToRegulate := true
        regulationServesCommonGood := true }
    virtues2407 :=
      { temperanceModeratesAttachment := true
        justiceRendersNeighborsDue := true
        solidarityAppliesGoldenRuleAndChristGenerosity := true }
    theft2408 :=
      { forbidsUsurpationAgainstReasonableWill := true
        noTheftIfConsentPresumed := true
        noTheftIfRefusalContraryToReasonAndDestination := true
        urgentEssentialNeedPermitsUse := true
        theftKind := .usurpationTheft
        necessityKind := .urgentNecessityUse
        distinctFromTheft := by intro h; cases h }
    unjustForms2409 :=
      { prohibitsEvenOutsideCivilLaw := true
        offenseForbidden := fun _ => true
        allListedOffensesForbidden := fun _ => rfl
        willfulDamageRequiresReparation := true }
    contracts2410 :=
      { promisesMustBeKeptWhenJust := true
        morallyJustContractsStrictlyObserved := true
        coversCommercialRentalAndLaborContracts := true
        agreedAndExecutedInGoodFaith := true }
    justiceTriad2411 :=
      { commutative := .commutative
        legal := .legal
        distributive := .distributive
        commutativeNeLegal := by intro h; cases h
        legalNeDistributive := by intro h; cases h
        commutativeNeDistributive := by intro h; cases h
        commutativeRegulatesStrictExchangeRights := true
        commutativeEnablesOtherJusticeForms := true
        legalConcernsCitizenToCommunity := true
        distributiveConcernsCommunityToCitizens := true }
    restitution2412 :=
      { stolenGoodsOrEquivalentReturned := true
        legitimateLostProfitCompensated := true
        actorObliged := fun _ => true
        allParticipantsObligedProportionally := fun _ => rfl }
    gambling2413 :=
      { notIntrinsicallyAgainstJustice := true
        illicitWhenDeprivingEssentialNeeds := true
        passionRisksEnslavement := true
        cheatingOrUnfairWagersGraveUnlessSlight := true }
    antiSlavery2414 :=
      { forbidsEnslavementForAnyMotive := true
        forbidsBuyingSellingExchangingHumans := true
        forbidsReducingPersonsToProfitOrProduction := true
        affirmsBrotherlyPersonalDignity := true }
    creation2415 :=
      { resourcesDestinedForPastPresentFuture := fun _ => true
        allResourcesForCommonGood := fun _ => rfl
        dominionNotAbsolute := true
        boundedByNeighborAndFutureGenerations := true
        requiresReligiousRespectForCreation := true }
    animalPastoral2416 :=
      { anchor := animalProvidentialCareAnchor2416
        anchorMatches2416 := rfl
        animalsAreGodsCreaturesUnderProvidence := true
        owedHumanKindness := true
        saintlyGentlenessExemplified := true }
    animalStewardship2417 :=
      { entrustedToImageBearers := true
        lawfulForFoodClothingWorkLeisure := true
        experimentationAcceptableWithinLimitsForHumanLife := true }
    animalPriority2418 :=
      { forbidsNeedlessSufferingOrDeath := true
        humanMiseryReliefOutranksExcessAnimalSpending := true
        affectionDueOnlyToPersonsNotAnimals := true }
    gospelLight2419 :=
      { revelationIlluminatesSocialLaws := true
        proclaimsHumanDignityAndCommunionVocation := true
        teachesJusticeAndPeaceInDivineWisdom := true }
    churchJudgment2420 :=
      { judgesEconomyWhenRightsOrSalvationRequire := true
        distinctFromPoliticalAuthority := true
        ordersTemporalCommonGoodToSovereignGood := true
        inspiresRightAttitudeTowardGoods := true }
    doctrineDev2421 :=
      { emergedEncounteringIndustrialSociety := true
        addressesStateLaborOwnershipConsumerStructures := true
        attestsPermanentValueAndLivingTradition := true }
    doctrineArtic2422 :=
      { interpretsHistoryUnderHolySpiritAndRevelation := true
        moreAcceptedWhenFaithfulFollowIt := true }
    teachingTriad2423 :=
      { proposesReflectionPrinciples := true
        providesJudgmentCriteria := true
        givesActionGuidelines := true
        rejectsEconomicDeterminismOfPersons := true }
    profitCritique2424 :=
      { rejectsProfitAsExclusiveNormOrFinalEnd := true
        warnsMoneyIdolatryFuelsConflictAndAtheism := true
        rejectsSubordinatingRightsToCollectiveProduction := true
        forbidsReducingPersonsToProfitMeans := true }
    ideologyCritique2425 :=
      { endorsedRegime := .regulatedMarketForCommonGood
        endorsedIsRegulatedMarket := rfl
        rejectsCommunismSocialismTotalitarianism := true
        rejectsCapitalistIndividualismAndMarketAbsolutism := true
        marketCannotSatisfyAllHumanNeeds := true
        commendsReasonableMarketRegulationForCommonGood := true }
    serviceToPersons2426 :=
      { orderedToHumanNeedsNotMereGrowth := true
        servesWholePersonAndWholeCommunity := true
        operatesByProperMethodsWithinMoralLimits := true }
    humanWork2427 :=
      { proceedsFromImagoDeiPersons := true
        prolongsCreationAndConstitutesDuty := true
        honorsCreatorGiftsAndTalents := true
        canBeRedemptiveInUnionWithChrist := true
        meansOfSanctification := true }
    workForMan2428 :=
      { primordialValueFromHumanAuthorBeneficiary := true
        workIsForManNotManForWork := true
        providesMeansForSelfFamilyAndCommunity := true }
    initiative2429 :=
      { everyoneHasRightOfInitiative := true
        usesTalentsForSharedAbundanceAndJustFruit := true
        observesLegitimateCommonGoodRegulations := true }
    negotiation2430 :=
      { partnerIncluded := fun _ => true
        allPartnersRespectRightsAndDuties := fun _ => rfl
        reducesConflictsThroughNegotiation := true }
    stateTask2431 :=
      { requiresJuridicalInstitutionalFramework := true
        guaranteesFreedomPropertyCurrencyServices := true
        overseesHumanRightsInEconomy := true
        primaryResponsibilityInIndividualsAndGroups := true }
    enterprise2432 :=
      { accountableForEconomicAndEcologicalEffects := true
        considersGoodOfPersonsNotOnlyProfit := true
        profitsNecessaryForInvestmentAndJobs := true }
    employment2433 :=
      { noUnjustDiscrimination := fun _ => true
        allGroundsProtected := fun _ => rfl
        societyAssistsFindingEmployment := true }
    justWage2434 :=
      { justWageIsLegitimateFruitOfWork := true
        refusalOrWithholdingCanBeGraveInjustice := true
        accountsForNeedsAndContributions := true
        supportsDignifiedFamilyLivelihood := true
        merePartyAgreementInsufficient := true }
    strike2435 :=
      { legitimateWhenUnavoidableForProportionateGood := true
        unacceptableIfViolent := true
        unacceptableIfNonWorkOrAntiCommonGoodGoals := true }
    socialSec2436 :=
      { anchorNode := node2436
        anchorIs2436 := rfl
        restoredEditionPresent := rfl
        spanMatches269 := rfl
        withholdingMandatorySocialSecurityIsUnjust := true
        unemploymentWoundsHumanDignity := true
        unemploymentThreatensLifeEquilibrium := true
        unemploymentEntailsRisksForFamily := true }
    intlGap2437 :=
      { recognizesGlobalCapabilityAndResourceGap := true
        growthVsDebtAsymmetryNoted := true }
    globalSolidarity2438 :=
      { socialQuestionHasWorldwideDimension := true
        dismantlesPerverseDevelopmentMechanisms := true
        measureAdopted := fun _ => true
        allReformMeasuresIncluded := fun _ => rfl
        redefinesPrioritiesAndValueHierarchy := true }
    richNations2439 :=
      { graveDutyTowardDevelopingNations := true
        dutyInSolidarityAndCharity := true
        dutyInJusticeWhenResourcesUnderpaid := true }
    aidReform2440 :=
      { directAidAppropriateForImmediateCrises := true
        directAidAloneInsufficientForLastingSolution := true
        requiresInternationalInstitutionalReform := true
        supportsPoorNationsAndAgriculturalWorkers := true }
    development2441 :=
      { senseOfGodAndSelfAwarenessFundamental := true
        putsMaterialGoodsAtServiceOfFreedom := true
        reducesPovertyAndExploitation := true
        fostersCulturalRespectAndTranscendence := true }
    layVocation2442 :=
      { pastorRole := .pastoralMoralJudgment
        laityRole := .layPoliticalStructuring
        rolesDistinct := by intro h; cases h
        pastorsAvoidDirectPoliticalStructuring := true
        laityAnimateTemporalOrderWithGospel := true
        orderedToCommonGoodAndChurchTeaching := true }
    poorBlessing2443 :=
      { blessesAidersAndRebukesIndifference := true
        treatmentOfPoorCriterionOfJudgment := true
        preachingToPoorSignsChristsPresence := true }
    loveForPoor2444 :=
      { constantTraditionRootedInBeatitudes := true
        motivatesDutyToWorkToShare := true
        scopeCovered := fun _ => true
        coversAllPovertyDimensions := fun _ => rfl }
    wealthWarning2445 :=
      { incompatibleWithImmoderateLoveOfRiches := true
        fraudulentlyWithheldLaborerWagesCryOut := true
        luxuryAmidOppressionCondemned := true }
    debtOfJustice2446 :=
      { denyingSurplusShareWrongsPoor := true
        justiceMustBeSatisfiedBeforeGiftCharity := true
        aidingWantPaysDebtOfJustice := true }
    worksOfMercy2447 :=
      { spiritualIncluded := fun _ => true
        allSpiritualWorksIncluded := fun _ => rfl
        corporalIncluded := fun _ => true
        allCorporalWorksIncluded := fun _ => rfl
        almsgivingIsChiefCharityWitness := true
        almsgivingIsWorkOfJustice := true }
    misery2448 :=
      { originalSin := sampleOriginalSin
        miserySignsInheritedFrailtyAndSalvationNeed := true
        christIdentifiedWithLeastBrethren := true
        churchHoldsPreferentialLoveForPoor := true
        worksOfCharityRemainAlwaysIndispensable := true }
    biblicalMeasures2449 :=
      { otProtectionsJubileeNoUsuryTitheGlean := true
        jesusAffirmsPresenceInSufferingPoor := true
        servingPoorAndSickServesJesus := true }
    syncPropertyMode := rfl
    syncJustWage := rfl
    syncCreator := rfl
    syncCreature := rfl
    theftActDisordered := ⟨rfl, rfl⟩
    necessityActGood := ⟨rfl, rfl⟩
    wageActDisordered := ⟨rfl, rfl⟩
    almsActGood := ⟨rfl, rfl⟩ }

theorem canonicalIB2450Bridge : IB2450Bridge canonicalSeventhCommandmentModel :=
  { mortalTheftExcludesFromKingdom := fun _ _ => rfl }

def canonicalIB2459Bridge : IB2459Bridge canonicalSeventhCommandmentModel :=
  { goodsReachEveryoneViaJusticeAndCharity := true
    destinationAndPersonsEntailReachAll := fun _ _ => rfl }

def canonicalIB2461Bridge : IB2461Bridge canonicalSeventhCommandmentModel :=
  { increasesVocationResponse := true
    developmentEnablesVocation := fun _ => rfl }

theorem canonicalIB2463Bridge : IB2463Bridge canonicalSeventhCommandmentModel :=
  { pastoralIdentificationWithLeast := fun _ _ => rfl }

/-- Non-degenerate satisfiability proof for `SeventhCommandmentModel` and all key distinctions. -/
theorem canonical_seventhCommandment_satisfiable :
    canonicalSeventhCommandmentModel.isCanonical = true ∧
    canonicalSeventhCommandmentModel.kernelSocial.propertyMode ≠ .absolutePropertyUnbounded ∧
    canonicalSeventhCommandmentModel.kernelSocial.propertyMode ≠ .universalDestination ∧
    canonicalSeventhCommandmentModel.theftMoralAct.evaluateObjective = .morallyEvil ∧
    canonicalSeventhCommandmentModel.urgentNecessityMoralAct.evaluateObjective = .morallyGood ∧
    canonicalSeventhCommandmentModel.unjustWageOrContributionAct.evaluateObjective ≠
      canonicalSeventhCommandmentModel.almsgivingMoralAct.evaluateObjective ∧
    canonicalSeventhCommandmentModel.justiceTriad2411.commutative ≠
      canonicalSeventhCommandmentModel.justiceTriad2411.legal ∧
    canonicalSeventhCommandmentModel.layVocation2442.pastorRole ≠
      canonicalSeventhCommandmentModel.layVocation2442.laityRole ∧
    canonicalSeventhCommandmentModel.socialSec2436.anchorNode.editionNote.isSome = true ∧
    canonicalSeventhCommandmentModel.socialSec2436.withholdingMandatorySocialSecurityIsUnjust = true := by
  have hcanon : canonicalSeventhCommandmentModel.isCanonical = true := rfl
  have hblk := seventh_blocks_absolutism_and_collectivism canonicalSeventhCommandmentModel
  have hthf := theft_vs_urgent_necessity_separated canonicalSeventhCommandmentModel
  have hwag := unjust_wage_and_contribution_objectively_evil canonicalSeventhCommandmentModel
  have hjus := justice_triad_pairwise_distinct canonicalSeventhCommandmentModel
  have h2436 := restored_2436_verified canonicalSeventhCommandmentModel hcanon
  exact ⟨hcanon, hblk.1, hblk.2.1, hthf.1, hthf.2.1, hwag.2.2, hjus.1,
    pastors_and_laity_distinct_roles canonicalSeventhCommandmentModel,
    h2436.2.1, h2436.2.2.2.1⟩

/-- Direct end-to-end instantiation verifying all 14 *In Brief* summaries of block `B67`. -/
theorem canonical_inBriefB67_verified :
    ∃ bundle : InBriefB67Bundle,
      bundle.ib2450.prohibitsStealing = true ∧
      bundle.ib2452.privatePropertyDoesNotAbolishDestination = true ∧
      bundle.ib2454.commutativeJusticeRequiresRestitution = true ∧
      bundle.ib2455.forbidsEnslavementAndHumanCommoditization = true ∧
      bundle.ib2458.temporalCommonGoodOrderedToSovereignGood = true ∧
      bundle.ib2459.goodsMustReachAllViaJusticeAndCharity = true ∧
      bundle.ib2460.canBeRedemptiveInChrist = true ∧
      bundle.ib2461.increasesAbilityToAnswerDivineVocation = true ∧
      bundle.ib2462.almsgivingIsWorkOfJusticePleasingToGod = true ∧
      bundle.ib2463.anchor.node.cccId = 2463 ∧
      bundle.ib2463.recognizesChristInSufferingPoor = true := by
  obtain ⟨bundle, h⟩ := inBriefB67_complete_entailment canonicalSeventhCommandmentModel rfl
    canonicalIB2450Bridge canonicalIB2459Bridge canonicalIB2461Bridge canonicalIB2463Bridge
  exact ⟨bundle, h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end FormalCCC.BlindA.Pillar3.SeventhCommandment
