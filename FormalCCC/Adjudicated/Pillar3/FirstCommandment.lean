import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.FirstCommandment
import FormalCCC.ImplicitPremises.Pillar3.FirstCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_17_FirstCommandment`
(`CCC 2083..2141`, Tier 2, `inBriefBlock_61` / `B61`):
- Independently audits `FormalCCC.BlindA.Pillar3.FirstCommandment` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, `FormalCCC.Kernel.MoralLawExt`, and
  `FormalCCC.Kernel.Pastoral`.
- Covers all `59 / 59` paragraphs (`2083` prologue + `2084..2132` body +
  `2133..2141` *In Brief*; primary registers `R1=8, R2=1, R3=47, R4=3`).
- Hardens Track A:
  1. Separates unconstrained `CanonicalFirstCommandmentModel : Type 1` from
     `CanonicalFirstCommandmentBody : Prop` for upfront counterfeit-satisfiability
     in Stage 3 mutants.
  2. Promotes all nine `B61` bridges (`IP-2280 .. IP-2288`) into cataloged
     implicit-premise structures with constructive non-redundancy
     countermodels, leaving all bridge target predicates unconstrained in `Body`.
  3. Verifies all `59` `secondaryRegisters` entries and all `38` non-empty
     `marginCrossRefs` lists alongside `inBriefBlock_61`.
  4. Anchors all `3` `R4_PASTORAL` paragraphs (`2097, 2100, 2130`) without
     vacuous `True` theorems.
  5. Exposes `Ω₀`-compatible singleton fields (`creator`, `creature`,
     `hypostaticUnion` from `CreedExt`, `cooperation`, `supernaturalLife`,
     `Person`, `Act`, `toKernelAct`) plus decoupled person ledger predicates
     for exact `= rfl` projection in Stage 3.
  6. Proves lossless projection into `BlindA`'s `FirstCommandmentSystem`.
-/

namespace FormalCCC.Adjudicated.Pillar3.FirstCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.FirstCommandment

/-! ## Section 0: Re-Exported Domain Taxonomies -/

abbrev FaithSinKind := FormalCCC.BlindA.Pillar3.FirstCommandment.FaithSinKind
abbrev FaithDutySpec := FormalCCC.BlindA.Pillar3.FirstCommandment.FaithDutySpec
abbrev FaithOffenseCase := FormalCCC.BlindA.Pillar3.FirstCommandment.FaithOffenseCase
abbrev HopeSinKind := FormalCCC.BlindA.Pillar3.FirstCommandment.HopeSinKind
abbrev CharitySinKind := FormalCCC.BlindA.Pillar3.FirstCommandment.CharitySinKind
abbrev CharityDutySpec := FormalCCC.BlindA.Pillar3.FirstCommandment.CharityDutySpec
abbrev PrayerFormKind := FormalCCC.BlindA.Pillar3.FirstCommandment.PrayerFormKind
abbrev PromiseSacramentKind := FormalCCC.BlindA.Pillar3.FirstCommandment.PromiseSacramentKind
abbrev ReligionActKind := FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionActKind
abbrev VowSpec := FormalCCC.BlindA.Pillar3.FirstCommandment.VowSpec
abbrev ReligiousDutyAndLiberty :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.ReligiousDutyAndLiberty
abbrev ReligionDefectMode := FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionDefectMode
abbrev IdolatryTarget := FormalCCC.BlindA.Pillar3.FirstCommandment.IdolatryTarget
abbrev ProvidenceAttitude := FormalCCC.BlindA.Pillar3.FirstCommandment.ProvidenceAttitude
abbrev DivinationPractice := FormalCCC.BlindA.Pillar3.FirstCommandment.DivinationPractice
abbrev MagicPractice := FormalCCC.BlindA.Pillar3.FirstCommandment.MagicPractice
abbrev IrreligionSinKind := FormalCCC.BlindA.Pillar3.FirstCommandment.IrreligionSinKind
abbrev MinisterialOfferingConfig :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.MinisterialOfferingConfig
abbrev AtheismForm := FormalCCC.BlindA.Pillar3.FirstCommandment.AtheismForm
abbrev AgnosticismForm := FormalCCC.BlindA.Pillar3.FirstCommandment.AgnosticismForm
abbrev OTImageSymbolKind := FormalCCC.BlindA.Pillar3.FirstCommandment.OTImageSymbolKind
abbrev WorshipActKind := FormalCCC.BlindA.Pillar3.FirstCommandment.WorshipActKind
abbrev ImageTargetKind := FormalCCC.BlindA.Pillar3.FirstCommandment.ImageTargetKind
abbrev isPermissibleImageAct := FormalCCC.BlindA.Pillar3.FirstCommandment.isPermissibleImageAct

/-! ## Section 1: Cluster `B61` Alignment, Pastoral Anchors & Metadata Verification -/

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Verified cluster descriptor for `P3_17_FirstCommandment` (`CCC 2083..2141`).
-/
def adjClusterRef_P3_17 : ClusterRef :=
  { clusterId := "P3_17_FirstCommandment"
    pillar := 3
    startId := 2083
    endId := 2141
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Ordered slice of all `59` structural nodes (`CCC 2083..2141`) spanning
`p3Chunk07[42..49]`, `p3Chunk08[0..49]`, and `p3Chunk09[0]`.
-/
def adjFirstCommandmentNodes : List ParagraphNode :=
  p3Chunk07.drop 42 ++ p3Chunk08 ++ p3Chunk09.take 1

/--
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2097` (sourced from `p3Chunk08`).
-/
def adjPastoralAnchor_2097 : PastoralAnchor :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.firstCmdPastoral2097

/--
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2100` (sourced from `p3Chunk08`).
-/
def adjPastoralAnchor_2100 : PastoralAnchor :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.firstCmdPastoral2100

/--
@provenance ccc_id=2130 span=0..234 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2130` (sourced from `p3Chunk08`).
-/
def adjPastoralAnchor_2130 : PastoralAnchor :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.firstCmdPastoral2130

/--
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
@provenance ccc_id=2130 span=0..234 register=R4_PASTORAL
Non-vacuous verification of all three `R4_PASTORAL` structural anchors (`2097, 2100, 2130`).
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_2097.node.cccId = 2097 ∧
    adjPastoralAnchor_2097.span.spanEnd = 430 ∧
    adjPastoralAnchor_2100.node.cccId = 2100 ∧
    adjPastoralAnchor_2100.span.spanEnd = 566 ∧
    adjPastoralAnchor_2130.node.cccId = 2130 ∧
    adjPastoralAnchor_2130.span.spanEnd = 234 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Expected `secondaryRegisters` sequence for all `59` paragraphs `CCC 2083..2141`. -/
private def expectedP3_17SecondaryRegs : List (List LogicalRegister) :=
  [[.R4_PASTORAL], [], [.R3_DEONTIC], [.R3_DEONTIC], [.R1_ONTOLOGY], [], [.R2_SACRAMENTAL],
   [], [], [], [], [], [], [.R1_ONTOLOGY], [.R1_ONTOLOGY, .R3_DEONTIC], [.R4_PASTORAL],
   [.R2_SACRAMENTAL], [.R2_SACRAMENTAL, .R3_DEONTIC], [.R2_SACRAMENTAL], [.R2_SACRAMENTAL],
   [.R2_SACRAMENTAL], [], [], [.R1_ONTOLOGY], [], [], [], [], [.R2_SACRAMENTAL], [], [],
   [.R1_ONTOLOGY], [.R4_PASTORAL], [], [], [], [], [.R2_SACRAMENTAL], [.R2_SACRAMENTAL],
   [.R3_DEONTIC], [.R1_ONTOLOGY], [.R1_ONTOLOGY], [.R1_ONTOLOGY], [.R3_DEONTIC], [.R3_DEONTIC],
   [.R1_ONTOLOGY], [.R3_DEONTIC], [.R1_ONTOLOGY], [.R2_SACRAMENTAL],
   [.R2_SACRAMENTAL, .R4_PASTORAL], [.R4_PASTORAL], [], [.R4_PASTORAL], [], [], [],
   [.R2_SACRAMENTAL], [.R1_ONTOLOGY], [.R2_SACRAMENTAL]]

/-- Expected non-empty `(cccId, marginCrossRefs)` pairs (`38` entries) in `CCC 2083..2141`. -/
private def expectedP3_17NonEmptyXrefs : List (Nat × List Nat) :=
  [(2083, [199, 367]), (2084, [2057, 398]), (2085, [1701, 200]), (2086, [2061, 212]),
   (2087, [143]), (2088, [157]), (2089, [162, 817]), (2090, [1817, 1818, 1819, 1820, 1821, 1996]),
   (2091, [1864]), (2092, [2732]), (2093, [1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829]),
   (2094, [2303, 2733]), (2095, [1807]), (2096, [2628]), (2097, [2807]), (2098, [2558, 2742]),
   (2099, [613]), (2100, [2711, 614, 618]), (2101, [1064, 1237]), (2103, [1973, 914]),
   (2104, [2467, 851]), (2105, [854, 898]), (2106, [160, 1738, 1782]), (2108, [1740]),
   (2109, [1906, 2244]), (2112, [210]), (2113, [2289, 2473, 2534, 398]), (2115, [305]),
   (2119, [2088, 394]), (2120, [1374]), (2121, [1578]), (2123, [29]), (2125, [1735]),
   (2126, [154, 396]), (2127, [36]), (2128, [1036]),
   (2129, [1159, 1160, 1161, 1162, 2500, 300]), (2131, [476])]

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2084 span=0..421 register=R3_DEONTIC
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2086 span=0..590 register=R1_ONTOLOGY
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2088 span=0..544 register=R3_DEONTIC
@provenance ccc_id=2089 span=0..437 register=R3_DEONTIC
@provenance ccc_id=2090 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2091 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2092 span=0..276 register=R3_DEONTIC
@provenance ccc_id=2093 span=0..215 register=R3_DEONTIC
@provenance ccc_id=2094 span=0..716 register=R3_DEONTIC
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2096 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
@provenance ccc_id=2098 span=0..361 register=R3_DEONTIC
@provenance ccc_id=2099 span=0..222 register=R3_DEONTIC
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
@provenance ccc_id=2101 span=0..403 register=R3_DEONTIC
@provenance ccc_id=2102 span=0..433 register=R3_DEONTIC
@provenance ccc_id=2103 span=0..615 register=R3_DEONTIC
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2105 span=0..810 register=R3_DEONTIC
@provenance ccc_id=2106 span=0..527 register=R3_DEONTIC
@provenance ccc_id=2107 span=0..280 register=R3_DEONTIC
@provenance ccc_id=2108 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2109 span=0..440 register=R3_DEONTIC
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2111 span=0..441 register=R3_DEONTIC
@provenance ccc_id=2112 span=0..490 register=R3_DEONTIC
@provenance ccc_id=2113 span=0..565 register=R3_DEONTIC
@provenance ccc_id=2114 span=0..320 register=R3_DEONTIC
@provenance ccc_id=2115 span=0..310 register=R3_DEONTIC
@provenance ccc_id=2116 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2117 span=0..713 register=R3_DEONTIC
@provenance ccc_id=2118 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2119 span=0..474 register=R3_DEONTIC
@provenance ccc_id=2120 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2121 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2124 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
@provenance ccc_id=2126 span=0..375 register=R1_ONTOLOGY
@provenance ccc_id=2127 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2128 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2130 span=0..234 register=R4_PASTORAL
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Full structural verification of `inBriefBlock_61` (`B61`), exact `59`-node IDs
(`2083..2141`), primary register counts (`8 R1, 1 R2, 47 R3, 3 R4`), all `59`
`secondaryRegisters` entries, and all `38` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B61_aligned :
    adjClusterRef_P3_17.isValid = true ∧
    inBriefBlock_61.blockId = "B61" ∧
    inBriefBlock_61.pillar = 3 ∧
    blockValid inBriefBlock_61 = true ∧
    inBriefBlock_61.isCrossArticle = false ∧
    inBriefBlock_61.bodyIds = List.range' 2084 49 ∧
    inBriefBlock_61.inBriefIds = List.range' 2133 9 ∧
    adjFirstCommandmentNodes.length = 59 ∧
    adjFirstCommandmentNodes.map (·.cccId) = List.range' 2083 59 ∧
    adjFirstCommandmentNodes.all nodeValid = true ∧
    adjFirstCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 8 ∧
    adjFirstCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    adjFirstCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 47 ∧
    adjFirstCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjFirstCommandmentNodes.map (·.secondaryRegisters) = expectedP3_17SecondaryRegs ∧
    (adjFirstCommandmentNodes.filter (fun n => !n.marginCrossRefs.isEmpty)).map
      (fun n => (n.cccId, n.marginCrossRefs)) = expectedP3_17NonEmptyXrefs := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Unconstrained carrier model for `P3_17_FirstCommandment`. Contains NO doctrinal
proof fields so Stage 3 mutant refutations can construct explicit counterfeit
`M_heretic` instances without `CanonicalFirstCommandmentBody`. Every singleton
and carrier type matches `FormalCCC.Models.CanonicalUniverse.Ω₀` for exact
`= rfl` projection (including `hypostaticUnion : HypostaticUnion` from
`FormalCCC.Kernel.CreedExt` for Nicaea II sacred images).
-/
structure CanonicalFirstCommandmentModel : Type 1 where
  -- Shared `Ω₀` singletons
  creator : CreatorDomain
  creature : CreatureDomain
  hypostaticUnion : HypostaticUnion
  cooperation : GraceFreeWillCooperation
  supernaturalLife : SupernaturalLife
  -- Shared `Ω₀` carriers & decoupled person ledger predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personIsInvinciblyIgnorant : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- 2083..2086: Monotheistic foundations
  godLovesFirst : Bool
  oneTrueGodOnly : Bool
  savingActionRevealsGod : Bool
  manReflectsDivineImage : Bool
  unchangingFaithfulJust : Bool
  almightyMercifulBeneficent : Bool
  groundsTheologicalVirtues : Bool
  -- 2087..2094: Theological virtues triad
  faithDuty : FaithDutySpec
  manCannotRespondByOwnPowersAlone : Bool
  expectsDivineBlessingAndBeatificVision : Bool
  fearsOffendingDivineLove : Bool
  despairViolatesGoodnessJusticeMercy : Bool
  rejectsSelfSavingPresumption : Bool
  rejectsMercyWithoutConversionPresumption : Bool
  charityDuty : CharityDutySpec
  informMoralVirtues : Bool
  coversAllThreeVirtues : TheologicalVirtueKind → Bool
  -- 2095..2103: Virtue of religion & pastoral anchors (2097, 2100)
  justiceRendersDueToGod : Bool
  adorationIsFirstAct : Bool
  adorationAnchor2097 : PastoralAnchor
  prayerIndispensableForObedience : Bool
  prayerFormsCovered : PrayerFormKind → Bool
  outwardSacrificeNeedsInteriorHeart : Bool
  christsCrossIsOnlyPerfectSacrifice : Bool
  sacrificeAnchor2100 : PastoralAnchor
  sacramentalPromisesCovered : PromiseSacramentKind → Bool
  exemplarVow : VowSpec
  evangelicalCounselsExemplary : Bool
  dispensationAllowedWithProportionateReason : Bool
  -- 2104..2109: Worship duty & religious liberty
  dutyAndLiberty : ReligiousDutyAndLiberty
  -- 2110..2122: Superstition, idolatry, divination, magic, irreligion & simony
  superstitionIsExcess : Bool
  irreligionIsDefect : Bool
  magicViewOfExternalSignsIsSuperstition : Bool
  polytheismRejected : Bool
  idolatryIncompatibleWithCommunion : Bool
  idolatryTargetsForbidden : IdolatryTarget → Bool
  godAloneOwnsFutureProvidence : Bool
  allDivinationRejected : DivinationPractice → Bool
  allMagicGravelyContrary : MagicPractice → Bool
  magicEvenForHealingEndIsEvil : Bool
  irreligionForbidden : IrreligionSinKind → Bool
  sacrilegeAggravatedAgainstEucharist : Bool
  spiritualGoodsNotPurchasable : Bool
  authorizedOfferingsSupportMinistersWithoutExcludingPoor : Bool
  offeringConfig : MinisterialOfferingConfig
  -- 2123..2128: Atheism & agnosticism
  atheismIsSinAgainstReligion : Bool
  imputabilityCanBeDiminishedByCircumstances : Bool
  believersWitnessCanObscureGod : Bool
  dignityGroundedInGodNotOpposed : Bool
  exaggeratedAutonomyDistorted : Bool
  agnosticismCanSearchYetOftenPracticalAtheism : Bool
  atheismFormsDistinguished : AtheismForm → Bool
  agnosticismFormsDistinguished : AgnosticismForm → Bool
  -- 2129..2132: Sacred images & pastoral anchor (2130)
  otTranscendenceForbadeDirectDivineRepresentation : Bool
  otAnchor2130 : PastoralAnchor
  otSymbols : List OTImageSymbolKind
  otFulfillmentIds : List Nat
  nicaea787JustifiedVeneration : Bool
  newEconomyGroundedInIncarnation : Bool
  honorPassesToPrototype : Bool
  directedToPrototypeNotMaterialThing : Bool
  adorationReservedToGodAlone : Bool
  -- Unconstrained B61 bridge targets (NOT locked in CanonicalFirstCommandmentBody)
  firstCommandmentSumsDutyToGodAsSupremeEnd : Prop
  theologicalVirtuesUnifiedInFirstCommandment : Prop
  religionActsConstituteUnifiedWorshipDuty : Prop
  socialWorshipExtendsPersonalDutyWithoutCoercion : Prop
  civilReligiousLibertyBoundedPublicRight : Prop
  superstitionUmbrellaCapturesDeviations : Prop
  irreligionDefectUnifiesTemptingSacrilegeSimony : Prop
  atheismAlwaysObjectivelyOpposesReligion : Prop
  incarnationJustifiesDuliaNotMaterialLatria : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 2083..2132`) -/

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Frozen doctrinal body constraints covering every literal assertion of `CCC 2083..2132`,
Kernel canonicity (`Creator`, `Creature`, `HypostaticUnion`, `GraceFreeWillCooperation`,
`SupernaturalLife`), and all three `R4_PASTORAL` anchor matches (`2097, 2100, 2130`).
All nine `B61` *In Brief* extension predicates (`IP-2280 .. IP-2288`) stay unconstrained here.
-/
structure CanonicalFirstCommandmentBody (M : CanonicalFirstCommandmentModel) : Prop where
  -- Kernel canonicity & cross-singleton coherence
  creatorInfinite : M.creator.isInfinite = true
  creatorSimple : M.creator.isSimple = true
  creatorEternal : M.creator.isEternal = true
  creatureFinite : M.creature.isFinite = true
  hypostaticCanonical : M.hypostaticUnion.isCanonical = true
  hypostaticDivineMatchesCreator : M.hypostaticUnion.divineSpec.creator = M.creator
  cooperationGraceMatchesLife : M.cooperation.grace = M.supernaturalLife.grace
  supernaturalLifeActive : M.supernaturalLife.isActive = true
  -- Non-degenerate person domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  -- 2083..2086
  h2083_2086 :
    M.godLovesFirst = true ∧
    M.oneTrueGodOnly = true ∧
    M.savingActionRevealsGod = true ∧
    M.manReflectsDivineImage = true ∧
    M.unchangingFaithfulJust = true ∧
    M.almightyMercifulBeneficent = true ∧
    M.groundsTheologicalVirtues = true
  -- 2087..2094
  h2087_2094 :
    M.faithDuty.isCanonical = true ∧
    M.cooperation.grace.gratuitouslyGiven = true ∧
    M.manCannotRespondByOwnPowersAlone = true ∧
    M.expectsDivineBlessingAndBeatificVision = true ∧
    M.fearsOffendingDivineLove = true ∧
    M.despairViolatesGoodnessJusticeMercy = true ∧
    M.rejectsSelfSavingPresumption = true ∧
    M.rejectsMercyWithoutConversionPresumption = true ∧
    M.charityDuty.isCanonical = true ∧
    M.informMoralVirtues = true ∧
    M.coversAllThreeVirtues .faith = true ∧
    M.coversAllThreeVirtues .hope = true ∧
    M.coversAllThreeVirtues .charity = true
  -- 2095..2103
  h2095_2103 :
    M.justiceRendersDueToGod = true ∧
    M.adorationIsFirstAct = true ∧
    M.adorationAnchor2097.node.cccId = 2097 ∧
    M.prayerIndispensableForObedience = true ∧
    M.prayerFormsCovered .praise = true ∧
    M.prayerFormsCovered .thanksgiving = true ∧
    M.prayerFormsCovered .intercession = true ∧
    M.prayerFormsCovered .petition = true ∧
    M.outwardSacrificeNeedsInteriorHeart = true ∧
    M.christsCrossIsOnlyPerfectSacrifice = true ∧
    M.sacrificeAnchor2100.node.cccId = 2100 ∧
    M.sacramentalPromisesCovered .baptism = true ∧
    M.sacramentalPromisesCovered .confirmation = true ∧
    M.sacramentalPromisesCovered .matrimony = true ∧
    M.sacramentalPromisesCovered .holyOrders = true ∧
    M.exemplarVow.isValid = true ∧
    M.evangelicalCounselsExemplary = true ∧
    M.dispensationAllowedWithProportionateReason = true
  -- 2104..2109
  h2104_2109 : M.dutyAndLiberty.isCanonical = true
  -- 2110..2122
  h2110_2122 :
    M.superstitionIsExcess = true ∧
    M.irreligionIsDefect = true ∧
    M.magicViewOfExternalSignsIsSuperstition = true ∧
    M.polytheismRejected = true ∧
    M.idolatryIncompatibleWithCommunion = true ∧
    (∀ t : IdolatryTarget, M.idolatryTargetsForbidden t = true) ∧
    M.godAloneOwnsFutureProvidence = true ∧
    (∀ p : DivinationPractice, M.allDivinationRejected p = true) ∧
    (∀ m : MagicPractice, M.allMagicGravelyContrary m = true) ∧
    M.magicEvenForHealingEndIsEvil = true ∧
    (∀ s : IrreligionSinKind, M.irreligionForbidden s = true) ∧
    M.sacrilegeAggravatedAgainstEucharist = true ∧
    M.spiritualGoodsNotPurchasable = true ∧
    M.authorizedOfferingsSupportMinistersWithoutExcludingPoor = true ∧
    M.offeringConfig.isLegitimateOffering = true
  -- 2123..2128
  h2123_2128 :
    M.atheismIsSinAgainstReligion = true ∧
    M.imputabilityCanBeDiminishedByCircumstances = true ∧
    M.believersWitnessCanObscureGod = true ∧
    M.dignityGroundedInGodNotOpposed = true ∧
    M.exaggeratedAutonomyDistorted = true ∧
    M.agnosticismCanSearchYetOftenPracticalAtheism = true ∧
    (∀ f : AtheismForm, M.atheismFormsDistinguished f = true) ∧
    (∀ g : AgnosticismForm, M.agnosticismFormsDistinguished g = true)
  -- 2129..2132
  h2129_2132 :
    M.otTranscendenceForbadeDirectDivineRepresentation = true ∧
    M.otAnchor2130.node.cccId = 2130 ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.OTImageSymbolKind.bronzeSerpent ∈ M.otSymbols ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.OTImageSymbolKind.arkOfCovenant ∈ M.otSymbols ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.OTImageSymbolKind.cherubim ∈ M.otSymbols ∧
    M.otFulfillmentIds.all validParagraphId = true ∧
    M.nicaea787JustifiedVeneration = true ∧
    M.newEconomyGroundedInIncarnation = true ∧
    M.honorPassesToPrototype = true ∧
    M.directedToPrototypeNotMaterialThing = true ∧
    M.adorationReservedToGodAlone = true

/-! ## Section 4: Frozen *In Brief* `B61` Predicates (`CCC 2133..2141`) -/

/-- @provenance ccc_id=2133 span=0..117 register=R3_DEONTIC -/
structure InBrief2133_Core (M : CanonicalFirstCommandmentModel) : Prop where
  oneTrueGod : M.oneTrueGodOnly = true
  godLovesFirst : M.godLovesFirst = true
  lovesGodAboveAll : M.charityDuty.lovesGodAboveAllThings = true

/-- @provenance ccc_id=2133 span=0..117 register=R3_DEONTIC -/
structure InBrief2133_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2133_Core M where
  sumsDutyToSupremeEnd : M.firstCommandmentSumsDutyToGodAsSupremeEnd

/-- @provenance ccc_id=2134 span=0..100 register=R3_DEONTIC -/
structure InBrief2134_Core (M : CanonicalFirstCommandmentModel) : Prop where
  faithCovered : M.coversAllThreeVirtues .faith = true
  hopeCovered : M.coversAllThreeVirtues .hope = true
  charityCovered : M.coversAllThreeVirtues .charity = true
  faithDuty : M.faithDuty.obligationToBelieveAndWitness = true
  hopeDuty : M.expectsDivineBlessingAndBeatificVision = true
  charityDuty : M.charityDuty.lovesGodAboveAllThings = true

/-- @provenance ccc_id=2134 span=0..100 register=R3_DEONTIC -/
structure InBrief2134_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2134_Core M where
  triadUnified : M.theologicalVirtuesUnifiedInFirstCommandment

/-- @provenance ccc_id=2135 span=0..256 register=R3_DEONTIC -/
structure InBrief2135_Core (M : CanonicalFirstCommandmentModel) : Prop where
  adorationFirst : M.adorationIsFirstAct = true
  prayerIndispensable : M.prayerIndispensableForObedience = true
  sacrificeInterior : M.outwardSacrificeNeedsInteriorHeart = true
  vowValid : M.exemplarVow.isValid = true

/-- @provenance ccc_id=2135 span=0..256 register=R3_DEONTIC -/
structure InBrief2135_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2135_Core M where
  unifiedWorshipDuty : M.religionActsConstituteUnifiedWorshipDuty

/-- @provenance ccc_id=2136 span=0..97 register=R3_DEONTIC -/
structure InBrief2136_Core (M : CanonicalFirstCommandmentModel) : Prop where
  individualDuty : M.dutyAndLiberty.individualWorshipDuty = true
  socialDuty : M.dutyAndLiberty.socialWorshipDuty = true

/-- @provenance ccc_id=2136 span=0..97 register=R3_DEONTIC -/
structure InBrief2136_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2136_Core M where
  socialWithoutCoercion : M.socialWorshipExtendsPersonalDutyWithoutCoercion

/-- @provenance ccc_id=2137 span=0..96 register=R3_DEONTIC -/
structure InBrief2137_Core (M : CanonicalFirstCommandmentModel) : Prop where
  freeProfession : M.dutyAndLiberty.freeFromCoercionInPrivateAndPublic = true
  naturalCivilImmunity : M.dutyAndLiberty.isNaturalCivilImmunity = true
  notLicenseForError : M.dutyAndLiberty.isMoralLicenseForError = false
  limitsByCommonGood : M.dutyAndLiberty.limitsSetByCommonGoodAndMoralOrder = true

/-- @provenance ccc_id=2137 span=0..96 register=R3_DEONTIC -/
structure InBrief2137_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2137_Core M where
  boundedPublicRight : M.civilReligiousLibertyBoundedPublicRight

/-- @provenance ccc_id=2138 span=0..157 register=R3_DEONTIC -/
structure InBrief2138_Core (M : CanonicalFirstCommandmentModel) : Prop where
  superstitionFlag : M.magicViewOfExternalSignsIsSuperstition = true
  idolatryIncompatible : M.idolatryIncompatibleWithCommunion = true
  allIdolatryForbidden : ∀ t : IdolatryTarget, M.idolatryTargetsForbidden t = true
  allDivinationRejected : ∀ p : DivinationPractice, M.allDivinationRejected p = true
  allMagicContrary : ∀ m : MagicPractice, M.allMagicGravelyContrary m = true

/-- @provenance ccc_id=2138 span=0..157 register=R3_DEONTIC -/
structure InBrief2138_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2138_Core M where
  superstitionUmbrella : M.superstitionUmbrellaCapturesDeviations

/-- @provenance ccc_id=2139 span=0..112 register=R3_DEONTIC -/
structure InBrief2139_Core (M : CanonicalFirstCommandmentModel) : Prop where
  allIrreligionForbidden : ∀ s : IrreligionSinKind, M.irreligionForbidden s = true
  sacrilegeAggravated : M.sacrilegeAggravatedAgainstEucharist = true
  notPurchasable : M.spiritualGoodsNotPurchasable = true

/-- @provenance ccc_id=2139 span=0..112 register=R3_DEONTIC -/
structure InBrief2139_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2139_Core M where
  irreligionUnified : M.irreligionDefectUnifiesTemptingSacrilegeSimony

/-- @provenance ccc_id=2140 span=0..96 register=R3_DEONTIC -/
structure InBrief2140_Core (M : CanonicalFirstCommandmentModel) : Prop where
  atheismSin : M.atheismIsSinAgainstReligion = true
  imputabilityDiminishable : M.imputabilityCanBeDiminishedByCircumstances = true

/-- @provenance ccc_id=2140 span=0..96 register=R3_DEONTIC -/
structure InBrief2140_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2140_Core M where
  alwaysObjectivelyOpposed : M.atheismAlwaysObjectivelyOpposesReligion

/-- @provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY -/
structure InBrief2141_Core (M : CanonicalFirstCommandmentModel) : Prop where
  nicaeaJustified : M.nicaea787JustifiedVeneration = true
  incarnationGrounded : M.newEconomyGroundedInIncarnation = true
  duliaPermitted : isPermissibleImageAct .venerateDulia .christIncarnate = true
  latriaForbidden : isPermissibleImageAct .adoreLatria .christIncarnate = false
  passesToPrototype : M.honorPassesToPrototype = true

/-- @provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY -/
structure InBrief2141_Full (M : CanonicalFirstCommandmentModel) : Prop
    extends InBrief2141_Core M where
  duliaNotMaterialLatria : M.incarnationJustifiesDuliaNotMaterialLatria

/--
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Joint *In Brief* `B61` summary predicate bundle (`CCC 2133..2141`).
-/
structure FirstCommandmentInBriefPredicates (M : CanonicalFirstCommandmentModel) : Prop where
  ib2133 : InBrief2133_Full M
  ib2134 : InBrief2134_Full M
  ib2135 : InBrief2135_Full M
  ib2136 : InBrief2136_Full M
  ib2137 : InBrief2137_Full M
  ib2138 : InBrief2138_Full M
  ib2139 : InBrief2139_Full M
  ib2140 : InBrief2140_Full M
  ib2141 : InBrief2141_Full M

/-! ## Section 5: Direct & `IP`-Bridged `B61` Entailment Theorems -/

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2093 span=0..215 register=R3_DEONTIC
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
Direct core entailment of `CCC 2133`.
-/
theorem body_directly_entails_inBrief2133_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2133_Core M := by
  have hc := hB.h2087_2094.2.2.2.2.2.2.2.2.1
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.CharityDutySpec.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hB.h2083_2086.2.1, hB.h2083_2086.1, hc.1.1.1.1.1.1.2⟩

/-- @provenance ccc_id=2133 span=0..117 register=R3_DEONTIC -/
theorem body_entails_inBrief2133
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2280_FirstPreceptLoveSummaryBridge
      (M.oneTrueGodOnly = true ∧ M.godLovesFirst = true)
      (M.charityDuty.lovesGodAboveAllThings = true)
      M.firstCommandmentSumsDutyToGodAsSupremeEnd) :
    InBrief2133_Full M :=
  let hc := body_directly_entails_inBrief2133_core M hB
  { toInBrief2133_Core := hc
    sumsDutyToSupremeEnd :=
      hIP.preceptSynthesizesTotalLoveDuty ⟨hc.oneTrueGod, hc.godLovesFirst⟩ hc.lovesGodAboveAll }

/--
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2090 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2093 span=0..215 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
Direct core entailment of `CCC 2134`.
-/
theorem body_directly_entails_inBrief2134_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2134_Core M := by
  have hf := hB.h2087_2094.1
  have hc := hB.h2087_2094.2.2.2.2.2.2.2.2.1
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.FaithDutySpec.isCanonical, Bool.and_eq_true] at hf
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.CharityDutySpec.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.1,
    hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.2.2,
    hf.1.1.1.1.1.2,
    hB.h2087_2094.2.2.2.1,
    hc.1.1.1.1.1.1.2⟩

/-- @provenance ccc_id=2134 span=0..100 register=R3_DEONTIC -/
theorem body_entails_inBrief2134
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2281_TheologicalVirtueTriadSummonsBridge
      (M.coversAllThreeVirtues .faith = true ∧
       M.coversAllThreeVirtues .hope = true ∧
       M.coversAllThreeVirtues .charity = true)
      (M.faithDuty.obligationToBelieveAndWitness = true ∧
       M.expectsDivineBlessingAndBeatificVision = true ∧
       M.charityDuty.lovesGodAboveAllThings = true)
      M.theologicalVirtuesUnifiedInFirstCommandment) :
    InBrief2134_Full M :=
  let hc := body_directly_entails_inBrief2134_core M hB
  { toInBrief2134_Core := hc
    triadUnified :=
      hIP.triadFormsSingleSummons
        ⟨hc.faithCovered, hc.hopeCovered, hc.charityCovered⟩
        ⟨hc.faithDuty, hc.hopeDuty, hc.charityDuty⟩ }

/--
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
@provenance ccc_id=2102 span=0..433 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
Direct core entailment of `CCC 2135`.
-/
theorem body_directly_entails_inBrief2135_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2135_Core M :=
  ⟨hB.h2095_2103.2.1,
    hB.h2095_2103.2.2.2.1,
    hB.h2095_2103.2.2.2.2.2.2.2.2.1,
    hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=2135 span=0..256 register=R3_DEONTIC -/
theorem body_entails_inBrief2135
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2282_UnifiedVirtueOfReligionActsBridge
      (M.adorationIsFirstAct = true ∧
       M.prayerIndispensableForObedience = true ∧
       M.outwardSacrificeNeedsInteriorHeart = true)
      (M.exemplarVow.isValid = true)
      M.religionActsConstituteUnifiedWorshipDuty) :
    InBrief2135_Full M :=
  let hc := body_directly_entails_inBrief2135_core M hB
  { toInBrief2135_Core := hc
    unifiedWorshipDuty :=
      hIP.fiveActsBelongToOneVirtueOfReligion
        ⟨hc.adorationFirst, hc.prayerIndispensable, hc.sacrificeInterior⟩
        hc.vowValid }

/--
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
Direct core entailment of `CCC 2136`.
-/
theorem body_directly_entails_inBrief2136_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2136_Core M := by
  have hd := hB.h2104_2109
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.ReligiousDutyAndLiberty.isCanonical, Bool.and_eq_true] at hd
  exact ⟨hd.1.1.1.1.1.1.1.1.1.2, hd.1.1.1.1.1.1.1.1.2⟩

/-- @provenance ccc_id=2136 span=0..97 register=R3_DEONTIC -/
theorem body_entails_inBrief2136
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2283_SocialDutyOfAuthenticWorshipBridge
      (M.dutyAndLiberty.individualWorshipDuty = true ∧
       M.dutyAndLiberty.socialWorshipDuty = true)
      M.socialWorshipExtendsPersonalDutyWithoutCoercion) :
    InBrief2136_Full M :=
  let hc := body_directly_entails_inBrief2136_core M hB
  { toInBrief2136_Core := hc
    socialWithoutCoercion :=
      hIP.socialDutyPreservesInteriorFreedom ⟨hc.individualDuty, hc.socialDuty⟩ }

/--
@provenance ccc_id=2106 span=0..527 register=R3_DEONTIC
@provenance ccc_id=2109 span=0..440 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
Direct core entailment of `CCC 2137`.
-/
theorem body_directly_entails_inBrief2137_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2137_Core M := by
  have hd := hB.h2104_2109
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.ReligiousDutyAndLiberty.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hd
  exact ⟨hd.1.1.1.1.1.1.1.2, hd.1.1.1.2, hd.1.1.2, hd.1.2⟩

/-- @provenance ccc_id=2137 span=0..96 register=R3_DEONTIC -/
theorem body_entails_inBrief2137
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2284_ReligiousLibertyDueLimitsBridge
      (M.dutyAndLiberty.isNaturalCivilImmunity = true)
      (M.dutyAndLiberty.limitsSetByCommonGoodAndMoralOrder = true)
      M.civilReligiousLibertyBoundedPublicRight) :
    InBrief2137_Full M :=
  let hc := body_directly_entails_inBrief2137_core M hB
  { toInBrief2137_Core := hc
    boundedPublicRight :=
      hIP.immunityAndLimitsGroundBoundedRight hc.naturalCivilImmunity hc.limitsByCommonGood }

/--
@provenance ccc_id=2111 span=0..441 register=R3_DEONTIC
@provenance ccc_id=2112 span=0..490 register=R3_DEONTIC
@provenance ccc_id=2116 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2117 span=0..713 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
Direct core entailment of `CCC 2138`.
-/
theorem body_directly_entails_inBrief2138_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2138_Core M :=
  ⟨hB.h2110_2122.2.2.1,
    hB.h2110_2122.2.2.2.2.1,
    hB.h2110_2122.2.2.2.2.2.1,
    hB.h2110_2122.2.2.2.2.2.2.2.1,
    hB.h2110_2122.2.2.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=2138 span=0..157 register=R3_DEONTIC -/
theorem body_entails_inBrief2138
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2285_SuperstitionDepartureFromReligionBridge
      (M.magicViewOfExternalSignsIsSuperstition = true ∧
       M.idolatryIncompatibleWithCommunion = true)
      ((∀ p : DivinationPractice, M.allDivinationRejected p = true) ∧
       (∀ m : MagicPractice, M.allMagicGravelyContrary m = true))
      M.superstitionUmbrellaCapturesDeviations) :
    InBrief2138_Full M :=
  let hc := body_directly_entails_inBrief2138_core M hB
  { toInBrief2138_Core := hc
    superstitionUmbrella :=
      hIP.deviationsOpposeSameVirtueOfReligion
        ⟨hc.superstitionFlag, hc.idolatryIncompatible⟩
        ⟨hc.allDivinationRejected, hc.allMagicContrary⟩ }

/--
@provenance ccc_id=2118 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2120 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2121 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
Direct core entailment of `CCC 2139`.
-/
theorem body_directly_entails_inBrief2139_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2139_Core M :=
  ⟨hB.h2110_2122.2.2.2.2.2.2.2.2.2.2.1,
    hB.h2110_2122.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.h2110_2122.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=2139 span=0..112 register=R3_DEONTIC -/
theorem body_entails_inBrief2139
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2286_IrreligionDefectUnificationBridge
      (∀ s : IrreligionSinKind, M.irreligionForbidden s = true)
      (M.spiritualGoodsNotPurchasable = true)
      M.irreligionDefectUnifiesTemptingSacrilegeSimony) :
    InBrief2139_Full M :=
  let hc := body_directly_entails_inBrief2139_core M hB
  { toInBrief2139_Core := hc
    irreligionUnified :=
      hIP.threeOffensesConstituteIrreligionDefect hc.allIrreligionForbidden hc.notPurchasable }

/--
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
Direct core entailment of `CCC 2140`.
-/
theorem body_directly_entails_inBrief2140_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2140_Core M :=
  ⟨hB.h2123_2128.1, hB.h2123_2128.2.1⟩

/-- @provenance ccc_id=2140 span=0..96 register=R3_DEONTIC -/
theorem body_entails_inBrief2140
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2287_AtheismObjectiveOppositionBridge
      (M.atheismIsSinAgainstReligion = true)
      (M.imputabilityCanBeDiminishedByCircumstances = true)
      M.atheismAlwaysObjectivelyOpposesReligion) :
    InBrief2140_Full M :=
  let hc := body_directly_entails_inBrief2140_core M hB
  { toInBrief2140_Core := hc
    alwaysObjectivelyOpposed :=
      hIP.objectiveOppositionIndependentOfImputability hc.atheismSin hc.imputabilityDiminishable }

/--
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Direct core entailment of `CCC 2141`.
-/
theorem body_directly_entails_inBrief2141_core
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    InBrief2141_Core M :=
  ⟨hB.h2129_2132.2.2.2.2.2.2.1,
    hB.h2129_2132.2.2.2.2.2.2.2.1,
    rfl, rfl,
    hB.h2129_2132.2.2.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY -/
theorem body_entails_inBrief2141
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (hIP : IP2288_NicaeaIIIncarnationPrototypeBridge
      (M.nicaea787JustifiedVeneration = true ∧ M.newEconomyGroundedInIncarnation = true)
      (M.honorPassesToPrototype = true)
      M.incarnationJustifiesDuliaNotMaterialLatria) :
    InBrief2141_Full M :=
  let hc := body_directly_entails_inBrief2141_core M hB
  { toInBrief2141_Core := hc
    duliaNotMaterialLatria :=
      hIP.incarnationGroundsPrototypeVeneration
        ⟨hc.nicaeaJustified, hc.incarnationGrounded⟩ hc.passesToPrototype }

/--
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Complete `B61` entailment theorem parameterized explicitly by `IP-2280 .. IP-2288`.
-/
theorem body_entails_firstCommandment_inBrief
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M)
    (h2280 : IP2280_FirstPreceptLoveSummaryBridge
      (M.oneTrueGodOnly = true ∧ M.godLovesFirst = true)
      (M.charityDuty.lovesGodAboveAllThings = true)
      M.firstCommandmentSumsDutyToGodAsSupremeEnd)
    (h2281 : IP2281_TheologicalVirtueTriadSummonsBridge
      (M.coversAllThreeVirtues .faith = true ∧
       M.coversAllThreeVirtues .hope = true ∧
       M.coversAllThreeVirtues .charity = true)
      (M.faithDuty.obligationToBelieveAndWitness = true ∧
       M.expectsDivineBlessingAndBeatificVision = true ∧
       M.charityDuty.lovesGodAboveAllThings = true)
      M.theologicalVirtuesUnifiedInFirstCommandment)
    (h2282 : IP2282_UnifiedVirtueOfReligionActsBridge
      (M.adorationIsFirstAct = true ∧
       M.prayerIndispensableForObedience = true ∧
       M.outwardSacrificeNeedsInteriorHeart = true)
      (M.exemplarVow.isValid = true)
      M.religionActsConstituteUnifiedWorshipDuty)
    (h2283 : IP2283_SocialDutyOfAuthenticWorshipBridge
      (M.dutyAndLiberty.individualWorshipDuty = true ∧
       M.dutyAndLiberty.socialWorshipDuty = true)
      M.socialWorshipExtendsPersonalDutyWithoutCoercion)
    (h2284 : IP2284_ReligiousLibertyDueLimitsBridge
      (M.dutyAndLiberty.isNaturalCivilImmunity = true)
      (M.dutyAndLiberty.limitsSetByCommonGoodAndMoralOrder = true)
      M.civilReligiousLibertyBoundedPublicRight)
    (h2285 : IP2285_SuperstitionDepartureFromReligionBridge
      (M.magicViewOfExternalSignsIsSuperstition = true ∧
       M.idolatryIncompatibleWithCommunion = true)
      ((∀ p : DivinationPractice, M.allDivinationRejected p = true) ∧
       (∀ m : MagicPractice, M.allMagicGravelyContrary m = true))
      M.superstitionUmbrellaCapturesDeviations)
    (h2286 : IP2286_IrreligionDefectUnificationBridge
      (∀ s : IrreligionSinKind, M.irreligionForbidden s = true)
      (M.spiritualGoodsNotPurchasable = true)
      M.irreligionDefectUnifiesTemptingSacrilegeSimony)
    (h2287 : IP2287_AtheismObjectiveOppositionBridge
      (M.atheismIsSinAgainstReligion = true)
      (M.imputabilityCanBeDiminishedByCircumstances = true)
      M.atheismAlwaysObjectivelyOpposesReligion)
    (h2288 : IP2288_NicaeaIIIncarnationPrototypeBridge
      (M.nicaea787JustifiedVeneration = true ∧ M.newEconomyGroundedInIncarnation = true)
      (M.honorPassesToPrototype = true)
      M.incarnationJustifiesDuliaNotMaterialLatria) :
    FirstCommandmentInBriefPredicates M :=
  { ib2133 := body_entails_inBrief2133 M hB h2280
    ib2134 := body_entails_inBrief2134 M hB h2281
    ib2135 := body_entails_inBrief2135 M hB h2282
    ib2136 := body_entails_inBrief2136 M hB h2283
    ib2137 := body_entails_inBrief2137 M hB h2284
    ib2138 := body_entails_inBrief2138 M hB h2285
    ib2139 := body_entails_inBrief2139 M hB h2286
    ib2140 := body_entails_inBrief2140 M hB h2287
    ib2141 := body_entails_inBrief2141 M hB h2288 }

/-! ## Section 6: Adjudicated Doctrinal Theorems & Lossless `BlindA` Projection -/

/--
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
Creator and creature subjects remain strictly disjoint across the first commandment.
-/
theorem adjudicated_creator_creature_disjoint (M : CanonicalFirstCommandmentModel) :
    DomainSubject.divine M.creator ≠ DomainSubject.creature M.creature :=
  creator_ne_creature M.creator M.creature

/--
@provenance ccc_id=2088 span=0..544 register=R3_DEONTIC
Uncultivated involuntary doubt is distinct from willful incredulity.
-/
theorem adjudicated_involuntary_doubt_not_sin :
    FormalCCC.BlindA.Pillar3.FirstCommandment.FaithOffenseCase.isSinAgainstFaith
      { kind := .involuntaryDoubt, isBaptized := true, deliberatelyCultivated := false } = false :=
  rfl

/--
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
External sacrifice requires interior devotion and refers to Christ's perfect cross.
-/
theorem adjudicated_sacrifice_requires_interior_disposition
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    M.outwardSacrificeNeedsInteriorHeart = true ∧ M.christsCrossIsOnlyPerfectSacrifice = true :=
  ⟨hB.h2095_2103.2.2.2.2.2.2.2.2.1, hB.h2095_2103.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2108 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2109 span=0..440 register=R3_DEONTIC
Civil religious liberty guarantees non-coercion without granting a moral right to error.
-/
theorem adjudicated_religious_liberty_not_license_for_error
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    M.dutyAndLiberty.isNaturalCivilImmunity = true ∧
    M.dutyAndLiberty.isMoralLicenseForError = false ∧
    M.dutyAndLiberty.limitsSetByCommonGoodAndMoralOrder = true :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.religious_liberty_not_license_for_error
    M.dutyAndLiberty hB.h2104_2109

/--
@provenance ccc_id=2121 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
Simony and legitimate ministerial offerings remain strictly mutually exclusive.
-/
theorem adjudicated_simony_ne_legitimate_offering
    (cfg : MinisterialOfferingConfig) (hsim : cfg.isSimony = true) :
    cfg.isLegitimateOffering = false :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.simony_ne_legitimate_offering cfg hsim

/--
@provenance ccc_id=2117 span=0..713 register=R3_DEONTIC
An intrinsically disordered occult act remains morally evil even with a healing end.
-/
theorem adjudicated_magic_evil_even_for_healing_end
    (M : CanonicalFirstCommandmentModel) (a : M.Act)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hdis : (M.toKernelAct a).object.isIntrinsicallyDisordered = true)
    (hheal : (M.toKernelAct a).intention.voluntary.primaryEnd.conformsToTrueGood = true) :
    (M.toKernelAct a).evaluateObjective = .morallyEvil :=
  FormalCCC.BlindA.Pillar3.FirstCommandment.magic_evil_even_for_healing_end
    (M.toKernelAct a) hdelib hdis hheal

/--
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
Non-culpable invincible ignorance removes subjective imputability while objective disorder remains.
-/
theorem adjudicated_atheism_invincible_ignorance_separates_culpability
    (M : CanonicalFirstCommandmentModel) (a : M.Act)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hdis : (M.toKernelAct a).object.isIntrinsicallyDisordered = true)
    (hign : (M.toKernelAct a).conscience.invincibleIgnorance = true)
    (hnonneg : (M.toKernelAct a).conscience.culpableNegligence = false) :
    (M.toKernelAct a).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct a).evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    (M.toKernelAct a) hdelib hdis hign hnonneg

/--
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
The Incarnation grounds non-idolatrous veneration (*dulia*) of Christ's icon while
reserving adoration (*latria*) strictly to God alone.
-/
theorem adjudicated_incarnation_permits_veneration_not_adoration
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    M.hypostaticUnion.divineNature ≠ M.hypostaticUnion.humanNature ∧
    isPermissibleImageAct .venerateDulia .christIncarnate = true ∧
    isPermissibleImageAct .adoreLatria .christIncarnate = false ∧
    M.honorPassesToPrototype = true ∧
    M.adorationReservedToGodAlone = true :=
  ⟨M.hypostaticUnion.twoDistinctNatures, rfl, rfl,
    hB.h2129_2132.2.2.2.2.2.2.2.2.1,
    hB.h2129_2132.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Lossless projection from a canonical model satisfying `Body` into Track A's
`FirstCommandmentSystem`.
-/
def canonical_to_blindA_system
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.FirstCommandment.FirstCommandmentSystem :=
  { foundation :=
      { creator := M.creator
        creature := M.creature
        godLovesFirst := M.godLovesFirst
        oneTrueGodOnly := M.oneTrueGodOnly
        savingActionRevealsGod := M.savingActionRevealsGod
        manReflectsDivineImage := M.manReflectsDivineImage
        unchangingFaithfulJust := M.unchangingFaithfulJust
        almightyMercifulBeneficent := M.almightyMercifulBeneficent
        groundsTheologicalVirtues := M.groundsTheologicalVirtues }
    virtues :=
      { faithDuty := M.faithDuty
        hopeDuty :=
          { cooperation := M.cooperation
            manCannotRespondByOwnPowersAlone := M.manCannotRespondByOwnPowersAlone
            expectsDivineBlessingAndBeatificVision := M.expectsDivineBlessingAndBeatificVision
            fearsOffendingDivineLove := M.fearsOffendingDivineLove
            despairViolatesGoodnessJusticeMercy := M.despairViolatesGoodnessJusticeMercy
            rejectsSelfSavingPresumption := M.rejectsSelfSavingPresumption
            rejectsMercyWithoutConversionPresumption :=
              M.rejectsMercyWithoutConversionPresumption }
        charityDuty := M.charityDuty
        informMoralVirtues := M.informMoralVirtues
        coversAllThreeVirtues := M.coversAllThreeVirtues
        allThreeCovered :=
          ⟨hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2087_2094.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
    religion :=
      { justiceRendersDueToGod := M.justiceRendersDueToGod
        adorationIsFirstAct := M.adorationIsFirstAct
        adorationAnchor2097 := M.adorationAnchor2097
        adorationAnchorMatches := hB.h2095_2103.2.2.1
        prayerIndispensableForObedience := M.prayerIndispensableForObedience
        prayerFormsCovered := M.prayerFormsCovered
        allPrayerFormsCovered :=
          ⟨hB.h2095_2103.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.2.2.1⟩
        outwardSacrificeNeedsInteriorHeart := M.outwardSacrificeNeedsInteriorHeart
        christsCrossIsOnlyPerfectSacrifice := M.christsCrossIsOnlyPerfectSacrifice
        sacrificeAnchor2100 := M.sacrificeAnchor2100
        sacrificeAnchorMatches := hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.1
        sacramentalPromisesCovered := M.sacramentalPromisesCovered
        allSacramentalPromisesCovered :=
          ⟨hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        exemplarVow := M.exemplarVow
        exemplarVowValid := hB.h2095_2103.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        evangelicalCounselsExemplary := M.evangelicalCounselsExemplary
        dispensationAllowedWithProportionateReason := M.dispensationAllowedWithProportionateReason }
    dutyAndLiberty := M.dutyAndLiberty
    sinsAgainstReligion :=
      { superstitionIsExcess := M.superstitionIsExcess
        irreligionIsDefect := M.irreligionIsDefect
        magicViewOfExternalSignsIsSuperstition := M.magicViewOfExternalSignsIsSuperstition
        polytheismRejected := M.polytheismRejected
        idolatryIncompatibleWithCommunion := M.idolatryIncompatibleWithCommunion
        idolatryTargetsForbidden := M.idolatryTargetsForbidden
        allIdolatryForbidden := hB.h2110_2122.2.2.2.2.2.1
        godAloneOwnsFutureProvidence := M.godAloneOwnsFutureProvidence
        allDivinationRejected := M.allDivinationRejected
        divinationAllRejected := hB.h2110_2122.2.2.2.2.2.2.2.1
        allMagicGravelyContrary := M.allMagicGravelyContrary
        magicAllContrary := hB.h2110_2122.2.2.2.2.2.2.2.2.1
        magicEvenForHealingEndIsEvil := M.magicEvenForHealingEndIsEvil
        irreligionForbidden := M.irreligionForbidden
        allIrreligionForbidden := hB.h2110_2122.2.2.2.2.2.2.2.2.2.2.1
        sacrilegeAggravatedAgainstEucharist := M.sacrilegeAggravatedAgainstEucharist
        spiritualGoodsNotPurchasable := M.spiritualGoodsNotPurchasable
        authorizedOfferingsSupportMinistersWithoutExcludingPoor :=
          M.authorizedOfferingsSupportMinistersWithoutExcludingPoor }
    atheismAndAgnosticism :=
      { atheismIsSinAgainstReligion := M.atheismIsSinAgainstReligion
        imputabilityCanBeDiminishedByCircumstances := M.imputabilityCanBeDiminishedByCircumstances
        believersWitnessCanObscureGod := M.believersWitnessCanObscureGod
        dignityGroundedInGodNotOpposed := M.dignityGroundedInGodNotOpposed
        exaggeratedAutonomyDistorted := M.exaggeratedAutonomyDistorted
        agnosticismCanSearchYetOftenPracticalAtheism := M.agnosticismCanSearchYetOftenPracticalAtheism
        atheismFormsDistinguished := M.atheismFormsDistinguished
        allAtheismFormsCovered := hB.h2123_2128.2.2.2.2.2.2.1
        agnosticismFormsDistinguished := M.agnosticismFormsDistinguished
        allAgnosticismFormsCovered := hB.h2123_2128.2.2.2.2.2.2.2 }
    sacredImages :=
      { incarnation := M.hypostaticUnion
        incarnationCanonical := hB.hypostaticCanonical
        otTranscendenceForbadeDirectDivineRepresentation :=
          M.otTranscendenceForbadeDirectDivineRepresentation
        otPrefiguration :=
          { anchor := M.otAnchor2130
            anchorMatches2130 := hB.h2129_2132.2.1
            symbols := M.otSymbols
            symbolsComplete :=
              ⟨hB.h2129_2132.2.2.1, hB.h2129_2132.2.2.2.1, hB.h2129_2132.2.2.2.2.1⟩
            fulfillmentIds := M.otFulfillmentIds
            fulfillmentIdsValid := hB.h2129_2132.2.2.2.2.2.1 }
        nicaea787JustifiedVeneration := M.nicaea787JustifiedVeneration
        newEconomyGroundedInIncarnation := M.newEconomyGroundedInIncarnation
        honorPassesToPrototype := M.honorPassesToPrototype
        directedToPrototypeNotMaterialThing := M.directedToPrototypeNotMaterialThing
        adorationReservedToGodAlone := M.adorationReservedToGodAlone } }

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Confirms that the projected Track A system satisfies `isCanonical = true`.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalFirstCommandmentModel) (hB : CanonicalFirstCommandmentBody M) :
    (canonical_to_blindA_system M hB).isCanonical = true := by
  have h83 := hB.h2083_2086
  have h87 := hB.h2087_2094
  have h95 := hB.h2095_2103
  have h10 := hB.h2110_2122
  have h23 := hB.h2123_2128
  have h29 := hB.h2129_2132
  simp [canonical_to_blindA_system,
    FormalCCC.BlindA.Pillar3.FirstCommandment.FirstCommandmentSystem.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.FirstCommandmentFoundation.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.TheologicalVirtuesTriad.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.HopeDutySpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.VirtueOfReligionSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.SinsAgainstReligionSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.AtheismAgnosticismSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FirstCommandment.SacredImageTheology.isCanonical,
    hB.creatorInfinite, hB.creatorSimple, hB.creatorEternal, hB.creatureFinite,
    hB.hypostaticCanonical, hB.h2104_2109,
    h83, h87, h95, h10, h23, h29]

end FormalCCC.Adjudicated.Pillar3.FirstCommandment
