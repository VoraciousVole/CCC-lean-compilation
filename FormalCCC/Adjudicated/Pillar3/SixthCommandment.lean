import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.SixthCommandment
import FormalCCC.ImplicitPremises.Pillar3.SixthCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_22_SixthCommandment`
(`CCC 2331..2400`, Tier 2, `inBriefBlock_66` / `B66`):
- Independently audits `FormalCCC.BlindA.Pillar3.SixthCommandment` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, `FormalCCC.Kernel.SacramentsExt`,
  `FormalCCC.Kernel.MoralLawExt`, and `FormalCCC.Kernel.Pastoral`.
- Covers all `70 / 70` paragraphs (`2331..2391` body + `2392..2400` *In Brief*;
  primary registers `R1=6, R2=3, R3=58, R4=3`).
- Hardens Track A:
  1. Separates unconstrained `CanonicalSixthCommandmentModel : Type 1` from
     `CanonicalSixthCommandmentBody : Prop` for upfront counterfeit-satisfiability
     in Stage 3 mutants (no proof fields or locked `Bool`s in `Model`).
  2. Promotes all nine `B66` bridges (`IP-2380 .. IP-2388`) into cataloged
     `implicit-premise` structures with constructive non-redundancy
     countermodels, leaving all bridge target predicates unconstrained in `Body`.
  3. Verifies all `70` `secondaryRegisters` entries and all `47` non-empty
     `marginCrossRefs` lists (`sum = 66`) alongside `inBriefBlock_66`.
  4. Anchors all `3` `R4_PASTORAL` paragraphs (`2373, 2374, 2379`) without
     vacuous `True` theorems.
  5. Exposes `Ω₀`-compatible singleton fields (`creator`, `creature`,
     `humanNature`, `matrimonialCovenant` from `SacramentsExt`, `supernaturalLife`,
     `virtueHabit`, `freedom`, `sinGravity`, `lawHierarchy`,
     `moralPreceptPolarity`, `Person`, `Act`, `toKernelAct`) plus decoupled
     person ledger predicates for exact `= rfl` projection in Stage 3, and
     unifies the previously duplicated `conjugalLove.covenant` and
     `marriageOffenses.covenant` onto a single `matrimonialCovenant` field.
  6. Proves lossless projection into `BlindA`'s `SixthCommandmentSystem`.
-/

namespace FormalCCC.Adjudicated.Pillar3.SixthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SixthCommandment

/-! ## Section 0: Re-Exported Domain Taxonomies -/

abbrev BiologicalSex := FormalCCC.BlindA.Pillar3.SixthCommandment.BiologicalSex
abbrev SexualComplementarityAspect :=
  FormalCCC.BlindA.Pillar3.SixthCommandment.SexualComplementarityAspect
abbrev ChastityStateOfLife := FormalCCC.BlindA.Pillar3.SixthCommandment.ChastityStateOfLife
abbrev ChastityGrowthStage := FormalCCC.BlindA.Pillar3.SixthCommandment.ChastityGrowthStage
abbrev ChastityOffenseKind := FormalCCC.BlindA.Pillar3.SixthCommandment.ChastityOffenseKind
abbrev ChastityOffenseProfile :=
  FormalCCC.BlindA.Pillar3.SixthCommandment.ChastityOffenseProfile
abbrev profileChastityOffense :=
  FormalCCC.BlindA.Pillar3.SixthCommandment.profileChastityOffense
abbrev OrientationVsActKind := FormalCCC.BlindA.Pillar3.SixthCommandment.OrientationVsActKind
abbrev MarriageEndKind := FormalCCC.BlindA.Pillar3.SixthCommandment.MarriageEndKind
abbrev BirthRegulationMethod := FormalCCC.BlindA.Pillar3.SixthCommandment.BirthRegulationMethod
abbrev ProcreationTechnique := FormalCCC.BlindA.Pillar3.SixthCommandment.ProcreationTechnique
abbrev MarriageOffenseKind := FormalCCC.BlindA.Pillar3.SixthCommandment.MarriageOffenseKind
abbrev DivorceSpouseRole := FormalCCC.BlindA.Pillar3.SixthCommandment.DivorceSpouseRole

/-! ## Section 1: Cluster `B66` Alignment, Pastoral Anchors & Metadata Verification -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Verified cluster descriptor for `P3_22_SixthCommandment` (`CCC 2331..2400`).
-/
def adjClusterRef_P3_22 : ClusterRef :=
  { clusterId := "P3_22_SixthCommandment"
    pillar := 3
    startId := 2331
    endId := 2400
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Ordered slice of all `70` structural nodes (`CCC 2331..2400`) spanning
`p3Chunk12[40..49]`, `p3Chunk13[0..49]`, and `p3Chunk14[0..9]`.
-/
def adjSixthCommandmentNodes : List ParagraphNode :=
  (p3Chunk12.drop 40) ++ p3Chunk13 ++ (p3Chunk14.take 10)

/--
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2373` (council footnote, large families).
-/
def adjPastoralAnchor_2373 : PastoralAnchor :=
  { node := FormalCCC.BlindA.Pillar3.SixthCommandment.node2373
    span := { cccId := 2373, spanStart := 0, spanEnd := 130, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
Verified `LiturgicalPrayerAnchor` for `CCC 2374` (Scripture footnotes, xref `1654`).
-/
def adjLiturgicalAnchor_2374 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := FormalCCC.BlindA.Pillar3.SixthCommandment.node2374
        span := { cccId := 2374, spanStart := 0, spanEnd := 207, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := rfl
        validSpan := rfl }
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2379` (spiritual fecundity).
-/
def adjPastoralAnchor_2379 : PastoralAnchor :=
  { node := FormalCCC.BlindA.Pillar3.SixthCommandment.node2379
    span := { cccId := 2379, spanStart := 0, spanEnd := 361, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
Non-vacuous verification of all three `R4_PASTORAL` structural anchors (`2373, 2374, 2379`).
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_2373.node.cccId = 2373 ∧
    adjPastoralAnchor_2373.span.spanEnd = 130 ∧
    adjLiturgicalAnchor_2374.anchor.node.cccId = 2374 ∧
    adjLiturgicalAnchor_2374.anchor.span.spanEnd = 207 ∧
    adjLiturgicalAnchor_2374.anchor.node.marginCrossRefs.contains 1654 = true ∧
    adjPastoralAnchor_2379.node.cccId = 2379 ∧
    adjPastoralAnchor_2379.span.spanEnd = 361 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Expected `secondaryRegisters` sequence for all `70` paragraphs `CCC 2331..2400`. -/
private def expectedP3_22SecondaryRegs : List (List LogicalRegister) :=
  [[.R3_DEONTIC], [.R3_DEONTIC], [.R1_ONTOLOGY], [.R3_DEONTIC],
   [.R2_SACRAMENTAL, .R3_DEONTIC], [.R1_ONTOLOGY], [.R1_ONTOLOGY], [],
   [], [.R2_SACRAMENTAL], [], [],
   [], [], [.R2_SACRAMENTAL, .R1_ONTOLOGY], [],
   [.R4_PASTORAL], [.R2_SACRAMENTAL], [.R4_PASTORAL], [.R4_PASTORAL],
   [], [], [], [],
   [.R2_SACRAMENTAL], [], [], [.R4_PASTORAL],
   [.R2_SACRAMENTAL, .R4_PASTORAL], [.R1_ONTOLOGY], [.R2_SACRAMENTAL, .R4_PASTORAL], [.R2_SACRAMENTAL],
   [.R2_SACRAMENTAL], [.R2_SACRAMENTAL], [.R3_DEONTIC, .R4_PASTORAL], [.R2_SACRAMENTAL, .R1_ONTOLOGY],
   [.R1_ONTOLOGY, .R2_SACRAMENTAL], [], [], [],
   [.R1_ONTOLOGY], [], [.R3_DEONTIC], [],
   [], [], [], [.R1_ONTOLOGY],
   [.R3_DEONTIC], [], [.R2_SACRAMENTAL], [.R3_DEONTIC],
   [.R2_SACRAMENTAL], [.R2_SACRAMENTAL], [], [.R2_SACRAMENTAL],
   [], [], [], [.R2_SACRAMENTAL],
   [], [.R3_DEONTIC], [.R3_DEONTIC], [.R2_SACRAMENTAL],
   [], [], [.R2_SACRAMENTAL], [.R1_ONTOLOGY, .R2_SACRAMENTAL],
   [], []]

/-- Expected non-empty `(cccId, marginCrossRefs)` pairs (`47` entries, sum `66`). -/
private def expectedP3_22NonEmptyXrefs : List (Nat × List Nat) :=
  [(2331, [1604, 369, 370, 371, 372, 373]), (2332, [362]), (2333, [1603]),
   (2334, [357]), (2335, [2205]), (2336, [1614]), (2337, [2349, 2520]),
   (2339, [1767]), (2340, [2015]), (2341, [1809]), (2342, [409]),
   (2343, [2223]), (2344, [2525]), (2345, [1810]), (2346, [1827, 210]),
   (2347, [374]), (2349, [1620]), (2350, [1632]), (2351, [2528]),
   (2352, [1735]), (2353, [2523]), (2354, [2523]), (2355, [1735]),
   (2356, [1756, 2297, 2388]), (2357, [2333]), (2359, [2347]), (2360, [1601]),
   (2361, [1611, 1643, 2332]), (2364, [1603, 1615, 1646, 1647, 1648]),
   (2365, [1640]), (2366, [1652, 1653]), (2367, [2205]), (2371, [1703]),
   (2372, [2209]), (2374, [1654]), (2375, [2293]), (2380, [1611]),
   (2381, [1640]), (2382, [1614]), (2383, [1649]), (2384, [1650]),
   (2386, [1640]), (2387, [1610]), (2388, [2207, 2356]), (2389, [2285]),
   (2390, [1385, 1631, 2353]), (2391, [2364])]

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2332 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=2333 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2334 span=0..203 register=R1_ONTOLOGY
@provenance ccc_id=2335 span=0..379 register=R1_ONTOLOGY
@provenance ccc_id=2336 span=0..475 register=R3_DEONTIC
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2338 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2339 span=0..659 register=R3_DEONTIC
@provenance ccc_id=2340 span=0..433 register=R3_DEONTIC
@provenance ccc_id=2341 span=0..147 register=R3_DEONTIC
@provenance ccc_id=2342 span=0..286 register=R3_DEONTIC
@provenance ccc_id=2343 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2344 span=0..363 register=R3_DEONTIC
@provenance ccc_id=2345 span=0..196 register=R3_DEONTIC
@provenance ccc_id=2346 span=0..272 register=R3_DEONTIC
@provenance ccc_id=2347 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2348 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2349 span=0..696 register=R3_DEONTIC
@provenance ccc_id=2350 span=0..358 register=R3_DEONTIC
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2352 span=0..1014 register=R3_DEONTIC
@provenance ccc_id=2353 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2354 span=0..617 register=R3_DEONTIC
@provenance ccc_id=2355 span=0..604 register=R3_DEONTIC
@provenance ccc_id=2356 span=0..459 register=R3_DEONTIC
@provenance ccc_id=2357 span=0..677 register=R3_DEONTIC
@provenance ccc_id=2358 span=0..509 register=R3_DEONTIC
@provenance ccc_id=2359 span=0..266 register=R3_DEONTIC
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2361 span=0..1123 register=R3_DEONTIC
@provenance ccc_id=2362 span=0..652 register=R3_DEONTIC
@provenance ccc_id=2363 span=0..400 register=R3_DEONTIC
@provenance ccc_id=2364 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2365 span=0..709 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2367 span=0..406 register=R3_DEONTIC
@provenance ccc_id=2368 span=0..909 register=R3_DEONTIC
@provenance ccc_id=2369 span=0..218 register=R3_DEONTIC
@provenance ccc_id=2370 span=0..1201 register=R3_DEONTIC
@provenance ccc_id=2371 span=0..227 register=R3_DEONTIC
@provenance ccc_id=2372 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2375 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2376 span=0..454 register=R3_DEONTIC
@provenance ccc_id=2377 span=0..1042 register=R3_DEONTIC
@provenance ccc_id=2378 span=0..431 register=R3_DEONTIC
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
@provenance ccc_id=2380 span=0..388 register=R3_DEONTIC
@provenance ccc_id=2381 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
@provenance ccc_id=2383 span=0..325 register=R3_DEONTIC
@provenance ccc_id=2384 span=0..662 register=R3_DEONTIC
@provenance ccc_id=2385 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2386 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2387 span=0..704 register=R3_DEONTIC
@provenance ccc_id=2388 span=0..472 register=R3_DEONTIC
@provenance ccc_id=2389 span=0..322 register=R3_DEONTIC
@provenance ccc_id=2390 span=0..796 register=R3_DEONTIC
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Full structural verification of `inBriefBlock_66` (`B66`), exact `70`-node IDs
(`2331..2400`), primary register counts (`6 R1, 3 R2, 58 R3, 3 R4`), all `70`
`secondaryRegisters` entries, and all `47` non-empty `marginCrossRefs` lists
(total `66`).
-/
theorem adjudicated_inBriefBlock_B66_aligned :
    adjClusterRef_P3_22.isValid = true ∧
    inBriefBlock_66.blockId = "B66" ∧
    inBriefBlock_66.pillar = 3 ∧
    blockValid inBriefBlock_66 = true ∧
    inBriefBlock_66.isCrossArticle = false ∧
    inBriefBlock_66.bodyIds = List.range' 2331 61 ∧
    inBriefBlock_66.inBriefIds = List.range' 2392 9 ∧
    adjSixthCommandmentNodes.length = 70 ∧
    adjSixthCommandmentNodes.map (·.cccId) = List.range' 2331 70 ∧
    adjSixthCommandmentNodes.all nodeValid = true ∧
    adjSixthCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 6 ∧
    adjSixthCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjSixthCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 58 ∧
    adjSixthCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjSixthCommandmentNodes.map (·.secondaryRegisters) = expectedP3_22SecondaryRegs ∧
    (adjSixthCommandmentNodes.filter (fun n => !n.marginCrossRefs.isEmpty)).map
      (fun n => (n.cccId, n.marginCrossRefs)) = expectedP3_22NonEmptyXrefs ∧
    (adjSixthCommandmentNodes.map (fun n => n.marginCrossRefs.length)).sum = 66 := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
Unconstrained carrier model for `P3_22_SixthCommandment`. Contains NO doctrinal
proof fields so Stage 3 mutant refutations can construct explicit counterfeit
`M_heretic` instances without `CanonicalSixthCommandmentBody`. Every singleton
and carrier type matches `FormalCCC.Models.CanonicalUniverse.Ω₀` for exact
`= rfl` projection (including `matrimonialCovenant : MatrimonialCovenant` from
`FormalCCC.Kernel.SacramentsExt`).
-/
structure CanonicalSixthCommandmentModel : Type 1 where
  -- Shared `Ω₀` singletons
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  matrimonialCovenant : MatrimonialCovenant
  supernaturalLife : SupernaturalLife
  virtueHabit : VirtueHabit
  freedom : HumanFreedom
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  moralPreceptPolarity : MoralPreceptPolarity
  -- Shared `Ω₀` carriers & decoupled person ledger predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personIsMarriedInCovenant : Person → Prop
  personIsInvinciblyIgnorant : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- 2331..2336: Male and female foundation
  godIsPersonalLoveCommunion : Bool
  loveVocationInscribedInHumanity : Bool
  sexualityPervadesBodySoulUnity : Bool
  affectsLoveProcreationAndBonds : Bool
  dutyToAcceptSexualIdentity : Bool
  complementarityPhysicalMoralSpiritual : Bool
  complementarityServesMarriageFamilySociety : Bool
  dignityMale : Nat
  dignityFemale : Nat
  imagesDivinePowerAndTendernessDifferently : Bool
  oneFleshUnionImitatesCreatorGenerosity : Bool
  christRestoresCreationPurity : Bool
  sermonCoversInteriorLustfulDesire : Bool
  encompassesTotalHumanSexuality : Bool
  linkedXref2331To1604 : Nat
  linkedXref2332To362 : Nat
  linkedXref2336To1614 : Nat
  -- 2337..2350: Vocation to chastity
  cardinalParent : CardinalVirtueKind
  integratesSexualityInPerson : Bool
  integrityOfPersonAndGift : Bool
  rejectsDoubleLifeAndDuplicity : Bool
  apprenticeshipInSelfMastery : Bool
  governsPassionsForInnerPeace : Bool
  baptismalMeansAdopted : Bool
  renewedEffortAllLifeStages : Bool
  lawsOfGrowthThroughFreeDecisions : Bool
  personalAndCulturalTask : Bool
  rightToRespectfulMoralEducation : Bool
  isMoralVirtueAndGraceGift : Bool
  charityIsFormMakingSelfGiftSchool : Bool
  blossomsInDisinterestedFriendship : Bool
  allBaptizedCalledToChastity : Bool
  stateFormValid : ChastityStateOfLife → Bool
  engagedCalledToContinence : Bool
  engagedReserveMaritalExpressions : Bool
  -- 2351..2359: Offenses against chastity
  lustActRef : Act
  masturbationActRef : Act
  rapeActRef : Act
  lustDisorderedIsolationFromEnds : Bool
  masturbationAttenuationAcknowledged : Bool
  fornicationGraveOffenseAndScandalIfYouth : Bool
  pornographyGraveDisplayInjuryAndCivilDuty : Bool
  prostitutionBuyerViolatesBaptismalTemple : Bool
  prostitutionDestitutionBlackmailAttenuates : Bool
  incestChildRapeGraverStill : Bool
  homosexualActsIntrinsicallyDisordered : Bool
  inclinationObjectivelyDisorderedTrial : Bool
  respectCompassionSensitivityRequired : Bool
  unjustDiscriminationForbidden : Bool
  uniteDifficultiesToCross : Bool
  homosexualPersonsCalledToChastity : Bool
  linkedXref2354To2523 : Nat
  linkedXref2356To1756 : Nat
  linkedXref2356To2297 : Nat
  -- 2360..2365: Conjugal love
  sexualityOrderedToConjugalLove : Bool
  physicalIntimacyPledgeOfSpiritualCommunion : Bool
  notMerelyBiologicalTotalSelfGift : Bool
  maritalActsNobleAndHonorable : Bool
  creatorWilledJoyAndPleasure : Bool
  pleasureWithinJustModeration : Bool
  unitiveEndPresent : Bool
  procreativeEndPresent : Bool
  twofoldEndsInseparable : Bool
  rootedInIrrevocablePersonalConsent : Bool
  oneFleshUniqueIndissoluble : Bool
  fidelityMirrorsGodAndChristChurch : Bool
  linkedXref2364To1646 : Nat
  linkedXref2365To1640 : Nat
  -- 2366..2379: Fecundity, responsible parenthood & pastoral anchors
  contraceptionActRef : Act
  fecundityIsGiftAndEnd : Bool
  inseparableUnitiveProcreativeLink : Bool
  spousesCooperateWithCreatorFatherhood : Bool
  justReasonsForSpacingWithoutSelfishness : Bool
  objectiveCriteriaBeyondSincereMotives : Bool
  periodicContinenceRespectsBodyAndFreedom : Bool
  contraceptionFalsifiesTotalSelfGift : Bool
  lifeOrderedToEternalDestiny : Bool
  stateMayInformNotCoerce : Bool
  stateMayNotUsurpSpousalInitiative : Bool
  anchor2373LargeFamilies : PastoralAnchor
  anchor2374InfertilityLament : LiturgicalPrayerAnchor
  sterilityResearchEncouragedIfServingPerson : Bool
  heterologousArtGravelyImmoral : Bool
  homologousArtDissociatesActImmoral : Bool
  childIsGiftNotOwedProperty : Bool
  childRightToConjugalOriginAndConceptionDignity : Bool
  anchor2379SpiritualFecundity : PastoralAnchor
  sterilityNotAbsoluteEvil : Bool
  adoptionAndServiceExpressGenerosity : Bool
  -- 2380..2391: Offenses against marriage dignity
  adulteryEvenTransientOrDesireForbidden : Bool
  adulteryInjusticeToCovenantRightsChildren : Bool
  jesusAbrogatesOldLawAccommodations : Bool
  ratifiedConsummatedDissolubleOnlyByDeath : Bool
  separationPreservingBondCanBeLicit : Bool
  civilDivorceForRightsChildrenInheritanceTolerated : Bool
  divorceGraveOffenseAgainstNaturalLaw : Bool
  newCivilUnionIsPublicPermanentAdultery : Bool
  divorceHarmsSpouseChildrenSociety : Bool
  innocentDivorceVictimNotCulpable : Bool
  polygamyViolatesEqualDignityAndUnity : Bool
  formerPolygamistJusticeDutyToWivesChildren : Bool
  incestCorruptsFamilyRelations : Bool
  childAbuseCompoundsLifelongScandal : Bool
  freeUnionContraryToMoralLaw : Bool
  extraMaritalSexExcludesFromCommunion : Bool
  trialMarriageIncompatibleWithDefinitiveGift : Bool
  linkedXref2382To1614 : Nat
  linkedXref2383To1649 : Nat
  linkedXref2384To1650 : Nat
  linkedXref2386To1640 : Nat
  linkedXref2387To1610 : Nat
  linkedXref2388To2356 : Nat
  linkedXref2390To1385 : Nat
  linkedXref2391To2364 : Nat
  -- Unconstrained B66 bridge targets (NOT locked in CanonicalSixthCommandmentBody)
  loveFundamentalVocationSummary : Prop
  equalDignityAcceptIdentitySummary : Prop
  christModelChastityAllBaptizedSummary : Prop
  chastityIntegrationSelfMasterySummary : Prop
  graveChastitySinsEnumeratedSummary : Prop
  covenantFaithfulIndissolubleSummary : Prop
  fecundityGiftCreatorFatherhoodSummary : Prop
  goodIntentCannotJustifySterilizationOrContraceptionSummary : Prop
  graveMarriageOffensesEnumeratedSummary : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 2331..2391`) -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Frozen doctrinal body constraints covering every literal assertion of `CCC 2331..2391`,
Kernel canonicity, cross-singleton coherence, all `R4_PASTORAL` anchors (`2373, 2374, 2379`),
and all margin cross-references. All nine `B66` *In Brief* extension predicates
(`IP-2380 .. IP-2388`) remain unconstrained here.
-/
structure CanonicalSixthCommandmentBody (M : CanonicalSixthCommandmentModel) : Prop where
  -- Kernel canonicity & cross-singleton coherence
  creatorInfinite : M.creator.isInfinite = true
  creatorSimple : M.creator.isSimple = true
  creatorEternal : M.creator.isEternal = true
  creatureFinite : M.creature.isFinite = true
  creatureSexDiff : M.creature.isSexDifferentiated = true
  humanNatureCanonical : M.humanNature.isCanonical = true
  humanNatureMatchesCreature : M.humanNature.creatureProfile = M.creature
  covenantIndissoluble : M.matrimonialCovenant.isAbsolutelyIndissoluble = true
  supernaturalLifeActive : M.supernaturalLife.isActive = true
  virtueHabitCanonical : M.virtueHabit.isCanonical = true
  virtueHabitMatchesLife : M.virtueHabit.rootedInSupernaturalLife = M.supernaturalLife
  freedomAuthentic : M.freedom.isAuthenticExercise = true
  sinGravityCanonical : M.sinGravity.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  preceptPolarityCanonical : M.moralPreceptPolarity.isCanonical = true
  -- Non-degenerate person domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  -- 2331..2336
  h2331_2336 :
    M.godIsPersonalLoveCommunion = true ∧
    M.loveVocationInscribedInHumanity = true ∧
    M.sexualityPervadesBodySoulUnity = true ∧
    M.affectsLoveProcreationAndBonds = true ∧
    M.dutyToAcceptSexualIdentity = true ∧
    M.complementarityPhysicalMoralSpiritual = true ∧
    M.complementarityServesMarriageFamilySociety = true ∧
    M.dignityMale = M.dignityFemale ∧
    M.imagesDivinePowerAndTendernessDifferently = true ∧
    M.oneFleshUnionImitatesCreatorGenerosity = true ∧
    M.christRestoresCreationPurity = true ∧
    M.sermonCoversInteriorLustfulDesire = true ∧
    M.encompassesTotalHumanSexuality = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2331.marginCrossRefs.contains
      M.linkedXref2331To1604 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2332.marginCrossRefs.contains
      M.linkedXref2332To362 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2336.marginCrossRefs.contains
      M.linkedXref2336To1614 = true
  -- 2337..2350
  h2337_2350 :
    M.cardinalParent = .temperance ∧
    M.integratesSexualityInPerson = true ∧
    M.integrityOfPersonAndGift = true ∧
    M.rejectsDoubleLifeAndDuplicity = true ∧
    M.apprenticeshipInSelfMastery = true ∧
    M.governsPassionsForInnerPeace = true ∧
    M.baptismalMeansAdopted = true ∧
    M.renewedEffortAllLifeStages = true ∧
    M.lawsOfGrowthThroughFreeDecisions = true ∧
    M.personalAndCulturalTask = true ∧
    M.rightToRespectfulMoralEducation = true ∧
    M.isMoralVirtueAndGraceGift = true ∧
    M.charityIsFormMakingSelfGiftSchool = true ∧
    M.blossomsInDisinterestedFriendship = true ∧
    M.allBaptizedCalledToChastity = true ∧
    (∀ st : ChastityStateOfLife, M.stateFormValid st = true) ∧
    M.engagedCalledToContinence = true ∧
    M.engagedReserveMaritalExpressions = true
  -- 2351..2359
  h2351_2359 :
    (M.toKernelAct M.masturbationActRef).object.isIntrinsicallyDisordered = true ∧
    (M.toKernelAct M.rapeActRef).object.isIntrinsicallyDisordered = true ∧
    M.lustDisorderedIsolationFromEnds = true ∧
    M.masturbationAttenuationAcknowledged = true ∧
    M.fornicationGraveOffenseAndScandalIfYouth = true ∧
    M.pornographyGraveDisplayInjuryAndCivilDuty = true ∧
    M.prostitutionBuyerViolatesBaptismalTemple = true ∧
    M.prostitutionDestitutionBlackmailAttenuates = true ∧
    M.incestChildRapeGraverStill = true ∧
    M.homosexualActsIntrinsicallyDisordered = true ∧
    M.inclinationObjectivelyDisorderedTrial = true ∧
    M.respectCompassionSensitivityRequired = true ∧
    M.unjustDiscriminationForbidden = true ∧
    M.uniteDifficultiesToCross = true ∧
    M.homosexualPersonsCalledToChastity = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2354.marginCrossRefs.contains
      M.linkedXref2354To2523 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2356.marginCrossRefs.contains
      M.linkedXref2356To1756 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2356.marginCrossRefs.contains
      M.linkedXref2356To2297 = true
  -- 2360..2365
  h2360_2365 :
    M.sexualityOrderedToConjugalLove = true ∧
    M.physicalIntimacyPledgeOfSpiritualCommunion = true ∧
    M.notMerelyBiologicalTotalSelfGift = true ∧
    M.maritalActsNobleAndHonorable = true ∧
    M.creatorWilledJoyAndPleasure = true ∧
    M.pleasureWithinJustModeration = true ∧
    M.unitiveEndPresent = true ∧
    M.procreativeEndPresent = true ∧
    M.twofoldEndsInseparable = true ∧
    M.rootedInIrrevocablePersonalConsent = true ∧
    M.oneFleshUniqueIndissoluble = true ∧
    M.fidelityMirrorsGodAndChristChurch = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2364.marginCrossRefs.contains
      M.linkedXref2364To1646 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2365.marginCrossRefs.contains
      M.linkedXref2365To1640 = true
  -- 2366..2379
  h2366_2379 :
    (M.toKernelAct M.contraceptionActRef).object.isIntrinsicallyDisordered = true ∧
    M.fecundityIsGiftAndEnd = true ∧
    M.inseparableUnitiveProcreativeLink = true ∧
    M.spousesCooperateWithCreatorFatherhood = true ∧
    M.justReasonsForSpacingWithoutSelfishness = true ∧
    M.objectiveCriteriaBeyondSincereMotives = true ∧
    M.periodicContinenceRespectsBodyAndFreedom = true ∧
    M.contraceptionFalsifiesTotalSelfGift = true ∧
    M.lifeOrderedToEternalDestiny = true ∧
    M.stateMayInformNotCoerce = true ∧
    M.stateMayNotUsurpSpousalInitiative = true ∧
    M.anchor2373LargeFamilies.node.cccId = 2373 ∧
    M.anchor2374InfertilityLament.anchor.node.cccId = 2374 ∧
    M.anchor2374InfertilityLament.anchor.node.marginCrossRefs.contains 1654 = true ∧
    M.sterilityResearchEncouragedIfServingPerson = true ∧
    M.heterologousArtGravelyImmoral = true ∧
    M.homologousArtDissociatesActImmoral = true ∧
    M.childIsGiftNotOwedProperty = true ∧
    M.childRightToConjugalOriginAndConceptionDignity = true ∧
    M.anchor2379SpiritualFecundity.node.cccId = 2379 ∧
    M.sterilityNotAbsoluteEvil = true ∧
    M.adoptionAndServiceExpressGenerosity = true
  -- 2380..2391
  h2380_2391 :
    M.adulteryEvenTransientOrDesireForbidden = true ∧
    M.adulteryInjusticeToCovenantRightsChildren = true ∧
    M.jesusAbrogatesOldLawAccommodations = true ∧
    M.ratifiedConsummatedDissolubleOnlyByDeath = true ∧
    M.separationPreservingBondCanBeLicit = true ∧
    M.civilDivorceForRightsChildrenInheritanceTolerated = true ∧
    M.divorceGraveOffenseAgainstNaturalLaw = true ∧
    M.newCivilUnionIsPublicPermanentAdultery = true ∧
    M.divorceHarmsSpouseChildrenSociety = true ∧
    M.innocentDivorceVictimNotCulpable = true ∧
    M.polygamyViolatesEqualDignityAndUnity = true ∧
    M.formerPolygamistJusticeDutyToWivesChildren = true ∧
    M.incestCorruptsFamilyRelations = true ∧
    M.childAbuseCompoundsLifelongScandal = true ∧
    M.freeUnionContraryToMoralLaw = true ∧
    M.extraMaritalSexExcludesFromCommunion = true ∧
    M.trialMarriageIncompatibleWithDefinitiveGift = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2382.marginCrossRefs.contains
      M.linkedXref2382To1614 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2383.marginCrossRefs.contains
      M.linkedXref2383To1649 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2384.marginCrossRefs.contains
      M.linkedXref2384To1650 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2386.marginCrossRefs.contains
      M.linkedXref2386To1640 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2387.marginCrossRefs.contains
      M.linkedXref2387To1610 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2388.marginCrossRefs.contains
      M.linkedXref2388To2356 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2390.marginCrossRefs.contains
      M.linkedXref2390To1385 = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.node2391.marginCrossRefs.contains
      M.linkedXref2391To2364 = true

/-! ## Section 4: *In Brief* `B66` Core & Full Predicates (`CCC 2392..2400`) -/

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
Direct literal core for `CCC 2392`.
-/
structure InBrief2392_Core (M : CanonicalSixthCommandmentModel) : Prop where
  loveVocationInscribed : M.loveVocationInscribedInHumanity = true
  godIsPersonalLove : M.godIsPersonalLoveCommunion = true

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
Full `CCC 2392` summary requiring `IP-2380`.
-/
structure InBrief2392_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2392_Core M
  summary : M.loveFundamentalVocationSummary

/--
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
Direct literal core for `CCC 2393`.
-/
structure InBrief2393_Core (M : CanonicalSixthCommandmentModel) : Prop where
  equalDignity : M.dignityMale = M.dignityFemale
  acceptIdentity : M.dutyToAcceptSexualIdentity = true

/--
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
Full `CCC 2393` summary requiring `IP-2381`.
-/
structure InBrief2393_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2393_Core M
  summary : M.equalDignityAcceptIdentitySummary

/--
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
Direct literal core for `CCC 2394`.
-/
structure InBrief2394_Core (M : CanonicalSixthCommandmentModel) : Prop where
  christRestores : M.christRestoresCreationPurity = true
  allBaptized : M.allBaptizedCalledToChastity = true

/--
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
Full `CCC 2394` summary requiring `IP-2382`.
-/
structure InBrief2394_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2394_Core M
  summary : M.christModelChastityAllBaptizedSummary

/--
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
Direct literal core for `CCC 2395`.
-/
structure InBrief2395_Core (M : CanonicalSixthCommandmentModel) : Prop where
  integrates : M.integratesSexualityInPerson = true
  selfMastery : M.apprenticeshipInSelfMastery = true

/--
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
Full `CCC 2395` summary requiring `IP-2383`.
-/
structure InBrief2395_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2395_Core M
  summary : M.chastityIntegrationSelfMasterySummary

/--
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
Direct literal core for `CCC 2396`.
-/
structure InBrief2396_Core (M : CanonicalSixthCommandmentModel) : Prop where
  coreDisordered :
    M.lustDisorderedIsolationFromEnds = true ∧
    (M.toKernelAct M.masturbationActRef).object.isIntrinsicallyDisordered = true ∧
    (M.toKernelAct M.rapeActRef).object.isIntrinsicallyDisordered = true
  homosexualDisordered : M.homosexualActsIntrinsicallyDisordered = true

/--
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
Full `CCC 2396` summary requiring `IP-2384`.
-/
structure InBrief2396_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2396_Core M
  summary : M.graveChastitySinsEnumeratedSummary

/--
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
Direct literal core for `CCC 2397`.
-/
structure InBrief2397_Core (M : CanonicalSixthCommandmentModel) : Prop where
  indissoluble : M.matrimonialCovenant.isAbsolutelyIndissoluble = true
  fidelityMirrors : M.fidelityMirrorsGodAndChristChurch = true

/--
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
Full `CCC 2397` summary requiring `IP-2385`.
-/
structure InBrief2397_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2397_Core M
  summary : M.covenantFaithfulIndissolubleSummary

/--
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
Direct literal core for `CCC 2398`.
-/
structure InBrief2398_Core (M : CanonicalSixthCommandmentModel) : Prop where
  fecundityGift : M.fecundityIsGiftAndEnd = true
  creatorFatherhood : M.spousesCooperateWithCreatorFatherhood = true

/--
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
Full `CCC 2398` summary requiring `IP-2386`.
-/
structure InBrief2398_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2398_Core M
  summary : M.fecundityGiftCreatorFatherhoodSummary

/--
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
Direct literal core for `CCC 2399`.
-/
structure InBrief2399_Core (M : CanonicalSixthCommandmentModel) : Prop where
  contraceptionNotIntegralGood : (M.toKernelAct M.contraceptionActRef).isIntegralGood = false
  objectiveCriteria : M.objectiveCriteriaBeyondSincereMotives = true

/--
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
Full `CCC 2399` summary requiring `IP-2387`.
-/
structure InBrief2399_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2399_Core M
  summary : M.goodIntentCannotJustifySterilizationOrContraceptionSummary

/--
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Direct literal core for `CCC 2400`.
-/
structure InBrief2400_Core (M : CanonicalSixthCommandmentModel) : Prop where
  polygamyOffense : M.polygamyViolatesEqualDignityAndUnity = true
  freeUnionAndTrial :
    M.freeUnionContraryToMoralLaw = true ∧
    M.trialMarriageIncompatibleWithDefinitiveGift = true

/--
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Full `CCC 2400` summary requiring `IP-2388`.
-/
structure InBrief2400_Full (M : CanonicalSixthCommandmentModel) : Prop where
  core : InBrief2400_Core M
  summary : M.graveMarriageOffensesEnumeratedSummary

/-- Complete `B66` *In Brief* bundle (`CCC 2392..2400`). -/
structure SixthCommandmentInBriefPredicates (M : CanonicalSixthCommandmentModel) : Prop where
  ib2392 : InBrief2392_Full M
  ib2393 : InBrief2393_Full M
  ib2394 : InBrief2394_Full M
  ib2395 : InBrief2395_Full M
  ib2396 : InBrief2396_Full M
  ib2397 : InBrief2397_Full M
  ib2398 : InBrief2398_Full M
  ib2399 : InBrief2399_Full M
  ib2400 : InBrief2400_Full M

/-! ## Section 5: Direct Core Entailments & `IP-2380..2388` Full Entailments -/

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
Direct literal entailment for `CCC 2392` core.
-/
theorem body_directly_entails_inBrief2392_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2392_Core M :=
  ⟨hB.h2331_2336.2.1, hB.h2331_2336.1⟩

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
Full `CCC 2392` entailment via `IP-2380`.
-/
theorem body_entails_inBrief2392
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2380 : IP2380_LoveFundamentalVocationBridge
      (M.loveVocationInscribedInHumanity = true)
      (M.godIsPersonalLoveCommunion = true)
      M.loveFundamentalVocationSummary) :
    InBrief2392_Full M :=
  let c := body_directly_entails_inBrief2392_core M hB
  ⟨c, h2380.inscribedLoveGroundsFundamentalVocation c.loveVocationInscribed c.godIsPersonalLove⟩

/--
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
Direct literal entailment for `CCC 2393` core.
-/
theorem body_directly_entails_inBrief2393_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2393_Core M :=
  ⟨hB.h2331_2336.2.2.2.2.2.2.2.1, hB.h2331_2336.2.2.2.2.1⟩

/--
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
Full `CCC 2393` entailment via `IP-2381`.
-/
theorem body_entails_inBrief2393
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2381 : IP2381_EqualDignityAcceptIdentityBridge
      (M.dignityMale = M.dignityFemale)
      (M.dutyToAcceptSexualIdentity = true)
      M.equalDignityAcceptIdentitySummary) :
    InBrief2393_Full M :=
  let c := body_directly_entails_inBrief2393_core M hB
  ⟨c, h2381.dignityAndIdentityFormSingleNorm c.equalDignity c.acceptIdentity⟩

/--
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
Direct literal entailment for `CCC 2394` core.
-/
theorem body_directly_entails_inBrief2394_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2394_Core M :=
  ⟨hB.h2331_2336.2.2.2.2.2.2.2.2.2.2.1,
   hB.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
Full `CCC 2394` entailment via `IP-2382`.
-/
theorem body_entails_inBrief2394
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2382 : IP2382_ChristModelChastityAllBaptizedBridge
      (M.christRestoresCreationPurity = true)
      (M.allBaptizedCalledToChastity = true)
      M.christModelChastityAllBaptizedSummary) :
    InBrief2394_Full M :=
  let c := body_directly_entails_inBrief2394_core M hB
  ⟨c, h2382.christExemplarBindsAllBaptized c.christRestores c.allBaptized⟩

/--
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
Direct literal entailment for `CCC 2395` core.
-/
theorem body_directly_entails_inBrief2395_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2395_Core M :=
  ⟨hB.h2337_2350.2.1, hB.h2337_2350.2.2.2.2.1⟩

/--
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
Full `CCC 2395` entailment via `IP-2383`.
-/
theorem body_entails_inBrief2395
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2383 : IP2383_ChastityIntegrationSelfMasteryBridge
      (M.integratesSexualityInPerson = true)
      (M.apprenticeshipInSelfMastery = true)
      M.chastityIntegrationSelfMasterySummary) :
    InBrief2395_Full M :=
  let c := body_directly_entails_inBrief2395_core M hB
  ⟨c, h2383.integrationAndMasteryDefineChastity c.integrates c.selfMastery⟩

/--
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
Direct literal entailment for `CCC 2396` core.
-/
theorem body_directly_entails_inBrief2396_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2396_Core M :=
  ⟨⟨hB.h2351_2359.2.2.1, hB.h2351_2359.1, hB.h2351_2359.2.1⟩,
   hB.h2351_2359.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
Full `CCC 2396` entailment via `IP-2384`.
-/
theorem body_entails_inBrief2396
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2384 : IP2384_GraveChastitySinsEnumeratedBridge
      (M.lustDisorderedIsolationFromEnds = true ∧
       (M.toKernelAct M.masturbationActRef).object.isIntrinsicallyDisordered = true ∧
       (M.toKernelAct M.rapeActRef).object.isIntrinsicallyDisordered = true)
      (M.homosexualActsIntrinsicallyDisordered = true)
      M.graveChastitySinsEnumeratedSummary) :
    InBrief2396_Full M :=
  let c := body_directly_entails_inBrief2396_core M hB
  ⟨c, h2384.offenseListConstitutesGraveChastityBreach c.coreDisordered c.homosexualDisordered⟩

/--
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
Direct literal entailment for `CCC 2397` core.
-/
theorem body_directly_entails_inBrief2397_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2397_Core M :=
  ⟨hB.covenantIndissoluble,
   hB.h2360_2365.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
Full `CCC 2397` entailment via `IP-2385`.
-/
theorem body_entails_inBrief2397
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2385 : IP2385_CovenantFaithfulIndissolubleBridge
      (M.matrimonialCovenant.isAbsolutelyIndissoluble = true)
      (M.fidelityMirrorsGodAndChristChurch = true)
      M.covenantFaithfulIndissolubleSummary) :
    InBrief2397_Full M :=
  let c := body_directly_entails_inBrief2397_core M hB
  ⟨c, h2385.indissolubleCovenantEntailsFaithfulSummary c.indissoluble c.fidelityMirrors⟩

/--
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
Direct literal entailment for `CCC 2398` core.
-/
theorem body_directly_entails_inBrief2398_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2398_Core M :=
  ⟨hB.h2366_2379.2.1, hB.h2366_2379.2.2.2.1⟩

/--
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
Full `CCC 2398` entailment via `IP-2386`.
-/
theorem body_entails_inBrief2398
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2386 : IP2386_FecundityGiftCreatorFatherhoodBridge
      (M.fecundityIsGiftAndEnd = true)
      (M.spousesCooperateWithCreatorFatherhood = true)
      M.fecundityGiftCreatorFatherhoodSummary) :
    InBrief2398_Full M :=
  let c := body_directly_entails_inBrief2398_core M hB
  ⟨c, h2386.giftAndCooperationExpressParticipation c.fecundityGift c.creatorFatherhood⟩

/--
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
Direct literal entailment for `CCC 2399` core.
-/
theorem body_directly_entails_inBrief2399_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2399_Core M :=
  ⟨(good_end_and_consequences_cannot_redeem_intrinsic_evil
      (M.toKernelAct M.contraceptionActRef) hB.h2366_2379.1).1,
   hB.h2366_2379.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
Full `CCC 2399` entailment via `IP-2387`.
-/
theorem body_entails_inBrief2399
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2387 : IP2387_ObjectiveCriterionContraceptionSterilizationBridge
      ((M.toKernelAct M.contraceptionActRef).isIntegralGood = false)
      (M.objectiveCriteriaBeyondSincereMotives = true)
      M.goodIntentCannotJustifySterilizationOrContraceptionSummary) :
    InBrief2399_Full M :=
  let c := body_directly_entails_inBrief2399_core M hB
  ⟨c, h2387.objectiveOrderBlocksGoodEndJustification
    c.contraceptionNotIntegralGood c.objectiveCriteria⟩

/--
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Direct literal entailment for `CCC 2400` core.
-/
theorem body_directly_entails_inBrief2400_core
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    InBrief2400_Core M :=
  ⟨hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.1,
   hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Full `CCC 2400` entailment via `IP-2388`.
-/
theorem body_entails_inBrief2400
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2388 : IP2388_GraveMarriageOffensesEnumeratedBridge
      (M.polygamyViolatesEqualDignityAndUnity = true)
      (M.freeUnionContraryToMoralLaw = true ∧
       M.trialMarriageIncompatibleWithDefinitiveGift = true)
      M.graveMarriageOffensesEnumeratedSummary) :
    InBrief2400_Full M :=
  let c := body_directly_entails_inBrief2400_core M hB
  ⟨c, h2388.marriageOffenseListViolatesBondDignity c.polygamyOffense c.freeUnionAndTrial⟩

/--
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
Complete `B66` *In Brief* entailment combining `CanonicalSixthCommandmentBody`
with all nine cataloged implicit premises (`IP-2380 .. IP-2388`).
-/
theorem body_entails_sixthCommandment_inBrief
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (h2380 : IP2380_LoveFundamentalVocationBridge
      (M.loveVocationInscribedInHumanity = true)
      (M.godIsPersonalLoveCommunion = true)
      M.loveFundamentalVocationSummary)
    (h2381 : IP2381_EqualDignityAcceptIdentityBridge
      (M.dignityMale = M.dignityFemale)
      (M.dutyToAcceptSexualIdentity = true)
      M.equalDignityAcceptIdentitySummary)
    (h2382 : IP2382_ChristModelChastityAllBaptizedBridge
      (M.christRestoresCreationPurity = true)
      (M.allBaptizedCalledToChastity = true)
      M.christModelChastityAllBaptizedSummary)
    (h2383 : IP2383_ChastityIntegrationSelfMasteryBridge
      (M.integratesSexualityInPerson = true)
      (M.apprenticeshipInSelfMastery = true)
      M.chastityIntegrationSelfMasterySummary)
    (h2384 : IP2384_GraveChastitySinsEnumeratedBridge
      (M.lustDisorderedIsolationFromEnds = true ∧
       (M.toKernelAct M.masturbationActRef).object.isIntrinsicallyDisordered = true ∧
       (M.toKernelAct M.rapeActRef).object.isIntrinsicallyDisordered = true)
      (M.homosexualActsIntrinsicallyDisordered = true)
      M.graveChastitySinsEnumeratedSummary)
    (h2385 : IP2385_CovenantFaithfulIndissolubleBridge
      (M.matrimonialCovenant.isAbsolutelyIndissoluble = true)
      (M.fidelityMirrorsGodAndChristChurch = true)
      M.covenantFaithfulIndissolubleSummary)
    (h2386 : IP2386_FecundityGiftCreatorFatherhoodBridge
      (M.fecundityIsGiftAndEnd = true)
      (M.spousesCooperateWithCreatorFatherhood = true)
      M.fecundityGiftCreatorFatherhoodSummary)
    (h2387 : IP2387_ObjectiveCriterionContraceptionSterilizationBridge
      ((M.toKernelAct M.contraceptionActRef).isIntegralGood = false)
      (M.objectiveCriteriaBeyondSincereMotives = true)
      M.goodIntentCannotJustifySterilizationOrContraceptionSummary)
    (h2388 : IP2388_GraveMarriageOffensesEnumeratedBridge
      (M.polygamyViolatesEqualDignityAndUnity = true)
      (M.freeUnionContraryToMoralLaw = true ∧
       M.trialMarriageIncompatibleWithDefinitiveGift = true)
      M.graveMarriageOffensesEnumeratedSummary) :
    SixthCommandmentInBriefPredicates M :=
  { ib2392 := body_entails_inBrief2392 M hB h2380
    ib2393 := body_entails_inBrief2393 M hB h2381
    ib2394 := body_entails_inBrief2394 M hB h2382
    ib2395 := body_entails_inBrief2395 M hB h2383
    ib2396 := body_entails_inBrief2396 M hB h2384
    ib2397 := body_entails_inBrief2397 M hB h2385
    ib2398 := body_entails_inBrief2398 M hB h2386
    ib2399 := body_entails_inBrief2399 M hB h2387
    ib2400 := body_entails_inBrief2400 M hB h2388 }

/-! ## Section 6: Adjudicated Doctrinal Theorems & Lossless `BlindA` Projection -/

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
Creator and finite sex-differentiated creature inhabit strictly disjoint domains.
-/
theorem adjudicated_creator_creature_disjoint (M : CanonicalSixthCommandmentModel) :
    DomainSubject.divine M.creator ≠ DomainSubject.creature M.creature :=
  creator_ne_creature M.creator M.creature

/--
@provenance ccc_id=2334 span=0..203 register=R1_ONTOLOGY
@provenance ccc_id=2335 span=0..379 register=R1_ONTOLOGY
Male and female persons share equal dignity alongside body-soul unity and complementarity.
-/
theorem adjudicated_equal_dignity_and_body_soul_unity
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    M.dignityMale = M.dignityFemale ∧
    M.humanNature.formsSingleHumanNature = true ∧
    M.humanNature.bodyIsGood = true ∧
    M.imagesDivinePowerAndTendernessDifferently = true := by
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanNature hB.humanNatureCanonical
  exact ⟨hB.h2331_2336.2.2.2.2.2.2.2.1, hcomp.1, hcomp.2.2.2.2.2.2.1,
    hB.h2331_2336.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2341 span=0..147 register=R3_DEONTIC
@provenance ccc_id=2345 span=0..196 register=R3_DEONTIC
Chastity belongs to temperance and resists Pelagian reduction of infused virtue.
-/
theorem adjudicated_chastity_requires_temperance_and_grace
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    M.cardinalParent = .temperance ∧
    M.virtueHabit.originOf M.virtueHabit.theologicalExemplar ≠ .acquiredByHumanEffort ∧
    M.supernaturalLife.isActive = true ∧
    M.isMoralVirtueAndGraceGift = true :=
  ⟨hB.h2337_2350.1, virtue_blocks_pelagian_infused_acquisition M.virtueHabit,
   hB.supernaturalLifeActive, hB.h2337_2350.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2352 span=0..1014 register=R3_DEONTIC
Invincible ignorance removes subjective imputability while leaving masturbation objectively evil.
-/
theorem adjudicated_masturbation_objective_vs_subjective_separation
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (hdelib : (M.toKernelAct M.masturbationActRef).isDeliberate = true)
    (hign : (M.toKernelAct M.masturbationActRef).conscience.invincibleIgnorance = true)
    (hnonneg : (M.toKernelAct M.masturbationActRef).conscience.culpableNegligence = false) :
    (M.toKernelAct M.masturbationActRef).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.masturbationActRef).evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    (M.toKernelAct M.masturbationActRef) hdelib hB.h2351_2359.1 hign hnonneg

/--
@provenance ccc_id=2356 span=0..459 register=R3_DEONTIC
Deliberate rape is always objectively morally evil regardless of circumstances or end.
-/
theorem adjudicated_rape_always_intrinsically_evil
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (hdelib : (M.toKernelAct M.rapeActRef).isDeliberate = true) :
    (M.toKernelAct M.rapeActRef).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (M.toKernelAct M.rapeActRef) hdelib hB.h2351_2359.2.1

/--
@provenance ccc_id=2364 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
Ratified and consummated sacramental marriage is unique, faithful, fruitful, and indissoluble.
-/
theorem adjudicated_covenant_indissoluble_and_twofold
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    M.matrimonialCovenant.unityMonogamous = true ∧
    M.matrimonialCovenant.conjugalFidelity = true ∧
    M.matrimonialCovenant.opennessToFecundity = true ∧
    M.matrimonialCovenant.ratified = true ∧
    M.matrimonialCovenant.consummated = true ∧
    M.twofoldEndsInseparable = true := by
  have hind := ratified_consummated_marriage_indissoluble hB.covenantIndissoluble
  exact ⟨hind.2.1, hind.2.2.1, hind.2.2.2.1, hind.2.2.2.2.1, hind.2.2.2.2.2,
    hB.h2360_2365.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2370 span=0..1201 register=R3_DEONTIC
Contraception cannot be redeemed by a good end or beneficial consequences.
-/
theorem adjudicated_contraception_never_justified_by_intent
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (hdelib : (M.toKernelAct M.contraceptionActRef).isDeliberate = true) :
    (M.toKernelAct M.contraceptionActRef).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.contraceptionActRef).isIntegralGood = false ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.BirthRegulationMethod.isMorallyLicit
      .periodicContinenceNatural = true ∧
    FormalCCC.BlindA.Pillar3.SixthCommandment.BirthRegulationMethod.isMorallyLicit
      .contraception = false :=
  ⟨intrinsic_evil_object_never_good (M.toKernelAct M.contraceptionActRef) hdelib hB.h2366_2379.1,
   (good_end_and_consequences_cannot_redeem_intrinsic_evil
      (M.toKernelAct M.contraceptionActRef) hB.h2366_2379.1).1,
   rfl, rfl⟩

/--
@provenance ccc_id=2372 span=0..511 register=R3_DEONTIC
Coercive demographic laws inconsistent with natural law lack moral binding force.
-/
theorem adjudicated_coercive_demography_not_binding
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    morallyBinding = false :=
  unjust_human_law_not_morally_binding M.lawHierarchy hB.lawHierarchyCanonical
    consistentWithNatural morallyBinding hlink hunjust

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Lossless projection from a canonical model satisfying `Body` into Track A's
`SixthCommandmentSystem`, unifying both covenant sub-structures onto
`M.matrimonialCovenant` and factoring acts through `M.toKernelAct`.
-/
def canonical_to_blindA_system
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.SixthCommandment.SixthCommandmentSystem :=
  { maleAndFemale :=
      { creator := M.creator
        creature := M.creature
        humanNature := M.humanNature
        preceptPolarity := M.moralPreceptPolarity
        godIsPersonalLoveCommunion := M.godIsPersonalLoveCommunion
        loveVocationInscribedInHumanity := M.loveVocationInscribedInHumanity
        sexualityPervadesBodySoulUnity := M.sexualityPervadesBodySoulUnity
        affectsLoveProcreationAndBonds := M.affectsLoveProcreationAndBonds
        dutyToAcceptSexualIdentity := M.dutyToAcceptSexualIdentity
        complementarityPhysicalMoralSpiritual := M.complementarityPhysicalMoralSpiritual
        complementarityServesMarriageFamilySociety := M.complementarityServesMarriageFamilySociety
        dignityLevel := fun | .male => M.dignityMale | .female => M.dignityFemale
        equalPersonalDignity := hB.h2331_2336.2.2.2.2.2.2.2.1
        imagesDivinePowerAndTendernessDifferently := M.imagesDivinePowerAndTendernessDifferently
        oneFleshUnionImitatesCreatorGenerosity := M.oneFleshUnionImitatesCreatorGenerosity
        christRestoresCreationPurity := M.christRestoresCreationPurity
        sermonCoversInteriorLustfulDesire := M.sermonCoversInteriorLustfulDesire
        encompassesTotalHumanSexuality := M.encompassesTotalHumanSexuality
        linkedXref2331To1604 := M.linkedXref2331To1604
        linkedXref2332To362 := M.linkedXref2332To362
        linkedXref2336To1614 := M.linkedXref2336To1614
        xref2331Valid := hB.h2331_2336.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        xref2332Valid := hB.h2331_2336.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        xref2336Valid := hB.h2331_2336.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    chastity :=
      { virtueHabit := M.virtueHabit
        freedom := M.freedom
        cardinalParent := M.cardinalParent
        cardinalIsTemperance := hB.h2337_2350.1
        integratesSexualityInPerson := M.integratesSexualityInPerson
        integrityOfPersonAndGift := M.integrityOfPersonAndGift
        rejectsDoubleLifeAndDuplicity := M.rejectsDoubleLifeAndDuplicity
        apprenticeshipInSelfMastery := M.apprenticeshipInSelfMastery
        governsPassionsForInnerPeace := M.governsPassionsForInnerPeace
        baptismalMeansAdopted := M.baptismalMeansAdopted
        renewedEffortAllLifeStages := M.renewedEffortAllLifeStages
        lawsOfGrowthThroughFreeDecisions := M.lawsOfGrowthThroughFreeDecisions
        personalAndCulturalTask := M.personalAndCulturalTask
        rightToRespectfulMoralEducation := M.rightToRespectfulMoralEducation
        isMoralVirtueAndGraceGift := M.isMoralVirtueAndGraceGift
        charityIsFormMakingSelfGiftSchool := M.charityIsFormMakingSelfGiftSchool
        blossomsInDisinterestedFriendship := M.blossomsInDisinterestedFriendship
        allBaptizedCalledToChastity := M.allBaptizedCalledToChastity
        threeFormsNoneExcluded := fun st => by cases st <;> rfl
        engagedCalledToContinence := M.engagedCalledToContinence
        engagedReserveMaritalExpressions := M.engagedReserveMaritalExpressions }
    chastityOffenses :=
      { sinGravity := M.sinGravity
        lustAct := M.toKernelAct M.lustActRef
        masturbationAct := M.toKernelAct M.masturbationActRef
        rapeAct := M.toKernelAct M.rapeActRef
        lustDisorderedIsolationFromEnds := M.lustDisorderedIsolationFromEnds
        masturbationIntrinsicallyDisordered := hB.h2351_2359.1
        masturbationAttenuationAcknowledged := M.masturbationAttenuationAcknowledged
        fornicationGraveOffenseAndScandalIfYouth := M.fornicationGraveOffenseAndScandalIfYouth
        pornographyGraveDisplayInjuryAndCivilDuty := M.pornographyGraveDisplayInjuryAndCivilDuty
        prostitutionBuyerViolatesBaptismalTemple := M.prostitutionBuyerViolatesBaptismalTemple
        prostitutionDestitutionBlackmailAttenuates := M.prostitutionDestitutionBlackmailAttenuates
        rapeAlwaysIntrinsicallyEvil := hB.h2351_2359.2.1
        incestChildRapeGraverStill := M.incestChildRapeGraverStill
        homosexualActsIntrinsicallyDisordered := M.homosexualActsIntrinsicallyDisordered
        inclinationNeAct := (by intro h; cases h)
        inclinationObjectivelyDisorderedTrial := M.inclinationObjectivelyDisorderedTrial
        respectCompassionSensitivityRequired := M.respectCompassionSensitivityRequired
        unjustDiscriminationForbidden := M.unjustDiscriminationForbidden
        uniteDifficultiesToCross := M.uniteDifficultiesToCross
        homosexualPersonsCalledToChastity := M.homosexualPersonsCalledToChastity
        linkedXref2354To2523 := M.linkedXref2354To2523
        linkedXref2356To1756 := M.linkedXref2356To1756
        linkedXref2356To2297 := M.linkedXref2356To2297
        xref2354Valid := hB.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        xref2356Valid :=
          ⟨hB.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2351_2359.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
    conjugalLove :=
      { covenant := M.matrimonialCovenant
        sexualityOrderedToConjugalLove := M.sexualityOrderedToConjugalLove
        physicalIntimacyPledgeOfSpiritualCommunion := M.physicalIntimacyPledgeOfSpiritualCommunion
        notMerelyBiologicalTotalSelfGift := M.notMerelyBiologicalTotalSelfGift
        maritalActsNobleAndHonorable := M.maritalActsNobleAndHonorable
        creatorWilledJoyAndPleasure := M.creatorWilledJoyAndPleasure
        pleasureWithinJustModeration := M.pleasureWithinJustModeration
        unitiveEndPresent := M.unitiveEndPresent
        procreativeEndPresent := M.procreativeEndPresent
        twofoldEndsInseparable := M.twofoldEndsInseparable
        rootedInIrrevocablePersonalConsent := M.rootedInIrrevocablePersonalConsent
        oneFleshUniqueIndissoluble := M.oneFleshUniqueIndissoluble
        fidelityMirrorsGodAndChristChurch := M.fidelityMirrorsGodAndChristChurch
        linkedXref2364To1646 := M.linkedXref2364To1646
        linkedXref2365To1640 := M.linkedXref2365To1640
        xref2364Valid := hB.h2360_2365.2.2.2.2.2.2.2.2.2.2.2.2.1
        xref2365Valid := hB.h2360_2365.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    fecundity :=
      { lawHierarchy := M.lawHierarchy
        contraceptionAct := M.toKernelAct M.contraceptionActRef
        contraceptionIntrinsicallyDisordered := hB.h2366_2379.1
        fecundityIsGiftAndEnd := M.fecundityIsGiftAndEnd
        inseparableUnitiveProcreativeLink := M.inseparableUnitiveProcreativeLink
        spousesCooperateWithCreatorFatherhood := M.spousesCooperateWithCreatorFatherhood
        justReasonsForSpacingWithoutSelfishness := M.justReasonsForSpacingWithoutSelfishness
        objectiveCriteriaBeyondSincereMotives := M.objectiveCriteriaBeyondSincereMotives
        periodicContinenceRespectsBodyAndFreedom := M.periodicContinenceRespectsBodyAndFreedom
        contraceptionFalsifiesTotalSelfGift := M.contraceptionFalsifiesTotalSelfGift
        lifeOrderedToEternalDestiny := M.lifeOrderedToEternalDestiny
        stateMayInformNotCoerce := M.stateMayInformNotCoerce
        stateMayNotUsurpSpousalInitiative := M.stateMayNotUsurpSpousalInitiative
        anchor2373LargeFamilies := M.anchor2373LargeFamilies
        anchor2373Exact := hB.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.1
        anchor2374InfertilityLament := M.anchor2374InfertilityLament
        anchor2374Exact := hB.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.1
        anchor2374Xref1654 := hB.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sterilityResearchEncouragedIfServingPerson := M.sterilityResearchEncouragedIfServingPerson
        heterologousArtGravelyImmoral := M.heterologousArtGravelyImmoral
        homologousArtDissociatesActImmoral := M.homologousArtDissociatesActImmoral
        childIsGiftNotOwedProperty := M.childIsGiftNotOwedProperty
        childRightToConjugalOriginAndConceptionDignity :=
          M.childRightToConjugalOriginAndConceptionDignity
        anchor2379SpiritualFecundity := M.anchor2379SpiritualFecundity
        anchor2379Exact := hB.h2366_2379.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sterilityNotAbsoluteEvil := M.sterilityNotAbsoluteEvil
        adoptionAndServiceExpressGenerosity := M.adoptionAndServiceExpressGenerosity }
    marriageOffenses :=
      { covenant := M.matrimonialCovenant
        sinGravity := M.sinGravity
        adulteryEvenTransientOrDesireForbidden := M.adulteryEvenTransientOrDesireForbidden
        adulteryInjusticeToCovenantRightsChildren := M.adulteryInjusticeToCovenantRightsChildren
        jesusAbrogatesOldLawAccommodations := M.jesusAbrogatesOldLawAccommodations
        ratifiedConsummatedDissolubleOnlyByDeath := M.ratifiedConsummatedDissolubleOnlyByDeath
        separationPreservingBondCanBeLicit := M.separationPreservingBondCanBeLicit
        civilDivorceForRightsChildrenInheritanceTolerated :=
          M.civilDivorceForRightsChildrenInheritanceTolerated
        divorceGraveOffenseAgainstNaturalLaw := M.divorceGraveOffenseAgainstNaturalLaw
        newCivilUnionIsPublicPermanentAdultery := M.newCivilUnionIsPublicPermanentAdultery
        divorceHarmsSpouseChildrenSociety := M.divorceHarmsSpouseChildrenSociety
        innocentDivorceVictimNotCulpable := M.innocentDivorceVictimNotCulpable
        polygamyViolatesEqualDignityAndUnity := M.polygamyViolatesEqualDignityAndUnity
        formerPolygamistJusticeDutyToWivesChildren := M.formerPolygamistJusticeDutyToWivesChildren
        incestCorruptsFamilyRelations := M.incestCorruptsFamilyRelations
        childAbuseCompoundsLifelongScandal := M.childAbuseCompoundsLifelongScandal
        freeUnionContraryToMoralLaw := M.freeUnionContraryToMoralLaw
        extraMaritalSexExcludesFromCommunion := M.extraMaritalSexExcludesFromCommunion
        trialMarriageIncompatibleWithDefinitiveGift := M.trialMarriageIncompatibleWithDefinitiveGift
        linkedXref2382To1614 := M.linkedXref2382To1614
        linkedXref2383To1649 := M.linkedXref2383To1649
        linkedXref2384To1650 := M.linkedXref2384To1650
        linkedXref2386To1640 := M.linkedXref2386To1640
        linkedXref2387To1610 := M.linkedXref2387To1610
        linkedXref2388To2356 := M.linkedXref2388To2356
        linkedXref2390To1385 := M.linkedXref2390To1385
        linkedXref2391To2364 := M.linkedXref2391To2364
        xrefsValid :=
          ⟨hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hB.h2380_2391.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ } }

/--
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
Confirms that the projected Track A system satisfies `isCanonical = true`.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalSixthCommandmentModel) (hB : CanonicalSixthCommandmentBody M) :
    (canonical_to_blindA_system M hB).isCanonical = true := by
  have h1 := hB.h2331_2336
  have h2 := hB.h2337_2350
  have h3 := hB.h2351_2359
  have h4 := hB.h2360_2365
  have h5 := hB.h2366_2379
  have h6 := hB.h2380_2391
  simp [canonical_to_blindA_system,
    FormalCCC.BlindA.Pillar3.SixthCommandment.SixthCommandmentSystem.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.MaleAndFemaleFoundation.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.VocationToChastity.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.ChastityOffensesDoctrine.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.ConjugalLoveDoctrine.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.FecundityAndParenthoodDoctrine.isCanonical,
    FormalCCC.BlindA.Pillar3.SixthCommandment.MarriageOffensesDoctrine.isCanonical,
    hB.creatorInfinite, hB.creatorSimple, hB.creatorEternal,
    hB.creatureFinite, hB.creatureSexDiff,
    hB.humanNatureCanonical, hB.preceptPolarityCanonical,
    hB.virtueHabitCanonical, hB.freedomAuthentic,
    hB.sinGravityCanonical, hB.covenantIndissoluble, hB.lawHierarchyCanonical,
    h1, h2, h3, h4, h5, h6]
  rfl

end FormalCCC.Adjudicated.Pillar3.SixthCommandment
