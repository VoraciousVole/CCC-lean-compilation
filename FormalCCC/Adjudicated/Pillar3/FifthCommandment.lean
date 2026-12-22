import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.FifthCommandment
import FormalCCC.BlindB.Pillar3.FifthCommandment
import FormalCCC.ImplicitPremises.Pillar3.FifthCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_21_FifthCommandment`
(`CCC 2258..2330`, Tier 1, `73` paragraphs: `R1=4, R2=0, R3=67, R4=2`,
`inBriefBlock_65` / `B65: 2318..2330`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.FifthCommandment`
  and `FormalCCC.BlindB.Pillar3.FifthCommandment` over `CCC 2258..2317` body doctrine
  and *In Brief* block `B65` (`2318..2330`).
- Verifies all `73 / 73` nodes, primary registers (`4 R1, 0 R2, 67 R3, 2 R4`),
  secondary registers (`33` non-empty nodes), margin cross-references (`44` non-empty
  nodes, including bidirectional `2267 <-> 2306`, `2298 -> [2267]`, `2308 -> [2266]`,
  `2283 -> [1037]`), and the 2018 CDF *Rescriptum* revision of `CCC 2267`
  (`span=0..933`, `margin=[2306]`, benchmark `T1-F11-03`).
- Keeps `CanonicalFifthCommandmentModel` completely unconstrained with **zero**
  proof fields (not even nested) so Stage 3 counterfeit `M_heretic` mutants
  (including one-element collapse and negated-flag mutants) remain freely inhabited
  without `CanonicalFifthCommandmentBody`.
- Exposes `Ω₀`-alignable singletons (`creator`, `creature`, `humanNature`, `life`,
  `sinGravity`, `lawHierarchy`, `moralPreceptPolarity`, `socialJusticePrinciples`),
  decoupled `personLedger` predicates, and unified `Act` / `toKernelAct`.
- Isolates every unstated `B65`, 2018 `CCC 2267`, and cross-cluster bridge premise
  inside `FormalCCC.ImplicitPremises.Pillar3.FifthCommandment` (`IP-2360 .. IP-2369`).
- Anchors both `R4_PASTORAL` paragraphs (`2283`, `2330`) structurally via
  `PastoralAnchor` and `LiturgicalPrayerAnchor` with zero vacuous `True` theorems.

All comments use original paraphrased prose and refer to premise catalog entries
as `implicit-premise` items.
-/

namespace FormalCCC.Adjudicated.Pillar3.FifthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.FifthCommandment
open FormalCCC.BlindA.Pillar3.FifthCommandment
  (DefenseForceLevel DeathPenaltyContext GraveLifeOffenseKind)
open FormalCCC.BlindB.Pillar3.FifthCommandment
  (DeonticVerdict DeathPenaltyEvaluation evaluateDefense evaluateDeathPenalty2018
   evaluateJustWar justWarAllConditionsMet)

/-! ## Section 1: Structural Alignment, `B65`, and Margin Cross-References -/

/--
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2330 span=0..77 register=R4_PASTORAL
Verified cluster descriptor for `P3_21_FifthCommandment` (`CCC 2258..2330`).
-/
def adjClusterRef_P3_21 : ClusterRef :=
  { clusterId := "P3_21_FifthCommandment"
    pillar := 3
    startId := 2258
    endId := 2330
    dominantRegister := .R3_DEONTIC }

/-- Ordered slice of all `73` structural nodes (`CCC 2258..2330`). -/
def adjFifthCommandmentNodes : List ParagraphNode :=
  p3Chunk11.drop 17 ++ p3Chunk12.take 40

/-- Lookup helper for `CCC 2258`. -/
def node2258 : ParagraphNode := p3Chunk11[17]'(by decide)
/-- Lookup helper for `CCC 2263`. -/
def node2263 : ParagraphNode := p3Chunk11[22]'(by decide)
/-- Lookup helper for `CCC 2267` (2018 revision, `charLength=933`, `margin=[2306]`). -/
def node2267 : ParagraphNode := p3Chunk11[26]'(by decide)
/-- Lookup helper for `CCC 2270`. -/
def node2270 : ParagraphNode := p3Chunk11[29]'(by decide)
/-- Lookup helper for `CCC 2283` (`R4_PASTORAL`, `margin=[1037]`). -/
def node2283 : ParagraphNode := p3Chunk11[42]'(by decide)
/-- Lookup helper for `CCC 2289`. -/
def node2289 : ParagraphNode := p3Chunk11[48]'(by decide)
/-- Lookup helper for `CCC 2296`. -/
def node2296 : ParagraphNode := p3Chunk12[5]'(by decide)
/-- Lookup helper for `CCC 2298` (`margin=[2267]`). -/
def node2298 : ParagraphNode := p3Chunk12[7]'(by decide)
/-- Lookup helper for `CCC 2306` (`margin=[2267]`). -/
def node2306 : ParagraphNode := p3Chunk12[15]'(by decide)
/-- Lookup helper for `CCC 2308` (`margin=[2266]`). -/
def node2308 : ParagraphNode := p3Chunk12[17]'(by decide)
/-- Lookup helper for `CCC 2317`. -/
def node2317 : ParagraphNode := p3Chunk12[26]'(by decide)
/-- Lookup helper for `CCC 2330` (`R4_PASTORAL`, `Mt 5:9`). -/
def node2330 : ParagraphNode := p3Chunk12[39]'(by decide)

/-- Verified structural `PastoralAnchor` for `R4_PASTORAL` paragraph `CCC 2283`. -/
def canonicalPastoralAnchor2283 : PastoralAnchor :=
  { node := node2283
    span := { cccId := 2283, spanStart := 0, spanEnd := 235, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Verified structural `LiturgicalPrayerAnchor` for `R4_PASTORAL` paragraph `CCC 2330` (`Mt 5:9`). -/
def canonicalPeacemakerAnchor2330 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2330
        span := { cccId := 2330, spanStart := 0, spanEnd := 77, register := .R4_PASTORAL }
        isPastoral := rfl
        validNode := rfl
        validSpan := rfl }
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2260 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
@provenance ccc_id=2283 span=0..235 register=R4_PASTORAL
@provenance ccc_id=2298 span=0..711 register=R3_DEONTIC
@provenance ccc_id=2305 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=2306 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2318 span=0..94 register=R1_ONTOLOGY
@provenance ccc_id=2319 span=0..182 register=R1_ONTOLOGY
@provenance ccc_id=2330 span=0..77 register=R4_PASTORAL
Verifies `inBriefBlock_65` (`B65`), exact `73`-node IDs (`2258..2330`), primary registers
(`4 R1, 0 R2, 67 R3, 2 R4`), secondary register distributions (`33` non-empty nodes),
margin cross-references (`44` non-empty nodes, all in `bodyIds`), and `CCC 2267` metadata.
-/
theorem adjudicated_inBriefBlock_B65_aligned :
    adjClusterRef_P3_21.isValid = true ∧
    inBriefBlock_65.blockId = "B65" ∧
    inBriefBlock_65.pillar = 3 ∧
    blockValid inBriefBlock_65 = true ∧
    inBriefBlock_65.isCrossArticle = false ∧
    inBriefBlock_65.bodyIds = List.range' 2258 60 ∧
    inBriefBlock_65.inBriefIds = List.range' 2318 13 ∧
    adjFifthCommandmentNodes.length = 73 ∧
    adjFifthCommandmentNodes.map (·.cccId) = List.range' 2258 73 ∧
    adjFifthCommandmentNodes.all nodeValid = true ∧
    adjFifthCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 4 ∧
    adjFifthCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjFifthCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 67 ∧
    adjFifthCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 ∧
    adjFifthCommandmentNodes.countP (fun n => !n.secondaryRegisters.isEmpty) = 33 ∧
    adjFifthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 18 ∧
    adjFifthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 5 ∧
    adjFifthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 6 ∧
    adjFifthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 7 ∧
    adjFifthCommandmentNodes.countP (fun n => !n.marginCrossRefs.isEmpty) = 44 ∧
    (adjFifthCommandmentNodes.filter (fun n => 2258 ≤ n.cccId && n.cccId ≤ 2317)).countP
      (fun n => !n.marginCrossRefs.isEmpty) = 44 ∧
    node2267.cccId = 2267 ∧
    node2267.charLength = 933 ∧
    node2267.primaryRegister = .R3_DEONTIC ∧
    node2267.marginCrossRefs = [2306] ∧
    node2267.editionNote.isSome = true ∧
    node2298.marginCrossRefs = [2267] ∧
    node2306.marginCrossRefs = [2267] ∧
    node2308.marginCrossRefs = [2266] ∧
    node2283.marginCrossRefs = [1037] ∧
    node2258.marginCrossRefs = [356] ∧
    node2263.marginCrossRefs = [1737] ∧
    node2270.marginCrossRefs = [1703, 357] ∧
    node2289.marginCrossRefs = [2113, 364] ∧
    node2296.marginCrossRefs = [2301] ∧
    node2317.marginCrossRefs = [1938, 1941, 2538] := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`CanonicalFifthCommandmentModel`) -/

/--
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2259 span=0..472 register=R3_DEONTIC
@provenance ccc_id=2260 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2262 span=0..312 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2264 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2265 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2266 span=0..664 register=R3_DEONTIC
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
@provenance ccc_id=2268 span=0..435 register=R3_DEONTIC
@provenance ccc_id=2269 span=0..767 register=R3_DEONTIC
@provenance ccc_id=2270 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2271 span=0..615 register=R3_DEONTIC
@provenance ccc_id=2272 span=0..579 register=R3_DEONTIC
@provenance ccc_id=2273 span=0..1281 register=R3_DEONTIC
@provenance ccc_id=2274 span=0..551 register=R3_DEONTIC
@provenance ccc_id=2275 span=0..708 register=R3_DEONTIC
@provenance ccc_id=2276 span=0..151 register=R3_DEONTIC
@provenance ccc_id=2277 span=0..543 register=R3_DEONTIC
@provenance ccc_id=2278 span=0..484 register=R3_DEONTIC
@provenance ccc_id=2279 span=0..457 register=R3_DEONTIC
@provenance ccc_id=2280 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2281 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2282 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2283 span=0..235 register=R4_PASTORAL
@provenance ccc_id=2284 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2285 span=0..570 register=R3_DEONTIC
@provenance ccc_id=2286 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2287 span=0..263 register=R3_DEONTIC
@provenance ccc_id=2288 span=0..409 register=R3_DEONTIC
@provenance ccc_id=2289 span=0..385 register=R3_DEONTIC
@provenance ccc_id=2290 span=0..255 register=R3_DEONTIC
@provenance ccc_id=2291 span=0..338 register=R3_DEONTIC
@provenance ccc_id=2292 span=0..153 register=R3_DEONTIC
@provenance ccc_id=2293 span=0..557 register=R3_DEONTIC
@provenance ccc_id=2294 span=0..550 register=R3_DEONTIC
@provenance ccc_id=2295 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2296 span=0..559 register=R3_DEONTIC
@provenance ccc_id=2297 span=0..626 register=R3_DEONTIC
@provenance ccc_id=2298 span=0..711 register=R3_DEONTIC
@provenance ccc_id=2299 span=0..274 register=R3_DEONTIC
@provenance ccc_id=2300 span=0..222 register=R3_DEONTIC
@provenance ccc_id=2301 span=0..271 register=R3_DEONTIC
@provenance ccc_id=2302 span=0..569 register=R3_DEONTIC
@provenance ccc_id=2303 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2304 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2305 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=2306 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2307 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2308 span=0..308 register=R3_DEONTIC
@provenance ccc_id=2309 span=0..894 register=R3_DEONTIC
@provenance ccc_id=2310 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2311 span=0..189 register=R3_DEONTIC
@provenance ccc_id=2312 span=0..227 register=R3_DEONTIC
@provenance ccc_id=2313 span=0..457 register=R3_DEONTIC
@provenance ccc_id=2314 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2315 span=0..585 register=R3_DEONTIC
@provenance ccc_id=2316 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2317 span=0..663 register=R3_DEONTIC
@provenance ccc_id=2318 span=0..94 register=R1_ONTOLOGY
@provenance ccc_id=2319 span=0..182 register=R1_ONTOLOGY
@provenance ccc_id=2320 span=0..109 register=R3_DEONTIC
@provenance ccc_id=2321 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2322 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2323 span=0..155 register=R3_DEONTIC
@provenance ccc_id=2324 span=0..178 register=R3_DEONTIC
@provenance ccc_id=2325 span=0..102 register=R3_DEONTIC
@provenance ccc_id=2326 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2327 span=0..193 register=R3_DEONTIC
@provenance ccc_id=2328 span=0..196 register=R3_DEONTIC
@provenance ccc_id=2329 span=0..141 register=R3_DEONTIC
@provenance ccc_id=2330 span=0..77 register=R4_PASTORAL
Unconstrained canonical semantic model for `P3_21_FifthCommandment` (`CCC 2258..2330`).
Contains **zero** proof fields and **zero** locked booleans so Stage 3 counterfeit
`M_heretic` mutants (one-element collapse, negated `CCC 2267`, invalid defense,
unbounded just-war, etc.) remain freely inhabited without `CanonicalFifthCommandmentBody`.
-/
structure CanonicalFifthCommandmentModel where
  -- Shared `Ω₀`-alignable Kernel singletons
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  life : SupernaturalLife
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  moralPreceptPolarity : MoralPreceptPolarity
  socialJusticePrinciples : SocialJusticePrinciples
  -- Shared `Ω₀`-alignable Person carrier & decoupled `personLedger` predicates
  Person : Type
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personCanBeSaved : Person → Bool
  innocentPerson : Person
  aggressorPerson : Person
  dyingPerson : Person
  -- Shared `Ω₀`-alignable Act carrier & Kernel moral-act factorization
  Act : Type
  toKernelAct : Act → MoralAct
  murderInnocentAct : Act
  legitimateDefenseAct : Act
  euthanasiaGoodFaithAct : Act
  suicideDuressAct : Act
  tortureAct : Act
  -- §1 Respect for human life (`CCC 2258..2262`, incl. `R1 2260`)
  lifeSacredFromOriginToEnd : Bool
  godAloneLordOfLife : Bool
  bearsImageOfGod : Bool
  noClaimToDestroyInnocentDirectly : Bool
  fratricideRevealsPostFallEnvyAndAnger : Bool
  covenantMarksBloodAsSacredLifeSign : Bool
  murderOpposesDignityGoldenRuleHoliness : Bool
  prohibitionBindsAlwaysAndEverywhere : Bool
  sermonDeepensToRejectAngerHatredVengeance : Bool
  evangelicalCallToLoveEnemies : Bool
  -- §2 Legitimate defense, double effect, penal justice (`CCC 2263..2266`)
  defenseDoubleEffect : DoubleEffectBoundary
  defenseForceLevel : DefenseForceLevel
  defenseAgainstUnjustAggressor : Bool
  defensePreservationOfLifeIntended : Bool
  defenseAggressorDeathUnintended : Bool
  defenseProtectingOthersOrCommonGood : Bool
  loveOfSelfGroundsRightToLife : Bool
  dutyWhenResponsibleForOthers : Bool
  authorityMayUseArmsAgainstAggressors : Bool
  punishmentGuardsCommonGoodAndOrder : Bool
  punishmentProportionateToOffenseGravity : Bool
  punishmentRedressesIntroducedDisorder : Bool
  punishmentExpiativeWhenWillinglyAccepted : Bool
  punishmentMedicinalCorrectionAim : Bool
  -- §2b 2018 CDF revision of `CCC 2267` (`span=0..933`, `margin=[2306]`, `T1-F11-03`)
  dpContext : DeathPenaltyContext
  dpFairTrialConducted : Bool
  dpHistoricallyToleratedAsExtreme : Bool
  dpDignityPersistsAfterGraveCrime : Bool
  dpRenewedUnderstandingOfPenalSanctions : Bool
  dpDetentionProtectsWithoutEndingRedemption : Bool
  dpInadmissibleAsAttackOnDignity : Bool
  dpChurchPromotesWorldwideAbolition : Bool
  dpLinkedCrossRef2306 : Nat
  -- §3 Homicide, abortion, embryo ethics, euthanasia, suicide (`CCC 2268..2283`)
  directKillingGravelySinful : Bool
  voluntaryCooperationCriesForVengeance : Bool
  eugenicsOrPublicHealthCannotJustifyMurder : Bool
  indirectIntentionalKillingForbidden : Bool
  refusingAidToEndangeredForbidden : Bool
  toleratingMurderousFamineIsGraveInjustice : Bool
  usuryLeadingToHungerImputableHomicide : Bool
  unintentionalLethalActNotImputableIfProportionate : Bool
  recklessDisproportionateActStillGrave : Bool
  protectedFromConception : Bool
  personRightsFromFirstMoment : Bool
  directAbortionAsEndOrMeansUnchangeablyEvil : Bool
  infanticideAbominableCrime : Bool
  formalCooperationIncursLataeSententiaeExcomm : Bool
  canonConditionsSatisfied : Bool
  penaltyClarifiesGravityWithoutLimitingMercy : Bool
  civilLawMustProtectInalienableRightToLife : Bool
  deprivingCategoryUnderminesRuleOfLaw : Bool
  embryoDefendedCaredHealedAsPerson : Bool
  prenatalDiagnosisLicitOnlyForHealing : Bool
  diagnosisForPotentialAbortionForbidden : Bool
  therapeuticEmbryoCareLicitIfProportionate : Bool
  producingDisposableEmbryosImmoral : Bool
  nonTherapeuticGeneticSelectionImmoral : Bool
  palliativeDoubleEffect : DoubleEffectBoundary
  specialRespectForSickAndDisabled : Bool
  directEuthanasiaActOrOmissionForbidden : Bool
  goodFaithErrorDoesNotAlterMurderSpecies : Bool
  discontinuingDisproportionateCareLicit : Bool
  decisionByPatientOrEntitledProxy : Bool
  ordinaryCareCannotBeInterrupted : Bool
  painkillersLicitIfDeathUnintendedSideEffect : Bool
  palliativeCareIsDisinterestedCharity : Bool
  stewardsNotOwnersOfLife : Bool
  suicideViolatesSelfNeighborGodLove : Bool
  suicideScandalWhenIntendedAsExample : Bool
  suicideVoluntaryCooperationForbidden : Bool
  psychologicalDisturbanceOrFearDiminishesCulpa : Bool
  nonDespairOfEternalSalvation : Bool
  godCanGrantSalutaryRepentance : Bool
  churchPraysForDeceased : Bool
  anchor2283CccId : Nat
  anchor2283CrossRef1037 : Nat
  -- §4 Scandal (`CCC 2284..2287`)
  scandalLeadsAnotherIntoEvil : Bool
  scandalGraveWhenDeliberatelyInducingGraveSin : Bool
  scandalAggravatedByAuthorityOrWeakness : Bool
  scandalGraveForTeachersAndOfficeHolders : Bool
  scandalLawsAndInstitutionsProvoke : Bool
  scandalBusinessFraudAndOpinionManipulationGuilty : Bool
  scandalPowerMisuseIncursResponsibility : Bool
  -- §5 Health, research, transplant, torture, dying (`CCC 2288..2301`)
  reasonableCareForLifeAndHealth : Bool
  societyAidsBasicLivingConditions : Bool
  bodyGoodYetNotAbsoluteValue : Bool
  rejectsNeoPaganCultOfBody : Bool
  temperanceAvoidsExcessAndRecklessness : Bool
  nonTherapeuticDrugUseGraveOffense : Bool
  drugTraffickingDirectCooperationInEvil : Bool
  experimentsCanAdvanceHealing : Bool
  scienceOrderedToPersonNotUltimateMeaning : Bool
  illusionOfMoralNeutralityRejected : Bool
  efficiencyAndIdeologyDoNotSetMorality : Bool
  subjectConsentCannotValidateDignityHarm : Bool
  noDisproportionateRiskOrMissingConsent : Bool
  organTransplantRequiresProportionateRisk : Bool
  postMortemOrganDonationMeritorious : Bool
  explicitDonorOrProxyConsentRequired : Bool
  noDirectMutilationOrKillingForOthers : Bool
  kidnappingHostageTerrorismTortureWrong : Bool
  nonTherapeuticMutilationSterilizationWrong : Bool
  historicalCrueltyAbolitionRequired : Bool
  linkedCrossRef2267From2298 : Nat
  dyingReceiveCarePrayerAndSacraments : Bool
  burialOfDeadIsCorporalMercy : Bool
  autopsiesAndPostMortemDonationPermitted : Bool
  cremationPermittedIffNotDenyingResurrection : Bool
  -- §6 Peace and just-war criteria (`CCC 2302..2317`, incl. `R1 2305`)
  angerForVengeanceIllicitRestitutionGood : Bool
  deliberateDesireToKillIsMortalSin : Bool
  deliberateHatredOpposesCharity : Bool
  peaceIsTranquillityOfOrderJusticeCharity : Bool
  earthlyPeaceImageOfChristsPeace : Bool
  nonviolentWitnessSafeguardsRights : Bool
  linkedCrossRef2267From2306 : Nat
  dutyToAvoidWarAndPrayForPeace : Bool
  lawfulDefenseOnlyAbsentWorldAuthority : Bool
  jwLastingGraveCertainDamage : Bool
  jwOtherMeansImpracticalOrIneffective : Bool
  jwSeriousProspectsOfSuccess : Bool
  jwNoGraverEvilsProduced : Bool
  prudentialJudgmentOfAuthorities : Bool
  conscientiousObjectionEquitableProvision : Bool
  moralLawValidDuringArmedConflict : Bool
  nonCombatantsWoundedPrisonersProtected : Bool
  genocideOrdersMortalSinDutyToResist : Bool
  blindObedienceNeverExcusesWarCrimes : Bool
  indiscriminateCityOrWmdDestructionCondemned : Bool
  armsRaceHarmsPoorAndEscalatesConflict : Bool
  armsProductionAndTradeMustBeRegulated : Bool
  overcomingInjusticeAndPrideBuildsPeace : Bool
  -- §7 `R4` anchor ID & unconstrained *In Brief* `B65` target propositions (`CCC 2318..2330`)
  anchor2330CccId : Nat
  inBrief2318_everyLifeInGodsHand : Prop
  inBrief2319_sacredFromConceptionToNaturalDeath : Prop
  inBrief2321_defenseRightAndGraveDuty : Prop
  inBrief2322_directAbortionGraveCrimeWithExcomm : Prop
  inBrief2323_embryoTreatedAsHumanPerson : Prop
  inBrief2325_suicideOffendsJusticeHopeCharity : Prop
  inBrief2327_mustDoAllReasonablyPossibleToAvoidWar : Prop
  inBrief2329_armsRaceGravelyInjuresThePoor : Prop

/-! ## Section 3: Frozen Canonical Body (`CanonicalFifthCommandmentBody`) -/

/--
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
Frozen canonical doctrinal predicate locking `CCC 2258..2317` (including the 2018
`CCC 2267` revision, `margin=[2306]`, and both `R4` anchor IDs `2283` and `2330`),
decoupled `personLedger` non-degeneracy, and `Ω₀`-singleton canonicality while leaving
all eight `inBrief*` bridge-target propositions unconstrained.
-/
structure CanonicalFifthCommandmentBody (M : CanonicalFifthCommandmentModel) : Prop where
  -- Shared `Ω₀`-singleton canonicality
  creator_canonical :
    M.creator.isInfinite = true ∧ M.creator.isSimple = true ∧ M.creator.isEternal = true
  creature_finite : M.creature.isFinite = true
  humanNature_canonical : M.humanNature.isCanonical = true
  life_canonical : M.life.isActive = true
  sinGravity_canonical : M.sinGravity.isCanonical = true
  lawHierarchy_canonical : M.lawHierarchy.isCanonical = true
  preceptPolarity_canonical : M.moralPreceptPolarity.isCanonical = true
  socialJustice_canonical : M.socialJusticePrinciples.isCanonical = true
  -- Decoupled `personLedger` non-degeneracy
  persons_distinct : M.innocentPerson ≠ M.aggressorPerson
  innocent_living_baptized :
    M.personIsLiving M.innocentPerson = true ∧ M.personIsBaptized M.innocentPerson = true
  dying_savable :
    M.personIsLiving M.dyingPerson = true ∧ M.personCanBeSaved M.dyingPerson = true
  -- §1 Respect for human life (`CCC 2258..2262`)
  c2258_2262_lifeFoundation :
    M.lifeSacredFromOriginToEnd = true ∧
    M.godAloneLordOfLife = true ∧
    M.bearsImageOfGod = true ∧
    M.noClaimToDestroyInnocentDirectly = true ∧
    M.fratricideRevealsPostFallEnvyAndAnger = true ∧
    M.covenantMarksBloodAsSacredLifeSign = true ∧
    M.murderOpposesDignityGoldenRuleHoliness = true ∧
    M.prohibitionBindsAlwaysAndEverywhere = true ∧
    M.sermonDeepensToRejectAngerHatredVengeance = true ∧
    M.evangelicalCallToLoveEnemies = true
  -- §2 Legitimate defense & penal justice (`CCC 2263..2266`)
  c2263_2265_defense :
    M.defenseDoubleEffect.isAdmissible = true ∧
    M.defenseForceLevel.isLawful = true ∧
    M.defenseAgainstUnjustAggressor = true ∧
    M.defensePreservationOfLifeIntended = true ∧
    M.defenseAggressorDeathUnintended = true ∧
    M.defenseProtectingOthersOrCommonGood = true ∧
    M.loveOfSelfGroundsRightToLife = true ∧
    M.dutyWhenResponsibleForOthers = true ∧
    M.authorityMayUseArmsAgainstAggressors = true
  c2266_punishment :
    M.punishmentGuardsCommonGoodAndOrder = true ∧
    M.punishmentProportionateToOffenseGravity = true ∧
    M.punishmentRedressesIntroducedDisorder = true ∧
    M.punishmentExpiativeWhenWillinglyAccepted = true ∧
    M.punishmentMedicinalCorrectionAim = true
  -- §2b Explicit 2018 CDF revision of `CCC 2267` (`span=0..933`, `margin=[2306]`, `T1-F11-03`)
  c2267_deathPenalty2018 :
    M.dpContext = .modernEffectiveDetention ∧
    M.dpDignityPersistsAfterGraveCrime = true ∧
    M.dpRenewedUnderstandingOfPenalSanctions = true ∧
    M.dpDetentionProtectsWithoutEndingRedemption = true ∧
    M.dpInadmissibleAsAttackOnDignity = true ∧
    M.dpInadmissibleAsAttackOnDignity = M.socialJusticePrinciples.deathPenaltyInadmissibleInModernContext ∧
    M.dpChurchPromotesWorldwideAbolition = true ∧
    M.dpLinkedCrossRef2306 = 2306
  -- §3 Homicide, abortion, embryo ethics, euthanasia, suicide (`CCC 2268..2283`)
  c2268_2269_homicide :
    M.directKillingGravelySinful = true ∧
    M.voluntaryCooperationCriesForVengeance = true ∧
    M.eugenicsOrPublicHealthCannotJustifyMurder = true ∧
    M.indirectIntentionalKillingForbidden = true ∧
    M.refusingAidToEndangeredForbidden = true ∧
    M.toleratingMurderousFamineIsGraveInjustice = true ∧
    M.usuryLeadingToHungerImputableHomicide = true ∧
    M.unintentionalLethalActNotImputableIfProportionate = true ∧
    M.recklessDisproportionateActStillGrave = true
  c2270_2275_unbornAndEmbryo :
    M.protectedFromConception = true ∧
    M.personRightsFromFirstMoment = true ∧
    M.directAbortionAsEndOrMeansUnchangeablyEvil = true ∧
    M.infanticideAbominableCrime = true ∧
    M.formalCooperationIncursLataeSententiaeExcomm = true ∧
    M.canonConditionsSatisfied = true ∧
    M.penaltyClarifiesGravityWithoutLimitingMercy = true ∧
    M.civilLawMustProtectInalienableRightToLife = true ∧
    M.deprivingCategoryUnderminesRuleOfLaw = true ∧
    M.embryoDefendedCaredHealedAsPerson = true ∧
    M.prenatalDiagnosisLicitOnlyForHealing = true ∧
    M.diagnosisForPotentialAbortionForbidden = true ∧
    M.therapeuticEmbryoCareLicitIfProportionate = true ∧
    M.producingDisposableEmbryosImmoral = true ∧
    M.nonTherapeuticGeneticSelectionImmoral = true
  c2276_2279_endOfLife :
    M.palliativeDoubleEffect.isAdmissible = true ∧
    M.specialRespectForSickAndDisabled = true ∧
    M.directEuthanasiaActOrOmissionForbidden = true ∧
    M.goodFaithErrorDoesNotAlterMurderSpecies = true ∧
    M.discontinuingDisproportionateCareLicit = true ∧
    M.decisionByPatientOrEntitledProxy = true ∧
    M.ordinaryCareCannotBeInterrupted = true ∧
    M.painkillersLicitIfDeathUnintendedSideEffect = true ∧
    M.palliativeCareIsDisinterestedCharity = true
  c2280_2283_suicideAndHope :
    M.stewardsNotOwnersOfLife = true ∧
    M.suicideViolatesSelfNeighborGodLove = true ∧
    M.suicideScandalWhenIntendedAsExample = true ∧
    M.suicideVoluntaryCooperationForbidden = true ∧
    M.psychologicalDisturbanceOrFearDiminishesCulpa = true ∧
    M.nonDespairOfEternalSalvation = true ∧
    M.godCanGrantSalutaryRepentance = true ∧
    M.churchPraysForDeceased = true ∧
    M.anchor2283CccId = 2283 ∧
    M.anchor2283CrossRef1037 = 1037
  -- §4 Scandal (`CCC 2284..2287`)
  c2284_2287_scandal :
    M.scandalLeadsAnotherIntoEvil = true ∧
    M.scandalGraveWhenDeliberatelyInducingGraveSin = true ∧
    M.scandalAggravatedByAuthorityOrWeakness = true ∧
    M.scandalGraveForTeachersAndOfficeHolders = true ∧
    M.scandalLawsAndInstitutionsProvoke = true ∧
    M.scandalBusinessFraudAndOpinionManipulationGuilty = true ∧
    M.scandalPowerMisuseIncursResponsibility = true
  -- §5 Health, research, transplant, torture, dying (`CCC 2288..2301`)
  c2288_2291_health :
    M.reasonableCareForLifeAndHealth = true ∧
    M.societyAidsBasicLivingConditions = true ∧
    M.bodyGoodYetNotAbsoluteValue = true ∧
    M.rejectsNeoPaganCultOfBody = true ∧
    M.temperanceAvoidsExcessAndRecklessness = true ∧
    M.nonTherapeuticDrugUseGraveOffense = true ∧
    M.drugTraffickingDirectCooperationInEvil = true
  c2292_2296_researchAndTransplant :
    M.experimentsCanAdvanceHealing = true ∧
    M.scienceOrderedToPersonNotUltimateMeaning = true ∧
    M.illusionOfMoralNeutralityRejected = true ∧
    M.efficiencyAndIdeologyDoNotSetMorality = true ∧
    M.subjectConsentCannotValidateDignityHarm = true ∧
    M.noDisproportionateRiskOrMissingConsent = true ∧
    M.organTransplantRequiresProportionateRisk = true ∧
    M.postMortemOrganDonationMeritorious = true ∧
    M.explicitDonorOrProxyConsentRequired = true ∧
    M.noDirectMutilationOrKillingForOthers = true
  c2297_2301_tortureAndDying :
    M.kidnappingHostageTerrorismTortureWrong = true ∧
    M.nonTherapeuticMutilationSterilizationWrong = true ∧
    M.historicalCrueltyAbolitionRequired = true ∧
    M.linkedCrossRef2267From2298 = 2267 ∧
    M.dyingReceiveCarePrayerAndSacraments = true ∧
    M.burialOfDeadIsCorporalMercy = true ∧
    M.autopsiesAndPostMortemDonationPermitted = true ∧
    M.cremationPermittedIffNotDenyingResurrection = true
  -- §6 Peace and just-war criteria (`CCC 2302..2317`)
  c2302_2317_peaceAndWar :
    M.angerForVengeanceIllicitRestitutionGood = true ∧
    M.deliberateDesireToKillIsMortalSin = true ∧
    M.deliberateHatredOpposesCharity = true ∧
    M.peaceIsTranquillityOfOrderJusticeCharity = true ∧
    M.earthlyPeaceImageOfChristsPeace = true ∧
    M.nonviolentWitnessSafeguardsRights = true ∧
    M.linkedCrossRef2267From2306 = 2267 ∧
    M.dutyToAvoidWarAndPrayForPeace = true ∧
    M.lawfulDefenseOnlyAbsentWorldAuthority = true ∧
    M.jwLastingGraveCertainDamage = true ∧
    M.jwOtherMeansImpracticalOrIneffective = true ∧
    M.jwSeriousProspectsOfSuccess = true ∧
    M.jwNoGraverEvilsProduced = true ∧
    M.prudentialJudgmentOfAuthorities = true ∧
    M.conscientiousObjectionEquitableProvision = true ∧
    M.moralLawValidDuringArmedConflict = true ∧
    M.nonCombatantsWoundedPrisonersProtected = true ∧
    M.genocideOrdersMortalSinDutyToResist = true ∧
    M.blindObedienceNeverExcusesWarCrimes = true ∧
    M.indiscriminateCityOrWmdDestructionCondemned = true ∧
    M.armsRaceHarmsPoorAndEscalatesConflict = true ∧
    M.armsProductionAndTradeMustBeRegulated = true ∧
    M.overcomingInjusticeAndPrideBuildsPeace = true
  -- §7 `R4_PASTORAL` anchor ID for `CCC 2330`
  c2330_anchorId : M.anchor2330CccId = 2330

/-! ## Section 4: Key Adjudicated Theorems, `CCC 2267`, and Cross-Cluster Bridges -/

/--
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
Adjudicated 2018 `CCC 2267` theorem unifying `CanonicalFifthCommandmentBody`, explicit
bridge premise `IP-2368`, `Kernel.MoralLawExt.SocialJusticePrinciples`, and verified
structural metadata (`charLength=933`, `marginCrossRefs=[2306]`, `editionNote.isSome=true`).
-/
theorem deathPenalty_2018_inadmissible_and_ref_2306
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hip : IP2368_DeathPenalty2018ContextBridge M.socialJusticePrinciples
      M.dpDignityPersistsAfterGraveCrime M.dpRenewedUnderstandingOfPenalSanctions
      M.dpDetentionProtectsWithoutEndingRedemption M.dpInadmissibleAsAttackOnDignity
      M.dpLinkedCrossRef2306) :
    M.dpContext = .modernEffectiveDetention ∧
    M.dpInadmissibleAsAttackOnDignity = true ∧
    M.socialJusticePrinciples.deathPenaltyInadmissibleInModernContext = true ∧
    M.dpChurchPromotesWorldwideAbolition = true ∧
    M.dpLinkedCrossRef2306 = 2306 ∧
    M.linkedCrossRef2267From2306 = 2267 ∧
    node2267.cccId = 2267 ∧
    node2267.charLength = 933 ∧
    node2267.primaryRegister = .R3_DEONTIC ∧
    node2267.marginCrossRefs = [2306] ∧
    node2267.editionNote.isSome = true := by
  have hdp := hB.c2267_deathPenalty2018
  have hbr := hip.modernConditionsEntailInadmissibilityAndKernelAlignment
    hdp.2.1 hdp.2.2.1 hdp.2.2.2.1
  exact ⟨hdp.1, hbr.1, hbr.2.1, hdp.2.2.2.2.2.2.1, hbr.2.2,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.1,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Creator lordship and finite human creature remain strictly distinct domains (`CCC 2258, 2260`). -/
theorem canonical_creator_ne_creature (M : CanonicalFifthCommandmentModel) :
    DomainSubject.divine M.creator ≠ DomainSubject.creature M.creature :=
  creator_ne_creature M.creator M.creature

/--
@provenance ccc_id=2273 span=0..1281 register=R3_DEONTIC
Positive civil law depriving innocent unborn humans of protection lacks binding moral authority.
-/
theorem canonical_civil_law_excluding_unborn_not_binding
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hexcludes : consistentWithNatural = false) :
    morallyBinding = false :=
  unjust_human_law_not_morally_binding M.lawHierarchy hB.lawHierarchy_canonical
    consistentWithNatural morallyBinding hlink hexcludes

/--
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2277 span=0..543 register=R3_DEONTIC
@provenance ccc_id=2282 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2297 span=0..626 register=R3_DEONTIC
Cross-cluster action-factorization theorem via explicit `IP-2369` connecting Fifth Commandment
exemplar acts to `Kernel.Deontic` and `Kernel.MoralLawExt` (`CCC 1753, 1755, 1793`).
-/
theorem cross_cluster_fifthCommandment_kernel_acts
    (M : CanonicalFifthCommandmentModel) (_hB : CanonicalFifthCommandmentBody M)
    (hip : IP2369_FifthCommandmentKernelActBridge M.Act M.toKernelAct
      M.murderInnocentAct M.legitimateDefenseAct M.euthanasiaGoodFaithAct
      M.suicideDuressAct M.tortureAct) :
    (M.toKernelAct M.murderInnocentAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.legitimateDefenseAct).evaluateObjective = .morallyGood ∧
    (M.toKernelAct M.euthanasiaGoodFaithAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.euthanasiaGoodFaithAct).evaluateSubjectiveCulpability = .nonImputable ∧
    (M.toKernelAct M.suicideDuressAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.suicideDuressAct).evaluateSubjectiveCulpability = .diminishedImputability ∧
    (M.toKernelAct M.tortureAct).evaluateObjective = .morallyEvil := by
  have hm := intrinsic_evil_object_never_good (M.toKernelAct M.murderInnocentAct)
    hip.murderIsDeliberateAndDisordered.1 hip.murderIsDeliberateAndDisordered.2
  have he := invincible_ignorance_separates_objective_from_subjective
    (M.toKernelAct M.euthanasiaGoodFaithAct)
    hip.euthanasiaGoodFaithIsDisorderedAndInvinciblyIgnorant.1
    hip.euthanasiaGoodFaithIsDisorderedAndInvinciblyIgnorant.2.1
    hip.euthanasiaGoodFaithIsDisorderedAndInvinciblyIgnorant.2.2.1
    hip.euthanasiaGoodFaithIsDisorderedAndInvinciblyIgnorant.2.2.2
  have hs := FormalCCC.BlindA.Pillar3.FifthCommandment.suicide_duress_diminishes_culpability
    (M.toKernelAct M.suicideDuressAct)
    hip.suicideDuressIsDisorderedAndDiminished.1
    hip.suicideDuressIsDisorderedAndDiminished.2.1
    hip.suicideDuressIsDisorderedAndDiminished.2.2.1
    hip.suicideDuressIsDisorderedAndDiminished.2.2.2.1
    hip.suicideDuressIsDisorderedAndDiminished.2.2.2.2
  have ht := intrinsic_evil_object_never_good (M.toKernelAct M.tortureAct)
    hip.tortureIsDeliberateAndDisordered.1 hip.tortureIsDeliberateAndDisordered.2
  exact ⟨hm, hip.defenseIsMorallyGood, he.1, he.2, hs.1, hs.2, ht⟩

/-- Decoupled `personLedger` status confirms distinct living subjects without collapsing lifecycle flags. -/
theorem canonical_personLedger_decoupled_status
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    M.innocentPerson ≠ M.aggressorPerson ∧
    M.personIsLiving M.innocentPerson = true ∧
    M.personIsBaptized M.innocentPerson = true ∧
    M.personIsLiving M.dyingPerson = true ∧
    M.personCanBeSaved M.dyingPerson = true :=
  ⟨hB.persons_distinct, hB.innocent_living_baptized.1, hB.innocent_living_baptized.2,
    hB.dying_savable.1, hB.dying_savable.2⟩

/-! ## Section 5: *In Brief* `B65` Predicates & Entailments (`CCC 2318..2330`) -/

/-- Bundles all eight explicit *In Brief* `B65` implicit-premise bridges (`IP-2360 .. IP-2367`). -/
structure FifthCommandmentInBriefPredicates (M : CanonicalFifthCommandmentModel) : Prop where
  ip2360 : IP2360_Job12_10_SovereignHandBridge
    M.godAloneLordOfLife M.covenantMarksBloodAsSacredLifeSign
    M.inBrief2318_everyLifeInGodsHand
  ip2361 : IP2361_ImageToLifelongSacrednessBridge
    M.lifeSacredFromOriginToEnd M.bearsImageOfGod M.protectedFromConception
    M.inBrief2319_sacredFromConceptionToNaturalDeath
  ip2362 : IP2362_CommonGoodDefenseDutyBridge
    M.defenseDoubleEffect.isAdmissible M.defenseForceLevel.isLawful
    M.dutyWhenResponsibleForOthers
    M.inBrief2321_defenseRightAndGraveDuty
  ip2363 : IP2363_DirectAbortionCanonicalCrimeBridge
    M.directAbortionAsEndOrMeansUnchangeablyEvil
    M.formalCooperationIncursLataeSententiaeExcomm
    M.canonConditionsSatisfied
    M.inBrief2322_directAbortionGraveCrimeWithExcomm
  ip2364 : IP2364_EmbryoPersonhoodEquivalenceBridge
    M.protectedFromConception M.personRightsFromFirstMoment
    M.embryoDefendedCaredHealedAsPerson
    M.inBrief2323_embryoTreatedAsHumanPerson
  ip2365 : IP2365_SuicideVirtueTriadViolationBridge
    M.stewardsNotOwnersOfLife M.suicideViolatesSelfNeighborGodLove
    M.inBrief2325_suicideOffendsJusticeHopeCharity
  ip2366 : IP2366_WarAvoidanceLastResortBridge
    M.dutyToAvoidWarAndPrayForPeace M.jwOtherMeansImpracticalOrIneffective
    M.jwNoGraverEvilsProduced
    M.inBrief2327_mustDoAllReasonablyPossibleToAvoidWar
  ip2367 : IP2367_ArmsRacePoorHarmRegulationBridge
    M.armsRaceHarmsPoorAndEscalatesConflict M.armsProductionAndTradeMustBeRegulated
    M.inBrief2329_armsRaceGravelyInjuresThePoor

/-- Zero-bridge entailment for `CCC 2320` directly from `CanonicalFifthCommandmentBody`. -/
theorem body_entails_inBrief2320
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    M.murderOpposesDignityGoldenRuleHoliness = true ∧
    M.directKillingGravelySinful = true :=
  ⟨hB.c2258_2262_lifeFoundation.2.2.2.2.2.2.1, hB.c2268_2269_homicide.1⟩

/-- Zero-bridge entailment for `CCC 2324` directly from `CanonicalFifthCommandmentBody`. -/
theorem body_entails_inBrief2324
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    M.directEuthanasiaActOrOmissionForbidden = true ∧
    M.goodFaithErrorDoesNotAlterMurderSpecies = true :=
  ⟨hB.c2276_2279_endOfLife.2.2.1, hB.c2276_2279_endOfLife.2.2.2.1⟩

/-- Zero-bridge entailment for `CCC 2326` directly from `CanonicalFifthCommandmentBody`. -/
theorem body_entails_inBrief2326
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    M.scandalGraveWhenDeliberatelyInducingGraveSin = true :=
  hB.c2284_2287_scandal.2.1

/-- Zero-bridge entailment for `CCC 2328` directly from `CanonicalFifthCommandmentBody`. -/
theorem body_entails_inBrief2328
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    M.moralLawValidDuringArmedConflict = true ∧
    M.genocideOrdersMortalSinDutyToResist = true ∧
    M.blindObedienceNeverExcusesWarCrimes = true ∧
    M.indiscriminateCityOrWmdDestructionCondemned = true :=
  ⟨hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Bridge-parameterized entailment for `CCC 2318` via `IP-2360`. -/
theorem body_entails_inBrief2318
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2318_everyLifeInGodsHand :=
  hP.ip2360.lordshipAndCovenantEntailSovereignHand
    hB.c2258_2262_lifeFoundation.2.1
    hB.c2258_2262_lifeFoundation.2.2.2.2.2.1

/-- Bridge-parameterized entailment for `CCC 2319` via `IP-2361`. -/
theorem body_entails_inBrief2319
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2319_sacredFromConceptionToNaturalDeath :=
  hP.ip2361.imagehoodAndOriginEntailLifelongSacredness
    hB.c2258_2262_lifeFoundation.1
    hB.c2258_2262_lifeFoundation.2.2.1
    hB.c2270_2275_unbornAndEmbryo.1

/-- Bridge-parameterized entailment for `CCC 2321` via `IP-2362`. -/
theorem body_entails_inBrief2321
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2321_defenseRightAndGraveDuty :=
  hP.ip2362.moderateDefenseAndOfficeEntailSummary
    hB.c2263_2265_defense.1
    hB.c2263_2265_defense.2.1
    hB.c2263_2265_defense.2.2.2.2.2.2.2.1

/-- Bridge-parameterized entailment for `CCC 2322` via `IP-2363`. -/
theorem body_entails_inBrief2322
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2322_directAbortionGraveCrimeWithExcomm :=
  hP.ip2363.evilAndCanonicalPenaltyEntailSummary
    hB.c2270_2275_unbornAndEmbryo.2.2.1
    hB.c2270_2275_unbornAndEmbryo.2.2.2.2.1
    hB.c2270_2275_unbornAndEmbryo.2.2.2.2.2.1

/-- Bridge-parameterized entailment for `CCC 2323` via `IP-2364`. -/
theorem body_entails_inBrief2323
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2323_embryoTreatedAsHumanPerson :=
  hP.ip2364.conceptionProtectionEntailsPersonTreatment
    hB.c2270_2275_unbornAndEmbryo.1
    hB.c2270_2275_unbornAndEmbryo.2.1
    hB.c2270_2275_unbornAndEmbryo.2.2.2.2.2.2.2.2.2.1

/-- Bridge-parameterized entailment for `CCC 2325` via `IP-2365`. -/
theorem body_entails_inBrief2325
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2325_suicideOffendsJusticeHopeCharity :=
  hP.ip2365.stewardshipAndLoveOffenseEntailVirtueTriad
    hB.c2280_2283_suicideAndHope.1
    hB.c2280_2283_suicideAndHope.2.1

/-- Bridge-parameterized entailment for `CCC 2327` via `IP-2366`. -/
theorem body_entails_inBrief2327
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2327_mustDoAllReasonablyPossibleToAvoidWar :=
  hP.ip2366.lastResortCriteriaEntailAvoidanceImperative
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.1
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.1
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Bridge-parameterized entailment for `CCC 2329` via `IP-2367`. -/
theorem body_entails_inBrief2329
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2329_armsRaceGravelyInjuresThePoor :=
  hP.ip2367.harmAndRegulationEntailGS81Summary
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Master *In Brief* `B65` entailment theorem covering `CCC 2318..2330`. -/
theorem body_entails_fifthCommandment_inBrief
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M)
    (hP : FifthCommandmentInBriefPredicates M) :
    M.inBrief2318_everyLifeInGodsHand ∧
    M.inBrief2319_sacredFromConceptionToNaturalDeath ∧
    (M.murderOpposesDignityGoldenRuleHoliness = true ∧ M.directKillingGravelySinful = true) ∧
    M.inBrief2321_defenseRightAndGraveDuty ∧
    M.inBrief2322_directAbortionGraveCrimeWithExcomm ∧
    M.inBrief2323_embryoTreatedAsHumanPerson ∧
    (M.directEuthanasiaActOrOmissionForbidden = true ∧
      M.goodFaithErrorDoesNotAlterMurderSpecies = true) ∧
    M.inBrief2325_suicideOffendsJusticeHopeCharity ∧
    M.scandalGraveWhenDeliberatelyInducingGraveSin = true ∧
    M.inBrief2327_mustDoAllReasonablyPossibleToAvoidWar ∧
    (M.moralLawValidDuringArmedConflict = true ∧ M.blindObedienceNeverExcusesWarCrimes = true) ∧
    M.inBrief2329_armsRaceGravelyInjuresThePoor ∧
    (canonicalPeacemakerAnchor2330.anchor.node.cccId = 2330 ∧
      canonicalPeacemakerAnchor2330.anchor.node.primaryRegister = .R4_PASTORAL) :=
  ⟨body_entails_inBrief2318 M hB hP,
    body_entails_inBrief2319 M hB hP,
    body_entails_inBrief2320 M hB,
    body_entails_inBrief2321 M hB hP,
    body_entails_inBrief2322 M hB hP,
    body_entails_inBrief2323 M hB hP,
    body_entails_inBrief2324 M hB,
    body_entails_inBrief2325 M hB hP,
    body_entails_inBrief2326 M hB,
    body_entails_inBrief2327 M hB hP,
    ⟨(body_entails_inBrief2328 M hB).1, (body_entails_inBrief2328 M hB).2.2.1⟩,
    body_entails_inBrief2329 M hB hP,
    ⟨rfl, canonicalPeacemakerAnchor2330.anchor.isPastoral⟩⟩

/-! ## Section 6: Lossless Dual-Blind Projections & Track Agreement -/

/-- Lossless projection from `(M, hB)` into Track A's `FifthCommandmentSystem`. -/
def canonical_to_blindA_system
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.FifthCommandment.FifthCommandmentSystem :=
  { foundation :=
      { creator := M.creator
        creature := M.creature
        humanNature := M.humanNature
        preceptPolarity := M.moralPreceptPolarity
        lifeSacredFromOriginToEnd := M.lifeSacredFromOriginToEnd
        godAloneLordOfLife := M.godAloneLordOfLife
        noClaimToDestroyInnocentDirectly := M.noClaimToDestroyInnocentDirectly
        fratricideRevealsPostFallEnvyAndAnger := M.fratricideRevealsPostFallEnvyAndAnger
        covenantMarksBloodAsSacredLifeSign := M.covenantMarksBloodAsSacredLifeSign
        murderOpposesDignityGoldenRuleHoliness := M.murderOpposesDignityGoldenRuleHoliness
        prohibitionBindsAlwaysAndEverywhere := M.prohibitionBindsAlwaysAndEverywhere
        sermonDeepensToRejectAngerHatredVengeance := M.sermonDeepensToRejectAngerHatredVengeance
        evangelicalCallToLoveEnemies := M.evangelicalCallToLoveEnemies }
    defenseAndPenalty :=
      { exemplarDefense :=
          { doubleEffect := M.defenseDoubleEffect
            forceLevel := M.defenseForceLevel
            againstUnjustAggressor := M.defenseAgainstUnjustAggressor
            preservationOfLifeIntended := M.defensePreservationOfLifeIntended
            aggressorDeathUnintended := M.defenseAggressorDeathUnintended
            protectingOthersOrCommonGood := M.defenseProtectingOthersOrCommonGood }
        loveOfSelfGroundsRightToLife := M.loveOfSelfGroundsRightToLife
        dutyWhenResponsibleForOthers := M.dutyWhenResponsibleForOthers
        authorityMayUseArmsAgainstAggressors := M.authorityMayUseArmsAgainstAggressors
        punishment :=
          { guardsCommonGoodAndOrder := M.punishmentGuardsCommonGoodAndOrder
            proportionateToOffenseGravity := M.punishmentProportionateToOffenseGravity
            redressesIntroducedDisorder := M.punishmentRedressesIntroducedDisorder
            expiativeWhenWillinglyAccepted := M.punishmentExpiativeWhenWillinglyAccepted
            medicinalCorrectionAim := M.punishmentMedicinalCorrectionAim }
        deathPenalty2018 :=
          { context := M.dpContext
            socialJustice := M.socialJusticePrinciples
            dignityPersistsAfterGraveCrime := M.dpDignityPersistsAfterGraveCrime
            renewedUnderstandingOfPenalSanctions := M.dpRenewedUnderstandingOfPenalSanctions
            detentionProtectsWithoutEndingRedemption := M.dpDetentionProtectsWithoutEndingRedemption
            inadmissibleAsAttackOnDignity := M.dpInadmissibleAsAttackOnDignity
            churchPromotesWorldwideAbolition := M.dpChurchPromotesWorldwideAbolition
            linkedCrossRef2306 := M.dpLinkedCrossRef2306
            marginLinkExact := hB.c2267_deathPenalty2018.2.2.2.2.2.2.2
            alignsWithKernelFlag := hB.c2267_deathPenalty2018.2.2.2.2.2.1 } }
    homicide :=
      { sinGravity := M.sinGravity
        directKillingGravelySinful := M.directKillingGravelySinful
        voluntaryCooperationCriesForVengeance := M.voluntaryCooperationCriesForVengeance
        eugenicsOrPublicHealthCannotJustifyMurder := M.eugenicsOrPublicHealthCannotJustifyMurder
        indirectIntentionalKillingForbidden := M.indirectIntentionalKillingForbidden
        refusingAidToEndangeredForbidden := M.refusingAidToEndangeredForbidden
        toleratingMurderousFamineIsGraveInjustice := M.toleratingMurderousFamineIsGraveInjustice
        usuryLeadingToHungerImputableHomicide := M.usuryLeadingToHungerImputableHomicide
        unintentionalLethalActNotImputableIfProportionate :=
          M.unintentionalLethalActNotImputableIfProportionate
        recklessDisproportionateActStillGrave := M.recklessDisproportionateActStillGrave }
    unborn :=
      { lawHierarchy := M.lawHierarchy
        protectedFromConception := M.protectedFromConception
        personRightsFromFirstMoment := M.personRightsFromFirstMoment
        directAbortionAsEndOrMeansUnchangeablyEvil := M.directAbortionAsEndOrMeansUnchangeablyEvil
        infanticideAbominableCrime := M.infanticideAbominableCrime
        formalCooperationIncursLataeSententiaeExcomm :=
          M.formalCooperationIncursLataeSententiaeExcomm
        penaltyClarifiesGravityWithoutLimitingMercy := M.penaltyClarifiesGravityWithoutLimitingMercy
        civilLawMustProtectInalienableRightToLife := M.civilLawMustProtectInalienableRightToLife
        deprivingCategoryUnderminesRuleOfLaw := M.deprivingCategoryUnderminesRuleOfLaw
        embryoDefendedCaredHealedAsPerson := M.embryoDefendedCaredHealedAsPerson
        prenatalDiagnosisLicitOnlyForHealing := M.prenatalDiagnosisLicitOnlyForHealing
        diagnosisForPotentialAbortionForbidden := M.diagnosisForPotentialAbortionForbidden
        therapeuticEmbryoCareLicitIfProportionate := M.therapeuticEmbryoCareLicitIfProportionate
        producingDisposableEmbryosImmoral := M.producingDisposableEmbryosImmoral
        nonTherapeuticGeneticSelectionImmoral := M.nonTherapeuticGeneticSelectionImmoral }
    endOfLife :=
      { palliativeDoubleEffect := M.palliativeDoubleEffect
        specialRespectForSickAndDisabled := M.specialRespectForSickAndDisabled
        directEuthanasiaActOrOmissionForbidden := M.directEuthanasiaActOrOmissionForbidden
        goodFaithErrorDoesNotAlterMurderSpecies := M.goodFaithErrorDoesNotAlterMurderSpecies
        discontinuingDisproportionateCareLicit := M.discontinuingDisproportionateCareLicit
        decisionByPatientOrEntitledProxy := M.decisionByPatientOrEntitledProxy
        ordinaryCareCannotBeInterrupted := M.ordinaryCareCannotBeInterrupted
        painkillersLicitIfDeathUnintendedSideEffect := M.painkillersLicitIfDeathUnintendedSideEffect
        palliativeCareIsDisinterestedCharity := M.palliativeCareIsDisinterestedCharity }
    suicideAndHope :=
      { stewardsNotOwnersOfLife := M.stewardsNotOwnersOfLife
        suicideViolatesSelfNeighborGodLove := M.suicideViolatesSelfNeighborGodLove
        scandalWhenIntendedAsExample := M.suicideScandalWhenIntendedAsExample
        voluntaryCooperationForbidden := M.suicideVoluntaryCooperationForbidden
        psychologicalDisturbanceOrFearDiminishesCulpa :=
          M.psychologicalDisturbanceOrFearDiminishesCulpa
        pastoralHopeAnchor2283 := canonicalPastoralAnchor2283
        anchor2283Exact := rfl
        anchor2283CrossRef1037 := rfl
        nonDespairOfEternalSalvation := M.nonDespairOfEternalSalvation
        godCanGrantSalutaryRepentance := M.godCanGrantSalutaryRepentance
        churchPraysForDeceased := M.churchPraysForDeceased }
    scandal :=
      { leadsAnotherIntoEvil := M.scandalLeadsAnotherIntoEvil
        graveWhenDeliberatelyInducingGraveSin := M.scandalGraveWhenDeliberatelyInducingGraveSin
        aggravatedByAuthorityOrWeakness := M.scandalAggravatedByAuthorityOrWeakness
        graveForTeachersAndOfficeHolders := M.scandalGraveForTeachersAndOfficeHolders
        lawsAndInstitutionsCanProvokeScandal := M.scandalLawsAndInstitutionsProvoke
        businessFraudAndOpinionManipulationGuilty :=
          M.scandalBusinessFraudAndOpinionManipulationGuilty
        powerMisuseIncursResponsibility := M.scandalPowerMisuseIncursResponsibility }
    health :=
      { reasonableCareForLifeAndHealth := M.reasonableCareForLifeAndHealth
        societyAidsBasicLivingConditions := M.societyAidsBasicLivingConditions
        bodyGoodYetNotAbsoluteValue := M.bodyGoodYetNotAbsoluteValue
        rejectsNeoPaganCultOfBody := M.rejectsNeoPaganCultOfBody
        temperanceAvoidsExcessAndRecklessness := M.temperanceAvoidsExcessAndRecklessness
        nonTherapeuticDrugUseGraveOffense := M.nonTherapeuticDrugUseGraveOffense
        drugTraffickingDirectCooperationInEvil := M.drugTraffickingDirectCooperationInEvil }
    research :=
      { experimentsCanAdvanceHealing := M.experimentsCanAdvanceHealing
        scienceOrderedToPersonNotUltimateMeaning := M.scienceOrderedToPersonNotUltimateMeaning
        illusionOfMoralNeutralityRejected := M.illusionOfMoralNeutralityRejected
        efficiencyAndIdeologyDoNotSetMorality := M.efficiencyAndIdeologyDoNotSetMorality
        subjectConsentCannotValidateDignityHarm := M.subjectConsentCannotValidateDignityHarm
        noDisproportionateRiskOrMissingConsent := M.noDisproportionateRiskOrMissingConsent
        organTransplantRequiresProportionateRisk := M.organTransplantRequiresProportionateRisk
        postMortemOrganDonationMeritorious := M.postMortemOrganDonationMeritorious
        explicitDonorOrProxyConsentRequired := M.explicitDonorOrProxyConsentRequired
        noDirectMutilationOrKillingForOthers := M.noDirectMutilationOrKillingForOthers }
    tortureAndDying :=
      { kidnappingHostageTerrorismTortureWrong := M.kidnappingHostageTerrorismTortureWrong
        nonTherapeuticMutilationSterilizationWrong := M.nonTherapeuticMutilationSterilizationWrong
        historicalCrueltyAbolitionRequired := M.historicalCrueltyAbolitionRequired
        linkedCrossRef2267From2298 := M.linkedCrossRef2267From2298
        marginLink2298Exact := hB.c2297_2301_tortureAndDying.2.2.2.1
        dyingReceiveCarePrayerAndSacraments := M.dyingReceiveCarePrayerAndSacraments
        burialOfDeadIsCorporalMercy := M.burialOfDeadIsCorporalMercy
        autopsiesAndPostMortemDonationPermitted := M.autopsiesAndPostMortemDonationPermitted
        cremationPermittedIffNotDenyingResurrection :=
          M.cremationPermittedIffNotDenyingResurrection }
    peaceAndWar :=
      { angerForVengeanceIllicitRestitutionGood := M.angerForVengeanceIllicitRestitutionGood
        deliberateDesireToKillIsMortalSin := M.deliberateDesireToKillIsMortalSin
        deliberateHatredOpposesCharity := M.deliberateHatredOpposesCharity
        peaceIsTranquillityOfOrderJusticeCharity := M.peaceIsTranquillityOfOrderJusticeCharity
        earthlyPeaceImageOfChristsPeace := M.earthlyPeaceImageOfChristsPeace
        nonviolentWitnessSafeguardsRights := M.nonviolentWitnessSafeguardsRights
        linkedCrossRef2267From2306 := M.linkedCrossRef2267From2306
        marginLink2306Exact := hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.1
        dutyToAvoidWarAndPrayForPeace := M.dutyToAvoidWarAndPrayForPeace
        lawfulDefenseOnlyAbsentWorldAuthority := M.lawfulDefenseOnlyAbsentWorldAuthority
        exemplarJustWar :=
          { lastingGraveCertainDamage := M.jwLastingGraveCertainDamage
            otherMeansImpracticalOrIneffective := M.jwOtherMeansImpracticalOrIneffective
            seriousProspectsOfSuccess := M.jwSeriousProspectsOfSuccess
            noGraverEvilsProduced := M.jwNoGraverEvilsProduced }
        prudentialJudgmentOfAuthorities := M.prudentialJudgmentOfAuthorities
        conscientiousObjectionEquitableProvision := M.conscientiousObjectionEquitableProvision
        moralLawValidDuringArmedConflict := M.moralLawValidDuringArmedConflict
        nonCombatantsWoundedPrisonersProtected := M.nonCombatantsWoundedPrisonersProtected
        genocideOrdersMortalSinDutyToResist := M.genocideOrdersMortalSinDutyToResist
        blindObedienceNeverExcusesWarCrimes := M.blindObedienceNeverExcusesWarCrimes
        indiscriminateCityOrWmdDestructionCondemned :=
          M.indiscriminateCityOrWmdDestructionCondemned
        armsRaceHarmsPoorAndEscalatesConflict := M.armsRaceHarmsPoorAndEscalatesConflict
        armsProductionAndTradeMustBeRegulated := M.armsProductionAndTradeMustBeRegulated
        overcomingInjusticeAndPrideBuildsPeace := M.overcomingInjusticeAndPrideBuildsPeace }
    peacemakerAnchor2330 := canonicalPeacemakerAnchor2330
    anchor2330Exact := rfl }

/-- Track A canonical validity holds for every `(M, hB)` satisfying `CanonicalFifthCommandmentBody`. -/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindA_system M hB).isCanonical = true := by
  have hc := hB.creator_canonical
  have hlf := hB.c2258_2262_lifeFoundation
  have hd := hB.c2263_2265_defense
  have hp := hB.c2266_punishment
  have hdp := hB.c2267_deathPenalty2018
  have hh := hB.c2268_2269_homicide
  have hu := hB.c2270_2275_unbornAndEmbryo
  have he := hB.c2276_2279_endOfLife
  have hs := hB.c2280_2283_suicideAndHope
  have hsc := hB.c2284_2287_scandal
  have hht := hB.c2288_2291_health
  have hrt := hB.c2292_2296_researchAndTransplant
  have hit := hB.c2297_2301_tortureAndDying
  have hpw := hB.c2302_2317_peaceAndWar
  simp only [canonical_to_blindA_system,
    FormalCCC.BlindA.Pillar3.FifthCommandment.FifthCommandmentSystem.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.HumanLifeFoundation.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.DefenseAndPenaltySpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.SelfDefenseCase.isLegitimate,
    FormalCCC.BlindA.Pillar3.FifthCommandment.PublicPunishmentSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.DeathPenaltyTeaching2018.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.HomicideSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.UnbornAndEmbryoSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.EndOfLifeSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.SuicideAndHopeSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.ScandalSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.HealthAndTemperanceSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.ResearchAndTransplantSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.IntegrityTortureAndDyingSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.PeaceAndWarSpec.isCanonical,
    FormalCCC.BlindA.Pillar3.FifthCommandment.JustWarCriteria.allMet,
    hc.1, hc.2.1, hc.2.2, hB.creature_finite, hB.humanNature_canonical,
    hB.preceptPolarity_canonical, hB.socialJustice_canonical,
    hB.sinGravity_canonical, hB.lawHierarchy_canonical,
    hlf.1, hlf.2.1, hlf.2.2.2.1, hlf.2.2.2.2.1, hlf.2.2.2.2.2.1, hlf.2.2.2.2.2.2.1,
    hlf.2.2.2.2.2.2.2.1, hlf.2.2.2.2.2.2.2.2.1, hlf.2.2.2.2.2.2.2.2.2,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
    hdp.1, hdp.2.1, hdp.2.2.1, hdp.2.2.2.1, hdp.2.2.2.2.1, hdp.2.2.2.2.2.2.1,
    hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2,
    hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
    hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1,
    hsc.2.2.2.2.2.2,
    hht.1, hht.2.1, hht.2.2.1, hht.2.2.2.1, hht.2.2.2.2.1, hht.2.2.2.2.2.1,
    hht.2.2.2.2.2.2,
    hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2.1, hrt.2.2.2.2.2.1,
    hrt.2.2.2.2.2.2.1, hrt.2.2.2.2.2.2.2.1, hrt.2.2.2.2.2.2.2.2.1,
    hrt.2.2.2.2.2.2.2.2.2,
    hit.1, hit.2.1, hit.2.2.1, hit.2.2.2.2.1, hit.2.2.2.2.2.1,
    hit.2.2.2.2.2.2.1, hit.2.2.2.2.2.2.2,
    hpw.1, hpw.2.1, hpw.2.2.1, hpw.2.2.2.1, hpw.2.2.2.2.1, hpw.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    Bool.and_self]
  rfl

/-- Lossless projection from `M` into Track B's `DeathPenaltyProfile`. -/
def canonical_to_blindB_deathPenaltyProfile
    (M : CanonicalFifthCommandmentModel) :
    FormalCCC.BlindB.Pillar3.FifthCommandment.DeathPenaltyProfile :=
  { fairTrialConducted := M.dpFairTrialConducted
    historicallyToleratedAsExtreme := M.dpHistoricallyToleratedAsExtreme
    personDignityInviolableAfterGraveCrime := M.dpDignityPersistsAfterGraveCrime
    newUnderstandingOfPenalSanctions := M.dpRenewedUnderstandingOfPenalSanctions
    effectiveDetentionProtectsCitizens := M.dpDetentionProtectsWithoutEndingRedemption
    preservesPossibilityOfRedemption := M.dpDetentionProtectsWithoutEndingRedemption
    churchWorksForGlobalAbolition := M.dpChurchPromotesWorldwideAbolition }

/-- Lossless projection from `M` into Track B's `DefenseAssessment`. -/
def canonical_to_blindB_defenseAssessment
    (M : CanonicalFifthCommandmentModel) :
    FormalCCC.BlindB.Pillar3.FifthCommandment.DefenseAssessment :=
  { doubleEffect := M.defenseDoubleEffect
    targetIsUnjustAggressor := M.defenseAgainstUnjustAggressor
    forceIsModerateAndNecessary := M.defenseForceLevel.isLawful
    preservesInnocentLife := M.defensePreservationOfLifeIntended
    defenderHasPublicDuty := M.dutyWhenResponsibleForOthers
    attackerRenderedHarmless := M.defenseAggressorDeathUnintended }

/-- Lossless projection from `M` into Track B's `JustWarAssessment`. -/
def canonical_to_blindB_justWarAssessment
    (M : CanonicalFifthCommandmentModel) :
    FormalCCC.BlindB.Pillar3.FifthCommandment.JustWarAssessment :=
  { noCompetentInternationalAuthority := M.lawfulDefenseOnlyAbsentWorldAuthority
    lastingGraveCertainDamage := M.jwLastingGraveCertainDamage
    otherMeansImpracticalOrIneffective := M.jwOtherMeansImpracticalOrIneffective
    seriousProspectsOfSuccess := M.jwSeriousProspectsOfSuccess
    proportionalityNoGraverEvils := M.jwNoGraverEvilsProduced
    prudentialAuthorityJudgment := M.prudentialJudgmentOfAuthorities }

/-- Lossless projection from `M` into Track B's `InBriefB65Summary` (body-backed flags). -/
def canonical_to_blindB_b65Summary
    (M : CanonicalFifthCommandmentModel) :
    FormalCCC.BlindB.Pillar3.FifthCommandment.InBriefB65Summary :=
  { everyLifeInGodsHand_2318 := M.godAloneLordOfLife
    sacredFromConceptionToDeath_2319 := M.lifeSacredFromOriginToEnd
    murderContraryToDignityAndHoliness_2320 := M.murderOpposesDignityGoldenRuleHoliness
    defenseRightAndGraveDuty_2321 := M.dutyWhenResponsibleForOthers
    directAbortionCrimeExcomm_2322 := M.formalCooperationIncursLataeSententiaeExcomm
    embryoTreatedAsPerson_2323 := M.embryoDefendedCaredHealedAsPerson
    intentionalEuthanasiaIsMurder_2324 := M.directEuthanasiaActOrOmissionForbidden
    suicideAgainstJusticeHopeCharity_2325 := M.suicideViolatesSelfNeighborGodLove
    deliberateGraveScandalOffense_2326 := M.scandalGraveWhenDeliberatelyInducingGraveSin
    avoidWarReasonablyPossible_2327 := M.dutyToAvoidWarAndPrayForPeace
    moralLawPermanentInWar_2328 := M.moralLawValidDuringArmedConflict
    armsRaceHarmsThePoor_2329 := M.armsRaceHarmsPoorAndEscalatesConflict }

/-- Track A and Track B agree identically on modern `CCC 2267` inadmissibility. -/
theorem canonical_deathPenalty_track_agreement
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindA_system M hB).defenseAndPenalty.deathPenalty2018.inadmissibleAsAttackOnDignity = true ∧
    evaluateDeathPenalty2018 (canonical_to_blindB_deathPenaltyProfile M) = .inadmissibleAttackOnDignity ∧
    (canonical_to_blindA_system M hB).defenseAndPenalty.deathPenalty2018.socialJustice.deathPenaltyInadmissibleInModernContext = true := by
  have hdp := hB.c2267_deathPenalty2018
  have hkernel : M.socialJusticePrinciples.deathPenaltyInadmissibleInModernContext = true := by
    rw [← hdp.2.2.2.2.2.1]
    exact hdp.2.2.2.2.1
  refine ⟨hdp.2.2.2.2.1, ?_, hkernel⟩
  simp [evaluateDeathPenalty2018, canonical_to_blindB_deathPenaltyProfile,
    hdp.2.1, hdp.2.2.1, hdp.2.2.2.1]

/-- Track A `SelfDefenseCase.isLegitimate` and Track B `evaluateDefense` agree on every `(M, hB)`. -/
theorem canonical_defense_track_agreement
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindA_system M hB).defenseAndPenalty.exemplarDefense.isLegitimate = true ∧
    evaluateDefense (canonical_to_blindB_defenseAssessment M) = .obligatory := by
  have hd := hB.c2263_2265_defense
  refine ⟨?_, ?_⟩
  · simp [canonical_to_blindA_system,
      FormalCCC.BlindA.Pillar3.FifthCommandment.SelfDefenseCase.isLegitimate,
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1]
  · simp [evaluateDefense, canonical_to_blindB_defenseAssessment,
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.1]

/-- Track A `JustWarCriteria.allMet` and Track B `justWarAllConditionsMet` agree on every `(M, hB)`. -/
theorem canonical_justWar_track_agreement
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindA_system M hB).peaceAndWar.exemplarJustWar.allMet = true ∧
    justWarAllConditionsMet (canonical_to_blindB_justWarAssessment M) = true ∧
    evaluateJustWar (canonical_to_blindB_justWarAssessment M) = .cautionRestricted := by
  have hpw := hB.c2302_2317_peaceAndWar
  refine ⟨?_, ?_, ?_⟩
  · simp [canonical_to_blindA_system,
      FormalCCC.BlindA.Pillar3.FifthCommandment.JustWarCriteria.allMet,
      hpw.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.1,
      hpw.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp [justWarAllConditionsMet, canonical_to_blindB_justWarAssessment,
      hpw.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.1,
      hpw.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.1,
      hpw.2.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp [evaluateJustWar, justWarAllConditionsMet, canonical_to_blindB_justWarAssessment,
      hpw.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.1,
      hpw.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.1,
      hpw.2.2.2.2.2.2.2.2.2.2.2.2.1, hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

/-- Track B `InBriefB65Summary.allHold` holds on every `(M, hB)` satisfying `CanonicalFifthCommandmentBody`. -/
theorem canonical_to_blindB_b65_allHold
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindB_b65Summary M).allHold = true := by
  simp [canonical_to_blindB_b65Summary,
    FormalCCC.BlindB.Pillar3.FifthCommandment.InBriefB65Summary.allHold,
    hB.c2258_2262_lifeFoundation.2.1,
    hB.c2258_2262_lifeFoundation.1,
    hB.c2258_2262_lifeFoundation.2.2.2.2.2.2.1,
    hB.c2263_2265_defense.2.2.2.2.2.2.2.1,
    hB.c2270_2275_unbornAndEmbryo.2.2.2.2.1,
    hB.c2270_2275_unbornAndEmbryo.2.2.2.2.2.2.2.2.2.1,
    hB.c2276_2279_endOfLife.2.2.1,
    hB.c2280_2283_suicideAndHope.2.1,
    hB.c2284_2287_scandal.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.c2302_2317_peaceAndWar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

/-- Projected Track A system shares exact `rfl`-equal Kernel singletons with `M`. -/
theorem canonical_projections_share_kernel_singletons
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    (canonical_to_blindA_system M hB).foundation.creator = M.creator ∧
    (canonical_to_blindA_system M hB).foundation.creature = M.creature ∧
    (canonical_to_blindA_system M hB).foundation.humanNature = M.humanNature ∧
    (canonical_to_blindA_system M hB).foundation.preceptPolarity = M.moralPreceptPolarity ∧
    (canonical_to_blindA_system M hB).homicide.sinGravity = M.sinGravity ∧
    (canonical_to_blindA_system M hB).unborn.lawHierarchy = M.lawHierarchy ∧
    (canonical_to_blindA_system M hB).defenseAndPenalty.deathPenalty2018.socialJustice =
      M.socialJusticePrinciples :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 7: `R4_PASTORAL` Structural Anchors & Non-Degeneracy -/

/--
@provenance ccc_id=2283 span=0..235 register=R4_PASTORAL
@provenance ccc_id=2330 span=0..77 register=R4_PASTORAL
Both `R4_PASTORAL` paragraphs (`2283` and `2330`) remain anchored structurally via
`PastoralAnchor` and `LiturgicalPrayerAnchor` with zero vacuous `True` theorems.
-/
theorem pastoral_anchors_verified
    (M : CanonicalFifthCommandmentModel) (hB : CanonicalFifthCommandmentBody M) :
    canonicalPastoralAnchor2283.node.cccId = 2283 ∧
    canonicalPastoralAnchor2283.node.primaryRegister = .R4_PASTORAL ∧
    canonicalPastoralAnchor2283.node.marginCrossRefs = [1037] ∧
    M.anchor2283CccId = 2283 ∧
    M.anchor2283CrossRef1037 = 1037 ∧
    canonicalPeacemakerAnchor2330.anchor.node.cccId = 2330 ∧
    canonicalPeacemakerAnchor2330.anchor.node.primaryRegister = .R4_PASTORAL ∧
    canonicalPeacemakerAnchor2330.anchor.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true ∧
    M.anchor2330CccId = 2330 :=
  ⟨rfl, canonicalPastoralAnchor2283.isPastoral, rfl,
    hB.c2280_2283_suicideAndHope.2.2.2.2.2.2.2.2.1,
    hB.c2280_2283_suicideAndHope.2.2.2.2.2.2.2.2.2,
    rfl, canonicalPeacemakerAnchor2330.anchor.isPastoral,
    canonicalPeacemakerAnchor2330.hasLiturgicalOrScripturalSource,
    hB.c2330_anchorId⟩

/-- Enumerations imported from Track A and Track B remain strictly non-degenerate. -/
theorem canonical_enums_non_degenerate :
    DefenseForceLevel.moderateNecessaryDefense ≠ DefenseForceLevel.excessiveViolence ∧
    DeathPenaltyContext.preModernExtremeRecourse ≠ DeathPenaltyContext.modernEffectiveDetention ∧
    DeathPenaltyEvaluation.admissibleExtremeMeasure ≠
      DeathPenaltyEvaluation.inadmissibleAttackOnDignity ∧
    GraveLifeOffenseKind.directAbortion ≠ GraveLifeOffenseKind.directEuthanasia ∧
    DeonticVerdict.obligatory ≠ DeonticVerdict.gravelyIllicitCrime := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

end FormalCCC.Adjudicated.Pillar3.FifthCommandment
