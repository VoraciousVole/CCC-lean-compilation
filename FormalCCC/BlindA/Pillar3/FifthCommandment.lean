import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_21_FifthCommandment`
(`CCC 2258..2330`, 73 paragraphs: `R1=4, R2=0, R3=67, R4=2`, *In Brief* `B65:2318..2330`).

Covers:
1. Respect for human life, *imago Dei* covenant, and exceptionless murder ban (`CCC 2258..2262`).
2. Legitimate defense, double effect, penal justice, and 2018 death penalty revision (`CCC 2263..2267`).
3. Intentional homicide, abortion, embryo ethics, euthanasia, suicide, and pastoral hope (`CCC 2268..2283`).
4. Individual, authoritative, and institutional scandal (`CCC 2284..2287`).
5. Health stewardship, temperance, research ethics, organ gifts, torture abolition, and dying (`CCC 2288..2301`).
6. Peace of heart, Christ's peace, nonviolent witness, just-war criteria, and *jus in bello* (`CCC 2302..2317`).
7. *In Brief* block `B65` (`CCC 2318..2330`), explicit bridge premises, and structural invariants.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All comments and labels are original paraphrases with no copied source passages.
-/

namespace FormalCCC.BlindA.Pillar3.FifthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Helper Nodes and Structural Slices (`CCC 2258..2330`) -/

/-- Exact slice of the 73 `ParagraphNode` records for `P3_21_FifthCommandment`. -/
def fifthCmdNodes : List ParagraphNode :=
  (p3Chunk11.drop 17) ++ (p3Chunk12.take 40)

/-- Lookup helper for `CCC 2267` inside `p3Chunk11`. -/
def node2267 : ParagraphNode :=
  p3Chunk11[26]'(by decide)

/-- Lookup helper for `CCC 2283` (`R4_PASTORAL`) inside `p3Chunk11`. -/
def node2283 : ParagraphNode :=
  p3Chunk11[42]'(by decide)

/-- Lookup helper for `CCC 2298` (margin cross-ref to `2267`) inside `p3Chunk12`. -/
def node2298 : ParagraphNode :=
  p3Chunk12[7]'(by decide)

/-- Lookup helper for `CCC 2306` (margin cross-ref to `2267`) inside `p3Chunk12`. -/
def node2306 : ParagraphNode :=
  p3Chunk12[15]'(by decide)

/-- Lookup helper for `CCC 2330` (`R4_PASTORAL`, Scripture footnote `Mt 5:9`) inside `p3Chunk12`. -/
def node2330 : ParagraphNode :=
  p3Chunk12[39]'(by decide)

theorem fifthCmdNodes_length : fifthCmdNodes.length = 73 := rfl

theorem fifthCmd_register_counts :
    fifthCmdNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 4 ∧
    fifthCmdNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    fifthCmdNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 67 ∧
    fifthCmdNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 := by
  decide

/-!
### 1. Respect for Human Life and Murder Prohibition (`CCC 2258..2262`)
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2259 span=0..472 register=R3_DEONTIC
@provenance ccc_id=2260 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2262 span=0..312 register=R3_DEONTIC
-/

/-- Metaphysical and deontic foundation protecting innocent human life. -/
structure HumanLifeFoundation where
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  preceptPolarity : MoralPreceptPolarity
  lifeSacredFromOriginToEnd : Bool
  godAloneLordOfLife : Bool
  noClaimToDestroyInnocentDirectly : Bool
  fratricideRevealsPostFallEnvyAndAnger : Bool
  covenantMarksBloodAsSacredLifeSign : Bool
  murderOpposesDignityGoldenRuleHoliness : Bool
  prohibitionBindsAlwaysAndEverywhere : Bool
  sermonDeepensToRejectAngerHatredVengeance : Bool
  evangelicalCallToLoveEnemies : Bool

/-- Canonical check for `HumanLifeFoundation`. -/
def HumanLifeFoundation.isCanonical (f : HumanLifeFoundation) : Bool :=
  f.creator.isInfinite &&
  f.creator.isSimple &&
  f.creator.isEternal &&
  f.creature.isFinite &&
  f.humanNature.isCanonical &&
  f.preceptPolarity.isCanonical &&
  f.lifeSacredFromOriginToEnd &&
  f.godAloneLordOfLife &&
  f.noClaimToDestroyInnocentDirectly &&
  f.fratricideRevealsPostFallEnvyAndAnger &&
  f.covenantMarksBloodAsSacredLifeSign &&
  f.murderOpposesDignityGoldenRuleHoliness &&
  f.prohibitionBindsAlwaysAndEverywhere &&
  f.sermonDeepensToRejectAngerHatredVengeance &&
  f.evangelicalCallToLoveEnemies

/-- Creator lordship and finite human creature remain strictly distinct domains. -/
theorem lifeFoundation_creator_ne_creature (f : HumanLifeFoundation) :
    DomainSubject.divine f.creator ≠ DomainSubject.creature f.creature :=
  creator_ne_creature f.creator f.creature

/-- Deliberate killing of an innocent is intrinsically evil and admits no proportionate exception. -/
theorem direct_killing_of_innocent_always_evil (f : HumanLifeFoundation)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    f.preceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    f.preceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism f.preceptPolarity a hdelib hdis

/-!
### 2. Legitimate Defense, Double Effect, and Penal Justice (`CCC 2263..2267`)
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2264 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2265 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2266 span=0..664 register=R3_DEONTIC
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
-/

/-- Gradation of force in defending persons or society from unjust aggression. -/
inductive DefenseForceLevel where
  | noForce
  | nonLethalRestraint
  | moderateNecessaryDefense
  | excessiveViolence
  deriving DecidableEq, Repr, BEq

/-- True iff the force level stays within lawful moderation against aggression. -/
def DefenseForceLevel.isLawful : DefenseForceLevel → Bool
  | .noForce => true
  | .nonLethalRestraint => true
  | .moderateNecessaryDefense => true
  | .excessiveViolence => false

/-- Concrete self-defense case modeled via the kernel double-effect boundary. -/
structure SelfDefenseCase where
  doubleEffect : DoubleEffectBoundary
  forceLevel : DefenseForceLevel
  againstUnjustAggressor : Bool
  preservationOfLifeIntended : Bool
  aggressorDeathUnintended : Bool
  protectingOthersOrCommonGood : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff a defensive act qualifies as morally legitimate self-defense. -/
def SelfDefenseCase.isLegitimate (c : SelfDefenseCase) : Bool :=
  c.doubleEffect.isAdmissible &&
  c.forceLevel.isLawful &&
  c.againstUnjustAggressor &&
  c.preservationOfLifeIntended &&
  c.aggressorDeathUnintended

/-- Historical vs. contemporary institutional context for capital punishment (`CCC 2267`). -/
inductive DeathPenaltyContext where
  | preModernExtremeRecourse
  | modernEffectiveDetention
  deriving DecidableEq, Repr, BEq

/-- Penal aims recognized for legitimate civil authority (`CCC 2266`). -/
structure PublicPunishmentSpec where
  guardsCommonGoodAndOrder : Bool
  proportionateToOffenseGravity : Bool
  redressesIntroducedDisorder : Bool
  expiativeWhenWillinglyAccepted : Bool
  medicinalCorrectionAim : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `PublicPunishmentSpec`. -/
def PublicPunishmentSpec.isCanonical (p : PublicPunishmentSpec) : Bool :=
  p.guardsCommonGoodAndOrder &&
  p.proportionateToOffenseGravity &&
  p.redressesIntroducedDisorder &&
  p.expiativeWhenWillinglyAccepted &&
  p.medicinalCorrectionAim

/-!
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
2018 CDF revision declaring capital punishment inadmissible as an offense against
inviolable personal dignity, cross-referenced to nonviolent witness (`CCC 2306`).
-/

/-- Formal model of the 2018 `CCC 2267` teaching linked to `SocialJusticePrinciples`. -/
structure DeathPenaltyTeaching2018 where
  context : DeathPenaltyContext
  socialJustice : SocialJusticePrinciples
  dignityPersistsAfterGraveCrime : Bool
  renewedUnderstandingOfPenalSanctions : Bool
  detentionProtectsWithoutEndingRedemption : Bool
  inadmissibleAsAttackOnDignity : Bool
  churchPromotesWorldwideAbolition : Bool
  linkedCrossRef2306 : Nat
  marginLinkExact : linkedCrossRef2306 = 2306
  alignsWithKernelFlag :
    inadmissibleAsAttackOnDignity = socialJustice.deathPenaltyInadmissibleInModernContext

/-- Canonical check for `DeathPenaltyTeaching2018`. -/
def DeathPenaltyTeaching2018.isCanonical (dp : DeathPenaltyTeaching2018) : Bool :=
  (dp.context == .modernEffectiveDetention) &&
  dp.socialJustice.isCanonical &&
  dp.dignityPersistsAfterGraveCrime &&
  dp.renewedUnderstandingOfPenalSanctions &&
  dp.detentionProtectsWithoutEndingRedemption &&
  dp.inadmissibleAsAttackOnDignity &&
  dp.churchPromotesWorldwideAbolition

/-- Aggregate specification for legitimate defense, punishment, and `CCC 2267`. -/
structure DefenseAndPenaltySpec where
  exemplarDefense : SelfDefenseCase
  loveOfSelfGroundsRightToLife : Bool
  dutyWhenResponsibleForOthers : Bool
  authorityMayUseArmsAgainstAggressors : Bool
  punishment : PublicPunishmentSpec
  deathPenalty2018 : DeathPenaltyTeaching2018

/-- Canonical check for `DefenseAndPenaltySpec`. -/
def DefenseAndPenaltySpec.isCanonical (d : DefenseAndPenaltySpec) : Bool :=
  d.exemplarDefense.isLegitimate &&
  d.loveOfSelfGroundsRightToLife &&
  d.dutyWhenResponsibleForOthers &&
  d.authorityMayUseArmsAgainstAggressors &&
  d.punishment.isCanonical &&
  d.deathPenalty2018.isCanonical

/-- Chosen evil lethal means fails double-effect admissibility and cannot be lawful defense. -/
theorem defense_blocks_intended_lethal_means (c : SelfDefenseCase)
    (hbad : c.doubleEffect.chosenObjectGoodOrNeutral = false ∨
      c.doubleEffect.goodEffectNotViaEvilMeans = false) :
    c.isLegitimate = false := by
  have hde := DoubleEffectBoundary.chosen_evil_means_inadmissible c.doubleEffect hbad
  simp [SelfDefenseCase.isLegitimate, hde]

/-- Excessive defensive violence is unlawful even when directed at an aggressor. -/
theorem excessive_defense_unlawful (c : SelfDefenseCase)
    (hex : c.forceLevel = .excessiveViolence) :
    c.isLegitimate = false := by
  simp [SelfDefenseCase.isLegitimate, hex, DefenseForceLevel.isLawful]

/--
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
The 2018 `CCC 2267` teaching enforces kernel inadmissibility, preserves dignity after grave
crimes, aims at worldwide abolition, and matches the structural margin cross-reference `[2306]`.
-/
theorem deathPenalty_2018_inadmissible_and_ref_2306 (d : DefenseAndPenaltySpec)
    (hcan : d.isCanonical = true) :
    d.deathPenalty2018.socialJustice.deathPenaltyInadmissibleInModernContext = true ∧
    d.deathPenalty2018.inadmissibleAsAttackOnDignity = true ∧
    d.deathPenalty2018.dignityPersistsAfterGraveCrime = true ∧
    d.deathPenalty2018.churchPromotesWorldwideAbolition = true ∧
    d.deathPenalty2018.linkedCrossRef2306 = 2306 ∧
    node2267.cccId = 2267 ∧
    node2267.charLength = 933 ∧
    node2267.primaryRegister = .R3_DEONTIC ∧
    node2267.marginCrossRefs = [2306] ∧
    node2267.editionNote.isSome = true := by
  simp only [DefenseAndPenaltySpec.isCanonical, DeathPenaltyTeaching2018.isCanonical,
    Bool.and_eq_true] at hcan
  have hdp := hcan.2
  have hinadm : d.deathPenalty2018.inadmissibleAsAttackOnDignity = true := hdp.1.2
  have hkernel : d.deathPenalty2018.socialJustice.deathPenaltyInadmissibleInModernContext = true := by
    rw [← d.deathPenalty2018.alignsWithKernelFlag]
    exact hinadm
  exact ⟨hkernel, hinadm, hdp.1.1.1.1.2, hdp.2, d.deathPenalty2018.marginLinkExact,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Even after a fair trial for serious offenses, modern canonical teaching deems execution inadmissible. -/
theorem deathPenalty_inadmissible_despite_fair_trial (dp : DeathPenaltyTeaching2018)
    (hcan : dp.isCanonical = true) (fairTrialConducted graveCrimeCommitted : Bool)
    (_hft : fairTrialConducted = true) (_hgc : graveCrimeCommitted = true) :
    dp.socialJustice.deathPenaltyInadmissibleInModernContext = true ∧
    dp.detentionProtectsWithoutEndingRedemption = true := by
  simp only [DeathPenaltyTeaching2018.isCanonical, Bool.and_eq_true] at hcan
  have hinadm : dp.inadmissibleAsAttackOnDignity = true := hcan.1.2
  have hkernel : dp.socialJustice.deathPenaltyInadmissibleInModernContext = true := by
    rw [← dp.alignsWithKernelFlag]
    exact hinadm
  exact ⟨hkernel, hcan.1.1.2⟩

/-!
### 3. Homicide, Abortion, Embryo Ethics, Euthanasia, and Suicide (`CCC 2268..2283`)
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
-/

/-- Categories of grave offenses against innocent human life. -/
inductive GraveLifeOffenseKind where
  | directMurder
  | infanticide
  | fratricide
  | parricide
  | spousalMurder
  | indirectLethalOmission
  | usuryInducedFamine
  | directAbortion
  | disposableEmbryoProduction
  | nonTherapeuticGeneticSelection
  | directEuthanasia
  | suicide
  | voluntarySuicideCooperation
  deriving DecidableEq, Repr, BEq

/-- True iff the offense ruptures immediate familial natural bonds (`CCC 2268`). -/
def GraveLifeOffenseKind.aggravatedByNaturalBond : GraveLifeOffenseKind → Bool
  | .infanticide | .fratricide | .parricide | .spousalMurder => true
  | _ => false

/-- Direct and indirect homicide rules (`CCC 2268..2269`). -/
structure HomicideSpec where
  sinGravity : SinGravity
  directKillingGravelySinful : Bool
  voluntaryCooperationCriesForVengeance : Bool
  eugenicsOrPublicHealthCannotJustifyMurder : Bool
  indirectIntentionalKillingForbidden : Bool
  refusingAidToEndangeredForbidden : Bool
  toleratingMurderousFamineIsGraveInjustice : Bool
  usuryLeadingToHungerImputableHomicide : Bool
  unintentionalLethalActNotImputableIfProportionate : Bool
  recklessDisproportionateActStillGrave : Bool

/-- Canonical check for `HomicideSpec`. -/
def HomicideSpec.isCanonical (h : HomicideSpec) : Bool :=
  h.sinGravity.isCanonical &&
  h.directKillingGravelySinful &&
  h.voluntaryCooperationCriesForVengeance &&
  h.eugenicsOrPublicHealthCannotJustifyMurder &&
  h.indirectIntentionalKillingForbidden &&
  h.refusingAidToEndangeredForbidden &&
  h.toleratingMurderousFamineIsGraveInjustice &&
  h.usuryLeadingToHungerImputableHomicide &&
  h.unintentionalLethalActNotImputableIfProportionate &&
  h.recklessDisproportionateActStillGrave

/-- Protection of unborn life, abortion ban, civil-law duty, and embryo ethics (`CCC 2270..2275`). -/
structure UnbornAndEmbryoSpec where
  lawHierarchy : LawHierarchy
  protectedFromConception : Bool
  personRightsFromFirstMoment : Bool
  directAbortionAsEndOrMeansUnchangeablyEvil : Bool
  infanticideAbominableCrime : Bool
  formalCooperationIncursLataeSententiaeExcomm : Bool
  penaltyClarifiesGravityWithoutLimitingMercy : Bool
  civilLawMustProtectInalienableRightToLife : Bool
  deprivingCategoryUnderminesRuleOfLaw : Bool
  embryoDefendedCaredHealedAsPerson : Bool
  prenatalDiagnosisLicitOnlyForHealing : Bool
  diagnosisForPotentialAbortionForbidden : Bool
  therapeuticEmbryoCareLicitIfProportionate : Bool
  producingDisposableEmbryosImmoral : Bool
  nonTherapeuticGeneticSelectionImmoral : Bool

/-- Canonical check for `UnbornAndEmbryoSpec`. -/
def UnbornAndEmbryoSpec.isCanonical (u : UnbornAndEmbryoSpec) : Bool :=
  u.lawHierarchy.isCanonical &&
  u.protectedFromConception &&
  u.personRightsFromFirstMoment &&
  u.directAbortionAsEndOrMeansUnchangeablyEvil &&
  u.infanticideAbominableCrime &&
  u.formalCooperationIncursLataeSententiaeExcomm &&
  u.penaltyClarifiesGravityWithoutLimitingMercy &&
  u.civilLawMustProtectInalienableRightToLife &&
  u.deprivingCategoryUnderminesRuleOfLaw &&
  u.embryoDefendedCaredHealedAsPerson &&
  u.prenatalDiagnosisLicitOnlyForHealing &&
  u.diagnosisForPotentialAbortionForbidden &&
  u.therapeuticEmbryoCareLicitIfProportionate &&
  u.producingDisposableEmbryosImmoral &&
  u.nonTherapeuticGeneticSelectionImmoral

/-- Positive civil law depriving innocent unborn humans of protection lacks binding moral authority. -/
theorem civil_law_excluding_unborn_not_binding (u : UnbornAndEmbryoSpec)
    (hcan : u.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      u.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hexcludes : consistentWithNatural = false) :
    morallyBinding = false := by
  simp only [UnbornAndEmbryoSpec.isCanonical, Bool.and_eq_true] at hcan
  exact unjust_human_law_not_morally_binding u.lawHierarchy
    hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    consistentWithNatural morallyBinding hlink hexcludes

/-- Care for the weakened, direct euthanasia ban, and palliative distinction (`CCC 2276..2279`). -/
structure EndOfLifeSpec where
  palliativeDoubleEffect : DoubleEffectBoundary
  specialRespectForSickAndDisabled : Bool
  directEuthanasiaActOrOmissionForbidden : Bool
  goodFaithErrorDoesNotAlterMurderSpecies : Bool
  discontinuingDisproportionateCareLicit : Bool
  decisionByPatientOrEntitledProxy : Bool
  ordinaryCareCannotBeInterrupted : Bool
  painkillersLicitIfDeathUnintendedSideEffect : Bool
  palliativeCareIsDisinterestedCharity : Bool

/-- Canonical check for `EndOfLifeSpec`. -/
def EndOfLifeSpec.isCanonical (e : EndOfLifeSpec) : Bool :=
  e.palliativeDoubleEffect.isAdmissible &&
  e.specialRespectForSickAndDisabled &&
  e.directEuthanasiaActOrOmissionForbidden &&
  e.goodFaithErrorDoesNotAlterMurderSpecies &&
  e.discontinuingDisproportionateCareLicit &&
  e.decisionByPatientOrEntitledProxy &&
  e.ordinaryCareCannotBeInterrupted &&
  e.painkillersLicitIfDeathUnintendedSideEffect &&
  e.palliativeCareIsDisinterestedCharity

/-- Good-faith error removes subjective culpability without turning direct euthanasia into a good act (`CCC 2277`). -/
theorem euthanasia_good_faith_remains_objectively_evil (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hign : a.conscience.invincibleIgnorance = true)
    (hnonneg : a.conscience.culpableNegligence = false) :
    a.evaluateObjective = .morallyEvil ∧ a.evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective a hdelib hdis hign hnonneg

/-- Stewardship of life, suicide prohibition, diminished responsibility, and pastoral hope (`CCC 2280..2283`). -/
structure SuicideAndHopeSpec where
  stewardsNotOwnersOfLife : Bool
  suicideViolatesSelfNeighborGodLove : Bool
  scandalWhenIntendedAsExample : Bool
  voluntaryCooperationForbidden : Bool
  psychologicalDisturbanceOrFearDiminishesCulpa : Bool
  pastoralHopeAnchor2283 : PastoralAnchor
  anchor2283Exact : pastoralHopeAnchor2283.node.cccId = 2283
  anchor2283CrossRef1037 : pastoralHopeAnchor2283.node.marginCrossRefs = [1037]
  nonDespairOfEternalSalvation : Bool
  godCanGrantSalutaryRepentance : Bool
  churchPraysForDeceased : Bool

/-- Canonical check for `SuicideAndHopeSpec`. -/
def SuicideAndHopeSpec.isCanonical (s : SuicideAndHopeSpec) : Bool :=
  s.stewardsNotOwnersOfLife &&
  s.suicideViolatesSelfNeighborGodLove &&
  s.scandalWhenIntendedAsExample &&
  s.voluntaryCooperationForbidden &&
  s.psychologicalDisturbanceOrFearDiminishesCulpa &&
  s.nonDespairOfEternalSalvation &&
  s.godCanGrantSalutaryRepentance &&
  s.churchPraysForDeceased

/-- Severe psychological duress diminishes subjective imputability without changing objective evil (`CCC 2282`). -/
theorem suicide_duress_diminishes_culpability (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hnoIgn : a.conscience.invincibleIgnorance = false)
    (hnoNeg : a.circumstances.any (fun c => c.responsibilityModifier == .negated) = false)
    (hdim : a.circumstances.any (fun c => c.responsibilityModifier == .diminished) = true) :
    a.evaluateObjective = .morallyEvil ∧
    a.evaluateSubjectiveCulpability = .diminishedImputability := by
  have hev : a.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good a hdelib hdis
  refine ⟨hev, ?_⟩
  simp [MoralAct.evaluateSubjectiveCulpability, hev, hnoIgn, hnoNeg, hdim]
  rfl

/-!
### 4. Scandal (`CCC 2284..2287`)
@provenance ccc_id=2284 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2285 span=0..570 register=R3_DEONTIC
@provenance ccc_id=2286 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2287 span=0..263 register=R3_DEONTIC
-/

/-- Modes by which scandal induces others toward moral evil. -/
inductive ScandalSourceKind where
  | individualDeedOrOmission
  | abuseOfOfficeOrAuthority
  | unjustLawOrSocialStructure
  | businessFraudRules
  | opinionManipulation
  deriving DecidableEq, Repr, BEq

/-- Specification of individual, authoritative, and structural scandal. -/
structure ScandalSpec where
  leadsAnotherIntoEvil : Bool
  graveWhenDeliberatelyInducingGraveSin : Bool
  aggravatedByAuthorityOrWeakness : Bool
  graveForTeachersAndOfficeHolders : Bool
  lawsAndInstitutionsCanProvokeScandal : Bool
  businessFraudAndOpinionManipulationGuilty : Bool
  powerMisuseIncursResponsibility : Bool

/-- Canonical check for `ScandalSpec`. -/
def ScandalSpec.isCanonical (sc : ScandalSpec) : Bool :=
  sc.leadsAnotherIntoEvil &&
  sc.graveWhenDeliberatelyInducingGraveSin &&
  sc.aggravatedByAuthorityOrWeakness &&
  sc.graveForTeachersAndOfficeHolders &&
  sc.lawsAndInstitutionsCanProvokeScandal &&
  sc.businessFraudAndOpinionManipulationGuilty &&
  sc.powerMisuseIncursResponsibility

/-!
### 5. Respect for Health, Scientific Research, Torture, and Dying (`CCC 2288..2301`)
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
-/

/-- Health care, rejection of bodily idolatry, temperance, and drug prohibition (`CCC 2288..2291`). -/
structure HealthAndTemperanceSpec where
  reasonableCareForLifeAndHealth : Bool
  societyAidsBasicLivingConditions : Bool
  bodyGoodYetNotAbsoluteValue : Bool
  rejectsNeoPaganCultOfBody : Bool
  temperanceAvoidsExcessAndRecklessness : Bool
  nonTherapeuticDrugUseGraveOffense : Bool
  drugTraffickingDirectCooperationInEvil : Bool

/-- Canonical check for `HealthAndTemperanceSpec`. -/
def HealthAndTemperanceSpec.isCanonical (ht : HealthAndTemperanceSpec) : Bool :=
  ht.reasonableCareForLifeAndHealth &&
  ht.societyAidsBasicLivingConditions &&
  ht.bodyGoodYetNotAbsoluteValue &&
  ht.rejectsNeoPaganCultOfBody &&
  ht.temperanceAvoidsExcessAndRecklessness &&
  ht.nonTherapeuticDrugUseGraveOffense &&
  ht.drugTraffickingDirectCooperationInEvil

/-- Scientific experimentation, moral non-neutrality, and organ transplantation (`CCC 2292..2296`). -/
structure ResearchAndTransplantSpec where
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

/-- Canonical check for `ResearchAndTransplantSpec`. -/
def ResearchAndTransplantSpec.isCanonical (rt : ResearchAndTransplantSpec) : Bool :=
  rt.experimentsCanAdvanceHealing &&
  rt.scienceOrderedToPersonNotUltimateMeaning &&
  rt.illusionOfMoralNeutralityRejected &&
  rt.efficiencyAndIdeologyDoNotSetMorality &&
  rt.subjectConsentCannotValidateDignityHarm &&
  rt.noDisproportionateRiskOrMissingConsent &&
  rt.organTransplantRequiresProportionateRisk &&
  rt.postMortemOrganDonationMeritorious &&
  rt.explicitDonorOrProxyConsentRequired &&
  rt.noDirectMutilationOrKillingForOthers

/-- Violence, torture abolition (`2298 -> [2267]`), dying care, burial, and cremation (`CCC 2297..2301`). -/
structure IntegrityTortureAndDyingSpec where
  kidnappingHostageTerrorismTortureWrong : Bool
  nonTherapeuticMutilationSterilizationWrong : Bool
  historicalCrueltyAbolitionRequired : Bool
  linkedCrossRef2267From2298 : Nat
  marginLink2298Exact : linkedCrossRef2267From2298 = 2267
  dyingReceiveCarePrayerAndSacraments : Bool
  burialOfDeadIsCorporalMercy : Bool
  autopsiesAndPostMortemDonationPermitted : Bool
  cremationPermittedIffNotDenyingResurrection : Bool

/-- Canonical check for `IntegrityTortureAndDyingSpec`. -/
def IntegrityTortureAndDyingSpec.isCanonical (it : IntegrityTortureAndDyingSpec) : Bool :=
  it.kidnappingHostageTerrorismTortureWrong &&
  it.nonTherapeuticMutilationSterilizationWrong &&
  it.historicalCrueltyAbolitionRequired &&
  it.dyingReceiveCarePrayerAndSacraments &&
  it.burialOfDeadIsCorporalMercy &&
  it.autopsiesAndPostMortemDonationPermitted &&
  it.cremationPermittedIffNotDenyingResurrection

/-!
### 6. Safeguarding Peace and Just-War Criteria (`CCC 2302..2317`)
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
-/

/-- The four strict cumulative criteria for legitimate military defense (`CCC 2309`). -/
structure JustWarCriteria where
  lastingGraveCertainDamage : Bool
  otherMeansImpracticalOrIneffective : Bool
  seriousProspectsOfSuccess : Bool
  noGraverEvilsProduced : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all four traditional just-war conditions hold simultaneously. -/
def JustWarCriteria.allMet (jw : JustWarCriteria) : Bool :=
  jw.lastingGraveCertainDamage &&
  jw.otherMeansImpracticalOrIneffective &&
  jw.seriousProspectsOfSuccess &&
  jw.noGraverEvilsProduced

/-- Failing any single condition disqualifies military defense (`CCC 2309`). -/
theorem justWar_missing_criterion_fails (jw : JustWarCriteria)
    (hmiss : jw.lastingGraveCertainDamage = false ∨
      jw.otherMeansImpracticalOrIneffective = false ∨
      jw.seriousProspectsOfSuccess = false ∨
      jw.noGraverEvilsProduced = false) :
    jw.allMet = false := by
  rcases hmiss with h1 | h2 | h3 | h4 <;> simp [JustWarCriteria.allMet, *]

/-- Peace of heart, Christ's peace, nonviolence (`2306 -> [2267]`), war ethics, and arms control. -/
structure PeaceAndWarSpec where
  angerForVengeanceIllicitRestitutionGood : Bool
  deliberateDesireToKillIsMortalSin : Bool
  deliberateHatredOpposesCharity : Bool
  peaceIsTranquillityOfOrderJusticeCharity : Bool
  earthlyPeaceImageOfChristsPeace : Bool
  nonviolentWitnessSafeguardsRights : Bool
  linkedCrossRef2267From2306 : Nat
  marginLink2306Exact : linkedCrossRef2267From2306 = 2267
  dutyToAvoidWarAndPrayForPeace : Bool
  lawfulDefenseOnlyAbsentWorldAuthority : Bool
  exemplarJustWar : JustWarCriteria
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

/-- Canonical check for `PeaceAndWarSpec`. -/
def PeaceAndWarSpec.isCanonical (pw : PeaceAndWarSpec) : Bool :=
  pw.angerForVengeanceIllicitRestitutionGood &&
  pw.deliberateDesireToKillIsMortalSin &&
  pw.deliberateHatredOpposesCharity &&
  pw.peaceIsTranquillityOfOrderJusticeCharity &&
  pw.earthlyPeaceImageOfChristsPeace &&
  pw.nonviolentWitnessSafeguardsRights &&
  pw.dutyToAvoidWarAndPrayForPeace &&
  pw.lawfulDefenseOnlyAbsentWorldAuthority &&
  pw.exemplarJustWar.allMet &&
  pw.prudentialJudgmentOfAuthorities &&
  pw.conscientiousObjectionEquitableProvision &&
  pw.moralLawValidDuringArmedConflict &&
  pw.nonCombatantsWoundedPrisonersProtected &&
  pw.genocideOrdersMortalSinDutyToResist &&
  pw.blindObedienceNeverExcusesWarCrimes &&
  pw.indiscriminateCityOrWmdDestructionCondemned &&
  pw.armsRaceHarmsPoorAndEscalatesConflict &&
  pw.armsProductionAndTradeMustBeRegulated &&
  pw.overcomingInjusticeAndPrideBuildsPeace

/-- During armed conflict, moral law remains binding and genocide orders must be resisted (`CCC 2312..2314`). -/
theorem jus_in_bello_forbids_genocide_and_wmd (pw : PeaceAndWarSpec)
    (hcan : pw.isCanonical = true) :
    pw.moralLawValidDuringArmedConflict = true ∧
    pw.genocideOrdersMortalSinDutyToResist = true ∧
    pw.blindObedienceNeverExcusesWarCrimes = true ∧
    pw.indiscriminateCityOrWmdDestructionCondemned = true := by
  simp only [PeaceAndWarSpec.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1.1.1.2, hcan.1.1.1.1.1.2, hcan.1.1.1.1.2, hcan.1.1.1.2⟩

/-!
### 7. *In Brief* Block `B65` (`CCC 2318..2330`), Bridge Premises, and Top-Level System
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
-/

/-- Explicit unstated bridge premise linking `CCC 2258` lordship to `Job 12:10` (`CCC 2318`). -/
def IP_Job12_10_SovereignHand (f : HumanLifeFoundation) : Prop :=
  f.godAloneLordOfLife = true → f.lifeSacredFromOriginToEnd = true

/-- Explicit unstated bridge premise identifying the human embryo as a person from conception (`CCC 2319, 2322, 2323`). -/
def IP_EmbryoPersonhoodFromConception (u : UnbornAndEmbryoSpec) : Prop :=
  u.protectedFromConception = true → u.personRightsFromFirstMoment = true ∧ u.embryoDefendedCaredHealedAsPerson = true

/-- Explicit unstated bridge premise connecting *GS 81 §3* arms-race condemnation to `CCC 2315` (`CCC 2329`). -/
def IP_ArmsRacePoorHarmBridge (pw : PeaceAndWarSpec) : Prop :=
  pw.armsRaceHarmsPoorAndEscalatesConflict = true → pw.armsProductionAndTradeMustBeRegulated = true

/-- Unified Track-A system aggregating all `P3_21_FifthCommandment` specifications and `R4` anchors. -/
structure FifthCommandmentSystem where
  foundation : HumanLifeFoundation
  defenseAndPenalty : DefenseAndPenaltySpec
  homicide : HomicideSpec
  unborn : UnbornAndEmbryoSpec
  endOfLife : EndOfLifeSpec
  suicideAndHope : SuicideAndHopeSpec
  scandal : ScandalSpec
  health : HealthAndTemperanceSpec
  research : ResearchAndTransplantSpec
  tortureAndDying : IntegrityTortureAndDyingSpec
  peaceAndWar : PeaceAndWarSpec
  peacemakerAnchor2330 : LiturgicalPrayerAnchor
  anchor2330Exact : peacemakerAnchor2330.anchor.node.cccId = 2330

/-- Canonical check for the entire `FifthCommandmentSystem`. -/
def FifthCommandmentSystem.isCanonical (sys : FifthCommandmentSystem) : Bool :=
  sys.foundation.isCanonical &&
  sys.defenseAndPenalty.isCanonical &&
  sys.homicide.isCanonical &&
  sys.unborn.isCanonical &&
  sys.endOfLife.isCanonical &&
  sys.suicideAndHope.isCanonical &&
  sys.scandal.isCanonical &&
  sys.health.isCanonical &&
  sys.research.isCanonical &&
  sys.tortureAndDying.isCanonical &&
  sys.peaceAndWar.isCanonical

private theorem canonical_parts (sys : FifthCommandmentSystem) (h : sys.isCanonical = true) :
    sys.foundation.isCanonical = true ∧
    sys.defenseAndPenalty.isCanonical = true ∧
    sys.homicide.isCanonical = true ∧
    sys.unborn.isCanonical = true ∧
    sys.endOfLife.isCanonical = true ∧
    sys.suicideAndHope.isCanonical = true ∧
    sys.scandal.isCanonical = true ∧
    sys.health.isCanonical = true ∧
    sys.research.isCanonical = true ∧
    sys.tortureAndDying.isCanonical = true ∧
    sys.peaceAndWar.isCanonical = true := by
  simp only [FifthCommandmentSystem.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- *In Brief* `CCC 2318`: divine sovereignty over every living breath under explicit bridge premise. -/
theorem inBrief_2318_divineHandOverLife (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) (hip : IP_Job12_10_SovereignHand sys.foundation) :
    sys.foundation.godAloneLordOfLife = true ∧ sys.foundation.lifeSacredFromOriginToEnd = true := by
  have hf := (canonical_parts sys h).1
  simp only [HumanLifeFoundation.isCanonical, Bool.and_eq_true] at hf
  have hlord : sys.foundation.godAloneLordOfLife = true := hf.1.1.1.1.1.1.1.2
  exact ⟨hlord, hip hlord⟩

/-- *In Brief* `CCC 2319`: every human life is sacred from conception until death. -/
theorem inBrief_2319_lifeSacredConceptionToDeath (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) (hip : IP_EmbryoPersonhoodFromConception sys.unborn) :
    sys.foundation.lifeSacredFromOriginToEnd = true ∧
    sys.unborn.personRightsFromFirstMoment = true := by
  have hp := canonical_parts sys h
  have hf := hp.1
  have hu := hp.2.2.2.1
  simp only [HumanLifeFoundation.isCanonical, Bool.and_eq_true] at hf
  simp only [UnbornAndEmbryoSpec.isCanonical, Bool.and_eq_true] at hu
  exact ⟨hf.1.1.1.1.1.1.1.1.2, (hip hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2).1⟩

/-- *In Brief* `CCC 2320`: murder is gravely contrary to human dignity and God's holiness. -/
theorem inBrief_2320_murderGraveSin (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.foundation.murderOpposesDignityGoldenRuleHoliness = true ∧
    sys.homicide.directKillingGravelySinful = true := by
  have hp := canonical_parts sys h
  have hf := hp.1
  have hh := hp.2.2.1
  simp only [HumanLifeFoundation.isCanonical, Bool.and_eq_true] at hf
  simp only [HomicideSpec.isCanonical, Bool.and_eq_true] at hh
  exact ⟨hf.1.1.1.2, hh.1.1.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2321`: legitimate defense may neutralize an unjust aggressor as a grave duty. -/
theorem inBrief_2321_legitimateDefenseDuty (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.defenseAndPenalty.exemplarDefense.isLegitimate = true ∧
    sys.defenseAndPenalty.dutyWhenResponsibleForOthers = true := by
  have hd := (canonical_parts sys h).2.1
  simp only [DefenseAndPenaltySpec.isCanonical, Bool.and_eq_true] at hd
  exact ⟨hd.1.1.1.1.1, hd.1.1.1.2⟩

/-- *In Brief* `CCC 2322`: direct abortion is gravely immoral and carries canonical excommunication. -/
theorem inBrief_2322_directAbortionForbidden (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) (hip : IP_EmbryoPersonhoodFromConception sys.unborn) :
    sys.unborn.personRightsFromFirstMoment = true ∧
    sys.unborn.directAbortionAsEndOrMeansUnchangeablyEvil = true ∧
    sys.unborn.formalCooperationIncursLataeSententiaeExcomm = true := by
  have hu := (canonical_parts sys h).2.2.2.1
  simp only [UnbornAndEmbryoSpec.isCanonical, Bool.and_eq_true] at hu
  exact ⟨(hip hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2).1,
    hu.1.1.1.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2323`: the embryo must be defended and cared for like every human person. -/
theorem inBrief_2323_embryoProtectedAsPerson (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) (hip : IP_EmbryoPersonhoodFromConception sys.unborn) :
    sys.unborn.embryoDefendedCaredHealedAsPerson = true := by
  have hu := (canonical_parts sys h).2.2.2.1
  simp only [UnbornAndEmbryoSpec.isCanonical, Bool.and_eq_true] at hu
  exact (hip hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2).2

/-- *In Brief* `CCC 2324`: intentional euthanasia in any form is grave murder. -/
theorem inBrief_2324_directEuthanasiaForbidden (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.endOfLife.directEuthanasiaActOrOmissionForbidden = true ∧
    sys.endOfLife.goodFaithErrorDoesNotAlterMurderSpecies = true := by
  have he := (canonical_parts sys h).2.2.2.2.1
  simp only [EndOfLifeSpec.isCanonical, Bool.and_eq_true] at he
  exact ⟨he.1.1.1.1.1.1.2, he.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2325`: suicide gravely offends justice, hope, and charity. -/
theorem inBrief_2325_suicideForbidden (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.suicideAndHope.suicideViolatesSelfNeighborGodLove = true ∧
    sys.suicideAndHope.stewardsNotOwnersOfLife = true := by
  have hs := (canonical_parts sys h).2.2.2.2.2.1
  simp only [SuicideAndHopeSpec.isCanonical, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1⟩

/-- *In Brief* `CCC 2326`: deliberate inducement of grave sin constitutes grave scandal. -/
theorem inBrief_2326_scandalGraveOffense (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.scandal.graveWhenDeliberatelyInducingGraveSin = true := by
  have hsc := (canonical_parts sys h).2.2.2.2.2.2.1
  simp only [ScandalSpec.isCanonical, Bool.and_eq_true] at hsc
  exact hsc.1.1.1.1.1.2

/-- *In Brief* `CCC 2327`: duty to do everything reasonably possible to avoid war. -/
theorem inBrief_2327_avoidWarDuty (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.peaceAndWar.dutyToAvoidWarAndPrayForPeace = true := by
  have hpw := (canonical_parts sys h).2.2.2.2.2.2.2.2.2.2
  simp only [PeaceAndWarSpec.isCanonical, Bool.and_eq_true] at hpw
  exact hpw.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- *In Brief* `CCC 2328`: moral law holds during war; crimes against the law of nations remain illicit. -/
theorem inBrief_2328_moralLawDuringWar (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.peaceAndWar.moralLawValidDuringArmedConflict = true ∧
    sys.peaceAndWar.blindObedienceNeverExcusesWarCrimes = true := by
  have hpw := (canonical_parts sys h).2.2.2.2.2.2.2.2.2.2
  exact ⟨(jus_in_bello_forbids_genocide_and_wmd sys.peaceAndWar hpw).1,
    (jus_in_bello_forbids_genocide_and_wmd sys.peaceAndWar hpw).2.2.1⟩

/-- *In Brief* `CCC 2329`: arms race gravely harms the poor and drives regulation duties under explicit bridge. -/
theorem inBrief_2329_armsRaceHarmsPoor (sys : FifthCommandmentSystem)
    (h : sys.isCanonical = true) (hip : IP_ArmsRacePoorHarmBridge sys.peaceAndWar) :
    sys.peaceAndWar.armsRaceHarmsPoorAndEscalatesConflict = true ∧
    sys.peaceAndWar.armsProductionAndTradeMustBeRegulated = true := by
  have hpw := (canonical_parts sys h).2.2.2.2.2.2.2.2.2.2
  simp only [PeaceAndWarSpec.isCanonical, Bool.and_eq_true] at hpw
  have harms : sys.peaceAndWar.armsRaceHarmsPoorAndEscalatesConflict = true := hpw.1.1.2
  exact ⟨harms, hip harms⟩

/-- *In Brief* `CCC 2330` (`R4_PASTORAL`, `Mt 5:9`): anchored structurally via `LiturgicalPrayerAnchor`. -/
theorem inBrief_2330_peacemakersAnchor (sys : FifthCommandmentSystem) :
    sys.peacemakerAnchor2330.anchor.node.cccId = 2330 ∧
    sys.peacemakerAnchor2330.anchor.node.primaryRegister = .R4_PASTORAL ∧
    sys.peacemakerAnchor2330.anchor.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true :=
  ⟨sys.anchor2330Exact,
    sys.peacemakerAnchor2330.anchor.isPastoral,
    sys.peacemakerAnchor2330.hasLiturgicalOrScripturalSource⟩

/-- Cross-reference and `B65` structural invariants verified directly on `FormalCCC.Structure`. -/
theorem fifthCmd_structure_and_crossrefs_verified :
    blockValid inBriefBlock_65 = true ∧
    inBriefBlock_65.inBriefIds.length = 13 ∧
    inBriefBlock_65.bodyIds.length = 60 ∧
    node2267.marginCrossRefs = [2306] ∧
    node2298.marginCrossRefs = [2267] ∧
    node2306.marginCrossRefs = [2267] ∧
    node2283.primaryRegister = .R4_PASTORAL ∧
    node2330.primaryRegister = .R4_PASTORAL := by
  exact ⟨inBriefBlock_65_valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both `R4_PASTORAL` paragraphs stay anchored without vacuous propositions. -/
theorem pastoral_anchors_verified (sys : FifthCommandmentSystem) :
    sys.suicideAndHope.pastoralHopeAnchor2283.node.cccId = 2283 ∧
    sys.suicideAndHope.pastoralHopeAnchor2283.node.primaryRegister = .R4_PASTORAL ∧
    sys.peacemakerAnchor2330.anchor.node.cccId = 2330 ∧
    sys.peacemakerAnchor2330.anchor.node.primaryRegister = .R4_PASTORAL :=
  ⟨sys.suicideAndHope.anchor2283Exact,
    sys.suicideAndHope.pastoralHopeAnchor2283.isPastoral,
    sys.anchor2330Exact,
    sys.peacemakerAnchor2330.anchor.isPastoral⟩

/-! ### 8. Non-Trivial Distinctness and Constructive Satisfiability Witness -/

theorem domain_enums_non_degenerate :
    DefenseForceLevel.moderateNecessaryDefense ≠ DefenseForceLevel.excessiveViolence ∧
    DeathPenaltyContext.preModernExtremeRecourse ≠ DeathPenaltyContext.modernEffectiveDetention ∧
    GraveLifeOffenseKind.directAbortion ≠ GraveLifeOffenseKind.directEuthanasia ∧
    ScandalSourceKind.individualDeedOrOmission ≠ ScandalSourceKind.unjustLawOrSocialStructure := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

private def sampleCreator : CreatorDomain :=
  { label := "GodCreator", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "HumanPerson", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def sampleDoubleEffect : DoubleEffectBoundary :=
  { chosenObjectGoodOrNeutral := true,
    evilEffectUnintendedSideEffect := true,
    goodEffectNotViaEvilMeans := true,
    proportionatelyGraveReason := true }

private def sampleSocialJustice : SocialJusticePrinciples :=
  { commonGoodHasThreeElements := true,
    subsidiarityProtectsLowerCommunities := true,
    solidarityUnitesHumanFamily := true,
    authorityDerivesFromMoralOrder := true,
    propertyMode := .privatePropertySubordinated,
    propertySubordinatedToUniversalDestination := rfl,
    privatePropertyLegitimateYetNotAbsolute := true,
    deathPenaltyInadmissibleInModernContext := true,
    justWageOwedInJustice := true,
    legitimateDefenseBoundedByDoubleEffect := sampleDoubleEffect }

private def sampleHumanNature : CompositeHumanNature :=
  { creatureProfile := sampleCreature,
    hasMaterialBody := true,
    hasSpiritualSoul := true,
    soulIsFormOfBody := true,
    formsSingleHumanNature := true,
    soulOrigin := .immediateCreationByGod,
    soulIsImmortal := true,
    bodyReunitedAtResurrection := true,
    spiritOrderedToSupernaturalEnd := true,
    noDualityInSoul := true,
    bodyIsGood := true }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noMurderInnocent", polarity := .negativeUniversal,
        bindsSemperEtProSemper := true, admitsNoProportionateException := true,
        permitsPrudentialApplication := false },
    positiveSample :=
      { label := "careForHealth", polarity := .positiveAffirmative,
        bindsSemperEtProSemper := false, admitsNoProportionateException := false,
        permitsPrudentialApplication := true },
    distinctPolarities := (by intro h; cases h),
    negativeAlwaysBinding := ⟨rfl, rfl⟩,
    decalogueIsOrganicWhole := true,
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel,
    eternalLaw := .eternalLaw, naturalLaw := .naturalLaw,
    oldLaw := .oldLaw, newLaw := .newLaw,
    eternalNeNatural := (by intro h; cases h),
    naturalNeOld := (by intro h; cases h),
    oldNeNew := (by intro h; cases h),
    eternalNeOld := (by intro h; cases h),
    eternalNeNew := (by intro h; cases h),
    naturalNeNew := (by intro h; cases h),
    naturalParticipatesInEternal := true,
    naturalUniversalImmutable := true,
    newLawFulfilsOldLaw := true,
    newLawIsLawOfGraceAndCharity := true,
    humanLawBindingIffConsistentWithNatural := true }

private def sampleEvilAct : MoralAct :=
  { isDeliberate := true,
    followedConscienceJudgment := false,
    conscience :=
      { attunedToObjectiveOrder := false, invincibleIgnorance := false,
        culpableNegligence := true, followsJudgmentInGoodFaith := false },
    object :=
      { objectLabel := "directMurder", conformsToTrueGood := false,
        intrinsicallyEvil := true, intrinsicallyDisordered := true },
    intention :=
      { voluntary :=
          { isDeliberate := true,
            primaryEnd :=
              { targetLabel := "causeDeath", conformsToTrueGood := false,
                orderedToUltimateEnd := false, isIntrinsicallyEvil := true },
            secondaryEnds := [], directedToEcclesialAct := false } },
    circumstances := [] }

private def sampleVenialAct : MoralAct :=
  { isDeliberate := true,
    followedConscienceJudgment := true,
    conscience :=
      { attunedToObjectiveOrder := true, invincibleIgnorance := false,
        culpableNegligence := false, followsJudgmentInGoodFaith := true },
    object :=
      { objectLabel := "hastyWord", conformsToTrueGood := true,
        intrinsicallyEvil := false, intrinsicallyDisordered := false },
    intention :=
      { voluntary :=
          { isDeliberate := true,
            primaryEnd :=
              { targetLabel := "ventAnnoyance", conformsToTrueGood := true,
                orderedToUltimateEnd := true, isIntrinsicallyEvil := false },
            secondaryEnds := [], directedToEcclesialAct := false } },
    circumstances := [] }

private def sampleSinGravity : SinGravity :=
  { Act := SinGravityKind,
    mortalSample := .mortal,
    venialSample := .venial,
    distinctGravities := (by intro h; cases h),
    gravityOf := id,
    mortalCheck := rfl,
    venialCheck := rfl,
    mortalDestroysSanctifyingGrace := true,
    venialWoundsNotDestroysCharity := true,
    mortalRequiresPenanceForOrdinaryRestoration := true,
    noSinBeyondGodsMercyIfRepented := true,
    kernelEval := fun
      | .mortal => sampleEvilAct
      | _ => sampleVenialAct }

private def sampleAnchor2283 : PastoralAnchor :=
  { node := node2283,
    span := { cccId := 2283, spanStart := 0, spanEnd := 235, register := .R4_PASTORAL },
    isPastoral := rfl,
    validNode := rfl,
    validSpan := rfl }

private def sampleAnchor2330 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2330,
        span := { cccId := 2330, spanStart := 0, spanEnd := 77, register := .R4_PASTORAL },
        isPastoral := rfl,
        validNode := rfl,
        validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl,
    disposesToOpenReception := true }

/-- Constructive satisfiability witness for the complete `FifthCommandmentSystem`. -/
theorem fifthCommandmentSystem_satisfiable :
    ∃ sys : FifthCommandmentSystem,
      sys.isCanonical = true ∧
      sys.defenseAndPenalty.deathPenalty2018.socialJustice.deathPenaltyInadmissibleInModernContext = true ∧
      sys.defenseAndPenalty.deathPenalty2018.linkedCrossRef2306 = 2306 := by
  let sys : FifthCommandmentSystem :=
    { foundation :=
        { creator := sampleCreator, creature := sampleCreature,
          humanNature := sampleHumanNature, preceptPolarity := samplePreceptPolarity,
          lifeSacredFromOriginToEnd := true, godAloneLordOfLife := true,
          noClaimToDestroyInnocentDirectly := true, fratricideRevealsPostFallEnvyAndAnger := true,
          covenantMarksBloodAsSacredLifeSign := true, murderOpposesDignityGoldenRuleHoliness := true,
          prohibitionBindsAlwaysAndEverywhere := true, sermonDeepensToRejectAngerHatredVengeance := true,
          evangelicalCallToLoveEnemies := true },
      defenseAndPenalty :=
        { exemplarDefense :=
            { doubleEffect := sampleDoubleEffect,
              forceLevel := .moderateNecessaryDefense,
              againstUnjustAggressor := true,
              preservationOfLifeIntended := true,
              aggressorDeathUnintended := true,
              protectingOthersOrCommonGood := true },
          loveOfSelfGroundsRightToLife := true,
          dutyWhenResponsibleForOthers := true,
          authorityMayUseArmsAgainstAggressors := true,
          punishment :=
            { guardsCommonGoodAndOrder := true, proportionateToOffenseGravity := true,
              redressesIntroducedDisorder := true, expiativeWhenWillinglyAccepted := true,
              medicinalCorrectionAim := true },
          deathPenalty2018 :=
            { context := .modernEffectiveDetention,
              socialJustice := sampleSocialJustice,
              dignityPersistsAfterGraveCrime := true,
              renewedUnderstandingOfPenalSanctions := true,
              detentionProtectsWithoutEndingRedemption := true,
              inadmissibleAsAttackOnDignity := true,
              churchPromotesWorldwideAbolition := true,
              linkedCrossRef2306 := 2306,
              marginLinkExact := rfl,
              alignsWithKernelFlag := rfl } },
      homicide :=
        { sinGravity := sampleSinGravity,
          directKillingGravelySinful := true,
          voluntaryCooperationCriesForVengeance := true,
          eugenicsOrPublicHealthCannotJustifyMurder := true,
          indirectIntentionalKillingForbidden := true,
          refusingAidToEndangeredForbidden := true,
          toleratingMurderousFamineIsGraveInjustice := true,
          usuryLeadingToHungerImputableHomicide := true,
          unintentionalLethalActNotImputableIfProportionate := true,
          recklessDisproportionateActStillGrave := true },
      unborn :=
        { lawHierarchy := sampleLawHierarchy,
          protectedFromConception := true, personRightsFromFirstMoment := true,
          directAbortionAsEndOrMeansUnchangeablyEvil := true, infanticideAbominableCrime := true,
          formalCooperationIncursLataeSententiaeExcomm := true,
          penaltyClarifiesGravityWithoutLimitingMercy := true,
          civilLawMustProtectInalienableRightToLife := true,
          deprivingCategoryUnderminesRuleOfLaw := true,
          embryoDefendedCaredHealedAsPerson := true,
          prenatalDiagnosisLicitOnlyForHealing := true,
          diagnosisForPotentialAbortionForbidden := true,
          therapeuticEmbryoCareLicitIfProportionate := true,
          producingDisposableEmbryosImmoral := true,
          nonTherapeuticGeneticSelectionImmoral := true },
      endOfLife :=
        { palliativeDoubleEffect := sampleDoubleEffect,
          specialRespectForSickAndDisabled := true,
          directEuthanasiaActOrOmissionForbidden := true,
          goodFaithErrorDoesNotAlterMurderSpecies := true,
          discontinuingDisproportionateCareLicit := true,
          decisionByPatientOrEntitledProxy := true,
          ordinaryCareCannotBeInterrupted := true,
          painkillersLicitIfDeathUnintendedSideEffect := true,
          palliativeCareIsDisinterestedCharity := true },
      suicideAndHope :=
        { stewardsNotOwnersOfLife := true,
          suicideViolatesSelfNeighborGodLove := true,
          scandalWhenIntendedAsExample := true,
          voluntaryCooperationForbidden := true,
          psychologicalDisturbanceOrFearDiminishesCulpa := true,
          pastoralHopeAnchor2283 := sampleAnchor2283,
          anchor2283Exact := rfl,
          anchor2283CrossRef1037 := rfl,
          nonDespairOfEternalSalvation := true,
          godCanGrantSalutaryRepentance := true,
          churchPraysForDeceased := true },
      scandal :=
        { leadsAnotherIntoEvil := true, graveWhenDeliberatelyInducingGraveSin := true,
          aggravatedByAuthorityOrWeakness := true, graveForTeachersAndOfficeHolders := true,
          lawsAndInstitutionsCanProvokeScandal := true,
          businessFraudAndOpinionManipulationGuilty := true,
          powerMisuseIncursResponsibility := true },
      health :=
        { reasonableCareForLifeAndHealth := true, societyAidsBasicLivingConditions := true,
          bodyGoodYetNotAbsoluteValue := true, rejectsNeoPaganCultOfBody := true,
          temperanceAvoidsExcessAndRecklessness := true,
          nonTherapeuticDrugUseGraveOffense := true,
          drugTraffickingDirectCooperationInEvil := true },
      research :=
        { experimentsCanAdvanceHealing := true,
          scienceOrderedToPersonNotUltimateMeaning := true,
          illusionOfMoralNeutralityRejected := true,
          efficiencyAndIdeologyDoNotSetMorality := true,
          subjectConsentCannotValidateDignityHarm := true,
          noDisproportionateRiskOrMissingConsent := true,
          organTransplantRequiresProportionateRisk := true,
          postMortemOrganDonationMeritorious := true,
          explicitDonorOrProxyConsentRequired := true,
          noDirectMutilationOrKillingForOthers := true },
      tortureAndDying :=
        { kidnappingHostageTerrorismTortureWrong := true,
          nonTherapeuticMutilationSterilizationWrong := true,
          historicalCrueltyAbolitionRequired := true,
          linkedCrossRef2267From2298 := 2267,
          marginLink2298Exact := rfl,
          dyingReceiveCarePrayerAndSacraments := true,
          burialOfDeadIsCorporalMercy := true,
          autopsiesAndPostMortemDonationPermitted := true,
          cremationPermittedIffNotDenyingResurrection := true },
      peaceAndWar :=
        { angerForVengeanceIllicitRestitutionGood := true,
          deliberateDesireToKillIsMortalSin := true,
          deliberateHatredOpposesCharity := true,
          peaceIsTranquillityOfOrderJusticeCharity := true,
          earthlyPeaceImageOfChristsPeace := true,
          nonviolentWitnessSafeguardsRights := true,
          linkedCrossRef2267From2306 := 2267,
          marginLink2306Exact := rfl,
          dutyToAvoidWarAndPrayForPeace := true,
          lawfulDefenseOnlyAbsentWorldAuthority := true,
          exemplarJustWar :=
            { lastingGraveCertainDamage := true,
              otherMeansImpracticalOrIneffective := true,
              seriousProspectsOfSuccess := true,
              noGraverEvilsProduced := true },
          prudentialJudgmentOfAuthorities := true,
          conscientiousObjectionEquitableProvision := true,
          moralLawValidDuringArmedConflict := true,
          nonCombatantsWoundedPrisonersProtected := true,
          genocideOrdersMortalSinDutyToResist := true,
          blindObedienceNeverExcusesWarCrimes := true,
          indiscriminateCityOrWmdDestructionCondemned := true,
          armsRaceHarmsPoorAndEscalatesConflict := true,
          armsProductionAndTradeMustBeRegulated := true,
          overcomingInjusticeAndPrideBuildsPeace := true },
      peacemakerAnchor2330 := sampleAnchor2330,
      anchor2330Exact := rfl }
  exact ⟨sys, rfl, rfl, rfl⟩

end FormalCCC.BlindA.Pillar3.FifthCommandment
