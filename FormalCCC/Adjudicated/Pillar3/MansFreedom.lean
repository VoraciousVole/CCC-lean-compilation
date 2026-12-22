import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.MansFreedom
import FormalCCC.BlindB.Pillar3.MansFreedom
import FormalCCC.ImplicitPremises.Pillar3.MansFreedom

/-!
Adjudicated canonical formalization of Pillar 3 Cluster `P3_04_MansFreedom`
(`CCC 1730..1748`, Tier 1, `inBriefBlock_48` / `B48`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `19/19` paragraphs (`1730..1742` body + `1743..1748` *In Brief*)
   with exact register counts (`6 R1_ONTOLOGY`, `13 R3_DEONTIC`), verified
   `secondaryRegisters` and `marginCrossRefs`, and provenance spans strictly
   inside `1730..1748`.
2. Keeps `godBeatitude`, `sovereignGood`, and `ultimateGood` distinct per `BlindA`
   and preserves `BlindB`'s `actBelongsToAgent` ownership distinction in `1744`
   and `1745`, isolating `IP-2020`, `IP-2021`, and `IP-2022`.
3. Adopts `BlindB`'s finer 8-constructor `ImputabilityAttenuator` (separating
   psychological and social factors) with an explicit projection to `BlindA`'s
   7-constructor `ImputabilityFactor`.
4. Resolves the genuine `CCC 1737` divergence honestly: `BlindA`'s blanket
   negation on unwilled bad effects is too strong for foreseeable and avoidable
   negligence, so `CanonicalMansFreedomBody` adopts `BlindB`'s biconditional
   (non-imputable when not both foreseeable and avoidable; imputable when both
   foreseeable and avoidable), isolating double-effect admissibility via `IP-2023`.
5. Leaves `CanonicalMansFreedomModel` completely unconstrained (only data carriers,
   `Ω₀`-compatible Kernel singletons, predicates, and toggleable flags) so Stage 3
   mutants (including one-element collapse and heresy models) are genuinely
   counterfeit-satisfiable without `CanonicalMansFreedomBody`.
6. Isolates all nine uncovered *In Brief* and cross-cluster bridge premises strictly
   inside `FormalCCC.ImplicitPremises.Pillar3.MansFreedom` (`IP-2020 .. IP-2028`).
-/

namespace FormalCCC.Adjudicated.Pillar3.MansFreedom

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.MansFreedom

/-! ## Section 0: Re-Exported Unified Domain Taxonomies -/

abbrev ImputabilityFactor := FormalCCC.BlindA.Pillar3.MansFreedom.ImputabilityFactor
abbrev ImputabilityAttenuator := FormalCCC.BlindB.Pillar3.MansFreedom.ImputabilityAttenuator
abbrev ImputabilityStatus := FormalCCC.BlindA.Pillar3.MansFreedom.ImputabilityStatus
abbrev ImputabilityDegree := FormalCCC.BlindB.Pillar3.MansFreedom.ImputabilityDegree
abbrev VolitionMode := FormalCCC.BlindA.Pillar3.MansFreedom.VolitionMode
abbrev VoluntarinessMode := FormalCCC.BlindB.Pillar3.MansFreedom.VoluntarinessMode
abbrev FreedomGrowthMeans := FormalCCC.BlindA.Pillar3.MansFreedom.FreedomGrowthMeans
abbrev FreedomMatterKind := FormalCCC.BlindA.Pillar3.MansFreedom.FreedomMatterKind
abbrev FreedomConditionDomain := FormalCCC.BlindA.Pillar3.MansFreedom.FreedomConditionDomain
abbrev DeviationConsequence := FormalCCC.BlindA.Pillar3.MansFreedom.DeviationConsequence
abbrev LiberationAgentKind := FormalCCC.BlindA.Pillar3.MansFreedom.LiberationAgentKind
abbrev ToleratedEffectRecord := FormalCCC.BlindB.Pillar3.MansFreedom.ToleratedEffectRecord
abbrev SocialFreedomContext := FormalCCC.BlindB.Pillar3.MansFreedom.SocialFreedomContext
abbrev FreedomActRecord := FormalCCC.BlindB.Pillar3.MansFreedom.FreedomActRecord
abbrev GraceDocilityProfile := FormalCCC.BlindB.Pillar3.MansFreedom.GraceDocilityProfile

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Surjective map from `BlindB`'s 8-constructor `ImputabilityAttenuator` to `BlindA`'s
7-constructor `ImputabilityFactor`, merging psychological and social factors.
-/
def attenuatorToFactor : ImputabilityAttenuator → ImputabilityFactor
  | .ignorance => .ignorance
  | .inadvertence => .inadvertence
  | .duress => .duress
  | .fear => .fear
  | .habit => .habit
  | .inordinateAttachment => .inordinateAttachment
  | .psychologicalFactor => .psychologicalOrSocial
  | .socialFactor => .psychologicalOrSocial

/-- Maps `BlindA`'s `ImputabilityStatus` to `BlindB`'s `ImputabilityDegree`. -/
def statusToDegree : ImputabilityStatus → ImputabilityDegree
  | .full => .full
  | .diminished => .diminished
  | .nullified => .nullified

/-- Maps `BlindB`'s `ImputabilityDegree` back to `BlindA`'s `ImputabilityStatus`. -/
def degreeToStatus : ImputabilityDegree → ImputabilityStatus
  | .full => .full
  | .diminished => .diminished
  | .nullified => .nullified

/-- Round-trip isomorphism between `ImputabilityStatus` and `ImputabilityDegree`. -/
theorem status_degree_iso (s : ImputabilityStatus) : degreeToStatus (statusToDegree s) = s := by
  cases s <;> rfl

/-! ## Section 1: Cluster `B48` Structural Alignment -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Cluster descriptor for `P3_04_MansFreedom` (`CCC 1730..1748`).
-/
def adjClusterRef_P3_04 : ClusterRef :=
  { clusterId := "P3_04_MansFreedom"
    pillar := 3
    startId := 1730
    endId := 1748
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Ordered slice of all `19` structural nodes (`CCC 1730..1748`) across
`p3Chunk00` (`drop 39`) and `p3Chunk01` (`take 8`).
-/
def adjMansFreedomNodes : List ParagraphNode :=
  p3Chunk00.drop 39 ++ p3Chunk01.take 8

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Alignment theorem verifying `inBriefBlock_48` (`B48`), exact `19`-node range,
primary register counts (`6 R1_ONTOLOGY`, `13 R3_DEONTIC`), all `19`
`secondaryRegisters` lists, and all `13` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B48_aligned :
    adjClusterRef_P3_04.isValid = true ∧
    inBriefBlock_48.blockId = "B48" ∧
    inBriefBlock_48.pillar = 3 ∧
    blockValid inBriefBlock_48 = true ∧
    inBriefBlock_48.isCrossArticle = false ∧
    inBriefBlock_48.bodyIds = List.range' 1730 13 ∧
    inBriefBlock_48.inBriefIds = [1743, 1744, 1745, 1746, 1747, 1748] ∧
    adjMansFreedomNodes.length = 19 ∧
    adjMansFreedomNodes.map (·.cccId) = List.range' 1730 19 ∧
    adjMansFreedomNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 6 ∧
    adjMansFreedomNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 13 ∧
    adjMansFreedomNodes.all nodeValid = true ∧
    adjMansFreedomNodes.map (·.secondaryRegisters) =
      [[.R3_DEONTIC], [.R1_ONTOLOGY], [], [], [], [], [], [], [.R1_ONTOLOGY],
       [.R3_DEONTIC], [], [.R4_PASTORAL], [.R4_PASTORAL], [.R3_DEONTIC],
       [.R1_ONTOLOGY], [], [], [], [.R4_PASTORAL]] ∧
    adjMansFreedomNodes.map (·.marginCrossRefs) =
      [[30], [1721], [1849, 2006, 396], [1803], [1036, 1804], [597], [2568],
       [2263], [2106, 2109], [387, 401], [1887, 2108], [782], [1784, 2002],
       [], [], [], [], [], []] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Unconstrained Canonical Semantic Model (`CanonicalMansFreedomModel`) -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1732 span=0..311 register=R3_DEONTIC
@provenance ccc_id=1733 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1739 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Unconstrained semantic model signature for `P3_04_MansFreedom`.
All shared ontological and moral-law singletons (`creator`, `creature`,
`privatio`, `originalSin`, `grace`, `freedom`, `postFallFreedom`, `cooperation`,
`beatitudeTeleology`, `virtueHabit`, `lawHierarchy`, `justificationOrder`) and
`Person` / `Act` / `toKernelAct` align directly with `Ω₀` by `= rfl`.
All doctrinal constraints reside exclusively in `CanonicalMansFreedomBody` so
Stage 3 counterfeit heresy witnesses are genuinely satisfiable without `Body`.
-/
structure CanonicalMansFreedomModel : Type 1 where
  -- Direct `Ω₀`-compatible Kernel singletons
  creator : CreatorDomain
  creature : CreatureDomain
  privatio : PrivatioBoni
  originalSin : OriginalSinTransmission
  grace : GraceGift
  freedom : HumanFreedom
  postFallFreedom : HumanFreedom
  cooperation : GraceFreeWillCooperation
  beatitudeTeleology : BeatitudeTeleology
  virtueHabit : VirtueHabit
  lawHierarchy : LawHierarchy
  justificationOrder : JustificationOrder
  -- Carriers (`Person`, `Act`, `toKernelAct` bind to `Ω₀` by `rfl`)
  Person : Type
  Act : Type
  toKernelAct : Act → MoralAct
  Effect : Type
  GodEnd : Type
  CivilAuthority : Type
  GracePrompting : Type
  -- Sample witnesses (unconstrained; distinctness enforced in Body)
  samplePersonA : Person
  samplePersonB : Person
  sampleGoodAct : Act
  sampleEvilAct : Act
  sampleEffectA : Effect
  sampleEffectB : Effect
  sampleCivilAuthority : CivilAuthority
  sampleGracePrompting : GracePrompting
  -- Distinct end designations (`1731, 1732, 1744`)
  godBeatitude : GodEnd
  sovereignGood : GodEnd
  ultimateGood : GodEnd
  createdFiniteEnd : GodEnd
  -- Creation and dignity (`1730`)
  isRational : Person → Prop
  hasPersonDignity : Person → Prop
  madeInGodImage : Person → Prop
  leftInOwnCounsel : Person → Prop
  canInitiateAndControl : Person → Act → Prop
  seeksCreatorOfOwnAccord : Person → Prop
  attainsBlessedPerfectionByCleaving : Person → Prop
  isLikeGodByReason : Person → Prop
  hasFreeWill : Person → Prop
  isMasterOverActs : Person → Prop
  -- Definition, teleology, and evaluation (`1731..1734`)
  freedomProfile : Person → HumanFreedom
  freedomRootedInReasonAndWill : Person → Prop
  canActOrNotAct : Person → Act → Prop
  canChooseThisOrThat : Person → Act → Act → Prop
  isDeliberate : Person → Act → Prop
  isVoluntary : Person → Act → Prop
  isProperlyHumanAct : Act → Prop
  properlyBelongsTo : Person → Act → Prop
  actsOnOwnResponsibility : Person → Act → Prop
  isResponsibleFor : Person → Act → Prop
  shapesOwnLife : Person → Prop
  growsInTruthAndGoodness : Person → Prop
  freedomDirectedToward : Person → GodEnd → Prop
  freedomAttainsPerfection : Person → Prop
  boundDefinitivelyTo : Person → GodEnd → Prop
  canChooseGoodOrEvil : Person → Prop
  meritsPraiseOrBlame : Person → Act → Prop
  meritsRewardOrReproach : Person → Act → Prop
  isGoodAct : Act → Prop
  isEvilAct : Act → Prop
  performedBy : Person → Act → Prop
  isTrueFreedom : Person → Prop
  inServiceOfGoodAndJust : Person → Prop
  abusesFreedom : Person → Act → Prop
  leadsToSlaveryOfSin : Person → Prop
  freedomDegree : Person → Nat
  goodActsCount : Person → Nat
  masteryOfWill : Person → Nat
  exercisesMeans : Person → FreedomGrowthMeans → Prop
  -- Imputability, voluntariness, and tolerated effects (`1735..1737`)
  actRecord : Act → FreedomActRecord
  imputabilityOf : Person → Act → ImputabilityDegree
  attenuatorAffects : Person → Act → ImputabilityAttenuator → Prop
  volitionModeOf : Person → Act → VoluntarinessMode
  isImputable : Person → Act → Prop
  isNegligentAboutDuty : Person → Act → Prop
  effectWilledAsEndOrMeans : Person → Act → Effect → Prop
  effectIsBad : Effect → Prop
  effectIsTolerated : Person → Act → Effect → Prop
  effectIsForeseeable : Person → Effect → Prop
  agentCanAvoidEffect : Person → Effect → Prop
  effectIsImputable : Person → Act → Effect → Prop
  toleratedEffectSample : ToleratedEffectRecord
  avoidableBadEffectSample : ToleratedEffectRecord
  -- Interpersonal, social, and civic order (`1738, 1740`)
  exercisedInRelations : Person → Person → Prop
  naturalRightToBeRecognizedFree : Person → Prop
  owesMutualRespect : Person → Person → Prop
  inalienableRightInMatter : Person → FreedomMatterKind → Prop
  respectsCommonGoodAndPublicOrder : CivilAuthority → Person → Prop
  civilAuthorityProtectsRight : CivilAuthority → Person → Prop
  civilContextSample : SocialFreedomContext
  rightToSayOrDoAnything : Person → Prop
  selfSufficientEarthlyIndividualismValid : Prop
  conditionsViolated : FreedomConditionDomain → Prop
  moralLifeInjured : Prop
  temptsStrongAndWeakAgainstCharity : Prop
  deviatesFromMoralLaw : Person → Prop
  suffersDeviationConsequence : Person → DeviationConsequence → Prop
  -- Fall, redemption, and grace (`1739, 1741, 1742`)
  freedomLimitedAndFallible : Person → Prop
  humanityFreelySinned : Prop
  firstAlienationEngendersOthers : Prop
  historyAttestsOppressionFromAbuse : Prop
  christWonSalvationByCross : Prop
  redeemedFromSinBondage : Person → Prop
  christSetFreeForFreedom : Person → Prop
  inCommunionWithFreeingTruth : Person → Prop
  hasHolySpirit : Person → Prop
  hasSpiritualFreedom : Person → Prop
  hasLibertyOfChildrenOfGod : Person → Prop
  liberationGroundActive : Person → LiberationAgentKind → Prop
  graceProfile : Person → GraceDocilityProfile
  accordsWithTrueAndGoodSense : Person → Prop
  graceIsRivalOfFreedom : Person → GracePrompting → Prop
  docilityToGrace : Person → Nat
  innerFreedomDegree : Person → Nat
  spiritEducatesFreeCollaborator : Person → Prop
  liturgicalPrayerGranted : Person → Prop
  -- Toggleable summary/heresy flags (for Stage 3 counterfeit mutant refutation)
  unboundedLicenseAllowedFlag : Bool
  graceRivalsFreedomFlag : Bool
  evilMeansRedeemableFlag : Bool
  individualismValidFlag : Bool

/-! ## Section 3: Canonical Body Laws (`CanonicalMansFreedomBody`, `CCC 1730..1742`) -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1732 span=0..311 register=R3_DEONTIC
@provenance ccc_id=1733 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1739 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Literal doctrinal body laws for `CCC 1730..1742`. Deliberately leaves
`IP-2020 .. IP-2028` outside so every *In Brief* and cross-cluster bridge
assumption stays explicit and auditable.
-/
structure CanonicalMansFreedomBody (M : CanonicalMansFreedomModel) : Prop where
  -- Non-degeneracy and Kernel coherence
  distinctPersons : M.samplePersonA ≠ M.samplePersonB
  distinctActs : M.sampleGoodAct ≠ M.sampleEvilAct
  distinctEffects : M.sampleEffectA ≠ M.sampleEffectB
  distinctBeatitudeFromFinite : M.godBeatitude ≠ M.createdFiniteEnd
  freedomHasReasonAndWill : M.freedom.hasReasonAndWill = true
  freedomAuthentic : M.freedom.isAuthenticExercise = true
  postFallRetainsReasonAndWill : M.postFallFreedom.hasReasonAndWill = true
  graceIsSanctifying : M.grace.sanctifyingGrace = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  virtueCanonical : M.virtueHabit.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  justificationCanonical : M.justificationOrder.isCanonical = true
  noEvilAuthor : M.privatio.godIsAuthorOfMoralEvil = false
  -- Toggleable anti-heresy invariants
  noUnboundedLicenseFlag : M.unboundedLicenseAllowedFlag = false
  noGraceRivalryFlag : M.graceRivalsFreedomFlag = false
  noEvilMeansRedeemableFlag : M.evilMeansRedeemableFlag = false
  noIndividualismFlag : M.individualismValidFlag = false
  -- `CCC 1730`: Rational creation, dignity, own counsel, mastery
  /-- @provenance ccc_id=1730 span=0..124 register=R1_ONTOLOGY -/
  rationalCreatedWithDignity :
    ∀ p : M.Person, M.isRational p → M.hasPersonDignity p ∧ ∃ a : M.Act, M.canInitiateAndControl p a
  /-- @provenance ccc_id=1730 span=124..317 register=R1_ONTOLOGY -/
  godWilledOwnCounsel :
    ∀ p : M.Person, M.isRational p →
      M.leftInOwnCounsel p ∧ M.seeksCreatorOfOwnAccord p ∧ M.attainsBlessedPerfectionByCleaving p
  /-- @provenance ccc_id=1730 span=317..412 register=R1_ONTOLOGY -/
  rationalLikeGodFreeMaster :
    ∀ p : M.Person, M.isRational p → M.isLikeGodByReason p ∧ M.hasFreeWill p ∧ M.isMasterOverActs p
  -- `CCC 1731`: Definition, self-shaping, beatific teleology
  /-- @provenance ccc_id=1731 span=0..153 register=R3_DEONTIC -/
  freedomPowerFromReasonAndWill :
    ∀ p : M.Person, M.hasFreeWill p →
      M.freedomRootedInReasonAndWill p ∧
      (∃ a b : M.Act, M.canActOrNotAct p a ∧ M.canChooseThisOrThat p a b ∧
        M.isDeliberate p a ∧ M.isResponsibleFor p a) ∧
      (∀ a : M.Act, M.isDeliberate p a → M.actsOnOwnResponsibility p a)
  /-- @provenance ccc_id=1731 span=153..335 register=R3_DEONTIC -/
  freedomShapesGrowsAndPerfectedInBeatitude :
    ∀ p : M.Person, M.hasFreeWill p →
      M.shapesOwnLife p ∧ M.growsInTruthAndGoodness p ∧
      (M.freedomDirectedToward p M.godBeatitude → M.freedomAttainsPerfection p)
  -- `CCC 1732`: Pre-definitive choice, properly human acts, appraisal
  /-- @provenance ccc_id=1732 span=0..186 register=R3_DEONTIC -/
  preDefinitiveBindingAllowsChoice :
    ∀ p : M.Person, M.hasFreeWill p → ¬ M.boundDefinitivelyTo p M.ultimateGood → M.canChooseGoodOrEvil p
  /-- @provenance ccc_id=1732 span=186..311 register=R3_DEONTIC -/
  freedomMarksProperlyHumanActsAndEvaluation :
    ∀ (p : M.Person) (a : M.Act),
      M.hasFreeWill p → M.isDeliberate p a →
        M.isProperlyHumanAct a ∧ M.meritsPraiseOrBlame p a ∧ M.meritsRewardOrReproach p a
  -- `CCC 1733`: Moral growth vs. slavery of sin
  /-- @provenance ccc_id=1733 span=0..115 register=R3_DEONTIC -/
  moreGoodIncreasesFreedom :
    ∀ p1 p2 : M.Person, M.goodActsCount p1 < M.goodActsCount p2 → M.freedomDegree p1 < M.freedomDegree p2
  /-- @provenance ccc_id=1733 span=46..115 register=R3_DEONTIC -/
  trueFreedomRequiresGoodAndJust :
    ∀ p : M.Person, M.isTrueFreedom p → M.inServiceOfGoodAndJust p
  /-- @provenance ccc_id=1733 span=115..219 register=R3_DEONTIC -/
  evilChoiceIsAbuseLeadingToSlavery :
    ∀ (p : M.Person) (a : M.Act),
      M.performedBy p a → M.isEvilAct a → M.abusesFreedom p a ∧ M.leadsToSlaveryOfSin p
  -- `CCC 1734`: Voluntariness and mastery growth
  /-- @provenance ccc_id=1734 span=0..82 register=R3_DEONTIC -/
  responsibleWhenVoluntary :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isVoluntary p a → M.isResponsibleFor p a
  /-- @provenance ccc_id=1734 span=82..183 register=R3_DEONTIC -/
  growthMeansIncreaseMastery :
    ∀ (p1 p2 : M.Person) (m : FreedomGrowthMeans),
      ¬ M.exercisesMeans p1 m → M.exercisesMeans p2 m → M.masteryOfWill p1 < M.masteryOfWill p2
  -- `CCC 1735`: Attenuators diminish or nullify imputability
  /-- @provenance ccc_id=1735 span=0..197 register=R3_DEONTIC -/
  imputabilityFactorsDiminishOrNullify :
    ∀ (p : M.Person) (a : M.Act) (f : ImputabilityAttenuator),
      M.attenuatorAffects p a f →
        (M.imputabilityOf p a = .diminished ∨ M.imputabilityOf p a = .nullified) ∧
        (M.imputabilityOf p a).isReduced = true
  /-- @provenance ccc_id=1735 span=0..197 register=R3_DEONTIC -/
  witnessDiminishableAndNullifiable :
    (∃ (p : M.Person) (a : M.Act),
      M.attenuatorAffects p a .ignorance ∧ M.imputabilityOf p a = .diminished) ∧
    (∃ (p : M.Person) (a : M.Act),
      M.attenuatorAffects p a .duress ∧ M.imputabilityOf p a = .nullified)
  -- `CCC 1736`: Direct willing and negligent indirect voluntariness
  /-- @provenance ccc_id=1736 span=0..294 register=R3_DEONTIC -/
  directlyWilledActIsImputable :
    ∀ (p : M.Person) (a : M.Act), M.volitionModeOf p a = .directlyWilled → M.isImputable p a
  /-- @provenance ccc_id=1736 span=294..486 register=R3_DEONTIC -/
  negligenceMakesIndirectlyVoluntary :
    ∀ (p : M.Person) (a : M.Act),
      M.isNegligentAboutDuty p a →
        M.volitionModeOf p a = .indirectlyVoluntaryNegligence ∧ M.isVoluntary p a ∧ M.isImputable p a
  -- `CCC 1737`: Reconciled tolerated-effect rule (foreseeable ∧ avoidable biconditional)
  /-- @provenance ccc_id=1737 span=0..112 register=R3_DEONTIC -/
  toleratedEffectWithoutWillingPossible :
    ∃ (p : M.Person) (a : M.Act) (e : M.Effect),
      M.effectIsTolerated p a e ∧ ¬ M.effectWilledAsEndOrMeans p a e
  /-- @provenance ccc_id=1737 span=112..452 register=R3_DEONTIC -/
  unwilledBadEffectImputableIffForeseeableAndAvoidable :
    ∀ (p : M.Person) (a : M.Act) (e : M.Effect),
      M.effectIsBad e → ¬ M.effectWilledAsEndOrMeans p a e →
        (M.effectIsImputable p a e ↔ M.effectIsForeseeable p e ∧ M.agentCanAvoidEffect p e)
  /-- @provenance ccc_id=1737 span=112..452 register=R3_DEONTIC -/
  toleratedAndAvoidableRecordSeparation :
    M.toleratedEffectSample.isImputable = false ∧
    M.avoidableBadEffectSample.isImputable = true
  -- `CCC 1738`: Relational freedom, dignity right, and civil order
  /-- @provenance ccc_id=1738 span=0..171 register=R3_DEONTIC -/
  freedomExercisedRelationallyWithNaturalRight :
    ∀ p q : M.Person, p ≠ q → M.madeInGodImage p → M.madeInGodImage q →
      M.exercisedInRelations p q ∧ M.naturalRightToBeRecognizedFree p
  /-- @provenance ccc_id=1738 span=171..218 register=R3_DEONTIC -/
  mutualDutyOfRespectHolds :
    ∀ p1 p2 : M.Person, M.madeInGodImage p1 → M.madeInGodImage p2 → M.owesMutualRespect p1 p2
  /-- @provenance ccc_id=1738 span=218..361 register=R3_DEONTIC -/
  inalienableMoralAndReligiousFreedomRight :
    ∀ p : M.Person, M.madeInGodImage p → M.hasPersonDignity p ∧
      M.inalienableRightInMatter p .moralMatter ∧ M.inalienableRightInMatter p .religiousMatter
  /-- @provenance ccc_id=1738 span=361..489 register=R3_DEONTIC -/
  civilAuthorityProtectsFreedomWithinOrder :
    ∀ (c : M.CivilAuthority) (p : M.Person),
      M.madeInGodImage p → M.respectsCommonGoodAndPublicOrder c p → M.civilAuthorityProtectsRight c p
  -- `CCC 1739`: Fallibility, primal sin, and alienation
  /-- @provenance ccc_id=1739 span=0..97 register=R1_ONTOLOGY -/
  freedomIsLimitedAndFallible : ∀ p : M.Person, M.freedomLimitedAndFallible p
  /-- @provenance ccc_id=1739 span=97..364 register=R1_ONTOLOGY -/
  primalSinEngendersSlaveryAndAlienation :
    M.humanityFreelySinned ∧ M.firstAlienationEngendersOthers ∧ M.historyAttestsOppressionFromAbuse
  -- `CCC 1740`: Limits against license, individualism, violated conditions, and deviation harm
  /-- @provenance ccc_id=1740 span=0..94 register=R3_DEONTIC -/
  freedomNotRightToSayOrDoAll : ∀ p : M.Person, ¬ M.rightToSayOrDoAnything p
  /-- @provenance ccc_id=1740 span=94..274 register=R3_DEONTIC -/
  selfSufficientIndividualismFalse : ¬ M.selfSufficientEarthlyIndividualismValid
  /-- @provenance ccc_id=1740 span=274..587 register=R3_DEONTIC -/
  violatedConditionsInjureMoralLife :
    (∃ d : FreedomConditionDomain, M.conditionsViolated d) →
      M.moralLifeInjured ∧ M.temptsStrongAndWeakAgainstCharity
  /-- @provenance ccc_id=1740 span=587..764 register=R3_DEONTIC -/
  deviationFromMoralLawFourfoldHarm :
    ∀ (p : M.Person) (c : DeviationConsequence),
      M.deviatesFromMoralLaw p → M.suffersDeviationConsequence p c
  -- `CCC 1741`: Redemption, truth, Spirit, and filial liberty
  /-- @provenance ccc_id=1741 span=0..187 register=R1_ONTOLOGY -/
  christCrossWinsSalvationAndFreedom :
    ∀ p : M.Person, M.christWonSalvationByCross ∧ M.redeemedFromSinBondage p ∧ M.christSetFreeForFreedom p
  /-- @provenance ccc_id=1741 span=187..419 register=R1_ONTOLOGY -/
  truthSpiritAndFilialLiberty :
    ∀ p : M.Person,
      M.inCommunionWithFreeingTruth p ∧ M.hasHolySpirit p ∧
      M.hasSpiritualFreedom p ∧ M.hasLibertyOfChildrenOfGod p ∧
      (∀ k : LiberationAgentKind, M.liberationGroundActive p k)
  -- `CCC 1742`: Grace non-rivalry, docility, and Spirit education
  /-- @provenance ccc_id=1742 span=0..167 register=R1_ONTOLOGY -/
  graceNotRivalWhenAccordant :
    ∀ (p : M.Person) (g : M.GracePrompting),
      M.accordsWithTrueAndGoodSense p → ¬ M.graceIsRivalOfFreedom p g
  /-- @provenance ccc_id=1742 span=167..413 register=R1_ONTOLOGY -/
  docilityToGraceGrowsInnerFreedom :
    ∀ p1 p2 : M.Person, M.docilityToGrace p1 < M.docilityToGrace p2 →
      M.innerFreedomDegree p1 < M.innerFreedomDegree p2
  /-- @provenance ccc_id=1742 span=413..771 register=R1_ONTOLOGY -/
  spiritEducatesFreeCollaborators :
    ∀ p : M.Person, M.hasHolySpirit p →
      M.spiritEducatesFreeCollaborator p ∧ M.liturgicalPrayerGranted p

/-! ## Section 4: Frozen *In Brief* `B48` Predicates (`CCC 1743..1748`) -/

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
Frozen *In Brief* `CCC 1743`: rational creatures are left to their own counsel
to seek the Creator freely and attain blessed perfection by cleaving to God.
-/
structure InBrief1743 (M : CanonicalMansFreedomModel) : Prop where
  entrustedToOwnCounselForCreator :
    ∀ p : M.Person, M.isRational p →
      M.leftInOwnCounsel p ∧ M.seeksCreatorOfOwnAccord p ∧ M.attainsBlessedPerfectionByCleaving p

/--
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
Frozen *In Brief* `CCC 1744`: freedom enables deliberate self-owned acts and
attains perfection when oriented toward God as the sovereign Good.
-/
structure InBrief1744 (M : CanonicalMansFreedomModel) : Prop where
  powerForDeliberateOwnActs :
    ∀ p : M.Person, M.hasFreeWill p →
      (∃ a : M.Act, M.canActOrNotAct p a ∧ M.isDeliberate p a) ∧
      (∀ a : M.Act, M.isDeliberate p a → M.properlyBelongsTo p a)
  perfectedTowardSovereignGood :
    ∀ p : M.Person, M.hasFreeWill p →
      M.freedomDirectedToward p M.sovereignGood → M.freedomAttainsPerfection p

/--
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
Frozen *In Brief* `CCC 1745`: freedom marks properly human acts, grounds
responsibility for voluntary acts, and assigns deliberate acts as the agent's own.
-/
structure InBrief1745 (M : CanonicalMansFreedomModel) : Prop where
  characterizesProperlyHumanActs :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.isProperlyHumanAct a
  responsibleForVoluntaryActs :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isVoluntary p a → M.isResponsibleFor p a
  deliberateActsProperlyBelongToAgent :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.properlyBelongsTo p a

/--
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Frozen *In Brief* `CCC 1746`: ignorance, duress, fear, and psychological or social
factors can reduce or eliminate imputability and responsibility.
-/
structure InBrief1746 (M : CanonicalMansFreedomModel) : Prop where
  subsetFactorsDiminishOrNullify :
    ∀ (p : M.Person) (a : M.Act) (f : ImputabilityAttenuator),
      (f = .ignorance ∨ f = .duress ∨ f = .fear ∨
       f = .psychologicalFactor ∨ f = .socialFactor) →
      M.attenuatorAffects p a f →
        M.imputabilityOf p a = .diminished ∨ M.imputabilityOf p a = .nullified

/--
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
Frozen *In Brief* `CCC 1747`: moral and religious liberty is an inalienable
requirement of dignity, yet implies no unrestricted license for any speech or act.
-/
structure InBrief1747 (M : CanonicalMansFreedomModel) : Prop where
  inalienableReligiousAndMoralRight :
    ∀ p : M.Person, M.madeInGodImage p →
      M.hasPersonDignity p ∧
      M.inalienableRightInMatter p .religiousMatter ∧
      M.inalienableRightInMatter p .moralMatter
  doesNotEntailUnrestrictedLicense :
    ∀ p : M.Person, ¬ M.rightToSayOrDoAnything p

/--
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Frozen *In Brief* `CCC 1748`: Pauline proclamation of Christ's liberation.
-/
structure InBrief1748 (M : CanonicalMansFreedomModel) : Prop where
  christSetsFreeForFreedom :
    ∀ p : M.Person, M.christSetFreeForFreedom p

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Bundled *In Brief* predicate record for `CCC 1743..1748` (`B48`).
-/
structure MansFreedomInBriefPredicates (M : CanonicalMansFreedomModel) : Prop where
  ib1743 : InBrief1743 M
  ib1744 : InBrief1744 M
  ib1745 : InBrief1745 M
  ib1746 : InBrief1746 M
  ib1747 : InBrief1747 M
  ib1748 : InBrief1748 M

/-! ## Section 5: Direct and IP-Parameterized *In Brief* Entailments -/

/--
@provenance ccc_id=1730 span=124..317 register=R1_ONTOLOGY
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief1743` from `CCC 1730`.
-/
theorem body_entails_inBrief1743 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M) : InBrief1743 M :=
  { entrustedToOwnCounselForCreator := hB.godWilledOwnCounsel }

/--
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
IP-parameterized entailment of `InBrief1744` consuming `IP-2020` and `IP-2021`.
-/
theorem body_entails_inBrief1744 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2020 : IP2020_BeatitudeIsSovereignGoodBridge M.GodEnd M.godBeatitude M.sovereignGood M.ultimateGood)
    (hIP2021 : IP2021_ResponsibilityImpliesOwnershipBridge M.Person M.Act M.actsOnOwnResponsibility M.properlyBelongsTo) :
    InBrief1744 M := by
  refine ⟨?_, ?_⟩
  · intro p hw
    have hp := hB.freedomPowerFromReasonAndWill p hw
    rcases hp.2.1 with ⟨a, _, hcan, _, hdel, _⟩
    exact ⟨⟨a, hcan, hdel⟩, fun x hx => hIP2021.responsibilityImpliesBelonging p x (hp.2.2 x hx)⟩
  · intro p hw hdir
    rw [← hIP2020.beatitudeEqSovereignGood] at hdir
    exact (hB.freedomShapesGrowsAndPerfectedInBeatitude p hw).2.2 hdir

/--
@provenance ccc_id=1730 span=317..412 register=R1_ONTOLOGY
@provenance ccc_id=1732 span=186..311 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..82 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
IP-parameterized entailment of `InBrief1745` consuming `IP-2022`.
-/
theorem body_entails_inBrief1745 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2022 : IP2022_DeliberateActsVoluntaryBelongingBridge
      M.Person M.Act M.hasFreeWill M.isDeliberate M.isVoluntary M.properlyBelongsTo) :
    InBrief1745 M :=
  { characterizesProperlyHumanActs := fun p a hw hdel =>
      (hB.freedomMarksProperlyHumanActsAndEvaluation p a hw hdel).1
    responsibleForVoluntaryActs := hB.responsibleWhenVoluntary
    deliberateActsProperlyBelongToAgent := hIP2022.deliberateProperlyBelongs }

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Direct zero-bridge entailment of `InBrief1746` from `CCC 1735`.
-/
theorem body_entails_inBrief1746 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M) : InBrief1746 M :=
  { subsetFactorsDiminishOrNullify :=
      fun p a f _ haff => (hB.imputabilityFactorsDiminishOrNullify p a f haff).1 }

/--
@provenance ccc_id=1738 span=218..361 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
Direct zero-bridge entailment of `InBrief1747` from `CCC 1738` and `1740`.
-/
theorem body_entails_inBrief1747 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M) : InBrief1747 M :=
  { inalienableReligiousAndMoralRight := fun p himg =>
      let h := hB.inalienableMoralAndReligiousFreedomRight p himg
      ⟨h.1, h.2.2, h.2.1⟩
    doesNotEntailUnrestrictedLicense := hB.freedomNotRightToSayOrDoAll }

/--
@provenance ccc_id=1741 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief1748` from `CCC 1741`.
-/
theorem body_entails_inBrief1748 {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M) : InBrief1748 M :=
  { christSetsFreeForFreedom := fun p => (hB.christCrossWinsSalvationAndFreedom p).2.2 }

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Master *In Brief* `B48` bundle entailment explicitly parameterized by
`IP-2020`, `IP-2021`, and `IP-2022`.
-/
theorem body_entails_mansFreedom_inBrief {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2020 : IP2020_BeatitudeIsSovereignGoodBridge M.GodEnd M.godBeatitude M.sovereignGood M.ultimateGood)
    (hIP2021 : IP2021_ResponsibilityImpliesOwnershipBridge M.Person M.Act M.actsOnOwnResponsibility M.properlyBelongsTo)
    (hIP2022 : IP2022_DeliberateActsVoluntaryBelongingBridge
      M.Person M.Act M.hasFreeWill M.isDeliberate M.isVoluntary M.properlyBelongsTo) :
    MansFreedomInBriefPredicates M :=
  { ib1743 := body_entails_inBrief1743 hB
    ib1744 := body_entails_inBrief1744 hB hIP2020 hIP2021
    ib1745 := body_entails_inBrief1745 hB hIP2022
    ib1746 := body_entails_inBrief1746 hB
    ib1747 := body_entails_inBrief1747 hB
    ib1748 := body_entails_inBrief1748 hB }

/-! ## Section 6: Derived Coherence & Cross-Cluster IP Theorems (`IP-2023 .. IP-2028`) -/

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Contrapositive rule from reconciled `CCC 1737`: an unwilled bad effect that is
either unforeseeable or unavoidable is never imputable.
-/
theorem unforeseeable_or_unavoidable_bad_effect_not_imputable {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {p : M.Person} {a : M.Act} {e : M.Effect}
    (hbad : M.effectIsBad e)
    (hunwilled : ¬ M.effectWilledAsEndOrMeans p a e)
    (hcond : ¬ M.effectIsForeseeable p e ∨ ¬ M.agentCanAvoidEffect p e) :
    ¬ M.effectIsImputable p a e := by
  intro himp
  have hfa := (hB.unwilledBadEffectImputableIffForeseeableAndAvoidable p a e hbad hunwilled).mp himp
  rcases hcond with h1 | h2
  · exact h1 hfa.1
  · exact h2 hfa.2

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Negligence/foreseeability converse from reconciled `CCC 1737`: an unwilled bad
effect that IS both foreseeable and avoidable remains imputable to the agent.
-/
theorem foreseeable_avoidable_unwilled_bad_effect_is_imputable {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {p : M.Person} {a : M.Act} {e : M.Effect}
    (hbad : M.effectIsBad e)
    (hunwilled : ¬ M.effectWilledAsEndOrMeans p a e)
    (hfore : M.effectIsForeseeable p e)
    (havoid : M.agentCanAvoidEffect p e) :
    M.effectIsImputable p a e :=
  (hB.unwilledBadEffectImputableIffForeseeableAndAvoidable p a e hbad hunwilled).mpr ⟨hfore, havoid⟩

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Cross-cluster double-effect admissibility theorem consuming `IP-2023` (`1737 -> 2263`).
-/
theorem double_effect_admissible_blocks_bad_effect_imputability {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2023 : IP2023_FreedomDoubleEffectBridge
      M.Person M.Act M.Effect M.effectIsBad M.effectWilledAsEndOrMeans
      M.effectIsForeseeable M.agentCanAvoidEffect)
    {p : M.Person} {a : M.Act} {e : M.Effect} {d : DoubleEffectBoundary}
    (hadm : d.isAdmissible = true) (hbad : M.effectIsBad e) :
    ¬ M.effectIsImputable p a e := by
  have h := hIP2023.admissibleDoubleEffectUnwilledAndUnavoidable p a e d hadm hbad
  exact unforeseeable_or_unavoidable_bad_effect_not_imputable hB hbad h.1 h.2

/--
@provenance ccc_id=1733 span=46..219 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
Choosing evil abuses freedom, induces servitude to sin, and confers no unrestricted license.
-/
theorem evil_choice_is_abuse_and_bondage_not_license {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {p : M.Person} {a : M.Act}
    (hperf : M.performedBy p a) (hevil : M.isEvilAct a) :
    M.abusesFreedom p a ∧ M.leadsToSlaveryOfSin p ∧ ¬ M.rightToSayOrDoAnything p := by
  have h := hB.evilChoiceIsAbuseLeadingToSlavery p a hperf hevil
  exact ⟨h.1, h.2, hB.freedomNotRightToSayOrDoAll p⟩

/--
@provenance ccc_id=1738 span=218..489 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
Moral and religious freedom rights are protected within public order without conferring license.
-/
theorem freedom_right_protected_within_order_without_license {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {c : M.CivilAuthority} {p : M.Person}
    (himg : M.madeInGodImage p)
    (hord : M.respectsCommonGoodAndPublicOrder c p) :
    M.inalienableRightInMatter p .moralMatter ∧
    M.inalienableRightInMatter p .religiousMatter ∧
    M.civilAuthorityProtectsRight c p ∧
    ¬ M.rightToSayOrDoAnything p := by
  have hr := hB.inalienableMoralAndReligiousFreedomRight p himg
  exact ⟨hr.2.1, hr.2.2,
    hB.civilAuthorityProtectsFreedomWithinOrder c p himg hord,
    hB.freedomNotRightToSayOrDoAll p⟩

/--
@provenance ccc_id=1740 span=587..764 register=R3_DEONTIC
Deviation from the moral law entails all four harms enumerated in `CCC 1740`.
-/
theorem moral_law_deviation_implies_all_four_consequences {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {p : M.Person} (hdev : M.deviatesFromMoralLaw p) :
    M.suffersDeviationConsequence p .violatesOwnFreedom ∧
    M.suffersDeviationConsequence p .imprisonedWithinSelf ∧
    M.suffersDeviationConsequence p .disruptsNeighborlyFellowship ∧
    M.suffersDeviationConsequence p .rebelsAgainstDivineTruth :=
  ⟨hB.deviationFromMoralLawFourfoldHarm p .violatesOwnFreedom hdev,
   hB.deviationFromMoralLawFourfoldHarm p .imprisonedWithinSelf hdev,
   hB.deviationFromMoralLawFourfoldHarm p .disruptsNeighborlyFellowship hdev,
   hB.deviationFromMoralLawFourfoldHarm p .rebelsAgainstDivineTruth hdev⟩

/--
@provenance ccc_id=1741 span=187..419 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Non-rivalry of grace, growth in inner freedom through docility, and Spirit education.
-/
theorem grace_non_rival_and_spirit_educates {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    {p1 p2 : M.Person} {g : M.GracePrompting}
    (hacc : M.accordsWithTrueAndGoodSense p1)
    (hdoc : M.docilityToGrace p1 < M.docilityToGrace p2) :
    ¬ M.graceIsRivalOfFreedom p1 g ∧
    M.innerFreedomDegree p1 < M.innerFreedomDegree p2 ∧
    M.spiritEducatesFreeCollaborator p1 ∧
    M.liturgicalPrayerGranted p1 := by
  have hsp : M.hasHolySpirit p1 := (hB.truthSpiritAndFilialLiberty p1).2.1
  have hedu := hB.spiritEducatesFreeCollaborators p1 hsp
  exact ⟨hB.graceNotRivalWhenAccordant p1 g hacc,
    hB.docilityToGraceGrowsInnerFreedom p1 p2 hdoc,
    hedu.1, hedu.2⟩

/--
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Cross-cluster justification and non-rivalry theorem consuming `IP-2024` (`1742 -> 2002`).
-/
theorem canonical_justification_yields_non_rival_freedom_and_merit {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2024 : IP2024_FreedomGraceCooperationBridge M.Person M.accordsWithTrueAndGoodSense M.hasHolySpirit)
    {p : M.Person} {g : M.GracePrompting} :
    ¬ M.graceIsRivalOfFreedom p g ∧
    M.spiritEducatesFreeCollaborator p ∧
    M.justificationOrder.cooperation.precedingDivineInitiative = true ∧
    M.justificationOrder.cooperation.freedom.freeConsent = true := by
  have hacc := hIP2024.canonicalJustificationYieldsAccord p M.justificationOrder hB.justificationCanonical
  have hmerit := merit_requires_preceding_grace_and_free_consent M.justificationOrder hB.justificationCanonical
  exact ⟨hB.graceNotRivalWhenAccordant p g hacc.1,
    (hB.spiritEducatesFreeCollaborators p hacc.2).1,
    hmerit.1, hmerit.2.2⟩

/--
@provenance ccc_id=1734 span=82..183 register=R3_DEONTIC
Cross-cluster virtue-progress theorem consuming `IP-2025` (`1734 -> 1804`).
-/
theorem virtue_progress_keeps_origin_distinction {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2025 : IP2025_FreedomVirtueHabitBridge M.Person (fun p => M.exercisesMeans p .virtueProgress))
    (p : M.Person) :
    M.exercisesMeans p .virtueProgress ∧
    M.virtueHabit.originOf M.virtueHabit.cardinalExemplar ≠
      M.virtueHabit.originOf M.virtueHabit.theologicalExemplar :=
  ⟨hIP2025.canonicalVirtueSupportsProgress p M.virtueHabit hB.virtueCanonical,
   (virtue_cardinal_vs_theological_distinct M.virtueHabit).2⟩

/--
@provenance ccc_id=1740 span=94..274 register=R3_DEONTIC
Cross-cluster law-hierarchy theorem consuming `IP-2026` (`1740 -> 1887`).
-/
theorem law_hierarchy_rejects_self_sufficient_individualism {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hIP2026 : IP2026_FreedomLawHierarchyBridge M.selfSufficientEarthlyIndividualismValid) :
    ¬ M.selfSufficientEarthlyIndividualismValid ∧
    M.lawHierarchy.eternalLaw ≠ M.lawHierarchy.naturalLaw ∧
    M.lawHierarchy.naturalLaw ≠ M.lawHierarchy.oldLaw ∧
    M.lawHierarchy.oldLaw ≠ M.lawHierarchy.newLaw :=
  let hdist := lawHierarchy_distinct_levels M.lawHierarchy
  ⟨hIP2026.canonicalLawRejectsIndividualism M.lawHierarchy hB.lawHierarchyCanonical,
   hdist.1, hdist.2.1, hdist.2.2.1⟩

/--
@provenance ccc_id=1739 span=97..364 register=R1_ONTOLOGY
Cross-pillar original-sin coherence theorem consuming `IP-2027` (`1739 -> 387, 401`).
-/
theorem freedom_original_sin_coherence {M : CanonicalMansFreedomModel}
    (hc : M.originalSin.sinMode = .contractedOriginalState)
    (hIP2027 : IP2027_FreedomOriginalSinBridge M.humanityFreelySinned M.firstAlienationEngendersOthers) :
    M.humanityFreelySinned ∧ M.firstAlienationEngendersOthers :=
  hIP2027.transmissionMatchesPrimalFall M.originalSin hc

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Cross-cluster imputability theorem consuming `IP-2028` (`1735 -> 1754, 1793`).
-/
theorem freedom_imputability_kernel_coherence {M : CanonicalMansFreedomModel}
    (hIP2028 : IP2028_FreedomImputabilityKernelBridge
      M.Person M.Act M.toKernelAct (fun p a => M.imputabilityOf p a = .nullified))
    {p : M.Person} {a : M.Act}
    (hni : (M.toKernelAct a).evaluateSubjectiveCulpability = .nonImputable) :
    M.imputabilityOf p a = .nullified :=
  hIP2028.nonImputableKernelActNullifies p a hni

/-! ## Section 7: `BlindA` / `BlindB` Structural Projection -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Projects a canonical adjudicated model into `BlindB`'s `MansFreedomSystem` signature.
-/
def canonicalToBlindBSystem (M : CanonicalMansFreedomModel) :
    FormalCCC.BlindB.Pillar3.MansFreedom.MansFreedomSystem where
  Agent := M.Person
  Act := M.Act
  End := M.GodEnd
  creator := M.creator
  creatureProfile := M.creature
  godUltimateEnd := M.godBeatitude
  createdFiniteEnd := M.createdFiniteEnd
  ultimateEndKindOf := fun _ => M.beatitudeTeleology.ultimateEndKind
  createdRational := M.isRational
  hasPersonDignity := M.hasPersonDignity
  canInitiateAndControl := fun p => ∃ a : M.Act, M.canInitiateAndControl p a
  leftInOwnCounsel := M.leftInOwnCounsel
  seeksCreatorOfOwnAccord := M.seeksCreatorOfOwnAccord
  freelyAttainsBlessedPerfection := M.attainsBlessedPerfectionByCleaving
  resemblesGodByReason := M.isLikeGodByReason
  createdWithFreeWill := M.hasFreeWill
  isMasterOverActs := M.isMasterOverActs
  freedomProfile := M.freedomProfile
  powerToActOrNotAct := fun p => ∃ a : M.Act, M.canActOrNotAct p a
  powerToChooseAlternatives := fun p => ∃ a b : M.Act, M.canChooseThisOrThat p a b
  performsDeliberateAct := M.isDeliberate
  actsOnOwnResponsibility := M.actsOnOwnResponsibility
  shapesOwnLife := M.shapesOwnLife
  growthInTruthAndGood := M.growsInTruthAndGoodness
  directedToward := M.freedomDirectedToward
  attainsPerfection := M.freedomAttainsPerfection
  definitivelyBoundToGod := fun p => M.boundDefinitivelyTo p M.ultimateGood
  canChooseGoodOrEvil := M.canChooseGoodOrEvil
  canGrowOrFailAndSin := M.canChooseGoodOrEvil
  properlyHumanAct := M.isProperlyHumanAct
  actAuthor := M.performedBy
  actBelongsToAgent := M.properlyBelongsTo
  basisForPraiseOrBlame := fun a => ∃ p : M.Person, M.meritsPraiseOrBlame p a
  basisForMeritOrReproach := fun a => ∃ p : M.Person, M.meritsRewardOrReproach p a
  doesGood := fun p a => M.performedBy p a ∧ M.isGoodAct a
  becomesFreer := fun p n => M.freedomDegree p ≥ n
  isTrueFreedom := fun p _ => M.isTrueFreedom p
  servesGoodAndJust := fun a => ∃ p : M.Person, M.performedBy p a ∧ M.inServiceOfGoodAndJust p
  choosesEvilDisobedience := fun p a => M.performedBy p a ∧ M.isEvilAct a
  abusesFreedom := M.abusesFreedom
  slaveryOfSin := M.leadsToSlaveryOfSin
  isResponsibleFor := M.isResponsibleFor
  voluntaryDegree := fun _ a =>
    match (M.actRecord a).voluntariness with
    | .directlyWilled => 2
    | .indirectlyVoluntaryNegligence => 1
    | .toleratedUnwilled => 0
    | .involuntary => 0
  masteryOfWill := M.masteryOfWill
  virtueKnowledgeAscesisProgress := fun p d => M.masteryOfWill p ≥ d
  actRecord := M.actRecord
  imputableTo := M.isImputable
  imputabilityLevel := M.imputabilityOf
  effectToleratedWithoutWilling := fun _ e => e.willedAsEnd = false ∧ e.willedAsMeans = false
  badEffectImputableTo := fun _ e => e.isImputable = true
  exercisedInRelationships := M.exercisedInRelations
  createdInImageOfGod := M.madeInGodImage
  hasNaturalRightToRecognition := M.naturalRightToBeRecognizedFree
  owesDutyOfRespect := M.owesMutualRespect
  moralOrReligiousMatter := fun a => ∃ p : M.Person, M.inalienableRightInMatter p .moralMatter ∧ M.performedBy p a
  hasInalienableRightToExercise := fun p =>
    M.inalienableRightInMatter p .moralMatter ∧ M.inalienableRightInMatter p .religiousMatter
  civilAuthorityRecognizes := fun p _ =>
    ∃ c : M.CivilAuthority, M.civilAuthorityProtectsRight c p
  rightToSayOrDoAnything := M.rightToSayOrDoAnything
  falseSelfSufficientIndividualism := fun _ => M.selfSufficientEarthlyIndividualismValid
  justConditionsViolated := fun ctx => ctx.justSocioEconomicConditions = false
  injuresMoralLife := fun _ => M.moralLifeInjured
  temptsStrongAndWeakAgainstCharity := fun _ => M.temptsStrongAndWeakAgainstCharity
  deviatesFromMoralLaw := fun p _ => M.deviatesFromMoralLaw p
  violatesOwnFreedom := fun p => M.suffersDeviationConsequence p .violatesOwnFreedom
  imprisonedInSelf := fun p => M.suffersDeviationConsequence p .imprisonedWithinSelf
  disruptsFellowship := fun p => M.suffersDeviationConsequence p .disruptsNeighborlyFellowship
  rebelsAgainstDivineTruth := fun p => M.suffersDeviationConsequence p .rebelsAgainstDivineTruth
  freedomLimitedAndFallible := M.freedomLimitedAndFallible
  failedAndFreelySinned := fun _ => M.humanityFreelySinned
  refusedGodsLovePlan := fun _ => M.humanityFreelySinned
  deceivedSelf := fun _ => M.humanityFreelySinned
  multipleAlienationsFollow := fun _ => M.firstAlienationEngendersOthers
  historyAttestsOppressionFromAbuse := M.historyAttestsOppressionFromAbuse
  christWonSalvationFor := fun _ => M.christWonSalvationByCross
  redeemedFromSinBondage := M.redeemedFromSinBondage
  christSetFreeForFreedom := M.christSetFreeForFreedom
  communionWithLiberatingTruth := M.inCommunionWithFreeingTruth
  givenHolySpirit := M.hasHolySpirit
  freedomWhereSpiritIs := M.hasSpiritualFreedom
  libertyOfChildrenOfGod := M.hasLibertyOfChildrenOfGod
  graceProfile := M.graceProfile
  graceRivalsFreedom := fun p => ∃ g : M.GracePrompting, M.graceIsRivalOfFreedom p g
  accordsWithTrueAndGood := M.accordsWithTrueAndGoodSense
  growthInConfidenceAndInnerFreedom := fun p n => M.innerFreedomDegree p ≥ n
  educatesFreeCollaborator := M.spiritEducatesFreeCollaborator
  liturgicalPrayerGranted := M.liturgicalPrayerGranted

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Confirms direct alignment between `CanonicalMansFreedomBody` and `BlindB`'s
zero-bridge *In Brief* propositions `1743`, `1747`, and `1748`.
-/
theorem canonical_entails_blindB_direct_inBrief {M : CanonicalMansFreedomModel}
    (hB : CanonicalMansFreedomBody M)
    (hDignityIsImage : ∀ p : M.Person, M.hasPersonDignity p → M.madeInGodImage p) :
    FormalCCC.BlindB.Pillar3.MansFreedom.IB1743_CounselAndCreator (canonicalToBlindBSystem M) ∧
    FormalCCC.BlindB.Pillar3.MansFreedom.IB1747_InalienableRightAndLimits (canonicalToBlindBSystem M) ∧
    FormalCCC.BlindB.Pillar3.MansFreedom.IB1748_ChristSetsFree (canonicalToBlindBSystem M) := by
  refine ⟨hB.godWilledOwnCounsel, ⟨?_, hB.freedomNotRightToSayOrDoAll⟩,
    fun p => (hB.christCrossWinsSalvationAndFreedom p).2.2⟩
  intro p hdig
  have hr := hB.inalienableMoralAndReligiousFreedomRight p (hDignityIsImage p hdig)
  exact ⟨hr.2.1, hr.2.2⟩

end FormalCCC.Adjudicated.Pillar3.MansFreedom
