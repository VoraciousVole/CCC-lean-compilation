import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Blind Track B Formalization for Pillar 3 Cluster `P3_04_MansFreedom`:
- Body paragraphs (`CCC 1730..1742`: `4` `R1_ONTOLOGY`, `9` `R3_DEONTIC`)
- In-Brief summary block `B48` (`CCC 1743..1748`: `2` `R1_ONTOLOGY`, `4` `R3_DEONTIC`)
  and entailment theorems over the Body constraints.

Grounded directly in `FormalCCC.Kernel.Core` (`HumanFreedom`, `GraceGift`,
`ConscienceJudgment`), `FormalCCC.Kernel.Ontology` (`CreatorDomain`,
`CreatureDomain`, `GraceFreeWillCooperation`, `authentic_merit_requires_grace_and_freedom`),
`FormalCCC.Kernel.Deontic` (`MoralAct`, `DoubleEffectBoundary`,
`DoubleEffectBoundary.chosen_evil_means_inadmissible`, `ResponsibilityModifier`),
and `FormalCCC.Kernel.MoralLawExt` (`BeatitudeEndKind`).

Unstated lexical or ontological bridge assumptions required to derive specific
*In Brief* propositions from Body clauses are isolated explicitly as theorem
parameters rather than silently embedded into Body structures.
-/

namespace FormalCCC.BlindB.Pillar3.MansFreedom

open FormalCCC.Kernel

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Categories of internal and external conditions capable of weakening or removing
moral imputability and responsibility.
-/
inductive ImputabilityAttenuator where
  | ignorance
  | inadvertence
  | duress
  | fear
  | habit
  | inordinateAttachment
  | psychologicalFactor
  | socialFactor
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Resulting degree of moral imputability after evaluating attenuating conditions.
-/
inductive ImputabilityDegree where
  | full
  | diminished
  | nullified
  deriving DecidableEq, Repr, BEq

/-- True iff imputability is either reduced or completely removed. -/
def ImputabilityDegree.isReduced : ImputabilityDegree → Bool
  | .full => false
  | .diminished => true
  | .nullified => true

/--
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Classification of how an act or outcome relates to the acting subject's will.
-/
inductive VoluntarinessMode where
  | directlyWilled
  | indirectlyVoluntaryNegligence
  | toleratedUnwilled
  | involuntary
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1732 span=0..208 register=R3_DEONTIC
@provenance ccc_id=1733 span=55..219 register=R3_DEONTIC
Orientation of a created will relative to true goodness and its final end.
-/
inductive FreedomOrientation where
  | orderedToGood
  | abusedToEvil
  | definitivelyBoundToGod
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Record of a foreseen or side-effect outcome distinguishing intentional willing
from unwilled tolerance, tied to `Kernel.Deontic.DoubleEffectBoundary`.
-/
structure ToleratedEffectRecord where
  label : String
  isBadEffect : Bool
  willedAsEnd : Bool
  willedAsMeans : Bool
  wasForeseeable : Bool
  agentCouldAvoid : Bool
  doubleEffect : DoubleEffectBoundary
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1737 span=127..452 register=R3_DEONTIC
A harmful outcome counts as imputable iff it is either chosen as an end or means,
or else was both foreseeable and within the agent's power to avoid.
-/
def ToleratedEffectRecord.isImputable (e : ToleratedEffectRecord) : Bool :=
  e.isBadEffect && (e.willedAsEnd || e.willedAsMeans || (e.wasForeseeable && e.agentCouldAvoid))

/-- Unwilled bad outcomes that are not both foreseeable and avoidable escape imputability. -/
theorem tolerated_not_willed_unavoidable_not_imputable (e : ToleratedEffectRecord)
    (hNoEnd : e.willedAsEnd = false)
    (hNoMeans : e.willedAsMeans = false)
    (hUnavoid : e.wasForeseeable = false ∨ e.agentCouldAvoid = false) :
    e.isImputable = false := by
  unfold ToleratedEffectRecord.isImputable
  rcases hUnavoid with hF | hA
  · simp [hNoEnd, hNoMeans, hF]
  · simp [hNoEnd, hNoMeans, hA]

/-- Foreseeable and avoidable harmful outcomes remain imputable even when unwilled. -/
theorem foreseeable_avoidable_bad_effect_imputable (e : ToleratedEffectRecord)
    (hBad : e.isBadEffect = true)
    (hFore : e.wasForeseeable = true)
    (hAvoid : e.agentCouldAvoid = true) :
    e.isImputable = true := by
  simp [ToleratedEffectRecord.isImputable, hBad, hFore, hAvoid]

/--
@provenance ccc_id=1737 span=127..281 register=R3_DEONTIC
Linking `ToleratedEffectRecord` to `Kernel.Deontic.DoubleEffectBoundary`: choosing
an evil means invalidates double-effect admissibility regardless of good intention.
-/
theorem evil_means_blocks_tolerated_effect_admissibility (e : ToleratedEffectRecord)
    (hMeansBad : e.doubleEffect.chosenObjectGoodOrNeutral = false ∨
      e.doubleEffect.goodEffectNotViaEvilMeans = false) :
    e.doubleEffect.isAdmissible = false :=
  DoubleEffectBoundary.chosen_evil_means_inadmissible e.doubleEffect hMeansBad

/--
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1740 span=300..602 register=R3_DEONTIC
Social and civic context regulating interpersonal exercise of human freedom.
-/
structure SocialFreedomContext where
  respectsMutualDignity : Bool
  commonGoodProtected : Bool
  publicOrderProtected : Bool
  justSocioEconomicConditions : Bool
  moralAndReligiousScope : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff civil recognition stays within common-good and public-order bounds. -/
def SocialFreedomContext.withinLegitimateLimits (ctx : SocialFreedomContext) : Bool :=
  ctx.commonGoodProtected && ctx.publicOrderProtected

/--
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Concrete profile summarizing an act's voluntariness, attenuation, orientation,
mastery level, and associated side effects.
-/
structure FreedomActRecord where
  freedom : HumanFreedom
  moralAct : MoralAct
  voluntariness : VoluntarinessMode
  attenuators : List ImputabilityAttenuator
  imputability : ImputabilityDegree
  orientation : FreedomOrientation
  culpableOmissionNegligence : Bool
  toleratedEffects : List ToleratedEffectRecord
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1742 span=19..609 register=R1_ONTOLOGY
Profile capturing cooperation and docility between divine grace and free consent.
-/
structure GraceDocilityProfile where
  cooperation : GraceFreeWillCooperation
  docileToPromptings : Bool
  innerFreedomScore : Nat
  growsInTrialsAndPrayer : Bool
  spiritEducatesCollaborator : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Semantic signature over which Body (`CCC 1730..1742`) and *In Brief* `B48`
(`CCC 1743..1748`) freedom doctrines are interpreted.
-/
structure MansFreedomSystem where
  Agent : Type
  Act : Type
  End : Type
  creator : CreatorDomain
  creatureProfile : CreatureDomain
  godUltimateEnd : End
  createdFiniteEnd : End
  ultimateEndKindOf : End → BeatitudeEndKind
  -- Creation and personal dignity (1730)
  createdRational : Agent → Prop
  hasPersonDignity : Agent → Prop
  canInitiateAndControl : Agent → Prop
  leftInOwnCounsel : Agent → Prop
  seeksCreatorOfOwnAccord : Agent → Prop
  freelyAttainsBlessedPerfection : Agent → Prop
  resemblesGodByReason : Agent → Prop
  createdWithFreeWill : Agent → Prop
  isMasterOverActs : Agent → Prop
  -- Freedom definition, teleology, and evaluation (1731..1734)
  freedomProfile : Agent → HumanFreedom
  powerToActOrNotAct : Agent → Prop
  powerToChooseAlternatives : Agent → Prop
  performsDeliberateAct : Agent → Act → Prop
  actsOnOwnResponsibility : Agent → Act → Prop
  shapesOwnLife : Agent → Prop
  growthInTruthAndGood : Agent → Prop
  directedToward : Agent → End → Prop
  attainsPerfection : Agent → Prop
  definitivelyBoundToGod : Agent → Prop
  canChooseGoodOrEvil : Agent → Prop
  canGrowOrFailAndSin : Agent → Prop
  properlyHumanAct : Act → Prop
  actAuthor : Agent → Act → Prop
  actBelongsToAgent : Agent → Act → Prop
  basisForPraiseOrBlame : Act → Prop
  basisForMeritOrReproach : Act → Prop
  doesGood : Agent → Act → Prop
  becomesFreer : Agent → Nat → Prop
  isTrueFreedom : Agent → Act → Prop
  servesGoodAndJust : Act → Prop
  choosesEvilDisobedience : Agent → Act → Prop
  abusesFreedom : Agent → Act → Prop
  slaveryOfSin : Agent → Prop
  isResponsibleFor : Agent → Act → Prop
  voluntaryDegree : Agent → Act → Nat
  masteryOfWill : Agent → Nat
  virtueKnowledgeAscesisProgress : Agent → Nat → Prop
  -- Imputability, voluntariness, and tolerated effects (1735..1737)
  actRecord : Act → FreedomActRecord
  imputableTo : Agent → Act → Prop
  imputabilityLevel : Agent → Act → ImputabilityDegree
  effectToleratedWithoutWilling : Agent → ToleratedEffectRecord → Prop
  badEffectImputableTo : Agent → ToleratedEffectRecord → Prop
  -- Interpersonal, social, and civic dimensions (1738, 1740)
  exercisedInRelationships : Agent → Agent → Prop
  createdInImageOfGod : Agent → Prop
  hasNaturalRightToRecognition : Agent → Prop
  owesDutyOfRespect : Agent → Agent → Prop
  moralOrReligiousMatter : Act → Prop
  hasInalienableRightToExercise : Agent → Prop
  civilAuthorityRecognizes : Agent → SocialFreedomContext → Prop
  rightToSayOrDoAnything : Agent → Prop
  falseSelfSufficientIndividualism : Agent → Prop
  justConditionsViolated : SocialFreedomContext → Prop
  injuresMoralLife : SocialFreedomContext → Prop
  temptsStrongAndWeakAgainstCharity : SocialFreedomContext → Prop
  deviatesFromMoralLaw : Agent → Act → Prop
  violatesOwnFreedom : Agent → Prop
  imprisonedInSelf : Agent → Prop
  disruptsFellowship : Agent → Prop
  rebelsAgainstDivineTruth : Agent → Prop
  -- Fall, redemption, and grace (1739, 1741, 1742)
  freedomLimitedAndFallible : Agent → Prop
  failedAndFreelySinned : Agent → Prop
  refusedGodsLovePlan : Agent → Prop
  deceivedSelf : Agent → Prop
  multipleAlienationsFollow : Agent → Prop
  historyAttestsOppressionFromAbuse : Prop
  christWonSalvationFor : Agent → Prop
  redeemedFromSinBondage : Agent → Prop
  christSetFreeForFreedom : Agent → Prop
  communionWithLiberatingTruth : Agent → Prop
  givenHolySpirit : Agent → Prop
  freedomWhereSpiritIs : Agent → Prop
  libertyOfChildrenOfGod : Agent → Prop
  graceProfile : Agent → GraceDocilityProfile
  graceRivalsFreedom : Agent → Prop
  accordsWithTrueAndGood : Agent → Prop
  growthInConfidenceAndInnerFreedom : Agent → Nat → Prop
  educatesFreeCollaborator : Agent → Prop
  liturgicalPrayerGranted : Agent → Prop

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
Rational creation, personal dignity, divine counsel, and dominion over action (`CCC 1730`).
-/
structure CreationAndDignityLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1730 span=0..121 register=R1_ONTOLOGY -/
  rationalCreationConfersDignity :
    ∀ p : M.Agent, M.createdRational p → M.hasPersonDignity p ∧ M.canInitiateAndControl p
  /-- @provenance ccc_id=1730 span=122..314 register=R1_ONTOLOGY -/
  leftInCounselToSeekCreator :
    ∀ p : M.Agent, M.createdRational p →
      M.leftInOwnCounsel p ∧
      M.seeksCreatorOfOwnAccord p ∧
      M.freelyAttainsBlessedPerfection p
  /-- @provenance ccc_id=1730 span=315..412 register=R1_ONTOLOGY -/
  rationalLikenessFreeWillMastery :
    ∀ p : M.Agent, M.createdRational p →
      M.resemblesGodByReason p ∧ M.createdWithFreeWill p ∧ M.isMasterOverActs p

/--
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
Definition, self-shaping power, and beatific teleology of freedom (`CCC 1731`).
-/
structure FreedomDefinitionAndTeleologyLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1731 span=0..156 register=R3_DEONTIC -/
  powerRootedInReasonAndWill :
    ∀ p : M.Agent,
      (M.freedomProfile p).hasReasonAndWill = true →
      M.powerToActOrNotAct p ∧ M.powerToChooseAlternatives p ∧
      (∀ a : M.Act, M.performsDeliberateAct p a → M.actsOnOwnResponsibility p a)
  /-- @provenance ccc_id=1731 span=157..196 register=R3_DEONTIC -/
  shapesOwnLife :
    ∀ p : M.Agent, M.createdWithFreeWill p → M.shapesOwnLife p
  /-- @provenance ccc_id=1731 span=197..335 register=R3_DEONTIC -/
  perfectedTowardGodBeatitude :
    ∀ p : M.Agent,
      M.growthInTruthAndGood p ∧
      (M.directedToward p M.godUltimateEnd → M.attainsPerfection p)

/--
@provenance ccc_id=1732 span=0..311 register=R3_DEONTIC
Pre-definitive choice between good and evil, proper human acts, and moral appraisal (`CCC 1732`).
-/
structure ChoiceStateAndEvaluationLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1732 span=0..208 register=R3_DEONTIC -/
  choicePossibilityWhileNotDefinitive :
    ∀ p : M.Agent, ¬ M.definitivelyBoundToGod p →
      M.canChooseGoodOrEvil p ∧ M.canGrowOrFailAndSin p
  /-- @provenance ccc_id=1732 span=209..256 register=R3_DEONTIC -/
  characterizesProperlyHumanActs :
    ∀ p : M.Agent, ∀ a : M.Act,
      M.performsDeliberateAct p a → (M.freedomProfile p).isAuthenticExercise = true →
      M.properlyHumanAct a
  /-- @provenance ccc_id=1732 span=257..311 register=R3_DEONTIC -/
  basisOfAppraisalAndMerit :
    ∀ a : M.Act, M.properlyHumanAct a →
      M.basisForPraiseOrBlame a ∧ M.basisForMeritOrReproach a

/--
@provenance ccc_id=1733 span=0..219 register=R3_DEONTIC
Growth in freedom through good action versus servitude resulting from evil choice (`CCC 1733`).
-/
structure MoralGrowthAndSlaveryLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1733 span=0..54 register=R3_DEONTIC -/
  doingGoodIncreasesFreedom :
    ∀ p : M.Agent, ∀ a : M.Act, M.doesGood p a →
      ∃ n : Nat, M.becomesFreer p n
  /-- @provenance ccc_id=1733 span=55..127 register=R3_DEONTIC -/
  trueFreedomOnlyInGoodAndJust :
    ∀ p : M.Agent, ∀ a : M.Act, M.isTrueFreedom p a → M.servesGoodAndJust a
  /-- @provenance ccc_id=1733 span=128..219 register=R3_DEONTIC -/
  evilDisobedienceIsAbuseAndSlavery :
    ∀ p : M.Agent, ∀ a : M.Act, M.choosesEvilDisobedience p a →
      M.abusesFreedom p a ∧ M.slaveryOfSin p

/--
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
Responsibility scaled to voluntariness and enhanced mastery of the will (`CCC 1734`).
-/
structure ResponsibilityAndMasteryLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1734 span=0..81 register=R3_DEONTIC -/
  responsibleToExtentVoluntary :
    ∀ p : M.Agent, ∀ a : M.Act,
      M.voluntaryDegree p a > 0 → M.isResponsibleFor p a
  /-- @provenance ccc_id=1734 span=82..183 register=R3_DEONTIC -/
  virtueKnowledgeAscesisEnhanceMastery :
    ∀ p : M.Agent, ∀ d : Nat,
      M.virtueKnowledgeAscesisProgress p d → d > 0 → M.masteryOfWill p ≥ d

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Attenuation or nullification of imputability and responsibility by limiting factors (`CCC 1735`).
-/
structure ImputabilityAttenuationLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1735 span=0..197 register=R3_DEONTIC -/
  factorsCanDiminishOrNullify :
    ∀ p : M.Agent, ∀ a : M.Act,
      !(M.actRecord a).attenuators.isEmpty = true →
      (M.imputabilityLevel p a = .diminished ∨ M.imputabilityLevel p a = .nullified) ∧
      ((M.imputabilityLevel p a).isReduced = true)
  /-- @provenance ccc_id=1735 span=0..197 register=R3_DEONTIC -/
  witnessDiminishableAndNullifiable :
    (∃ p : M.Agent, ∃ a : M.Act,
      ImputabilityAttenuator.ignorance ∈ (M.actRecord a).attenuators ∧
      M.imputabilityLevel p a = .diminished) ∧
    (∃ p : M.Agent, ∃ a : M.Act,
      ImputabilityAttenuator.duress ∈ (M.actRecord a).attenuators ∧
      M.imputabilityLevel p a = .nullified)

/--
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
Direct willing establishes imputability; negligence grounds indirect voluntariness (`CCC 1736`).
-/
structure DirectAndIndirectVoluntarinessLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1736 span=0..53 register=R3_DEONTIC -/
  directlyWilledIsImputable :
    ∀ p : M.Agent, ∀ a : M.Act,
      M.actAuthor p a → (M.actRecord a).voluntariness = .directlyWilled →
      M.imputableTo p a
  /-- @provenance ccc_id=1736 span=54..299 register=R3_DEONTIC -/
  paradigmOfMoralAccountability :
    ∃ p : M.Agent, ∃ a : M.Act,
      M.actAuthor p a ∧ (M.actRecord a).voluntariness = .directlyWilled ∧ M.imputableTo p a
  /-- @provenance ccc_id=1736 span=301..486 register=R3_DEONTIC -/
  indirectVoluntarinessFromNegligence :
    ∀ p : M.Agent, ∀ a : M.Act,
      (M.actRecord a).voluntariness = .indirectlyVoluntaryNegligence →
      (M.actRecord a).culpableOmissionNegligence = true →
      M.imputableTo p a

/--
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Tolerated unwilled effects vs. imputable foreseen and avoidable harmful outcomes (`CCC 1737`).
-/
structure ToleratedBadEffectLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1737 span=0..126 register=R3_DEONTIC -/
  effectCanBeToleratedUnwilled :
    ∃ p : M.Agent, ∃ e : ToleratedEffectRecord,
      M.effectToleratedWithoutWilling p e ∧ e.willedAsEnd = false ∧ e.willedAsMeans = false
  /-- @provenance ccc_id=1737 span=127..281 register=R3_DEONTIC -/
  unwilledBadEffectNotImputable :
    ∀ p : M.Agent, ∀ e : ToleratedEffectRecord,
      e.isBadEffect = true → e.willedAsEnd = false → e.willedAsMeans = false →
      (e.wasForeseeable = false ∨ e.agentCouldAvoid = false) →
      ¬ M.badEffectImputableTo p e
  /-- @provenance ccc_id=1737 span=282..452 register=R3_DEONTIC -/
  imputableRequiresForeseeabilityAndAvoidability :
    ∀ p : M.Agent, ∀ e : ToleratedEffectRecord,
      e.isBadEffect = true → e.willedAsEnd = false → e.willedAsMeans = false →
      (M.badEffectImputableTo p e ↔ e.wasForeseeable = true ∧ e.agentCouldAvoid = true)

/--
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
Relational freedom, mutual respect, inalienable dignity right, and civil limits (`CCC 1738`).
-/
structure RelationalFreedomAndCivilRightsLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1738 span=0..59 register=R3_DEONTIC -/
  freedomIsRelational :
    ∀ p q : M.Agent, p ≠ q → M.createdRational p → M.createdRational q →
      M.exercisedInRelationships p q
  /-- @provenance ccc_id=1738 span=60..180 register=R3_DEONTIC -/
  imagoDeiGroundsRecognitionRight :
    ∀ p : M.Agent, M.createdInImageOfGod p → M.hasNaturalRightToRecognition p
  /-- @provenance ccc_id=1738 span=181..224 register=R3_DEONTIC -/
  mutualDutyOfRespect :
    ∀ p q : M.Agent, M.createdInImageOfGod p → M.createdInImageOfGod q →
      M.owesDutyOfRespect p q
  /-- @provenance ccc_id=1738 span=225..371 register=R3_DEONTIC -/
  inalienableDignityRequirement :
    ∀ p : M.Agent, M.hasPersonDignity p → M.hasInalienableRightToExercise p
  /-- @provenance ccc_id=1738 span=372..489 register=R3_DEONTIC -/
  civilRecognitionWithinCommonGood :
    ∀ p : M.Agent, ∀ ctx : SocialFreedomContext,
      M.hasInalienableRightToExercise p →
      ctx.withinLegitimateLimits = true →
      M.civilAuthorityRecognizes p ctx

/--
@provenance ccc_id=1739 span=0..364 register=R1_ONTOLOGY
Fallibility of created freedom, primal sin, self-deception, and alienation (`CCC 1739`).
-/
structure FreedomAndFallLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1739 span=17..55 register=R1_ONTOLOGY -/
  limitedAndFallible :
    ∀ p : M.Agent, M.createdWithFreeWill p → M.freedomLimitedAndFallible p
  /-- @provenance ccc_id=1739 span=56..173 register=R1_ONTOLOGY -/
  sinRefusalCausesServitude :
    ∀ p : M.Agent, M.failedAndFreelySinned p →
      M.refusedGodsLovePlan p ∧ M.deceivedSelf p ∧ M.slaveryOfSin p
  /-- @provenance ccc_id=1739 span=174..364 register=R1_ONTOLOGY -/
  alienationAndHistoricalOppression :
    (∀ p : M.Agent, M.slaveryOfSin p → M.multipleAlienationsFollow p) ∧
    M.historyAttestsOppressionFromAbuse

/--
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
Rejection of unbounded license, false individualism, and structural threats (`CCC 1740`).
-/
structure ThreatsToFreedomLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1740 span=20..91 register=R3_DEONTIC -/
  noRightToSayOrDoAnything :
    ∀ p : M.Agent, ¬ M.rightToSayOrDoAnything p
  /-- @provenance ccc_id=1740 span=92..299 register=R3_DEONTIC -/
  rejectsSelfSufficientIndividualism :
    ∀ p : M.Agent, ¬ M.falseSelfSufficientIndividualism p
  /-- @provenance ccc_id=1740 span=300..602 register=R3_DEONTIC -/
  violatedConditionsInjureMoralLife :
    ∀ ctx : SocialFreedomContext, M.justConditionsViolated ctx →
      M.injuresMoralLife ctx ∧ M.temptsStrongAndWeakAgainstCharity ctx
  /-- @provenance ccc_id=1740 span=603..764 register=R3_DEONTIC -/
  deviatingFromMoralLawHarmsFreedom :
    ∀ p : M.Agent, ∀ a : M.Act, M.deviatesFromMoralLaw p a →
      M.violatesOwnFreedom p ∧ M.imprisonedInSelf p ∧
      M.disruptsFellowship p ∧ M.rebelsAgainstDivineTruth p

/--
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
Paschal liberation, liberating truth, Spirit indwelling, and filial liberty (`CCC 1741`).
-/
structure LiberationAndSalvationLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1741 span=26..142 register=R1_ONTOLOGY -/
  crossRedeemsFromBondage :
    ∀ p : M.Agent, M.christWonSalvationFor p ∧ M.redeemedFromSinBondage p
  /-- @provenance ccc_id=1741 span=143..242 register=R1_ONTOLOGY -/
  setFreeInTruth :
    ∀ p : M.Agent, M.christSetFreeForFreedom p ∧ M.communionWithLiberatingTruth p
  /-- @provenance ccc_id=1741 span=243..419 register=R1_ONTOLOGY -/
  spiritAndFilialLiberty :
    ∀ p : M.Agent,
      (M.givenHolySpirit p → M.freedomWhereSpiritIs p) ∧ M.libertyOfChildrenOfGod p

/--
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Non-rivalry and pedagogical synergy between Christ's grace and human freedom (`CCC 1742`).
-/
structure FreedomAndGraceLaws (M : MansFreedomSystem) : Prop where
  /-- @provenance ccc_id=1742 span=19..192 register=R1_ONTOLOGY -/
  graceIsNotRivalOfOrderedFreedom :
    ∀ p : M.Agent, M.accordsWithTrueAndGood p → ¬ M.graceRivalsFreedom p
  /-- @provenance ccc_id=1742 span=193..453 register=R1_ONTOLOGY -/
  docilityGrowsInnerFreedom :
    ∀ p : M.Agent,
      (M.graceProfile p).docileToPromptings = true →
      M.growthInConfidenceAndInnerFreedom p (M.graceProfile p).innerFreedomScore
  /-- @provenance ccc_id=1742 span=454..771 register=R1_ONTOLOGY -/
  spiritEducatesCollaboratorsAndPrayer :
    ∀ p : M.Agent,
      (M.graceProfile p).spiritEducatesCollaborator = true →
      M.educatesFreeCollaborator p ∧ M.liturgicalPrayerGranted p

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
Complete Body specification (`CCC 1730..1742`) for `P3_04_MansFreedom`.
-/
structure MansFreedomBody (M : MansFreedomSystem) : Prop where
  creation : CreationAndDignityLaws M
  definition : FreedomDefinitionAndTeleologyLaws M
  choiceState : ChoiceStateAndEvaluationLaws M
  growthSlavery : MoralGrowthAndSlaveryLaws M
  responsibility : ResponsibilityAndMasteryLaws M
  attenuation : ImputabilityAttenuationLaws M
  voluntariness : DirectAndIndirectVoluntarinessLaws M
  toleratedEffect : ToleratedBadEffectLaws M
  socialRights : RelationalFreedomAndCivilRightsLaws M
  fall : FreedomAndFallLaws M
  threats : ThreatsToFreedomLaws M
  liberation : LiberationAndSalvationLaws M
  grace : FreedomAndGraceLaws M

/-! ### In-Brief Propositions (`B48`: `CCC 1743..1748`) -/

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
*In Brief* `1743`: human agency left to its own counsel to seek its Creator freely
and attain blessed perfection in union with God.
-/
def IB1743_CounselAndCreator (M : MansFreedomSystem) : Prop :=
  ∀ p : M.Agent, M.createdRational p →
    M.leftInOwnCounsel p ∧
    M.seeksCreatorOfOwnAccord p ∧
    M.freelyAttainsBlessedPerfection p

/--
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
*In Brief* `1744`: freedom as power to act or refrain in deliberate self-owned acts,
attaining perfection when oriented toward God the sovereign Good.
-/
def IB1744_PowerAndPerfection (M : MansFreedomSystem) : Prop :=
  (∀ p : M.Agent, (M.freedomProfile p).hasReasonAndWill = true →
    M.powerToActOrNotAct p ∧
    ∀ a : M.Act, M.performsDeliberateAct p a → M.actBelongsToAgent p a) ∧
  (∀ p : M.Agent, M.directedToward p M.godUltimateEnd → M.attainsPerfection p)

/--
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
*In Brief* `1745`: freedom characterizes properly human acts, grounds responsibility
for voluntary acts, and assigns deliberate acts as properly belonging to the agent.
-/
def IB1745_HumanActsAndOwnership (M : MansFreedomSystem) : Prop :=
  (∀ p : M.Agent, ∀ a : M.Act,
    M.performsDeliberateAct p a → (M.freedomProfile p).isAuthenticExercise = true →
    M.properlyHumanAct a) ∧
  (∀ p : M.Agent, ∀ a : M.Act, M.voluntaryDegree p a > 0 → M.isResponsibleFor p a) ∧
  (∀ p : M.Agent, ∀ a : M.Act, M.performsDeliberateAct p a → M.actBelongsToAgent p a)

/--
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
*In Brief* `1746`: attenuation or removal of moral accountability occurs when
limiting influences—lack of knowledge, coercion, anxiety, or mental and social
pressures—bear upon the agent's action.
-/
def IB1746_AttenuatedImputability (M : MansFreedomSystem) : Prop :=
  ∀ p : M.Agent, ∀ a : M.Act,
    (ImputabilityAttenuator.ignorance ∈ (M.actRecord a).attenuators ∨
     ImputabilityAttenuator.duress ∈ (M.actRecord a).attenuators ∨
     ImputabilityAttenuator.fear ∈ (M.actRecord a).attenuators ∨
     ImputabilityAttenuator.psychologicalFactor ∈ (M.actRecord a).attenuators ∨
     ImputabilityAttenuator.socialFactor ∈ (M.actRecord a).attenuators) →
    (M.imputabilityLevel p a = .diminished ∨ M.imputabilityLevel p a = .nullified)

/--
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
*In Brief* `1747`: inalienable right to exercise freedom grounded in human dignity,
coupled with rejection of any putative license to say or do anything.
-/
def IB1747_InalienableRightAndLimits (M : MansFreedomSystem) : Prop :=
  (∀ p : M.Agent, M.hasPersonDignity p → M.hasInalienableRightToExercise p) ∧
  (∀ p : M.Agent, ¬ M.rightToSayOrDoAnything p)

/--
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
*In Brief* `1748`: Christ has set humanity free for freedom.
-/
def IB1748_ChristSetsFree (M : MansFreedomSystem) : Prop :=
  ∀ p : M.Agent, M.christSetFreeForFreedom p

/-! ### In-Brief Entailment Theorems (Flagging Explicit Bridge Hypotheses) -/

/--
@provenance ccc_id=1730 span=122..314 register=R1_ONTOLOGY
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
Direct entailment of *In Brief* `1743` from `1730`; no extra bridge assumption needed.
-/
theorem body_entails_IB1743 {M : MansFreedomSystem} (hB : MansFreedomBody M) :
    IB1743_CounselAndCreator M :=
  hB.creation.leftInCounselToSeekCreator

/--
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
Entailment of *In Brief* `1744` from `1731`. Flags one explicit bridge assumption:
`hBridge_respImpliesOwnership` maps acting on one's own responsibility (`1731`)
to the deliberate act belonging to the agent (`1744`).
-/
theorem body_entails_IB1744 {M : MansFreedomSystem} (hB : MansFreedomBody M)
    (hBridge_respImpliesOwnership :
      ∀ p : M.Agent, ∀ a : M.Act, M.actsOnOwnResponsibility p a → M.actBelongsToAgent p a) :
    IB1744_PowerAndPerfection M := by
  refine ⟨?_, ?_⟩
  · intro p hrw
    have hp := hB.definition.powerRootedInReasonAndWill p hrw
    refine ⟨hp.1, ?_⟩
    intro a hdel
    exact hBridge_respImpliesOwnership p a (hp.2.2 a hdel)
  · intro p hdir
    exact (hB.definition.perfectedTowardGodBeatitude p).2 hdir

/--
@provenance ccc_id=1732 span=209..256 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..81 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
Entailment of *In Brief* `1745` from `1732` and `1734`. Flags one explicit bridge
assumption: `hBridge_deliberateBelongsToAgent` turns deliberate performance into
explicit agent ownership (supported informally by `1730` mastery and `1736` authorship).
-/
theorem body_entails_IB1745 {M : MansFreedomSystem} (hB : MansFreedomBody M)
    (hBridge_deliberateBelongsToAgent :
      ∀ p : M.Agent, ∀ a : M.Act, M.performsDeliberateAct p a → M.actBelongsToAgent p a) :
    IB1745_HumanActsAndOwnership M :=
  ⟨hB.choiceState.characterizesProperlyHumanActs,
   hB.responsibility.responsibleToExtentVoluntary,
   hBridge_deliberateBelongsToAgent⟩

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Direct entailment of *In Brief* `1746` from `1735` by restricting the attenuator list
to the five summary categories; no extra bridge assumption needed.
-/
theorem body_entails_IB1746 {M : MansFreedomSystem} (hB : MansFreedomBody M) :
    IB1746_AttenuatedImputability M := by
  intro p a hmem
  have hne : !(M.actRecord a).attenuators.isEmpty = true := by
    cases hl : (M.actRecord a).attenuators with
    | nil =>
      rw [hl] at hmem
      rcases hmem with h | h | h | h | h <;> cases h
    | cons _ _ => rfl
  exact (hB.attenuation.factorsCanDiminishOrNullify p a hne).1

/--
@provenance ccc_id=1738 span=225..371 register=R3_DEONTIC
@provenance ccc_id=1740 span=20..91 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
Direct entailment of *In Brief* `1747` from `1738` and `1740`; no extra bridge needed.
-/
theorem body_entails_IB1747 {M : MansFreedomSystem} (hB : MansFreedomBody M) :
    IB1747_InalienableRightAndLimits M :=
  ⟨hB.socialRights.inalienableDignityRequirement,
   hB.threats.noRightToSayOrDoAnything⟩

/--
@provenance ccc_id=1741 span=143..180 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Direct entailment of *In Brief* `1748` from `1741`; no extra bridge needed.
-/
theorem body_entails_IB1748 {M : MansFreedomSystem} (hB : MansFreedomBody M) :
    IB1748_ChristSetsFree M :=
  fun p => (hB.liberation.setFreeInTruth p).1

/-! ### Structural Cross-Paragraph Coherence Theorems -/

/--
@provenance ccc_id=1733 span=55..219 register=R3_DEONTIC
@provenance ccc_id=1739 span=56..229 register=R1_ONTOLOGY
@provenance ccc_id=1740 span=603..764 register=R3_DEONTIC
Coherence theorem connecting abused freedom, servitude to sin, alienation, and
violation of the agent's own freedom.
-/
theorem evil_choice_and_moral_deviation_lead_to_bondage {M : MansFreedomSystem}
    (hB : MansFreedomBody M) (p : M.Agent) (a : M.Act)
    (hevil : M.choosesEvilDisobedience p a)
    (hdev : M.deviatesFromMoralLaw p a) :
    M.slaveryOfSin p ∧ M.multipleAlienationsFollow p ∧
    M.violatesOwnFreedom p ∧ M.rebelsAgainstDivineTruth p := by
  have hs := (hB.growthSlavery.evilDisobedienceIsAbuseAndSlavery p a hevil).2
  have hal := hB.fall.alienationAndHistoricalOppression.1 p hs
  have hd := hB.threats.deviatingFromMoralLawHarmsFreedom p a hdev
  exact ⟨hs, hal, hd.1, hd.2.2.2⟩

/--
@provenance ccc_id=1738 span=372..489 register=R3_DEONTIC
@provenance ccc_id=1740 span=20..91 register=R3_DEONTIC
Inalienable dignity secures legitimate civil recognition without granting absolute license.
-/
theorem dignity_right_with_common_good_blocks_license {M : MansFreedomSystem}
    (hB : MansFreedomBody M) (p : M.Agent) (ctx : SocialFreedomContext)
    (hdig : M.hasPersonDignity p) (hlim : ctx.withinLegitimateLimits = true) :
    M.hasInalienableRightToExercise p ∧
    M.civilAuthorityRecognizes p ctx ∧
    ¬ M.rightToSayOrDoAnything p := by
  have hright := hB.socialRights.inalienableDignityRequirement p hdig
  exact ⟨hright, hB.socialRights.civilRecognitionWithinCommonGood p ctx hright hlim,
    hB.threats.noRightToSayOrDoAnything p⟩

/--
@provenance ccc_id=1742 span=19..609 register=R1_ONTOLOGY
Bridge theorem aligning `CCC 1742` grace-freedom synergy with
`Kernel.Ontology.authentic_merit_requires_grace_and_freedom`.
-/
theorem grace_nonrivalry_and_authentic_merit {M : MansFreedomSystem}
    (hB : MansFreedomBody M) (p : M.Agent)
    (hacc : M.accordsWithTrueAndGood p)
    (hmerit : (M.graceProfile p).cooperation.isAuthenticMerit = true) :
    ¬ M.graceRivalsFreedom p ∧
    (M.graceProfile p).cooperation.grace.gratuitouslyGiven = true ∧
    (M.graceProfile p).cooperation.freedom.freeConsent = true := by
  have hpair := authentic_merit_requires_grace_and_freedom (M.graceProfile p).cooperation hmerit
  exact ⟨hB.grace.graceIsNotRivalOfOrderedFreedom p hacc, hpair.1, hpair.2⟩

/-! ### Constructive Non-Degenerate Satisfiability Witness -/

private inductive SampleAgent where
  | pilgrim
  | companion
  deriving DecidableEq, Repr, BEq

private inductive SampleAct where
  | charitableAid
  | directTransgression
  | negligentTrafficAccident
  | coercedCompliance
  | ignorantMisstep
  deriving DecidableEq, Repr, BEq

private def sampleCreator : CreatorDomain :=
  { label := "Creator", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "RationalPerson", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true, actualGrace := true,
    gratuitouslyGiven := true, indwellingTrinity := true }

private def sampleFreedom : HumanFreedom :=
  { hasReasonAndWill := true, freeConsent := true,
    cooperatingWithGrace := true, coercedOrCompelled := false }

private def sampleCooperation : GraceFreeWillCooperation :=
  { grace := sampleGrace, freedom := sampleFreedom,
    precedingDivineInitiative := true, meritOrderEstablished := true }

private def sampleGraceDocility : GraceDocilityProfile :=
  { cooperation := sampleCooperation, docileToPromptings := true,
    innerFreedomScore := 5, growsInTrialsAndPrayer := true,
    spiritEducatesCollaborator := true }

private def sampleConscience (attuned invIgn : Bool) : ConscienceJudgment :=
  { attunedToObjectiveOrder := attuned, invincibleIgnorance := invIgn,
    culpableNegligence := false, followsJudgmentInGoodFaith := true }

private def sampleMoralAct (label : String) (good evil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := good
    conscience := sampleConscience good false
    object := { objectLabel := label, conformsToTrueGood := good,
                intrinsicallyEvil := evil, intrinsicallyDisordered := evil }
    intention := { voluntary :=
      { isDeliberate := true
        primaryEnd := { targetLabel := label, conformsToTrueGood := good,
                        orderedToUltimateEnd := good, isIntrinsicallyEvil := evil }
        secondaryEnds := []
        directedToEcclesialAct := false } }
    circumstances := [] }

private def sampleRescuerExhaustion : ToleratedEffectRecord :=
  { label := "toleratedExhaustion"
    isBadEffect := true
    willedAsEnd := false
    willedAsMeans := false
    wasForeseeable := true
    agentCouldAvoid := false
    doubleEffect :=
      { chosenObjectGoodOrNeutral := true
        evilEffectUnintendedSideEffect := true
        goodEffectNotViaEvilMeans := true
        proportionatelyGraveReason := true } }

private def sampleImpairedCrash : ToleratedEffectRecord :=
  { label := "foreseeableAvoidableCrash"
    isBadEffect := true
    willedAsEnd := false
    willedAsMeans := false
    wasForeseeable := true
    agentCouldAvoid := true
    doubleEffect :=
      { chosenObjectGoodOrNeutral := false
        evilEffectUnintendedSideEffect := false
        goodEffectNotViaEvilMeans := false
        proportionatelyGraveReason := false } }

private def sampleRecordOf : SampleAct → FreedomActRecord
  | .charitableAid =>
    { freedom := sampleFreedom, moralAct := sampleMoralAct "aid" true false,
      voluntariness := .directlyWilled, attenuators := [], imputability := .full,
      orientation := .orderedToGood, culpableOmissionNegligence := false,
      toleratedEffects := [sampleRescuerExhaustion] }
  | .directTransgression =>
    { freedom := sampleFreedom, moralAct := sampleMoralAct "sin" false true,
      voluntariness := .directlyWilled, attenuators := [], imputability := .full,
      orientation := .abusedToEvil, culpableOmissionNegligence := false,
      toleratedEffects := [] }
  | .negligentTrafficAccident =>
    { freedom := sampleFreedom, moralAct := sampleMoralAct "traffic" false false,
      voluntariness := .indirectlyVoluntaryNegligence, attenuators := [],
      imputability := .diminished, orientation := .abusedToEvil,
      culpableOmissionNegligence := true, toleratedEffects := [sampleImpairedCrash] }
  | .coercedCompliance =>
    { freedom := { sampleFreedom with coercedOrCompelled := true },
      moralAct := sampleMoralAct "coerced" false true,
      voluntariness := .involuntary, attenuators := [.duress],
      imputability := .nullified, orientation := .orderedToGood,
      culpableOmissionNegligence := false, toleratedEffects := [] }
  | .ignorantMisstep =>
    { freedom := sampleFreedom, moralAct := sampleMoralAct "ignorant" false false,
      voluntariness := .toleratedUnwilled, attenuators := [.ignorance],
      imputability := .diminished, orientation := .orderedToGood,
      culpableOmissionNegligence := false, toleratedEffects := [] }

private def canonicalFreedomSystem : MansFreedomSystem where
  Agent := SampleAgent
  Act := SampleAct
  End := BeatitudeEndKind
  creator := sampleCreator
  creatureProfile := sampleCreature
  godUltimateEnd := .beatificVisionGod
  createdFiniteEnd := .finiteCreatedGood
  ultimateEndKindOf := id
  createdRational := fun _ => True
  hasPersonDignity := fun _ => True
  canInitiateAndControl := fun _ => True
  leftInOwnCounsel := fun _ => True
  seeksCreatorOfOwnAccord := fun _ => True
  freelyAttainsBlessedPerfection := fun _ => True
  resemblesGodByReason := fun _ => True
  createdWithFreeWill := fun _ => True
  isMasterOverActs := fun _ => True
  freedomProfile := fun _ => sampleFreedom
  powerToActOrNotAct := fun _ => True
  powerToChooseAlternatives := fun _ => True
  performsDeliberateAct := fun _ a =>
    a = .charitableAid ∨ a = .directTransgression
  actsOnOwnResponsibility := fun _ a =>
    a = .charitableAid ∨ a = .directTransgression
  shapesOwnLife := fun _ => True
  growthInTruthAndGood := fun _ => True
  directedToward := fun _ e => e = .beatificVisionGod
  attainsPerfection := fun _ => True
  definitivelyBoundToGod := fun _ => False
  canChooseGoodOrEvil := fun _ => True
  canGrowOrFailAndSin := fun _ => True
  properlyHumanAct := fun a => a = .charitableAid ∨ a = .directTransgression
  actAuthor := fun p a =>
    (p = .pilgrim ∧ (a = .charitableAid ∨ a = .directTransgression ∨ a = .negligentTrafficAccident)) ∨
    (p = .companion ∧ a = .charitableAid)
  actBelongsToAgent := fun _ a => a = .charitableAid ∨ a = .directTransgression
  basisForPraiseOrBlame := fun a => a = .charitableAid ∨ a = .directTransgression
  basisForMeritOrReproach := fun a => a = .charitableAid ∨ a = .directTransgression
  doesGood := fun _ a => a = .charitableAid
  becomesFreer := fun _ n => n > 0
  isTrueFreedom := fun _ a => a = .charitableAid
  servesGoodAndJust := fun a => a = .charitableAid
  choosesEvilDisobedience := fun _ a => a = .directTransgression
  abusesFreedom := fun _ a => a = .directTransgression
  slaveryOfSin := fun _ => True
  isResponsibleFor := fun _ a =>
    a = .charitableAid ∨ a = .directTransgression ∨ a = .negligentTrafficAccident
  voluntaryDegree := fun _ a =>
    match a with
    | .charitableAid => 3
    | .directTransgression => 3
    | .negligentTrafficAccident => 1
    | .coercedCompliance => 0
    | .ignorantMisstep => 0
  masteryOfWill := fun _ => 10
  virtueKnowledgeAscesisProgress := fun _ d => d ≤ 10
  actRecord := sampleRecordOf
  imputableTo := fun _ a =>
    a = .charitableAid ∨ a = .directTransgression ∨ a = .negligentTrafficAccident
  imputabilityLevel := fun _ a => (sampleRecordOf a).imputability
  effectToleratedWithoutWilling := fun _ e => e.willedAsEnd = false ∧ e.willedAsMeans = false
  badEffectImputableTo := fun _ e => e.isImputable = true
  exercisedInRelationships := fun p q => p ≠ q
  createdInImageOfGod := fun _ => True
  hasNaturalRightToRecognition := fun _ => True
  owesDutyOfRespect := fun _ _ => True
  moralOrReligiousMatter := fun a => a = .charitableAid
  hasInalienableRightToExercise := fun _ => True
  civilAuthorityRecognizes := fun _ ctx => ctx.withinLegitimateLimits = true
  rightToSayOrDoAnything := fun _ => False
  falseSelfSufficientIndividualism := fun _ => False
  justConditionsViolated := fun ctx => ctx.justSocioEconomicConditions = false
  injuresMoralLife := fun ctx => ctx.justSocioEconomicConditions = false
  temptsStrongAndWeakAgainstCharity := fun ctx => ctx.justSocioEconomicConditions = false
  deviatesFromMoralLaw := fun _ a => a = .directTransgression
  violatesOwnFreedom := fun _ => True
  imprisonedInSelf := fun _ => True
  disruptsFellowship := fun _ => True
  rebelsAgainstDivineTruth := fun _ => True
  freedomLimitedAndFallible := fun _ => True
  failedAndFreelySinned := fun _ => True
  refusedGodsLovePlan := fun _ => True
  deceivedSelf := fun _ => True
  multipleAlienationsFollow := fun _ => True
  historyAttestsOppressionFromAbuse := sampleCreator ≠ ⟨"Other", false, false, false⟩
  christWonSalvationFor := fun _ => True
  redeemedFromSinBondage := fun _ => True
  christSetFreeForFreedom := fun _ => True
  communionWithLiberatingTruth := fun _ => True
  givenHolySpirit := fun _ => True
  freedomWhereSpiritIs := fun _ => True
  libertyOfChildrenOfGod := fun _ => True
  graceProfile := fun _ => sampleGraceDocility
  graceRivalsFreedom := fun _ => False
  accordsWithTrueAndGood := fun _ => True
  growthInConfidenceAndInnerFreedom := fun _ n => n = 5
  educatesFreeCollaborator := fun _ => True
  liturgicalPrayerGranted := fun _ => True

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
@provenance ccc_id=1742 span=19..453 register=R1_ONTOLOGY
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Inhabited non-degenerate witness verifying `MansFreedomBody`, separation of agents,
acts, imputability levels, tolerated vs. imputable effects, grace-freedom merit,
and the complete `B48` *In Brief* conjunction (`1743..1748`).
-/
theorem mansFreedomBody_consistent_nontrivial :
    ∃ M : MansFreedomSystem,
      MansFreedomBody M ∧
      M.godUltimateEnd ≠ M.createdFiniteEnd ∧
      (∃ p q : M.Agent, p ≠ q) ∧
      (∃ a b : M.Act, a ≠ b) ∧
      sampleRescuerExhaustion.isImputable = false ∧
      sampleImpairedCrash.isImputable = true ∧
      sampleCooperation.isAuthenticMerit = true ∧
      IB1743_CounselAndCreator M ∧
      IB1744_PowerAndPerfection M ∧
      IB1745_HumanActsAndOwnership M ∧
      IB1746_AttenuatedImputability M ∧
      IB1747_InalienableRightAndLimits M ∧
      IB1748_ChristSetsFree M := by
  have hExh : sampleRescuerExhaustion.isImputable = false := by decide
  have hCrash : sampleImpairedCrash.isImputable = true := by decide
  have hMerit : sampleCooperation.isAuthenticMerit = true := by decide
  have hBody : MansFreedomBody canonicalFreedomSystem :=
    { creation :=
        { rationalCreationConfersDignity := fun _ _ => ⟨trivial, trivial⟩
          leftInCounselToSeekCreator := fun _ _ => ⟨trivial, trivial, trivial⟩
          rationalLikenessFreeWillMastery := fun _ _ => ⟨trivial, trivial, trivial⟩ }
      definition :=
        { powerRootedInReasonAndWill := fun _ _ => ⟨trivial, trivial, fun _ h => h⟩
          shapesOwnLife := fun _ _ => trivial
          perfectedTowardGodBeatitude := fun _ => ⟨trivial, fun _ => trivial⟩ }
      choiceState :=
        { choicePossibilityWhileNotDefinitive := fun _ _ => ⟨trivial, trivial⟩
          characterizesProperlyHumanActs := fun _ _ h _ => h
          basisOfAppraisalAndMerit := fun _ h => ⟨h, h⟩ }
      growthSlavery :=
        { doingGoodIncreasesFreedom := fun _ _ _ => ⟨1, Nat.succ_pos 0⟩
          trueFreedomOnlyInGoodAndJust := fun _ _ h => h
          evilDisobedienceIsAbuseAndSlavery := fun _ _ h => ⟨h, trivial⟩ }
      responsibility :=
        { responsibleToExtentVoluntary := fun _ a hv => by
            cases a <;> simp [canonicalFreedomSystem] at hv ⊢
          virtueKnowledgeAscesisEnhanceMastery := fun _ _ hd _ => hd }
      attenuation :=
        { factorsCanDiminishOrNullify := fun _ a hne => by
            cases a <;> simp [canonicalFreedomSystem, sampleRecordOf] at hne ⊢ <;> decide
          witnessDiminishableAndNullifiable :=
            ⟨⟨.pilgrim, .ignorantMisstep, List.Mem.head _, rfl⟩,
             ⟨.pilgrim, .coercedCompliance, List.Mem.head _, rfl⟩⟩ }
      voluntariness :=
        { directlyWilledIsImputable := fun _ a _ hvol => by
            cases a <;> simp [canonicalFreedomSystem, sampleRecordOf] at hvol ⊢
          paradigmOfMoralAccountability :=
            ⟨.pilgrim, .directTransgression,
              Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩, rfl, Or.inr (Or.inl rfl)⟩
          indirectVoluntarinessFromNegligence := fun _ a hvol _ => by
            cases a <;> simp [canonicalFreedomSystem, sampleRecordOf] at hvol ⊢ }
      toleratedEffect :=
        { effectCanBeToleratedUnwilled :=
            ⟨.pilgrim, sampleRescuerExhaustion, ⟨rfl, rfl⟩, rfl, rfl⟩
          unwilledBadEffectNotImputable := fun _ e _ hE hM hU => by
            change ¬ e.isImputable = true
            rw [tolerated_not_willed_unavoidable_not_imputable e hE hM hU]
            decide
          imputableRequiresForeseeabilityAndAvoidability := fun _ e hB hE hM => by
            change e.isImputable = true ↔ _
            unfold ToleratedEffectRecord.isImputable
            simp [hB, hE, hM] }
      socialRights :=
        { freedomIsRelational := fun _ _ hne _ _ => hne
          imagoDeiGroundsRecognitionRight := fun _ _ => trivial
          mutualDutyOfRespect := fun _ _ _ _ => trivial
          inalienableDignityRequirement := fun _ _ => trivial
          civilRecognitionWithinCommonGood := fun _ _ _ hlim => hlim }
      fall :=
        { limitedAndFallible := fun _ _ => trivial
          sinRefusalCausesServitude := fun _ _ => ⟨trivial, trivial, trivial⟩
          alienationAndHistoricalOppression :=
            ⟨fun _ _ => trivial, by
              intro h
              have hl := congrArg CreatorDomain.isInfinite h
              cases hl⟩ }
      threats :=
        { noRightToSayOrDoAnything := fun _ h => h
          rejectsSelfSufficientIndividualism := fun _ h => h
          violatedConditionsInjureMoralLife := fun _ h => ⟨h, h⟩
          deviatingFromMoralLawHarmsFreedom := fun _ _ _ =>
            ⟨trivial, trivial, trivial, trivial⟩ }
      liberation :=
        { crossRedeemsFromBondage := fun _ => ⟨trivial, trivial⟩
          setFreeInTruth := fun _ => ⟨trivial, trivial⟩
          spiritAndFilialLiberty := fun _ => ⟨fun _ => trivial, trivial⟩ }
      grace :=
        { graceIsNotRivalOfOrderedFreedom := fun _ _ h => h
          docilityGrowsInnerFreedom := fun _ _ => rfl
          spiritEducatesCollaboratorsAndPrayer := fun _ _ => ⟨trivial, trivial⟩ } }
  refine ⟨canonicalFreedomSystem, hBody, ?_, ⟨.pilgrim, .companion, ?_⟩,
    ⟨.charitableAid, .directTransgression, ?_⟩, hExh, hCrash, hMerit,
    body_entails_IB1743 hBody,
    body_entails_IB1744 hBody (fun _ _ h => h),
    body_entails_IB1745 hBody (fun _ _ h => h),
    body_entails_IB1746 hBody,
    body_entails_IB1747 hBody,
    body_entails_IB1748 hBody⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

end FormalCCC.BlindB.Pillar3.MansFreedom
