import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Blind Autoformalizer A (`Track A`) formalization of `P3_04_MansFreedom`:
- Body doctrine: `CCC 1730..1742`
- *In Brief* summary propositions (`B48`): `CCC 1743..1748`

Epistemically isolated from Track B, Adjudicated, Models, Mutants, and ImplicitPremises.
Grounded in `FormalCCC.Kernel.{Core, Ontology, Deontic, MoralLawExt}` with explicit
bridge hypotheses wherever *In Brief* wording or cross-cluster principles go beyond
the literal Body assertions of `CCC 1730..1742`.
-/

namespace FormalCCC.BlindA.Pillar3.MansFreedom

open FormalCCC.Kernel

/-! ### Auxiliary Inductive Domains for Article 3 (`CCC 1730..1748`) -/

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Factors capable of lessening or removing imputability and responsibility.
-/
inductive ImputabilityFactor where
  | ignorance
  | inadvertence
  | duress
  | fear
  | habit
  | inordinateAttachment
  | psychologicalOrSocial
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Graded degree of subjective imputability for a given act.
-/
inductive ImputabilityStatus where
  | full
  | diminished
  | nullified
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Distinction among direct willing, negligent indirect voluntariness, and unwilled tolerance.
-/
inductive VolitionMode where
  | directlyWilled
  | indirectlyVoluntaryNegligence
  | toleratedUnwilled
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
Disciplines and dispositions that strengthen the will's command over actions.
-/
inductive FreedomGrowthMeans where
  | virtueProgress
  | knowledgeOfGood
  | ascesis
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
Spheres of human liberty, highlighting moral and religious exercise.
-/
inductive FreedomMatterKind where
  | moralMatter
  | religiousMatter
  | civicMatter
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
Societal spheres whose just ordering supports legitimate exercise of liberty.
-/
inductive FreedomConditionDomain where
  | economic
  | social
  | political
  | cultural
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
Fourfold harm resulting when an agent turns away from the objective moral law.
-/
inductive DeviationConsequence where
  | violatesOwnFreedom
  | imprisonedWithinSelf
  | disruptsNeighborlyFellowship
  | rebelsAgainstDivineTruth
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
Sources of redemption and spiritual liberation described in Christology and pneumatology.
-/
inductive LiberationAgentKind where
  | christByCross
  | truthCommunion
  | holySpiritPresence
  deriving DecidableEq, Repr, BEq

/-! ### Body Doctrine Structure (`CCC 1730..1742`) -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Direct textual body doctrine for `CCC 1730..1742`.
Keeps `godBeatitude`, `sovereignGood`, and `ultimateGood` distinct, and keeps
`isDeliberate`, `isVoluntary`, and `properlyBelongsTo` separate so that any
terminological identification required for *In Brief* summaries appears strictly
as an explicit bridge structure.
-/
structure MansFreedomBodyDoctrine where
  Person : Type
  Act : Type
  Effect : Type
  GodEnd : Type
  CivilAuthority : Type
  GracePrompting : Type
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
  godBeatitude : GodEnd
  sovereignGood : GodEnd
  ultimateGood : GodEnd
  freedomRootedInReasonAndWill : Person → Prop
  canActOrNotAct : Person → Act → Prop
  canChooseThisOrThat : Person → Act → Act → Prop
  isDeliberate : Person → Act → Prop
  isVoluntary : Person → Act → Prop
  isProperlyHumanAct : Act → Prop
  properlyBelongsTo : Person → Act → Prop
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
  imputabilityOf : Person → Act → ImputabilityStatus
  factorAffects : Person → Act → ImputabilityFactor → Prop
  volitionModeOf : Person → Act → VolitionMode
  isImputable : Person → Act → Prop
  isNegligentAboutDuty : Person → Act → Prop
  effectWilledAsEndOrMeans : Person → Act → Effect → Prop
  effectIsBad : Effect → Prop
  effectIsTolerated : Person → Act → Effect → Prop
  effectIsForeseeable : Person → Effect → Prop
  agentCanAvoidEffect : Person → Effect → Prop
  effectIsImputable : Person → Act → Effect → Prop
  exercisedInRelations : Person → Prop
  naturalRightToBeRecognizedFree : Person → Prop
  owesMutualRespect : Person → Person → Prop
  inalienableRightInMatter : Person → FreedomMatterKind → Prop
  respectsCommonGoodAndPublicOrder : CivilAuthority → Person → Prop
  civilAuthorityProtectsRight : CivilAuthority → Person → Prop
  rightToSayOrDoAnything : Person → Prop
  selfSufficientEarthlyIndividualismValid : Prop
  conditionsViolated : FreedomConditionDomain → Prop
  moralLifeInjured : Prop
  temptsStrongAndWeakAgainstCharity : Prop
  deviatesFromMoralLaw : Person → Prop
  suffersDeviationConsequence : Person → DeviationConsequence → Prop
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
  accordsWithTrueAndGoodSense : Person → Prop
  graceIsRivalOfFreedom : Person → GracePrompting → Prop
  docilityToGrace : Person → Nat
  innerFreedomDegree : Person → Nat
  spiritEducatesFreeCollaborator : Person → Prop
  /-- @provenance ccc_id=1730 span=0..124 register=R1_ONTOLOGY -/
  rationalCreatedWithDignity :
    ∀ p : Person, isRational p → hasPersonDignity p ∧ ∃ a : Act, canInitiateAndControl p a
  /-- @provenance ccc_id=1730 span=124..317 register=R1_ONTOLOGY -/
  godWilledOwnCounsel :
    ∀ p : Person, isRational p →
      leftInOwnCounsel p ∧ seeksCreatorOfOwnAccord p ∧ attainsBlessedPerfectionByCleaving p
  /-- @provenance ccc_id=1730 span=317..412 register=R1_ONTOLOGY -/
  rationalLikeGodFreeMaster :
    ∀ p : Person, isRational p → isLikeGodByReason p ∧ hasFreeWill p ∧ isMasterOverActs p
  /-- @provenance ccc_id=1731 span=0..153 register=R3_DEONTIC -/
  freedomPowerFromReasonAndWill :
    ∀ p : Person, hasFreeWill p →
      freedomRootedInReasonAndWill p ∧
      ∃ a b : Act, canActOrNotAct p a ∧ canChooseThisOrThat p a b ∧
        isDeliberate p a ∧ isResponsibleFor p a
  /-- @provenance ccc_id=1731 span=153..335 register=R3_DEONTIC -/
  freedomShapesGrowsAndPerfectedInBeatitude :
    ∀ p : Person, hasFreeWill p →
      shapesOwnLife p ∧ growsInTruthAndGoodness p ∧
      (freedomDirectedToward p godBeatitude → freedomAttainsPerfection p)
  /-- @provenance ccc_id=1732 span=0..186 register=R3_DEONTIC -/
  preDefinitiveBindingAllowsChoice :
    ∀ p : Person, hasFreeWill p → ¬ boundDefinitivelyTo p ultimateGood → canChooseGoodOrEvil p
  /-- @provenance ccc_id=1732 span=186..311 register=R3_DEONTIC -/
  freedomMarksProperlyHumanActsAndEvaluation :
    ∀ (p : Person) (a : Act),
      hasFreeWill p → isDeliberate p a →
        isProperlyHumanAct a ∧ meritsPraiseOrBlame p a ∧ meritsRewardOrReproach p a
  /-- @provenance ccc_id=1733 span=0..115 register=R3_DEONTIC -/
  moreGoodIncreasesFreedom :
    ∀ p1 p2 : Person, goodActsCount p1 < goodActsCount p2 → freedomDegree p1 < freedomDegree p2
  /-- @provenance ccc_id=1733 span=46..115 register=R3_DEONTIC -/
  trueFreedomRequiresGoodAndJust :
    ∀ p : Person, isTrueFreedom p → inServiceOfGoodAndJust p
  /-- @provenance ccc_id=1733 span=115..219 register=R3_DEONTIC -/
  evilChoiceIsAbuseLeadingToSlavery :
    ∀ (p : Person) (a : Act),
      performedBy p a → isEvilAct a → abusesFreedom p a ∧ leadsToSlaveryOfSin p
  /-- @provenance ccc_id=1734 span=0..82 register=R3_DEONTIC -/
  responsibleWhenVoluntary :
    ∀ (p : Person) (a : Act), hasFreeWill p → isVoluntary p a → isResponsibleFor p a
  /-- @provenance ccc_id=1734 span=82..183 register=R3_DEONTIC -/
  growthMeansIncreaseMastery :
    ∀ (p1 p2 : Person) (m : FreedomGrowthMeans),
      ¬ exercisesMeans p1 m → exercisesMeans p2 m → masteryOfWill p1 < masteryOfWill p2
  /-- @provenance ccc_id=1735 span=0..197 register=R3_DEONTIC -/
  imputabilityFactorsDiminishOrNullify :
    ∀ (p : Person) (a : Act) (f : ImputabilityFactor),
      factorAffects p a f → imputabilityOf p a = .diminished ∨ imputabilityOf p a = .nullified
  /-- @provenance ccc_id=1736 span=0..294 register=R3_DEONTIC -/
  directlyWilledActIsImputable :
    ∀ (p : Person) (a : Act),
      volitionModeOf p a = .directlyWilled → isImputable p a
  /-- @provenance ccc_id=1736 span=294..486 register=R3_DEONTIC -/
  negligenceMakesIndirectlyVoluntary :
    ∀ (p : Person) (a : Act),
      isNegligentAboutDuty p a →
        volitionModeOf p a = .indirectlyVoluntaryNegligence ∧ isVoluntary p a
  /-- @provenance ccc_id=1737 span=0..112 register=R3_DEONTIC -/
  toleratedEffectWithoutWillingPossible :
    ∃ (p : Person) (a : Act) (e : Effect),
      effectIsTolerated p a e ∧ ¬ effectWilledAsEndOrMeans p a e
  /-- @provenance ccc_id=1737 span=112..263 register=R3_DEONTIC -/
  unwilledBadEffectNotImputable :
    ∀ (p : Person) (a : Act) (e : Effect),
      effectIsBad e → ¬ effectWilledAsEndOrMeans p a e → ¬ effectIsImputable p a e
  /-- @provenance ccc_id=1737 span=263..452 register=R3_DEONTIC -/
  imputableBadEffectMustBeForeseeableAndAvoidable :
    ∀ (p : Person) (a : Act) (e : Effect),
      effectIsBad e → effectIsImputable p a e →
        effectIsForeseeable p e ∧ agentCanAvoidEffect p e
  /-- @provenance ccc_id=1738 span=0..171 register=R3_DEONTIC -/
  freedomExercisedRelationallyWithNaturalRight :
    ∀ p : Person, madeInGodImage p →
      exercisedInRelations p ∧ naturalRightToBeRecognizedFree p
  /-- @provenance ccc_id=1738 span=171..218 register=R3_DEONTIC -/
  mutualDutyOfRespectHolds :
    ∀ p1 p2 : Person, madeInGodImage p1 → madeInGodImage p2 → owesMutualRespect p1 p2
  /-- @provenance ccc_id=1738 span=218..361 register=R3_DEONTIC -/
  inalienableMoralAndReligiousFreedomRight :
    ∀ p : Person, madeInGodImage p → hasPersonDignity p ∧
      inalienableRightInMatter p .moralMatter ∧ inalienableRightInMatter p .religiousMatter
  /-- @provenance ccc_id=1738 span=361..489 register=R3_DEONTIC -/
  civilAuthorityProtectsFreedomWithinOrder :
    ∀ (c : CivilAuthority) (p : Person),
      madeInGodImage p → respectsCommonGoodAndPublicOrder c p → civilAuthorityProtectsRight c p
  /-- @provenance ccc_id=1739 span=0..97 register=R1_ONTOLOGY -/
  freedomIsLimitedAndFallible :
    ∀ p : Person, freedomLimitedAndFallible p
  /-- @provenance ccc_id=1739 span=97..364 register=R1_ONTOLOGY -/
  primalSinEngendersSlaveryAndAlienation :
    humanityFreelySinned ∧ firstAlienationEngendersOthers ∧ historyAttestsOppressionFromAbuse
  /-- @provenance ccc_id=1740 span=0..94 register=R3_DEONTIC -/
  freedomNotRightToSayOrDoAll :
    ∀ p : Person, ¬ rightToSayOrDoAnything p
  /-- @provenance ccc_id=1740 span=94..274 register=R3_DEONTIC -/
  selfSufficientIndividualismFalse :
    ¬ selfSufficientEarthlyIndividualismValid
  /-- @provenance ccc_id=1740 span=274..587 register=R3_DEONTIC -/
  violatedConditionsInjureMoralLife :
    (∃ d : FreedomConditionDomain, conditionsViolated d) →
      moralLifeInjured ∧ temptsStrongAndWeakAgainstCharity
  /-- @provenance ccc_id=1740 span=587..764 register=R3_DEONTIC -/
  deviationFromMoralLawFourfoldHarm :
    ∀ (p : Person) (c : DeviationConsequence),
      deviatesFromMoralLaw p → suffersDeviationConsequence p c
  /-- @provenance ccc_id=1741 span=0..187 register=R1_ONTOLOGY -/
  christCrossWinsSalvationAndFreedom :
    ∀ p : Person, christWonSalvationByCross ∧ redeemedFromSinBondage p ∧ christSetFreeForFreedom p
  /-- @provenance ccc_id=1741 span=187..419 register=R1_ONTOLOGY -/
  truthSpiritAndFilialLiberty :
    ∀ p : Person,
      inCommunionWithFreeingTruth p ∧ hasHolySpirit p ∧
      hasSpiritualFreedom p ∧ hasLibertyOfChildrenOfGod p ∧
      (∀ k : LiberationAgentKind, liberationGroundActive p k)
  /-- @provenance ccc_id=1742 span=0..167 register=R1_ONTOLOGY -/
  graceNotRivalWhenAccordant :
    ∀ (p : Person) (g : GracePrompting),
      accordsWithTrueAndGoodSense p → ¬ graceIsRivalOfFreedom p g
  /-- @provenance ccc_id=1742 span=167..413 register=R1_ONTOLOGY -/
  docilityToGraceGrowsInnerFreedom :
    ∀ p1 p2 : Person, docilityToGrace p1 < docilityToGrace p2 →
      innerFreedomDegree p1 < innerFreedomDegree p2
  /-- @provenance ccc_id=1742 span=413..771 register=R1_ONTOLOGY -/
  spiritEducatesFreeCollaborators :
    ∀ p : Person, hasHolySpirit p → spiritEducatesFreeCollaborator p

/-! ### *In Brief* `B48` Target Propositions (`CCC 1743..1748`) -/

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
*In Brief* `CCC 1743`: rational creatures are entrusted to their own counsel to
seek their Creator freely and attain perfection by cleaving to Him.
-/
structure InBrief1743 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY -/
  entrustedToOwnCounselForCreator :
    ∀ p : M.Person, M.isRational p →
      M.leftInOwnCounsel p ∧ M.seeksCreatorOfOwnAccord p ∧ M.attainsBlessedPerfectionByCleaving p

/--
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
*In Brief* `CCC 1744`: freedom enables deliberate action on one's own initiative
and reaches perfection when directed toward God as sovereign Good.
-/
structure InBrief1744 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1744 span=0..98 register=R3_DEONTIC -/
  powerForDeliberateOwnActs :
    ∀ p : M.Person, M.hasFreeWill p →
      ∃ a : M.Act, M.canActOrNotAct p a ∧ M.isDeliberate p a
  /-- @provenance ccc_id=1744 span=98..175 register=R3_DEONTIC -/
  perfectedTowardSovereignGood :
    ∀ p : M.Person, M.hasFreeWill p →
      M.freedomDirectedToward p M.sovereignGood → M.freedomAttainsPerfection p

/--
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
*In Brief* `CCC 1745`: freedom marks properly human acts, grounds responsibility
for voluntary acts, and assigns deliberate acts as properly belonging to the agent.
-/
structure InBrief1745 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1745 span=0..43 register=R3_DEONTIC -/
  characterizesProperlyHumanActs :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.isProperlyHumanAct a
  /-- @provenance ccc_id=1745 span=43..122 register=R3_DEONTIC -/
  responsibleForVoluntaryActs :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isVoluntary p a → M.isResponsibleFor p a
  /-- @provenance ccc_id=1745 span=122..168 register=R3_DEONTIC -/
  deliberateActsProperlyBelongToAgent :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.properlyBelongsTo p a

/--
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
*In Brief* `CCC 1746`: ignorance, duress, fear, and psychological or social
conditions can lessen or eliminate imputability and responsibility.
-/
structure InBrief1746 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1746 span=0..150 register=R3_DEONTIC -/
  subsetFactorsDiminishOrNullify :
    ∀ (p : M.Person) (a : M.Act) (f : ImputabilityFactor),
      (f = .ignorance ∨ f = .duress ∨ f = .fear ∨ f = .psychologicalOrSocial) →
      M.factorAffects p a f →
        M.imputabilityOf p a = .diminished ∨ M.imputabilityOf p a = .nullified

/--
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
*In Brief* `CCC 1747`: moral and religious liberty is an inalienable requirement
of human dignity, yet confers no unrestricted license for any speech or deed.
-/
structure InBrief1747 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1747 span=0..129 register=R3_DEONTIC -/
  inalienableReligiousAndMoralRight :
    ∀ p : M.Person, M.madeInGodImage p →
      M.hasPersonDignity p ∧
      M.inalienableRightInMatter p .religiousMatter ∧
      M.inalienableRightInMatter p .moralMatter
  /-- @provenance ccc_id=1747 span=129..219 register=R3_DEONTIC -/
  doesNotEntailUnrestrictedLicense :
    ∀ p : M.Person, ¬ M.rightToSayOrDoAnything p

/--
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
*In Brief* `CCC 1748`: Pauline summary of liberation granted by Christ.
-/
structure InBrief1748 (M : MansFreedomBodyDoctrine) : Prop where
  /-- @provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY -/
  christSetsFreeForFreedom :
    ∀ p : M.Person, M.christSetFreeForFreedom p

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Full *In Brief* `B48` bundle for `CCC 1743..1748`.
-/
structure MansFreedomInBrief (M : MansFreedomBodyDoctrine) : Prop where
  ib1743 : InBrief1743 M
  ib1744 : InBrief1744 M
  ib1745 : InBrief1745 M
  ib1746 : InBrief1746 M
  ib1747 : InBrief1747 M
  ib1748 : InBrief1748 M

/-! ### Explicit Bridge Hypotheses (Anti-Smoothing Separation) -/

/--
@provenance ccc_id=1731 span=153..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=98..175 register=R3_DEONTIC
Lexical/metaphysical identification bridge: equates `1731`'s beatitude end with
`1744`'s sovereign Good designation (and optionally `1732`'s ultimate good).
-/
structure BeatitudeIsSovereignGoodBridge (M : MansFreedomBodyDoctrine) : Prop where
  beatitudeEqSovereignGood : M.godBeatitude = M.sovereignGood
  beatitudeEqUltimateGood : M.godBeatitude = M.ultimateGood

/--
@provenance ccc_id=1730 span=317..412 register=R1_ONTOLOGY
@provenance ccc_id=1734 span=0..82 register=R3_DEONTIC
@provenance ccc_id=1745 span=122..168 register=R3_DEONTIC
Attribution bridge for `CCC 1745`: links `1731`/`1732`'s deliberate-act mastery
with `1745`'s ownership predicate (`properlyBelongsTo`) and `1734`'s voluntariness.
-/
structure DeliberateActsVoluntaryBelongingBridge (M : MansFreedomBodyDoctrine) : Prop where
  deliberateIsVoluntary :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.isVoluntary p a
  deliberateProperlyBelongs :
    ∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.properlyBelongsTo p a

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1737 span=112..263 register=R3_DEONTIC
Cross-cluster bridge linking `MansFreedomBodyDoctrine` to `Kernel.HumanFreedom`,
`Kernel.MoralAct`, and `Kernel.DoubleEffectBoundary` (`CCC 1737 -> 2263`).
-/
structure FreedomMoralActBridge (M : MansFreedomBodyDoctrine) : Prop where
  authenticFreedomImpliesFreeWill :
    ∀ (p : M.Person) (hf : HumanFreedom), hf.isAuthenticExercise = true → M.hasFreeWill p
  doubleEffectBlocksBadEffectImputability :
    ∀ (p : M.Person) (a : M.Act) (e : M.Effect) (d : DoubleEffectBoundary),
      d.isAdmissible = true → M.effectIsBad e → ¬ M.effectWilledAsEndOrMeans p a e
  imputabilityModifierMatchesKernel :
    ∀ (p : M.Person) (a : M.Act) (ka : MoralAct),
      ka.evaluateSubjectiveCulpability = .nonImputable → M.imputabilityOf p a = .nullified

/--
@provenance ccc_id=1742 span=0..413 register=R1_ONTOLOGY
Cross-cluster bridge linking `1742`'s grace-freedom non-rivalry to
`Kernel.GraceFreeWillCooperation` and `Kernel.JustificationOrder` (`CCC 1742 -> 2002`).
-/
structure FreedomGraceCooperationBridge (M : MansFreedomBodyDoctrine) : Prop where
  canonicalJustificationYieldsAccord :
    ∀ (p : M.Person) (j : JustificationOrder),
      j.isCanonical = true → M.accordsWithTrueAndGoodSense p ∧ M.hasHolySpirit p

/--
@provenance ccc_id=1734 span=82..183 register=R3_DEONTIC
@provenance ccc_id=1740 span=587..764 register=R3_DEONTIC
Cross-cluster bridge linking `1734` (virtue/ascesis) and `1740` (moral law)
to `Kernel.VirtueHabit` and `Kernel.LawHierarchy` (`CCC 1734 -> 1804`, `1740 -> 1887`).
-/
structure FreedomVirtueAndLawBridge (M : MansFreedomBodyDoctrine) : Prop where
  canonicalVirtueSupportsProgress :
    ∀ (p : M.Person) (v : VirtueHabit),
      v.isCanonical = true → M.exercisesMeans p .virtueProgress
  unjustLawDoesNotBindTrueFreedom :
    ∀ (lh : LawHierarchy), lh.isCanonical = true → ¬ M.selfSufficientEarthlyIndividualismValid

/--
@provenance ccc_id=1739 span=97..364 register=R1_ONTOLOGY
External Pillar 1 reference bridge flagging `CCC 1739`'s pointers to `CCC 387, 401`
(primal sin and the fall of human liberty).
-/
structure FreedomOriginalSinBridge (M : MansFreedomBodyDoctrine) : Prop where
  primalFallRecordedInPillar1 :
    M.humanityFreelySinned ∧ M.firstAlienationEngendersOthers

/-! ### Direct and Bridge-Parameterized *In Brief* Entailment Theorems -/

/--
@provenance ccc_id=1730 span=124..317 register=R1_ONTOLOGY
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 1730` entails `InBrief1743`.
-/
theorem body_directly_entails_inBrief1743 (M : MansFreedomBodyDoctrine) :
    InBrief1743 M :=
  { entrustedToOwnCounselForCreator := M.godWilledOwnCounsel }

/--
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
Direct core of `InBrief1744` phrased strictly with `M.godBeatitude` from `CCC 1731`.
-/
theorem body_directly_entails_inBrief1744_core (M : MansFreedomBodyDoctrine) :
    (∀ p : M.Person, M.hasFreeWill p → ∃ a : M.Act, M.canActOrNotAct p a ∧ M.isDeliberate p a) ∧
    (∀ p : M.Person, M.hasFreeWill p →
      M.freedomDirectedToward p M.godBeatitude → M.freedomAttainsPerfection p) := by
  constructor
  · intro p hw
    rcases (M.freedomPowerFromReasonAndWill p hw).2 with ⟨a, _, hcan, _, hdel, _⟩
    exact ⟨a, hcan, hdel⟩
  · intro p hw hdir
    exact (M.freedomShapesGrowsAndPerfectedInBeatitude p hw).2.2 hdir

/--
@provenance ccc_id=1731 span=153..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
Bridge-parameterized entailment of `InBrief1744` via `BeatitudeIsSovereignGoodBridge`.
-/
theorem body_with_bridge_entails_inBrief1744 (M : MansFreedomBodyDoctrine)
    (b : BeatitudeIsSovereignGoodBridge M) :
    InBrief1744 M := by
  have hcore := body_directly_entails_inBrief1744_core M
  refine ⟨hcore.1, ?_⟩
  intro p hw hdir
  rw [← b.beatitudeEqSovereignGood] at hdir
  exact hcore.2 p hw hdir

/--
@provenance ccc_id=1732 span=186..311 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..82 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..122 register=R3_DEONTIC
Direct core of `InBrief1745` without equating deliberate acts with `properlyBelongsTo`.
-/
theorem body_directly_entails_inBrief1745_core (M : MansFreedomBodyDoctrine) :
    (∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isDeliberate p a → M.isProperlyHumanAct a) ∧
    (∀ (p : M.Person) (a : M.Act), M.hasFreeWill p → M.isVoluntary p a → M.isResponsibleFor p a) :=
  ⟨fun p a hw hdel => (M.freedomMarksProperlyHumanActsAndEvaluation p a hw hdel).1,
   M.responsibleWhenVoluntary⟩

/--
@provenance ccc_id=1730 span=317..412 register=R1_ONTOLOGY
@provenance ccc_id=1732 span=186..311 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..82 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
Bridge-parameterized entailment of `InBrief1745` via `DeliberateActsVoluntaryBelongingBridge`.
-/
theorem body_with_bridge_entails_inBrief1745 (M : MansFreedomBodyDoctrine)
    (b : DeliberateActsVoluntaryBelongingBridge M) :
    InBrief1745 M := by
  have hcore := body_directly_entails_inBrief1745_core M
  exact ⟨hcore.1, hcore.2, b.deliberateProperlyBelongs⟩

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 1735` entails `InBrief1746`.
-/
theorem body_directly_entails_inBrief1746 (M : MansFreedomBodyDoctrine) :
    InBrief1746 M :=
  { subsetFactorsDiminishOrNullify :=
      fun p a f _ haff => M.imputabilityFactorsDiminishOrNullify p a f haff }

/--
@provenance ccc_id=1738 span=218..361 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
Direct entailment (zero external bridges): `CCC 1738` and `1740` entail `InBrief1747`.
-/
theorem body_directly_entails_inBrief1747 (M : MansFreedomBodyDoctrine) :
    InBrief1747 M :=
  { inalienableReligiousAndMoralRight := fun p himg =>
      let h := M.inalienableMoralAndReligiousFreedomRight p himg
      ⟨h.1, h.2.2, h.2.1⟩
    doesNotEntailUnrestrictedLicense := M.freedomNotRightToSayOrDoAll }

/--
@provenance ccc_id=1741 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 1741` entails `InBrief1748`.
-/
theorem body_directly_entails_inBrief1748 (M : MansFreedomBodyDoctrine) :
    InBrief1748 M :=
  { christSetsFreeForFreedom := fun p => (M.christCrossWinsSalvationAndFreedom p).2.2 }

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Combined entailment of the full `B48` *In Brief* summary under the two explicit
terminological/attribution bridges.
-/
theorem body_with_bridges_entails_all_inBrief (M : MansFreedomBodyDoctrine)
    (b1 : BeatitudeIsSovereignGoodBridge M)
    (b2 : DeliberateActsVoluntaryBelongingBridge M) :
    MansFreedomInBrief M :=
  { ib1743 := body_directly_entails_inBrief1743 M
    ib1744 := body_with_bridge_entails_inBrief1744 M b1
    ib1745 := body_with_bridge_entails_inBrief1745 M b2
    ib1746 := body_directly_entails_inBrief1746 M
    ib1747 := body_directly_entails_inBrief1747 M
    ib1748 := body_directly_entails_inBrief1748 M }

/-! ### Derived Coherence & Cross-Kernel Theorems -/

/--
@provenance ccc_id=1737 span=263..452 register=R3_DEONTIC
Contrapositive foreseeability/avoidability rule: if a bad effect is either
unforeseeable or unavoidable by the agent, it is not imputable.
-/
theorem unforeseeable_or_unavoidable_bad_effect_not_imputable (M : MansFreedomBodyDoctrine)
    {p : M.Person} {a : M.Act} {e : M.Effect}
    (hbad : M.effectIsBad e)
    (hcond : ¬ M.effectIsForeseeable p e ∨ ¬ M.agentCanAvoidEffect p e) :
    ¬ M.effectIsImputable p a e := by
  intro himp
  have hfa := M.imputableBadEffectMustBeForeseeableAndAvoidable p a e hbad himp
  rcases hcond with h1 | h2
  · exact h1 hfa.1
  · exact h2 hfa.2

/--
@provenance ccc_id=1737 span=0..263 register=R3_DEONTIC
There exists an unwilled tolerated effect; whenever a tolerated effect is bad,
it remains non-imputable to the agent.
-/
theorem tolerated_unwilled_bad_effect_not_imputable (M : MansFreedomBodyDoctrine)
    {p : M.Person} {a : M.Act} {e : M.Effect}
    (hbad : M.effectIsBad e)
    (hunwilled : ¬ M.effectWilledAsEndOrMeans p a e) :
    ¬ M.effectIsImputable p a e :=
  M.unwilledBadEffectNotImputable p a e hbad hunwilled

/--
@provenance ccc_id=1733 span=46..219 register=R3_DEONTIC
Choosing an evil act constitutes an abuse of freedom and incurs servitude to sin,
which also separates from unrestricted license (`CCC 1740`).
-/
theorem evil_choice_is_abuse_and_bondage_not_license (M : MansFreedomBodyDoctrine)
    {p : M.Person} {a : M.Act}
    (hperf : M.performedBy p a) (hevil : M.isEvilAct a) :
    M.abusesFreedom p a ∧ M.leadsToSlaveryOfSin p ∧ ¬ M.rightToSayOrDoAnything p := by
  have h := M.evilChoiceIsAbuseLeadingToSlavery p a hperf hevil
  exact ⟨h.1, h.2, M.freedomNotRightToSayOrDoAll p⟩

/--
@provenance ccc_id=1738 span=218..489 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
Dignity-based moral and religious liberty coexists with civic protection within
public order and without conferring arbitrary license.
-/
theorem freedom_right_protected_within_order_without_license (M : MansFreedomBodyDoctrine)
    {c : M.CivilAuthority} {p : M.Person}
    (himg : M.madeInGodImage p)
    (hord : M.respectsCommonGoodAndPublicOrder c p) :
    M.inalienableRightInMatter p .moralMatter ∧
    M.inalienableRightInMatter p .religiousMatter ∧
    M.civilAuthorityProtectsRight c p ∧
    ¬ M.rightToSayOrDoAnything p := by
  have hr := M.inalienableMoralAndReligiousFreedomRight p himg
  exact ⟨hr.2.1, hr.2.2,
    M.civilAuthorityProtectsFreedomWithinOrder c p himg hord,
    M.freedomNotRightToSayOrDoAll p⟩

/--
@provenance ccc_id=1740 span=587..764 register=R3_DEONTIC
Deviating from the moral law simultaneously triggers all four listed consequences.
-/
theorem moral_law_deviation_implies_all_four_consequences (M : MansFreedomBodyDoctrine)
    {p : M.Person} (hdev : M.deviatesFromMoralLaw p) :
    M.suffersDeviationConsequence p .violatesOwnFreedom ∧
    M.suffersDeviationConsequence p .imprisonedWithinSelf ∧
    M.suffersDeviationConsequence p .disruptsNeighborlyFellowship ∧
    M.suffersDeviationConsequence p .rebelsAgainstDivineTruth :=
  ⟨M.deviationFromMoralLawFourfoldHarm p .violatesOwnFreedom hdev,
   M.deviationFromMoralLawFourfoldHarm p .imprisonedWithinSelf hdev,
   M.deviationFromMoralLawFourfoldHarm p .disruptsNeighborlyFellowship hdev,
   M.deviationFromMoralLawFourfoldHarm p .rebelsAgainstDivineTruth hdev⟩

/--
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
@provenance ccc_id=1741 span=187..419 register=R1_ONTOLOGY
When human freedom accords with the sense of true and good, grace is non-rival,
the Spirit forms free collaborators, and greater docility yields higher inner freedom.
-/
theorem grace_non_rival_and_spirit_educates (M : MansFreedomBodyDoctrine)
    {p1 p2 : M.Person} {g : M.GracePrompting}
    (hacc : M.accordsWithTrueAndGoodSense p1)
    (hdoc : M.docilityToGrace p1 < M.docilityToGrace p2) :
    ¬ M.graceIsRivalOfFreedom p1 g ∧
    M.innerFreedomDegree p1 < M.innerFreedomDegree p2 ∧
    M.spiritEducatesFreeCollaborator p1 := by
  have hsp : M.hasHolySpirit p1 := (M.truthSpiritAndFilialLiberty p1).2.1
  exact ⟨M.graceNotRivalWhenAccordant p1 g hacc,
    M.docilityToGraceGrowsInnerFreedom p1 p2 hdoc,
    M.spiritEducatesFreeCollaborators p1 hsp⟩

/--
@provenance ccc_id=1737 span=112..263 register=R3_DEONTIC
Cross-Kernel bridge theorem connecting `CCC 1737` with `Kernel.DoubleEffectBoundary`.
-/
theorem double_effect_admissible_blocks_bad_effect_imputability (M : MansFreedomBodyDoctrine)
    (b : FreedomMoralActBridge M)
    {p : M.Person} {a : M.Act} {e : M.Effect} {d : DoubleEffectBoundary}
    (hadm : d.isAdmissible = true) (hbad : M.effectIsBad e) :
    ¬ M.effectIsImputable p a e :=
  M.unwilledBadEffectNotImputable p a e hbad
    (b.doubleEffectBlocksBadEffectImputability p a e d hadm hbad)

/--
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Cross-Kernel bridge theorem linking `CCC 1742` with `Kernel.JustificationOrder`:
canonical justification guarantees non-rival grace, Spirit education, preceding
divine initiative, and free consent.
-/
theorem canonical_justification_yields_non_rival_freedom_and_merit (M : MansFreedomBodyDoctrine)
    (b : FreedomGraceCooperationBridge M)
    {p : M.Person} {g : M.GracePrompting} {j : JustificationOrder}
    (hcanon : j.isCanonical = true) :
    ¬ M.graceIsRivalOfFreedom p g ∧
    M.spiritEducatesFreeCollaborator p ∧
    j.cooperation.precedingDivineInitiative = true ∧
    j.cooperation.freedom.freeConsent = true := by
  have hacc := b.canonicalJustificationYieldsAccord p j hcanon
  have hmerit := merit_requires_preceding_grace_and_free_consent j hcanon
  exact ⟨M.graceNotRivalWhenAccordant p g hacc.1,
    M.spiritEducatesFreeCollaborators p hacc.2,
    hmerit.1, hmerit.2.2⟩

/--
@provenance ccc_id=1734 span=82..183 register=R3_DEONTIC
Cross-Kernel theorem linking `CCC 1734` growth in virtue with `Kernel.VirtueHabit`
origin separation (acquired vs. infused).
-/
theorem virtue_progress_keeps_origin_distinction (M : MansFreedomBodyDoctrine)
    (b : FreedomVirtueAndLawBridge M)
    {p : M.Person} {v : VirtueHabit} (hcanon : v.isCanonical = true) :
    M.exercisesMeans p .virtueProgress ∧
    v.originOf v.cardinalExemplar ≠ v.originOf v.theologicalExemplar :=
  ⟨b.canonicalVirtueSupportsProgress p v hcanon,
   (virtue_cardinal_vs_theological_distinct v).2⟩

/--
@provenance ccc_id=1740 span=94..274 register=R3_DEONTIC
Cross-Kernel theorem pairing `CCC 1740`'s anti-individualism with `Kernel.LawHierarchy`
level distinctness.
-/
theorem law_hierarchy_rejects_self_sufficient_individualism (M : MansFreedomBodyDoctrine)
    (b : FreedomVirtueAndLawBridge M)
    {lh : LawHierarchy} (hcanon : lh.isCanonical = true) :
    ¬ M.selfSufficientEarthlyIndividualismValid ∧
    lh.eternalLaw ≠ lh.naturalLaw ∧
    lh.naturalLaw ≠ lh.oldLaw ∧
    lh.oldLaw ≠ lh.newLaw :=
  let hdist := lawHierarchy_distinct_levels lh
  ⟨b.unjustLawDoesNotBindTrueFreedom lh hcanon, hdist.1, hdist.2.1, hdist.2.2.1⟩

/-! ### Constructive Finite Witnesses & Bridge-Necessity Proofs -/

private inductive SamplePerson where
  | alice
  | bob
  | caregiver
  | negligentDriver
  deriving DecidableEq, Repr, BEq

private inductive SampleAct where
  | charitableAid
  | disobedientChoice
  | negligentDriving
  | careForSickChild
  deriving DecidableEq, Repr, BEq

private inductive SampleEffect where
  | exhaustion
  | collisionHarm
  | rescueInjury
  deriving DecidableEq, Repr, BEq

private inductive SampleGodEnd where
  | beatitudeEnd
  | sovereignGoodEnd
  | ultimateGoodEnd
  deriving DecidableEq, Repr, BEq

private inductive SampleAuthority where
  | justCouncil
  deriving DecidableEq, Repr, BEq

private inductive SampleGrace where
  | interiorPrompting
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Unsmoothed constructive witness for `MansFreedomBodyDoctrine`:
- Distinct persons and acts model growth in virtue/docility, abuse/slavery,
  negligence, and tolerated unwilled effects.
- Deliberately separates `beatitudeEnd ≠ sovereignGoodEnd` and omits
  `properlyBelongsTo` on `disobedientChoice` to verify that `InBrief1744` and
  `InBrief1745` genuinely depend on their explicit bridge hypotheses.
-/
private def canonicalMansFreedomWitness : MansFreedomBodyDoctrine where
  Person := SamplePerson
  Act := SampleAct
  Effect := SampleEffect
  GodEnd := SampleGodEnd
  CivilAuthority := SampleAuthority
  GracePrompting := SampleGrace
  isRational := fun _ => True
  hasPersonDignity := fun _ => True
  madeInGodImage := fun _ => True
  leftInOwnCounsel := fun _ => True
  canInitiateAndControl := fun _ a => a = .charitableAid
  seeksCreatorOfOwnAccord := fun _ => True
  attainsBlessedPerfectionByCleaving := fun _ => True
  isLikeGodByReason := fun _ => True
  hasFreeWill := fun _ => True
  isMasterOverActs := fun _ => True
  godBeatitude := .beatitudeEnd
  sovereignGood := .sovereignGoodEnd
  ultimateGood := .ultimateGoodEnd
  freedomRootedInReasonAndWill := fun _ => True
  canActOrNotAct := fun _ a => a = .charitableAid ∨ a = .careForSickChild
  canChooseThisOrThat := fun _ a b => a = .charitableAid ∧ b = .disobedientChoice
  isDeliberate := fun _ a => a = .charitableAid ∨ a = .disobedientChoice
  isVoluntary := fun p a =>
    a = .charitableAid ∨ (p = .negligentDriver ∧ a = .negligentDriving)
  isProperlyHumanAct := fun a => a = .charitableAid ∨ a = .disobedientChoice
  properlyBelongsTo := fun _ a => a = .charitableAid
  isResponsibleFor := fun p a =>
    a = .charitableAid ∨ a = .disobedientChoice ∨
    (p = .negligentDriver ∧ a = .negligentDriving)
  shapesOwnLife := fun _ => True
  growsInTruthAndGoodness := fun _ => True
  freedomDirectedToward := fun p g =>
    (p = .alice ∧ g = .beatitudeEnd) ∨ (p = .bob ∧ g = .sovereignGoodEnd)
  freedomAttainsPerfection := fun p => p = .alice
  boundDefinitivelyTo := fun _ _ => False
  canChooseGoodOrEvil := fun _ => True
  meritsPraiseOrBlame := fun _ a => a = .charitableAid ∨ a = .disobedientChoice
  meritsRewardOrReproach := fun _ a => a = .charitableAid ∨ a = .disobedientChoice
  isGoodAct := fun a => a = .charitableAid ∨ a = .careForSickChild
  isEvilAct := fun a => a = .disobedientChoice
  performedBy := fun p a =>
    (p = .alice ∧ a = .charitableAid) ∨
    (p = .bob ∧ a = .disobedientChoice) ∨
    (p = .caregiver ∧ a = .careForSickChild) ∨
    (p = .negligentDriver ∧ a = .negligentDriving)
  isTrueFreedom := fun p => p = .alice
  inServiceOfGoodAndJust := fun p => p = .alice
  abusesFreedom := fun p a => p = .bob ∧ a = .disobedientChoice
  leadsToSlaveryOfSin := fun p => p = .bob
  freedomDegree := fun
    | .alice => 3
    | .caregiver => 2
    | .bob => 1
    | .negligentDriver => 0
  goodActsCount := fun
    | .alice => 3
    | .caregiver => 2
    | .bob => 1
    | .negligentDriver => 0
  masteryOfWill := fun
    | .alice => 2
    | .caregiver => 2
    | .bob => 0
    | .negligentDriver => 0
  exercisesMeans := fun p _ => p = .alice ∨ p = .caregiver
  imputabilityOf := fun p a =>
    if p = .bob ∧ a = .disobedientChoice then .diminished else .full
  factorAffects := fun p a _ => p = .bob ∧ a = .disobedientChoice
  volitionModeOf := fun p a =>
    if p = .negligentDriver ∧ a = .negligentDriving then .indirectlyVoluntaryNegligence
    else if p = .caregiver ∧ a = .careForSickChild then .toleratedUnwilled
    else .directlyWilled
  isImputable := fun p a => ¬ (p = .caregiver ∧ a = .careForSickChild)
  isNegligentAboutDuty := fun p a => p = .negligentDriver ∧ a = .negligentDriving
  effectWilledAsEndOrMeans := fun p a e =>
    p = .negligentDriver ∧ a = .negligentDriving ∧ e = .collisionHarm
  effectIsBad := fun e => e = .collisionHarm ∨ e = .rescueInjury
  effectIsTolerated := fun p a e =>
    p = .caregiver ∧ a = .careForSickChild ∧ e = .exhaustion
  effectIsForeseeable := fun p e => p = .negligentDriver ∧ e = .collisionHarm
  agentCanAvoidEffect := fun p e => p = .negligentDriver ∧ e = .collisionHarm
  effectIsImputable := fun p a e =>
    p = .negligentDriver ∧ a = .negligentDriving ∧ e = .collisionHarm
  exercisedInRelations := fun _ => True
  naturalRightToBeRecognizedFree := fun _ => True
  owesMutualRespect := fun _ _ => True
  inalienableRightInMatter := fun _ m => m = .moralMatter ∨ m = .religiousMatter
  respectsCommonGoodAndPublicOrder := fun _ _ => True
  civilAuthorityProtectsRight := fun _ _ => True
  rightToSayOrDoAnything := fun _ => False
  selfSufficientEarthlyIndividualismValid := False
  conditionsViolated := fun _ => False
  moralLifeInjured := False
  temptsStrongAndWeakAgainstCharity := False
  deviatesFromMoralLaw := fun p => p = .bob
  suffersDeviationConsequence := fun p _ => p = .bob
  freedomLimitedAndFallible := fun _ => True
  humanityFreelySinned := True
  firstAlienationEngendersOthers := True
  historyAttestsOppressionFromAbuse := True
  christWonSalvationByCross := True
  redeemedFromSinBondage := fun _ => True
  christSetFreeForFreedom := fun _ => True
  inCommunionWithFreeingTruth := fun _ => True
  hasHolySpirit := fun _ => True
  hasSpiritualFreedom := fun _ => True
  hasLibertyOfChildrenOfGod := fun _ => True
  liberationGroundActive := fun _ _ => True
  accordsWithTrueAndGoodSense := fun p => p = .alice ∨ p = .caregiver
  graceIsRivalOfFreedom := fun _ _ => False
  docilityToGrace := fun
    | .alice => 3
    | .caregiver => 2
    | .bob => 1
    | .negligentDriver => 0
  innerFreedomDegree := fun
    | .alice => 3
    | .caregiver => 2
    | .bob => 1
    | .negligentDriver => 0
  spiritEducatesFreeCollaborator := fun _ => True
  rationalCreatedWithDignity := fun _ _ => ⟨trivial, .charitableAid, rfl⟩
  godWilledOwnCounsel := fun _ _ => ⟨trivial, trivial, trivial⟩
  rationalLikeGodFreeMaster := fun _ _ => ⟨trivial, trivial, trivial⟩
  freedomPowerFromReasonAndWill := fun _ _ =>
    ⟨trivial, .charitableAid, .disobedientChoice, Or.inl rfl, ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl⟩
  freedomShapesGrowsAndPerfectedInBeatitude := by
    intro p _
    refine ⟨trivial, trivial, ?_⟩
    intro hdir
    rcases hdir with ⟨hp, _⟩ | ⟨_, hg⟩
    · exact hp
    · cases hg
  preDefinitiveBindingAllowsChoice := fun _ _ _ => trivial
  freedomMarksProperlyHumanActsAndEvaluation := fun _ _ _ hdel => ⟨hdel, hdel, hdel⟩
  moreGoodIncreasesFreedom := fun _ _ hlt => hlt
  trueFreedomRequiresGoodAndJust := fun _ hp => hp
  evilChoiceIsAbuseLeadingToSlavery := by
    intro p a hperf hevil
    subst hevil
    rcases hperf with ⟨_, h⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact ⟨⟨hp, rfl⟩, hp⟩
    · cases h
    · cases h
  responsibleWhenVoluntary := by
    intro p a _ hvol
    rcases hvol with h | ⟨hp, ha⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hp, ha⟩)
  growthMeansIncreaseMastery := by
    intro p1 p2 _ h1 h2
    cases p1 <;> cases p2 <;> simp_all
  imputabilityFactorsDiminishOrNullify := by
    intro p a _ haff
    left
    simp [haff]
  directlyWilledActIsImputable := by
    intro p a hmode
    intro hcg
    simp [hcg] at hmode
  negligenceMakesIndirectlyVoluntary := by
    intro p a hneg
    rcases hneg with ⟨hp, ha⟩
    subst hp; subst ha
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  toleratedEffectWithoutWillingPossible := by
    refine ⟨.caregiver, .careForSickChild, .exhaustion, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro ⟨_, _, he⟩
    cases he
  unwilledBadEffectNotImputable := fun _ _ _ _ hunwilled himp => hunwilled himp
  imputableBadEffectMustBeForeseeableAndAvoidable := fun _ _ _ _ himp => ⟨⟨himp.1, himp.2.2⟩, ⟨himp.1, himp.2.2⟩⟩
  freedomExercisedRelationallyWithNaturalRight := fun _ _ => ⟨trivial, trivial⟩
  mutualDutyOfRespectHolds := fun _ _ _ _ => trivial
  inalienableMoralAndReligiousFreedomRight := fun _ _ =>
    ⟨trivial, Or.inl rfl, Or.inr rfl⟩
  civilAuthorityProtectsFreedomWithinOrder := fun _ _ _ _ => trivial
  freedomIsLimitedAndFallible := fun _ => trivial
  primalSinEngendersSlaveryAndAlienation := ⟨trivial, trivial, trivial⟩
  freedomNotRightToSayOrDoAll := fun _ h => h
  selfSufficientIndividualismFalse := fun h => h
  violatedConditionsInjureMoralLife := fun ⟨_, hd⟩ => False.elim hd
  deviationFromMoralLawFourfoldHarm := fun _ _ hdev => hdev
  christCrossWinsSalvationAndFreedom := fun _ => ⟨trivial, trivial, trivial⟩
  truthSpiritAndFilialLiberty := fun _ =>
    ⟨trivial, trivial, trivial, trivial, fun _ => trivial⟩
  graceNotRivalWhenAccordant := fun _ _ _ h => h
  docilityToGraceGrowsInnerFreedom := fun _ _ hlt => hlt
  spiritEducatesFreeCollaborators := fun _ _ => trivial

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1744 span=98..175 register=R3_DEONTIC
@provenance ccc_id=1745 span=122..168 register=R3_DEONTIC
Non-triviality and Anti-Smoothing check on `canonicalMansFreedomWitness`:
- Distinct persons and acts inhabit the model;
- All four direct *In Brief* summaries (`1743`, `1746`, `1747`, `1748`) hold with zero bridges;
- `InBrief1744` and `InBrief1745` genuinely FAIL without their explicit bridge hypotheses.
-/
theorem canonicalMansFreedomWitness_nontrivial_and_unsmoothed :
    (SamplePerson.alice ≠ SamplePerson.bob ∧
     SampleAct.charitableAid ≠ SampleAct.disobedientChoice ∧
     SampleEffect.exhaustion ≠ SampleEffect.collisionHarm) ∧
    (InBrief1743 canonicalMansFreedomWitness ∧
     InBrief1746 canonicalMansFreedomWitness ∧
     InBrief1747 canonicalMansFreedomWitness ∧
     InBrief1748 canonicalMansFreedomWitness) ∧
    ¬ InBrief1744 canonicalMansFreedomWitness ∧
    ¬ InBrief1745 canonicalMansFreedomWitness := by
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨body_directly_entails_inBrief1743 canonicalMansFreedomWitness,
     body_directly_entails_inBrief1746 canonicalMansFreedomWitness,
     body_directly_entails_inBrief1747 canonicalMansFreedomWitness,
     body_directly_entails_inBrief1748 canonicalMansFreedomWitness⟩, ?_, ?_⟩
  · intro h1744
    have hperf : SamplePerson.bob = SamplePerson.alice :=
      h1744.perfectedTowardSovereignGood .bob trivial (Or.inr ⟨rfl, rfl⟩)
    cases hperf
  · intro h1745
    have hbel : SampleAct.disobedientChoice = SampleAct.charitableAid :=
      h1745.deliberateActsProperlyBelongToAgent .bob .disobedientChoice trivial (Or.inr rfl)
    cases hbel

/--
@provenance ccc_id=1731 span=153..335 register=R3_DEONTIC
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
Bridged witness satisfying both explicit bridge structures and therefore
all six `B48` *In Brief* propositions (`CCC 1743..1748`).
-/
private def bridgedMansFreedomWitness : MansFreedomBodyDoctrine :=
  { canonicalMansFreedomWitness with
    sovereignGood := .beatitudeEnd
    ultimateGood := .beatitudeEnd
    isVoluntary := fun p a =>
      a = .charitableAid ∨ a = .disobedientChoice ∨
      (p = .negligentDriver ∧ a = .negligentDriving)
    freedomDirectedToward := fun p g => p = .alice ∧ g = .beatitudeEnd
    properlyBelongsTo := fun _ a => a = .charitableAid ∨ a = .disobedientChoice
    freedomShapesGrowsAndPerfectedInBeatitude := by
      intro p _
      exact ⟨trivial, trivial, fun h => h.1⟩
    responsibleWhenVoluntary := by
      intro p a _ hvol
      exact hvol
    negligenceMakesIndirectlyVoluntary := by
      intro p a hneg
      rcases hneg with ⟨hp, ha⟩
      subst hp; subst ha
      exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ }

theorem bridgedMansFreedomWitness_satisfies_all_inBrief :
    MansFreedomInBrief bridgedMansFreedomWitness :=
  body_with_bridges_entails_all_inBrief
    bridgedMansFreedomWitness
    { beatitudeEqSovereignGood := rfl
      beatitudeEqUltimateGood := rfl }
    { deliberateIsVoluntary := fun _ _ _ hdel => by
        rcases hdel with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      deliberateProperlyBelongs := fun _ _ _ hdel => hdel }

end FormalCCC.BlindA.Pillar3.MansFreedom
