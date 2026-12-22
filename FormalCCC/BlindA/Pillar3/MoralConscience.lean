import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3 Cluster
`P3_07_MoralConscience` (`CCC 1776..1802`, Article 6: Moral Conscience):
- Body doctrine (`R3_DEONTIC`): `CCC 1776..1784` and `CCC 1786..1794`
- Pastoral formation guide (`R4_PASTORAL`): `CCC 1785`
- *In Brief* summary propositions (`B51`): `CCC 1795..1801` (`R3_DEONTIC`) and `CCC 1802` (`R4_PASTORAL`)

Distinct duplicate-SHA handling (`T1-F11-06`):
- `CCC 1786` (`isInBrief = false`, length `182`) and `CCC 1799` (`isInBrief = true`, length `182`)
  share an identical normalized text hash, yet occupy separate structural nodes, separate
  provenance declarations, and distinct semantic obligations/entailments.

Epistemically isolated Track A formalization grounded solely in
`FormalCCC.Kernel.{Core,Deontic,MoralLawExt,Pastoral}` and `FormalCCC.Structure.Pillar3`.
-/

namespace FormalCCC.BlindA.Pillar3.MoralConscience

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural Anchors, Duplicate-SHA Distinction (`1786` vs `1799`), and `R4_PASTORAL` Nodes -/

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Structural paragraph node for `CCC 1785` projected from `FormalCCC.Structure.p3Chunk01`.
-/
def node1785 : ParagraphNode := p3Chunk01[44]'(by decide)

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Structural paragraph node for Body paragraph `CCC 1786` (`isInBrief = false`).
-/
def node1786 : ParagraphNode := p3Chunk01[45]'(by decide)

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Structural paragraph node for *In Brief* paragraph `CCC 1799` (`isInBrief = true`).
-/
def node1799 : ParagraphNode := p3Chunk02[8]'(by decide)

/--
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Structural paragraph node for *In Brief* pastoral paragraph `CCC 1802` (`isInBrief = true`).
-/
def node1802 : ParagraphNode := p3Chunk02[11]'(by decide)

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 1785` (formation resources in faith, prayer,
Scripture, the Cross, Spirit gifts, counsel, and ecclesial guidance) to its verified metadata.
-/
def pastoralAnchor1785 : PastoralAnchor :=
  { node := node1785
    span := { cccId := 1785, spanStart := 0, spanEnd := 348, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Scriptural/conciliar anchor refining `pastoralAnchor1785` via `node1785`'s verified footnotes.
-/
def formationResourceAnchor1785 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1785
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding *In Brief* `CCC 1802` (receiving Scripture through
faith, prayer, and lived practice as moral formation) to its verified metadata.
-/
def pastoralAnchor1802 : PastoralAnchor :=
  { node := node1802
    span := { cccId := 1802, spanStart := 0, spanEnd := 148, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Structural record linking Body pastoral guidance (`1785`) and its *In Brief* summary (`1802`)
via non-vacuous structural anchors and cross-references.
-/
structure PastoralFormationBridge where
  bodyAnchor : PastoralAnchor
  inBriefAnchor : PastoralAnchor
  bodyIs1785 : bodyAnchor.node.cccId = 1785
  inBriefIs1802 : inBriefAnchor.node.cccId = 1802
  bodyNotInBrief : bodyAnchor.node.isInBrief = false
  inBriefFlagSet : inBriefAnchor.node.isInBrief = true
  summarizesBody : 1785 ∈ inBriefAnchor.node.summarizesBodyIds
  listedInBodySummary : 1802 ∈ bodyAnchor.node.summarizedByInBriefIds
  bodyHasMagisterialRef : 890 ∈ bodyAnchor.node.marginCrossRefs

/-- Concrete verified instance connecting `pastoralAnchor1785` and `pastoralAnchor1802`. -/
def verifiedPastoralFormationBridge : PastoralFormationBridge :=
  { bodyAnchor := pastoralAnchor1785
    inBriefAnchor := pastoralAnchor1802
    bodyIs1785 := rfl
    inBriefIs1802 := rfl
    bodyNotInBrief := rfl
    inBriefFlagSet := rfl
    summarizesBody := by decide
    listedInBodySummary := by decide
    bodyHasMagisterialRef := by decide }

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Distinctness theorem for `T1-F11-06`: `CCC 1786` and `CCC 1799` carry identical text SHA-256
and byte length (`182`), yet remain distinct structural nodes separated by ID and `isInBrief`.
-/
theorem node1786_and_node1799_distinct_despite_same_sha :
    node1786.textSha256 = node1799.textSha256 ∧
    node1786.charLength = 182 ∧
    node1799.charLength = 182 ∧
    node1786.cccId = 1786 ∧
    node1799.cccId = 1799 ∧
    node1786.cccId ≠ node1799.cccId ∧
    node1786.isInBrief = false ∧
    node1799.isInBrief = true ∧
    1786 ∈ node1799.summarizesBodyIds ∧
    1799 ∈ node1786.summarizedByInBriefIds ∧
    node1786 ≠ node1799 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide, by decide, ?_⟩
  intro h
  have hid : node1786.cccId = node1799.cccId := congrArg ParagraphNode.cccId h
  exact (by decide : (1786 : Nat) ≠ 1799) hid

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Non-vacuous bounds and footnote verification for both `R4_PASTORAL` anchors in `1776..1802`.
-/
theorem pastoral_anchors_valid_and_distinct :
    pastoralAnchor1785.node.cccId = 1785 ∧
    pastoralAnchor1802.node.cccId = 1802 ∧
    pastoralAnchor1785.node.cccId ≠ pastoralAnchor1802.node.cccId ∧
    pastoralAnchor1785.span.spanEnd = 348 ∧
    pastoralAnchor1802.span.spanEnd = 148 ∧
    formationResourceAnchor1785.disposesToOpenReception = true := by
  exact ⟨rfl, rfl, by decide, rfl, rfl, rfl⟩

/-! ### 2. Domain Enumerations for Article 6 (`CCC 1776..1802`) -/

/--
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
Temporal stance of a concrete act evaluated by practical conscience (`CCC 1778, 1780`).
-/
inductive ActTemporalMode where
  | prospective
  | ongoing
  | completed
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
Three sequential operations internal to moral conscience (`CCC 1780`).
-/
inductive ConscienceOperation where
  | synderesisPrinciplePerception
  | practicalCircumstanceDiscernment
  | concreteActJudgment
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Binary classification of a moral-choice judgment (`CCC 1786`, Body entry).
-/
inductive BodyChoiceVerdict where
  | rightPerReasonAndDivineLaw
  | erroneousDepartingFromLaw
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Binary classification of a moral-choice judgment (`CCC 1799`, *In Brief* entry).
-/
inductive InBriefChoiceVerdict where
  | rightJudgmentAligned
  | erroneousJudgmentDeparted
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
Universal precepts invariant across every moral decision scenario (`CCC 1789`).
-/
inductive UniversalMoralRule where
  | neverDoEvilForGoodResult
  | goldenRuleReciprocity
  | respectNeighborConscienceAndAvoidScandal
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1784 span=0..433 register=R3_DEONTIC
Defects cured or averted by lifelong virtuous education of conscience (`CCC 1784`).
-/
inductive FormationHazard where
  | fear
  | selfishnessAndPride
  | guiltResentment
  | complacency
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Epistemic fault category behind an erroneous conscience judgment (`CCC 1791, 1793`).
-/
inductive IgnoranceKind where
  | noneRightJudgment
  | invincibleNonCulpable
  | culpableNegligenceOrHabit
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
Sources producing erroneous judgments in moral conduct (`CCC 1792`).
-/
inductive ErrorSourceKind where
  | ignoranceOfChristAndGospel
  | badExampleFromOthers
  | enslavementToPassions
  | mistakenConscienceAutonomy
  | rejectionOfEcclesialAuthority
  | lackOfConversionAndCharity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Guiding aids named in the pastoral formation account (`CCC 1785`).
-/
inductive FormationAidKind where
  | wordOfGodInFaithAndPrayer
  | examinationBeforeCross
  | giftsOfHolySpirit
  | witnessAndAdviceOfOthers
  | authoritativeChurchTeaching
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1788 span=0..212 register=R3_DEONTIC
Discernment aids invoked under uncertainty (`CCC 1788`).
-/
inductive DiscernmentAidKind where
  | experienceAndSignsOfTimes
  | virtueOfPrudence
  | competentCounsel
  | holySpiritAndGifts
  deriving DecidableEq, Repr, BEq

/-! ### 3. Body Doctrine Structure (`CCC 1776..1784`, `1786..1794`) -/

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Body doctrine specification for Article 6 (`P3_07_MoralConscience`, `CCC 1776..1794`,
excluding pastoral `1785` which is anchored non-vacuously via `pastoralAnchor1785`).
Every field preserves literal Body scope without sneaking in *In Brief* strengthenings.
-/
structure ConscienceBodyDoctrine where
  Person : Type
  Act : Type
  Judgment : Type
  Rule : Type
  Situation : Type
  -- Core predicates
  hasInteriorLawFromGod : Person → Prop
  selfImposedInteriorLaw : Person → Prop
  mustObeyInteriorLaw : Person → Prop
  callsToGoodAndAvoidEvil : Person → Prop
  isSecretCoreSanctuaryWithGod : Person → Prop
  hearsDivineVoiceInDepths : Person → Prop
  approvesGoodChoice : Person → Act → Prop
  denouncesEvilChoice : Person → Act → Prop
  isGoodAct : Act → Prop
  isEvilAct : Act → Prop
  bearsWitnessToTruthOfSupremeGood : Judgment → Prop
  welcomesCommandments : Judgment → Prop
  prudentListenerHearsGod : Person → Judgment → Prop
  isJudgmentOfReason : Judgment → Prop
  actTemporalMode : Act → ActTemporalMode
  recognizesMoralQuality : Judgment → Act → Prop
  personKnowsJustAndRight : Person → Act → Prop
  obligedToFollow : Person → Act → Prop
  perceivesDivineLawVia : Person → Judgment → Prop
  conveysDutyAndResponsibility : Judgment → Prop
  sufficientlyPresentToSelf : Person → Prop
  canHearAndFollowConscience : Person → Prop
  seesGodAsWitness : Person → Prop
  dignityRequiresUprightConscience : Person → Prop
  includesOperation : Judgment → ConscienceOperation → Prop
  isPrudentJudgment : Judgment → Prop
  recognizesMoralGoodTruthConcretely : Judgment → Prop
  isPrudentPerson : Person → Prop
  choosesInConformity : Person → Judgment → Prop
  assumesResponsibility : Person → Act → Prop
  committedEvil : Person → Act → Prop
  justJudgmentWitnessesUniversalGoodAndParticularEvil : Person → Act → Judgment → Prop
  verdictIsPledgeOfHopeAndMercy : Judgment → Prop
  callsToForgivenessGoodAndGraceVirtue : Judgment → Prop
  hasRightToActInConscienceFreely : Person → Prop
  forcedAgainstConscience : Person → Prop
  preventedFromActingPerConscience : Person → Prop
  religiousMatter : Act → Prop
  isWellFormed : Judgment → Prop
  isUprightAndTruthful : Judgment → Prop
  accordingToReason : Judgment → Prop
  conformsToTrueGoodWilledByCreator : Judgment → Prop
  educationIndispensable : Person → Prop
  subjectToNegativeInfluencesAndTemptation : Person → Prop
  educationIsLifelong : Person → Prop
  awakensChildToInteriorLaw : Person → Prop
  teachesVirtue : Person → Prop
  preventsOrCuresHazard : Person → FormationHazard → Prop
  guaranteesFreedomAndPeaceOfHeart : Person → Prop
  -- 1786 (Body only; distinct from 1799)
  choiceVerdictBody : Judgment → BodyChoiceVerdict
  accordsWithReasonAndDivineLaw : Judgment → Prop
  departsFromReasonAndDivineLaw : Judgment → Prop
  -- 1787..1789
  difficultSituation : Situation → Prop
  mustSeekRightAndDiscernDivineWill : Person → Situation → Prop
  usesDiscernmentAid : Person → Situation → DiscernmentAidKind → Prop
  appliesInEveryCase : UniversalMoralRule → Prop
  evilAsMeansForGood : Act → Prop
  respectsNeighborConscience : Person → Person → Prop
  causesBrotherToStumble : Person → Person → Prop
  -- 1790..1794
  actJudgment : Act → Judgment
  isCertainJudgment : Judgment → Prop
  obeysJudgment : Person → Judgment → Prop
  deliberatelyActsAgainst : Person → Judgment → Prop
  condemnsSelf : Person → Prop
  ignoranceKind : Judgment → IgnoranceKind
  hasErrorSource : Judgment → ErrorSourceKind → Prop
  evilImputableToPerson : Person → Act → Prop
  objectiveEvilPrivationDisorder : Act → Prop
  mustWorkToCorrectErrors : Person → Judgment → Prop
  enlightenedByTrueFaith : Judgment → Prop
  isGoodAndPureConscience : Judgment → Prop
  charityFromPureHeartGoodConscienceSincereFaith : Person → Judgment → Prop
  prevailingCorrectConscience : Person → Judgment → Prop
  turnsFromBlindChoiceToObjectiveStandards : Person → Prop

  -- Structural propositional constraints (packaged in record, no global postulates)
  /-- @provenance ccc_id=1776 span=0..404 register=R3_DEONTIC -/
  c1776_interiorLawNotSelfImposed :
    ∀ p, hasInteriorLawFromGod p ∧ ¬ selfImposedInteriorLaw p ∧ mustObeyInteriorLaw p ∧
      callsToGoodAndAvoidEvil p ∧ isSecretCoreSanctuaryWithGod p ∧ hearsDivineVoiceInDepths p
  /-- @provenance ccc_id=1777 span=0..250 register=R3_DEONTIC -/
  c1777_evaluatesGoodAndEvilChoices :
    ∀ p a, (isGoodAct a → approvesGoodChoice p a) ∧ (isEvilAct a → denouncesEvilChoice p a)
  /-- @provenance ccc_id=1777 span=250..442 register=R3_DEONTIC -/
  c1777_witnessesTruthAndHearsGod :
    ∀ p j, isPrudentJudgment j →
      bearsWitnessToTruthOfSupremeGood j ∧ welcomesCommandments j ∧ prudentListenerHearsGod p j
  /-- @provenance ccc_id=1778 span=0..210 register=R3_DEONTIC -/
  c1778_judgmentOfReasonOnConcreteAct :
    ∀ j a, recognizesMoralQuality j a →
      isJudgmentOfReason j ∧
        (actTemporalMode a = .prospective ∨
         actTemporalMode a = .ongoing ∨
         actTemporalMode a = .completed)
  /-- @provenance ccc_id=1778 span=210..803 register=R3_DEONTIC -/
  c1778_obligationAndDivineLawMessenger :
    ∀ p a j, (personKnowsJustAndRight p a → obligedToFollow p a) ∧
      (perceivesDivineLawVia p j → conveysDutyAndResponsibility j)
  /-- @provenance ccc_id=1779 span=0..386 register=R3_DEONTIC -/
  c1779_interiorityRequirement :
    ∀ p, sufficientlyPresentToSelf p → canHearAndFollowConscience p ∧ seesGodAsWitness p
  /-- @provenance ccc_id=1780 span=0..350 register=R3_DEONTIC -/
  c1780_dignityAndThreeOperations :
    ∀ p j, dignityRequiresUprightConscience p ∧
      (isPrudentJudgment j →
        includesOperation j .synderesisPrinciplePerception ∧
        includesOperation j .practicalCircumstanceDiscernment ∧
        includesOperation j .concreteActJudgment)
  /-- @provenance ccc_id=1780 span=350..551 register=R3_DEONTIC -/
  c1780_prudenceConformsToJudgment :
    ∀ p j, (isPrudentJudgment j → recognizesMoralGoodTruthConcretely j) ∧
      (choosesInConformity p j → isPrudentPerson p)
  /-- @provenance ccc_id=1781 span=0..669 register=R3_DEONTIC -/
  c1781_responsibilityAndHopeMercyPledge :
    ∀ p a j, assumesResponsibility p a ∧
      (committedEvil p a → justJudgmentWitnessesUniversalGoodAndParticularEvil p a j →
        verdictIsPledgeOfHopeAndMercy j ∧ callsToForgivenessGoodAndGraceVirtue j)
  /-- @provenance ccc_id=1782 span=0..253 register=R3_DEONTIC -/
  c1782_freedomOfConscienceRights :
    ∀ p a, hasRightToActInConscienceFreely p ∧
      ¬ forcedAgainstConscience p ∧
      ¬ (religiousMatter a ∧ preventedFromActingPerConscience p)
  /-- @provenance ccc_id=1783 span=0..418 register=R3_DEONTIC -/
  c1783_wellFormedConscienceAndIndispensableEducation :
    ∀ p j, (isWellFormed j →
      isUprightAndTruthful j ∧ accordingToReason j ∧ conformsToTrueGoodWilledByCreator j) ∧
      (subjectToNegativeInfluencesAndTemptation p → educationIndispensable p)
  /-- @provenance ccc_id=1784 span=0..433 register=R3_DEONTIC -/
  c1784_lifelongVirtuousEducation :
    ∀ p, educationIsLifelong p ∧ awakensChildToInteriorLaw p ∧ teachesVirtue p ∧
      (∀ h : FormationHazard, preventsOrCuresHazard p h) ∧
      guaranteesFreedomAndPeaceOfHeart p
  /-- @provenance ccc_id=1786 span=0..182 register=R3_DEONTIC -/
  c1786_choiceJudgmentDichotomy :
    ∀ j,
      (choiceVerdictBody j = .rightPerReasonAndDivineLaw →
        accordsWithReasonAndDivineLaw j ∧ ¬ departsFromReasonAndDivineLaw j) ∧
      (choiceVerdictBody j = .erroneousDepartingFromLaw →
        departsFromReasonAndDivineLaw j ∧ ¬ accordsWithReasonAndDivineLaw j)
  /-- @provenance ccc_id=1787 span=0..214 register=R3_DEONTIC -/
  c1787_discernmentInDifficultSituations :
    ∀ p s, difficultSituation s → mustSeekRightAndDiscernDivineWill p s
  /-- @provenance ccc_id=1788 span=0..212 register=R3_DEONTIC -/
  c1788_discernmentAidsEmployed :
    ∀ p s, difficultSituation s →
      ∀ aid : DiscernmentAidKind, usesDiscernmentAid p s aid
  /-- @provenance ccc_id=1789 span=0..428 register=R3_DEONTIC -/
  c1789_universalInvariantRules :
    (∀ r : UniversalMoralRule, appliesInEveryCase r) ∧
    (∀ a, evilAsMeansForGood a → isEvilAct a) ∧
    (∀ p q, respectsNeighborConscience p q ∧ ¬ causesBrotherToStumble p q)
  /-- @provenance ccc_id=1790 span=0..279 register=R3_DEONTIC -/
  c1790_obeyCertainJudgmentAndErrorPossibility :
    (∀ p j, isCertainJudgment j → obeysJudgment p j) ∧
    (∀ p j, isCertainJudgment j → deliberatelyActsAgainst p j → condemnsSelf p) ∧
    (∃ j, ignoranceKind j ≠ .noneRightJudgment ∧
      choiceVerdictBody j = .erroneousDepartingFromLaw)
  /-- @provenance ccc_id=1791 span=0..297 register=R3_DEONTIC -/
  c1791_culpableIgnoranceImputable :
    ∀ p a, ignoranceKind (actJudgment a) = .culpableNegligenceOrHabit →
      committedEvil p a → evilImputableToPerson p a
  /-- @provenance ccc_id=1792 span=0..309 register=R3_DEONTIC -/
  c1792_errorSourcesCauseErroneousJudgment :
    ∀ j src, hasErrorSource j src →
      choiceVerdictBody j = .erroneousDepartingFromLaw
  /-- @provenance ccc_id=1793 span=0..298 register=R3_DEONTIC -/
  c1793_invincibleIgnoranceNonImputableButStillEvil :
    ∀ p a, ignoranceKind (actJudgment a) = .invincibleNonCulpable →
      committedEvil p a →
      ¬ evilImputableToPerson p a ∧
      objectiveEvilPrivationDisorder a ∧
      mustWorkToCorrectErrors p (actJudgment a)
  /-- @provenance ccc_id=1794 span=0..317 register=R3_DEONTIC -/
  c1794_pureConscienceFaithAndObjectiveStandards :
    ∀ p j, (isGoodAndPureConscience j → enlightenedByTrueFaith j) ∧
      (enlightenedByTrueFaith j → charityFromPureHeartGoodConscienceSincereFaith p j) ∧
      (prevailingCorrectConscience p j → turnsFromBlindChoiceToObjectiveStandards p)

/-! ### 4. *In Brief* Proposition Bundle (`CCC 1795..1801`, `R3_DEONTIC`) & Explicit Bridges -/

/--
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
*In Brief* `R3_DEONTIC` summary propositions (`B51: CCC 1795..1801`).
Note `CCC 1799` (`isInBrief = true`) is modeled distinctly from Body `CCC 1786`
(`isInBrief = false`) via its own verdict carrier and proposition field.
Pastoral `CCC 1802` (`R4_PASTORAL`) is anchored non-vacuously by `pastoralAnchor1802`.
-/
structure ConscienceInBrief (B : ConscienceBodyDoctrine) where
  choiceVerdictInBrief : B.Judgment → InBriefChoiceVerdict
  verdictIsPledgeOfConversionAndHope : B.Judgment → Prop
  mustAvailMeansToFormConscience : B.Person → Prop
  notAlwaysFreeOfGuilt : B.Judgment → Prop
  /-- @provenance ccc_id=1795 span=0..127 register=R3_DEONTIC -/
  ib1795_sanctuaryAloneWithGod :
    ∀ p, B.isSecretCoreSanctuaryWithGod p ∧ B.hearsDivineVoiceInDepths p
  /-- @provenance ccc_id=1796 span=0..108 register=R3_DEONTIC -/
  ib1796_judgmentOfReasonConcreteAct :
    ∀ j a, B.recognizesMoralQuality j a → B.isJudgmentOfReason j
  /-- @provenance ccc_id=1797 span=0..109 register=R3_DEONTIC -/
  ib1797_verdictPledgeOfConversionAndHope :
    ∀ p a j, B.committedEvil p a →
      B.justJudgmentWitnessesUniversalGoodAndParticularEvil p a j →
      verdictIsPledgeOfConversionAndHope j
  /-- @provenance ccc_id=1798 span=0..233 register=R3_DEONTIC -/
  ib1798_wellFormedAndDutyToUseMeans :
    ∀ p j, (B.isWellFormed j →
      B.isUprightAndTruthful j ∧ B.accordingToReason j ∧
        B.conformsToTrueGoodWilledByCreator j) ∧
      mustAvailMeansToFormConscience p
  /-- @provenance ccc_id=1799 span=0..182 register=R3_DEONTIC -/
  ib1799_choiceJudgmentDichotomy :
    ∀ j,
      (choiceVerdictInBrief j = .rightJudgmentAligned →
        B.accordsWithReasonAndDivineLaw j ∧ ¬ B.departsFromReasonAndDivineLaw j) ∧
      (choiceVerdictInBrief j = .erroneousJudgmentDeparted →
        B.departsFromReasonAndDivineLaw j ∧ ¬ B.accordsWithReasonAndDivineLaw j)
  /-- @provenance ccc_id=1800 span=0..70 register=R3_DEONTIC -/
  ib1800_mustObeyCertainJudgment :
    ∀ p j, B.isCertainJudgment j → B.obeysJudgment p j
  /-- @provenance ccc_id=1801 span=0..119 register=R3_DEONTIC -/
  ib1801_ignoranceAndErrorNotAlwaysGuiltFree :
    (∃ j, B.ignoranceKind j ≠ .noneRightJudgment ∧
      choiceVerdictInBrief j = .erroneousJudgmentDeparted) ∧
    (∀ p a, B.ignoranceKind (B.actJudgment a) = .culpableNegligenceOrHabit →
      B.committedEvil p a →
      notAlwaysFreeOfGuilt (B.actJudgment a))

/--
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
Explicit bridge premises required to derive `ConscienceInBrief` (`1795..1801`) from
`ConscienceBodyDoctrine` (`1776..1794`) without silently widening literal Body wording:
1. `bridge1797_hopeAndMercyEntailsConversion`: `1781` speaks of hope, mercy, and asking
   forgiveness; `1797` condenses this into a pledge of conversion and hope.
2. `bridge1798_indispensableImpliesUniversalDuty`: `1783` notes education is indispensable
   for tempted subjects; `1798` universalizes the personal duty to avail oneself of means.
3. `bridge1799_verdictAlignment`: maps Body `1786`'s `BodyChoiceVerdict` cleanly to
   *In Brief* `1799`'s distinct `InBriefChoiceVerdict` (preserving separate metadata/types).
4. `bridge1801_imputableIgnoranceIsNotGuiltFree`: connects `1791`'s personal imputability
   with `1801`'s note that erroneous judgments can carry personal guilt.
-/
structure ConscienceBridgePremises (B : ConscienceBodyDoctrine) where
  choiceVerdictInBrief : B.Judgment → InBriefChoiceVerdict
  verdictIsPledgeOfConversionAndHope : B.Judgment → Prop
  mustAvailMeansToFormConscience : B.Person → Prop
  notAlwaysFreeOfGuilt : B.Judgment → Prop
  bridge1797_hopeAndMercyEntailsConversion :
    ∀ j, B.verdictIsPledgeOfHopeAndMercy j →
      B.callsToForgivenessGoodAndGraceVirtue j →
      verdictIsPledgeOfConversionAndHope j
  bridge1798_indispensableImpliesUniversalDuty :
    ∀ p, (B.subjectToNegativeInfluencesAndTemptation p → B.educationIndispensable p) →
      mustAvailMeansToFormConscience p
  bridge1799_verdictAlignment :
    ∀ j,
      (choiceVerdictInBrief j = .rightJudgmentAligned ↔
        B.choiceVerdictBody j = .rightPerReasonAndDivineLaw) ∧
      (choiceVerdictInBrief j = .erroneousJudgmentDeparted ↔
        B.choiceVerdictBody j = .erroneousDepartingFromLaw)
  bridge1801_imputableIgnoranceIsNotGuiltFree :
    ∀ p a j, B.evilImputableToPerson p a →
      B.ignoranceKind j = .culpableNegligenceOrHabit →
      notAlwaysFreeOfGuilt j

/--
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
Soundness theorem deriving all *In Brief* `R3_DEONTIC` summary propositions (`1795..1801`)
from the Body doctrine (`1776..1794`) plus explicit `ConscienceBridgePremises`.
-/
def deriveConscienceInBrief (B : ConscienceBodyDoctrine) (BR : ConscienceBridgePremises B) :
    ConscienceInBrief B where
  choiceVerdictInBrief := BR.choiceVerdictInBrief
  verdictIsPledgeOfConversionAndHope := BR.verdictIsPledgeOfConversionAndHope
  mustAvailMeansToFormConscience := BR.mustAvailMeansToFormConscience
  notAlwaysFreeOfGuilt := BR.notAlwaysFreeOfGuilt
  ib1795_sanctuaryAloneWithGod p := by
    have h := B.c1776_interiorLawNotSelfImposed p
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  ib1796_judgmentOfReasonConcreteAct j a hrec :=
    (B.c1778_judgmentOfReasonOnConcreteAct j a hrec).1
  ib1797_verdictPledgeOfConversionAndHope p a j hev hwit := by
    have h := (B.c1781_responsibilityAndHopeMercyPledge p a j).2 hev hwit
    exact BR.bridge1797_hopeAndMercyEntailsConversion j h.1 h.2
  ib1798_wellFormedAndDutyToUseMeans p j :=
    ⟨(B.c1783_wellFormedConscienceAndIndispensableEducation p j).1,
     BR.bridge1798_indispensableImpliesUniversalDuty p
       (B.c1783_wellFormedConscienceAndIndispensableEducation p j).2⟩
  ib1799_choiceJudgmentDichotomy j := by
    have halign := BR.bridge1799_verdictAlignment j
    have hbody := B.c1786_choiceJudgmentDichotomy j
    constructor
    · intro hright
      exact hbody.1 (halign.1.mp hright)
    · intro herr
      exact hbody.2 (halign.2.mp herr)
  ib1800_mustObeyCertainJudgment := B.c1790_obeyCertainJudgmentAndErrorPossibility.1
  ib1801_ignoranceAndErrorNotAlwaysGuiltFree := by
    constructor
    · rcases B.c1790_obeyCertainJudgmentAndErrorPossibility.2.2 with ⟨j, hign, herr⟩
      exact ⟨j, hign, (BR.bridge1799_verdictAlignment j).2.mpr herr⟩
    · intro p a hculp hev
      have himp := B.c1791_culpableIgnoranceImputable p a hculp hev
      exact BR.bridge1801_imputableIgnoranceIsNotGuiltFree p a (B.actJudgment a) himp hculp

/-! ### 5. Substantive Consequence & Kernel Integration Theorems -/

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Body verdict dichotomy theorem: a judgment cannot simultaneously accord with and depart
from reason and divine law.
-/
theorem body_1786_verdict_exclusive (B : ConscienceBodyDoctrine) (j : B.Judgment) :
    ¬ (B.accordsWithReasonAndDivineLaw j ∧ B.departsFromReasonAndDivineLaw j) := by
  cases hv : B.choiceVerdictBody j with
  | rightPerReasonAndDivineLaw =>
    intro h
    exact ((B.c1786_choiceJudgmentDichotomy j).1 hv).2 h.2
  | erroneousDepartingFromLaw =>
    intro h
    exact ((B.c1786_choiceJudgmentDichotomy j).2 hv).2 h.1

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
*In Brief* verdict dichotomy theorem for `CCC 1799`, kept distinct from `body_1786_verdict_exclusive`.
-/
theorem inBrief_1799_verdict_exclusive (B : ConscienceBodyDoctrine) (IB : ConscienceInBrief B)
    (j : B.Judgment) :
    ¬ (B.accordsWithReasonAndDivineLaw j ∧ B.departsFromReasonAndDivineLaw j) := by
  cases hv : IB.choiceVerdictInBrief j with
  | rightJudgmentAligned =>
    intro h
    exact ((IB.ib1799_choiceJudgmentDichotomy j).1 hv).2 h.2
  | erroneousJudgmentDeparted =>
    intro h
    exact ((IB.ib1799_choiceJudgmentDichotomy j).2 hv).2 h.1

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Invincible vs. culpable ignorance contrast: for two acts committed by the same agent
under culpable versus invincible erroneous judgments, the acts and judgments remain
distinct, culpable ignorance yields personal imputability, and invincible ignorance
removes imputability while preserving objective disorder and the duty to correct.
-/
theorem invincible_vs_culpable_ignorance_contrast (B : ConscienceBodyDoctrine)
    (p : B.Person) (aCulp aInv : B.Act)
    (hCulp : B.ignoranceKind (B.actJudgment aCulp) = .culpableNegligenceOrHabit)
    (hInv : B.ignoranceKind (B.actJudgment aInv) = .invincibleNonCulpable)
    (hEvCulp : B.committedEvil p aCulp)
    (hEvInv : B.committedEvil p aInv) :
    B.actJudgment aCulp ≠ B.actJudgment aInv ∧
    aCulp ≠ aInv ∧
    B.evilImputableToPerson p aCulp ∧
    ¬ B.evilImputableToPerson p aInv ∧
    B.objectiveEvilPrivationDisorder aInv ∧
    B.mustWorkToCorrectErrors p (B.actJudgment aInv) := by
  have hneJ : B.actJudgment aCulp ≠ B.actJudgment aInv := by
    intro heq
    rw [heq] at hCulp
    rw [hInv] at hCulp
    cases hCulp
  have hneA : aCulp ≠ aInv := by
    intro heq
    exact hneJ (congrArg B.actJudgment heq)
  have hImp := B.c1791_culpableIgnoranceImputable p aCulp hCulp hEvCulp
  have hInvRes := B.c1793_invincibleIgnoranceNonImputableButStillEvil p aInv hInv hEvInv
  exact ⟨hneJ, hneA, hImp, hInvRes.1, hInvRes.2.1, hInvRes.2.2⟩

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
The governing judgment of a single committed evil act cannot simultaneously produce
culpable imputability and invincible exoneration.
-/
theorem same_act_cannot_be_both_culpable_and_invincible (B : ConscienceBodyDoctrine)
    (p : B.Person) (a : B.Act) (hEv : B.committedEvil p a) :
    ¬ (B.ignoranceKind (B.actJudgment a) = .culpableNegligenceOrHabit ∧
       B.ignoranceKind (B.actJudgment a) = .invincibleNonCulpable) := by
  rintro ⟨hCulp, hInv⟩
  have hImp := B.c1791_culpableIgnoranceImputable p a hCulp hEv
  have hNotImp := (B.c1793_invincibleIgnoranceNonImputableButStillEvil p a hInv hEv).1
  exact hNotImp hImp

/--
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Kernel bridge connecting Article 6's `IgnoranceKind` and `BodyChoiceVerdict` directly to
`FormalCCC.Kernel.ConscienceJudgment` (`CCC 1776, 1793`).
-/
def toKernelConscience (verdict : BodyChoiceVerdict) (ign : IgnoranceKind)
    (goodFaith : Bool) : ConscienceJudgment :=
  { attunedToObjectiveOrder := verdict == .rightPerReasonAndDivineLaw
    invincibleIgnorance := ign == .invincibleNonCulpable
    culpableNegligence := ign == .culpableNegligenceOrHabit
    followsJudgmentInGoodFaith := goodFaith }

/--
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
An erroneous judgment in invincible ignorance maps to a `Kernel.ConscienceJudgment`
that is strictly inculpably erroneous.
-/
theorem toKernelConscience_invincible_erroneous_is_inculpable (goodFaith : Bool) :
    (toKernelConscience .erroneousDepartingFromLaw .invincibleNonCulpable goodFaith).isInculpablyErroneous = true := by
  rfl

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
An erroneous judgment from culpable negligence does not qualify as inculpably erroneous.
-/
theorem toKernelConscience_culpable_erroneous_not_inculpable (goodFaith : Bool) :
    (toKernelConscience .erroneousDepartingFromLaw .culpableNegligenceOrHabit goodFaith).isInculpablyErroneous = false := by
  rfl

/--
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Direct integration with `FormalCCC.Kernel.invincible_ignorance_separates_objective_from_subjective`:
for any deliberate act with an intrinsically disordered object committed under an erroneous
judgment in invincible ignorance, objective evil remains while subjective culpability vanishes.
-/
theorem kernel_invincible_ignorance_separation (a : MoralAct) (goodFaith : Bool)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hcons : a.conscience = toKernelConscience .erroneousDepartingFromLaw .invincibleNonCulpable goodFaith) :
    a.evaluateObjective = .morallyEvil ∧
    a.evaluateSubjectiveCulpability = .nonImputable := by
  apply invincible_ignorance_separates_objective_from_subjective a hdelib hdis
  · rw [hcons]; rfl
  · rw [hcons]; rfl

/--
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
Direct integration with `FormalCCC.Kernel.MoralPreceptPolarity` (`CCC 1789`):
the universal rule forbidding evil as means to good aligns with exceptionless negative
universal precepts forbidding proportionalist override.
-/
theorem rule1789_blocks_proportionalism (mp : MoralPreceptPolarity) (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    mp.negativeSample.bindsSemperEtProSemper = true ∧
    mp.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism mp a hdelib hdis

/-! ### 6. Constructive Multi-Element Satisfiability Witness -/

/-- Sample two-element person carrier for Track A consistency verification. -/
inductive SamplePerson where
  | attentiveAgent
  | negligentAgent
  deriving DecidableEq, Repr, BEq

/-- Sample three-element moral act carrier witnessing good, evil-non-culpable, and evil-culpable cases. -/
inductive SampleAct where
  | justCompletedAct
  | erroneousInvincibleAct
  | evilMeansAct
  deriving DecidableEq, Repr, BEq

/-- Sample three-element conscience judgment carrier separating right, invincible-error, and culpable-error judgments. -/
inductive SampleJudgment where
  | rightCertainJudgment
  | invincibleErroneousJudgment
  | culpableErroneousJudgment
  deriving DecidableEq, Repr, BEq

/-- Sample situation carrier. -/
inductive SampleSituation where
  | clearChoice
  | difficultDiscernment
  deriving DecidableEq, Repr, BEq

/-- Concrete witness instantiating every field of `ConscienceBodyDoctrine` on multi-element carriers. -/
def sampleConscienceBody : ConscienceBodyDoctrine where
  Person := SamplePerson
  Act := SampleAct
  Judgment := SampleJudgment
  Rule := UniversalMoralRule
  Situation := SampleSituation
  hasInteriorLawFromGod := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  selfImposedInteriorLaw := fun _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  mustObeyInteriorLaw := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  callsToGoodAndAvoidEvil := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  isSecretCoreSanctuaryWithGod := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  hearsDivineVoiceInDepths := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  approvesGoodChoice := fun _ a => a = .justCompletedAct
  denouncesEvilChoice := fun _ a => a = .erroneousInvincibleAct ∨ a = .evilMeansAct
  isGoodAct := fun a => a = .justCompletedAct
  isEvilAct := fun a => a = .erroneousInvincibleAct ∨ a = .evilMeansAct
  bearsWitnessToTruthOfSupremeGood := fun j => j = .rightCertainJudgment
  welcomesCommandments := fun j => j = .rightCertainJudgment
  prudentListenerHearsGod := fun _ j => j = .rightCertainJudgment
  isJudgmentOfReason := fun j =>
    j = .rightCertainJudgment ∨ j = .invincibleErroneousJudgment ∨ j = .culpableErroneousJudgment
  actTemporalMode := fun
    | .justCompletedAct => .completed
    | .erroneousInvincibleAct => .ongoing
    | .evilMeansAct => .prospective
  recognizesMoralQuality := fun _ _ => SampleJudgment.rightCertainJudgment = SampleJudgment.rightCertainJudgment
  personKnowsJustAndRight := fun _ a => a = .justCompletedAct
  obligedToFollow := fun _ a => a = .justCompletedAct
  perceivesDivineLawVia := fun _ j => j = .rightCertainJudgment
  conveysDutyAndResponsibility := fun j => j = .rightCertainJudgment
  sufficientlyPresentToSelf := fun p => p = .attentiveAgent
  canHearAndFollowConscience := fun p => p = .attentiveAgent
  seesGodAsWitness := fun p => p = .attentiveAgent
  dignityRequiresUprightConscience := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  includesOperation := fun j _ => j = .rightCertainJudgment
  isPrudentJudgment := fun j => j = .rightCertainJudgment
  recognizesMoralGoodTruthConcretely := fun j => j = .rightCertainJudgment
  isPrudentPerson := fun p => p = .attentiveAgent
  choosesInConformity := fun p j => p = .attentiveAgent ∧ j = .rightCertainJudgment
  assumesResponsibility := fun p _ => p = .attentiveAgent ∨ p = .negligentAgent
  committedEvil := fun _ a => a = .erroneousInvincibleAct ∨ a = .evilMeansAct
  justJudgmentWitnessesUniversalGoodAndParticularEvil := fun _ a j =>
    (a = .erroneousInvincibleAct ∨ a = .evilMeansAct) ∧ j = .rightCertainJudgment
  verdictIsPledgeOfHopeAndMercy := fun j => j = .rightCertainJudgment
  callsToForgivenessGoodAndGraceVirtue := fun j => j = .rightCertainJudgment
  hasRightToActInConscienceFreely := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  forcedAgainstConscience := fun _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  preventedFromActingPerConscience := fun _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  religiousMatter := fun a => a = .justCompletedAct
  isWellFormed := fun j => j = .rightCertainJudgment
  isUprightAndTruthful := fun j => j = .rightCertainJudgment
  accordingToReason := fun j => j = .rightCertainJudgment
  conformsToTrueGoodWilledByCreator := fun j => j = .rightCertainJudgment
  educationIndispensable := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  subjectToNegativeInfluencesAndTemptation := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  educationIsLifelong := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  awakensChildToInteriorLaw := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  teachesVirtue := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  preventsOrCuresHazard := fun p _ => p = .attentiveAgent ∨ p = .negligentAgent
  guaranteesFreedomAndPeaceOfHeart := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  choiceVerdictBody := fun
    | .rightCertainJudgment => .rightPerReasonAndDivineLaw
    | .invincibleErroneousJudgment => .erroneousDepartingFromLaw
    | .culpableErroneousJudgment => .erroneousDepartingFromLaw
  accordsWithReasonAndDivineLaw := fun j => j = .rightCertainJudgment
  departsFromReasonAndDivineLaw := fun j =>
    j = .invincibleErroneousJudgment ∨ j = .culpableErroneousJudgment
  difficultSituation := fun s => s = .difficultDiscernment
  mustSeekRightAndDiscernDivineWill := fun _ s => s = .difficultDiscernment
  usesDiscernmentAid := fun _ s _ => s = .difficultDiscernment
  appliesInEveryCase := fun r =>
    r = .neverDoEvilForGoodResult ∨
    r = .goldenRuleReciprocity ∨
    r = .respectNeighborConscienceAndAvoidScandal
  evilAsMeansForGood := fun a => a = .evilMeansAct
  respectsNeighborConscience := fun p _ => p = .attentiveAgent ∨ p = .negligentAgent
  causesBrotherToStumble := fun _ _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  actJudgment := fun
    | .justCompletedAct => .rightCertainJudgment
    | .erroneousInvincibleAct => .invincibleErroneousJudgment
    | .evilMeansAct => .culpableErroneousJudgment
  isCertainJudgment := fun j => j = .rightCertainJudgment
  obeysJudgment := fun _ j => j = .rightCertainJudgment
  deliberatelyActsAgainst := fun _ _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  condemnsSelf := fun _ => SamplePerson.attentiveAgent = SamplePerson.negligentAgent
  ignoranceKind := fun
    | .rightCertainJudgment => .noneRightJudgment
    | .invincibleErroneousJudgment => .invincibleNonCulpable
    | .culpableErroneousJudgment => .culpableNegligenceOrHabit
  hasErrorSource := fun j _ => j = .culpableErroneousJudgment
  evilImputableToPerson := fun _ a => a = .evilMeansAct
  objectiveEvilPrivationDisorder := fun a => a = .erroneousInvincibleAct ∨ a = .evilMeansAct
  mustWorkToCorrectErrors := fun _ j => j = .invincibleErroneousJudgment ∨ j = .culpableErroneousJudgment
  enlightenedByTrueFaith := fun j => j = .rightCertainJudgment
  isGoodAndPureConscience := fun j => j = .rightCertainJudgment
  charityFromPureHeartGoodConscienceSincereFaith := fun _ j => j = .rightCertainJudgment
  prevailingCorrectConscience := fun _ j => j = .rightCertainJudgment
  turnsFromBlindChoiceToObjectiveStandards := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  c1776_interiorLawNotSelfImposed := fun p => by
    have hp : p = .attentiveAgent ∨ p = .negligentAgent := by cases p <;> simp
    exact ⟨hp, (by intro h; cases h), hp, hp, hp, hp⟩
  c1777_evaluatesGoodAndEvilChoices := fun _ _ => ⟨id, id⟩
  c1777_witnessesTruthAndHearsGod := fun _ _ hj => ⟨hj, hj, hj⟩
  c1778_judgmentOfReasonOnConcreteAct := fun j a _ => by
    refine ⟨by cases j <;> simp, ?_⟩
    cases a <;> simp
  c1778_obligationAndDivineLawMessenger := fun _ _ _ => ⟨id, id⟩
  c1779_interiorityRequirement := fun _ hp => ⟨hp, hp⟩
  c1780_dignityAndThreeOperations := fun p _ =>
    ⟨by cases p <;> simp, fun hj => ⟨hj, hj, hj⟩⟩
  c1780_prudenceConformsToJudgment := fun _ _ => ⟨id, fun h => h.1⟩
  c1781_responsibilityAndHopeMercyPledge := fun p _ _ =>
    ⟨by cases p <;> simp, fun _ hw => ⟨hw.2, hw.2⟩⟩
  c1782_freedomOfConscienceRights := fun p _ =>
    ⟨by cases p <;> simp, (by intro h; cases h), fun h => by cases h.2⟩
  c1783_wellFormedConscienceAndIndispensableEducation := fun p _ =>
    ⟨fun hj => ⟨hj, hj, hj⟩, fun hp => hp⟩
  c1784_lifelongVirtuousEducation := fun p => by
    have hp : p = .attentiveAgent ∨ p = .negligentAgent := by cases p <;> simp
    exact ⟨hp, hp, hp, fun _ => hp, hp⟩
  c1786_choiceJudgmentDichotomy := fun j => by
    cases j <;> simp
  c1787_discernmentInDifficultSituations := fun _ _ hs => hs
  c1788_discernmentAidsEmployed := fun _ _ hs _ => hs
  c1789_universalInvariantRules :=
    ⟨fun r => by cases r <;> simp,
     fun _ ha => Or.inr ha,
     fun p _ => ⟨by cases p <;> simp, by intro h; cases h⟩⟩
  c1790_obeyCertainJudgmentAndErrorPossibility :=
    ⟨fun _ _ hj => hj, fun _ _ _ hbad => hbad,
     ⟨.invincibleErroneousJudgment, by decide, rfl⟩⟩
  c1791_culpableIgnoranceImputable := fun _ a hculp _ => by
    cases a <;> cases hculp
    rfl
  c1792_errorSourcesCauseErroneousJudgment := fun j _ hsrc => by
    subst hsrc; rfl
  c1793_invincibleIgnoranceNonImputableButStillEvil := fun _ a hinv hev => by
    cases a <;> cases hinv
    refine ⟨(by intro h; cases h), hev, Or.inl rfl⟩
  c1794_pureConscienceFaithAndObjectiveStandards := fun p _ =>
    ⟨id, id, fun _ => by cases p <;> simp⟩

/-- Concrete witness for the explicit *In Brief* bridge premises. -/
def sampleConscienceBridges : ConscienceBridgePremises sampleConscienceBody where
  choiceVerdictInBrief := fun
    | .rightCertainJudgment => .rightJudgmentAligned
    | .invincibleErroneousJudgment => .erroneousJudgmentDeparted
    | .culpableErroneousJudgment => .erroneousJudgmentDeparted
  verdictIsPledgeOfConversionAndHope := fun j => j = .rightCertainJudgment
  mustAvailMeansToFormConscience := fun p => p = .attentiveAgent ∨ p = .negligentAgent
  notAlwaysFreeOfGuilt := fun j => j = .culpableErroneousJudgment
  bridge1797_hopeAndMercyEntailsConversion := fun _ h1 _ => h1
  bridge1798_indispensableImpliesUniversalDuty := fun p h => by
    exact h (by cases p <;> simp [sampleConscienceBody])
  bridge1799_verdictAlignment := fun j => by
    cases j <;> simp [sampleConscienceBody]
  bridge1801_imputableIgnoranceIsNotGuiltFree := fun _ _ j _ hculp => by
    cases j <;> simp [sampleConscienceBody] at hculp ⊢

/-- Concrete derived *In Brief* bundle (`CCC 1795..1801`) from Body plus explicit bridges. -/
def sampleConscienceInBrief : ConscienceInBrief sampleConscienceBody :=
  deriveConscienceInBrief sampleConscienceBody sampleConscienceBridges

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Joint multi-element satisfiability theorem witnessing:
- distinct persons, acts, and judgments (no 1-element collapse),
- culpable imputability vs. invincible non-imputability on distinct acts,
- `CCC 1786` (`isInBrief = false`) and `CCC 1799` (`isInBrief = true`) sharing identical text SHA
  while remaining distinct nodes and separate verdict predicates.
-/
theorem conscience_module_jointly_satisfiable :
    (SamplePerson.attentiveAgent ≠ SamplePerson.negligentAgent) ∧
    (sampleConscienceBody.evilImputableToPerson .negligentAgent .evilMeansAct) ∧
    (¬ sampleConscienceBody.evilImputableToPerson .negligentAgent .erroneousInvincibleAct) ∧
    (sampleConscienceBody.objectiveEvilPrivationDisorder .erroneousInvincibleAct) ∧
    (sampleConscienceBody.choiceVerdictBody .rightCertainJudgment = .rightPerReasonAndDivineLaw) ∧
    (sampleConscienceInBrief.choiceVerdictInBrief .rightCertainJudgment = .rightJudgmentAligned) ∧
    (node1786.textSha256 = node1799.textSha256 ∧ node1786 ≠ node1799) := by
  have hcontrast :=
    invincible_vs_culpable_ignorance_contrast sampleConscienceBody .negligentAgent
      .evilMeansAct .erroneousInvincibleAct rfl rfl (Or.inr rfl) (Or.inl rfl)
  have hdup := node1786_and_node1799_distinct_despite_same_sha
  exact ⟨(by intro h; cases h), hcontrast.2.2.1, hcontrast.2.2.2.1, hcontrast.2.2.2.2.1,
    rfl, rfl, hdup.1, hdup.2.2.2.2.2.2.2.2.2.2⟩

end FormalCCC.BlindA.Pillar3.MoralConscience
