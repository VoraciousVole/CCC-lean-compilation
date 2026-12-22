import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3

/-!
Blind Track B independent autoformalization for Pillar 3, Chapter 1, Article 6:
Moral Conscience (`CCC 1776..1802`, cluster `P3_07_MoralConscience`,
*In Brief* block `B51`: `1795..1802` summarizing body paragraphs `1776..1794`).

Register breakdown (`structural_index.json` primary registers):
- `R3_DEONTIC` (25 paragraphs): `1776..1784`, `1786..1794`, `1795..1801`
- `R4_PASTORAL` (2 paragraphs): `1785` (body, with footnotes 54 SCRIPTURE and 55 COUNCIL)
  and `1802` (*In Brief*, summarizing body formation teaching), anchored via
  `Kernel.PastoralAnchor` (and `Kernel.LiturgicalPrayerAnchor` for `1785`)

Distinct duplicate-text handling (`1786` vs `1799`):
Paragraphs `1786` (`isInBrief = false`, length 182) and `1799` (`isInBrief = true`,
length 182) share the same normalized text digest. Both receive separate provenance
declarations, separate structural nodes (`node1786`, `node1799`), and distinct formal
roles (body disjunction vs *In Brief* entailment target).

All comments use original paraphrased wording. Any implicit bridge assumptions needed
to derive *In Brief* summary clauses from body paragraphs are isolated explicitly as
theorem parameters.
-/

namespace FormalCCC.BlindB.Pillar3.MoralConscience

open FormalCCC.Structure
open FormalCCC.Kernel

/-! ### 1. Structural Index Helpers & Pastoral Anchoring (`1785`, `1802`, Block `B51`) -/

/-- Index lookup helper for `p3Chunk01` (`CCC 1741..1790`, 50 nodes). -/
private def p3Chunk01At (offset : Nat) (h : offset < 50) : ParagraphNode :=
  p3Chunk01[offset]'(by rw [p3Chunk01_len]; exact h)

private theorem p3Chunk01At_valid (offset : Nat) (h : offset < 50) :
    nodeValid (p3Chunk01At offset h) = true :=
  all_all_mem p3Chunk01_valid _ (List.getElem_mem _)

/-- Index lookup helper for `p3Chunk02` (`CCC 1791..1840`, 50 nodes). -/
private def p3Chunk02At (offset : Nat) (h : offset < 50) : ParagraphNode :=
  p3Chunk02[offset]'(by rw [p3Chunk02_len]; exact h)

private theorem p3Chunk02At_valid (offset : Nat) (h : offset < 50) :
    nodeValid (p3Chunk02At offset h) = true :=
  all_all_mem p3Chunk02_valid _ (List.getElem_mem _)

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Structural node for `CCC 1785` (offset 44 in `p3Chunk01`). -/
def node1785 : ParagraphNode := p3Chunk01At 44 (by omega)

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
theorem node1785_metadata :
    node1785.cccId = 1785 ∧
    node1785.isInBrief = false ∧
    node1785.charLength = 348 ∧
    node1785.primaryRegister = .R4_PASTORAL ∧
    node1785.marginCrossRefs = [890] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Full provenance span record for `CCC 1785`. -/
def span1785 : ProvenanceSpan :=
  { cccId := 1785, spanStart := 0, spanEnd := 348, register := .R4_PASTORAL }

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 1785` (`R4_PASTORAL`). -/
def pastoralAnchor1785 : PastoralAnchor :=
  { node := node1785
    span := span1785
    isPastoral := rfl
    validNode := p3Chunk01At_valid 44 (by omega)
    validSpan := rfl }

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Scriptural/conciliar liturgical anchor for `CCC 1785` (backed by footnote 54). -/
def scripturalAnchor1785 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1785
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Structural bound check for `pastoralAnchor1785`. -/
theorem pastoralAnchor1785_bounds :
    pastoralAnchor1785.node.cccId = 1785 ∧
    pastoralAnchor1785.span.spanStart = 0 ∧
    pastoralAnchor1785.span.spanEnd = 348 ∧
    pastoralAnchor1785.span.spanEnd ≤ pastoralAnchor1785.node.charLength :=
  ⟨rfl, rfl, rfl, pastoralAnchor1785.span_bounded.2⟩

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Secondary deontic/formation aids referenced in the pastoral teaching of `CCC 1785`. -/
structure ConscienceFormationAids1785 where
  wordOfGodAsLight : Bool
  assimilatedInFaithAndPrayer : Bool
  putIntoPractice : Bool
  examinedBeforeCross : Bool
  assistedByHolySpiritGifts : Bool
  aidedByOthersWitnessAndAdvice : Bool
  guidedByChurchTeaching : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Complete scriptural/ecclesial formation aid bundle (`CCC 1785`). -/
def ConscienceFormationAids1785.isComplete (a : ConscienceFormationAids1785) : Bool :=
  a.wordOfGodAsLight &&
  a.assimilatedInFaithAndPrayer &&
  a.putIntoPractice &&
  a.examinedBeforeCross &&
  a.assistedByHolySpiritGifts &&
  a.aidedByOthersWitnessAndAdvice &&
  a.guidedByChurchTeaching

/-!
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
-/
/-- Paired pastoral anchor and formation aids for `CCC 1785`. -/
structure FormationPastoralRecord1785 where
  anchor : PastoralAnchor
  liturgical : LiturgicalPrayerAnchor
  aids : ConscienceFormationAids1785
  anchorMatches1785 : anchor.node.cccId = 1785
  liturgicalMatchesAnchor : liturgical.anchor = anchor

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Structural node for `CCC 1802` (offset 11 in `p3Chunk02`, *In Brief* block `B51`). -/
def node1802 : ParagraphNode := p3Chunk02At 11 (by omega)

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
theorem node1802_metadata :
    node1802.cccId = 1802 ∧
    node1802.isInBrief = true ∧
    node1802.charLength = 148 ∧
    node1802.primaryRegister = .R4_PASTORAL ∧
    (1785 ∈ node1802.summarizesBodyIds) :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Full provenance span record for `CCC 1802`. -/
def span1802 : ProvenanceSpan :=
  { cccId := 1802, spanStart := 0, spanEnd := 148, register := .R4_PASTORAL }

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 1802` (`R4_PASTORAL`, *In Brief*). -/
def pastoralAnchor1802 : PastoralAnchor :=
  { node := node1802
    span := span1802
    isPastoral := rfl
    validNode := p3Chunk02At_valid 11 (by omega)
    validSpan := rfl }

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Structural bound check for `pastoralAnchor1802`. -/
theorem pastoralAnchor1802_bounds :
    pastoralAnchor1802.node.cccId = 1802 ∧
    pastoralAnchor1802.span.spanStart = 0 ∧
    pastoralAnchor1802.span.spanEnd = 148 ∧
    pastoralAnchor1802.span.spanEnd ≤ pastoralAnchor1802.node.charLength ∧
    pastoralAnchor1802.node.isInBrief = true :=
  ⟨rfl, rfl, rfl, pastoralAnchor1802.span_bounded.2, rfl⟩

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Summary formation directive anchored to *In Brief* `CCC 1802`. -/
structure InBriefFormation1802 where
  anchor : PastoralAnchor
  wordOfGodIlluminatesPath : Bool
  assimilatedInFaithAndPrayer : Bool
  enactedInPractice : Bool
  formsMoralConscience : Bool
  anchorIs1802 : anchor.node.cccId = 1802
  anchorIsInBrief : anchor.node.isInBrief = true

/-! ### 2. Structural Nodes for Duplicate-Text Pair (`1786` Body vs `1799` *In Brief*) -/

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
-/
/-- Structural node for body paragraph `CCC 1786` (offset 45 in `p3Chunk01`). -/
def node1786 : ParagraphNode := p3Chunk01At 45 (by omega)

/-!
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
/-- Structural node for *In Brief* paragraph `CCC 1799` (offset 8 in `p3Chunk02`). -/
def node1799 : ParagraphNode := p3Chunk02At 8 (by omega)

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
-/
theorem node1786_is_body :
    node1786.cccId = 1786 ∧
    node1786.isInBrief = false ∧
    node1786.charLength = 182 ∧
    node1786.primaryRegister = .R3_DEONTIC :=
  ⟨rfl, rfl, rfl, rfl⟩

/-!
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
theorem node1799_is_in_brief :
    node1799.cccId = 1799 ∧
    node1799.isInBrief = true ∧
    node1799.charLength = 182 ∧
    node1799.primaryRegister = .R3_DEONTIC :=
  ⟨rfl, rfl, rfl, rfl⟩

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
/-- Proof that `1786` and `1799` share identical normalized text digest and length
while remaining distinct structural nodes (`isInBrief = false` vs `true`). -/
theorem duplicate_sha_1786_1799_distinct :
    node1786.cccId ≠ node1799.cccId ∧
    node1786.isInBrief = false ∧
    node1799.isInBrief = true ∧
    node1786.charLength = 182 ∧
    node1799.charLength = 182 ∧
    node1786.textSha256 = node1799.textSha256 ∧
    (1786 ∈ node1799.summarizesBodyIds) :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-!
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Verification that *In Brief* block `B51` binds `1795..1802` to `1776..1794`. -/
theorem block_B51_verified :
    blockValid inBriefBlock_51 = true ∧
    inBriefBlock_51.bodyIds =
      [1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785,
       1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794] ∧
    inBriefBlock_51.inBriefIds =
      [1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802] :=
  ⟨inBriefBlock_51_valid, rfl, rfl⟩

/-! ### 3. Core Enumerations & Taxonomies for Moral Conscience -/

/-!
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
-/
/-- Verdict polarity pronounced by conscience on a specific concrete choice. -/
inductive ChoiceVerdict where
  | approvesGood
  | denouncesEvil
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
-/
/-- Three temporal standpoints in which practical reason evaluates a concrete act. -/
inductive ActTemporalPhase where
  | prospective
  | concurrent
  | retrospective
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
-/
/-- Three structural moments integrated in an upright moral conscience. -/
inductive ConscienceOperationMoment where
  | synderesis
  | practicalDiscernment
  | concreteJudgment
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
-/
/-- Body-paragraph outcome dichotomy for conscience facing a moral choice (`CCC 1786`). -/
inductive BodyJudgmentOutcome1786 where
  | rightAccordingToReasonAndDivineLaw
  | erroneousDepartingFromThem
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
/-- *In Brief* outcome dichotomy summarizing conscience facing a moral choice (`CCC 1799`). -/
inductive InBriefJudgmentOutcome1799 where
  | rightJudgment
  | erroneousJudgment
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
-/
/-- Six recognized sources of erroneous judgment in moral conduct (`CCC 1792`). -/
inductive ConscienceErrorSource where
  | ignoranceOfChristAndGospel
  | badExampleFromOthers
  | enslavementToPassions
  | falseAutonomyOfConscience
  | rejectionOfChurchTeaching
  | lackOfConversionAndCharity
  deriving DecidableEq, Repr, BEq

/-! ### 4. Paragraph-by-Paragraph Body Structures (`CCC 1776..1794`) -/

/-!
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
-/
/-- Interior divine law discovered in conscience as humanity's secret core (`CCC 1776`). -/
structure InteriorLawSanctuary1776 where
  lawDiscoveredNotSelfAuthored : Bool
  mustObeyDiscoveredLaw : Bool
  callsToLoveGoodAndShunEvil : Bool
  inscribedByGodInHeart : Bool
  secretCoreAndSanctuary : Bool
  aloneWithGodEchoingVoice : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
-/
def InteriorLawSanctuary1776.isSound (s : InteriorLawSanctuary1776) : Bool :=
  s.lawDiscoveredNotSelfAuthored &&
  s.mustObeyDiscoveredLaw &&
  s.callsToLoveGoodAndShunEvil &&
  s.inscribedByGodInHeart &&
  s.secretCoreAndSanctuary &&
  s.aloneWithGodEchoingVoice

/-!
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
-/
/-- Active moral conscience enjoining good, judging choices, and witnessing truth (`CCC 1777`). -/
structure ActiveConscienceWitness1777 where
  enjoinsGoodAndShunsEvil : Bool
  verdictFor : ObjectiveMorality → Option ChoiceVerdict
  verdictGood : verdictFor .morallyGood = some .approvesGood
  verdictEvil : verdictFor .morallyEvil = some .denouncesEvil
  witnessesTruthTowardSupremeGood : Bool
  welcomesCommandments : Bool
  prudentListenerHearsGod : Bool

/-!
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
-/
def ActiveConscienceWitness1777.isSound (w : ActiveConscienceWitness1777) : Bool :=
  w.enjoinsGoodAndShunsEvil &&
  w.witnessesTruthTowardSupremeGood &&
  w.welcomesCommandments &&
  w.prudentListenerHearsGod

/-!
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
-/
/-- Conscience as rational judgment across three temporal phases recognizing divine law (`CCC 1778`). -/
structure RationalJudgment1778 where
  discernQuality : ActTemporalPhase → MoralAct → ObjectiveMorality
  agreesWithKernelEval :
    ∀ ph a, discernQuality ph a = a.evaluateObjective
  obligedToFollowKnownRight : Bool
  perceivesDivineLawPrescriptions : Bool
  conveysDutyAccountabilityWarningPromise : Bool
  messengerInNatureAndGrace : Bool

/-!
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
-/
def RationalJudgment1778.isSound (r : RationalJudgment1778) : Bool :=
  r.obligedToFollowKnownRight &&
  r.perceivesDivineLawPrescriptions &&
  r.conveysDutyAccountabilityWarningPromise &&
  r.messengerInNatureAndGrace

/-!
@provenance ccc_id=1779 span=0..386 register=R3_DEONTIC
-/
/-- Requirement of interior self-presence and self-examination before God (`CCC 1779`). -/
structure InteriorityRequirement1779 where
  selfPresenceNeededToHearVoice : Bool
  distractionObscuresReflection : Bool
  practicesIntrospectionAndQuestioning : Bool
  seesGodAsWitness : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1779 span=0..386 register=R3_DEONTIC
-/
def InteriorityRequirement1779.isSound (i : InteriorityRequirement1779) : Bool :=
  i.selfPresenceNeededToHearVoice &&
  i.distractionObscuresReflection &&
  i.practicesIntrospectionAndQuestioning &&
  i.seesGodAsWitness

/-!
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
-/
/-- Upright conscience integrating synderesis, practical discernment, and concrete judgment (`CCC 1780`). -/
structure ThreeMomentConscience1780 where
  Moment : Type
  synderesisMoment : Moment
  discernmentMoment : Moment
  judgmentMoment : Moment
  synNeDisc : synderesisMoment ≠ discernmentMoment
  discNeJudg : discernmentMoment ≠ judgmentMoment
  synNeJudg : synderesisMoment ≠ judgmentMoment
  dignityRequiresUprightness : Bool
  recognizesPracticalTruth : Bool
  prudentChoosesInConformity : Bool

/-!
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
-/
def ThreeMomentConscience1780.isSound (t : ThreeMomentConscience1780) : Bool :=
  t.dignityRequiresUprightness &&
  t.recognizesPracticalTruth &&
  t.prudentChoosesInConformity

/-!
@provenance ccc_id=1781 span=0..669 register=R3_DEONTIC
-/
/-- Responsibility and post-fault witness of hope and mercy (`CCC 1781`). -/
structure ResponsibilityAndMercy1781 where
  enablesPersonalResponsibility : Bool
  witnessesUniversalGoodAfterEvil : Bool
  denouncesParticularEvilChoice : Bool
  verdictIsPledgeOfHopeAndMercy : Bool
  promptsForgivenessAndVirtueWithGrace : Bool
  godGreaterThanCondemningHeart : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1781 span=0..669 register=R3_DEONTIC
-/
def ResponsibilityAndMercy1781.isSound (r : ResponsibilityAndMercy1781) : Bool :=
  r.enablesPersonalResponsibility &&
  r.witnessesUniversalGoodAfterEvil &&
  r.denouncesParticularEvilChoice &&
  r.verdictIsPledgeOfHopeAndMercy &&
  r.promptsForgivenessAndVirtueWithGrace &&
  r.godGreaterThanCondemningHeart

/-!
@provenance ccc_id=1782 span=0..253 register=R3_DEONTIC
-/
/-- Right to act freely in conscience without coercion or obstruction (`CCC 1782`). -/
structure ConscienceFreedomRight1782 where
  freedom : HumanFreedom
  rightToPersonalMoralDecisions : Bool
  noCoercionAgainstConscience : Bool
  noPreventionFromFollowingConscience : Bool
  protectsReligiousMattersEspecially : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1782 span=0..253 register=R3_DEONTIC
-/
def ConscienceFreedomRight1782.isSound (c : ConscienceFreedomRight1782) : Bool :=
  c.freedom.isAuthenticExercise &&
  c.rightToPersonalMoralDecisions &&
  c.noCoercionAgainstConscience &&
  c.noPreventionFromFollowingConscience &&
  c.protectsReligiousMattersEspecially

/-!
@provenance ccc_id=1783 span=0..418 register=R3_DEONTIC
-/
/-- Duty to inform conscience and attributes of a well-formed judgment (`CCC 1783`). -/
structure WellFormedConscience1783 where
  mustBeInformedAndEnlightened : Bool
  uprightAndTruthful : Bool
  judgesByReasonWithCreatorTrueGood : Bool
  educationIndispensableAgainstNegativeInfluences : Bool
  resistsSinPreferringOwnJudgmentOverAuthority : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1783 span=0..418 register=R3_DEONTIC
-/
def WellFormedConscience1783.isSound (w : WellFormedConscience1783) : Bool :=
  w.mustBeInformedAndEnlightened &&
  w.uprightAndTruthful &&
  w.judgesByReasonWithCreatorTrueGood &&
  w.educationIndispensableAgainstNegativeInfluences &&
  w.resistsSinPreferringOwnJudgmentOverAuthority

/-!
@provenance ccc_id=1784 span=0..433 register=R3_DEONTIC
-/
/-- Lifelong character, pedagogy, and fruits of conscience education (`CCC 1784`). -/
structure LifelongEducation1784 where
  isLifelongTask : Bool
  awakensChildToInteriorLaw : Bool
  prudentEducationTeachesVirtue : Bool
  countersFearEgoismPrideResentmentComplacency : Bool
  guaranteesFreedomAndPeaceOfHeart : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1784 span=0..433 register=R3_DEONTIC
-/
def LifelongEducation1784.isSound (l : LifelongEducation1784) : Bool :=
  l.isLifelongTask &&
  l.awakensChildToInteriorLaw &&
  l.prudentEducationTeachesVirtue &&
  l.countersFearEgoismPrideResentmentComplacency &&
  l.guaranteesFreedomAndPeaceOfHeart

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
-/
/-- Body classification mapping a `ConscienceJudgment` to right or erroneous outcome (`CCC 1786`). -/
def classifyBodyJudgment1786 (j : ConscienceJudgment) : BodyJudgmentOutcome1786 :=
  if j.attunedToObjectiveOrder then .rightAccordingToReasonAndDivineLaw
  else .erroneousDepartingFromThem

/-!
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
-/
/-- Body claim (`CCC 1786`, `isInBrief = false`): right and erroneous judgments are
mutually exclusive and exhaustive for every conscience judgment. -/
theorem body1786_right_or_erroneous (j : ConscienceJudgment) :
    (classifyBodyJudgment1786 j = .rightAccordingToReasonAndDivineLaw ↔
      j.attunedToObjectiveOrder = true) ∧
    (classifyBodyJudgment1786 j = .erroneousDepartingFromThem ↔
      j.attunedToObjectiveOrder = false) := by
  unfold classifyBodyJudgment1786
  cases j.attunedToObjectiveOrder <;> simp

/-!
@provenance ccc_id=1787 span=0..214 register=R3_DEONTIC
-/
/-- Duty to seek good and discern divine law even in uncertain moral situations (`CCC 1787`). -/
structure UncertainChoiceDuty1787 where
  situationsMayObscureAssurance : Bool
  mustAlwaysSeriouslySeekRightAndGood : Bool
  mustDiscernDivineWillInLaw : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1787 span=0..214 register=R3_DEONTIC
-/
def UncertainChoiceDuty1787.isSound (u : UncertainChoiceDuty1787) : Bool :=
  u.situationsMayObscureAssurance &&
  u.mustAlwaysSeriouslySeekRightAndGood &&
  u.mustDiscernDivineWillInLaw

/-!
@provenance ccc_id=1788 span=0..212 register=R3_DEONTIC
-/
/-- Aids for practical discernment of experience and signs of the times (`CCC 1788`). -/
structure DiscernmentAids1788 where
  interpretsExperienceAndSigns : Bool
  assistedByPrudence : Bool
  assistedByCompetentAdvice : Bool
  assistedByHolySpiritAndGifts : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1788 span=0..212 register=R3_DEONTIC
-/
def DiscernmentAids1788.isSound (d : DiscernmentAids1788) : Bool :=
  d.interpretsExperienceAndSigns &&
  d.assistedByPrudence &&
  d.assistedByCompetentAdvice &&
  d.assistedByHolySpiritAndGifts

/-!
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
-/
/-- Three universal moral rules binding in every situation (`CCC 1789`). -/
structure UniversalConscienceRules1789 where
  polarity : MoralPreceptPolarity
  neverDoEvilForGoodResult : Bool
  goldenRuleReciprocity : Bool
  charityRespectsNeighborConscience : Bool
  avoidsCausingBrotherToStumble : Bool
  negativeBindsAlways : polarity.negativeSample.bindsSemperEtProSemper = true
  noProportionateException : polarity.negativeSample.admitsNoProportionateException = true

/-!
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
-/
def UniversalConscienceRules1789.isSound (u : UniversalConscienceRules1789) : Bool :=
  u.polarity.isCanonical &&
  u.neverDoEvilForGoodResult &&
  u.goldenRuleReciprocity &&
  u.charityRespectsNeighborConscience &&
  u.avoidsCausingBrotherToStumble

/-!
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
-/
/-- Obligation to obey certain conscience alongside fallibility (`CCC 1790`). -/
structure CertainConscienceDuty1790 where
  mustObeyCertainJudgment : Bool
  deliberateViolationSelfCondemns : Bool
  canRemainIgnorantAndErr : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
-/
def CertainConscienceDuty1790.isSound (c : CertainConscienceDuty1790) : Bool :=
  c.mustObeyCertainJudgment &&
  c.deliberateViolationSelfCondemns &&
  c.canRemainIgnorantAndErr

/-!
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
-/
/-- Acting deliberately against one's certain judgment constitutes self-condemning violation. -/
def isSelfCondemningViolation (certainJudgment : Bool) (j : ConscienceJudgment) : Bool :=
  certainJudgment && !j.followsJudgmentInGoodFaith

/-!
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
-/
/-- Culpable erroneous conscience: erroneous judgment with personal negligence or non-invincible ignorance (`CCC 1791`). -/
def isCulpablyErroneous (j : ConscienceJudgment) : Bool :=
  !j.attunedToObjectiveOrder && (!j.invincibleIgnorance || j.culpableNegligence)

/-!
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
-/
/-- Causes and imputability of culpable ignorance (`CCC 1791`). -/
structure CulpableIgnorance1791 where
  littleTroubleSeekingTruth : Bool
  blindedByHabitualSin : Bool
  personalResponsibilityImputed : Bool
  culpableForCommittedEvil : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
-/
def CulpableIgnorance1791.isSound (c : CulpableIgnorance1791) : Bool :=
  c.littleTroubleSeekingTruth &&
  c.blindedByHabitualSin &&
  c.personalResponsibilityImputed &&
  c.culpableForCommittedEvil

/-!
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
-/
/-- Catalog verifying all six error sources enumerated in `CCC 1792`. -/
def allErrorSources1792 : List ConscienceErrorSource :=
  [ .ignoranceOfChristAndGospel,
    .badExampleFromOthers,
    .enslavementToPassions,
    .falseAutonomyOfConscience,
    .rejectionOfChurchTeaching,
    .lackOfConversionAndCharity ]

/-!
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
-/
theorem allErrorSources1792_distinct_and_complete :
    allErrorSources1792.length = 6 ∧ allErrorSources1792.Nodup := by
  decide

/-!
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
-/
/-- Inculpable / invincible erroneous conscience preserves objective disorder while removing imputability (`CCC 1793`). -/
structure InvincibleError1793 where
  judgment : ConscienceJudgment
  inculpable : judgment.isInculpablyErroneous = true
  evilNotImputed : Bool
  evilRemainsPrivationAndDisorder : Bool
  mustWorkToCorrectErrors : Bool

/-!
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
-/
def InvincibleError1793.isSound (e : InvincibleError1793) : Bool :=
  e.evilNotImputed &&
  e.evilRemainsPrivationAndDisorder &&
  e.mustWorkToCorrectErrors

/-!
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
-/
/-- Faith-enlightened conscience, charity triad, and movement toward objective norms (`CCC 1794`). -/
structure EnlightenedConscience1794 where
  enlightenedByTrueFaith : Bool
  charityFromPureHeartGoodConscienceFaith : Bool
  turnsFromBlindChoiceToObjectiveStandards : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
-/
def EnlightenedConscience1794.isSound (e : EnlightenedConscience1794) : Bool :=
  e.enlightenedByTrueFaith &&
  e.charityFromPureHeartGoodConscienceFaith &&
  e.turnsFromBlindChoiceToObjectiveStandards

/-! ### 5. Integrated Article 6 System Structure -/

/-!
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
-/
/-- Integrated Track B formal specification of Article 6 (`CCC 1776..1794`). -/
structure MoralConscienceSystem where
  sanctuary1776 : InteriorLawSanctuary1776
  witness1777 : ActiveConscienceWitness1777
  judgment1778 : RationalJudgment1778
  interiority1779 : InteriorityRequirement1779
  moments1780 : ThreeMomentConscience1780
  mercy1781 : ResponsibilityAndMercy1781
  freedom1782 : ConscienceFreedomRight1782
  formation1783 : WellFormedConscience1783
  education1784 : LifelongEducation1784
  pastoral1785 : FormationPastoralRecord1785
  uncertain1787 : UncertainChoiceDuty1787
  discernment1788 : DiscernmentAids1788
  rules1789 : UniversalConscienceRules1789
  certainDuty1790 : CertainConscienceDuty1790
  culpable1791 : CulpableIgnorance1791
  invincible1793 : InvincibleError1793
  enlightened1794 : EnlightenedConscience1794

/-- Soundness predicate aggregating all Article 6 body components. -/
def MoralConscienceSystem.isSound (sys : MoralConscienceSystem) : Bool :=
  sys.sanctuary1776.isSound &&
  sys.witness1777.isSound &&
  sys.judgment1778.isSound &&
  sys.interiority1779.isSound &&
  sys.moments1780.isSound &&
  sys.mercy1781.isSound &&
  sys.freedom1782.isSound &&
  sys.formation1783.isSound &&
  sys.education1784.isSound &&
  sys.pastoral1785.aids.isComplete &&
  sys.uncertain1787.isSound &&
  sys.discernment1788.isSound &&
  sys.rules1789.isSound &&
  sys.certainDuty1790.isSound &&
  sys.culpable1791.isSound &&
  sys.invincible1793.isSound &&
  sys.enlightened1794.isSound

/-! ### 6. Core Substantive Theorems (Error Distinction, Freedom, Anti-Proportionalism) -/

/-!
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
-/
/-- Rule 1 of `CCC 1789` connects exceptionless negative precepts to `Kernel.Deontic`
anti-proportionalism and double-effect inadmissibility. -/
theorem rule1789_blocks_evil_means_and_proportionalism
    (u : UniversalConscienceRules1789)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (d : DoubleEffectBoundary)
    (hbad : d.chosenObjectGoodOrNeutral = false ∨ d.goodEffectNotViaEvilMeans = false) :
    u.polarity.negativeSample.bindsSemperEtProSemper = true ∧
    u.polarity.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil ∧
    d.isAdmissible = false := by
  have hneg := negative_universal_forbids_proportionalism u.polarity a hdelib hdis
  exact ⟨hneg.1, hneg.2.1, hneg.2.2, DoubleEffectBoundary.chosen_evil_means_inadmissible d hbad⟩

/-!
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
-/
/-- Mutual exclusivity between inculpably erroneous and culpably erroneous conscience. -/
theorem inculpable_and_culpable_disjoint (j : ConscienceJudgment) :
    ¬ (j.isInculpablyErroneous = true ∧ isCulpablyErroneous j = true) := by
  intro ⟨hinc, hculp⟩
  simp only [ConscienceJudgment.isInculpablyErroneous, Bool.and_eq_true, Bool.not_eq_true'] at hinc
  simp only [isCulpablyErroneous, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hculp
  rcases hculp.2 with hnotinv | hneg
  · rw [hinc.1.2] at hnotinv
    cases hnotinv
  · rw [hinc.2] at hneg
    cases hneg

/-!
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
-/
/-- For an act with an intrinsically disordered object committed under invincible
non-culpable ignorance, objective evil persists while subjective imputability vanishes. -/
theorem invincible_error_separates_evil_from_guilt
    (e : InvincibleError1793) (a : MoralAct)
    (hmatch : a.conscience = e.judgment)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    a.evaluateObjective = .morallyEvil ∧
    a.evaluateSubjectiveCulpability = .nonImputable ∧
    isCulpablyErroneous e.judgment = false := by
  have hinc := e.inculpable
  simp only [ConscienceJudgment.isInculpablyErroneous, Bool.and_eq_true, Bool.not_eq_true'] at hinc
  have hsep := invincible_ignorance_separates_objective_from_subjective a hdelib hdis
    (by rw [hmatch]; exact hinc.1.2)
    (by rw [hmatch]; exact hinc.2)
  have hnotculp : isCulpablyErroneous e.judgment = false := by
    simp [isCulpablyErroneous, hinc.1.2, hinc.2]
  exact ⟨hsep.1, hsep.2, hnotculp⟩

/-!
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
-/
/-- When an intrinsically disordered deliberate act proceeds from an erroneous conscience
with culpable negligence and no negating or diminishing circumstances, subjective
culpability is full. -/
theorem culpable_error_retains_full_culpability
    (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (herr : a.conscience.attunedToObjectiveOrder = false)
    (hneg : a.conscience.culpableNegligence = true)
    (hnoNeg : a.circumstances.any (fun c => c.responsibilityModifier == .negated) = false)
    (hnoDim : a.circumstances.any (fun c => c.responsibilityModifier == .diminished) = false) :
    isCulpablyErroneous a.conscience = true ∧
    a.evaluateObjective = .morallyEvil ∧
    a.evaluateSubjectiveCulpability = .fullCulpability := by
  have hev : a.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good a hdelib hdis
  have hculp : isCulpablyErroneous a.conscience = true := by
    simp [isCulpablyErroneous, herr, hneg]
  have hsubj : a.evaluateSubjectiveCulpability = .fullCulpability := by
    have hb : (ObjectiveMorality.morallyEvil != ObjectiveMorality.morallyEvil) = false := rfl
    simp [MoralAct.evaluateSubjectiveCulpability, hev, hb, hneg, hnoNeg, hnoDim]
  exact ⟨hculp, hev, hsubj⟩

/-!
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
-/
/-- Acting without good-faith adherence against a certain judgment triggers self-condemnation (`CCC 1790`). -/
theorem acting_against_certain_conscience_self_condemns
    (j : ConscienceJudgment) (hagainst : j.followsJudgmentInGoodFaith = false) :
    isSelfCondemningViolation true j = true := by
  simp [isSelfCondemningViolation, hagainst]

/-!
@provenance ccc_id=1782 span=0..253 register=R3_DEONTIC
-/
/-- Coercion destroys authentic exercise of freedom in conscience (`CCC 1782`). -/
theorem coerced_conscience_not_authentic (c : ConscienceFreedomRight1782)
    (hcoerced : c.freedom.coercedOrCompelled = true) :
    c.freedom.isAuthenticExercise = false ∧ c.isSound = false := by
  have hf : c.freedom.isAuthenticExercise = false := by
    simp [HumanFreedom.isAuthenticExercise, hcoerced]
  exact ⟨hf, by simp [ConscienceFreedomRight1782.isSound, hf]⟩

/-!
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
-/
/-- All three moments of conscience are pairwise distinct (`CCC 1780`). -/
theorem three_moments_pairwise_distinct (t : ThreeMomentConscience1780) :
    t.synderesisMoment ≠ t.discernmentMoment ∧
    t.discernmentMoment ≠ t.judgmentMoment ∧
    t.synderesisMoment ≠ t.judgmentMoment :=
  ⟨t.synNeDisc, t.discNeJudg, t.synNeJudg⟩

/-! ### 7. *In Brief* Block `B51` (`CCC 1795..1802`) Entailment Theorems -/

/-!
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1795` statement derived from body `CCC 1776`. -/
structure InBrief1795 where
  secretCoreSanctuary : Bool
  aloneWithGodEchoingVoice : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
-/
theorem inBrief1795_from_body1776 (s : InteriorLawSanctuary1776) (hs : s.isSound = true) :
    ∃ b : InBrief1795, b.secretCoreSanctuary = true ∧ b.aloneWithGodEchoingVoice = true := by
  simp only [InteriorLawSanctuary1776.isSound, Bool.and_eq_true] at hs
  exact ⟨{ secretCoreSanctuary := s.secretCoreAndSanctuary
           aloneWithGodEchoingVoice := s.aloneWithGodEchoingVoice }, hs.1.2, hs.2⟩

/-!
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1796` statement derived from body `CCC 1778`. -/
structure InBrief1796 where
  recognizesQuality : MoralAct → ObjectiveMorality
  matchesKernel : ∀ a, recognizesQuality a = a.evaluateObjective

/-!
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
-/
theorem inBrief1796_from_body1778 (r : RationalJudgment1778) :
    ∃ b : InBrief1796, ∀ a, b.recognizesQuality a = r.discernQuality .prospective a := by
  refine ⟨{ recognizesQuality := fun a => r.discernQuality .prospective a
            matchesKernel := fun a => r.agreesWithKernelEval .prospective a }, fun _ => rfl⟩

/-!
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1797` statement derived from body `CCC 1781` via explicit bridge hypothesis. -/
structure InBrief1797 where
  pledgeOfConversionAndHope : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
-/
/-- Deriving `CCC 1797` from `CCC 1781` explicitly isolates the lexical bridge equating
hope-mercy-forgiveness call (`1781`) to a pledge of conversion and hope (`1797`). -/
theorem inBrief1797_from_body1781 (r : ResponsibilityAndMercy1781) (hr : r.isSound = true)
    (bridgeMercyForgivenessImpliesConversion :
      r.verdictIsPledgeOfHopeAndMercy = true →
      r.promptsForgivenessAndVirtueWithGrace = true →
      ∀ (p : InBrief1797), p.pledgeOfConversionAndHope =
        (r.verdictIsPledgeOfHopeAndMercy && r.promptsForgivenessAndVirtueWithGrace)) :
    ∃ b : InBrief1797, b.pledgeOfConversionAndHope = true := by
  simp only [ResponsibilityAndMercy1781.isSound, Bool.and_eq_true] at hr
  have h1 : r.verdictIsPledgeOfHopeAndMercy = true := hr.1.1.2
  have h2 : r.promptsForgivenessAndVirtueWithGrace = true := hr.1.2
  let b : InBrief1797 :=
    { pledgeOfConversionAndHope :=
        r.verdictIsPledgeOfHopeAndMercy && r.promptsForgivenessAndVirtueWithGrace }
  have hb := bridgeMercyForgivenessImpliesConversion h1 h2 b
  exact ⟨b, by simp [hb, h1, h2]⟩

/-!
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1798` statement derived from body `CCC 1783` via explicit bridge hypothesis. -/
structure InBrief1798 where
  uprightAndTruthful : Bool
  judgesByReasonWithCreatorGood : Bool
  everyoneMustUseMeansToForm : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
-/
/-- Deriving `CCC 1798` from `CCC 1783` explicitly surfaces the normative bridge from
indispensable education (`1783`) to universal duty to use formation means (`1798`). -/
theorem inBrief1798_from_body1783 (w : WellFormedConscience1783) (hw : w.isSound = true)
    (bridgeIndispensableToUniversalDuty :
      w.mustBeInformedAndEnlightened = true →
      w.educationIndispensableAgainstNegativeInfluences = true →
      Bool)
    (hbridge :
      bridgeIndispensableToUniversalDuty
        (by simp only [WellFormedConscience1783.isSound, Bool.and_eq_true] at hw; exact hw.1.1.1.1)
        (by simp only [WellFormedConscience1783.isSound, Bool.and_eq_true] at hw; exact hw.1.2) = true) :
    ∃ b : InBrief1798,
      b.uprightAndTruthful = true ∧
      b.judgesByReasonWithCreatorGood = true ∧
      b.everyoneMustUseMeansToForm = true := by
  have hw' := hw
  simp only [WellFormedConscience1783.isSound, Bool.and_eq_true] at hw'
  exact ⟨{ uprightAndTruthful := w.uprightAndTruthful
           judgesByReasonWithCreatorGood := w.judgesByReasonWithCreatorTrueGood
           everyoneMustUseMeansToForm :=
             bridgeIndispensableToUniversalDuty hw'.1.1.1.1 hw'.1.2 },
         hw'.1.1.1.2, hw'.1.1.2, hbridge⟩

/-!
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
/-- Mapping from body dichotomy (`1786`) to *In Brief* dichotomy (`1799`). -/
def mapBody1786ToInBrief1799 : BodyJudgmentOutcome1786 → InBriefJudgmentOutcome1799
  | .rightAccordingToReasonAndDivineLaw => .rightJudgment
  | .erroneousDepartingFromThem => .erroneousJudgment

/-!
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
-/
/-- Distinct *In Brief* entailment theorem for `CCC 1799` (`isInBrief = true`)
derived from body paragraph `CCC 1786` (`isInBrief = false`). -/
theorem inBrief1799_from_body1786 (j : ConscienceJudgment) :
    node1786.isInBrief = false ∧
    node1799.isInBrief = true ∧
    (mapBody1786ToInBrief1799 (classifyBodyJudgment1786 j) = .rightJudgment ↔
      j.attunedToObjectiveOrder = true) ∧
    (mapBody1786ToInBrief1799 (classifyBodyJudgment1786 j) = .erroneousJudgment ↔
      j.attunedToObjectiveOrder = false) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases h : j.attunedToObjectiveOrder <;>
      simp [classifyBodyJudgment1786, mapBody1786ToInBrief1799, h]
  · cases h : j.attunedToObjectiveOrder <;>
      simp [classifyBodyJudgment1786, mapBody1786ToInBrief1799, h]

/-!
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1800` statement derived directly from body `CCC 1790`. -/
structure InBrief1800 where
  mustObeyCertainJudgment : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
-/
theorem inBrief1800_from_body1790 (c : CertainConscienceDuty1790) (hc : c.isSound = true) :
    ∃ b : InBrief1800, b.mustObeyCertainJudgment = true := by
  simp only [CertainConscienceDuty1790.isSound, Bool.and_eq_true] at hc
  exact ⟨{ mustObeyCertainJudgment := c.mustObeyCertainJudgment }, hc.1.1⟩

/-!
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1801` statement derived from body `CCC 1790` + `CCC 1791`. -/
structure InBrief1801 where
  canRemainIgnorantOrErr : Bool
  notAlwaysFreeOfGuilt : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
-/
/-- Deriving `CCC 1801` from `CCC 1790` and `CCC 1791` explicitly surfaces the bridge
turning "often imputable / culpable" (`1791`) into "not always free of guilt" (`1801`). -/
theorem inBrief1801_from_body1790_1791
    (c90 : CertainConscienceDuty1790) (hc90 : c90.isSound = true)
    (c91 : CulpableIgnorance1791) (hc91 : c91.isSound = true)
    (bridgeCulpableExistsImpliesNotAlwaysGuiltFree :
      c91.culpableForCommittedEvil = true →
      ∃ j : ConscienceJudgment, isCulpablyErroneous j = true) :
    ∃ b : InBrief1801,
      b.canRemainIgnorantOrErr = true ∧
      b.notAlwaysFreeOfGuilt = true ∧
      (∃ j : ConscienceJudgment, isCulpablyErroneous j = true) := by
  simp only [CertainConscienceDuty1790.isSound, Bool.and_eq_true] at hc90
  simp only [CulpableIgnorance1791.isSound, Bool.and_eq_true] at hc91
  have hex := bridgeCulpableExistsImpliesNotAlwaysGuiltFree hc91.2
  exact ⟨{ canRemainIgnorantOrErr := c90.canRemainIgnorantAndErr
           notAlwaysFreeOfGuilt := c91.culpableForCommittedEvil },
         hc90.2, hc91.2, hex⟩

/-!
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
-/
/-- Secondary-register correspondence between pastoral record `1785` and *In Brief* `1802`. -/
theorem inBrief1802_from_pastoral1785 (rec : FormationPastoralRecord1785)
    (hcomplete : rec.aids.isComplete = true) :
    ∃ s : InBriefFormation1802,
      s.wordOfGodIlluminatesPath = true ∧
      s.assimilatedInFaithAndPrayer = true ∧
      s.enactedInPractice = true ∧
      s.formsMoralConscience = true := by
  simp only [ConscienceFormationAids1785.isComplete, Bool.and_eq_true] at hcomplete
  exact ⟨{ anchor := pastoralAnchor1802
           wordOfGodIlluminatesPath := rec.aids.wordOfGodAsLight
           assimilatedInFaithAndPrayer := rec.aids.assimilatedInFaithAndPrayer
           enactedInPractice := rec.aids.putIntoPractice
           formsMoralConscience :=
             rec.aids.wordOfGodAsLight &&
             rec.aids.assimilatedInFaithAndPrayer &&
             rec.aids.putIntoPractice
           anchorIs1802 := rfl
           anchorIsInBrief := rfl },
         hcomplete.1.1.1.1.1.1,
         hcomplete.1.1.1.1.1.2,
         hcomplete.1.1.1.1.2,
         by simp [hcomplete.1.1.1.1.1.1, hcomplete.1.1.1.1.1.2, hcomplete.1.1.1.1.2]⟩

/-! ### 8. Concrete Constructive Witnesses (Zero Vacuity) -/

private def samplePolarity1789 : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noEvilForGood"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "goldenRule"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleRightJudgment : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def sampleInvincibleErroneousJudgment : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := true
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def sampleCulpableErroneousJudgment : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := false
    culpableNegligence := true
    followsJudgmentInGoodFaith := true }

/-- Concrete inhabited witness for `MoralConscienceSystem` demonstrating distinctness
of judgments, moments, error classes, and duplicate-text anchors (`1786` vs `1799`). -/
def canonicalMoralConscienceWitness : MoralConscienceSystem :=
  { sanctuary1776 :=
      { lawDiscoveredNotSelfAuthored := true
        mustObeyDiscoveredLaw := true
        callsToLoveGoodAndShunEvil := true
        inscribedByGodInHeart := true
        secretCoreAndSanctuary := true
        aloneWithGodEchoingVoice := true }
    witness1777 :=
      { enjoinsGoodAndShunsEvil := true
        verdictFor := fun
          | .morallyGood => some .approvesGood
          | .morallyEvil => some .denouncesEvil
          | .nonDeliberate => none
        verdictGood := rfl
        verdictEvil := rfl
        witnessesTruthTowardSupremeGood := true
        welcomesCommandments := true
        prudentListenerHearsGod := true }
    judgment1778 :=
      { discernQuality := fun _ a => a.evaluateObjective
        agreesWithKernelEval := fun _ _ => rfl
        obligedToFollowKnownRight := true
        perceivesDivineLawPrescriptions := true
        conveysDutyAccountabilityWarningPromise := true
        messengerInNatureAndGrace := true }
    interiority1779 :=
      { selfPresenceNeededToHearVoice := true
        distractionObscuresReflection := true
        practicesIntrospectionAndQuestioning := true
        seesGodAsWitness := true }
    moments1780 :=
      { Moment := ConscienceOperationMoment
        synderesisMoment := .synderesis
        discernmentMoment := .practicalDiscernment
        judgmentMoment := .concreteJudgment
        synNeDisc := by intro h; cases h
        discNeJudg := by intro h; cases h
        synNeJudg := by intro h; cases h
        dignityRequiresUprightness := true
        recognizesPracticalTruth := true
        prudentChoosesInConformity := true }
    mercy1781 :=
      { enablesPersonalResponsibility := true
        witnessesUniversalGoodAfterEvil := true
        denouncesParticularEvilChoice := true
        verdictIsPledgeOfHopeAndMercy := true
        promptsForgivenessAndVirtueWithGrace := true
        godGreaterThanCondemningHeart := true }
    freedom1782 :=
      { freedom :=
          { hasReasonAndWill := true
            freeConsent := true
            cooperatingWithGrace := true
            coercedOrCompelled := false }
        rightToPersonalMoralDecisions := true
        noCoercionAgainstConscience := true
        noPreventionFromFollowingConscience := true
        protectsReligiousMattersEspecially := true }
    formation1783 :=
      { mustBeInformedAndEnlightened := true
        uprightAndTruthful := true
        judgesByReasonWithCreatorTrueGood := true
        educationIndispensableAgainstNegativeInfluences := true
        resistsSinPreferringOwnJudgmentOverAuthority := true }
    education1784 :=
      { isLifelongTask := true
        awakensChildToInteriorLaw := true
        prudentEducationTeachesVirtue := true
        countersFearEgoismPrideResentmentComplacency := true
        guaranteesFreedomAndPeaceOfHeart := true }
    pastoral1785 :=
      { anchor := pastoralAnchor1785
        liturgical := scripturalAnchor1785
        aids :=
          { wordOfGodAsLight := true
            assimilatedInFaithAndPrayer := true
            putIntoPractice := true
            examinedBeforeCross := true
            assistedByHolySpiritGifts := true
            aidedByOthersWitnessAndAdvice := true
            guidedByChurchTeaching := true }
        anchorMatches1785 := rfl
        liturgicalMatchesAnchor := rfl }
    uncertain1787 :=
      { situationsMayObscureAssurance := true
        mustAlwaysSeriouslySeekRightAndGood := true
        mustDiscernDivineWillInLaw := true }
    discernment1788 :=
      { interpretsExperienceAndSigns := true
        assistedByPrudence := true
        assistedByCompetentAdvice := true
        assistedByHolySpiritAndGifts := true }
    rules1789 :=
      { polarity := samplePolarity1789
        neverDoEvilForGoodResult := true
        goldenRuleReciprocity := true
        charityRespectsNeighborConscience := true
        avoidsCausingBrotherToStumble := true
        negativeBindsAlways := rfl
        noProportionateException := rfl }
    certainDuty1790 :=
      { mustObeyCertainJudgment := true
        deliberateViolationSelfCondemns := true
        canRemainIgnorantAndErr := true }
    culpable1791 :=
      { littleTroubleSeekingTruth := true
        blindedByHabitualSin := true
        personalResponsibilityImputed := true
        culpableForCommittedEvil := true }
    invincible1793 :=
      { judgment := sampleInvincibleErroneousJudgment
        inculpable := rfl
        evilNotImputed := true
        evilRemainsPrivationAndDisorder := true
        mustWorkToCorrectErrors := true }
    enlightened1794 :=
      { enlightenedByTrueFaith := true
        charityFromPureHeartGoodConscienceFaith := true
        turnsFromBlindChoiceToObjectiveStandards := true } }

/-- Verification that the witness is sound and separates right, invincible, and culpable judgments. -/
theorem canonicalWitness_sound_and_separated :
    canonicalMoralConscienceWitness.isSound = true ∧
    classifyBodyJudgment1786 sampleRightJudgment = .rightAccordingToReasonAndDivineLaw ∧
    classifyBodyJudgment1786 sampleInvincibleErroneousJudgment = .erroneousDepartingFromThem ∧
    classifyBodyJudgment1786 sampleCulpableErroneousJudgment = .erroneousDepartingFromThem ∧
    sampleInvincibleErroneousJudgment.isInculpablyErroneous = true ∧
    isCulpablyErroneous sampleInvincibleErroneousJudgment = false ∧
    sampleCulpableErroneousJudgment.isInculpablyErroneous = false ∧
    isCulpablyErroneous sampleCulpableErroneousJudgment = true ∧
    sampleRightJudgment ≠ sampleInvincibleErroneousJudgment ∧
    sampleInvincibleErroneousJudgment ≠ sampleCulpableErroneousJudgment := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

end FormalCCC.BlindB.Pillar3.MoralConscience
