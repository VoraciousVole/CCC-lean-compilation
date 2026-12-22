import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.MoralConscience
import FormalCCC.BlindB.Pillar3.MoralConscience
import FormalCCC.ImplicitPremises.Pillar3.MoralConscience

/-!
Adjudicated canonical formalization of Cluster `P3_07_MoralConscience`
(`CCC 1776..1802`, Tier 1, `inBriefBlock_51` / `B51`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.MoralConscience`
  and `FormalCCC.BlindB.Pillar3.MoralConscience` over literal `CCC 1776..1794` body text.
- Covers all `27 / 27` paragraphs (`0 R1, 0 R2, 25 R3, 2 R4`), with both `R4_PASTORAL`
  nodes (`1785` and `1802`) anchored non-vacuously via `Kernel.PastoralAnchor`
  (plus `Kernel.LiturgicalPrayerAnchor` for Scripture-footnoted `1785`).
- Preserves strict provenance separation for the duplicate-SHA pair (`T1-F11-06`,
  SHA-256 prefix `c18be4c8b9e8`, length `182`): `CCC 1786` (`isInBrief = false`) and
  `CCC 1799` (`isInBrief = true`) carry separate nodes, separate verdict enums,
  distinct provenance declarations, and explicit alignment via `IP-2082`.
- Isolates all *In Brief* `B51` and cross-cluster bridge assumptions inside
  `FormalCCC.ImplicitPremises.Pillar3.MoralConscience` (`IP-2080 .. IP-2086`).
- Keeps `CanonicalMoralConscienceModel` completely free of doctrinal proof constraints
  so Stage 3 counterfeit `M_heretic` mutants (including one-element collapse mutants)
  remain satisfiable without `CanonicalMoralConscienceBody`.
- Exposes `Ω₀`-alignable singletons (`trinity`, `ecclesial`, `freedom`, `postFallFreedom`,
  `conscience`, `moralPreceptPolarity`, `Person`, `Act`, `toKernelAct`,
  `personHasSanctifyingGrace`).

All comments use original paraphrased wording.
-/

namespace FormalCCC.Adjudicated.Pillar3.MoralConscience

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.MoralConscience
open FormalCCC.BlindA.Pillar3.MoralConscience
  (ActTemporalMode ConscienceOperation BodyChoiceVerdict InBriefChoiceVerdict
   UniversalMoralRule FormationHazard IgnoranceKind ErrorSourceKind
   FormationAidKind DiscernmentAidKind PastoralFormationBridge
   toKernelConscience)
open FormalCCC.BlindB.Pillar3.MoralConscience
  (ChoiceVerdict ActTemporalPhase ConscienceOperationMoment
   ConscienceErrorSource ConscienceFormationAids1785 InBriefFormation1802
   allErrorSources1792 isCulpablyErroneous isSelfCondemningViolation)

/-! ## Section 1: Block `B51` Alignment, `R4_PASTORAL` Anchors, & Duplicate-SHA Distinction (`1786` vs `1799`) -/

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Verified cluster descriptor for `P3_07_MoralConscience` (`CCC 1776..1802`).
-/
def adjClusterRef_P3_07 : ClusterRef :=
  { clusterId := "P3_07_MoralConscience"
    pillar := 3
    startId := 1776
    endId := 1802
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Ordered slice of all `27` structural nodes (`CCC 1776..1802`) from `p3Chunk01` and `p3Chunk02`.
-/
def adjMoralConscienceNodes : List ParagraphNode :=
  (p3Chunk01.drop 35) ++ (p3Chunk02.take 12)

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Verifies `inBriefBlock_51` (`B51`), exact `27`-node IDs (`1776..1802`), and primary
register totals (`0 R1, 0 R2, 25 R3, 2 R4`).
-/
theorem adjudicated_inBriefBlock_B51_aligned :
    adjClusterRef_P3_07.isValid = true ∧
    inBriefBlock_51.blockId = "B51" ∧
    inBriefBlock_51.pillar = 3 ∧
    blockValid inBriefBlock_51 = true ∧
    inBriefBlock_51.isCrossArticle = false ∧
    inBriefBlock_51.bodyIds = List.range' 1776 19 ∧
    inBriefBlock_51.inBriefIds = List.range' 1795 8 ∧
    adjMoralConscienceNodes.length = 27 ∧
    adjMoralConscienceNodes.map (·.cccId) = List.range' 1776 27 ∧
    adjMoralConscienceNodes.all nodeValid = true ∧
    adjMoralConscienceNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjMoralConscienceNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjMoralConscienceNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 25 ∧
    adjMoralConscienceNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 := by
  decide

/-- @provenance ccc_id=1785 span=0..348 register=R4_PASTORAL -/
def adjNode1785 : ParagraphNode := p3Chunk01[44]'(by decide)

/-- @provenance ccc_id=1802 span=0..148 register=R4_PASTORAL -/
def adjNode1802 : ParagraphNode := p3Chunk02[11]'(by decide)

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Structural node for Body paragraph `CCC 1786` (`isInBrief = false`, `len = 182`).
-/
def adjNode1786 : ParagraphNode := p3Chunk01[45]'(by decide)

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Structural node for *In Brief* paragraph `CCC 1799` (`isInBrief = true`, `len = 182`).
-/
def adjNode1799 : ParagraphNode := p3Chunk02[8]'(by decide)

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Metadata proof isolating Body paragraph `CCC 1786` (`isInBrief = false`).
-/
theorem adjBody1786_metadata :
    adjNode1786.cccId = 1786 ∧
    adjNode1786.isInBrief = false ∧
    adjNode1786.charLength = 182 ∧
    adjNode1786.primaryRegister = .R3_DEONTIC ∧
    1799 ∈ adjNode1786.summarizedByInBriefIds := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Metadata proof isolating *In Brief* paragraph `CCC 1799` (`isInBrief = true`).
-/
theorem adjInBrief1799_metadata :
    adjNode1799.cccId = 1799 ∧
    adjNode1799.isInBrief = true ∧
    adjNode1799.charLength = 182 ∧
    adjNode1799.primaryRegister = .R3_DEONTIC ∧
    1786 ∈ adjNode1799.summarizesBodyIds := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Duplicate-SHA distinctness theorem (`T1-F11-06`): `CCC 1786` (`isInBrief = false`)
and `CCC 1799` (`isInBrief = true`) share identical text SHA-256 and byte length (`182`),
yet remain distinct structural nodes with mutual `summarizes`/`summarizedBy` links.
-/
theorem duplicate_sha_1786_1799_distinct :
    adjNode1786.textSha256 = adjNode1799.textSha256 ∧
    adjNode1786.charLength = 182 ∧
    adjNode1799.charLength = 182 ∧
    adjNode1786.cccId = 1786 ∧
    adjNode1799.cccId = 1799 ∧
    adjNode1786.cccId ≠ adjNode1799.cccId ∧
    adjNode1786.isInBrief = false ∧
    adjNode1799.isInBrief = true ∧
    1786 ∈ adjNode1799.summarizesBodyIds ∧
    1799 ∈ adjNode1786.summarizedByInBriefIds ∧
    adjNode1786 ≠ adjNode1799 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide, by decide, ?_⟩
  intro h
  have hid : adjNode1786.cccId = adjNode1799.cccId := congrArg ParagraphNode.cccId h
  exact (by decide : (1786 : Nat) ≠ 1799) hid

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding Body pastoral paragraph `CCC 1785` to verified metadata.
-/
def adjPastoralAnchor_1785 : PastoralAnchor :=
  { node := adjNode1785
    span := { cccId := 1785, spanStart := 0, spanEnd := 348, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
Scripture-backed `LiturgicalPrayerAnchor` for `CCC 1785` (cross-ref `890`, footnotes 54–55).
-/
def adjLiturgicalAnchor_1785 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1785
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding *In Brief* pastoral paragraph `CCC 1802` (`footnotes=[]`).
-/
def adjPastoralAnchor_1802 : PastoralAnchor :=
  { node := adjNode1802
    span := { cccId := 1802, spanStart := 0, spanEnd := 148, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Verified structural link connecting Body pastoral `1785` to *In Brief* pastoral `1802`.
-/
def adjPastoralFormationBridge : PastoralFormationBridge :=
  { bodyAnchor := adjPastoralAnchor_1785
    inBriefAnchor := adjPastoralAnchor_1802
    bodyIs1785 := rfl
    inBriefIs1802 := rfl
    bodyNotInBrief := rfl
    inBriefFlagSet := rfl
    summarizesBody := by decide
    listedInBodySummary := by decide
    bodyHasMagisterialRef := by decide }

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Verifies bounds, distinctness, and magisterial cross-reference on both `R4_PASTORAL` anchors.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_1785.node.cccId = 1785 ∧
    adjPastoralAnchor_1802.node.cccId = 1802 ∧
    adjPastoralAnchor_1785.node.cccId ≠ adjPastoralAnchor_1802.node.cccId ∧
    adjPastoralAnchor_1785.span.spanEnd = 348 ∧
    adjPastoralAnchor_1802.span.spanEnd = 148 ∧
    adjPastoralAnchor_1785.node.marginCrossRefs = [890] ∧
    adjLiturgicalAnchor_1785.disposesToOpenReception = true := by
  exact ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalMoralConscienceModel`, `CanonicalMoralConscienceBody`, `MoralConscienceInBriefPredicates`) -/

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
@provenance ccc_id=1779 span=0..386 register=R3_DEONTIC
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
@provenance ccc_id=1781 span=0..669 register=R3_DEONTIC
@provenance ccc_id=1782 span=0..253 register=R3_DEONTIC
@provenance ccc_id=1783 span=0..418 register=R3_DEONTIC
@provenance ccc_id=1784 span=0..433 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1787 span=0..214 register=R3_DEONTIC
@provenance ccc_id=1788 span=0..212 register=R3_DEONTIC
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
Unconstrained canonical semantic model for `P3_07_MoralConscience` (`CCC 1776..1802`).
Contains zero doctrinal proof fields so Stage 3 counterfeit `M_heretic` mutants (including
one-element collapse mutants and negated boolean flags) remain freely inhabited without
`CanonicalMoralConscienceBody`.
-/
structure CanonicalMoralConscienceModel where
  -- Shared `Ω₀`-alignable Kernel singletons & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  freedom : HumanFreedom
  postFallFreedom : HumanFreedom
  conscience : ConscienceJudgment
  moralPreceptPolarity : MoralPreceptPolarity
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  agentInGrace : Person
  Act : Type
  toKernelAct : Act → MoralAct
  -- Non-Kernel Article 6 carriers (unconstrained for collapse-mutant testing)
  Judgment : Type
  Rule : Type
  Situation : Type
  Moment : Type
  -- Distinguished exemplar inhabitants (non-degeneracy enforced only in Body)
  primaryPerson : Person
  otherPerson : Person
  goodAct : Act
  invincibleEvilAct : Act
  culpableEvilAct : Act
  rightCertainJudgment : Judgment
  invincibleErroneousJudgment : Judgment
  culpableErroneousJudgment : Judgment
  synderesisMoment : Moment
  discernmentMoment : Moment
  judgmentMoment : Moment
  -- Pastoral anchor slots (`1785` and `1802`)
  anchor1785 : PastoralAnchor
  liturgical1785 : LiturgicalPrayerAnchor
  anchor1802 : PastoralAnchor
  formationAids1785 : ConscienceFormationAids1785
  -- Sample Kernel conscience/double-effect evaluations (toggleable for mutants)
  conscienceRightSample : ConscienceJudgment
  conscienceInvincibleSample : ConscienceJudgment
  conscienceCulpableSample : ConscienceJudgment
  doubleEffectOf : Act → DoubleEffectBoundary
  -- Article 6 functional classifiers
  actTemporalMode : Act → ActTemporalMode
  actJudgment : Act → Judgment
  discernQuality : ActTemporalPhase → Act → ObjectiveMorality
  verdictFor1777 : ObjectiveMorality → Option ChoiceVerdict
  /-- @provenance ccc_id=1786 span=0..182 register=R3_DEONTIC -/
  choiceVerdictBody : Judgment → BodyChoiceVerdict
  /-- @provenance ccc_id=1799 span=0..182 register=R3_DEONTIC -/
  choiceVerdictInBrief : Judgment → InBriefChoiceVerdict
  ignoranceKind : Judgment → IgnoranceKind
  errorSourcesCatalog : List ConscienceErrorSource
  -- Toggleable summary/system flags supporting BlindB projection and mutants
  interiorityDistractionObscures : Bool
  interiorityPracticesIntrospection : Bool
  godGreaterThanCondemningHeart : Bool
  resistsSinPreferringOwnJudgment : Bool
  -- Article 6 core relational predicates (`1776..1794`)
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
  /-- @provenance ccc_id=1786 span=0..182 register=R3_DEONTIC -/
  accordsWithReasonAndDivineLaw : Judgment → Prop
  /-- @provenance ccc_id=1786 span=0..182 register=R3_DEONTIC -/
  departsFromReasonAndDivineLaw : Judgment → Prop
  difficultSituation : Situation → Prop
  mustSeekRightAndDiscernDivineWill : Person → Situation → Prop
  usesDiscernmentAid : Person → Situation → DiscernmentAidKind → Prop
  appliesInEveryCase : UniversalMoralRule → Prop
  evilAsMeansForGood : Act → Prop
  respectsNeighborConscience : Person → Person → Prop
  causesBrotherToStumble : Person → Person → Prop
  isCertainJudgment : Judgment → Prop
  obeysJudgment : Person → Judgment → Prop
  deliberatelyActsAgainst : Person → Judgment → Prop
  condemnsSelf : Person → Prop
  hasErrorSource : Judgment → ErrorSourceKind → Prop
  evilImputableToPerson : Person → Act → Prop
  objectiveEvilPrivationDisorder : Act → Prop
  mustWorkToCorrectErrors : Person → Judgment → Prop
  enlightenedByTrueFaith : Judgment → Prop
  isGoodAndPureConscience : Judgment → Prop
  charityFromPureHeartGoodConscienceSincereFaith : Person → Judgment → Prop
  prevailingCorrectConscience : Person → Judgment → Prop
  turnsFromBlindChoiceToObjectiveStandards : Person → Prop
  -- External *In Brief* `B51` bridge targets (`IP-2080 .. IP-2084`)
  /-- @provenance ccc_id=1797 span=0..109 register=R3_DEONTIC -/
  verdictIsPledgeOfConversionAndHope : Judgment → Prop
  /-- @provenance ccc_id=1798 span=0..233 register=R3_DEONTIC -/
  mustAvailMeansToFormConscience : Person → Prop
  /-- @provenance ccc_id=1801 span=0..119 register=R3_DEONTIC -/
  notAlwaysFreeOfGuilt : Judgment → Prop
  /-- @provenance ccc_id=1802 span=0..148 register=R4_PASTORAL -/
  formsMoralConscience : Prop

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1777 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
@provenance ccc_id=1779 span=0..386 register=R3_DEONTIC
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
@provenance ccc_id=1781 span=0..669 register=R3_DEONTIC
@provenance ccc_id=1782 span=0..253 register=R3_DEONTIC
@provenance ccc_id=1783 span=0..418 register=R3_DEONTIC
@provenance ccc_id=1784 span=0..433 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1787 span=0..214 register=R3_DEONTIC
@provenance ccc_id=1788 span=0..212 register=R3_DEONTIC
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
Frozen canonical Body constraints scoped strictly to `CCC 1776..1794`
(`inBriefBlock_51.bodyIds`). Leaves `choiceVerdictInBrief` (`1799`) and all five
external `B51` bridge targets (`IP-2080 .. IP-2084`) unconstrained here.
-/
structure CanonicalMoralConscienceBody (M : CanonicalMoralConscienceModel) : Prop where
  /-- @provenance ccc_id=1776 span=0..404 register=R3_DEONTIC -/
  c1776_interiorLawNotSelfImposed :
    ∀ p, M.hasInteriorLawFromGod p ∧ ¬ M.selfImposedInteriorLaw p ∧ M.mustObeyInteriorLaw p ∧
      M.callsToGoodAndAvoidEvil p ∧ M.isSecretCoreSanctuaryWithGod p ∧ M.hearsDivineVoiceInDepths p
  /-- @provenance ccc_id=1777 span=0..250 register=R3_DEONTIC -/
  c1777_evaluatesGoodAndEvilChoices :
    ∀ p a, (M.isGoodAct a → M.approvesGoodChoice p a) ∧ (M.isEvilAct a → M.denouncesEvilChoice p a)
  /-- @provenance ccc_id=1777 span=250..442 register=R3_DEONTIC -/
  c1777_witnessesTruthAndHearsGod :
    ∀ p j, M.isPrudentJudgment j →
      M.bearsWitnessToTruthOfSupremeGood j ∧ M.welcomesCommandments j ∧ M.prudentListenerHearsGod p j
  /-- @provenance ccc_id=1778 span=0..210 register=R3_DEONTIC -/
  c1778_judgmentOfReasonOnConcreteAct :
    ∀ j a, M.recognizesMoralQuality j a →
      M.isJudgmentOfReason j ∧
        (M.actTemporalMode a = .prospective ∨
         M.actTemporalMode a = .ongoing ∨
         M.actTemporalMode a = .completed)
  /-- @provenance ccc_id=1778 span=210..803 register=R3_DEONTIC -/
  c1778_obligationAndDivineLawMessenger :
    ∀ p a j, (M.personKnowsJustAndRight p a → M.obligedToFollow p a) ∧
      (M.perceivesDivineLawVia p j → M.conveysDutyAndResponsibility j)
  /-- @provenance ccc_id=1779 span=0..386 register=R3_DEONTIC -/
  c1779_interiorityRequirement :
    (∀ p, M.sufficientlyPresentToSelf p → M.canHearAndFollowConscience p ∧ M.seesGodAsWitness p) ∧
    M.interiorityDistractionObscures = true ∧
    M.interiorityPracticesIntrospection = true
  /-- @provenance ccc_id=1780 span=0..350 register=R3_DEONTIC -/
  c1780_dignityAndThreeOperations :
    ∀ p j, M.dignityRequiresUprightConscience p ∧
      (M.isPrudentJudgment j →
        M.includesOperation j .synderesisPrinciplePerception ∧
        M.includesOperation j .practicalCircumstanceDiscernment ∧
        M.includesOperation j .concreteActJudgment)
  /-- @provenance ccc_id=1780 span=350..551 register=R3_DEONTIC -/
  c1780_prudenceConformsToJudgment :
    ∀ p j, (M.isPrudentJudgment j → M.recognizesMoralGoodTruthConcretely j) ∧
      (M.choosesInConformity p j → M.isPrudentPerson p)
  /-- @provenance ccc_id=1781 span=0..669 register=R3_DEONTIC -/
  c1781_responsibilityAndHopeMercyPledge :
    (∀ p a j, M.assumesResponsibility p a ∧
      (M.committedEvil p a → M.justJudgmentWitnessesUniversalGoodAndParticularEvil p a j →
        M.verdictIsPledgeOfHopeAndMercy j ∧ M.callsToForgivenessGoodAndGraceVirtue j)) ∧
    M.godGreaterThanCondemningHeart = true
  /-- @provenance ccc_id=1782 span=0..253 register=R3_DEONTIC -/
  c1782_freedomOfConscienceRights :
    ∀ p a, M.hasRightToActInConscienceFreely p ∧
      ¬ M.forcedAgainstConscience p ∧
      ¬ (M.religiousMatter a ∧ M.preventedFromActingPerConscience p)
  /-- @provenance ccc_id=1783 span=0..418 register=R3_DEONTIC -/
  c1783_wellFormedConscienceAndIndispensableEducation :
    (∀ p j, (M.isWellFormed j →
      M.isUprightAndTruthful j ∧ M.accordingToReason j ∧ M.conformsToTrueGoodWilledByCreator j) ∧
      (M.subjectToNegativeInfluencesAndTemptation p → M.educationIndispensable p)) ∧
    M.resistsSinPreferringOwnJudgment = true
  /-- @provenance ccc_id=1784 span=0..433 register=R3_DEONTIC -/
  c1784_lifelongVirtuousEducation :
    ∀ p, M.educationIsLifelong p ∧ M.awakensChildToInteriorLaw p ∧ M.teachesVirtue p ∧
      (∀ h : FormationHazard, M.preventsOrCuresHazard p h) ∧
      M.guaranteesFreedomAndPeaceOfHeart p
  /-- @provenance ccc_id=1785 span=0..348 register=R4_PASTORAL -/
  c1785_pastoralFormationAnchored :
    M.anchor1785.node.cccId = 1785 ∧
    M.liturgical1785.anchor = M.anchor1785 ∧
    M.formationAids1785.isComplete = true
  /-- @provenance ccc_id=1786 span=0..182 register=R3_DEONTIC -/
  c1786_choiceJudgmentDichotomy :
    ∀ j,
      (M.choiceVerdictBody j = .rightPerReasonAndDivineLaw →
        M.accordsWithReasonAndDivineLaw j ∧ ¬ M.departsFromReasonAndDivineLaw j) ∧
      (M.choiceVerdictBody j = .erroneousDepartingFromLaw →
        M.departsFromReasonAndDivineLaw j ∧ ¬ M.accordsWithReasonAndDivineLaw j)
  /-- @provenance ccc_id=1787 span=0..214 register=R3_DEONTIC -/
  c1787_discernmentInDifficultSituations :
    ∀ p s, M.difficultSituation s → M.mustSeekRightAndDiscernDivineWill p s
  /-- @provenance ccc_id=1788 span=0..212 register=R3_DEONTIC -/
  c1788_discernmentAidsEmployed :
    ∀ p s, M.difficultSituation s →
      ∀ aid : DiscernmentAidKind, M.usesDiscernmentAid p s aid
  /-- @provenance ccc_id=1789 span=0..428 register=R3_DEONTIC -/
  c1789_universalInvariantRules :
    (∀ r : UniversalMoralRule, M.appliesInEveryCase r) ∧
    (∀ a, M.evilAsMeansForGood a → M.isEvilAct a) ∧
    (∀ p q, M.respectsNeighborConscience p q ∧ ¬ M.causesBrotherToStumble p q)
  /-- @provenance ccc_id=1790 span=0..279 register=R3_DEONTIC -/
  c1790_obeyCertainJudgmentAndErrorPossibility :
    (∀ p j, M.isCertainJudgment j → M.obeysJudgment p j) ∧
    (∀ p j, M.isCertainJudgment j → M.deliberatelyActsAgainst p j → M.condemnsSelf p) ∧
    (∃ j, M.ignoranceKind j ≠ .noneRightJudgment ∧
      M.choiceVerdictBody j = .erroneousDepartingFromLaw)
  /-- @provenance ccc_id=1791 span=0..297 register=R3_DEONTIC -/
  c1791_culpableIgnoranceImputable :
    ∀ p a, M.ignoranceKind (M.actJudgment a) = .culpableNegligenceOrHabit →
      M.committedEvil p a → M.evilImputableToPerson p a
  /-- @provenance ccc_id=1792 span=0..309 register=R3_DEONTIC -/
  c1792_errorSourcesCompleteAndCausal :
    M.errorSourcesCatalog.length = 6 ∧
    M.errorSourcesCatalog.Nodup ∧
    (∀ s : ConscienceErrorSource, s ∈ M.errorSourcesCatalog) ∧
    (∀ j src, M.hasErrorSource j src →
      M.choiceVerdictBody j = .erroneousDepartingFromLaw)
  /-- @provenance ccc_id=1793 span=0..298 register=R3_DEONTIC -/
  c1793_invincibleIgnoranceNonImputableButStillEvil :
    ∀ p a, M.ignoranceKind (M.actJudgment a) = .invincibleNonCulpable →
      M.committedEvil p a →
      ¬ M.evilImputableToPerson p a ∧
      M.objectiveEvilPrivationDisorder a ∧
      M.mustWorkToCorrectErrors p (M.actJudgment a)
  /-- @provenance ccc_id=1794 span=0..317 register=R3_DEONTIC -/
  c1794_pureConscienceFaithAndObjectiveStandards :
    ∀ p j, (M.isGoodAndPureConscience j → M.enlightenedByTrueFaith j) ∧
      (M.enlightenedByTrueFaith j → M.charityFromPureHeartGoodConscienceSincereFaith p j) ∧
      (M.prevailingCorrectConscience p j → M.turnsFromBlindChoiceToObjectiveStandards p)
  /-- Non-degeneracy guarantees ruling out one-element collapse of all carriers. -/
  nonDegeneracy :
    M.otherPerson ≠ M.primaryPerson ∧
    M.goodAct ≠ M.invincibleEvilAct ∧
    M.invincibleEvilAct ≠ M.culpableEvilAct ∧
    M.goodAct ≠ M.culpableEvilAct ∧
    M.rightCertainJudgment ≠ M.invincibleErroneousJudgment ∧
    M.invincibleErroneousJudgment ≠ M.culpableErroneousJudgment ∧
    M.rightCertainJudgment ≠ M.culpableErroneousJudgment ∧
    M.synderesisMoment ≠ M.discernmentMoment ∧
    M.discernmentMoment ≠ M.judgmentMoment ∧
    M.synderesisMoment ≠ M.judgmentMoment ∧
    M.ignoranceKind (M.actJudgment M.invincibleEvilAct) = .invincibleNonCulpable ∧
    M.ignoranceKind (M.actJudgment M.culpableEvilAct) = .culpableNegligenceOrHabit ∧
    M.committedEvil M.otherPerson M.invincibleEvilAct ∧
    M.committedEvil M.otherPerson M.culpableEvilAct
  /-- Alignment with shared `Ω₀` Kernel foundations (`Deontic`, `MoralLawExt`, `Core`). -/
  kernelAlignment :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true ∧
    M.freedom.isAuthenticExercise = true ∧
    M.moralPreceptPolarity.isCanonical = true ∧
    M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    M.personHasSanctifyingGrace M.agentInGrace ∧
    M.verdictFor1777 .morallyGood = some .approvesGood ∧
    M.verdictFor1777 .morallyEvil = some .denouncesEvil ∧
    (∀ ph a, M.discernQuality ph a = (M.toKernelAct a).evaluateObjective) ∧
    M.conscienceRightSample.attunedToObjectiveOrder = true ∧
    M.conscienceInvincibleSample.isInculpablyErroneous = true ∧
    isCulpablyErroneous M.conscienceCulpableSample = true ∧
    (M.toKernelAct M.invincibleEvilAct).conscience = M.conscienceInvincibleSample ∧
    (M.toKernelAct M.culpableEvilAct).conscience = M.conscienceCulpableSample

/--
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Bundled *In Brief* `B51` (`1795..1802`) implicit-premise hypotheses (`IP-2080 .. IP-2084`).
`1795`, `1796`, and `1800` require zero bridge premises.
-/
structure MoralConscienceInBriefPredicates (M : CanonicalMoralConscienceModel) : Prop where
  anchor1802Id : M.anchor1802.node.cccId = 1802
  anchor1802IsInBrief : M.anchor1802.node.isInBrief = true
  ip2080 : IP2080_HopeMercyToConversionBridge
    M.Judgment
    M.verdictIsPledgeOfHopeAndMercy
    M.callsToForgivenessGoodAndGraceVirtue
    M.verdictIsPledgeOfConversionAndHope
  ip2081 : IP2081_EducationIndispensableToUniversalDutyBridge
    M.Person
    M.subjectToNegativeInfluencesAndTemptation
    M.educationIndispensable
    M.mustAvailMeansToFormConscience
  ip2082 : IP2082_DuplicateShaVerdictAlignmentBridge
    M.Judgment BodyChoiceVerdict InBriefChoiceVerdict
    .rightPerReasonAndDivineLaw .erroneousDepartingFromLaw
    .rightJudgmentAligned .erroneousJudgmentDeparted
    M.choiceVerdictBody M.choiceVerdictInBrief
  ip2083 : IP2083_ImputableIgnoranceNotGuiltFreeBridge
    M.Person M.Act M.Judgment IgnoranceKind
    .culpableNegligenceOrHabit
    M.actJudgment M.ignoranceKind
    M.evilImputableToPerson M.notAlwaysFreeOfGuilt
  ip2084 : IP2084_PastoralFormationSummaryBridge
    M.formationAids1785.wordOfGodAsLight
    M.formationAids1785.assimilatedInFaithAndPrayer
    M.formationAids1785.putIntoPractice
    M.formationAids1785.isComplete
    M.formsMoralConscience

/-! ## Section 3: Core Body Theorems (`CCC 1776..1794`) -/

/--
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
Body verdict dichotomy (`CCC 1786`, `isInBrief = false`): no judgment simultaneously
accords with and departs from reason and divine law.
-/
theorem body_1786_verdict_exclusive {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) (j : M.Judgment) :
    ¬ (M.accordsWithReasonAndDivineLaw j ∧ M.departsFromReasonAndDivineLaw j) := by
  cases hv : M.choiceVerdictBody j with
  | rightPerReasonAndDivineLaw =>
    intro h
    exact ((hB.c1786_choiceJudgmentDichotomy j).1 hv).2 h.2
  | erroneousDepartingFromLaw =>
    intro h
    exact ((hB.c1786_choiceJudgmentDichotomy j).2 hv).2 h.1

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
*In Brief* verdict dichotomy (`CCC 1799`, `isInBrief = true`), maintained strictly
distinct from `body_1786_verdict_exclusive` and mediated by `IP-2082`.
-/
theorem inBrief_1799_verdict_exclusive {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M)
    (j : M.Judgment) :
    ¬ (M.accordsWithReasonAndDivineLaw j ∧ M.departsFromReasonAndDivineLaw j) := by
  cases hv : M.choiceVerdictInBrief j with
  | rightJudgmentAligned =>
    have hb := (hIB.ip2082.rightAligned j).mp hv
    intro h
    exact ((hB.c1786_choiceJudgmentDichotomy j).1 hb).2 h.2
  | erroneousJudgmentDeparted =>
    have hb := (hIB.ip2082.erroneousAligned j).mp hv
    intro h
    exact ((hB.c1786_choiceJudgmentDichotomy j).2 hb).2 h.1

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Contrast between culpable and invincible erroneous judgments for the same agent across
distinct acts: imputability holds under culpable ignorance and vanishes under invincible
ignorance, while objective disorder and the duty to correct remain.
-/
theorem invincible_vs_culpable_ignorance_contrast {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (p : M.Person) (aCulp aInv : M.Act)
    (hCulp : M.ignoranceKind (M.actJudgment aCulp) = .culpableNegligenceOrHabit)
    (hInv : M.ignoranceKind (M.actJudgment aInv) = .invincibleNonCulpable)
    (hEvCulp : M.committedEvil p aCulp)
    (hEvInv : M.committedEvil p aInv) :
    M.actJudgment aCulp ≠ M.actJudgment aInv ∧
    aCulp ≠ aInv ∧
    M.evilImputableToPerson p aCulp ∧
    ¬ M.evilImputableToPerson p aInv ∧
    M.objectiveEvilPrivationDisorder aInv ∧
    M.mustWorkToCorrectErrors p (M.actJudgment aInv) := by
  have hneJ : M.actJudgment aCulp ≠ M.actJudgment aInv := by
    intro heq
    rw [heq] at hCulp
    rw [hInv] at hCulp
    cases hCulp
  have hneA : aCulp ≠ aInv := by
    intro heq
    exact hneJ (congrArg M.actJudgment heq)
  have hImp := hB.c1791_culpableIgnoranceImputable p aCulp hCulp hEvCulp
  have hInvRes := hB.c1793_invincibleIgnoranceNonImputableButStillEvil p aInv hInv hEvInv
  exact ⟨hneJ, hneA, hImp, hInvRes.1, hInvRes.2.1, hInvRes.2.2⟩

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
A single committed evil act cannot carry both culpable and invincible ignorance tags.
-/
theorem same_act_cannot_be_both_culpable_and_invincible {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (p : M.Person) (a : M.Act) (hEv : M.committedEvil p a) :
    ¬ (M.ignoranceKind (M.actJudgment a) = .culpableNegligenceOrHabit ∧
       M.ignoranceKind (M.actJudgment a) = .invincibleNonCulpable) := by
  rintro ⟨hCulp, hInv⟩
  have hImp := hB.c1791_culpableIgnoranceImputable p a hCulp hEv
  have hNotImp := (hB.c1793_invincibleIgnoranceNonImputableButStillEvil p a hInv hEv).1
  exact hNotImp hImp

/--
@provenance ccc_id=1780 span=0..551 register=R3_DEONTIC
The three internal operations of moral conscience are pairwise distinct.
-/
theorem three_moments_pairwise_distinct {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    M.synderesisMoment ≠ M.discernmentMoment ∧
    M.discernmentMoment ≠ M.judgmentMoment ∧
    M.synderesisMoment ≠ M.judgmentMoment := by
  rcases hB.nonDegeneracy with ⟨_, _, _, _, _, _, _, h1, h2, h3, _, _, _, _⟩
  exact ⟨h1, h2, h3⟩

/--
@provenance ccc_id=1792 span=0..309 register=R3_DEONTIC
All six recognized sources of erroneous moral judgment are distinct and complete.
-/
theorem all_six_error_sources_distinct_and_complete {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    M.errorSourcesCatalog.length = 6 ∧
    M.errorSourcesCatalog.Nodup ∧
    (∀ s : ConscienceErrorSource, s ∈ M.errorSourcesCatalog) :=
  ⟨hB.c1792_errorSourcesCompleteAndCausal.1,
   hB.c1792_errorSourcesCompleteAndCausal.2.1,
   hB.c1792_errorSourcesCompleteAndCausal.2.2.1⟩

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Kernel-level disjointness between inculpably erroneous and culpably erroneous judgments.
-/
theorem inculpable_and_culpable_kernel_disjoint (j : ConscienceJudgment) :
    ¬ (j.isInculpablyErroneous = true ∧ isCulpablyErroneous j = true) :=
  FormalCCC.BlindB.Pillar3.MoralConscience.inculpable_and_culpable_disjoint j

/--
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
Acting deliberately against a certain judgment without good faith triggers self-condemnation.
-/
theorem acting_against_certain_conscience_self_condemns
    (j : ConscienceJudgment) (hagainst : j.followsJudgmentInGoodFaith = false) :
    isSelfCondemningViolation true j = true :=
  FormalCCC.BlindB.Pillar3.MoralConscience.acting_against_certain_conscience_self_condemns j hagainst

/--
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Under invincible ignorance, objective evil remains while subjective imputability vanishes.
-/
theorem kernel_invincible_ignorance_separation (a : MoralAct) (goodFaith : Bool)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hcons : a.conscience = toKernelConscience .erroneousDepartingFromLaw .invincibleNonCulpable goodFaith) :
    a.evaluateObjective = .morallyEvil ∧
    a.evaluateSubjectiveCulpability = .nonImputable :=
  FormalCCC.BlindA.Pillar3.MoralConscience.kernel_invincible_ignorance_separation
    a goodFaith hdelib hdis hcons

/--
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
Exceptionless negative universal precepts block proportionalist override of intrinsic evil.
-/
theorem rule1789_blocks_proportionalism {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil :=
  let _ := hB.c1789_universalInvariantRules
  negative_universal_forbids_proportionalism M.moralPreceptPolarity a hdelib hdis

/-! ## Section 4: Frozen *In Brief* `B51` (`CCC 1795..1802`) Entailment Theorems -/

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
Direct zero-bridge entailment of *In Brief* `CCC 1795` from Body `CCC 1776`.
-/
theorem body_entails_inBrief1795 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    ∀ p : M.Person, M.isSecretCoreSanctuaryWithGod p ∧ M.hearsDivineVoiceInDepths p := by
  intro p
  have h := hB.c1776_interiorLawNotSelfImposed p
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/--
@provenance ccc_id=1778 span=0..803 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
Direct zero-bridge entailment of *In Brief* `CCC 1796` from Body `CCC 1778`.
-/
theorem body_entails_inBrief1796 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    (∀ j a, M.recognizesMoralQuality j a → M.isJudgmentOfReason j) ∧
    (∀ ph a, M.discernQuality ph a = (M.toKernelAct a).evaluateObjective) :=
  ⟨fun j a hrec => (hB.c1778_judgmentOfReasonOnConcreteAct j a hrec).1,
   hB.kernelAlignment.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1781 span=0..669 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
Entailment of *In Brief* `CCC 1797` from Body `CCC 1781` via explicit bridge `IP-2080`.
-/
theorem body_entails_inBrief1797 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    ∀ p a j, M.committedEvil p a →
      M.justJudgmentWitnessesUniversalGoodAndParticularEvil p a j →
      M.verdictIsPledgeOfConversionAndHope j := by
  intro p a j hev hwit
  have h := (hB.c1781_responsibilityAndHopeMercyPledge.1 p a j).2 hev hwit
  exact hIB.ip2080.hopeMercyForgivenessToConversion j h.1 h.2

/--
@provenance ccc_id=1783 span=0..418 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
Entailment of *In Brief* `CCC 1798` from Body `CCC 1783` via explicit bridge `IP-2081`.
-/
theorem body_entails_inBrief1798 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    ∀ p j, (M.isWellFormed j →
      M.isUprightAndTruthful j ∧ M.accordingToReason j ∧
        M.conformsToTrueGoodWilledByCreator j) ∧
      M.mustAvailMeansToFormConscience p := by
  intro p j
  exact ⟨(hB.c1783_wellFormedConscienceAndIndispensableEducation.1 p j).1,
         hIB.ip2081.indispensableToUniversalDuty p
           (hB.c1783_wellFormedConscienceAndIndispensableEducation.1 p j).2⟩

/--
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
Distinct *In Brief* entailment for `CCC 1799` (`isInBrief = true`) derived from Body
`CCC 1786` (`isInBrief = false`) via explicit bridge `IP-2082` (`T1-F11-06`).
-/
theorem body_entails_inBrief1799 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    adjNode1786.isInBrief = false ∧
    adjNode1799.isInBrief = true ∧
    (∀ j,
      (M.choiceVerdictInBrief j = .rightJudgmentAligned →
        M.accordsWithReasonAndDivineLaw j ∧ ¬ M.departsFromReasonAndDivineLaw j) ∧
      (M.choiceVerdictInBrief j = .erroneousJudgmentDeparted →
        M.departsFromReasonAndDivineLaw j ∧ ¬ M.accordsWithReasonAndDivineLaw j)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j
  have hbody := hB.c1786_choiceJudgmentDichotomy j
  constructor
  · intro hr
    exact hbody.1 ((hIB.ip2082.rightAligned j).mp hr)
  · intro he
    exact hbody.2 ((hIB.ip2082.erroneousAligned j).mp he)

/--
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
Direct zero-bridge entailment of *In Brief* `CCC 1800` from Body `CCC 1790`.
-/
theorem body_entails_inBrief1800 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    ∀ p j, M.isCertainJudgment j → M.obeysJudgment p j :=
  hB.c1790_obeyCertainJudgmentAndErrorPossibility.1

/--
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
Entailment of *In Brief* `CCC 1801` from Body `CCC 1790, 1791` via explicit bridges
`IP-2082` and `IP-2083`.
-/
theorem body_entails_inBrief1801 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    (∃ j, M.ignoranceKind j ≠ .noneRightJudgment ∧
      M.choiceVerdictInBrief j = .erroneousJudgmentDeparted) ∧
    (∀ p a, M.ignoranceKind (M.actJudgment a) = .culpableNegligenceOrHabit →
      M.committedEvil p a →
      M.notAlwaysFreeOfGuilt (M.actJudgment a)) := by
  constructor
  · rcases hB.c1790_obeyCertainJudgmentAndErrorPossibility.2.2 with ⟨j, hign, herr⟩
    exact ⟨j, hign, (hIB.ip2082.erroneousAligned j).mpr herr⟩
  · intro p a hculp hev
    have himp := hB.c1791_culpableIgnoranceImputable p a hculp hev
    exact hIB.ip2083.imputableImpliesNotGuiltFree p a himp hculp

/--
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Secondary-register entailment mapping complete anchored pastoral aids (`1785`) into
the *In Brief* formation summary (`1802`) via explicit bridge `IP-2084`.
-/
theorem body_entails_inBrief1802 {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    M.anchor1802.node.cccId = 1802 ∧
    M.anchor1802.node.isInBrief = true ∧
    M.formsMoralConscience ∧
    ∃ s : InBriefFormation1802,
      s.wordOfGodIlluminatesPath = true ∧
      s.assimilatedInFaithAndPrayer = true ∧
      s.enactedInPractice = true ∧
      s.formsMoralConscience = true := by
  have hcomp := hB.c1785_pastoralFormationAnchored.2.2
  have hcomp' := hcomp
  simp only [ConscienceFormationAids1785.isComplete, Bool.and_eq_true] at hcomp'
  have hword : M.formationAids1785.wordOfGodAsLight = true := hcomp'.1.1.1.1.1.1
  have hfaith : M.formationAids1785.assimilatedInFaithAndPrayer = true := hcomp'.1.1.1.1.1.2
  have hprac : M.formationAids1785.putIntoPractice = true := hcomp'.1.1.1.1.2
  have hform : M.formsMoralConscience :=
    hIB.ip2084.completeAidsFormConscience hword hfaith hprac hcomp
  refine ⟨hIB.anchor1802Id, hIB.anchor1802IsInBrief, hform, ?_⟩
  exact ⟨{ anchor := M.anchor1802
           wordOfGodIlluminatesPath := M.formationAids1785.wordOfGodAsLight
           assimilatedInFaithAndPrayer := M.formationAids1785.assimilatedInFaithAndPrayer
           enactedInPractice := M.formationAids1785.putIntoPractice
           formsMoralConscience :=
             M.formationAids1785.wordOfGodAsLight &&
             M.formationAids1785.assimilatedInFaithAndPrayer &&
             M.formationAids1785.putIntoPractice
           anchorIs1802 := hIB.anchor1802Id
           anchorIsInBrief := hIB.anchor1802IsInBrief },
         hword, hfaith, hprac, by simp [hword, hfaith, hprac]⟩

/--
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1796 span=0..108 register=R3_DEONTIC
@provenance ccc_id=1797 span=0..109 register=R3_DEONTIC
@provenance ccc_id=1798 span=0..233 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1800 span=0..70 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1802 span=0..148 register=R4_PASTORAL
Master *In Brief* `B51` entailment deriving all eight summary propositions (`1795..1802`)
jointly from `CanonicalMoralConscienceBody` and `MoralConscienceInBriefPredicates`.
-/
theorem body_entails_moralConscience_inBrief {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    (∀ p : M.Person, M.isSecretCoreSanctuaryWithGod p ∧ M.hearsDivineVoiceInDepths p) ∧
    ((∀ j a, M.recognizesMoralQuality j a → M.isJudgmentOfReason j) ∧
     (∀ ph a, M.discernQuality ph a = (M.toKernelAct a).evaluateObjective)) ∧
    (∀ p a j, M.committedEvil p a →
      M.justJudgmentWitnessesUniversalGoodAndParticularEvil p a j →
      M.verdictIsPledgeOfConversionAndHope j) ∧
    (∀ p j, (M.isWellFormed j →
      M.isUprightAndTruthful j ∧ M.accordingToReason j ∧
        M.conformsToTrueGoodWilledByCreator j) ∧
      M.mustAvailMeansToFormConscience p) ∧
    (adjNode1786.isInBrief = false ∧ adjNode1799.isInBrief = true ∧
      ∀ j,
        (M.choiceVerdictInBrief j = .rightJudgmentAligned →
          M.accordsWithReasonAndDivineLaw j ∧ ¬ M.departsFromReasonAndDivineLaw j) ∧
        (M.choiceVerdictInBrief j = .erroneousJudgmentDeparted →
          M.departsFromReasonAndDivineLaw j ∧ ¬ M.accordsWithReasonAndDivineLaw j)) ∧
    (∀ p j, M.isCertainJudgment j → M.obeysJudgment p j) ∧
    ((∃ j, M.ignoranceKind j ≠ .noneRightJudgment ∧
        M.choiceVerdictInBrief j = .erroneousJudgmentDeparted) ∧
     (∀ p a, M.ignoranceKind (M.actJudgment a) = .culpableNegligenceOrHabit →
        M.committedEvil p a → M.notAlwaysFreeOfGuilt (M.actJudgment a))) ∧
    (M.anchor1802.node.cccId = 1802 ∧ M.anchor1802.node.isInBrief = true ∧
      M.formsMoralConscience ∧
      ∃ s : InBriefFormation1802,
        s.wordOfGodIlluminatesPath = true ∧
        s.assimilatedInFaithAndPrayer = true ∧
        s.enactedInPractice = true ∧
        s.formsMoralConscience = true) :=
  ⟨body_entails_inBrief1795 hB,
   body_entails_inBrief1796 hB,
   body_entails_inBrief1797 hB hIB,
   body_entails_inBrief1798 hB hIB,
   body_entails_inBrief1799 hB hIB,
   body_entails_inBrief1800 hB,
   body_entails_inBrief1801 hB hIB,
   body_entails_inBrief1802 hB hIB⟩

/-! ## Section 5: Cross-Cluster Bridge Theorems (`IP-2085`, `IP-2086`) -/

/--
@provenance ccc_id=1791 span=0..297 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
Cross-cluster culpability separation via `IP-2085`: bridges Article 6's culpable vs.
invincible ignorance judgments (`1791, 1793`) to `Kernel.MoralAct.evaluateSubjectiveCulpability`.
-/
theorem cross_cluster_culpability_bridge {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIP2085 : IP2085_ConscienceIgnoranceKernelCulpabilityBridge
      M.Person M.Act M.Judgment M.actJudgment M.toKernelAct M.evilImputableToPerson
      (fun j => M.ignoranceKind j = .culpableNegligenceOrHabit)
      (fun j => M.ignoranceKind j = .invincibleNonCulpable))
    (hEvInvObj : (M.toKernelAct M.invincibleEvilAct).evaluateObjective = .morallyEvil)
    (hEvCulpObj : (M.toKernelAct M.culpableEvilAct).evaluateObjective = .morallyEvil)
    (hNoNeg : (M.toKernelAct M.culpableEvilAct).circumstances.any
      (fun c => c.responsibilityModifier == .negated) = false)
    (hNoDim : (M.toKernelAct M.culpableEvilAct).circumstances.any
      (fun c => c.responsibilityModifier == .diminished) = false) :
    (M.toKernelAct M.invincibleEvilAct).evaluateSubjectiveCulpability = .nonImputable ∧
    (M.toKernelAct M.culpableEvilAct).evaluateSubjectiveCulpability = .fullCulpability := by
  rcases hB.nonDegeneracy with ⟨_, _, _, _, _, _, _, _, _, _, hInvTag, hCulpTag, hEvInv, hEvCulp⟩
  have hInvRes := hB.c1793_invincibleIgnoranceNonImputableButStillEvil
    M.otherPerson M.invincibleEvilAct hInvTag hEvInv
  have hCulpImp := hB.c1791_culpableIgnoranceImputable
    M.otherPerson M.culpableEvilAct hCulpTag hEvCulp
  exact ⟨hIP2085.invincibleMapsToNonImputable M.otherPerson M.invincibleEvilAct
           hInvTag hInvRes.1 hEvInvObj,
         hIP2085.culpableMapsToFullCulpability M.otherPerson M.culpableEvilAct
           hCulpTag hCulpImp hEvCulpObj hNoNeg hNoDim⟩

/--
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..304 register=R3_DEONTIC
@provenance ccc_id=1756 span=417..470 register=R3_DEONTIC
Cross-cluster anti-proportionalism & double-effect boundary theorem via `IP-2086`:
any deliberate act using evil as means to good is objectively evil and inadmissible.
-/
theorem cross_cluster_rule1789_bridge {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M)
    (hIP2086 : IP2086_Rule1789DoubleEffectBoundaryBridge
      M.Act M.evilAsMeansForGood M.toKernelAct M.doubleEffectOf)
    (a : M.Act) (hevilMeans : M.evilAsMeansForGood a)
    (hdelib : (M.toKernelAct a).isDeliberate = true) :
    M.moralPreceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    M.moralPreceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    (M.toKernelAct a).evaluateObjective = .morallyEvil ∧
    (M.doubleEffectOf a).isAdmissible = false := by
  have ⟨hdis, hbad⟩ := hIP2086.evilMeansViolatesDoubleEffectAndObjectiveOrder a hevilMeans hdelib
  have hneg := rule1789_blocks_proportionalism hB (M.toKernelAct a) hdelib hdis
  exact ⟨hneg.1, hneg.2.1, hneg.2.2,
         DoubleEffectBoundary.chosen_evil_means_inadmissible (M.doubleEffectOf a) hbad⟩

/-! ## Section 6: Exact Dual-Blind Reconciliation Projections (`BlindA` & `BlindB`) -/

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
Projects any `CanonicalMoralConscienceModel` satisfying `CanonicalMoralConscienceBody`
into Track A's `FormalCCC.BlindA.Pillar3.MoralConscience.ConscienceBodyDoctrine`.
-/
def canonicalToBlindA (M : CanonicalMoralConscienceModel)
    (hB : CanonicalMoralConscienceBody M) :
    FormalCCC.BlindA.Pillar3.MoralConscience.ConscienceBodyDoctrine where
  Person := M.Person
  Act := M.Act
  Judgment := M.Judgment
  Rule := M.Rule
  Situation := M.Situation
  hasInteriorLawFromGod := M.hasInteriorLawFromGod
  selfImposedInteriorLaw := M.selfImposedInteriorLaw
  mustObeyInteriorLaw := M.mustObeyInteriorLaw
  callsToGoodAndAvoidEvil := M.callsToGoodAndAvoidEvil
  isSecretCoreSanctuaryWithGod := M.isSecretCoreSanctuaryWithGod
  hearsDivineVoiceInDepths := M.hearsDivineVoiceInDepths
  approvesGoodChoice := M.approvesGoodChoice
  denouncesEvilChoice := M.denouncesEvilChoice
  isGoodAct := M.isGoodAct
  isEvilAct := M.isEvilAct
  bearsWitnessToTruthOfSupremeGood := M.bearsWitnessToTruthOfSupremeGood
  welcomesCommandments := M.welcomesCommandments
  prudentListenerHearsGod := M.prudentListenerHearsGod
  isJudgmentOfReason := M.isJudgmentOfReason
  actTemporalMode := M.actTemporalMode
  recognizesMoralQuality := M.recognizesMoralQuality
  personKnowsJustAndRight := M.personKnowsJustAndRight
  obligedToFollow := M.obligedToFollow
  perceivesDivineLawVia := M.perceivesDivineLawVia
  conveysDutyAndResponsibility := M.conveysDutyAndResponsibility
  sufficientlyPresentToSelf := M.sufficientlyPresentToSelf
  canHearAndFollowConscience := M.canHearAndFollowConscience
  seesGodAsWitness := M.seesGodAsWitness
  dignityRequiresUprightConscience := M.dignityRequiresUprightConscience
  includesOperation := M.includesOperation
  isPrudentJudgment := M.isPrudentJudgment
  recognizesMoralGoodTruthConcretely := M.recognizesMoralGoodTruthConcretely
  isPrudentPerson := M.isPrudentPerson
  choosesInConformity := M.choosesInConformity
  assumesResponsibility := M.assumesResponsibility
  committedEvil := M.committedEvil
  justJudgmentWitnessesUniversalGoodAndParticularEvil :=
    M.justJudgmentWitnessesUniversalGoodAndParticularEvil
  verdictIsPledgeOfHopeAndMercy := M.verdictIsPledgeOfHopeAndMercy
  callsToForgivenessGoodAndGraceVirtue := M.callsToForgivenessGoodAndGraceVirtue
  hasRightToActInConscienceFreely := M.hasRightToActInConscienceFreely
  forcedAgainstConscience := M.forcedAgainstConscience
  preventedFromActingPerConscience := M.preventedFromActingPerConscience
  religiousMatter := M.religiousMatter
  isWellFormed := M.isWellFormed
  isUprightAndTruthful := M.isUprightAndTruthful
  accordingToReason := M.accordingToReason
  conformsToTrueGoodWilledByCreator := M.conformsToTrueGoodWilledByCreator
  educationIndispensable := M.educationIndispensable
  subjectToNegativeInfluencesAndTemptation := M.subjectToNegativeInfluencesAndTemptation
  educationIsLifelong := M.educationIsLifelong
  awakensChildToInteriorLaw := M.awakensChildToInteriorLaw
  teachesVirtue := M.teachesVirtue
  preventsOrCuresHazard := M.preventsOrCuresHazard
  guaranteesFreedomAndPeaceOfHeart := M.guaranteesFreedomAndPeaceOfHeart
  choiceVerdictBody := M.choiceVerdictBody
  accordsWithReasonAndDivineLaw := M.accordsWithReasonAndDivineLaw
  departsFromReasonAndDivineLaw := M.departsFromReasonAndDivineLaw
  difficultSituation := M.difficultSituation
  mustSeekRightAndDiscernDivineWill := M.mustSeekRightAndDiscernDivineWill
  usesDiscernmentAid := M.usesDiscernmentAid
  appliesInEveryCase := M.appliesInEveryCase
  evilAsMeansForGood := M.evilAsMeansForGood
  respectsNeighborConscience := M.respectsNeighborConscience
  causesBrotherToStumble := M.causesBrotherToStumble
  actJudgment := M.actJudgment
  isCertainJudgment := M.isCertainJudgment
  obeysJudgment := M.obeysJudgment
  deliberatelyActsAgainst := M.deliberatelyActsAgainst
  condemnsSelf := M.condemnsSelf
  ignoranceKind := M.ignoranceKind
  hasErrorSource := M.hasErrorSource
  evilImputableToPerson := M.evilImputableToPerson
  objectiveEvilPrivationDisorder := M.objectiveEvilPrivationDisorder
  mustWorkToCorrectErrors := M.mustWorkToCorrectErrors
  enlightenedByTrueFaith := M.enlightenedByTrueFaith
  isGoodAndPureConscience := M.isGoodAndPureConscience
  charityFromPureHeartGoodConscienceSincereFaith :=
    M.charityFromPureHeartGoodConscienceSincereFaith
  prevailingCorrectConscience := M.prevailingCorrectConscience
  turnsFromBlindChoiceToObjectiveStandards := M.turnsFromBlindChoiceToObjectiveStandards
  c1776_interiorLawNotSelfImposed := hB.c1776_interiorLawNotSelfImposed
  c1777_evaluatesGoodAndEvilChoices := hB.c1777_evaluatesGoodAndEvilChoices
  c1777_witnessesTruthAndHearsGod := hB.c1777_witnessesTruthAndHearsGod
  c1778_judgmentOfReasonOnConcreteAct := hB.c1778_judgmentOfReasonOnConcreteAct
  c1778_obligationAndDivineLawMessenger := hB.c1778_obligationAndDivineLawMessenger
  c1779_interiorityRequirement := hB.c1779_interiorityRequirement.1
  c1780_dignityAndThreeOperations := hB.c1780_dignityAndThreeOperations
  c1780_prudenceConformsToJudgment := hB.c1780_prudenceConformsToJudgment
  c1781_responsibilityAndHopeMercyPledge := hB.c1781_responsibilityAndHopeMercyPledge.1
  c1782_freedomOfConscienceRights := hB.c1782_freedomOfConscienceRights
  c1783_wellFormedConscienceAndIndispensableEducation :=
    hB.c1783_wellFormedConscienceAndIndispensableEducation.1
  c1784_lifelongVirtuousEducation := hB.c1784_lifelongVirtuousEducation
  c1786_choiceJudgmentDichotomy := hB.c1786_choiceJudgmentDichotomy
  c1787_discernmentInDifficultSituations := hB.c1787_discernmentInDifficultSituations
  c1788_discernmentAidsEmployed := hB.c1788_discernmentAidsEmployed
  c1789_universalInvariantRules := hB.c1789_universalInvariantRules
  c1790_obeyCertainJudgmentAndErrorPossibility := hB.c1790_obeyCertainJudgmentAndErrorPossibility
  c1791_culpableIgnoranceImputable := hB.c1791_culpableIgnoranceImputable
  c1792_errorSourcesCauseErroneousJudgment := hB.c1792_errorSourcesCompleteAndCausal.2.2.2
  c1793_invincibleIgnoranceNonImputableButStillEvil :=
    hB.c1793_invincibleIgnoranceNonImputableButStillEvil
  c1794_pureConscienceFaithAndObjectiveStandards :=
    hB.c1794_pureConscienceFaithAndObjectiveStandards

/--
@provenance ccc_id=1795 span=0..127 register=R3_DEONTIC
@provenance ccc_id=1801 span=0..119 register=R3_DEONTIC
Derives Track A's `ConscienceInBrief` bundle directly from `canonicalToBlindA` and
`MoralConscienceInBriefPredicates` (`IP-2080 .. IP-2083`).
-/
def canonical_entails_blindA_inBrief (M : CanonicalMoralConscienceModel)
    (hB : CanonicalMoralConscienceBody M)
    (hIB : MoralConscienceInBriefPredicates M) :
    FormalCCC.BlindA.Pillar3.MoralConscience.ConscienceInBrief (canonicalToBlindA M hB) where
  choiceVerdictInBrief := M.choiceVerdictInBrief
  verdictIsPledgeOfConversionAndHope := M.verdictIsPledgeOfConversionAndHope
  mustAvailMeansToFormConscience := M.mustAvailMeansToFormConscience
  notAlwaysFreeOfGuilt := M.notAlwaysFreeOfGuilt
  ib1795_sanctuaryAloneWithGod := body_entails_inBrief1795 hB
  ib1796_judgmentOfReasonConcreteAct := (body_entails_inBrief1796 hB).1
  ib1797_verdictPledgeOfConversionAndHope := body_entails_inBrief1797 hB hIB
  ib1798_wellFormedAndDutyToUseMeans := body_entails_inBrief1798 hB hIB
  ib1799_choiceJudgmentDichotomy := (body_entails_inBrief1799 hB hIB).2.2
  ib1800_mustObeyCertainJudgment := body_entails_inBrief1800 hB
  ib1801_ignoranceAndErrorNotAlwaysGuiltFree := body_entails_inBrief1801 hB hIB

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
Projects any `CanonicalMoralConscienceModel` satisfying `CanonicalMoralConscienceBody`
into Track B's `FormalCCC.BlindB.Pillar3.MoralConscience.MoralConscienceSystem`.
-/
def canonicalToBlindB (M : CanonicalMoralConscienceModel)
    (hB : CanonicalMoralConscienceBody M) :
    FormalCCC.BlindB.Pillar3.MoralConscience.MoralConscienceSystem where
  sanctuary1776 :=
    { lawDiscoveredNotSelfAuthored := true
      mustObeyDiscoveredLaw := true
      callsToLoveGoodAndShunEvil := true
      inscribedByGodInHeart := true
      secretCoreAndSanctuary := true
      aloneWithGodEchoingVoice := true }
  witness1777 :=
    { enjoinsGoodAndShunsEvil := true
      verdictFor := M.verdictFor1777
      verdictGood := hB.kernelAlignment.2.2.2.2.2.2.2.1
      verdictEvil := hB.kernelAlignment.2.2.2.2.2.2.2.2.1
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
      distractionObscuresReflection := M.interiorityDistractionObscures
      practicesIntrospectionAndQuestioning := M.interiorityPracticesIntrospection
      seesGodAsWitness := true }
  moments1780 :=
    { Moment := M.Moment
      synderesisMoment := M.synderesisMoment
      discernmentMoment := M.discernmentMoment
      judgmentMoment := M.judgmentMoment
      synNeDisc := hB.nonDegeneracy.2.2.2.2.2.2.2.1
      discNeJudg := hB.nonDegeneracy.2.2.2.2.2.2.2.2.1
      synNeJudg := hB.nonDegeneracy.2.2.2.2.2.2.2.2.2.1
      dignityRequiresUprightness := true
      recognizesPracticalTruth := true
      prudentChoosesInConformity := true }
  mercy1781 :=
    { enablesPersonalResponsibility := true
      witnessesUniversalGoodAfterEvil := true
      denouncesParticularEvilChoice := true
      verdictIsPledgeOfHopeAndMercy := true
      promptsForgivenessAndVirtueWithGrace := true
      godGreaterThanCondemningHeart := M.godGreaterThanCondemningHeart }
  freedom1782 :=
    { freedom := M.freedom
      rightToPersonalMoralDecisions := true
      noCoercionAgainstConscience := true
      noPreventionFromFollowingConscience := true
      protectsReligiousMattersEspecially := true }
  formation1783 :=
    { mustBeInformedAndEnlightened := true
      uprightAndTruthful := true
      judgesByReasonWithCreatorTrueGood := true
      educationIndispensableAgainstNegativeInfluences := true
      resistsSinPreferringOwnJudgmentOverAuthority := M.resistsSinPreferringOwnJudgment }
  education1784 :=
    { isLifelongTask := true
      awakensChildToInteriorLaw := true
      prudentEducationTeachesVirtue := true
      countersFearEgoismPrideResentmentComplacency := true
      guaranteesFreedomAndPeaceOfHeart := true }
  pastoral1785 :=
    { anchor := M.anchor1785
      liturgical := M.liturgical1785
      aids := M.formationAids1785
      anchorMatches1785 := hB.c1785_pastoralFormationAnchored.1
      liturgicalMatchesAnchor := hB.c1785_pastoralFormationAnchored.2.1 }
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
    { polarity := M.moralPreceptPolarity
      neverDoEvilForGoodResult := true
      goldenRuleReciprocity := true
      charityRespectsNeighborConscience := true
      avoidsCausingBrotherToStumble := true
      negativeBindsAlways := hB.kernelAlignment.2.2.2.2.1
      noProportionateException := hB.kernelAlignment.2.2.2.2.2.1 }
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
    { judgment := M.conscienceInvincibleSample
      inculpable := hB.kernelAlignment.2.2.2.2.2.2.2.2.2.2.2.1
      evilNotImputed := true
      evilRemainsPrivationAndDisorder := true
      mustWorkToCorrectErrors := true }
  enlightened1794 :=
    { enlightenedByTrueFaith := true
      charityFromPureHeartGoodConscienceFaith := true
      turnsFromBlindChoiceToObjectiveStandards := true }

/--
@provenance ccc_id=1776 span=0..404 register=R3_DEONTIC
@provenance ccc_id=1785 span=0..348 register=R4_PASTORAL
@provenance ccc_id=1794 span=0..317 register=R3_DEONTIC
Verifies that `canonicalToBlindB` satisfies Track B's `MoralConscienceSystem.isSound = true`.
-/
theorem canonicalToBlindB_isSound {M : CanonicalMoralConscienceModel}
    (hB : CanonicalMoralConscienceBody M) :
    (canonicalToBlindB M hB).isSound = true := by
  have hd := hB.c1779_interiorityRequirement.2.1
  have hi := hB.c1779_interiorityRequirement.2.2
  have hg := hB.c1781_responsibilityAndHopeMercyPledge.2
  have hr := hB.c1783_wellFormedConscienceAndIndispensableEducation.2
  have ha := hB.c1785_pastoralFormationAnchored.2.2
  have hf := hB.kernelAlignment.2.2.1
  have hp := hB.kernelAlignment.2.2.2.1
  simp [FormalCCC.BlindB.Pillar3.MoralConscience.MoralConscienceSystem.isSound,
    canonicalToBlindB,
    FormalCCC.BlindB.Pillar3.MoralConscience.InteriorLawSanctuary1776.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.ActiveConscienceWitness1777.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.RationalJudgment1778.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.InteriorityRequirement1779.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.ThreeMomentConscience1780.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.ResponsibilityAndMercy1781.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.ConscienceFreedomRight1782.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.WellFormedConscience1783.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.LifelongEducation1784.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.UncertainChoiceDuty1787.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.DiscernmentAids1788.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.UniversalConscienceRules1789.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.CertainConscienceDuty1790.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.CulpableIgnorance1791.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.InvincibleError1793.isSound,
    FormalCCC.BlindB.Pillar3.MoralConscience.EnlightenedConscience1794.isSound,
    hd, hi, hg, hr, ha, hf, hp]

end FormalCCC.Adjudicated.Pillar3.MoralConscience
