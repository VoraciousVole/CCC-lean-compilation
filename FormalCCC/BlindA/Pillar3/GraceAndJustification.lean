import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster
`P3_14_GraceAndJustification` (`CCC 1987..2029`, `43` paragraphs: `40` `R1_ONTOLOGY`,
`3` `R4_PASTORAL`; *In Brief* block `B58: 2017..2029`).

Sections:
1. Structural & pastoral anchors (`CCC 2015, 2028, 2029`, block `B58`).
2. Domain enumerations and `GraceJustificationTheory` aligned with
   `FormalCCC.Kernel.JustificationOrder`, `GraceFreeWillCooperation`, and `SupernaturalLife`.
3. Direct doctrinal theorems (anti-Pelagian / anti-Semi-Pelagian ordering,
   conversion polarity, grace-freedom synergy, grace taxonomy, epistemic humility,
   asymmetric merit order, golden chain, universal holiness, final perseverance).
4. *In Brief* block `B58` (`CCC 2017..2029`) entailments from body (`CCC 1987..2016`),
   isolating every unstated bridge premise as an explicit hypothesis parameter.
5. Concrete internal satisfiability witness ruling out vacuous consistency.

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`.
-/

namespace FormalCCC.BlindA.Pillar3.GraceAndJustification

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural & Pastoral Anchors (`CCC 2015, 2028, 2029`, Block `B58`) -/

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2015` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2015 : ParagraphNode := p3Chunk06[24]'(by decide)

/--
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2028` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2028 : ParagraphNode := p3Chunk06[37]'(by decide)

/--
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2029` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2029 : ParagraphNode := p3Chunk06[38]'(by decide)

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 2015` (spiritual combat, renunciation,
cross-bearing ascesis toward beatitudinal peace) to its verified structure node.
-/
def pastoralAnchor2015 : PastoralAnchor :=
  { node := node2015
    span := { cccId := 2015, spanStart := 0, spanEnd := 385, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
Scriptural anchor for `CCC 2015` confirming its biblical footnote metadata
alongside its patristic reference on endless spiritual growth.
-/
def scriptureAnchor2015 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2015
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 2028` (universal vocation to perfect
charity and unbounded horizon of Christian growth) to its verified structure node.
-/
def pastoralAnchor2028 : PastoralAnchor :=
  { node := node2028
    span := { cccId := 2028, spanStart := 0, spanEnd := 223, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 2029` (evangelical invitation to
self-denial, cross-bearing, and discipleship) to its verified structure node.
-/
def pastoralAnchor2029 : PastoralAnchor :=
  { node := node2029
    span := { cccId := 2029, spanStart := 0, spanEnd := 102, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
Scriptural anchor for `CCC 2029` confirming its Gospel footnote reference
(`Mt 16:24`) and orientation toward receptive discipleship.
-/
def scriptureAnchor2029 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2029
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
All three `R4_PASTORAL` paragraphs hold pairwise distinct IDs, verified byte
bounds, `R4_PASTORAL` primary classification, authentic source footnotes
(scriptural for `2015` and `2029`; conciliar and patristic for `2028`), and
verified alignment with `inBriefBlock_58`.
-/
theorem pastoral_anchors_and_b58_verified :
    pastoralAnchor2015.node.cccId = 2015 ∧
    pastoralAnchor2028.node.cccId = 2028 ∧
    pastoralAnchor2029.node.cccId = 2029 ∧
    pastoralAnchor2015.node.cccId ≠ pastoralAnchor2028.node.cccId ∧
    pastoralAnchor2028.node.cccId ≠ pastoralAnchor2029.node.cccId ∧
    pastoralAnchor2015.node.cccId ≠ pastoralAnchor2029.node.cccId ∧
    pastoralAnchor2015.span.spanEnd = 385 ∧
    pastoralAnchor2028.span.spanEnd = 223 ∧
    pastoralAnchor2029.span.spanEnd = 102 ∧
    scriptureAnchor2015.anchor.node.cccId = 2015 ∧
    scriptureAnchor2029.anchor.node.cccId = 2029 ∧
    scriptureAnchor2015.disposesToOpenReception = true ∧
    scriptureAnchor2029.disposesToOpenReception = true ∧
    (pastoralAnchor2028.node.footnotes.any (fun f => f.category == FootnoteCategory.COUNCIL)) = true ∧
    (pastoralAnchor2028.node.footnotes.any (fun f => f.category == FootnoteCategory.PATRISTIC)) = true ∧
    blockValid inBriefBlock_58 = true ∧
    2015 ∈ inBriefBlock_58.bodyIds ∧
    2028 ∈ inBriefBlock_58.inBriefIds ∧
    2029 ∈ inBriefBlock_58.inBriefIds := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, inBriefBlock_58_valid, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### 2. Core Enumerations & `GraceJustificationTheory` (`CCC 1987..2016`) -/

/--
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
Taxonomy separating permanent habitual grace, transient actual interventions,
sacramental graces, ecclesial charisms, and graces of state.
-/
inductive GraceKind where
  | sanctifyingHabitual
  | actualIntervention
  | sacramentalProper
  | charismSpecial
  | graceOfState
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
Orientation of the human agent relative to God and sin during conversion.
-/
inductive ConversionPolarity where
  | turnedTowardGodAwayFromSin
  | unrepentantInSin
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
Mode of recompense distinguishing human commutative equality from divine
gratuitous filial right and excluding any strict human claim over God.
-/
inductive JusticeClaimKind where
  | noStrictClaim
  | gratuitousFilialRight
  | strictCommutativeEquality
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
Objects proposed for potential merit evaluation before God.
-/
inductive MeritTarget where
  | initialConversionGrace
  | sanctificationAndGraceIncrease
  | attainmentOfEternalLife
  | fittingTemporalGoods
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
Candidate epistemic routes toward knowing one's own state of grace.
-/
inductive EpistemicGraceAccess where
  | byFaithAlone
  | bySubjectiveFeeling
  | byAccumulatedWorks
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
Ordered Pauline stages from eternal predestination through final glorification.
-/
inductive SanctificationPhase where
  | foreknownPredestined
  | called
  | justified
  | glorified
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
Distinguishes permanent habitual grace from transient actual grace interventions.
-/
def GraceKind.isPermanentDisposition : GraceKind → Bool
  | .sanctifyingHabitual => true
  | _ => false

/--
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
Strict successor step along the salvific sequence (`CCC 2012`).
-/
def SanctificationPhase.nextStep : SanctificationPhase → SanctificationPhase → Prop
  | .foreknownPredestined, .called => True
  | .called, .justified => True
  | .justified, .glorified => True
  | _, _ => False

/--
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
Classifies whether a target admits derived merit after preceding grace.
-/
def MeritTarget.meritableAfterInitialGrace : MeritTarget → Bool
  | .initialConversionGrace => false
  | .sanctificationAndGraceIncrease => true
  | .attainmentOfEternalLife => true
  | .fittingTemporalGoods => true

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Semantic domain structure faithfully capturing the body doctrine of
`P3_14_GraceAndJustification` (`CCC 1987..2016`) linked to
`FormalCCC.Kernel.JustificationOrder`.
-/
structure GraceJustificationTheory where
  /-- Kernel justification ordering backbone (`MoralLawExt`). -/
  kernelOrder : JustificationOrder
  kernelOrderCanonical : kernelOrder.isCanonical = true
  /-- Domain of human subjects and moral acts. -/
  Person : Type
  Act : Type
  exemplarJustified : Person
  exemplarUnjustified : Person
  distinctPersons : exemplarJustified ≠ exemplarUnjustified
  /-- Core doctrinal predicates over subjects and grace states. -/
  isJustified : Person → Prop
  isBaptized : Person → Prop
  hasFaithInChrist : Person → Prop
  receivesGrace : GraceKind → Person → Prop
  conversionPolarity : Person → ConversionPolarity
  movedBySpirit : Person → Prop
  canRejectGrace : Person → Prop
  isPassiveAutomaton : Person → Prop
  isAdoptedChild : Person → Prop
  hasIndwellingCharity : Person → Prop
  servesCommonGood : GraceKind → Prop
  atPhase : SanctificationPhase → Person → Prop
  calledToHoliness : Person → Prop
  calledToIntimateUnion : Person → Prop
  grantedExtraordinarySigns : Person → Prop
  walksWayOfCross : Person → Prop
  hopesFinalPerseverance : Person → Prop
  claimBeforeGod : Person → JusticeClaimKind
  meritPrimarySourceIsGrace : Act → Prop
  meritSecondarySourceIsFreedom : Act → Prop
  meritProceedsFromChristCharity : Act → Prop
  epistemicClaimCertain : EpistemicGraceAccess → Prop
  fruitsGiveEncouragingSign : Person → Prop
  /-- Pastoral structural anchor for `CCC 2015`. -/
  crossAnchor2015 : PastoralAnchor
  crossAnchor2015Id : crossAnchor2015.node.cccId = 2015
  /-- Exemplar grounding ensuring non-vacuous predicates. -/
  exemplarJustifiedHolds : isJustified exemplarJustified
  exemplarUnjustifiedHolds : ¬ isJustified exemplarUnjustified
  exemplarMovedBySpirit : movedBySpirit exemplarJustified
  exemplarBaptized : isBaptized exemplarJustified
  exemplarFaith : hasFaithInChrist exemplarJustified
  exemplarAdopted : isAdoptedChild exemplarJustified
  exemplarCharity : hasIndwellingCharity exemplarJustified
  exemplarReceivesHabitual : receivesGrace .sanctifyingHabitual exemplarJustified
  exemplarReceivesActual : receivesGrace .actualIntervention exemplarJustified
  exemplarPredestined : atPhase .foreknownPredestined exemplarJustified
  exemplarWalksCross : walksWayOfCross exemplarJustified
  exemplarNotExtraordinary : ¬ grantedExtraordinarySigns exemplarJustified
  -- Paragraph-level doctrinal constraints (`CCC 1987..2016`)
  /-- @provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY -/
  spiritJustifiesClearsSin :
    ∀ p, isJustified p →
      movedBySpirit p ∧ hasFaithInChrist p ∧ isBaptized p
  /-- @provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY -/
  deadToSinAliveInChrist :
    ∀ p, isJustified p → conversionPolarity p = .turnedTowardGodAwayFromSin
  /-- @provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY -/
  sharesPaschalMysteryAndDivineNature :
    ∀ p, movedBySpirit p → isBaptized p → isAdoptedChild p
  /-- @provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY -/
  remissionIncludesSanctificationAndRenewal : Prop
  /-- @provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY -/
  remissionIncludesSanctificationHolds : remissionIncludesSanctificationAndRenewal
  /-- @provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY -/
  justificationReconcilesHealsAndFrees :
    ∀ p, isJustified p →
      conversionPolarity p = .turnedTowardGodAwayFromSin ∧ movedBySpirit p
  /-- @provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY -/
  righteousnessInfusesTheologicalVirtues :
    ∀ p, isJustified p → hasIndwellingCharity p ∧ hasFaithInChrist p
  /-- @provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY -/
  meritedByPassionConferredInBaptism : Prop
  /-- @provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY -/
  meritedByPassionConferredInBaptismHolds : meritedByPassionConferredInBaptism
  /-- @provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY -/
  justificationConformsAndAimsAtGloryAndEternalLife : Prop
  /-- @provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY -/
  justificationConformsAndAimsAtGloryAndEternalLifeHolds :
    justificationConformsAndAimsAtGloryAndEternalLife
  /-- @provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY -/
  cooperationNotInactiveCanReject :
    ∀ p, movedBySpirit p → ¬ isPassiveAutomaton p ∧ canRejectGrace p
  /-- @provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY -/
  cannotMoveTowardJusticeWithoutGrace :
    ∀ p, isJustified p → movedBySpirit p
  /-- @provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY -/
  justificationGreatestWorkOfDivineLove : Prop
  /-- @provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY -/
  justificationGreatestWorkOfDivineLoveHolds : justificationGreatestWorkOfDivineLove
  /-- @provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY -/
  spiritBirthsInnerManWholeBeingSanctified : Prop
  /-- @provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY -/
  spiritBirthsInnerManWholeBeingSanctifiedHolds : spiritBirthsInnerManWholeBeingSanctified
  /-- @provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY -/
  graceIsFreeUndeservedHelpToAdoption :
    ∀ p, receivesGrace .sanctifyingHabitual p → isAdoptedChild p
  /-- @provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY -/
  graceEntersTrinitarianIntimacyAndBuildsChurch : Prop
  /-- @provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY -/
  graceEntersTrinitarianIntimacyAndBuildsChurchHolds :
    graceEntersTrinitarianIntimacyAndBuildsChurch
  /-- @provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY -/
  supernaturalVocationSurpassesCreatedPower : Prop
  /-- @provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY -/
  supernaturalVocationSurpassesCreatedPowerHolds : supernaturalVocationSurpassesCreatedPower
  /-- @provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY -/
  sanctifyingGraceInfusedHealsAndSanctifies : Prop
  /-- @provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY -/
  sanctifyingGraceInfusedHealsAndSanctifiesHolds : sanctifyingGraceInfusedHealsAndSanctifies
  /-- @provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY -/
  habitualDistinctFromActualGrace :
    GraceKind.sanctifyingHabitual.isPermanentDisposition = true ∧
    GraceKind.actualIntervention.isPermanentDisposition = false
  /-- @provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY -/
  preparationIsWorkOfPrecedingGrace :
    kernelOrder.precedingGraceInitiatesConversion = true
  /-- @provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY -/
  initiativeElicitsFreeResponseForLonging :
    kernelOrder.freedomCooperatesWithoutPelagianSelfSalvation = true
  /-- @provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY -/
  charismsOrientedToSanctifyingGraceAndCommonGood :
    servesCommonGood .charismSpecial
  /-- @provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY -/
  gracesOfStateSupportMinistriesAndDuties :
    servesCommonGood .graceOfState
  /-- @provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY -/
  epistemicAccessOnlyByFaith :
    epistemicClaimCertain .byFaithAlone ∧
    ¬ epistemicClaimCertain .bySubjectiveFeeling ∧
    ¬ epistemicClaimCertain .byAccumulatedWorks
  /-- @provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY -/
  fruitsOfferGuaranteeOfWorkingGrace :
    ∀ p, isJustified p → fruitsGiveEncouragingSign p
  /-- @provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY -/
  generalMeritRelativeToEqualityJustice : Prop
  /-- @provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY -/
  generalMeritRelativeToEqualityJusticeHolds : generalMeritRelativeToEqualityJustice
  /-- @provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY -/
  noStrictHumanClaimOverGod :
    ∀ p, claimBeforeGod p ≠ .strictCommutativeEquality
  /-- @provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY -/
  meritDueFirstToGraceSecondToCollaboration :
    ∀ a, meritPrimarySourceIsGrace a ∧ meritSecondarySourceIsFreedom a
  /-- @provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY -/
  adoptionGrantsTrueMeritGratuitousJustice :
    ∀ p, isAdoptedChild p → claimBeforeGod p = .gratuitousFilialRight
  /-- @provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY -/
  cannotMeritInitialGrace :
    ∀ (t : MeritTarget), t = .initialConversionGrace → t.meritableAfterInitialGrace = false
  /-- @provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY -/
  canMeritSubsequentGracesAndEternalLife :
    MeritTarget.sanctificationAndGraceIncrease.meritableAfterInitialGrace = true ∧
    MeritTarget.attainmentOfEternalLife.meritableAfterInitialGrace = true ∧
    MeritTarget.fittingTemporalGoods.meritableAfterInitialGrace = true
  /-- @provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY -/
  charityOfChristIsSourceOfAllMerit :
    ∀ a, meritProceedsFromChristCharity a
  /-- @provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY -/
  predestinedCalls :
    ∀ p, atPhase .foreknownPredestined p → atPhase .called p
  /-- @provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY -/
  calledJustifies :
    ∀ p, atPhase .called p → atPhase .justified p
  /-- @provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY -/
  justifiedGlorifies :
    ∀ p, atPhase .justified p → atPhase .glorified p
  /-- @provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY -/
  universalCallToHolinessAndPerfectionOfCharity :
    ∀ p, calledToHoliness p
  /-- @provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY -/
  universalCallToIntimateUnionNotExtraordinarySigns :
    (∀ p, calledToIntimateUnion p) ∧
    (∃ p, calledToIntimateUnion p ∧ ¬ grantedExtraordinarySigns p)
  /-- @provenance ccc_id=2015 span=0..385 register=R4_PASTORAL -/
  holinessPassesThroughCross :
    ∀ p, isJustified p → walksWayOfCross p
  /-- @provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY -/
  justifiedHopeFinalPerseverance :
    ∀ p, isJustified p → hopesFinalPerseverance p

/-! ### 3. Direct Doctrinal Theorems (`CCC 1987..2016`) -/

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
Delegates to `FormalCCC.Kernel.justification_blocks_pelagianism_and_semipelagianism`
to rule out both Pelagian self-salvation and Semi-Pelagian unassisted initiation.
-/
theorem blocks_pelagianism_and_semipelagianism (T : GraceJustificationTheory) :
    T.kernelOrder.firstGraceStrictlyUnmerited = true ∧
    T.kernelOrder.precedingGraceInitiatesConversion = true ∧
    T.kernelOrder.noStrictClaimOverGod = true ∧
    T.kernelOrder.freedomCooperatesWithoutPelagianSelfSalvation = true :=
  justification_blocks_pelagianism_and_semipelagianism T.kernelOrder T.kernelOrderCanonical

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
Delegates to `FormalCCC.Kernel.merit_requires_preceding_grace_and_free_consent`,
establishing both gratuitous divine initiative and authentic free consent.
-/
theorem kernel_merit_requires_grace_and_consent (T : GraceJustificationTheory) :
    T.kernelOrder.cooperation.precedingDivineInitiative = true ∧
    T.kernelOrder.cooperation.grace.gratuitouslyGiven = true ∧
    T.kernelOrder.cooperation.freedom.freeConsent = true :=
  merit_requires_preceding_grace_and_free_consent T.kernelOrder T.kernelOrderCanonical

/--
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
Justification separates distinct ontological states in both the Kernel carrier
and the subject domain.
-/
theorem justification_states_non_degenerate (T : GraceJustificationTheory) :
    T.kernelOrder.unjustifiedState ≠ T.kernelOrder.justifiedState ∧
    T.exemplarJustified ≠ T.exemplarUnjustified ∧
    T.isJustified T.exemplarJustified ∧
    ¬ T.isJustified T.exemplarUnjustified :=
  ⟨T.kernelOrder.distinctStates, T.distinctPersons,
   T.exemplarJustifiedHolds, T.exemplarUnjustifiedHolds⟩

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
Any justified subject exhibits Spirit movement, faith, Baptism, turning away
from sin toward God, adopted filiation, and indwelling charity.
-/
theorem justified_subject_full_profile (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p) :
    T.movedBySpirit p ∧
    T.hasFaithInChrist p ∧
    T.isBaptized p ∧
    T.conversionPolarity p = .turnedTowardGodAwayFromSin ∧
    T.isAdoptedChild p ∧
    T.hasIndwellingCharity p := by
  have h1 := T.spiritJustifiesClearsSin p hj
  have h2 := T.justificationReconcilesHealsAndFrees p hj
  have h3 := T.sharesPaschalMysteryAndDivineNature p h1.1 h1.2.2
  have h4 := T.righteousnessInfusesTheologicalVirtues p hj
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h3, h4.1⟩

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
Synergistic freedom excludes coerced passivity: a subject moved by grace is
neither an automaton nor deprived of refusal, yet cannot self-justify without grace.
-/
theorem grace_preserves_freedom_against_coercion (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p) :
    T.movedBySpirit p ∧ ¬ T.isPassiveAutomaton p ∧ T.canRejectGrace p := by
  have hm : T.movedBySpirit p := T.cannotMoveTowardJusticeWithoutGrace p hj
  have hf := T.cooperationNotInactiveCanReject p hm
  exact ⟨hm, hf.1, hf.2⟩

/--
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
Habitual sanctifying grace is structurally distinct from transient actual grace,
while both charisms and graces of state serve the Church's common good.
-/
theorem grace_taxonomy_distinctions (T : GraceJustificationTheory) :
    GraceKind.sanctifyingHabitual ≠ GraceKind.actualIntervention ∧
    GraceKind.sanctifyingHabitual.isPermanentDisposition = true ∧
    GraceKind.actualIntervention.isPermanentDisposition = false ∧
    T.servesCommonGood .charismSpecial ∧
    T.servesCommonGood .graceOfState := by
  refine ⟨?_, T.habitualDistinctFromActualGrace.1, T.habitualDistinctFromActualGrace.2,
    T.charismsOrientedToSanctifyingGraceAndCommonGood,
    T.gracesOfStateSupportMinistriesAndDuties⟩
  intro h
  cases h

/--
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
Epistemic humility theorem: subjective feelings and counted works cannot yield
certainty of justification; grace is known solely by faith, though good fruits
offer an encouraging sign.
-/
theorem epistemic_humility_blocks_works_or_feeling_certainty (T : GraceJustificationTheory)
    (p : T.Person) (hj : T.isJustified p) :
    T.epistemicClaimCertain .byFaithAlone ∧
    ¬ T.epistemicClaimCertain .bySubjectiveFeeling ∧
    ¬ T.epistemicClaimCertain .byAccumulatedWorks ∧
    T.fruitsGiveEncouragingSign p :=
  ⟨T.epistemicAccessOnlyByFaith.1,
   T.epistemicAccessOnlyByFaith.2.1,
   T.epistemicAccessOnlyByFaith.2.2,
   T.fruitsOfferGuaranteeOfWorkingGrace p hj⟩

/--
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
No human subject holds a strict commutative claim against God; instead, an
adopted child possesses a gratuitous filial right while initial conversion grace
remains strictly unmeritable.
-/
theorem merit_asymmetry_and_filial_right (T : GraceJustificationTheory) (p : T.Person)
    (hadopt : T.isAdoptedChild p) :
    T.claimBeforeGod p ≠ .strictCommutativeEquality ∧
    T.claimBeforeGod p = .gratuitousFilialRight ∧
    MeritTarget.initialConversionGrace.meritableAfterInitialGrace = false ∧
    MeritTarget.attainmentOfEternalLife.meritableAfterInitialGrace = true :=
  ⟨T.noStrictHumanClaimOverGod p,
   T.adoptionGrantsTrueMeritGratuitousJustice p hadopt,
   T.cannotMeritInitialGrace .initialConversionGrace rfl,
   T.canMeritSubsequentGracesAndEternalLife.2.1⟩

/--
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
Every meritorious human act has grace as primary source, free human cooperation
as secondary source, and Christ's charity as its unifying ground.
-/
theorem merit_dual_attribution_in_charity (T : GraceJustificationTheory) (a : T.Act) :
    T.meritPrimarySourceIsGrace a ∧
    T.meritSecondarySourceIsFreedom a ∧
    T.meritProceedsFromChristCharity a :=
  ⟨(T.meritDueFirstToGraceSecondToCollaboration a).1,
   (T.meritDueFirstToGraceSecondToCollaboration a).2,
   T.charityOfChristIsSourceOfAllMerit a⟩

/--
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
Transitive progression through the Pauline salvific sequence from eternal
predestination to calling, justification, and glorification.
-/
theorem golden_chain_reaches_glory (T : GraceJustificationTheory) (p : T.Person)
    (hp : T.atPhase .foreknownPredestined p) :
    T.atPhase .called p ∧ T.atPhase .justified p ∧ T.atPhase .glorified p := by
  have hc : T.atPhase .called p := T.predestinedCalls p hp
  have hj : T.atPhase .justified p := T.calledJustifies p hc
  have hg : T.atPhase .glorified p := T.justifiedGlorifies p hj
  exact ⟨hc, hj, hg⟩

/--
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
Universal vocation to holiness and intimate mystical union does not require
extraordinary charismatic phenomena.
-/
theorem universal_holiness_without_extraordinary_signs (T : GraceJustificationTheory) :
    (∀ p, T.calledToHoliness p) ∧
    (∃ p, T.calledToHoliness p ∧ T.calledToIntimateUnion p ∧ ¬ T.grantedExtraordinarySigns p) := by
  rcases T.universalCallToIntimateUnionNotExtraordinarySigns.2 with ⟨p, hu, hne⟩
  exact ⟨T.universalCallToHolinessAndPerfectionOfCharity,
    ⟨p, T.universalCallToHolinessAndPerfectionOfCharity p, hu, hne⟩⟩

/--
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
Combines the verified `CCC 2015` pastoral anchor with the justified subject's
cross-bearing path and hope for final perseverance.
-/
theorem cross_and_final_perseverance_hope (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p) :
    T.crossAnchor2015.node.cccId = 2015 ∧
    T.walksWayOfCross p ∧
    T.hopesFinalPerseverance p :=
  ⟨T.crossAnchor2015Id, T.holinessPassesThroughCross p hj, T.justifiedHopeFinalPerseverance p hj⟩

/-! ### 4. *In Brief* Block `B58` (`CCC 2017..2029`) Entailments from Body -/

/--
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
*In Brief* `CCC 2017` entailed from body `CCC 1987, 1988, 1992`: the Spirit
confers divine righteousness, unites believers via faith and Baptism to Christ's
Paschal Mystery, and makes them sharers in divine life.
-/
theorem ib2017_entailed_from_body (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p) :
    T.movedBySpirit p ∧ T.hasFaithInChrist p ∧ T.isBaptized p ∧ T.isAdoptedChild p := by
  have h := justified_subject_full_profile T p hj
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

/--
@provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY
*In Brief* `CCC 2018` entailed from body `CCC 1989, 1990`: conversion and
justification move the agent away from sin toward God.
Explicit bridge premise: `hBridge_conversion_twofold_analogy` captures the
concise summary framing equating the twofold structure of conversion and justification.
-/
theorem ib2018_entailed_from_body (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p)
    (TwofoldAspect : Prop)
    (hBridge_conversion_twofold_analogy :
      T.conversionPolarity p = .turnedTowardGodAwayFromSin → TwofoldAspect) :
    T.movedBySpirit p ∧ T.conversionPolarity p = .turnedTowardGodAwayFromSin ∧ TwofoldAspect := by
  have h := T.justificationReconcilesHealsAndFrees p hj
  exact ⟨h.2, h.1, hBridge_conversion_twofold_analogy h.1⟩

/--
@provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY
*In Brief* `CCC 2019` entailed directly from body `CCC 1989, 1995`:
justification includes remission of sins, sanctification, and interior renewal.
-/
theorem ib2019_entailed_from_body (T : GraceJustificationTheory) :
    T.remissionIncludesSanctificationAndRenewal ∧
    T.spiritBirthsInnerManWholeBeingSanctified :=
  ⟨T.remissionIncludesSanctificationHolds,
   T.spiritBirthsInnerManWholeBeingSanctifiedHolds⟩

/--
@provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY
*In Brief* `CCC 2020` entailed from body `CCC 1992, 1994`: justification is
merited by Christ's Passion, conferred in Baptism, ordered to divine glory and
eternal life, and constitutes the supreme work of divine mercy.
Explicit bridge premise: `hBridge_love_manifest_as_mercy` links body `1994`
("most excellent work of love/mercy") to the summary phrasing.
-/
theorem ib2020_entailed_from_body (T : GraceJustificationTheory)
    (SupremeWorkOfMercy : Prop)
    (hBridge_love_manifest_as_mercy :
      T.justificationGreatestWorkOfDivineLove → SupremeWorkOfMercy) :
    T.meritedByPassionConferredInBaptism ∧
    T.justificationConformsAndAimsAtGloryAndEternalLife ∧
    SupremeWorkOfMercy :=
  ⟨T.meritedByPassionConferredInBaptismHolds,
   T.justificationConformsAndAimsAtGloryAndEternalLifeHolds,
   hBridge_love_manifest_as_mercy T.justificationGreatestWorkOfDivineLoveHolds⟩

/--
@provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY
*In Brief* `CCC 2021` entailed from body `CCC 1996, 1997`: grace enables response
to the adoptive filial call and introduces believers into Trinitarian intimacy.
-/
theorem ib2021_entailed_from_body (T : GraceJustificationTheory) (p : T.Person)
    (hg : T.receivesGrace .sanctifyingHabitual p) :
    T.isAdoptedChild p ∧ T.graceEntersTrinitarianIntimacyAndBuildsChurch :=
  ⟨T.graceIsFreeUndeservedHelpToAdoption p hg,
   T.graceEntersTrinitarianIntimacyAndBuildsChurchHolds⟩

/--
@provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY
*In Brief* `CCC 2022` entailed from body `CCC 2001, 2002`: divine initiative
precedes, prepares, and elicits free human cooperation without Pelagianism.
Explicit bridge premise: `hBridge_grace_perfects_freedom` isolates the summary
maxim that cooperating grace perfects human freedom.
-/
theorem ib2022_entailed_from_body (T : GraceJustificationTheory)
    (GracePerfectsFreedom : Prop)
    (hBridge_grace_perfects_freedom :
      T.kernelOrder.precedingGraceInitiatesConversion = true →
      T.kernelOrder.freedomCooperatesWithoutPelagianSelfSalvation = true →
      GracePerfectsFreedom) :
    T.kernelOrder.precedingGraceInitiatesConversion = true ∧
    T.kernelOrder.cooperation.freedom.freeConsent = true ∧
    T.kernelOrder.freedomCooperatesWithoutPelagianSelfSalvation = true ∧
    GracePerfectsFreedom := by
  have hm := kernel_merit_requires_grace_and_consent T
  exact ⟨T.preparationIsWorkOfPrecedingGrace,
    hm.2.2,
    T.initiativeElicitsFreeResponseForLonging,
    hBridge_grace_perfects_freedom
      T.preparationIsWorkOfPrecedingGrace
      T.initiativeElicitsFreeResponseForLonging⟩

/--
@provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY
*In Brief* `CCC 2023` entailed from body `CCC 1999`: sanctifying grace is God's
gratuitous gift infused by the Spirit to heal sin and sanctify the soul.
-/
theorem ib2023_entailed_from_body (T : GraceJustificationTheory) :
    T.sanctifyingGraceInfusedHealsAndSanctifies ∧
    T.kernelOrder.cooperation.grace.gratuitouslyGiven = true :=
  ⟨T.sanctifyingGraceInfusedHealsAndSanctifiesHolds,
   (kernel_merit_requires_grace_and_consent T).2.1⟩

/--
@provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY
*In Brief* `CCC 2024` entailed from body `CCC 1999, 2000, 2003`: charisms serve
the ecclesial common good, and permanent habitual grace differs from actual graces.
Explicit bridge premise: `hBridge_gratum_faciens` isolates the classical Scholastic
tag that sanctifying grace renders the soul pleasing to God (*gratia gratum faciens*).
-/
theorem ib2024_entailed_from_body (T : GraceJustificationTheory)
    (PleasingToGod : Prop)
    (hBridge_gratum_faciens :
      T.sanctifyingGraceInfusedHealsAndSanctifies → PleasingToGod) :
    PleasingToGod ∧
    T.servesCommonGood .charismSpecial ∧
    GraceKind.sanctifyingHabitual.isPermanentDisposition = true ∧
    GraceKind.actualIntervention.isPermanentDisposition = false :=
  ⟨hBridge_gratum_faciens T.sanctifyingGraceInfusedHealsAndSanctifiesHolds,
   T.charismsOrientedToSanctifyingGraceAndCommonGood,
   T.habitualDistinctFromActualGrace.1,
   T.habitualDistinctFromActualGrace.2⟩

/--
@provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY
*In Brief* `CCC 2025` entailed from body `CCC 2008`: merit before God arises
solely from God's free plan and is ascribed primarily to grace and secondarily
to human collaboration.
-/
theorem ib2025_entailed_from_body (T : GraceJustificationTheory) (a : T.Act) :
    T.meritPrimarySourceIsGrace a ∧
    T.meritSecondarySourceIsFreedom a ∧
    T.kernelOrder.noStrictClaimOverGod = true :=
  ⟨(T.meritDueFirstToGraceSecondToCollaboration a).1,
   (T.meritDueFirstToGraceSecondToCollaboration a).2,
   (blocks_pelagianism_and_semipelagianism T).2.2.1⟩

/--
@provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY
*In Brief* `CCC 2026` entailed from body `CCC 2009, 2011`: adoptive filiation
grounds true merit under gratuitous justice, with Christ's charity as principal source.
-/
theorem ib2026_entailed_from_body (T : GraceJustificationTheory) (p : T.Person) (a : T.Act)
    (hadopt : T.isAdoptedChild p) :
    T.claimBeforeGod p = .gratuitousFilialRight ∧
    T.meritProceedsFromChristCharity a :=
  ⟨T.adoptionGrantsTrueMeritGratuitousJustice p hadopt,
   T.charityOfChristIsSourceOfAllMerit a⟩

/--
@provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY
*In Brief* `CCC 2027` entailed from body `CCC 2010`: initial conversion grace
cannot be merited, while Spirit-moved believers may merit graces for eternal life
and fitting temporal goods.
-/
theorem ib2027_entailed_from_body (T : GraceJustificationTheory) :
    MeritTarget.initialConversionGrace.meritableAfterInitialGrace = false ∧
    MeritTarget.sanctificationAndGraceIncrease.meritableAfterInitialGrace = true ∧
    MeritTarget.attainmentOfEternalLife.meritableAfterInitialGrace = true ∧
    MeritTarget.fittingTemporalGoods.meritableAfterInitialGrace = true :=
  ⟨T.cannotMeritInitialGrace .initialConversionGrace rfl,
   T.canMeritSubsequentGracesAndEternalLife.1,
   T.canMeritSubsequentGracesAndEternalLife.2.1,
   T.canMeritSubsequentGracesAndEternalLife.2.2⟩

/--
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
*In Brief* `CCC 2028` (`R4_PASTORAL`) anchored structurally and linked to body
`CCC 2013` universal call to holiness.
Explicit bridge premise: `hBridge_nyssa_limitless_growth` isolates the patristic
aphorism that Christian perfection knows no upper bound.
-/
theorem ib2028_anchor_and_link (T : GraceJustificationTheory)
    (LimitlessPerfection : Prop)
    (hBridge_nyssa_limitless_growth :
      (∀ p, T.calledToHoliness p) → LimitlessPerfection) :
    pastoralAnchor2028.node.cccId = 2028 ∧
    pastoralAnchor2028.span.spanEnd = 223 ∧
    2028 ∈ inBriefBlock_58.inBriefIds ∧
    (∀ p, T.calledToHoliness p) ∧
    LimitlessPerfection := by
  refine ⟨rfl, rfl, ?_, T.universalCallToHolinessAndPerfectionOfCharity,
    hBridge_nyssa_limitless_growth T.universalCallToHolinessAndPerfectionOfCharity⟩
  decide

/--
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
*In Brief* `CCC 2029` (`R4_PASTORAL`) anchored structurally and linked to body
`CCC 2015` way of the Cross.
Explicit bridge premise: `hBridge_mt16_24_command` isolates the Gospel citation
connecting ascetic renunciation (`2015`) to Christ's call to take up the cross.
-/
theorem ib2029_anchor_and_link (T : GraceJustificationTheory) (p : T.Person)
    (hj : T.isJustified p)
    (SelfDenialDiscipleship : Prop)
    (hBridge_mt16_24_command :
      T.walksWayOfCross p → SelfDenialDiscipleship) :
    pastoralAnchor2029.node.cccId = 2029 ∧
    scriptureAnchor2029.disposesToOpenReception = true ∧
    2029 ∈ inBriefBlock_58.inBriefIds ∧
    T.walksWayOfCross p ∧
    SelfDenialDiscipleship := by
  have hw := T.holinessPassesThroughCross p hj
  refine ⟨rfl, rfl, ?_, hw, hBridge_mt16_24_command hw⟩
  decide

/-! ### 5. Internal Non-Degenerate Witness (Track A Self-Consistency) -/

private inductive WitnessPerson where
  | justifiedBeliever
  | unrepentantSinner
  deriving DecidableEq, Repr

private inductive WitnessAct where
  | charitableService
  deriving DecidableEq, Repr

private def witnessGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def witnessLife : SupernaturalLife :=
  { grace := witnessGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def witnessFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def witnessCooperation : GraceFreeWillCooperation :=
  { grace := witnessGrace
    freedom := witnessFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

private def witnessOrder : JustificationOrder :=
  { State := JustificationStateKind
    unjustifiedState := .unjustified
    justifiedState := .justified
    distinctStates := by intro h; cases h
    cooperation := witnessCooperation
    life := witnessLife
    firstGraceStrictlyUnmerited := true
    precedingGraceInitiatesConversion := true
    justificationRemitsSinAndSanctifies := true
    meritPossibleOnlyWithinGrace := true
    noStrictClaimOverGod := true
    freedomCooperatesWithoutPelagianSelfSalvation := true }

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
Concrete two-element witness demonstrating internal satisfiability and
non-degeneracy of `GraceJustificationTheory`.
-/
def canonicalTrackAWitness : GraceJustificationTheory :=
  { kernelOrder := witnessOrder
    kernelOrderCanonical := rfl
    Person := WitnessPerson
    Act := WitnessAct
    exemplarJustified := .justifiedBeliever
    exemplarUnjustified := .unrepentantSinner
    distinctPersons := by intro h; cases h
    isJustified := fun p => p = .justifiedBeliever
    isBaptized := fun p => p = .justifiedBeliever
    hasFaithInChrist := fun p => p = .justifiedBeliever
    receivesGrace := fun _ p => p = .justifiedBeliever
    conversionPolarity := fun
      | .justifiedBeliever => .turnedTowardGodAwayFromSin
      | .unrepentantSinner => .unrepentantInSin
    movedBySpirit := fun p => p = .justifiedBeliever
    canRejectGrace := fun _ => True
    isPassiveAutomaton := fun _ => False
    isAdoptedChild := fun p => p = .justifiedBeliever
    hasIndwellingCharity := fun p => p = .justifiedBeliever
    servesCommonGood := fun
      | .charismSpecial => True
      | .graceOfState => True
      | _ => False
    atPhase := fun _ p => p = .justifiedBeliever
    calledToHoliness := fun _ => True
    calledToIntimateUnion := fun _ => True
    grantedExtraordinarySigns := fun _ => False
    walksWayOfCross := fun p => p = .justifiedBeliever
    hopesFinalPerseverance := fun p => p = .justifiedBeliever
    claimBeforeGod := fun
      | .justifiedBeliever => .gratuitousFilialRight
      | .unrepentantSinner => .noStrictClaim
    meritPrimarySourceIsGrace := fun _ => True
    meritSecondarySourceIsFreedom := fun _ => True
    meritProceedsFromChristCharity := fun _ => True
    epistemicClaimCertain := fun
      | .byFaithAlone => True
      | _ => False
    fruitsGiveEncouragingSign := fun p => p = .justifiedBeliever
    crossAnchor2015 := pastoralAnchor2015
    crossAnchor2015Id := rfl
    exemplarJustifiedHolds := rfl
    exemplarUnjustifiedHolds := by intro h; cases h
    exemplarMovedBySpirit := rfl
    exemplarBaptized := rfl
    exemplarFaith := rfl
    exemplarAdopted := rfl
    exemplarCharity := rfl
    exemplarReceivesHabitual := rfl
    exemplarReceivesActual := rfl
    exemplarPredestined := rfl
    exemplarWalksCross := rfl
    exemplarNotExtraordinary := by intro h; exact h
    spiritJustifiesClearsSin := fun _ h => ⟨h, h, h⟩
    deadToSinAliveInChrist := fun p h => by subst h; rfl
    sharesPaschalMysteryAndDivineNature := fun _ h _ => h
    remissionIncludesSanctificationAndRenewal :=
      witnessOrder.justificationRemitsSinAndSanctifies = true
    remissionIncludesSanctificationHolds := rfl
    justificationReconcilesHealsAndFrees := fun p h => by subst h; exact ⟨rfl, rfl⟩
    righteousnessInfusesTheologicalVirtues := fun _ h => ⟨h, h⟩
    meritedByPassionConferredInBaptism :=
      witnessOrder.cooperation.grace.gratuitouslyGiven = true
    meritedByPassionConferredInBaptismHolds := rfl
    justificationConformsAndAimsAtGloryAndEternalLife :=
      witnessOrder.life.adoptedFilialStatus = true
    justificationConformsAndAimsAtGloryAndEternalLifeHolds := rfl
    cooperationNotInactiveCanReject := fun _ _ => ⟨fun h => h, trivial⟩
    cannotMoveTowardJusticeWithoutGrace := fun _ h => h
    justificationGreatestWorkOfDivineLove :=
      witnessOrder.life.charity = true
    justificationGreatestWorkOfDivineLoveHolds := rfl
    spiritBirthsInnerManWholeBeingSanctified :=
      witnessOrder.life.isActive = true
    spiritBirthsInnerManWholeBeingSanctifiedHolds := rfl
    graceIsFreeUndeservedHelpToAdoption := fun _ h => h
    graceEntersTrinitarianIntimacyAndBuildsChurch :=
      witnessOrder.life.grace.indwellingTrinity = true
    graceEntersTrinitarianIntimacyAndBuildsChurchHolds := rfl
    supernaturalVocationSurpassesCreatedPower :=
      witnessOrder.firstGraceStrictlyUnmerited = true
    supernaturalVocationSurpassesCreatedPowerHolds := rfl
    sanctifyingGraceInfusedHealsAndSanctifies :=
      witnessOrder.life.grace.sanctifyingGrace = true
    sanctifyingGraceInfusedHealsAndSanctifiesHolds := rfl
    habitualDistinctFromActualGrace := ⟨rfl, rfl⟩
    preparationIsWorkOfPrecedingGrace := rfl
    initiativeElicitsFreeResponseForLonging := rfl
    charismsOrientedToSanctifyingGraceAndCommonGood := trivial
    gracesOfStateSupportMinistriesAndDuties := trivial
    epistemicAccessOnlyByFaith := ⟨trivial, fun h => h, fun h => h⟩
    fruitsOfferGuaranteeOfWorkingGrace := fun _ h => h
    generalMeritRelativeToEqualityJustice :=
      witnessOrder.meritPossibleOnlyWithinGrace = true
    generalMeritRelativeToEqualityJusticeHolds := rfl
    noStrictHumanClaimOverGod := fun p => by
      cases p <;> intro h <;> cases h
    meritDueFirstToGraceSecondToCollaboration := fun _ => ⟨trivial, trivial⟩
    adoptionGrantsTrueMeritGratuitousJustice := fun p h => by
      cases p
      · rfl
      · cases h
    cannotMeritInitialGrace := fun _ h => by subst h; rfl
    canMeritSubsequentGracesAndEternalLife := ⟨rfl, rfl, rfl⟩
    charityOfChristIsSourceOfAllMerit := fun _ => trivial
    predestinedCalls := fun _ h => h
    calledJustifies := fun _ h => h
    justifiedGlorifies := fun _ h => h
    universalCallToHolinessAndPerfectionOfCharity := fun _ => trivial
    universalCallToIntimateUnionNotExtraordinarySigns :=
      ⟨fun _ => trivial, ⟨.justifiedBeliever, trivial, fun h => h⟩⟩
    holinessPassesThroughCross := fun _ h => h
    justifiedHopeFinalPerseverance := fun _ h => h }

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
Non-vacuity check confirming the Track A witness satisfies distinctness,
anti-Pelagianism, asymmetric merit, golden chain progression, and the `CCC 2015`
pastoral cross anchor.
-/
theorem canonicalTrackAWitness_non_degenerate :
    canonicalTrackAWitness.exemplarJustified ≠ canonicalTrackAWitness.exemplarUnjustified ∧
    canonicalTrackAWitness.kernelOrder.unjustifiedState ≠
      canonicalTrackAWitness.kernelOrder.justifiedState ∧
    canonicalTrackAWitness.claimBeforeGod .justifiedBeliever = .gratuitousFilialRight ∧
    canonicalTrackAWitness.claimBeforeGod .justifiedBeliever ≠ .strictCommutativeEquality ∧
    canonicalTrackAWitness.atPhase .glorified .justifiedBeliever ∧
    canonicalTrackAWitness.crossAnchor2015.node.cccId = 2015 := by
  have hs := justification_states_non_degenerate canonicalTrackAWitness
  have hm := merit_asymmetry_and_filial_right canonicalTrackAWitness .justifiedBeliever rfl
  have hg := golden_chain_reaches_glory canonicalTrackAWitness .justifiedBeliever rfl
  exact ⟨hs.2.1, hs.1, hm.2.1, hm.1, hg.2.2, rfl⟩

end FormalCCC.BlindA.Pillar3.GraceAndJustification
