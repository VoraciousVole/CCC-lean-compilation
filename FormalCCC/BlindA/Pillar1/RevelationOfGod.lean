import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_03_RevelationOfGod` (`CCC 50..73`):
- Chapter 2 opening frame: `CCC 50` (`R1_ONTOLOGY`, outside `inBriefBlock_02`)
- Body doctrine (`inBriefBlock_02.bodyIds = 51..67`):
  - `R1_ONTOLOGY` paragraphs (`51..57, 62, 65..67`), including Trinity mission structure,
    gradual deeds-and-words pedagogy, covenants, definitive closure in Christ (`65..66`),
    and private-revelation discernment (`67`)
  - `R4_PASTORAL` paragraphs (`58, 59, 60, 61, 63, 64`) anchored via `Kernel.Pastoral`
- *In Brief* summaries (`inBriefBlock_02.inBriefIds = 68..73`) and explicit
  bridge-isolated entailment theorems (`51..67 -> 68..73`).

Epistemically isolated from Track B and Adjudicated modules.
-/

namespace FormalCCC.BlindA.Pillar1.RevelationOfGod

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster & Block Metadata -/

/--
@provenance ccc_id=50 span=0..530 register=R1_ONTOLOGY
Cluster descriptor for `P1_03_RevelationOfGod` (`CCC 50..73`).
-/
def clusterRef_P1_03 : ClusterRef :=
  { clusterId := "P1_03_RevelationOfGod"
    pillar := 1
    startId := 50
    endId := 73
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=50 span=0..530 register=R1_ONTOLOGY
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Verification that `clusterRef_P1_03` and `inBriefBlock_02` align cleanly (`51..67` -> `68..73`).
-/
theorem clusterAndBlock_B02_consistent :
    clusterRef_P1_03.isValid = true ∧
    blockValid inBriefBlock_02 = true ∧
    inBriefBlock_02.bodyIds = [51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67] ∧
    inBriefBlock_02.inBriefIds = [68, 69, 70, 71, 72, 73] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 1: `R4_PASTORAL` Anchors (`CCC 58, 59, 60, 61, 63, 64`) -/

/-- @provenance ccc_id=58 span=0..498 register=R4_PASTORAL -/
def node58 : ParagraphNode := p1Chunk01[7]'(by decide)
/-- @provenance ccc_id=59 span=0..244 register=R4_PASTORAL -/
def node59 : ParagraphNode := p1Chunk01[8]'(by decide)
/-- @provenance ccc_id=60 span=0..305 register=R4_PASTORAL -/
def node60 : ParagraphNode := p1Chunk01[9]'(by decide)
/-- @provenance ccc_id=61 span=0..154 register=R4_PASTORAL -/
def node61 : ParagraphNode := p1Chunk01[10]'(by decide)
/-- @provenance ccc_id=63 span=0..168 register=R4_PASTORAL -/
def node63 : ParagraphNode := p1Chunk01[12]'(by decide)
/-- @provenance ccc_id=64 span=0..556 register=R4_PASTORAL -/
def node64 : ParagraphNode := p1Chunk01[13]'(by decide)

/-- @provenance ccc_id=58 span=0..498 register=R4_PASTORAL -/
def pastoralAnchor_58 : PastoralAnchor :=
  { node := node58
    span := { cccId := 58, spanStart := 0, spanEnd := 498, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=58 span=0..498 register=R4_PASTORAL -/
def liturgicalAnchor_58 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_58
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=59 span=0..244 register=R4_PASTORAL -/
def pastoralAnchor_59 : PastoralAnchor :=
  { node := node59
    span := { cccId := 59, spanStart := 0, spanEnd := 244, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=59 span=0..244 register=R4_PASTORAL -/
def liturgicalAnchor_59 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_59
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=60 span=0..305 register=R4_PASTORAL -/
def pastoralAnchor_60 : PastoralAnchor :=
  { node := node60
    span := { cccId := 60, spanStart := 0, spanEnd := 305, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=60 span=0..305 register=R4_PASTORAL -/
def liturgicalAnchor_60 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_60
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=61 span=0..154 register=R4_PASTORAL -/
def pastoralAnchor_61 : PastoralAnchor :=
  { node := node61
    span := { cccId := 61, spanStart := 0, spanEnd := 154, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=63 span=0..168 register=R4_PASTORAL -/
def pastoralAnchor_63 : PastoralAnchor :=
  { node := node63
    span := { cccId := 63, spanStart := 0, spanEnd := 168, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=63 span=0..168 register=R4_PASTORAL -/
def liturgicalAnchor_63 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_63
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=64 span=0..556 register=R4_PASTORAL -/
def pastoralAnchor_64 : PastoralAnchor :=
  { node := node64
    span := { cccId := 64, spanStart := 0, spanEnd := 556, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=64 span=0..556 register=R4_PASTORAL -/
def liturgicalAnchor_64 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_64
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=58 span=0..498 register=R4_PASTORAL
@provenance ccc_id=64 span=0..556 register=R4_PASTORAL
All six `R4_PASTORAL` anchors in `P1_03_RevelationOfGod`.
-/
def revelationPastoralAnchors : List PastoralAnchor :=
  [ pastoralAnchor_58, pastoralAnchor_59, pastoralAnchor_60,
    pastoralAnchor_61, pastoralAnchor_63, pastoralAnchor_64 ]

/--
@provenance ccc_id=58 span=0..498 register=R4_PASTORAL
@provenance ccc_id=61 span=0..154 register=R4_PASTORAL
@provenance ccc_id=64 span=0..556 register=R4_PASTORAL
Verification of all six `R4_PASTORAL` nodes (`58, 59, 60, 61, 63, 64`) and
the five scriptural/liturgical prayer anchors (`58, 59, 60, 63, 64`).
-/
theorem revelationPastoralAnchors_verified :
    revelationPastoralAnchors.map (fun pa => pa.node.cccId) = [58, 59, 60, 61, 63, 64] ∧
    (∀ pa ∈ revelationPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    [liturgicalAnchor_58.anchor.node.cccId, liturgicalAnchor_59.anchor.node.cccId,
     liturgicalAnchor_60.anchor.node.cccId, liturgicalAnchor_63.anchor.node.cccId,
     liturgicalAnchor_64.anchor.node.cccId] = [58, 59, 60, 63, 64] := by
  refine ⟨rfl, ?_, rfl⟩
  intro pa hmem
  exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩

/-! ## Section 2: Chapter 2 Opening Frame (`CCC 50`, outside `B02`) -/

/--
@provenance ccc_id=50 span=0..226 register=R1_ONTOLOGY
Distinction between the natural-reason order of knowledge from created works and
the wholly transcendent order of divine Revelation (`CCC 50`).
-/
inductive KnowledgeOrderKind where
  | naturalReasonFromWorks
  | supernaturalDivineRevelation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=50 span=0..530 register=R1_ONTOLOGY
Chapter 2 introductory framework (`CCC 50`): distinction of epistemic orders,
utterly free divine self-revelation and self-gift, eternal plan of loving goodness
in Christ for all humanity, and full revelation via Son and Spirit.
-/
structure ChapterTwoRevelationFrame (T : TrinitarianOntology) where
  naturalOrderReachableByOwnPowers : KnowledgeOrderKind → Prop
  naturalOrderAttained : naturalOrderReachableByOwnPowers .naturalReasonFromWorks
  revelationBeyondUnaidedPower : ¬ naturalOrderReachableByOwnPowers .supernaturalDivineRevelation
  utterlyFreeDivineDecision : Bool
  revealsAndGivesSelf : Bool
  eternalPlanOfLovingGoodnessInChrist : Bool
  fullyRevealedBySendingSonAndSpirit :
    T.son ≠ T.holySpirit ∧ T.father ≠ T.son

theorem knowledgeOrders_distinct :
    KnowledgeOrderKind.naturalReasonFromWorks ≠ KnowledgeOrderKind.supernaturalDivineRevelation := by
  intro h; cases h

/-! ## Section 3: Substantive Body Doctrine (`CCC 51..57, 62, 65..67`) -/

/--
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Threefold taxonomy of revelation claims in `CCC 65..67`:
(1) public definitive Revelation in Christ; (2) Church-recognized private revelation;
(3) spurious claims purporting to surpass or correct Christ's Revelation.
-/
inductive RevelationClaimKind where
  | definitivePublicInChrist
  | churchRecognizedPrivate
  | spuriousSupersedingClaim
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Normative ecclesial status assigned to each `RevelationClaimKind` (`CCC 66..67`).
-/
inductive RevelationNormativeStatus where
  | belongsToDepositOfFaith
  | helpsLiveMoreFullyByChrist
  | rejectedByChristianFaith
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Canonical discernment classifier separating deposit of faith (`definitivePublicInChrist`),
subordinate approved aid (`churchRecognizedPrivate`), and incompatible superseding claims.
-/
def classifyRevelationClaim : RevelationClaimKind → RevelationNormativeStatus
  | .definitivePublicInChrist => .belongsToDepositOfFaith
  | .churchRecognizedPrivate => .helpsLiveMoreFullyByChrist
  | .spuriousSupersedingClaim => .rejectedByChristianFaith

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=52 span=0..325 register=R1_ONTOLOGY
@provenance ccc_id=53 span=0..688 register=R1_ONTOLOGY
Purpose, Trinitarian structure, elevation above natural capacity, and gradual
deeds-and-words pedagogy of divine Revelation (`CCC 51..53`).
-/
structure RevelationPurposeAndPedagogy (T : TrinitarianOntology) where
  HumanSubject : Type
  isHuman : HumanSubject → Prop
  hasAccessToFatherThroughSonInSpirit : HumanSubject → Prop
  becomesSharerInDivineNature : HumanSubject → Prop
  elevatedBeyondNaturalCapacity : HumanSubject → Prop
  /-- @provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY -/
  goodnessAndWisdomRevealWillMystery : Prop
  /-- @provenance ccc_id=51 span=108..265 register=R1_ONTOLOGY -/
  trinitarianAccessAndDivinization :
    ∀ h : HumanSubject, isHuman h →
      T.father ≠ T.son ∧ T.son ≠ T.holySpirit ∧
      hasAccessToFatherThroughSonInSpirit h ∧
      becomesSharerInDivineNature h
  /-- @provenance ccc_id=52 span=0..325 register=R1_ONTOLOGY -/
  divineLifeAdoptionBeyondNaturalCapacity :
    ∀ h : HumanSubject, isHuman h → elevatedBeyondNaturalCapacity h
  /-- @provenance ccc_id=52 span=0..186 register=R1_ONTOLOGY -/
  unapproachableLightAdoptiveSonship : Bool
  /-- @provenance ccc_id=53 span=0..250 register=R1_ONTOLOGY -/
  deedsAndWordsIntrinsicallyBoundAndIlluminating : Prop
  /-- @provenance ccc_id=53 span=153..688 register=R1_ONTOLOGY -/
  gradualPedagogyCulminatingInIncarnateWord : Prop

/--
@provenance ccc_id=54 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=55 span=0..462 register=R1_ONTOLOGY
@provenance ccc_id=56 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=57 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=62 span=0..352 register=R1_ONTOLOGY
Historical economy of covenants (`CCC 54..57, 62`): primal witness & first parents'
invitation (`54`), post-fall promise unbroken by sin (`55`), Noahic economy toward
nations (`56`), Babel pride limit vs pagan idolatry risk (`57`), and Sinai law (`62`).
-/
structure CovenantalStagesOfEconomy where
  /-- @provenance ccc_id=54 span=0..136 register=R1_ONTOLOGY -/
  creationWitnessViaWordPerpetual : Prop
  /-- @provenance ccc_id=54 span=137..365 register=R1_ONTOLOGY -/
  manifestedToFirstParentsWithGraceAndJustice : Prop
  /-- @provenance ccc_id=55 span=0..213 register=R1_ONTOLOGY -/
  notBrokenByFirstParentsSinAndPromisedRedemption : Prop
  /-- @provenance ccc_id=55 span=214..462 register=R1_ONTOLOGY -/
  offeredRepeatedCovenantAndEternalLifeToSeekers : Prop
  /-- @provenance ccc_id=56 span=0..342 register=R1_ONTOLOGY -/
  noahCovenantTowardNationsAfterFlood : Prop
  /-- @provenance ccc_id=57 span=0..176 register=R1_ONTOLOGY -/
  divisionLimitsBabelPride : Bool
  /-- @provenance ccc_id=57 span=177..371 register=R1_ONTOLOGY -/
  polytheismAndRulerIdolatryThreatenProvisionalEconomy : Bool
  /-- @provenance ccc_id=62 span=0..352 register=R1_ONTOLOGY -/
  egyptLiberationSinaiCovenantMosaicLawForSaviorWait : Prop

/--
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Definitive closure of public Revelation in Christ (`65..66`), non-exhaustion of
explicit doctrinal grasp (`66`), and ecclesial discernment of private revelations (`67`).
-/
structure DefinitiveWordAndClosure where
  /-- @provenance ccc_id=65 span=0..312 register=R1_ONTOLOGY -/
  christIsOnePerfectUnsurpassableWord : Prop
  /-- @provenance ccc_id=65 span=542..869 register=R1_ONTOLOGY -/
  desiringOtherNoveltyOffendsGod : Bool
  /-- @provenance ccc_id=66 span=0..113 register=R1_ONTOLOGY -/
  newDefinitiveCovenantNeverPassesAway : Prop
  /-- @provenance ccc_id=66 span=114..216 register=R1_ONTOLOGY -/
  noNewPublicRevelationBeforeParousia : Prop
  /-- @provenance ccc_id=66 span=217..401 register=R1_ONTOLOGY -/
  completeYetNotCompletelyExplicitAcrossCenturies : Bool
  /-- @provenance ccc_id=67 span=0..525 register=R1_ONTOLOGY -/
  privateRevelationsExcludedFromDepositAndCompletion :
    classifyRevelationClaim .definitivePublicInChrist = .belongsToDepositOfFaith ∧
    classifyRevelationClaim .churchRecognizedPrivate = .helpsLiveMoreFullyByChrist ∧
    classifyRevelationClaim .churchRecognizedPrivate ≠ .belongsToDepositOfFaith
  /-- @provenance ccc_id=67 span=526..782 register=R1_ONTOLOGY -/
  faithCannotAcceptSupersedingOrCorrectingClaims :
    classifyRevelationClaim .spuriousSupersedingClaim = .rejectedByChristianFaith
  /-- @provenance ccc_id=67 span=339..525 register=R1_ONTOLOGY -/
  discernedByMagisteriumAndSensusFidei : Bool

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Complete Body doctrine for `inBriefBlock_02` (`CCC 51..67`), holding strictly only
assertions attested in `51..57, 62, 65..67` while leaving uncovered *In Brief* bridges unassumed.
-/
structure RevelationBodyDoctrine where
  trinity : TrinitarianOntology
  purpose : RevelationPurposeAndPedagogy trinity
  covenants : CovenantalStagesOfEconomy
  closure : DefinitiveWordAndClosure
  /-- Semantic slots for *In Brief* propositions (`CCC 68..73`) requiring bridges beyond `51..67`. -/
  revealedByLoveAsSuperabundantMeaningAnswer : Prop
  graduallyCommunicatedOwnMysteryInDeedsAndWords : Prop
  spokeToFirstParentsAndPromisedGen3_15Salvation : Prop
  noahCovenantWithAllLivingBeingsLastsAsLongAsWorld : Prop
  abrahamChosenCovenantWithDescendantsAndPropheticUniversalSalvation : Prop
  revealedSelfFullyBySendingSonWithNoFurtherRevelationAfterHim : Prop
  /-- Attested Body boolean flags (`52, 57, 65, 66, 67`). -/
  bodyCoreFlagsHold :
    purpose.unapproachableLightAdoptiveSonship = true ∧
    covenants.divisionLimitsBabelPride = true ∧
    covenants.polytheismAndRulerIdolatryThreatenProvisionalEconomy = true ∧
    closure.desiringOtherNoveltyOffendsGod = true ∧
    closure.completeYetNotCompletelyExplicitAcrossCenturies = true ∧
    closure.discernedByMagisteriumAndSensusFidei = true
  /-- Attested Body propositional claims (`51, 53..56, 62, 65..66`). -/
  bodyCorePropsHold :
    purpose.goodnessAndWisdomRevealWillMystery ∧
    purpose.deedsAndWordsIntrinsicallyBoundAndIlluminating ∧
    purpose.gradualPedagogyCulminatingInIncarnateWord ∧
    covenants.creationWitnessViaWordPerpetual ∧
    covenants.manifestedToFirstParentsWithGraceAndJustice ∧
    covenants.notBrokenByFirstParentsSinAndPromisedRedemption ∧
    covenants.offeredRepeatedCovenantAndEternalLifeToSeekers ∧
    covenants.noahCovenantTowardNationsAfterFlood ∧
    covenants.egyptLiberationSinaiCovenantMosaicLawForSaviorWait ∧
    closure.christIsOnePerfectUnsurpassableWord ∧
    closure.newDefinitiveCovenantNeverPassesAway ∧
    closure.noNewPublicRevelationBeforeParousia

/-! ## Section 4: *In Brief* Targets (`CCC 68..73`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
*In Brief* `CCC 68`: God revealed and gave Himself by love, providing the definitive
superabundant answer to human questions about life's meaning and purpose.
-/
structure InBrief68 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY -/
  loveSelfGiftAnswersMeaningAndPurpose : B.revealedByLoveAsSuperabundantMeaningAnswer

/--
@provenance ccc_id=69 span=0..97 register=R1_ONTOLOGY
*In Brief* `CCC 69`: gradual divine self-disclosure mediated through mutually
illuminating deeds and words.
-/
structure InBrief69 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=69 span=0..97 register=R1_ONTOLOGY -/
  deedsWordsAndGradualPedagogy :
    B.purpose.deedsAndWordsIntrinsicallyBoundAndIlluminating ∧
    B.purpose.gradualPedagogyCulminatingInIncarnateWord ∧
    B.graduallyCommunicatedOwnMysteryInDeedsAndWords

/--
@provenance ccc_id=70 span=0..212 register=R1_ONTOLOGY
*In Brief* `CCC 70`: beyond creation witness, God manifested and spoke to first parents,
and after the fall promised salvation (`Gen 3:15`) and offered His covenant.
-/
structure InBrief70 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=70 span=0..115 register=R1_ONTOLOGY -/
  creationWitnessAndManifestation :
    B.covenants.creationWitnessViaWordPerpetual ∧
    B.covenants.manifestedToFirstParentsWithGraceAndJustice
  /-- @provenance ccc_id=70 span=115..212 register=R1_ONTOLOGY -/
  postFallSpeechSalvationAndCovenantOffer :
    B.covenants.notBrokenByFirstParentsSinAndPromisedRedemption ∧
    B.covenants.offeredRepeatedCovenantAndEternalLifeToSeekers ∧
    B.spokeToFirstParentsAndPromisedGen3_15Salvation

/--
@provenance ccc_id=71 span=0..137 register=R1_ONTOLOGY
*In Brief* `CCC 71`: perpetual Noahic covenant encompassing every living creature
(`Gen 9:16`) enduring throughout cosmic history.
-/
structure InBrief71 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=71 span=0..137 register=R1_ONTOLOGY -/
  everlastingNoahicCovenantForAllLivingBeings :
    B.covenants.noahCovenantTowardNationsAfterFlood ∧
    B.noahCovenantWithAllLivingBeingsLastsAsLongAsWorld

/--
@provenance ccc_id=72 span=0..239 register=R1_ONTOLOGY
*In Brief* `CCC 72`: choice of Abraham, covenant with him and descendants, people
formed via covenant, Mosaic law revealed, and prophetic preparation for universal salvation.
-/
structure InBrief72 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=72 span=0..239 register=R1_ONTOLOGY -/
  abrahamicSinaiPropheticEconomy :
    B.covenants.egyptLiberationSinaiCovenantMosaicLawForSaviorWait ∧
    B.abrahamChosenCovenantWithDescendantsAndPropheticUniversalSalvation

/--
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
*In Brief* `CCC 73`: definitive filial mission establishing an eternal covenant in
the incarnate Son, leaving no subsequent public revelation beyond Him.
-/
structure InBrief73 (B : RevelationBodyDoctrine) : Prop where
  /-- @provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY -/
  sonIsDefinitiveWordAndCovenant :
    B.closure.christIsOnePerfectUnsurpassableWord ∧
    B.closure.newDefinitiveCovenantNeverPassesAway ∧
    B.closure.noNewPublicRevelationBeforeParousia ∧
    B.revealedSelfFullyBySendingSonWithNoFurtherRevelationAfterHim

/--
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Combined *In Brief* doctrinal summary bundle for `CCC 68..73`.
-/
structure RevelationInBrief (B : RevelationBodyDoctrine) : Prop where
  ib68 : InBrief68 B
  ib69 : InBrief69 B
  ib70 : InBrief70 B
  ib71 : InBrief71 B
  ib72 : InBrief72 B
  ib73 : InBrief73 B

/-! ### Explicit Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=65 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
Bridge `68`: connects `51..52` (goodness/wisdom/divine life) and `65` (unsurpassable Word)
with cross-cluster `CCC 26` and `CCC 50` ("plan of loving goodness", "superabundant light"
for life's ultimate meaning) absent from `51..67`.
-/
structure Bridge68_LoveAndMeaningAnswer (B : RevelationBodyDoctrine) : Prop where
  goodnessWisdomAndWordPlusCrossClusterToMeaningAnswer :
    B.purpose.goodnessAndWisdomRevealWillMystery →
    B.closure.christIsOnePerfectUnsurpassableWord →
    B.revealedByLoveAsSuperabundantMeaningAnswer

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=53 span=0..688 register=R1_ONTOLOGY
@provenance ccc_id=69 span=0..97 register=R1_ONTOLOGY
Bridge `69`: aligns `51`'s "mystery of his will" and `53`'s "gradual self-communication
in deeds and words" with `69`'s "gradually communicating his own mystery".
-/
structure Bridge69_MysteryOfWillToOwnMystery (B : RevelationBodyDoctrine) : Prop where
  willMysteryAndPedagogyToOwnMystery :
    B.purpose.goodnessAndWisdomRevealWillMystery →
    B.purpose.deedsAndWordsIntrinsicallyBoundAndIlluminating →
    B.purpose.gradualPedagogyCulminatingInIncarnateWord →
    B.graduallyCommunicatedOwnMysteryInDeedsAndWords

/--
@provenance ccc_id=54 span=137..365 register=R1_ONTOLOGY
@provenance ccc_id=55 span=0..462 register=R1_ONTOLOGY
@provenance ccc_id=70 span=115..212 register=R1_ONTOLOGY
Bridge `70`: equates `54`'s manifestation/invitation to first parents and `55`'s post-fall
redemption promise and covenant offers with `70`'s explicit "spoke to them" and `Gen 3:15`.
-/
structure Bridge70_ProtoevangeliumSpeechAndOffer (B : RevelationBodyDoctrine) : Prop where
  manifestationAndPostFallPromiseToGen3_15 :
    B.covenants.manifestedToFirstParentsWithGraceAndJustice →
    B.covenants.notBrokenByFirstParentsSinAndPromisedRedemption →
    B.covenants.offeredRepeatedCovenantAndEternalLifeToSeekers →
    B.spokeToFirstParentsAndPromisedGen3_15Salvation

/--
@provenance ccc_id=56 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=58 span=0..150 register=R4_PASTORAL
@provenance ccc_id=71 span=0..137 register=R1_ONTOLOGY
Bridge `71`: surfaces the scope shift between `56` (human nations) + `58` (`R4_PASTORAL`:
Gentile-era covenant pending universal Gospel proclamation) vs `71` (`Gen 9:16`:
perpetual covenant across **all living creatures** enduring for **cosmic duration**).
-/
structure Bridge71_Gen9_16UniversalDuration (B : RevelationBodyDoctrine) : Prop where
  nationsCovenantExtendedToAllLivingAndWorldDuration :
    B.covenants.noahCovenantTowardNationsAfterFlood →
    pastoralAnchor_58.node.cccId = 58 →
    B.noahCovenantWithAllLivingBeingsLastsAsLongAsWorld

/--
@provenance ccc_id=59 span=0..244 register=R4_PASTORAL
@provenance ccc_id=60 span=0..305 register=R4_PASTORAL
@provenance ccc_id=62 span=0..352 register=R1_ONTOLOGY
@provenance ccc_id=64 span=0..556 register=R4_PASTORAL
@provenance ccc_id=72 span=0..239 register=R1_ONTOLOGY
Bridge `72`: integrates `59..60` (`R4_PASTORAL`: Abraham & descendants), `62` (`R1_ONTOLOGY`:
Sinai covenant & Mosaic law), and `64` (`R4_PASTORAL`: prophets preparing universal salvation)
with the explicit `Gen 15/17` Abrahamic covenant language of `72`.
-/
structure Bridge72_PatriarchalSinaiPropheticArc (B : RevelationBodyDoctrine) : Prop where
  abrahamAndProphetsPastoralPlusSinaiTo72 :
    pastoralAnchor_59.node.cccId = 59 →
    pastoralAnchor_60.node.cccId = 60 →
    B.covenants.egyptLiberationSinaiCovenantMosaicLawForSaviorWait →
    pastoralAnchor_64.node.cccId = 64 →
    B.abrahamChosenCovenantWithDescendantsAndPropheticUniversalSalvation

/--
@provenance ccc_id=50 span=413..530 register=R1_ONTOLOGY
@provenance ccc_id=65 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..216 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Bridge `73`: links `CCC 50` ("revealed fully by sending beloved Son") with `65..66`
(unsurpassable Word, definitive Covenant, no new *public* revelation before Parousia)
to `73`'s shorthand "no further Revelation after him" while keeping `67` intact.
-/
structure Bridge73_FullSendingAndPublicClosure (B : RevelationBodyDoctrine) : Prop where
  sendingAndPublicClosureTo73 :
    B.closure.christIsOnePerfectUnsurpassableWord →
    B.closure.newDefinitiveCovenantNeverPassesAway →
    B.closure.noNewPublicRevelationBeforeParousia →
    B.revealedSelfFullyBySendingSonWithNoFurtherRevelationAfterHim

/--
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Bundled explicit bridges for deriving `RevelationInBrief` (`CCC 68..73`) from `51..67`.
-/
structure RevelationInBriefBridges (B : RevelationBodyDoctrine) : Prop where
  b68 : Bridge68_LoveAndMeaningAnswer B
  b69 : Bridge69_MysteryOfWillToOwnMystery B
  b70 : Bridge70_ProtoevangeliumSpeechAndOffer B
  b71 : Bridge71_Gen9_16UniversalDuration B
  b72 : Bridge72_PatriarchalSinaiPropheticArc B
  b73 : Bridge73_FullSendingAndPublicClosure B

/-! ### Direct Core and Bridge-Parameterized *In Brief* Entailment Theorems -/

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
Entailment of `CCC 68` exposing `Bridge68_LoveAndMeaningAnswer`.
-/
theorem body_entails_inBrief68 (B : RevelationBodyDoctrine)
    (hbr : Bridge68_LoveAndMeaningAnswer B) :
    InBrief68 B :=
  { loveSelfGiftAnswersMeaningAndPurpose :=
      hbr.goodnessWisdomAndWordPlusCrossClusterToMeaningAnswer
        B.bodyCorePropsHold.1
        B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=53 span=0..688 register=R1_ONTOLOGY
@provenance ccc_id=69 span=0..97 register=R1_ONTOLOGY
Direct core of `CCC 69` (deeds-and-words unity and gradual pedagogy from `CCC 53`)
plus full entailment exposing `Bridge69_MysteryOfWillToOwnMystery`.
-/
theorem body_directly_entails_inBrief69_core (B : RevelationBodyDoctrine) :
    B.purpose.deedsAndWordsIntrinsicallyBoundAndIlluminating ∧
    B.purpose.gradualPedagogyCulminatingInIncarnateWord :=
  ⟨B.bodyCorePropsHold.2.1, B.bodyCorePropsHold.2.2.1⟩

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=53 span=0..688 register=R1_ONTOLOGY
@provenance ccc_id=69 span=0..97 register=R1_ONTOLOGY
Full entailment of `CCC 69` exposing `Bridge69_MysteryOfWillToOwnMystery`.
-/
theorem body_entails_inBrief69 (B : RevelationBodyDoctrine)
    (hbr : Bridge69_MysteryOfWillToOwnMystery B) :
    InBrief69 B :=
  { deedsWordsAndGradualPedagogy :=
      ⟨B.bodyCorePropsHold.2.1,
       B.bodyCorePropsHold.2.2.1,
       hbr.willMysteryAndPedagogyToOwnMystery
         B.bodyCorePropsHold.1
         B.bodyCorePropsHold.2.1
         B.bodyCorePropsHold.2.2.1⟩ }

/--
@provenance ccc_id=54 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=55 span=0..462 register=R1_ONTOLOGY
@provenance ccc_id=70 span=0..212 register=R1_ONTOLOGY
Full entailment of `CCC 70` exposing `Bridge70_ProtoevangeliumSpeechAndOffer`.
-/
theorem body_entails_inBrief70 (B : RevelationBodyDoctrine)
    (hbr : Bridge70_ProtoevangeliumSpeechAndOffer B) :
    InBrief70 B :=
  { creationWitnessAndManifestation :=
      ⟨B.bodyCorePropsHold.2.2.2.1, B.bodyCorePropsHold.2.2.2.2.1⟩
    postFallSpeechSalvationAndCovenantOffer :=
      ⟨B.bodyCorePropsHold.2.2.2.2.2.1,
       B.bodyCorePropsHold.2.2.2.2.2.2.1,
       hbr.manifestationAndPostFallPromiseToGen3_15
         B.bodyCorePropsHold.2.2.2.2.1
         B.bodyCorePropsHold.2.2.2.2.2.1
         B.bodyCorePropsHold.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=56 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=71 span=0..137 register=R1_ONTOLOGY
Full entailment of `CCC 71` exposing `Bridge71_Gen9_16UniversalDuration`.
-/
theorem body_entails_inBrief71 (B : RevelationBodyDoctrine)
    (hbr : Bridge71_Gen9_16UniversalDuration B) :
    InBrief71 B :=
  { everlastingNoahicCovenantForAllLivingBeings :=
      ⟨B.bodyCorePropsHold.2.2.2.2.2.2.2.1,
       hbr.nationsCovenantExtendedToAllLivingAndWorldDuration
         B.bodyCorePropsHold.2.2.2.2.2.2.2.1 rfl⟩ }

/--
@provenance ccc_id=62 span=0..352 register=R1_ONTOLOGY
@provenance ccc_id=72 span=0..239 register=R1_ONTOLOGY
Full entailment of `CCC 72` exposing `Bridge72_PatriarchalSinaiPropheticArc`.
-/
theorem body_entails_inBrief72 (B : RevelationBodyDoctrine)
    (hbr : Bridge72_PatriarchalSinaiPropheticArc B) :
    InBrief72 B :=
  { abrahamicSinaiPropheticEconomy :=
      ⟨B.bodyCorePropsHold.2.2.2.2.2.2.2.2.1,
       hbr.abrahamAndProphetsPastoralPlusSinaiTo72
         rfl rfl B.bodyCorePropsHold.2.2.2.2.2.2.2.2.1 rfl⟩ }

/--
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Direct core of `CCC 73` (`65..66` unsurpassable Word, definitive Covenant, no new public
revelation) and full entailment exposing `Bridge73_FullSendingAndPublicClosure`.
-/
theorem body_directly_entails_inBrief73_core (B : RevelationBodyDoctrine) :
    B.closure.christIsOnePerfectUnsurpassableWord ∧
    B.closure.newDefinitiveCovenantNeverPassesAway ∧
    B.closure.noNewPublicRevelationBeforeParousia :=
  ⟨B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.1,
   B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.1,
   B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Full entailment of `CCC 73` exposing `Bridge73_FullSendingAndPublicClosure`.
-/
theorem body_entails_inBrief73 (B : RevelationBodyDoctrine)
    (hbr : Bridge73_FullSendingAndPublicClosure B) :
    InBrief73 B :=
  { sonIsDefinitiveWordAndCovenant :=
      ⟨B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.1,
       B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.1,
       B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.2,
       hbr.sendingAndPublicClosureTo73
         B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.1
         B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.1
         B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=68 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=73 span=0..195 register=R1_ONTOLOGY
Master entailment theorem deriving `RevelationInBrief B` (`CCC 68..73`) from
`RevelationBodyDoctrine` (`CCC 51..67`) plus explicit bridge premises.
-/
theorem body_entails_revelation_inBrief (B : RevelationBodyDoctrine)
    (hbr : RevelationInBriefBridges B) :
    RevelationInBrief B :=
  { ib68 := body_entails_inBrief68 B hbr.b68
    ib69 := body_entails_inBrief69 B hbr.b69
    ib70 := body_entails_inBrief70 B hbr.b70
    ib71 := body_entails_inBrief71 B hbr.b71
    ib72 := body_entails_inBrief72 B hbr.b72
    ib73 := body_entails_inBrief73 B hbr.b73 }

/-! ## Section 5: Anti-Supersession, Anti-Exhaustion & Constructive Witness -/

/--
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=66 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Definitive Revelation coherence (`CCC 65..67`):
1. Blocks supersession / new public revelation claims before Parousia (`65..67`);
2. Separates Church-recognized private revelations from the deposit of faith (`67`);
3. Preserves progressive explicit understanding over the centuries (`66`);
4. Enforces strict 3-element distinctness of `RevelationClaimKind` and `RevelationNormativeStatus`.
-/
theorem revelation_blocks_supersession_and_static_exhaustion
    (B : RevelationBodyDoctrine) :
    B.closure.noNewPublicRevelationBeforeParousia ∧
    B.closure.completeYetNotCompletelyExplicitAcrossCenturies = true ∧
    classifyRevelationClaim .churchRecognizedPrivate ≠ .belongsToDepositOfFaith ∧
    classifyRevelationClaim .spuriousSupersedingClaim = .rejectedByChristianFaith ∧
    RevelationClaimKind.definitivePublicInChrist ≠ RevelationClaimKind.churchRecognizedPrivate ∧
    RevelationClaimKind.churchRecognizedPrivate ≠ RevelationClaimKind.spuriousSupersedingClaim := by
  refine ⟨B.bodyCorePropsHold.2.2.2.2.2.2.2.2.2.2.2,
    B.bodyCoreFlagsHold.2.2.2.2.1,
    B.closure.privateRevelationsExcludedFromDepositAndCompletion.2.2,
    B.closure.faithCannotAcceptSupersedingOrCorrectingClaims, ?_, ?_⟩ <;>
    intro h <;> cases h

private inductive WitnessRevHuman where
  | preFallParent
  | gentileSeeker
  | israeliteHeir
  | christianBeliever
  deriving DecidableEq, Repr, BEq

private def witnessRevTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/--
@provenance ccc_id=50 span=0..530 register=R1_ONTOLOGY
Inhabited constructive witness for `ChapterTwoRevelationFrame` (`CCC 50`).
-/
def canonicalChapterTwoFrameWitness : ChapterTwoRevelationFrame witnessRevTrinity where
  naturalOrderReachableByOwnPowers := fun k => k = .naturalReasonFromWorks
  naturalOrderAttained := rfl
  revelationBeyondUnaidedPower := by intro h; cases h
  utterlyFreeDivineDecision := true
  revealsAndGivesSelf := true
  eternalPlanOfLovingGoodnessInChrist := true
  fullyRevealedBySendingSonAndSpirit :=
    ⟨canonicalHypostasis_distinct.2.1, canonicalHypostasis_distinct.1⟩

/--
@provenance ccc_id=51 span=0..265 register=R1_ONTOLOGY
@provenance ccc_id=67 span=0..782 register=R1_ONTOLOGY
Constructive inhabited model witness for `RevelationBodyDoctrine` (`|HumanSubject| = 4`,
`|RevelationClaimKind| = 3`) satisfying all `51..67` body assertions while leaving
uncovered *In Brief* bridge targets (`InBrief68`, `InBrief71`, `InBrief72`) strictly `False`.
-/
def canonicalRevelationBodyWitness : RevelationBodyDoctrine where
  trinity := witnessRevTrinity
  purpose :=
    { HumanSubject := WitnessRevHuman
      isHuman := fun _ => True
      hasAccessToFatherThroughSonInSpirit := fun _ => True
      becomesSharerInDivineNature := fun _ => True
      elevatedBeyondNaturalCapacity := fun _ => True
      goodnessAndWisdomRevealWillMystery := True
      trinitarianAccessAndDivinization := fun _ _ =>
        ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, trivial, trivial⟩
      divineLifeAdoptionBeyondNaturalCapacity := fun _ _ => trivial
      unapproachableLightAdoptiveSonship := true
      deedsAndWordsIntrinsicallyBoundAndIlluminating := True
      gradualPedagogyCulminatingInIncarnateWord := True }
  covenants :=
    { creationWitnessViaWordPerpetual := True
      manifestedToFirstParentsWithGraceAndJustice := True
      notBrokenByFirstParentsSinAndPromisedRedemption := True
      offeredRepeatedCovenantAndEternalLifeToSeekers := True
      noahCovenantTowardNationsAfterFlood := True
      divisionLimitsBabelPride := true
      polytheismAndRulerIdolatryThreatenProvisionalEconomy := true
      egyptLiberationSinaiCovenantMosaicLawForSaviorWait := True }
  closure :=
    { christIsOnePerfectUnsurpassableWord := True
      desiringOtherNoveltyOffendsGod := true
      newDefinitiveCovenantNeverPassesAway := True
      noNewPublicRevelationBeforeParousia := True
      completeYetNotCompletelyExplicitAcrossCenturies := true
      privateRevelationsExcludedFromDepositAndCompletion :=
        ⟨rfl, rfl, by intro h; cases h⟩
      faithCannotAcceptSupersedingOrCorrectingClaims := rfl
      discernedByMagisteriumAndSensusFidei := true }
  revealedByLoveAsSuperabundantMeaningAnswer := False
  graduallyCommunicatedOwnMysteryInDeedsAndWords := False
  spokeToFirstParentsAndPromisedGen3_15Salvation := False
  noahCovenantWithAllLivingBeingsLastsAsLongAsWorld := False
  abrahamChosenCovenantWithDescendantsAndPropheticUniversalSalvation := False
  revealedSelfFullyBySendingSonWithNoFurtherRevelationAfterHim := False
  bodyCoreFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyCorePropsHold :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial,
     trivial, trivial, trivial, trivial, trivial, trivial⟩

/--
@provenance ccc_id=53 span=0..688 register=R1_ONTOLOGY
@provenance ccc_id=65 span=0..869 register=R1_ONTOLOGY
@provenance ccc_id=71 span=0..137 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing check on `canonicalRevelationBodyWitness`:
multi-element domains hold, direct body cores of `InBrief69` and `InBrief73` hold
constructively, while `InBrief71` fails without `Bridge71_Gen9_16UniversalDuration`!
-/
theorem canonicalRevelationBodyWitness_nontrivial_and_unsmoothed :
    (∃ h1 h2 : canonicalRevelationBodyWitness.purpose.HumanSubject, h1 ≠ h2) ∧
    KnowledgeOrderKind.naturalReasonFromWorks ≠ KnowledgeOrderKind.supernaturalDivineRevelation ∧
    (canonicalRevelationBodyWitness.purpose.deedsAndWordsIntrinsicallyBoundAndIlluminating ∧
     canonicalRevelationBodyWitness.closure.christIsOnePerfectUnsurpassableWord ∧
     canonicalRevelationBodyWitness.closure.noNewPublicRevelationBeforeParousia) ∧
    ¬ InBrief71 canonicalRevelationBodyWitness := by
  refine ⟨⟨WitnessRevHuman.preFallParent, WitnessRevHuman.christianBeliever, ?_⟩,
    knowledgeOrders_distinct,
    ⟨(body_directly_entails_inBrief69_core canonicalRevelationBodyWitness).1,
     (body_directly_entails_inBrief73_core canonicalRevelationBodyWitness).1,
     (body_directly_entails_inBrief73_core canonicalRevelationBodyWitness).2.2⟩,
    ?_⟩
  · intro h; cases h
  · intro h71
    exact h71.everlastingNoahicCovenantForAllLivingBeings.2

end FormalCCC.BlindA.Pillar1.RevelationOfGod
