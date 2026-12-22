import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (Track A) formalization of Pillar 3, Cluster `P3_06_MoralityOfPassions`:
- Article 5 body doctrine: `CCC 1762..1770` (all primary `R3_DEONTIC`)
- Summary block `B50`: `CCC 1771..1775` (all primary `R3_DEONTIC`)

Epistemically isolated Track A module grounded strictly in `FormalCCC.Kernel.{Core, Deontic, MoralLawExt}`
and `FormalCCC.Structure.{Pillar3, InBriefMap}`.

Design principles:
1. Passions are modeled as concrete affective movements of the sensitive appetite (`PassionKind`
   enumerating all 10 feelings named in `CCC 1765`, with a separate Boolean projection identifying
   the 7 principal entries cited in `CCC 1772`).
2. Moral neutrality of passions prior to rational/volitional engagement (`CCC 1767, 1773`) is
   enforced directly by `evaluatePassionMorality`, separating affective intensity from moral species
   and linking engaged passions to `Kernel.MoralAct.evaluateObjective` (`CCC 1768`).
3. Every interpretive bridge needed to pass from literal Body statements (`1762..1770`) to summary
   wording (`1771, 1772, 1775`) is declared as an explicit hypothesis rather than embedded inside
   the Body structure, and verified independent on an unsmoothed constructive witness.
-/

namespace FormalCCC.BlindA.Pillar3.MoralityOfPassions

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural Anchoring (`CCC 1762..1775`, Block `B50`) -/

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
Structural node for paragraph 1762 projected from `p3Chunk01`.
-/
def node1762 : ParagraphNode := p3Chunk01[21]'(by decide)

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
Structural node for paragraph 1763 projected from `p3Chunk01`.
-/
def node1763 : ParagraphNode := p3Chunk01[22]'(by decide)

/--
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
Structural node for paragraph 1764 projected from `p3Chunk01`.
-/
def node1764 : ParagraphNode := p3Chunk01[23]'(by decide)

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
Structural node for paragraph 1765 projected from `p3Chunk01`.
-/
def node1765 : ParagraphNode := p3Chunk01[24]'(by decide)

/--
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
Structural node for paragraph 1766 projected from `p3Chunk01`.
-/
def node1766 : ParagraphNode := p3Chunk01[25]'(by decide)

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
Structural node for paragraph 1767 projected from `p3Chunk01`.
-/
def node1767 : ParagraphNode := p3Chunk01[26]'(by decide)

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Structural node for paragraph 1768 projected from `p3Chunk01`.
-/
def node1768 : ParagraphNode := p3Chunk01[27]'(by decide)

/--
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
Structural node for paragraph 1769 projected from `p3Chunk01`.
-/
def node1769 : ParagraphNode := p3Chunk01[28]'(by decide)

/--
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
Structural node for paragraph 1770 projected from `p3Chunk01`.
-/
def node1770 : ParagraphNode := p3Chunk01[29]'(by decide)

/--
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Structural node for summary paragraph 1771 projected from `p3Chunk01`.
-/
def node1771 : ParagraphNode := p3Chunk01[30]'(by decide)

/--
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Structural node for summary paragraph 1772 projected from `p3Chunk01`.
-/
def node1772 : ParagraphNode := p3Chunk01[31]'(by decide)

/--
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Structural node for summary paragraph 1773 projected from `p3Chunk01`.
-/
def node1773 : ParagraphNode := p3Chunk01[32]'(by decide)

/--
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
Structural node for summary paragraph 1774 projected from `p3Chunk01`.
-/
def node1774 : ParagraphNode := p3Chunk01[33]'(by decide)

/--
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Structural node for summary paragraph 1775 projected from `p3Chunk01`.
-/
def node1775 : ParagraphNode := p3Chunk01[34]'(by decide)

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Verified cluster paragraph list and `B50` block linkage for Article 5.
-/
def clusterNodes : List ParagraphNode :=
  [node1762, node1763, node1764, node1765, node1766, node1767, node1768,
   node1769, node1770, node1771, node1772, node1773, node1774, node1775]

theorem cluster_nodes_and_b50_verified :
    clusterNodes.length = 14 ∧
    clusterNodes.map (·.cccId) = [1762, 1763, 1764, 1765, 1766, 1767, 1768,
                                  1769, 1770, 1771, 1772, 1773, 1774, 1775] ∧
    clusterNodes.all (fun n => n.primaryRegister == .R3_DEONTIC) = true ∧
    clusterNodes.all nodeValid = true ∧
    blockValid inBriefBlock_50 = true ∧
    inBriefBlock_50.bodyIds = [1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770] ∧
    inBriefBlock_50.inBriefIds = [1771, 1772, 1773, 1774, 1775] := by
  refine ⟨rfl, rfl, rfl, ?_, inBriefBlock_50_valid, rfl, rfl⟩
  decide

/-! ### 2. Affective Taxonomy & Appetite Domains (`CCC 1763..1766, 1771..1772`) -/

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
The ten distinct affective movements named in `1765`: five ordered around apprehended
good (`love`, `desire`, `hope`, `pleasure`, `joy`) and five around apprehended evil
(`hatred`, `aversion`, `fear`, `sadness`, `anger`).
-/
inductive PassionKind where
  | love
  | desire
  | hope
  | pleasure
  | joy
  | hatred
  | aversion
  | fear
  | sadness
  | anger
  deriving DecidableEq, Repr, BEq

/-- Complete enumeration of the ten passions named in `1765`. -/
def allTenPassions : List PassionKind :=
  [.love, .desire, .hope, .pleasure, .joy, .hatred, .aversion, .fear, .sadness, .anger]

/--
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Indicator for the seven principal passions listed in summary `1772`
(`love`, `hatred`, `desire`, `fear`, `joy`, `sadness`, `anger`).
-/
def PassionKind.isPrincipalSeven : PassionKind → Bool
  | .love => true
  | .hatred => true
  | .desire => true
  | .fear => true
  | .joy => true
  | .sadness => true
  | .anger => true
  | .hope => false
  | .pleasure => false
  | .aversion => false

/-- The exact seven-element summary list from `1772`. -/
def principalSevenList : List PassionKind :=
  [.love, .hatred, .desire, .fear, .joy, .sadness, .anger]

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
Apprehended valence triggering a sensitive movement: attraction toward good or reaction to evil.
-/
inductive PassionTargetValence where
  | apprehendedGood
  | apprehendedEvil
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
Temporal/dynamic phase within the affective sequence (source movement, absent/impending,
or present/possessed completion and resistance).
-/
inductive PassionPhase where
  | foundationalSource
  | absentOrImpending
  | possessedOrPresent
  | resistingPresentEvil
  deriving DecidableEq, Repr, BEq

/-- Maps each passion to the valence of the object apprehended by sense or imagination. -/
def PassionKind.valence : PassionKind → PassionTargetValence
  | .love => .apprehendedGood
  | .desire => .apprehendedGood
  | .hope => .apprehendedGood
  | .pleasure => .apprehendedGood
  | .joy => .apprehendedGood
  | .hatred => .apprehendedEvil
  | .aversion => .apprehendedEvil
  | .fear => .apprehendedEvil
  | .sadness => .apprehendedEvil
  | .anger => .apprehendedEvil

/-- Maps each passion to its sequential phase in `1765`. -/
def PassionKind.phase : PassionKind → PassionPhase
  | .love => .foundationalSource
  | .desire => .absentOrImpending
  | .hope => .absentOrImpending
  | .pleasure => .possessedOrPresent
  | .joy => .possessedOrPresent
  | .hatred => .absentOrImpending
  | .aversion => .absentOrImpending
  | .fear => .absentOrImpending
  | .sadness => .possessedOrPresent
  | .anger => .resistingPresentEvil

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
Mode by which the sensitive appetite grasps its object: sensed or imagined.
-/
inductive ApprehensionMode where
  | sensedAsGoodOrEvil
  | imaginedAsGoodOrEvil
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
Human interior faculties connected through the passions: sense life, heart-source,
sensitive appetite, rational intellect, and will.
-/
inductive InteriorFaculty where
  | senseLife
  | humanHeart
  | sensitiveAppetite
  | rationalMind
  | freeWill
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Manner in which a passion relates to reason and will.
Only `commandedByWill` and `unobstructedByWill` render a passion voluntary.
-/
inductive WillEngagement where
  | unengagedSensitive
  | commandedByWill
  | unobstructedByWill
  deriving DecidableEq, Repr, BEq

/-- True iff the will effectively participates either by command or by non-obstruction (`1767`). -/
def WillEngagement.isVoluntary (w : WillEngagement) : Bool :=
  match w with
  | .unengagedSensitive => false
  | .commandedByWill => true
  | .unobstructedByWill => true

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Moral status of a passion movement: strictly neutral when unengaged, morally good or evil
once voluntarily engaged with reason and will.
-/
inductive PassionMorality where
  | morallyGood
  | morallyEvil
  | morallyNeutral
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Qualitative level of affective intensity, separated from moral evaluation so strong feelings
never decide holiness or malice.
-/
inductive AffectiveIntensity where
  | gentle
  | moderate
  | intense
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Posture of the will toward sensory movements (`1768`): upright ordering toward beatitude
versus evil yielding that aggravates disorder.
-/
inductive WillPosture where
  | uprightOrdering
  | evilYielding
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
Habitual integration path of emotions: assumed into virtue or perverted by vice.
-/
inductive HabitualIntegration where
  | assumedIntoVirtue
  | pervertedByVice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
Moral quality of the underlying love motivating downstream passions (`1766`).
-/
inductive LoveQuality where
  | goodLove
  | evilLove
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
Determines passion moral species from the moral quality of the root love when engaged.
-/
def passionMoralityFromLove (lq : LoveQuality) : PassionMorality :=
  match lq with
  | .goodLove => .morallyGood
  | .evilLove => .morallyEvil

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Concrete record of a lived passion episode linking affective kind, apprehension mode,
emotional intensity, volitional engagement, contributing moral act, and underlying love.
-/
structure PassionEpisode where
  kind : PassionKind
  apprehension : ApprehensionMode
  intensity : AffectiveIntensity
  engagement : WillEngagement
  reasonEngaged : Bool
  contributesToAct : MoralAct
  rootLove : LoveQuality
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Evaluator assigning moral status to a `PassionEpisode`:
- Strictly `.morallyNeutral` whenever reason or will is not effectively engaged (`1767, 1773`).
- Once both reason and will engage, moral quality matches the objective morality of the act
  to which the passion contributes (`1768`), ignoring `intensity` completely.
-/
def evaluatePassionMorality (ep : PassionEpisode) : PassionMorality :=
  if !(ep.reasonEngaged && ep.engagement.isVoluntary) then
    .morallyNeutral
  else
    match ep.contributesToAct.evaluateObjective with
    | .morallyGood => .morallyGood
    | .morallyEvil => .morallyEvil
    | .nonDeliberate => .morallyNeutral

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Checks whether an engaged passion episode aligns consistently with the quality of its root love
(`1766`) and the objective species of the contributed act (`1768`).
-/
def PassionEpisode.loveConsistent (ep : PassionEpisode) : Bool :=
  if !(ep.reasonEngaged && ep.engagement.isVoluntary) then
    true
  else
    match ep.contributesToAct.evaluateObjective with
    | .morallyGood => ep.rootLove == .goodLove
    | .morallyEvil => ep.rootLove == .evilLove
    | .nonDeliberate => true

/--
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
Exemplar feelings from Christ's agony and passion mobilized by the Holy Spirit (`1769`).
-/
inductive ChristPassionFeeling where
  | sorrow
  | fear
  | sadness
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Distinct modes describing how emotions register good or evil: `1763` speaks of felt or
imagined apprehension, while summary `1771` speaks of affective intuition and suspicion.
-/
inductive AffectiveCognitionMode where
  | feltOrImagined
  | intuitsGoodSuspectsEvil
  deriving DecidableEq, Repr, BEq

/-! ### 3. Direct Body Doctrine Structure (`CCC 1762..1770`) -/

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
Direct textual formalization of `CCC 1762..1770`.
Intentionally keeps the three *In Brief* extension flags (`intuitsAndSuspectsEpistemic`,
`identifiesPrincipalSeven`, `perfectionViaHeartLabel`) as unconstrained Boolean fields
not asserted by the Body axioms `h1762..h1770`, preventing silent smuggling of summary
rephrasings into the Body doctrine.
-/
structure MoralityOfPassionsBody where
  -- Kernel integrations
  teleology : BeatitudeTeleology
  virtueFramework : VirtueHabit
  -- Paragraph-grounded concrete carriers / flags
  deliberateActsOrderToBeatitude : Bool
  passionsCanDisposeToBeatitude : Bool
  passionsCanContributeToBeatitude : Bool
  passionsBelongToChristianPatrimony : Bool
  sensitiveAppetiteInclinesToActOrRefrain : Bool
  apprehensionOfGoodOrEvil : ApprehensionMode → Bool
  intuitsAndSuspectsEpistemic : Bool
  naturalComponentOfPsyche : Bool
  passagewayBetweenSensesAndMind : Bool
  heartIsSourceOfPassions : Bool
  namedPassionPresent : PassionKind → Bool
  loveIsMostFundamental : Bool
  identifiesPrincipalSeven : Bool
  loveWillsGoodOfAnother : Bool
  allAffectionsFlowFromLove : Bool
  onlyGoodCanBeLoved : Bool
  passionsReflectLoveQuality : Bool
  neutralInThemselves : Bool
  qualifiedOnlyViaReasonAndWill : Bool
  voluntaryByCommandOrNonObstruction : Bool
  perfectionRequiresReasonGovernance : Bool
  intensityNotDecisiveForMorality : Bool
  reservoirOfImagesAndAffections : Bool
  goodWhenContributingToGoodAct : Bool
  evilWhenContributingToEvilAct : Bool
  uprightWillOrdersToBeatitude : Bool
  evilWillSuccumbsAndExacerbates : Bool
  canBeTakenIntoVirtues : Bool
  canBePervertedByVices : Bool
  spiritMobilizesWholeBeing : Bool
  exemplifiedInChristsAgony : ChristPassionFeeling → Bool
  consummatedInChristCharityBeatitude : Bool
  perfectionMovedByWillAndSensitiveAppetite : Bool
  perfectionViaHeartLabel : Bool
  -- Exemplar lived episodes grounding non-degeneracy
  neutralEpisode : PassionEpisode
  goodEpisode : PassionEpisode
  evilEpisode : PassionEpisode
  -- Direct textual constraints (`CCC 1762..1770`)
  h1762_beatitudeOrdering :
    deliberateActsOrderToBeatitude = true ∧
    passionsCanDisposeToBeatitude = true ∧
    passionsCanContributeToBeatitude = true
  h1763_patrimonyAndDefinition :
    passionsBelongToChristianPatrimony = true ∧
    sensitiveAppetiteInclinesToActOrRefrain = true ∧
    (∀ m : ApprehensionMode, apprehensionOfGoodOrEvil m = true)
  h1764_psychePassagewayAndHeart :
    naturalComponentOfPsyche = true ∧
    passagewayBetweenSensesAndMind = true ∧
    heartIsSourceOfPassions = true
  h1765_tenPassionsAndLovePrimacy :
    loveIsMostFundamental = true ∧
    (∀ p : PassionKind, namedPassionPresent p = true) ∧
    (PassionKind.love.phase = .foundationalSource) ∧
    (PassionKind.love.valence = .apprehendedGood)
  h1766_loveDefinitionAndMeasure :
    loveWillsGoodOfAnother = true ∧
    allAffectionsFlowFromLove = true ∧
    onlyGoodCanBeLoved = true ∧
    passionsReflectLoveQuality = true
  h1767_neutralityAndVoluntariness :
    neutralInThemselves = true ∧
    qualifiedOnlyViaReasonAndWill = true ∧
    voluntaryByCommandOrNonObstruction = true ∧
    perfectionRequiresReasonGovernance = true ∧
    evaluatePassionMorality neutralEpisode = .morallyNeutral ∧
    (neutralEpisode.reasonEngaged = false ∨ neutralEpisode.engagement = .unengagedSensitive)
  h1768_intensityVirtueVice :
    intensityNotDecisiveForMorality = true ∧
    reservoirOfImagesAndAffections = true ∧
    goodWhenContributingToGoodAct = true ∧
    evilWhenContributingToEvilAct = true ∧
    uprightWillOrdersToBeatitude = true ∧
    evilWillSuccumbsAndExacerbates = true ∧
    canBeTakenIntoVirtues = true ∧
    canBePervertedByVices = true ∧
    evaluatePassionMorality goodEpisode = .morallyGood ∧
    evaluatePassionMorality evilEpisode = .morallyEvil
  h1769_spiritAndChristPassion :
    spiritMobilizesWholeBeing = true ∧
    (∀ f : ChristPassionFeeling, exemplifiedInChristsAgony f = true) ∧
    consummatedInChristCharityBeatitude = true
  h1770_moralPerfectionHarmony :
    perfectionMovedByWillAndSensitiveAppetite = true

/-! ### 4. Core Deontic & Moral-Psychology Theorems (`CCC 1762..1770`) -/

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Cardinalities separating the ten Body passions (`1765`) from the seven principal entries (`1772`).
-/
theorem passion_counts_ten_vs_principal_seven :
    allTenPassions.length = 10 ∧
    principalSevenList.length = 7 ∧
    allTenPassions.countP PassionKind.isPrincipalSeven = 7 ∧
    principalSevenList.all PassionKind.isPrincipalSeven = true ∧
    PassionKind.hope.isPrincipalSeven = false ∧
    PassionKind.pleasure.isPrincipalSeven = false ∧
    PassionKind.aversion.isPrincipalSeven = false := by
  decide

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
Love is uniquely positioned as the foundational source movement toward good.
-/
theorem love_uniquely_foundational (p : PassionKind) :
    p.phase = .foundationalSource ↔ p = .love := by
  cases p <;> decide

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Voluntariness criterion (`1767`): a passion is voluntary iff it is either commanded by
the will or left unobstructed by the will.
-/
theorem engagement_voluntary_iff (w : WillEngagement) :
    w.isVoluntary = true ↔ w = .commandedByWill ∨ w = .unobstructedByWill := by
  cases w <;> simp [WillEngagement.isVoluntary]

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Moral neutrality theorem (`1767, 1773`): without effective engagement of both reason
and will, every passion evaluates strictly to `.morallyNeutral`.
-/
theorem passion_neutral_without_reason_or_will (ep : PassionEpisode)
    (hun : ep.reasonEngaged = false ∨ ep.engagement = .unengagedSensitive) :
    evaluatePassionMorality ep = .morallyNeutral := by
  unfold evaluatePassionMorality
  rcases hun with h | h
  · simp [h]
  · simp [h, WillEngagement.isVoluntary]

/--
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Moral qualification converse: a passion evaluates as morally good or evil only when
both reason and will are effectively engaged in a deliberate act.
-/
theorem passion_qualified_requires_reason_will_and_deliberation (ep : PassionEpisode)
    (hqual : evaluatePassionMorality ep = .morallyGood ∨
             evaluatePassionMorality ep = .morallyEvil) :
    ep.reasonEngaged = true ∧
    ep.engagement.isVoluntary = true ∧
    ep.contributesToAct.isDeliberate = true := by
  unfold evaluatePassionMorality at hqual
  cases hre : ep.reasonEngaged with
  | false => simp [hre] at hqual
  | true =>
    cases hw : ep.engagement.isVoluntary with
    | false => simp [hre, hw] at hqual
    | true =>
      cases hdel : ep.contributesToAct.isDeliberate with
      | false =>
        simp [hre, hw, MoralAct.evaluateObjective, hdel] at hqual
      | true =>
        exact ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Contribution to a morally good deliberate act renders an engaged passion morally good.
-/
theorem engaged_passion_in_good_act_is_good (ep : PassionEpisode)
    (hre : ep.reasonEngaged = true)
    (hw : ep.engagement.isVoluntary = true)
    (hgood : ep.contributesToAct.evaluateObjective = .morallyGood) :
    evaluatePassionMorality ep = .morallyGood := by
  simp [evaluatePassionMorality, hre, hw, hgood]

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Anti-proportionalism link to `Kernel.Deontic`: an engaged passion contributing to a deliberate
act whose chosen object is intrinsically disordered evaluates as `.morallyEvil` regardless
of positive intentions, favorable consequences, or affective valence.
-/
theorem engaged_passion_in_intrinsic_evil_is_evil (ep : PassionEpisode)
    (hre : ep.reasonEngaged = true)
    (hw : ep.engagement.isVoluntary = true)
    (hdel : ep.contributesToAct.isDeliberate = true)
    (hdis : ep.contributesToAct.object.isIntrinsicallyDisordered = true) :
    evaluatePassionMorality ep = .morallyEvil := by
  have hev : ep.contributesToAct.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good ep.contributesToAct hdel hdis
  simp [evaluatePassionMorality, hre, hw, hev]

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Affective intensity invariance (`1768`): altering only emotional intensity (gentle, moderate,
intense) never changes the moral species of a passion episode.
-/
theorem passion_intensity_invariance (ep : PassionEpisode) (i : AffectiveIntensity) :
    evaluatePassionMorality { ep with intensity := i } = evaluatePassionMorality ep := by
  rfl

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Apprehension-mode invariance: once engaged, whether the passion was triggered via sense or
imagination does not override the objective morality of the contributed act.
-/
theorem passion_apprehension_invariance (ep : PassionEpisode) (m : ApprehensionMode) :
    evaluatePassionMorality { ep with apprehension := m } = evaluatePassionMorality ep := by
  rfl

/--
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Root-love agreement theorem (`1766`): when an engaged passion episode is love-consistent
with a deliberate act, its evaluated moral status matches `passionMoralityFromLove`.
-/
theorem passion_morality_matches_root_love (ep : PassionEpisode)
    (hre : ep.reasonEngaged = true)
    (hw : ep.engagement.isVoluntary = true)
    (hdel : ep.contributesToAct.isDeliberate = true)
    (hcons : ep.loveConsistent = true) :
    evaluatePassionMorality ep = passionMoralityFromLove ep.rootLove := by
  unfold evaluatePassionMorality
  simp only [hre, hw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  unfold PassionEpisode.loveConsistent at hcons
  simp only [hre, hw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false] at hcons
  rcases deliberate_act_bivalent ep.contributesToAct hdel with hgood | hevil
  · simp [hgood] at hcons ⊢
    cases hrl : ep.rootLove <;> simp [hrl, passionMoralityFromLove] at hcons ⊢
    all_goals cases hcons
  · simp [hevil] at hcons ⊢
    cases hrl : ep.rootLove <;> simp [hrl, passionMoralityFromLove] at hcons ⊢
    all_goals cases hcons

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
Opposite moral dispositions: an upright will and an evil will are strictly distinct, and
virtue-assumption vs. vice-perversion remain strictly disjoint.
-/
theorem upright_vs_evil_and_virtue_vs_vice_distinct :
    WillPosture.uprightOrdering ≠ WillPosture.evilYielding ∧
    HabitualIntegration.assumedIntoVirtue ≠ HabitualIntegration.pervertedByVice := by
  exact ⟨by decide, by decide⟩

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
Strong-intensity passions can be either morally good or morally evil in the Body witness
framework (given episodes of identical intensity or arbitrary intensity swap), directly
refuting sentimentalist claims that intensity guarantees virtue or malice.
-/
theorem body_refutes_intensity_decisiveness (d : MoralityOfPassionsBody) :
    evaluatePassionMorality { d.goodEpisode with intensity := .intense } = .morallyGood ∧
    evaluatePassionMorality { d.evilEpisode with intensity := .intense } = .morallyEvil ∧
    evaluatePassionMorality { d.neutralEpisode with intensity := .intense } = .morallyNeutral := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [passion_intensity_invariance] using d.h1768_intensityVirtueVice.2.2.2.2.2.2.2.2.1
  · simpa [passion_intensity_invariance] using d.h1768_intensityVirtueVice.2.2.2.2.2.2.2.2.2
  · simpa [passion_intensity_invariance] using d.h1767_neutralityAndVoluntariness.2.2.2.2.1

/--
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
Integration with `Kernel.MoralLawExt.BeatitudeTeleology`: finite created goods cannot exhaust
human longing; passions consummated in Christ are oriented toward charity and divine beatitude.
-/
theorem passions_beatitude_not_reduced_to_finite_good (d : MoralityOfPassionsBody) :
    d.consummatedInChristCharityBeatitude = true ∧
    ¬ d.teleology.satisfiesInfiniteDesire d.teleology.createdGoodEnd ∧
    d.teleology.godUltimateEnd ≠ d.teleology.createdGoodEnd :=
  ⟨d.h1769_spiritAndChristPassion.2.2,
   beatitude_blocks_secular_reduction d.teleology,
   d.teleology.distinctEnds⟩

/-! ### 5. *In Brief* Block `B50` (`CCC 1771..1775`) Specifications & Explicit Bridges -/

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Core subset of `1771` directly supported by `1763`: passions are feelings/affections
connected to grasping good or evil.
-/
structure InBrief1771_Core (d : MoralityOfPassionsBody) : Prop where
  passionsAreFeelingsOfSensitiveAppetite : d.sensitiveAppetiteInclinesToActOrRefrain = true
  graspsGoodOrEvilBySenseOrImagination : ∀ m : ApprehensionMode, d.apprehensionOfGoodOrEvil m = true

/--
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Full proposition of summary `1771`, including the epistemic wording that through emotions
the person intuits good and suspects evil.
-/
structure InBrief1771_Full (d : MoralityOfPassionsBody) : Prop extends InBrief1771_Core d where
  intuitsGoodAndSuspectsEvil : d.intuitsAndSuspectsEpistemic = true

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Explicit bridge hypothesis upgrading felt/imagined apprehension (`1763`) into the epistemic
intuition/suspicion phrasing of `1771`.
-/
def ApprehensionToIntuitionBridge (d : MoralityOfPassionsBody) : Prop :=
  (∀ m : ApprehensionMode, d.apprehensionOfGoodOrEvil m = true) →
    d.intuitsAndSuspectsEpistemic = true

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Core subset of `1772` directly supported by `1765`: every entry of the seven-item list
appears among the passions named in `1765`.
-/
structure InBrief1772_Core (d : MoralityOfPassionsBody) : Prop where
  allSevenNamedInBody : ∀ p ∈ principalSevenList, d.namedPassionPresent p = true
  loveIsFoundational : d.loveIsMostFundamental = true

/--
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Full proposition of summary `1772`, elevating that exact seven-element subset as the
designated principal passions.
-/
structure InBrief1772_Full (d : MoralityOfPassionsBody) : Prop extends InBrief1772_Core d where
  designatedAsPrincipalSeven : d.identifiesPrincipalSeven = true

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Explicit bridge hypothesis selecting the classical seven-passion synopsis from the ten
movements listed in `1765`.
-/
def PrincipalSevenSelectionBridge (d : MoralityOfPassionsBody) : Prop :=
  (∀ p : PassionKind, d.namedPassionPresent p = true) →
    d.loveIsMostFundamental = true →
    d.identifiesPrincipalSeven = true

/--
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Full proposition of summary `1773`: neutral as sensitive-appetite movements; morally good
or evil insofar as they engage reason and will.
-/
structure InBrief1773 (d : MoralityOfPassionsBody) : Prop where
  sensitiveAppetiteMovement : d.sensitiveAppetiteInclinesToActOrRefrain = true
  neutralInThemselves : d.neutralInThemselves = true
  qualifiedViaReasonAndWill : d.qualifiedOnlyViaReasonAndWill = true
  neutralWitnessConfirmed : evaluatePassionMorality d.neutralEpisode = .morallyNeutral
  goodAndEvilWitnessConfirmed :
    evaluatePassionMorality d.goodEpisode = .morallyGood ∧
    evaluatePassionMorality d.evilEpisode = .morallyEvil

/--
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
Full proposition of summary `1774`: feelings can be integrated into virtues or perverted by vices.
-/
structure InBrief1774 (d : MoralityOfPassionsBody) : Prop where
  takenIntoVirtues : d.canBeTakenIntoVirtues = true
  pervertedByVices : d.canBePervertedByVices = true

/--
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Core subset of `1775` directly supported by `1770` and `1764`: perfection involves both
will and sensitive appetite, while the heart is the source of passions.
-/
structure InBrief1775_Core (d : MoralityOfPassionsBody) : Prop where
  movedByWillAndSensitiveAppetite : d.perfectionMovedByWillAndSensitiveAppetite = true
  heartIsPassionSource : d.heartIsSourceOfPassions = true

/--
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Full proposition of summary `1775`: moral perfection moves the person to the good not
only by the will but also by the heart.
-/
structure InBrief1775_Full (d : MoralityOfPassionsBody) : Prop extends InBrief1775_Core d where
  perfectionIncludesHeart : d.perfectionViaHeartLabel = true

/--
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Explicit bridge hypothesis identifying the sensitive appetite of `1770` with the heart
source of `1764` to yield the summary formula in `1775`.
-/
def SensitiveAppetiteHeartBridge (d : MoralityOfPassionsBody) : Prop :=
  d.perfectionMovedByWillAndSensitiveAppetite = true →
    d.heartIsSourceOfPassions = true →
    d.perfectionViaHeartLabel = true

/-! ### 6. *In Brief* Entailment Theorems (Direct vs. Bridged) -/

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Direct entailment of `InBrief1771_Core` from `1763`.
-/
theorem body_directly_entails_inBrief1771_core (d : MoralityOfPassionsBody) :
    InBrief1771_Core d :=
  { passionsAreFeelingsOfSensitiveAppetite := d.h1763_patrimonyAndDefinition.2.1
    graspsGoodOrEvilBySenseOrImagination := d.h1763_patrimonyAndDefinition.2.2 }

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
Full `1771` follows from `1763` with explicit `ApprehensionToIntuitionBridge`.
-/
theorem body_entails_inBrief1771_with_bridge (d : MoralityOfPassionsBody)
    (hbridge : ApprehensionToIntuitionBridge d) :
    InBrief1771_Full d :=
  { toInBrief1771_Core := body_directly_entails_inBrief1771_core d
    intuitsGoodAndSuspectsEvil := hbridge d.h1763_patrimonyAndDefinition.2.2 }

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Direct entailment of `InBrief1772_Core` from `1765`.
-/
theorem body_directly_entails_inBrief1772_core (d : MoralityOfPassionsBody) :
    InBrief1772_Core d :=
  { allSevenNamedInBody := fun p _ => d.h1765_tenPassionsAndLovePrimacy.2.1 p
    loveIsFoundational := d.h1765_tenPassionsAndLovePrimacy.1 }

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
Full `1772` follows from `1765` with explicit `PrincipalSevenSelectionBridge`.
-/
theorem body_entails_inBrief1772_with_bridge (d : MoralityOfPassionsBody)
    (hbridge : PrincipalSevenSelectionBridge d) :
    InBrief1772_Full d :=
  { toInBrief1772_Core := body_directly_entails_inBrief1772_core d
    designatedAsPrincipalSeven :=
      hbridge d.h1765_tenPassionsAndLovePrimacy.2.1 d.h1765_tenPassionsAndLovePrimacy.1 }

/--
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
Direct entailment of `InBrief1773` with zero additional bridge hypotheses.
-/
theorem body_directly_entails_inBrief1773 (d : MoralityOfPassionsBody) :
    InBrief1773 d :=
  { sensitiveAppetiteMovement := d.h1763_patrimonyAndDefinition.2.1
    neutralInThemselves := d.h1767_neutralityAndVoluntariness.1
    qualifiedViaReasonAndWill := d.h1767_neutralityAndVoluntariness.2.1
    neutralWitnessConfirmed := d.h1767_neutralityAndVoluntariness.2.2.2.2.1
    goodAndEvilWitnessConfirmed :=
      ⟨d.h1768_intensityVirtueVice.2.2.2.2.2.2.2.2.1,
       d.h1768_intensityVirtueVice.2.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
Direct entailment of `InBrief1774` with zero additional bridge hypotheses.
-/
theorem body_directly_entails_inBrief1774 (d : MoralityOfPassionsBody) :
    InBrief1774 d :=
  { takenIntoVirtues := d.h1768_intensityVirtueVice.2.2.2.2.2.2.1
    pervertedByVices := d.h1768_intensityVirtueVice.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Direct entailment of `InBrief1775_Core` from `1764` and `1770`.
-/
theorem body_directly_entails_inBrief1775_core (d : MoralityOfPassionsBody) :
    InBrief1775_Core d :=
  { movedByWillAndSensitiveAppetite := d.h1770_moralPerfectionHarmony
    heartIsPassionSource := d.h1764_psychePassagewayAndHeart.2.2 }

/--
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Full `1775` follows from `1764` and `1770` with explicit `SensitiveAppetiteHeartBridge`.
-/
theorem body_entails_inBrief1775_with_bridge (d : MoralityOfPassionsBody)
    (hbridge : SensitiveAppetiteHeartBridge d) :
    InBrief1775_Full d :=
  { toInBrief1775_Core := body_directly_entails_inBrief1775_core d
    perfectionIncludesHeart :=
      hbridge d.h1770_moralPerfectionHarmony d.h1764_psychePassagewayAndHeart.2.2 }

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Combined `B50` entailment theorem over all three explicit bridge premises.
-/
theorem body_entails_all_b50_with_bridges (d : MoralityOfPassionsBody)
    (hb1771 : ApprehensionToIntuitionBridge d)
    (hb1772 : PrincipalSevenSelectionBridge d)
    (hb1775 : SensitiveAppetiteHeartBridge d) :
    InBrief1771_Full d ∧
    InBrief1772_Full d ∧
    InBrief1773 d ∧
    InBrief1774 d ∧
    InBrief1775_Full d :=
  ⟨body_entails_inBrief1771_with_bridge d hb1771,
   body_entails_inBrief1772_with_bridge d hb1772,
   body_directly_entails_inBrief1773 d,
   body_directly_entails_inBrief1774 d,
   body_entails_inBrief1775_with_bridge d hb1775⟩

/-! ### 7. Constructive Unsmoothed Witness & Independence Proofs -/

private def sampleCreator : CreatorDomain :=
  { label := "TriuneGod"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def sampleTeleology : BeatitudeTeleology :=
  { creator := sampleCreator
    ultimateEndKind := .beatificVisionGod
    End := BeatitudeEndKind
    godUltimateEnd := .beatificVisionGod
    createdGoodEnd := .finiteCreatedGood
    distinctEnds := by intro h; cases h
    satisfiesInfiniteDesire := fun e => e = .beatificVisionGod
    godAloneSatisfies := fun _ => Iff.rfl
    orderedToCharity := true
    transcendsEarthlyProsperity := true
    giftOfGraceNotSelfAchieved := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def sampleVirtueHabit : VirtueHabit :=
  { Virtue := SampleVirtueKind
    cardinalExemplar := .prudence
    theologicalExemplar := .charity
    distinctVirtueOrders := by intro h; cases h
    originOf := fun
      | .prudence => .acquiredByHumanEffort
      | .charity => .infusedByGod
    originCardinal := rfl
    originTheological := rfl
    isFirmHabitualDisposition := true
    prudenceGovernsOtherCardinals := true
    charityIsFormOfVirtues := true
    rootedInSupernaturalLife := sampleSupernaturalLife }

private def sampleGoodAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object :=
      { objectLabel := "compassionateAid"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "relieveSufferingInCharity"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def sampleEvilAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "unjustVengeance"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "inflictHarm"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Neutral unengaged fear arising before deliberate rational engagement. -/
def witnessNeutralEpisode : PassionEpisode :=
  { kind := .fear
    apprehension := .sensedAsGoodOrEvil
    intensity := .intense
    engagement := .unengagedSensitive
    reasonEngaged := false
    contributesToAct := sampleGoodAct
    rootLove := .goodLove }

/-- Engaged compassion ordered by an upright will toward charitable aid. -/
def witnessGoodEpisode : PassionEpisode :=
  { kind := .love
    apprehension := .sensedAsGoodOrEvil
    intensity := .intense
    engagement := .commandedByWill
    reasonEngaged := true
    contributesToAct := sampleGoodAct
    rootLove := .goodLove }

/-- Engaged anger yielded to by an evil will in service of unjust vengeance. -/
def witnessEvilEpisode : PassionEpisode :=
  { kind := .anger
    apprehension := .imaginedAsGoodOrEvil
    intensity := .intense
    engagement := .unobstructedByWill
    reasonEngaged := true
    contributesToAct := sampleEvilAct
    rootLove := .evilLove }

/--
@provenance ccc_id=1762 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1763 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1764 span=0..235 register=R3_DEONTIC
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1766 span=0..227 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1769 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1770 span=0..200 register=R3_DEONTIC
Strict, unsmoothed Body witness satisfying every literal constraint of `1762..1770` while
leaving the three summary-bridge flags (`intuitsAndSuspectsEpistemic`,
`identifiesPrincipalSeven`, `perfectionViaHeartLabel`) set to `false` to prove formally
that those summary formulations are NOT smuggled into the Body structure.
-/
def canonicalPassionsWitness : MoralityOfPassionsBody :=
  { teleology := sampleTeleology
    virtueFramework := sampleVirtueHabit
    deliberateActsOrderToBeatitude := true
    passionsCanDisposeToBeatitude := true
    passionsCanContributeToBeatitude := true
    passionsBelongToChristianPatrimony := true
    sensitiveAppetiteInclinesToActOrRefrain := true
    apprehensionOfGoodOrEvil := fun _ => true
    intuitsAndSuspectsEpistemic := false
    naturalComponentOfPsyche := true
    passagewayBetweenSensesAndMind := true
    heartIsSourceOfPassions := true
    namedPassionPresent := fun _ => true
    loveIsMostFundamental := true
    identifiesPrincipalSeven := false
    loveWillsGoodOfAnother := true
    allAffectionsFlowFromLove := true
    onlyGoodCanBeLoved := true
    passionsReflectLoveQuality := true
    neutralInThemselves := true
    qualifiedOnlyViaReasonAndWill := true
    voluntaryByCommandOrNonObstruction := true
    perfectionRequiresReasonGovernance := true
    intensityNotDecisiveForMorality := true
    reservoirOfImagesAndAffections := true
    goodWhenContributingToGoodAct := true
    evilWhenContributingToEvilAct := true
    uprightWillOrdersToBeatitude := true
    evilWillSuccumbsAndExacerbates := true
    canBeTakenIntoVirtues := true
    canBePervertedByVices := true
    spiritMobilizesWholeBeing := true
    exemplifiedInChristsAgony := fun _ => true
    consummatedInChristCharityBeatitude := true
    perfectionMovedByWillAndSensitiveAppetite := true
    perfectionViaHeartLabel := false
    neutralEpisode := witnessNeutralEpisode
    goodEpisode := witnessGoodEpisode
    evilEpisode := witnessEvilEpisode
    h1762_beatitudeOrdering := ⟨rfl, rfl, rfl⟩
    h1763_patrimonyAndDefinition := ⟨rfl, rfl, fun _ => rfl⟩
    h1764_psychePassagewayAndHeart := ⟨rfl, rfl, rfl⟩
    h1765_tenPassionsAndLovePrimacy := ⟨rfl, fun _ => rfl, rfl, rfl⟩
    h1766_loveDefinitionAndMeasure := ⟨rfl, rfl, rfl, rfl⟩
    h1767_neutralityAndVoluntariness := ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    h1768_intensityVirtueVice := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    h1769_spiritAndChristPassion := ⟨rfl, fun _ => rfl, rfl⟩
    h1770_moralPerfectionHarmony := rfl }

/--
@provenance ccc_id=1765 span=0..417 register=R3_DEONTIC
@provenance ccc_id=1767 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1768 span=0..523 register=R3_DEONTIC
@provenance ccc_id=1771 span=0..117 register=R3_DEONTIC
@provenance ccc_id=1772 span=0..85 register=R3_DEONTIC
@provenance ccc_id=1773 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1774 span=0..79 register=R3_DEONTIC
@provenance ccc_id=1775 span=0..120 register=R3_DEONTIC
Non-degeneracy and anti-smoothing verification on `canonicalPassionsWitness`:
1. Carrier domains strictly separate distinct kinds, engagements, moral statuses, and ends.
2. Three episodes of identical `.intense` intensity realize `.morallyNeutral`, `.morallyGood`,
   and `.morallyEvil` simultaneously, confirming non-triviality and intensity invariance.
3. All direct summary entailments (`1771_Core`, `1772_Core`, `1773`, `1774`, `1775_Core`) hold.
4. All three bridged summary extensions (`1771_Full`, `1772_Full`, `1775_Full`) are provably
   FALSE on the unsmoothed Body witness without their explicit bridge hypotheses.
-/
theorem canonicalPassionsWitness_nontrivial_and_unsmoothed :
    PassionKind.love ≠ PassionKind.hatred ∧
    PassionKind.desire ≠ PassionKind.fear ∧
    PassionKind.joy ≠ PassionKind.sadness ∧
    WillEngagement.unengagedSensitive ≠ WillEngagement.commandedByWill ∧
    WillEngagement.commandedByWill ≠ WillEngagement.unobstructedByWill ∧
    PassionMorality.morallyGood ≠ PassionMorality.morallyEvil ∧
    PassionMorality.morallyGood ≠ PassionMorality.morallyNeutral ∧
    canonicalPassionsWitness.teleology.godUltimateEnd ≠
      canonicalPassionsWitness.teleology.createdGoodEnd ∧
    canonicalPassionsWitness.virtueFramework.cardinalExemplar ≠
      canonicalPassionsWitness.virtueFramework.theologicalExemplar ∧
    (evaluatePassionMorality witnessNeutralEpisode = .morallyNeutral ∧
     evaluatePassionMorality witnessGoodEpisode = .morallyGood ∧
     evaluatePassionMorality witnessEvilEpisode = .morallyEvil) ∧
    (witnessNeutralEpisode.intensity = witnessGoodEpisode.intensity ∧
     witnessGoodEpisode.intensity = witnessEvilEpisode.intensity) ∧
    (InBrief1771_Core canonicalPassionsWitness ∧
     InBrief1772_Core canonicalPassionsWitness ∧
     InBrief1773 canonicalPassionsWitness ∧
     InBrief1774 canonicalPassionsWitness ∧
     InBrief1775_Core canonicalPassionsWitness) ∧
    (¬ InBrief1771_Full canonicalPassionsWitness ∧
     ¬ InBrief1772_Full canonicalPassionsWitness ∧
     ¬ InBrief1775_Full canonicalPassionsWitness) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    sampleTeleology.distinctEnds, sampleVirtueHabit.distinctVirtueOrders,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨body_directly_entails_inBrief1771_core canonicalPassionsWitness,
     body_directly_entails_inBrief1772_core canonicalPassionsWitness,
     body_directly_entails_inBrief1773 canonicalPassionsWitness,
     body_directly_entails_inBrief1774 canonicalPassionsWitness,
     body_directly_entails_inBrief1775_core canonicalPassionsWitness⟩,
    ⟨?_, ?_, ?_⟩⟩
  · intro h
    exact Bool.false_ne_true h.intuitsGoodAndSuspectsEvil
  · intro h
    exact Bool.false_ne_true h.designatedAsPrincipalSeven
  · intro h
    exact Bool.false_ne_true h.perfectionIncludesHeart

end FormalCCC.BlindA.Pillar3.MoralityOfPassions
