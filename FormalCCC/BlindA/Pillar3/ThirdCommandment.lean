import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster `P3_19_ThirdCommandment`:
- Body command & creation grounding (`R3_DEONTIC` / `R1_ONTOLOGY`): `CCC 2168..2169`
- Body covenant/liberation proclamation (`R4_PASTORAL` anchors): `CCC 2170..2171`
- Body moral, Christological, liturgical & social doctrine: `CCC 2172..2188`
- *In Brief* block `B63` summary propositions: `CCC 2189..2195`

Epistemically isolated Track A module grounded strictly in `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`. Bridge assumptions separating literal Body phrasing from summary
wording in `B63` (for example, elevating the ceremonial-replacement statement without losing
moral-precept continuity, treating commercial business affairs as hindering labor, or moving
from enabling rest to guaranteed allowance of rest) are exposed as explicit proposition
parameters rather than silently embedded into the Body record.
-/

namespace FormalCCC.BlindA.Pillar3.ThirdCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural & Pastoral Anchoring (`CCC 2170..2171`, Block `B63`) -/

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Structural paragraph node for `CCC 2170` projected directly from `FormalCCC.Structure.p3Chunk09`.
-/
def node2170 : ParagraphNode := p3Chunk09[29]'(by decide)

/--
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Structural paragraph node for `CCC 2171` projected directly from `FormalCCC.Structure.p3Chunk09`.
-/
def node2171 : ParagraphNode := p3Chunk09[30]'(by decide)

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 2170` (memorial of Israel's liberation from
Egyptian servitude linked to weekly sacred rest) to its verified corpus metadata.
-/
def pastoralAnchor2170 : PastoralAnchor :=
  { node := node2170
    span := { cccId := 2170, spanStart := 0, spanEnd := 315, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2170` referencing its `SCRIPTURE` footnote record
without reducing biblical proclamation to a trivial proposition.
-/
def scriptureAnchor2170 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2170
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Typological prefiguration anchor linking the Exodus deliverance memorial (`CCC 2170`)
to its New Covenant Paschal fulfillment in Sunday worship (`CCC 2174..2175`).
-/
def exodusPrefiguration2170 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor2170
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [2174, 2175]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 2171` (the weekly day entrusted to Israel as a
lasting covenant sign honoring God's creative and saving work) to its verified metadata.
-/
def pastoralAnchor2171 : PastoralAnchor :=
  { node := node2171
    span := { cccId := 2171, spanStart := 0, spanEnd := 219, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2171` referencing its verified `SCRIPTURE` footnote record.
-/
def scriptureAnchor2171 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2171
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Verified structural properties for both `R4_PASTORAL` nodes (`2170`, `2171`) and
*In Brief* block `B63` (`2189..2195` summarizing `2168..2188`).
-/
theorem pastoral_anchors_and_inBrief_block_verified :
    pastoralAnchor2170.node.cccId = 2170 ∧
    pastoralAnchor2171.node.cccId = 2171 ∧
    pastoralAnchor2170.node.cccId ≠ pastoralAnchor2171.node.cccId ∧
    pastoralAnchor2170.span.spanEnd = 315 ∧
    pastoralAnchor2171.span.spanEnd = 219 ∧
    pastoralAnchor2170.node.primaryRegister = .R4_PASTORAL ∧
    pastoralAnchor2171.node.primaryRegister = .R4_PASTORAL ∧
    exodusPrefiguration2170.fulfillmentCccIds = [2174, 2175] ∧
    blockValid inBriefBlock_63 = true ∧
    inBriefBlock_63.inBriefIds = [2189, 2190, 2191, 2192, 2193, 2194, 2195] ∧
    inBriefBlock_63.bodyIds =
      [2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178,
       2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2187, 2188] := by
  exact ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, inBriefBlock_63_valid, rfl, rfl⟩

/-! ### 2. Taxonomies for Sacred Days, Precepts, Obligation & Rest -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
Distinction between the seventh-day Sabbath, Sunday as the Lord's Day, and other holy days
of obligation.
-/
inductive SacredDayKind where
  | seventhDaySabbath
  | sundayLordsDay
  | otherHolyDayOfObligation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
Typological numbering roles distinguishing first creation, seventh-day divine rest, and the
eighth day symbolizing new creation in Christ's Resurrection.
-/
inductive DayCreationRole where
  | firstDayFirstCreation
  | seventhDayCreationRest
  | eighthDayNewCreation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
Distinction between the ceremonial form of the Old Covenant observance (replaced for
Christians by Sunday) and the underlying moral command of public divine worship (fulfilled
in Sunday celebration).
-/
inductive CommandmentAspect where
  | ceremonialForm
  | moralWorshipDuty
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
The eleven universal days of obligation enumerated in `CCC 2177`: Sunday as foremost plus
the ten annual solemnities.
-/
inductive UniversalHolyDay where
  | sundayForemost
  | nativityOfChrist
  | epiphany
  | ascension
  | corpusChristi
  | maryMotherOfGod
  | immaculateConception
  | assumption
  | saintJoseph
  | saintsPeterAndPaul
  | allSaints
  deriving DecidableEq, Repr, BEq

/-- Canonical ordered list of all eleven universal days of obligation (`CCC 2177`). -/
def allUniversalHolyDays : List UniversalHolyDay :=
  [ .sundayForemost, .nativityOfChrist, .epiphany, .ascension, .corpusChristi,
    .maryMotherOfGod, .immaculateConception, .assumption, .saintJoseph,
    .saintsPeterAndPaul, .allSaints ]

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Timing of liturgical attendance relative to the holy day of obligation.
-/
inductive MassTimingOption where
  | holyDayItself
  | precedingEveningVigil
  | otherDayOutsideWindow
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Liturgical rite context distinguishing celebration in a Catholic rite from non-Catholic rites.
-/
inductive RiteContext where
  | catholicRite
  | nonCatholicRite
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
Outcomes classifying compliance, legitimate excusal, pastoral dispensation, impossibility
routing to Word/prayer alternatives, or grave sin by deliberate neglect.
-/
inductive MassObligationOutcome where
  | preceptFulfilled
  | legitimatelyExcused
  | pastorallyDispensed
  | impossibleUseAlternative
  | graveSinDeliberateNeglect
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
Categories of serious reasons vs. non-excusing convenience regarding Mass and rest duties.
-/
inductive ExcuseCategory where
  | illness
  | careOfInfants
  | familyNeed
  | importantSocialService
  | lackOfSacredMinister
  | otherGraveCause
  | mereConvenience
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
Recommended devotional and liturgical alternatives when celebrating the Eucharist is
impossible because no sacred minister is available or another grave cause intervenes.
-/
inductive ImpossibilityAlternative where
  | liturgyOfTheWordPerBishop
  | personalPrayer
  | familyPrayer
  | groupOfFamiliesPrayer
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2172 span=0..327 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Classification of activities on Sundays and holy days distinguishing forbidden hindrances,
commercial affairs, unnecessary impositions, leisure abuses, mercy, and necessary charity.
-/
inductive SundayActivityKind where
  | laborHinderingWorshipOrRest
  | businessConcernHinderingCore
  | unnecessaryDemandOnOthers
  | leisureExcessOrViolence
  | workOfMercy
  | justWorkFromCharityNecessity
  | wholesomeRestAndLeisure
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Four dimensions of human life cultivated through adequate Sunday rest and leisure.
-/
inductive LifeCultivationDimension where
  | familial
  | cultural
  | social
  | religious
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2186 span=0..586 register=R3_DEONTIC
Traditional forms of Christian Sunday sanctification beyond the Eucharist itself.
-/
inductive SundaySanctificationPractice where
  | goodWorksAndMercy
  | humbleServiceOfSickInfirmElderly
  | careForFamilyAndRelatives
  | reflectionSilenceAndMeditation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
Parties carrying distinct duties to protect Sunday rest and divine worship in society.
-/
inductive SocialDutyAgent where
  | individualChristian
  | publicAuthority
  | employer
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
Christ's authoritative interpretation of Sabbath observance oriented to human welfare,
compassionate mercy, and reverence for God.
-/
inductive SabbathActOrientation where
  | doingGoodAndSavingLife
  | showingMercyAndHonoringGod
  | doingHarmOrDestroyingLife
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2179 span=0..859 register=R2_SACRAMENTAL
Core dimensions defining the ordinary liturgical mission of a parish community.
-/
inductive ParishFunction where
  | gatherForSundayEucharist
  | teachSavingDoctrine
  | practiceCharityAndBrotherlyLove
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2182 span=0..355 register=R2_SACRAMENTAL
Ecclesial witness dimensions manifested by communal participation in the Sunday Eucharist.
-/
inductive CommunalWitnessDimension where
  | belongingAndFidelityToChristAndChurch
  | communionInFaithAndCharity
  | testimonyToDivineHolinessAndHope
  | mutualStrengtheningInHolySpirit
  deriving DecidableEq, Repr, BEq

/-! ### 3. Executable Rules & State Machines (`CCC 2173, 2175..2185`) -/

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
For Christians, Sunday replaces the Old Covenant Sabbath in its ceremonial form while
fulfilling (never abrogating) its moral duty of outward, visible, public, regular worship.
-/
def aspectStatusOnSunday : CommandmentAspect → Bool × Bool
  | .ceremonialForm => (true, false)   -- (replacedBySunday, retainsOldCeremonialForce)
  | .moralWorshipDuty => (false, true) -- (replacedBySunday, fulfilledAndStillBinding)

/--
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
Christ's authoritative criterion: deeds of good, life-saving, mercy, and divine honor
are lawful and proper on the sacred day; harmful deeds are rejected.
-/
def jesusApprovesOnSacredDay : SabbathActOrientation → Bool
  | .doingGoodAndSavingLife => true
  | .showingMercyAndHonoringGod => true
  | .doingHarmOrDestroyingLife => false

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Satisfaction rule for the ecclesial Mass-attendance precept: participation at a Catholic
liturgy celebrated on the feast day itself or during its prior evening vigil.
-/
def satisfiesMassPrecept (d : SacredDayKind) (t : MassTimingOption) (r : RiteContext) : Bool :=
  match d, t, r with
  | .sundayLordsDay, .holyDayItself, .catholicRite => true
  | .sundayLordsDay, .precedingEveningVigil, .catholicRite => true
  | .otherHolyDayOfObligation, .holyDayItself, .catholicRite => true
  | .otherHolyDayOfObligation, .precedingEveningVigil, .catholicRite => true
  | _, _, _ => false

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Predicate classifying serious reasons that excuse from the Sunday Mass obligation.
-/
def excusesMassObligation : ExcuseCategory → Bool
  | .illness => true
  | .careOfInfants => true
  | .lackOfSacredMinister => true
  | .otherGraveCause => true
  | _ => false

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
Predicate classifying serious social or familial needs that excuse from Sunday rest.
-/
def excusesRestObligation : ExcuseCategory → Bool
  | .familyNeed => true
  | .importantSocialService => true
  | _ => false

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
State-machine evaluator for the Sunday Mass obligation distinguishing fulfillment,
excusal, pastoral dispensation, impossibility routing, and deliberate grave sin.
-/
def evaluateMassObligation
    (satisfiedPrecept : Bool)
    (eucharistImpossible : Bool)
    (excusedSeriousReason : Bool)
    (dispensedByPastor : Bool)
    (deliberateFailure : Bool) : MassObligationOutcome :=
  if satisfiedPrecept then .preceptFulfilled
  else if dispensedByPastor then .pastorallyDispensed
  else if eucharistImpossible then .impossibleUseAlternative
  else if excusedSeriousReason then .legitimatelyExcused
  else if deliberateFailure then .graveSinDeliberateNeglect
  else .legitimatelyExcused

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Bridge converting a Mass-obligation scenario directly into `Kernel.SinEvaluationInput`
for classification by `Kernel.classifySinGravity`.
-/
def massAbsenceSinInput
    (excusedSeriousReason : Bool)
    (dispensedByPastor : Bool)
    (eucharistImpossible : Bool)
    (fullKnowledge : Bool)
    (deliberateConsent : Bool) : SinEvaluationInput :=
  let graveMatter := !excusedSeriousReason && !dispensedByPastor && !eucharistImpossible
  { graveMatter := graveMatter
    fullKnowledge := fullKnowledge
    deliberateConsent := deliberateConsent
    isMoralDefect := graveMatter
    destroysCharity := graveMatter && fullKnowledge && deliberateConsent }

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
Activities that impede divine worship, proper Sunday joy, mercy, or relaxation are
excluded by the Sunday rest precept unless legitimately excused.
-/
def forbiddenBySundayRest : SundayActivityKind → Bool
  | .laborHinderingWorshipOrRest => true
  | .businessConcernHinderingCore => true
  | .unnecessaryDemandOnOthers => true
  | .leisureExcessOrViolence => true
  | .workOfMercy => false
  | .justWorkFromCharityNecessity => false
  | .wholesomeRestAndLeisure => false

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Concrete `Kernel.MoralAct` modeling deliberate unexcused neglect of the Sunday Eucharist
versus excused non-attendance due to serious reason.
-/
def sundayNeglectMoralAct (deliberate : Bool) (excused : Bool) : MoralAct :=
  let disorder := deliberate && !excused
  { isDeliberate := deliberate
    followedConscienceJudgment := !disorder
    conscience :=
      { attunedToObjectiveOrder := !disorder
        invincibleIgnorance := false
        culpableNegligence := disorder
        followsJudgmentInGoodFaith := !disorder }
    object :=
      { objectLabel := if disorder then "unexcusedSundayMassOmission" else "excusedSundayAbsence"
        conformsToTrueGood := !disorder
        intrinsicallyEvil := false
        intrinsicallyDisordered := disorder }
    intention :=
      { voluntary :=
          { isDeliberate := deliberate
            primaryEnd :=
              { targetLabel := if disorder then "wilfulOmissionOfWorship" else "charitableDutyOrRest"
                conformsToTrueGood := !disorder
                orderedToUltimateEnd := !disorder
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances :=
      if excused then
        [{ kind := .context
           circumstanceLabel := "seriousExcusingReason"
           isFitting := true
           hasGoodConsequence := true
           responsibilityModifier := .negated }]
      else [] }

/-! ### 4. Core Verified Theorems (`CCC 2172..2188`) -/

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
Sunday replaces the ceremonial form of the Old Covenant Sabbath while preserving and
fulfilling its moral worship duty.
-/
theorem sabbath_ceremonial_replaced_moral_fulfilled :
    aspectStatusOnSunday .ceremonialForm = (true, false) ∧
    aspectStatusOnSunday .moralWorshipDuty = (false, true) ∧
    aspectStatusOnSunday .ceremonialForm ≠ aspectStatusOnSunday .moralWorshipDuty := by
  decide

/--
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
Christ's Sabbath interpretation approves doing good, saving life, and showing mercy
while rejecting harm.
-/
theorem jesus_sabbath_mercy_criterion :
    jesusApprovesOnSacredDay .doingGoodAndSavingLife = true ∧
    jesusApprovesOnSacredDay .showingMercyAndHonoringGod = true ∧
    jesusApprovesOnSacredDay .doingHarmOrDestroyingLife = false := by
  decide

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
Exactly eleven universal days of obligation are enumerated in `CCC 2177`, with Sunday
first and all eleven entries distinct.
-/
theorem all_eleven_holy_days_distinct_and_count :
    allUniversalHolyDays.length = 11 ∧
    allUniversalHolyDays.Nodup ∧
    allUniversalHolyDays.head? = some .sundayForemost := by
  refine ⟨by decide, by decide, rfl⟩

/--
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Attending a Catholic-rite Mass on Sunday or the preceding evening satisfies the precept,
whereas non-Catholic rites, the seventh-day Sabbath, or outside timing do not.
-/
theorem vigil_mass_satisfies_and_boundaries_enforced :
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .catholicRite = true ∧
    satisfiesMassPrecept .sundayLordsDay .precedingEveningVigil .catholicRite = true ∧
    satisfiesMassPrecept .otherHolyDayOfObligation .precedingEveningVigil .catholicRite = true ∧
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .nonCatholicRite = false ∧
    satisfiesMassPrecept .sundayLordsDay .otherDayOutsideWindow .catholicRite = false ∧
    satisfiesMassPrecept .seventhDaySabbath .holyDayItself .catholicRite = false := by
  decide

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Deliberate unexcused, undispensed failure to fulfill the Sunday Eucharist obligation is
classified as grave (mortal) sin under both the local state machine and `Kernel.classifySinGravity`.
-/
theorem deliberate_unexcused_absence_is_grave_sin :
    evaluateMassObligation false false false false true = .graveSinDeliberateNeglect ∧
    classifySinGravity (massAbsenceSinInput false false false true true) = .mortal ∧
    (sundayNeglectMoralAct true false).evaluateObjective = .morallyEvil := by
  refine ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Serious excusing reasons (illness, infant care) or pastoral dispensation prevent grave sin,
and impossibility routes directly to Liturgy of the Word or prayer alternatives (`CCC 2183`).
-/
theorem excused_dispensed_or_impossible_not_grave_sin :
    excusesMassObligation .illness = true ∧
    excusesMassObligation .careOfInfants = true ∧
    excusesMassObligation .mereConvenience = false ∧
    evaluateMassObligation false false true false true = .legitimatelyExcused ∧
    evaluateMassObligation false false false true true = .pastorallyDispensed ∧
    evaluateMassObligation false true false false true = .impossibleUseAlternative ∧
    classifySinGravity (massAbsenceSinInput true false false true true) = .none ∧
    classifySinGravity (massAbsenceSinInput false true false true true) = .none ∧
    classifySinGravity (massAbsenceSinInput false false true true true) = .none ∧
    (sundayNeglectMoralAct true true).evaluateObjective = .morallyGood := by
  decide

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
Works of mercy and just labor compelled by charitable necessity remain morally permissible
on Sunday, unlike labor hindering worship/rest or unnecessary demands on others.
-/
theorem mercy_and_just_work_distinguished_from_hindrances :
    forbiddenBySundayRest .laborHinderingWorshipOrRest = true ∧
    forbiddenBySundayRest .businessConcernHinderingCore = true ∧
    forbiddenBySundayRest .unnecessaryDemandOnOthers = true ∧
    forbiddenBySundayRest .leisureExcessOrViolence = true ∧
    forbiddenBySundayRest .workOfMercy = false ∧
    forbiddenBySundayRest .justWorkFromCharityNecessity = false ∧
    forbiddenBySundayRest .wholesomeRestAndLeisure = false := by
  decide

/-! ### 5. Pastoral Covenant Proclamation Record (`CCC 2170..2171`) -/

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Structural link record pairing the two `R4_PASTORAL` anchors (`2170`, `2171`) with their
Israelite liberation and irrevocable covenant themes without substituting vacuous theorems.
-/
structure SabbathCovenantProclamationLink where
  anchor2170 : PastoralAnchor
  anchor2171 : PastoralAnchor
  scriptureRef2170 : LiturgicalPrayerAnchor
  scriptureRef2171 : LiturgicalPrayerAnchor
  prefiguration2170 : TypologicalPrefiguration
  memorialOfExodusLiberation : Prop
  commandedInDeuteronomyRecallingDeliverance : Prop
  signOfIrrevocableCovenant : Prop
  setApartForPraiseCreationAndSalvation : Prop
  anchorsMatch : anchor2170.node.cccId = 2170 ∧ anchor2171.node.cccId = 2171

/-! ### 6. Direct Body Formalization (`CCC 2168..2169, 2172..2188`) -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2172 span=0..327 register=R3_DEONTIC
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2178 span=0..622 register=R2_SACRAMENTAL
@provenance ccc_id=2179 span=0..859 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2182 span=0..355 register=R2_SACRAMENTAL
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2186 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Direct Track A formalization of every substantive Body paragraph in `P3_19_ThirdCommandment`,
keeping *In Brief* summary bridge predicates separate and auditable.
-/
structure ThirdCommandmentBody where
  lawHierarchy : LawHierarchy
  sinGravity : SinGravity
  preceptPolarity : MoralPreceptPolarity
  /-- `CCC 2168`: Third commandment recalls Sabbath holiness and seventh-day solemn rest. -/
  thirdCommandmentRecallsSabbathHoliness : Prop
  seventhDaySolemnRestHolyToLord : Prop
  explicitObserveImperativeQuotedInBody : Prop
  /-- `CCC 2169`: Grounded in God's six-day creation and blessed seventh-day rest. -/
  groundedInSixDayCreationAndSeventhRest : Prop
  godBlessedAndHallowedSeventhDay : Prop
  /-- `CCC 2172`: God's rest models human rest, poor refreshed, protest against work/money servitude. -/
  divineActionModelsHumanRest : Prop
  haltsWorkSoOthersEspeciallyPoorRefreshed : Prop
  protestsServitudeOfWorkAndMoneyWorship : Prop
  /-- `CCC 2173`: Christ's authoritative interpretation oriented to human good, mercy, divine honor. -/
  jesusRespectsSabbathHoliness : Prop
  sabbathMadeForManNotManForSabbath : Prop
  orientedToGoodMercyAndDivineHonor : Prop
  sonOfManLordOfSabbath : Prop
  /-- `CCC 2174`: First/eighth day of Resurrection, Lord's Day, new creation symbol, foremost feast. -/
  christRoseOnFirstDay : Prop
  firstDayRecallsFirstCreation : Prop
  eighthDaySymbolizesNewCreation : Prop
  celebratedAsLordsDayForemostFeast : Prop
  /-- `CCC 2175`: Sunday distinct from Sabbath; ceremonial observance replaced; eternal rest announced. -/
  sundayExpresslyDistinctFromSabbath : Prop
  sundayFollowsSabbathChronologically : Prop
  ceremonialObservanceReplacedBySunday : Prop
  oldLawPrefiguredChristPassover : Prop
  announcesEternalRestInGod : Prop
  summaryUnqualifiedReplacementClaim : Prop
  /-- `CCC 2176`: Fulfills moral commandment inscribed by nature for public regular divine worship. -/
  fulfillsNaturalMoralWorshipCommand : Prop
  worshipIsOutwardVisiblePublicRegular : Prop
  preservesRhythmOfCreatorRedeemerPraise : Prop
  /-- `CCC 2177`: Heart of Church's life; Sunday foremost holy day plus ten universal solemnities. -/
  sundayEucharistHeartOfChurchLife : Prop
  sundayForemostHolyDayOfObligation : Prop
  observesUniversalHolyDay : UniversalHolyDay → Prop
  /-- `CCC 2178`: Apostolic assembly practice; attend fully without leaving before dismissal. -/
  apostolicAssemblyNotNeglected : Prop
  fullLiturgicalParticipationUntilDismissal : Prop
  dayGivenForPrayerRestAndJoy : Prop
  /-- `CCC 2179`: Parish under pastor and bishop; gathers, teaches, practices charity; communal prayer. -/
  parishStableCommunityUnderPastorAndBishop : Prop
  parishPerformsFunction : ParishFunction → Prop
  communalAssemblyPrayerSurpassesSolitaryHome : Prop
  /-- `CCC 2180`: Precept satisfied at Catholic-rite Mass on holy day or preceding evening. -/
  faithfulBoundToParticipateInMass : Prop
  catholicRiteSameDayOrVigilSatisfies : Prop
  /-- `CCC 2181`: Foundation of Christian life; serious excuse or pastoral dispensation; grave sin. -/
  eucharistFoundationOfChristianPractice : Prop
  excusedBySeriousReason : ExcuseCategory → Prop
  dispensableByOwnPastor : Prop
  deliberateFailureIsGraveSin : Prop
  /-- `CCC 2182`: Communal participation witnesses faith, charity, holiness, hope, mutual support. -/
  manifestsCommunalWitness : CommunalWitnessDimension → Prop
  /-- `CCC 2183`: Impossibility recommends Word liturgy or personal/family/group prayer. -/
  recommendsAlternativeWhenImpossible : ImpossibilityAlternative → Prop
  /-- `CCC 2184`: Rhythm of work and rest; helps everyone enjoy adequate rest for 4 dimensions. -/
  humanLifeWorkRestRhythm : Prop
  helpsEnjoyRestForDimension : LifeCultivationDimension → Prop
  unconditionallyGuaranteesAllowance : Prop
  /-- `CCC 2185`: Refrain from hindering work/activities; family/social service excuse; avoid bad habit. -/
  refrainFromHinderingWorkAndActivities : Prop
  refrainFromBusinessConcernsByName : Prop
  protectsWorshipJoyMercyAndRelaxation : Prop
  restExcusedByNeed : ExcuseCategory → Prop
  excusesMustNotFormPrejudicialHabits : Prop
  charitySeeksLeisureAcceptsJustWork : Prop
  /-- `CCC 2186`: Mindful of poor unable to rest; charity, sick/elderly, family, interior silence. -/
  mindfulOfPoorUnableToRest : Prop
  sanctifiesByPractice : SundaySanctificationPractice → Prop
  /-- `CCC 2187`: Common effort; no unnecessary demands; avoid leisure excesses; authorities/employers. -/
  avoidUnnecessaryDemandsOnOthers : Prop
  temperanceAvoidsLeisureExcesses : Prop
  dutyHolderEnsuresRestAndWorship : SocialDutyAgent → Prop
  /-- `CCC 2188`: Legal holidays respecting religious liberty; public example; work lived as deliverance. -/
  seekLegalHolidayRecognitionRespectingLiberty : Prop
  givePublicExampleAndDefendTraditions : Prop
  requiredWorkLivedAsDayOfDeliverance : Prop
  /-- Witnessed textual conjunctions tying Body assertions cleanly to paragraph provenance. -/
  h2168 : thirdCommandmentRecallsSabbathHoliness ∧ seventhDaySolemnRestHolyToLord
  h2169 : groundedInSixDayCreationAndSeventhRest ∧ godBlessedAndHallowedSeventhDay
  h2172 :
    divineActionModelsHumanRest ∧
    haltsWorkSoOthersEspeciallyPoorRefreshed ∧
    protestsServitudeOfWorkAndMoneyWorship
  h2173 :
    jesusRespectsSabbathHoliness ∧
    sabbathMadeForManNotManForSabbath ∧
    orientedToGoodMercyAndDivineHonor ∧
    sonOfManLordOfSabbath
  h2174 :
    christRoseOnFirstDay ∧
    firstDayRecallsFirstCreation ∧
    eighthDaySymbolizesNewCreation ∧
    celebratedAsLordsDayForemostFeast
  h2175 :
    sundayExpresslyDistinctFromSabbath ∧
    sundayFollowsSabbathChronologically ∧
    ceremonialObservanceReplacedBySunday ∧
    oldLawPrefiguredChristPassover ∧
    announcesEternalRestInGod
  h2176 :
    fulfillsNaturalMoralWorshipCommand ∧
    worshipIsOutwardVisiblePublicRegular ∧
    preservesRhythmOfCreatorRedeemerPraise
  h2177 :
    sundayEucharistHeartOfChurchLife ∧
    sundayForemostHolyDayOfObligation ∧
    (∀ d : UniversalHolyDay, observesUniversalHolyDay d)
  h2178 :
    apostolicAssemblyNotNeglected ∧
    fullLiturgicalParticipationUntilDismissal ∧
    dayGivenForPrayerRestAndJoy
  h2179 :
    parishStableCommunityUnderPastorAndBishop ∧
    (∀ fn : ParishFunction, parishPerformsFunction fn) ∧
    communalAssemblyPrayerSurpassesSolitaryHome
  h2180 : faithfulBoundToParticipateInMass ∧ catholicRiteSameDayOrVigilSatisfies
  h2181 :
    eucharistFoundationOfChristianPractice ∧
    excusedBySeriousReason .illness ∧
    excusedBySeriousReason .careOfInfants ∧
    dispensableByOwnPastor ∧
    deliberateFailureIsGraveSin
  h2182 : ∀ w : CommunalWitnessDimension, manifestsCommunalWitness w
  h2183 : ∀ alt : ImpossibilityAlternative, recommendsAlternativeWhenImpossible alt
  h2184 :
    humanLifeWorkRestRhythm ∧
    (∀ dim : LifeCultivationDimension, helpsEnjoyRestForDimension dim)
  h2185 :
    refrainFromHinderingWorkAndActivities ∧
    protectsWorshipJoyMercyAndRelaxation ∧
    restExcusedByNeed .familyNeed ∧
    restExcusedByNeed .importantSocialService ∧
    excusesMustNotFormPrejudicialHabits ∧
    charitySeeksLeisureAcceptsJustWork
  h2186 :
    mindfulOfPoorUnableToRest ∧
    (∀ p : SundaySanctificationPractice, sanctifiesByPractice p)
  h2187 :
    avoidUnnecessaryDemandsOnOthers ∧
    temperanceAvoidsLeisureExcesses ∧
    (∀ a : SocialDutyAgent, dutyHolderEnsuresRestAndWorship a)
  h2188 :
    seekLegalHolidayRecognitionRespectingLiberty ∧
    givePublicExampleAndDefendTraditions ∧
    requiredWorkLivedAsDayOfDeliverance
  hKernelCanonical :
    lawHierarchy.isCanonical = true ∧
    sinGravity.isCanonical = true ∧
    preceptPolarity.isCanonical = true

/-! ### 7. *In Brief* Block `B63` (`CCC 2189..2195`) & Explicit Bridge Premises -/

/--
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Direct core of `CCC 2189`: seventh day is solemn rest holy to the Lord (`CCC 2168`).
-/
structure InBrief2189_Core (d : ThirdCommandmentBody) : Prop where
  seventhDaySolemnRest : d.seventhDaySolemnRestHolyToLord
  thirdCommandmentRecallsHoliness : d.thirdCommandmentRecallsSabbathHoliness

/--
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Full `CCC 2189` including the explicit Deuteronomic imperative to observe and keep holy.
-/
structure InBrief2189_Full (d : ThirdCommandmentBody) : Prop extends InBrief2189_Core d where
  observeSabbathImperative : d.explicitObserveImperativeQuotedInBody

/--
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Direct core of `CCC 2190`: Sabbath represents first creation completion; Sunday recalls
new creation inaugurated by Christ's Resurrection and replaces ceremonial observance.
-/
structure InBrief2190_Core (d : ThirdCommandmentBody) : Prop where
  firstCreationCompletionAndNewCreation :
    d.groundedInSixDayCreationAndSeventhRest ∧ d.eighthDaySymbolizesNewCreation
  ceremonialObservanceReplaced : d.ceremonialObservanceReplacedBySunday

/--
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Full `CCC 2190` phrased without the ceremonial/moral qualifier (`CCC 2175` vs `2176`).
-/
structure InBrief2190_Full (d : ThirdCommandmentBody) : Prop extends InBrief2190_Core d where
  unqualifiedReplacementPhrase : d.summaryUnqualifiedReplacementClaim

/--
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
`CCC 2191`: On the eighth day (Sunday), known as the Lord's Day, the Church commemorates
the Resurrection of Christ.
-/
structure InBrief2191 (d : ThirdCommandmentBody) : Prop where
  resurrectionOnEighthDay : d.christRoseOnFirstDay ∧ d.eighthDaySymbolizesNewCreation
  calledLordsDay : d.celebratedAsLordsDayForemostFeast

/--
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
`CCC 2192`: Sunday holds primacy among obligatory universal feasts, and believers must
attend the Eucharistic liturgy on Sundays and prescribed solemnities.
-/
structure InBrief2192 (d : ThirdCommandmentBody) : Prop where
  foremostHolyDayOfObligation : d.sundayForemostHolyDayOfObligation
  boundToParticipateInMass : d.faithfulBoundToParticipateInMass

/--
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Direct core of `CCC 2193`: faithful abstain from labors hindering worship, proper joy,
or relaxation of mind and body (`CCC 2185`).
-/
structure InBrief2193_Core (d : ThirdCommandmentBody) : Prop where
  abstainFromHinderingLabors : d.refrainFromHinderingWorkAndActivities
  protectsWorshipJoyAndRelaxation : d.protectsWorshipJoyMercyAndRelaxation

/--
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Full `CCC 2193` explicitly adding commercial business concerns by name (from CIC can. 1247).
-/
structure InBrief2193_Full (d : ThirdCommandmentBody) : Prop extends InBrief2193_Core d where
  abstainFromBusinessConcerns : d.refrainFromBusinessConcernsByName

/--
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Direct core of `CCC 2194`: Sunday institution helps everyone enjoy sufficient rest and
leisure to cultivate familial, cultural, social, and religious lives (`CCC 2184`).
-/
structure InBrief2194_Core (d : ThirdCommandmentBody) : Prop where
  cultivatesAllFourDimensions :
    ∀ dim : LifeCultivationDimension, d.helpsEnjoyRestForDimension dim

/--
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Full `CCC 2194` expressing unconditional social allowance beyond mere enabling support.
-/
structure InBrief2194_Full (d : ThirdCommandmentBody) : Prop extends InBrief2194_Core d where
  guaranteedAllowanceForAll : d.unconditionallyGuaranteesAllowance

/--
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
`CCC 2195`: Believers ought not impose avoidable burdens upon neighbors that interfere
with keeping Sunday sacred.
-/
structure InBrief2195 (d : ThirdCommandmentBody) : Prop where
  avoidUnnecessaryDemands : d.avoidUnnecessaryDemandsOnOthers

/-! #### Explicit Epistemic Bridge Premises for `B63` Summaries -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Bridge linking `CCC 2168`'s summary recall of Sabbath holiness to the explicit Deuteronomic
imperative quoted in `CCC 2189` (also echoed in pastoral anchor `2170`).
-/
def HolinessRecallToObserveImperativeBridge (d : ThirdCommandmentBody) : Prop :=
  d.thirdCommandmentRecallsSabbathHoliness →
  d.seventhDaySolemnRestHolyToLord →
  d.explicitObserveImperativeQuotedInBody

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Bridge documenting that `CCC 2190`'s unqualified replacement wording abbreviates `CCC 2175`'s
precise ceremonial-replacement claim without abrogating `CCC 2176`'s moral precept.
-/
def CeremonialReplacementSummaryBridge (d : ThirdCommandmentBody) : Prop :=
  d.ceremonialObservanceReplacedBySunday →
  d.fulfillsNaturalMoralWorshipCommand →
  d.summaryUnqualifiedReplacementClaim

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Bridge classifying canonical business concerns (`CCC 2193`) as a species of the hindering
work and activities prohibited in `CCC 2185`.
-/
def BusinessConcernsAsHinderingWorkBridge (d : ThirdCommandmentBody) : Prop :=
  d.refrainFromHinderingWorkAndActivities → d.refrainFromBusinessConcernsByName

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Bridge moving from Sunday helping everyone enjoy rest (`CCC 2184`) to unconditional
social allowance (`CCC 2194`).
-/
def RestHelpingToAllowanceGuaranteeBridge (d : ThirdCommandmentBody) : Prop :=
  (∀ dim : LifeCultivationDimension, d.helpsEnjoyRestForDimension dim) →
  (∀ a : SocialDutyAgent, d.dutyHolderEnsuresRestAndWorship a) →
  d.unconditionallyGuaranteesAllowance

/-! #### Direct & Bridged *In Brief* Entailment Theorems (`B63`) -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Core of `CCC 2189` follows directly from `CCC 2168`.
-/
theorem body_directly_entails_inBrief2189_core (d : ThirdCommandmentBody) :
    InBrief2189_Core d :=
  { seventhDaySolemnRest := d.h2168.2
    thirdCommandmentRecallsHoliness := d.h2168.1 }

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Full `CCC 2189` follows explicitly under `HolinessRecallToObserveImperativeBridge`.
-/
theorem body_entails_inBrief2189_full_with_bridge
    (d : ThirdCommandmentBody) (hb : HolinessRecallToObserveImperativeBridge d) :
    InBrief2189_Full d :=
  { toInBrief2189_Core := body_directly_entails_inBrief2189_core d
    observeSabbathImperative := hb d.h2168.1 d.h2168.2 }

/--
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Core of `CCC 2190` follows directly from `CCC 2169, 2174, 2175`.
-/
theorem body_directly_entails_inBrief2190_core (d : ThirdCommandmentBody) :
    InBrief2190_Core d :=
  { firstCreationCompletionAndNewCreation := ⟨d.h2169.1, d.h2174.2.2.1⟩
    ceremonialObservanceReplaced := d.h2175.2.2.1 }

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Full `CCC 2190` follows explicitly under `CeremonialReplacementSummaryBridge`.
-/
theorem body_entails_inBrief2190_full_with_bridge
    (d : ThirdCommandmentBody) (hb : CeremonialReplacementSummaryBridge d) :
    InBrief2190_Full d :=
  { toInBrief2190_Core := body_directly_entails_inBrief2190_core d
    unqualifiedReplacementPhrase := hb d.h2175.2.2.1 d.h2176.1 }

/--
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
`CCC 2191` follows directly from `CCC 2174`.
-/
theorem body_directly_entails_inBrief2191 (d : ThirdCommandmentBody) :
    InBrief2191 d :=
  { resurrectionOnEighthDay := ⟨d.h2174.1, d.h2174.2.2.1⟩
    calledLordsDay := d.h2174.2.2.2 }

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
`CCC 2192` follows directly from `CCC 2177` and `CCC 2180`.
-/
theorem body_directly_entails_inBrief2192 (d : ThirdCommandmentBody) :
    InBrief2192 d :=
  { foremostHolyDayOfObligation := d.h2177.2.1
    boundToParticipateInMass := d.h2180.1 }

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Core of `CCC 2193` follows directly from `CCC 2185`.
-/
theorem body_directly_entails_inBrief2193_core (d : ThirdCommandmentBody) :
    InBrief2193_Core d :=
  { abstainFromHinderingLabors := d.h2185.1
    protectsWorshipJoyAndRelaxation := d.h2185.2.1 }

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Full `CCC 2193` follows explicitly under `BusinessConcernsAsHinderingWorkBridge`.
-/
theorem body_entails_inBrief2193_full_with_bridge
    (d : ThirdCommandmentBody) (hb : BusinessConcernsAsHinderingWorkBridge d) :
    InBrief2193_Full d :=
  { toInBrief2193_Core := body_directly_entails_inBrief2193_core d
    abstainFromBusinessConcerns := hb d.h2185.1 }

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Core of `CCC 2194` follows directly from `CCC 2184`.
-/
theorem body_directly_entails_inBrief2194_core (d : ThirdCommandmentBody) :
    InBrief2194_Core d :=
  { cultivatesAllFourDimensions := d.h2184.2 }

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Full `CCC 2194` follows explicitly under `RestHelpingToAllowanceGuaranteeBridge`.
-/
theorem body_entails_inBrief2194_full_with_bridge
    (d : ThirdCommandmentBody) (hb : RestHelpingToAllowanceGuaranteeBridge d) :
    InBrief2194_Full d :=
  { toInBrief2194_Core := body_directly_entails_inBrief2194_core d
    guaranteedAllowanceForAll := hb d.h2184.2 d.h2187.2.2 }

/--
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
`CCC 2195` follows directly from `CCC 2187`.
-/
theorem body_directly_entails_inBrief2195 (d : ThirdCommandmentBody) :
    InBrief2195 d :=
  { avoidUnnecessaryDemands := d.h2187.1 }

/-! ### 8. Constructive Non-Degenerate Witness & Anti-Smoothing Independence Checks -/

/-- Local canonical `Kernel.LawHierarchy` witness for Track A (`Old` vs `New` vs `Natural`). -/
def witnessLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel
    eternalLaw := .eternalLaw
    naturalLaw := .naturalLaw
    oldLaw := .oldLaw
    newLaw := .newLaw
    eternalNeNatural := by decide
    naturalNeOld := by decide
    oldNeNew := by decide
    eternalNeOld := by decide
    eternalNeNew := by decide
    naturalNeNew := by decide
    naturalParticipatesInEternal := true
    naturalUniversalImmutable := true
    newLawFulfilsOldLaw := true
    newLawIsLawOfGraceAndCharity := true
    humanLawBindingIffConsistentWithNatural := true }

/-- Local canonical `Kernel.SinGravity` witness binding unexcused Sunday absence vs. minor defect. -/
def witnessSinGravity : SinGravity :=
  { Act := SinGravityKind
    mortalSample := .mortal
    venialSample := .venial
    distinctGravities := by decide
    gravityOf := id
    mortalCheck := rfl
    venialCheck := rfl
    mortalDestroysSanctifyingGrace := true
    venialWoundsNotDestroysCharity := true
    mortalRequiresPenanceForOrdinaryRestoration := true
    noSinBeyondGodsMercyIfRepented := true
    kernelEval := fun
      | .mortal => sundayNeglectMoralAct true false
      | .venial => sundayNeglectMoralAct true true
      | .none => sundayNeglectMoralAct false false }

/-- Local canonical `Kernel.MoralPreceptPolarity` witness pairing positive worship & negative prohibition. -/
def witnessPreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noUnnecessarySundayHindrance"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "keepLordsDayHolyAndRest"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by decide
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Constructive covenant proclamation link witness grounded in verified `2170` and `2171` nodes.
-/
def canonicalCovenantProclamationWitness : SabbathCovenantProclamationLink :=
  { anchor2170 := pastoralAnchor2170
    anchor2171 := pastoralAnchor2171
    scriptureRef2170 := scriptureAnchor2170
    scriptureRef2171 := scriptureAnchor2171
    prefiguration2170 := exodusPrefiguration2170
    memorialOfExodusLiberation := True
    commandedInDeuteronomyRecallingDeliverance := True
    signOfIrrevocableCovenant := True
    setApartForPraiseCreationAndSalvation := True
    anchorsMatch := ⟨rfl, rfl⟩ }

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2172 span=0..327 register=R3_DEONTIC
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2178 span=0..622 register=R2_SACRAMENTAL
@provenance ccc_id=2179 span=0..859 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2182 span=0..355 register=R2_SACRAMENTAL
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2186 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Strict unsmoothed Body witness satisfying every literal claim of `CCC 2168..2169, 2172..2188`
while setting the four *In Brief* bridge propositions false to demonstrate non-smuggled
independence formally.
-/
def canonicalThirdCommandmentBodyWitness : ThirdCommandmentBody :=
  { lawHierarchy := witnessLawHierarchy
    sinGravity := witnessSinGravity
    preceptPolarity := witnessPreceptPolarity
    thirdCommandmentRecallsSabbathHoliness := True
    seventhDaySolemnRestHolyToLord := True
    explicitObserveImperativeQuotedInBody := False
    groundedInSixDayCreationAndSeventhRest := True
    godBlessedAndHallowedSeventhDay := True
    divineActionModelsHumanRest := True
    haltsWorkSoOthersEspeciallyPoorRefreshed := True
    protestsServitudeOfWorkAndMoneyWorship := True
    jesusRespectsSabbathHoliness := True
    sabbathMadeForManNotManForSabbath := True
    orientedToGoodMercyAndDivineHonor := True
    sonOfManLordOfSabbath := True
    christRoseOnFirstDay := True
    firstDayRecallsFirstCreation := True
    eighthDaySymbolizesNewCreation := True
    celebratedAsLordsDayForemostFeast := True
    sundayExpresslyDistinctFromSabbath := True
    sundayFollowsSabbathChronologically := True
    ceremonialObservanceReplacedBySunday := True
    oldLawPrefiguredChristPassover := True
    announcesEternalRestInGod := True
    summaryUnqualifiedReplacementClaim := False
    fulfillsNaturalMoralWorshipCommand := True
    worshipIsOutwardVisiblePublicRegular := True
    preservesRhythmOfCreatorRedeemerPraise := True
    sundayEucharistHeartOfChurchLife := True
    sundayForemostHolyDayOfObligation := True
    observesUniversalHolyDay := fun d => d ∈ allUniversalHolyDays
    apostolicAssemblyNotNeglected := True
    fullLiturgicalParticipationUntilDismissal := True
    dayGivenForPrayerRestAndJoy := True
    parishStableCommunityUnderPastorAndBishop := True
    parishPerformsFunction := fun _ => True
    communalAssemblyPrayerSurpassesSolitaryHome := True
    faithfulBoundToParticipateInMass := True
    catholicRiteSameDayOrVigilSatisfies := True
    eucharistFoundationOfChristianPractice := True
    excusedBySeriousReason := fun c => excusesMassObligation c = true
    dispensableByOwnPastor := True
    deliberateFailureIsGraveSin := True
    manifestsCommunalWitness := fun _ => True
    recommendsAlternativeWhenImpossible := fun _ => True
    humanLifeWorkRestRhythm := True
    helpsEnjoyRestForDimension := fun _ => True
    unconditionallyGuaranteesAllowance := False
    refrainFromHinderingWorkAndActivities := True
    refrainFromBusinessConcernsByName := False
    protectsWorshipJoyMercyAndRelaxation := True
    restExcusedByNeed := fun c => excusesRestObligation c = true
    excusesMustNotFormPrejudicialHabits := True
    charitySeeksLeisureAcceptsJustWork := True
    mindfulOfPoorUnableToRest := True
    sanctifiesByPractice := fun _ => True
    avoidUnnecessaryDemandsOnOthers := True
    temperanceAvoidsLeisureExcesses := True
    dutyHolderEnsuresRestAndWorship := fun _ => True
    seekLegalHolidayRecognitionRespectingLiberty := True
    givePublicExampleAndDefendTraditions := True
    requiredWorkLivedAsDayOfDeliverance := True
    h2168 := ⟨trivial, trivial⟩
    h2169 := ⟨trivial, trivial⟩
    h2172 := ⟨trivial, trivial, trivial⟩
    h2173 := ⟨trivial, trivial, trivial, trivial⟩
    h2174 := ⟨trivial, trivial, trivial, trivial⟩
    h2175 := ⟨trivial, trivial, trivial, trivial, trivial⟩
    h2176 := ⟨trivial, trivial, trivial⟩
    h2177 := ⟨trivial, trivial, fun d => by cases d <;> simp [allUniversalHolyDays]⟩
    h2178 := ⟨trivial, trivial, trivial⟩
    h2179 := ⟨trivial, fun _ => trivial, trivial⟩
    h2180 := ⟨trivial, trivial⟩
    h2181 := ⟨trivial, rfl, rfl, trivial, trivial⟩
    h2182 := fun _ => trivial
    h2183 := fun _ => trivial
    h2184 := ⟨trivial, fun _ => trivial⟩
    h2185 := ⟨trivial, trivial, rfl, rfl, trivial, trivial⟩
    h2186 := ⟨trivial, fun _ => trivial⟩
    h2187 := ⟨trivial, trivial, fun _ => trivial⟩
    h2188 := ⟨trivial, trivial, trivial⟩
    hKernelCanonical := ⟨rfl, rfl, rfl⟩ }

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Comprehensive non-triviality and anti-smoothing theorem:
1. All key carriers and Kernel singletons remain strictly multi-element and distinct.
2. All seven *In Brief* direct cores (`2189_Core`, `2190_Core`, `2191`, `2192`, `2193_Core`,
   `2194_Core`, `2195`) hold constructively on `canonicalThirdCommandmentBodyWitness`.
3. All four bridged *In Brief* extensions (`2189_Full`, `2190_Full`, `2193_Full`, `2194_Full`)
   are demonstrably false without their explicit bridges.
4. `canonicalCovenantProclamationWitness` anchors both `2170` and `2171` without vacuity.
-/
theorem canonicalThirdCommandmentBodyWitness_nontrivial_and_unsmoothed :
    (SacredDayKind.seventhDaySabbath ≠ SacredDayKind.sundayLordsDay ∧
     DayCreationRole.firstDayFirstCreation ≠ DayCreationRole.eighthDayNewCreation ∧
     CommandmentAspect.ceremonialForm ≠ CommandmentAspect.moralWorshipDuty ∧
     canonicalThirdCommandmentBodyWitness.lawHierarchy.oldLaw ≠
       canonicalThirdCommandmentBodyWitness.lawHierarchy.newLaw ∧
     canonicalThirdCommandmentBodyWitness.sinGravity.mortalSample ≠
       canonicalThirdCommandmentBodyWitness.sinGravity.venialSample ∧
     canonicalThirdCommandmentBodyWitness.preceptPolarity.negativeSample.polarity ≠
       canonicalThirdCommandmentBodyWitness.preceptPolarity.positiveSample.polarity) ∧
    (canonicalCovenantProclamationWitness.anchor2170.node.cccId = 2170 ∧
     canonicalCovenantProclamationWitness.anchor2171.node.cccId = 2171) ∧
    (InBrief2189_Core canonicalThirdCommandmentBodyWitness ∧
     InBrief2190_Core canonicalThirdCommandmentBodyWitness ∧
     InBrief2191 canonicalThirdCommandmentBodyWitness ∧
     InBrief2192 canonicalThirdCommandmentBodyWitness ∧
     InBrief2193_Core canonicalThirdCommandmentBodyWitness ∧
     InBrief2194_Core canonicalThirdCommandmentBodyWitness ∧
     InBrief2195 canonicalThirdCommandmentBodyWitness) ∧
    (¬ InBrief2189_Full canonicalThirdCommandmentBodyWitness ∧
     ¬ InBrief2190_Full canonicalThirdCommandmentBodyWitness ∧
     ¬ InBrief2193_Full canonicalThirdCommandmentBodyWitness ∧
     ¬ InBrief2194_Full canonicalThirdCommandmentBodyWitness) := by
  refine ⟨⟨by decide, by decide, by decide,
    witnessLawHierarchy.oldNeNew,
    witnessSinGravity.distinctGravities,
    witnessPreceptPolarity.distinctPolarities⟩,
    canonicalCovenantProclamationWitness.anchorsMatch,
    ⟨body_directly_entails_inBrief2189_core canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2190_core canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2191 canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2192 canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2193_core canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2194_core canonicalThirdCommandmentBodyWitness,
     body_directly_entails_inBrief2195 canonicalThirdCommandmentBodyWitness⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; exact h.observeSabbathImperative
  · intro h; exact h.unqualifiedReplacementPhrase
  · intro h; exact h.abstainFromBusinessConcerns
  · intro h; exact h.guaranteedAllowanceForAll

end FormalCCC.BlindA.Pillar3.ThirdCommandment
