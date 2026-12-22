import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.ThirdCommandment
import FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_19_ThirdCommandment`
(`CCC 2168..2195`, Tier 2 single-track independent audit,
`inBriefBlock_63` / `B63`):
- Independently audits `FormalCCC.BlindA.Pillar3.ThirdCommandment` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, `FormalCCC.Kernel.Sacramental`,
  `FormalCCC.Kernel.MoralLawExt`, and `FormalCCC.Kernel.Pastoral`.
- Covers all `28 / 28` paragraphs (`2168..2188` body + `2189..2195` *In Brief*;
  `R1_ONTOLOGY=1, R2_SACRAMENTAL=9, R3_DEONTIC=16, R4_PASTORAL=2`).
- Hardens Track A (`DIV-P3-1901 .. DIV-P3-1906`):
  1. Separates unconstrained `CanonicalThirdCommandmentModel : Type 1` from
     frozen `CanonicalThirdCommandmentBody : Prop` for upfront
     counterfeit-satisfiability (`M_heretic` without `Body`).
  2. Promotes all five `B63` bridge premises into cataloged `implicit-premise`
     structures (`IP-2320 .. IP-2324`) with non-redundancy countermodels.
  3. Anchors both `R4_PASTORAL` paragraphs (`2170, 2171`) with scripture and
     typological-prefiguration metadata without vacuous `True` theorems.
  4. Verifies all `28` `secondaryRegisters` entries and all `16` non-empty
     `marginCrossRefs` lists alongside `inBriefBlock_63`.
  5. Exposes `Ω₀`-alignable singletons, `Person`, `Act`, `toKernelAct`,
     `SacramentEvent`, `toSacramentalConfig`, and decoupled `personLedger`
     predicates for direct `= rfl` instantiation over `Ω₀` in Stage 3.
  6. Proves lossless projection into `BlindA.Pillar3.ThirdCommandment`.
-/

namespace FormalCCC.Adjudicated.Pillar3.ThirdCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment

/-! ## Section 0: Re-Exported Domain Taxonomies & Executable Evaluators -/

abbrev SacredDayKind := FormalCCC.BlindA.Pillar3.ThirdCommandment.SacredDayKind
abbrev DayCreationRole := FormalCCC.BlindA.Pillar3.ThirdCommandment.DayCreationRole
abbrev CommandmentAspect := FormalCCC.BlindA.Pillar3.ThirdCommandment.CommandmentAspect
abbrev UniversalHolyDay := FormalCCC.BlindA.Pillar3.ThirdCommandment.UniversalHolyDay
abbrev MassTimingOption := FormalCCC.BlindA.Pillar3.ThirdCommandment.MassTimingOption
abbrev RiteContext := FormalCCC.BlindA.Pillar3.ThirdCommandment.RiteContext
abbrev MassObligationOutcome := FormalCCC.BlindA.Pillar3.ThirdCommandment.MassObligationOutcome
abbrev ExcuseCategory := FormalCCC.BlindA.Pillar3.ThirdCommandment.ExcuseCategory
abbrev ImpossibilityAlternative :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.ImpossibilityAlternative
abbrev SundayActivityKind := FormalCCC.BlindA.Pillar3.ThirdCommandment.SundayActivityKind
abbrev LifeCultivationDimension :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.LifeCultivationDimension
abbrev SundaySanctificationPractice :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.SundaySanctificationPractice
abbrev SocialDutyAgent := FormalCCC.BlindA.Pillar3.ThirdCommandment.SocialDutyAgent
abbrev SabbathActOrientation := FormalCCC.BlindA.Pillar3.ThirdCommandment.SabbathActOrientation
abbrev ParishFunction := FormalCCC.BlindA.Pillar3.ThirdCommandment.ParishFunction
abbrev CommunalWitnessDimension :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.CommunalWitnessDimension

abbrev allUniversalHolyDays := FormalCCC.BlindA.Pillar3.ThirdCommandment.allUniversalHolyDays
abbrev aspectStatusOnSunday := FormalCCC.BlindA.Pillar3.ThirdCommandment.aspectStatusOnSunday
abbrev jesusApprovesOnSacredDay :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.jesusApprovesOnSacredDay
abbrev satisfiesMassPrecept := FormalCCC.BlindA.Pillar3.ThirdCommandment.satisfiesMassPrecept
abbrev excusesMassObligation := FormalCCC.BlindA.Pillar3.ThirdCommandment.excusesMassObligation
abbrev excusesRestObligation := FormalCCC.BlindA.Pillar3.ThirdCommandment.excusesRestObligation
abbrev evaluateMassObligation := FormalCCC.BlindA.Pillar3.ThirdCommandment.evaluateMassObligation
abbrev massAbsenceSinInput := FormalCCC.BlindA.Pillar3.ThirdCommandment.massAbsenceSinInput
abbrev forbiddenBySundayRest := FormalCCC.BlindA.Pillar3.ThirdCommandment.forbiddenBySundayRest
abbrev sundayNeglectMoralAct := FormalCCC.BlindA.Pillar3.ThirdCommandment.sundayNeglectMoralAct

/-! ## Section 1: Cluster `B63` Alignment & Full Metadata Verification -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Verified cluster descriptor for `P3_19_ThirdCommandment` (`CCC 2168..2195`).
-/
def adjClusterRef_P3_19 : ClusterRef :=
  { clusterId := "P3_19_ThirdCommandment"
    pillar := 3
    startId := 2168
    endId := 2195
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Ordered slice of all `28` structural nodes (`CCC 2168..2195`) spanning
`p3Chunk09` (`2168..2190`) and `p3Chunk10` (`2191..2195`).
-/
def adjThirdCommandmentNodes : List ParagraphNode :=
  p3Chunk09.drop 27 ++ p3Chunk10.take 5

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2170`.
-/
def adjPastoralAnchor_2170 : PastoralAnchor :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.pastoralAnchor2170

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2170` (footnote 94 `.SCRIPTURE`).
-/
def adjScriptureAnchor_2170 : LiturgicalPrayerAnchor :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.scriptureAnchor2170

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
Typological prefiguration anchor linking `CCC 2170` to `[2174, 2175]`.
-/
def adjExodusPrefiguration_2170 : TypologicalPrefiguration :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.exodusPrefiguration2170

/--
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2171`.
-/
def adjPastoralAnchor_2171 : PastoralAnchor :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.pastoralAnchor2171

/--
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2171` (footnote 95 `.SCRIPTURE`).
-/
def adjScriptureAnchor_2171 : LiturgicalPrayerAnchor :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.scriptureAnchor2171

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Both `R4_PASTORAL` anchors in `P3_19` satisfy distinct node IDs, span bounds,
register typing, and valid typological fulfillment references without vacuous
`True` theorems.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_2170.span.cccId = 2170 ∧
    adjPastoralAnchor_2171.span.cccId = 2171 ∧
    adjPastoralAnchor_2170.node.cccId ≠ adjPastoralAnchor_2171.node.cccId ∧
    adjPastoralAnchor_2170.span.spanEnd = 315 ∧
    adjPastoralAnchor_2171.span.spanEnd = 219 ∧
    adjPastoralAnchor_2170.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_2171.node.primaryRegister = .R4_PASTORAL ∧
    adjScriptureAnchor_2170.anchor.node.cccId = 2170 ∧
    adjScriptureAnchor_2171.anchor.node.cccId = 2171 ∧
    adjExodusPrefiguration_2170.fulfillmentCccIds = [2174, 2175] := by
  decide

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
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
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Full structural verification of `inBriefBlock_63` (`B63`), exact `28`-node IDs
(`2168..2195`), primary register counts (`1 R1, 9 R2, 16 R3, 2 R4`), all `28`
`secondaryRegisters`, and all `16` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B63_aligned :
    adjClusterRef_P3_19.isValid = true ∧
    inBriefBlock_63.blockId = "B63" ∧
    inBriefBlock_63.pillar = 3 ∧
    blockValid inBriefBlock_63 = true ∧
    inBriefBlock_63.isCrossArticle = false ∧
    inBriefBlock_63.bodyIds = List.range' 2168 21 ∧
    inBriefBlock_63.inBriefIds = List.range' 2189 7 ∧
    adjThirdCommandmentNodes.length = 28 ∧
    adjThirdCommandmentNodes.map (·.cccId) = List.range' 2168 28 ∧
    adjThirdCommandmentNodes.all nodeValid = true ∧
    adjThirdCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 1 ∧
    adjThirdCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 9 ∧
    adjThirdCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 16 ∧
    adjThirdCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 ∧
    (p3Chunk09[27]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[28]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[29]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk09[30]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk09[31]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk09[32]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[33]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk09[34]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk09[35]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[36]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[37]'(by decide)).secondaryRegisters = [.R3_DEONTIC, .R4_PASTORAL] ∧
    (p3Chunk09[38]'(by decide)).secondaryRegisters = [.R3_DEONTIC, .R4_PASTORAL] ∧
    (p3Chunk09[39]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[40]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[41]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[42]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[43]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[44]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[45]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    (p3Chunk09[46]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[47]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    (p3Chunk09[48]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[49]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk10[0]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk10[1]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk10[2]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk10[3]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk10[4]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[27]'(by decide)).marginCrossRefs = [346, 347, 348] ∧
    (p3Chunk09[28]'(by decide)).marginCrossRefs = [2057] ∧
    (p3Chunk09[31]'(by decide)).marginCrossRefs = [2184] ∧
    (p3Chunk09[32]'(by decide)).marginCrossRefs = [582] ∧
    (p3Chunk09[33]'(by decide)).marginCrossRefs = [349, 638] ∧
    (p3Chunk09[34]'(by decide)).marginCrossRefs = [1166] ∧
    (p3Chunk09[36]'(by decide)).marginCrossRefs = [1167, 2043] ∧
    (p3Chunk09[37]'(by decide)).marginCrossRefs = [1343] ∧
    (p3Chunk09[38]'(by decide)).marginCrossRefs = [1567, 2226, 2691] ∧
    (p3Chunk09[39]'(by decide)).marginCrossRefs = [1389, 2042] ∧
    (p3Chunk09[41]'(by decide)).marginCrossRefs = [815] ∧
    (p3Chunk09[43]'(by decide)).marginCrossRefs = [2172] ∧
    (p3Chunk09[44]'(by decide)).marginCrossRefs = [2428] ∧
    (p3Chunk09[45]'(by decide)).marginCrossRefs = [2447] ∧
    (p3Chunk09[46]'(by decide)).marginCrossRefs = [2289] ∧
    (p3Chunk09[47]'(by decide)).marginCrossRefs = [2105] := by
  repeat' first
    | apply And.intro
    | exact inBriefBlock_63_valid
    | rfl
    | decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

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
Unconstrained carrier model for `P3_19_ThirdCommandment`. Contains NO doctrinal
`Prop` proof fields locking body claims so Stage 3 mutant refutations can build
explicit counterfeit `M_heretic` instances without `CanonicalThirdCommandmentBody`.
Every singleton and carrier type aligns directly with `Ω₀` by `= rfl`.
-/
structure CanonicalThirdCommandmentModel : Type 1 where
  -- Shared `Ω₀` ontological & moral-law singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  life : SupernaturalLife
  virtueHabit : VirtueHabit
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  moralPreceptPolarity : MoralPreceptPolarity
  -- Shared `Ω₀` carriers & decoupled `personLedger` predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personIsChild : Person → Bool
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personHasIndelibleBaptismalCharacter : Person → Bool
  personHasReceivedEucharist : Person → Bool
  Act : Type
  toKernelAct : Act → MoralAct
  unexcusedSundayNeglectAct : Act
  excusedSundayAbsenceAct : Act
  SacramentEvent : Type
  toSacramentalConfig : SacramentEvent → SacramentalConfig
  sundayEucharistEvent : SacramentEvent
  -- 2168: Third commandment recalls Sabbath holiness
  thirdCommandmentRecallsSabbathHoliness : Prop
  seventhDaySolemnRestHolyToLord : Prop
  -- 2169: Six-day creation and blessed seventh-day rest
  groundedInSixDayCreationAndSeventhRest : Prop
  godBlessedAndHallowedSeventhDay : Prop
  -- 2172: Divine rest models human rest
  divineActionModelsHumanRest : Prop
  haltsWorkSoOthersEspeciallyPoorRefreshed : Prop
  protestsServitudeOfWorkAndMoneyWorship : Prop
  -- 2173: Christological mercy criterion
  jesusRespectsSabbathHoliness : Prop
  sabbathMadeForManNotManForSabbath : Prop
  orientedToGoodMercyAndDivineHonor : Prop
  sonOfManLordOfSabbath : Prop
  -- 2174: First / eighth day Resurrection, Lord's Day
  christRoseOnFirstDay : Prop
  firstDayRecallsFirstCreation : Prop
  eighthDaySymbolizesNewCreation : Prop
  celebratedAsLordsDayForemostFeast : Prop
  -- 2175: Distinction from Sabbath & ceremonial replacement
  sundayExpresslyDistinctFromSabbath : Prop
  sundayFollowsSabbathChronologically : Prop
  ceremonialObservanceReplacedBySunday : Prop
  oldLawPrefiguredChristPassover : Prop
  announcesEternalRestInGod : Prop
  -- 2176: Natural moral command of regular public worship
  fulfillsNaturalMoralWorshipCommand : Prop
  worshipIsOutwardVisiblePublicRegular : Prop
  preservesRhythmOfCreatorRedeemerPraise : Prop
  -- 2177: Heart of Church's life & eleven universal solemnities
  sundayEucharistHeartOfChurchLife : Prop
  sundayForemostHolyDayOfObligation : Prop
  observesUniversalHolyDay : UniversalHolyDay → Prop
  -- 2178: Apostolic assembly practice & full attendance
  apostolicAssemblyNotNeglected : Prop
  fullLiturgicalParticipationUntilDismissal : Prop
  dayGivenForPrayerRestAndJoy : Prop
  -- 2179: Parish community under pastor & bishop
  parishStableCommunityUnderPastorAndBishop : Prop
  parishPerformsFunction : ParishFunction → Prop
  communalAssemblyPrayerSurpassesSolitaryHome : Prop
  -- 2180: Mass precept & vigil option
  faithfulBoundToParticipateInMass : Prop
  catholicRiteSameDayOrVigilSatisfies : Prop
  -- 2181: Foundation, serious excuse, pastoral dispensation, grave sin
  eucharistFoundationOfChristianPractice : Prop
  excusedBySeriousReason : ExcuseCategory → Prop
  dispensableByOwnPastor : Prop
  deliberateFailureIsGraveSin : Prop
  -- 2182: Communal witness
  manifestsCommunalWitness : CommunalWitnessDimension → Prop
  -- 2183: Impossibility alternatives
  recommendsAlternativeWhenImpossible : ImpossibilityAlternative → Prop
  -- 2184: Rhythm of work/rest & four cultivation dimensions
  humanLifeWorkRestRhythm : Prop
  helpsEnjoyRestForDimension : LifeCultivationDimension → Prop
  -- 2185: Hindering work, excuses, charity vs. just work
  refrainFromHinderingWorkAndActivities : Prop
  protectsWorshipJoyMercyAndRelaxation : Prop
  restExcusedByNeed : ExcuseCategory → Prop
  excusesMustNotFormPrejudicialHabits : Prop
  charitySeeksLeisureAcceptsJustWork : Prop
  -- 2186: Sanctification practices & mindfulness of the poor
  mindfulOfPoorUnableToRest : Prop
  sanctifiesByPractice : SundaySanctificationPractice → Prop
  -- 2187: Unnecessary demands, temperance, authorities & employers
  avoidUnnecessaryDemandsOnOthers : Prop
  temperanceAvoidsLeisureExcesses : Prop
  dutyHolderEnsuresRestAndWorship : SocialDutyAgent → Prop
  -- 2188: Civil holiday recognition, example, work lived as deliverance
  seekLegalHolidayRecognitionRespectingLiberty : Prop
  givePublicExampleAndDefendTraditions : Prop
  requiredWorkLivedAsDayOfDeliverance : Prop
  -- Unconstrained `B63` bridge targets (NOT locked in Body)
  explicitObserveImperativeQuotedInBody : Prop
  sabbathRepresentsFirstCreationCompletion : Prop
  summaryUnqualifiedReplacementClaim : Prop
  refrainFromBusinessConcernsByName : Prop
  unconditionallyGuaranteesAllowance : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 2168..2188`) -/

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
Frozen doctrinal body constraints covering every literal assertion of
`CCC 2168..2169, 2172..2188` plus Kernel canonicity and `Ω₀`-compatible carrier
non-degeneracy. The five `B63` summary extension targets remain deliberately
unconstrained here.
-/
structure CanonicalThirdCommandmentBody (M : CanonicalThirdCommandmentModel) : Prop where
  -- Kernel & singleton coherence
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  sinGravityCanonical : M.sinGravity.isCanonical = true
  preceptPolarityCanonical : M.moralPreceptPolarity.isCanonical = true
  virtueHabitCanonical : M.virtueHabit.isCanonical = true
  virtueHabitMatchesLife : M.virtueHabit.rootedInSupernaturalLife = M.life
  -- Non-degenerate person & action domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  neglectActEvil : (M.toKernelAct M.unexcusedSundayNeglectAct).evaluateObjective = .morallyEvil
  excusedActGood : (M.toKernelAct M.excusedSundayAbsenceAct).evaluateObjective = .morallyGood
  eucharistConfigIsEucharist : (M.toSacramentalConfig M.sundayEucharistEvent).sacrament = .eucharist
  eucharistConfigValid : (M.toSacramentalConfig M.sundayEucharistEvent).isValid = true
  -- Literal assertions of CCC 2168..2169, 2172..2188
  h2168 : M.thirdCommandmentRecallsSabbathHoliness ∧ M.seventhDaySolemnRestHolyToLord
  h2169 : M.groundedInSixDayCreationAndSeventhRest ∧ M.godBlessedAndHallowedSeventhDay
  h2172 :
    M.divineActionModelsHumanRest ∧
    M.haltsWorkSoOthersEspeciallyPoorRefreshed ∧
    M.protestsServitudeOfWorkAndMoneyWorship
  h2173 :
    M.jesusRespectsSabbathHoliness ∧
    M.sabbathMadeForManNotManForSabbath ∧
    M.orientedToGoodMercyAndDivineHonor ∧
    M.sonOfManLordOfSabbath
  h2174 :
    M.christRoseOnFirstDay ∧
    M.firstDayRecallsFirstCreation ∧
    M.eighthDaySymbolizesNewCreation ∧
    M.celebratedAsLordsDayForemostFeast
  h2175 :
    M.sundayExpresslyDistinctFromSabbath ∧
    M.sundayFollowsSabbathChronologically ∧
    M.ceremonialObservanceReplacedBySunday ∧
    M.oldLawPrefiguredChristPassover ∧
    M.announcesEternalRestInGod
  h2176 :
    M.fulfillsNaturalMoralWorshipCommand ∧
    M.worshipIsOutwardVisiblePublicRegular ∧
    M.preservesRhythmOfCreatorRedeemerPraise
  h2177 :
    M.sundayEucharistHeartOfChurchLife ∧
    M.sundayForemostHolyDayOfObligation ∧
    (∀ d : UniversalHolyDay, M.observesUniversalHolyDay d)
  h2178 :
    M.apostolicAssemblyNotNeglected ∧
    M.fullLiturgicalParticipationUntilDismissal ∧
    M.dayGivenForPrayerRestAndJoy
  h2179 :
    M.parishStableCommunityUnderPastorAndBishop ∧
    (∀ fn : ParishFunction, M.parishPerformsFunction fn) ∧
    M.communalAssemblyPrayerSurpassesSolitaryHome
  h2180 : M.faithfulBoundToParticipateInMass ∧ M.catholicRiteSameDayOrVigilSatisfies
  h2181 :
    M.eucharistFoundationOfChristianPractice ∧
    M.excusedBySeriousReason .illness ∧
    M.excusedBySeriousReason .careOfInfants ∧
    M.dispensableByOwnPastor ∧
    M.deliberateFailureIsGraveSin
  h2182 : ∀ w : CommunalWitnessDimension, M.manifestsCommunalWitness w
  h2183 : ∀ alt : ImpossibilityAlternative, M.recommendsAlternativeWhenImpossible alt
  h2184 :
    M.humanLifeWorkRestRhythm ∧
    (∀ dim : LifeCultivationDimension, M.helpsEnjoyRestForDimension dim)
  h2185 :
    M.refrainFromHinderingWorkAndActivities ∧
    M.protectsWorshipJoyMercyAndRelaxation ∧
    M.restExcusedByNeed .familyNeed ∧
    M.restExcusedByNeed .importantSocialService ∧
    M.excusesMustNotFormPrejudicialHabits ∧
    M.charitySeeksLeisureAcceptsJustWork
  h2186 :
    M.mindfulOfPoorUnableToRest ∧
    (∀ p : SundaySanctificationPractice, M.sanctifiesByPractice p)
  h2187 :
    M.avoidUnnecessaryDemandsOnOthers ∧
    M.temperanceAvoidsLeisureExcesses ∧
    (∀ a : SocialDutyAgent, M.dutyHolderEnsuresRestAndWorship a)
  h2188 :
    M.seekLegalHolidayRecognitionRespectingLiberty ∧
    M.givePublicExampleAndDefendTraditions ∧
    M.requiredWorkLivedAsDayOfDeliverance
  -- Decoupled `personLedger` invariant: receiving Eucharist presupposes baptism
  eucharistImpliesBaptized :
    ∀ p : M.Person, M.personHasReceivedEucharist p = true → M.personIsBaptized p = true

/-! ## Section 4: Frozen *In Brief* `B63` Predicates (`CCC 2189..2195`) -/

/-- @provenance ccc_id=2189 span=0..131 register=R3_DEONTIC -/
structure InBrief2189_Core (M : CanonicalThirdCommandmentModel) : Prop where
  seventhDaySolemnRest : M.seventhDaySolemnRestHolyToLord
  thirdCommandmentRecallsHoliness : M.thirdCommandmentRecallsSabbathHoliness

/-- @provenance ccc_id=2189 span=0..131 register=R3_DEONTIC -/
structure InBrief2189_Full (M : CanonicalThirdCommandmentModel) : Prop
    extends InBrief2189_Core M where
  observeSabbathImperative : M.explicitObserveImperativeQuotedInBody

/-- @provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL -/
structure InBrief2190_Core (M : CanonicalThirdCommandmentModel) : Prop where
  sixDayCreationAndNewCreation :
    M.groundedInSixDayCreationAndSeventhRest ∧ M.eighthDaySymbolizesNewCreation
  ceremonialObservanceReplaced : M.ceremonialObservanceReplacedBySunday

/-- @provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL -/
structure InBrief2190_Full (M : CanonicalThirdCommandmentModel) : Prop
    extends InBrief2190_Core M where
  representsFirstCreationCompletion : M.sabbathRepresentsFirstCreationCompletion
  unqualifiedReplacementPhrase : M.summaryUnqualifiedReplacementClaim

/-- @provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL -/
structure InBrief2191 (M : CanonicalThirdCommandmentModel) : Prop where
  resurrectionOnEighthDay : M.christRoseOnFirstDay ∧ M.eighthDaySymbolizesNewCreation
  calledLordsDay : M.celebratedAsLordsDayForemostFeast

/-- @provenance ccc_id=2192 span=0..230 register=R3_DEONTIC -/
structure InBrief2192 (M : CanonicalThirdCommandmentModel) : Prop where
  foremostHolyDayOfObligation : M.sundayForemostHolyDayOfObligation
  boundToParticipateInMass : M.faithfulBoundToParticipateInMass

/-- @provenance ccc_id=2193 span=0..275 register=R3_DEONTIC -/
structure InBrief2193_Core (M : CanonicalThirdCommandmentModel) : Prop where
  abstainFromHinderingLabors : M.refrainFromHinderingWorkAndActivities
  protectsWorshipJoyAndRelaxation : M.protectsWorshipJoyMercyAndRelaxation

/-- @provenance ccc_id=2193 span=0..275 register=R3_DEONTIC -/
structure InBrief2193_Full (M : CanonicalThirdCommandmentModel) : Prop
    extends InBrief2193_Core M where
  abstainFromBusinessConcerns : M.refrainFromBusinessConcernsByName

/-- @provenance ccc_id=2194 span=0..159 register=R3_DEONTIC -/
structure InBrief2194_Core (M : CanonicalThirdCommandmentModel) : Prop where
  cultivatesAllFourDimensions :
    ∀ dim : LifeCultivationDimension, M.helpsEnjoyRestForDimension dim

/-- @provenance ccc_id=2194 span=0..159 register=R3_DEONTIC -/
structure InBrief2194_Full (M : CanonicalThirdCommandmentModel) : Prop
    extends InBrief2194_Core M where
  guaranteedAllowanceForAll : M.unconditionallyGuaranteesAllowance

/-- @provenance ccc_id=2195 span=0..119 register=R3_DEONTIC -/
structure InBrief2195 (M : CanonicalThirdCommandmentModel) : Prop where
  avoidUnnecessaryDemands : M.avoidUnnecessaryDemandsOnOthers

/--
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Joint *In Brief* `B63` summary predicate bundle (`CCC 2189..2195`).
-/
structure ThirdCommandmentInBriefPredicates (M : CanonicalThirdCommandmentModel) : Prop where
  ib2189 : InBrief2189_Full M
  ib2190 : InBrief2190_Full M
  ib2191 : InBrief2191 M
  ib2192 : InBrief2192 M
  ib2193 : InBrief2193_Full M
  ib2194 : InBrief2194_Full M
  ib2195 : InBrief2195 M

/-! ## Section 5: Direct & `IP`-Bridged `B63` Entailment Theorems -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Direct core of `CCC 2189` from `CCC 2168`.
-/
theorem body_directly_entails_inBrief2189_core
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2189_Core M :=
  { seventhDaySolemnRest := hB.h2168.2
    thirdCommandmentRecallsHoliness := hB.h2168.1 }

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
Full `CCC 2189` derived explicitly via `IP-2320`.
-/
theorem body_entails_inBrief2189
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (hip2320 : IP2320_HolinessRecallToObserveImperativeBridge
      M.thirdCommandmentRecallsSabbathHoliness
      M.seventhDaySolemnRestHolyToLord
      M.explicitObserveImperativeQuotedInBody) :
    InBrief2189_Full M :=
  { toInBrief2189_Core := body_directly_entails_inBrief2189_core M hB
    observeSabbathImperative :=
      hip2320.holinessRecallEntailsObserveImperative hB.h2168.1 hB.h2168.2 }

/--
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Direct core of `CCC 2190` from `CCC 2169, 2174, 2175`.
-/
theorem body_directly_entails_inBrief2190_core
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2190_Core M :=
  { sixDayCreationAndNewCreation := ⟨hB.h2169.1, hB.h2174.2.2.1⟩
    ceremonialObservanceReplaced := hB.h2175.2.2.1 }

/--
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
Full `CCC 2190` derived explicitly via `IP-2321` and `IP-2324`.
-/
theorem body_entails_inBrief2190
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (hip2321 : IP2321_CeremonialReplacementSummaryBridge
      M.ceremonialObservanceReplacedBySunday
      M.fulfillsNaturalMoralWorshipCommand
      M.summaryUnqualifiedReplacementClaim)
    (hip2324 : IP2324_SeventhDayRestRepresentsCompletionBridge
      M.groundedInSixDayCreationAndSeventhRest
      M.godBlessedAndHallowedSeventhDay
      M.sabbathRepresentsFirstCreationCompletion) :
    InBrief2190_Full M :=
  { toInBrief2190_Core := body_directly_entails_inBrief2190_core M hB
    representsFirstCreationCompletion :=
      hip2324.divineRestSignifiesCreationCompletion hB.h2169.1 hB.h2169.2
    unqualifiedReplacementPhrase :=
      hip2321.abbreviateReplacementWithoutAbrogatingMoral hB.h2175.2.2.1 hB.h2176.1 }

/--
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
Direct zero-bridge entailment of `CCC 2191` from `CCC 2174`.
-/
theorem body_directly_entails_inBrief2191
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2191 M :=
  { resurrectionOnEighthDay := ⟨hB.h2174.1, hB.h2174.2.2.1⟩
    calledLordsDay := hB.h2174.2.2.2 }

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
Direct zero-bridge entailment of `CCC 2192` from `CCC 2177` and `CCC 2180`.
-/
theorem body_directly_entails_inBrief2192
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2192 M :=
  { foremostHolyDayOfObligation := hB.h2177.2.1
    boundToParticipateInMass := hB.h2180.1 }

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Direct core of `CCC 2193` from `CCC 2185`.
-/
theorem body_directly_entails_inBrief2193_core
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2193_Core M :=
  { abstainFromHinderingLabors := hB.h2185.1
    protectsWorshipJoyAndRelaxation := hB.h2185.2.1 }

/--
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
Full `CCC 2193` derived explicitly via `IP-2322`.
-/
theorem body_entails_inBrief2193
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (hip2322 : IP2322_BusinessConcernsAsHinderingWorkBridge
      M.refrainFromHinderingWorkAndActivities
      M.refrainFromBusinessConcernsByName) :
    InBrief2193_Full M :=
  { toInBrief2193_Core := body_directly_entails_inBrief2193_core M hB
    abstainFromBusinessConcerns := hip2322.classifyBusinessConcernsAsHindering hB.h2185.1 }

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Direct core of `CCC 2194` from `CCC 2184`.
-/
theorem body_directly_entails_inBrief2194_core
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2194_Core M :=
  { cultivatesAllFourDimensions := hB.h2184.2 }

/--
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
Full `CCC 2194` derived explicitly via `IP-2323`.
-/
theorem body_entails_inBrief2194
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (hip2323 : IP2323_RestHelpingToAllowanceGuaranteeBridge
      (∀ dim : LifeCultivationDimension, M.helpsEnjoyRestForDimension dim)
      (∀ a : SocialDutyAgent, M.dutyHolderEnsuresRestAndWorship a)
      M.unconditionallyGuaranteesAllowance) :
    InBrief2194_Full M :=
  { toInBrief2194_Core := body_directly_entails_inBrief2194_core M hB
    guaranteedAllowanceForAll :=
      hip2323.enablingHelpAndDutyYieldAllowance hB.h2184.2 hB.h2187.2.2 }

/--
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Direct zero-bridge entailment of `CCC 2195` from `CCC 2187`.
-/
theorem body_directly_entails_inBrief2195
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    InBrief2195 M :=
  { avoidUnnecessaryDemands := hB.h2187.1 }

/--
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Joint entailment of all *In Brief* `B63` propositions (`2189..2195`) under
explicit cataloged premises `IP-2320 .. IP-2324`.
-/
theorem body_entails_thirdCommandment_inBrief
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (hip2320 : IP2320_HolinessRecallToObserveImperativeBridge
      M.thirdCommandmentRecallsSabbathHoliness
      M.seventhDaySolemnRestHolyToLord
      M.explicitObserveImperativeQuotedInBody)
    (hip2321 : IP2321_CeremonialReplacementSummaryBridge
      M.ceremonialObservanceReplacedBySunday
      M.fulfillsNaturalMoralWorshipCommand
      M.summaryUnqualifiedReplacementClaim)
    (hip2322 : IP2322_BusinessConcernsAsHinderingWorkBridge
      M.refrainFromHinderingWorkAndActivities
      M.refrainFromBusinessConcernsByName)
    (hip2323 : IP2323_RestHelpingToAllowanceGuaranteeBridge
      (∀ dim : LifeCultivationDimension, M.helpsEnjoyRestForDimension dim)
      (∀ a : SocialDutyAgent, M.dutyHolderEnsuresRestAndWorship a)
      M.unconditionallyGuaranteesAllowance)
    (hip2324 : IP2324_SeventhDayRestRepresentsCompletionBridge
      M.groundedInSixDayCreationAndSeventhRest
      M.godBlessedAndHallowedSeventhDay
      M.sabbathRepresentsFirstCreationCompletion) :
    ThirdCommandmentInBriefPredicates M :=
  { ib2189 := body_entails_inBrief2189 M hB hip2320
    ib2190 := body_entails_inBrief2190 M hB hip2321 hip2324
    ib2191 := body_directly_entails_inBrief2191 M hB
    ib2192 := body_directly_entails_inBrief2192 M hB
    ib2193 := body_entails_inBrief2193 M hB hip2322
    ib2194 := body_entails_inBrief2194 M hB hip2323
    ib2195 := body_directly_entails_inBrief2195 M hB }

/-! ## Section 6: Adjudicated Doctrinal Theorems (`CCC 2168..2188`) -/

/--
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Confirms Sabbath-to-Sunday ceremonial replacement with moral continuity,
eleven distinct universal holy days of obligation, and Catholic-rite vigil
boundaries.
-/
theorem adjudicated_sunday_structure_and_precept_rules :
    aspectStatusOnSunday .ceremonialForm = (true, false) ∧
    aspectStatusOnSunday .moralWorshipDuty = (false, true) ∧
    allUniversalHolyDays.length = 11 ∧
    allUniversalHolyDays.Nodup ∧
    satisfiesMassPrecept .sundayLordsDay .precedingEveningVigil .catholicRite = true ∧
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .nonCatholicRite = false ∧
    satisfiesMassPrecept .seventhDaySabbath .holyDayItself .catholicRite = false := by
  decide

/--
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
Unexcused deliberate absence classifies as mortal sin while serious excuse,
pastoral dispensation, or impossibility remove grave culpability and route
impossibility to Word/prayer alternatives.
-/
theorem adjudicated_mass_obligation_gravity_and_excusal
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    evaluateMassObligation false false false false true = .graveSinDeliberateNeglect ∧
    classifySinGravity (massAbsenceSinInput false false false true true) = .mortal ∧
    classifySinGravity (massAbsenceSinInput true false false true true) = .none ∧
    classifySinGravity (massAbsenceSinInput false true false true true) = .none ∧
    evaluateMassObligation false true false false true = .impossibleUseAlternative ∧
    (M.toKernelAct M.unexcusedSundayNeglectAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.excusedSundayAbsenceAct).evaluateObjective = .morallyGood :=
  ⟨rfl, rfl, rfl, rfl, rfl, hB.neglectActEvil, hB.excusedActGood⟩

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Valid Sunday Eucharist satisfies `Kernel.Sacramental` *ex opere operato*
independently of the celebrating minister's personal state of grace.
-/
theorem adjudicated_sunday_eucharist_ex_opere_operato
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M)
    (g : Bool) :
    (M.toSacramentalConfig M.sundayEucharistEvent).sacrament = .eucharist ∧
    ({ M.toSacramentalConfig M.sundayEucharistEvent with
         minister := { (M.toSacramentalConfig M.sundayEucharistEvent).minister with
           isInStateOfGrace := g } }).isValid = true := by
  refine ⟨hB.eucharistConfigIsEucharist, ?_⟩
  rw [valid_independent_of_minister_holiness]
  exact hB.eucharistConfigValid

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
Distinct moral law levels, sin gravities, and precept polarities underlie the
distinction between Old Covenant ceremonial form, New Law Sunday observance,
and works of mercy vs. hindering labor.
-/
theorem adjudicated_kernel_distinctions_and_mercy_rest
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    M.lawHierarchy.oldLaw ≠ M.lawHierarchy.newLaw ∧
    M.sinGravity.mortalSample ≠ M.sinGravity.venialSample ∧
    M.moralPreceptPolarity.negativeSample.polarity ≠
      M.moralPreceptPolarity.positiveSample.polarity ∧
    M.firstPerson ≠ M.secondPerson ∧
    forbiddenBySundayRest .laborHinderingWorshipOrRest = true ∧
    forbiddenBySundayRest .workOfMercy = false ∧
    forbiddenBySundayRest .justWorkFromCharityNecessity = false :=
  ⟨M.lawHierarchy.oldNeNew,
   M.sinGravity.distinctGravities,
   M.moralPreceptPolarity.distinctPolarities,
   hB.distinctPersons,
   rfl, rfl, rfl⟩

/-! ## Section 7: Lossless Projections to `BlindA.Pillar3.ThirdCommandment` -/

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Lossless covenant proclamation link anchored in `CCC 2170` and `CCC 2171`.
-/
def canonical_to_blindA_proclamation :
    FormalCCC.BlindA.Pillar3.ThirdCommandment.SabbathCovenantProclamationLink :=
  FormalCCC.BlindA.Pillar3.ThirdCommandment.canonicalCovenantProclamationWitness

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Lossless projection from the adjudicated `CanonicalThirdCommandmentModel` +
`CanonicalThirdCommandmentBody` into `BlindA`'s `ThirdCommandmentBody`.
-/
def canonical_to_blindA_body
    (M : CanonicalThirdCommandmentModel) (hB : CanonicalThirdCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.ThirdCommandment.ThirdCommandmentBody :=
  { lawHierarchy := M.lawHierarchy
    sinGravity := M.sinGravity
    preceptPolarity := M.moralPreceptPolarity
    thirdCommandmentRecallsSabbathHoliness := M.thirdCommandmentRecallsSabbathHoliness
    seventhDaySolemnRestHolyToLord := M.seventhDaySolemnRestHolyToLord
    explicitObserveImperativeQuotedInBody := M.explicitObserveImperativeQuotedInBody
    groundedInSixDayCreationAndSeventhRest := M.groundedInSixDayCreationAndSeventhRest
    godBlessedAndHallowedSeventhDay := M.godBlessedAndHallowedSeventhDay
    divineActionModelsHumanRest := M.divineActionModelsHumanRest
    haltsWorkSoOthersEspeciallyPoorRefreshed := M.haltsWorkSoOthersEspeciallyPoorRefreshed
    protestsServitudeOfWorkAndMoneyWorship := M.protestsServitudeOfWorkAndMoneyWorship
    jesusRespectsSabbathHoliness := M.jesusRespectsSabbathHoliness
    sabbathMadeForManNotManForSabbath := M.sabbathMadeForManNotManForSabbath
    orientedToGoodMercyAndDivineHonor := M.orientedToGoodMercyAndDivineHonor
    sonOfManLordOfSabbath := M.sonOfManLordOfSabbath
    christRoseOnFirstDay := M.christRoseOnFirstDay
    firstDayRecallsFirstCreation := M.firstDayRecallsFirstCreation
    eighthDaySymbolizesNewCreation := M.eighthDaySymbolizesNewCreation
    celebratedAsLordsDayForemostFeast := M.celebratedAsLordsDayForemostFeast
    sundayExpresslyDistinctFromSabbath := M.sundayExpresslyDistinctFromSabbath
    sundayFollowsSabbathChronologically := M.sundayFollowsSabbathChronologically
    ceremonialObservanceReplacedBySunday := M.ceremonialObservanceReplacedBySunday
    oldLawPrefiguredChristPassover := M.oldLawPrefiguredChristPassover
    announcesEternalRestInGod := M.announcesEternalRestInGod
    summaryUnqualifiedReplacementClaim := M.summaryUnqualifiedReplacementClaim
    fulfillsNaturalMoralWorshipCommand := M.fulfillsNaturalMoralWorshipCommand
    worshipIsOutwardVisiblePublicRegular := M.worshipIsOutwardVisiblePublicRegular
    preservesRhythmOfCreatorRedeemerPraise := M.preservesRhythmOfCreatorRedeemerPraise
    sundayEucharistHeartOfChurchLife := M.sundayEucharistHeartOfChurchLife
    sundayForemostHolyDayOfObligation := M.sundayForemostHolyDayOfObligation
    observesUniversalHolyDay := M.observesUniversalHolyDay
    apostolicAssemblyNotNeglected := M.apostolicAssemblyNotNeglected
    fullLiturgicalParticipationUntilDismissal := M.fullLiturgicalParticipationUntilDismissal
    dayGivenForPrayerRestAndJoy := M.dayGivenForPrayerRestAndJoy
    parishStableCommunityUnderPastorAndBishop := M.parishStableCommunityUnderPastorAndBishop
    parishPerformsFunction := M.parishPerformsFunction
    communalAssemblyPrayerSurpassesSolitaryHome := M.communalAssemblyPrayerSurpassesSolitaryHome
    faithfulBoundToParticipateInMass := M.faithfulBoundToParticipateInMass
    catholicRiteSameDayOrVigilSatisfies := M.catholicRiteSameDayOrVigilSatisfies
    eucharistFoundationOfChristianPractice := M.eucharistFoundationOfChristianPractice
    excusedBySeriousReason := M.excusedBySeriousReason
    dispensableByOwnPastor := M.dispensableByOwnPastor
    deliberateFailureIsGraveSin := M.deliberateFailureIsGraveSin
    manifestsCommunalWitness := M.manifestsCommunalWitness
    recommendsAlternativeWhenImpossible := M.recommendsAlternativeWhenImpossible
    humanLifeWorkRestRhythm := M.humanLifeWorkRestRhythm
    helpsEnjoyRestForDimension := M.helpsEnjoyRestForDimension
    unconditionallyGuaranteesAllowance := M.unconditionallyGuaranteesAllowance
    refrainFromHinderingWorkAndActivities := M.refrainFromHinderingWorkAndActivities
    refrainFromBusinessConcernsByName := M.refrainFromBusinessConcernsByName
    protectsWorshipJoyMercyAndRelaxation := M.protectsWorshipJoyMercyAndRelaxation
    restExcusedByNeed := M.restExcusedByNeed
    excusesMustNotFormPrejudicialHabits := M.excusesMustNotFormPrejudicialHabits
    charitySeeksLeisureAcceptsJustWork := M.charitySeeksLeisureAcceptsJustWork
    mindfulOfPoorUnableToRest := M.mindfulOfPoorUnableToRest
    sanctifiesByPractice := M.sanctifiesByPractice
    avoidUnnecessaryDemandsOnOthers := M.avoidUnnecessaryDemandsOnOthers
    temperanceAvoidsLeisureExcesses := M.temperanceAvoidsLeisureExcesses
    dutyHolderEnsuresRestAndWorship := M.dutyHolderEnsuresRestAndWorship
    seekLegalHolidayRecognitionRespectingLiberty := M.seekLegalHolidayRecognitionRespectingLiberty
    givePublicExampleAndDefendTraditions := M.givePublicExampleAndDefendTraditions
    requiredWorkLivedAsDayOfDeliverance := M.requiredWorkLivedAsDayOfDeliverance
    h2168 := hB.h2168
    h2169 := hB.h2169
    h2172 := hB.h2172
    h2173 := hB.h2173
    h2174 := hB.h2174
    h2175 := hB.h2175
    h2176 := hB.h2176
    h2177 := hB.h2177
    h2178 := hB.h2178
    h2179 := hB.h2179
    h2180 := hB.h2180
    h2181 := hB.h2181
    h2182 := hB.h2182
    h2183 := hB.h2183
    h2184 := hB.h2184
    h2185 := hB.h2185
    h2186 := hB.h2186
    h2187 := hB.h2187
    h2188 := hB.h2188
    hKernelCanonical := ⟨hB.lawHierarchyCanonical, hB.sinGravityCanonical, hB.preceptPolarityCanonical⟩ }

end FormalCCC.Adjudicated.Pillar3.ThirdCommandment
