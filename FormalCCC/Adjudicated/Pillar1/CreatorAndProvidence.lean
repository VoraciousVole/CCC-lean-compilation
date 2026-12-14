import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.CreatorAndProvidence
import FormalCCC.BlindB.Pillar1.CreatorAndProvidence
import FormalCCC.ImplicitPremises.Pillar1.CreatorAndProvidence

/-!
Adjudicated canonical formalization of Cluster `P1_11_CreatorAndProvidence`
(`CCC 279..324`, Tier 1, `inBriefBlock_09` / `B09`):
- Locks `CanonicalCreatorAndProvidenceModel`, `CanonicalCreatorAndProvidenceBody`
  (`CCC 279..314`), and `CreatorAndProvidenceInBriefPredicates` (`CCC 315..324`).
- Unifies Track A (`OriginWorldviewKind`, `GenesisBeginningTruth`, `ExNihiloPowerCorollary`,
  and quantified `CreatureAgent`) with Track B (`RivalOriginError`, `GenesisCatecheticalTruth`,
  `CreativeTrinitarianRole`, `CreationTranscendentalShare`, `HumanCooperationMode`,
  `HumanFreedom`, and `GraceFreeWillCooperation`).
- Anchors all `4` `R4_PASTORAL` paragraphs (`281, 305, 313, 322`) non-vacuously via
  `Kernel.Pastoral` (`PastoralAnchor`, `TypologicalPrefiguration` for `281`, and
  `LiturgicalPrayerAnchor` for `305, 313, 322`) over `p1Chunk05` and `p1Chunk06`.
- Proves direct entailment of `InBrief323` (`0` bridges), direct Body cores for
  `317, 321`, and audited *In Brief* entailments isolating `IP-1220 .. IP-1228`
  (preserving Track B's stricter non-smoothing boundary on `CCC 321` via `IP-1226`).
- Proves full dual-blind equivalence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CreatorAndProvidence
open FormalCCC.BlindA.Pillar1.CreatorAndProvidence
  (OriginWorldviewKind isOrthodoxOriginAccount GenesisBeginningTruth ExNihiloPowerCorollary)
open FormalCCC.BlindB.Pillar1.CreatorAndProvidence
  (RivalOriginError GenesisCatecheticalTruth CreativeTrinitarianRole
   CreationTranscendentalShare HumanCooperationMode)

/-! ## Section 1: Cluster & `B09` Alignment, Enum Bijections, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Complete ordered list of all `46` structural `ParagraphNode`s (`CCC 279..324`) in `P1_11`.
-/
def adjCreatorNodes : List ParagraphNode :=
  p1Chunk05.drop 28 ++ p1Chunk06.take 24

/-- @provenance ccc_id=281 span=0..366 register=R4_PASTORAL -/
def adjNode281 : ParagraphNode := p1Chunk05[30]'(by decide)
/-- @provenance ccc_id=305 span=0..361 register=R4_PASTORAL -/
def adjNode305 : ParagraphNode := p1Chunk06[4]'(by decide)
/-- @provenance ccc_id=313 span=0..838 register=R4_PASTORAL -/
def adjNode313 : ParagraphNode := p1Chunk06[12]'(by decide)
/-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
def adjNode322 : ParagraphNode := p1Chunk06[21]'(by decide)

/-- @provenance ccc_id=281 span=0..366 register=R4_PASTORAL -/
def adjPastoralAnchor_281 : PastoralAnchor :=
  { node := adjNode281
    span := { cccId := 281, spanStart := 0, spanEnd := 366, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=281 span=0..366 register=R4_PASTORAL -/
def adjTypologicalAnchor_281 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_281
    figureKind := .creationWaters
    fulfillmentCccIds := [280, 1095]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=305 span=0..361 register=R4_PASTORAL -/
def adjPastoralAnchor_305 : PastoralAnchor :=
  { node := adjNode305
    span := { cccId := 305, spanStart := 0, spanEnd := 361, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=305 span=0..361 register=R4_PASTORAL -/
def adjLiturgicalAnchor_305 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_305
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=313 span=0..838 register=R4_PASTORAL -/
def adjPastoralAnchor_313 : PastoralAnchor :=
  { node := adjNode313
    span := { cccId := 313, spanStart := 0, spanEnd := 838, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=313 span=0..838 register=R4_PASTORAL -/
def adjLiturgicalAnchor_313 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_313
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
def adjPastoralAnchor_322 : PastoralAnchor :=
  { node := adjNode322
    span := { cccId := 322, spanStart := 0, spanEnd := 211, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
def adjLiturgicalAnchor_322 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_322
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Canonical list of all `4` `R4_PASTORAL` structural anchors in `P1_11_CreatorAndProvidence`.
-/
def adjCreatorPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_281, adjPastoralAnchor_305, adjPastoralAnchor_313, adjPastoralAnchor_322]

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Structural alignment verifying `inBriefBlock_09` (`B09`), `46` consecutive IDs (`279..324`),
`42 R1_ONTOLOGY` and `4 R4_PASTORAL` paragraphs, and node validity across all nodes.
-/
theorem adjudicated_inBriefBlock_B09_aligned :
    inBriefBlock_09.blockId = "B09" ∧
    inBriefBlock_09.pillar = 1 ∧
    blockValid inBriefBlock_09 = true ∧
    inBriefBlock_09.isCrossArticle = false ∧
    inBriefBlock_09.bodyIds = List.range' 279 36 ∧
    inBriefBlock_09.inBriefIds = [315, 316, 317, 318, 319, 320, 321, 322, 323, 324] ∧
    adjCreatorNodes.length = 46 ∧
    adjCreatorNodes.map (·.cccId) = inBriefBlock_09.bodyIds ++ inBriefBlock_09.inBriefIds ∧
    adjCreatorNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 42 ∧
    adjCreatorNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 ∧
    adjCreatorNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Non-vacuous verification of all `4` `R4_PASTORAL` anchors (`281, 305, 313, 322`),
bounded character spans, secondary registers, `B09` summary linkage, typological
link (`281`), and Scriptural prayer anchors (`305, 313, 322`).
-/
theorem adjudicated_creator_pastoral_anchors_verified :
    adjCreatorPastoralAnchors.length = 4 ∧
    adjCreatorPastoralAnchors.map (fun pa => pa.node.cccId) = [281, 305, 313, 322] ∧
    (adjCreatorPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjCreatorPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjNode281.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    adjNode305.secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    adjNode313.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode322.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode281.summarizedByInBriefIds = inBriefBlock_09.inBriefIds ∧
    adjNode305.summarizedByInBriefIds = inBriefBlock_09.inBriefIds ∧
    adjNode313.summarizedByInBriefIds = inBriefBlock_09.inBriefIds ∧
    adjNode322.isInBrief = true ∧
    adjTypologicalAnchor_281.fulfillmentCccIds = [280, 1095] ∧
    [adjLiturgicalAnchor_305.anchor.node.cccId,
     adjLiturgicalAnchor_313.anchor.node.cccId,
     adjLiturgicalAnchor_322.anchor.node.cccId] = [305, 313, 322] := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pa hmem
  exact ⟨(PastoralAnchor.cccId_in_bounds pa).1,
         (PastoralAnchor.cccId_in_bounds pa).2,
         pa.matches_node_id,
         (pa.span_bounded).1,
         (pa.span_bounded).2,
         pa.isPastoral⟩

/-! ### Enum Maps Between Blind Track A and Blind Track B -/

def rivalOriginToA : RivalOriginError → OriginWorldviewKind
  | .pantheism => .pantheism
  | .necessaryEmanation => .necessaryEmanation
  | .manichaeanDualism => .manichaeanDualism
  | .antiMaterialGnosticism => .gnosticAntiMatter
  | .absenteeDeism => .deistWatchmaker
  | .eternalMatterMaterialism => .eternalMaterialism

theorem rivalOriginToA_isOrthodox_false (e : RivalOriginError) :
    isOrthodoxOriginAccount (rivalOriginToA e) = false := by
  cases e <;> rfl

theorem originAToRival_cover (w : OriginWorldviewKind)
    (hbad : isOrthodoxOriginAccount w = false) :
    ∃ e : RivalOriginError, rivalOriginToA e = w := by
  cases w
  · simp [isOrthodoxOriginAccount] at hbad
  · exact ⟨.pantheism, rfl⟩
  · exact ⟨.necessaryEmanation, rfl⟩
  · exact ⟨.manichaeanDualism, rfl⟩
  · exact ⟨.antiMaterialGnosticism, rfl⟩
  · exact ⟨.absenteeDeism, rfl⟩
  · exact ⟨.eternalMatterMaterialism, rfl⟩

def genesisTruthAToB : GenesisBeginningTruth → GenesisCatecheticalTruth
  | .divineOriginAndEnd => .originAndEndInGod
  | .cosmicOrderAndGoodness => .cosmicOrderAndGoodness
  | .humanVocation => .humanVocation
  | .dramaOfSin => .sinDramaAndSalvationHope
  | .promiseOfSalvation => .sinDramaAndSalvationHope

/-! ## Section 2: Frozen Canonical Structures -/

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=282 span=0..558 register=R1_ONTOLOGY
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Canonical adjudicated model for `P1_11_CreatorAndProvidence` (`CCC 279..324`),
unifying Track A (`OriginWorldviewKind`, `GenesisBeginningTruth`, `ExNihiloPowerCorollary`,
`CreatureAgent`) and Track B (`CreativeTrinitarianRole`, `HumanCooperationMode`,
`CreationTranscendentalShare`, `HumanFreedom`, `GraceFreeWillCooperation`) over
`Kernel.Ontology`, `Kernel.CreedExt`, and `Kernel.Pastoral`, while leaving uncovered
*In Brief* bridge targets (`IP-1220 .. IP-1228`) outside `CanonicalCreatorAndProvidenceBody`.
-/
structure CanonicalCreatorAndProvidenceModel where
  -- Kernel ontological & theological carriers
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSubject : analogical.Entity
  creatureSubject : analogical.Entity
  creationGoodness : CreationGoodness
  privatioBoni : PrivatioBoni
  primaryCause : PrimaryCausality
  secondaryAgent : SecondaryCausality
  humanFreedom : HumanFreedom
  graceCoop : GraceFreeWillCooperation
  creationOp : trinity.OperationAdExtra
  -- Distinct domain carriers (|D| > 1)
  CreatureAgent : Type
  isCreatureAgent : CreatureAgent → Prop
  isHumanAgent : CreatureAgent → Prop
  humanImpliesCreature : ∀ a : CreatureAgent, isHumanAgent a → isCreatureAgent a
  sustainedAtEveryMoment : CreatureAgent → Prop
  actsWithCreatedEfficacy : CreatureAgent → Prop
  freelyCollaboratesInProvidence : CreatureAgent → Prop
  vanishesIfSeveredFromCreator : CreatureAgent → Prop
  OntologicalPrinciple : Type
  transcendentCreator : OntologicalPrinciple
  createdUniverse : OntologicalPrinciple
  EvilCategory : Type
  physicalDefect : EvilCategory
  moralSin : EvilCategory
  -- Verified `R4_PASTORAL` structural anchors (`281, 305, 313, 322`)
  pastoral281 : PastoralAnchor
  pastoral305 : PastoralAnchor
  pastoral313 : PastoralAnchor
  pastoral322 : PastoralAnchor
  -- Creation catechesis & rival origin theories (`279..280, 282..289`)
  worldviewHeld : OriginWorldviewKind → Prop
  genesisTruthAffirmed : GenesisBeginningTruth → Prop
  /-- @provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY -/
  creedConfessesAlmightyMakerOfSeenAndUnseen : Prop
  expositionOrderCreatorCreationFallRedemption : Prop
  /-- @provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY -/
  creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist : Prop
  christMysteryIlluminatesCreation : Prop
  /-- @provenance ccc_id=282 span=0..558 register=R1_ONTOLOGY -/
  originAndDestinyInseparableDecidingLifeDirection : Prop
  /-- @provenance ccc_id=283 span=0..666 register=R1_ONTOLOGY -/
  empiricalScienceEnrichesWonderAndGratitude : Prop
  /-- @provenance ccc_id=284 span=0..615 register=R1_ONTOLOGY -/
  meaningOfOriginAndEvilTranscendNaturalScience : Prop
  transcendentWisdomVsBlindChance : Prop
  raisesEvilAndLiberationQuestion : Prop
  /-- @provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY -/
  originInquiryUniversallyHuman : Prop
  /-- @provenance ccc_id=286 span=0..507 register=R1_ONTOLOGY -/
  naturalReasonCertaintyConfirmedAndEnlightenedByFaith : Prop
  reasonOftenObscuredByError : Prop
  /-- @provenance ccc_id=287 span=0..578 register=R1_ONTOLOGY -/
  progressiveRevelationToIsraelCreatorOfAllPeoples : Prop
  /-- @provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY -/
  firstStepTowardCovenantAndUniversalLoveWitness : Prop
  creationInseparableFromCovenant : Prop
  /-- @provenance ccc_id=289 span=0..678 register=R1_ONTOLOGY -/
  genesis1To3PrincipalCatecheticalSource : Prop
  readInLightOfChristAndTradition : Prop
  -- Trinitarian *ex nihilo* creation, glory, and order (`290..299`)
  /-- @provenance ccc_id=298 span=0..428 register=R1_ONTOLOGY -/
  corollaryAffirmed : ExNihiloPowerCorollary → Prop
  trinitarianRolesActive : CreativeTrinitarianRole → Prop
  /-- @provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY -/
  eternalGodGaveBeginningToAllOutsideSelf : Prop
  godAloneSubjectOfBara : Prop
  totalityDependsOnCreator : Prop
  /-- @provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY -/
  ntRevealsCreationThroughWordAndSpirit : Prop
  sonUpholdsAndHoldsAllTogether : Prop
  spiritIsCreatorGiverOfLife : Prop
  /-- @provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY -/
  creationIsCommonWorkOfTrinity : Prop
  sonAndSpiritAsFathersHands : Prop
  /-- @provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY -/
  worldMadeForGodsGlory : Prop
  notToIncreaseOwnBeatitudeOrAttainPerfection : Prop
  manifestsGoodnessInSpiritualAndCorporealOrders : Prop
  /-- @provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY -/
  gloryIsCommunicationOfGoodness : Prop
  filialAdoptionAndLivingHumanVision : Prop
  gloryAssuredSimultaneouslyWithFilialBeatitude : Prop
  /-- @provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY -/
  createdByFreeWillAndWisdomNotNecessityFateChance : Prop
  creaturesShareBeingWisdomGoodness : Prop
  /-- @provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY -/
  needsNoPreexistentMatterOrHelpNorEmanation : Prop
  notNecessaryEmanationFromSubstance : Prop
  /-- @provenance ccc_id=297 span=0..706 register=R1_ONTOLOGY -/
  exNihiloGroundsMartyrResurrectionHope : Prop
  /-- @provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY -/
  creationOrderedByMeasureNumberWeight : Prop
  addressedToHumanImagoDei : Prop
  everyCreatedNatureIncludingBodyGood : Prop
  -- Transcendence, conservation, providence, and cooperation (`300..308`)
  cooperationModesActive : HumanCooperationMode → Prop
  /-- @provenance ccc_id=300 span=0..415 register=R1_ONTOLOGY -/
  infinitelyGreaterYetPresentToInmostBeing : Prop
  /-- @provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY -/
  godSustainsInBeingAtEveryMoment : Prop
  neverAbandonsCreationToItself : Prop
  /-- @provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY -/
  providenceDispositionsGuideToPerfection : Prop
  encompassesFutureFreeCreatureActs : Prop
  /-- @provenance ccc_id=303 span=0..567 register=R1_ONTOLOGY -/
  concreteImmediateSolicitudeAndHistorySovereignty : Prop
  /-- @provenance ccc_id=304 span=0..392 register=R1_ONTOLOGY -/
  scripturalDirectAttributionTeachesPrimacyAndTrust : Prop
  /-- @provenance ccc_id=305 span=0..361 register=R4_PASTORAL -/
  childlikeAbandonmentToFather : Prop
  /-- @provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY -/
  cooperationTokenOfGoodnessNotWeakness : Prop
  creaturesGrantedDignityOfRealCausality : Prop
  /-- @provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY -/
  humanStewardshipAndDeliberateCooperation : Prop
  /-- @provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY -/
  firstCauseOperatesInAndThroughSecondary : Prop
  dependenceEnhancesCreatureDignity : Prop
  withoutCreatorCreatureVanishes : Prop
  graceRequiredForUltimateEnd : Prop
  liturgicalCreationReadingsWitness : Prop
  -- Problem of evil & providential triumph (`309..314`)
  evilPermitted : EvilSpecies → Prop
  evilCalledGood : EvilSpecies → Prop
  /-- @provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY -/
  wholeChristianFaithAnswersEvilQuestion : Prop
  consentInvitedYetFreeRefusalPossible : Prop
  /-- @provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY -/
  omnipotenceCouldAlwaysMakeBetter : Prop
  wisdomWilledJourneyingCosmosWithBecoming : Prop
  physicalEvilAccompaniesBecomingUntilPerfection : Prop
  /-- @provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY -/
  moralEvilFromFreeChoiceDefect : Prop
  moralEvilIncommensurablyWorseThanPhysical : Prop
  godNeverCauseOfMoralEvil : Prop
  permitsToRespectFreedomAndDrawGood : Prop
  /-- @provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY -/
  providenceDrawsGoodFromEvilConsequences : Prop
  crossOfChristSupremeRedemptionFromGreatestEvil : Prop
  evilNeverBecomesGood : Prop
  /-- @provenance ccc_id=313 span=0..838 register=R4_PASTORAL -/
  saintsConfirmAllWorksForGood : Prop
  /-- @provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY -/
  godMasterOfWorldAndHistory : Prop
  fullWaysKnownOnlyInFaceToFaceSabbathRest : Prop
  -- Unassumed *In Brief* bridge targets (`315..322, 324`)
  /-- @provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY -/
  proclaimsPlanOfLovingGoodness : Prop
  /-- @provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY -/
  creationAppropriatedToFather : Prop
  /-- @provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY -/
  trinityOneIndivisiblePrincipleOfCreation : Prop
  /-- @provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY -/
  createdDirectlyWithoutIntermediary : Prop
  /-- @provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY -/
  noCreatureHasInfinitePowerToCreate_DS3624 : Prop
  /-- @provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY -/
  createMeansGivingBeingOutOfNothing : Prop
  /-- @provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY -/
  creaturesShareTruthGoodnessBeautyGlory : CreationTranscendentalShare → Prop
  /-- @provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY -/
  conservedThroughWordHeb1_3AndSpirit : Prop
  /-- @provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY -/
  guidesAllCreaturesWithWisdomAndLoveToUltimateEnd : Prop
  /-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
  christFilialTrustInFather : Prop
  /-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
  peterExhortsCastingAnxieties_1Pet5_7 : Prop
  /-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
  permissionOfPhysicalAndMoralEvilIsMystery : Prop
  /-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
  illuminatedByChristWhoDiedAndRoseToVanquishEvil : Prop
  /-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
  permitsOnlyToDrawGoodFromEvil : Prop
  /-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
  waysKnownFullyInEternalLife : Prop

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=281 span=0..366 register=R4_PASTORAL
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=313 span=0..838 register=R4_PASTORAL
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 279..314` (`inBriefBlock_09.bodyIds`)
plus structural `R4_PASTORAL` anchor validation (`281, 305, 313, 322`), without
smoothing any uncovered *In Brief* bridge (`IP-1220 .. IP-1228`).
-/
structure CanonicalCreatorAndProvidenceBody (M : CanonicalCreatorAndProvidenceModel) : Prop where
  -- Carriers & Kernel integrity
  creatorDistinctFromWorld : M.transcendentCreator ≠ M.createdUniverse
  evilCategoriesDistinct : M.physicalDefect ≠ M.moralSin
  isCreatorWitness : M.analogical.isCreator M.divineSubject
  isCreatureWitness : M.analogical.isCreature M.creatureSubject
  creatorAnalogicalGood : M.analogical.analogicallyGood M.divineSubject
  -- Catechesis & origin worldviews (`279..280, 282..289`)
  creedAndChristologicalTelos :
    M.creedConfessesAlmightyMakerOfSeenAndUnseen ∧
    M.expositionOrderCreatorCreationFallRedemption ∧
    M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist ∧
    M.christMysteryIlluminatesCreation
  originEndAndScienceDistinction :
    M.originAndDestinyInseparableDecidingLifeDirection ∧
    M.empiricalScienceEnrichesWonderAndGratitude ∧
    M.meaningOfOriginAndEvilTranscendNaturalScience ∧
    M.transcendentWisdomVsBlindChance ∧
    M.raisesEvilAndLiberationQuestion
  worldviewOrthodoxyAndRejection :
    M.worldviewHeld .christianCreationExNihilo ∧
    (∀ w : OriginWorldviewKind, isOrthodoxOriginAccount w = false → ¬ M.worldviewHeld w) ∧
    M.originInquiryUniversallyHuman
  reasonFaithCovenantAndGenesis :
    M.naturalReasonCertaintyConfirmedAndEnlightenedByFaith ∧
    M.reasonOftenObscuredByError ∧
    M.progressiveRevelationToIsraelCreatorOfAllPeoples ∧
    M.firstStepTowardCovenantAndUniversalLoveWitness ∧
    M.creationInseparableFromCovenant ∧
    M.genesis1To3PrincipalCatecheticalSource ∧
    (∀ t : GenesisBeginningTruth, M.genesisTruthAffirmed t) ∧
    M.readInLightOfChristAndTradition
  -- Trinitarian *ex nihilo* creation, glory, and order (`290..299`)
  eternalExNihiloCreation :
    M.eternalGodGaveBeginningToAllOutsideSelf ∧
    M.godAloneSubjectOfBara ∧
    M.totalityDependsOnCreator ∧
    M.primaryCause.creator = M.creatorProfile ∧
    M.primaryCause.exNihilo = true ∧
    M.creatorProfile.isEternal = true ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true
  trinitarianCreativeOperation :
    M.ntRevealsCreationThroughWordAndSpirit ∧
    M.sonUpholdsAndHoldsAllTogether ∧
    M.spiritIsCreatorGiverOfLife ∧
    M.creationIsCommonWorkOfTrinity ∧
    M.sonAndSpiritAsFathersHands ∧
    (∀ r : CreativeTrinitarianRole, M.trinitarianRolesActive r) ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.trinity.actsAdExtra M.trinity.father M.creationOp ∧
    M.trinity.actsAdExtra M.trinity.son M.creationOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.creationOp ∧
    (∀ h1 h2 op, M.trinity.actsAdExtra h1 op ↔ M.trinity.actsAdExtra h2 op)
  gloryFreedomAndCorollaries :
    M.worldMadeForGodsGlory ∧
    M.notToIncreaseOwnBeatitudeOrAttainPerfection ∧
    M.manifestsGoodnessInSpiritualAndCorporealOrders ∧
    M.gloryIsCommunicationOfGoodness ∧
    M.filialAdoptionAndLivingHumanVision ∧
    M.gloryAssuredSimultaneouslyWithFilialBeatitude ∧
    M.createdByFreeWillAndWisdomNotNecessityFateChance ∧
    M.creaturesShareBeingWisdomGoodness ∧
    M.needsNoPreexistentMatterOrHelpNorEmanation ∧
    M.notNecessaryEmanationFromSubstance ∧
    M.exNihiloGroundsMartyrResurrectionHope ∧
    (∀ c : ExNihiloPowerCorollary, M.corollaryAffirmed c)
  wisdomOrderAndGoodness :
    M.creationOrderedByMeasureNumberWeight ∧
    M.addressedToHumanImagoDei ∧
    M.everyCreatedNatureIncludingBodyGood ∧
    M.creationGoodness.isCanonical = true ∧
    M.creationGoodness.primaryCause = M.primaryCause ∧
    M.creationGoodness.orderedByDivineWisdom = true ∧
    M.creationGoodness.everyCreatedNatureGood = true ∧
    M.creationGoodness.inStateOfJourneying = true
  -- Transcendence, conservation, providence, and cooperation (`300..308`)
  transcendenceAndConservation :
    M.infinitelyGreaterYetPresentToInmostBeing ∧
    M.primaryCause.sustainsInBeing = true ∧
    M.godSustainsInBeingAtEveryMoment ∧
    M.neverAbandonsCreationToItself ∧
    (∀ a : M.CreatureAgent, M.isCreatureAgent a → M.sustainedAtEveryMoment a)
  providenceGovernanceAndTrust :
    M.providenceDispositionsGuideToPerfection ∧
    M.encompassesFutureFreeCreatureActs ∧
    M.concreteImmediateSolicitudeAndHistorySovereignty ∧
    M.scripturalDirectAttributionTeachesPrimacyAndTrust
  secondaryCausalityAndGraceCooperation :
    M.cooperationTokenOfGoodnessNotWeakness ∧
    M.creaturesGrantedDignityOfRealCausality ∧
    M.secondaryAgent.sustainedByPrimary = true ∧
    M.secondaryAgent.genuineCreatedEfficacy = true ∧
    M.secondaryAgent.autonomousWithinCreatedOrder = true ∧
    M.humanStewardshipAndDeliberateCooperation ∧
    (∀ m : HumanCooperationMode, M.cooperationModesActive m) ∧
    (∀ a : M.CreatureAgent, M.isHumanAgent a →
      M.actsWithCreatedEfficacy a ∧ M.freelyCollaboratesInProvidence a) ∧
    M.firstCauseOperatesInAndThroughSecondary ∧
    M.dependenceEnhancesCreatureDignity ∧
    M.withoutCreatorCreatureVanishes ∧
    M.primaryCause.movesWithoutViolatingFreedom = true ∧
    (∀ a : M.CreatureAgent, M.isCreatureAgent a → M.vanishesIfSeveredFromCreator a) ∧
    M.graceRequiredForUltimateEnd ∧
    M.humanFreedom.isAuthenticExercise = true ∧
    M.graceCoop.isAuthenticMerit = true
  -- Mystery of evil & providential triumph (`309..312, 314`)
  evilAndProvidenceTheodicy :
    M.wholeChristianFaithAnswersEvilQuestion ∧
    M.consentInvitedYetFreeRefusalPossible ∧
    M.omnipotenceCouldAlwaysMakeBetter ∧
    M.wisdomWilledJourneyingCosmosWithBecoming ∧
    M.physicalEvilAccompaniesBecomingUntilPerfection ∧
    M.evilPermitted .physicalEvil ∧
    M.evilPermitted .moralEvil ∧
    M.moralEvilFromFreeChoiceDefect ∧
    M.moralEvilIncommensurablyWorseThanPhysical ∧
    M.godNeverCauseOfMoralEvil ∧
    M.permitsToRespectFreedomAndDrawGood ∧
    M.privatioBoni.evilOrigin = .privationOfDueGood ∧
    M.privatioBoni.godIsAuthorOfMoralEvil = false ∧
    M.privatioBoni.providenceDrawsGoodFromEvil = true ∧
    M.providenceDrawsGoodFromEvilConsequences ∧
    M.crossOfChristSupremeRedemptionFromGreatestEvil ∧
    M.evilNeverBecomesGood ∧
    (∀ s : EvilSpecies, ¬ M.evilCalledGood s) ∧
    M.godMasterOfWorldAndHistory ∧
    M.fullWaysKnownOnlyInFaceToFaceSabbathRest
  -- Verified `R4_PASTORAL` structural anchors (`281, 305, 313, 322`)
  pastoralAnchorsIntact :
    M.pastoral281.node.cccId = 281 ∧
    M.pastoral281.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral281.span.cccId = 281 ∧
    M.pastoral281.span.spanEnd ≤ M.pastoral281.node.charLength ∧
    M.liturgicalCreationReadingsWitness ∧
    M.pastoral305.node.cccId = 305 ∧
    M.pastoral305.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral305.span.cccId = 305 ∧
    M.pastoral305.span.spanEnd ≤ M.pastoral305.node.charLength ∧
    M.childlikeAbandonmentToFather ∧
    M.pastoral313.node.cccId = 313 ∧
    M.pastoral313.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral313.span.cccId = 313 ∧
    M.pastoral313.span.spanEnd ≤ M.pastoral313.node.charLength ∧
    M.saintsConfirmAllWorksForGood ∧
    M.pastoral322.node.cccId = 322 ∧
    M.pastoral322.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral322.span.cccId = 322 ∧
    M.pastoral322.span.spanEnd ≤ M.pastoral322.node.charLength

/-! ### Locked *In Brief* Target Predicates (`CCC 315..324`) -/

/-- @provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY -/
def InBrief315 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.firstStepTowardCovenantAndUniversalLoveWitness ∧
  M.createdByFreeWillAndWisdomNotNecessityFateChance ∧
  M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist ∧
  M.proclaimsPlanOfLovingGoodness

/-- @provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY -/
def InBrief316 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.creedConfessesAlmightyMakerOfSeenAndUnseen ∧
  M.trinity.actsAdExtra M.trinity.father M.creationOp ∧
  M.trinity.actsAdExtra M.trinity.son M.creationOp ∧
  M.trinity.actsAdExtra M.trinity.holySpirit M.creationOp ∧
  M.creationAppropriatedToFather ∧
  M.trinityOneIndivisiblePrincipleOfCreation

/-- @provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY -/
def InBrief317 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.godAloneSubjectOfBara ∧
  M.primaryCause.exNihilo = true ∧
  M.createdByFreeWillAndWisdomNotNecessityFateChance ∧
  M.needsNoPreexistentMatterOrHelpNorEmanation ∧
  M.createdDirectlyWithoutIntermediary

/-- @provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY -/
def InBrief318 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.creatorProfile.isInfinite = true ∧
  M.noCreatureHasInfinitePowerToCreate_DS3624 ∧
  M.createMeansGivingBeingOutOfNothing

/-- @provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY -/
def InBrief319 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.worldMadeForGodsGlory ∧
  M.creationGoodness.isCanonical = true ∧
  M.gloryAssuredSimultaneouslyWithFilialBeatitude ∧
  ∀ sh : CreationTranscendentalShare, M.creaturesShareTruthGoodnessBeautyGlory sh

/-- @provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY -/
def InBrief320 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.primaryCause.sustainsInBeing = true ∧
  M.trinity.son ≠ M.trinity.holySpirit ∧
  M.conservedThroughWordHeb1_3AndSpirit

/-- @provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY -/
def InBrief321 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.creationGoodness.orderedByDivineWisdom = true ∧
  M.primaryCause.sustainsInBeing = true ∧
  (∀ a : M.CreatureAgent, M.isCreatureAgent a → M.sustainedAtEveryMoment a) ∧
  M.creationGoodness.inStateOfJourneying = true ∧
  M.providenceDispositionsGuideToPerfection ∧
  M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd

/-- @provenance ccc_id=322 span=0..211 register=R4_PASTORAL -/
def InBrief322 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.pastoral322.node.cccId = 322 ∧
  M.pastoral322.node.primaryRegister = .R4_PASTORAL ∧
  nodeValid M.pastoral322.node = true ∧
  M.pastoral322.span.fitsNode M.pastoral322.node = true ∧
  M.christFilialTrustInFather ∧
  M.peterExhortsCastingAnxieties_1Pet5_7

/-- @provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY -/
def InBrief323 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.firstCauseOperatesInAndThroughSecondary ∧
  M.humanStewardshipAndDeliberateCooperation ∧
  M.primaryCause.movesWithoutViolatingFreedom = true ∧
  M.secondaryAgent.sustainedByPrimary = true ∧
  M.secondaryAgent.genuineCreatedEfficacy = true ∧
  M.humanFreedom.isAuthenticExercise = true ∧
  ∀ a : M.CreatureAgent, M.isHumanAgent a →
    M.actsWithCreatedEfficacy a ∧ M.freelyCollaboratesInProvidence a

/-- @provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY -/
def InBrief324 (M : CanonicalCreatorAndProvidenceModel) : Prop :=
  M.evilPermitted .physicalEvil ∧
  M.evilPermitted .moralEvil ∧
  M.privatioBoni.providenceDrawsGoodFromEvil = true ∧
  M.fullWaysKnownOnlyInFaceToFaceSabbathRest ∧
  M.permissionOfPhysicalAndMoralEvilIsMystery ∧
  M.illuminatedByChristWhoDiedAndRoseToVanquishEvil ∧
  M.permitsOnlyToDrawGoodFromEvil ∧
  M.waysKnownFullyInEternalLife

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_09` / `B09`: `CCC 315..324`).
-/
structure CreatorAndProvidenceInBriefPredicates (M : CanonicalCreatorAndProvidenceModel) : Prop where
  ib315 : InBrief315 M
  ib316 : InBrief316 M
  ib317 : InBrief317 M
  ib318 : InBrief318 M
  ib319 : InBrief319 M
  ib320 : InBrief320 M
  ib321 : InBrief321 M
  ib322 : InBrief322 M
  ib323 : InBrief323 M
  ib324 : InBrief324 M

/-! ## Section 3: Anti-Myth, Anti-Collapse & Trinitarian-Grace Guardrail Theorems -/

/--
@provenance ccc_id=285 span=0..1175 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
Anti-pantheism, anti-emanationism, anti-dualism, anti-gnosticism, anti-deism,
and anti-materialism theorem (`CCC 285, 296, 299..301, 311`).
-/
theorem adjudicated_creator_blocks_six_myths_and_univocal_collapse
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    (¬ M.worldviewHeld .pantheism ∧
     ¬ M.worldviewHeld .necessaryEmanation ∧
     ¬ M.worldviewHeld .manichaeanDualism ∧
     ¬ M.worldviewHeld .gnosticAntiMatter ∧
     ¬ M.worldviewHeld .deistWatchmaker ∧
     ¬ M.worldviewHeld .eternalMaterialism) ∧
    (M.divineSubject ≠ M.creatureSubject ∧
     M.transcendentCreator ≠ M.createdUniverse ∧
     DomainSubject.divine M.creatorProfile ≠ DomainSubject.creature M.creatureProfile ∧
     ¬ (∀ x : M.analogical.Entity,
       M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x)) ∧
    (M.primaryCause.exNihilo = true ∧
     M.primaryCause.sustainsInBeing = true ∧
     M.secondaryAgent.sustainedByPrimary = true ∧
     M.creationGoodness.everyCreatedNatureGood = true) ∧
    (M.privatioBoni.evilOrigin ≠ .coEternalEvilPrinciple ∧
     ¬ (∃ x : M.privatioBoni.Being,
       M.privatioBoni.isCreatedSubstance x ∧ ¬ M.privatioBoni.natureIsGood x) ∧
     M.privatioBoni.godIsAuthorOfMoralEvil = false ∧
     ∀ s : EvilSpecies, ¬ M.evilCalledGood s) := by
  have hsep := analogical_separates_creator_and_creature M.analogical
    hBody.isCreatorWitness hBody.isCreatureWitness
  have hblk := analogical_blocks_univocal_leak M.analogical
    hBody.isCreatorWitness hBody.creatorAnalogicalGood
  have hpriv := privatioBoni_blocks_manichaean_dualism M.privatioBoni
  have hcr := creationGoodness_exNihilo_and_good M.creationGoodness
    hBody.wisdomOrderAndGoodness.2.2.2.1
  have hrej := hBody.worldviewOrthodoxyAndRejection.2.1
  refine ⟨⟨hrej .pantheism rfl, hrej .necessaryEmanation rfl, hrej .manichaeanDualism rfl,
           hrej .gnosticAntiMatter rfl, hrej .deistWatchmaker rfl, hrej .eternalMaterialism rfl⟩,
    ⟨hsep, hBody.creatorDistinctFromWorld,
     creator_ne_creature M.creatorProfile M.creatureProfile, hblk⟩,
    ⟨hBody.eternalExNihiloCreation.2.2.2.2.1, hBody.transcendenceAndConservation.2.1,
     hBody.secondaryCausalityAndGraceCooperation.2.2.1, hcr.2.1⟩,
    ⟨hpriv.1, hpriv.2.2.1, hpriv.2.2.2, hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
Trinitarian inseparable creation, non-competitive primary/secondary causality,
grace-freedom merit (`authentic_merit_requires_grace_and_freedom`), and physical
vs. moral evil separation (`CCC 292, 306..308, 310..311`).
-/
theorem adjudicated_creator_trinitarian_concurrence_and_grace
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    {a : M.CreatureAgent} (ha : M.isHumanAgent a) :
    (M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit ∧
     (∀ h1 h2 op, M.trinity.actsAdExtra h1 op ↔ M.trinity.actsAdExtra h2 op)) ∧
    (M.actsWithCreatedEfficacy a ∧
     M.freelyCollaboratesInProvidence a ∧
     M.vanishesIfSeveredFromCreator a ∧
     M.primaryCause.movesWithoutViolatingFreedom = true ∧
     M.graceCoop.grace.gratuitouslyGiven = true ∧
     M.graceCoop.freedom.freeConsent = true) ∧
    (M.physicalDefect ≠ M.moralSin ∧ EvilSpecies.physicalEvil ≠ EvilSpecies.moralEvil) := by
  have htr := hBody.trinitarianCreativeOperation
  have hsec := hBody.secondaryCausalityAndGraceCooperation
  have hmer := authentic_merit_requires_grace_and_freedom M.graceCoop hsec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hhum := hsec.2.2.2.2.2.2.2.1 a ha
  have hvan := hsec.2.2.2.2.2.2.2.2.2.2.2.2.1 a (M.humanImpliesCreature a ha)
  refine ⟨⟨htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hhum.1, hhum.2, hvan, hsec.2.2.2.2.2.2.2.2.2.2.2.1, hmer.1, hmer.2⟩,
    ⟨hBody.evilCategoriesDistinct, ?_⟩⟩
  intro heq; cases heq

/-! ## Section 4: Direct Cores & Audited *In Brief* Entailments (`IP-1220 .. IP-1228`) -/

/--
@provenance ccc_id=280 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=288 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
Entailment of `InBrief315` isolating `IP-1220` (`IP1220_PlanOfLovingGoodnessBridge`).
-/
theorem body_entails_inBrief315
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1220 : IP1220_PlanOfLovingGoodnessBridge
      M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist
      M.firstStepTowardCovenantAndUniversalLoveWitness
      M.createdByFreeWillAndWisdomNotNecessityFateChance
      M.proclaimsPlanOfLovingGoodness) :
    InBrief315 M :=
  ⟨hBody.reasonFaithCovenantAndGenesis.2.2.2.1,
   hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.1,
   hBody.creedAndChristologicalTelos.2.2.1,
   hip1220.savingPlansToPlanOfLovingGoodness
     hBody.creedAndChristologicalTelos.2.2.1
     hBody.reasonFaithCovenantAndGenesis.2.2.2.1
     hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=292 span=0..502 register=R1_ONTOLOGY
@provenance ccc_id=316 span=0..195 register=R1_ONTOLOGY
Entailment of `InBrief316` isolating `IP-1221` (`IP1221_CreationAppropriationPrincipleBridge`).
-/
theorem body_entails_inBrief316
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1221 : IP1221_CreationAppropriationPrincipleBridge
      M.trinity M.creationOp
      M.creedConfessesAlmightyMakerOfSeenAndUnseen
      M.creationIsCommonWorkOfTrinity
      M.creationAppropriatedToFather
      M.trinityOneIndivisiblePrincipleOfCreation) :
    InBrief316 M := by
  have htr := hBody.trinitarianCreativeOperation
  have hres := hip1221.appropriationAndIndivisiblePrinciple
    hBody.creedAndChristologicalTelos.1
    htr.2.2.2.1
    (fun h1 h2 => htr.2.2.2.2.2.2.2.2.2.2.2.2 h1 h2 M.creationOp)
  exact ⟨hBody.creedAndChristologicalTelos.1,
    htr.2.2.2.2.2.2.2.2.2.1,
    htr.2.2.2.2.2.2.2.2.2.2.1,
    htr.2.2.2.2.2.2.2.2.2.2.2.1,
    hres.1, hres.2⟩

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
Direct zero-bridge Body core of `CCC 317`: sole authorship, *ex nihilo*, free will,
and absence of pre-existing matter or external assistance.
-/
theorem body_directly_entails_inBrief317_core
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    M.godAloneSubjectOfBara ∧
    M.primaryCause.exNihilo = true ∧
    M.createdByFreeWillAndWisdomNotNecessityFateChance ∧
    M.needsNoPreexistentMatterOrHelpNorEmanation :=
  ⟨hBody.eternalExNihiloCreation.2.1,
   hBody.eternalExNihiloCreation.2.2.2.2.1,
   hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.1,
   hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=317 span=0..70 register=R1_ONTOLOGY
Entailment of `InBrief317` isolating `IP-1222` (`IP1222_DirectCreationWithoutIntermediaryBridge`).
-/
theorem body_entails_inBrief317
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1222 : IP1222_DirectCreationWithoutIntermediaryBridge
      M.primaryCause.exNihilo
      M.godAloneSubjectOfBara
      M.needsNoPreexistentMatterOrHelpNorEmanation
      M.createdDirectlyWithoutIntermediary) :
    InBrief317 M := by
  have hc := body_directly_entails_inBrief317_core M hBody
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    hip1222.soleUnaidedExNihiloToDirect hc.2.1 hc.1 hc.2.2.2⟩

/--
@provenance ccc_id=290 span=0..400 register=R1_ONTOLOGY
@provenance ccc_id=296 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=318 span=0..221 register=R1_ONTOLOGY
Entailment of `InBrief318` isolating `IP-1223` (`IP1223_InfinitePowerExclusiveExNihiloBridge`).
-/
theorem body_entails_inBrief318
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1223 : IP1223_InfinitePowerExclusiveExNihiloBridge
      M.creatorProfile.isInfinite
      M.primaryCause.exNihilo
      M.needsNoPreexistentMatterOrHelpNorEmanation
      M.noCreatureHasInfinitePowerToCreate_DS3624
      M.createMeansGivingBeingOutOfNothing) :
    InBrief318 M := by
  have hinf := hBody.eternalExNihiloCreation.2.2.2.2.2.2.1
  have hex := hBody.eternalExNihiloCreation.2.2.2.2.1
  have hno := hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.2.2.1
  have hres := hip1223.infinitePowerExcludesCreatureCreation hinf hex hno
  exact ⟨hinf, hres.1, hres.2⟩

/--
@provenance ccc_id=293 span=0..801 register=R1_ONTOLOGY
@provenance ccc_id=294 span=0..716 register=R1_ONTOLOGY
@provenance ccc_id=295 span=0..527 register=R1_ONTOLOGY
@provenance ccc_id=319 span=0..176 register=R1_ONTOLOGY
Entailment of `InBrief319` isolating `IP-1224` (`IP1224_TranscendentalsGloryTriadBridge`).
-/
theorem body_entails_inBrief319
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1224 : IP1224_TranscendentalsGloryTriadBridge
      CreationTranscendentalShare
      M.worldMadeForGodsGlory
      M.gloryIsCommunicationOfGoodness
      M.creaturesShareBeingWisdomGoodness
      M.creaturesShareTruthGoodnessBeautyGlory) :
    InBrief319 M :=
  ⟨hBody.gloryFreedomAndCorollaries.1,
   hBody.wisdomOrderAndGoodness.2.2.2.1,
   hBody.gloryFreedomAndCorollaries.2.2.2.2.2.1,
   hip1224.gloryCommunicationToTruthGoodnessBeauty
     hBody.gloryFreedomAndCorollaries.1
     hBody.gloryFreedomAndCorollaries.2.2.2.1
     hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=291 span=0..582 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=320 span=0..174 register=R1_ONTOLOGY
Entailment of `InBrief320` isolating `IP-1225` (`IP1225_Heb1_3WordSpiritConservationBridge`).
-/
theorem body_entails_inBrief320
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1225 : IP1225_Heb1_3WordSpiritConservationBridge
      M.primaryCause.sustainsInBeing
      M.sonUpholdsAndHoldsAllTogether
      M.spiritIsCreatorGiverOfLife
      M.conservedThroughWordHeb1_3AndSpirit) :
    InBrief320 M :=
  ⟨hBody.transcendenceAndConservation.2.1,
   hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.1,
   hip1225.conservationAndWordSpiritToHeb1_3
     hBody.transcendenceAndConservation.2.1
     hBody.trinitarianCreativeOperation.2.1
     hBody.trinitarianCreativeOperation.2.2.1⟩

/--
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
Direct zero-bridge Body core of `CCC 321`: wisdom-ordered creation, continuous
sustenance in being, journeying status, and providential dispositions toward perfection.
-/
theorem body_directly_entails_inBrief321_core
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    M.creationGoodness.orderedByDivineWisdom = true ∧
    M.primaryCause.sustainsInBeing = true ∧
    (∀ a : M.CreatureAgent, M.isCreatureAgent a → M.sustainedAtEveryMoment a) ∧
    M.creationGoodness.inStateOfJourneying = true ∧
    M.providenceDispositionsGuideToPerfection :=
  ⟨hBody.wisdomOrderAndGoodness.2.2.2.2.2.1,
   hBody.transcendenceAndConservation.2.1,
   hBody.transcendenceAndConservation.2.2.2.2,
   hBody.wisdomOrderAndGoodness.2.2.2.2.2.2.2,
   hBody.providenceGovernanceAndTrust.1⟩

/--
@provenance ccc_id=299 span=0..916 register=R1_ONTOLOGY
@provenance ccc_id=301 span=0..696 register=R1_ONTOLOGY
@provenance ccc_id=302 span=0..672 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
Entailment of `InBrief321` explicitly isolating `IP-1226`
(`IP1226_ProvidenceWisdomLoveTeleologyBridge`).
-/
theorem body_entails_inBrief321
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1226 : IP1226_ProvidenceWisdomLoveTeleologyBridge
      M.creationGoodness.orderedByDivineWisdom
      M.primaryCause.sustainsInBeing
      M.providenceDispositionsGuideToPerfection
      M.wisdomWilledJourneyingCosmosWithBecoming
      M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd) :
    InBrief321 M := by
  have hc := body_directly_entails_inBrief321_core M hBody
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    hip1226.wisdomAndLoveDispositionsToUltimateEnd
      hc.1 hc.2.1 hc.2.2.2.2
      hBody.evilAndProvidenceTheodicy.2.2.2.1⟩

/--
@provenance ccc_id=305 span=0..361 register=R4_PASTORAL
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Entailment of `InBrief322` isolating `IP-1227` (`IP1227_PetrineAnxietyTrustExhortationBridge`).
-/
theorem body_entails_inBrief322
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1227 : IP1227_PetrineAnxietyTrustExhortationBridge
      M.pastoral305.node.cccId
      M.childlikeAbandonmentToFather
      M.christFilialTrustInFather
      M.peterExhortsCastingAnxieties_1Pet5_7) :
    InBrief322 M := by
  have hp := hBody.pastoralAnchorsIntact
  have hres := hip1227.mattheanTrustToPetrineExhortation hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  exact ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    M.pastoral322.validNode,
    M.pastoral322.validSpan,
    hres.1, hres.2⟩

/--
@provenance ccc_id=306 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=307 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=323 span=0..137 register=R1_ONTOLOGY
Pure direct zero-bridge entailment of `InBrief323` from `CCC 306..308`,
100% aligned across both blind tracks.
-/
theorem body_directly_entails_inBrief323
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    InBrief323 M :=
  let hsec := hBody.secondaryCausalityAndGraceCooperation
  ⟨hsec.2.2.2.2.2.2.2.2.1,
   hsec.2.2.2.2.2.1,
   hsec.2.2.2.2.2.2.2.2.2.2.2.1,
   hsec.2.2.1,
   hsec.2.2.2.1,
   hsec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hsec.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=309 span=0..815 register=R1_ONTOLOGY
@provenance ccc_id=310 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=311 span=0..676 register=R1_ONTOLOGY
@provenance ccc_id=312 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Entailment of `InBrief324` isolating `IP-1228` (`IP1228_PaschalVictoryUniversalEvilRuleBridge`).
-/
theorem body_entails_inBrief324
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1228 : IP1228_PaschalVictoryUniversalEvilRuleBridge
      M.wholeChristianFaithAnswersEvilQuestion
      M.privatioBoni.providenceDrawsGoodFromEvil
      M.crossOfChristSupremeRedemptionFromGreatestEvil
      M.fullWaysKnownOnlyInFaceToFaceSabbathRest
      M.permissionOfPhysicalAndMoralEvilIsMystery
      M.illuminatedByChristWhoDiedAndRoseToVanquishEvil
      M.permitsOnlyToDrawGoodFromEvil
      M.waysKnownFullyInEternalLife) :
    InBrief324 M := by
  have hev := hBody.evilAndProvidenceTheodicy
  have hres := hip1228.paschalVictoryAndUniversalEvilCertainty
    hev.1
    hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hev.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Master *In Brief* entailment deriving `CreatorAndProvidenceInBriefPredicates M` (`CCC 315..324`)
from `CanonicalCreatorAndProvidenceBody M` plus `IP-1220 .. IP-1228` (`InBrief323` requires zero bridges).
-/
theorem body_entails_creator_inBrief
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1220 : IP1220_PlanOfLovingGoodnessBridge
      M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist
      M.firstStepTowardCovenantAndUniversalLoveWitness
      M.createdByFreeWillAndWisdomNotNecessityFateChance
      M.proclaimsPlanOfLovingGoodness)
    (hip1221 : IP1221_CreationAppropriationPrincipleBridge
      M.trinity M.creationOp
      M.creedConfessesAlmightyMakerOfSeenAndUnseen
      M.creationIsCommonWorkOfTrinity
      M.creationAppropriatedToFather
      M.trinityOneIndivisiblePrincipleOfCreation)
    (hip1222 : IP1222_DirectCreationWithoutIntermediaryBridge
      M.primaryCause.exNihilo
      M.godAloneSubjectOfBara
      M.needsNoPreexistentMatterOrHelpNorEmanation
      M.createdDirectlyWithoutIntermediary)
    (hip1223 : IP1223_InfinitePowerExclusiveExNihiloBridge
      M.creatorProfile.isInfinite
      M.primaryCause.exNihilo
      M.needsNoPreexistentMatterOrHelpNorEmanation
      M.noCreatureHasInfinitePowerToCreate_DS3624
      M.createMeansGivingBeingOutOfNothing)
    (hip1224 : IP1224_TranscendentalsGloryTriadBridge
      CreationTranscendentalShare
      M.worldMadeForGodsGlory
      M.gloryIsCommunicationOfGoodness
      M.creaturesShareBeingWisdomGoodness
      M.creaturesShareTruthGoodnessBeautyGlory)
    (hip1225 : IP1225_Heb1_3WordSpiritConservationBridge
      M.primaryCause.sustainsInBeing
      M.sonUpholdsAndHoldsAllTogether
      M.spiritIsCreatorGiverOfLife
      M.conservedThroughWordHeb1_3AndSpirit)
    (hip1226 : IP1226_ProvidenceWisdomLoveTeleologyBridge
      M.creationGoodness.orderedByDivineWisdom
      M.primaryCause.sustainsInBeing
      M.providenceDispositionsGuideToPerfection
      M.wisdomWilledJourneyingCosmosWithBecoming
      M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd)
    (hip1227 : IP1227_PetrineAnxietyTrustExhortationBridge
      M.pastoral305.node.cccId
      M.childlikeAbandonmentToFather
      M.christFilialTrustInFather
      M.peterExhortsCastingAnxieties_1Pet5_7)
    (hip1228 : IP1228_PaschalVictoryUniversalEvilRuleBridge
      M.wholeChristianFaithAnswersEvilQuestion
      M.privatioBoni.providenceDrawsGoodFromEvil
      M.crossOfChristSupremeRedemptionFromGreatestEvil
      M.fullWaysKnownOnlyInFaceToFaceSabbathRest
      M.permissionOfPhysicalAndMoralEvilIsMystery
      M.illuminatedByChristWhoDiedAndRoseToVanquishEvil
      M.permitsOnlyToDrawGoodFromEvil
      M.waysKnownFullyInEternalLife) :
    CreatorAndProvidenceInBriefPredicates M :=
  { ib315 := body_entails_inBrief315 M hBody hip1220
    ib316 := body_entails_inBrief316 M hBody hip1221
    ib317 := body_entails_inBrief317 M hBody hip1222
    ib318 := body_entails_inBrief318 M hBody hip1223
    ib319 := body_entails_inBrief319 M hBody hip1224
    ib320 := body_entails_inBrief320 M hBody hip1225
    ib321 := body_entails_inBrief321 M hBody hip1226
    ib322 := body_entails_inBrief322 M hBody hip1227
    ib323 := body_directly_entails_inBrief323 M hBody
    ib324 := body_entails_inBrief324 M hBody hip1228 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    FormalCCC.BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine where
  catechesis :=
    { worldviewHeld := M.worldviewHeld
      genesisTruthAffirmed := M.genesisTruthAffirmed
      creedConfessesAlmightyMakerOfSeenAndUnseen := true
      creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist := true
      originAndDestinyInseparableDecidingLifeDirection := true
      empiricalScienceEnrichesWonderAndGratitude := true
      meaningOfOriginAndEvilTranscendNaturalScience := true
      acceptsChristianExNihilo := hBody.worldviewOrthodoxyAndRejection.1
      rejectsSixRivalWorldviews := hBody.worldviewOrthodoxyAndRejection.2.1
      naturalReasonCertaintyConfirmedAndEnlightenedByFaith := true
      progressiveRevelationToIsraelCreatorOfAllPeoples := true
      firstStepTowardCovenantAndUniversalLoveWitness := true
      genesisOneToThreeReadInChristScriptureTradition := hBody.reasonFaithCovenantAndGenesis.2.2.2.2.2.2.1 }
  creation :=
    { trinity := M.trinity
      analogical := M.analogical
      creator := M.creatorProfile
      creature := M.creatureProfile
      primaryCause := M.primaryCause
      goodnessProfile := M.creationGoodness
      godEntity := M.divineSubject
      cosmosEntity := M.creatureSubject
      creationOp := M.creationOp
      corollaryAffirmed := M.corollaryAffirmed
      godIsCreator := hBody.isCreatorWitness
      cosmosIsCreature := hBody.isCreatureWitness
      godAnalogicallyGood := hBody.creatorAnalogicalGood
      eternalGodAloneGaveBeginningToAllOutsideSelf :=
        ⟨hBody.eternalExNihiloCreation.2.2.2.1,
         hBody.eternalExNihiloCreation.2.2.2.2.1,
         hBody.eternalExNihiloCreation.2.2.2.2.2.1,
         hBody.eternalExNihiloCreation.2.2.2.2.2.2.1,
         hBody.eternalExNihiloCreation.2.2.2.2.2.2.2⟩
      createdThroughEternalWordAndLifeGivingSpirit :=
        ⟨hBody.trinitarianCreativeOperation.2.2.2.2.2.2.1,
         hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.1,
         hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.2.1⟩
      creationIsCommonWorkOfHolyTrinity :=
        ⟨hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianCreativeOperation.2.2.2.2.2.2.2.2.2.2.2.1⟩
      createdFreelyToManifestAndCommunicateGlory :=
        ⟨hBody.wisdomOrderAndGoodness.2.2.2.1, hBody.wisdomOrderAndGoodness.2.2.2.2.1⟩
      notToIncreaseOwnBeatitudeOrAttainPerfection := true
      gloryAssuredSimultaneouslyWithFilialBeatitude := true
      createdByFreeWillAndWisdomNotNecessityFateChance := true
      needsNoPreexistentMatterOrHelpNorEmanation := true
      exNihiloGroundsMartyrResurrectionHope := true
      allThreeExNihiloCorollariesAffirmed := hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.2.2.2.2.2 }
  providence :=
    { secondaryCause := M.secondaryAgent
      CreatureAgent := M.CreatureAgent
      isCreatureAgent := M.isCreatureAgent
      isHumanAgent := M.isHumanAgent
      humanImpliesCreature := M.humanImpliesCreature
      sustainedAtEveryMoment := M.sustainedAtEveryMoment
      actsWithCreatedEfficacy := M.actsWithCreatedEfficacy
      freelyCollaboratesInProvidence := M.freelyCollaboratesInProvidence
      vanishesIfSeveredFromCreator := M.vanishesIfSeveredFromCreator
      orderedByWisdomAddressedToImagoDeiAndPhysicallyGood :=
        ⟨hBody.wisdomOrderAndGoodness.2.2.2.2.2.1, hBody.wisdomOrderAndGoodness.2.2.2.2.2.2.1⟩
      infinitelyGreaterYetPresentToInmostBeing := true
      continuousConservationAndLoveTowardFinalEnd :=
        ⟨hBody.transcendenceAndConservation.2.1, hBody.transcendenceAndConservation.2.2.2.2⟩
      inStatuViaeGovernedByProvidenceDispositions := hBody.wisdomOrderAndGoodness.2.2.2.2.2.2.2
      concreteImmediateSolicitudeAndHistorySovereignty := true
      scripturalDirectAttributionTeachesPrimacyAndTrust := true
      secondaryCausesGrantedEfficacyByDivineGoodness :=
        ⟨hBody.secondaryCausalityAndGraceCooperation.2.2.1,
         hBody.secondaryCausalityAndGraceCooperation.2.2.2.1,
         hBody.secondaryCausalityAndGraceCooperation.2.2.2.2.1⟩
      humanFellowWorkersCooperateFreelyInPlan :=
        hBody.secondaryCausalityAndGraceCooperation.2.2.2.2.2.2.2.1
      firstCauseOperatesInSecondaryWithoutDiminishingDignity :=
        ⟨hBody.secondaryCausalityAndGraceCooperation.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.secondaryCausalityAndGraceCooperation.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      graceRequiredForUltimateEnd := true }
  evilTheodicy :=
    { privatio := M.privatioBoni
      evilPermitted := M.evilPermitted
      evilCalledGood := M.evilCalledGood
      wholeChristianFaithAnswersEvilQuestion := true
      couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil :=
        hBody.evilAndProvidenceTheodicy.2.2.2.2.2.1
      freeCreaturesSinnedAndGodNeverAuthorsMoralEvil :=
        ⟨hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.1,
         hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood :=
        hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      fullWaysKnownOnlyInFaceToFaceSabbathRest := true }
  proclaimsPlanOfLovingGoodness := M.proclaimsPlanOfLovingGoodness
  attributedToFatherParticularlyAsOneIndivisiblePrinciple :=
    M.creationAppropriatedToFather ∧ M.trinityOneIndivisiblePrincipleOfCreation
  createdDirectlyWithoutIntermediary := M.createdDirectlyWithoutIntermediary
  noCreatureHasInfinitePowerToCreate_DS3624 :=
    M.noCreatureHasInfinitePowerToCreate_DS3624 ∧ M.createMeansGivingBeingOutOfNothing
  glorySharesTruthGoodnessAndBeauty :=
    ∀ sh : CreationTranscendentalShare, M.creaturesShareTruthGoodnessBeautyGlory sh
  conservedThroughWordHeb1_3AndSpirit := M.conservedThroughWordHeb1_3AndSpirit
  peterRepeatsCastAllAnxieties_1Pet5_7 :=
    M.christFilialTrustInFather ∧ M.peterExhortsCastingAnxieties_1Pet5_7
  christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil :=
    M.permissionOfPhysicalAndMoralEvilIsMystery ∧
    M.illuminatedByChristWhoDiedAndRoseToVanquishEvil ∧
    M.permitsOnlyToDrawGoodFromEvil ∧
    M.waysKnownFullyInEternalLife
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine` into `CanonicalCreatorAndProvidenceModel`. -/
def blindAToCanonical
    (B : FormalCCC.BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine) :
    CanonicalCreatorAndProvidenceModel where
  trinity := B.creation.trinity
  analogical := B.creation.analogical
  creatorProfile := B.creation.creator
  creatureProfile := B.creation.creature
  divineSubject := B.creation.godEntity
  creatureSubject := B.creation.cosmosEntity
  creationGoodness := B.creation.goodnessProfile
  privatioBoni := B.evilTheodicy.privatio
  primaryCause := B.creation.primaryCause
  secondaryAgent := B.providence.secondaryCause
  humanFreedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  graceCoop :=
    { grace :=
        { sanctifyingGrace := true
          actualGrace := true
          gratuitouslyGiven := true
          indwellingTrinity := true }
      freedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  creationOp := B.creation.creationOp
  CreatureAgent := B.providence.CreatureAgent
  isCreatureAgent := B.providence.isCreatureAgent
  isHumanAgent := B.providence.isHumanAgent
  humanImpliesCreature := B.providence.humanImpliesCreature
  sustainedAtEveryMoment := B.providence.sustainedAtEveryMoment
  actsWithCreatedEfficacy := B.providence.actsWithCreatedEfficacy
  freelyCollaboratesInProvidence := B.providence.freelyCollaboratesInProvidence
  vanishesIfSeveredFromCreator := B.providence.vanishesIfSeveredFromCreator
  OntologicalPrinciple := DomainSubject
  transcendentCreator := .divine B.creation.creator
  createdUniverse := .creature B.creation.creature
  EvilCategory := EvilSpecies
  physicalDefect := .physicalEvil
  moralSin := .moralEvil
  pastoral281 := adjPastoralAnchor_281
  pastoral305 := adjPastoralAnchor_305
  pastoral313 := adjPastoralAnchor_313
  pastoral322 := adjPastoralAnchor_322
  worldviewHeld := B.catechesis.worldviewHeld
  genesisTruthAffirmed := B.catechesis.genesisTruthAffirmed
  creedConfessesAlmightyMakerOfSeenAndUnseen :=
    B.catechesis.creedConfessesAlmightyMakerOfSeenAndUnseen = true
  expositionOrderCreatorCreationFallRedemption :=
    B.catechesis.creedConfessesAlmightyMakerOfSeenAndUnseen = true
  creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist :=
    B.catechesis.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist = true
  christMysteryIlluminatesCreation :=
    B.catechesis.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist = true
  originAndDestinyInseparableDecidingLifeDirection :=
    B.catechesis.originAndDestinyInseparableDecidingLifeDirection = true
  empiricalScienceEnrichesWonderAndGratitude :=
    B.catechesis.empiricalScienceEnrichesWonderAndGratitude = true
  meaningOfOriginAndEvilTranscendNaturalScience :=
    B.catechesis.meaningOfOriginAndEvilTranscendNaturalScience = true
  transcendentWisdomVsBlindChance :=
    B.catechesis.meaningOfOriginAndEvilTranscendNaturalScience = true
  raisesEvilAndLiberationQuestion :=
    B.catechesis.meaningOfOriginAndEvilTranscendNaturalScience = true
  originInquiryUniversallyHuman :=
    B.catechesis.originAndDestinyInseparableDecidingLifeDirection = true
  naturalReasonCertaintyConfirmedAndEnlightenedByFaith :=
    B.catechesis.naturalReasonCertaintyConfirmedAndEnlightenedByFaith = true
  reasonOftenObscuredByError :=
    B.catechesis.naturalReasonCertaintyConfirmedAndEnlightenedByFaith = true
  progressiveRevelationToIsraelCreatorOfAllPeoples :=
    B.catechesis.progressiveRevelationToIsraelCreatorOfAllPeoples = true
  firstStepTowardCovenantAndUniversalLoveWitness :=
    B.catechesis.firstStepTowardCovenantAndUniversalLoveWitness = true
  creationInseparableFromCovenant :=
    B.catechesis.firstStepTowardCovenantAndUniversalLoveWitness = true
  genesis1To3PrincipalCatecheticalSource :=
    B.catechesis.progressiveRevelationToIsraelCreatorOfAllPeoples = true
  readInLightOfChristAndTradition :=
    B.catechesis.progressiveRevelationToIsraelCreatorOfAllPeoples = true
  corollaryAffirmed := B.creation.corollaryAffirmed
  trinitarianRolesActive := fun _ =>
    B.creation.trinity.father ≠ B.creation.trinity.son ∧
    B.creation.trinity.son ≠ B.creation.trinity.holySpirit
  eternalGodGaveBeginningToAllOutsideSelf :=
    B.creation.primaryCause.exNihilo = true
  godAloneSubjectOfBara :=
    B.creation.primaryCause.exNihilo = true
  totalityDependsOnCreator :=
    B.creation.primaryCause.exNihilo = true
  ntRevealsCreationThroughWordAndSpirit :=
    B.creation.trinity.son ≠ B.creation.trinity.holySpirit
  sonUpholdsAndHoldsAllTogether :=
    B.creation.trinity.son ≠ B.creation.trinity.holySpirit
  spiritIsCreatorGiverOfLife :=
    B.creation.trinity.son ≠ B.creation.trinity.holySpirit
  creationIsCommonWorkOfTrinity :=
    B.creation.trinity.actsAdExtra B.creation.trinity.father B.creation.creationOp
  sonAndSpiritAsFathersHands :=
    B.creation.trinity.actsAdExtra B.creation.trinity.son B.creation.creationOp
  worldMadeForGodsGlory :=
    B.creation.goodnessProfile.isCanonical = true
  notToIncreaseOwnBeatitudeOrAttainPerfection :=
    B.creation.notToIncreaseOwnBeatitudeOrAttainPerfection = true
  manifestsGoodnessInSpiritualAndCorporealOrders :=
    B.creation.goodnessProfile.isCanonical = true
  gloryIsCommunicationOfGoodness :=
    B.creation.goodnessProfile.isCanonical = true
  filialAdoptionAndLivingHumanVision :=
    B.creation.gloryAssuredSimultaneouslyWithFilialBeatitude = true
  gloryAssuredSimultaneouslyWithFilialBeatitude :=
    B.creation.gloryAssuredSimultaneouslyWithFilialBeatitude = true
  createdByFreeWillAndWisdomNotNecessityFateChance :=
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true
  creaturesShareBeingWisdomGoodness :=
    B.creation.createdByFreeWillAndWisdomNotNecessityFateChance = true
  needsNoPreexistentMatterOrHelpNorEmanation :=
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true
  notNecessaryEmanationFromSubstance :=
    B.creation.needsNoPreexistentMatterOrHelpNorEmanation = true
  exNihiloGroundsMartyrResurrectionHope :=
    B.creation.exNihiloGroundsMartyrResurrectionHope = true
  creationOrderedByMeasureNumberWeight :=
    B.creation.goodnessProfile.orderedByDivineWisdom = true
  addressedToHumanImagoDei :=
    B.creation.goodnessProfile.orderedByDivineWisdom = true
  everyCreatedNatureIncludingBodyGood :=
    B.creation.goodnessProfile.everyCreatedNatureGood = true
  cooperationModesActive := fun _ =>
    B.providence.secondaryCause.genuineCreatedEfficacy = true
  infinitelyGreaterYetPresentToInmostBeing :=
    B.providence.infinitelyGreaterYetPresentToInmostBeing = true
  godSustainsInBeingAtEveryMoment :=
    B.creation.primaryCause.sustainsInBeing = true
  neverAbandonsCreationToItself :=
    B.creation.primaryCause.sustainsInBeing = true
  providenceDispositionsGuideToPerfection :=
    B.creation.goodnessProfile.inStateOfJourneying = true
  encompassesFutureFreeCreatureActs :=
    B.creation.goodnessProfile.inStateOfJourneying = true
  concreteImmediateSolicitudeAndHistorySovereignty :=
    B.providence.concreteImmediateSolicitudeAndHistorySovereignty = true
  scripturalDirectAttributionTeachesPrimacyAndTrust :=
    B.providence.scripturalDirectAttributionTeachesPrimacyAndTrust = true
  childlikeAbandonmentToFather :=
    adjPastoralAnchor_305.node.cccId = 305
  cooperationTokenOfGoodnessNotWeakness :=
    B.providence.secondaryCause.sustainedByPrimary = true
  creaturesGrantedDignityOfRealCausality :=
    B.providence.secondaryCause.genuineCreatedEfficacy = true
  humanStewardshipAndDeliberateCooperation :=
    B.providence.secondaryCause.genuineCreatedEfficacy = true
  firstCauseOperatesInAndThroughSecondary :=
    B.creation.primaryCause.movesWithoutViolatingFreedom = true
  dependenceEnhancesCreatureDignity :=
    B.creation.primaryCause.movesWithoutViolatingFreedom = true
  withoutCreatorCreatureVanishes :=
    B.creation.primaryCause.movesWithoutViolatingFreedom = true
  graceRequiredForUltimateEnd :=
    B.providence.graceRequiredForUltimateEnd = true
  liturgicalCreationReadingsWitness :=
    adjPastoralAnchor_281.node.cccId = 281
  evilPermitted := B.evilTheodicy.evilPermitted
  evilCalledGood := B.evilTheodicy.evilCalledGood
  wholeChristianFaithAnswersEvilQuestion :=
    B.evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true
  consentInvitedYetFreeRefusalPossible :=
    B.evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true
  omnipotenceCouldAlwaysMakeBetter :=
    B.evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true
  wisdomWilledJourneyingCosmosWithBecoming :=
    B.evilTheodicy.wholeChristianFaithAnswersEvilQuestion = true
  physicalEvilAccompaniesBecomingUntilPerfection :=
    B.evilTheodicy.evilPermitted .physicalEvil
  moralEvilFromFreeChoiceDefect :=
    B.evilTheodicy.evilPermitted .moralEvil
  moralEvilIncommensurablyWorseThanPhysical :=
    B.evilTheodicy.evilPermitted .moralEvil
  godNeverCauseOfMoralEvil :=
    B.evilTheodicy.privatio.godIsAuthorOfMoralEvil = false
  permitsToRespectFreedomAndDrawGood :=
    B.evilTheodicy.privatio.providenceDrawsGoodFromEvil = true
  providenceDrawsGoodFromEvilConsequences :=
    B.evilTheodicy.privatio.providenceDrawsGoodFromEvil = true
  crossOfChristSupremeRedemptionFromGreatestEvil :=
    B.evilTheodicy.privatio.providenceDrawsGoodFromEvil = true
  evilNeverBecomesGood :=
    ∀ s : EvilSpecies, ¬ B.evilTheodicy.evilCalledGood s
  saintsConfirmAllWorksForGood :=
    adjPastoralAnchor_313.node.cccId = 313
  godMasterOfWorldAndHistory :=
    B.evilTheodicy.fullWaysKnownOnlyInFaceToFaceSabbathRest = true
  fullWaysKnownOnlyInFaceToFaceSabbathRest :=
    B.evilTheodicy.fullWaysKnownOnlyInFaceToFaceSabbathRest = true
  proclaimsPlanOfLovingGoodness := B.proclaimsPlanOfLovingGoodness
  creationAppropriatedToFather :=
    B.attributedToFatherParticularlyAsOneIndivisiblePrinciple
  trinityOneIndivisiblePrincipleOfCreation :=
    B.attributedToFatherParticularlyAsOneIndivisiblePrinciple
  createdDirectlyWithoutIntermediary := B.createdDirectlyWithoutIntermediary
  noCreatureHasInfinitePowerToCreate_DS3624 :=
    B.noCreatureHasInfinitePowerToCreate_DS3624
  createMeansGivingBeingOutOfNothing :=
    B.noCreatureHasInfinitePowerToCreate_DS3624
  creaturesShareTruthGoodnessBeautyGlory :=
    fun _ => B.glorySharesTruthGoodnessAndBeauty
  conservedThroughWordHeb1_3AndSpirit := B.conservedThroughWordHeb1_3AndSpirit
  guidesAllCreaturesWithWisdomAndLoveToUltimateEnd :=
    B.creation.goodnessProfile.orderedByDivineWisdom = true ∧
    B.creation.primaryCause.sustainsInBeing = true ∧
    B.creation.goodnessProfile.inStateOfJourneying = true
  christFilialTrustInFather := B.peterRepeatsCastAllAnxieties_1Pet5_7
  peterExhortsCastingAnxieties_1Pet5_7 := B.peterRepeatsCastAllAnxieties_1Pet5_7
  permissionOfPhysicalAndMoralEvilIsMystery :=
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil
  illuminatedByChristWhoDiedAndRoseToVanquishEvil :=
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil
  permitsOnlyToDrawGoodFromEvil :=
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil
  waysKnownFullyInEternalLife :=
    B.christDiedAndRoseToVanquishEvilAndFaithCertaintyForAllEvil

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Every `BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine` satisfies
`CanonicalCreatorAndProvidenceBody` under `blindAToCanonical`.
-/
theorem blindA_implies_canonicalBody
    (B : FormalCCC.BlindA.Pillar1.CreatorAndProvidence.CreatorAndProvidenceBodyDoctrine) :
    CanonicalCreatorAndProvidenceBody (blindAToCanonical B) := by
  have hf := B.bodyCoreFlagsHold
  have het := B.creation.eternalGodAloneGaveBeginningToAllOutsideSelf
  have htr := B.creation.createdThroughEternalWordAndLifeGivingSpirit
  have hcm := B.creation.creationIsCommonWorkOfHolyTrinity
  have hgl := B.creation.createdFreelyToManifestAndCommunicateGlory
  have hord := B.providence.orderedByWisdomAddressedToImagoDeiAndPhysicallyGood
  have hcon := B.providence.continuousConservationAndLoveTowardFinalEnd
  have hsec := B.providence.secondaryCausesGrantedEfficacyByDivineGoodness
  have hfirst := B.providence.firstCauseOperatesInSecondaryWithoutDiminishingDignity
  have hev := B.evilTheodicy.freeCreaturesSinnedAndGodNeverAuthorsMoralEvil
  have hcg := creationGoodness_exNihilo_and_good B.creation.goodnessProfile hgl.1
  refine
    { creatorDistinctFromWorld := creator_ne_creature B.creation.creator B.creation.creature
      evilCategoriesDistinct := by intro h; cases h
      isCreatorWitness := B.creation.godIsCreator
      isCreatureWitness := B.creation.cosmosIsCreature
      creatorAnalogicalGood := B.creation.godAnalogicallyGood
      creedAndChristologicalTelos := ⟨hf.1, hf.1, hf.2.1, hf.2.1⟩
      originEndAndScienceDistinction := ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.1⟩
      worldviewOrthodoxyAndRejection :=
        ⟨B.catechesis.acceptsChristianExNihilo, B.catechesis.rejectsSixRivalWorldviews, hf.2.2.1⟩
      reasonFaithCovenantAndGenesis :=
        ⟨hf.2.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
         B.catechesis.genesisOneToThreeReadInChristScriptureTradition, hf.2.2.2.2.2.2.1⟩
      eternalExNihiloCreation :=
        ⟨het.2.1, het.2.1, het.2.1, het.1, het.2.1, het.2.2.1, het.2.2.2.1, het.2.2.2.2⟩
      trinitarianCreativeOperation :=
        ⟨htr.2.1, htr.2.1, htr.2.1, hcm.1, hcm.2.1, fun _ => ⟨htr.1, htr.2.1⟩,
         htr.1, htr.2.1, htr.2.2, hcm.1, hcm.2.1, hcm.2.2,
         B.creation.trinity.inseparableOperationAdExtra⟩
      gloryFreedomAndCorollaries :=
        ⟨hgl.1, hf.2.2.2.2.2.2.2.2.1, hgl.1, hgl.1, hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1, B.creation.allThreeExNihiloCorollariesAffirmed⟩
      wisdomOrderAndGoodness :=
        ⟨hord.1, hord.1, hord.2, hgl.1, hgl.2, hcg.2.2, hcg.2.1,
         B.providence.inStatuViaeGovernedByProvidenceDispositions⟩
      transcendenceAndConservation :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcon.1, hcon.1, hcon.1, hcon.2⟩
      providenceGovernanceAndTrust :=
        ⟨B.providence.inStatuViaeGovernedByProvidenceDispositions,
         B.providence.inStatuViaeGovernedByProvidenceDispositions,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      secondaryCausalityAndGraceCooperation :=
        ⟨hsec.1, hsec.2.1, hsec.1, hsec.2.1, hsec.2.2, hsec.2.1, fun _ => hsec.2.1,
         B.providence.humanFellowWorkersCooperateFreelyInPlan,
         hfirst.1, hfirst.1, hfirst.1, hfirst.1, hfirst.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl, rfl⟩
      evilAndProvidenceTheodicy :=
        ⟨hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         B.evilTheodicy.couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil,
         B.evilTheodicy.couldCreateBetterYetWilledJourneyingWorldWithPhysicalEvil,
         hev.1, hev.1, hev.1, hev.2.2.1, hev.2.2.2, hev.2.1, hev.2.2.1, hev.2.2.2,
         hev.2.2.2, hev.2.2.2,
         B.evilTheodicy.graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood,
         B.evilTheodicy.graceDrawsGreatestGoodFromCrossWithoutMakingEvilGood,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      pastoralAnchorsIntact :=
        ⟨rfl, rfl, rfl, adjPastoralAnchor_281.span_bounded.2, rfl,
         rfl, rfl, rfl, adjPastoralAnchor_305.span_bounded.2, rfl,
         rfl, rfl, rfl, adjPastoralAnchor_313.span_bounded.2, rfl,
         rfl, rfl, rfl, adjPastoralAnchor_322.span_bounded.2⟩ }

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorSystem`.
-/
def toBlindBSystem
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorSystem where
  trinity := M.trinity
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineSubject := M.divineSubject
  creatureSubject := M.creatureSubject
  creationGoodness := M.creationGoodness
  privatioBoni := M.privatioBoni
  primaryCause := M.primaryCause
  secondaryAgent := M.secondaryAgent
  humanFreedom := M.humanFreedom
  graceCoop := M.graceCoop
  pastoral281 := M.pastoral281
  pastoral305 := M.pastoral305
  pastoral313 := M.pastoral313
  pastoral322 := M.pastoral322
  OntologicalPrinciple := M.OntologicalPrinciple
  transcendentCreator := M.transcendentCreator
  createdUniverse := M.createdUniverse
  creatorDistinctFromWorld := hBody.creatorDistinctFromWorld
  EvilCategory := M.EvilCategory
  physicalDefect := M.physicalDefect
  moralSin := M.moralSin
  evilCategoriesDistinct := hBody.evilCategoriesDistinct
  creedConfessesAlmightyFatherCreator := M.creedConfessesAlmightyMakerOfSeenAndUnseen
  expositionOrderCreatorCreationFallRedemption := M.expositionOrderCreatorCreationFallRedemption
  creationFoundsSavingPlans := M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist
  christMysteryIlluminatesCreation := M.christMysteryIlluminatesCreation
  envisagedNewCreationFromBeginning := M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist
  liturgicalCreationReadingsWitness := M.liturgicalCreationReadingsWitness
  originAndEndQuestionsInseparable := M.originAndDestinyInseparableDecidingLifeDirection
  decisiveForLifeMeaningAndAction := M.originAndDestinyInseparableDecidingLifeDirection
  naturalScienceEnrichesCosmicKnowledge := M.empiricalScienceEnrichesWonderAndGratitude
  discoveriesEvokeGratitudeAndWonder := M.empiricalScienceEnrichesWonderAndGratitude
  ultimateMeaningBeyondNaturalSciences := M.meaningOfOriginAndEvilTranscendNaturalScience
  transcendentWisdomVsBlindChance := M.transcendentWisdomVsBlindChance
  raisesEvilAndLiberationQuestion := M.raisesEvilAndLiberationQuestion
  christianFaithRejectsRivalError := fun e => ¬ M.worldviewHeld (rivalOriginToA e)
  originInquiryUniversallyHuman := M.originInquiryUniversallyHuman
  naturalReasonKnowsCreatorFromWorks := M.naturalReasonCertaintyConfirmedAndEnlightenedByFaith
  reasonOftenObscuredByError := M.reasonOftenObscuredByError
  faithConfirmsAndEnlightensReason := M.naturalReasonCertaintyConfirmedAndEnlightenedByFaith
  covenantGodRevealedAsUniversalCreator := M.progressiveRevelationToIsraelCreatorOfAllPeoples
  makerOfAllNationsAndWholeEarth := M.progressiveRevelationToIsraelCreatorOfAllPeoples
  creationInseparableFromCovenant := M.creationInseparableFromCovenant
  firstStepTowardCovenantAndLoveWitness := M.firstStepTowardCovenantAndUniversalLoveWitness
  genesis1To3PrincipalCatecheticalSource := M.genesis1To3PrincipalCatecheticalSource
  genesisTruthsTaught := fun t =>
    match t with
    | .originAndEndInGod => M.genesisTruthAffirmed .divineOriginAndEnd
    | .cosmicOrderAndGoodness => M.genesisTruthAffirmed .cosmicOrderAndGoodness
    | .humanVocation => M.genesisTruthAffirmed .humanVocation
    | .sinDramaAndSalvationHope =>
      M.genesisTruthAffirmed .dramaOfSin ∧ M.genesisTruthAffirmed .promiseOfSalvation
  readInLightOfChristAndTradition := M.readInLightOfChristAndTradition
  eternalGodGaveBeginningToAllOutsideSelf := M.eternalGodGaveBeginningToAllOutsideSelf
  godAloneSubjectOfBara := M.godAloneSubjectOfBara
  totalityDependsOnCreator := M.totalityDependsOnCreator
  ntRevealsCreationThroughWordAndSpirit := M.ntRevealsCreationThroughWordAndSpirit
  sonUpholdsAndHoldsAllTogether := M.sonUpholdsAndHoldsAllTogether
  spiritIsCreatorGiverOfLife := M.spiritIsCreatorGiverOfLife
  creationIsCommonWorkOfTrinity := M.creationIsCommonWorkOfTrinity
  sonAndSpiritAsFathersHands := M.sonAndSpiritAsFathersHands
  trinitarianRolesActive := M.trinitarianRolesActive
  worldMadeForGodsGlory := M.worldMadeForGodsGlory
  notToIncreaseDivinePerfectionOrBeatitude := M.notToIncreaseOwnBeatitudeOrAttainPerfection
  manifestsGoodnessInSpiritualAndCorporealOrders := M.manifestsGoodnessInSpiritualAndCorporealOrders
  gloryIsCommunicationOfGoodness := M.gloryIsCommunicationOfGoodness
  filialAdoptionAndLivingHumanVision := M.filialAdoptionAndLivingHumanVision
  ultimateGoalGodAllInAllWithBeatitude := M.gloryAssuredSimultaneouslyWithFilialBeatitude
  createdByWisdomAndFreeWillNotNecessity := M.createdByFreeWillAndWisdomNotNecessityFateChance
  creaturesShareBeingWisdomGoodness := M.creaturesShareBeingWisdomGoodness
  exNihiloNeedsNoPreexistentMatterOrHelp := M.needsNoPreexistentMatterOrHelpNorEmanation
  notNecessaryEmanationFromSubstance := M.notNecessaryEmanationFromSubstance
  exNihiloGroundsResurrectionHope := M.exNihiloGroundsMartyrResurrectionHope
  exNihiloExtendsToJustificationResurrectionFaithLight :=
    ∀ c : ExNihiloPowerCorollary, M.corollaryAffirmed c
  creationOrderedByMeasureNumberWeight := M.creationOrderedByMeasureNumberWeight
  addressedToHumanImagoDei := M.addressedToHumanImagoDei
  everyCreatedNatureIncludingBodyGood := M.everyCreatedNatureIncludingBodyGood
  godInfinitelyGreaterThanAllWorks := M.infinitelyGreaterYetPresentToInmostBeing
  godPresentInCreaturesInmostBeing := M.infinitelyGreaterYetPresentToInmostBeing
  godSustainsInBeingAtEveryMoment := M.godSustainsInBeingAtEveryMoment
  neverAbandonsCreationToItself := M.neverAbandonsCreationToItself
  creationInStateOfJourneying := M.creationGoodness.inStateOfJourneying = true
  providenceDispositionsGuideToPerfection := M.providenceDispositionsGuideToPerfection
  encompassesFutureFreeCreatureActs := M.encompassesFutureFreeCreatureActs
  providenceConcreteImmediateUniversal := M.concreteImmediateSolicitudeAndHistorySovereignty
  sovereigntyOverAllEventsAndPlans := M.concreteImmediateSolicitudeAndHistorySovereignty
  scriptureDirectAttributionRecallsPrimacy := M.scripturalDirectAttributionTeachesPrimacyAndTrust
  childlikeAbandonmentToFather := M.childlikeAbandonmentToFather
  cooperationTokenOfGoodnessNotWeakness := M.cooperationTokenOfGoodnessNotWeakness
  creaturesGrantedDignityOfRealCausality := M.creaturesGrantedDignityOfRealCausality
  humanStewardshipAndDeliberateCooperation := M.humanStewardshipAndDeliberateCooperation
  cooperationModesActive := M.cooperationModesActive
  firstCauseOperatesInAndThroughSecondary := M.firstCauseOperatesInAndThroughSecondary
  dependenceEnhancesCreatureDignity := M.dependenceEnhancesCreatureDignity
  withoutCreatorCreatureVanishes := M.withoutCreatorCreatureVanishes
  ultimateEndRequiresGrace := M.graceRequiredForUltimateEnd
  onlyWholeChristianFaithAnswersEvil := M.wholeChristianFaithAnswersEvilQuestion
  consentInvitedYetFreeRefusalPossible := M.consentInvitedYetFreeRefusalPossible
  omnipotenceCouldAlwaysMakeBetter := M.omnipotenceCouldAlwaysMakeBetter
  wisdomWilledJourneyingCosmosWithBecoming := M.wisdomWilledJourneyingCosmosWithBecoming
  physicalEvilAccompaniesBecomingUntilPerfection := M.physicalEvilAccompaniesBecomingUntilPerfection
  moralEvilFromFreeChoiceDefect := M.moralEvilFromFreeChoiceDefect
  moralEvilIncommensurablyWorseThanPhysical := M.moralEvilIncommensurablyWorseThanPhysical
  godNeverCauseOfMoralEvil := M.godNeverCauseOfMoralEvil
  permitsToRespectFreedomAndDrawGood := M.permitsToRespectFreedomAndDrawGood
  providenceDrawsGoodFromEvilConsequences := M.providenceDrawsGoodFromEvilConsequences
  crossOfChristSupremeRedemptionFromGreatestEvil := M.crossOfChristSupremeRedemptionFromGreatestEvil
  evilNeverBecomesGood := ∀ s : EvilSpecies, ¬ M.evilCalledGood s
  saintsConfirmAllWorksForGood := M.saintsConfirmAllWorksForGood
  godMasterOfWorldAndHistory := M.godMasterOfWorldAndHistory
  waysOfProvidenceHiddenUntilBeatificVision := M.fullWaysKnownOnlyInFaceToFaceSabbathRest
  creationWitnessToAlmightyLoveAndWisdom := M.firstStepTowardCovenantAndUniversalLoveWitness
  firstProclamationOfLovingGoodnessPlan := M.proclaimsPlanOfLovingGoodness
  planFindsGoalInNewCreationInChrist := M.creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist
  creationAppropriatedToFather := M.creationAppropriatedToFather
  trinityOneIndivisiblePrincipleOfCreation := M.trinityOneIndivisiblePrincipleOfCreation
  godCreatedUniverseDirectly := M.createdDirectlyWithoutIntermediary
  noCreatureHasInfinitePowerToCreateExNihilo := M.noCreatureHasInfinitePowerToCreate_DS3624
  createMeansGivingBeingOutOfNothing := M.createMeansGivingBeingOutOfNothing
  creaturesShareTruthGoodnessBeautyGlory := M.creaturesShareTruthGoodnessBeautyGlory
  godCreatedAndSustainsByWordSonAndCreatorSpirit := M.conservedThroughWordHeb1_3AndSpirit
  guidesAllCreaturesWithWisdomAndLoveToUltimateEnd := M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd
  christInvitesFilialTrustInFather := M.christFilialTrustInFather
  peterExhortsCastingAnxieties := M.peterExhortsCastingAnxieties_1Pet5_7
  permissionOfPhysicalAndMoralEvilIsMystery := M.permissionOfPhysicalAndMoralEvilIsMystery
  illuminatedByChristWhoDiedAndRoseToVanquishEvil := M.illuminatedByChristWhoDiedAndRoseToVanquishEvil
  permitsOnlyToDrawGoodFromEvil := M.permitsOnlyToDrawGoodFromEvil
  waysKnownFullyInEternalLife := M.waysKnownFullyInEternalLife

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
Any `(M, hBody)` directly satisfies Blind Track B's `CreatorBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorBody (toBlindBSystem M hBody) := by
  have hcat := hBody.creedAndChristologicalTelos
  have hsci := hBody.originEndAndScienceDistinction
  have hwv := hBody.worldviewOrthodoxyAndRejection
  have hgen := hBody.reasonFaithCovenantAndGenesis
  have het := hBody.eternalExNihiloCreation
  have htr := hBody.trinitarianCreativeOperation
  have hgl := hBody.gloryFreedomAndCorollaries
  have hwis := hBody.wisdomOrderAndGoodness
  have hcon := hBody.transcendenceAndConservation
  have hprv := hBody.providenceGovernanceAndTrust
  have hsec := hBody.secondaryCausalityAndGraceCooperation
  have hev := hBody.evilAndProvidenceTheodicy
  have hpst := hBody.pastoralAnchorsIntact
  exact
    { catechesis :=
        { creedOpeningAndPlan := ⟨hcat.1, hcat.2.1⟩
          christologicalCreationFoundation := ⟨hcat.2.2.1, hcat.2.2.2, hcat.2.2.1⟩
          originEndInseparability := ⟨hsci.1, hsci.1⟩
          empiricalScienceHarmony := ⟨hsci.2.1, hsci.2.1⟩
          metaScientificOriginAndEvilQuestion := ⟨hsci.2.2.1, hsci.2.2.2.1, hsci.2.2.2.2⟩
          sixRivalErrorsRejected :=
            ⟨fun e => hwv.2.1 (rivalOriginToA e) (rivalOriginToA_isOrthodox_false e), hwv.2.2⟩
          naturalCertaintyAndFaithLight := ⟨hgen.1, hgen.2.1, hgen.1⟩
          covenantCreatorOfAllNations := ⟨hgen.2.2.1, hgen.2.2.1⟩
          covenantFirstStepWitness := ⟨hgen.2.2.2.2.1, hgen.2.2.2.1⟩
          genesisCatecheticalCanon :=
            ⟨hgen.2.2.2.2.2.1,
             fun t => by
               cases t
               · exact hgen.2.2.2.2.2.2.1 .divineOriginAndEnd
               · exact hgen.2.2.2.2.2.2.1 .cosmicOrderAndGoodness
               · exact hgen.2.2.2.2.2.2.1 .humanVocation
               · exact ⟨hgen.2.2.2.2.2.2.1 .dramaOfSin, hgen.2.2.2.2.2.2.1 .promiseOfSalvation⟩,
             hgen.2.2.2.2.2.2.2⟩ }
      exNihiloAndGlory :=
        { genesisFirstWords := ⟨het.1, het.2.1, het.2.2.1⟩
          wordAndSpiritCreation := ⟨htr.1, htr.2.1, htr.2.2.1⟩
          trinitarianCommonOperation :=
            ⟨htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1,
             htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.1,
             htr.2.2.2.2.2.2.2.2.2.2.2.2⟩
          gloryFinalPurpose := ⟨hgl.1, hgl.2.1, hgl.2.2.1⟩
          gloryAndBeatitudeUnion := ⟨hgl.2.2.2.1, hgl.2.2.2.2.1, hgl.2.2.2.2.2.1⟩
          wisdomAndFreeWill := ⟨hgl.2.2.2.2.2.2.1, hgl.2.2.2.2.2.2.2.1⟩
          exNihiloWithoutPreexistentMatter := ⟨hgl.2.2.2.2.2.2.2.2.1, hgl.2.2.2.2.2.2.2.2.2.1, het.2.2.2.2.1⟩
          exNihiloResurrectionHope := hgl.2.2.2.2.2.2.2.2.2.2.1
          exNihiloNewCreationPower := hgl.2.2.2.2.2.2.2.2.2.2.2
          wisdomOrderAndCreationGoodness :=
            ⟨hwis.1, hwis.2.1, hwis.2.2.1, hwis.2.2.2.1, hwis.2.2.2.2.1⟩ }
      providenceAndCausality :=
        { isCreatorWitness := hBody.isCreatorWitness
          isCreatureWitness := hBody.isCreatureWitness
          creatorAnalogicalGood := hBody.creatorAnalogicalGood
          transcendenceAndIntimateImmanence := ⟨hcon.1, hcon.1, het.2.2.2.2.2.2.1, het.2.2.2.2.2.2.2⟩
          continuousConservationVsDeism := ⟨hcon.2.2.1, hcon.2.2.2.1, hcon.2.1⟩
          journeyingCosmosAndProvidence := ⟨hwis.2.2.2.2.2.2.2, hprv.1, hprv.2.1⟩
          concreteUniversalSolicitude := ⟨hprv.2.2.1, hprv.2.2.1⟩
          scripturalDirectAttribution := hprv.2.2.2
          creaturelyCausalDignity := ⟨hsec.1, hsec.2.1⟩
          humanFellowWorkersInProvidence :=
            ⟨hsec.2.2.2.2.2.1, hsec.2.2.2.2.2.2.1,
             hsec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hsec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          primaryAndSecondaryCausality :=
            ⟨hsec.2.2.2.2.2.2.2.2.1, hsec.2.2.2.2.2.2.2.2.2.1,
             hsec.2.2.2.2.2.2.2.2.2.2.1, hsec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hsec.2.2.2.2.2.2.2.2.2.2.2.1, hsec.2.2.1, hsec.2.2.2.1, hsec.2.2.2.2.1⟩ }
      evilAndProvidence :=
        { integralChristianAnswerToEvil := ⟨hev.1, hev.2.1⟩
          physicalEvilInJourneyingWorld := ⟨hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.1⟩
          moralEvilAsPrivationPermitted :=
            ⟨hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.1,
             hev.2.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.1,
             hev.2.2.2.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          redemptiveGoodFromEvilConsequences :=
            ⟨hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          eschatologicalHiddenWisdom :=
            ⟨hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
      pastoralAnchors :=
        { anchor281Valid :=
            ⟨hpst.1, hpst.2.1, M.pastoral281.validNode, M.pastoral281.validSpan, hpst.2.2.2.2.1⟩
          anchor305Valid :=
            ⟨hpst.2.2.2.2.2.1, hpst.2.2.2.2.2.2.1, M.pastoral305.validNode, M.pastoral305.validSpan,
             hpst.2.2.2.2.2.2.2.2.2.1⟩
          anchor313Valid :=
            ⟨hpst.2.2.2.2.2.2.2.2.2.2.1, hpst.2.2.2.2.2.2.2.2.2.2.2.1, M.pastoral313.validNode,
             M.pastoral313.validSpan, hpst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ } }

/-- Lift `BlindB.Pillar1.CreatorAndProvidence.CreatorSystem` into `CanonicalCreatorAndProvidenceModel`. -/
def blindBToCanonical
    (S : FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorSystem)
    (op : S.trinity.OperationAdExtra) :
    CanonicalCreatorAndProvidenceModel :=
  let cre : CreatorDomain := { S.primaryCause.creator with isEternal := true }
  let pc : PrimaryCausality := { S.primaryCause with creator := cre }
  let cg : CreationGoodness := { S.creationGoodness with primaryCause := pc }
  { trinity := S.trinity
    analogical := S.analogical
    creatorProfile := cre
    creatureProfile := S.creatureProfile
    divineSubject := S.divineSubject
    creatureSubject := S.creatureSubject
    creationGoodness := cg
    privatioBoni := S.privatioBoni
    primaryCause := pc
    secondaryAgent := S.secondaryAgent
    humanFreedom := S.humanFreedom
    graceCoop := S.graceCoop
    creationOp := op
    CreatureAgent := Bool
    isCreatureAgent := fun _ => True
    isHumanAgent := fun b => b = true
    humanImpliesCreature := fun _ _ => trivial
    sustainedAtEveryMoment := fun _ => S.godSustainsInBeingAtEveryMoment
    actsWithCreatedEfficacy := fun _ => S.creaturesGrantedDignityOfRealCausality
    freelyCollaboratesInProvidence := fun _ => S.humanStewardshipAndDeliberateCooperation
    vanishesIfSeveredFromCreator := fun _ => S.withoutCreatorCreatureVanishes
    OntologicalPrinciple := S.OntologicalPrinciple
    transcendentCreator := S.transcendentCreator
    createdUniverse := S.createdUniverse
    EvilCategory := S.EvilCategory
    physicalDefect := S.physicalDefect
    moralSin := S.moralSin
    pastoral281 := S.pastoral281
    pastoral305 := S.pastoral305
    pastoral313 := S.pastoral313
    pastoral322 := S.pastoral322
    worldviewHeld := fun w =>
      match w with
      | .christianCreationExNihilo => S.eternalGodGaveBeginningToAllOutsideSelf
      | .pantheism => ¬ S.christianFaithRejectsRivalError .pantheism
      | .necessaryEmanation => ¬ S.christianFaithRejectsRivalError .necessaryEmanation
      | .manichaeanDualism => ¬ S.christianFaithRejectsRivalError .manichaeanDualism
      | .gnosticAntiMatter => ¬ S.christianFaithRejectsRivalError .antiMaterialGnosticism
      | .deistWatchmaker => ¬ S.christianFaithRejectsRivalError .absenteeDeism
      | .eternalMaterialism => ¬ S.christianFaithRejectsRivalError .eternalMatterMaterialism
    genesisTruthAffirmed := fun t => S.genesisTruthsTaught (genesisTruthAToB t)
    creedConfessesAlmightyMakerOfSeenAndUnseen := S.creedConfessesAlmightyFatherCreator
    expositionOrderCreatorCreationFallRedemption := S.expositionOrderCreatorCreationFallRedemption
    creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist := S.envisagedNewCreationFromBeginning
    christMysteryIlluminatesCreation := S.christMysteryIlluminatesCreation
    originAndDestinyInseparableDecidingLifeDirection := S.originAndEndQuestionsInseparable
    empiricalScienceEnrichesWonderAndGratitude := S.naturalScienceEnrichesCosmicKnowledge
    meaningOfOriginAndEvilTranscendNaturalScience := S.ultimateMeaningBeyondNaturalSciences
    transcendentWisdomVsBlindChance := S.transcendentWisdomVsBlindChance
    raisesEvilAndLiberationQuestion := S.raisesEvilAndLiberationQuestion
    originInquiryUniversallyHuman := S.originInquiryUniversallyHuman
    naturalReasonCertaintyConfirmedAndEnlightenedByFaith := S.faithConfirmsAndEnlightensReason
    reasonOftenObscuredByError := S.reasonOftenObscuredByError
    progressiveRevelationToIsraelCreatorOfAllPeoples := S.covenantGodRevealedAsUniversalCreator
    firstStepTowardCovenantAndUniversalLoveWitness := S.firstStepTowardCovenantAndLoveWitness
    creationInseparableFromCovenant := S.creationInseparableFromCovenant
    genesis1To3PrincipalCatecheticalSource := S.genesis1To3PrincipalCatecheticalSource
    readInLightOfChristAndTradition := S.readInLightOfChristAndTradition
    corollaryAffirmed := fun _ => S.exNihiloExtendsToJustificationResurrectionFaithLight
    trinitarianRolesActive := S.trinitarianRolesActive
    eternalGodGaveBeginningToAllOutsideSelf := S.eternalGodGaveBeginningToAllOutsideSelf
    godAloneSubjectOfBara := S.godAloneSubjectOfBara
    totalityDependsOnCreator := S.totalityDependsOnCreator
    ntRevealsCreationThroughWordAndSpirit := S.ntRevealsCreationThroughWordAndSpirit
    sonUpholdsAndHoldsAllTogether := S.sonUpholdsAndHoldsAllTogether
    spiritIsCreatorGiverOfLife := S.spiritIsCreatorGiverOfLife
    creationIsCommonWorkOfTrinity := S.creationIsCommonWorkOfTrinity
    sonAndSpiritAsFathersHands := S.sonAndSpiritAsFathersHands
    worldMadeForGodsGlory := S.worldMadeForGodsGlory
    notToIncreaseOwnBeatitudeOrAttainPerfection := S.notToIncreaseDivinePerfectionOrBeatitude
    manifestsGoodnessInSpiritualAndCorporealOrders := S.manifestsGoodnessInSpiritualAndCorporealOrders
    gloryIsCommunicationOfGoodness := S.gloryIsCommunicationOfGoodness
    filialAdoptionAndLivingHumanVision := S.filialAdoptionAndLivingHumanVision
    gloryAssuredSimultaneouslyWithFilialBeatitude := S.ultimateGoalGodAllInAllWithBeatitude
    createdByFreeWillAndWisdomNotNecessityFateChance := S.createdByWisdomAndFreeWillNotNecessity
    creaturesShareBeingWisdomGoodness := S.creaturesShareBeingWisdomGoodness
    needsNoPreexistentMatterOrHelpNorEmanation := S.exNihiloNeedsNoPreexistentMatterOrHelp
    notNecessaryEmanationFromSubstance := S.notNecessaryEmanationFromSubstance
    exNihiloGroundsMartyrResurrectionHope := S.exNihiloGroundsResurrectionHope
    creationOrderedByMeasureNumberWeight := S.creationOrderedByMeasureNumberWeight
    addressedToHumanImagoDei := S.addressedToHumanImagoDei
    everyCreatedNatureIncludingBodyGood := S.everyCreatedNatureIncludingBodyGood
    cooperationModesActive := S.cooperationModesActive
    infinitelyGreaterYetPresentToInmostBeing := S.godInfinitelyGreaterThanAllWorks
    godSustainsInBeingAtEveryMoment := S.godSustainsInBeingAtEveryMoment
    neverAbandonsCreationToItself := S.neverAbandonsCreationToItself
    providenceDispositionsGuideToPerfection := S.providenceDispositionsGuideToPerfection
    encompassesFutureFreeCreatureActs := S.encompassesFutureFreeCreatureActs
    concreteImmediateSolicitudeAndHistorySovereignty := S.providenceConcreteImmediateUniversal
    scripturalDirectAttributionTeachesPrimacyAndTrust := S.scriptureDirectAttributionRecallsPrimacy
    childlikeAbandonmentToFather := S.childlikeAbandonmentToFather
    cooperationTokenOfGoodnessNotWeakness := S.cooperationTokenOfGoodnessNotWeakness
    creaturesGrantedDignityOfRealCausality := S.creaturesGrantedDignityOfRealCausality
    humanStewardshipAndDeliberateCooperation := S.humanStewardshipAndDeliberateCooperation
    firstCauseOperatesInAndThroughSecondary := S.firstCauseOperatesInAndThroughSecondary
    dependenceEnhancesCreatureDignity := S.dependenceEnhancesCreatureDignity
    withoutCreatorCreatureVanishes := S.withoutCreatorCreatureVanishes
    graceRequiredForUltimateEnd := S.ultimateEndRequiresGrace
    liturgicalCreationReadingsWitness := S.liturgicalCreationReadingsWitness
    evilPermitted := fun sp =>
      match sp with
      | .physicalEvil => S.physicalEvilAccompaniesBecomingUntilPerfection
      | .moralEvil => S.moralEvilFromFreeChoiceDefect
    evilCalledGood := fun _ => ¬ S.evilNeverBecomesGood
    wholeChristianFaithAnswersEvilQuestion := S.onlyWholeChristianFaithAnswersEvil
    consentInvitedYetFreeRefusalPossible := S.consentInvitedYetFreeRefusalPossible
    omnipotenceCouldAlwaysMakeBetter := S.omnipotenceCouldAlwaysMakeBetter
    wisdomWilledJourneyingCosmosWithBecoming := S.wisdomWilledJourneyingCosmosWithBecoming
    physicalEvilAccompaniesBecomingUntilPerfection := S.physicalEvilAccompaniesBecomingUntilPerfection
    moralEvilFromFreeChoiceDefect := S.moralEvilFromFreeChoiceDefect
    moralEvilIncommensurablyWorseThanPhysical := S.moralEvilIncommensurablyWorseThanPhysical
    godNeverCauseOfMoralEvil := S.godNeverCauseOfMoralEvil
    permitsToRespectFreedomAndDrawGood := S.permitsToRespectFreedomAndDrawGood
    providenceDrawsGoodFromEvilConsequences := S.providenceDrawsGoodFromEvilConsequences
    crossOfChristSupremeRedemptionFromGreatestEvil := S.crossOfChristSupremeRedemptionFromGreatestEvil
    evilNeverBecomesGood := S.evilNeverBecomesGood
    saintsConfirmAllWorksForGood := S.saintsConfirmAllWorksForGood
    godMasterOfWorldAndHistory := S.godMasterOfWorldAndHistory
    fullWaysKnownOnlyInFaceToFaceSabbathRest := S.waysOfProvidenceHiddenUntilBeatificVision
    proclaimsPlanOfLovingGoodness := S.firstProclamationOfLovingGoodnessPlan
    creationAppropriatedToFather := S.creationAppropriatedToFather
    trinityOneIndivisiblePrincipleOfCreation := S.trinityOneIndivisiblePrincipleOfCreation
    createdDirectlyWithoutIntermediary := S.godCreatedUniverseDirectly
    noCreatureHasInfinitePowerToCreate_DS3624 := S.noCreatureHasInfinitePowerToCreateExNihilo
    createMeansGivingBeingOutOfNothing := S.createMeansGivingBeingOutOfNothing
    creaturesShareTruthGoodnessBeautyGlory := S.creaturesShareTruthGoodnessBeautyGlory
    conservedThroughWordHeb1_3AndSpirit := S.godCreatedAndSustainsByWordSonAndCreatorSpirit
    guidesAllCreaturesWithWisdomAndLoveToUltimateEnd := S.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd
    christFilialTrustInFather := S.christInvitesFilialTrustInFather
    peterExhortsCastingAnxieties_1Pet5_7 := S.peterExhortsCastingAnxieties
    permissionOfPhysicalAndMoralEvilIsMystery := S.permissionOfPhysicalAndMoralEvilIsMystery
    illuminatedByChristWhoDiedAndRoseToVanquishEvil := S.illuminatedByChristWhoDiedAndRoseToVanquishEvil
    permitsOnlyToDrawGoodFromEvil := S.permitsOnlyToDrawGoodFromEvil
    waysKnownFullyInEternalLife := S.waysKnownFullyInEternalLife }

/--
@provenance ccc_id=279 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=314 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
Blind Track B (`CreatorBody S`) paired with an `OperationAdExtra` witness and bounded
structural validation for `S.pastoral322` satisfies `CanonicalCreatorAndProvidenceBody`.
-/
theorem blindB_implies_canonicalBody
    (S : FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorSystem)
    (hB : FormalCCC.BlindB.Pillar1.CreatorAndProvidence.CreatorBody S)
    (op : S.trinity.OperationAdExtra)
    (hOpFather : S.trinity.actsAdExtra S.trinity.father op)
    (h322 : S.pastoral322.node.cccId = 322 ∧
            S.pastoral322.node.primaryRegister = .R4_PASTORAL ∧
            S.pastoral322.span.cccId = 322 ∧
            S.pastoral322.span.spanEnd ≤ S.pastoral322.node.charLength) :
    CanonicalCreatorAndProvidenceBody (blindBToCanonical S op) := by
  have hcat := hB.catechesis
  have hex := hB.exNihiloAndGlory
  have hprv := hB.providenceAndCausality
  have hev := hB.evilAndProvidence
  have hpst := hB.pastoralAnchors
  have hcg : S.creationGoodness.isCanonical = true := hex.wisdomOrderAndCreationGoodness.2.2.2.1
  have hprimEq : S.creationGoodness.primaryCause = S.primaryCause :=
    hex.wisdomOrderAndCreationGoodness.2.2.2.2
  have hcgDecomp :
      S.primaryCause.exNihilo = true ∧
      S.primaryCause.sustainsInBeing = true ∧
      S.primaryCause.movesWithoutViolatingFreedom = true ∧
      S.primaryCause.creator.isInfinite = true ∧
      S.primaryCause.creator.isSimple = true ∧
      S.creationGoodness.orderedByDivineWisdom = true ∧
      S.creationGoodness.everyCreatedNatureGood = true ∧
      S.creationGoodness.inStateOfJourneying = true ∧
      S.creationGoodness.permitsFreeConsentAndTrial = true := by
    simp only [CreationGoodness.isCanonical, hprimEq, Bool.and_eq_true] at hcg
    rcases hcg with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hCgCanon : (blindBToCanonical S op).creationGoodness.isCanonical = true := by
    simp [blindBToCanonical, CreationGoodness.isCanonical,
      hcgDecomp.1, hcgDecomp.2.1, hcgDecomp.2.2.1, hcgDecomp.2.2.2.1,
      hcgDecomp.2.2.2.2.1, hcgDecomp.2.2.2.2.2.1, hcgDecomp.2.2.2.2.2.2.1,
      hcgDecomp.2.2.2.2.2.2.2.1, hcgDecomp.2.2.2.2.2.2.2.2]
  have hInsep := hex.trinitarianCommonOperation.2.2.2.2.2.2
  have hOpSon : S.trinity.actsAdExtra S.trinity.son op :=
    (hInsep S.trinity.father S.trinity.son op).mp hOpFather
  have hOpSpir : S.trinity.actsAdExtra S.trinity.holySpirit op :=
    (hInsep S.trinity.father S.trinity.holySpirit op).mp hOpFather
  refine
    { creatorDistinctFromWorld := S.creatorDistinctFromWorld
      evilCategoriesDistinct := S.evilCategoriesDistinct
      isCreatorWitness := hprv.isCreatorWitness
      isCreatureWitness := hprv.isCreatureWitness
      creatorAnalogicalGood := hprv.creatorAnalogicalGood
      creedAndChristologicalTelos :=
        ⟨hcat.creedOpeningAndPlan.1, hcat.creedOpeningAndPlan.2,
         hcat.christologicalCreationFoundation.2.2, hcat.christologicalCreationFoundation.2.1⟩
      originEndAndScienceDistinction :=
        ⟨hcat.originEndInseparability.1, hcat.empiricalScienceHarmony.1,
         hcat.metaScientificOriginAndEvilQuestion.1,
         hcat.metaScientificOriginAndEvilQuestion.2.1,
         hcat.metaScientificOriginAndEvilQuestion.2.2⟩
      worldviewOrthodoxyAndRejection :=
        ⟨hex.genesisFirstWords.1,
         fun w hbad hw => by
           rcases originAToRival_cover w hbad with ⟨e, rfl⟩
           cases e <;> exact hw (hcat.sixRivalErrorsRejected.1 _),
         hcat.sixRivalErrorsRejected.2⟩
      reasonFaithCovenantAndGenesis :=
        ⟨hcat.naturalCertaintyAndFaithLight.2.2,
         hcat.naturalCertaintyAndFaithLight.2.1,
         hcat.covenantCreatorOfAllNations.1,
         hcat.covenantFirstStepWitness.2,
         hcat.covenantFirstStepWitness.1,
         hcat.genesisCatecheticalCanon.1,
         fun t => by
           cases t
           · exact hcat.genesisCatecheticalCanon.2.1 .originAndEndInGod
           · exact hcat.genesisCatecheticalCanon.2.1 .cosmicOrderAndGoodness
           · exact hcat.genesisCatecheticalCanon.2.1 .humanVocation
           · exact hcat.genesisCatecheticalCanon.2.1 .sinDramaAndSalvationHope
           · exact hcat.genesisCatecheticalCanon.2.1 .sinDramaAndSalvationHope,
         hcat.genesisCatecheticalCanon.2.2⟩
      eternalExNihiloCreation :=
        ⟨hex.genesisFirstWords.1, hex.genesisFirstWords.2.1, hex.genesisFirstWords.2.2,
         rfl, hcgDecomp.1, rfl, hcgDecomp.2.2.2.1, hcgDecomp.2.2.2.2.1⟩
      trinitarianCreativeOperation :=
        ⟨hex.wordAndSpiritCreation.1, hex.wordAndSpiritCreation.2.1, hex.wordAndSpiritCreation.2.2,
         hex.trinitarianCommonOperation.1, hex.trinitarianCommonOperation.2.1,
         hex.trinitarianCommonOperation.2.2.1,
         hex.trinitarianCommonOperation.2.2.2.1,
         hex.trinitarianCommonOperation.2.2.2.2.1,
         hex.trinitarianCommonOperation.2.2.2.2.2.1,
         hOpFather, hOpSon, hOpSpir, hInsep⟩
      gloryFreedomAndCorollaries :=
        ⟨hex.gloryFinalPurpose.1, hex.gloryFinalPurpose.2.1, hex.gloryFinalPurpose.2.2,
         hex.gloryAndBeatitudeUnion.1, hex.gloryAndBeatitudeUnion.2.1, hex.gloryAndBeatitudeUnion.2.2,
         hex.wisdomAndFreeWill.1, hex.wisdomAndFreeWill.2,
         hex.exNihiloWithoutPreexistentMatter.1, hex.exNihiloWithoutPreexistentMatter.2.1,
         hex.exNihiloResurrectionHope, fun _ => hex.exNihiloNewCreationPower⟩
      wisdomOrderAndGoodness :=
        ⟨hex.wisdomOrderAndCreationGoodness.1, hex.wisdomOrderAndCreationGoodness.2.1,
         hex.wisdomOrderAndCreationGoodness.2.2.1, hCgCanon, rfl,
         hcgDecomp.2.2.2.2.2.1, hcgDecomp.2.2.2.2.2.2.1, hcgDecomp.2.2.2.2.2.2.2.1⟩
      transcendenceAndConservation :=
        ⟨hprv.transcendenceAndIntimateImmanence.1, hcgDecomp.2.1,
         hprv.continuousConservationVsDeism.1, hprv.continuousConservationVsDeism.2.1,
         fun _ _ => hprv.continuousConservationVsDeism.1⟩
      providenceGovernanceAndTrust :=
        ⟨hprv.journeyingCosmosAndProvidence.2.1, hprv.journeyingCosmosAndProvidence.2.2,
         hprv.concreteUniversalSolicitude.1, hprv.scripturalDirectAttribution⟩
      secondaryCausalityAndGraceCooperation :=
        ⟨hprv.creaturelyCausalDignity.1, hprv.creaturelyCausalDignity.2,
         hprv.primaryAndSecondaryCausality.2.2.2.2.2.1,
         hprv.primaryAndSecondaryCausality.2.2.2.2.2.2.1,
         hprv.primaryAndSecondaryCausality.2.2.2.2.2.2.2,
         hprv.humanFellowWorkersInProvidence.1,
         hprv.humanFellowWorkersInProvidence.2.1,
         fun _ _ => ⟨hprv.creaturelyCausalDignity.2, hprv.humanFellowWorkersInProvidence.1⟩,
         hprv.primaryAndSecondaryCausality.1,
         hprv.primaryAndSecondaryCausality.2.1,
         hprv.primaryAndSecondaryCausality.2.2.1,
         hcgDecomp.2.2.1,
         fun _ _ => hprv.primaryAndSecondaryCausality.2.2.1,
         hprv.primaryAndSecondaryCausality.2.2.2.1,
         hprv.humanFellowWorkersInProvidence.2.2.1,
         hprv.humanFellowWorkersInProvidence.2.2.2⟩
      evilAndProvidenceTheodicy :=
        ⟨hev.integralChristianAnswerToEvil.1, hev.integralChristianAnswerToEvil.2,
         hev.physicalEvilInJourneyingWorld.1, hev.physicalEvilInJourneyingWorld.2.1,
         hev.physicalEvilInJourneyingWorld.2.2,
         hev.physicalEvilInJourneyingWorld.2.2,
         hev.moralEvilAsPrivationPermitted.1,
         hev.moralEvilAsPrivationPermitted.1,
         hev.moralEvilAsPrivationPermitted.2.1,
         hev.moralEvilAsPrivationPermitted.2.2.1,
         hev.moralEvilAsPrivationPermitted.2.2.2.1,
         hev.moralEvilAsPrivationPermitted.2.2.2.2.1,
         hev.moralEvilAsPrivationPermitted.2.2.2.2.2.1,
         hev.moralEvilAsPrivationPermitted.2.2.2.2.2.2,
         hev.redemptiveGoodFromEvilConsequences.1,
         hev.redemptiveGoodFromEvilConsequences.2.1,
         hev.redemptiveGoodFromEvilConsequences.2.2,
         fun _ h => h hev.redemptiveGoodFromEvilConsequences.2.2,
         hev.eschatologicalHiddenWisdom.1,
         hev.eschatologicalHiddenWisdom.2⟩
      pastoralAnchorsIntact :=
        ⟨hpst.anchor281Valid.1, hpst.anchor281Valid.2.1,
         S.pastoral281.matches_node_id.trans hpst.anchor281Valid.1,
         S.pastoral281.span_bounded.2, hpst.anchor281Valid.2.2.2.2,
         hpst.anchor305Valid.1, hpst.anchor305Valid.2.1,
         S.pastoral305.matches_node_id.trans hpst.anchor305Valid.1,
         S.pastoral305.span_bounded.2, hpst.anchor305Valid.2.2.2.2,
         hpst.anchor313Valid.1, hpst.anchor313Valid.2.1,
         S.pastoral313.matches_node_id.trans hpst.anchor313Valid.1,
         S.pastoral313.span_bounded.2, hpst.anchor313Valid.2.2.2.2,
         h322.1, h322.2.1, h322.2.2.1, h322.2.2.2⟩ }

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `10` *In Brief* propositions (`CCC 315..324`)
between `CanonicalCreatorAndProvidenceModel` and `BlindA.Pillar1.CreatorAndProvidence`,
explicitly isolating `IP-1226` for `BlindA`'s direct `321` smoothing.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1226 : IP1226_ProvidenceWisdomLoveTeleologyBridge
      M.creationGoodness.orderedByDivineWisdom
      M.primaryCause.sustainsInBeing
      M.providenceDispositionsGuideToPerfection
      M.wisdomWilledJourneyingCosmosWithBecoming
      M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd) :
    let A := toBlindADoctrine M hBody
    (InBrief315 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief315 A) ∧
    (InBrief316 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief316 A) ∧
    (InBrief317 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief317 A) ∧
    (InBrief318 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief318 A) ∧
    (InBrief319 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief319 A) ∧
    (InBrief320 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief320 A) ∧
    (InBrief321 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief321 A) ∧
    (InBrief322 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief322 A) ∧
    (InBrief323 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief323 A) ∧
    (InBrief324 M ↔ FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief324 A) := by
  intro A
  have hc317 := body_directly_entails_inBrief317_core M hBody
  have hc321 := body_directly_entails_inBrief321_core M hBody
  have hp := hBody.pastoralAnchorsIntact
  have htr := hBody.trinitarianCreativeOperation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.reasonFaithCovenantAndGenesis.2.2.2.1,
        hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.1,
        hBody.creedAndChristologicalTelos.2.2.1,
        h.1.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hBody.creedAndChristologicalTelos.1,
        htr.2.2.2.2.2.2.2.2.2.1,
        htr.2.2.2.2.2.2.2.2.2.2.1,
        htr.2.2.2.2.2.2.2.2.2.2.2.1,
        h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.2.1, rfl, rfl, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc317.1, hc317.2.1, hc317.2.2.1, hc317.2.2.2, h.1.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, ⟨h.2.1, h.2.2⟩⟩⟩
    · intro h
      exact ⟨hBody.eternalExNihiloCreation.2.2.2.2.2.2.1, h.1.2.1, h.1.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.2.1, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.gloryFreedomAndCorollaries.1,
        hBody.wisdomOrderAndGoodness.2.2.2.1,
        hBody.gloryFreedomAndCorollaries.2.2.2.2.2.1,
        h.1.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2⟩⟩
    · intro h
      exact ⟨hBody.transcendenceAndConservation.2.1,
        htr.2.2.2.2.2.2.2.1,
        h.1.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.CreatorAndProvidence.body_directly_entails_inBrief321 A
    · intro _
      exact body_entails_inBrief321 M hBody hip1226
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        M.pastoral322.validNode,
        M.pastoral322.validSpan,
        h.1.2.2.1, h.1.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.CreatorAndProvidence.body_directly_entails_inBrief323 A
    · intro _
      exact body_directly_entails_inBrief323 M hBody
  · constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.1, rfl, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1,
        hBody.evilAndProvidenceTheodicy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=322 span=0..211 register=R4_PASTORAL
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `10` *In Brief* propositions (`CCC 315..324`)
between `CanonicalCreatorAndProvidenceModel` and `BlindB.Pillar1.CreatorAndProvidence`,
with zero additional bridge discrepancies.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M) :
    let S := toBlindBSystem M hBody
    (InBrief315 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief315 S) ∧
    (InBrief316 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief316 S) ∧
    (InBrief317 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief317 S) ∧
    (InBrief318 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief318 S) ∧
    (InBrief319 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief319 S) ∧
    (InBrief320 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief320 S) ∧
    (InBrief321 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief321 S) ∧
    (InBrief322 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief322 S) ∧
    (InBrief323 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief323 S) ∧
    (InBrief324 M ↔ FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief324 S) := by
  intro S
  have hc317 := body_directly_entails_inBrief317_core M hBody
  have hc321 := body_directly_entails_inBrief321_core M hBody
  have htr := hBody.trinitarianCreativeOperation
  have hev := hBody.evilAndProvidenceTheodicy
  have hBB := canonicalBody_implies_blindB M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Iff.rfl, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2.2, h.2.2.1⟩
    · intro h; exact ⟨h.1, hBody.gloryFreedomAndCorollaries.2.2.2.2.2.2.1, h.2.2, h.2.1⟩
  · constructor
    · intro h; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · intro h
      exact ⟨hBody.creedAndChristologicalTelos.1,
        htr.2.2.2.2.2.2.2.2.2.1,
        htr.2.2.2.2.2.2.2.2.2.2.1,
        htr.2.2.2.2.2.2.2.2.2.2.2.1,
        h.1, h.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨h.1, hc317.2.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2⟩
    · intro h; exact ⟨hBody.eternalExNihiloCreation.2.2.2.2.2.2.1, h.1, h.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2.2⟩
    · intro h
      exact ⟨h.1, hBody.wisdomOrderAndGoodness.2.2.2.1,
        hBody.gloryFreedomAndCorollaries.2.2.2.2.2.1, h.2⟩
  · constructor
    · intro h; exact h.2.2
    · intro h
      exact ⟨hBody.transcendenceAndConservation.2.1, htr.2.2.2.2.2.2.2.1, h⟩
  · constructor
    · intro h; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · intro h
      exact ⟨hc321.1, hc321.2.1, hc321.2.2.1, hc321.2.2.2.1, h.1, h.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.CreatorAndProvidence.body_entails_inBrief_323 S hBB
    · intro _
      exact body_directly_entails_inBrief323 M hBody
  · constructor
    · intro h; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hev.2.2.2.2.2.1, hev.2.2.2.2.2.2.1,
        hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/--
@provenance ccc_id=315 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=321 span=0..128 register=R1_ONTOLOGY
@provenance ccc_id=324 span=0..322 register=R1_ONTOLOGY
Direct transitive `BlindA ↔ BlindB` equivalence across all `10` *In Brief* propositions
(`CCC 315..324`) mediated by `CanonicalCreatorAndProvidenceModel`, explicitly isolating `IP-1226`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalCreatorAndProvidenceModel) (hBody : CanonicalCreatorAndProvidenceBody M)
    (hip1226 : IP1226_ProvidenceWisdomLoveTeleologyBridge
      M.creationGoodness.orderedByDivineWisdom
      M.primaryCause.sustainsInBeing
      M.providenceDispositionsGuideToPerfection
      M.wisdomWilledJourneyingCosmosWithBecoming
      M.guidesAllCreaturesWithWisdomAndLoveToUltimateEnd) :
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief315 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief315 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief316 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief316 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief317 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief317 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief318 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief318 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief319 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief319 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief320 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief320 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief321 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief321 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief322 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief322 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief323 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief323 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.CreatorAndProvidence.InBrief324 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.CreatorAndProvidence.InBrief324 (toBlindBSystem M hBody)) := by
  have hA := canonical_inBrief_iff_blindA M hBody hip1226
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.2.symm.trans hB.2.2.2.2.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence
