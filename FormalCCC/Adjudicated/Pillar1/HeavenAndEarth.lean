import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.HeavenAndEarth
import FormalCCC.ImplicitPremises.Pillar1.HeavenAndEarth

/-!
Adjudicated canonical formalization of Cluster `P1_12_HeavenAndEarth`
(`CCC 325..354`, Tier 2, `inBriefBlock_10` / `B10`):
- Locks `CanonicalHeavenAndEarthModel`, `CanonicalHeavenAndEarthBody` (`CCC 325..349`),
  and `HeavenAndEarthInBriefPredicates` (`CCC 350..354`).
- Integrates `Kernel.Ontology` (`TrinitarianOntology`, `AnalogicalPredicationSystem`,
  `PrimaryCausality`), `Kernel.CreedExt` (`CreationGoodness`, `CompositeHumanNature`),
  `Kernel.Sacramental` (`EcclesialContext`), `Kernel.Deontic` (`MoralAct`,
  `intrinsic_evil_object_never_good`), and `Kernel.Pastoral` (`8` `R4_PASTORAL` anchors).
- Independent adjudicator review strengthens Blind Track A by adding `CompositeHumanNature`
  (*spirit and body*, `327`), explicit non-corporeal angelic separation (`328`),
  primordial temporal beginning (`338`), Benedictine liturgical worship priority (`347`),
  and redemptive splendor exceeding first creation (`349`).
- Preserves direct zero-bridge Body cores (`350, 351, 353, 354`), isolates all five
  non-redundant bridges (`IP-1240 .. IP-1244`), and proves `BlindA ↔ Canonical`.
-/

namespace FormalCCC.Adjudicated.Pillar1.HeavenAndEarth

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.HeavenAndEarth
open FormalCCC.BlindA.Pillar1.HeavenAndEarth
  (HeavenSemanticMode CreatedOrderKind AngelicAspect CreationDayHorizon
   AngelicLiturgicalParticipation HeavenAndEarthPastoralRegistry)

/-! ## Section 1: Block `B10` Alignment & `R4_PASTORAL` Anchors (`332..336, 344, 345, 352`) -/

private theorem hLen06 : p1Chunk06.length = 50 := p1Chunk06_len
private theorem hLen07 : p1Chunk07.length = 50 := p1Chunk07_len

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Ordered sequence of all `30` structural `ParagraphNode`s (`CCC 325..354`) in `P1_12`.
-/
def adjHeavenNodes : List ParagraphNode :=
  p1Chunk06.drop 24 ++ p1Chunk07.take 4

/-- @provenance ccc_id=332 span=0..515 register=R4_PASTORAL -/
def adjNode332 : ParagraphNode := p1Chunk06[31]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=333 span=0..738 register=R4_PASTORAL -/
def adjNode333 : ParagraphNode := p1Chunk06[32]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=334 span=0..103 register=R4_PASTORAL -/
def adjNode334 : ParagraphNode := p1Chunk06[33]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=335 span=0..401 register=R4_PASTORAL -/
def adjNode335 : ParagraphNode := p1Chunk06[34]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=336 span=0..296 register=R4_PASTORAL -/
def adjNode336 : ParagraphNode := p1Chunk06[35]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=344 span=0..658 register=R4_PASTORAL -/
def adjNode344 : ParagraphNode := p1Chunk06[43]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=345 span=0..308 register=R4_PASTORAL -/
def adjNode345 : ParagraphNode := p1Chunk06[44]'(by rw [hLen06]; omega)
/-- @provenance ccc_id=352 span=0..101 register=R4_PASTORAL -/
def adjNode352 : ParagraphNode := p1Chunk07[1]'(by rw [hLen07]; omega)

/-- @provenance ccc_id=332 span=0..515 register=R4_PASTORAL -/
def adjPastoralAnchor_332 : PastoralAnchor :=
  { node := adjNode332
    span := { cccId := 332, spanStart := 0, spanEnd := 515, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=332 span=0..515 register=R4_PASTORAL -/
def adjLiturgicalAnchor_332 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_332
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=333 span=0..738 register=R4_PASTORAL -/
def adjPastoralAnchor_333 : PastoralAnchor :=
  { node := adjNode333
    span := { cccId := 333, spanStart := 0, spanEnd := 738, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=333 span=0..738 register=R4_PASTORAL -/
def adjLiturgicalAnchor_333 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_333
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=334 span=0..103 register=R4_PASTORAL -/
def adjPastoralAnchor_334 : PastoralAnchor :=
  { node := adjNode334
    span := { cccId := 334, spanStart := 0, spanEnd := 103, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=334 span=0..103 register=R4_PASTORAL -/
def adjLiturgicalAnchor_334 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_334
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=335 span=0..401 register=R4_PASTORAL -/
def adjPastoralAnchor_335 : PastoralAnchor :=
  { node := adjNode335
    span := { cccId := 335, spanStart := 0, spanEnd := 401, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=335 span=0..401 register=R4_PASTORAL -/
def adjAngelicLiturgy335 : AngelicLiturgicalParticipation where
  pastoral := adjPastoralAnchor_335
  liturgicalContext := { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  joinsThriceHolyAdoration := true
  invokesFuneralAssistance := true
  commemoratesNamedArchangelsAndGuardians := true
  matchesNode335 := rfl
  supportsSacramentalSecondary := rfl
  normativeLiturgy := rfl

/-- @provenance ccc_id=336 span=0..296 register=R4_PASTORAL -/
def adjPastoralAnchor_336 : PastoralAnchor :=
  { node := adjNode336
    span := { cccId := 336, spanStart := 0, spanEnd := 296, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=336 span=0..296 register=R4_PASTORAL -/
def adjLiturgicalAnchor_336 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_336
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=344 span=0..658 register=R4_PASTORAL -/
def adjPastoralAnchor_344 : PastoralAnchor :=
  { node := adjNode344
    span := { cccId := 344, spanStart := 0, spanEnd := 658, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=345 span=0..308 register=R4_PASTORAL -/
def adjPastoralAnchor_345 : PastoralAnchor :=
  { node := adjNode345
    span := { cccId := 345, spanStart := 0, spanEnd := 308, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- @provenance ccc_id=345 span=0..308 register=R4_PASTORAL -/
def adjLiturgicalAnchor_345 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_345
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=352 span=0..101 register=R4_PASTORAL -/
def adjPastoralAnchor_352 : PastoralAnchor :=
  { node := adjNode352
    span := { cccId := 352, spanStart := 0, spanEnd := 101, register := .R4_PASTORAL }
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/--
@provenance ccc_id=332 span=0..515 register=R4_PASTORAL
@provenance ccc_id=335 span=0..401 register=R4_PASTORAL
@provenance ccc_id=344 span=0..658 register=R4_PASTORAL
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
Canonical `Kernel.Pastoral` registry for all `8` `R4_PASTORAL` paragraphs in `CCC 325..354`.
-/
def adjHeavenPastoralRegistry : HeavenAndEarthPastoralRegistry where
  lpa332 := adjLiturgicalAnchor_332
  lpa333 := adjLiturgicalAnchor_333
  lpa334 := adjLiturgicalAnchor_334
  liturgy335 := adjAngelicLiturgy335
  lpa336 := adjLiturgicalAnchor_336
  pa344 := adjPastoralAnchor_344
  lpa345 := adjLiturgicalAnchor_345
  pa352 := adjPastoralAnchor_352
  idsExact := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def adjPastoralAnchorsFromRegistry
    (R : HeavenAndEarthPastoralRegistry) : List PastoralAnchor :=
  [ R.lpa332.anchor, R.lpa333.anchor, R.lpa334.anchor, R.liturgy335.pastoral,
    R.lpa336.anchor, R.pa344, R.lpa345.anchor, R.pa352 ]

def expectedHeavenPastoralIds : List Nat :=
  [332, 333, 334, 335, 336, 344, 345, 352]

def registryIdsExactProp (R : HeavenAndEarthPastoralRegistry) : Prop :=
  R.lpa332.anchor.node.cccId = 332 ∧
  R.lpa333.anchor.node.cccId = 333 ∧
  R.lpa334.anchor.node.cccId = 334 ∧
  R.liturgy335.pastoral.node.cccId = 335 ∧
  R.lpa336.anchor.node.cccId = 336 ∧
  R.pa344.node.cccId = 344 ∧
  R.lpa345.anchor.node.cccId = 345 ∧
  R.pa352.node.cccId = 352

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Structural alignment verifying `inBriefBlock_10` (`B10`), `30` consecutive IDs (`325..354`),
register breakdown (`18 R1`, `1 R2`, `3 R3`, `8 R4`), and universal node validity.
-/
theorem adjudicated_inBriefBlock_B10_aligned :
    inBriefBlock_10.blockId = "B10" ∧
    inBriefBlock_10.pillar = 1 ∧
    blockValid inBriefBlock_10 = true ∧
    inBriefBlock_10.isCrossArticle = false ∧
    inBriefBlock_10.bodyIds = List.range' 325 25 ∧
    inBriefBlock_10.inBriefIds = [350, 351, 352, 353, 354] ∧
    adjHeavenNodes.length = 30 ∧
    adjHeavenNodes.map (·.cccId) = inBriefBlock_10.bodyIds ++ inBriefBlock_10.inBriefIds ∧
    adjHeavenNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 18 ∧
    adjHeavenNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    adjHeavenNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    adjHeavenNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 8 ∧
    adjHeavenNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Frozen Canonical Structures -/

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=327 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=328 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=338 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=339 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=342 span=0..316 register=R1_ONTOLOGY
@provenance ccc_id=346 span=0..322 register=R3_DEONTIC
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY
Canonical adjudicated model for `P1_12_HeavenAndEarth` (`CCC 325..354`), unifying
`Kernel.Ontology`, `Kernel.CreedExt` (`CreationGoodness`, `CompositeHumanNature`),
`Kernel.Sacramental` (`EcclesialContext`), `Kernel.Deontic` (`MoralAct`), and
`Kernel.Pastoral` anchors (`332..336, 344, 345, 352`) while keeping uncovered
*In Brief* bridge targets (`IP-1240 .. IP-1244`) outside `CanonicalHeavenAndEarthBody`.
-/
structure CanonicalHeavenAndEarthModel where
  -- Kernel structures
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  primaryCause : PrimaryCausality
  goodness : CreationGoodness
  humanAnthropology : CompositeHumanNature
  worshipContext : EcclesialContext
  respectfulStewardshipAct : MoralAct
  disorderedExploitationAct : MoralAct
  -- Domain carriers & relations
  AngelEntity : Type
  isAngel : AngelEntity → Prop
  isNonCorporealSpirit : AngelEntity → Prop
  hasMaterialBody : AngelEntity → Prop
  hasIntellectAndWill : AngelEntity → Prop
  isPersonalAndImmortal : AngelEntity → Prop
  surpassesVisibleCreatures : AngelEntity → Prop
  createdThroughAndForSon : AngelEntity → Prop
  beholdsFatherFaceAndObeys : AngelEntity → Prop
  sentForHeirsOfSalvation : AngelEntity → Prop
  angelAsCreature : AngelEntity → analogical.Entity
  VisibleCreature : Type
  isVisibleCreature : VisibleCreature → Prop
  isHumanVertex : VisibleCreature → Prop
  isSparrowOrNonHuman : VisibleCreature → Prop
  owesExistenceToCreator : VisibleCreature → Prop
  possessesProperGoodnessAndLaws : VisibleCreature → Prop
  dependsMutuallyOnOtherCreatures : VisibleCreature → Prop
  caredForByGod : VisibleCreature → Prop
  surpassedInValueByHuman : VisibleCreature → Prop
  createdInOrder : CreatedOrderKind → Prop
  /-- @provenance ccc_id=326 span=0..542 register=R1_ONTOLOGY -/
  heavenSenseActive : HeavenSemanticMode → Prop
  dayAttained : CreationDayHorizon → Prop
  -- Seen/unseen & angelology (`325..331`)
  /-- @provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY -/
  creedsConfessMakerOfSeenAndUnseen : Bool
  /-- @provenance ccc_id=328 span=0..186 register=R1_ONTOLOGY -/
  angelsExistAsDogmaOfFaith : ∃ a : AngelEntity, isAngel a
  -- Visible cosmos, stewardship, Sabbath worship, and eighth day (`337..343, 346..349`)
  /-- @provenance ccc_id=338 span=0..289 register=R1_ONTOLOGY -/
  timeBegunWithCreation : Prop
  /-- @provenance ccc_id=339 span=380..640 register=R1_ONTOLOGY -/
  disorderedUseInsultsCreatorAndHarmsCosmos : Bool
  /-- @provenance ccc_id=341 span=0..402 register=R1_ONTOLOGY -/
  orderedDiversityBeautyAndScientificNaturalLaws : Bool
  /-- @provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL -/
  nothingTakesPrecedenceOverOpusDei : Prop
  rightOrderOfHumanConcerns : Prop
  /-- @provenance ccc_id=348 span=0..158 register=R3_DEONTIC -/
  commandmentsCorrespondToCreationWisdom : Bool
  /-- @provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY -/
  redemptionSurpassesFirstCreationSplendor : Prop
  -- Verified `8` `R4_PASTORAL` anchors (`332..336, 344, 345, 352`)
  pastoralRegistry : HeavenAndEarthPastoralRegistry
  pastoralAnchors : List PastoralAnchor
  -- Unassumed *In Brief* bridge targets (`350..354`)
  /-- @provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY -/
  aquinasUniversalAngelicCooperationForAllBenefit : Prop
  /-- @provenance ccc_id=351 span=0..116 register=R1_ONTOLOGY -/
  angelsServeChristEspeciallyInHumanSavingMission : Prop
  /-- @provenance ccc_id=352 span=0..101 register=R4_PASTORAL -/
  churchVeneratesAndAngelsProtectEveryHumanBeing : Prop
  /-- @provenance ccc_id=353 span=120..251 register=R1_ONTOLOGY -/
  materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan : Prop
  /-- @provenance ccc_id=354 span=0..151 register=R3_DEONTIC -/
  natureDerivedRelationsAsFoundationForMorality : Prop

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=326 span=0..542 register=R1_ONTOLOGY
@provenance ccc_id=327 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=330 span=0..200 register=R1_ONTOLOGY
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=335 span=0..401 register=R4_PASTORAL
@provenance ccc_id=338 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=339 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=343 span=0..154 register=R1_ONTOLOGY
@provenance ccc_id=346 span=0..322 register=R3_DEONTIC
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY
Adjudicated Body doctrine scoped strictly to `CCC 325..349` (`inBriefBlock_10.bodyIds`)
plus structural `R4_PASTORAL` registry bounds, keeping `IP-1240 .. IP-1244` unassumed.
-/
structure CanonicalHeavenAndEarthBody (M : CanonicalHeavenAndEarthModel) : Prop where
  -- Seen/unseen & angelology (`325..331`)
  creedsConfessMakerOfSeenAndUnseen : M.creedsConfessMakerOfSeenAndUnseen = true
  heavenAndEarthUniteAndDistinguishTotality :
    ∀ m : HeavenSemanticMode, M.heavenSenseActive m
  lateranFourSimultaneousSpiritualCorporealAndHuman :
    M.primaryCause.exNihilo = true ∧
    M.primaryCause.creator.isEternal = true ∧
    (∀ o : CreatedOrderKind, M.createdInOrder o) ∧
    M.humanAnthropology.isCanonical = true
  angelsPurelySpiritualNonCorporeal :
    ∀ a : M.AngelEntity, M.isAngel a →
      M.isNonCorporealSpirit a ∧ ¬ M.hasMaterialBody a ∧
      M.analogical.isCreature (M.angelAsCreature a)
  augustineSpiritNatureMessengerOffice :
    (AngelicAspect.natureIsSpirit ≠ AngelicAspect.officeIsMessengerAndServant) ∧
    (∀ a : M.AngelEntity, M.isAngel a → M.beholdsFatherFaceAndObeys a)
  personalImmortalSurpassingVisible :
    ∀ a : M.AngelEntity, M.isAngel a →
      M.hasIntellectAndWill a ∧ M.isPersonalAndImmortal a ∧ M.surpassesVisibleCreatures a
  christCenterOfAngelicWorld :
    M.trinity.father ≠ M.trinity.son ∧
    (∀ a : M.AngelEntity, M.isAngel a →
      M.createdThroughAndForSon a ∧ M.sentForHeirsOfSalvation a)
  -- Visible cosmos (`337..343`)
  symbolicSixDaysSalvificTruthsAndPraiseOrder :
    M.goodness.isCanonical = true ∧
    M.goodness.primaryCause = M.primaryCause ∧
    M.goodness.orderedByDivineWisdom = true ∧
    M.goodness.everyCreatedNatureGood = true
  primordialExNihiloRootsCosmosAndTime :
    M.timeBegunWithCreation ∧
    M.goodness.creatureNature.isTemporal = true ∧
    (∀ v : M.VisibleCreature, M.isVisibleCreature v → M.owesExistenceToCreator v)
  particularGoodnessStabilityAndAntiAbuseDuty :
    (∀ v : M.VisibleCreature, M.isVisibleCreature v → M.possessesProperGoodnessAndLaws v) ∧
    M.disorderedUseInsultsCreatorAndHarmsCosmos = true
  interdependencePrecludesSelfSufficiency :
    ∀ v : M.VisibleCreature, M.isVisibleCreature v → M.dependsMutuallyOnOtherCreatures v
  orderedDiversityBeautyAndScientificNaturalLaws :
    M.orderedDiversityBeautyAndScientificNaturalLaws = true
  hierarchyCaresForLeastYetElevatesHumanity :
    (∀ v : M.VisibleCreature, M.isVisibleCreature v → M.caredForByGod v) ∧
    (∀ s : M.VisibleCreature, M.isSparrowOrNonHuman s →
      M.isVisibleCreature s ∧ M.surpassedInValueByHuman s)
  humanityIsSummitOfVisibleCreation :
    ∃ h : M.VisibleCreature, M.isVisibleCreature h ∧ M.isHumanVertex h ∧ ¬ M.isSparrowOrNonHuman h
  -- Creation-law deontic fidelity, Sabbath worship, and eighth day (`339, 346..349`)
  covenantSignLawsDemandHumanFidelity :
    M.respectfulStewardshipAct.isDeliberate = true ∧
    M.respectfulStewardshipAct.isIntegralGood = true ∧
    M.respectfulStewardshipAct.evaluateObjective = .morallyGood
  disorderedCreatureAbuseIntrinsicallyEvil :
    M.disorderedExploitationAct.isDeliberate = true ∧
    M.disorderedExploitationAct.object.isIntrinsicallyDisordered = true
  worshipInscribedInCreationAndOpusDeiFirst :
    M.worshipContext.followsLiturgicalNorms = true ∧
    M.worshipContext.isEmergencyNecessity = false ∧
    M.nothingTakesPrecedenceOverOpusDei ∧
    M.rightOrderOfHumanConcerns
  commandmentsCorrespondToCreationWisdom :
    M.commandmentsCorrespondToCreationWisdom = true
  eighthDaySurpassesFirstCreation :
    (∀ d : CreationDayHorizon, M.dayAttained d) ∧
    CreationDayHorizon.seventhDaySabbathRest ≠ CreationDayHorizon.eighthDayNewCreationInChrist ∧
    M.redemptionSurpassesFirstCreationSplendor
  -- Pastoral anchors (`332..336, 344, 345, 352`) and liturgy (`335`)
  pastoralRegistryIdsExact : registryIdsExactProp M.pastoralRegistry
  liturgy335Normative : M.pastoralRegistry.liturgy335.liturgicalContext.followsLiturgicalNorms = true
  pastoralAnchorsIntact :
    M.pastoralAnchors.length = 8 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = expectedHeavenPastoralIds ∧
    ∀ pa ∈ M.pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL

/-! ### Locked *In Brief* Target Predicates (`CCC 350..354`) -/

/-- @provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY -/
def InBrief350 (M : CanonicalHeavenAndEarthModel) : Prop :=
  (∀ a : M.AngelEntity, M.isAngel a →
    M.isNonCorporealSpirit a ∧ M.beholdsFatherFaceAndObeys a ∧ M.sentForHeirsOfSalvation a) ∧
  M.aquinasUniversalAngelicCooperationForAllBenefit

/-- @provenance ccc_id=351 span=0..116 register=R1_ONTOLOGY -/
def InBrief351 (M : CanonicalHeavenAndEarthModel) : Prop :=
  (∀ a : M.AngelEntity, M.isAngel a →
    M.createdThroughAndForSon a ∧ M.sentForHeirsOfSalvation a) ∧
  M.pastoralRegistry.lpa333.anchor.node.cccId = 333 ∧
  M.angelsServeChristEspeciallyInHumanSavingMission

/-- @provenance ccc_id=352 span=0..101 register=R4_PASTORAL -/
def InBrief352 (M : CanonicalHeavenAndEarthModel) : Prop :=
  M.pastoralRegistry.lpa334.anchor.node.cccId = 334 ∧
  M.pastoralRegistry.liturgy335.pastoral.node.cccId = 335 ∧
  M.pastoralRegistry.lpa336.anchor.node.cccId = 336 ∧
  M.pastoralRegistry.pa352.node.cccId = 352 ∧
  M.churchVeneratesAndAngelsProtectEveryHumanBeing

/-- @provenance ccc_id=353 span=0..251 register=R1_ONTOLOGY -/
def InBrief353 (M : CanonicalHeavenAndEarthModel) : Prop :=
  (M.goodness.everyCreatedNatureGood = true ∧
   M.goodness.orderedByDivineWisdom = true ∧
   M.orderedDiversityBeautyAndScientificNaturalLaws = true ∧
   ∀ v : M.VisibleCreature, M.isVisibleCreature v →
     M.possessesProperGoodnessAndLaws v ∧ M.dependsMutuallyOnOtherCreatures v) ∧
  M.materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan

/-- @provenance ccc_id=354 span=0..151 register=R3_DEONTIC -/
def InBrief354 (M : CanonicalHeavenAndEarthModel) : Prop :=
  M.respectfulStewardshipAct.evaluateObjective = .morallyGood ∧
  M.commandmentsCorrespondToCreationWisdom = true ∧
  M.natureDerivedRelationsAsFoundationForMorality

/--
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Locked *In Brief* summary bundle (`inBriefBlock_10` / `B10`: `CCC 350..354`).
-/
structure HeavenAndEarthInBriefPredicates (M : CanonicalHeavenAndEarthModel) : Prop where
  ib350 : InBrief350 M
  ib351 : InBrief351 M
  ib352 : InBrief352 M
  ib353 : InBrief353 M
  ib354 : InBrief354 M

/-! ## Section 3: Pastoral Anchor Verification & Guardrail Theorems -/

/--
@provenance ccc_id=332 span=0..515 register=R4_PASTORAL
@provenance ccc_id=335 span=0..401 register=R4_PASTORAL
@provenance ccc_id=344 span=0..658 register=R4_PASTORAL
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
Non-vacuous verification of all `8` `R4_PASTORAL` anchors (`332..336, 344, 345, 352`)
in `CanonicalHeavenAndEarthModel`, bounded spans, `LiturgicalPrayerAnchor`s, and `335` liturgy.
-/
theorem adjudicated_heavenAndEarth_pastoral_anchors_verified
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    M.pastoralAnchors.length = 8 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = expectedHeavenPastoralIds ∧
    (M.pastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ M.pastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    [M.pastoralRegistry.lpa332.anchor.node.cccId,
     M.pastoralRegistry.lpa333.anchor.node.cccId,
     M.pastoralRegistry.lpa334.anchor.node.cccId,
     M.pastoralRegistry.lpa336.anchor.node.cccId,
     M.pastoralRegistry.lpa345.anchor.node.cccId] = [332, 333, 334, 336, 345] ∧
    M.pastoralRegistry.liturgy335.liturgicalContext.followsLiturgicalNorms = true := by
  rcases hBody.pastoralAnchorsIntact with ⟨hlen, hmap, hbounds⟩
  rcases hBody.pastoralRegistryIdsExact with ⟨h332, h333, h334, _, h336, _, h345, _⟩
  refine ⟨hlen, hmap, ?_, ?_, ?_, hBody.liturgy335Normative⟩
  · rw [hmap]; decide
  · intro pa hmem
    have hb := hbounds pa hmem
    exact ⟨(PastoralAnchor.cccId_in_bounds pa).1, (PastoralAnchor.cccId_in_bounds pa).2, hb⟩
  · simp [h332, h333, h334, h336, h345]

/--
@provenance ccc_id=327 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=328 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=338 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=339 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=346 span=0..322 register=R3_DEONTIC
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY
Coherence & anti-collapse theorem (`CCC 327..331, 338..339, 346..349`):
1. Tripartite created orders distinct & hylomorphic human nature (`CompositeHumanNature`)
   blocks substance dualism and traducianism (`327`);
2. Anti-angelic-deification & anti-materialism: angels are non-corporeal finite creatures
   distinct from Creator (`AnalogicalPredicationSystem`) and non-bodily (`328..331`);
3. Primordial temporal beginning and creation goodness (`338..339`);
4. `Kernel.Deontic` ecological boundary: stewardship is `.morallyGood` while disordered
   exploitation is `.morallyEvil` (`intrinsic_evil_object_never_good`) (`339, 346`);
5. `R2_SACRAMENTAL` liturgical priority (`347`) and eighth-day Resurrection supremacy (`349`).
-/
theorem adjudicated_heavenAndEarth_blocks_dualism_materialism_and_exploitation
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    {a : M.AngelEntity} (ha : M.isAngel a)
    {g : M.analogical.Entity} (hg : M.analogical.isCreator g) :
    (CreatedOrderKind.purelySpiritualAngelic ≠ CreatedOrderKind.corporealEarthly ∧
     CreatedOrderKind.corporealEarthly ≠ CreatedOrderKind.compositeHumanSpiritAndBody ∧
     M.humanAnthropology.formsSingleHumanNature = true ∧
     M.humanAnthropology.soulIsFormOfBody = true ∧
     M.humanAnthropology.soulOrigin = .immediateCreationByGod ∧
     M.humanAnthropology.bodyIsGood = true) ∧
    (M.isNonCorporealSpirit a ∧
     ¬ M.hasMaterialBody a ∧
     M.analogical.isCreature (M.angelAsCreature a) ∧
     g ≠ M.angelAsCreature a ∧
     M.createdThroughAndForSon a) ∧
    (M.timeBegunWithCreation ∧
     M.goodness.creatureNature.isTemporal = true ∧
     M.goodness.everyCreatedNatureGood = true) ∧
    (M.respectfulStewardshipAct.evaluateObjective = .morallyGood ∧
     M.disorderedExploitationAct.evaluateObjective = .morallyEvil) ∧
    (M.worshipContext.followsLiturgicalNorms = true ∧
     M.nothingTakesPrecedenceOverOpusDei ∧
     M.redemptionSurpassesFirstCreationSplendor ∧
     CreationDayHorizon.seventhDaySabbathRest ≠ CreationDayHorizon.eighthDayNewCreationInChrist) := by
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanAnthropology hBody.lateranFourSimultaneousSpiritualCorporealAndHuman.2.2.2
  have hang := hBody.angelsPurelySpiritualNonCorporeal a ha
  have hsep := analogical_separates_creator_and_creature M.analogical hg hang.2.2
  have hevil := intrinsic_evil_object_never_good
    M.disorderedExploitationAct
    hBody.disorderedCreatureAbuseIntrinsicallyEvil.1
    hBody.disorderedCreatureAbuseIntrinsicallyEvil.2
  refine ⟨⟨?_, ?_, hhum.1, hhum.2.1, hhum.2.2.1, hhum.2.2.2.2.2.2.1⟩,
    ⟨hang.1, hang.2.1, hang.2.2, hsep, (hBody.christCenterOfAngelicWorld.2 a ha).1⟩,
    ⟨hBody.primordialExNihiloRootsCosmosAndTime.1,
     hBody.primordialExNihiloRootsCosmosAndTime.2.1,
     hBody.symbolicSixDaysSalvificTruthsAndPraiseOrder.2.2.2⟩,
    ⟨hBody.covenantSignLawsDemandHumanFidelity.2.2, hevil⟩,
    ⟨hBody.worshipInscribedInCreationAndOpusDeiFirst.1,
     hBody.worshipInscribedInCreationAndOpusDeiFirst.2.2.1,
     hBody.eighthDaySurpassesFirstCreation.2.2,
     hBody.eighthDaySurpassesFirstCreation.2.1⟩⟩ <;>
    intro h <;> cases h

/-! ## Section 4: Direct Body Cores & Audited *In Brief* Entailments (`IP-1240 .. IP-1244`) -/

/--
@provenance ccc_id=328 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=329 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
Direct zero-bridge Body core of `CCC 350`.
-/
theorem body_directly_entails_inBrief350_core
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    ∀ a : M.AngelEntity, M.isAngel a →
      M.isNonCorporealSpirit a ∧ M.beholdsFatherFaceAndObeys a ∧ M.sentForHeirsOfSalvation a :=
  fun a ha =>
    ⟨(hBody.angelsPurelySpiritualNonCorporeal a ha).1,
     hBody.augustineSpiritNatureMessengerOffice.2 a ha,
     (hBody.christCenterOfAngelicWorld.2 a ha).2⟩

/--
@provenance ccc_id=329 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
Entailment of `InBrief350` isolating `IP-1240` (`IP1240_AquinasAngelicCooperationBridge`).
-/
theorem body_entails_inBrief350
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1240 : IP1240_AquinasAngelicCooperationBridge
      M.AngelEntity M.isAngel M.beholdsFatherFaceAndObeys M.sentForHeirsOfSalvation
      M.aquinasUniversalAngelicCooperationForAllBenefit) :
    InBrief350 M :=
  ⟨body_directly_entails_inBrief350_core M hBody,
   hip1240.beholdingAndSalvationMinistryToAquinasCooperation
     (fun a ha =>
       ⟨hBody.augustineSpiritNatureMessengerOffice.2 a ha,
        (hBody.christCenterOfAngelicWorld.2 a ha).2⟩)⟩

/--
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=333 span=0..738 register=R4_PASTORAL
@provenance ccc_id=351 span=0..116 register=R1_ONTOLOGY
Direct zero-bridge Body core of `CCC 351`.
-/
theorem body_directly_entails_inBrief351_core
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    (∀ a : M.AngelEntity, M.isAngel a →
      M.createdThroughAndForSon a ∧ M.sentForHeirsOfSalvation a) ∧
    M.pastoralRegistry.lpa333.anchor.node.cccId = 333 :=
  ⟨hBody.christCenterOfAngelicWorld.2, hBody.pastoralRegistryIdsExact.2.1⟩

/--
@provenance ccc_id=331 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=333 span=0..738 register=R4_PASTORAL
@provenance ccc_id=351 span=0..116 register=R1_ONTOLOGY
Entailment of `InBrief351` isolating `IP-1241` (`IP1241_ChristocentricAngelicMinistryBridge`).
-/
theorem body_entails_inBrief351
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1241 : IP1241_ChristocentricAngelicMinistryBridge
      M.AngelEntity M.isAngel M.createdThroughAndForSon M.sentForHeirsOfSalvation
      M.pastoralRegistry.lpa333.anchor.node.cccId
      M.angelsServeChristEspeciallyInHumanSavingMission) :
    InBrief351 M :=
  have hc := body_directly_entails_inBrief351_core M hBody
  ⟨hc.1, hc.2, hip1241.christCenterAndPastoralEpisodesTo351 hc.1 hc.2⟩

/--
@provenance ccc_id=334 span=0..103 register=R4_PASTORAL
@provenance ccc_id=335 span=0..401 register=R4_PASTORAL
@provenance ccc_id=336 span=0..296 register=R4_PASTORAL
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
Entailment of `InBrief352` isolating `IP-1242` (`IP1242_UniversalGuardianVenerationBridge`).
-/
theorem body_entails_inBrief352
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1242 : IP1242_UniversalGuardianVenerationBridge
      M.pastoralRegistry.lpa334.anchor.node.cccId
      M.pastoralRegistry.liturgy335.pastoral.node.cccId
      M.pastoralRegistry.lpa336.anchor.node.cccId
      M.churchVeneratesAndAngelsProtectEveryHumanBeing) :
    InBrief352 M := by
  have hp := hBody.pastoralRegistryIdsExact
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.2,
    hip1242.ecclesialMemoryAndBelieverGuardToUniversalVeneration
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1⟩

/--
@provenance ccc_id=337 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=339 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=340 span=0..337 register=R1_ONTOLOGY
@provenance ccc_id=341 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=353 span=0..119 register=R1_ONTOLOGY
Direct zero-bridge Body core of `CCC 353`: willed diversity, particular goodness,
mutual interdependence, and cosmic order (`337, 339..341`).
-/
theorem body_directly_entails_inBrief353_core
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    M.goodness.everyCreatedNatureGood = true ∧
    M.goodness.orderedByDivineWisdom = true ∧
    M.orderedDiversityBeautyAndScientificNaturalLaws = true ∧
    ∀ v : M.VisibleCreature, M.isVisibleCreature v →
      M.possessesProperGoodnessAndLaws v ∧ M.dependsMutuallyOnOtherCreatures v :=
  ⟨hBody.symbolicSixDaysSalvificTruthsAndPraiseOrder.2.2.2,
   hBody.symbolicSixDaysSalvificTruthsAndPraiseOrder.2.2.1,
   hBody.orderedDiversityBeautyAndScientificNaturalLaws,
   fun v hv =>
     ⟨hBody.particularGoodnessStabilityAndAntiAbuseDuty.1 v hv,
      hBody.interdependencePrecludesSelfSufficiency v hv⟩⟩

/--
@provenance ccc_id=337 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=343 span=0..154 register=R1_ONTOLOGY
@provenance ccc_id=344 span=0..658 register=R4_PASTORAL
@provenance ccc_id=353 span=0..251 register=R1_ONTOLOGY
Entailment of `InBrief353` isolating `IP-1243` (`IP1243_AnthropocentricCosmicMediationBridge`).
-/
theorem body_entails_inBrief353
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1243 : IP1243_AnthropocentricCosmicMediationBridge
      M.VisibleCreature M.isHumanVertex
      M.pastoralRegistry.pa344.node.cccId
      M.goodness.everyCreatedNatureGood
      M.materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan) :
    InBrief353 M :=
  let ⟨h, _, hv, _⟩ := hBody.humanityIsSummitOfVisibleCreation
  ⟨body_directly_entails_inBrief353_core M hBody,
   hip1243.hierarchySummitAndSolidarityToHumanMediation
     ⟨h, hv⟩
     hBody.pastoralRegistryIdsExact.2.2.2.2.2.1
     hBody.symbolicSixDaysSalvificTruthsAndPraiseOrder.2.2.2⟩

/--
@provenance ccc_id=346 span=0..322 register=R3_DEONTIC
@provenance ccc_id=348 span=0..158 register=R3_DEONTIC
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Direct zero-bridge Body core of `CCC 354`: faithful stewardship evaluates `.morallyGood`
and commandments correspond to creation wisdom (`346, 348`).
-/
theorem body_directly_entails_inBrief354_core
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    M.respectfulStewardshipAct.evaluateObjective = .morallyGood ∧
    M.commandmentsCorrespondToCreationWisdom = true :=
  ⟨hBody.covenantSignLawsDemandHumanFidelity.2.2,
   hBody.commandmentsCorrespondToCreationWisdom⟩

/--
@provenance ccc_id=339 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=341 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=346 span=0..322 register=R3_DEONTIC
@provenance ccc_id=348 span=0..158 register=R3_DEONTIC
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Entailment of `InBrief354` isolating `IP-1244` (`IP1244_NaturalLawCosmicMoralityBridge`).
-/
theorem body_entails_inBrief354
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1244 : IP1244_NaturalLawCosmicMoralityBridge
      M.respectfulStewardshipAct.evaluateObjective
      M.commandmentsCorrespondToCreationWisdom
      M.orderedDiversityBeautyAndScientificNaturalLaws
      M.natureDerivedRelationsAsFoundationForMorality) :
    InBrief354 M :=
  have hc := body_directly_entails_inBrief354_core M hBody
  ⟨hc.1, hc.2,
   hip1244.inscribedLawsAndCommandmentsToMoralFoundation
     hc.1 hc.2 hBody.orderedDiversityBeautyAndScientificNaturalLaws⟩

/--
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Master *In Brief* entailment deriving `HeavenAndEarthInBriefPredicates M` (`CCC 350..354`)
from `CanonicalHeavenAndEarthBody M` plus `IP-1240 .. IP-1244`.
-/
theorem body_entails_heavenAndEarth_inBrief
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M)
    (hip1240 : IP1240_AquinasAngelicCooperationBridge
      M.AngelEntity M.isAngel M.beholdsFatherFaceAndObeys M.sentForHeirsOfSalvation
      M.aquinasUniversalAngelicCooperationForAllBenefit)
    (hip1241 : IP1241_ChristocentricAngelicMinistryBridge
      M.AngelEntity M.isAngel M.createdThroughAndForSon M.sentForHeirsOfSalvation
      M.pastoralRegistry.lpa333.anchor.node.cccId
      M.angelsServeChristEspeciallyInHumanSavingMission)
    (hip1242 : IP1242_UniversalGuardianVenerationBridge
      M.pastoralRegistry.lpa334.anchor.node.cccId
      M.pastoralRegistry.liturgy335.pastoral.node.cccId
      M.pastoralRegistry.lpa336.anchor.node.cccId
      M.churchVeneratesAndAngelsProtectEveryHumanBeing)
    (hip1243 : IP1243_AnthropocentricCosmicMediationBridge
      M.VisibleCreature M.isHumanVertex
      M.pastoralRegistry.pa344.node.cccId
      M.goodness.everyCreatedNatureGood
      M.materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan)
    (hip1244 : IP1244_NaturalLawCosmicMoralityBridge
      M.respectfulStewardshipAct.evaluateObjective
      M.commandmentsCorrespondToCreationWisdom
      M.orderedDiversityBeautyAndScientificNaturalLaws
      M.natureDerivedRelationsAsFoundationForMorality) :
    HeavenAndEarthInBriefPredicates M :=
  { ib350 := body_entails_inBrief350 M hBody hip1240
    ib351 := body_entails_inBrief351 M hBody hip1241
    ib352 := body_entails_inBrief352 M hBody hip1242
    ib353 := body_entails_inBrief353 M hBody hip1243
    ib354 := body_entails_inBrief354 M hBody hip1244 }

/-! ## Section 5: Correspondence with Blind Track A (`Canonical ↔ BlindA`) -/

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.HeavenAndEarth.HeavenAndEarthBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    FormalCCC.BlindA.Pillar1.HeavenAndEarth.HeavenAndEarthBodyDoctrine where
  seenUnseen :=
    { trinity := M.trinity
      analogical := M.analogical
      primaryCause := M.primaryCause
      AngelEntity := M.AngelEntity
      isAngel := M.isAngel
      isNonCorporealSpirit := M.isNonCorporealSpirit
      hasIntellectAndWill := M.hasIntellectAndWill
      isPersonalAndImmortal := M.isPersonalAndImmortal
      surpassesVisibleCreatures := M.surpassesVisibleCreatures
      createdThroughAndForSon := M.createdThroughAndForSon
      beholdsFatherFaceAndObeys := M.beholdsFatherFaceAndObeys
      sentForHeirsOfSalvation := M.sentForHeirsOfSalvation
      angelAsCreature := M.angelAsCreature
      createdInOrder := M.createdInOrder
      heavenSenseActive := M.heavenSenseActive
      creedsConfessMakerOfSeenAndUnseen := M.creedsConfessMakerOfSeenAndUnseen
      heavenAndEarthUniteAndDistinguishTotality :=
        hBody.heavenAndEarthUniteAndDistinguishTotality
      lateranFourSimultaneousSpiritualCorporealAndHuman :=
        ⟨hBody.lateranFourSimultaneousSpiritualCorporealAndHuman.1,
         hBody.lateranFourSimultaneousSpiritualCorporealAndHuman.2.1,
         hBody.lateranFourSimultaneousSpiritualCorporealAndHuman.2.2.1⟩
      angelsExistAsDogmaOfFaith := M.angelsExistAsDogmaOfFaith
      angelsPurelySpiritualNonCorporeal := fun a ha =>
        ⟨(hBody.angelsPurelySpiritualNonCorporeal a ha).1,
         (hBody.angelsPurelySpiritualNonCorporeal a ha).2.2⟩
      augustineSpiritNatureMessengerOffice := hBody.augustineSpiritNatureMessengerOffice
      personalImmortalSurpassingVisible := hBody.personalImmortalSurpassingVisible
      christCenterOfAngelicWorld := hBody.christCenterOfAngelicWorld }
  visible :=
    { goodness := M.goodness
      VisibleCreature := M.VisibleCreature
      isVisibleCreature := M.isVisibleCreature
      isHumanVertex := M.isHumanVertex
      isSparrowOrNonHuman := M.isSparrowOrNonHuman
      owesExistenceToCreator := M.owesExistenceToCreator
      possessesProperGoodnessAndLaws := M.possessesProperGoodnessAndLaws
      dependsMutuallyOnOtherCreatures := M.dependsMutuallyOnOtherCreatures
      caredForByGod := M.caredForByGod
      surpassedInValueByHuman := M.surpassedInValueByHuman
      symbolicSixDaysSalvificTruthsAndPraiseOrder :=
        hBody.symbolicSixDaysSalvificTruthsAndPraiseOrder
      primordialExNihiloRootsCosmosAndTime :=
        hBody.primordialExNihiloRootsCosmosAndTime.2.2
      particularGoodnessStabilityAndAntiAbuseDuty :=
        hBody.particularGoodnessStabilityAndAntiAbuseDuty.1
      disorderedUseInsultsCreatorAndHarmsCosmos := M.disorderedUseInsultsCreatorAndHarmsCosmos
      interdependencePrecludesSelfSufficiency :=
        hBody.interdependencePrecludesSelfSufficiency
      orderedDiversityBeautyAndScientificNaturalLaws :=
        M.orderedDiversityBeautyAndScientificNaturalLaws
      hierarchyCaresForLeastYetElevatesHumanity :=
        hBody.hierarchyCaresForLeastYetElevatesHumanity
      humanityIsSummitOfVisibleCreation :=
        hBody.humanityIsSummitOfVisibleCreation }
  sabbathDeontic :=
    { worshipContext := M.worshipContext
      respectfulStewardshipAct := M.respectfulStewardshipAct
      disorderedExploitationAct := M.disorderedExploitationAct
      dayAttained := M.dayAttained
      covenantSignLawsDemandHumanFidelity := hBody.covenantSignLawsDemandHumanFidelity
      disorderedCreatureAbuseIntrinsicallyEvil := hBody.disorderedCreatureAbuseIntrinsicallyEvil
      worshipInscribedInCreationAndOpusDeiFirst :=
        ⟨hBody.worshipInscribedInCreationAndOpusDeiFirst.1,
         hBody.worshipInscribedInCreationAndOpusDeiFirst.2.1⟩
      commandmentsCorrespondToCreationWisdom := M.commandmentsCorrespondToCreationWisdom
      eighthDaySurpassesFirstCreation :=
        ⟨hBody.eighthDaySurpassesFirstCreation.1,
         hBody.eighthDaySurpassesFirstCreation.2.1⟩ }
  pastoral := M.pastoralRegistry
  aquinasUniversalAngelicCooperationForAllBenefit :=
    M.aquinasUniversalAngelicCooperationForAllBenefit
  angelsServeChristEspeciallyInHumanSavingMission :=
    M.angelsServeChristEspeciallyInHumanSavingMission
  churchVeneratesAndAngelsProtectEveryHumanBeing :=
    M.churchVeneratesAndAngelsProtectEveryHumanBeing
  materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan :=
    M.materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan
  natureDerivedRelationsAsFoundationForMorality :=
    M.natureDerivedRelationsAsFoundationForMorality
  bodyCoreFlagsHold :=
    ⟨hBody.creedsConfessMakerOfSeenAndUnseen,
     hBody.particularGoodnessStabilityAndAntiAbuseDuty.2,
     hBody.orderedDiversityBeautyAndScientificNaturalLaws,
     hBody.commandmentsCorrespondToCreationWisdom⟩

/-- Lift `BlindA.Pillar1.HeavenAndEarth.HeavenAndEarthBodyDoctrine` into `CanonicalHeavenAndEarthModel`. -/
def blindAToCanonical
    (B : FormalCCC.BlindA.Pillar1.HeavenAndEarth.HeavenAndEarthBodyDoctrine)
    (extraTimeBegun extraOpusDeiFirst extraRedemptionSurpasses : Prop) :
    CanonicalHeavenAndEarthModel :=
  let creNat : CreatureDomain :=
    { B.visible.goodness.creatureNature with isComposite := true, isTemporal := true }
  let goodAdj : CreationGoodness := { B.visible.goodness with creatureNature := creNat }
  { trinity := B.seenUnseen.trinity
    analogical := B.seenUnseen.analogical
    primaryCause := B.seenUnseen.primaryCause
    goodness := goodAdj
    humanAnthropology :=
      { creatureProfile := creNat
        hasMaterialBody := true
        hasSpiritualSoul := true
        soulIsFormOfBody := true
        formsSingleHumanNature := true
        soulOrigin := .immediateCreationByGod
        soulIsImmortal := true
        bodyReunitedAtResurrection := true
        spiritOrderedToSupernaturalEnd := true
        noDualityInSoul := true
        bodyIsGood := true }
    worshipContext := B.sabbathDeontic.worshipContext
    respectfulStewardshipAct := B.sabbathDeontic.respectfulStewardshipAct
    disorderedExploitationAct := B.sabbathDeontic.disorderedExploitationAct
    AngelEntity := B.seenUnseen.AngelEntity
    isAngel := B.seenUnseen.isAngel
    isNonCorporealSpirit := B.seenUnseen.isNonCorporealSpirit
    hasMaterialBody := fun _ => False
    hasIntellectAndWill := B.seenUnseen.hasIntellectAndWill
    isPersonalAndImmortal := B.seenUnseen.isPersonalAndImmortal
    surpassesVisibleCreatures := B.seenUnseen.surpassesVisibleCreatures
    createdThroughAndForSon := B.seenUnseen.createdThroughAndForSon
    beholdsFatherFaceAndObeys := B.seenUnseen.beholdsFatherFaceAndObeys
    sentForHeirsOfSalvation := B.seenUnseen.sentForHeirsOfSalvation
    angelAsCreature := B.seenUnseen.angelAsCreature
    VisibleCreature := B.visible.VisibleCreature
    isVisibleCreature := B.visible.isVisibleCreature
    isHumanVertex := B.visible.isHumanVertex
    isSparrowOrNonHuman := B.visible.isSparrowOrNonHuman
    owesExistenceToCreator := B.visible.owesExistenceToCreator
    possessesProperGoodnessAndLaws := B.visible.possessesProperGoodnessAndLaws
    dependsMutuallyOnOtherCreatures := B.visible.dependsMutuallyOnOtherCreatures
    caredForByGod := B.visible.caredForByGod
    surpassedInValueByHuman := B.visible.surpassedInValueByHuman
    createdInOrder := B.seenUnseen.createdInOrder
    heavenSenseActive := B.seenUnseen.heavenSenseActive
    dayAttained := B.sabbathDeontic.dayAttained
    creedsConfessMakerOfSeenAndUnseen := B.seenUnseen.creedsConfessMakerOfSeenAndUnseen
    angelsExistAsDogmaOfFaith := B.seenUnseen.angelsExistAsDogmaOfFaith
    timeBegunWithCreation := extraTimeBegun
    disorderedUseInsultsCreatorAndHarmsCosmos := B.visible.disorderedUseInsultsCreatorAndHarmsCosmos
    orderedDiversityBeautyAndScientificNaturalLaws :=
      B.visible.orderedDiversityBeautyAndScientificNaturalLaws
    nothingTakesPrecedenceOverOpusDei := extraOpusDeiFirst
    rightOrderOfHumanConcerns := extraOpusDeiFirst
    commandmentsCorrespondToCreationWisdom :=
      B.sabbathDeontic.commandmentsCorrespondToCreationWisdom
    redemptionSurpassesFirstCreationSplendor := extraRedemptionSurpasses
    pastoralRegistry := B.pastoral
    pastoralAnchors := adjPastoralAnchorsFromRegistry B.pastoral
    aquinasUniversalAngelicCooperationForAllBenefit :=
      B.aquinasUniversalAngelicCooperationForAllBenefit
    angelsServeChristEspeciallyInHumanSavingMission :=
      B.angelsServeChristEspeciallyInHumanSavingMission
    churchVeneratesAndAngelsProtectEveryHumanBeing :=
      B.churchVeneratesAndAngelsProtectEveryHumanBeing
    materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan :=
      B.materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan
    natureDerivedRelationsAsFoundationForMorality :=
      B.natureDerivedRelationsAsFoundationForMorality }

/--
@provenance ccc_id=325 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=338 span=0..289 register=R1_ONTOLOGY
@provenance ccc_id=347 span=0..312 register=R2_SACRAMENTAL
@provenance ccc_id=349 span=0..384 register=R1_ONTOLOGY
When `BlindA`'s `HeavenAndEarthBodyDoctrine` is paired with Adjudicator's explicit
body clauses for temporal origin (`338`), Benedictine worship priority (`347`),
redemptive splendor (`349`), and bounded `R4_PASTORAL` anchors (`332..336, 344, 345, 352`),
it satisfies `CanonicalHeavenAndEarthBody`.
-/
theorem blindA_implies_canonicalBody
    (B : FormalCCC.BlindA.Pillar1.HeavenAndEarth.HeavenAndEarthBodyDoctrine)
    (extraTimeBegun extraOpusDeiFirst extraRedemptionSurpasses : Prop)
    (hExtra : extraTimeBegun ∧ extraOpusDeiFirst ∧ extraRedemptionSurpasses)
    (hpastBounds : ∀ pa ∈ adjPastoralAnchorsFromRegistry B.pastoral,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) :
    CanonicalHeavenAndEarthBody
      (blindAToCanonical B extraTimeBegun extraOpusDeiFirst extraRedemptionSurpasses) := by
  have hf := B.bodyCoreFlagsHold
  have hsix := B.visible.symbolicSixDaysSalvificTruthsAndPraiseOrder
  have hlat := B.seenUnseen.lateranFourSimultaneousSpiritualCorporealAndHuman
  have hGoodCan :
      (blindAToCanonical B extraTimeBegun extraOpusDeiFirst extraRedemptionSurpasses).goodness.isCanonical = true := by
    have hc := hsix.1
    simp only [CreationGoodness.isCanonical, Bool.and_eq_true] at hc ⊢
    exact hc
  have hHumCan :
      (blindAToCanonical B extraTimeBegun extraOpusDeiFirst extraRedemptionSurpasses).humanAnthropology.isCanonical = true := by
    have hbeq : (SoulOriginKind.immediateCreationByGod == SoulOriginKind.immediateCreationByGod) = true := rfl
    simp [blindAToCanonical, CompositeHumanNature.isCanonical, hbeq]
  have hpids := B.pastoral.idsExact
  have hPastMap :
      (adjPastoralAnchorsFromRegistry B.pastoral).map (fun pa => pa.node.cccId) =
      expectedHeavenPastoralIds := by
    rcases hpids with ⟨h332, h333, h334, h335, h336, h344, h345, h352⟩
    simp [adjPastoralAnchorsFromRegistry, expectedHeavenPastoralIds,
      h332, h333, h334, h335, h336, h344, h345, h352]
  exact
    { creedsConfessMakerOfSeenAndUnseen := hf.1
      heavenAndEarthUniteAndDistinguishTotality :=
        B.seenUnseen.heavenAndEarthUniteAndDistinguishTotality
      lateranFourSimultaneousSpiritualCorporealAndHuman :=
        ⟨hlat.1, hlat.2.1, hlat.2.2, hHumCan⟩
      angelsPurelySpiritualNonCorporeal := fun a ha =>
        let hang := B.seenUnseen.angelsPurelySpiritualNonCorporeal a ha
        ⟨hang.1, fun h => h, hang.2⟩
      augustineSpiritNatureMessengerOffice :=
        B.seenUnseen.augustineSpiritNatureMessengerOffice
      personalImmortalSurpassingVisible := B.seenUnseen.personalImmortalSurpassingVisible
      christCenterOfAngelicWorld := B.seenUnseen.christCenterOfAngelicWorld
      symbolicSixDaysSalvificTruthsAndPraiseOrder :=
        ⟨hGoodCan, hsix.2.1, hsix.2.2.1, hsix.2.2.2⟩
      primordialExNihiloRootsCosmosAndTime :=
        ⟨hExtra.1, rfl, B.visible.primordialExNihiloRootsCosmosAndTime⟩
      particularGoodnessStabilityAndAntiAbuseDuty :=
        ⟨B.visible.particularGoodnessStabilityAndAntiAbuseDuty, hf.2.1⟩
      interdependencePrecludesSelfSufficiency :=
        B.visible.interdependencePrecludesSelfSufficiency
      orderedDiversityBeautyAndScientificNaturalLaws := hf.2.2.1
      hierarchyCaresForLeastYetElevatesHumanity :=
        B.visible.hierarchyCaresForLeastYetElevatesHumanity
      humanityIsSummitOfVisibleCreation := B.visible.humanityIsSummitOfVisibleCreation
      covenantSignLawsDemandHumanFidelity :=
        B.sabbathDeontic.covenantSignLawsDemandHumanFidelity
      disorderedCreatureAbuseIntrinsicallyEvil :=
        B.sabbathDeontic.disorderedCreatureAbuseIntrinsicallyEvil
      worshipInscribedInCreationAndOpusDeiFirst :=
        ⟨B.sabbathDeontic.worshipInscribedInCreationAndOpusDeiFirst.1,
         B.sabbathDeontic.worshipInscribedInCreationAndOpusDeiFirst.2,
         hExtra.2.1, hExtra.2.1⟩
      commandmentsCorrespondToCreationWisdom := hf.2.2.2
      eighthDaySurpassesFirstCreation :=
        ⟨B.sabbathDeontic.eighthDaySurpassesFirstCreation.1,
         B.sabbathDeontic.eighthDaySurpassesFirstCreation.2,
         hExtra.2.2⟩
      pastoralRegistryIdsExact := hpids
      liturgy335Normative := B.pastoral.liturgy335.normativeLiturgy
      pastoralAnchorsIntact := ⟨rfl, hPastMap, hpastBounds⟩ }

/--
@provenance ccc_id=350 span=0..210 register=R1_ONTOLOGY
@provenance ccc_id=352 span=0..101 register=R4_PASTORAL
@provenance ccc_id=354 span=0..151 register=R3_DEONTIC
Exact pairwise `↔` equivalence across all `5` *In Brief* propositions (`CCC 350..354`)
between `CanonicalHeavenAndEarthModel` and `BlindA.Pillar1.HeavenAndEarth` under `(M, hBody)`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalHeavenAndEarthModel) (hBody : CanonicalHeavenAndEarthBody M) :
    let B := toBlindADoctrine M hBody
    (InBrief350 M ↔ FormalCCC.BlindA.Pillar1.HeavenAndEarth.InBrief350 B) ∧
    (InBrief351 M ↔ FormalCCC.BlindA.Pillar1.HeavenAndEarth.InBrief351 B) ∧
    (InBrief352 M ↔ FormalCCC.BlindA.Pillar1.HeavenAndEarth.InBrief352 B) ∧
    (InBrief353 M ↔ FormalCCC.BlindA.Pillar1.HeavenAndEarth.InBrief353 B) ∧
    (InBrief354 M ↔ FormalCCC.BlindA.Pillar1.HeavenAndEarth.InBrief354 B) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2⟩⟩
    · intro h; exact h.1
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2⟩⟩
    · intro h; exact ⟨h.1.1, h.1.2.1, h.1.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2⟩
    · intro h; exact ⟨h.1, h.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2⟩⟩
    · intro h; exact h.1

end FormalCCC.Adjudicated.Pillar1.HeavenAndEarth
