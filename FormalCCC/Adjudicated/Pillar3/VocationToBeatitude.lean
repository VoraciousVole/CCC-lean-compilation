import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.VocationToBeatitude
import FormalCCC.BlindB.Pillar3.VocationToBeatitude
import FormalCCC.ImplicitPremises.Pillar3.VocationToBeatitude

/-!
Adjudicated canonical formalization of Cluster `P3_03_VocationToBeatitude`
(`CCC 1716..1729`, Tier 1 dual-blind reconciliation, `inBriefBlock_47` / `B47`):
- Reconciles `FormalCCC.BlindA.Pillar3.VocationToBeatitude` and
  `FormalCCC.BlindB.Pillar3.VocationToBeatitude` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.Pastoral`, and `FormalCCC.Kernel.MoralLawExt`.
- Covers all `14 / 14` paragraphs (`1716..1724` body + `1725..1729` *In Brief*;
  `8 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `4 R3_DEONTIC`, `2 R4_PASTORAL`).
- Anchors both `R4_PASTORAL` paragraphs (`1716, 1717`) via
  `Kernel.PastoralAnchor` (with `LiturgicalPrayerAnchor` on `1716`, backed by
  its `SCRIPTURE` footnote) with zero vacuous `True` theorems.
- Key dual-blind adjudications (`DIV-P3-0301 .. DIV-P3-0309`):
  1. Separates unconstrained `CanonicalVocationToBeatitudeModel : Type 1` from
     `CanonicalVocationToBeatitudeBody : Prop` for upfront counterfeit-satisfiability.
  2. Catalogs all six uncovered `B47` bridge premises as `IP-2000 .. IP-2005` in
     `FormalCCC.ImplicitPremises.Pillar3.VocationToBeatitude` (including both
     `BlindA`'s grace-leads / active-purification bridges and `BlindB`'s
     cross-register `1716 -> 1725` and anaphoric `1721..1722 -> 1727` bridges,
     while repairing `BlindB`'s weak `1728` and existential `1729` signatures).
  3. Retains `BlindB`'s finer 5-category `EarthlyGoodCategory`,
     `AbrahamicPromiseFulfillment`, `BeatitudeChristPortrait`, and
     `Kernel.MoralAct` idolatrous-end corruption theorems alongside `BlindA`'s
     anti-smoothed predicate separation.
  4. Exposes `Ω₀`-compatible singleton fields (`creator`, `creature`, `grace`,
     `life`, `beatitudeTeleology`, `lawHierarchy`, `Person`, `Act`,
     `toKernelAct`) for exact `= rfl` instantiation over `Ω₀` in Stage 3.
  5. Proves lossless projections into BOTH `BlindA` and `BlindB` structures.
-/

namespace FormalCCC.Adjudicated.Pillar3.VocationToBeatitude

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.VocationToBeatitude

/-! ## Section 0: Re-Exported Unified Taxonomies (`BlindA` & `BlindB`) -/

abbrev VocationAddressee := FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationAddressee
abbrev BeatitudeAspect := FormalCCC.BlindA.Pillar3.VocationToBeatitude.BeatitudeAspect
abbrev EarthlyGoodKind := FormalCCC.BlindA.Pillar3.VocationToBeatitude.EarthlyGoodKind
abbrev KingdomPathKind := FormalCCC.BlindA.Pillar3.VocationToBeatitude.KingdomPathKind
abbrev CovenantPromiseOrder := FormalCCC.BlindB.Pillar3.VocationToBeatitude.CovenantPromiseOrder
abbrev VocationRecipientKind := FormalCCC.BlindB.Pillar3.VocationToBeatitude.VocationRecipientKind
abbrev BeatitudeExpression := FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeExpression
abbrev BeatitudeOriginMode := FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeOriginMode
abbrev EarthlyGoodCategory := FormalCCC.BlindB.Pillar3.VocationToBeatitude.EarthlyGoodCategory
abbrev HappinessTarget := FormalCCC.BlindB.Pillar3.VocationToBeatitude.HappinessTarget
abbrev KingdomPathGuide := FormalCCC.BlindB.Pillar3.VocationToBeatitude.KingdomPathGuide

/-! ## Section 1: Block `B47` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Verified cluster descriptor for `P3_03_VocationToBeatitude` (`CCC 1716..1729`).
-/
def adjClusterRef_P3_03 : ClusterRef :=
  { clusterId := "P3_03_VocationToBeatitude"
    pillar := 3
    startId := 1716
    endId := 1729
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Ordered slice of all `14` structural nodes (`CCC 1716..1729`) from `p3Chunk00`.
-/
def adjVocationNodes : List ParagraphNode :=
  (p3Chunk00.drop 25).take 14

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Full structural verification of `inBriefBlock_47` (`B47`), exact `14`-node IDs,
primary register counts (`8 R1, 0 R2, 4 R3, 2 R4`), all `14` `secondaryRegisters`,
and all `7` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B47_aligned :
    adjClusterRef_P3_03.isValid = true ∧
    inBriefBlock_47.blockId = "B47" ∧
    inBriefBlock_47.pillar = 3 ∧
    blockValid inBriefBlock_47 = true ∧
    inBriefBlock_47.isCrossArticle = false ∧
    inBriefBlock_47.bodyIds = List.range' 1716 9 ∧
    inBriefBlock_47.inBriefIds = [1725, 1726, 1727, 1728, 1729] ∧
    adjVocationNodes.length = 14 ∧
    adjVocationNodes.map (·.cccId) = List.range' 1716 14 ∧
    adjVocationNodes.all nodeValid = true ∧
    adjVocationNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 8 ∧
    adjVocationNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjVocationNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 4 ∧
    adjVocationNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 ∧
    (p3Chunk00[25]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk00[26]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    (p3Chunk00[27]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk00[28]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[29]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[30]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[31]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[32]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY, .R4_PASTORAL] ∧
    (p3Chunk00[33]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk00[34]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk00[35]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[36]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[37]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk00[38]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p3Chunk00[25]'(by decide)).marginCrossRefs = [2546] ∧
    (p3Chunk00[26]'(by decide)).marginCrossRefs = [1820, 459] ∧
    (p3Chunk00[27]'(by decide)).marginCrossRefs = [1024, 2541, 27] ∧
    (p3Chunk00[28]'(by decide)).marginCrossRefs = [1950] ∧
    (p3Chunk00[29]'(by decide)).marginCrossRefs = [1027] ∧
    (p3Chunk00[30]'(by decide)).marginCrossRefs = [260] ∧
    (p3Chunk00[31]'(by decide)).marginCrossRefs = [1028, 294] ∧
    (p3Chunk00[32]'(by decide)).marginCrossRefs = [227, 2519] := by
  decide

/-- @provenance ccc_id=1716 span=0..974 register=R4_PASTORAL -/
def adjNode1716 : ParagraphNode := p3Chunk00[25]'(by decide)

/-- @provenance ccc_id=1717 span=0..508 register=R4_PASTORAL -/
def adjNode1717 : ParagraphNode := p3Chunk00[26]'(by decide)

/-- @provenance ccc_id=1716 span=0..974 register=R4_PASTORAL -/
def adjPastoralAnchor_1716 : PastoralAnchor :=
  { node := adjNode1716
    span := { cccId := 1716, spanStart := 0, spanEnd := 974, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1716 span=0..974 register=R4_PASTORAL -/
def adjScripturalAnchor_1716 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1716
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1717 span=0..508 register=R4_PASTORAL -/
def adjPastoralAnchor_1717 : PastoralAnchor :=
  { node := adjNode1717
    span := { cccId := 1717, spanStart := 0, spanEnd := 508, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
Both `R4_PASTORAL` anchors are distinct verified nodes with valid span bounds.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchor_1716.node.cccId = 1716 ∧
    adjPastoralAnchor_1717.node.cccId = 1717 ∧
    adjPastoralAnchor_1716.node.cccId ≠ adjPastoralAnchor_1717.node.cccId ∧
    adjPastoralAnchor_1716.span.spanEnd = 974 ∧
    adjPastoralAnchor_1717.span.spanEnd = 508 ∧
    adjPastoralAnchor_1716.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_1717.node.primaryRegister = .R4_PASTORAL := by
  exact ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Unconstrained canonical carrier model for `P3_03_VocationToBeatitude`.
Contains NO doctrinal proof obligations so Stage 3 mutant refutations can
instantiate explicit counterfeit `M_heretic` models without
`CanonicalVocationToBeatitudeBody`. Singletons and carriers align with `Ω₀`
by `= rfl`.
-/
structure CanonicalVocationToBeatitudeModel : Type 1 where
  -- Shared `Ω₀` singletons
  creator : CreatorDomain
  creature : CreatureDomain
  grace : GraceGift
  life : SupernaturalLife
  beatitudeTeleology : BeatitudeTeleology
  lawHierarchy : LawHierarchy
  -- Shared `Ω₀` carriers & person predicates
  Person : Type
  individualExemplar : Person
  ecclesialExemplar : Person
  personDesiresHappiness : Person → Prop
  personCalledToBeatitude : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Verified `R4_PASTORAL` anchors (`1716, 1717`)
  anchor1716 : PastoralAnchor
  anchor1717 : PastoralAnchor
  scripturalAnchor1716 : LiturgicalPrayerAnchor
  -- 1716: Abrahamic promise fulfillment (reconciles BlindA + BlindB)
  takesUpAbrahamicPromises : Prop
  takesUpAbrahamicPromisesBool : Bool
  promiseOrder : CovenantPromiseOrder
  ordersPromisesBeyondTerritoryToKingdom : Prop
  seventhBeatitudeCallsPeacemakersChildren : Prop
  namesPeacemakersAsGodsChildrenBool : Bool
  -- 1717: Portrait of Christ's charity and hope
  portraysChristsCharityAndHopeInTrials : Prop
  portraysChristsCharityBool : Bool
  associatesWithPaschalGloryBool : Bool
  illuminatesChristianActionsBool : Bool
  sustainsHopeInTribulationBool : Bool
  begunInMaryAndSaints : Prop
  begunInMaryAndSaintsBool : Bool
  -- 1718: Natural desire for happiness & divine origin
  beatitudesAnswerNaturalHappinessDesire : Prop
  desireIsGodImplanted : Prop
  desireImplantedByGodBool : Bool
  bodyDependsOnSoulBool : Bool
  soulDependsOnGodBool : Bool
  universalAssentToWantingHappiness : Prop
  desireDrawsToGodAlone : Prop
  -- 1719: Universal individual + ecclesial vocation
  calledToDivineBeatitude : VocationAddressee → Prop
  isFinalEndOfExistenceAndActs : Prop
  revealsUltimateEndOfHumanActsBool : Bool
  churchLivesFromPromiseInFaith : Prop
  churchLivesFromPromiseInFaithBool : Bool
  -- 1720: NT expressions of beatitude
  characterizesBeatitude : BeatitudeAspect → Prop
  includesExpressionBool : BeatitudeExpression → Bool
  endWithoutEndBool : Bool
  restSeeLovePraiseCycleBool : Bool
  -- 1721: Know/love/serve God, participation in divine nature, Trinitarian joy
  createdToKnowLoveAndServeGod : Prop
  knowGodBool : Bool
  loveGodBool : Bool
  serveGodBool : Bool
  orderedToParadiseBool : Bool
  partakerOfDivineNatureBool : Bool
  confersEternalLifeBool : Bool
  entersGloryOfChristBool : Bool
  entersTrinitarianJoyBool : Bool
  -- 1722: Supernatural transcendence and gratuity
  originMode : BeatitudeOriginMode
  surpassesHumanUnderstandingAndPower : Prop
  surpassesHumanUnderstandingBool : Bool
  surpassesHumanPowersBool : Bool
  beatitudeIsGratuitousGift : Prop
  beatitudeIsSupernatural : Prop
  beatitudeIsSupernaturalBool : Bool
  disposingGraceIsSupernatural : Prop
  disposingGraceIsSupernaturalBool : Bool
  divineEssenceNaturallyUngraspableBool : Bool
  divineLoveAndPowerGrantVision : Prop
  grantedThroughDivineLoveAndPowerBool : Bool
  -- 1723: Decisive moral choice, heart purification, rejection of idols
  confrontsWithDecisiveMoralChoices : Prop
  confrontsDecisiveChoicesBool : Bool
  invitesHeartPurification : Prop
  requiresHeartPurificationBool : Bool
  callsToLoveGodAboveAll : Prop
  loveGodAboveAllElseBool : Bool
  trueHappinessTarget : HappinessTarget
  trueHappinessNotInEarthlyGood : EarthlyGoodKind → Prop
  critiquesWealthAndNotorietyIdols : Prop
  rejectsWealthIdolatryBool : Bool
  rejectsNotorietyIdolatryBool : Bool
  -- 1724: Practical pathways to the Kingdom
  isPathToKingdom : KingdomPathKind → Prop
  recognizesGuideBool : KingdomPathGuide → Bool
  everydayActsSustainedBySpiritGrace : Prop
  sustainedByHolySpiritGraceBool : Bool
  walkedViaEverydayActsBool : Bool
  bearsFruitInChurchForGodsGlory : Prop
  bearsFruitInChurchUnderWordBool : Bool
  orderedToGloryOfGodBool : Bool
  -- Unsmoothed *In Brief* `B47` extension predicates (NOT constrained by Body!)
  fulfillsPromisesInKingdomSummary : Prop
  graceActivelyLeadsToBeatitude : Prop
  eternalLifeBeatitudeIsGratuitousAndSupernatural : Prop
  activelyPurifiesHeartToTeachSupremeLove : Prop
  setsUseDiscernmentStandardUnderGodsLaw : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 1716..1724`) -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Frozen doctrinal body constraints covering every literal claim across `CCC 1716..1724`
and verified `R4_PASTORAL` anchor bindings. All six *In Brief* `B47` extension
predicates (`fulfillsPromisesInKingdomSummary`, `characterizesBeatitude .divineFiliation`,
`graceActivelyLeadsToBeatitude`, `eternalLifeBeatitudeIsGratuitousAndSupernatural`,
`activelyPurifiesHeartToTeachSupremeLove`, `setsUseDiscernmentStandardUnderGodsLaw`)
remain deliberately unconstrained here.
-/
structure CanonicalVocationToBeatitudeBody
    (M : CanonicalVocationToBeatitudeModel) : Prop where
  -- Kernel & singleton coherence
  teleologyCanonical : M.beatitudeTeleology.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  lifeActive : M.life.isActive = true
  teleologyMatchesCreator : M.beatitudeTeleology.creator = M.creator
  lifeMatchesGrace : M.life.grace = M.grace
  creatorInfinite : M.creator.isInfinite = true
  creatureFinite : M.creature.isFinite = true
  -- Verified non-vacuous `R4_PASTORAL` anchors (`1716, 1717`)
  anchorsMatch : M.anchor1716.node.cccId = 1716 ∧ M.anchor1717.node.cccId = 1717
  scripturalAnchorMatches : M.scripturalAnchor1716.anchor.node.cccId = 1716
  -- Non-degenerate person domain (`individual ≠ ecclesial`)
  distinctExemplars : M.individualExemplar ≠ M.ecclesialExemplar
  allPersonsDesireHappiness : ∀ p : M.Person, M.personDesiresHappiness p
  exemplarsCalled :
    M.personCalledToBeatitude M.individualExemplar ∧
    M.personCalledToBeatitude M.ecclesialExemplar
  -- 1716: Abrahamic promises re-ordered beyond territory to heavenly Kingdom
  h1716_promises :
    M.takesUpAbrahamicPromises ∧
    M.takesUpAbrahamicPromisesBool = true ∧
    M.promiseOrder = .kingdomOfHeaven ∧
    M.ordersPromisesBeyondTerritoryToKingdom ∧
    M.seventhBeatitudeCallsPeacemakersChildren ∧
    M.namesPeacemakersAsGodsChildrenBool = true
  -- 1717: Christ's charity portrait
  h1717_portrait :
    M.portraysChristsCharityAndHopeInTrials ∧
    M.portraysChristsCharityBool = true ∧
    M.associatesWithPaschalGloryBool = true ∧
    M.illuminatesChristianActionsBool = true ∧
    M.sustainsHopeInTribulationBool = true ∧
    M.begunInMaryAndSaints ∧
    M.begunInMaryAndSaintsBool = true
  -- 1718: God-implanted natural desire for happiness
  h1718_naturalDesire :
    M.beatitudesAnswerNaturalHappinessDesire ∧
    M.desireIsGodImplanted ∧
    M.desireImplantedByGodBool = true ∧
    M.bodyDependsOnSoulBool = true ∧
    M.soulDependsOnGodBool = true ∧
    M.universalAssentToWantingHappiness ∧
    M.desireDrawsToGodAlone
  -- 1719: Final end & twofold addressee
  h1719_vocation :
    M.isFinalEndOfExistenceAndActs ∧
    M.revealsUltimateEndOfHumanActsBool = true ∧
    M.calledToDivineBeatitude .individualPerson ∧
    M.calledToDivineBeatitude .ecclesialCommunity ∧
    M.churchLivesFromPromiseInFaith ∧
    M.churchLivesFromPromiseInFaithBool = true
  -- 1720: NT beatitude characterizations
  h1720_descriptors :
    M.characterizesBeatitude .kingdomOfGod ∧
    M.characterizesBeatitude .visionOfGod ∧
    M.characterizesBeatitude .joyOfTheLord ∧
    M.characterizesBeatitude .restInGod ∧
    (∀ x : BeatitudeExpression, M.includesExpressionBool x = true) ∧
    M.endWithoutEndBool = true ∧
    M.restSeeLovePraiseCycleBool = true
  -- 1721: Divine participation & Trinitarian joy
  h1721_participation :
    M.createdToKnowLoveAndServeGod ∧
    M.knowGodBool = true ∧
    M.loveGodBool = true ∧
    M.serveGodBool = true ∧
    M.orderedToParadiseBool = true ∧
    M.characterizesBeatitude .participationInDivineNature ∧
    M.partakerOfDivineNatureBool = true ∧
    M.characterizesBeatitude .eternalLife ∧
    M.confersEternalLifeBool = true ∧
    M.entersGloryOfChristBool = true ∧
    M.characterizesBeatitude .gloryOfChristAndTrinity ∧
    M.entersTrinitarianJoyBool = true
  -- 1722: Supernatural transcendence & gratuity
  h1722_supernaturalGratuity :
    M.originMode = .gratuitousSupernaturalGift ∧
    M.surpassesHumanUnderstandingAndPower ∧
    M.surpassesHumanUnderstandingBool = true ∧
    M.surpassesHumanPowersBool = true ∧
    M.beatitudeIsGratuitousGift ∧
    M.beatitudeIsSupernatural ∧
    M.beatitudeIsSupernaturalBool = true ∧
    M.disposingGraceIsSupernatural ∧
    M.disposingGraceIsSupernaturalBool = true ∧
    M.divineEssenceNaturallyUngraspableBool = true ∧
    M.divineLoveAndPowerGrantVision ∧
    M.grantedThroughDivineLoveAndPowerBool = true
  -- 1723: Decisive moral choices & idol rejection
  h1723_moralChoice :
    M.confrontsWithDecisiveMoralChoices ∧
    M.confrontsDecisiveChoicesBool = true ∧
    M.invitesHeartPurification ∧
    M.requiresHeartPurificationBool = true ∧
    M.callsToLoveGodAboveAll ∧
    M.loveGodAboveAllElseBool = true ∧
    M.trueHappinessTarget = .godSourceOfGoodAndLove ∧
    (∀ g : EarthlyGoodKind, M.trueHappinessNotInEarthlyGood g) ∧
    M.critiquesWealthAndNotorietyIdols ∧
    M.rejectsWealthIdolatryBool = true ∧
    M.rejectsNotorietyIdolatryBool = true
  -- 1724: Practical paths to the Kingdom
  h1724_kingdomPaths :
    (∀ p : KingdomPathKind, M.isPathToKingdom p) ∧
    (∀ g : KingdomPathGuide, M.recognizesGuideBool g = true) ∧
    M.everydayActsSustainedBySpiritGrace ∧
    M.sustainedByHolySpiritGraceBool = true ∧
    M.walkedViaEverydayActsBool = true ∧
    M.bearsFruitInChurchForGodsGlory ∧
    M.bearsFruitInChurchUnderWordBool = true ∧
    M.orderedToGloryOfGodBool = true

/-! ## Section 4: Frozen *In Brief* `B47` Predicates (`CCC 1725..1729`) -/

/-- @provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY -/
structure InBrief1725_Core (M : CanonicalVocationToBeatitudeModel) : Prop where
  takesUpPromisesAndOrdersToKingdom :
    M.takesUpAbrahamicPromises ∧ M.ordersPromisesBeyondTerritoryToKingdom
  answersGodImplantedHappinessDesire :
    M.beatitudesAnswerNaturalHappinessDesire ∧ M.desireIsGodImplanted

/-- @provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY -/
structure InBrief1725_Full (M : CanonicalVocationToBeatitudeModel) : Prop extends InBrief1725_Core M where
  ontologySummaryPromoted : M.fulfillsPromisesInKingdomSummary

/-- @provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY -/
structure InBrief1726_Core (M : CanonicalVocationToBeatitudeModel) : Prop where
  isFinalEnd : M.isFinalEndOfExistenceAndActs
  hasKingdom : M.characterizesBeatitude .kingdomOfGod
  hasVision : M.characterizesBeatitude .visionOfGod
  hasDivineParticipation : M.characterizesBeatitude .participationInDivineNature
  hasEternalLife : M.characterizesBeatitude .eternalLife
  hasRestInGod : M.characterizesBeatitude .restInGod

/-- @provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY -/
structure InBrief1726_Full (M : CanonicalVocationToBeatitudeModel) : Prop extends InBrief1726_Core M where
  hasDivineFiliation : M.characterizesBeatitude .divineFiliation

/-- @provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY -/
structure InBrief1727_Core (M : CanonicalVocationToBeatitudeModel) : Prop where
  eternalLifeIncluded : M.characterizesBeatitude .eternalLife
  beatitudeGratuitous : M.beatitudeIsGratuitousGift
  beatitudeSupernatural : M.beatitudeIsSupernatural
  disposingGraceSupernatural : M.disposingGraceIsSupernatural

/-- @provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY -/
structure InBrief1727_Full (M : CanonicalVocationToBeatitudeModel) : Prop extends InBrief1727_Core M where
  eternalLifeBeatitudeLinked : M.eternalLifeBeatitudeIsGratuitousAndSupernatural
  graceLeadsThere : M.graceActivelyLeadsToBeatitude

/-- @provenance ccc_id=1728 span=0..148 register=R3_DEONTIC -/
structure InBrief1728_Core (M : CanonicalVocationToBeatitudeModel) : Prop where
  decisiveChoicesOverEarthlyGoods :
    M.confrontsWithDecisiveMoralChoices ∧ (∀ g : EarthlyGoodKind, M.trueHappinessNotInEarthlyGood g)
  invitesPurificationForSupremeLove :
    M.invitesHeartPurification ∧ M.callsToLoveGodAboveAll

/-- @provenance ccc_id=1728 span=0..148 register=R3_DEONTIC -/
structure InBrief1728_Full (M : CanonicalVocationToBeatitudeModel) : Prop extends InBrief1728_Core M where
  activelyPurifiesHeart : M.activelyPurifiesHeartToTeachSupremeLove

/-- @provenance ccc_id=1729 span=0..118 register=R3_DEONTIC -/
structure InBrief1729 (M : CanonicalVocationToBeatitudeModel) : Prop where
  decisiveChoicesPresent : M.confrontsWithDecisiveMoralChoices
  decaloguePathRecognized : M.isPathToKingdom .decalogue
  setsDiscernmentCriterionForUse : M.setsUseDiscernmentStandardUnderGodsLaw

/--
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Joint *In Brief* `B47` summary predicate bundle (`CCC 1725..1729`).
-/
structure VocationToBeatitudeInBriefPredicates (M : CanonicalVocationToBeatitudeModel) : Prop where
  ib1725 : InBrief1725_Full M
  ib1726 : InBrief1726_Full M
  ib1727 : InBrief1727_Full M
  ib1728 : InBrief1728_Full M
  ib1729 : InBrief1729 M

/-! ## Section 5: Direct & `IP`-Bridged `B47` Entailment Theorems -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
Direct core of `CCC 1725` from `1716` promise fields and `1718` natural desire.
-/
theorem body_directly_entails_inBrief1725_core
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    InBrief1725_Core M :=
  { takesUpPromisesAndOrdersToKingdom :=
      ⟨hB.h1716_promises.1, hB.h1716_promises.2.2.2.1⟩
    answersGodImplantedHappinessDesire :=
      ⟨hB.h1718_naturalDesire.1, hB.h1718_naturalDesire.2.1⟩ }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
Full `CCC 1725` derived via cross-register bridge `IP-2000`.
-/
theorem body_entails_inBrief1725
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2000 : IP2000_AbrahamicPromiseCrossRegisterBridge
      M.anchor1716
      M.takesUpAbrahamicPromises
      M.ordersPromisesBeyondTerritoryToKingdom
      M.fulfillsPromisesInKingdomSummary) :
    InBrief1725_Full M :=
  { toInBrief1725_Core := body_directly_entails_inBrief1725_core M hB
    ontologySummaryPromoted :=
      hip2000.promotePastoralPromiseToOntologySummary
        hB.anchorsMatch.1
        hB.h1716_promises.1
        hB.h1716_promises.2.2.2.1 }

/--
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
Direct five-aspect core of `CCC 1726` from `CCC 1719..1721`.
-/
theorem body_directly_entails_inBrief1726_core
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    InBrief1726_Core M :=
  { isFinalEnd := hB.h1719_vocation.1
    hasKingdom := hB.h1720_descriptors.1
    hasVision := hB.h1720_descriptors.2.1
    hasDivineParticipation := hB.h1721_participation.2.2.2.2.2.1
    hasEternalLife := hB.h1721_participation.2.2.2.2.2.2.2.1
    hasRestInGod := hB.h1720_descriptors.2.2.2.1 }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
Full six-aspect `CCC 1726` (including adoptive divine filiation) via `IP-2001`.
-/
theorem body_entails_inBrief1726
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2001 : IP2001_FiliationFromBeatitudeBridge
      M.seventhBeatitudeCallsPeacemakersChildren
      (M.characterizesBeatitude .participationInDivineNature)
      (M.characterizesBeatitude .divineFiliation)) :
    InBrief1726_Full M :=
  { toInBrief1726_Core := body_directly_entails_inBrief1726_core M hB
    hasDivineFiliation :=
      hip2001.peacemakersAndDivineNatureYieldFiliation
        hB.h1716_promises.2.2.2.2.1
        hB.h1721_participation.2.2.2.2.2.1 }

/--
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
Direct core of `CCC 1727` from `CCC 1721..1722`.
-/
theorem body_directly_entails_inBrief1727_core
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    InBrief1727_Core M :=
  { eternalLifeIncluded := hB.h1721_participation.2.2.2.2.2.2.2.1
    beatitudeGratuitous := hB.h1722_supernaturalGratuity.2.2.2.2.1
    beatitudeSupernatural := hB.h1722_supernaturalGratuity.2.2.2.2.2.1
    disposingGraceSupernatural := hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
Full `CCC 1727` derived via `IP-2002` (grace disposal → leading) and `IP-2003`
(anaphoric eternal-life beatitude identity).
-/
theorem body_entails_inBrief1727
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2002 : IP2002_GraceDisposalLeadsBridge
      M.disposingGraceIsSupernatural
      M.graceActivelyLeadsToBeatitude)
    (hip2003 : IP2003_EternalLifeBeatitudeIdentityBridge
      (M.characterizesBeatitude .eternalLife)
      (M.beatitudeIsGratuitousGift ∧ M.beatitudeIsSupernatural)
      M.eternalLifeBeatitudeIsGratuitousAndSupernatural) :
    InBrief1727_Full M :=
  { toInBrief1727_Core := body_directly_entails_inBrief1727_core M hB
    eternalLifeBeatitudeLinked :=
      hip2003.identifyEternalLifeWithSupernaturalBeatitude
        hB.h1721_participation.2.2.2.2.2.2.2.1
        ⟨hB.h1722_supernaturalGratuity.2.2.2.2.1,
         hB.h1722_supernaturalGratuity.2.2.2.2.2.1⟩
    graceLeadsThere :=
      hip2002.disposingGraceGuidesToFinalEnd
        hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
Direct core of `CCC 1728` from `CCC 1723`.
-/
theorem body_directly_entails_inBrief1728_core
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    InBrief1728_Core M :=
  { decisiveChoicesOverEarthlyGoods :=
      ⟨hB.h1723_moralChoice.1, hB.h1723_moralChoice.2.2.2.2.2.2.2.1⟩
    invitesPurificationForSupremeLove :=
      ⟨hB.h1723_moralChoice.2.2.1, hB.h1723_moralChoice.2.2.2.2.1⟩ }

/--
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
Full `CCC 1728` derived via `IP-2004`.
-/
theorem body_entails_inBrief1728
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2004 : IP2004_InvitationToActivePurificationBridge
      M.invitesHeartPurification
      M.callsToLoveGodAboveAll
      M.activelyPurifiesHeartToTeachSupremeLove) :
    InBrief1728_Full M :=
  { toInBrief1728_Core := body_directly_entails_inBrief1728_core M hB
    activelyPurifiesHeart :=
      hip2004.invitationStrengthensToPedagogicalPurification
        hB.h1723_moralChoice.2.2.1
        hB.h1723_moralChoice.2.2.2.2.1 }

/--
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Full `CCC 1729` derived via `IP-2005` (*finis ultimus est mensura usuum*).
-/
theorem body_entails_inBrief1729
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2005 : IP2005_UltimateEndGovernsUseBridge
      M.isFinalEndOfExistenceAndActs
      (∀ g : EarthlyGoodKind, M.trueHappinessNotInEarthlyGood g)
      (M.isPathToKingdom .decalogue)
      M.setsUseDiscernmentStandardUnderGodsLaw) :
    InBrief1729 M :=
  { decisiveChoicesPresent := hB.h1723_moralChoice.1
    decaloguePathRecognized := hB.h1724_kingdomPaths.1 .decalogue
    setsDiscernmentCriterionForUse :=
      hip2005.finalEndMeasuresInstrumentalUse
        hB.h1719_vocation.1
        hB.h1723_moralChoice.2.2.2.2.2.2.2.1
        (hB.h1724_kingdomPaths.1 .decalogue) }

/--
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Joint entailment of all *In Brief* `B47` summaries (`1725..1729`) under
explicit cataloged premises `IP-2000 .. IP-2005`.
-/
theorem body_entails_vocation_inBrief
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M)
    (hip2000 : IP2000_AbrahamicPromiseCrossRegisterBridge
      M.anchor1716
      M.takesUpAbrahamicPromises
      M.ordersPromisesBeyondTerritoryToKingdom
      M.fulfillsPromisesInKingdomSummary)
    (hip2001 : IP2001_FiliationFromBeatitudeBridge
      M.seventhBeatitudeCallsPeacemakersChildren
      (M.characterizesBeatitude .participationInDivineNature)
      (M.characterizesBeatitude .divineFiliation))
    (hip2002 : IP2002_GraceDisposalLeadsBridge
      M.disposingGraceIsSupernatural
      M.graceActivelyLeadsToBeatitude)
    (hip2003 : IP2003_EternalLifeBeatitudeIdentityBridge
      (M.characterizesBeatitude .eternalLife)
      (M.beatitudeIsGratuitousGift ∧ M.beatitudeIsSupernatural)
      M.eternalLifeBeatitudeIsGratuitousAndSupernatural)
    (hip2004 : IP2004_InvitationToActivePurificationBridge
      M.invitesHeartPurification
      M.callsToLoveGodAboveAll
      M.activelyPurifiesHeartToTeachSupremeLove)
    (hip2005 : IP2005_UltimateEndGovernsUseBridge
      M.isFinalEndOfExistenceAndActs
      (∀ g : EarthlyGoodKind, M.trueHappinessNotInEarthlyGood g)
      (M.isPathToKingdom .decalogue)
      M.setsUseDiscernmentStandardUnderGodsLaw) :
    VocationToBeatitudeInBriefPredicates M :=
  { ib1725 := body_entails_inBrief1725 M hB hip2000
    ib1726 := body_entails_inBrief1726 M hB hip2001
    ib1727 := body_entails_inBrief1727 M hB hip2002 hip2003
    ib1728 := body_entails_inBrief1728 M hB hip2004
    ib1729 := body_entails_inBrief1729 M hB hip2005 }

/-! ## Section 6: Adjudicated Doctrinal & `Kernel.MoralAct` Theorems -/

/--
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
No finite created good satisfies infinite human desire, matching `1718` and `1723`.
-/
theorem adjudicated_excludes_secular_and_idol_reduction
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    ¬ M.beatitudeTeleology.satisfiesInfiniteDesire M.beatitudeTeleology.createdGoodEnd ∧
    (∀ g : EarthlyGoodKind, M.trueHappinessNotInEarthlyGood g) ∧
    (∀ c : EarthlyGoodCategory,
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.HappinessTarget.finiteGood c ≠
        M.trueHappinessTarget) ∧
    M.critiquesWealthAndNotorietyIdols := by
  refine ⟨beatitude_blocks_secular_reduction M.beatitudeTeleology,
    hB.h1723_moralChoice.2.2.2.2.2.2.2.1, ?_,
    hB.h1723_moralChoice.2.2.2.2.2.2.2.2.1⟩
  intro c h
  rw [hB.h1723_moralChoice.2.2.2.2.2.2.1] at h
  cases h

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
Promise fulfillment transcends merely territorial possession toward the heavenly Kingdom.
-/
theorem adjudicated_promise_transcends_territory
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    M.promiseOrder ≠ .territorialPossessionOnly := by
  rw [hB.h1716_promises.2.2.1]
  intro h
  cases h

/--
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
Anti-Pelagian boundary: supernatural beatitude is never a natural self-achievement.
-/
theorem adjudicated_supernatural_not_natural_achievement
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    M.originMode ≠ .naturalHumanAchievement := by
  rw [hB.h1722_supernaturalGratuity.1]
  intro h
  cases h

/--
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
Beatitude addresses both individual persons and the ecclesial community distinctly.
-/
theorem adjudicated_vocation_person_and_church
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    M.individualExemplar ≠ M.ecclesialExemplar ∧
    M.personCalledToBeatitude M.individualExemplar ∧
    M.personCalledToBeatitude M.ecclesialExemplar ∧
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationAddressee.individualPerson ≠
      FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationAddressee.ecclesialCommunity :=
  ⟨hB.distinctExemplars, hB.exemplarsCalled.1, hB.exemplarsCalled.2, by decide⟩

/--
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
Any deliberate act in `M.Act` adopting an idolatrous finite-good secondary end
evaluates as `.morallyEvil` via `M.toKernelAct`.
-/
theorem adjudicated_idolatrous_secondary_end_corrupts_kernelAct
    (M : CanonicalVocationToBeatitudeModel) (a : M.Act) (cat : EarthlyGoodCategory)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hmem : FormalCCC.BlindB.Pillar3.VocationToBeatitude.idolatrousEnd cat ∈
      (M.toKernelAct a).intention.voluntary.secondaryEnds) :
    (M.toKernelAct a).evaluateObjective = .morallyEvil :=
  FormalCCC.BlindB.Pillar3.VocationToBeatitude.idolatrous_secondary_end_corrupts_act
    (M.toKernelAct a) cat hdelib hmem

/--
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
Any deliberate act in `M.Act` adopting an idolatrous finite-good primary end
fails integral moral goodness via `M.toKernelAct`.
-/
theorem adjudicated_idolatrous_primary_end_fails_kernelAct
    (M : CanonicalVocationToBeatitudeModel) (a : M.Act) (cat : EarthlyGoodCategory)
    (hdelib : (M.toKernelAct a).isDeliberate = true)
    (hprim : (M.toKernelAct a).intention.voluntary.primaryEnd =
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.idolatrousEnd cat) :
    (M.toKernelAct a).evaluateObjective = .morallyEvil :=
  FormalCCC.BlindB.Pillar3.VocationToBeatitude.idolatrous_primary_end_fails_goodness
    (M.toKernelAct a) cat hdelib hprim

/-! ## Section 7: Dual-Blind Projections (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
Lossless projection to `BlindA`'s `BeatitudeProclamationLink`.
-/
def canonical_to_blindA_proclamation
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.BeatitudeProclamationLink :=
  { anchor1716 := M.anchor1716
    anchor1717 := M.anchor1717
    scriptureRef1716 := M.scripturalAnchor1716
    takesUpAbrahamicPromises := M.takesUpAbrahamicPromises
    ordersPromisesBeyondTerritoryToKingdom := M.ordersPromisesBeyondTerritoryToKingdom
    seventhBeatitudeCallsPeacemakersChildren := M.seventhBeatitudeCallsPeacemakersChildren
    portraysChristsCharityAndHopeInTrials := M.portraysChristsCharityAndHopeInTrials
    begunInMaryAndSaints := M.begunInMaryAndSaints
    anchorsMatch := hB.anchorsMatch }

/--
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Lossless projection to `BlindA`'s `VocationToBeatitudeBody`.
-/
def canonical_to_blindA_body
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationToBeatitudeBody :=
  { teleology := M.beatitudeTeleology
    beatitudesAnswerNaturalHappinessDesire := M.beatitudesAnswerNaturalHappinessDesire
    desireIsGodImplanted := M.desireIsGodImplanted
    universalAssentToWantingHappiness := M.universalAssentToWantingHappiness
    desireDrawsToGodAlone := M.desireDrawsToGodAlone
    calledToDivineBeatitude := M.calledToDivineBeatitude
    isFinalEndOfExistenceAndActs := M.isFinalEndOfExistenceAndActs
    churchLivesFromPromiseInFaith := M.churchLivesFromPromiseInFaith
    characterizesBeatitude := M.characterizesBeatitude
    createdToKnowLoveAndServeGod := M.createdToKnowLoveAndServeGod
    surpassesHumanUnderstandingAndPower := M.surpassesHumanUnderstandingAndPower
    beatitudeIsGratuitousGift := M.beatitudeIsGratuitousGift
    beatitudeIsSupernatural := M.beatitudeIsSupernatural
    disposingGraceIsSupernatural := M.disposingGraceIsSupernatural
    graceActivelyLeadsToBeatitude := M.graceActivelyLeadsToBeatitude
    divineLoveAndPowerGrantVision := M.divineLoveAndPowerGrantVision
    confrontsWithDecisiveMoralChoices := M.confrontsWithDecisiveMoralChoices
    invitesHeartPurification := M.invitesHeartPurification
    activelyPurifiesHeartToTeachSupremeLove := M.activelyPurifiesHeartToTeachSupremeLove
    callsToLoveGodAboveAll := M.callsToLoveGodAboveAll
    trueHappinessNotInEarthlyGood := M.trueHappinessNotInEarthlyGood
    critiquesWealthAndNotorietyIdols := M.critiquesWealthAndNotorietyIdols
    setsUseDiscernmentStandardUnderGodsLaw := M.setsUseDiscernmentStandardUnderGodsLaw
    isPathToKingdom := M.isPathToKingdom
    everydayActsSustainedBySpiritGrace := M.everydayActsSustainedBySpiritGrace
    bearsFruitInChurchForGodsGlory := M.bearsFruitInChurchForGodsGlory
    h1718_naturalDesireAndOrigin :=
      ⟨hB.h1718_naturalDesire.1, hB.h1718_naturalDesire.2.1,
       hB.h1718_naturalDesire.2.2.2.2.2.1, hB.h1718_naturalDesire.2.2.2.2.2.2,
       hB.teleologyCanonical⟩
    h1719_universalAndEcclesialVocation :=
      ⟨hB.h1719_vocation.1, hB.h1719_vocation.2.2.1,
       hB.h1719_vocation.2.2.2.1, hB.h1719_vocation.2.2.2.2.1⟩
    h1720_ntCharacterizations :=
      ⟨hB.h1720_descriptors.1, hB.h1720_descriptors.2.1,
       hB.h1720_descriptors.2.2.1, hB.h1720_descriptors.2.2.2.1⟩
    h1721_divineParticipationAndTrinity :=
      ⟨hB.h1721_participation.1, hB.h1721_participation.2.2.2.2.2.1,
       hB.h1721_participation.2.2.2.2.2.2.2.1,
       hB.h1721_participation.2.2.2.2.2.2.2.2.2.2.1⟩
    h1722_supernaturalGratuity :=
      ⟨hB.h1722_supernaturalGratuity.2.1,
       hB.h1722_supernaturalGratuity.2.2.2.2.1,
       hB.h1722_supernaturalGratuity.2.2.2.2.2.1,
       hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.1,
       hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.2.2.2.1⟩
    h1723_moralChoiceAndIdolRejection :=
      ⟨hB.h1723_moralChoice.1, hB.h1723_moralChoice.2.2.1,
       hB.h1723_moralChoice.2.2.2.2.1,
       hB.h1723_moralChoice.2.2.2.2.2.2.2.1,
       hB.h1723_moralChoice.2.2.2.2.2.2.2.2.1⟩
    h1724_practicalPathsToKingdom :=
      ⟨hB.h1724_kingdomPaths.1, hB.h1724_kingdomPaths.2.2.1,
       hB.h1724_kingdomPaths.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Lossless projection to `BlindB`'s `VocationToBeatitudeSystem`.
-/
def canonical_to_blindB_system
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.VocationToBeatitudeSystem :=
  { promises :=
      { takesUpAbrahamicPromises := M.takesUpAbrahamicPromisesBool
        promiseOrder := M.promiseOrder
        orderedToHeavenlyKingdom := hB.h1716_promises.2.2.1
        namesPeacemakersAsGodsChildren := M.namesPeacemakersAsGodsChildrenBool
        anchor := M.anchor1716 }
    portrait :=
      { portraysChristsCharity := M.portraysChristsCharityBool
        associatesWithPaschalGlory := M.associatesWithPaschalGloryBool
        illuminatesChristianActions := M.illuminatesChristianActionsBool
        sustainsHopeInTribulation := M.sustainsHopeInTribulationBool
        begunInMaryAndSaints := M.begunInMaryAndSaintsBool
        anchor := M.anchor1717 }
    desire :=
      { HumanAgent := M.Person
        desiresHappiness := M.personDesiresHappiness
        universalDesire := hB.allPersonsDesireHappiness
        desireImplantedByGod := M.desireImplantedByGodBool
        bodyDependsOnSoul := M.bodyDependsOnSoulBool
        soulDependsOnGod := M.soulDependsOnGodBool
        teleology := M.beatitudeTeleology }
    vocation :=
      { Recipient := VocationRecipientKind
        individualExemplar := .individualPerson
        ecclesialExemplar := .churchAsWhole
        distinctRecipients := by decide
        recipientKind := id
        individualKindCheck := rfl
        ecclesialKindCheck := rfl
        calledToGodsOwnBeatitude := fun r =>
          r = .individualPerson ∨ r = .churchAsWhole
        bothCalled := ⟨Or.inl rfl, Or.inr rfl⟩
        revealsUltimateEndOfHumanActs := M.revealsUltimateEndOfHumanActsBool
        churchLivesFromPromiseInFaith := M.churchLivesFromPromiseInFaithBool }
    descriptors :=
      { includesExpression := M.includesExpressionBool
        allFourIncluded := hB.h1720_descriptors.2.2.2.2.1
        endWithoutEnd := M.endWithoutEndBool
        restSeeLovePraiseCycle := M.restSeeLovePraiseCycleBool }
    participation :=
      { knowGod := M.knowGodBool
        loveGod := M.loveGodBool
        serveGod := M.serveGodBool
        orderedToParadise := M.orderedToParadiseBool
        partakerOfDivineNature := M.partakerOfDivineNatureBool
        confersEternalLife := M.confersEternalLifeBool
        entersGloryOfChrist := M.entersGloryOfChristBool
        entersTrinitarianJoy := M.entersTrinitarianJoyBool
        supernaturalLife := M.life }
    supernatural :=
      { creator := M.creator
        creature := M.creature
        grace := M.grace
        originMode := M.originMode
        isGratuitousGift := hB.h1722_supernaturalGratuity.1
        surpassesHumanUnderstanding := M.surpassesHumanUnderstandingBool
        surpassesHumanPowers := M.surpassesHumanPowersBool
        beatitudeIsSupernatural := M.beatitudeIsSupernaturalBool
        disposingGraceIsSupernatural := M.disposingGraceIsSupernaturalBool
        divineEssenceNaturallyUngraspable := M.divineEssenceNaturallyUngraspableBool
        grantedThroughDivineLoveAndPower := M.grantedThroughDivineLoveAndPowerBool }
    moralChoice :=
      { confrontsDecisiveChoices := M.confrontsDecisiveChoicesBool
        requiresHeartPurification := M.requiresHeartPurificationBool
        loveGodAboveAllElse := M.loveGodAboveAllElseBool
        trueHappinessTarget := M.trueHappinessTarget
        trueHappinessIsGod := hB.h1723_moralChoice.2.2.2.2.2.2.1
        noFiniteGoodIsUltimate := fun _ => rfl
        rejectsWealthIdolatry := M.rejectsWealthIdolatryBool
        rejectsNotorietyIdolatry := M.rejectsNotorietyIdolatryBool }
    pathSpec :=
      { recognizesGuide := M.recognizesGuideBool
        allGuidesRecognized := hB.h1724_kingdomPaths.2.1
        sustainedByHolySpiritGrace := M.sustainedByHolySpiritGraceBool
        walkedViaEverydayActs := M.walkedViaEverydayActsBool
        bearsFruitInChurchUnderWord := M.bearsFruitInChurchUnderWordBool
        orderedToGloryOfGod := M.orderedToGloryOfGodBool } }

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
The projected `BlindB` system satisfies `VocationToBeatitudeSystem.isCanonical = true`.
-/
theorem canonical_to_blindB_isCanonical
    (M : CanonicalVocationToBeatitudeModel) (hB : CanonicalVocationToBeatitudeBody M) :
    (canonical_to_blindB_system M hB).isCanonical = true := by
  have hg : M.grace.gratuitouslyGiven = true := by
    have hla := hB.lifeActive
    simp only [SupernaturalLife.isActive, hB.lifeMatchesGrace, Bool.and_eq_true] at hla
    exact hla.1.2
  simp [FormalCCC.BlindB.Pillar3.VocationToBeatitude.VocationToBeatitudeSystem.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.AbrahamicPromiseFulfillment.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeChristPortrait.isComplete,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.HappinessDesireGround.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeVocation.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeDescriptors.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.DivineParticipation.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.SupernaturalGiftSpec.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeMoralChoice.isCanonical,
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.KingdomPathSpec.isCanonical,
    canonical_to_blindB_system,
    hB.h1716_promises.2.1, hB.h1716_promises.2.2.1, hB.h1716_promises.2.2.2.2.2,
    hB.h1717_portrait.2.1, hB.h1717_portrait.2.2.1, hB.h1717_portrait.2.2.2.1,
    hB.h1717_portrait.2.2.2.2.1, hB.h1717_portrait.2.2.2.2.2.2,
    hB.h1718_naturalDesire.2.2.1, hB.h1718_naturalDesire.2.2.2.1,
    hB.h1718_naturalDesire.2.2.2.2.1, hB.teleologyCanonical,
    hB.h1719_vocation.2.1, hB.h1719_vocation.2.2.2.2.2,
    hB.h1720_descriptors.2.2.2.2.1, hB.h1720_descriptors.2.2.2.2.2.1,
    hB.h1720_descriptors.2.2.2.2.2.2,
    hB.h1721_participation.2.1, hB.h1721_participation.2.2.1,
    hB.h1721_participation.2.2.2.1, hB.h1721_participation.2.2.2.2.1,
    hB.h1721_participation.2.2.2.2.2.2.1, hB.h1721_participation.2.2.2.2.2.2.2.2.1,
    hB.h1721_participation.2.2.2.2.2.2.2.2.2.1,
    hB.h1721_participation.2.2.2.2.2.2.2.2.2.2.2, hB.lifeActive,
    hB.h1722_supernaturalGratuity.1, hB.creatorInfinite, hB.creatureFinite, hg,
    hB.h1722_supernaturalGratuity.2.2.1, hB.h1722_supernaturalGratuity.2.2.2.1,
    hB.h1722_supernaturalGratuity.2.2.2.2.2.2.1,
    hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.2.1,
    hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.2.2.1,
    hB.h1722_supernaturalGratuity.2.2.2.2.2.2.2.2.2.2.2,
    hB.h1723_moralChoice.2.1, hB.h1723_moralChoice.2.2.2.1,
    hB.h1723_moralChoice.2.2.2.2.2.1, hB.h1723_moralChoice.2.2.2.2.2.2.1,
    hB.h1723_moralChoice.2.2.2.2.2.2.2.2.2.1, hB.h1723_moralChoice.2.2.2.2.2.2.2.2.2.2,
    hB.h1724_kingdomPaths.2.1, hB.h1724_kingdomPaths.2.2.2.1,
    hB.h1724_kingdomPaths.2.2.2.2.1, hB.h1724_kingdomPaths.2.2.2.2.2.2.1,
    hB.h1724_kingdomPaths.2.2.2.2.2.2.2]
  decide

end FormalCCC.Adjudicated.Pillar3.VocationToBeatitude
