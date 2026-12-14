import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
import FormalCCC.BlindA.Pillar1.ChurchInGodsPlan

/-!
Adjudicated canonical formalization of Cluster `P1_24_ChurchInGodsPlan`
(`CCC 748..780`, Tier 2 independent audit of `BlindA`, `inBriefBlock_25` / `B25`
`751..776 -> 777..780` preceded by Article 9 introduction `748..750`):
- Locks strictly three top-level structures (`CanonicalChurchInGodsPlanModel`,
  `CanonicalChurchInGodsPlanBody`, `ChurchInGodsPlanInBriefPredicates`; zero classes).
- Independently audits and strengthens Track A against `paragraphs.jsonl` and
  `structural_index.json`:
  1. Unpacks all `31` raw `Bool` flags in `BlindA` into explicit `Prop` assertions,
     splitting compressed etymological, historical, and mystery claims (`751`,
     `752`, `760`, `761`, `762`, `766`, `769`, `771`, `773`, `774`).
  2. Embeds all `6` `R4_PASTORAL` anchors (`753..758`) directly inside
     `CanonicalChurchInGodsPlanModel` and `CanonicalChurchInGodsPlanBody` (Track A
     previously omitted `754..758` from `ChurchInGodsPlanBodyDoctrine`), checking
     secondary `R1_ONTOLOGY`, `.COUNCIL` footnotes on `753..757`, empty footnotes
     on `758`, and exact `marginCrossRefs`.
  3. Wires `CreationGoodness` (`759`), `fallenAngelHost` alongside `fallenHumanHost`
     in `PrivatioBoni` (`760`), `AnalogicalBridge` on `774` (`churchSacramentBridge`),
     `GraceFreeWillCooperation` + `good_end_and_consequences_cannot_redeem_intrinsic_evil`
     on `768`, `isLicit = true` across all seven sacraments (`774`), and secondary
     `R4_PASTORAL` checks on `771, 773`.
  4. Decouples downstream `EcclesialCommunion.isCanonical` (`CCC 811..870`, `IP-1483`)
     and `EschatologicalJudgment.isCanonical` (`CCC 1021..1060`, `IP-1482`) from
     `748..776`, while proving zero-bridge entailments for `InBrief779..780`,
     direct cores for `InBrief777..778`, explicit bridges `IP-1480..IP-1481`,
     and full `BlindA ↔ Canonical` equivalence.
-/

namespace FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
open FormalCCC.BlindA.Pillar1.ChurchInGodsPlan
  (BiblicalEcclesialImageKind EcclesialImageryPastoralAnchor
   ChurchMeaningMode EcclesialHistoryStage EcclesialPolarityPair
   ArticleNineCredalFrame EcclesialEtymologyAndModes
   EternalPlanAndCovenantPreparation InstitutionMissionAndPilgrimage
   ChurchMysteryAndSacrament ChurchInGodsPlanBodyDoctrine)

/-! ## Section 1: Block `B25` Alignment, Secondary Registers, & `R4_PASTORAL` Anchors (`753..758`) -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_24_ChurchInGodsPlan` (`CCC 748..780`).
-/
def adjClusterRef_P1_24 : ClusterRef :=
  { clusterId := "P1_24_ChurchInGodsPlan"
    pillar := 1
    startId := 748
    endId := 780
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Ordered slice of all `33` structural nodes (`CCC 748..780`) from `p1Chunk14[47..49]`
and `p1Chunk15[0..29]`.
-/
def adjChurchPlanNodes : List ParagraphNode :=
  p1Chunk14.drop 47 ++ p1Chunk15.take 30

/-- Structural node for `CCC 771` (`R1_ONTOLOGY`, secondary `R4_PASTORAL`). -/
def adjNode771 : ParagraphNode :=
  p1Chunk15[20]'(by decide)

/-- Structural node for `CCC 773` (`R1_ONTOLOGY`, secondary `R4_PASTORAL`). -/
def adjNode773 : ParagraphNode :=
  p1Chunk15[22]'(by decide)

/-- Exact `6` primary `R4_PASTORAL` paragraph IDs inside `CCC 748..780`. -/
def adjExpectedChurchPlanR4Ids : List Nat :=
  [753, 754, 755, 756, 757, 758]

private def mkAdjPastoral15
    (idx : Nat) (hIdx : idx < p1Chunk15.length) (cid clen : Nat)
    (hReg : (p1Chunk15[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk15[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk15[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk15_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

/-- @provenance ccc_id=753 span=0..540 register=R4_PASTORAL -/
def adjPa753 : PastoralAnchor := mkAdjPastoral15 2 (by decide) 753 540 rfl rfl
/-- @provenance ccc_id=754 span=0..361 register=R4_PASTORAL -/
def adjPa754 : PastoralAnchor := mkAdjPastoral15 3 (by decide) 754 361 rfl rfl
/-- @provenance ccc_id=755 span=0..486 register=R4_PASTORAL -/
def adjPa755 : PastoralAnchor := mkAdjPastoral15 4 (by decide) 755 486 rfl rfl
/-- @provenance ccc_id=756 span=0..858 register=R4_PASTORAL -/
def adjPa756 : PastoralAnchor := mkAdjPastoral15 5 (by decide) 756 858 rfl rfl
/-- @provenance ccc_id=757 span=0..355 register=R4_PASTORAL -/
def adjPa757 : PastoralAnchor := mkAdjPastoral15 6 (by decide) 757 355 rfl rfl
/-- @provenance ccc_id=758 span=0..149 register=R4_PASTORAL -/
def adjPa758 : PastoralAnchor := mkAdjPastoral15 7 (by decide) 758 149 rfl rfl

/-- All `6` verified `R4_PASTORAL` structural anchors (`CCC 753..758`). -/
def adjChurchPlanPastoralAnchors : List PastoralAnchor :=
  [adjPa753, adjPa754, adjPa755, adjPa756, adjPa757, adjPa758]

/-- All `6` `EcclesialImageryPastoralAnchor` wrappers matching `marginCrossRefs` and `R1_ONTOLOGY` tags. -/
def adjChurchPlanImageryAnchors : List EcclesialImageryPastoralAnchor :=
  [ { anchor := adjPa753, imageKind := .christocentricImageryTaxon,
      hasOntologicalSecondary := rfl, crossRefs := [781, 789], crossRefsValid := rfl }
  , { anchor := adjPa754, imageKind := .sheepfoldAndGoodShepherd,
      hasOntologicalSecondary := rfl, crossRefs := [857], crossRefsValid := rfl }
  , { anchor := adjPa755, imageKind := .cultivatedFieldOliveAndVine,
      hasOntologicalSecondary := rfl, crossRefs := [795], crossRefsValid := rfl }
  , { anchor := adjPa756, imageKind := .spiritualBuildingTempleNewJerusalem,
      hasOntologicalSecondary := rfl, crossRefs := [1045, 797, 857], crossRefsValid := rfl }
  , { anchor := adjPa757, imageKind := .heavenlyMotherAndSpotlessSpouse,
      hasOntologicalSecondary := rfl, crossRefs := [1616, 507, 796], crossRefsValid := rfl }
  , { anchor := adjPa758, imageKind := .trinitarianHistoryMeditationPreface,
      hasOntologicalSecondary := rfl, crossRefs := [257], crossRefsValid := rfl } ]

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Structural alignment theorem verifying `adjClusterRef_P1_24`, `inBriefBlock_25` (`B25`),
Article 9 intro (`748..750`), all `33` valid nodes (`748..780`), exact primary counts
(`27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `6 R4_PASTORAL`), and all
secondary register assignments (`6 R1`, `8 R2`, `1 R3`, `2 R4`).
-/
theorem adjudicated_inBriefBlock_B25_aligned :
    adjClusterRef_P1_24.isValid = true ∧
    inBriefBlock_25.blockId = "B25" ∧
    inBriefBlock_25.pillar = 1 ∧
    blockValid inBriefBlock_25 = true ∧
    inBriefBlock_25.isCrossArticle = false ∧
    inBriefBlock_25.bodyIds = List.range' 751 26 ∧
    inBriefBlock_25.inBriefIds = [777, 778, 779, 780] ∧
    adjChurchPlanNodes.length = 33 ∧
    adjChurchPlanNodes.map (·.cccId) = List.range' 748 33 ∧
    (adjChurchPlanNodes.take 3).map (·.cccId) = [748, 749, 750] ∧
    (adjChurchPlanNodes.take 3).all (fun n => !n.isInBrief && n.summarizedByInBriefIds.isEmpty) = true ∧
    adjChurchPlanNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 27 ∧
    adjChurchPlanNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjChurchPlanNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjChurchPlanNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 6 ∧
    adjChurchPlanNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 6 ∧
    adjChurchPlanNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 8 ∧
    adjChurchPlanNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 1 ∧
    adjChurchPlanNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 ∧
    (adjChurchPlanNodes.filter (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map (·.cccId) =
      adjExpectedChurchPlanR4Ids ∧
    (adjChurchPlanNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
      [752, 765, 766, 774, 775, 776, 777, 780] ∧
    (adjChurchPlanNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map (·.cccId) =
      [768] ∧
    (adjChurchPlanNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
      [771, 773] ∧
    adjChurchPlanNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=754 span=0..361 register=R4_PASTORAL
@provenance ccc_id=755 span=0..486 register=R4_PASTORAL
@provenance ccc_id=756 span=0..858 register=R4_PASTORAL
@provenance ccc_id=757 span=0..355 register=R4_PASTORAL
@provenance ccc_id=758 span=0..149 register=R4_PASTORAL
Non-vacuous verification of all `6` `R4_PASTORAL` anchors (`753..758`): exact IDs,
bounded spans, secondary `R1_ONTOLOGY`, exact `marginCrossRefs`, conciliar footnotes
on `753..757`, empty footnotes on `758`, exhaustivity inside `adjChurchPlanNodes`,
and distinctness across `BiblicalEcclesialImageKind`, `ChurchMeaningMode`,
`EcclesialHistoryStage`, and `EcclesialPolarityPair`.
-/
theorem adjudicated_churchPlan_pastoral_anchors_verified :
    adjChurchPlanPastoralAnchors.length = 6 ∧
    adjChurchPlanPastoralAnchors.map (·.node.cccId) = adjExpectedChurchPlanR4Ids ∧
    (adjChurchPlanPastoralAnchors.map (·.node.cccId)).Nodup ∧
    (∀ pa ∈ adjChurchPlanPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_25.inBriefIds) ∧
    ([adjPa753, adjPa754, adjPa755, adjPa756, adjPa757].all
      (fun a => a.node.footnotes.all (fun f => f.category == .COUNCIL))) = true ∧
    adjPa758.node.footnotes = [] ∧
    adjChurchPlanImageryAnchors.all (fun ia => ia.anchor.node.marginCrossRefs == ia.crossRefs) = true ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjChurchPlanNodes → pa.node.cccId ∈ adjExpectedChurchPlanR4Ids) ∧
    BiblicalEcclesialImageKind.sheepfoldAndGoodShepherd ≠ BiblicalEcclesialImageKind.heavenlyMotherAndSpotlessSpouse ∧
    ChurchMeaningMode.liturgicalEucharisticAssembly ≠ ChurchMeaningMode.localBelievingCommunity ∧
    ChurchMeaningMode.localBelievingCommunity ≠ ChurchMeaningMode.universalWorldwideCommunity ∧
    EcclesialHistoryStage.prefiguredFromCreation ≠ EcclesialHistoryStage.perfectedInHeavenlyGlory ∧
    EcclesialPolarityPair.hierarchicalSocietyAndMysticalBody ≠ EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pa hmem
    have hall :
        adjChurchPlanPastoralAnchors.all
          (fun p => decide (p.node.secondaryRegisters = [.R1_ONTOLOGY]) &&
            (p.node.summarizedByInBriefIds == inBriefBlock_25.inBriefIds)) = true :=
      rfl
    have hp := List.all_eq_true.mp hall pa hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
      pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral, hp.1, hp.2⟩
  · intro pa hmem
    have hchk :
        adjChurchPlanNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨ n.cccId ∈ adjExpectedChurchPlanR4Ids)) = true :=
      rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ## Section 2: Frozen Canonical Structures (`CanonicalChurchInGodsPlanModel`, `CanonicalChurchInGodsPlanBody`, `ChurchInGodsPlanInBriefPredicates`) -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Canonical adjudicated semantic model for `P1_24_ChurchInGodsPlan` (`CCC 748..780`),
strengthening Track A with `CreationGoodness` (`759`), angelic-fall `PrivatioBoni` host
(`760`), `AnalogicalBridge` for Church-as-sacrament (`774`), `GraceFreeWillCooperation`
for evangelical charity (`768`), all `6` `R4_PASTORAL` anchors (`753..758`), and granular
`Prop` propositions, while isolating unassumed bridges (`IP-1480 .. IP-1483`) outside
`CanonicalChurchInGodsPlanBody`.
-/
structure CanonicalChurchInGodsPlanModel where
  -- Kernel foundations
  christology : HypostaticUnion
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  churchCreatureProfile : CreatureDomain
  creatorTriuneEntity : analogical.Entity
  churchCreatedEntity : analogical.Entity
  memberCreatureEntity : analogical.Entity
  churchSacramentBridge : AnalogicalBridge
  creationGoodness : CreationGoodness
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  spiritHolinessGift : GraceGift
  divineLifeShare : SupernaturalLife
  privatio : PrivatioBoni
  intactHost : privatio.Being
  fallenAngelHost : privatio.Being
  fallenHumanHost : privatio.Being
  liturgicalEucharistCfg : SacramentalConfig
  crossEucharistCfg : SacramentalConfig
  sevenSacramentsGraceChannel : SacramentKind → SacramentalConfig
  preceptCooperation : GraceFreeWillCooperation
  evangelicalCharityAct : MoralAct
  selfishRejectionAct : MoralAct
  -- Structural & R4_PASTORAL anchors (`753..758`)
  clusterNodes : List ParagraphNode
  imageryAnchors : List EcclesialImageryPastoralAnchor
  -- Enum-indexed active predicates
  meaningModeActive : ChurchMeaningMode → Prop
  stageRealized : EcclesialHistoryStage → Prop
  polarityPresent : EcclesialPolarityPair → Prop
  -- I. Article 9 Introductory Credal Frame (`CCC 748..750`, outside `B25.bodyIds`)
  /-- @provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY -/
  councilGatheredInHolySpirit : Prop
  lightOfChristShinesVisiblyFromChurch : Prop
  ecclesiologyDependsWhollyOnChristology : Prop
  moonReflectsSunAnalogy : Prop
  /-- @provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY -/
  ecclesiologyDependsWhollyOnPneumatology : Prop
  spiritSourceAndGiverOfHoliness : Prop
  churchPlaceWhereSpiritFlourishes : Prop
  /-- @provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY -/
  fourMarksInseparableFromTriuneFaith : Prop
  avoidsConfusingCreatorWithWork : Prop
  attributesAllEcclesialGiftsToDivineGoodness : Prop
  -- II. Name, Etymology, & Biblical Images (`CCC 751..758`)
  /-- @provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY -/
  ekklesiaMeansConvocation : Prop
  ekklesiaSinaiAssemblyHeir : Prop
  callsTogetherPeopleFromEarthsEnds : Prop
  kyriakeMeansBelongingToLord : Prop
  /-- @provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY -/
  drawsLifeFromWordAndChristBody : Prop
  soHerselfBecomesChristsBody : Prop
  /-- @provenance ccc_id=753 span=0..540 register=R4_PASTORAL -/
  otPeopleImagesCenteredOnChristAsHeadOfBody : Prop
  /-- @provenance ccc_id=754 span=0..361 register=R4_PASTORAL -/
  sheepfoldSoleGatewayGoodShepherd : Prop
  /-- @provenance ccc_id=755 span=0..486 register=R4_PASTORAL -/
  cultivatedOliveTreeReconciliationAndTrueVine : Prop
  /-- @provenance ccc_id=756 span=0..858 register=R4_PASTORAL -/
  buildingCornerstoneTempleAndNewJerusalem : Prop
  /-- @provenance ccc_id=757 span=0..355 register=R4_PASTORAL -/
  heavenlyMotherAndSpotlessSpouseNourished : Prop
  /-- @provenance ccc_id=758 span=0..149 register=R4_PASTORAL -/
  trinitarianOriginAndHistoricalMeditation : Prop
  -- III. Eternal Plan & Covenant Preparation (`CCC 759..762`)
  /-- @provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY -/
  callsAllInSonIntoHolyChurch : Prop
  /-- @provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY -/
  worldCreatedForSakeOfChurch : Prop
  churchIsGoalOfAllThings : Prop
  angelsFallAndHumanSinPermittedForLoveAndPower : Prop
  godWillCreationWorldAndIntentionSalvationChurch : Prop
  /-- @provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY -/
  gatheringCountersSinProvokedChaos : Prop
  hiddenReunificationAcrossAllNations : Prop
  righteousFearingGodAcceptableInEveryNation : Prop
  /-- @provenance ccc_id=762 span=0..493 register=R1_ONTOLOGY -/
  remotePreparationInAbrahamCall : Prop
  immediatePreparationInIsraelElection : Prop
  israelSignOfAllNationsGathering : Prop
  prophetsDenounceInfidelityAndAnnounceNewCovenant : Prop
  christInstitutedNewEternalCovenant : Prop
  -- IV. Christ's Institution, Pentecostal Mission, & Pilgrim Consummation (`CCC 763..769`)
  /-- @provenance ccc_id=763 span=0..440 register=R1_ONTOLOGY -/
  sonAccomplishesFathersPlanByPreachingReign : Prop
  churchIsReignOfChristAlreadyInMystery : Prop
  /-- @provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY -/
  kingdomShinesInWordWorksAndPresence : Prop
  littleFlockGivenNewActingWayAndPrayer : Prop
  /-- @provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY -/
  twelveRepresentIsraelAndFoundationStones : Prop
  twelveShareMissionPowerAndLot : Prop
  /-- @provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY -/
  bornFromCrossSelfGivingAndPiercedSide : Prop
  bloodAndWaterAndNewEveSideTypology : Prop
  /-- @provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY -/
  pentecostSpiritSanctifiesAndDisplaysChurch : Prop
  intrinsicallyMissionaryConvocationToNations : Prop
  /-- @provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY -/
  spiritDirectsViaHierarchicAndCharismaticGifts : Prop
  seedAndBeginningOfKingdomOnEarth : Prop
  faithfulObservanceOfCharityHumilitySelfDenial : Prop
  /-- @provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY -/
  perfectedInHeavenAtGloriousReturnAfterGreatTrials : Prop
  pilgrimExileAmidstPersecutionsAndConsolations : Prop
  allJustFromAbelToLastElectGathered : Prop
  -- V. Mystery & Universal Sacrament of Salvation (`CCC 770..776`)
  /-- @provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY -/
  inHistoryYetTranscendsHistorySeenByFaith : Prop
  /-- @provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY -/
  fourfoldSubordinationHumanVisibleActionPresent : Prop
  humilitySublimityDoxologyPraise : Prop
  /-- @provenance ccc_id=772 span=0..380 register=R1_ONTOLOGY -/
  fulfillsChristMysteryAndNuptialUnion : Prop
  /-- @provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY -/
  loveNeverEndsGovernsSacramentalMeans : Prop
  structureOrderedToHolinessMarianPrecedesPetrine : Prop
  /-- @provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY -/
  mysteriumAndSacramentumRootedInChrist : Prop
  churchAnalogicallyCalledSacramentContainingGrace : Prop
  /-- @provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY -/
  signAndInstrumentOfDivineUnionAndHumanUnity : Prop
  /-- @provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY -/
  universalSacramentManifestingGodsLovePlan : Prop
  humanRaceDestinedAsOnePeopleBodyAndTemple : Prop
  -- VI. Unassumed Bridge Targets (`IP-1480 .. IP-1483`)
  /-- @provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY -/
  wordConvokesPeopleAndNourishedByChristsBody : Prop
  /-- @provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY -/
  resurrectionFulfillmentAndRev14_4Assembly : Prop
  /-- @provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY -/
  fullEschatologicalCanonProp : Prop
  /-- @provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY -/
  fullEcclesialCanonProp : Prop

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
Canonical Body doctrine for `P1_24_ChurchInGodsPlan` (`CCC 748..776`),
keeping `IP-1480 .. IP-1483` bridge targets strictly unassumed outside the Body.
-/
structure CanonicalChurchInGodsPlanBody (M : CanonicalChurchInGodsPlanModel) : Prop where
  nodesMatchStructure : M.clusterNodes = adjChurchPlanNodes
  /--
  @provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
  @provenance ccc_id=749 span=0..364 register=R1_ONTOLOGY
  @provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
  -/
  article9CredalFrame748_750 :
    M.christology.isCanonical = true ∧
    M.christology.divineSpec.consubstantialWithFather = true ∧
    M.christology.actsAttributedToSonPerson = true ∧
    M.christology.trinity.holySpirit ≠ M.christology.trinity.father ∧
    M.christology.trinity.holySpirit ≠ M.christology.trinity.son ∧
    M.councilGatheredInHolySpirit ∧
    M.lightOfChristShinesVisiblyFromChurch ∧
    M.ecclesiologyDependsWhollyOnChristology ∧
    M.moonReflectsSunAnalogy ∧
    M.ecclesiologyDependsWhollyOnPneumatology ∧
    M.spiritSourceAndGiverOfHoliness ∧
    M.churchPlaceWhereSpiritFlourishes ∧
    M.spiritHolinessGift.gratuitouslyGiven = true ∧
    M.spiritHolinessGift.indwellingTrinity = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.ecclesial.marks.allFourHold = true ∧
    M.fourMarksInseparableFromTriuneFaith ∧
    M.analogical.isCreator M.creatorTriuneEntity ∧
    M.analogical.isCreature M.churchCreatedEntity ∧
    M.analogical.isCreature M.memberCreatureEntity ∧
    M.analogical.analogicallyGood M.creatorTriuneEntity ∧
    M.churchCreatedEntity ≠ M.memberCreatureEntity ∧
    M.avoidsConfusingCreatorWithWork ∧
    M.attributesAllEcclesialGiftsToDivineGoodness
  /--
  @provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
  @provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
  -/
  etymologyAndModes751_752 :
    M.ekklesiaMeansConvocation ∧
    M.ekklesiaSinaiAssemblyHeir ∧
    M.callsTogetherPeopleFromEarthsEnds ∧
    M.kyriakeMeansBelongingToLord ∧
    (∀ m : ChurchMeaningMode, M.meaningModeActive m) ∧
    M.liturgicalEucharistCfg.sacrament = .eucharist ∧
    M.liturgicalEucharistCfg.isValid = true ∧
    M.liturgicalEucharistCfg.isLicit = true ∧
    M.liturgicalEucharistCfg.isFruitful = true ∧
    M.drawsLifeFromWordAndChristBody ∧
    M.soHerselfBecomesChristsBody
  /--
  @provenance ccc_id=753 span=0..540 register=R4_PASTORAL
  @provenance ccc_id=754 span=0..361 register=R4_PASTORAL
  @provenance ccc_id=755 span=0..486 register=R4_PASTORAL
  @provenance ccc_id=756 span=0..858 register=R4_PASTORAL
  @provenance ccc_id=757 span=0..355 register=R4_PASTORAL
  @provenance ccc_id=758 span=0..149 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact753_758 :
    M.imageryAnchors.length = 6 ∧
    M.imageryAnchors.map (fun ia => ia.anchor.node.cccId) = adjExpectedChurchPlanR4Ids ∧
    (M.imageryAnchors.map (fun ia => ia.anchor.node.cccId)).Nodup ∧
    M.imageryAnchors.all (fun ia =>
      decide (ia.anchor.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid ia.anchor.node &&
      ia.anchor.span.fitsNode ia.anchor.node &&
      !ia.anchor.node.isInBrief &&
      (ia.anchor.node.summarizedByInBriefIds == inBriefBlock_25.inBriefIds) &&
      (ia.anchor.node.marginCrossRefs == ia.crossRefs)) = true ∧
    M.otPeopleImagesCenteredOnChristAsHeadOfBody ∧
    M.sheepfoldSoleGatewayGoodShepherd ∧
    M.cultivatedOliveTreeReconciliationAndTrueVine ∧
    M.buildingCornerstoneTempleAndNewJerusalem ∧
    M.heavenlyMotherAndSpotlessSpouseNourished ∧
    M.trinitarianOriginAndHistoricalMeditation
  /--
  @provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
  @provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
  @provenance ccc_id=761 span=0..398 register=R1_ONTOLOGY
  @provenance ccc_id=762 span=0..493 register=R1_ONTOLOGY
  -/
  eternalPlanAndCovenant759_762 :
    M.creationGoodness.isCanonical = true ∧
    M.divineLifeShare.isActive = true ∧
    M.divineLifeShare.adoptedFilialStatus = true ∧
    M.callsAllInSonIntoHolyChurch ∧
    (∀ s : EcclesialHistoryStage, M.stageRealized s) ∧
    M.worldCreatedForSakeOfChurch ∧
    M.churchIsGoalOfAllThings ∧
    M.angelsFallAndHumanSinPermittedForLoveAndPower ∧
    M.godWillCreationWorldAndIntentionSalvationChurch ∧
    M.privatio.isCreatedSubstance M.intactHost ∧
    M.privatio.possessesDuePerfection M.intactHost ∧
    M.privatio.isCreatedSubstance M.fallenAngelHost ∧
    M.privatio.isFreeCreature M.fallenAngelHost ∧
    M.privatio.defectedFreedom M.fallenAngelHost ∧
    M.privatio.isCreatedSubstance M.fallenHumanHost ∧
    M.privatio.isFreeCreature M.fallenHumanHost ∧
    M.privatio.defectedFreedom M.fallenHumanHost ∧
    M.privatio.godIsAuthorOfMoralEvil = false ∧
    M.privatio.providenceDrawsGoodFromEvil = true ∧
    M.gatheringCountersSinProvokedChaos ∧
    M.hiddenReunificationAcrossAllNations ∧
    M.righteousFearingGodAcceptableInEveryNation ∧
    M.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
    M.remotePreparationInAbrahamCall ∧
    M.immediatePreparationInIsraelElection ∧
    M.israelSignOfAllNationsGathering ∧
    M.prophetsDenounceInfidelityAndAnnounceNewCovenant ∧
    M.christInstitutedNewEternalCovenant
  /--
  @provenance ccc_id=763 span=0..440 register=R1_ONTOLOGY
  @provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
  @provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
  @provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
  @provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
  -/
  institutionAndPilgrimage763_769 :
    M.sonAccomplishesFathersPlanByPreachingReign ∧
    M.churchIsReignOfChristAlreadyInMystery ∧
    M.kingdomShinesInWordWorksAndPresence ∧
    M.littleFlockGivenNewActingWayAndPrayer ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.twelveRepresentIsraelAndFoundationStones ∧
    M.twelveShareMissionPowerAndLot ∧
    M.bornFromCrossSelfGivingAndPiercedSide ∧
    M.bloodAndWaterAndNewEveSideTypology ∧
    M.crossEucharistCfg.sacrament = .eucharist ∧
    M.crossEucharistCfg.isValid = true ∧
    M.crossEucharistCfg.isLicit = true ∧
    M.crossEucharistCfg.isFruitful = true ∧
    M.pentecostSpiritSanctifiesAndDisplaysChurch ∧
    M.intrinsicallyMissionaryConvocationToNations ∧
    M.spiritDirectsViaHierarchicAndCharismaticGifts ∧
    M.seedAndBeginningOfKingdomOnEarth ∧
    M.faithfulObservanceOfCharityHumilitySelfDenial ∧
    M.preceptCooperation.isAuthenticMerit = true ∧
    M.evangelicalCharityAct.isDeliberate = true ∧
    M.evangelicalCharityAct.isIntegralGood = true ∧
    M.evangelicalCharityAct.evaluateObjective = .morallyGood ∧
    M.selfishRejectionAct.isDeliberate = true ∧
    M.selfishRejectionAct.object.isIntrinsicallyDisordered = true ∧
    M.perfectedInHeavenAtGloriousReturnAfterGreatTrials ∧
    M.pilgrimExileAmidstPersecutionsAndConsolations ∧
    M.allJustFromAbelToLastElectGathered ∧
    M.eschatology.generalTiming = .generalFinalAtParousia ∧
    M.eschatology.newHeavensAndNewEarth = true
  /--
  @provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY
  @provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
  @provenance ccc_id=773 span=0..586 register=R1_ONTOLOGY
  @provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
  @provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY
  @provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
  -/
  mysteryAndSacrament770_776 :
    M.inHistoryYetTranscendsHistorySeenByFaith ∧
    (∀ p : EcclesialPolarityPair, M.polarityPresent p) ∧
    M.fourfoldSubordinationHumanVisibleActionPresent ∧
    M.humilitySublimityDoxologyPraise ∧
    adjNode771.secondaryRegisters = [.R4_PASTORAL] ∧
    M.fulfillsChristMysteryAndNuptialUnion ∧
    M.loveNeverEndsGovernsSacramentalMeans ∧
    M.structureOrderedToHolinessMarianPrecedesPetrine ∧
    adjNode773.secondaryRegisters = [.R4_PASTORAL] ∧
    M.mysteriumAndSacramentumRootedInChrist ∧
    M.churchAnalogicallyCalledSacramentContainingGrace ∧
    M.churchSacramentBridge.creator = M.creatorProfile ∧
    M.churchSacramentBridge.creature = M.churchCreatureProfile ∧
    M.churchSacramentBridge.divineAttributionValid = true ∧
    (∀ k : SacramentKind,
      (M.sevenSacramentsGraceChannel k).sacrament = k ∧
      (M.sevenSacramentsGraceChannel k).isValid = true ∧
      (M.sevenSacramentsGraceChannel k).isLicit = true ∧
      (M.sevenSacramentsGraceChannel k).isFruitful = true) ∧
    M.signAndInstrumentOfDivineUnionAndHumanUnity ∧
    M.universalSacramentManifestingGodsLovePlan ∧
    M.humanRaceDestinedAsOnePeopleBodyAndTemple

/-! ### Locked *In Brief* Target Predicates (`CCC 777..780`) -/

/-- @provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY -/
def InBrief777 (M : CanonicalChurchInGodsPlanModel) : Prop :=
  M.ekklesiaMeansConvocation ∧
  M.callsTogetherPeopleFromEarthsEnds ∧
  M.liturgicalEucharistCfg.sacrament = .eucharist ∧
  M.liturgicalEucharistCfg.isValid = true ∧
  M.drawsLifeFromWordAndChristBody ∧
  M.soHerselfBecomesChristsBody ∧
  M.wordConvokesPeopleAndNourishedByChristsBody

/-- @provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY -/
def InBrief778 (M : CanonicalChurchInGodsPlanModel) : Prop :=
  M.churchIsGoalOfAllThings ∧
  M.universalSacramentManifestingGodsLovePlan ∧
  (∀ s : EcclesialHistoryStage, M.stageRealized s) ∧
  M.kingdomShinesInWordWorksAndPresence ∧
  M.bornFromCrossSelfGivingAndPiercedSide ∧
  M.pentecostSpiritSanctifiesAndDisplaysChurch ∧
  M.allJustFromAbelToLastElectGathered ∧
  M.resurrectionFulfillmentAndRev14_4Assembly

/-- @provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY -/
def InBrief779 (M : CanonicalChurchInGodsPlanModel) : Prop :=
  M.inHistoryYetTranscendsHistorySeenByFaith ∧
  (∀ p : EcclesialPolarityPair, M.polarityPresent p) ∧
  M.ecclesial.marks.isOne = true ∧
  M.christology.isCanonical = true ∧
  M.fourfoldSubordinationHumanVisibleActionPresent

/-- @provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY -/
def InBrief780 (M : CanonicalChurchInGodsPlanModel) : Prop :=
  M.inHistoryYetTranscendsHistorySeenByFaith ∧
  M.seedAndBeginningOfKingdomOnEarth ∧
  M.mysteriumAndSacramentumRootedInChrist ∧
  M.churchAnalogicallyCalledSacramentContainingGrace ∧
  M.signAndInstrumentOfDivineUnionAndHumanUnity ∧
  M.universalSacramentManifestingGodsLovePlan ∧
  (M.sevenSacramentsGraceChannel .eucharist).isValid = true

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_25` / `B25`: `CCC 777..780`).
-/
structure ChurchInGodsPlanInBriefPredicates (M : CanonicalChurchInGodsPlanModel) : Prop where
  ib777 : InBrief777 M
  ib778 : InBrief778 M
  ib779 : InBrief779 M
  ib780 : InBrief780 M

/-! ## Section 3: Strengthened Coherence Theorems -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Credal, Christological, analogical (`750, 774`), and ecclesial coherence:
proves Creator/Church/Member separation, blocks univocal finitude transfer,
validates `churchSacramentBridge`, verifies Chalcedonian duality, and enforces
*subsistit in* without conflating `748..776` with downstream `CCC 811..870`.
-/
theorem adjudicated_churchPlan_credal_analogical_and_marks_coherence
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) :
    (M.creatorTriuneEntity ≠ M.churchCreatedEntity ∧
     M.churchCreatedEntity ≠ M.memberCreatureEntity ∧
     ¬ (∀ x : M.analogical.Entity,
        M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
     M.churchSacramentBridge.predicate.isProperlyPurified = true ∧
     M.creatorProfile.isInfinite = true) ∧
    (M.christology.divineNature ≠ M.christology.humanNature ∧
     M.christology.trinity.father ≠ M.christology.trinity.son ∧
     M.christology.trinity.son ≠ M.christology.trinity.holySpirit) ∧
    (M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     M.ecclesial.marks.isOne = true ∧
     M.ecclesial.marks.isHoly = true ∧
     M.ecclesial.marks.isCatholic = true ∧
     M.ecclesial.marks.isApostolic = true ∧
     M.ecclesial.foundation.builtOnTwelveApostles = true ∧
     M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
     ¬ (∀ c : M.ecclesial.Community,
        M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c)) := by
  have hfr := hBody.article9CredalFrame748_750
  have hmys := hBody.mysteryAndSacrament770_776
  have hinst := hBody.institutionAndPilgrimage763_769
  rcases hfr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmarks, _, hcr, hch, hmem, hgood, hneCM, _⟩
  rcases hmys with ⟨_, _, _, _, _, _, _, _, _, _, _, hbrC, hbrCr, hbrVal, _⟩
  have hpur := M.churchSacramentBridge.purifiedFromFinitude hbrVal
  have hcrEq : M.creatorProfile.isInfinite = true := by rw [← hbrC]; exact hpur.2.1
  have hhyp := hypostaticUnion_distinct_natures_one_person M.christology
  have htr := M.christology.trinity.threeDistinctHypostases
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  simp only [FourEcclesialMarks.allFourHold, Bool.and_eq_true] at hmarks
  refine ⟨⟨analogical_separates_creator_and_creature M.analogical hcr hch, hneCM,
           analogical_blocks_univocal_leak M.analogical hcr hgood, hpur.1, hcrEq⟩,
          ⟨hhyp.1, htr.1, htr.2.1⟩,
          ⟨hsub.2.2.2, hmarks.1.1.1, hmarks.1.1.2, hmarks.1.2, hmarks.2,
           hinst.2.2.2.2.1, hinst.2.2.2.2.2.1, hrel.1⟩⟩

/--
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Creation goodness, angelic and human `PrivatioBoni` distinctness, *ex opere operato*
invariance across all seven sacraments, deontic anti-proportionalism (`768`),
and grace-freedom cooperation coherence.
-/
theorem adjudicated_churchPlan_creation_privatio_sacramental_deontic
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) (g : Bool) :
    (M.creationGoodness.primaryCause.exNihilo = true ∧
     M.creationGoodness.everyCreatedNatureGood = true ∧
     M.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     M.privatio.godIsAuthorOfMoralEvil = false ∧
     M.intactHost ≠ M.fallenAngelHost ∧
     M.intactHost ≠ M.fallenHumanHost) ∧
    (({ M.liturgicalEucharistCfg with minister := { M.liturgicalEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.crossEucharistCfg with minister := { M.crossEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ∀ k : SacramentKind,
       ({ M.sevenSacramentsGraceChannel k with
          minister := { (M.sevenSacramentsGraceChannel k).minister with isInStateOfGrace := g } }).isValid = true) ∧
    (M.evangelicalCharityAct.evaluateObjective = .morallyGood ∧
     M.selfishRejectionAct.evaluateObjective = .morallyEvil ∧
     M.selfishRejectionAct.isIntegralGood = false ∧
     M.preceptCooperation.grace.gratuitouslyGiven = true ∧
     M.preceptCooperation.freedom.freeConsent = true) := by
  have hpl := hBody.eternalPlanAndCovenant759_762
  have hcg := creationGoodness_exNihilo_and_good M.creationGoodness hpl.1
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, hintact, hA1, hA2, hA3, hH1, hH2, hH3, _⟩
  have hman := privatioBoni_blocks_manichaean_dualism M.privatio
  have hdefA := free_defection_preserves_created_goodness M.privatio hA1 hA2 hA3
  have hdefH := free_defection_preserves_created_goodness M.privatio hH1 hH2 hH3
  have hneA := privatioBoni_intact_vs_deprived_distinct M.privatio hintact hdefA.2.1
  have hneH := privatioBoni_intact_vs_deprived_distinct M.privatio hintact hdefH.2.1
  have het := hBody.etymologyAndModes751_752
  have hinst := hBody.institutionAndPilgrimage763_769
  have hmys := hBody.mysteryAndSacrament770_776
  have hv1 := valid_independent_of_minister_holiness M.liturgicalEucharistCfg g
  rw [het.2.2.2.2.2.2.1] at hv1
  have hv2 := valid_independent_of_minister_holiness M.crossEucharistCfg g
  rw [hinst.2.2.2.2.2.2.2.2.2.2.2.2.1] at hv2
  have hvAll : ∀ k : SacramentKind,
      ({ M.sevenSacramentsGraceChannel k with
         minister := { (M.sevenSacramentsGraceChannel k).minister with isInStateOfGrace := g } }).isValid = true := by
    intro k
    have hk := hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
    have hvk := valid_independent_of_minister_holiness (M.sevenSacramentsGraceChannel k) g
    rw [hk.2.1] at hvk
    exact hvk
  rcases hinst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcoop, _, _, hgoodEv, hbadDel, hbadDis, _⟩
  have hbadEv := intrinsic_evil_object_never_good M.selfishRejectionAct hbadDel hbadDis
  have hbadRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.selfishRejectionAct hbadDis
  have hmer := authentic_merit_requires_grace_and_freedom M.preceptCooperation hcoop
  exact ⟨⟨hcg.1, hcg.2.1, hman.1, hman.2.2.2, hneA, hneH⟩,
    ⟨hv1, hv2, hvAll⟩, ⟨hgoodEv, hbadEv, hbadRed.1, hmer.1, hmer.2⟩⟩

/-! ## Section 4: Direct Entailments (`779, 780`), Direct Cores (`777, 778`), & Audited Bridges (`IP-1480 .. IP-1483`) -/

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 777` from `751..752`.
-/
theorem body_directly_entails_inBrief777_core
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) :
    M.ekklesiaMeansConvocation ∧
    M.callsTogetherPeopleFromEarthsEnds ∧
    M.liturgicalEucharistCfg.sacrament = .eucharist ∧
    M.liturgicalEucharistCfg.isValid = true ∧
    M.drawsLifeFromWordAndChristBody ∧
    M.soHerselfBecomesChristsBody :=
  have het := hBody.etymologyAndModes751_752
  ⟨het.1, het.2.2.1, het.2.2.2.2.2.1, het.2.2.2.2.2.2.1, het.2.2.2.2.2.2.2.2.2.1,
   het.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
Entailment of `InBrief777` isolating `IP-1480` (`IP1480_WordConvocationAndEucharisticNourishmentBridge`).
-/
theorem body_entails_inBrief777
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hip1480 : IP1480_WordConvocationAndEucharisticNourishmentBridge M.liturgicalEucharistCfg
      (M.ekklesiaMeansConvocation ∧ M.callsTogetherPeopleFromEarthsEnds)
      (M.drawsLifeFromWordAndChristBody ∧ M.soHerselfBecomesChristsBody)
      M.wordConvokesPeopleAndNourishedByChristsBody) :
    InBrief777 M :=
  have hc := body_directly_entails_inBrief777_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1480.convocationAndEucharistToWordInstrument
     hc.2.2.1 hc.2.2.2.1 ⟨hc.1, hc.2.1⟩ ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=764 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=767 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 778` from `759, 760, 764, 766, 767, 769, 776`.
-/
theorem body_directly_entails_inBrief778_core
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) :
    M.churchIsGoalOfAllThings ∧
    M.universalSacramentManifestingGodsLovePlan ∧
    (∀ s : EcclesialHistoryStage, M.stageRealized s) ∧
    M.kingdomShinesInWordWorksAndPresence ∧
    M.bornFromCrossSelfGivingAndPiercedSide ∧
    M.pentecostSpiritSanctifiesAndDisplaysChurch ∧
    M.allJustFromAbelToLastElectGathered :=
  have hpl := hBody.eternalPlanAndCovenant759_762
  have hinst := hBody.institutionAndPilgrimage763_769
  have hmys := hBody.mysteryAndSacrament770_776
  ⟨hpl.2.2.2.2.2.2.1,
   hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hpl.2.2.2.2.1,
   hinst.2.2.1,
   hinst.2.2.2.2.2.2.2.2.2.1,
   hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Entailment of `InBrief778` isolating `IP-1481` (`IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge`).
-/
theorem body_entails_inBrief778
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hip1481 : IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge M.eschatology
      M.bornFromCrossSelfGivingAndPiercedSide
      (M.pentecostSpiritSanctifiesAndDisplaysChurch ∧ M.allJustFromAbelToLastElectGathered)
      M.resurrectionFulfillmentAndRev14_4Assembly) :
    InBrief778 M :=
  have hc := body_directly_entails_inBrief778_core M hBody
  have hesch := hBody.institutionAndPilgrimage763_769.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
   hip1481.crossAndJustToResurrectionAndRev14_4
     hesch.1 hesch.2 hc.2.2.2.2.1 ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=770 span=0..217 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief779` from `750, 770, 771`.
-/
theorem body_directly_entails_inBrief779
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) :
    InBrief779 M :=
  have hfr := hBody.article9CredalFrame748_750
  have hmys := hBody.mysteryAndSacrament770_776
  have hone : M.ecclesial.marks.isOne = true := by
    have hm := hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [FourEcclesialMarks.allFourHold, Bool.and_eq_true] at hm
    exact hm.1.1.1
  ⟨hmys.1, hmys.2.1, hone, hfr.1, hmys.2.2.1⟩

/--
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=775 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief780` from `768, 770, 774..776`.
-/
theorem body_directly_entails_inBrief780
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M) :
    InBrief780 M :=
  have hinst := hBody.institutionAndPilgrimage763_769
  have hmys := hBody.mysteryAndSacrament770_776
  ⟨hmys.1,
   hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hmys.2.2.2.2.2.2.2.2.2.1,
   hmys.2.2.2.2.2.2.2.2.2.2.1,
   hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   (hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .eucharist).2.1⟩

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `ChurchInGodsPlanInBriefPredicates M`
(`B25`: `CCC 777..780`) with zero bridges for `779, 780` and explicit `IP-1480, IP-1481`.
-/
theorem body_entails_churchInGodsPlan_inBrief
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hip1480 : IP1480_WordConvocationAndEucharisticNourishmentBridge M.liturgicalEucharistCfg
      (M.ekklesiaMeansConvocation ∧ M.callsTogetherPeopleFromEarthsEnds)
      (M.drawsLifeFromWordAndChristBody ∧ M.soHerselfBecomesChristsBody)
      M.wordConvokesPeopleAndNourishedByChristsBody)
    (hip1481 : IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge M.eschatology
      M.bornFromCrossSelfGivingAndPiercedSide
      (M.pentecostSpiritSanctifiesAndDisplaysChurch ∧ M.allJustFromAbelToLastElectGathered)
      M.resurrectionFulfillmentAndRev14_4Assembly) :
    ChurchInGodsPlanInBriefPredicates M :=
  { ib777 := body_entails_inBrief777 M hBody hip1480
    ib778 := body_entails_inBrief778 M hBody hip1481
    ib779 := body_directly_entails_inBrief779 M hBody
    ib780 := body_directly_entails_inBrief780 M hBody }

/--
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
Downstream cross-cluster bridge derivation surfacing `IP-1482` (`CCC 1021..1060`)
and `IP-1483` (`CCC 811..870`) without conflating them into `748..776`.
-/
theorem body_entails_downstream_ecclesial_and_eschatological_canon
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hip1482 : IP1482_PilgrimChurchToFullEschatologicalCanonBridge M.eschatology
      M.perfectedInHeavenAtGloriousReturnAfterGreatTrials
      M.fullEschatologicalCanonProp)
    (hip1483 : IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge M.ecclesial
      M.fourMarksInseparableFromTriuneFaith
      (M.twelveRepresentIsraelAndFoundationStones ∧
       M.righteousFearingGodAcceptableInEveryNation)
      M.fullEcclesialCanonProp) :
    M.fullEschatologicalCanonProp ∧ M.fullEcclesialCanonProp := by
  have hfr := hBody.article9CredalFrame748_750
  have hpl := hBody.eternalPlanAndCovenant759_762
  have hinst := hBody.institutionAndPilgrimage763_769
  have hesch := hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hip1482.pilgrimConsummationToFullEschatologicalCanon
      hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hesch.1 hesch.2,
    hip1483.marksAndPeterToFullEcclesialCanon
      hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨hinst.2.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hinst.2.2.2.2.2.1
      hinst.2.2.2.2.1⟩

/-! ## Section 5: Correspondence with Audited Track A (`BlindA ↔ Canonical`) -/

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
Project `(M, hBody)` together with downstream `ecclesial.isCanonical` (`IP-1483`)
and `eschatology.isCanonical` (`IP-1482`) into `BlindA.Pillar1.ChurchInGodsPlan.ChurchInGodsPlanBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hEcclCan : M.ecclesial.isCanonical = true)
    (hEschCan : M.eschatology.isCanonical = true) :
    ChurchInGodsPlanBodyDoctrine :=
  let hfr := hBody.article9CredalFrame748_750
  let het := hBody.etymologyAndModes751_752
  let hpl := hBody.eternalPlanAndCovenant759_762
  let hinst := hBody.institutionAndPilgrimage763_769
  let hmys := hBody.mysteryAndSacrament770_776
  { credalFrame :=
      { christology := M.christology
        analogical := M.analogical
        ecclesial := M.ecclesial
        creatorTriuneEntity := M.creatorTriuneEntity
        churchCreatedEntity := M.churchCreatedEntity
        memberCreatureEntity := M.memberCreatureEntity
        christIsSoleLightReflectedByChurch := ⟨hfr.1, hfr.2.1, hfr.2.2.1⟩
        ecclesiologyDependsWhollyOnChristology := true
        moonReflectsSunAnalogy := true
        spiritIsSourceAndGiverOfEcclesialHoliness :=
          ⟨hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ecclesiologyDependsWhollyOnPneumatology := true
        fourMarksInseparableFromTriuneFaith :=
          ⟨hEcclCan, hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        credoEcclesiamDistinctFromCredoInDeum :=
          ⟨hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        avoidsConfusingCreatorWithWork := true
        attributesAllEcclesialGiftsToDivineGoodness := true }
    etymology :=
      { ecclesial := M.ecclesial
        liturgicalEucharistCfg := M.liturgicalEucharistCfg
        meaningModeActive := M.meaningModeActive
        ekklesiaMeansConvocationAndSinaiHeir := true
        kyriakeMeansBelongingToLord := true
        callsTogetherPeopleFromEarthsEnds := true
        allThreeMeaningModesInseparable := het.2.2.2.2.1
        drawsLifeFromWordAndEucharisticBody :=
          ⟨het.2.2.2.2.2.1, het.2.2.2.2.2.2.1, het.2.2.2.2.2.2.2.1, het.2.2.2.2.2.2.2.2.1⟩
        otPeopleImagesCenteredOnChristAsHeadOfBody := true }
    eternalPlan :=
      { divineLifeShare := M.divineLifeShare
        privatio := M.privatio
        intactHost := M.intactHost
        fallenCreatureHost := M.fallenHumanHost
        stageRealized := M.stageRealized
        eternalFatherGratuitousWisdomPlan := ⟨hpl.2.1, hpl.2.2.1⟩
        callsAllInSonIntoHolyChurch := true
        allFiveHistoricalStagesHold := hpl.2.2.2.2.1
        worldCreatedForSakeOfChurch := true
        churchIsGoalOfAllThings := true
        sinPermittedOnlyToDisplayLoveAndPower :=
          ⟨hpl.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        gatheringCountersSinProvokedChaos := true
        hiddenReunificationAcrossAllNations := true
        remotePreparationInAbrahamCall := true
        immediatePreparationInIsraelElection := true
        prophetsDenounceInfidelityAndAnnounceNewCovenant := true }
    institution :=
      { ecclesial := M.ecclesial
        crossEucharistCfg := M.crossEucharistCfg
        evangelicalCharityAct := M.evangelicalCharityAct
        selfishRejectionAct := M.selfishRejectionAct
        eschatology := M.eschatology
        sonAccomplishesFathersPlanByPreachingReign := true
        churchIsReignOfChristAlreadyInMystery := true
        kingdomShinesInWordWorksAndPresence := true
        littleFlockGivenNewActingWayAndPrayer := true
        permanentStructureTwelveAndPeterHead :=
          ⟨hinst.2.2.2.2.1, hinst.2.2.2.2.2.1, hinst.2.2.2.2.2.2.1⟩
        twelveShareMissionPowerAndLot := true
        bornFromCrossSelfGivingAndPiercedSide := true
        anticipatedInEucharistInstitution :=
          ⟨hinst.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        pentecostSpiritSanctifiesAndDisplaysChurch := true
        intrinsicallyMissionaryConvocationToNations := true
        spiritDirectsViaHierarchicAndCharismaticGifts := true
        seedAndBeginningOfKingdomOnEarth := true
        charityHumilityPreceptsEvaluatedGood :=
          ⟨hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        perfectedOnlyInHeavenAfterPilgrimTrials :=
          ⟨hEschCan,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        allJustFromAbelToLastElectGathered := true }
    mysterySacrament :=
      { ecclesial := M.ecclesial
        christology := M.christology
        polarityPresent := M.polarityPresent
        sevenSacramentsGraceChannel := M.sevenSacramentsGraceChannel
        inHistoryYetTranscendsHistorySeenByFaith := true
        allThreePolarityPairsHold := hmys.2.1
        oneComplexRealityHumanSubordinatedToDivine := ⟨hfr.1, hEcclCan⟩
        fulfillsChristMysteryAndNuptialUnion := true
        structureOrderedToHolinessMarianPrecedesPetrine := true
        mysteriumAndSacramentumRootedInChrist := true
        allSevenSacramentsValidAndFruitfulChannels := fun k =>
          ⟨(hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).1,
           (hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2.1,
           (hmys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2.2.2⟩
        churchAnalogicallyCalledSacramentContainingGrace := true
        signAndInstrumentOfDivineUnionAndHumanUnity := true
        universalSacramentManifestingGodsLovePlan := true
        humanRaceDestinedAsOnePeopleBodyAndTemple := true }
    wordAsConvokingAgentAndEucharisticNourishment :=
      M.wordConvokesPeopleAndNourishedByChristsBody
    resurrectionFulfillmentAndRev14_4Assembly :=
      M.resurrectionFulfillmentAndRev14_4Assembly
    frameAndEtymologyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    planFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    institutionFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mysteryFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

/-- Lift Track A's `ChurchInGodsPlanBodyDoctrine` into `CanonicalChurchInGodsPlanModel`. -/
def blindAToCanonical
    (B : ChurchInGodsPlanBodyDoctrine)
    (churchSacramentBridge : AnalogicalBridge)
    (creationGoodness : CreationGoodness)
    (spiritHolinessGift : GraceGift)
    (fallenAngelHost : B.eternalPlan.privatio.Being)
    (preceptCooperation : GraceFreeWillCooperation)
    (imageryAnchors : List EcclesialImageryPastoralAnchor) :
    CanonicalChurchInGodsPlanModel where
  christology := B.credalFrame.christology
  analogical := B.credalFrame.analogical
  creatorProfile := B.credalFrame.christology.divineSpec.creator
  churchCreatureProfile := churchSacramentBridge.creature
  creatorTriuneEntity := B.credalFrame.creatorTriuneEntity
  churchCreatedEntity := B.credalFrame.churchCreatedEntity
  memberCreatureEntity := B.credalFrame.memberCreatureEntity
  churchSacramentBridge := churchSacramentBridge
  creationGoodness := creationGoodness
  ecclesial := B.credalFrame.ecclesial
  eschatology := B.institution.eschatology
  spiritHolinessGift := spiritHolinessGift
  divineLifeShare := B.eternalPlan.divineLifeShare
  privatio := B.eternalPlan.privatio
  intactHost := B.eternalPlan.intactHost
  fallenAngelHost := fallenAngelHost
  fallenHumanHost := B.eternalPlan.fallenCreatureHost
  liturgicalEucharistCfg := B.etymology.liturgicalEucharistCfg
  crossEucharistCfg := B.institution.crossEucharistCfg
  sevenSacramentsGraceChannel := B.mysterySacrament.sevenSacramentsGraceChannel
  preceptCooperation := preceptCooperation
  evangelicalCharityAct := B.institution.evangelicalCharityAct
  selfishRejectionAct := B.institution.selfishRejectionAct
  clusterNodes := adjChurchPlanNodes
  imageryAnchors := imageryAnchors
  meaningModeActive := B.etymology.meaningModeActive
  stageRealized := B.eternalPlan.stageRealized
  polarityPresent := B.mysterySacrament.polarityPresent
  councilGatheredInHolySpirit := B.credalFrame.christology.isCanonical = true
  lightOfChristShinesVisiblyFromChurch := B.credalFrame.ecclesiologyDependsWhollyOnChristology = true
  ecclesiologyDependsWhollyOnChristology := B.credalFrame.ecclesiologyDependsWhollyOnChristology = true
  moonReflectsSunAnalogy := B.credalFrame.moonReflectsSunAnalogy = true
  ecclesiologyDependsWhollyOnPneumatology := B.credalFrame.ecclesiologyDependsWhollyOnPneumatology = true
  spiritSourceAndGiverOfHoliness := B.credalFrame.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  churchPlaceWhereSpiritFlourishes := B.credalFrame.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  fourMarksInseparableFromTriuneFaith := B.credalFrame.ecclesial.marks.allFourHold = true
  avoidsConfusingCreatorWithWork := B.credalFrame.avoidsConfusingCreatorWithWork = true
  attributesAllEcclesialGiftsToDivineGoodness := B.credalFrame.attributesAllEcclesialGiftsToDivineGoodness = true
  ekklesiaMeansConvocation := B.etymology.ekklesiaMeansConvocationAndSinaiHeir = true
  ekklesiaSinaiAssemblyHeir := B.etymology.ekklesiaMeansConvocationAndSinaiHeir = true
  callsTogetherPeopleFromEarthsEnds := B.etymology.callsTogetherPeopleFromEarthsEnds = true
  kyriakeMeansBelongingToLord := B.etymology.kyriakeMeansBelongingToLord = true
  drawsLifeFromWordAndChristBody := B.etymology.liturgicalEucharistCfg.isFruitful = true
  soHerselfBecomesChristsBody := B.etymology.liturgicalEucharistCfg.isFruitful = true
  otPeopleImagesCenteredOnChristAsHeadOfBody := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  sheepfoldSoleGatewayGoodShepherd := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  cultivatedOliveTreeReconciliationAndTrueVine := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  buildingCornerstoneTempleAndNewJerusalem := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  heavenlyMotherAndSpotlessSpouseNourished := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  trinitarianOriginAndHistoricalMeditation := B.etymology.otPeopleImagesCenteredOnChristAsHeadOfBody = true
  callsAllInSonIntoHolyChurch := B.eternalPlan.callsAllInSonIntoHolyChurch = true
  worldCreatedForSakeOfChurch := B.eternalPlan.worldCreatedForSakeOfChurch = true
  churchIsGoalOfAllThings := B.eternalPlan.churchIsGoalOfAllThings = true
  angelsFallAndHumanSinPermittedForLoveAndPower := B.eternalPlan.privatio.providenceDrawsGoodFromEvil = true
  godWillCreationWorldAndIntentionSalvationChurch := B.eternalPlan.worldCreatedForSakeOfChurch = true
  gatheringCountersSinProvokedChaos := B.eternalPlan.gatheringCountersSinProvokedChaos = true
  hiddenReunificationAcrossAllNations := B.eternalPlan.hiddenReunificationAcrossAllNations = true
  righteousFearingGodAcceptableInEveryNation := B.credalFrame.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true
  remotePreparationInAbrahamCall := B.eternalPlan.remotePreparationInAbrahamCall = true
  immediatePreparationInIsraelElection := B.eternalPlan.immediatePreparationInIsraelElection = true
  israelSignOfAllNationsGathering := B.eternalPlan.immediatePreparationInIsraelElection = true
  prophetsDenounceInfidelityAndAnnounceNewCovenant := B.eternalPlan.prophetsDenounceInfidelityAndAnnounceNewCovenant = true
  christInstitutedNewEternalCovenant := B.eternalPlan.prophetsDenounceInfidelityAndAnnounceNewCovenant = true
  sonAccomplishesFathersPlanByPreachingReign := B.institution.sonAccomplishesFathersPlanByPreachingReign = true
  churchIsReignOfChristAlreadyInMystery := B.institution.churchIsReignOfChristAlreadyInMystery = true
  kingdomShinesInWordWorksAndPresence := B.institution.kingdomShinesInWordWorksAndPresence = true
  littleFlockGivenNewActingWayAndPrayer := B.institution.littleFlockGivenNewActingWayAndPrayer = true
  twelveRepresentIsraelAndFoundationStones := B.institution.ecclesial.foundation.builtOnTwelveApostles = true
  twelveShareMissionPowerAndLot := B.institution.twelveShareMissionPowerAndLot = true
  bornFromCrossSelfGivingAndPiercedSide := B.institution.bornFromCrossSelfGivingAndPiercedSide = true
  bloodAndWaterAndNewEveSideTypology := B.institution.bornFromCrossSelfGivingAndPiercedSide = true
  pentecostSpiritSanctifiesAndDisplaysChurch := B.institution.pentecostSpiritSanctifiesAndDisplaysChurch = true
  intrinsicallyMissionaryConvocationToNations := B.institution.intrinsicallyMissionaryConvocationToNations = true
  spiritDirectsViaHierarchicAndCharismaticGifts := B.institution.spiritDirectsViaHierarchicAndCharismaticGifts = true
  seedAndBeginningOfKingdomOnEarth := B.institution.seedAndBeginningOfKingdomOnEarth = true
  faithfulObservanceOfCharityHumilitySelfDenial := B.institution.evangelicalCharityAct.evaluateObjective = .morallyGood
  perfectedInHeavenAtGloriousReturnAfterGreatTrials := B.institution.eschatology.newHeavensAndNewEarth = true
  pilgrimExileAmidstPersecutionsAndConsolations := B.institution.eschatology.newHeavensAndNewEarth = true
  allJustFromAbelToLastElectGathered := B.institution.allJustFromAbelToLastElectGathered = true
  inHistoryYetTranscendsHistorySeenByFaith := B.mysterySacrament.inHistoryYetTranscendsHistorySeenByFaith = true
  fourfoldSubordinationHumanVisibleActionPresent := B.mysterySacrament.christology.isCanonical = true
  humilitySublimityDoxologyPraise := adjNode771.secondaryRegisters = [.R4_PASTORAL]
  fulfillsChristMysteryAndNuptialUnion := B.mysterySacrament.fulfillsChristMysteryAndNuptialUnion = true
  loveNeverEndsGovernsSacramentalMeans := B.mysterySacrament.structureOrderedToHolinessMarianPrecedesPetrine = true
  structureOrderedToHolinessMarianPrecedesPetrine := B.mysterySacrament.structureOrderedToHolinessMarianPrecedesPetrine = true
  mysteriumAndSacramentumRootedInChrist := B.mysterySacrament.mysteriumAndSacramentumRootedInChrist = true
  churchAnalogicallyCalledSacramentContainingGrace := B.mysterySacrament.churchAnalogicallyCalledSacramentContainingGrace = true
  signAndInstrumentOfDivineUnionAndHumanUnity := B.mysterySacrament.signAndInstrumentOfDivineUnionAndHumanUnity = true
  universalSacramentManifestingGodsLovePlan := B.mysterySacrament.universalSacramentManifestingGodsLovePlan = true
  humanRaceDestinedAsOnePeopleBodyAndTemple := B.mysterySacrament.humanRaceDestinedAsOnePeopleBodyAndTemple = true
  wordConvokesPeopleAndNourishedByChristsBody := B.wordAsConvokingAgentAndEucharisticNourishment
  resurrectionFulfillmentAndRev14_4Assembly := B.resurrectionFulfillmentAndRev14_4Assembly
  fullEschatologicalCanonProp := B.institution.eschatology.isCanonical = true
  fullEcclesialCanonProp := B.credalFrame.ecclesial.isCanonical = true

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Lifts `BlindA.ChurchInGodsPlanBodyDoctrine` paired with audit strengthenings
(`CreationGoodness`, `churchSacramentBridge`, `GraceFreeWillCooperation`,
`sevenSacraments` liceity, angelic `PrivatioBoni` host, and `6` `R4_PASTORAL`
anchors) into `CanonicalChurchInGodsPlanBody` and outputs `IP-1482` and `IP-1483`.
-/
theorem blindA_withAuditStrengthening_implies_canonicalBody_and_crossBridges
    (B : ChurchInGodsPlanBodyDoctrine)
    (churchSacramentBridge : AnalogicalBridge)
    (creationGoodness : CreationGoodness)
    (spiritHolinessGift : GraceGift)
    (fallenAngelHost : B.eternalPlan.privatio.Being)
    (preceptCooperation : GraceFreeWillCooperation)
    (imageryAnchors : List EcclesialImageryPastoralAnchor)
    (hAlign :
      B.etymology.ecclesial = B.credalFrame.ecclesial ∧
      B.institution.ecclesial = B.credalFrame.ecclesial ∧
      B.mysterySacrament.ecclesial = B.credalFrame.ecclesial ∧
      B.mysterySacrament.christology = B.credalFrame.christology)
    (hAudit :
      creationGoodness.isCanonical = true ∧
      spiritHolinessGift.gratuitouslyGiven = true ∧
      spiritHolinessGift.indwellingTrinity = true ∧
      B.credalFrame.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
      B.eternalPlan.privatio.isCreatedSubstance fallenAngelHost ∧
      B.eternalPlan.privatio.isFreeCreature fallenAngelHost ∧
      B.eternalPlan.privatio.defectedFreedom fallenAngelHost ∧
      preceptCooperation.isAuthenticMerit = true ∧
      churchSacramentBridge.creator = B.credalFrame.christology.divineSpec.creator ∧
      churchSacramentBridge.divineAttributionValid = true ∧
      (∀ k : SacramentKind, (B.mysterySacrament.sevenSacramentsGraceChannel k).isLicit = true))
    (hPastoral :
      imageryAnchors.length = 6 ∧
      imageryAnchors.map (fun ia => ia.anchor.node.cccId) = adjExpectedChurchPlanR4Ids ∧
      (imageryAnchors.map (fun ia => ia.anchor.node.cccId)).Nodup ∧
      imageryAnchors.all (fun ia =>
        decide (ia.anchor.node.primaryRegister = .R4_PASTORAL) &&
        nodeValid ia.anchor.node &&
        ia.anchor.span.fitsNode ia.anchor.node &&
        !ia.anchor.node.isInBrief &&
        (ia.anchor.node.summarizedByInBriefIds == inBriefBlock_25.inBriefIds) &&
        (ia.anchor.node.marginCrossRefs == ia.crossRefs)) = true) :
    let M := blindAToCanonical B churchSacramentBridge creationGoodness spiritHolinessGift
      fallenAngelHost preceptCooperation imageryAnchors
    CanonicalChurchInGodsPlanBody M ∧
    IP1482_PilgrimChurchToFullEschatologicalCanonBridge M.eschatology
      M.perfectedInHeavenAtGloriousReturnAfterGreatTrials
      M.fullEschatologicalCanonProp ∧
    IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge M.ecclesial
      M.fourMarksInseparableFromTriuneFaith
      (M.twelveRepresentIsraelAndFoundationStones ∧
       M.righteousFearingGodAcceptableInEveryNation)
      M.fullEcclesialCanonProp := by
  intro M
  have hfrF := B.frameAndEtymologyFlagsHold
  have hplF := B.planFlagsHold
  have hinF := B.institutionFlagsHold
  have hmyF := B.mysteryFlagsHold
  have hchr := B.credalFrame.christIsSoleLightReflectedByChurch
  have hspr := B.credalFrame.spiritIsSourceAndGiverOfEcclesialHoliness
  have hmk := B.credalFrame.fourMarksInseparableFromTriuneFaith
  have hcr := B.credalFrame.credoEcclesiamDistinctFromCredoInDeum
  have heu := B.etymology.drawsLifeFromWordAndEucharisticBody
  have hdl := B.eternalPlan.eternalFatherGratuitousWisdomPlan
  have hpr := B.eternalPlan.sinPermittedOnlyToDisplayLoveAndPower
  have htw := B.institution.permanentStructureTwelveAndPeterHead
  have hce := B.institution.anticipatedInEucharistInstitution
  have hde := B.institution.charityHumilityPreceptsEvaluatedGood
  have hes := B.institution.perfectedOnlyInHeavenAfterPilgrimTrials
  have h771R4 : adjNode771.secondaryRegisters = [.R4_PASTORAL] := rfl
  have h773R4 : adjNode773.secondaryRegisters = [.R4_PASTORAL] := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact
      { nodesMatchStructure := rfl
        article9CredalFrame748_750 :=
          ⟨hchr.1, hchr.2.1, hchr.2.2, hspr.1, hspr.2.1,
           hchr.1, hfrF.1, hfrF.1, hfrF.2.1, hfrF.2.2.1,
           hspr.2.2, hspr.2.2, hAudit.2.1, hAudit.2.2.1, hspr.2.2,
           hmk.2, hmk.2, hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2.1, hcr.2.2.2.2,
           hfrF.2.2.2.1, hfrF.2.2.2.2.1⟩
        etymologyAndModes751_752 :=
          ⟨hfrF.2.2.2.2.2.1, hfrF.2.2.2.2.2.1, hfrF.2.2.2.2.2.2.2.1, hfrF.2.2.2.2.2.2.1,
           B.etymology.allThreeMeaningModesInseparable,
           heu.1, heu.2.1, heu.2.2.1, heu.2.2.2, heu.2.2.2, heu.2.2.2⟩
        pastoralAnchorsIntact753_758 :=
          ⟨hPastoral.1, hPastoral.2.1, hPastoral.2.2.1, hPastoral.2.2.2,
           hfrF.2.2.2.2.2.2.2.2, hfrF.2.2.2.2.2.2.2.2, hfrF.2.2.2.2.2.2.2.2,
           hfrF.2.2.2.2.2.2.2.2, hfrF.2.2.2.2.2.2.2.2, hfrF.2.2.2.2.2.2.2.2⟩
        eternalPlanAndCovenant759_762 :=
          ⟨hAudit.1, hdl.1, hdl.2, hplF.1, B.eternalPlan.allFiveHistoricalStagesHold,
           hplF.2.1, hplF.2.2.1, hpr.2.2.2.2.2.2, hplF.2.1,
           hpr.1, hpr.2.1,
           hAudit.2.2.2.2.1, hAudit.2.2.2.2.2.1, hAudit.2.2.2.2.2.2.1,
           hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1, hpr.2.2.2.2.2.2,
           hplF.2.2.2.1, hplF.2.2.2.2.1, hAudit.2.2.2.1, hAudit.2.2.2.1,
           hplF.2.2.2.2.2.1, hplF.2.2.2.2.2.2.1, hplF.2.2.2.2.2.2.1,
           hplF.2.2.2.2.2.2.2, hplF.2.2.2.2.2.2.2⟩
        institutionAndPilgrimage763_769 :=
          ⟨hinF.1, hinF.2.1, hinF.2.2.1, hinF.2.2.2.1,
           (by dsimp [M, blindAToCanonical]; rw [← hAlign.2.1]; exact htw.1),
           (by dsimp [M, blindAToCanonical]; rw [← hAlign.2.1]; exact htw.2.1),
           (by dsimp [M, blindAToCanonical]; rw [← hAlign.2.1]; exact htw.2.2),
           htw.1, hinF.2.2.2.2.1, hinF.2.2.2.2.2.1, hinF.2.2.2.2.2.1,
           hce.1, hce.2.1, hce.2.2.1, hce.2.2.2,
           hinF.2.2.2.2.2.2.1, hinF.2.2.2.2.2.2.2.1,
           hinF.2.2.2.2.2.2.2.2.1, hinF.2.2.2.2.2.2.2.2.2.1,
           hde.2.2.1, hAudit.2.2.2.2.2.2.2.1,
           hde.1, hde.2.1, hde.2.2.1, hde.2.2.2.1, hde.2.2.2.2,
           hes.2.2, hes.2.2, hinF.2.2.2.2.2.2.2.2.2.2,
           hes.2.1, hes.2.2⟩
        mysteryAndSacrament770_776 :=
          ⟨hmyF.1, B.mysterySacrament.allThreePolarityPairsHold,
           B.mysterySacrament.oneComplexRealityHumanSubordinatedToDivine.1,
           h771R4, h771R4, hmyF.2.1, hmyF.2.2.1, hmyF.2.2.1, h773R4,
           hmyF.2.2.2.1, hmyF.2.2.2.2.1,
           hAudit.2.2.2.2.2.2.2.2.1, rfl, hAudit.2.2.2.2.2.2.2.2.2.1,
           fun k =>
             let hk := B.mysterySacrament.allSevenSacramentsValidAndFruitfulChannels k
             ⟨hk.1, hk.2.1, hAudit.2.2.2.2.2.2.2.2.2.2 k, hk.2.2⟩,
           hmyF.2.2.2.2.2.1, hmyF.2.2.2.2.2.2.1, hmyF.2.2.2.2.2.2.2⟩ }
  · exact ⟨fun _ _ _ => hes.1⟩
  · exact ⟨fun _ _ _ _ _ => hmk.1⟩

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `4` *In Brief* propositions
(`CCC 777..780`) between `CanonicalChurchInGodsPlanModel` and `BlindA.Pillar1.ChurchInGodsPlan`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalChurchInGodsPlanModel) (hBody : CanonicalChurchInGodsPlanBody M)
    (hEcclCan : M.ecclesial.isCanonical = true)
    (hEschCan : M.eschatology.isCanonical = true) :
    let A := toBlindADoctrine M hBody hEcclCan hEschCan
    (InBrief777 M ↔ FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief777 A) ∧
    (InBrief778 M ↔ FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief778 A) ∧
    (InBrief779 M ↔ FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief779 A) ∧
    (InBrief780 M ↔ FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief780 A) := by
  intro A
  have hc77 := body_directly_entails_inBrief777_core M hBody
  have hc78 := body_directly_entails_inBrief778_core M hBody
  have hc79 := body_directly_entails_inBrief779 M hBody
  have hc80 := body_directly_entails_inBrief780 M hBody
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, rfl, hc77.2.2.1, hc77.2.2.2.1, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc77.1, hc77.2.1, hc77.2.2.1, hc77.2.2.2.1, hc77.2.2.2.2.1, hc77.2.2.2.2.2,
        h.1.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, rfl, hc78.2.2.1, rfl, rfl, rfl, rfl, h.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc78.1, hc78.2.1, hc78.2.2.1, hc78.2.2.2.1, hc78.2.2.2.2.1, hc78.2.2.2.2.2.1,
        hc78.2.2.2.2.2.2, h.1.2.2.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.body_directly_entails_inBrief779 A
    · intro _
      exact hc79
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.body_directly_entails_inBrief780 A
    · intro _
      exact hc80

end FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan
