import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.VirginBirth
import FormalCCC.BlindB.Pillar1.VirginBirth
import FormalCCC.ImplicitPremises.Pillar1.VirginBirth

/-!
Adjudicated canonical formalization of Cluster `P1_17_VirginBirth`
(`CCC 484..511`, Tier 1, `inBriefBlock_15` / `B15`):
- Locks `CanonicalVirginBirthModel`, `CanonicalVirginBirthBody` (`CCC 484..507`),
  and `VirginBirthInBriefPredicates` (`CCC 508..511`).
- Reconciles Track A (`EcclesialCommunion`, Baptismal `SacramentalConfig` for `507`,
  `ChristAnointingWitnessStage` for `486`, `TypologicalPrefiguration` for `489`,
  dual-axis `VirginalFittingnessAxis` for `502`, and `InBrief508` eternal-choice
  retention) and Track B (`HumanMotherSubject`, `PaternalPrinciple`, `MaternalFilialScope`
  multi-element carriers, `fiatIntention`, `marianSupernaturalLife`, `MarianGracePrivilege`,
  5-figure `OldCovenantMarianFigure`, 5-axis `VirginBirthFittingnessAxis`, `kernelCoherence`,
  and omitted clauses in `488, 492, 493, 495, 498, 500, 506`), while adding explicit
  `TrinitarianOntology` spiration/filiation checks (`485, 503`) and verifying all secondary
  registers (`489, 490, 494, 499, 501, 505, 506, 507, 511`).
- Anchors the sole `R4_PASTORAL` paragraph (`489`) non-vacuously via `Kernel.Pastoral`
  (`PastoralAnchor`, `LiturgicalPrayerAnchor`, `TypologicalPrefiguration`) over `p1Chunk09[38]`.
- Derives `InBrief509` directly (`0` bridges) alongside direct Body cores for `508, 510, 511`,
  isolating the five unassumed bridges in `IP-1340 .. IP-1344`.
- Proves full bidirectional correspondence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.VirginBirth

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.VirginBirth
open FormalCCC.BlindA.Pillar1.VirginBirth
  (ChristAnointingWitnessStage MarianVirginalStage VirginalFittingnessAxis
   VirginBirthBodyDoctrine)
open FormalCCC.BlindB.Pillar1.VirginBirth
  (OldCovenantMarianFigure MarianGracePrivilege PerpetualVirginityPhase
   VirginBirthFittingnessAxis VirginBirthSystem VirginBirthBody)

/-! ## Section 1: Block `B15` Alignment, Enum Isomorphisms, & `R4_PASTORAL` Anchor (`489`) -/

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Ordered slice of all `28` paragraphs (`CCC 484..511`) from `p1Chunk09[33..49]` and
`p1Chunk10[0..10]`.
-/
def adjVirginBirthNodes : List ParagraphNode :=
  (p1Chunk09.drop 33).take 17 ++ p1Chunk10.take 11

/-- @provenance ccc_id=489 span=0..849 register=R4_PASTORAL -/
def adjNode489 : ParagraphNode := p1Chunk09[38]'(by decide)

/-- @provenance ccc_id=489 span=0..849 register=R4_PASTORAL -/
def adjPastoralAnchor_489 : PastoralAnchor :=
  { node := adjNode489
    span := { cccId := 489, spanStart := 0, spanEnd := 849, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk09_valid _ (List.getElem_mem _)
    validSpan := rfl }

/--
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
Scripture-backed `LiturgicalPrayerAnchor` for `CCC 489`.
-/
def adjLiturgicalAnchor_489 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_489
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
Typological prefiguration anchor for `CCC 489` pointing to Marian fulfillment nodes `[488, 494, 501, 511]`.
-/
def adjTypoAnchor_489 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_489
    figureKind := .petitionaryPrayer
    fulfillmentCccIds := [488, 494, 501, 511]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=489 span=0..849 register=R4_PASTORAL -/
def adjVirginBirthPastoralAnchors : List PastoralAnchor := [adjPastoralAnchor_489]

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=505 span=0..471 register=R1_ONTOLOGY
@provenance ccc_id=506 span=0..322 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Structural verification confirming `inBriefBlock_15` (`B15`), `24` body IDs (`484..507`),
`4` *In Brief* IDs (`508..511`), exact register counts (`26 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
`1 R3_DEONTIC`, `1 R4_PASTORAL`), all secondary register annotations, and universal node validity.
-/
theorem adjudicated_inBriefBlock_B15_aligned :
    inBriefBlock_15.blockId = "B15" ∧
    inBriefBlock_15.pillar = 1 ∧
    blockValid inBriefBlock_15 = true ∧
    inBriefBlock_15.isCrossArticle = false ∧
    inBriefBlock_15.bodyIds = List.range' 484 24 ∧
    inBriefBlock_15.inBriefIds = [508, 509, 510, 511] ∧
    adjVirginBirthNodes.length = 28 ∧
    adjVirginBirthNodes.map (·.cccId) = List.range' 484 28 ∧
    adjVirginBirthNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 26 ∧
    adjVirginBirthNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjVirginBirthNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    adjVirginBirthNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 1 ∧
    (p1Chunk09[38]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk09[39]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk09[43]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk09[48]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk10[0]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk10[4]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk10[5]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk10[6]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    (p1Chunk10[10]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    adjVirginBirthNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
Non-vacuous verification of the sole `R4_PASTORAL` anchor (`489`): bounded span,
`LiturgicalPrayerAnchor` reception disposition, `TypologicalPrefiguration` targets,
and distinctness across Old Covenant Marian figures from both blind tracks.
-/
theorem adjudicated_virginBirth_pastoral_anchors_verified :
    adjVirginBirthPastoralAnchors.length = 1 ∧
    adjVirginBirthPastoralAnchors.map (fun pa => pa.node.cccId) = [489] ∧
    (∀ pa ∈ adjVirginBirthPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_15.inBriefIds) ∧
    adjLiturgicalAnchor_489.anchor = adjPastoralAnchor_489 ∧
    adjLiturgicalAnchor_489.disposesToOpenReception = true ∧
    adjTypoAnchor_489.anchor = adjPastoralAnchor_489 ∧
    adjTypoAnchor_489.fulfillmentCccIds = [488, 494, 501, 511] ∧
    OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠
      OldCovenantMarianFigure.daughterOfZionPoorAndHumble ∧
    FormalCCC.BlindA.Pillar1.VirginBirth.OldCovenantMarianFigure.evePromiseOfVictory ≠
      FormalCCC.BlindA.Pillar1.VirginBirth.OldCovenantMarianFigure.daughterOfZionAnawim := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro pa hmem
    simp only [adjVirginBirthPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-! ### Enum Isomorphisms & Projections Between Track A and Track B -/

def virginalPhaseAToB : MarianVirginalStage → PerpetualVirginityPhase
  | .antePartumConception => .antePartumConceivedBySpirit
  | .inPartuBirthSanctified => .inPartuSanctifiedIntegrity
  | .postPartumPerpetual => .postPartumEverVirginAeiparthenos

def virginalPhaseBToA : PerpetualVirginityPhase → MarianVirginalStage
  | .antePartumConceivedBySpirit => .antePartumConception
  | .inPartuSanctifiedIntegrity => .inPartuBirthSanctified
  | .postPartumEverVirginAeiparthenos => .postPartumPerpetual

theorem virginalPhase_iso_left (s : MarianVirginalStage) :
    virginalPhaseBToA (virginalPhaseAToB s) = s := by
  cases s <;> rfl

theorem virginalPhase_iso_right (p : PerpetualVirginityPhase) :
    virginalPhaseAToB (virginalPhaseBToA p) = p := by
  cases p <;> rfl

def covenantFigBToA :
    OldCovenantMarianFigure → FormalCCC.BlindA.Pillar1.VirginBirth.OldCovenantMarianFigure
  | .evePromisedVictoriousPosterity => .evePromiseOfVictory
  | .sarahPromiseInOldAge => .sarahAgedConception
  | .hannahWeakExalted => .weakChosenProphetessesAndMothers
  | .deborahRuthJudithEsther => .weakChosenProphetessesAndMothers
  | .daughterOfZionPoorAndHumble => .daughterOfZionAnawim

/-! ## Section 2: Frozen Canonical Structures (`CanonicalVirginBirthModel`, `CanonicalVirginBirthBody`, `VirginBirthInBriefPredicates`) -/

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=486 span=0..441 register=R1_ONTOLOGY
@provenance ccc_id=487 span=0..156 register=R1_ONTOLOGY
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=492 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=497 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=498 span=0..980 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=502 span=0..302 register=R1_ONTOLOGY
@provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY
@provenance ccc_id=504 span=0..421 register=R1_ONTOLOGY
@provenance ccc_id=505 span=0..471 register=R1_ONTOLOGY
@provenance ccc_id=506 span=0..322 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Canonical adjudicated model for `P1_17_VirginBirth` (`CCC 484..511`), unifying
Track A and Track B carriers, `Kernel.CreedExt`, `Kernel.Ontology`, `Kernel.Deontic`,
`Kernel.Sacramental`, and `Kernel.Pastoral` (`489`), while keeping uncovered *In Brief*
bridge targets (`IP-1340 .. IP-1344`) outside `CanonicalVirginBirthBody`.
-/
structure CanonicalVirginBirthModel where
  -- Multi-element carriers (`496, 500, 501, 503`)
  HumanMotherSubject : Type
  maryVirginMother : HumanMotherSubject
  otherMaryMotherOfJames : HumanMotherSubject
  PaternalPrinciple : Type
  eternalDivineFather : PaternalPrinciple
  earthlyHumanSeed : PaternalPrinciple
  MaternalFilialScope : Type
  uniqueBiologicalSonJesus : MaternalFilialScope
  spiritualFaithfulBrethren : MaternalFilialScope
  -- Kernel foundations
  trinity : TrinitarianOntology
  union : HypostaticUnion
  ordinaryFallenTransmission : OriginalSinTransmission
  marianGrace : GraceGift
  marianSupernaturalLife : SupernaturalLife
  marianFreedom : HumanFreedom
  marianCooperation : GraceFreeWillCooperation
  fiatIntention : VoluntaryIntention
  fiatObedienceAct : MoralAct
  eveDisbeliefDisobedienceAct : MoralAct
  churchEcclesial : EcclesialCommunion
  baptismalRebirthCfg : SacramentalConfig
  newCreationLife : SupernaturalLife
  -- Pastoral anchors (`489`)
  pastoral489 : PastoralAnchor
  liturgical489 : LiturgicalPrayerAnchor
  typo489 : TypologicalPrefiguration
  oldCovenantFigureActive : OldCovenantMarianFigure → Prop
  exaltedDaughterOfZionInauguratesNewEconomy : Prop
  -- Annunciation, Spirit-conception, anointing, & predestined cooperation (`484..488`)
  /-- @provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY -/
  annunciationFullnessOfTimeDeityBodily : Prop
  conceptionPromisedByHolySpiritOvershadowing : Prop
  /-- @provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY -/
  spiritMissionConjoinedAndOrderedToSon : Prop
  spiritSanctifiesAndFecundatesMarysWomb : Prop
  /-- @provenance ccc_id=486 span=0..441 register=R1_ONTOLOGY -/
  anointingManifestedTo : ChristAnointingWitnessStage → Prop
  anointedMessiahFromFirstHumanInstant : Prop
  progressiveManifestationThroughMinistry : Prop
  /-- @provenance ccc_id=487 span=0..156 register=R1_ONTOLOGY -/
  marianFaithGroundedInAndIlluminatesChristology : Prop
  /-- @provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY -/
  eternallyChosenDavidicVirginOfNazareth : Prop
  maternalAssentWilledForLifeLikeEveInDeath : Prop
  -- Prevenient grace, Immaculate Conception, Panagia, & Fiat (`490..494`)
  /-- @provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY -/
  prevenientGraceEnablesFreeAssent : Prop
  marianPrivilegeActive : MarianGracePrivilege → Prop
  /-- @provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY -/
  maryImmuneFromOriginalSinFromFirstInstant : Prop
  /-- @provenance ccc_id=492 span=0..453 register=R1_ONTOLOGY -/
  exaltedRedemptionWhollyFromSonsMerits : Prop
  chosenInChristBeforeFoundationInLove : Prop
  /-- @provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY -/
  panagiaSpiritFashionedNewCreatureLifelongSinless : Prop
  /-- @provenance ccc_id=494 span=0..1091 register=R3_DEONTIC -/
  fiatObedienceWithGodNothingImpossible : Prop
  wholeheartedSelfGiftServingRedemptionUnderChrist : Prop
  irenaeusCauseOfSalvationUntiesEvesKnot : Prop
  newEveMotherOfLivingLifeThroughMary : Prop
  -- Theotokos, corporeal conception, nexus mysteriorum, & perpetual virginity (`495..500`)
  /-- @provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY -/
  elizabethAcclaimsMotherOfMyLord : Prop
  conceivedSonIsEternalSecondTrinityPerson : Prop
  maryTrulyMotherOfGodTheotokos : Prop
  /-- @provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY -/
  conceivedSolelyBySpiritWithoutHumanSeed : Prop
  trueDavidicFleshAndDivineSonshipSign : Prop
  /-- @provenance ccc_id=497 span=0..384 register=R1_ONTOLOGY -/
  surpassesHumanCapacityFulfillingIsaiahSign : Prop
  /-- @provenance ccc_id=498 span=0..980 register=R1_ONTOLOGY -/
  resistsMythThesisViaUnbelieverOpposition : Prop
  nexusMysteriorumIncarnationToPaschaAccessibleToFaith : Prop
  ignatiusThreeHiddenMysteriesInSilence : Prop
  /-- @provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY -/
  virginalStagePreserved : MarianVirginalStage → Prop
  birthSanctifiedNotDiminishedVirginalIntegrity : Prop
  liturgyCelebratesAeiparthenos : Prop
  /-- @provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY -/
  scripturalBrethrenDenoteCloseRelationsNotOtherChildren : Prop
  jamesAndJosephSonsOfOtherMary : Prop
  -- Spiritual motherhood, fittingness, divine Fatherhood, New Adam, & Church (`501..507`)
  /-- @provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY -/
  jesusSoleBiologicalSonYetUniversalSpiritualMother : Prop
  spiritualMotherhoodCooperatingInFormation : Prop
  /-- @provenance ccc_id=502 span=0..302 register=R1_ONTOLOGY -/
  dualFittingnessAxisDiscerned : VirginalFittingnessAxis → Prop
  salvificAxisActive : VirginBirthFittingnessAxis → Prop
  savingReasonsTouchChristAndMarianWelcome : Prop
  /-- @provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY -/
  soleDivineFatherhoodAndSonInBothNatures : Prop
  /-- @provenance ccc_id=504 span=0..421 register=R1_ONTOLOGY -/
  newAdamFilledWithoutMeasureImpartingGraceUponGrace : Prop
  /-- @provenance ccc_id=505 span=0..471 register=R1_ONTOLOGY -/
  adoptedBirthBySpiritAndPerfectedSpousalVocation : Prop
  /-- @provenance ccc_id=506 span=0..322 register=R1_ONTOLOGY -/
  virginitySignsUndoubtingFaithEnablingMotherhood : Prop
  augustineBlessedByFaithBeforeFlesh : Prop
  /-- @provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY -/
  maryPerfectTypeOfVirginMotherChurchBaptizing : Prop
  -- Unassumed *In Brief* bridge targets (`508, 510, 511`)
  /-- @provenance ccc_id=508 span=0..108 register=R1_ONTOLOGY -/
  chosenFromDescendantsOfEve : Prop
  /-- @provenance ccc_id=508 span=109..329 register=R1_ONTOLOGY -/
  mostExcellentFruitOfRedemptionSC103 : Prop
  /-- @provenance ccc_id=510 span=0..209 register=R1_ONTOLOGY -/
  augustineFivefoldGestationAndNursingVirginity : Prop
  /-- @provenance ccc_id=510 span=210..270 register=R1_ONTOLOGY -/
  wholeBeingHandmaidOfLord : Prop
  /-- @provenance ccc_id=511 span=92..177 register=R1_ONTOLOGY -/
  utteredYesInNameOfAllHumanNature : Prop

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Canonical Body doctrine scoped strictly to `CCC 484..507` (`inBriefBlock_15.bodyIds`),
enforcing Kernel coherence, non-trivial carriers, `R3_DEONTIC` fiat, `R4_PASTORAL` anchor
(`489`), and zero smuggling of `IP-1340 .. IP-1344`.
-/
structure CanonicalVirginBirthBody (M : CanonicalVirginBirthModel) : Prop where
  kernelCoherence :
    M.union.trinity = M.trinity ∧
    M.union.isCanonical = true ∧
    M.union.divineSpec.isCanonical = true ∧
    M.union.humanSpec.isCanonical = true ∧
    M.ordinaryFallenTransmission.isCanonical = true ∧
    M.marianSupernaturalLife.grace = M.marianGrace ∧
    M.marianCooperation.grace = M.marianGrace ∧
    M.marianCooperation.freedom = M.marianFreedom
  /--
  @provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
  @provenance ccc_id=487 span=0..156 register=R1_ONTOLOGY
  -/
  annunciationAndSpiritConception :
    M.annunciationFullnessOfTimeDeityBodily ∧
    M.conceptionPromisedByHolySpiritOvershadowing ∧
    M.union.trinity.holySpirit ≠ M.union.trinity.son ∧
    M.union.trinity.spirates M.union.trinity.father M.union.trinity.son M.union.trinity.holySpirit ∧
    M.union.humanSpec.trueCorporealFlesh = true ∧
    M.union.humanSpec.composition.hasMaterialBody = true ∧
    M.spiritMissionConjoinedAndOrderedToSon ∧
    M.spiritSanctifiesAndFecundatesMarysWomb ∧
    (∀ s : ChristAnointingWitnessStage, M.anointingManifestedTo s) ∧
    M.anointedMessiahFromFirstHumanInstant ∧
    M.progressiveManifestationThroughMinistry ∧
    M.marianFaithGroundedInAndIlluminatesChristology
  /--
  @provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
  @provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY
  -/
  predestinationGraceAndImmaculate :
    M.eternallyChosenDavidicVirginOfNazareth ∧
    M.maternalAssentWilledForLifeLikeEveInDeath ∧
    M.prevenientGraceEnablesFreeAssent ∧
    M.marianGrace.sanctifyingGrace = true ∧
    M.marianGrace.gratuitouslyGiven = true ∧
    M.marianSupernaturalLife.isActive = true ∧
    M.marianFreedom.isAuthenticExercise = true ∧
    M.marianCooperation.precedingDivineInitiative = true ∧
    M.marianCooperation.isAuthenticMerit = true ∧
    (∀ p : MarianGracePrivilege, M.marianPrivilegeActive p) ∧
    M.ordinaryFallenTransmission.deprivedOfOriginalHolinessAndJustice = true ∧
    M.ordinaryFallenTransmission.createdNatureRemainsGood = true ∧
    M.maryImmuneFromOriginalSinFromFirstInstant ∧
    M.exaltedRedemptionWhollyFromSonsMerits ∧
    M.chosenInChristBeforeFoundationInLove ∧
    M.panagiaSpiritFashionedNewCreatureLifelongSinless
  /-- @provenance ccc_id=494 span=0..1091 register=R3_DEONTIC -/
  fiatAndNewEveDeontic :
    M.fiatObedienceWithGodNothingImpossible ∧
    M.wholeheartedSelfGiftServingRedemptionUnderChrist ∧
    M.irenaeusCauseOfSalvationUntiesEvesKnot ∧
    M.newEveMotherOfLivingLifeThroughMary ∧
    M.fiatIntention.isDeliberate = true ∧
    M.fiatIntention.allEndsGood = true ∧
    M.fiatObedienceAct.isDeliberate = true ∧
    M.fiatObedienceAct.isIntegralGood = true ∧
    M.fiatObedienceAct.evaluateObjective = .morallyGood ∧
    M.eveDisbeliefDisobedienceAct.isDeliberate = true ∧
    M.eveDisbeliefDisobedienceAct.object.isIntrinsicallyDisordered = true
  /--
  @provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
  @provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
  -/
  theotokosAndPerpetualVirginity :
    M.elizabethAcclaimsMotherOfMyLord ∧
    M.conceivedSonIsEternalSecondTrinityPerson ∧
    M.maryTrulyMotherOfGodTheotokos ∧
    M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
    M.union.natureOwner M.union.divineNature = M.union.trinity.son ∧
    M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
    M.union.trinity.son ≠ M.union.trinity.father ∧
    M.eternalDivineFather ≠ M.earthlyHumanSeed ∧
    M.union.humanSpec.assumedRationalSoul = true ∧
    M.conceivedSolelyBySpiritWithoutHumanSeed ∧
    M.trueDavidicFleshAndDivineSonshipSign ∧
    M.surpassesHumanCapacityFulfillingIsaiahSign ∧
    M.resistsMythThesisViaUnbelieverOpposition ∧
    M.nexusMysteriorumIncarnationToPaschaAccessibleToFaith ∧
    M.ignatiusThreeHiddenMysteriesInSilence ∧
    (∀ s : MarianVirginalStage, M.virginalStagePreserved s) ∧
    M.birthSanctifiedNotDiminishedVirginalIntegrity ∧
    M.liturgyCelebratesAeiparthenos ∧
    M.maryVirginMother ≠ M.otherMaryMotherOfJames ∧
    M.scripturalBrethrenDenoteCloseRelationsNotOtherChildren ∧
    M.jamesAndJosephSonsOfOtherMary
  /--
  @provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
  @provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
  -/
  spiritualMotherhoodAndEcclesialType :
    M.uniqueBiologicalSonJesus ≠ M.spiritualFaithfulBrethren ∧
    M.jesusSoleBiologicalSonYetUniversalSpiritualMother ∧
    M.spiritualMotherhoodCooperatingInFormation ∧
    (∀ ax : VirginalFittingnessAxis, M.dualFittingnessAxisDiscerned ax) ∧
    (∀ sa : VirginBirthFittingnessAxis, M.salvificAxisActive sa) ∧
    M.savingReasonsTouchChristAndMarianWelcome ∧
    M.union.trinity.personalPropriety M.union.trinity.son = .filiation ∧
    M.union.trinity.generates M.union.trinity.father M.union.trinity.son ∧
    M.soleDivineFatherhoodAndSonInBothNatures ∧
    M.newCreationLife.isActive = true ∧
    M.newCreationLife.adoptedFilialStatus = true ∧
    M.newAdamFilledWithoutMeasureImpartingGraceUponGrace ∧
    M.adoptedBirthBySpiritAndPerfectedSpousalVocation ∧
    M.virginitySignsUndoubtingFaithEnablingMotherhood ∧
    M.augustineBlessedByFaithBeforeFlesh ∧
    M.maryPerfectTypeOfVirginMotherChurchBaptizing ∧
    M.churchEcclesial.isCanonical = true ∧
    M.baptismalRebirthCfg.sacrament = .baptism ∧
    M.baptismalRebirthCfg.isValid = true ∧
    M.baptismalRebirthCfg.form.trinitarianInvocation = true
  /-- @provenance ccc_id=489 span=0..849 register=R4_PASTORAL -/
  pastoralAnchorsIntact :
    M.pastoral489.node.cccId = 489 ∧
    M.pastoral489.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral489.span.cccId = 489 ∧
    M.pastoral489.span.spanEnd ≤ M.pastoral489.node.charLength ∧
    M.liturgical489.anchor = M.pastoral489 ∧
    M.liturgical489.disposesToOpenReception = true ∧
    M.typo489.anchor = M.pastoral489 ∧
    M.typo489.fulfillmentCccIds = [488, 494, 501, 511] ∧
    (∀ fig : OldCovenantMarianFigure, M.oldCovenantFigureActive fig) ∧
    M.exaltedDaughterOfZionInauguratesNewEconomy

/-! ### Locked *In Brief* Target Predicates (`CCC 508..511`) -/

/-- @provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY -/
def InBrief508 (M : CanonicalVirginBirthModel) : Prop :=
  M.eternallyChosenDavidicVirginOfNazareth ∧
  M.marianGrace.sanctifyingGrace = true ∧
  M.prevenientGraceEnablesFreeAssent ∧
  M.maryImmuneFromOriginalSinFromFirstInstant ∧
  M.panagiaSpiritFashionedNewCreatureLifelongSinless ∧
  M.chosenFromDescendantsOfEve ∧
  M.mostExcellentFruitOfRedemptionSC103

/-- @provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY -/
def InBrief509 (M : CanonicalVirginBirthModel) : Prop :=
  M.maryTrulyMotherOfGodTheotokos ∧
  M.conceivedSonIsEternalSecondTrinityPerson ∧
  M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
  M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
  M.union.humanSpec.isCanonical = true

/-- @provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY -/
def InBrief510 (M : CanonicalVirginBirthModel) : Prop :=
  (∀ s : MarianVirginalStage, M.virginalStagePreserved s) ∧
  M.birthSanctifiedNotDiminishedVirginalIntegrity ∧
  M.fiatObedienceAct.evaluateObjective = .morallyGood ∧
  M.augustineFivefoldGestationAndNursingVirginity ∧
  M.wholeBeingHandmaidOfLord

/-- @provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY -/
def InBrief511 (M : CanonicalVirginBirthModel) : Prop :=
  M.marianCooperation.freedom.freeConsent = true ∧
  M.fiatObedienceAct.evaluateObjective = .morallyGood ∧
  M.newEveMotherOfLivingLifeThroughMary ∧
  M.utteredYesInNameOfAllHumanNature

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_15`: `CCC 508..511`).
-/
structure VirginBirthInBriefPredicates (M : CanonicalVirginBirthModel) : Prop where
  ib508 : InBrief508 M
  ib509 : InBrief509 M
  ib510 : InBrief510 M
  ib511 : InBrief511 M

/-! ## Section 3: Coherence & Guardrail Theorems (*Theotokos*, Immaculate, Deontic, Ecclesial) -/

/--
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY
Adjudicated *Theotokos*, anti-Docetism, Trinitarian non-collapse, and carrier
distinctness theorem unifying both blind tracks.
-/
theorem adjudicated_virginBirth_theotokos_and_anti_docetism
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    M.union.trinity.son ≠ M.union.trinity.father ∧
    M.union.trinity.son ≠ M.union.trinity.holySpirit ∧
    M.union.trinity.ousiaOf M.union.trinity.son =
      M.union.trinity.ousiaOf M.union.trinity.father ∧
    M.union.natureOwner M.union.divineNature = M.union.natureOwner M.union.humanNature ∧
    M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
    M.union.humanSpec.trueCorporealFlesh = true ∧
    M.union.humanSpec.assumedRationalSoul = true ∧
    M.union.humanSpec.composition.hasMaterialBody = true ∧
    M.eternalDivineFather ≠ M.earthlyHumanSeed ∧
    M.maryVirginMother ≠ M.otherMaryMotherOfJames ∧
    M.uniqueBiologicalSonJesus ≠ M.spiritualFaithfulBrethren ∧
    (∀ s : MarianVirginalStage, M.virginalStagePreserved s) := by
  have hnc := ousia_identity_does_not_collapse_hypostases M.union.trinity
  have hunion := hypostaticUnion_distinct_natures_one_person M.union
  have hanti := hypostaticUnion_blocks_five_christological_heresies
    M.union hBody.kernelCoherence.2.1
  have htv := hBody.theotokosAndPerpetualVirginity
  exact ⟨hnc.2.2.1.symm, hnc.2.2.2.1, hnc.1.symm,
    hunion.2.1, hunion.2.2, hanti.2.2.1, hanti.2.2.2.1,
    hBody.annunciationAndSpiritConception.2.2.2.2.2.1,
    htv.2.2.2.2.2.2.2.1,
    htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBody.spiritualMotherhoodAndEcclesialType.1,
    htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=492 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY
Immaculate Conception vs. ordinary contracted propagation (`OriginalSinTransmission`)
and grace-freedom cooperation (`GraceFreeWillCooperation`).
-/
theorem adjudicated_virginBirth_immaculate_and_grace_cooperation
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    M.ordinaryFallenTransmission.sinMode = .contractedOriginalState ∧
    M.ordinaryFallenTransmission.deprivedOfOriginalHolinessAndJustice = true ∧
    M.ordinaryFallenTransmission.createdNatureRemainsGood = true ∧
    M.maryImmuneFromOriginalSinFromFirstInstant ∧
    M.exaltedRedemptionWhollyFromSonsMerits ∧
    M.panagiaSpiritFashionedNewCreatureLifelongSinless ∧
    M.marianCooperation.grace.gratuitouslyGiven = true ∧
    M.marianCooperation.freedom.freeConsent = true ∧
    M.marianFreedom.isAuthenticExercise = true := by
  have hp := hBody.predestinationGraceAndImmaculate
  have hsin := originalSin_distinct_from_personal_sin
    M.ordinaryFallenTransmission hBody.kernelCoherence.2.2.2.2.1
  have hpriv := originalSin_privation_preserves_nature_goodness
    M.ordinaryFallenTransmission hBody.kernelCoherence.2.2.2.2.1
  have hmer := authentic_merit_requires_grace_and_freedom
    M.marianCooperation hp.2.2.2.2.2.2.2.2.1
  exact ⟨hsin.1, hpriv.1, hpriv.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hmer.1, hmer.2, hp.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
`R3_DEONTIC` Marian *fiat* vs. Eve's disbelief (`494`) and ecclesial-baptismal
regeneration (`507`): good fiat vs. intrinsically evil disbelief (`Kernel.Deontic`),
indelible Baptismal character (`Kernel.Sacramental`), and *subsistit in* distinctness
(`Kernel.CreedExt`).
-/
theorem adjudicated_virginBirth_deontic_fiat_and_ecclesial_baptism
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    M.fiatObedienceAct.evaluateObjective = .morallyGood ∧
    M.eveDisbeliefDisobedienceAct.evaluateObjective = .morallyEvil ∧
    M.eveDisbeliefDisobedienceAct.isIntegralGood = false ∧
    (evaluateSacrament M.baptismalRebirthCfg).character.indelible = true ∧
    (evaluateSacrament M.baptismalRebirthCfg).character.nonRepeatable = true ∧
    M.churchEcclesial.catholicChurch ≠ M.churchEcclesial.separatedCommunity := by
  have hf := hBody.fiatAndNewEveDeontic
  have hs := hBody.spiritualMotherhoodAndEcclesialType
  have hev := intrinsic_evil_object_never_good M.eveDisbeliefDisobedienceAct
    hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2
  have hred := good_end_and_consequences_cannot_redeem_intrinsic_evil
    M.eveDisbeliefDisobedienceAct hf.2.2.2.2.2.2.2.2.2.2
  have hbap := valid_baptism_imprints_indelible_nonrepeatable_character
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.churchEcclesial
  exact ⟨hf.2.2.2.2.2.2.2.2.1, hev, hred.1, hbap.2.1, hbap.2.2, hsub.2.2.2⟩

/-! ## Section 4: Direct Cores & Audited *In Brief* Entailments (`IP-1340 .. IP-1344`) -/

/--
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY
@provenance ccc_id=508 span=109..329 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 508`: predestined Davidic virgin, graced beforehand,
preserved immune from original sin, and sinless throughout life.
-/
theorem body_directly_entails_inBrief508_core
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    M.eternallyChosenDavidicVirginOfNazareth ∧
    M.marianGrace.sanctifyingGrace = true ∧
    M.prevenientGraceEnablesFreeAssent ∧
    M.maryImmuneFromOriginalSinFromFirstInstant ∧
    M.panagiaSpiritFashionedNewCreatureLifelongSinless :=
  have hp := hBody.predestinationGraceAndImmaculate
  ⟨hp.1, hp.2.2.2.1, hp.2.2.1,
   hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=492 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
Entailment of `InBrief508` explicitly isolating `IP-1340` (`IP1340_EveDescendantElectionBridge`)
and `IP-1341` (`IP1341_SC103MostExcellentFruitBridge`).
-/
theorem body_entails_inBrief508
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M)
    (hip1340 : IP1340_EveDescendantElectionBridge
      M.eternallyChosenDavidicVirginOfNazareth
      (M.pastoral489.node.cccId = 489 ∧ M.oldCovenantFigureActive .evePromisedVictoriousPosterity)
      M.chosenFromDescendantsOfEve)
    (hip1341 : IP1341_SC103MostExcellentFruitBridge
      M.marianGrace
      M.exaltedRedemptionWhollyFromSonsMerits
      M.chosenInChristBeforeFoundationInLove
      M.mostExcellentFruitOfRedemptionSC103) :
    InBrief508 M := by
  have hc := body_directly_entails_inBrief508_core M hBody
  have hp := hBody.predestinationGraceAndImmaculate
  have hpa := hBody.pastoralAnchorsIntact
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    hip1340.davidicAndTypologicalChoiceToEvePosterity hc.1
      ⟨hpa.1, hpa.2.2.2.2.2.2.2.2.1 .evePromisedVictoriousPosterity⟩,
    hip1341.exaltedRedemptionToSC103LiturgicalTitle
      hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
Pure direct zero-bridge entailment of `InBrief509` from `CanonicalVirginBirthBody`,
100% aligned across both blind tracks.
-/
theorem body_directly_entails_inBrief509
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    InBrief509 M :=
  have htv := hBody.theotokosAndPerpetualVirginity
  ⟨htv.2.2.1, htv.2.1, htv.2.2.2.1, htv.2.2.2.2.2.1, hBody.kernelCoherence.2.2.2.1⟩

/--
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 510`: tripartite perpetual virginity, sanctified
integrity at birth, and objectively good handmaid *fiat*.
-/
theorem body_directly_entails_inBrief510_core
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    (∀ s : MarianVirginalStage, M.virginalStagePreserved s) ∧
    M.birthSanctifiedNotDiminishedVirginalIntegrity ∧
    M.fiatObedienceAct.evaluateObjective = .morallyGood :=
  have htv := hBody.theotokosAndPerpetualVirginity
  ⟨htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=506 span=0..322 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
Entailment of `InBrief510` explicitly isolating `IP-1342` (`IP1342_AugustineSerm186GestationNursingBridge`)
and `IP-1343` (`IP1343_WholeBeingHandmaidLk1_38Bridge`).
-/
theorem body_entails_inBrief510
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M)
    (hip1342 : IP1342_AugustineSerm186GestationNursingBridge
      M.conceivedSolelyBySpiritWithoutHumanSeed
      (∀ s : MarianVirginalStage, M.virginalStagePreserved s)
      M.birthSanctifiedNotDiminishedVirginalIntegrity
      M.augustineFivefoldGestationAndNursingVirginity)
    (hip1343 : IP1343_WholeBeingHandmaidLk1_38Bridge
      M.fiatObedienceAct
      M.virginitySignsUndoubtingFaithEnablingMotherhood
      M.wholeBeingHandmaidOfLord) :
    InBrief510 M := by
  have hc := body_directly_entails_inBrief510_core M hBody
  have htv := hBody.theotokosAndPerpetualVirginity
  have hs := hBody.spiritualMotherhoodAndEcclesialType
  exact ⟨hc.1, hc.2.1, hc.2.2,
    hip1342.perpetualVirginityToAugustineSerm186
      htv.2.2.2.2.2.2.2.2.2.1 hc.1 hc.2.1,
    hip1343.fiatAndUndividedFaithToTotalHandmaid
      hc.2.2 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 511`: free assent, objectively good obedience, and
New Eve motherhood of the living (`490, 494`).
-/
theorem body_directly_entails_inBrief511_core
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    M.marianCooperation.freedom.freeConsent = true ∧
    M.fiatObedienceAct.evaluateObjective = .morallyGood ∧
    M.newEveMotherOfLivingLifeThroughMary :=
  ⟨(adjudicated_virginBirth_immaculate_and_grace_cooperation M hBody).2.2.2.2.2.2.2.1,
   hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.2.1,
   hBody.fiatAndNewEveDeontic.2.2.2.1⟩

/--
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=502 span=0..302 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Entailment of `InBrief511` explicitly isolating `IP-1344` (`IP1344_AquinasRepresentativeFiatBridge`).
-/
theorem body_entails_inBrief511
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M)
    (hip1344 : IP1344_AquinasRepresentativeFiatBridge
      M.marianCooperation
      M.fiatObedienceAct
      (M.maternalAssentWilledForLifeLikeEveInDeath ∧ M.savingReasonsTouchChristAndMarianWelcome)
      M.utteredYesInNameOfAllHumanNature) :
    InBrief511 M := by
  have hc := body_directly_entails_inBrief511_core M hBody
  exact ⟨hc.1, hc.2.1, hc.2.2,
    hip1344.marianFiatToAquinasRepresentativeHumanNature
      hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.2.2.1
      hc.2.1
      ⟨hBody.predestinationGraceAndImmaculate.2.1,
       hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `VirginBirthInBriefPredicates M`
(`CCC 508..511`) from `CanonicalVirginBirthBody M` plus `IP-1340 .. IP-1344`.
-/
theorem body_entails_virginBirth_inBrief
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M)
    (hip1340 : IP1340_EveDescendantElectionBridge
      M.eternallyChosenDavidicVirginOfNazareth
      (M.pastoral489.node.cccId = 489 ∧ M.oldCovenantFigureActive .evePromisedVictoriousPosterity)
      M.chosenFromDescendantsOfEve)
    (hip1341 : IP1341_SC103MostExcellentFruitBridge
      M.marianGrace
      M.exaltedRedemptionWhollyFromSonsMerits
      M.chosenInChristBeforeFoundationInLove
      M.mostExcellentFruitOfRedemptionSC103)
    (hip1342 : IP1342_AugustineSerm186GestationNursingBridge
      M.conceivedSolelyBySpiritWithoutHumanSeed
      (∀ s : MarianVirginalStage, M.virginalStagePreserved s)
      M.birthSanctifiedNotDiminishedVirginalIntegrity
      M.augustineFivefoldGestationAndNursingVirginity)
    (hip1343 : IP1343_WholeBeingHandmaidLk1_38Bridge
      M.fiatObedienceAct
      M.virginitySignsUndoubtingFaithEnablingMotherhood
      M.wholeBeingHandmaidOfLord)
    (hip1344 : IP1344_AquinasRepresentativeFiatBridge
      M.marianCooperation
      M.fiatObedienceAct
      (M.maternalAssentWilledForLifeLikeEveInDeath ∧ M.savingReasonsTouchChristAndMarianWelcome)
      M.utteredYesInNameOfAllHumanNature) :
    VirginBirthInBriefPredicates M :=
  { ib508 := body_entails_inBrief508 M hBody hip1340 hip1341
    ib509 := body_directly_entails_inBrief509 M hBody
    ib510 := body_entails_inBrief510 M hBody hip1342 hip1343
    ib511 := body_entails_inBrief511 M hBody hip1344 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.VirginBirth.VirginBirthBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    VirginBirthBodyDoctrine where
  union := M.union
  annunciation :=
    { anointingManifestedTo := M.anointingManifestedTo
      annunciationFullnessOfTimeDeityBodily :=
        ⟨hBody.kernelCoherence.2.1, hBody.kernelCoherence.2.2.1, hBody.kernelCoherence.2.2.2.1⟩
      conceptionPromisedByHolySpiritOvershadowing := true
      spiritMissionOrderedToSonAndMaryHumanity :=
        ⟨hBody.annunciationAndSpiritConception.2.2.1,
         hBody.annunciationAndSpiritConception.2.2.2.1,
         hBody.annunciationAndSpiritConception.2.2.2.2.1,
         hBody.annunciationAndSpiritConception.2.2.2.2.2.1⟩
      spiritSanctifiesAndFecundatesMarysWomb := true
      anointedChristFromFirstInstantManifestedProgressively :=
        hBody.annunciationAndSpiritConception.2.2.2.2.2.2.2.2.1
      christMessiahFromConceptionBeginnings := true
      marianFaithGroundedInAndIlluminatesChristology := true }
  immaculateFiat :=
    { maryGrace := M.marianGrace
      maryFreedom := M.marianFreedom
      marianCooperation := M.marianCooperation
      fallenPropagation := M.ordinaryFallenTransmission
      fiatObedienceAct := M.fiatObedienceAct
      eveDisbeliefDisobedienceAct := M.eveDisbeliefDisobedienceAct
      eternalChoiceOfNazarethVirginDavidicForFreeAssent := true
      enrichedFullOfGraceAndSustainedForFreeAssent :=
        ⟨hBody.predestinationGraceAndImmaculate.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.2.2.1⟩
      immaculateConceptionPreservedFromOriginalSinByChristMerits :=
        ⟨hBody.kernelCoherence.2.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.2.2.2.2.1,
         hBody.predestinationGraceAndImmaculate.2.2.2.2.2.2.2.2.2.2.2.1⟩
      maryImmuneFromOriginalSinFromFirstInstant := true
      exaltedRedemptionWhollyFromSonsMeritsEph1 := true
      panagiaAllHolyFreeFromPersonalSinLifelong := true
      fiatObedienceOfFaithAndGraceDependentCooperation :=
        ⟨hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.1,
         hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.1,
         hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.2.1,
         hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.2.2.1,
         hBody.fiatAndNewEveDeontic.2.2.2.2.2.2.2.2.2.2⟩
      knotUntiedByMarysFaithAndNewEveMotherOfLiving := true }
  theotokosVirginity :=
    { virginalStagePreserved := M.virginalStagePreserved
      theotokosMotherOfEternalSonMadeMan :=
        ⟨hBody.theotokosAndPerpetualVirginity.2.2.2.1,
         hBody.theotokosAndPerpetualVirginity.2.2.2.2.1,
         hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.1,
         hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.2.1⟩
      maryTrulyMotherOfGod := true
      conceivedWithoutHumanSeedInTrueDavidicFlesh :=
        ⟨hBody.annunciationAndSpiritConception.2.2.2.2.1,
         hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.2.2.2.1,
         hBody.annunciationAndSpiritConception.2.2.2.2.2.1⟩
      conceivedSolelyBySpiritWithoutHumanSeed := true
      surpassesHumanCapacityFulfillingIsaiahSign := true
      resistsMythThesisAndLinksMysteriumIncarnationToPascha := true
      perpetualVirginityInPartuAndAeiparthenos :=
        hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      birthSanctifiedNotDiminishedVirginalIntegrity := true
      scripturalBrethrenDenoteCloseRelationsNotOtherChildren := true }
  spiritualMotherhood :=
    { churchEcclesial := M.churchEcclesial
      baptismalRebirthCfg := M.baptismalRebirthCfg
      newCreationLife := M.newCreationLife
      fittingnessAxisGrasped := M.dualFittingnessAxisDiscerned
      jesusOnlyPhysicalSonYetSpiritualMotherOfAllRedeemed := true
      bothFittingnessAxesDiscernedByFaith :=
        hBody.spiritualMotherhoodAndEcclesialType.2.2.2.1
      soleDivineFatherhoodAndSonshipInBothNatures :=
        ⟨hBody.theotokosAndPerpetualVirginity.2.2.2.2.1,
         hBody.theotokosAndPerpetualVirginity.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.1⟩
      naturallyDivineSonOfFatherAndHumanSonOfMother := true
      newAdamFilledWithoutMeasureImpartingGraceUponGrace :=
        ⟨hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.2.1⟩
      adoptedBirthBySpiritAndPerfectedSpousalVocation := true
      virginitySignsUndoubtingFaithEnablingMotherhood := true
      maryPerfectTypeOfVirginMotherChurchBaptizingChildren :=
        ⟨hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  pastoral :=
    { pa489Anchor := M.pastoral489
      lpa489Anchor := M.liturgical489
      typo489Anchor := M.typo489
      figurePreparedMary := fun f => M.oldCovenantFigureActive (match f with
        | .evePromiseOfVictory => .evePromisedVictoriousPosterity
        | .sarahAgedConception => .sarahPromiseInOldAge
        | .weakChosenProphetessesAndMothers => .hannahWeakExalted
        | .daughterOfZionAnawim => .daughterOfZionPoorAndHumble)
      allFiguresPrepared := fun f => by
        cases f <;> exact hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.1 _
      daughterOfZionInauguratesNewEconomy := true
      idsExact :=
        ⟨hBody.pastoralAnchorsIntact.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.1⟩ }
  chosenFromEveDescendantsAndSC103MostExcellentFruit :=
    M.chosenFromDescendantsOfEve ∧ M.mostExcellentFruitOfRedemptionSC103
  augustineSerm186GestationNursingAndTotalHandmaid :=
    M.augustineFivefoldGestationAndNursingVirginity ∧ M.wholeBeingHandmaidOfLord
  aquinasSThIII30_1YesInNameOfAllHumanNature := M.utteredYesInNameOfAllHumanNature
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.VirginBirth.VirginBirthBodyDoctrine` into `CanonicalVirginBirthModel`. -/
def blindAToCanonical (B : VirginBirthBodyDoctrine) : CanonicalVirginBirthModel where
  HumanMotherSubject := Bool
  maryVirginMother := true
  otherMaryMotherOfJames := false
  PaternalPrinciple := Bool
  eternalDivineFather := true
  earthlyHumanSeed := false
  MaternalFilialScope := Bool
  uniqueBiologicalSonJesus := true
  spiritualFaithfulBrethren := false
  trinity := B.union.trinity
  union := B.union
  ordinaryFallenTransmission := B.immaculateFiat.fallenPropagation
  marianGrace := B.immaculateFiat.maryGrace
  marianSupernaturalLife :=
    { grace := B.immaculateFiat.maryGrace
      faith := true
      hope := true
      charity := true
      adoptedFilialStatus := B.spiritualMotherhood.newCreationLife.adoptedFilialStatus }
  marianFreedom := B.immaculateFiat.maryFreedom
  marianCooperation := B.immaculateFiat.marianCooperation
  fiatIntention := B.immaculateFiat.fiatObedienceAct.intention.voluntary
  fiatObedienceAct := B.immaculateFiat.fiatObedienceAct
  eveDisbeliefDisobedienceAct := B.immaculateFiat.eveDisbeliefDisobedienceAct
  churchEcclesial := B.spiritualMotherhood.churchEcclesial
  baptismalRebirthCfg := B.spiritualMotherhood.baptismalRebirthCfg
  newCreationLife := B.spiritualMotherhood.newCreationLife
  pastoral489 := B.pastoral.pa489Anchor
  liturgical489 := B.pastoral.lpa489Anchor
  typo489 := B.pastoral.typo489Anchor
  oldCovenantFigureActive := fun fig => B.pastoral.figurePreparedMary (covenantFigBToA fig)
  exaltedDaughterOfZionInauguratesNewEconomy := B.pastoral.daughterOfZionInauguratesNewEconomy = true
  annunciationFullnessOfTimeDeityBodily := B.union.isCanonical = true
  conceptionPromisedByHolySpiritOvershadowing :=
    B.annunciation.conceptionPromisedByHolySpiritOvershadowing = true
  spiritMissionConjoinedAndOrderedToSon :=
    B.union.trinity.spirates B.union.trinity.father B.union.trinity.son B.union.trinity.holySpirit
  spiritSanctifiesAndFecundatesMarysWomb :=
    B.annunciation.spiritSanctifiesAndFecundatesMarysWomb = true
  anointingManifestedTo := B.annunciation.anointingManifestedTo
  anointedMessiahFromFirstHumanInstant := B.annunciation.christMessiahFromConceptionBeginnings = true
  progressiveManifestationThroughMinistry :=
    ∀ s : ChristAnointingWitnessStage, B.annunciation.anointingManifestedTo s
  marianFaithGroundedInAndIlluminatesChristology :=
    B.annunciation.marianFaithGroundedInAndIlluminatesChristology = true
  eternallyChosenDavidicVirginOfNazareth :=
    B.immaculateFiat.eternalChoiceOfNazarethVirginDavidicForFreeAssent = true
  maternalAssentWilledForLifeLikeEveInDeath :=
    B.immaculateFiat.eternalChoiceOfNazarethVirginDavidicForFreeAssent = true
  prevenientGraceEnablesFreeAssent := B.immaculateFiat.maryGrace.sanctifyingGrace = true
  marianPrivilegeActive := fun _ =>
    B.immaculateFiat.maryGrace.sanctifyingGrace = true ∧
    B.immaculateFiat.maryImmuneFromOriginalSinFromFirstInstant = true ∧
    B.immaculateFiat.exaltedRedemptionWhollyFromSonsMeritsEph1 = true ∧
    B.immaculateFiat.panagiaAllHolyFreeFromPersonalSinLifelong = true
  maryImmuneFromOriginalSinFromFirstInstant :=
    B.immaculateFiat.maryImmuneFromOriginalSinFromFirstInstant = true
  exaltedRedemptionWhollyFromSonsMerits :=
    B.immaculateFiat.exaltedRedemptionWhollyFromSonsMeritsEph1 = true
  chosenInChristBeforeFoundationInLove :=
    B.immaculateFiat.exaltedRedemptionWhollyFromSonsMeritsEph1 = true
  panagiaSpiritFashionedNewCreatureLifelongSinless :=
    B.immaculateFiat.panagiaAllHolyFreeFromPersonalSinLifelong = true
  fiatObedienceWithGodNothingImpossible :=
    B.immaculateFiat.fiatObedienceAct.evaluateObjective = .morallyGood
  wholeheartedSelfGiftServingRedemptionUnderChrist :=
    B.immaculateFiat.fiatObedienceAct.evaluateObjective = .morallyGood
  irenaeusCauseOfSalvationUntiesEvesKnot :=
    B.immaculateFiat.knotUntiedByMarysFaithAndNewEveMotherOfLiving = true
  newEveMotherOfLivingLifeThroughMary :=
    B.immaculateFiat.knotUntiedByMarysFaithAndNewEveMotherOfLiving = true
  elizabethAcclaimsMotherOfMyLord := B.theotokosVirginity.maryTrulyMotherOfGod = true
  conceivedSonIsEternalSecondTrinityPerson :=
    B.union.natureOwner B.union.humanNature = B.union.trinity.son ∧
    B.union.trinity.son ≠ B.union.trinity.father
  maryTrulyMotherOfGodTheotokos := B.theotokosVirginity.maryTrulyMotherOfGod = true
  conceivedSolelyBySpiritWithoutHumanSeed :=
    B.theotokosVirginity.conceivedSolelyBySpiritWithoutHumanSeed = true
  trueDavidicFleshAndDivineSonshipSign := B.union.humanSpec.trueCorporealFlesh = true
  surpassesHumanCapacityFulfillingIsaiahSign :=
    B.theotokosVirginity.surpassesHumanCapacityFulfillingIsaiahSign = true
  resistsMythThesisViaUnbelieverOpposition :=
    B.theotokosVirginity.resistsMythThesisAndLinksMysteriumIncarnationToPascha = true
  nexusMysteriorumIncarnationToPaschaAccessibleToFaith :=
    B.theotokosVirginity.resistsMythThesisAndLinksMysteriumIncarnationToPascha = true
  ignatiusThreeHiddenMysteriesInSilence :=
    B.theotokosVirginity.resistsMythThesisAndLinksMysteriumIncarnationToPascha = true
  virginalStagePreserved := B.theotokosVirginity.virginalStagePreserved
  birthSanctifiedNotDiminishedVirginalIntegrity :=
    B.theotokosVirginity.birthSanctifiedNotDiminishedVirginalIntegrity = true
  liturgyCelebratesAeiparthenos :=
    ∀ s : MarianVirginalStage, B.theotokosVirginity.virginalStagePreserved s
  scripturalBrethrenDenoteCloseRelationsNotOtherChildren :=
    B.theotokosVirginity.scripturalBrethrenDenoteCloseRelationsNotOtherChildren = true
  jamesAndJosephSonsOfOtherMary :=
    B.theotokosVirginity.scripturalBrethrenDenoteCloseRelationsNotOtherChildren = true
  jesusSoleBiologicalSonYetUniversalSpiritualMother :=
    B.spiritualMotherhood.jesusOnlyPhysicalSonYetSpiritualMotherOfAllRedeemed = true
  spiritualMotherhoodCooperatingInFormation :=
    B.spiritualMotherhood.jesusOnlyPhysicalSonYetSpiritualMotherOfAllRedeemed = true
  dualFittingnessAxisDiscerned := B.spiritualMotherhood.fittingnessAxisGrasped
  salvificAxisActive := fun _ =>
    ∀ ax : VirginalFittingnessAxis, B.spiritualMotherhood.fittingnessAxisGrasped ax
  savingReasonsTouchChristAndMarianWelcome :=
    ∀ ax : VirginalFittingnessAxis, B.spiritualMotherhood.fittingnessAxisGrasped ax
  soleDivineFatherhoodAndSonInBothNatures :=
    B.spiritualMotherhood.naturallyDivineSonOfFatherAndHumanSonOfMother = true
  newAdamFilledWithoutMeasureImpartingGraceUponGrace :=
    B.spiritualMotherhood.newCreationLife.isActive = true
  adoptedBirthBySpiritAndPerfectedSpousalVocation :=
    B.spiritualMotherhood.adoptedBirthBySpiritAndPerfectedSpousalVocation = true
  virginitySignsUndoubtingFaithEnablingMotherhood :=
    B.spiritualMotherhood.virginitySignsUndoubtingFaithEnablingMotherhood = true
  augustineBlessedByFaithBeforeFlesh :=
    B.spiritualMotherhood.virginitySignsUndoubtingFaithEnablingMotherhood = true
  maryPerfectTypeOfVirginMotherChurchBaptizing :=
    B.spiritualMotherhood.churchEcclesial.isCanonical = true
  chosenFromDescendantsOfEve := B.chosenFromEveDescendantsAndSC103MostExcellentFruit
  mostExcellentFruitOfRedemptionSC103 := B.chosenFromEveDescendantsAndSC103MostExcellentFruit
  augustineFivefoldGestationAndNursingVirginity :=
    B.augustineSerm186GestationNursingAndTotalHandmaid
  wholeBeingHandmaidOfLord := B.augustineSerm186GestationNursingAndTotalHandmaid
  utteredYesInNameOfAllHumanNature := B.aquinasSThIII30_1YesInNameOfAllHumanNature

/--
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
Every `BlindA.Pillar1.VirginBirth.VirginBirthBodyDoctrine` lifts cleanly to
`CanonicalVirginBirthBody` once `Kernel` grace/freedom reference equality (`490`)
and `LiturgicalPrayerAnchor`/`TypologicalPrefiguration` reception/linkage (`489`)
are verified.
-/
theorem blindA_withCoherence_implies_canonicalBody
    (B : VirginBirthBodyDoctrine)
    (hGraceLink :
      B.immaculateFiat.marianCooperation.grace = B.immaculateFiat.maryGrace ∧
      B.immaculateFiat.marianCooperation.freedom = B.immaculateFiat.maryFreedom)
    (hLit489 :
      B.pastoral.lpa489Anchor.anchor = B.pastoral.pa489Anchor ∧
      B.pastoral.lpa489Anchor.disposesToOpenReception = true ∧
      B.pastoral.typo489Anchor.anchor = B.pastoral.pa489Anchor ∧
      B.pastoral.typo489Anchor.fulfillmentCccIds = [488, 494, 501, 511]) :
    CanonicalVirginBirthBody (blindAToCanonical B) := by
  have hf := B.bodyCoreFlagsHold
  have hAnn := B.annunciation.annunciationFullnessOfTimeDeityBodily
  have hSp := B.annunciation.spiritMissionOrderedToSonAndMaryHumanity
  have hEn := B.immaculateFiat.enrichedFullOfGraceAndSustainedForFreeAssent
  have hSin := B.immaculateFiat.immaculateConceptionPreservedFromOriginalSinByChristMerits
  have hFi := B.immaculateFiat.fiatObedienceOfFaithAndGraceDependentCooperation
  have hTh := B.theotokosVirginity.theotokosMotherOfEternalSonMadeMan
  have hFl := B.theotokosVirginity.conceivedWithoutHumanSeedInTrueDavidicFlesh
  have hSo := B.spiritualMotherhood.soleDivineFatherhoodAndSonshipInBothNatures
  have hNe := B.spiritualMotherhood.newAdamFilledWithoutMeasureImpartingGraceUponGrace
  have hCh := B.spiritualMotherhood.maryPerfectTypeOfVirginMotherChurchBaptizingChildren
  have hpids := B.pastoral.idsExact
  have hFiatInt :
      B.immaculateFiat.fiatObedienceAct.intention.voluntary.isDeliberate = true ∧
      B.immaculateFiat.fiatObedienceAct.intention.voluntary.allEndsGood = true := by
    have hi := hFi.2.1
    simp only [MoralAct.isIntegralGood, MoralIntention.isGood, Bool.and_eq_true] at hi
    have hdel : B.immaculateFiat.fiatObedienceAct.intention.voluntary.isDeliberate = true := by
      have hae := hi.1.2
      simp only [VoluntaryIntention.allEndsGood, Bool.and_eq_true] at hae
      exact hae.1
    exact ⟨hdel, hi.1.2⟩
  have hMarActive : (blindAToCanonical B).marianSupernaturalLife.isActive = true := by
    simp [blindAToCanonical, SupernaturalLife.isActive, hEn.1, hEn.2.1]
  exact
    { kernelCoherence :=
        ⟨rfl, hAnn.1, hAnn.2.1, hAnn.2.2, hSin.1, rfl, hGraceLink.1, hGraceLink.2⟩
      annunciationAndSpiritConception :=
        ⟨hAnn.1, hf.1, hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2,
         hSp.2.1, hf.2.1,
         B.annunciation.anointedChristFromFirstInstantManifestedProgressively,
         hf.2.2.1, B.annunciation.anointedChristFromFirstInstantManifestedProgressively,
         hf.2.2.2.1⟩
      predestinationGraceAndImmaculate :=
        ⟨hf.2.2.2.2.1, hf.2.2.2.2.1, hEn.1, hEn.1, hEn.2.1, hMarActive,
         hEn.2.2.1, hEn.2.2.2.1, hEn.2.2.2.2,
         fun _ => ⟨hEn.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩,
         hSin.2.1, hSin.2.2,
         hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩
      fiatAndNewEveDeontic :=
        ⟨hFi.2.2.1, hFi.2.2.1,
         hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
         hFiatInt.1, hFiatInt.2, hFi.1, hFi.2.1, hFi.2.2.1,
         hFi.2.2.2.1, hFi.2.2.2.2⟩
      theotokosAndPerpetualVirginity :=
        ⟨hf.2.2.2.2.2.2.2.2.2.1,
         ⟨hTh.1, hTh.2.2.2⟩,
         hf.2.2.2.2.2.2.2.2.2.1,
         hTh.1, hTh.2.1, hTh.2.2.1, hTh.2.2.2,
         (by intro h; cases h),
         hFl.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.1,
         hFl.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         B.theotokosVirginity.perpetualVirginityInPartuAndAeiparthenos,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         B.theotokosVirginity.perpetualVirginityInPartuAndAeiparthenos,
         (by intro h; cases h),
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      spiritualMotherhoodAndEcclesialType :=
        ⟨(by intro h; cases h),
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         B.spiritualMotherhood.bothFittingnessAxesDiscernedByFaith,
         fun _ => B.spiritualMotherhood.bothFittingnessAxesDiscernedByFaith,
         B.spiritualMotherhood.bothFittingnessAxesDiscernedByFaith,
         hSo.2.2.1, hSo.2.2.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hNe.1, hNe.2, hNe.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hCh.1, hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
      pastoralAnchorsIntact :=
        ⟨hpids.1, B.pastoral.pa489Anchor.isPastoral,
         B.pastoral.pa489Anchor.matches_node_id.trans hpids.1,
         B.pastoral.pa489Anchor.span_bounded.2,
         hLit489.1, hLit489.2.1, hLit489.2.2.1, hLit489.2.2.2,
         fun fig => B.pastoral.allFiguresPrepared (covenantFigBToA fig),
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthSystem`.
-/
def toBlindBSystem
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    VirginBirthSystem where
  trinity := M.union.trinity
  hypostaticUnion := M.union
  ordinaryFallenTransmission := M.ordinaryFallenTransmission
  marianGrace := M.marianGrace
  marianSupernaturalLife := M.marianSupernaturalLife
  marianFreedom := M.marianFreedom
  marianCooperation := M.marianCooperation
  fiatIntention := M.fiatIntention
  fiatObedienceAct := M.fiatObedienceAct
  eveDisbeliefAct := M.eveDisbeliefDisobedienceAct
  pastoralAnchorAnawim489 := M.pastoral489
  prayerAnchorAnawim489 := M.liturgical489
  HumanMotherSubject := M.HumanMotherSubject
  maryVirginMother := M.maryVirginMother
  otherMaryMotherOfJames := M.otherMaryMotherOfJames
  mothersDistinct := hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  PaternalPrinciple := M.PaternalPrinciple
  eternalDivineFather := M.eternalDivineFather
  earthlyHumanSeed := M.earthlyHumanSeed
  paternalPrinciplesDistinct := hBody.theotokosAndPerpetualVirginity.2.2.2.2.2.2.2.1
  MaternalFilialScope := M.MaternalFilialScope
  uniqueBiologicalSonJesus := M.uniqueBiologicalSonJesus
  spiritualFaithfulBrethren := M.spiritualFaithfulBrethren
  biologicalAndSpiritualFiliationDistinct := hBody.spiritualMotherhoodAndEcclesialType.1
  annunciationInauguratesFullnessOfTime := M.annunciationFullnessOfTimeDeityBodily
  bodilyFullnessOfDeityConceivedBySpirit := M.conceptionPromisedByHolySpiritOvershadowing
  spiritMissionConjoinedAndOrderedToSon := M.spiritMissionConjoinedAndOrderedToSon
  spiritSanctifiesWombDrawingHumanityFromMary := M.spiritSanctifiesAndFecundatesMarysWomb
  anointedMessiahFromFirstHumanInstant := M.anointedMessiahFromFirstHumanInstant
  progressiveManifestationThroughMinistry := M.progressiveManifestationThroughMinistry
  marianFaithGroundedInAndIlluminesChristology := M.marianFaithGroundedInAndIlluminatesChristology
  eternallyChosenDavidicVirginOfNazareth := M.eternallyChosenDavidicVirginOfNazareth
  maternalAssentWilledForComingOfLife := M.maternalAssentWilledForLifeLikeEveInDeath
  oldCovenantFigureActive := M.oldCovenantFigureActive
  exaltedDaughterOfZionAmongHumble := M.exaltedDaughterOfZionInauguratesNewEconomy
  prevenientGraceEnablesFreeAssent := M.prevenientGraceEnablesFreeAssent
  marianPrivilegeActive := M.marianPrivilegeActive
  preservedImmuneFromOriginalSinAtConception := M.maryImmuneFromOriginalSinFromFirstInstant
  redeemedInExaltedModeByChristsMerits := M.exaltedRedemptionWhollyFromSonsMerits
  chosenInChristBeforeFoundationInLove := M.chosenInChristBeforeFoundationInLove
  panagiaAllHolyFreeFromPersonalSinLifelong := M.panagiaSpiritFashionedNewCreatureLifelongSinless
  fiatObedienceOfFaithWithGodNothingImpossible := M.fiatObedienceWithGodNothingImpossible
  wholeheartedSelfGiftServingRedemptionUnderChrist :=
    M.wholeheartedSelfGiftServingRedemptionUnderChrist
  irenaeusCauseOfSalvationUntiesEvesKnot := M.irenaeusCauseOfSalvationUntiesEvesKnot
  newEveMotherOfLivingLifeThroughMary := M.newEveMotherOfLivingLifeThroughMary
  elizabethAcclaimsMotherOfMyLord := M.elizabethAcclaimsMotherOfMyLord
  conceivedSonIsEternalSecondTrinityPerson := M.conceivedSonIsEternalSecondTrinityPerson
  maryTrulyMotherOfGodTheotokos := M.maryTrulyMotherOfGodTheotokos
  conceivedSolelyBySpiritWithoutHumanSeed := M.conceivedSolelyBySpiritWithoutHumanSeed
  trueDavidicFleshAndDivineSonshipSign := M.trueDavidicFleshAndDivineSonshipSign
  exceedsHumanCapacityFulfillsIsaiah := M.surpassesHumanCapacityFulfillingIsaiahSign
  unbelieverMockeryRefutesPaganMythHypothesis := M.resistsMythThesisViaUnbelieverOpposition
  nexusMysteriorumAccessibleToFaith := M.nexusMysteriorumIncarnationToPaschaAccessibleToFaith
  ignatiusThreeHiddenMysteriesInSilence := M.ignatiusThreeHiddenMysteriesInSilence
  virginityPhaseActive := fun p => M.virginalStagePreserved (virginalPhaseBToA p)
  birthSanctifiedNotDiminishedIntegrity := M.birthSanctifiedNotDiminishedVirginalIntegrity
  liturgyCelebratesAeiparthenos := M.liturgyCelebratesAeiparthenos
  brothersOfJesusDenoteCloseKinship := M.scripturalBrethrenDenoteCloseRelationsNotOtherChildren
  jamesAndJosephSonsOfOtherMary := M.jamesAndJosephSonsOfOtherMary
  jesusSoleBiologicalSonOfMary := M.jesusSoleBiologicalSonYetUniversalSpiritualMother
  spiritualMotherhoodCooperatingInFormation := M.spiritualMotherhoodCooperatingInFormation
  savingReasonsTouchChristAndMarianWelcome := M.savingReasonsTouchChristAndMarianWelcome
  fittingnessAxisActive := M.salvificAxisActive
  onlyGodAsFatherProperlyInBothNatures := M.soleDivineFatherhoodAndSonInBothNatures
  newAdamFilledWithSpiritWithoutMeasure := M.newAdamFilledWithoutMeasureImpartingGraceUponGrace
  graceUponGraceFromHeadToRedeemed := M.newAdamFilledWithoutMeasureImpartingGraceUponGrace
  virginalAdoptionBornNotOfFleshButGod := M.adoptedBirthBySpiritAndPerfectedSpousalVocation
  spousalHumanVocationFulfilledInMary := M.adoptedBirthBySpiritAndPerfectedSpousalVocation
  virginitySignOfUnadulteratedFaith := M.virginitySignsUndoubtingFaithEnablingMotherhood
  augustineBlessedByFaithBeforeFlesh := M.augustineBlessedByFaithBeforeFlesh
  symbolAndPerfectRealizationOfChurch := M.maryPerfectTypeOfVirginMotherChurchBaptizing
  churchVirginMotherGeneratesBaptismalChildren := M.maryPerfectTypeOfVirginMotherChurchBaptizing
  chosenFromDescendantsOfEve := M.chosenFromDescendantsOfEve
  mostExcellentFruitOfRedemptionSC103 := M.mostExcellentFruitOfRedemptionSC103
  augustineFourfoldVirginityFormula := M.augustineFivefoldGestationAndNursingVirginity
  wholeBeingHandmaidOfLord := M.wholeBeingHandmaidOfLord
  utteredYesInNameOfAllHumanNature := M.utteredYesInNameOfAllHumanNature

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Any `(M, hBody)` directly satisfies Blind Track B's `VirginBirthBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    VirginBirthBody (toBlindBSystem M hBody) := by
  have hk := hBody.kernelCoherence
  have ha := hBody.annunciationAndSpiritConception
  have hp := hBody.predestinationGraceAndImmaculate
  have hf := hBody.fiatAndNewEveDeontic
  have ht := hBody.theotokosAndPerpetualVirginity
  have hs := hBody.spiritualMotherhoodAndEcclesialType
  have hpa := hBody.pastoralAnchorsIntact
  have hOwnHum :
      (toBlindBSystem M hBody).hypostaticUnion.natureOwner
        (toBlindBSystem M hBody).hypostaticUnion.humanNature =
        (toBlindBSystem M hBody).hypostaticUnion.trinity.son :=
    ht.2.2.2.1
  have hSonOusia :
      (toBlindBSystem M hBody).hypostaticUnion.trinity.ousiaOf
        (toBlindBSystem M hBody).hypostaticUnion.trinity.son =
        (toBlindBSystem M hBody).hypostaticUnion.trinity.godOusia :=
    ht.2.2.2.2.2.1
  have hFlesh :
      (toBlindBSystem M hBody).hypostaticUnion.humanSpec.trueCorporealFlesh = true :=
    ha.2.2.2.2.1
  exact
    { spiritConception :=
        { annunciationFullnessOfTime := ⟨ha.1, ha.2.1⟩
          conjoinedSpiritMission := ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩
          messianicAnointingFromConception := ⟨ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1⟩
          christologicalMarianReciprocity := ha.2.2.2.2.2.2.2.2.2.2.2
          predestinedFreeMaternalAssent := ⟨hp.1, hp.2.1⟩ }
      immaculateAndTheotokos :=
        { kernelCoherence := ⟨rfl, hk.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2⟩
          prevenientFullnessOfGrace := ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
          immaculateConceptionDogma :=
            ⟨hp.2.2.2.2.2.2.2.2.2.1,
             hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          christocentricHolinessFromFirstInstant := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          panagiaLifelongSinlessness := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          marianFiatAndNewEveObedience :=
            ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
             hp.2.2.2.2.2.2.2.2.1,
             hf.2.2.2.2.1, hf.2.2.2.2.2.1,
             hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
             hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2⟩
          ephesusTheotokosConfession := ⟨ht.1, ht.2.1, ht.2.2.1, hOwnHum, hSonOusia⟩ }
      perpetualVirginity :=
        { conceivedWithoutHumanSeed :=
            ⟨ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, hFlesh⟩
          isaianProphecyFulfillment := ht.2.2.2.2.2.2.2.2.2.2.2.1
          historicityAndMysteryConnection :=
            ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          perpetualVirginityAeiparthenos :=
            ⟨fun p => ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (virginalPhaseBToA p),
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          kinshipExegesisDistinctMothers :=
            ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
             ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
      spiritualMotherhood :=
        { soleSonAndUniversalSpiritualMaternity := ⟨hs.2.1, hs.2.2.1, hs.1⟩
          savingReasonsInFaith := ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.1⟩
          absoluteDivineFatherhood := hs.2.2.2.2.2.2.2.2.1
          newAdamSpiritFullness := ⟨hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1⟩
          virginalAdoptionAndSpousalVocation :=
            ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          faithPrecedesFleshConception :=
            ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          ecclesialVirginMotherArchetype :=
            ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
      pastoralAnchor :=
        { anchor489Valid :=
            ⟨hpa.1, hpa.2.1, M.pastoral489.validNode, M.pastoral489.validSpan,
             hpa.2.2.2.2.1, hpa.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2⟩ } }

/-- Lift `BlindB.Pillar1.VirginBirth.VirginBirthSystem` into `CanonicalVirginBirthModel`. -/
def blindBToCanonical
    (S : VirginBirthSystem)
    (churchEcclesial : EcclesialCommunion)
    (baptismalRebirthCfg : SacramentalConfig) :
    CanonicalVirginBirthModel where
  HumanMotherSubject := S.HumanMotherSubject
  maryVirginMother := S.maryVirginMother
  otherMaryMotherOfJames := S.otherMaryMotherOfJames
  PaternalPrinciple := S.PaternalPrinciple
  eternalDivineFather := S.eternalDivineFather
  earthlyHumanSeed := S.earthlyHumanSeed
  MaternalFilialScope := S.MaternalFilialScope
  uniqueBiologicalSonJesus := S.uniqueBiologicalSonJesus
  spiritualFaithfulBrethren := S.spiritualFaithfulBrethren
  trinity := S.trinity
  union := S.hypostaticUnion
  ordinaryFallenTransmission := S.ordinaryFallenTransmission
  marianGrace := S.marianGrace
  marianSupernaturalLife := S.marianSupernaturalLife
  marianFreedom := S.marianFreedom
  marianCooperation := S.marianCooperation
  fiatIntention := S.fiatIntention
  fiatObedienceAct := S.fiatObedienceAct
  eveDisbeliefDisobedienceAct := S.eveDisbeliefAct
  churchEcclesial := churchEcclesial
  baptismalRebirthCfg := baptismalRebirthCfg
  newCreationLife := S.marianSupernaturalLife
  pastoral489 := S.pastoralAnchorAnawim489
  liturgical489 := S.prayerAnchorAnawim489
  typo489 :=
    { anchor := S.pastoralAnchorAnawim489
      figureKind := .petitionaryPrayer
      fulfillmentCccIds := [488, 494, 501, 511]
      fulfillmentIdsValid := rfl }
  oldCovenantFigureActive := S.oldCovenantFigureActive
  exaltedDaughterOfZionInauguratesNewEconomy := S.exaltedDaughterOfZionAmongHumble
  annunciationFullnessOfTimeDeityBodily := S.annunciationInauguratesFullnessOfTime
  conceptionPromisedByHolySpiritOvershadowing := S.bodilyFullnessOfDeityConceivedBySpirit
  spiritMissionConjoinedAndOrderedToSon := S.spiritMissionConjoinedAndOrderedToSon
  spiritSanctifiesAndFecundatesMarysWomb := S.spiritSanctifiesWombDrawingHumanityFromMary
  anointingManifestedTo := fun _ => S.progressiveManifestationThroughMinistry
  anointedMessiahFromFirstHumanInstant := S.anointedMessiahFromFirstHumanInstant
  progressiveManifestationThroughMinistry := S.progressiveManifestationThroughMinistry
  marianFaithGroundedInAndIlluminatesChristology := S.marianFaithGroundedInAndIlluminesChristology
  eternallyChosenDavidicVirginOfNazareth := S.eternallyChosenDavidicVirginOfNazareth
  maternalAssentWilledForLifeLikeEveInDeath := S.maternalAssentWilledForComingOfLife
  prevenientGraceEnablesFreeAssent := S.prevenientGraceEnablesFreeAssent
  marianPrivilegeActive := S.marianPrivilegeActive
  maryImmuneFromOriginalSinFromFirstInstant := S.preservedImmuneFromOriginalSinAtConception
  exaltedRedemptionWhollyFromSonsMerits := S.redeemedInExaltedModeByChristsMerits
  chosenInChristBeforeFoundationInLove := S.chosenInChristBeforeFoundationInLove
  panagiaSpiritFashionedNewCreatureLifelongSinless := S.panagiaAllHolyFreeFromPersonalSinLifelong
  fiatObedienceWithGodNothingImpossible := S.fiatObedienceOfFaithWithGodNothingImpossible
  wholeheartedSelfGiftServingRedemptionUnderChrist :=
    S.wholeheartedSelfGiftServingRedemptionUnderChrist
  irenaeusCauseOfSalvationUntiesEvesKnot := S.irenaeusCauseOfSalvationUntiesEvesKnot
  newEveMotherOfLivingLifeThroughMary := S.newEveMotherOfLivingLifeThroughMary
  elizabethAcclaimsMotherOfMyLord := S.elizabethAcclaimsMotherOfMyLord
  conceivedSonIsEternalSecondTrinityPerson := S.conceivedSonIsEternalSecondTrinityPerson
  maryTrulyMotherOfGodTheotokos := S.maryTrulyMotherOfGodTheotokos
  conceivedSolelyBySpiritWithoutHumanSeed := S.conceivedSolelyBySpiritWithoutHumanSeed
  trueDavidicFleshAndDivineSonshipSign := S.trueDavidicFleshAndDivineSonshipSign
  surpassesHumanCapacityFulfillingIsaiahSign := S.exceedsHumanCapacityFulfillsIsaiah
  resistsMythThesisViaUnbelieverOpposition := S.unbelieverMockeryRefutesPaganMythHypothesis
  nexusMysteriorumIncarnationToPaschaAccessibleToFaith := S.nexusMysteriorumAccessibleToFaith
  ignatiusThreeHiddenMysteriesInSilence := S.ignatiusThreeHiddenMysteriesInSilence
  virginalStagePreserved := fun s => S.virginityPhaseActive (virginalPhaseAToB s)
  birthSanctifiedNotDiminishedVirginalIntegrity := S.birthSanctifiedNotDiminishedIntegrity
  liturgyCelebratesAeiparthenos := S.liturgyCelebratesAeiparthenos
  scripturalBrethrenDenoteCloseRelationsNotOtherChildren := S.brothersOfJesusDenoteCloseKinship
  jamesAndJosephSonsOfOtherMary := S.jamesAndJosephSonsOfOtherMary
  jesusSoleBiologicalSonYetUniversalSpiritualMother := S.jesusSoleBiologicalSonOfMary
  spiritualMotherhoodCooperatingInFormation := S.spiritualMotherhoodCooperatingInFormation
  dualFittingnessAxisDiscerned := fun _ => S.savingReasonsTouchChristAndMarianWelcome
  salvificAxisActive := S.fittingnessAxisActive
  savingReasonsTouchChristAndMarianWelcome := S.savingReasonsTouchChristAndMarianWelcome
  soleDivineFatherhoodAndSonInBothNatures := S.onlyGodAsFatherProperlyInBothNatures
  newAdamFilledWithoutMeasureImpartingGraceUponGrace := S.newAdamFilledWithSpiritWithoutMeasure
  adoptedBirthBySpiritAndPerfectedSpousalVocation := S.virginalAdoptionBornNotOfFleshButGod
  virginitySignsUndoubtingFaithEnablingMotherhood := S.virginitySignOfUnadulteratedFaith
  augustineBlessedByFaithBeforeFlesh := S.augustineBlessedByFaithBeforeFlesh
  maryPerfectTypeOfVirginMotherChurchBaptizing := S.symbolAndPerfectRealizationOfChurch
  chosenFromDescendantsOfEve := S.chosenFromDescendantsOfEve
  mostExcellentFruitOfRedemptionSC103 := S.mostExcellentFruitOfRedemptionSC103
  augustineFivefoldGestationAndNursingVirginity := S.augustineFourfoldVirginityFormula
  wholeBeingHandmaidOfLord := S.wholeBeingHandmaidOfLord
  utteredYesInNameOfAllHumanNature := S.utteredYesInNameOfAllHumanNature

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Blind Track B (`VirginBirthBody S`) lifts cleanly to `CanonicalVirginBirthBody`
when paired with Track A's `EcclesialCommunion` and Baptismal `SacramentalConfig` (`507`)
plus `adoptedFilialStatus = true` (`504`).
-/
theorem blindB_withEcclesialAndBaptism_implies_canonicalBody
    (S : VirginBirthSystem) (hB : VirginBirthBody S)
    (churchEcclesial : EcclesialCommunion)
    (baptismalRebirthCfg : SacramentalConfig)
    (hEccl :
      churchEcclesial.isCanonical = true ∧
      baptismalRebirthCfg.sacrament = .baptism ∧
      baptismalRebirthCfg.isValid = true ∧
      baptismalRebirthCfg.form.trinitarianInvocation = true)
    (hAdopt : S.marianSupernaturalLife.adoptedFilialStatus = true) :
    CanonicalVirginBirthBody (blindBToCanonical S churchEcclesial baptismalRebirthCfg) := by
  have hk := hB.immaculateAndTheotokos.kernelCoherence
  have hsc := hB.spiritConception
  have hit := hB.immaculateAndTheotokos
  have hpv := hB.perpetualVirginity
  have hsm := hB.spiritualMotherhood
  have hpa := hB.pastoralAnchor.anchor489Valid
  have hUnionBits :
      S.hypostaticUnion.divineSpec.isCanonical = true ∧
      S.hypostaticUnion.humanSpec.isCanonical = true ∧
      S.hypostaticUnion.humanSpec.assumedRationalSoul = true ∧
      S.hypostaticUnion.humanSpec.composition.hasMaterialBody = true := by
    have hc := hk.2.1
    simp only [HypostaticUnion.isCanonical, Bool.and_eq_true] at hc
    have hdiv := hc.1.1.1.1.1.1.1.1
    have hhum := hc.1.1.1.1.1.1.1.2
    have hhum2 := hhum
    simp only [HumanNature.isCanonical, Bool.and_eq_true] at hhum2
    have hcomp := hhum2.1.1.1
    simp only [CompositeHumanNature.isCanonical, Bool.and_eq_true] at hcomp
    exact ⟨hdiv, hhum, hhum2.1.1.2, hcomp.1.1.1.1.1.1.1.1.1.2⟩
  have hSinBits :
      S.ordinaryFallenTransmission.deprivedOfOriginalHolinessAndJustice = true ∧
      S.ordinaryFallenTransmission.createdNatureRemainsGood = true :=
    let hpr := originalSin_privation_preserves_nature_goodness S.ordinaryFallenTransmission hk.2.2.1
    ⟨hpr.1, hpr.2.1⟩
  have hCoopBits :
      S.marianFreedom.isAuthenticExercise = true ∧
      S.marianCooperation.precedingDivineInitiative = true := by
    have hcm := hit.marianFiatAndNewEveObedience.2.2.2.2.1
    simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hcm
    rw [hk.2.2.2.2.2] at hcm
    exact ⟨hcm.1.1.2, hcm.1.1.1.1.1⟩
  have hFiatGood : S.fiatObedienceAct.evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective,
      hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.1,
      hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.2.1]
  have hTri :
      S.hypostaticUnion.trinity.holySpirit ≠ S.hypostaticUnion.trinity.son ∧
      S.hypostaticUnion.trinity.son ≠ S.hypostaticUnion.trinity.father := by
    have h3 := S.hypostaticUnion.trinity.threeDistinctHypostases
    exact ⟨h3.2.1.symm, h3.1.symm⟩
  exact
    { kernelCoherence :=
        ⟨hk.1, hk.2.1, hUnionBits.1, hUnionBits.2.1, hk.2.2.1,
         hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩
      annunciationAndSpiritConception :=
        ⟨hsc.annunciationFullnessOfTime.1, hsc.annunciationFullnessOfTime.2,
         hTri.1, S.hypostaticUnion.trinity.onePrincipleSpiration,
         hpv.conceivedWithoutHumanSeed.2.2.2, hUnionBits.2.2.2,
         hsc.conjoinedSpiritMission.1, hsc.conjoinedSpiritMission.2,
         fun _ => hsc.messianicAnointingFromConception.2,
         hsc.messianicAnointingFromConception.1,
         hsc.messianicAnointingFromConception.2,
         hsc.christologicalMarianReciprocity⟩
      predestinationGraceAndImmaculate :=
        ⟨hsc.predestinedFreeMaternalAssent.1, hsc.predestinedFreeMaternalAssent.2,
         hit.prevenientFullnessOfGrace.1,
         hit.prevenientFullnessOfGrace.2.1,
         hit.prevenientFullnessOfGrace.2.2.1,
         hit.prevenientFullnessOfGrace.2.2.2,
         hCoopBits.1, hCoopBits.2,
         hit.marianFiatAndNewEveObedience.2.2.2.2.1,
         hit.immaculateConceptionDogma.1,
         hSinBits.1, hSinBits.2,
         hit.immaculateConceptionDogma.2.1,
         hit.immaculateConceptionDogma.2.2,
         hit.christocentricHolinessFromFirstInstant,
         hit.panagiaLifelongSinlessness⟩
      fiatAndNewEveDeontic :=
        ⟨hit.marianFiatAndNewEveObedience.1,
         hit.marianFiatAndNewEveObedience.2.1,
         hit.marianFiatAndNewEveObedience.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.2.1,
         hFiatGood,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.2.2.1,
         hit.marianFiatAndNewEveObedience.2.2.2.2.2.2.2.2.2.2⟩
      theotokosAndPerpetualVirginity :=
        ⟨hit.ephesusTheotokosConfession.1,
         hit.ephesusTheotokosConfession.2.1,
         hit.ephesusTheotokosConfession.2.2.1,
         hit.ephesusTheotokosConfession.2.2.2.1,
         S.hypostaticUnion.divineNatureOwnedBySon,
         hit.ephesusTheotokosConfession.2.2.2.2,
         hTri.2,
         S.paternalPrinciplesDistinct,
         hUnionBits.2.2.1,
         hpv.conceivedWithoutHumanSeed.1,
         hpv.conceivedWithoutHumanSeed.2.1,
         hpv.isaianProphecyFulfillment,
         hpv.historicityAndMysteryConnection.1,
         hpv.historicityAndMysteryConnection.2.1,
         hpv.historicityAndMysteryConnection.2.2,
         fun s => hpv.perpetualVirginityAeiparthenos.1 (virginalPhaseAToB s),
         hpv.perpetualVirginityAeiparthenos.2.1,
         hpv.perpetualVirginityAeiparthenos.2.2,
         S.mothersDistinct,
         hpv.kinshipExegesisDistinctMothers.1,
         hpv.kinshipExegesisDistinctMothers.2.1⟩
      spiritualMotherhoodAndEcclesialType :=
        ⟨S.biologicalAndSpiritualFiliationDistinct,
         hsm.soleSonAndUniversalSpiritualMaternity.1,
         hsm.soleSonAndUniversalSpiritualMaternity.2.1,
         fun _ => hsm.savingReasonsInFaith.1,
         hsm.savingReasonsInFaith.2,
         hsm.savingReasonsInFaith.1,
         S.hypostaticUnion.trinity.proprietiesMatch.2.1,
         S.hypostaticUnion.trinity.fatherGeneratesSon,
         hsm.absoluteDivineFatherhood,
         hit.prevenientFullnessOfGrace.2.2.2,
         hAdopt,
         hsm.newAdamSpiritFullness.1,
         hsm.virginalAdoptionAndSpousalVocation.1,
         hsm.faithPrecedesFleshConception.1,
         hsm.faithPrecedesFleshConception.2,
         hsm.ecclesialVirginMotherArchetype.1,
         hEccl.1, hEccl.2.1, hEccl.2.2.1, hEccl.2.2.2⟩
      pastoralAnchorsIntact :=
        ⟨hpa.1, hpa.2.1,
         S.pastoralAnchorAnawim489.matches_node_id.trans hpa.1,
         S.pastoralAnchorAnawim489.span_bounded.2,
         hpa.2.2.2.2.1, hpa.2.2.2.2.2.1, rfl, rfl,
         hpa.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `4` *In Brief* propositions (`CCC 508..511`)
between `CanonicalVirginBirthModel` and `BlindA.Pillar1.VirginBirth`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief508 M ↔ FormalCCC.BlindA.Pillar1.VirginBirth.InBrief508 A) ∧
    (InBrief509 M ↔ FormalCCC.BlindA.Pillar1.VirginBirth.InBrief509 A) ∧
    (InBrief510 M ↔ FormalCCC.BlindA.Pillar1.VirginBirth.InBrief510 A) ∧
    (InBrief511 M ↔ FormalCCC.BlindA.Pillar1.VirginBirth.InBrief511 A) := by
  intro A
  have hc08 := body_directly_entails_inBrief508_core M hBody
  have hc10 := body_directly_entails_inBrief510_core M hBody
  have hc11 := body_directly_entails_inBrief511_core M hBody
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2.1, rfl, rfl, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc08.1, hc08.2.1, hc08.2.2.1, hc08.2.2.2.1, hc08.2.2.2.2,
        h.chosenFromEveImmaculateAndLifelongSinless.2.2.2.2.1,
        h.chosenFromEveImmaculateAndLifelongSinless.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.VirginBirth.body_directly_entails_inBrief509 A
    · intro _
      exact body_directly_entails_inBrief509 M hBody
  · constructor
    · intro h
      exact ⟨⟨h.1, rfl, h.2.2.1, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc10.1, hc10.2.1, hc10.2.2,
        h.fivefoldAugustinianVirginityAndTotalHandmaid.2.2.2.1,
        h.fivefoldAugustinianVirginityAndTotalHandmaid.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.2.1, h.1, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc11.1, hc11.2.1, hc11.2.2,
        h.freeFaithObedienceInNameOfAllHumanNature.2.2.2⟩

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `4` *In Brief* propositions (`CCC 508..511`)
between `CanonicalVirginBirthModel` and `BlindB.Pillar1.VirginBirth`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    let S := toBlindBSystem M hBody
    (InBrief508 M ↔ FormalCCC.BlindB.Pillar1.VirginBirth.InBrief508 S) ∧
    (InBrief509 M ↔ FormalCCC.BlindB.Pillar1.VirginBirth.InBrief509 S) ∧
    (InBrief510 M ↔ FormalCCC.BlindB.Pillar1.VirginBirth.InBrief510 S) ∧
    (InBrief511 M ↔ FormalCCC.BlindB.Pillar1.VirginBirth.InBrief511 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc08 := body_directly_entails_inBrief508_core M hBody
  have hc10 := body_directly_entails_inBrief510_core M hBody
  have hc11 := body_directly_entails_inBrief511_core M hBody
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩
    · intro h
      exact ⟨hc08.1, hc08.2.1, hc08.2.2.1, hc08.2.2.2.1, hc08.2.2.2.2,
        h.1, h.2.2.1⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.VirginBirth.body_entails_inBrief_509 S hBB
    · intro _
      exact body_directly_entails_inBrief509 M hBody
  · constructor
    · intro h
      exact ⟨fun ph => h.1 (virginalPhaseBToA ph), h.2.2.2.1, h.2.2.2.2⟩
    · intro h
      exact ⟨hc10.1, hc10.2.1, hc10.2.2, h.2.1, h.2.2⟩
  · constructor
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
    · intro h
      exact ⟨hc11.1, hc11.2.1, hc11.2.2, h.2.2.1⟩

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Transitive `BlindA ↔ BlindB` equivalence across all `4` *In Brief* summaries
(`CCC 508..511`) mediated by `CanonicalVirginBirthModel`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    (FormalCCC.BlindA.Pillar1.VirginBirth.InBrief508 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief508 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.VirginBirth.InBrief509 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief509 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.VirginBirth.InBrief510 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief510 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.VirginBirth.InBrief511 (toBlindADoctrine M hBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief511 (toBlindBSystem M hBody)) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.symm.trans hB.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.VirginBirth
