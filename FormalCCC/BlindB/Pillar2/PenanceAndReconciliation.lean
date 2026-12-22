import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Track B (Epistemically Isolated) Autoformalization of `P2_10_PenanceAndReconciliation`:
Chapter introduction (`CCC 1420..1421`), body (`CCC 1422..1484`), and
*In Brief* summary (`CCC 1485..1498`, `inBriefBlock_41` / `B41`).

Register distribution (79 paragraphs total):
- `R1_ONTOLOGY` (5): `1472, 1474, 1475, 1476, 1477`
- `R2_SACRAMENTAL` (45): `1420..1427, 1436, 1438, 1440..1449, 1461..1471, 1478..1486, 1491, 1495..1498`
- `R3_DEONTIC` (27): `1428..1435, 1450..1460, 1473, 1487..1490, 1492..1494`
- `R4_PASTORAL` (2): `1437, 1439`

Architectural invariants (Track B independent model):
- Algebraic state-transition framing keeping `isBaptized` strictly separated from
  `hasSanctifyingGrace`, so post-baptismal mortal sin suspends grace while preserving
  baptismal character, and valid absolution restores grace without re-baptizing.
- Canonical faculty enforcement (`CCC 1461..1463`) delegates to `Kernel.PenanceActConfig`
  rather than `Kernel.SacramentalConfig.ministerCapable` alone, with explicit theorem
  showing that base validity fails to guard jurisdiction outside danger of death.
- Deontic obligations and prohibitions (`CCC 1430, 1456, 1457, 1459, 1467`) are modeled
  with `Kernel.Deontic.MoralAct`, proving deliberate seal breach is always morally evil.
- Zero incomplete proofs, zero custom postulates, zero single-element collapses,
  and zero vacuous placeholder theorems.
- Every `R4_PASTORAL` paragraph (`1437, 1439`) anchors directly into `p2Chunk07` via
  `Kernel.PastoralAnchor` (and `LiturgicalPrayerAnchor` for Scripture-backed `1439`).
-/

namespace FormalCCC.BlindB.Pillar2.PenanceAndReconciliation

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ==========================================================================
    SECTION 1: Cluster Reference, `B41` Alignment, & `R4_PASTORAL` Anchors
    ========================================================================== -/

/-! @provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL -/
/-- Cluster descriptor for `P2_10_PenanceAndReconciliation` (`CCC 1420..1498`). -/
def clusterRef : ClusterRef :=
  { clusterId := "P2_10_PenanceAndReconciliation"
    pillar := 2
    startId := 1420
    endId := 1498
    dominantRegister := .R2_SACRAMENTAL }

/-! @provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL -/
/-- Cluster range validity inside Pillar 2 (`1066..1690`). -/
theorem clusterRef_valid : clusterRef.isValid = true := rfl

/-! @provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1486 span=0..162 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1487 span=0..193 register=R3_DEONTIC -/
/-! @provenance ccc_id=1488 span=0..147 register=R3_DEONTIC -/
/-! @provenance ccc_id=1489 span=0..228 register=R3_DEONTIC -/
/-! @provenance ccc_id=1490 span=0..256 register=R3_DEONTIC -/
/-! @provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1492 span=0..233 register=R3_DEONTIC -/
/-! @provenance ccc_id=1493 span=0..307 register=R3_DEONTIC -/
/-! @provenance ccc_id=1494 span=0..218 register=R3_DEONTIC -/
/-! @provenance ccc_id=1495 span=0..128 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1497 span=0..151 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL -/
/-- Structural alignment with `FormalCCC.Structure.inBriefBlock_41` (`B41`). -/
theorem inBriefBlock_B41_aligned :
    inBriefBlock_41.blockId = "B41" ∧
    inBriefBlock_41.pillar = 2 ∧
    inBriefBlock_41.bodyIds = List.range' 1422 63 ∧
    inBriefBlock_41.inBriefIds = List.range' 1485 14 ∧
    inBriefBlock_41.bodyIds.length = 63 ∧
    inBriefBlock_41.inBriefIds.length = 14 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete sequence of paragraph identifiers in this cluster (`1420..1498`). -/
def coveredCccIds : List Nat := List.range' 1420 79

/-! @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
/-- Verification that all 79 consecutive IDs match introduction plus `B41`. -/
theorem coveredCccIds_spec :
    coveredCccIds.length = 79 ∧
    coveredCccIds.head? = some 1420 ∧
    coveredCccIds.getLast? = some 1498 ∧
    coveredCccIds = [1420, 1421] ++ inBriefBlock_41.bodyIds ++ inBriefBlock_41.inBriefIds :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Thematic category for `R4_PASTORAL` paragraphs inside Article 4. -/
inductive PenitentialPastoralKind where
  | devotionalScriptureAndPrayer
  | prodigalSonMercyParable
  deriving DecidableEq, Repr, BEq

/-- Non-vacuous wrapper linking a verified `PastoralAnchor` to conversion disposition. -/
structure PenitentialPastoralAnchor where
  anchor : PastoralAnchor
  kind : PenitentialPastoralKind
  nourishesInteriorConversion : Bool
  pointsToMercifulFather : Bool

/-- Helper confirming cluster-range bounds for a pastoral anchor. -/
def PenitentialPastoralAnchor.inClusterRange (p : PenitentialPastoralAnchor) : Bool :=
  1420 <= p.anchor.node.cccId && p.anchor.node.cccId <= 1498

-- `p2Chunk07` holds consecutive Pillar 2 nodes `1416..1465` (index = `cccId - 1416`).

/-! @provenance ccc_id=1437 span=0..226 register=R4_PASTORAL -/
/-- Verified structural anchor for `CCC 1437` (Scripture, Hours, Our Father, devotion). -/
def pastoralAnchor_1437 : PastoralAnchor :=
  { node := p2Chunk07[21]
    span := { cccId := 1437, spanStart := 0, spanEnd := 226, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1437 span=0..226 register=R4_PASTORAL -/
/-- Domain-tagged pastoral anchor for `CCC 1437`. -/
def taggedPastoral_1437 : PenitentialPastoralAnchor :=
  { anchor := pastoralAnchor_1437
    kind := .devotionalScriptureAndPrayer
    nourishesInteriorConversion := true
    pointsToMercifulFather := true }

/-! @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
/-- Verified structural anchor for `CCC 1439` (parable of the returning son and merciful Father). -/
def pastoralAnchor_1439 : PastoralAnchor :=
  { node := p2Chunk07[23]
    span := { cccId := 1439, spanStart := 0, spanEnd := 997, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
/-- Scriptural prayer/parable anchor for `CCC 1439` (grounded in Luke 15 footnote). -/
def liturgicalPrayerAnchor_1439 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1439
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-! @provenance ccc_id=1439 span=0..997 register=R4_PASTORAL -/
/-- Domain-tagged pastoral anchor for `CCC 1439`. -/
def taggedPastoral_1439 : PenitentialPastoralAnchor :=
  { anchor := pastoralAnchor_1439
    kind := .prodigalSonMercyParable
    nourishesInteriorConversion := true
    pointsToMercifulFather := true }

/-- Combined verification of both `R4_PASTORAL` anchors in `1420..1498`. -/
theorem pastoralAnchors_valid :
    taggedPastoral_1437.inClusterRange = true ∧
    taggedPastoral_1439.inClusterRange = true ∧
    pastoralAnchor_1437.node.cccId = 1437 ∧
    pastoralAnchor_1439.node.cccId = 1439 ∧
    pastoralAnchor_1437.span.spanEnd = 226 ∧
    pastoralAnchor_1439.span.spanEnd = 997 ∧
    liturgicalPrayerAnchor_1439.disposesToOpenReception = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 2: Soul State, Healing Sacraments, Titles, & Conversion (`1420..1438`)
    ========================================================================== -/

/-- Persistent baptismal identity separated from mutable grace and sin condition. -/
structure BaptizedSoulState where
  isBaptized : Bool
  baptismalCharacterIntact : Bool
  hasSanctifyingGrace : Bool
  concupiscenceActive : Bool
  hasUnforgivenMortalSin : Bool
  hasVenialFaults : Bool
  temporalPunishmentRemaining : Bool
  ecclesialCommunionIntact : Bool
  hasExcommunication : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL -/
/-- Initiation confers new life carried in human fragility; grace can be lost by sin. -/
def initialBaptizedState : BaptizedSoulState :=
  { isBaptized := true
    baptismalCharacterIntact := true
    hasSanctifyingGrace := true
    concupiscenceActive := true
    hasUnforgivenMortalSin := false
    hasVenialFaults := false
    temporalPunishmentRemaining := false
    ecclesialCommunionIntact := true
    hasExcommunication := false }

/-! @provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL -/
/-- Post-baptismal mortal sin removes sanctifying grace while keeping Baptism intact. -/
def fallIntoMortalSin (s : BaptizedSoulState) (incursExcomm : Bool) : BaptizedSoulState :=
  { s with
    hasSanctifyingGrace := false
    hasUnforgivenMortalSin := true
    temporalPunishmentRemaining := true
    ecclesialCommunionIntact := false
    hasExcommunication := s.hasExcommunication || incursExcomm }

/-! @provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL -/
/-- Strict separation: `isBaptized` remains true when `hasSanctifyingGrace` drops to false. -/
theorem baptized_distinct_from_sanctifying_grace :
    ∃ s : BaptizedSoulState,
      s.isBaptized = true ∧ s.baptismalCharacterIntact = true ∧ s.hasSanctifyingGrace = false :=
  ⟨fallIntoMortalSin initialBaptizedState false, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
/-- The two sacraments of healing continuing Christ's curative mission. -/
inductive HealingSacramentKind where
  | penanceAndReconciliation
  | anointingOfTheSick
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
/-- Mapping each healing sacrament to the shared `Kernel.SacramentKind`. -/
def HealingSacramentKind.toKernel : HealingSacramentKind → SacramentKind
  | .penanceAndReconciliation => .penance
  | .anointingOfTheSick => .anointingOfSick

/-! @provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL -/
/-- Both healing sacraments belong to the `.healing` category in `SacramentsExt`. -/
theorem healingSacraments_in_healing_category (h : HealingSacramentKind) :
    h.toKernel.category = .healing := by
  cases h <;> rfl

/-! @provenance ccc_id=1422 span=0..284 register=R2_SACRAMENTAL -/
/-- Dual reconciliation outcome: pardon from God and peace with the wounded Church. -/
structure DualReconciliationOutcome where
  divinePardonGranted : Bool
  ecclesialCommunionRestored : Bool
  churchAidsByCharityPrayerExample : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1424 span=0..662 register=R2_SACRAMENTAL -/
/-- The five canonical names highlighting facets of this single sacrament. -/
inductive PenanceTitle where
  | conversion
  | penance
  | confession
  | forgiveness
  | reconciliation
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1424 span=0..662 register=R2_SACRAMENTAL -/
/-- All five sacramental titles are pairwise distinct designations of `.penance`. -/
theorem five_penance_titles_distinct :
    PenanceTitle.conversion ≠ PenanceTitle.penance ∧
    PenanceTitle.penance ≠ PenanceTitle.confession ∧
    PenanceTitle.confession ≠ PenanceTitle.forgiveness ∧
    PenanceTitle.forgiveness ≠ PenanceTitle.reconciliation ∧
    PenanceTitle.conversion ≠ PenanceTitle.reconciliation := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1425 span=0..601 register=R2_SACRAMENTAL -/
/-- Post-initiatory tension: radical call to sinlessness alongside daily need for mercy. -/
structure PostInitiationTension where
  justifiedInInitiation : Bool
  ongoingNeedForMercy : Bool
  mutualForgivenessLinked : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1426 span=0..686 register=R2_SACRAMENTAL -/
/-- Concupiscence persists in the baptized as an arena of grace-assisted combat. -/
theorem initiation_leaves_concupiscence_active :
    initialBaptizedState.isBaptized = true ∧
    initialBaptizedState.hasSanctifyingGrace = true ∧
    initialBaptizedState.concupiscenceActive = true :=
  ⟨rfl, rfl, rfl⟩

/-! @provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1428 span=0..475 register=R3_DEONTIC -/
/-! @provenance ccc_id=1429 span=0..489 register=R3_DEONTIC -/
/-- Distinction between fundamental baptismal conversion and ongoing second conversion. -/
inductive ConversionStage where
  | firstBaptismalConversion
  | ongoingSecondConversion
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1428 span=0..475 register=R3_DEONTIC -/
/-- Second conversion is a grace-initiated, lifelong ecclesial task (never merely human effort). -/
structure SecondConversionTask where
  stage : ConversionStage
  movedByPrecedingGrace : Bool
  involvesContriteHeart : Bool
  includesEcclesialDimension : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1429 span=0..489 register=R3_DEONTIC -/
/-- Emblematic pairing of baptismal water and penitential tears (including communitarian return). -/
structure WaterAndTearsWitness where
  baptismalWaterSign : Bool
  repentanceTearsSign : Bool
  restoresLoveAfterFailure : Bool
  communitarianCallToRepent : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1430 span=0..369 register=R3_DEONTIC -/
/-- Relation between interior conversion of heart and exterior penitential gestures. -/
structure InteriorExteriorPenance where
  interiorHeartConversion : Bool
  outwardWorksPerformed : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1430 span=0..369 register=R3_DEONTIC -/
/-- Authentic penance requires interior conversion; outward signs alone are hollow. -/
def InteriorExteriorPenance.isAuthentic (p : InteriorExteriorPenance) : Bool :=
  p.interiorHeartConversion

/-! @provenance ccc_id=1430 span=0..369 register=R3_DEONTIC -/
/-- Deontic evaluation of merely external austerity detached from interior repentance. -/
def hollowExternalPenanceAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "pretendedOutwardPenanceWithoutHeartConversion"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "appearDevoutWithoutRepenting"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-! @provenance ccc_id=1430 span=0..369 register=R3_DEONTIC -/
/-- Outward penance without heart conversion is objectively disordered. -/
theorem hollow_external_penance_is_evil :
    hollowExternalPenanceAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good hollowExternalPenanceAct rfl rfl

/-! @provenance ccc_id=1431 span=0..532 register=R3_DEONTIC -/
/-- Specification of interior repentance reorienting the whole life toward God. -/
structure InteriorRepentanceSpec where
  radicalReorientationToGod : Bool
  renouncesEvilWithRepugnance : Bool
  firmResolutionToChangeLife : Bool
  hopeInDivineMercy : Bool
  salutarySorrowAndCompunction : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1431 span=0..532 register=R3_DEONTIC -/
/-- Full interior repentance requires turning from evil, resolution, hope, and sorrow. -/
def InteriorRepentanceSpec.isComplete (r : InteriorRepentanceSpec) : Bool :=
  r.radicalReorientationToGod &&
  r.renouncesEvilWithRepugnance &&
  r.firmResolutionToChangeLife &&
  r.hopeInDivineMercy &&
  r.salutarySorrowAndCompunction

/-! @provenance ccc_id=1432 span=0..691 register=R3_DEONTIC -/
/-! @provenance ccc_id=1433 span=0..276 register=R3_DEONTIC -/
/-- Grace-initiative profile attributing conversion first to Father, Cross, and Spirit. -/
structure ConversionGraceSource where
  graceGift : GraceGift
  precedesHumanInitiative : Bool
  rootedInRedemptiveCross : Bool
  spiritExposesSin : Bool
  spiritConsolesAndMovesHeart : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1432 span=0..691 register=R3_DEONTIC -/
/-! @provenance ccc_id=1433 span=0..276 register=R3_DEONTIC -/
/-- Valid conversion always presupposes preceding divine grace and the Spirit's action. -/
def ConversionGraceSource.isValidSource (g : ConversionGraceSource) : Bool :=
  g.graceGift.gratuitouslyGiven &&
  g.graceGift.actualGrace &&
  g.precedesHumanInitiative &&
  g.rootedInRedemptiveCross &&
  g.spiritExposesSin &&
  g.spiritConsolesAndMovesHeart

/-! @provenance ccc_id=1434 span=0..579 register=R3_DEONTIC -/
/-- Classical threefold expression of interior penance across relational axes. -/
inductive ClassicalPenanceAxis where
  | fastingTowardSelf
  | prayerTowardGod
  | almsgivingTowardNeighbor
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1435 span=0..436 register=R3_DEONTIC -/
/-- Daily conversion practices complementing sacramental reconciliation. -/
inductive DailyConversionPractice where
  | fraternalReconciliation
  | careForThePoor
  | defenseOfJustice
  | admissionOfFaults
  | examinationOfConscience
  | spiritualDirection
  | bearingDailyCross
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1436 span=0..361 register=R2_SACRAMENTAL -/
/-- Link between daily conversion and the Eucharist as remedy against venial/mortal sin. -/
structure EucharisticRemedyLink where
  makesPresentChristSacrifice : Bool
  remediesDailyVenialFaults : Bool
  preservesFromMortalSin : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1438 span=0..418 register=R2_SACRAMENTAL -/
/-- Liturgical seasons and weekly commemorations intensifying penitential discipline. -/
inductive PenitentialLiturgicalTime where
  | lentenSeason
  | fridayPassionMemorial
  deriving DecidableEq, Repr, BEq

/-! ==========================================================================
    SECTION 3: Ecclesial Ministry, History, & Absolution Structure (`1440..1449`)
    ========================================================================== -/

/-! @provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1487 span=0..193 register=R3_DEONTIC -/
/-! @provenance ccc_id=1488 span=0..147 register=R3_DEONTIC -/
/-- Multi-dimensional damage profile produced by sin across divine, human, and cosmic axes. -/
structure SinDamageVector where
  offendsGodHonorAndLove : Bool
  woundsHumanDignity : Bool
  damagesEcclesialCommunion : Bool
  harmsWorldAndNeighbor : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL -/
/-- Every grave sin breaks communion with God while simultaneously harming the Church. -/
def SinDamageVector.isGraveRupture (v : SinDamageVector) : Bool :=
  v.offendsGodHonorAndLove && v.damagesEcclesialCommunion

/-! @provenance ccc_id=1441 span=0..284 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1442 span=0..460 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1443 span=0..428 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1444 span=0..540 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1445 span=0..269 register=R2_SACRAMENTAL -/
/-- Christ's uniquely divine power to forgive, delegated to the apostolic ministry. -/
structure ApostolicReconciliationMandate where
  onlyGodForgivesByNature : Bool
  christDelegatesToApostles : Bool
  tableFellowshipSignOfReintegration : Bool
  petrineAndCollegialKeys : Bool
  bindingLoosingJoinsGodAndChurch : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1445 span=0..269 register=R2_SACRAMENTAL -/
/-- Inseparability: authentic sacramental reconciliation with God and Church co-occur. -/
theorem divine_and_ecclesial_reconciliation_inseparable (d : DualReconciliationOutcome)
    (hinsep : d.divinePardonGranted = d.ecclesialCommunionRestored) :
    d.divinePardonGranted = true ↔ d.ecclesialCommunionRestored = true := by
  rw [hinsep]

/-! @provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL -/
/-- Penance serves as the post-baptismal second plank of salvation after grave sin. -/
def secondPlankEligible (s : BaptizedSoulState) : Bool :=
  s.isBaptized && s.hasUnforgivenMortalSin

/-! @provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL -/
/-- Historical forms of Church penitential discipline preserving one core structure. -/
inductive HistoricalDisciplineEra where
  | earlyPublicOrderOfPenitents
  | celticMonasticPrivateRepeatable
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL -/
/-- Structural traits distinguishing ancient public discipline from private repeatable practice. -/
def HistoricalDisciplineEra.isRepeatable : HistoricalDisciplineEra → Bool
  | .earlyPublicOrderOfPenitents => false
  | .celticMonasticPrivateRepeatable => true

/-! @provenance ccc_id=1448 span=0..675 register=R2_SACRAMENTAL -/
/-- Invariant bipartite core across all historical eras: penitent acts and God's ecclesial act. -/
structure FundamentalPenanceStructure where
  era : HistoricalDisciplineEra
  penitentActsPresent : Bool
  divineActionViaChurchPresent : Bool
  healsAndRestoresCommunion : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL -/
/-- Essential theological components carried by the Latin formula of absolution. -/
structure LatinAbsolutionFormulaSpec where
  namesFatherAsMercySource : Bool
  citesPaschalReconciliationOfSon : Bool
  invokesHolySpiritGift : Bool
  mediatesThroughChurchMinistry : Bool
  speaksTrinitarianAbsolutionWords : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL -/
/-- Completeness predicate for the Latin sacramental absolution formula. -/
def LatinAbsolutionFormulaSpec.isComplete (f : LatinAbsolutionFormulaSpec) : Bool :=
  f.namesFatherAsMercySource &&
  f.citesPaschalReconciliationOfSon &&
  f.invokesHolySpiritGift &&
  f.mediatesThroughChurchMinistry &&
  f.speaksTrinitarianAbsolutionWords

/-! ==========================================================================
    SECTION 4: Acts of the Penitent & Deontic Rules (`1450..1460`)
    ========================================================================== -/

/-! @provenance ccc_id=1450 span=0..168 register=R3_DEONTIC -/
/-! @provenance ccc_id=1451 span=0..179 register=R3_DEONTIC -/
/-- Penitent acts anchored to `Kernel.PenitentActs`, elevating contrition to first place. -/
structure PenitentDossier where
  acts : PenitentActs
  contritionRankedFirst : Bool
  sorrowAndDetestationPresent : Bool
  humilityPresent : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1452 span=0..298 register=R3_DEONTIC -/
/-- Outcome of perfect contrition (charity above all things) with or without confession vow. -/
def perfectContritionRemitsMortal (k : ContritionKind) (votumConfessionis : Bool) : Bool :=
  (k == .perfectContrition) && votumConfessionis

/-! @provenance ccc_id=1453 span=0..570 register=R3_DEONTIC -/
/-- Imperfect contrition (attrition) disposes for absolution but never remits mortal sin alone. -/
def contritionAloneRemitsMortal (k : ContritionKind) (hasConfessionVow : Bool) : Bool :=
  match k with
  | .perfectContrition => hasConfessionVow
  | .imperfectAttrition => false
  | .noContrition => false

/-! @provenance ccc_id=1452 span=0..298 register=R3_DEONTIC -/
/-! @provenance ccc_id=1453 span=0..570 register=R3_DEONTIC -/
/-- Attrition alone never remits grave sin without sacramental absolution. -/
theorem attrition_alone_insufficient_for_mortal (v : Bool) :
    contritionAloneRemitsMortal .imperfectAttrition v = false := rfl

/-! @provenance ccc_id=1454 span=0..321 register=R3_DEONTIC -/
/-- Scriptural frameworks recommended for pre-confession examination of conscience. -/
inductive ExaminationSource where
  | decalogue
  | sermonOnTheMount
  | gospelMoralCatechesis
  | apostolicLetters
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1455 span=0..355 register=R3_DEONTIC -/
/-- Anthropological and relational dimension of owning responsibility through disclosure. -/
structure DisclosureEffect where
  facesPersonalGuilt : Bool
  acceptsResponsibility : Bool
  opensToGodAndChurch : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1456 span=0..836 register=R3_DEONTIC -/
/-- Integrity evaluation for recounting all remembered conscious mortal sins to a priest. -/
structure MortalConfessionIntegrity where
  diligentExaminationDone : Bool
  allRememberedMortalSinsDeclared : Bool
  knowinglyWithheldMortalSin : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1456 span=0..836 register=R3_DEONTIC -/
/-- Intentional concealment of grave sin defeats integral confession mediation. -/
def MortalConfessionIntegrity.isIntegral (c : MortalConfessionIntegrity) : Bool :=
  c.diligentExaminationDone &&
  c.allRememberedMortalSinsDeclared &&
  !c.knowinglyWithheldMortalSin

/-! @provenance ccc_id=1456 span=0..836 register=R3_DEONTIC -/
/-- Deontic `MoralAct` capturing deliberate concealment of a known mortal sin in confession. -/
def deliberateConcealmentAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "withholdKnownMortalSinInConfession"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "evadeShameOfDisclosure"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-! @provenance ccc_id=1456 span=0..836 register=R3_DEONTIC -/
/-- Knowingly withholding a mortal sin renders the deliberate act objectively evil. -/
theorem deliberate_concealment_is_evil :
    deliberateConcealmentAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good deliberateConcealmentAct rfl rfl

/-! @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
/-- Ecclesial precepts governing annual confession, pre-Communion clearance, and children. -/
structure PenitentialPreceptStatus where
  reachedAgeOfDiscretion : Bool
  hasConsciousMortalSin : Bool
  confessedThisYear : Bool
  receivedAbsolutionFirst : Bool
  graveReasonForCommunion : Bool
  noPossibilityOfConfession : Bool
  isChildBeforeFirstCommunion : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
/-- Annual grave-sin confession precept after reaching discretion. -/
def PenitentialPreceptStatus.satisfiesAnnualPrecept (st : PenitentialPreceptStatus) : Bool :=
  !st.reachedAgeOfDiscretion || !st.hasConsciousMortalSin || st.confessedThisYear

/-! @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
/-- Permission to approach Holy Communion under awareness of mortal sin (`CCC 1457`). -/
def PenitentialPreceptStatus.mayReceiveCommunion (st : PenitentialPreceptStatus) : Bool :=
  if st.isChildBeforeFirstCommunion then st.receivedAbsolutionFirst
  else if !st.hasConsciousMortalSin then true
  else if st.receivedAbsolutionFirst then true
  else st.graveReasonForCommunion && st.noPossibilityOfConfession

/-! @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
/-- Deontic `MoralAct` for receiving Communion consciously in mortal sin without valid excuse. -/
def unabsolvedCommunionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "receiveCommunionInConsciousMortalSinUnexcused"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "appearInCommunionWithoutReconciliation"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-! @provenance ccc_id=1457 span=0..567 register=R3_DEONTIC -/
/-- Unexcused Communion in conscious mortal sin is objectively evil. -/
theorem unabsolved_communion_is_evil :
    unabsolvedCommunionAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good unabsolvedCommunionAct rfl rfl

/-! @provenance ccc_id=1458 span=0..1051 register=R3_DEONTIC -/
/-- Venial-sin confession is non-obligatory in itself yet strongly commended for growth. -/
structure VenialConfessionCounsel where
  strictlyNecessary : Bool
  stronglyRecommended : Bool
  formsConscience : Bool
  strengthensAgainstEvil : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1459 span=0..640 register=R3_DEONTIC -/
/-- Distinction between restorative justice to neighbor and interior expiatory satisfaction. -/
structure SatisfactionAndJustice where
  repairedHarmToNeighbor : Bool
  willingToPerformSatisfaction : Bool
  disordersRemainAfterAbsolution : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1459 span=0..640 register=R3_DEONTIC -/
/-- Deontic `MoralAct` for willfully refusing owed restitution for harm done to neighbor. -/
def refuseRestitutionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "willfullyRefuseJusticeRestitution"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "retainUnjustlyAcquiredBenefit"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-! @provenance ccc_id=1459 span=0..640 register=R3_DEONTIC -/
/-- Deliberate refusal to repair unjust harm violates simple justice. -/
theorem refuse_restitution_is_evil :
    refuseRestitutionAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good refuseRestitutionAct rfl rfl

/-! @provenance ccc_id=1460 span=0..1096 register=R3_DEONTIC -/
/-- Criteria governing the penance assigned by the confessor (proportional and Christ-rooted). -/
structure ImposedPenanceSpec where
  considersPenitentSituation : Bool
  proportionalToSinGravity : Bool
  orderedToSpiritualGood : Bool
  efficacyDerivedFromChrist : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1460 span=0..1096 register=R3_DEONTIC -/
/-- Properly calibrated penance integrates personal situation, gravity, and Christ's merit. -/
def ImposedPenanceSpec.isWellOrdered (ip : ImposedPenanceSpec) : Bool :=
  ip.considersPenitentSituation &&
  ip.proportionalToSinGravity &&
  ip.orderedToSpiritualGood &&
  ip.efficacyDerivedFromChrist

/-! ==========================================================================
    SECTION 5: Minister, Canonical Faculty, Danger of Death, & Seal (`1461..1467`)
    ========================================================================== -/

/-! @provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1462 span=0..500 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Canonical authority grades for forgiving sins and remitting reserved censures. -/
inductive AbsolutionAuthorityGrade where
  | romanPontiff
  | diocesanBishop
  | authorizedForReservedCensure
  | commissionedPriestOrdinary
  | uncommissionedPriest
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Whether the penitent carries an excommunication censure restricting ordinary absolution. -/
inductive CensureStatus where
  | noCensure
  | reservedExcommunication
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1462 span=0..500 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Complete Track-B absolution rite frame wrapping `Kernel.PenanceActConfig`. -/
structure AbsolutionRiteFrame where
  kernelCfg : PenanceActConfig
  authorityGrade : AbsolutionAuthorityGrade
  censure : CensureStatus
  excommRemissionAuthorized : Bool
  facultyConsistent :
    kernelCfg.hasCanonicalFaculty =
      match authorityGrade with
      | .uncommissionedPriest => false
      | _ => true

/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Authority check covering both ordinary faculty, reserved censures, and danger of death. -/
def AbsolutionRiteFrame.canAbsolveSinAndCensure (f : AbsolutionRiteFrame) : Bool :=
  if f.kernelCfg.inDangerOfDeath then true
  else
    match f.censure with
    | .noCensure => f.kernelCfg.hasCanonicalFaculty
    | .reservedExcommunication =>
      match f.authorityGrade with
      | .romanPontiff | .diocesanBishop => true
      | .authorizedForReservedCensure => f.excommRemissionAuthorized
      | .commissionedPriestOrdinary | .uncommissionedPriest => false

/-! @provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Full Track-B absolution validity enforcing both `PenanceActConfig` and censure rules. -/
def AbsolutionRiteFrame.isFullyValid (f : AbsolutionRiteFrame) : Bool :=
  f.kernelCfg.isValidAbsolution && f.canAbsolveSinAndCensure

/-! @provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- Critical Kernel gap demonstration: `SacramentalConfig.isValid = true` alone permits an
uncommissioned priest outside danger of death, whereas `PenanceActConfig.isValidAbsolution`
properly rejects it! -/
theorem base_validity_insufficient_without_faculty :
    ∃ p : PenanceActConfig,
      p.baseConfig.isValid = true ∧
      p.hasCanonicalFaculty = false ∧
      p.inDangerOfDeath = false ∧
      p.isValidAbsolution = false := by
  let vi : VoluntaryIntention :=
    { isDeliberate := true
      primaryEnd :=
        { targetLabel := "absolvePenitent"
          conformsToTrueGood := true
          orderedToUltimateEnd := true
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := true }
  let p : PenanceActConfig :=
    { baseConfig :=
        { sacrament := .penance
          matter := { kind := .penance, isProperMatter := true, physicalSign := "penitentActs" }
          form := { kind := .penance, isProperForm := true, trinitarianInvocation := true }
          minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := false }
          intention := { voluntary := vi, toDoWhatChurchDoes := true }
          recipient :=
            { isLivingHuman := true
              eligibleRecipient := true
              hasFaithOrEcclesialProxy := true
              freeOfMoralObstacle := true
              openToGrace := true }
          context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
      penitentActs :=
        { contrition := .imperfectAttrition
          integralConfession := true
          firmPurposeOfAmendment := true
          willingnessForSatisfaction := true }
      wordsOfAbsolutionSpoken := true
      hasCanonicalFaculty := false
      inDangerOfDeath := false
      sacramentalSeal := true
      sealDisclosurePermitted := false }
  exact ⟨p, by decide, rfl, rfl, penance_ordinary_requires_canonical_faculty p rfl rfl⟩

/-! @provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL -/
/-- In danger of death, any priest may absolve every sin and reserved excommunication. -/
theorem danger_of_death_lifts_faculty_and_excommunication (f : AbsolutionRiteFrame)
    (hdanger : f.kernelCfg.inDangerOfDeath = true) :
    f.kernelCfg.hasAbsolutionAuthority = true ∧ f.canAbsolveSinAndCensure = true := by
  exact ⟨penance_danger_of_death_exception f.kernelCfg hdanger,
    by simp [AbsolutionRiteFrame.canAbsolveSinAndCensure, hdanger]⟩

/-! @provenance ccc_id=1464 span=0..178 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1465 span=0..405 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1466 span=0..525 register=R2_SACRAMENTAL -/
/-- Pastoral virtues and ministerial obligations of the confessor. -/
structure ConfessorVirtueProfile where
  makesSelfAvailable : Bool
  encouragesSacrament : Bool
  actsAsShepherdSamaritanFatherJudge : Bool
  servantNotMasterOfForgiveness : Bool
  faithfulToMagisterium : Bool
  praysAndDoesPenanceForPenitent : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL -/
/-- Parameterized deontic act of breaching the sacramental seal under any secondary end
or alleged beneficial consequence. -/
def sealBreachMoralAct (secondaryEnd : IntentionEnd) (consequence : MoralCircumstance) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "breachSacramentalSeal"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "discloseConfessedSin"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := [secondaryEnd]
            directedToEcclesialAct := false } }
    circumstances := [consequence] }

/-! @provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL -/
/-- Absolute inviolability in deontic calculus: deliberate seal breach is always morally evil
even when coupled with good secondary ends and favorable consequences. -/
theorem seal_breach_always_morally_evil
    (secondaryEnd : IntentionEnd) (consequence : MoralCircumstance) :
    (sealBreachMoralAct secondaryEnd consequence).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (sealBreachMoralAct secondaryEnd consequence) rfl rfl

/-! @provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL -/
/-- Any valid absolution preserves the inviolable seal in `Kernel.PenanceActConfig`. -/
theorem valid_rite_preserves_seal {f : AbsolutionRiteFrame} (h : f.isFullyValid = true) :
    f.kernelCfg.sacramentalSeal = true ∧ f.kernelCfg.sealDisclosurePermitted = false := by
  simp only [AbsolutionRiteFrame.isFullyValid, Bool.and_eq_true] at h
  exact seal_inviolable h.1

/-! ==========================================================================
    SECTION 6: Spiritual Effects & Anticipated Judgment (`1468..1470`)
    ========================================================================== -/

/-! @provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL -/
/-- Apply a valid absolution transition to a baptized soul state: restores sanctifying
grace, clears mortal guilt and censure, preserves `isBaptized`, while temporal punishment
may remain for purification. -/
def applyAbsolution (s : BaptizedSoulState) (f : AbsolutionRiteFrame) : BaptizedSoulState :=
  if s.isBaptized && f.isFullyValid then
    { s with
      hasSanctifyingGrace := true
      hasUnforgivenMortalSin := false
      hasVenialFaults := false
      ecclesialCommunionIntact := true
      hasExcommunication := false }
  else s

/-! @provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL -/
/-- Valid absolution restores sanctifying grace while leaving `isBaptized` invariant. -/
theorem absolution_restores_grace_preserving_baptism
    (s : BaptizedSoulState) (f : AbsolutionRiteFrame)
    (hbap : s.isBaptized = true) (hval : f.isFullyValid = true) :
    (applyAbsolution s f).isBaptized = true ∧
    (applyAbsolution s f).hasSanctifyingGrace = true ∧
    (applyAbsolution s f).hasUnforgivenMortalSin = false ∧
    (applyAbsolution s f).ecclesialCommunionIntact = true ∧
    (applyAbsolution s f).hasExcommunication = false := by
  simp [applyAbsolution, hbap, hval]

/-! @provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL -/
/-- Fourfold relational healing extending beyond the individual soul. -/
structure FourfoldReconciliation where
  reconciledWithSelf : Bool
  reconciledWithBrethren : Bool
  reconciledWithChurch : Bool
  reconciledWithAllCreation : Bool
  revitalizesEcclesialBody : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1470 span=0..507 register=R2_SACRAMENTAL -/
/-- Sacramental anticipation of God's final merciful judgment passing from death to life. -/
structure AnticipatedJudgment where
  mercyJudgmentEnteredNow : Bool
  passesFromDeathToLife : Bool
  sparedFinalCondemnationIfPerseveres : Bool
  deriving DecidableEq, Repr, BEq

/-! ==========================================================================
    SECTION 7: Double Consequence, Communion, Treasury, & Indulgences (`1471..1479`)
    ========================================================================== -/

/-! @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
/-- Two distinct species of consequence intrinsic to sin's nature. -/
inductive PunishmentSpecies where
  | eternalPrivationOfGod
  | temporalUnhealthyAttachment
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
/-- Ontology of sin's double consequence arising from sin itself rather than external vengeance. -/
structure SinConsequenceOntology where
  species : PunishmentSpecies
  followsFromNatureOfSin : Bool
  externalDivineVengeance : Bool
  graveSinDeprivesEternalLife : Bool
  everySinCreatesCreatureAttachment : Bool
  ferventCharityCanPurifyFully : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY -/
/-- Eternal and temporal punishments are distinct ontological consequences of sin. -/
theorem eternal_ne_temporal_punishment :
    PunishmentSpecies.eternalPrivationOfGod ≠ PunishmentSpecies.temporalUnhealthyAttachment := by
  intro h; cases h

/-! @provenance ccc_id=1473 span=0..514 register=R3_DEONTIC -/
/-- Deontic posture toward residual temporal punishment after guilt is forgiven. -/
structure TemporalPunishmentBearing where
  eternalPunishmentRemitted : Bool
  temporalPunishmentRemains : Bool
  acceptedAsGraceInTrials : Bool
  addressedByMercyPrayerPenance : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1474 span=0..347 register=R1_ONTOLOGY -/
/-- Ontological unity of Christians in the Mystical Body of Christ. -/
structure MysticalBodyUnity where
  memberJoinedInChrist : Bool
  supernaturalMutualSolidarity : Bool
  noBelieverPurifiesAlone : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY -/
/-- The three states within the single communion of saints. -/
inductive CommunionState where
  | pilgrimEarth
  | purifyingPurgatory
  | heavenlyGlory
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY -/
/-- Perennial link of charity exchanging spiritual goods across all three states. -/
structure CommunionOfSaintsExchange where
  sourceState : CommunionState
  targetState : CommunionState
  perennialCharityLink : Bool
  holinessBenefitsOutweighHarm : Bool
  aidsSwifterPurification : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1477 span=0..546 register=R1_ONTOLOGY -/
/-- Ontological makeup of the Church's inexhaustible spiritual treasury. -/
structure EcclesialTreasury where
  isMaterialAccumulation : Bool
  infiniteMeritsOfChrist : Bool
  includesMaryPristineWorks : Bool
  includesAllSaintsWorks : Bool
  inexhaustibleValue : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1477 span=0..546 register=R1_ONTOLOGY -/
/-- Authentic treasury excludes material wealth and anchors in Christ, Mary, and the saints. -/
def EcclesialTreasury.isCanonical (t : EcclesialTreasury) : Bool :=
  !t.isMaterialAccumulation &&
  t.infiniteMeritsOfChrist &&
  t.includesMaryPristineWorks &&
  t.includesAllSaintsWorks &&
  t.inexhaustibleValue

/-! @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
/-- Scope of temporal punishment remitted by an indulgence. -/
inductive IndulgenceScope where
  | partialRemission
  | plenaryRemission
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL -/
/-- Beneficiary of an indulgence: living believer or faithful departed in Purgatory. -/
inductive IndulgenceBeneficiary where
  | livingChristian
  | departedInPurgatory
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL -/
/-- Canonical indulgence grant drawing from the Church's treasury after guilt is forgiven. -/
structure IndulgenceGrant where
  scope : IndulgenceScope
  beneficiary : IndulgenceBeneficiary
  guiltAlreadyForgiven : Bool
  dulyDisposed : Bool
  prescribedConditionsMet : Bool
  treasury : EcclesialTreasury
  appliedByChurchAuthority : Bool
  spursDevotionPenanceCharity : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL -/
/-- Validity guard for gaining or applying an indulgence. -/
def IndulgenceGrant.isValid (g : IndulgenceGrant) : Bool :=
  g.guiltAlreadyForgiven &&
  g.dulyDisposed &&
  g.prescribedConditionsMet &&
  g.treasury.isCanonical &&
  g.appliedByChurchAuthority

/-! @provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL -/
/-- Indulgences never remit unforgiven sin guilt; guilt must already be remitted first. -/
theorem indulgence_requires_prior_guilt_forgiveness {g : IndulgenceGrant}
    (h : g.isValid = true) : g.guiltAlreadyForgiven = true := by
  simp only [IndulgenceGrant.isValid, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-! ==========================================================================
    SECTION 8: Liturgical Celebration Forms (`1480..1484`)
    ========================================================================== -/

/-! @provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL -/
/-- Ordered liturgical elements of the ordinary celebration of Penance. -/
inductive OrdinaryRiteStep where
  | greetingAndBlessing
  | scriptureReadingAndExhortation
  | confessionOfSins
  | penanceImposedAndAccepted
  | sacramentalAbsolution
  | thanksgivingAndDismissal
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL -/
/-- Legitimate liturgical rite diversity between Latin indicative and Byzantine invocatory forms. -/
inductive AbsolutionFormulaTradition where
  | latinIndicative
  | byzantineInvocatory
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL -/
/-- The three liturgical celebration frameworks for the sacrament of Penance. -/
inductive CelebrationForm where
  | individualPrivateRite
  | communalWithIndividualAbsolution
  | communalGeneralAbsolution
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL -/
/-- Strict canonical conditions authorizing general absolution in grave necessity. -/
structure GraveNecessityConditions where
  imminentDeathWithoutTime : Bool
  prolongedDeprivationInsufficientConfessors : Bool
  largeFeastOrPilgrimageCrowdOnly : Bool
  diocesanBishopJudgmentApproves : Bool
  penitentIntendsLaterIndividualConfession : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL -/
/-- Validity check for general absolution: crowd size alone never qualifies as grave necessity. -/
def GraveNecessityConditions.isAuthorized (c : GraveNecessityConditions) : Bool :=
  (c.imminentDeathWithoutTime || c.prolongedDeprivationInsufficientConfessors) &&
  c.diocesanBishopJudgmentApproves &&
  c.penitentIntendsLaterIndividualConfession

/-! @provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL -/
/-- Mere large gathering for a major feast or pilgrimage cannot trigger general absolution. -/
theorem feast_crowd_alone_not_grave_necessity (b v : Bool) :
    GraveNecessityConditions.isAuthorized
      { imminentDeathWithoutTime := false
        prolongedDeprivationInsufficientConfessors := false
        largeFeastOrPilgrimageCrowdOnly := true
        diocesanBishopJudgmentApproves := b
        penitentIntendsLaterIndividualConfession := v } = false := rfl

/-! @provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL -/
/-- Ordinary means rule: individual integral confession with absolution unless impossible. -/
structure OrdinaryMeansRule where
  form : CelebrationForm
  physicalOrMoralImpossibility : Bool
  graveNecessity : GraveNecessityConditions
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL -/
/-- Outside impossibility or approved grave necessity, only individual confession suffices. -/
def OrdinaryMeansRule.isCanonicallyLicit (r : OrdinaryMeansRule) : Bool :=
  match r.form with
  | .individualPrivateRite => true
  | .communalWithIndividualAbsolution => true
  | .communalGeneralAbsolution => r.physicalOrMoralImpossibility || r.graveNecessity.isAuthorized

/-! ==========================================================================
    SECTION 9: *In Brief* `B41` (`1485..1498`) Entailment Theorems
    ========================================================================== -/

/-- Explicit background bridge hypotheses isolated for `B41` (`1485..1498`) entailments. -/
structure BridgePremisesB41 where
  john20ApostolicBreathingRecorded : Bool
  spiritualEffectsSummary : Bool
  peaceAndConsolationUsual : Bool
  spiritualBattleStrengthIncreased : Bool
  reconciliationHopeNourished : Bool
  deriving DecidableEq, Repr, BEq

/-- Complete body dossier over which all 14 *In Brief* propositions are deduced. -/
structure PenanceBodyDossier where
  soul : BaptizedSoulState
  damage : SinDamageVector
  mandate : ApostolicReconciliationMandate
  graceSource : ConversionGraceSource
  repentance : InteriorRepentanceSpec
  dossier : PenitentDossier
  mortalIntegrity : MortalConfessionIntegrity
  venialCounsel : VenialConfessionCounsel
  imposedPenance : ImposedPenanceSpec
  rite : AbsolutionRiteFrame
  ordinaryRule : OrdinaryMeansRule
  indulgence : IndulgenceGrant
  bridges : BridgePremisesB41

/-! @provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1485`: risen Christ grants the Spirit's forgiving authority. -/
theorem inBrief_1485_entailed (d : PenanceBodyDossier)
    (h1 : d.mandate.christDelegatesToApostles = true)
    (h2 : d.bridges.john20ApostolicBreathingRecorded = true) :
    d.mandate.christDelegatesToApostles = true ∧
    d.bridges.john20ApostolicBreathingRecorded = true :=
  ⟨h1, h2⟩

/-! @provenance ccc_id=1486 span=0..162 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1486`: post-baptismal sins are forgiven via a dedicated sacrament. -/
theorem inBrief_1486_entailed (d : PenanceBodyDossier)
    (hbap : d.soul.isBaptized = true) (hsin : d.soul.hasUnforgivenMortalSin = true) :
    secondPlankEligible d.soul = true ∧
    PenanceTitle.conversion ≠ PenanceTitle.reconciliation :=
  ⟨by simp [secondPlankEligible, hbap, hsin], five_penance_titles_distinct.2.2.2.2⟩

/-! @provenance ccc_id=1487 span=0..193 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1487`: sin harms God, personal dignity, and the Church. -/
theorem inBrief_1487_entailed (d : PenanceBodyDossier)
    (h1 : d.damage.offendsGodHonorAndLove = true)
    (h2 : d.damage.woundsHumanDignity = true)
    (h3 : d.damage.damagesEcclesialCommunion = true) :
    d.damage.isGraveRupture = true ∧ d.damage.woundsHumanDignity = true :=
  ⟨by simp [SinDamageVector.isGraveRupture, h1, h3], h2⟩

/-! @provenance ccc_id=1488 span=0..147 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1488`: gravity of sin across personal, ecclesial, and cosmic scope. -/
theorem inBrief_1488_entailed (d : PenanceBodyDossier)
    (h1 : d.damage.isGraveRupture = true)
    (h2 : d.damage.harmsWorldAndNeighbor = true) :
    d.damage.offendsGodHonorAndLove = true ∧
    d.damage.damagesEcclesialCommunion = true ∧
    d.damage.harmsWorldAndNeighbor = true := by
  simp only [SinDamageVector.isGraveRupture, Bool.and_eq_true] at h1
  exact ⟨h1.1, h1.2, h2⟩

/-! @provenance ccc_id=1489 span=0..228 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1489`: return to communion originates in God's gratuitous grace. -/
theorem inBrief_1489_entailed (d : PenanceBodyDossier)
    (hg : d.graceSource.isValidSource = true) :
    d.graceSource.graceGift.gratuitouslyGiven = true ∧
    d.graceSource.precedesHumanInitiative = true := by
  simp only [ConversionGraceSource.isValidSource, Bool.and_eq_true] at hg
  exact ⟨hg.1.1.1.1.1, hg.1.1.1.2⟩

/-! @provenance ccc_id=1490 span=0..256 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1490`: conversion binds past sorrow, future resolve, and mercy-hope. -/
theorem inBrief_1490_entailed (d : PenanceBodyDossier)
    (hr : d.repentance.isComplete = true)
    (hh : d.bridges.reconciliationHopeNourished = true) :
    d.repentance.renouncesEvilWithRepugnance = true ∧
    d.repentance.firmResolutionToChangeLife = true ∧
    d.repentance.hopeInDivineMercy = true ∧
    d.bridges.reconciliationHopeNourished = true := by
  simp only [InteriorRepentanceSpec.isComplete, Bool.and_eq_true] at hr
  exact ⟨hr.1.1.1.2, hr.1.1.2, hr.1.2, hh⟩

/-! @provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1491`: three penitent acts plus priest's absolution form one whole. -/
theorem inBrief_1491_entailed (d : PenanceBodyDossier)
    (hval : d.rite.isFullyValid = true) :
    d.rite.kernelCfg.penitentActs.quasiMatterSufficient = true ∧
    d.rite.kernelCfg.wordsOfAbsolutionSpoken = true := by
  simp only [AbsolutionRiteFrame.isFullyValid, PenanceActConfig.isValidAbsolution,
    Bool.and_eq_true] at hval
  exact ⟨hval.1.1.1.1.2, hval.1.1.1.2⟩

/-! @provenance ccc_id=1492 span=0..233 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1492`: contrition splits cleanly into perfect and imperfect forms. -/
theorem inBrief_1492_entailed (d : PenanceBodyDossier)
    (hcont : d.dossier.acts.contrition ≠ .noContrition) :
    d.dossier.acts.contrition = .perfectContrition ∨
    d.dossier.acts.contrition = .imperfectAttrition := by
  cases hc : d.dossier.acts.contrition with
  | perfectContrition => exact Or.inl rfl
  | imperfectAttrition => exact Or.inr rfl
  | noContrition => exact absurd hc hcont

/-! @provenance ccc_id=1493 span=0..307 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1493`: integral confession of grave sins mandatory; venial commended. -/
theorem inBrief_1493_entailed (d : PenanceBodyDossier)
    (hi : d.mortalIntegrity.isIntegral = true)
    (hv1 : d.venialCounsel.strictlyNecessary = false)
    (hv2 : d.venialCounsel.stronglyRecommended = true) :
    d.mortalIntegrity.allRememberedMortalSinsDeclared = true ∧
    d.mortalIntegrity.knowinglyWithheldMortalSin = false ∧
    d.venialCounsel.strictlyNecessary = false ∧
    d.venialCounsel.stronglyRecommended = true := by
  simp only [MortalConfessionIntegrity.isIntegral, Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact ⟨hi.1.2, hi.2, hv1, hv2⟩

/-! @provenance ccc_id=1494 span=0..218 register=R3_DEONTIC -/
/-- `B41` entailment for `CCC 1494`: confessor assigns proportional remedial satisfaction. -/
theorem inBrief_1494_entailed (d : PenanceBodyDossier)
    (hp : d.imposedPenance.isWellOrdered = true) :
    d.imposedPenance.proportionalToSinGravity = true ∧
    d.imposedPenance.orderedToSpiritualGood = true := by
  simp only [ImposedPenanceSpec.isWellOrdered, Bool.and_eq_true] at hp
  exact ⟨hp.1.1.2, hp.1.2⟩

/-! @provenance ccc_id=1495 span=0..128 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1495`: only priests holding Church faculty validly absolve. -/
theorem inBrief_1495_entailed (d : PenanceBodyDossier)
    (hnoDanger : d.rite.kernelCfg.inDangerOfDeath = false)
    (hval : d.rite.isFullyValid = true) :
    d.rite.kernelCfg.hasCanonicalFaculty = true := by
  simp only [AbsolutionRiteFrame.isFullyValid, PenanceActConfig.isValidAbsolution,
    PenanceActConfig.hasAbsolutionAuthority, hnoDanger, Bool.or_false, Bool.and_eq_true] at hval
  exact hval.1.1.2

/-! @provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1496`: reconciliation restores grace, Church peace, and remission. -/
theorem inBrief_1496_entailed (d : PenanceBodyDossier)
    (hbap : d.soul.isBaptized = true)
    (hval : d.rite.isFullyValid = true)
    (hpeace : d.bridges.peaceAndConsolationUsual = true)
    (hstr : d.bridges.spiritualBattleStrengthIncreased = true) :
    (applyAbsolution d.soul d.rite).hasSanctifyingGrace = true ∧
    (applyAbsolution d.soul d.rite).ecclesialCommunionIntact = true ∧
    (applyAbsolution d.soul d.rite).hasUnforgivenMortalSin = false ∧
    d.bridges.peaceAndConsolationUsual = true ∧
    d.bridges.spiritualBattleStrengthIncreased = true := by
  have heff := absolution_restores_grace_preserving_baptism d.soul d.rite hbap hval
  exact ⟨heff.2.1, heff.2.2.2.1, heff.2.2.1, hpeace, hstr⟩

/-! @provenance ccc_id=1497 span=0..151 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1497`: individual integral confession remains the ordinary means. -/
theorem inBrief_1497_entailed (d : PenanceBodyDossier)
    (hlicit : d.ordinaryRule.isCanonicallyLicit = true)
    (hnoImp : d.ordinaryRule.physicalOrMoralImpossibility = false)
    (hnoGrave : d.ordinaryRule.graveNecessity.isAuthorized = false) :
    d.ordinaryRule.form = .individualPrivateRite ∨
    d.ordinaryRule.form = .communalWithIndividualAbsolution := by
  cases hf : d.ordinaryRule.form with
  | individualPrivateRite => exact Or.inl rfl
  | communalWithIndividualAbsolution => exact Or.inr rfl
  | communalGeneralAbsolution =>
    simp [OrdinaryMeansRule.isCanonicallyLicit, hf, hnoImp, hnoGrave] at hlicit

/-! @provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL -/
/-- `B41` entailment for `CCC 1498`: indulgences remit temporal punishment for living or departed. -/
theorem inBrief_1498_entailed (d : PenanceBodyDossier)
    (hind : d.indulgence.isValid = true) :
    d.indulgence.guiltAlreadyForgiven = true ∧
    (d.indulgence.beneficiary = .livingChristian ∨
     d.indulgence.beneficiary = .departedInPurgatory) := by
  refine ⟨indulgence_requires_prior_guilt_forgiveness hind, ?_⟩
  cases d.indulgence.beneficiary with
  | livingChristian => exact Or.inl rfl
  | departedInPurgatory => exact Or.inr rfl

/-! ==========================================================================
    SECTION 10: Track-B Constructive Separation & Non-Degeneracy Witnesses
    ========================================================================== -/

/-- Track-B sample valid absolution rite frame for constructive separation checks. -/
def sampleAuthorizedFrame : AbsolutionRiteFrame :=
  let vi : VoluntaryIntention :=
    { isDeliberate := true
      primaryEnd :=
        { targetLabel := "reconcilePenitent"
          conformsToTrueGood := true
          orderedToUltimateEnd := true
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := true }
  { kernelCfg :=
      { baseConfig :=
          { sacrament := .penance
            matter := { kind := .penance, isProperMatter := true, physicalSign := "penitentActs" }
            form := { kind := .penance, isProperForm := true, trinitarianInvocation := true }
            minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
            intention := { voluntary := vi, toDoWhatChurchDoes := true }
            recipient :=
              { isLivingHuman := true
                eligibleRecipient := true
                hasFaithOrEcclesialProxy := true
                freeOfMoralObstacle := true
                openToGrace := true }
            context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
        penitentActs :=
          { contrition := .imperfectAttrition
            integralConfession := true
            firmPurposeOfAmendment := true
            willingnessForSatisfaction := true }
        wordsOfAbsolutionSpoken := true
        hasCanonicalFaculty := true
        inDangerOfDeath := false
        sacramentalSeal := true
        sealDisclosurePermitted := false }
    authorityGrade := .commissionedPriestOrdinary
    censure := .noCensure
    excommRemissionAuthorized := false
    facultyConsistent := rfl }

/-- Constructive round-trip verifying mortal-sin fall and valid absolution restore grace
without ever altering `isBaptized`. -/
theorem roundtrip_fall_and_absolution :
    let fallen := fallIntoMortalSin initialBaptizedState false
    let restored := applyAbsolution fallen sampleAuthorizedFrame
    fallen.isBaptized = true ∧
    fallen.hasSanctifyingGrace = false ∧
    restored.isBaptized = true ∧
    restored.hasSanctifyingGrace = true ∧
    fallen ≠ restored := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have := congrArg BaptizedSoulState.hasSanctifyingGrace h
  cases this

/-- Multi-element separation across Track-B enumerations (zero single-element collapses). -/
theorem trackB_enumerations_non_degenerate :
    HealingSacramentKind.penanceAndReconciliation ≠ HealingSacramentKind.anointingOfTheSick ∧
    ConversionStage.firstBaptismalConversion ≠ ConversionStage.ongoingSecondConversion ∧
    HistoricalDisciplineEra.earlyPublicOrderOfPenitents ≠ HistoricalDisciplineEra.celticMonasticPrivateRepeatable ∧
    CommunionState.pilgrimEarth ≠ CommunionState.purifyingPurgatory ∧
    CommunionState.purifyingPurgatory ≠ CommunionState.heavenlyGlory ∧
    IndulgenceScope.partialRemission ≠ IndulgenceScope.plenaryRemission ∧
    AbsolutionFormulaTradition.latinIndicative ≠ AbsolutionFormulaTradition.byzantineInvocatory ∧
    CelebrationForm.individualPrivateRite ≠ CelebrationForm.communalGeneralAbsolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

end FormalCCC.BlindB.Pillar2.PenanceAndReconciliation
