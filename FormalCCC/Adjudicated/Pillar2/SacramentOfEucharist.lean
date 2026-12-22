import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.SacramentOfEucharist
import FormalCCC.BlindB.Pillar2.SacramentOfEucharist
import FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist

/-!
Adjudicated canonical formalization of Cluster `P2_09_SacramentOfEucharist`
(`CCC 1322..1419`, Tier 1, `inBriefBlock_40` / `B40`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `98/98` paragraphs (`1322..1405` body + `1406..1419` *In Brief*)
   with exact register counts (`R1=7, R2=79, R3=5, R4=7`) and verified span
   bounds strictly within Pillar 2 (`1322..1419`).
2. Anchors all `7` `R4_PASTORAL` paragraphs (`1334, 1335, 1336, 1351, 1380,
   1386, 1398`) non-vacuously via `Kernel.Pastoral`: `TypologicalPrefiguration`
   for `1334, 1335, 1336`, `LiturgicalPrayerAnchor` for `1351, 1380, 1386`, and
   `PastoralAnchor` directly for `1398` (patristic/conciliar citation), wrapped
   with `BlindB`'s `EucharisticPastoralAnchor` metadata.
3. Unifies `BlindA`'s 9-part liturgical breakdown and `CommunicantStatus` with
   `BlindB`'s 11-title injective `TitleAspect` map, abstract `Victim` identity
   (`1366..1367`), 8-mode `ChristPresenceMode` (`1373..1374`), 4-part `SpeciesPart`
   indivisibility (`1377`), `EucharisticFaithEpistemology` (`1381`),
   `SpeciesReceptionRule` (`1390`), venial-vs-mortal-sin separation (`1395`),
   `TableJusticeCommitment` (`1397`), and `EcumenicalEucharistDiscipline`
   (`1399..1401`).
4. Leaves `CanonicalSacramentOfEucharistModel` completely unconstrained (bare
   data carriers, predicates, toggleable mode/role claims, and `Prop` fields)
   so Stage 3 counterfeit heresy models (`M_heretic`) inhabit `Model` cleanly
   without `Body` and are genuinely refuted by `CanonicalSacramentOfEucharistBody`.
5. Designs shared Kernel fields (`trinity`, `analogical`, `hypostaticUnion`,
   `ecclesial`, `eschatology`, `kernelPresence`, `exemplarSacramentCfg`,
   `Person`, `personIsBaptized`, `personHasSanctifyingGrace`) for direct `= rfl`
   projection from `Ω₀` (`CanonicalUniverse`), strictly separating `isBaptized`
   from `hasSanctifyingGrace` (`PilotsSpine` rule).
6. Isolates all six uncovered *In Brief* `B40` bridge premises inside
   `FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist` (`IP-1820..IP-1825`).
   `CCC 1411` (bishop/priest minister required for consecration) is proved
   directly from `Kernel.non_ordained_cannot_consecrate` without a bridge.
-/

namespace FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist

/-! ## Section 0: Re-Exported Domain Taxonomies (`BlindA` & `BlindB` Unified) -/

abbrev BlindAModel := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharistModel
abbrev BlindBModel := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticDoctrineModel

abbrev EucharisticSubstanceCarrier :=
  FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharisticSubstanceCarrier
abbrev EucharisticAccidentsCarrier :=
  FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharisticAccidentsCarrier
abbrev EucharisticSubstanceKind :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticSubstanceKind
abbrev EucharisticAccidentProfile :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticAccidentProfile

abbrev BlindATitle := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharistTitle
abbrev EucharisticTitle := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticTitle
abbrev TitleAspect := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.TitleAspect

abbrev LiturgicalPart := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.LiturgicalPart
abbrev CelebrationGreatPart := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.CelebrationGreatPart
abbrev BlindBLiturgyPart := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.LiturgyPart

abbrev OfferingManner := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.OfferingManner
abbrev BlindBSacrificeManner := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.SacrificeManner

abbrev BlindAPresenceKind := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.ChristPresenceKind
abbrev ChristPresenceMode := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.ChristPresenceMode
abbrev SpeciesPart := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.SpeciesPart

abbrev AdorationAct := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.AdorationAct
abbrev CommunicantStatus := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.CommunicantStatus
abbrev CommunionFruit := FormalCCC.BlindA.Pillar2.SacramentOfEucharist.CommunionFruit
abbrev EschatologicalDimension :=
  FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EschatologicalDimension

abbrev ReceptionForm := FormalCCC.BlindB.Pillar2.SacramentOfEucharist.ReceptionForm
abbrev EcclesialCommunityKind :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EcclesialCommunityKind

abbrev EucharisticPastoralGenre :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticPastoralGenre
abbrev EucharisticPastoralAnchor :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.EucharisticPastoralAnchor

abbrev BlindARecipientState :=
  FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharistRecipientState
abbrev BlindBCommunicantState :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.CommunicantState

/-! ## Section 1: Cluster `B40` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Cluster descriptor for `P2_09_SacramentOfEucharist` (`CCC 1322..1419`).
-/
def adjClusterRef_P2_09 : ClusterRef :=
  { clusterId := "P2_09_SacramentOfEucharist"
    pillar := 2
    startId := 1322
    endId := 1419
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Ordered slice of all `98` structural nodes (`CCC 1322..1419`) across
`p2Chunk05`, `p2Chunk06`, and `p2Chunk07`.
-/
def adjEucharistNodes : List ParagraphNode :=
  p2Chunk05.drop 6 ++ p2Chunk06 ++ p2Chunk07.take 4

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Alignment theorem verifying `inBriefBlock_40` (`B40`), exact `98`-node range,
and exact primary register counts (`7 R1_ONTOLOGY`, `79 R2_SACRAMENTAL`,
`5 R3_DEONTIC`, `7 R4_PASTORAL`).
-/
theorem adjudicated_inBriefBlock_B40_aligned :
    adjClusterRef_P2_09.isValid = true ∧
    inBriefBlock_40.blockId = "B40" ∧
    inBriefBlock_40.pillar = 2 ∧
    blockValid inBriefBlock_40 = true ∧
    inBriefBlock_40.isCrossArticle = false ∧
    inBriefBlock_40.bodyIds = List.range' 1322 84 ∧
    inBriefBlock_40.inBriefIds = List.range' 1406 14 ∧
    adjEucharistNodes.length = 98 ∧
    adjEucharistNodes.map (·.cccId) = List.range' 1322 98 ∧
    adjEucharistNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 7 ∧
    adjEucharistNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 79 ∧
    adjEucharistNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 5 ∧
    adjEucharistNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 7 ∧
    adjEucharistNodes.all nodeValid = true := by
  have hlen : adjEucharistNodes.length = 98 := by
    simp only [adjEucharistNodes, List.length_append, List.length_drop, List.length_take,
      p2Chunk05_len, p2Chunk06_len, p2Chunk07_len]
    decide
  have hsplit : adjEucharistNodes =
      (p2Chunk05.drop 6).take 22 ++ (p2Chunk05.drop 6).drop 22 ++
      p2Chunk06.take 25 ++ p2Chunk06.drop 25 ++ p2Chunk07.take 4 := by
    simp only [adjEucharistNodes, List.append_assoc, List.take_append_drop]
  have hmap : adjEucharistNodes.map (·.cccId) = List.range' 1322 98 := by
    rw [hsplit]
    simp only [List.map_append]
    have h1 : ((p2Chunk05.drop 6).take 22).map (·.cccId) = List.range' 1322 22 := rfl
    have h2 : ((p2Chunk05.drop 6).drop 22).map (·.cccId) = List.range' 1344 22 := rfl
    have h3 : (p2Chunk06.take 25).map (·.cccId) = List.range' 1366 25 := rfl
    have h4 : (p2Chunk06.drop 25).map (·.cccId) = List.range' 1391 25 := rfl
    have h5 : (p2Chunk07.take 4).map (·.cccId) = List.range' 1416 4 := rfl
    rw [h1, h2, h3, h4, h5]
    decide
  have hcnt : ∀ reg : LogicalRegister,
      adjEucharistNodes.countP (fun n => n.primaryRegister == reg) =
        ((p2Chunk05.drop 6).take 22).countP (fun n => n.primaryRegister == reg) +
        ((p2Chunk05.drop 6).drop 22).countP (fun n => n.primaryRegister == reg) +
        (p2Chunk06.take 25).countP (fun n => n.primaryRegister == reg) +
        (p2Chunk06.drop 25).countP (fun n => n.primaryRegister == reg) +
        (p2Chunk07.take 4).countP (fun n => n.primaryRegister == reg) := by
    intro reg
    rw [hsplit]
    simp only [List.countP_append]
  have hall : adjEucharistNodes.all nodeValid = true := by
    rw [hsplit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen, hmap, ?_, ?_, ?_, ?_, hall⟩
  · rw [hcnt]; rfl
  · rw [hcnt]; rfl
  · rw [hcnt]; rfl
  · rw [hcnt]; rfl

/-- @provenance ccc_id=1334 span=0..872 register=R4_PASTORAL -/
def adjPastoralAnchor_1334 : PastoralAnchor :=
  { node := p2Chunk05[18]'(by rw [p2Chunk05_len]; decide)
    span := { cccId := 1334, spanStart := 0, spanEnd := 872, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1334 span=0..872 register=R4_PASTORAL -/
def adjTypology_1334 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1334
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1333, 1339, 1340, 1363]
    fulfillmentIdsValid := by decide }

/-- @provenance ccc_id=1334 span=0..872 register=R4_PASTORAL -/
def adjEucharisticPastoral_1334 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1334
    genre := .oldTestamentBreadWinePrefiguration
    fulfillmentCccIds := [1333, 1339, 1340, 1363]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1335 span=0..484 register=R4_PASTORAL -/
def adjPastoralAnchor_1335 : PastoralAnchor :=
  { node := p2Chunk05[19]'(by rw [p2Chunk05_len]; decide)
    span := { cccId := 1335, spanStart := 0, spanEnd := 484, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1335 span=0..484 register=R4_PASTORAL -/
def adjTypology_1335 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1335
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1333, 1337, 1339, 1384, 1392, 1403]
    fulfillmentIdsValid := by decide }

/-- @provenance ccc_id=1335 span=0..484 register=R4_PASTORAL -/
def adjEucharisticPastoral_1335 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1335
    genre := .gospelMultiplicationAndCanaSign
    fulfillmentCccIds := [1333, 1337, 1339, 1384, 1392, 1403]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1336 span=0..529 register=R4_PASTORAL -/
def adjPastoralAnchor_1336 : PastoralAnchor :=
  { node := p2Chunk05[20]'(by rw [p2Chunk05_len]; decide)
    span := { cccId := 1336, spanStart := 0, spanEnd := 529, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1336 span=0..529 register=R4_PASTORAL -/
def adjTypology_1336 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1336
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1339, 1365, 1381, 1384, 1406]
    fulfillmentIdsValid := by decide }

/-- @provenance ccc_id=1336 span=0..529 register=R4_PASTORAL -/
def adjEucharisticPastoral_1336 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1336
    genre := .breadOfLifeFaithScandal
    fulfillmentCccIds := [1339, 1365, 1381, 1384, 1406]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1351 span=0..523 register=R4_PASTORAL -/
def adjPastoralAnchor_1351 : PastoralAnchor :=
  { node := p2Chunk05[35]'(by rw [p2Chunk05_len]; decide)
    span := { cccId := 1351, spanStart := 0, spanEnd := 523, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1351 span=0..523 register=R4_PASTORAL -/
def adjPrayerAnchor_1351 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1351
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1351 span=0..523 register=R4_PASTORAL -/
def adjEucharisticPastoral_1351 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1351
    genre := .offertoryCharityCollection
    fulfillmentCccIds := [1350, 1397]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1380 span=0..898 register=R4_PASTORAL -/
def adjPastoralAnchor_1380 : PastoralAnchor :=
  { node := p2Chunk06[14]'(by rw [p2Chunk06_len]; decide)
    span := { cccId := 1380, spanStart := 0, spanEnd := 898, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1380 span=0..898 register=R4_PASTORAL -/
def adjPrayerAnchor_1380 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1380
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1380 span=0..898 register=R4_PASTORAL -/
def adjEucharisticPastoral_1380 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1380
    genre := .abidingPresenceAdorationCall
    fulfillmentCccIds := [1378, 1379, 1418]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1386 span=0..639 register=R4_PASTORAL -/
def adjPastoralAnchor_1386 : PastoralAnchor :=
  { node := p2Chunk06[20]'(by rw [p2Chunk06_len]; decide)
    span := { cccId := 1386, spanStart := 0, spanEnd := 639, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1386 span=0..639 register=R4_PASTORAL -/
def adjPrayerAnchor_1386 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1386
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1386 span=0..639 register=R4_PASTORAL -/
def adjEucharisticPastoral_1386 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1386
    genre := .humblePreCommunionPrayer
    fulfillmentCccIds := [1384, 1385, 1388]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- @provenance ccc_id=1398 span=0..409 register=R4_PASTORAL -/
def adjPastoralAnchor_1398 : PastoralAnchor :=
  { node := p2Chunk06[32]'(by rw [p2Chunk06_len]; decide)
    span := { cccId := 1398, spanStart := 0, spanEnd := 409, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/-- @provenance ccc_id=1398 span=0..409 register=R4_PASTORAL -/
def adjEucharisticPastoral_1398 : EucharisticPastoralAnchor :=
  { anchor := adjPastoralAnchor_1398
    genre := .ecumenicalUnitySorrowAndPrayer
    fulfillmentCccIds := [1396, 1399, 1400, 1401]
    fulfillmentAllInClusterOrPillar2 := by decide
    disposesToFaithAndCharity := true }

/-- Ordered collection of all seven adjudicated `R4_PASTORAL` anchors. -/
def allAdjPastoralAnchors : List EucharisticPastoralAnchor :=
  [ adjEucharisticPastoral_1334, adjEucharisticPastoral_1335
  , adjEucharisticPastoral_1336, adjEucharisticPastoral_1351
  , adjEucharisticPastoral_1380, adjEucharisticPastoral_1386
  , adjEucharisticPastoral_1398 ]

/--
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
@provenance ccc_id=1335 span=0..484 register=R4_PASTORAL
@provenance ccc_id=1336 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1351 span=0..523 register=R4_PASTORAL
@provenance ccc_id=1380 span=0..898 register=R4_PASTORAL
@provenance ccc_id=1386 span=0..639 register=R4_PASTORAL
@provenance ccc_id=1398 span=0..409 register=R4_PASTORAL
Verifies that all seven `R4_PASTORAL` paragraphs carry valid Pillar 2 anchors,
exact `cccId` bindings, and non-empty fulfillment cross-references.
-/
theorem all_seven_adjPastoral_anchors_bound :
    allAdjPastoralAnchors.length = 7 ∧
    allAdjPastoralAnchors.map (fun p => p.anchor.span.cccId) =
      [1334, 1335, 1336, 1351, 1380, 1386, 1398] ∧
    allAdjPastoralAnchors.all (fun p => p.anchor.node.primaryRegister == .R4_PASTORAL) = true ∧
    allAdjPastoralAnchors.all (fun p => inRangeForPillar 2 p.anchor.node.cccId) = true ∧
    allAdjPastoralAnchors.all (fun p => !p.fulfillmentCccIds.isEmpty) = true ∧
    adjTypology_1334.anchor.span.cccId = 1334 ∧
    adjTypology_1335.anchor.span.cccId = 1335 ∧
    adjTypology_1336.anchor.span.cccId = 1336 ∧
    adjPrayerAnchor_1351.anchor.span.cccId = 1351 ∧
    adjPrayerAnchor_1380.anchor.span.cccId = 1380 ∧
    adjPrayerAnchor_1386.anchor.span.cccId = 1386 ∧
    adjPastoralAnchor_1398.span.cccId = 1398 := by
  decide

/-! ## Section 2: Unconstrained Canonical Model, Body Constraints, & *In Brief* `B40` -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
Unconstrained canonical data model for `P2_09_SacramentOfEucharist`.
Contains zero hard doctrinal proof fields so Stage 3 heresy mutants (`M_heretic`)
can inhabit this structure cleanly without `CanonicalSacramentOfEucharistBody`
and be refuted genuinely by `Body`.
Shared Kernel fields (`trinity`, `analogical`, `hypostaticUnion`, `ecclesial`,
`eschatology`, `kernelPresence`, `exemplarSacramentCfg`, `Person`,
`personIsBaptized`, `personHasSanctifyingGrace`) project directly from `Ω₀` by `rfl`.
-/
structure CanonicalSacramentOfEucharistModel where
  -- Shared Ω₀ singletons (`= rfl` projection)
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  kernelPresence : EucharisticPresence
  exemplarSacramentCfg : SacramentalConfig
  -- Ω₀-compatible person carrier strictly separating baptism from sanctifying grace
  Person : Type
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personConsciousOfMortalSin : Person → Prop
  personAbsolvedInPenance : Person → Prop
  personInFullCommunion : Person → Prop
  personHoldsCatholicFaith : Person → Prop
  personCanReceiveWorthily : Person → Prop
  disposedPersonSample : Person
  undisposedPersonSample : Person
  -- Non-degenerate carriers & toggleable claims for counterfeit-satisfiable mutants
  SubstanceCarrier : Type
  priorSubstanceSample : SubstanceCarrier
  consecratedSubstanceSample : SubstanceCarrier
  AccidentsCarrier : Type
  priorAccidentsSample : AccidentsCarrier
  consecratedAccidentsSample : AccidentsCarrier
  presenceModeClaim : EucharisticPresenceMode
  ministerRoleClaim : MinisterialRole
  Victim : Type
  crossVictim : Victim
  eucharistVictim : Victim
  crossManner : OfferingManner
  altarManner : OfferingManner
  modeIsSubstantialUnique : ChristPresenceMode → Prop
  wholeChristInPart : SpeciesPart → Prop
  fullGraceUnderReceptionForm : ReceptionForm → Prop
  moreCompleteMealSign : ReceptionForm → Prop
  latinCommonForm : ReceptionForm
  easternUsualForm : ReceptionForm
  hasValidApostolicSuccession : EcclesialCommunityKind → Prop
  hasValidEucharist : EcclesialCommunityKind → Prop
  ordinaryIntercommunionAllowed : EcclesialCommunityKind → Prop
  graveNecessityPermitsAdmission : Bool → Bool → Bool → Bool → Bool
  recognizedTitles : List EucharisticTitle
  liturgicalPartsPresent : List LiturgicalPart
  adorationPractices : List AdorationAct
  fruitsPresent : List CommunionFruit
  eschatologicalDimensions : List EschatologicalDimension
  -- Initiation, Source/Summit, Institution, & Early Assembly (CCC 1322..1344)
  completesInitiationAfterBaptismAndConfirmation : Prop
  institutedAtLastSupper : Prop
  perpetuatesSacrificeOfCross : Prop
  isSourceAndSummitOfChristianLife : Prop
  otherSacramentsOrderedToIt : Prop
  signAndCauseOfEcclesialUnity : Prop
  anticipatesHeavenlyLiturgy : Prop
  summaryOfCatholicFaith : Prop
  breadAndWineCentralSigns : Prop
  christWordsAndSpiritEpiclesis : Prop
  lovingUntoTheEndWashingFeet : Prop
  attestedBySynopticsPaulAndJohn : Prop
  fulfillsOldCovenantPassover : Prop
  constitutesApostlesNewCovenantPriests : Prop
  commandToRepeatLiturgically : Prop
  apostolicBreakingOfBreadContinuity : Prop
  sundayResurrectionDayGathering : Prop
  pilgrimAdvanceUntilReturn : Prop
  -- Liturgical Structure & Anaphora (CCC 1345..1355)
  attestedSinceJustinMartyr : Prop
  unifiesWordAndTable : Prop
  mirrorsEmmausJourney : Prop
  christPrincipalAgentThroughOrdained : Prop
  activeLaityAmenParticipation : Prop
  includesScriptureHomilyAndPrayers : Prop
  presentsBreadAndWineAtAltar : Prop
  includesAnaphoraPrefaceThanksgiving : Prop
  includesEpiclesisOnGiftsAndAssembly : Prop
  includesAnamnesisAndIntercessions : Prop
  includesLordsPrayerFractionAndCommunion : Prop
  ancientAdmissionRequiresFaithBaptismAndLife : Prop
  -- Sacrificial Memorial & Ecclesial Offering (CCC 1356..1372)
  boundByLordsCommand : Prop
  offersCreationGiftsConverted : Prop
  isThanksgivingAndPraiseToFather : Prop
  makesPresentUniquePassover : Prop
  anamnesisMakesPresentNotBareMemory : Prop
  trulyPropitiatory : Prop
  appliesRedemptiveFruit : Prop
  churchParticipatesInHeadOffering : Prop
  unitesPopeAndLocalBishop : Prop
  presbyteriumAndDeaconsAssociated : Prop
  unitesMaryAndSaintsInGlory : Prop
  offeredForFaithfulDeparted : Prop
  churchOfferedInWhatSheOffers : Prop
  -- Real Presence, Adoration, & Faith Epistemology (CCC 1373..1381)
  efficaciousWordAndSpiritConversion : Prop
  beginsAtConsecration : Prop
  persistsWhileSpeciesRemain : Prop
  breakingDoesNotDivideChrist : Prop
  sensesDetectChangeOfSubstance : Prop
  faithAssentsToSubstantialPresence : Prop
  reliesOnDivineAuthority : Prop
  christCannotLie : Prop
  worshipOfLatriaDue : Prop
  tabernacleForSickAndAdoration : Prop
  adorationDuringAndOutsideMass : Prop
  -- Banquet, Precepts, Fruits, Ecumenism, & Eschatology (CCC 1382..1405)
  inseparablySacrificeAndBanquet : Prop
  altarRepresentsSacrificeAndTable : Prop
  lordInvitesToReceive : Prop
  requiresStateOfGraceAndExamination : Prop
  fastAndDemeanorRecommended : Prop
  frequentCommunionRecommended : Prop
  sundayAndAnnualPrecept : Prop
  servesAsViaticumAtDeath : Prop
  eucharistForgivesExistingMortalSin : Prop
  existingMortalSinProperToPenance : Prop
  mustRecognizeChristInPoor : Prop
  withholdingMercyDishonorsTable : Prop
  limitedEasternCommunionWithApproval : Prop
  reformationRetainsMemorialHope : Prop
  pledgeOfLifeToCome : Prop
  awaitsKingdomPassoverFulfillment : Prop
  presenceVeiledUntilParousia : Prop
  echoesMaranaThaInvocation : Prop
  medicineOfImmortality : Prop
  -- Link to verified R4_PASTORAL anchor count
  pastoralAnchorCount : Nat

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
Canonical doctrinal body constraints covering `CCC 1322..1405`, deliberately
excluding the six `IP-1820..IP-1825` bridge conclusions.
-/
structure CanonicalSacramentOfEucharistBody
    (M : CanonicalSacramentOfEucharistModel) : Prop where
  -- Shared Kernel coherence
  hypostaticTrinityMatch : M.hypostaticUnion.trinity = M.trinity
  eschatologyNewHeavens : M.eschatology.newHeavensAndNewEarth = true
  kernelPresenceBaseEq : M.kernelPresence.baseConfig = M.exemplarSacramentCfg
  kernelPresenceValid : M.kernelPresence.isValidConsecration = true
  kernelPresenceWorthy : M.kernelPresence.isWorthyReception = true
  -- Non-degenerate transubstantiation & anti-symbolic / anti-consubstantiation lock
  substanceActuallyChanged : M.priorSubstanceSample ≠ M.consecratedSubstanceSample
  accidentsActuallyPreserved : M.consecratedAccidentsSample = M.priorAccidentsSample
  presenceModeTransubstantiation : M.presenceModeClaim = .substantialTransubstantiation
  presenceModeMatchesKernel :
    M.presenceModeClaim = M.kernelPresence.transubstantiation.presenceMode
  -- Minister lock matching Kernel
  ministerRoleMatchesKernel : M.ministerRoleClaim = M.kernelPresence.baseConfig.minister.role
  -- Single victim, distinct bloody/unbloody manner
  oneIdenticalVictim : M.eucharistVictim = M.crossVictim
  crossMannerBloody : M.crossManner = .bloodyOnCross
  altarMannerUnbloody : M.altarManner = .unbloodySacramental
  distinctOfferingManner : M.crossManner ≠ M.altarManner
  -- Unique substantial presence among 8 modes
  substantialUniqueIffEucharist :
    ∀ mode : ChristPresenceMode,
      M.modeIsSubstantialUnique mode ↔ mode = .inEucharisticSpecies
  -- Whole Christ in every species part & concomitance rule
  allPartsHoldWholeChrist : ∀ part : SpeciesPart, M.wholeChristInPart part
  breadAloneFullGrace : M.fullGraceUnderReceptionForm .breadAlone
  bothKindsFullGrace : M.fullGraceUnderReceptionForm .bothKinds
  bothKindsFullerSign : M.moreCompleteMealSign .bothKinds
  breadAloneNotFullerSign : ¬ M.moreCompleteMealSign .breadAlone
  latinCommonBreadAlone : M.latinCommonForm = .breadAlone
  easternCommonBothKinds : M.easternUsualForm = .bothKinds
  -- Strict baptism vs sanctifying-grace separation (`PilotsSpine` rule)
  worthyReceptionIff :
    ∀ p : M.Person,
      M.personCanReceiveWorthily p ↔
        M.personIsBaptized p ∧
        M.personInFullCommunion p ∧
        M.personHasSanctifyingGrace p ∧
        (¬ M.personConsciousOfMortalSin p ∨ M.personAbsolvedInPenance p) ∧
        M.personHoldsCatholicFaith p
  disposedSampleWorthy :
    M.personIsBaptized M.disposedPersonSample ∧
    M.personHasSanctifyingGrace M.disposedPersonSample ∧
    M.personCanReceiveWorthily M.disposedPersonSample
  undisposedSampleBaptizedYetUnworthy :
    M.personIsBaptized M.undisposedPersonSample ∧
    ¬ M.personHasSanctifyingGrace M.undisposedPersonSample ∧
    M.personConsciousOfMortalSin M.undisposedPersonSample ∧
    ¬ M.personAbsolvedInPenance M.undisposedPersonSample ∧
    ¬ M.personCanReceiveWorthily M.undisposedPersonSample
  -- Ecumenical apostolic-succession asymmetry
  catholicHasSuccession : M.hasValidApostolicSuccession .catholicFullCommunion
  easternHasSuccession : M.hasValidApostolicSuccession .easternSeparatedChurch
  reformationNoFullSuccession :
    ¬ M.hasValidApostolicSuccession .reformationEcclesialCommunity
  catholicValidEucharist : M.hasValidEucharist .catholicFullCommunion
  easternValidEucharist : M.hasValidEucharist .easternSeparatedChurch
  reformationNoValidEucharist : ¬ M.hasValidEucharist .reformationEcclesialCommunity
  catholicOrdinaryIntercommunion : M.ordinaryIntercommunionAllowed .catholicFullCommunion
  easternNoOrdinaryIntercommunion :
    ¬ M.ordinaryIntercommunionAllowed .easternSeparatedChurch
  reformationNoOrdinaryIntercommunion :
    ¬ M.ordinaryIntercommunionAllowed .reformationEcclesialCommunity
  graveNecessityFormula :
    ∀ g r f d, M.graveNecessityPermitsAdmission g r f d = (g && r && f && d)
  -- Required title, liturgy, adoration, fruit, & eschatology coverage
  allTitlesCovered :
    [ .eucharistThanksgiving, .lordsSupper, .breakingOfBread, .synaxisAssembly
    , .memorialOfPassover, .holySacrifice, .divineLiturgy, .mostBlessedSacrament
    , .holyCommunion, .sanctaMedicineViaticum, .holyMassMissio ].all
      (fun t => M.recognizedTitles.contains t) = true
  allCoreLiturgicalPartsCovered :
    [ .assemblyGathering, .liturgyOfTheWord, .offertoryPresentation
    , .anaphoraPreface, .epiclesisInvocation, .institutionNarrative
    , .anamnesisAndIntercessions, .communionBanquet, .dismissalMission ].all
      (fun lp => M.liturgicalPartsPresent.contains lp) = true
  allAdorationPracticesCovered :
    [ .genuflectionOrDeepBow, .tabernacleReservation
    , .solemnExpositionVisit, .communionProcession ].all
      (fun a => M.adorationPractices.contains a) = true
  allFruitsCovered :
    [ .deepenedUnionWithChrist, .spiritualLifePreserved, .separationFromSin
    , .venialSinsRemitted, .futureMortalSinsGuarded, .mysticalBodyUnity
    , .solidarityWithPoor ].all
      (fun fr => M.fruitsPresent.contains fr) = true
  allEschatologicalDimensionsCovered :
    [ .pledgeOfFutureGlory, .kingdomPassoverFulfillment
    , .veiledPresenceAwaitingParousia, .medicineOfImmortality ].all
      (fun d => M.eschatologicalDimensions.contains d) = true
  -- Substantive body propositions (CCC 1322..1405)
  hCompletesInitiation : M.completesInitiationAfterBaptismAndConfirmation
  hInstitutedAtLastSupper : M.institutedAtLastSupper
  hPerpetuatesCross : M.perpetuatesSacrificeOfCross
  hSourceAndSummit : M.isSourceAndSummitOfChristianLife
  hOtherSacramentsOrdered : M.otherSacramentsOrderedToIt
  hSignCauseUnity : M.signAndCauseOfEcclesialUnity
  hAnticipatesHeavenly : M.anticipatesHeavenlyLiturgy
  hSummaryOfFaith : M.summaryOfCatholicFaith
  hBreadAndWineSigns : M.breadAndWineCentralSigns
  hWordsAndEpiclesis : M.christWordsAndSpiritEpiclesis
  hLovingUntoEnd : M.lovingUntoTheEndWashingFeet
  hAttestedNT : M.attestedBySynopticsPaulAndJohn
  hFulfillsPassover : M.fulfillsOldCovenantPassover
  hApostlesPriests : M.constitutesApostlesNewCovenantPriests
  hRepeatCommand : M.commandToRepeatLiturgically
  hApostolicContinuity : M.apostolicBreakingOfBreadContinuity
  hSundayGathering : M.sundayResurrectionDayGathering
  hPilgrimAdvance : M.pilgrimAdvanceUntilReturn
  hJustinWitness : M.attestedSinceJustinMartyr
  hUnifiesWordTable : M.unifiesWordAndTable
  hMirrorsEmmaus : M.mirrorsEmmausJourney
  hChristPrincipalAgent : M.christPrincipalAgentThroughOrdained
  hActiveLaityAmen : M.activeLaityAmenParticipation
  hScriptureHomilyPrayers : M.includesScriptureHomilyAndPrayers
  hPresentsBreadWine : M.presentsBreadAndWineAtAltar
  hAnaphoraPreface : M.includesAnaphoraPrefaceThanksgiving
  hEpiclesisGiftsAssembly : M.includesEpiclesisOnGiftsAndAssembly
  hAnamnesisIntercessions : M.includesAnamnesisAndIntercessions
  hLordsPrayerFractionCommunion : M.includesLordsPrayerFractionAndCommunion
  hAncientAdmission : M.ancientAdmissionRequiresFaithBaptismAndLife
  hBoundByCommand : M.boundByLordsCommand
  hOffersCreationGifts : M.offersCreationGiftsConverted
  hThanksgivingToFather : M.isThanksgivingAndPraiseToFather
  hMakesPresentPassover : M.makesPresentUniquePassover
  hAnamnesisNotBareMemory : M.anamnesisMakesPresentNotBareMemory
  hTrulyPropitiatory : M.trulyPropitiatory
  hAppliesRedemptiveFruit : M.appliesRedemptiveFruit
  hChurchParticipates : M.churchParticipatesInHeadOffering
  hUnitesPopeBishop : M.unitesPopeAndLocalBishop
  hPresbyteriumDeacons : M.presbyteriumAndDeaconsAssociated
  hUnitesMarySaints : M.unitesMaryAndSaintsInGlory
  hOfferedForDeparted : M.offeredForFaithfulDeparted
  hChurchOfferedInOffering : M.churchOfferedInWhatSheOffers
  hEfficaciousConversion : M.efficaciousWordAndSpiritConversion
  hBeginsAtConsecration : M.beginsAtConsecration
  hPersistsWhileSpecies : M.persistsWhileSpeciesRemain
  hBreakingNotDivide : M.breakingDoesNotDivideChrist
  hSensesFailToDetect : ¬ M.sensesDetectChangeOfSubstance
  hFaithAssents : M.faithAssentsToSubstantialPresence
  hReliesDivineAuth : M.reliesOnDivineAuthority
  hChristCannotLie : M.christCannotLie
  hLatriaDue : M.worshipOfLatriaDue
  hTabernacleSick : M.tabernacleForSickAndAdoration
  hAdorationDuringOutside : M.adorationDuringAndOutsideMass
  hInseparablySacrificeBanquet : M.inseparablySacrificeAndBanquet
  hAltarSacrificeTable : M.altarRepresentsSacrificeAndTable
  hLordInvites : M.lordInvitesToReceive
  hRequiresGraceExam : M.requiresStateOfGraceAndExamination
  hFastDemeanor : M.fastAndDemeanorRecommended
  hFrequentRecommended : M.frequentCommunionRecommended
  hSundayAnnualPrecept : M.sundayAndAnnualPrecept
  hViaticum : M.servesAsViaticumAtDeath
  hDoesNotForgiveExistingMortal : ¬ M.eucharistForgivesExistingMortalSin
  hExistingMortalProperToPenance : M.existingMortalSinProperToPenance
  hRecognizeChristInPoor : M.mustRecognizeChristInPoor
  hWithholdingMercyDishonors : M.withholdingMercyDishonorsTable
  hLimitedEastern : M.limitedEasternCommunionWithApproval
  hReformationMemorialHope : M.reformationRetainsMemorialHope
  hPledgeGlory : M.pledgeOfLifeToCome
  hKingdomFulfillment : M.awaitsKingdomPassoverFulfillment
  hVeiledUntilParousia : M.presenceVeiledUntilParousia
  hMaranaTha : M.echoesMaranaThaInvocation
  hMedicineImmortality : M.medicineOfImmortality
  hPastoralCountSeven : M.pastoralAnchorCount = 7

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
The six *In Brief* `B40` bridge target propositions isolated from
`CanonicalSacramentOfEucharistBody` and supplied explicitly through
`IP-1820..IP-1825`.
-/
structure SacramentOfEucharistInBriefPredicates
    (M : CanonicalSacramentOfEucharistModel) where
  inBrief1406_citesJohnSixEternalLife : Prop
  inBrief1413_tridentineDogmaticTransubstantiation : Prop
  inBrief1414_reparationForSinsAndBenefits : Prop
  inBrief1417_minimumOncePerYearEasterObligation : Prop
  inBrief1418_visitExpressesGratitudeLoveDuty : Prop
  inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly : Prop

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Bundled explicit implicit-premise bridges (`IP-1820..IP-1825`) required for
complete *In Brief* `B40` (`CCC 1406..1419`) entailment.
-/
structure SacramentOfEucharistBridges
    (M : CanonicalSacramentOfEucharistModel)
    (IB : SacramentOfEucharistInBriefPredicates M) : Prop where
  ip1820 : IP1820_JohannineBreadOfLifeBridge
    M.lordInvitesToReceive
    M.medicineOfImmortality
    IB.inBrief1406_citesJohnSixEternalLife
  ip1821 : IP1821_TridentineTransubstantiationBridge
    M.kernelPresence
    (M.priorSubstanceSample ≠ M.consecratedSubstanceSample)
    M.persistsWhileSpeciesRemain
    IB.inBrief1413_tridentineDogmaticTransubstantiation
  ip1822 : IP1822_SacrificialReparationAndBenefitsBridge
    M.trulyPropitiatory
    M.offeredForFaithfulDeparted
    IB.inBrief1414_reparationForSinsAndBenefits
  ip1823 : IP1823_AnnualFrequencyPreceptBridge
    M.frequentCommunionRecommended
    M.sundayAndAnnualPrecept
    IB.inBrief1417_minimumOncePerYearEasterObligation
  ip1824 : IP1824_MysteriumFideiAdorationVisitBridge
    adjPastoralAnchor_1380
    M.worshipOfLatriaDue
    M.tabernacleForSickAndAdoration
    IB.inBrief1418_visitExpressesGratitudeLoveDuty
  ip1825 : IP1825_HeavenlyHeartAndMarianCommunionBridge
    M.eschatology
    M.pledgeOfLifeToCome
    M.unitesMaryAndSaintsInGlory
    IB.inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly

/-! ## Section 3: Dual-Blind Structural Equivalences & Cross-Track Bridges -/

/--
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
Re-export verifying injectivity of `BlindB`'s 11-title aspect mapping.
-/
theorem canonical_title_aspect_injective (t1 t2 : EucharisticTitle)
    (h : t1.aspect = t2.aspect) : t1 = t2 :=
  FormalCCC.BlindB.Pillar2.SacramentOfEucharist.eucharisticTitle_aspect_injective t1 t2 h

/--
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
Embeds all nine `BlindA` traditional titles injectively into `BlindB`'s 11-title carrier.
-/
def embedBlindATitle : BlindATitle → EucharisticTitle
  | .eucharistThanksgiving => .eucharistThanksgiving
  | .lordsSupper => .lordsSupper
  | .breakingOfBread => .breakingOfBread
  | .eucharisticAssembly => .synaxisAssembly
  | .paschalMemorial => .memorialOfPassover
  | .holySacrifice => .holySacrifice
  | .holyCommunion => .holyCommunion
  | .sanctaHolyThings => .sanctaMedicineViaticum
  | .holyMassMissa => .holyMassMissio

/-- Injectivity of `embedBlindATitle`. -/
theorem embedBlindATitle_injective (a b : BlindATitle)
    (h : embedBlindATitle a = embedBlindATitle b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/--
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
Bijection between `BlindA.CelebrationGreatPart` and `BlindB.LiturgyPart`.
-/
def greatPartToBlindB : CelebrationGreatPart → BlindBLiturgyPart
  | .wordProclamation => .liturgyOfTheWord
  | .eucharisticTable => .liturgyOfTheEucharist

def blindBToGreatPart : BlindBLiturgyPart → CelebrationGreatPart
  | .liturgyOfTheWord => .wordProclamation
  | .liturgyOfTheEucharist => .eucharisticTable

theorem canonical_greatPart_bijection :
    (∀ x, blindBToGreatPart (greatPartToBlindB x) = x) ∧
    (∀ y, greatPartToBlindB (blindBToGreatPart y) = y) := by
  constructor
  · intro x; cases x <;> rfl
  · intro y; cases y <;> rfl

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
Bijection between `BlindA.OfferingManner` and `BlindB.SacrificeManner`.
-/
def offeringMannerToBlindB : OfferingManner → BlindBSacrificeManner
  | .bloodyOnCross => .bloodyOnCross
  | .unbloodySacramental => .unbloodyInEucharist

def blindBToOfferingManner : BlindBSacrificeManner → OfferingManner
  | .bloodyOnCross => .bloodyOnCross
  | .unbloodyInEucharist => .unbloodySacramental

theorem canonical_offeringManner_bijection :
    (∀ x, blindBToOfferingManner (offeringMannerToBlindB x) = x) ∧
    (∀ y, offeringMannerToBlindB (blindBToOfferingManner y) = y) := by
  constructor
  · intro x; cases x <;> rfl
  · intro y; cases y <;> rfl

/--
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
Coarsening surjection mapping `BlindB`'s 8-constructor `ChristPresenceMode`
onto `BlindA`'s 6-constructor `ChristPresenceKind`, preserving the unique
substantial Eucharistic species mode.
-/
def presenceModeToBlindA : ChristPresenceMode → BlindAPresenceKind
  | .inWord => .inWordProclaimed
  | .inPrayer => .inEcclesialPrayer
  | .inGatheredAssembly => .inEcclesialPrayer
  | .inPoorSickImprisoned => .inPoorSickPrisoners
  | .inSacraments => .inSevenSacraments
  | .inMassSacrifice => .inSacrificeAndMinister
  | .inMinister => .inSacrificeAndMinister
  | .inEucharisticSpecies => .substantialUnderSpecies

theorem canonical_presenceMode_unique_preserved (m : ChristPresenceMode) :
    m.isSubstantialUnique = true ↔
      presenceModeToBlindA m = .substantialUnderSpecies := by
  cases m <;> decide

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Semantic equivalence of `BlindA`'s `EucharistRecipientState` and `BlindB`'s
`CommunicantState` when the recipient is in full communion holding Catholic faith.
-/
def blindARecipientToBlindB (s : BlindARecipientState) : BlindBCommunicantState :=
  { isBaptized := s.isBaptized
    hasSanctifyingGrace := s.hasSanctifyingGrace
    consciousOfMortalSin := s.consciousOfMortalSin
    hasPriorReconciliation := s.absolvedInPenance
    inFullEcclesialCommunion := true
    observesEucharisticFast := s.observedEucharisticFast
    hasReverentDemeanor := true
    holdsCatholicEucharisticFaith := true }

theorem canonical_blindA_blindB_worthy_reception_equiv (s : BlindARecipientState) :
    s.canReceiveWorthily = true ↔
      (blindARecipientToBlindB s).eligibleForOrdinaryCommunion = true := by
  simp [FormalCCC.BlindA.Pillar2.SacramentOfEucharist.EucharistRecipientState.canReceiveWorthily,
    FormalCCC.BlindB.Pillar2.SacramentOfEucharist.CommunicantState.eligibleForOrdinaryCommunion,
    blindARecipientToBlindB]

/-! ## Section 4: Direct Kernel Theorems & Anti-Heresy Refutations -/

/--
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Proves `CCC 1411` directly from `CanonicalSacramentOfEucharistBody` and
`Kernel.non_ordained_cannot_consecrate` — demonstrating that no implicit premise
is needed (correcting `BlindB`'s redundant bridge hypothesis).
-/
theorem body_entails_sacrament_valid_ordained
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.ministerRoleClaim = .bishop ∨ M.ministerRoleClaim = .priest := by
  rw [B.ministerRoleMatchesKernel]
  exact FormalCCC.BlindA.Pillar2.SacramentOfEucharist.valid_consecration_implies_ordained_minister
    B.kernelPresenceValid

/--
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Refutes any counterfeit model attempting deacon or lay consecration.
-/
theorem canonical_body_blocks_non_ordained_consecration
    {M : CanonicalSacramentOfEucharistModel}
    (hrole : M.ministerRoleClaim = .deacon ∨ M.ministerRoleClaim = .layOrUnbaptized) :
    CanonicalSacramentOfEucharistBody M → False := by
  intro B
  rcases body_entails_sacrament_valid_ordained B with hb | hp
  · rcases hrole with hd | hl
    · rw [hb] at hd; cases hd
    · rw [hb] at hl; cases hl
  · rcases hrole with hd | hl
    · rw [hp] at hd; cases hd
    · rw [hp] at hl; cases hl

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
Refutes merely symbolic and consubstantiation accounts under `Body`.
-/
theorem canonical_body_blocks_symbolic_and_consubstantiation
    {M : CanonicalSacramentOfEucharistModel}
    (hher : M.presenceModeClaim = .merelySymbolic ∨
            M.presenceModeClaim = .consubstantiation) :
    CanonicalSacramentOfEucharistBody M → False := by
  intro B
  rcases hher with hs | hc
  · rw [B.presenceModeTransubstantiation] at hs; cases hs
  · rw [B.presenceModeTransubstantiation] at hc; cases hc

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Under `Body`, a baptized person lacking sanctifying grace or conscious of
unabsolved mortal sin cannot receive worthily.
-/
theorem body_worthy_reception_requires_grace
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) (p : M.Person)
    (hw : M.personCanReceiveWorthily p) :
    M.personIsBaptized p ∧
    M.personHasSanctifyingGrace p ∧
    (¬ M.personConsciousOfMortalSin p ∨ M.personAbsolvedInPenance p) := by
  have h := (B.worthyReceptionIff p).mp hw
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/--
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
Refutes claiming that Eucharist directly forgives existing mortal sin without Penance.
-/
theorem canonical_body_blocks_mortal_sin_forgiveness_without_penance
    {M : CanonicalSacramentOfEucharistModel}
    (hforgive : M.eucharistForgivesExistingMortalSin) :
    CanonicalSacramentOfEucharistBody M → False :=
  fun B => B.hDoesNotForgiveExistingMortal hforgive

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
Refutes collapsing bloody Calvary manner and unbloody sacramental manner.
-/
theorem canonical_body_blocks_collapsed_victim_manner
    {M : CanonicalSacramentOfEucharistModel}
    (hsame : M.crossManner = M.altarManner) :
    CanonicalSacramentOfEucharistBody M → False :=
  fun B => B.distinctOfferingManner hsame

/--
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
Refutes erasing the apostolic-orders boundary between Eastern churches and
Reformation ecclesial communities.
-/
theorem canonical_body_blocks_ecumenical_orders_collapse
    {M : CanonicalSacramentOfEucharistModel}
    (hre : M.hasValidEucharist .reformationEcclesialCommunity) :
    CanonicalSacramentOfEucharistBody M → False :=
  fun B => B.reformationNoValidEucharist hre

/-! ## Section 5: Complete *In Brief* `B40` (`CCC 1406..1419`) Entailments -/

/-- @provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1406
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.lordInvitesToReceive ∧ IB.inBrief1406_citesJohnSixEternalLife :=
  ⟨B.hLordInvites,
    BR.ip1820.invitationAndImmortalityYieldJohnSixClaim
      B.hLordInvites B.hMedicineImmortality⟩

/-- @provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1407
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.isSourceAndSummitOfChristianLife ∧
    M.churchParticipatesInHeadOffering ∧
    M.isThanksgivingAndPraiseToFather :=
  ⟨B.hSourceAndSummit, B.hChurchParticipates, B.hThanksgivingToFather⟩

/-- @provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1408
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.unifiesWordAndTable ∧
    M.includesScriptureHomilyAndPrayers ∧
    M.includesAnaphoraPrefaceThanksgiving ∧
    M.includesLordsPrayerFractionAndCommunion :=
  ⟨B.hUnifiesWordTable, B.hScriptureHomilyPrayers,
    B.hAnaphoraPreface, B.hLordsPrayerFractionCommunion⟩

/-- @provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1409
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.makesPresentUniquePassover ∧ M.eucharistVictim = M.crossVictim :=
  ⟨B.hMakesPresentPassover, B.oneIdenticalVictim⟩

/-- @provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1410
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.christPrincipalAgentThroughOrdained ∧
    M.kernelPresence.ministerInPersonaChristiCapitis = true ∧
    M.eucharistVictim = M.crossVictim := by
  have hk := B.kernelPresenceValid
  simp only [EucharisticPresence.isValidConsecration, Bool.and_eq_true] at hk
  exact ⟨B.hChristPrincipalAgent, hk.1.1.1.1.1.1.1.2, B.oneIdenticalVictim⟩

/-- @provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1411
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.ministerRoleClaim = .bishop ∨ M.ministerRoleClaim = .priest :=
  body_entails_sacrament_valid_ordained B

/-- @provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1412
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.kernelPresence.wheatBreadUsed = true ∧
    M.kernelPresence.grapeWineUsed = true ∧
    M.kernelPresence.epiclesisInvoked = true ∧
    M.kernelPresence.wordsOfInstitutionSpoken = true := by
  have hk := B.kernelPresenceValid
  simp only [EucharisticPresence.isValidConsecration, Bool.and_eq_true] at hk
  exact ⟨hk.1.1.1.1.1.1.2, hk.1.1.1.1.1.2, hk.1.1.1.2, hk.1.1.1.1.2⟩

/-- @provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY -/
theorem body_entails_inBrief1413
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.presenceModeClaim = .substantialTransubstantiation ∧
    M.priorSubstanceSample ≠ M.consecratedSubstanceSample ∧
    M.consecratedAccidentsSample = M.priorAccidentsSample ∧
    IB.inBrief1413_tridentineDogmaticTransubstantiation :=
  ⟨B.presenceModeTransubstantiation,
    B.substanceActuallyChanged,
    B.accidentsActuallyPreserved,
    BR.ip1821.conversionAndEnduringSpeciesYieldDogmaticTerm
      M.kernelPresence.transubstantiation.modeIsTransubstantiation
      B.substanceActuallyChanged
      B.hPersistsWhileSpecies⟩

/-- @provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1414
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.offeredForFaithfulDeparted ∧ IB.inBrief1414_reparationForSinsAndBenefits :=
  ⟨B.hOfferedForDeparted,
    BR.ip1822.propitiationAndDepartedYieldReparationAndBenefits
      B.hTrulyPropitiatory B.hOfferedForDeparted⟩

/-- @provenance ccc_id=1415 span=0..222 register=R3_DEONTIC -/
theorem body_entails_inBrief1415
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.requiresStateOfGraceAndExamination ∧
    (∀ p : M.Person, M.personCanReceiveWorthily p → M.personHasSanctifyingGrace p) ∧
    (¬ M.personCanReceiveWorthily M.undisposedPersonSample) :=
  ⟨B.hRequiresGraceExam,
    fun p hw => (body_worthy_reception_requires_grace B p hw).2.1,
    B.undisposedSampleBaptizedYetUnworthy.2.2.2.2⟩

/-- @provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1416
    {M : CanonicalSacramentOfEucharistModel}
    (B : CanonicalSacramentOfEucharistBody M) :
    M.fruitsPresent.contains .deepenedUnionWithChrist = true ∧
    M.fruitsPresent.contains .venialSinsRemitted = true ∧
    M.fruitsPresent.contains .futureMortalSinsGuarded = true ∧
    M.fruitsPresent.contains .mysticalBodyUnity = true ∧
    (¬ M.eucharistForgivesExistingMortalSin) := by
  have hf := B.allFruitsCovered
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hf
  exact ⟨hf.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    B.hDoesNotForgiveExistingMortal⟩

/-- @provenance ccc_id=1417 span=0..176 register=R3_DEONTIC -/
theorem body_entails_inBrief1417
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.frequentCommunionRecommended ∧
    M.sundayAndAnnualPrecept ∧
    IB.inBrief1417_minimumOncePerYearEasterObligation :=
  ⟨B.hFrequentRecommended, B.hSundayAnnualPrecept,
    BR.ip1823.recommendationAndPreceptYieldAnnualMinimum
      B.hFrequentRecommended B.hSundayAnnualPrecept⟩

/-- @provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1418
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.worshipOfLatriaDue ∧ IB.inBrief1418_visitExpressesGratitudeLoveDuty :=
  ⟨B.hLatriaDue,
    BR.ip1824.latriaAndReservationYieldVisitDuty
      rfl B.hLatriaDue B.hTabernacleSick⟩

/-- @provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1419
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    M.pledgeOfLifeToCome ∧
    M.unitesMaryAndSaintsInGlory ∧
    IB.inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly :=
  ⟨B.hPledgeGlory, B.hUnitesMarySaints,
    BR.ip1825.pledgeAndHeavenlyUnionYieldHeartIdentification
      B.eschatologyNewHeavens B.hPledgeGlory B.hUnitesMarySaints⟩

/--
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Master entailment theorem deriving all 14 `B40` (*In Brief* `CCC 1406..1419`)
propositions from `CanonicalSacramentOfEucharistBody` and the six explicit
implicit-premise bridges (`IP-1820..IP-1825`).
-/
theorem body_entails_sacramentOfEucharist_inBrief
    {M : CanonicalSacramentOfEucharistModel}
    {IB : SacramentOfEucharistInBriefPredicates M}
    (B : CanonicalSacramentOfEucharistBody M)
    (BR : SacramentOfEucharistBridges M IB) :
    (M.lordInvitesToReceive ∧ IB.inBrief1406_citesJohnSixEternalLife) ∧
    (M.isSourceAndSummitOfChristianLife ∧ M.churchParticipatesInHeadOffering ∧
      M.isThanksgivingAndPraiseToFather) ∧
    (M.unifiesWordAndTable ∧ M.includesScriptureHomilyAndPrayers ∧
      M.includesAnaphoraPrefaceThanksgiving ∧ M.includesLordsPrayerFractionAndCommunion) ∧
    (M.makesPresentUniquePassover ∧ M.eucharistVictim = M.crossVictim) ∧
    (M.christPrincipalAgentThroughOrdained ∧
      M.kernelPresence.ministerInPersonaChristiCapitis = true ∧
      M.eucharistVictim = M.crossVictim) ∧
    (M.ministerRoleClaim = .bishop ∨ M.ministerRoleClaim = .priest) ∧
    (M.kernelPresence.wheatBreadUsed = true ∧ M.kernelPresence.grapeWineUsed = true ∧
      M.kernelPresence.epiclesisInvoked = true ∧
      M.kernelPresence.wordsOfInstitutionSpoken = true) ∧
    (M.presenceModeClaim = .substantialTransubstantiation ∧
      M.priorSubstanceSample ≠ M.consecratedSubstanceSample ∧
      M.consecratedAccidentsSample = M.priorAccidentsSample ∧
      IB.inBrief1413_tridentineDogmaticTransubstantiation) ∧
    (M.offeredForFaithfulDeparted ∧ IB.inBrief1414_reparationForSinsAndBenefits) ∧
    (M.requiresStateOfGraceAndExamination ∧
      (∀ p : M.Person, M.personCanReceiveWorthily p → M.personHasSanctifyingGrace p) ∧
      (¬ M.personCanReceiveWorthily M.undisposedPersonSample)) ∧
    (M.fruitsPresent.contains .deepenedUnionWithChrist = true ∧
      M.fruitsPresent.contains .venialSinsRemitted = true ∧
      M.fruitsPresent.contains .futureMortalSinsGuarded = true ∧
      M.fruitsPresent.contains .mysticalBodyUnity = true ∧
      (¬ M.eucharistForgivesExistingMortalSin)) ∧
    (M.frequentCommunionRecommended ∧ M.sundayAndAnnualPrecept ∧
      IB.inBrief1417_minimumOncePerYearEasterObligation) ∧
    (M.worshipOfLatriaDue ∧ IB.inBrief1418_visitExpressesGratitudeLoveDuty) ∧
    (M.pledgeOfLifeToCome ∧ M.unitesMaryAndSaintsInGlory ∧
      IB.inBrief1419_identifiesWithChristsHeartAndHeavenlyAssembly) :=
  ⟨body_entails_inBrief1406 B BR,
    body_entails_inBrief1407 B,
    body_entails_inBrief1408 B,
    body_entails_inBrief1409 B,
    body_entails_inBrief1410 B,
    body_entails_inBrief1411 B,
    body_entails_inBrief1412 B,
    body_entails_inBrief1413 B BR,
    body_entails_inBrief1414 B BR,
    body_entails_inBrief1415 B,
    body_entails_inBrief1416 B,
    body_entails_inBrief1417 B BR,
    body_entails_inBrief1418 B BR,
    body_entails_inBrief1419 B BR⟩

/-! ## Section 6: Exhaustive Structural Provenance Verification (`CCC 1322..1419`) -/

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1323 span=0..509 register=R2_SACRAMENTAL
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1325 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=1326 span=0..150 register=R2_SACRAMENTAL
@provenance ccc_id=1327 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=1328 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1329 span=0..849 register=R2_SACRAMENTAL
@provenance ccc_id=1330 span=0..751 register=R2_SACRAMENTAL
@provenance ccc_id=1331 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1332 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
@provenance ccc_id=1335 span=0..484 register=R4_PASTORAL
@provenance ccc_id=1336 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1337 span=0..552 register=R2_SACRAMENTAL
@provenance ccc_id=1338 span=0..304 register=R2_SACRAMENTAL
@provenance ccc_id=1339 span=0..885 register=R2_SACRAMENTAL
@provenance ccc_id=1340 span=0..397 register=R2_SACRAMENTAL
@provenance ccc_id=1341 span=0..339 register=R2_SACRAMENTAL
@provenance ccc_id=1342 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1343 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1344 span=0..270 register=R2_SACRAMENTAL
@provenance ccc_id=1345 span=0..1617 register=R2_SACRAMENTAL
@provenance ccc_id=1346 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1347 span=0..230 register=R2_SACRAMENTAL
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1349 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1350 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=1351 span=0..523 register=R4_PASTORAL
@provenance ccc_id=1352 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1353 span=0..593 register=R2_SACRAMENTAL
@provenance ccc_id=1354 span=0..544 register=R2_SACRAMENTAL
@provenance ccc_id=1355 span=0..552 register=R2_SACRAMENTAL
@provenance ccc_id=1356 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1357 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1358 span=0..207 register=R2_SACRAMENTAL
@provenance ccc_id=1359 span=0..452 register=R2_SACRAMENTAL
@provenance ccc_id=1360 span=0..271 register=R2_SACRAMENTAL
@provenance ccc_id=1361 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1362 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1363 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1364 span=0..394 register=R2_SACRAMENTAL
@provenance ccc_id=1365 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1368 span=0..879 register=R2_SACRAMENTAL
@provenance ccc_id=1369 span=0..1070 register=R2_SACRAMENTAL
@provenance ccc_id=1370 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1371 span=0..837 register=R2_SACRAMENTAL
@provenance ccc_id=1372 span=0..683 register=R2_SACRAMENTAL
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1375 span=0..1083 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1379 span=0..587 register=R2_SACRAMENTAL
@provenance ccc_id=1380 span=0..898 register=R4_PASTORAL
@provenance ccc_id=1381 span=0..827 register=R1_ONTOLOGY
@provenance ccc_id=1382 span=0..413 register=R2_SACRAMENTAL
@provenance ccc_id=1383 span=0..1045 register=R2_SACRAMENTAL
@provenance ccc_id=1384 span=0..211 register=R2_SACRAMENTAL
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1386 span=0..639 register=R4_PASTORAL
@provenance ccc_id=1387 span=0..244 register=R2_SACRAMENTAL
@provenance ccc_id=1388 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1389 span=0..365 register=R3_DEONTIC
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1391 span=0..713 register=R2_SACRAMENTAL
@provenance ccc_id=1392 span=0..461 register=R2_SACRAMENTAL
@provenance ccc_id=1393 span=0..685 register=R2_SACRAMENTAL
@provenance ccc_id=1394 span=0..806 register=R2_SACRAMENTAL
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1396 span=0..1044 register=R2_SACRAMENTAL
@provenance ccc_id=1397 span=0..462 register=R3_DEONTIC
@provenance ccc_id=1398 span=0..409 register=R4_PASTORAL
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
@provenance ccc_id=1401 span=0..379 register=R2_SACRAMENTAL
@provenance ccc_id=1402 span=0..466 register=R2_SACRAMENTAL
@provenance ccc_id=1403 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1404 span=0..432 register=R2_SACRAMENTAL
@provenance ccc_id=1405 span=0..381 register=R2_SACRAMENTAL
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1407 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1408 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1410 span=0..277 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1412 span=0..311 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1414 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1417 span=0..176 register=R3_DEONTIC
@provenance ccc_id=1418 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Exhaustive list of all 98 verified `ProvenanceSpan` records for `CCC 1322..1419`.
-/
def adjEucharistSpans : List ProvenanceSpan :=
  FormalCCC.BlindA.Pillar2.SacramentOfEucharist.eucharistSpans

/--
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
Confirms all 98 adjudicated spans fit exact `adjEucharistNodes` bounds and registers.
-/
theorem adjEucharistSpans_fit_pillar2 :
    adjEucharistSpans.length = 98 ∧
    adjEucharistNodes.length = 98 ∧
    (List.zipWith ProvenanceSpan.fitsNode adjEucharistSpans adjEucharistNodes).all id = true := by
  exact FormalCCC.BlindA.Pillar2.SacramentOfEucharist.eucharistSpans_fit_pillar2

end FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist
