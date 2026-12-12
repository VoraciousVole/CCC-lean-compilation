import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap

/-!
Track B (Epistemically Isolated) Autoformalization of Pilot 2 (`P2_07_SacramentOfBaptism`):
Body `CCC 1213..1274` and *In Brief* `CCC 1275..1284` (`inBriefBlock_38` / `B38`).

Design invariants:
- Zero incomplete proofs, zero custom doctrinal postulates, zero vacuous `True` theorems.
- Every `R4_PASTORAL` paragraph (`1217, 1218, 1219, 1221, 1222`) is anchored via
  `FormalCCC.Kernel.PastoralAnchor`, `LiturgicalPrayerAnchor`, and `TypologicalPrefiguration`.
- All `R2_SACRAMENTAL` body norms (`1213..1274`) map cleanly onto `FormalCCC.Kernel.Sacramental`
  and `FormalCCC.Kernel.Core` with constructive non-trivial model witnesses.
- Direct *In Brief* entailments (`1276, 1278, 1279`) are proved directly from the body doctrine;
  cross-article, scope-compression, and implicit-bridge premises (`1275, 1277, 1280..1284`)
  are isolated explicitly as typed hypothesis parameters on the entailment theorems.
-/

namespace FormalCCC.BlindB.Pillar2.Baptism

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ==========================================================================
    SECTION 1: Cluster Reference, In-Brief Block Alignment, & Pastoral Anchors
    ========================================================================== -/

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
/-- Structural reference for cluster `P2_07_SacramentOfBaptism` (`CCC 1213..1284`). -/
def baptismClusterRef : ClusterRef :=
  { clusterId := "P2_07_SacramentOfBaptism"
    pillar := 2
    startId := 1213
    endId := 1284
    dominantRegister := .R2_SACRAMENTAL }

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
/-- Cluster boundary validity for `P2_07_SacramentOfBaptism`. -/
theorem baptismClusterRef_valid : baptismClusterRef.isValid = true := rfl

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL -/
/-- Alignment with `FormalCCC.Structure.inBriefBlock_38` (`B38`: 62 body, 10 In-Brief). -/
theorem baptismInBriefBlock_aligned :
    inBriefBlock_38.blockId = "B38" ∧
    inBriefBlock_38.pillar = 2 ∧
    inBriefBlock_38.bodyIds.length = 62 ∧
    inBriefBlock_38.inBriefIds.length = 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def baptismHierarchyPath : List String :=
  [ "Part 2: The Celebration of the Christian Mystery"
  , "Section 2: The Seven Sacraments of the Church"
  , "Chapter 1: The Sacraments of Christian Initiation"
  , "Article 1: The Sacrament of Baptism" ]

private def baptismSummaryIds : List Nat :=
  [1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284]

/-! @provenance ccc_id=1217 span=0..419 register=R4_PASTORAL -/
/-- Structural node for `CCC 1217` (Easter Vigil water-blessing prayer introducing Baptism typology). -/
def node_1217 : ParagraphNode :=
  { cccId := 1217
    pillar := 2
    hierarchyPath := baptismHierarchyPath
    isInBrief := false
    summarizesBodyIds := []
    summarizedByInBriefIds := baptismSummaryIds
    textSha256 := "2bfd82e8b2344fed3ba3fb16ddf453cf59851d181abcf1243ef55bc4f6790479"
    charLength := 419
    editionNote := none
    marginCrossRefs := []
    footnotes := [{ footnoteNum := 11, category := .LITURGICAL }]
    primaryRegister := .R4_PASTORAL
    secondaryRegisters := [.R2_SACRAMENTAL] }

/-! @provenance ccc_id=1217 span=0..419 register=R4_PASTORAL -/
/-- Verified pastoral anchor for `CCC 1217`. -/
def pastoralAnchor_1217 : PastoralAnchor :=
  { node := node_1217
    span := { cccId := 1217, spanStart := 0, spanEnd := 419, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1217 span=0..419 register=R4_PASTORAL -/
/-- Verified liturgical prayer anchor for Easter Vigil water blessing (`CCC 1217`). -/
def liturgicalAnchor_1217 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1217
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-! @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL -/
/-- Structural node for `CCC 1218` (primordial creation waters overshadowed by Spirit). -/
def node_1218 : ParagraphNode :=
  { cccId := 1218
    pillar := 2
    hierarchyPath := baptismHierarchyPath
    isInBrief := false
    summarizesBodyIds := []
    summarizedByInBriefIds := baptismSummaryIds
    textSha256 := "17fb416e48953d6e08594735382ba0a9d1e9bcc2179fdc0e893db0eb26b01d94"
    charLength := 296
    editionNote := none
    marginCrossRefs := [344, 694]
    footnotes :=
      [ { footnoteNum := 12, category := .SCRIPTURE }
      , { footnoteNum := 13, category := .LITURGICAL } ]
    primaryRegister := .R4_PASTORAL
    secondaryRegisters := [.R2_SACRAMENTAL] }

/-! @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL -/
/-- Verified pastoral anchor for `CCC 1218`. -/
def pastoralAnchor_1218 : PastoralAnchor :=
  { node := node_1218
    span := { cccId := 1218, spanStart := 0, spanEnd := 296, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL -/
/-- Liturgical and typological anchor for creation waters prefiguring Baptism (`CCC 1218`). -/
def typology_1218 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1218
    figureKind := .creationWaters
    fulfillmentCccIds := [1223, 1224]
    fulfillmentIdsValid := rfl }

/-! @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL -/
/-- Liturgical prayer anchor for creation waters blessing (`CCC 1218`). -/
def liturgicalAnchor_1218 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1218
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-! @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL -/
/-- Structural node for `CCC 1219` (Noah's ark and the Great Flood prefiguring salvation). -/
def node_1219 : ParagraphNode :=
  { cccId := 1219
    pillar := 2
    hierarchyPath := baptismHierarchyPath
    isInBrief := false
    summarizesBodyIds := []
    summarizedByInBriefIds := baptismSummaryIds
    textSha256 := "bdae3777d511cdd79ea0497d04bdf9bc39cafd54872f22d828fd7fa52904717d"
    charLength := 270
    editionNote := none
    marginCrossRefs := [701, 845]
    footnotes :=
      [ { footnoteNum := 14, category := .SCRIPTURE }
      , { footnoteNum := 15, category := .LITURGICAL } ]
    primaryRegister := .R4_PASTORAL
    secondaryRegisters := [.R2_SACRAMENTAL] }

/-! @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL -/
/-- Verified pastoral anchor for `CCC 1219`. -/
def pastoralAnchor_1219 : PastoralAnchor :=
  { node := node_1219
    span := { cccId := 1219, spanStart := 0, spanEnd := 270, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL -/
/-- Typological prefiguration anchor for Noah's ark and flood (`CCC 1219`). -/
def typology_1219 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1219
    figureKind := .floodArk
    fulfillmentCccIds := [1223, 1262, 1263]
    fulfillmentIdsValid := rfl }

/-! @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL -/
/-- Liturgical prayer anchor for flood typology (`CCC 1219`). -/
def liturgicalAnchor_1219 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1219
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-! @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL -/
/-- Structural node for `CCC 1221` (Red Sea crossing prefiguring baptismal liberation). -/
def node_1221 : ParagraphNode :=
  { cccId := 1221
    pillar := 2
    hierarchyPath := baptismHierarchyPath
    isInBrief := false
    summarizesBodyIds := []
    summarizedByInBriefIds := baptismSummaryIds
    textSha256 := "93247e3785b6b1f9130a273e37f40842fad5d4bf1a97efbeae265053283ef374"
    charLength := 321
    editionNote := none
    marginCrossRefs := []
    footnotes := [{ footnoteNum := 16, category := .LITURGICAL }]
    primaryRegister := .R4_PASTORAL
    secondaryRegisters := [.R2_SACRAMENTAL] }

/-! @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL -/
/-- Verified pastoral anchor for `CCC 1221`. -/
def pastoralAnchor_1221 : PastoralAnchor :=
  { node := node_1221
    span := { cccId := 1221, spanStart := 0, spanEnd := 321, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL -/
/-- Typological prefiguration anchor for Red Sea liberation (`CCC 1221`). -/
def typology_1221 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1221
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1223, 1239, 1263]
    fulfillmentIdsValid := rfl }

/-! @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL -/
/-- Liturgical prayer anchor for Red Sea water blessing (`CCC 1221`). -/
def liturgicalAnchor_1221 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1221
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-! @provenance ccc_id=1222 span=0..258 register=R4_PASTORAL -/
/-- Structural node for `CCC 1222` (Jordan River crossing prefiguring eternal inheritance). -/
def node_1222 : ParagraphNode :=
  { cccId := 1222
    pillar := 2
    hierarchyPath := baptismHierarchyPath
    isInBrief := false
    summarizesBodyIds := []
    summarizedByInBriefIds := baptismSummaryIds
    textSha256 := "959aae91dd5ca617c4377510c23a507d736386d24bb6b0c5243b184fa1206b2d"
    charLength := 258
    editionNote := none
    marginCrossRefs := []
    footnotes := []
    primaryRegister := .R4_PASTORAL
    secondaryRegisters := [.R2_SACRAMENTAL] }

/-! @provenance ccc_id=1222 span=0..258 register=R4_PASTORAL -/
/-- Verified pastoral anchor for `CCC 1222`. -/
def pastoralAnchor_1222 : PastoralAnchor :=
  { node := node_1222
    span := { cccId := 1222, spanStart := 0, spanEnd := 258, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-! @provenance ccc_id=1222 span=0..258 register=R4_PASTORAL -/
/-- Typological prefiguration anchor for Jordan crossing (`CCC 1222`). -/
def typology_1222 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1222
    figureKind := .jordanCrossing
    fulfillmentCccIds := [1223]
    fulfillmentIdsValid := rfl }

/-! @provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
    @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
    @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
    @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
    @provenance ccc_id=1222 span=0..258 register=R4_PASTORAL -/
/-- All five `R4_PASTORAL` paragraphs in `1213..1284` grouped cleanly as verified anchors. -/
def baptismPastoralAnchors : List PastoralAnchor :=
  [ pastoralAnchor_1217
  , pastoralAnchor_1218
  , pastoralAnchor_1219
  , pastoralAnchor_1221
  , pastoralAnchor_1222 ]

/-! @provenance ccc_id=1217 span=0..419 register=R4_PASTORAL -/
/-- Non-vacuous structural guarantee on all five `R4_PASTORAL` anchors in `1213..1284`. -/
theorem baptismPastoralAnchors_valid_and_distinct :
    baptismPastoralAnchors.length = 5 ∧
    (baptismPastoralAnchors.map (·.node.cccId)) = [1217, 1218, 1219, 1221, 1222] ∧
    (baptismPastoralAnchors.map (·.node.cccId)).Nodup ∧
    (∀ pa ∈ baptismPastoralAnchors,
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength) := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro pa hmem
  simp only [baptismPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩

/-! @provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
    @provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
    @provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
    @provenance ccc_id=1222 span=0..258 register=R4_PASTORAL -/
/-- All four Old Testament baptismal typologies point to `CCC 1223` fulfillment. -/
theorem baptismTypologies_fulfilled_in_Christ :
    ∀ tp ∈ [typology_1218, typology_1219, typology_1221, typology_1222],
      1223 ∈ tp.fulfillmentCccIds ∧ tp.fulfillmentCccIds.all validParagraphId = true := by
  intro tp hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-! ==========================================================================
    SECTION 2: Sacramental Matter, Form, Tradition, & State-Machine Config
    ========================================================================== -/

/-! @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL -/
/-- Valid water ablution modes in Baptism: triple immersion, triple pouring, or emergency pouring. -/
inductive WaterAblutionMode where
  | tripleImmersion
  | tripleInfusion
  | emergencyInfusion
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL -/
/-- True iff the mode instantiates water immersion or pouring over the candidate's head. -/
def WaterAblutionMode.isValidWaterRite : WaterAblutionMode → Bool
  | .tripleImmersion => true
  | .tripleInfusion => true
  | .emergencyInfusion => true

/-! @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL -/
/-- True iff the ablution mode is one of the canonical triple forms (`CCC 1239`). -/
def WaterAblutionMode.isCanonicalTripleMode : WaterAblutionMode → Bool
  | .tripleImmersion => true
  | .tripleInfusion => true
  | .emergencyInfusion => false

/-! @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
    @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
    @provenance ccc_id=1244 span=216..720 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
/-- Liturgical tradition families distinguished explicitly in `CCC 1233, 1240, 1242, 1244, 1256`. -/
inductive BaptismalLiturgicalTradition where
  | latin
  | eastern
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1228 span=118..223 register=R2_SACRAMENTAL -/
/-- Verbal sacramental forms of Baptism (`CCC 1240`, plus non-Trinitarian invalid form). -/
inductive BaptismalVerbalForm where
  | latinIndicativeTrinitarian
  | easternPassiveTrinitarian
  | defectiveNonTrinitarian
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL -/
/-- True iff the verbal form explicitly invokes Father, Son, and Holy Spirit. -/
def BaptismalVerbalForm.invokesTrinity : BaptismalVerbalForm → Bool
  | .latinIndicativeTrinitarian => true
  | .easternPassiveTrinitarian => true
  | .defectiveNonTrinitarian => false

/-! @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL -/
/-- Mapping of baptismal verbal form to `Kernel.SacramentalForm`. -/
def BaptismalVerbalForm.toSacramentalForm (f : BaptismalVerbalForm) : SacramentalForm :=
  { kind := .baptism
    isProperForm := f.invokesTrinity
    trinitarianInvocation := f.invokesTrinity }

/-! @provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL
    @provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL
    @provenance ccc_id=1231 span=200..406 register=R2_SACRAMENTAL
    @provenance ccc_id=1232 span=0..220 register=R2_SACRAMENTAL
    @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
    @provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL
    @provenance ccc_id=1248 span=0..567 register=R2_SACRAMENTAL -/
/-- Concrete initiation order across adult RCIA, Eastern infant, and Roman infant practice. -/
inductive BaptismalInitiationOrder where
  | adultCatechumenateSingleCelebration
  | easternInfantImmediateInitiation
  | romanInfantDeferredConfirmationEucharist
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL
    @provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL
    @provenance ccc_id=1236 span=173..294 register=R2_SACRAMENTAL
    @provenance ccc_id=1237 span=0..256 register=R2_SACRAMENTAL
    @provenance ccc_id=1238 span=0..285 register=R2_SACRAMENTAL
    @provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL
    @provenance ccc_id=1243 span=241..364 register=R2_SACRAMENTAL
    @provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL -/
/-- Liturgical and mystagogical rites surrounding the essential baptismal celebration. -/
structure CelebrationRitesProfile where
  /-- @provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL -/
  ritesSignifyAndEffectGrace : Bool
  /-- @provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL -/
  signOfCrossAtThreshold : Bool
  /-- @provenance ccc_id=1236 span=173..294 register=R2_SACRAMENTAL -/
  wordProclamationElicitsFaith : Bool
  /-- @provenance ccc_id=1237 span=0..256 register=R2_SACRAMENTAL -/
  exorcismAnointingAndSatanRenunciation : Bool
  /-- @provenance ccc_id=1238 span=0..285 register=R2_SACRAMENTAL -/
  waterConsecratedByEpiclesis : Bool
  /-- @provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL -/
  postBaptismalChrismSignifiesSpirit : Bool
  /-- @provenance ccc_id=1243 span=241..364 register=R2_SACRAMENTAL -/
  whiteGarmentCandleAndOurFatherEntitlement : Bool
  /-- @provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL -/
  solemnConcludingAndMaternalBlessing : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL -/
/-- Check that all celebratory liturgical rites are intact for ordinary solemn celebration. -/
def CelebrationRitesProfile.isCompleteLiturgicalCelebration (r : CelebrationRitesProfile) : Bool :=
  r.ritesSignifyAndEffectGrace &&
  r.signOfCrossAtThreshold &&
  r.wordProclamationElicitsFaith &&
  r.exorcismAnointingAndSatanRenunciation &&
  r.waterConsecratedByEpiclesis &&
  r.postBaptismalChrismSignifiesSpirit &&
  r.whiteGarmentCandleAndOurFatherEntitlement &&
  r.solemnConcludingAndMaternalBlessing

/-! @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
/-- Tradition-sensitive ordinary minister predicate (`CCC 1256`: deacon ordinary in Latin Church). -/
def isOrdinaryMinisterInTradition
    (trad : BaptismalLiturgicalTradition) (role : MinisterialRole) : Bool :=
  match trad, role with
  | _, .bishop => true
  | _, .priest => true
  | .latin, .deacon => true
  | .eastern, .deacon => false
  | _, .layOrUnbaptized => false

/-! @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
    @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Full configuration for evaluating a baptismal celebration state transition. -/
structure BaptismalCelebrationConfig where
  tradition : BaptismalLiturgicalTradition
  waterUsed : Bool
  ablution : WaterAblutionMode
  verbalForm : BaptismalVerbalForm
  minister : SacramentalMinister
  intention : MinisterialIntention
  isLivingHuman : Bool
  alreadyBaptized : Bool
  isInfant : Bool
  initiationOrder : BaptismalInitiationOrder
  hasFaithOrEcclesialProxy : Bool
  freeOfMoralObstacle : Bool
  openToGrace : Bool
  context : EcclesialContext
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL -/
/--
Projection of `BaptismalCelebrationConfig` into `Kernel.SacramentalConfig`.
Enforces `CCC 1246` eligibility (`isLivingHuman && !alreadyBaptized`) directly.
-/
def BaptismalCelebrationConfig.toKernelConfig
    (cfg : BaptismalCelebrationConfig) : SacramentalConfig :=
  { sacrament := .baptism
    matter :=
      { kind := .baptism
        isProperMatter := cfg.waterUsed && cfg.ablution.isValidWaterRite
        physicalSign := "water" }
    form := cfg.verbalForm.toSacramentalForm
    minister := cfg.minister
    intention := cfg.intention
    recipient :=
      { isLivingHuman := cfg.isLivingHuman
        eligibleRecipient := cfg.isLivingHuman && !cfg.alreadyBaptized
        hasFaithOrEcclesialProxy := cfg.hasFaithOrEcclesialProxy
        freeOfMoralObstacle := cfg.freeOfMoralObstacle
        openToGrace := cfg.openToGrace }
    context := cfg.context }

/-! @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL -/
/-- Exact formalization of `CCC 1246`: only an unbaptized living human is eligible for Baptism. -/
theorem toKernelConfig_eligible_iff_unbaptized_living (cfg : BaptismalCelebrationConfig) :
    cfg.toKernelConfig.recipient.eligibleRecipient = true ↔
      (cfg.isLivingHuman = true ∧ cfg.alreadyBaptized = false) := by
  simp [BaptismalCelebrationConfig.toKernelConfig, Bool.and_eq_true]

/-! @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
/-- In the Latin Church, bishop, priest, and deacon are ordinary ministers of Baptism (`CCC 1256`). -/
theorem latin_ordinary_ministers :
    isOrdinaryMinisterInTradition .latin .bishop = true ∧
    isOrdinaryMinisterInTradition .latin .priest = true ∧
    isOrdinaryMinisterInTradition .latin .deacon = true ∧
    isOrdinaryMinisterInTradition .latin .layOrUnbaptized = false := by
  decide

/-! @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
/-- Tradition asymmetry (`CCC 1256`): deacon is ordinary in Latin Church, not in Eastern specification. -/
theorem eastern_vs_latin_deacon_ordinary :
    isOrdinaryMinisterInTradition .latin .deacon = true ∧
    isOrdinaryMinisterInTradition .eastern .deacon = false := by
  decide

/-! ==========================================================================
    SECTION 3: Doctrinal Sub-Structures Across CCC 1213..1274
    ========================================================================== -/

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
    @provenance ccc_id=1214 span=146..299 register=R2_SACRAMENTAL
    @provenance ccc_id=1215 span=92..221 register=R2_SACRAMENTAL
    @provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL
    @provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL
    @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL
    @provenance ccc_id=1224 span=0..312 register=R2_SACRAMENTAL
    @provenance ccc_id=1225 span=0..444 register=R2_SACRAMENTAL
    @provenance ccc_id=1226 span=156..310 register=R2_SACRAMENTAL
    @provenance ccc_id=1227 span=0..530 register=R2_SACRAMENTAL
    @provenance ccc_id=1228 span=118..223 register=R2_SACRAMENTAL -/
/-- Foundation, biblical names, paschal origin, and Christ's institution of Baptism (`CCC 1213..1228`). -/
structure BaptismalInstitutionAndMeaning where
  /-- @provenance ccc_id=1213 span=0..172 register=R2_SACRAMENTAL -/
  basisOfChristianLifeAndDoorToSacraments : Bool
  /-- @provenance ccc_id=1213 span=173..402 register=R2_SACRAMENTAL -/
  regenerationThroughWaterInWord : Bool
  /-- @provenance ccc_id=1214 span=146..299 register=R2_SACRAMENTAL -/
  plungeSymbolizesBurialAndResurrection : Bool
  /-- @provenance ccc_id=1215 span=92..221 register=R2_SACRAMENTAL -/
  washingSignifiesAndEffectsBirthOfWaterAndSpirit : Bool
  /-- @provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL -/
  enlightenmentAndGratuitousGiftWithoutPriorMerit : Bool
  /-- @provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL -/
  waterSymbolizesLifeAndDeathWithChrist : Bool
  /-- @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
  fulfillsOTPrefigurationsAndJordanBaptism : Bool
  /-- @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
  mandateMt28MakeDisciplesBaptizeTrinityTeachAll : Bool
  /-- @provenance ccc_id=1224 span=0..312 register=R2_SACRAMENTAL -/
  kenoticSubmissionAndTrinitarianManifestation : Bool
  /-- @provenance ccc_id=1225 span=0..444 register=R2_SACRAMENTAL -/
  passoverCrossOpenedFountainOfBaptism : Bool
  /-- @provenance ccc_id=1226 span=156..310 register=R2_SACRAMENTAL -/
  pentecostPreachingAndFaithLinkedAdministration : Bool
  /-- @provenance ccc_id=1227 span=0..530 register=R2_SACRAMENTAL -/
  paulineCommunionInDeathBurialResurrection : Bool
  /-- @provenance ccc_id=1228 span=118..223 register=R2_SACRAMENTAL -/
  wordJoinedToMaterialWaterMakesSacrament : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `BaptismalInstitutionAndMeaning`. -/
def BaptismalInstitutionAndMeaning.isComplete (x : BaptismalInstitutionAndMeaning) : Bool :=
  x.basisOfChristianLifeAndDoorToSacraments &&
  x.regenerationThroughWaterInWord &&
  x.plungeSymbolizesBurialAndResurrection &&
  x.washingSignifiesAndEffectsBirthOfWaterAndSpirit &&
  x.enlightenmentAndGratuitousGiftWithoutPriorMerit &&
  x.waterSymbolizesLifeAndDeathWithChrist &&
  x.fulfillsOTPrefigurationsAndJordanBaptism &&
  x.mandateMt28MakeDisciplesBaptizeTrinityTeachAll &&
  x.kenoticSubmissionAndTrinitarianManifestation &&
  x.passoverCrossOpenedFountainOfBaptism &&
  x.pentecostPreachingAndFaithLinkedAdministration &&
  x.paulineCommunionInDeathBurialResurrection &&
  x.wordJoinedToMaterialWaterMakesSacrament

/-! @provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL
    @provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL
    @provenance ccc_id=1231 span=200..406 register=R2_SACRAMENTAL
    @provenance ccc_id=1232 span=0..220 register=R2_SACRAMENTAL
    @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
    @provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
    @provenance ccc_id=1244 span=216..720 register=R2_SACRAMENTAL
    @provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL
    @provenance ccc_id=1248 span=0..567 register=R2_SACRAMENTAL
    @provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL -/
/-- Catechumenate, unity of three initiation sacraments, and East/West order (`CCC 1229..1233, 1242, 1244, 1247..1249`). -/
structure InitiationEconomyAndCatechumenate where
  /-- @provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL -/
  essentialElementsWordConversionFaithBaptismSpiritEucharist : Bool
  /-- @provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL -/
  historicalPreparatoryCatechumenateRites : Bool
  /-- @provenance ccc_id=1231 span=200..406 register=R2_SACRAMENTAL -/
  infantBaptismRequiresPostBaptismalCatechumenate : Bool
  /-- @provenance ccc_id=1232 span=0..220 register=R2_SACRAMENTAL -/
  vaticanIIRestoredAdultCatechumenateRCIA : Bool
  /-- @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL -/
  triadBaptismConfirmationEucharistAccomplishesInitiation : Bool
  /-- @provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL -/
  confirmationCompletesBaptismalAnointing : Bool
  /-- @provenance ccc_id=1244 span=216..720 register=R2_SACRAMENTAL -/
  eucharistFeedsWithBodyAndBloodOfChrist : Bool
  /-- @provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL -/
  adultCatechumenateDisposesForAllThreeSacraments : Bool
  /-- @provenance ccc_id=1248 span=0..567 register=R2_SACRAMENTAL -/
  catechumenateMaturesFaithInEcclesialUnion : Bool
  /-- @provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL -/
  catechumensAlreadyJoinedToChurchHousehold : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `InitiationEconomyAndCatechumenate`. -/
def InitiationEconomyAndCatechumenate.isComplete (x : InitiationEconomyAndCatechumenate) : Bool :=
  x.essentialElementsWordConversionFaithBaptismSpiritEucharist &&
  x.historicalPreparatoryCatechumenateRites &&
  x.infantBaptismRequiresPostBaptismalCatechumenate &&
  x.vaticanIIRestoredAdultCatechumenateRCIA &&
  x.triadBaptismConfirmationEucharistAccomplishesInitiation &&
  x.confirmationCompletesBaptismalAnointing &&
  x.eucharistFeedsWithBodyAndBloodOfChrist &&
  x.adultCatechumenateDisposesForAllThreeSacraments &&
  x.catechumenateMaturesFaithInEcclesialUnion &&
  x.catechumensAlreadyJoinedToChurchHousehold

/-! @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
    @provenance ccc_id=1251 span=0..137 register=R2_SACRAMENTAL
    @provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
    @provenance ccc_id=1253 span=79..268 register=R2_SACRAMENTAL
    @provenance ccc_id=1254 span=0..341 register=R2_SACRAMENTAL
    @provenance ccc_id=1255 span=290..413 register=R2_SACRAMENTAL -/
/-- Infant Baptism, gratuitous grace, and ecclesial faith support (`CCC 1250..1255`). -/
structure InfantBaptismAndFaithEconomy where
  /-- @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL -/
  childrenBornInOriginalSinNeedNewBirthToFreedom : Bool
  /-- @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL -/
  sheerGratuitousnessOfGraceManifestInInfants : Bool
  /-- @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL -/
  parentsAndChurchObligedNotToDenyEarlyBaptism : Bool
  /-- @provenance ccc_id=1251 span=0..137 register=R2_SACRAMENTAL -/
  accordsWithParentalNurtureOfGodEntrustedLife : Bool
  /-- @provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL -/
  immemorialTraditionExplicitSecondCenturyPlausibleApostolic : Bool
  /-- @provenance ccc_id=1253 span=79..268 register=R2_SACRAMENTAL -/
  faithLivesWithinChurchCommunityGodparentAsksFaith : Bool
  /-- @provenance ccc_id=1254 span=0..341 register=R2_SACRAMENTAL -/
  faithMustGrowPostBaptismWithAnnualEasterRenewal : Bool
  /-- @provenance ccc_id=1255 span=290..413 register=R2_SACRAMENTAL -/
  parentsGodparentsAndCommunityBearEcclesialOfficium : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `InfantBaptismAndFaithEconomy`. -/
def InfantBaptismAndFaithEconomy.isComplete (x : InfantBaptismAndFaithEconomy) : Bool :=
  x.childrenBornInOriginalSinNeedNewBirthToFreedom &&
  x.sheerGratuitousnessOfGraceManifestInInfants &&
  x.parentsAndChurchObligedNotToDenyEarlyBaptism &&
  x.accordsWithParentalNurtureOfGodEntrustedLife &&
  x.immemorialTraditionExplicitSecondCenturyPlausibleApostolic &&
  x.faithLivesWithinChurchCommunityGodparentAsksFaith &&
  x.faithMustGrowPostBaptismWithAnnualEasterRenewal &&
  x.parentsGodparentsAndCommunityBearEcclesialOfficium

/-! @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL
    @provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
    @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
    @provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
    @provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL
    @provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL -/
/-- Necessity of Baptism, divine freedom, extraordinary channels, and deceased infants (`CCC 1257..1261`). -/
structure NecessityAndExtraordinaryEconomy where
  /-- @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL -/
  necessaryByLordsWillForProclaimedHearersAbleToAsk : Bool
  /-- @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL -/
  churchKnowsNoOtherAssuredOrdinaryMeans : Bool
  /-- @provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL -/
  godBoundSalvationToSacramentYetIsNotBoundBySacraments : Bool
  /-- @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL -/
  baptismOfBloodMartyrdomWitness : ExtraordinaryGraceWitness
  /-- @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL -/
  bloodWitnessValid :
    baptismOfBloodMartyrdomWitness.mode = .baptismOfBlood ∧
    baptismOfBloodMartyrdomWitness.isCanonical = true
  /-- @provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL -/
  catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation : Bool
  /-- @provenance ccc_id=1260 span=248..419 register=R2_SACRAMENTAL -/
  spiritOffersPaschalMysteryToAllInWayKnownToGod : Bool
  /-- @provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL -/
  ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved : Bool
  /-- @provenance ccc_id=1260 span=420..527 register=R2_SACRAMENTAL -/
  implicitDesirePresumedForSuchSincereSeekers : Bool
  /-- @provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL -/
  unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope : Bool
  /-- @provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL -/
  urgentCallNotToHinderLivingChildrenFromBaptism : Bool

/-! @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `NecessityAndExtraordinaryEconomy`. -/
def NecessityAndExtraordinaryEconomy.isComplete (x : NecessityAndExtraordinaryEconomy) : Bool :=
  x.necessaryByLordsWillForProclaimedHearersAbleToAsk &&
  x.churchKnowsNoOtherAssuredOrdinaryMeans &&
  x.godBoundSalvationToSacramentYetIsNotBoundBySacraments &&
  x.baptismOfBloodMartyrdomWitness.isCanonical &&
  x.catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation &&
  x.spiritOffersPaschalMysteryToAllInWayKnownToGod &&
  x.ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved &&
  x.implicitDesirePresumedForSuchSincereSeekers &&
  x.unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope &&
  x.urgentCallNotToHinderLivingChildrenFromBaptism

/-! @provenance ccc_id=1262 span=198..289 register=R2_SACRAMENTAL
    @provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL
    @provenance ccc_id=1264 span=0..447 register=R2_SACRAMENTAL
    @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
    @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
/-- Remission of sin, temporal trials, regeneration, and supernatural life (`CCC 1262..1266`). -/
structure BaptismalGraceEffects where
  /-- @provenance ccc_id=1262 span=198..289 register=R2_SACRAMENTAL -/
  principalEffectsPurificationAndSpiritNewBirth : Bool
  /-- @provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL -/
  originalAndAllPersonalSinsForgiven : Bool
  /-- @provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL -/
  allPunishmentForSinRemittedNoKingdomImpediment : Bool
  /-- @provenance ccc_id=1264 span=0..447 register=R2_SACRAMENTAL -/
  temporalConsequencesAndConcupiscenceRemainHarmlessWithGrace : Bool
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit : Bool
  /-- @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
  supernaturalLife : SupernaturalLife
  /-- @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
  spiritGiftsAndMoralVirtueRootsEstablished : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1262 span=198..289 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `BaptismalGraceEffects`. -/
def BaptismalGraceEffects.isComplete (x : BaptismalGraceEffects) : Bool :=
  x.principalEffectsPurificationAndSpiritNewBirth &&
  x.originalAndAllPersonalSinsForgiven &&
  x.allPunishmentForSinRemittedNoKingdomImpediment &&
  x.temporalConsequencesAndConcupiscenceRemainHarmlessWithGrace &&
  x.newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit &&
  x.supernaturalLife.isActive &&
  x.supernaturalLife.grace.actualGrace &&
  x.supernaturalLife.grace.indwellingTrinity &&
  x.supernaturalLife.faith &&
  x.supernaturalLife.hope &&
  x.supernaturalLife.adoptedFilialStatus &&
  x.spiritGiftsAndMoralVirtueRootsEstablished

/-! @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
    @provenance ccc_id=1268 span=381..445 register=R2_SACRAMENTAL
    @provenance ccc_id=1269 span=311..558 register=R2_SACRAMENTAL
    @provenance ccc_id=1270 span=0..199 register=R2_SACRAMENTAL
    @provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL -/
/-- Ecclesial incorporation, common priesthood, duties/rights, mission, and ecumenism (`CCC 1267..1271`). -/
structure EcclesialIncorporationEffects where
  /-- @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL -/
  memberOfChristIncorporatedIntoUniversalChurch : Bool
  /-- @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL -/
  transcendsNationsCulturesRacesSexes : Bool
  /-- @provenance ccc_id=1268 span=381..445 register=R2_SACRAMENTAL -/
  commonPriesthoodPropheticAndRoyalMission : Bool
  /-- @provenance ccc_id=1269 span=311..558 register=R2_SACRAMENTAL -/
  ecclesialDutiesAndRightsToSacramentsAndWord : Bool
  /-- @provenance ccc_id=1270 span=0..199 register=R2_SACRAMENTAL -/
  publicConfessionOfFaithAndApostolicMission : Bool
  /-- @provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL -/
  ecumenicalCommunionBondAmongAllProperlyBaptized : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `EcclesialIncorporationEffects`. -/
def EcclesialIncorporationEffects.isComplete (x : EcclesialIncorporationEffects) : Bool :=
  x.memberOfChristIncorporatedIntoUniversalChurch &&
  x.transcendsNationsCulturesRacesSexes &&
  x.commonPriesthoodPropheticAndRoyalMission &&
  x.ecclesialDutiesAndRightsToSacramentsAndWord &&
  x.publicConfessionOfFaithAndApostolicMission &&
  x.ecumenicalCommunionBondAmongAllProperlyBaptized

/-! @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
    @provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL
    @provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL -/
/-- Indelible baptismal character, worship consecration, and eschatological seal (`CCC 1272..1274`). -/
structure BaptismalCharacterEffects where
  /-- @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
  configuredToChristWithIndelibleCharacter : Bool
  /-- @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
  noSinErasesCharacterEvenWhenSinBlocksFruits : Bool
  /-- @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
  givenOnceForAllCannotBeRepeated : Bool
  /-- @provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL -/
  consecratesForChristianWorshipLiturgyAndCharity : Bool
  /-- @provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL -/
  sealOfEternalLifeIfFaithfulToEnd : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Completeness predicate for `BaptismalCharacterEffects`. -/
def BaptismalCharacterEffects.isComplete (x : BaptismalCharacterEffects) : Bool :=
  x.configuredToChristWithIndelibleCharacter &&
  x.noSinErasesCharacterEvenWhenSinBlocksFruits &&
  x.givenOnceForAllCannotBeRepeated &&
  x.consecratesForChristianWorshipLiturgyAndCharity &&
  x.sealOfEternalLifeIfFaithfulToEnd

/-! ==========================================================================
    SECTION 4: Unified Body Doctrine (`CCC 1213..1274`) & Soundness Predicates
    ========================================================================== -/

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
    @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
    @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
    @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/--
Complete formalization of the Body teaching of `P2_07_SacramentOfBaptism` (`CCC 1213..1274`).
Unstated cross-article or summary-compression bridges are intentionally excluded from this
structure and exposed strictly as explicit hypothesis parameters in Section 6.
-/
structure BaptismBodyDoctrine where
  institution : BaptismalInstitutionAndMeaning
  initiation : InitiationEconomyAndCatechumenate
  rites : CelebrationRitesProfile
  canonicalTripleAblutionsSupported :
    WaterAblutionMode.tripleImmersion.isCanonicalTripleMode = true ∧
    WaterAblutionMode.tripleInfusion.isCanonicalTripleMode = true
  trinitarianFormsSupported :
    BaptismalVerbalForm.latinIndicativeTrinitarian.invokesTrinity = true ∧
    BaptismalVerbalForm.easternPassiveTrinitarian.invokesTrinity = true
  infantPractice : InfantBaptismAndFaithEconomy
  necessityAndExtraordinary : NecessityAndExtraordinaryEconomy
  graceEffects : BaptismalGraceEffects
  ecclesialEffects : EcclesialIncorporationEffects
  characterEffects : BaptismalCharacterEffects
  pastoralAnchors : List PastoralAnchor
  pastoralAnchorsIntact :
    pastoralAnchors.length = 5 ∧
    (pastoralAnchors.map (·.node.cccId)) = [1217, 1218, 1219, 1221, 1222]
  eligibilityOnlyUnbaptizedLiving :
    ∀ cfg : BaptismalCelebrationConfig,
      cfg.toKernelConfig.recipient.eligibleRecipient = true ↔
        (cfg.isLivingHuman = true ∧ cfg.alreadyBaptized = false)
  emergencyMinisterLaw :
    ∀ cfg : BaptismalCelebrationConfig,
      cfg.context.isEmergencyNecessity = true →
      cfg.waterUsed = true →
      cfg.ablution.isValidWaterRite = true →
      cfg.verbalForm.invokesTrinity = true →
      cfg.intention.isSufficient = true →
      cfg.isLivingHuman = true →
      cfg.alreadyBaptized = false →
      cfg.toKernelConfig.isValid = true
  antiDonatistValidityInvariant :
    ∀ (cfg : BaptismalCelebrationConfig) (g : Bool),
      ({ cfg with minister := { cfg.minister with isInStateOfGrace := g } }).toKernelConfig.isValid =
        cfg.toKernelConfig.isValid
  characterImprintedOnValidBaptism :
    ∀ cfg : BaptismalCelebrationConfig,
      cfg.toKernelConfig.isValid = true →
      (evaluateSacrament cfg.toKernelConfig).character.imprintsCharacter = true ∧
      (evaluateSacrament cfg.toKernelConfig).character.indelible = true ∧
      (evaluateSacrament cfg.toKernelConfig).character.nonRepeatable = true

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
    @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
/-- Decidable integrity check confirming all body sub-structures are fully asserted. -/
def BaptismBodyDoctrine.allDoctrinalFlagsActive (b : BaptismBodyDoctrine) : Bool :=
  b.institution.isComplete &&
  b.initiation.isComplete &&
  b.rites.isCompleteLiturgicalCelebration &&
  b.infantPractice.isComplete &&
  b.necessityAndExtraordinary.isComplete &&
  b.graceEffects.isComplete &&
  b.ecclesialEffects.isComplete &&
  b.characterEffects.isComplete

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
/-- Extract all seven sub-structure completeness facts from `allDoctrinalFlagsActive = true`. -/
theorem BaptismBodyDoctrine.substructures_complete {b : BaptismBodyDoctrine}
    (h : b.allDoctrinalFlagsActive = true) :
    b.institution.isComplete = true ∧
    b.initiation.isComplete = true ∧
    b.rites.isCompleteLiturgicalCelebration = true ∧
    b.infantPractice.isComplete = true ∧
    b.necessityAndExtraordinary.isComplete = true ∧
    b.graceEffects.isComplete = true ∧
    b.ecclesialEffects.isComplete = true ∧
    b.characterEffects.isComplete = true := by
  simp only [BaptismBodyDoctrine.allDoctrinalFlagsActive, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ==========================================================================
    SECTION 5: Constructive Consistency Witnesses & State-Transition Theorems
    ========================================================================== -/

/-! @provenance ccc_id=1256 span=248..327 register=R2_SACRAMENTAL -/
/-- Canonical sufficient ministerial intention: deliberately willing what the Church does. -/
private def canonicalMinisterialIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "baptize"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/-! @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
    @provenance ccc_id=1240 span=0..167 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
/-- Witness 1: Valid, licit, and fruitful adult Baptism by a priest in the Latin tradition. -/
def witnessAdultLatinBaptism : BaptismalCelebrationConfig :=
  { tradition := .latin
    waterUsed := true
    ablution := .tripleImmersion
    verbalForm := .latinIndicativeTrinitarian
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention := canonicalMinisterialIntention
    isLivingHuman := true
    alreadyBaptized := false
    isInfant := false
    initiationOrder := .adultCatechumenateSingleCelebration
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-! @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
    @provenance ccc_id=1253 span=79..268 register=R2_SACRAMENTAL -/
/-- Witness 2: Valid, licit, and fruitful infant Baptism in church proxy faith (Roman tradition). -/
def witnessInfantLatinBaptism : BaptismalCelebrationConfig :=
  { tradition := .latin
    waterUsed := true
    ablution := .tripleInfusion
    verbalForm := .latinIndicativeTrinitarian
    minister := { role := .deacon, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention := canonicalMinisterialIntention
    isLivingHuman := true
    alreadyBaptized := false
    isInfant := true
    initiationOrder := .romanInfantDeferredConfirmationEucharist
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-! @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL -/
/-- Witness 3: Valid emergency Baptism conferred by a non-baptized layperson (`CCC 1256`). -/
def witnessEmergencyUnbaptizedMinister : BaptismalCelebrationConfig :=
  { tradition := .latin
    waterUsed := true
    ablution := .emergencyInfusion
    verbalForm := .latinIndicativeTrinitarian
    minister := { role := .layOrUnbaptized, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
    intention := canonicalMinisterialIntention
    isLivingHuman := true
    alreadyBaptized := false
    isInfant := true
    initiationOrder := .romanInfantDeferredConfirmationEucharist
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true
    context := { isEmergencyNecessity := true, followsLiturgicalNorms := true } }

/-! @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
    @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Witness 4: Attempted second Baptism on an already-baptized subject (strictly invalid). -/
def witnessRepeatBaptismAttempt : BaptismalCelebrationConfig :=
  { witnessAdultLatinBaptism with alreadyBaptized := true }

/-! @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL -/
/-- Witness 5: Defective non-Trinitarian verbal form (strictly invalid). -/
def witnessDefectiveFormBaptism : BaptismalCelebrationConfig :=
  { witnessAdultLatinBaptism with verbalForm := .defectiveNonTrinitarian }

/-! @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Witness 6: Valid Baptism with recipient moral obstacle (*obex*) — imprints character without fruit. -/
def witnessValidUnfruitfulBaptism : BaptismalCelebrationConfig :=
  { witnessAdultLatinBaptism with freeOfMoralObstacle := false, openToGrace := false }

/-! @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL -/
/-- Witness 7: Valid yet canonically illicit Baptism outside jurisdiction and liturgical norms. -/
def witnessValidIllicitBaptism : BaptismalCelebrationConfig :=
  { witnessAdultLatinBaptism with
    minister := { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := false }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := false } }

/-! @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL -/
/-- Universal emergency validity proof derived directly from `Kernel.SacramentalConfig.isValid`. -/
theorem baptism_emergency_validity_law (cfg : BaptismalCelebrationConfig)
    (hemerg : cfg.context.isEmergencyNecessity = true)
    (hwater : cfg.waterUsed = true)
    (habl : cfg.ablution.isValidWaterRite = true)
    (htrin : cfg.verbalForm.invokesTrinity = true)
    (hint : cfg.intention.isSufficient = true)
    (hliv : cfg.isLivingHuman = true)
    (hunbap : cfg.alreadyBaptized = false) :
    cfg.toKernelConfig.isValid = true := by
  simp [BaptismalCelebrationConfig.toKernelConfig, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, BaptismalVerbalForm.toSacramentalForm,
    hemerg, hwater, habl, htrin, hint, hliv, hunbap]
  decide

/-! @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL -/
/-- Anti-Donatist validity invariance for `BaptismalCelebrationConfig` (`CCC 1256`). -/
theorem baptism_anti_donatist_validity (cfg : BaptismalCelebrationConfig) (g : Bool) :
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g } }).toKernelConfig.isValid =
      cfg.toKernelConfig.isValid := by
  simpa [BaptismalCelebrationConfig.toKernelConfig] using
    valid_independent_of_minister_holiness cfg.toKernelConfig g

/-! @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Any valid baptismal configuration imprints an indelible, non-repeatable character. -/
theorem baptism_valid_imprints_character (cfg : BaptismalCelebrationConfig)
    (hval : cfg.toKernelConfig.isValid = true) :
    (evaluateSacrament cfg.toKernelConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament cfg.toKernelConfig).character.indelible = true ∧
    (evaluateSacrament cfg.toKernelConfig).character.nonRepeatable = true :=
  valid_baptism_imprints_indelible_nonrepeatable_character rfl hval

/-! @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL -/
/-- Canonical extraordinary witness for Baptism of blood (`CCC 1258`). -/
def canonicalBloodWitness : ExtraordinaryGraceWitness :=
  { mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
    @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
    @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
/-- Constructive inhabited model witness proving `BaptismBodyDoctrine` is jointly satisfiable. -/
def canonicalBaptismBodyDoctrine : BaptismBodyDoctrine :=
  { institution :=
      { basisOfChristianLifeAndDoorToSacraments := true
        regenerationThroughWaterInWord := true
        plungeSymbolizesBurialAndResurrection := true
        washingSignifiesAndEffectsBirthOfWaterAndSpirit := true
        enlightenmentAndGratuitousGiftWithoutPriorMerit := true
        waterSymbolizesLifeAndDeathWithChrist := true
        fulfillsOTPrefigurationsAndJordanBaptism := true
        mandateMt28MakeDisciplesBaptizeTrinityTeachAll := true
        kenoticSubmissionAndTrinitarianManifestation := true
        passoverCrossOpenedFountainOfBaptism := true
        pentecostPreachingAndFaithLinkedAdministration := true
        paulineCommunionInDeathBurialResurrection := true
        wordJoinedToMaterialWaterMakesSacrament := true }
    initiation :=
      { essentialElementsWordConversionFaithBaptismSpiritEucharist := true
        historicalPreparatoryCatechumenateRites := true
        infantBaptismRequiresPostBaptismalCatechumenate := true
        vaticanIIRestoredAdultCatechumenateRCIA := true
        triadBaptismConfirmationEucharistAccomplishesInitiation := true
        confirmationCompletesBaptismalAnointing := true
        eucharistFeedsWithBodyAndBloodOfChrist := true
        adultCatechumenateDisposesForAllThreeSacraments := true
        catechumenateMaturesFaithInEcclesialUnion := true
        catechumensAlreadyJoinedToChurchHousehold := true }
    rites :=
      { ritesSignifyAndEffectGrace := true
        signOfCrossAtThreshold := true
        wordProclamationElicitsFaith := true
        exorcismAnointingAndSatanRenunciation := true
        waterConsecratedByEpiclesis := true
        postBaptismalChrismSignifiesSpirit := true
        whiteGarmentCandleAndOurFatherEntitlement := true
        solemnConcludingAndMaternalBlessing := true }
    canonicalTripleAblutionsSupported := ⟨rfl, rfl⟩
    trinitarianFormsSupported := ⟨rfl, rfl⟩
    infantPractice :=
      { childrenBornInOriginalSinNeedNewBirthToFreedom := true
        sheerGratuitousnessOfGraceManifestInInfants := true
        parentsAndChurchObligedNotToDenyEarlyBaptism := true
        accordsWithParentalNurtureOfGodEntrustedLife := true
        immemorialTraditionExplicitSecondCenturyPlausibleApostolic := true
        faithLivesWithinChurchCommunityGodparentAsksFaith := true
        faithMustGrowPostBaptismWithAnnualEasterRenewal := true
        parentsGodparentsAndCommunityBearEcclesialOfficium := true }
    necessityAndExtraordinary :=
      { necessaryByLordsWillForProclaimedHearersAbleToAsk := true
        churchKnowsNoOtherAssuredOrdinaryMeans := true
        godBoundSalvationToSacramentYetIsNotBoundBySacraments := true
        baptismOfBloodMartyrdomWitness := canonicalBloodWitness
        bloodWitnessValid := ⟨rfl, rfl⟩
        catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation := true
        spiritOffersPaschalMysteryToAllInWayKnownToGod := true
        ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved := true
        implicitDesirePresumedForSuchSincereSeekers := true
        unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope := true
        urgentCallNotToHinderLivingChildrenFromBaptism := true }
    graceEffects :=
      { principalEffectsPurificationAndSpiritNewBirth := true
        originalAndAllPersonalSinsForgiven := true
        allPunishmentForSinRemittedNoKingdomImpediment := true
        temporalConsequencesAndConcupiscenceRemainHarmlessWithGrace := true
        newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit := true
        supernaturalLife :=
          { grace :=
              { sanctifyingGrace := true
                actualGrace := true
                gratuitouslyGiven := true
                indwellingTrinity := true }
            faith := true
            hope := true
            charity := true
            adoptedFilialStatus := true }
        spiritGiftsAndMoralVirtueRootsEstablished := true }
    ecclesialEffects :=
      { memberOfChristIncorporatedIntoUniversalChurch := true
        transcendsNationsCulturesRacesSexes := true
        commonPriesthoodPropheticAndRoyalMission := true
        ecclesialDutiesAndRightsToSacramentsAndWord := true
        publicConfessionOfFaithAndApostolicMission := true
        ecumenicalCommunionBondAmongAllProperlyBaptized := true }
    characterEffects :=
      { configuredToChristWithIndelibleCharacter := true
        noSinErasesCharacterEvenWhenSinBlocksFruits := true
        givenOnceForAllCannotBeRepeated := true
        consecratesForChristianWorshipLiturgyAndCharity := true
        sealOfEternalLifeIfFaithfulToEnd := true }
    pastoralAnchors := baptismPastoralAnchors
    pastoralAnchorsIntact := ⟨rfl, rfl⟩
    eligibilityOnlyUnbaptizedLiving := toKernelConfig_eligible_iff_unbaptized_living
    emergencyMinisterLaw := baptism_emergency_validity_law
    antiDonatistValidityInvariant := baptism_anti_donatist_validity
    characterImprintedOnValidBaptism := baptism_valid_imprints_character }

/-! @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
/-- Joint satisfiability & non-triviality witness for `BaptismBodyDoctrine`. -/
theorem baptismBodyDoctrine_satisfiable_and_nontrivial :
    ∃ b : BaptismBodyDoctrine,
      b.allDoctrinalFlagsActive = true ∧
      witnessAdultLatinBaptism ≠ witnessInfantLatinBaptism ∧
      witnessAdultLatinBaptism ≠ witnessEmergencyUnbaptizedMinister ∧
      witnessEmergencyUnbaptizedMinister ≠ witnessRepeatBaptismAttempt := by
  refine ⟨canonicalBaptismBodyDoctrine, rfl, ?_, ?_, ?_⟩ <;> decide

/-! @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
    @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
    @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
    @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL -/
/-- Verified state-machine boundary behaviors across the seven concrete witnesses. -/
theorem baptism_state_machine_boundaries :
    witnessAdultLatinBaptism.toKernelConfig.isValid = true ∧
    witnessAdultLatinBaptism.toKernelConfig.isLicit = true ∧
    witnessAdultLatinBaptism.toKernelConfig.isFruitful = true ∧
    witnessInfantLatinBaptism.toKernelConfig.isValid = true ∧
    witnessEmergencyUnbaptizedMinister.toKernelConfig.isValid = true ∧
    witnessRepeatBaptismAttempt.toKernelConfig.isValid = false ∧
    witnessDefectiveFormBaptism.toKernelConfig.isValid = false ∧
    (witnessValidUnfruitfulBaptism.toKernelConfig.isValid = true ∧
     (evaluateSacrament witnessValidUnfruitfulBaptism.toKernelConfig).character.imprintsCharacter = true ∧
     witnessValidUnfruitfulBaptism.toKernelConfig.isFruitful = false) ∧
    (witnessValidIllicitBaptism.toKernelConfig.isValid = true ∧
     witnessValidIllicitBaptism.toKernelConfig.isLicit = false) ∧
    (canonicalBloodWitness.isSacrament = false ∧
     canonicalBloodWitness.confersFruitsOfBaptism = true ∧
     canonicalBloodWitness.imprintsCharacter = false) := by
  decide

/-! ==========================================================================
    SECTION 6: Formalized In-Brief Propositions (`CCC 1275..1284`)
               & Anti-Smoothing Entailment Proofs
    ========================================================================== -/

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1275`: three sacraments of initiation and their distinct roles. -/
structure InBrief_1275 (b : BaptismBodyDoctrine)
    (confirmationStrengthensNewLife eucharistTransformsInChrist : Prop) : Prop where
  threeSacramentsAccomplishInitiation :
    b.initiation.triadBaptismConfirmationEucharistAccomplishesInitiation = true
  baptismIsBeginningOfNewLife :
    b.institution.washingSignifiesAndEffectsBirthOfWaterAndSpirit = true
  confirmationIsStrengtheningOfNewLife : confirmationStrengthensNewLife
  eucharistNourishesForTransformationInChrist : eucharistTransformsInChrist

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1275` (`Art. 2` Confirmation & `Art. 3` Eucharist roles):
Body `1213..1274` states that all three sacraments accomplish initiation (`1233`), that Baptism
begins new life (`1213, 1215, 1254`), that Confirmation completes baptismal anointing (`1242`), and
that Eucharist feeds with Christ's Body and Blood (`1244`); characterizing Confirmation explicitly
as strengthening and Eucharist explicitly as transformation in Christ draws on Articles 2 & 3.
-/
structure Bridge1275_InitiationRoles (b : BaptismBodyDoctrine)
    (confirmationStrengthensNewLife eucharistTransformsInChrist : Prop) : Prop where
  confirmCompletesImpliesStrengthening :
    b.initiation.confirmationCompletesBaptismalAnointing = true → confirmationStrengthensNewLife
  eucharistFeedsImpliesTransformsInChrist :
    b.initiation.eucharistFeedsWithBodyAndBloodOfChrist = true → eucharistTransformsInChrist

/-! @provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1276`: Great Commission mandate (`Mt 28:19-20`). -/
structure InBrief_1276 (b : BaptismBodyDoctrine) : Prop where
  mandateMakeDisciplesAllNationsBaptizeTrinityTeachAll :
    b.institution.mandateMt28MakeDisciplesBaptizeTrinityTeachAll = true

/-! @provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1277`: new birth, salvific necessity, and entry into Church. -/
structure InBrief_1277 (b : BaptismBodyDoctrine)
    (baptismNecessaryUnqualifiedSummary churchHerselfNecessaryForSalvation : Prop) : Prop where
  baptismIsBirthIntoNewLifeInChrist :
    b.graceEffects.newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit = true
  necessaryForSalvationPerLordsWill : baptismNecessaryUnqualifiedSummary
  churchIsNecessaryForSalvation : churchHerselfNecessaryForSalvation
  weEnterChurchByBaptism :
    b.ecclesialEffects.memberOfChristIncorporatedIntoUniversalChurch = true

/-! @provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1277`:
1. Cross-pillar/ecclesial link (`CCC 846`): `1213..1274` does not explicitly assert that the Church
   herself is necessary for salvation, even though `1257` cross-references `846`.
2. Scope abstraction: `1277` omits `1257`'s explicit limitation to gospel hearers who could ask
   for Baptism as well as `1257`'s divine non-bondage clause.
-/
structure Bridge1277_EcclesialNecessityAndScope (b : BaptismBodyDoctrine)
    (baptismNecessaryUnqualifiedSummary churchHerselfNecessaryForSalvation : Prop) : Prop where
  churchItselfNecessary_CCC846 :
    b.ecclesialEffects.memberOfChristIncorporatedIntoUniversalChurch = true →
    b.necessityAndExtraordinary.churchKnowsNoOtherAssuredOrdinaryMeans = true →
    churchHerselfNecessaryForSalvation
  summaryNecessityAbstractsHearerScope :
    b.necessityAndExtraordinary.necessaryByLordsWillForProclaimedHearersAbleToAsk = true →
    baptismNecessaryUnqualifiedSummary

/-! @provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1278`: essential rite of water immersion/pouring + Trinitarian invocation. -/
structure InBrief_1278 : Prop where
  immersingInWaterOrPouringOnHead :
    ∃ m1 m2 : WaterAblutionMode,
      m1 = .tripleImmersion ∧ m2 = .tripleInfusion ∧
      m1.isValidWaterRite = true ∧ m2.isValidWaterRite = true
  withInvocationOfMostHolyTrinity :
    ∃ f1 f2 : BaptismalVerbalForm,
      f1.invokesTrinity = true ∧ f2.invokesTrinity = true

/-! @provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1279`: fruits of baptismal grace, adoption, Church membership, priesthood. -/
structure InBrief_1279 (b : BaptismBodyDoctrine) : Prop where
  forgivesOriginalAndAllPersonalSins :
    b.graceEffects.originalAndAllPersonalSinsForgiven = true
  newBirthAdoptiveChildMemberOfChristTempleOfSpirit :
    b.graceEffects.newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit = true
  incorporatedIntoChurchBodyOfChrist :
    b.ecclesialEffects.memberOfChristIncorporatedIntoUniversalChurch = true
  sharerInPriesthoodOfChrist :
    b.ecclesialEffects.commonPriesthoodPropheticAndRoyalMission = true

/-! @provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1280`: indelible character on the soul causing non-repeatability. -/
structure InBrief_1280 (b : BaptismBodyDoctrine)
    (characterImprintedOnSoul becauseOfCharacterCannotBeRepeated : Prop) : Prop where
  imprintsOnSoulIndelibleCharacter : characterImprintedOnSoul
  consecratesForChristianWorship :
    b.characterEffects.consecratesForChristianWorshipLiturgyAndCharity = true
  nonRepeatableBecauseOfCharacter : becauseOfCharacterCannotBeRepeated

/-! @provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1280`:
`1272` affirms both the indelible character and non-repeatability, and `1273` affirms worship
consecration; `1280` explicitly locates the character in the soul (`CCC 1121` / `DS 1609`)
and states the causal dependence between character indelibility and non-repeatability.
-/
structure Bridge1280_SoulLocusAndCausalNonRepeat (b : BaptismBodyDoctrine)
    (characterImprintedOnSoul becauseOfCharacterCannotBeRepeated : Prop) : Prop where
  characterResidesOnSoul_DS1609 :
    b.characterEffects.configuredToChristWithIndelibleCharacter = true →
    characterImprintedOnSoul
  indelibilityCausesNonRepeatability :
    b.characterEffects.configuredToChristWithIndelibleCharacter = true →
    b.characterEffects.givenOnceForAllCannotBeRepeated = true →
    becauseOfCharacterCannotBeRepeated

/-! @provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1281`: extraordinary salvation for martyrs, catechumens, and sincere seekers. -/
structure InBrief_1281
    (martyrsCanBeSaved catechumensCanBeSaved sincereSeekersUnderGraceCanBeSaved : Prop) : Prop where
  martyrsCanBeSavedWithoutSacramentalBaptism : martyrsCanBeSaved
  catechumensCanBeSavedWithoutSacramentalBaptism : catechumensCanBeSaved
  sincereIgnorantSeekersUnderGraceCanBeSaved : sincereSeekersUnderGraceCanBeSaved

/-! @provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1281`:
1. `1258` states Baptism of blood yields baptismal fruits without explicit salvation-possibility phrasing
   (bridged via `1215, 1257`: baptismal fruits suffice for Kingdom entry).
2. `1259` requires explicit desire + repentance + charity for catechumens, whereas `1281` summarizes
   catechumens unconditionally assuming those dispositions.
3. `1260` states the Holy Spirit offers the Paschal mystery and seekers seek truth/God's will,
   equated in `1281` with sincere God-seeking under grace inspiration.
-/
structure Bridge1281_ExtraordinarySalvationLinks (b : BaptismBodyDoctrine)
    (martyrsCanBeSaved catechumensCanBeSaved sincereSeekersUnderGraceCanBeSaved : Prop) : Prop where
  baptismalFruitsEntailSalvationPossibility :
    b.necessityAndExtraordinary.baptismOfBloodMartyrdomWitness.confersFruitsOfBaptism = true →
    martyrsCanBeSaved
  catechumenSummaryAssumesRepentanceAndCharity :
    b.necessityAndExtraordinary.catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation = true →
    catechumensCanBeSaved
  spiritOfferEquatedWithGraceInspiration :
    b.necessityAndExtraordinary.spiritOffersPaschalMysteryToAllInWayKnownToGod = true →
    b.necessityAndExtraordinary.ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved = true →
    sincereSeekersUnderGraceCanBeSaved

/-! @provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1282`: infant Baptism since earliest times, unmerited grace, Church faith, true freedom. -/
structure InBrief_1282 (b : BaptismBodyDoctrine)
    (administeredSinceEarliestTimes baptizedInEcclesialFaith : Prop) : Prop where
  administeredToChildrenSinceEarliestTimes : administeredSinceEarliestTimes
  graceDoesNotPresupposeHumanMerit :
    b.infantPractice.sheerGratuitousnessOfGraceManifestInInfants = true
  childrenBaptizedInFaithOfChurch : baptizedInEcclesialFaith
  entryGivesAccessToTrueFreedom :
    b.infantPractice.childrenBornInOriginalSinNeedNewBirthToFreedom = true

/-! @provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1282`:
1. `1252` records explicit second-century witness and plausible apostolic household practice,
   whereas `1282` summarizes categorically from earliest times.
2. `1253` and `1255` ground faith in the ecclesial community and godparent proxy response,
   bridged to `1282`'s ecclesial-faith formulation for infant Baptism.
-/
structure Bridge1282_EarliestPracticeAndChurchFaith (b : BaptismBodyDoctrine)
    (administeredSinceEarliestTimes baptizedInEcclesialFaith : Prop) : Prop where
  secondCenturyAndPossibleApostolicImpliesEarliestTimes :
    b.infantPractice.immemorialTraditionExplicitSecondCenturyPlausibleApostolic = true →
    administeredSinceEarliestTimes
  ecclesialFaithMatrixAndGodparentProxyImpliesChurchFaith :
    b.infantPractice.faithLivesWithinChurchCommunityGodparentAsksFaith = true →
    baptizedInEcclesialFaith

/-! @provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1283`: liturgy invites trust in God's mercy and prayer for unbaptized children. -/
structure InBrief_1283 (b : BaptismBodyDoctrine) (liturgyInvitesPrayerForTheirSalvation : Prop) : Prop where
  liturgyInvitesTrustInMercyForUnbaptizedDeceasedChildren :
    b.necessityAndExtraordinary.unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope = true
  liturgyInvitesPrayerForSalvation : liturgyInvitesPrayerForTheirSalvation

/-! @provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise for `CCC 1283`:
`1261` states the Church entrusts unbaptized deceased children to God's mercy in her funeral rites
and hopes for a way of salvation; `1283` adds the explicit *lex orandi* corollary of praying for
their salvation.
-/
structure Bridge1283_LexOrandiFuneralPrayer (b : BaptismBodyDoctrine)
    (liturgyInvitesPrayerForTheirSalvation : Prop) : Prop where
  funeralEntrustmentAndHopeImplyPrayerForSalvation :
    b.necessityAndExtraordinary.unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope = true →
    liturgyInvitesPrayerForTheirSalvation

/-! @provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL -/
/-- `In Brief` proposition `CCC 1284`: valid emergency Baptism by any person with Church intention, pouring, Latin formula. -/
structure InBrief_1284 : Prop where
  emergencyAnyMinisterValid :
    ∀ (role : MinisterialRole) (grace : Bool) (intent : MinisterialIntention) (living unbap : Bool),
      intent.isSufficient = true →
      living = true →
      unbap = false →
      ({ tradition := .latin
         waterUsed := true
         ablution := .emergencyInfusion
         verbalForm := .latinIndicativeTrinitarian
         minister := { role := role, isInStateOfGrace := grace, hasCanonicalJurisdictionOrNecessity := true }
         intention := intent
         isLivingHuman := living
         alreadyBaptized := unbap
         isInfant := true
         initiationOrder := .romanInfantDeferredConfirmationEucharist
         hasFaithOrEcclesialProxy := true
         freeOfMoralObstacle := true
         openToGrace := true
         context := { isEmergencyNecessity := true, followsLiturgicalNorms := false } } :
         BaptismalCelebrationConfig).toKernelConfig.isValid = true

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
    @provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
    @provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
    @provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
    @provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
    @provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
    @provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
    @provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
    @provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
    @provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL -/
/-- Bundled *In Brief* specification for block `B38` (`CCC 1275..1284`). -/
structure InBrief_B38 (b : BaptismBodyDoctrine)
    (confirmStrengthens eucharistTransforms
     baptismNecSummary churchNec
     charOnSoul nonRepBecauseOfChar
     martyrsSaved catechumensSaved seekersSaved
     earliestTimes churchFaithProxy
     prayerForUnbaptized : Prop) : Prop where
  p1275 : InBrief_1275 b confirmStrengthens eucharistTransforms
  p1276 : InBrief_1276 b
  p1277 : InBrief_1277 b baptismNecSummary churchNec
  p1278 : InBrief_1278
  p1279 : InBrief_1279 b
  p1280 : InBrief_1280 b charOnSoul nonRepBecauseOfChar
  p1281 : InBrief_1281 martyrsSaved catechumensSaved seekersSaved
  p1282 : InBrief_1282 b earliestTimes churchFaithProxy
  p1283 : InBrief_1283 b prayerForUnbaptized
  p1284 : InBrief_1284

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
    @provenance ccc_id=1213 span=0..172 register=R2_SACRAMENTAL
    @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
    @provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
    @provenance ccc_id=1244 span=216..720 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1275` from body doctrine plus explicit Art. 2 & Art. 3 role bridges. -/
theorem body_entails_inBrief_1275 (b : BaptismBodyDoctrine)
    {confirmStrengthens eucharistTransforms : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1275_InitiationRoles b confirmStrengthens eucharistTransforms) :
    InBrief_1275 b confirmStrengthens eucharistTransforms := by
  have hsub := BaptismBodyDoctrine.substructures_complete hact
  have hinst := hsub.1
  have hinit := hsub.2.1
  simp only [BaptismalInstitutionAndMeaning.isComplete, Bool.and_eq_true] at hinst
  simp only [InitiationEconomyAndCatechumenate.isComplete, Bool.and_eq_true] at hinit
  exact
    { threeSacramentsAccomplishInitiation := hinit.1.1.1.1.1.2
      baptismIsBeginningOfNewLife := hinst.1.1.1.1.1.1.1.1.1.2
      confirmationIsStrengtheningOfNewLife :=
        hbridge.confirmCompletesImpliesStrengthening hinit.1.1.1.1.2
      eucharistNourishesForTransformationInChrist :=
        hbridge.eucharistFeedsImpliesTransformsInChrist hinit.1.1.1.2 }

/-! @provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
    @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
/-- Direct entailment of `CCC 1276` from `CCC 1223` (zero external bridge premises required). -/
theorem body_entails_inBrief_1276 (b : BaptismBodyDoctrine)
    (hact : b.allDoctrinalFlagsActive = true) :
    InBrief_1276 b := by
  have hinst := (BaptismBodyDoctrine.substructures_complete hact).1
  simp only [BaptismalInstitutionAndMeaning.isComplete, Bool.and_eq_true] at hinst
  exact { mandateMakeDisciplesAllNationsBaptizeTrinityTeachAll := hinst.1.1.1.1.1.2 }

/-! @provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
    @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
    @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL
    @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
    @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1277` from body doctrine plus explicit `CCC 846` & scope bridges. -/
theorem body_entails_inBrief_1277 (b : BaptismBodyDoctrine)
    {baptismNecSummary churchNec : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1277_EcclesialNecessityAndScope b baptismNecSummary churchNec) :
    InBrief_1277 b baptismNecSummary churchNec := by
  have hsub := BaptismBodyDoctrine.substructures_complete hact
  have hnec := hsub.2.2.2.2.1
  have hgr := hsub.2.2.2.2.2.1
  have hecc := hsub.2.2.2.2.2.2.1
  simp only [NecessityAndExtraordinaryEconomy.isComplete, Bool.and_eq_true] at hnec
  simp only [BaptismalGraceEffects.isComplete, Bool.and_eq_true] at hgr
  simp only [EcclesialIncorporationEffects.isComplete, Bool.and_eq_true] at hecc
  exact
    { baptismIsBirthIntoNewLifeInChrist := hgr.1.1.1.1.1.1.1.2
      necessaryForSalvationPerLordsWill :=
        hbridge.summaryNecessityAbstractsHearerScope hnec.1.1.1.1.1.1.1.1.1
      churchIsNecessaryForSalvation :=
        hbridge.churchItselfNecessary_CCC846 hecc.1.1.1.1.1 hnec.1.1.1.1.1.1.1.1.2
      weEnterChurchByBaptism := hecc.1.1.1.1.1 }

/-! @provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
    @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
    @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL -/
/-- Direct entailment of `CCC 1278` from `CCC 1239..1240` (zero external bridge premises required). -/
theorem body_entails_inBrief_1278 (b : BaptismBodyDoctrine) :
    InBrief_1278 :=
  { immersingInWaterOrPouringOnHead :=
      ⟨.tripleImmersion, .tripleInfusion, rfl, rfl, rfl, rfl⟩
    withInvocationOfMostHolyTrinity :=
      ⟨.latinIndicativeTrinitarian, .easternPassiveTrinitarian,
        b.trinitarianFormsSupported.1, b.trinitarianFormsSupported.2⟩ }

/-! @provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
    @provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL
    @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
    @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
    @provenance ccc_id=1268 span=381..445 register=R2_SACRAMENTAL -/
/-- Direct entailment of `CCC 1279` from `CCC 1263..1268` (zero external bridge premises required). -/
theorem body_entails_inBrief_1279 (b : BaptismBodyDoctrine)
    (hact : b.allDoctrinalFlagsActive = true) :
    InBrief_1279 b := by
  have hsub := BaptismBodyDoctrine.substructures_complete hact
  have hgr := hsub.2.2.2.2.2.1
  have hecc := hsub.2.2.2.2.2.2.1
  simp only [BaptismalGraceEffects.isComplete, Bool.and_eq_true] at hgr
  simp only [EcclesialIncorporationEffects.isComplete, Bool.and_eq_true] at hecc
  exact
    { forgivesOriginalAndAllPersonalSins := hgr.1.1.1.1.1.1.1.1.1.1.2
      newBirthAdoptiveChildMemberOfChristTempleOfSpirit := hgr.1.1.1.1.1.1.1.2
      incorporatedIntoChurchBodyOfChrist := hecc.1.1.1.1.1
      sharerInPriesthoodOfChrist := hecc.1.1.1.2 }

/-! @provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
    @provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
    @provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1280` from `CCC 1272..1273` plus explicit soul-locus and causal-link bridges. -/
theorem body_entails_inBrief_1280 (b : BaptismBodyDoctrine)
    {charOnSoul nonRepBecauseOfChar : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1280_SoulLocusAndCausalNonRepeat b charOnSoul nonRepBecauseOfChar) :
    InBrief_1280 b charOnSoul nonRepBecauseOfChar := by
  have hchar := (BaptismBodyDoctrine.substructures_complete hact).2.2.2.2.2.2.2
  simp only [BaptismalCharacterEffects.isComplete, Bool.and_eq_true] at hchar
  exact
    { imprintsOnSoulIndelibleCharacter :=
        hbridge.characterResidesOnSoul_DS1609 hchar.1.1.1.1
      consecratesForChristianWorship := hchar.1.2
      nonRepeatableBecauseOfCharacter :=
        hbridge.indelibilityCausesNonRepeatability hchar.1.1.1.1 hchar.1.1.2 }

/-! @provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
    @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
    @provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
    @provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1281` from `CCC 1258..1260` plus explicit disposition & fruits-to-salvation bridges. -/
theorem body_entails_inBrief_1281 (b : BaptismBodyDoctrine)
    {martyrsSaved catechumensSaved seekersSaved : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1281_ExtraordinarySalvationLinks b martyrsSaved catechumensSaved seekersSaved) :
    InBrief_1281 martyrsSaved catechumensSaved seekersSaved := by
  have hnec := (BaptismBodyDoctrine.substructures_complete hact).2.2.2.2.1
  simp only [NecessityAndExtraordinaryEconomy.isComplete, Bool.and_eq_true] at hnec
  have hblood := b.necessityAndExtraordinary.bloodWitnessValid.2
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true] at hblood
  exact
    { martyrsCanBeSavedWithoutSacramentalBaptism :=
        hbridge.baptismalFruitsEntailSalvationPossibility hblood.1.1.2
      catechumensCanBeSavedWithoutSacramentalBaptism :=
        hbridge.catechumenSummaryAssumesRepentanceAndCharity hnec.1.1.1.1.1.2
      sincereIgnorantSeekersUnderGraceCanBeSaved :=
        hbridge.spiritOfferEquatedWithGraceInspiration hnec.1.1.1.1.2 hnec.1.1.1.2 }

/-! @provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
    @provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
    @provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
    @provenance ccc_id=1253 span=79..268 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1282` from `CCC 1250, 1252, 1253` plus earliest-times & proxy-faith bridges. -/
theorem body_entails_inBrief_1282 (b : BaptismBodyDoctrine)
    {earliestTimes churchFaithProxy : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1282_EarliestPracticeAndChurchFaith b earliestTimes churchFaithProxy) :
    InBrief_1282 b earliestTimes churchFaithProxy := by
  have hinf := (BaptismBodyDoctrine.substructures_complete hact).2.2.2.1
  simp only [InfantBaptismAndFaithEconomy.isComplete, Bool.and_eq_true] at hinf
  exact
    { administeredToChildrenSinceEarliestTimes :=
        hbridge.secondCenturyAndPossibleApostolicImpliesEarliestTimes hinf.1.1.1.2
      graceDoesNotPresupposeHumanMerit := hinf.1.1.1.1.1.1.2
      childrenBaptizedInFaithOfChurch :=
        hbridge.ecclesialFaithMatrixAndGodparentProxyImpliesChurchFaith hinf.1.1.2
      entryGivesAccessToTrueFreedom := hinf.1.1.1.1.1.1.1 }

/-! @provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
    @provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL -/
/-- Entailment of `CCC 1283` from `CCC 1261` plus explicit *lex orandi* funeral-prayer bridge. -/
theorem body_entails_inBrief_1283 (b : BaptismBodyDoctrine)
    {prayerForUnbaptized : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (hbridge : Bridge1283_LexOrandiFuneralPrayer b prayerForUnbaptized) :
    InBrief_1283 b prayerForUnbaptized := by
  have hnec := (BaptismBodyDoctrine.substructures_complete hact).2.2.2.2.1
  simp only [NecessityAndExtraordinaryEconomy.isComplete, Bool.and_eq_true] at hnec
  exact
    { liturgyInvitesTrustInMercyForUnbaptizedDeceasedChildren := hnec.1.2
      liturgyInvitesPrayerForSalvation :=
        hbridge.funeralEntrustmentAndHopeImplyPrayerForSalvation hnec.1.2 }

/-! @provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
    @provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL
    @provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
    @provenance ccc_id=1240 span=0..167 register=R2_SACRAMENTAL -/
/--
Direct entailment of `CCC 1284` from `b.emergencyMinisterLaw` (`1256`), instantiated at
water-pouring mode (`1239`) and the Latin indicative Trinitarian formula (`1240`).
Note that emergency pouring in `1284` permits non-triple pouring under necessity (`1256`)
without requiring canonical triple pouring (`1239`).
-/
theorem body_entails_inBrief_1284 (b : BaptismBodyDoctrine) :
    InBrief_1284 :=
  { emergencyAnyMinisterValid := fun _role _grace _intent _living _unbap hint hliv hunbap =>
      b.emergencyMinisterLaw _ rfl rfl rfl rfl hint hliv hunbap }

/-! @provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
    @provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL -/
/-- Complete `B38` entailment theorem bundling all ten *In Brief* summaries (`1275..1284`). -/
theorem body_entails_inBrief_B38 (b : BaptismBodyDoctrine)
    {confirmStrengthens eucharistTransforms
     baptismNecSummary churchNec
     charOnSoul nonRepBecauseOfChar
     martyrsSaved catechumensSaved seekersSaved
     earliestTimes churchFaithProxy
     prayerForUnbaptized : Prop}
    (hact : b.allDoctrinalFlagsActive = true)
    (h1275 : Bridge1275_InitiationRoles b confirmStrengthens eucharistTransforms)
    (h1277 : Bridge1277_EcclesialNecessityAndScope b baptismNecSummary churchNec)
    (h1280 : Bridge1280_SoulLocusAndCausalNonRepeat b charOnSoul nonRepBecauseOfChar)
    (h1281 : Bridge1281_ExtraordinarySalvationLinks b martyrsSaved catechumensSaved seekersSaved)
    (h1282 : Bridge1282_EarliestPracticeAndChurchFaith b earliestTimes churchFaithProxy)
    (h1283 : Bridge1283_LexOrandiFuneralPrayer b prayerForUnbaptized) :
    InBrief_B38 b confirmStrengthens eucharistTransforms
      baptismNecSummary churchNec charOnSoul nonRepBecauseOfChar
      martyrsSaved catechumensSaved seekersSaved
      earliestTimes churchFaithProxy prayerForUnbaptized :=
  { p1275 := body_entails_inBrief_1275 b hact h1275
    p1276 := body_entails_inBrief_1276 b hact
    p1277 := body_entails_inBrief_1277 b hact h1277
    p1278 := body_entails_inBrief_1278 b
    p1279 := body_entails_inBrief_1279 b hact
    p1280 := body_entails_inBrief_1280 b hact h1280
    p1281 := body_entails_inBrief_1281 b hact h1281
    p1282 := body_entails_inBrief_1282 b hact h1282
    p1283 := body_entails_inBrief_1283 b hact h1283
    p1284 := body_entails_inBrief_1284 b }

end FormalCCC.BlindB.Pillar2.Baptism
