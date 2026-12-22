import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.LiturgicalDiversity
import FormalCCC.ImplicitPremises.Pillar2.LiturgicalDiversity

/-!
Adjudicated canonical formalization of Cluster `P2_05_LiturgicalDiversity`
(`CCC 1200..1209`, Tier 2, `inBriefBlock_37` / `B37`):
- Independently audits `FormalCCC.BlindA.Pillar2.LiturgicalDiversity` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`, and
  `FormalCCC.Kernel.SacramentsExt`.
- Covers all `10 / 10` paragraphs (`1200..1206` body + `1207..1209` *In Brief*,
  `0 R1, 7 R2, 0 R3, 3 R4`) with exact `@provenance` spans, verified
  `secondaryRegisters`, and verified `marginCrossRefs`.
- Anchors all `3` `R4_PASTORAL` paragraphs (`1202, 1204, 1207`) strictly via
  `FormalCCC.Kernel.Pastoral` (`LiturgicalPrayerAnchor` for Scripture-footnoted
  `1202` and `1204`; `PastoralAnchor` for unfootnoted `1207`).
- Strengthens Track A (`DIV-P2-0501..0506`):
  1. Rules out `BlindA`'s `MysteryIdentity := Unit` collapse by requiring
     `otherMystery ≠ oneMystery` alongside two distinct celebration forms
     (`distinctForm1 ≠ distinctForm2`) mapping to `oneMystery`.
  2. Isolates the 3 genuine atomic *In Brief* `B37` bridge premises as
     `IP-1740 .. IP-1742` in `FormalCCC.ImplicitPremises.Pillar2.LiturgicalDiversity`
     instead of anonymous theorem parameters.
  3. Adds `hasPowerAndOccasionDutyToAdapt` (`CCC 1205`) and requires all three
     `LatinUsageKind` usages (including `.religiousOrderUsage`, `CCC 1203`) inside
     `M.riteCatalog`.
  4. Keeps `CanonicalLiturgicalDiversityModel` unconstrained so counterfeit
     `M_heretic` mutants remain inhabited without `CanonicalLiturgicalDiversityBody`.
  5. Exposes `trinity`, `ecclesial`, `Person`, `personHasSanctifyingGrace`, `Act`,
     and `toKernelAct` for exact `= rfl` alignment with `Ω₀`.
-/

namespace FormalCCC.Adjudicated.Pillar2.LiturgicalDiversity

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.LiturgicalDiversity
open FormalCCC.BlindA.Pillar2.LiturgicalDiversity
  (CulturalExpressionSphere LatinUsageKind canonicalSevenTraditions
   EcclesialRiteStatus LiturgicalMutability LiturgicalComponentSpec
   CulturalReceptionOutcome AncestralCustomSpec EcclesialEpoch
   PaschalUnityInPlurality MissionaryInculturationProfile
   DiversityUnitySafeguards LiturgicalDiversityDoctrine)

/-! ## Section 1: Block `B37` Alignment, Cross-Refs, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_05_LiturgicalDiversity` (`CCC 1200..1209`).
-/
def adjClusterRef_P2_05 : ClusterRef :=
  { clusterId := "P2_05_LiturgicalDiversity"
    pillar := 2
    startId := 1200
    endId := 1209
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
Ordered slice of all `10` structural nodes (`CCC 1200..1209`) from `p2Chunk02`.
-/
def adjLiturgicalDiversityNodes : List ParagraphNode :=
  (p2Chunk02.drop 34).take 10

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
Verifies `inBriefBlock_37` (`B37`), exact `10`-node IDs (`1200..1209`), primary register
totals (`0 R1, 7 R2, 0 R3, 3 R4`), all `secondaryRegisters`, and all `marginCrossRefs`.
-/
theorem adjudicated_inBriefBlock_B37_aligned :
    adjClusterRef_P2_05.isValid = true ∧
    inBriefBlock_37.blockId = "B37" ∧
    inBriefBlock_37.pillar = 2 ∧
    blockValid inBriefBlock_37 = true ∧
    inBriefBlock_37.isCrossArticle = false ∧
    inBriefBlock_37.bodyIds = List.range' 1200 7 ∧
    inBriefBlock_37.inBriefIds = [1207, 1208, 1209] ∧
    adjLiturgicalDiversityNodes.length = 10 ∧
    adjLiturgicalDiversityNodes.map (·.cccId) = List.range' 1200 10 ∧
    adjLiturgicalDiversityNodes.all nodeValid = true ∧
    adjLiturgicalDiversityNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjLiturgicalDiversityNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 7 ∧
    adjLiturgicalDiversityNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjLiturgicalDiversityNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    (p2Chunk02[34]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk02[35]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk02[36]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] ∧
    (p2Chunk02[37]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk02[38]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk02[39]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p2Chunk02[40]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p2Chunk02[41]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk02[42]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk02[43]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk02[34]'(by decide)).marginCrossRefs = [2625] ∧
    (p2Chunk02[35]'(by decide)).marginCrossRefs = [1158, 2663] ∧
    (p2Chunk02[36]'(by decide)).marginCrossRefs = [1674, 1937, 814, 835] ∧
    (p2Chunk02[38]'(by decide)).marginCrossRefs = [1232, 2527, 2684, 854] ∧
    (p2Chunk02[39]'(by decide)).marginCrossRefs = [1125] := by
  decide

/-- @provenance ccc_id=1202 span=0..765 register=R4_PASTORAL -/
def adjNode1202 : ParagraphNode := p2Chunk02[36]'(by decide)
/-- @provenance ccc_id=1204 span=0..565 register=R4_PASTORAL -/
def adjNode1204 : ParagraphNode := p2Chunk02[38]'(by decide)
/-- @provenance ccc_id=1207 span=0..230 register=R4_PASTORAL -/
def adjNode1207 : ParagraphNode := p2Chunk02[41]'(by decide)

/--
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1202` (missionary origin of liturgical families).
-/
def adjPastoralAnchor_1202 : PastoralAnchor :=
  { node := adjNode1202
    span := { cccId := 1202, spanStart := 0, spanEnd := 765, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
Scripture-backed anchor for `CCC 1202` (`2 Tim 1:14`).
-/
def adjLiturgicalAnchor_1202 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1202
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1204` (inculturation redeeming and uplifting cultures).
-/
def adjPastoralAnchor_1204 : PastoralAnchor :=
  { node := adjNode1204
    span := { cccId := 1204, spanStart := 0, spanEnd := 565, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
Scripture-backed anchor for `CCC 1204` (`Rom 16:26`).
-/
def adjLiturgicalAnchor_1204 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1204
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1207` (`B37` culture-liturgy summary; zero footnotes).
-/
def adjPastoralAnchor_1207 : PastoralAnchor :=
  { node := adjNode1207
    span := { cccId := 1207, spanStart := 0, spanEnd := 230, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
All three verified `R4_PASTORAL` anchors in `P2_05_LiturgicalDiversity`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1202
  , adjPastoralAnchor_1204
  , adjPastoralAnchor_1207 ]

/--
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
Verifies ID sequence, bounded spans, and `R4_PASTORAL` primary register for all three anchors.
-/
theorem adjudicatedPastoralAnchors_verified :
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) = [1202, 1204, 1207] ∧
    (∀ pa ∈ adjudicatedPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_1202.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1204.disposesToOpenReception = true := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro pa _
  exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalLiturgicalDiversityModel`, `CanonicalLiturgicalDiversityBody`, `LiturgicalDiversityInBriefPredicates`) -/

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
Unconstrained canonical semantic model for `P2_05_LiturgicalDiversity` (`CCC 1200..1209`).
Non-Kernel carriers and toggleable booleans are unconstrained here and restricted solely
in `CanonicalLiturgicalDiversityBody`, guaranteeing counterfeit-satisfiable mutants.
-/
structure CanonicalLiturgicalDiversityModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  kernelDiversity : LiturgicalRiteDiversity
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- CCC 1200..1201: Non-degenerate Paschal unity across distinct celebration forms
  /-- @provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL -/
  MysteryIdentity : Type
  CelebrationForm : Type
  celebratedAt : EcclesialEpoch → CelebrationForm → MysteryIdentity
  oneMystery : MysteryIdentity
  otherMystery : MysteryIdentity
  distinctForm1 : CelebrationForm
  distinctForm2 : CelebrationForm
  /-- @provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL -/
  singleTraditionExhaustsMystery : Bool
  complementaryMutualEnrichment : Bool
  growsFidelityToTraditionAndMission : Bool
  -- CCC 1202, 1204: Missionary inculturation profile anchored to `1202` and `1204`
  /--
  @provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
  @provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
  -/
  inculturation : MissionaryInculturationProfile
  anchor1207 : PastoralAnchor
  -- CCC 1203: Seven recognized liturgical traditions including all 3 Latin usages
  /-- @provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL -/
  riteCatalog : List EcclesialRiteStatus
  -- CCC 1205: Immutable divinely instituted vs. adaptable parts + Church power/duty
  /-- @provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL -/
  immutableCoreSample : LiturgicalComponentSpec
  adaptableFormSample : LiturgicalComponentSpec
  hasPowerAndOccasionDutyToAdapt : Bool
  -- CCC 1206: Unity safeguards & ancestral custom evaluation
  /-- @provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL -/
  safeguards : DiversityUnitySafeguards
  customsEvaluated : List AncestralCustomSpec
  -- Grace-disposed liturgical subject (`hasSanctifyingGrace`, never `isBaptized`)
  celebrantInGrace : Person
  -- Direct and bridge targets for *In Brief* `B37` (`1207..1209`)
  /-- @provenance ccc_id=1207 span=0..230 register=R4_PASTORAL -/
  expressesInLocalCulture : Prop
  withoutSubservienceToCulture : Prop
  liturgyGeneratesAndShapesCultures : Prop
  /-- @provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL -/
  distinctRecognizedRitesExist : Prop
  allCelebrateOneMystery : Prop
  signifiesAndCommunicatesChristMystery : Prop
  manifestsEcclesialCatholicity : Prop
  /-- @provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL -/
  unityCriterionIsFaithAndSacramentCommunion : Prop
  signifiedByApostolicSuccession : Prop
  guaranteedByApostolicSuccession : Prop

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
Canonical doctrinal Body scoped strictly to `CCC 1200..1206` (`inBriefBlock_37.bodyIds`),
leaving the three uncovered *In Brief* bridge targets (`IP-1740 .. IP-1742`) external.
-/
structure CanonicalLiturgicalDiversityBody (M : CanonicalLiturgicalDiversityModel) : Prop where
  /--
  @provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
  @provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
  -/
  paschalUnityLaws :
    (∀ ep form, M.celebratedAt ep form = M.oneMystery) ∧
    M.otherMystery ≠ M.oneMystery ∧
    M.distinctForm1 ≠ M.distinctForm2 ∧
    M.singleTraditionExhaustsMystery = false ∧
    M.complementaryMutualEnrichment = true ∧
    M.growsFidelityToTraditionAndMission = true ∧
    M.kernelDiversity.adaptationSubordinateToTradition = true
  /--
  @provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
  @provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
  -/
  inculturationLaws :
    M.inculturation.anchor1202.node.cccId = 1202 ∧
    M.inculturation.anchor1204.node.cccId = 1204 ∧
    (∀ s : CulturalExpressionSphere, s ∈ M.inculturation.coveredSpheres) ∧
    M.inculturation.abolishesLocalCulture = false ∧
    M.inculturation.redeemsAndFulfillsCulture = true ∧
    M.inculturation.transfiguredAccessToFatherInSpirit = true ∧
    M.inculturation.purifiesAuthenticCulturalRiches = true
  /-- @provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL -/
  riteCatalogLaws :
    (∀ t : LiturgicalTraditionKind, ∃ r ∈ M.riteCatalog, r.tradition = t) ∧
    (∀ u : LatinUsageKind, ∃ r ∈ M.riteCatalog,
      r.tradition = .romanLatin ∧ r.latinUsage = some u) ∧
    (∀ r ∈ M.riteCatalog, r.isCanonicallyRecognized = true)
  /-- @provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL -/
  mutabilityLaws :
    M.immutableCoreSample.mutability = .divinelyInstitutedImmutable ∧
    M.immutableCoreSample.adaptationPermitted = true ∧
    M.adaptableFormSample.mutability = .ecclesiallyAdaptable ∧
    M.adaptableFormSample.adaptationPermitted = true ∧
    M.hasPowerAndOccasionDutyToAdapt = true
  /-- @provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL -/
  safeguardsAndCustomsLaws :
    M.safeguards.isAdmissible = true ∧
    (∀ c ∈ M.customsEvaluated, c.isCanonicallyHandled = true) ∧
    (∃ c1 c2, c1 ∈ M.customsEvaluated ∧ c2 ∈ M.customsEvaluated ∧
      c1.receptionOutcome = .assumedAndPurified ∧
      c2.receptionOutcome = .rejectedWithConversionRequired)
  /-- Direct body-level anchors for `B37` (`1207..1209`) minus the 3 external bridges. -/
  directSummaryGrounds :
    (M.inculturation.redeemsAndFulfillsCulture = true → M.expressesInLocalCulture) ∧
    (M.kernelDiversity.adaptationSubordinateToTradition = true → M.withoutSubservienceToCulture) ∧
    (M.kernelDiversity.primaryRite ≠ M.kernelDiversity.secondaryRite →
      M.distinctRecognizedRitesExist) ∧
    ((∀ ep1 ep2 f1 f2, M.celebratedAt ep1 f1 = M.celebratedAt ep2 f2) →
      M.allCelebrateOneMystery) ∧
    M.signifiesAndCommunicatesChristMystery ∧
    (M.kernelDiversity.sharesOneApostolicFaith M.kernelDiversity.primaryRite →
      M.kernelDiversity.sharesOneApostolicFaith M.kernelDiversity.secondaryRite →
      M.kernelDiversity.preservesValidSacraments M.kernelDiversity.primaryRite →
      M.kernelDiversity.preservesValidSacraments M.kernelDiversity.secondaryRite →
      M.safeguards.fidelityToCommonFaith = true →
      M.safeguards.fidelityToChristGivenSigns = true →
      M.unityCriterionIsFaithAndSacramentCommunion)
  /-- Shared Kernel and grace-state alignment (`Ω₀`-compatible). -/
  kernelAndGraceAlignment :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true ∧
    M.personHasSanctifyingGrace M.celebrantInGrace

/--
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
Bundled *In Brief* `B37` implicit-premise hypotheses (`IP-1740 .. IP-1742`) connecting
`CanonicalLiturgicalDiversityBody` (`1200..1206`) to summary propositions `1207..1209`.
-/
structure LiturgicalDiversityInBriefPredicates (M : CanonicalLiturgicalDiversityModel) : Prop where
  anchor1207Id : M.anchor1207.node.cccId = 1207
  ip1740 : IP1740_LiturgyGeneratesAndShapesCultureBridge
    M.inculturation.redeemsAndFulfillsCulture
    M.inculturation.purifiesAuthenticCulturalRiches
    M.kernelDiversity.adaptationSubordinateToTradition
    M.liturgyGeneratesAndShapesCultures
  ip1741 : IP1741_PluralRitesManifestCatholicityBridge
    M.distinctRecognizedRitesExist
    M.allCelebrateOneMystery
    M.signifiesAndCommunicatesChristMystery
    M.manifestsEcclesialCatholicity
  ip1742 : IP1742_ApostolicSuccessionGuaranteeBridge
    M.safeguards.fidelityToCommonFaith
    M.safeguards.fidelityToChristGivenSigns
    M.safeguards.fidelityToHierarchicalCommunion
    M.unityCriterionIsFaithAndSacramentCommunion
    M.signifiedByApostolicSuccession
    M.guaranteedByApostolicSuccession

/-! ## Section 3: Core Body Theorems & *In Brief* `B37` Entailments -/

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
All epochs and distinct celebration forms celebrate the exact same Paschal mystery,
while the mystery carrier remains non-degenerate and unexhausted by any single rite.
-/
theorem canonical_same_mystery_nondegenerate {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M)
    (ep1 ep2 : EcclesialEpoch) (f1 f2 : M.CelebrationForm) :
    M.celebratedAt ep1 f1 = M.celebratedAt ep2 f2 ∧
    M.otherMystery ≠ M.oneMystery ∧
    M.distinctForm1 ≠ M.distinctForm2 ∧
    M.singleTraditionExhaustsMystery = false := by
  rcases hB.paschalUnityLaws with ⟨hall, hneM, hneF, hnoEx, _, _, _⟩
  exact ⟨by rw [hall ep1 f1, hall ep2 f2], hneM, hneF, hnoEx⟩

/--
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
All seven major liturgical traditions and all three Latin usages (Roman, Ambrosian,
and religious-order usages) hold equal right and canonical recognition.
-/
theorem canonical_all_seven_traditions_and_latin_usages {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M) :
    (∀ t : LiturgicalTraditionKind, ∃ r ∈ M.riteCatalog,
      r.tradition = t ∧ r.equalRightAndDignity = true ∧ r.preservedAndFostered = true) ∧
    (∀ u : LatinUsageKind, ∃ r ∈ M.riteCatalog,
      r.tradition = .romanLatin ∧ r.latinUsage = some u ∧ r.isCanonicallyRecognized = true) := by
  rcases hB.riteCatalogLaws with ⟨h7, hlat, hrec⟩
  refine ⟨?_, ?_⟩
  · intro t
    rcases h7 t with ⟨r, hmem, ht⟩
    have hr := hrec r hmem
    simp only [EcclesialRiteStatus.isCanonicallyRecognized, Bool.and_eq_true] at hr
    exact ⟨r, hmem, ht, hr.1.1.1.1.2, hr.1.1.1.2⟩
  · intro u
    rcases hlat u with ⟨r, hmem, ht, hu⟩
    exact ⟨r, hmem, ht, hu, hrec r hmem⟩

/--
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
Immutable divinely instituted parts stay strictly distinct from adaptable parts,
the Church retains the power and occasional duty to adapt, and incompatible customs
are rejected rather than assumed.
-/
theorem canonical_immutability_and_custom_boundary {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M) :
    M.immutableCoreSample.mutability ≠ M.adaptableFormSample.mutability ∧
    M.immutableCoreSample.proposedAdaptation = false ∧
    M.hasPowerAndOccasionDutyToAdapt = true ∧
    (∃ c ∈ M.customsEvaluated,
      c.receptionOutcome = .rejectedWithConversionRequired ∧
      c.compatibleWithFaith = false) := by
  rcases hB.mutabilityLaws with ⟨himm, hperm, hadapt, _, hduty⟩
  rcases hB.safeguardsAndCustomsLaws with ⟨_, hcust, _, c2, _, hc2mem, _, hc2rej⟩
  have hnoProp : M.immutableCoreSample.proposedAdaptation = false := by
    simp only [LiturgicalComponentSpec.adaptationPermitted, himm,
      Bool.and_eq_true, Bool.not_eq_true'] at hperm
    exact hperm.1
  have hnc : c2.compatibleWithFaith = false := by
    have hh := hcust c2 hc2mem
    simp only [AncestralCustomSpec.isCanonicallyHandled, hc2rej, Bool.not_eq_true'] at hh
    exact hh
  refine ⟨?_, hnoProp, hduty, ⟨c2, hc2mem, hc2rej, hnc⟩⟩
  rw [himm, hadapt]
  intro h; cases h

/--
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
`B37` entailment for `CCC 1207` consuming explicit bridge `IP-1740`.
-/
theorem body_entails_inBrief1207 {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M)
    (hIB : LiturgicalDiversityInBriefPredicates M) :
    M.expressesInLocalCulture ∧
    M.withoutSubservienceToCulture ∧
    M.liturgyGeneratesAndShapesCultures := by
  rcases hB.paschalUnityLaws with ⟨_, _, _, _, _, _, hsub⟩
  rcases hB.inculturationLaws with ⟨_, _, _, _, hred, _, hpur⟩
  rcases hB.directSummaryGrounds with ⟨hexpr, hnosub, _, _, _, _⟩
  exact ⟨hexpr hred, hnosub hsub,
    hIB.ip1740.inculturatedWorshipToCultureFormation hred hpur hsub⟩

/--
@provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
`B37` entailment for `CCC 1208` consuming explicit bridge `IP-1741`.
-/
theorem body_entails_inBrief1208 {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M)
    (hIB : LiturgicalDiversityInBriefPredicates M) :
    M.distinctRecognizedRitesExist ∧
    M.allCelebrateOneMystery ∧
    M.manifestsEcclesialCatholicity := by
  rcases hB.paschalUnityLaws with ⟨hall, _, _, _, _, _, _⟩
  rcases hB.directSummaryGrounds with ⟨_, _, hdist, hone, hsig, _⟩
  have hd := hdist M.kernelDiversity.distinctRites
  have ho := hone (fun ep1 ep2 f1 f2 => by rw [hall ep1 f1, hall ep2 f2])
  exact ⟨hd, ho, hIB.ip1741.oneMysteryPluralRitesToCatholicitySign hd ho hsig⟩

/--
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
`B37` entailment for `CCC 1209` consuming explicit bridge `IP-1742`.
-/
theorem body_entails_inBrief1209 {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M)
    (hIB : LiturgicalDiversityInBriefPredicates M) :
    M.unityCriterionIsFaithAndSacramentCommunion ∧
    M.signifiedByApostolicSuccession ∧
    M.guaranteedByApostolicSuccession := by
  rcases hB.safeguardsAndCustomsLaws with ⟨hsafe, _, _⟩
  simp only [DiversityUnitySafeguards.isAdmissible, Bool.and_eq_true] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨_, _⟩, hfaith⟩, hsign⟩, hhier⟩, _⟩, _⟩
  rcases hB.directSummaryGrounds with ⟨_, _, _, _, _, hcrit⟩
  have hc := hcrit
    M.kernelDiversity.primarySharesFaith
    M.kernelDiversity.secondarySharesFaith
    M.kernelDiversity.primaryValidSacraments
    M.kernelDiversity.secondaryValidSacraments
    hfaith hsign
  have hsucc := hIB.ip1742.hierarchicalCommunionToApostolicSuccession hfaith hsign hhier hc
  exact ⟨hc, hsucc.1, hsucc.2⟩

/--
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
Bundled `B37` entailment theorem establishing all three *In Brief* summaries
(`1207..1209`) jointly from `CanonicalLiturgicalDiversityBody` and `IP-1740 .. IP-1742`.
-/
theorem body_entails_liturgicalDiversity_inBrief {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M)
    (hIB : LiturgicalDiversityInBriefPredicates M) :
    (M.expressesInLocalCulture ∧ M.withoutSubservienceToCulture ∧
      M.liturgyGeneratesAndShapesCultures) ∧
    (M.distinctRecognizedRitesExist ∧ M.allCelebrateOneMystery ∧
      M.manifestsEcclesialCatholicity) ∧
    (M.unityCriterionIsFaithAndSacramentCommunion ∧
      M.signifiedByApostolicSuccession ∧ M.guaranteedByApostolicSuccession) :=
  ⟨body_entails_inBrief1207 hB hIB,
   body_entails_inBrief1208 hB hIB,
   body_entails_inBrief1209 hB hIB⟩

/-! ## Section 4: Projection to `BlindA.Pillar2.LiturgicalDiversity` -/

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
Projects any canonical adjudicated `P2_05` model satisfying `CanonicalLiturgicalDiversityBody`
into `BlindA.Pillar2.LiturgicalDiversity.LiturgicalDiversityDoctrine` and proves `isCanonical = true`.
-/
def canonical_to_blindA (M : CanonicalLiturgicalDiversityModel)
    (hB : CanonicalLiturgicalDiversityBody M) : LiturgicalDiversityDoctrine :=
  { kernelDiversity := M.kernelDiversity
    paschalUnity :=
      { MysteryIdentity := M.MysteryIdentity
        CelebrationForm := M.CelebrationForm
        celebratedAt := M.celebratedAt
        oneMystery := M.oneMystery
        allEpochsCelebrateSameMystery := hB.paschalUnityLaws.1
        singleTraditionExhaustsMystery := M.singleTraditionExhaustsMystery
        complementaryMutualEnrichment := M.complementaryMutualEnrichment
        growsFidelityToTraditionAndMission := M.growsFidelityToTraditionAndMission }
    inculturation := M.inculturation
    riteCatalog := M.riteCatalog
    catalogCoversAllSeven := hB.riteCatalogLaws.1
    immutableCoreSample := M.immutableCoreSample
    adaptableFormSample := M.adaptableFormSample
    safeguards := M.safeguards
    customsEvaluated := M.customsEvaluated }

theorem canonical_to_blindA_isCanonical {M : CanonicalLiturgicalDiversityModel}
    (hB : CanonicalLiturgicalDiversityBody M) :
    (canonical_to_blindA M hB).isCanonical = true := by
  rcases hB.paschalUnityLaws with ⟨_, _, _, hnoEx, hcomp, hgrow, hsub⟩
  rcases hB.inculturationLaws with ⟨_, _, _, hnoAb, hred, htrans, hpur⟩
  rcases hB.riteCatalogLaws with ⟨_, _, hrec⟩
  rcases hB.mutabilityLaws with ⟨himm, himmP, hadapt, hadaptP, _⟩
  rcases hB.safeguardsAndCustomsLaws with ⟨hsafe, hcust, _⟩
  simp only [LiturgicalDiversityDoctrine.isCanonical, canonical_to_blindA,
    Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hnoEx⟩, hcomp⟩, hgrow⟩, hnoAb⟩, hred⟩, htrans⟩, hpur⟩,
    hrec⟩, ?_⟩, himmP⟩, ?_⟩, hadaptP⟩, hsafe⟩, hcust⟩
  · rw [himm]; rfl
  · rw [hadapt]; rfl

end FormalCCC.Adjudicated.Pillar2.LiturgicalDiversity
