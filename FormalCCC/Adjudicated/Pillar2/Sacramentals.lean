import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.Sacramentals
import FormalCCC.ImplicitPremises.Pillar2.Sacramentals

/-!
Adjudicated canonical formalization of Cluster `P2_14_Sacramentals`
(`CCC 1667..1679`, Tier 2, `inBriefBlock_45` / `B45`):
- Independently audits `FormalCCC.BlindA.Pillar2.Sacramentals` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`, and
  `FormalCCC.Kernel.SacramentsExt`.
- Covers all `13 / 13` paragraphs (`1667..1676` body + `1677..1679` *In Brief*,
  `0 R1, 9 R2, 0 R3, 4 R4`) with exact provenance bounds, verified
  `secondaryRegisters`, and verified `marginCrossRefs`.
- Anchors all `4` `R4_PASTORAL` paragraphs (`1674, 1675, 1676, 1679`) via
  `FormalCCC.Kernel.Pastoral.PastoralAnchor` bound to exact `p2Chunk12` nodes.
- Tightens Track A (`DIV-P2-1401..1406`):
  1. Separates unconstrained `CanonicalSacramentalsModel` from
     `CanonicalSacramentalsBody : Prop` for upfront counterfeit-satisfiability.
  2. Promotes all three genuine *In Brief* `B45` bridge premises
     (`IP-1920 .. IP-1922`) into `FormalCCC.ImplicitPremises.Pillar2.Sacramentals`
     with non-redundancy countermodels.
  3. Constrains previously unconstrained `BlindA` flags:
     `regionalAdaptationByBishop`, `respondsToCultureAndHistory` (`CCC 1668`),
     `usesSignOfCross` (`CCC 1671`), `treatedAsMedicalScienceIfIllness` (`CCC 1673`),
     and `personKind.isSome` / `objectKind.isSome` (`CCC 1672`).
  4. Exposes `trinity`, `ecclesial`, `sacramentalSign`, `Person`,
     `personHasSanctifyingGrace`, `Act`, and `toKernelAct` for exact `= rfl`
     alignment with `Ω₀` (grace predicate reads `hasSanctifyingGrace`, never
     `isBaptized`).
  5. Verifies all `13` `secondaryRegisters` and `marginCrossRefs` lists inside
     `p2Chunk12` and proves projection to `BlindA`'s `SacramentalsDoctrine`.
-/

namespace FormalCCC.Adjudicated.Pillar2.Sacramentals

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.Sacramentals
open FormalCCC.BlindA.Pillar2.Sacramentals
  (PopularDevotionKind PopularPietyFramework SacredSignEfficacyMode
   SacramentalDomain AccompanyingRitualSign SubjectProfile
   BlessingEcclesialScope isOrdainedRole SacramentalSpecification
   receivesSanctifyingFruitOfSacramental BlessingTargetKind BlessingRite
   ConsecratedPersonBlessingKind DedicatedObjectOrPlaceKind ConsecratoryBlessing
   ExorcismForm AfflictionAssessment ExorcismProtocol SacramentalsDoctrine
   sacramental_never_ex_opere_operato sacramental_always_includes_prayer
   sacrament_vs_sacramental_contrast ecclesial_blessing_requires_ordained
   baptized_may_bless_domestically_independent_of_grace
   consecratory_blessing_not_ordination major_exorcism_conditions
   illness_blocks_major_exorcism popular_piety_subordinate_to_liturgy)

/-! ## Section 1: Block `B45` Alignment, Cross-Refs, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Verified cluster descriptor for `P2_14_Sacramentals` (`CCC 1667..1679`).
-/
def adjClusterRef_P2_14 : ClusterRef :=
  { clusterId := "P2_14_Sacramentals"
    pillar := 2
    startId := 1667
    endId := 1679
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Ordered slice of all `13` structural nodes (`CCC 1667..1679`) from `p2Chunk12`.
-/
def adjSacramentalsNodes : List ParagraphNode :=
  (p2Chunk12.drop 1).take 13

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Verifies `inBriefBlock_45` (`B45`), exact `13`-node IDs (`1667..1679`), primary register
totals (`0 R1, 9 R2, 0 R3, 4 R4`), all `secondaryRegisters`, and all `marginCrossRefs`.
-/
theorem adjudicated_inBriefBlock_B45_aligned :
    adjClusterRef_P2_14.isValid = true ∧
    inBriefBlock_45.blockId = "B45" ∧
    inBriefBlock_45.pillar = 2 ∧
    blockValid inBriefBlock_45 = true ∧
    inBriefBlock_45.isCrossArticle = false ∧
    inBriefBlock_45.bodyIds = List.range' 1667 10 ∧
    inBriefBlock_45.inBriefIds = [1677, 1678, 1679] ∧
    adjSacramentalsNodes.length = 13 ∧
    adjSacramentalsNodes.map (·.cccId) = List.range' 1667 13 ∧
    adjSacramentalsNodes.all nodeValid = true ∧
    adjSacramentalsNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjSacramentalsNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 9 ∧
    adjSacramentalsNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjSacramentalsNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 ∧
    (p2Chunk12[1]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[2]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk12[3]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[4]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[5]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk12[6]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[7]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p2Chunk12[8]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[9]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p2Chunk12[10]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[11]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[12]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p2Chunk12[13]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk12[2]'(by decide)).marginCrossRefs = [2157, 699] ∧
    (p2Chunk12[3]'(by decide)).marginCrossRefs = [2626, 784] ∧
    (p2Chunk12[4]'(by decide)).marginCrossRefs = [1128, 2001] ∧
    (p2Chunk12[5]'(by decide)).marginCrossRefs = [1078] ∧
    (p2Chunk12[6]'(by decide)).marginCrossRefs = [903, 923, 925] ∧
    (p2Chunk12[7]'(by decide)).marginCrossRefs = [1237, 395, 550] ∧
    (p2Chunk12[8]'(by decide)).marginCrossRefs = [2669, 2678, 2688] ∧
    (p2Chunk12[10]'(by decide)).marginCrossRefs = [426] := by
  decide

/-- @provenance ccc_id=1674 span=0..434 register=R4_PASTORAL -/
def adjNode1674 : ParagraphNode := p2Chunk12[8]'(by decide)
/-- @provenance ccc_id=1675 span=0..337 register=R4_PASTORAL -/
def adjNode1675 : ParagraphNode := p2Chunk12[9]'(by decide)
/-- @provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL -/
def adjNode1676 : ParagraphNode := p2Chunk12[10]'(by decide)
/-- @provenance ccc_id=1679 span=0..313 register=R4_PASTORAL -/
def adjNode1679 : ParagraphNode := p2Chunk12[13]'(by decide)

/-- @provenance ccc_id=1674 span=0..434 register=R4_PASTORAL -/
def adjPastoralAnchor_1674 : PastoralAnchor :=
  { node := adjNode1674
    span := { cccId := 1674, spanStart := 0, spanEnd := 434, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1675 span=0..337 register=R4_PASTORAL -/
def adjPastoralAnchor_1675 : PastoralAnchor :=
  { node := adjNode1675
    span := { cccId := 1675, spanStart := 0, spanEnd := 337, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL -/
def adjPastoralAnchor_1676 : PastoralAnchor :=
  { node := adjNode1676
    span := { cccId := 1676, spanStart := 0, spanEnd := 1240, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1679 span=0..313 register=R4_PASTORAL -/
def adjPastoralAnchor_1679 : PastoralAnchor :=
  { node := adjNode1679
    span := { cccId := 1679, spanStart := 0, spanEnd := 313, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Verified list of all four `R4_PASTORAL` anchors in `P2_14_Sacramentals`. -/
def adjPastoralAnchors_P2_14 : List PastoralAnchor :=
  [adjPastoralAnchor_1674, adjPastoralAnchor_1675, adjPastoralAnchor_1676, adjPastoralAnchor_1679]

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Verifies exact IDs, span bounds, and node membership for all `4` pastoral anchors.
-/
theorem adjPastoralAnchors_P2_14_verified :
    adjPastoralAnchors_P2_14.length = 4 ∧
    adjPastoralAnchors_P2_14.map (fun pa => pa.node.cccId) = [1674, 1675, 1676, 1679] ∧
    (∀ pa ∈ adjPastoralAnchors_P2_14,
      pa.node ∈ adjSacramentalsNodes ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.span.cccId = pa.node.cccId) := by
  refine ⟨rfl, rfl, ?_⟩
  intro pa hmem
  have hnod : pa.node ∈ adjSacramentalsNodes := by
    simp only [adjPastoralAnchors_P2_14, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact List.mem_of_getElem? (l := adjSacramentalsNodes) (i := 7) rfl
    · exact List.mem_of_getElem? (l := adjSacramentalsNodes) (i := 8) rfl
    · exact List.mem_of_getElem? (l := adjSacramentalsNodes) (i := 9) rfl
    · exact List.mem_of_getElem? (l := adjSacramentalsNodes) (i := 12) rfl
  exact ⟨hnod, pa.span_bounded.1, pa.span_bounded.2, pa.matches_node_id⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalSacramentalsModel`, `Body`) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Unconstrained canonical model for `P2_14_Sacramentals` (`CCC 1667..1679`).
Downstream `Models/Pillar2/Sacramentals.lean` binds `trinity`, `ecclesial`,
`sacramentalSign`, `Person`, `personHasSanctifyingGrace` (reading
`hasSanctifyingGrace`, never `isBaptized`), `Act`, and `toKernelAct` directly to `Ω₀`.
All doctrinal predicates and toggleable fields are constrained exclusively inside
`CanonicalSacramentalsBody`, ensuring counterfeit-satisfiable mutants.
-/
structure CanonicalSacramentalsModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  sacramentalSign : SacramentalSign
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Decoupled persons contrasting grace states
  /-- @provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL -/
  layPersonInGrace : Person
  layPersonWithoutGrace : Person
  -- CCC 1667..1670: Primary sacramental & efficacy separation
  /-- @provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL -/
  primarySacramental : SacramentalSpecification
  derivedFromBaptismalPriesthood : Bool
  layMinisterExample : SubjectProfile
  ordainedMinisterExample : SubjectProfile
  -- CCC 1671: Blessing rite
  /-- @provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL -/
  blessing : BlessingRite
  -- CCC 1672: Consecratory blessing (persons) & dedication (objects/places)
  /-- @provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL -/
  consecratoryPerson : ConsecratoryBlessing
  dedicatedObject : ConsecratoryBlessing
  -- CCC 1673: Major exorcism discernment protocol
  /-- @provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL -/
  majorExorcism : ExorcismProtocol
  -- CCC 1674..1676 & 1679: Popular piety framework + B45 anchor
  /-- @provenance ccc_id=1674 span=0..434 register=R4_PASTORAL -/
  popularPiety : PopularPietyFramework
  /-- @provenance ccc_id=1679 span=0..313 register=R4_PASTORAL -/
  anchor1679 : PastoralAnchor

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Canonical doctrinal constraints for `P2_14_Sacramentals` (`CCC 1667..1679`).
-/
structure CanonicalSacramentalsBody (M : CanonicalSacramentalsModel) : Prop where
  /-- @provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL -/
  sacramentalCoreLaws :
    M.primarySacramental.kernelSign = M.sacramentalSign ∧
    M.sacramentalSign.isCanonical = true ∧
    M.primarySacramental.isCanonical = true ∧
    M.primarySacramental.regionalAdaptationByBishop = true ∧
    M.primarySacramental.respondsToCultureAndHistory = true ∧
    M.derivedFromBaptismalPriesthood = true
  /-- @provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL -/
  ministryAndGraceDecouplingLaws :
    M.layMinisterExample.canPresideBlessing .domesticOrPersonal = true ∧
    M.layMinisterExample.canPresideBlessing .ecclesialOrSacramental = false ∧
    M.ordainedMinisterExample.canPresideBlessing .ecclesialOrSacramental = true ∧
    M.layMinisterExample.isBaptized = true ∧
    M.layMinisterExample.hasSanctifyingGrace = false ∧
    M.layMinisterExample ≠ M.ordainedMinisterExample ∧
    M.layPersonInGrace ≠ M.layPersonWithoutGrace ∧
    M.personHasSanctifyingGrace M.layPersonInGrace ∧
    ¬ M.personHasSanctifyingGrace M.layPersonWithoutGrace
  /-- @provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL -/
  blessingAndConsecrationLaws :
    M.blessing.isCanonical = true ∧
    M.blessing.usesSignOfCross = true ∧
    M.consecratoryPerson.isCanonical = true ∧
    M.consecratoryPerson.personKind.isSome = true ∧
    M.dedicatedObject.isCanonical = true ∧
    M.dedicatedObject.objectKind.isSome = true ∧
    M.consecratoryPerson ≠ M.dedicatedObject
  /-- @provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL -/
  exorcismLaws :
    M.majorExorcism.form = .majorSolemn ∧
    M.majorExorcism.isAuthorized = true ∧
    M.majorExorcism.treatedAsMedicalScienceIfIllness = true
  /-- @provenance ccc_id=1674 span=0..434 register=R4_PASTORAL -/
  popularPietyAndAnchorLaws :
    M.popularPiety.isOrdered = true ∧
    M.popularPiety.anchor1674.node.cccId = 1674 ∧
    M.popularPiety.anchor1675.node.cccId = 1675 ∧
    M.popularPiety.anchor1676.node.cccId = 1676 ∧
    M.anchor1679.node.cccId = 1679
  /-- Shared Kernel alignment (`Ω₀`-compatible). -/
  kernelAlignment :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true

/-! ## Section 3: Core Canonical Theorems -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Canonical sacramentals are Church-instituted, never confer grace *ex opere operato*,
never imprint character, include prayer, and draw efficacy from the Paschal mystery.
-/
theorem canonical_sacramental_efficacy_contrast {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M) :
    M.sacramentalSign.institutedByChurch = true ∧
    M.sacramentalSign.confersGraceExOpereOperato = false ∧
    M.sacramentalSign.imprintsCharacter = false ∧
    M.sacramentalSign.reliesOnChurchIntercession = true ∧
    M.primarySacramental.includesPrayer = true ∧
    M.primarySacramental.drawsPowerFromPaschalMystery = true ∧
    M.primarySacramental.efficacyMode ≠ .sacramentExOpereOperato := by
  rcases hB.sacramentalCoreLaws with ⟨hkeq, _, hsp, _, _, _⟩
  have hk := sacramental_never_ex_opere_operato hsp
  have hp := sacramental_always_includes_prayer hsp
  rw [hkeq] at hk
  have hmode : M.primarySacramental.efficacyMode = .sacramentalEcclesialIntercession := by
    simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hsp
    have hm := hsp.1.1.1.1.1.1.1.1.1.2
    cases h : M.primarySacramental.efficacyMode with
    | sacramentExOpereOperato => rw [h] at hm; contradiction
    | sacramentalEcclesialIntercession => rfl
  refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hp, hk.2.2.2.2.2, ?_⟩
  rw [hmode]; intro hc; cases hc

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
Consecratory blessings are never ordination, major exorcism satisfies canonical and
medical discernment gates, and popular piety remains subordinate to sacred liturgy.
-/
theorem canonical_consecration_exorcism_and_piety {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M) :
    M.consecratoryPerson.isSacramentalOrdination = false ∧
    M.consecratoryPerson.imprintsOrdinationCharacter = false ∧
    M.dedicatedObject.isSacramentalOrdination = false ∧
    M.majorExorcism.minister.role = .priest ∧
    M.majorExorcism.hasEpiscopalPermission = true ∧
    M.majorExorcism.assessment = .ascertainedDemonicPresence ∧
    M.majorExorcism.treatedAsMedicalScienceIfIllness = true ∧
    M.popularPiety.replacesSacramentalLiturgy = false ∧
    M.popularPiety.liturgySuperiorByNature = true ∧
    M.popularPiety.subjectToEpiscopalDiscernment = true := by
  rcases hB.blessingAndConsecrationLaws with ⟨_, _, hcp, _, hdo, _, _⟩
  rcases hB.exorcismLaws with ⟨hmaj, hauth, hmed⟩
  have hpi := hB.popularPietyAndAnchorLaws.1
  have hcp' := consecratory_blessing_not_ordination hcp
  have hdo' := consecratory_blessing_not_ordination hdo
  have hex' := major_exorcism_conditions hmaj hauth
  have hpi' := popular_piety_subordinate_to_liturgy hpi
  exact ⟨hcp'.1, hcp'.2, hdo'.1, hex'.1, hex'.2.1, hex'.2.2.2, hmed, hpi'.1, hpi'.2.1, hpi'.2.2⟩

/-! ## Section 4: *In Brief* Block `B45` Entailments (`IP-1920 .. IP-1922`) -/

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Target *In Brief* summary propositions for `B45` (`CCC 1677..1679`).
-/
structure SacramentalsInBriefPredicates where
  /-- @provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL -/
  ib1677_churchInstitutedSacredSign : Prop
  ib1677_preparesForFruitOfSacraments : Prop
  ib1677_sanctifiesLifeCircumstances : Prop
  /-- @provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL -/
  ib1678_blessingsHoldImportantPlace : Prop
  ib1678_praisesGodForGifts : Prop
  ib1678_intercedesForGospelAlignedUse : Prop
  /-- @provenance ccc_id=1679 span=0..313 register=R4_PASTORAL -/
  ib1679_nourishedBeyondLiturgy : Prop
  ib1679_clarifiedInLightOfFaith : Prop
  ib1679_fosteredAsCulturallyRootedWisdom : Prop

/-- @provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1677 {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M)
    (P : SacramentalsInBriefPredicates)
    (hInst : M.primarySacramental.kernelSign.institutedByChurch = true →
      P.ib1677_churchInstitutedSacredSign)
    (hSanct : M.primarySacramental.sanctifiesLifeOccasions = true →
      P.ib1677_sanctifiesLifeCircumstances)
    (ip1920 : IP1920_ChiefEffectToSacramentalFruitBridge
      M.primarySacramental.disposesToChiefSacramentalEffect
      M.primarySacramental.kernelSign.preparesForSacraments
      P.ib1677_preparesForFruitOfSacraments) :
    P.ib1677_churchInstitutedSacredSign ∧
    P.ib1677_preparesForFruitOfSacraments ∧
    P.ib1677_sanctifiesLifeCircumstances := by
  have hsp := hB.sacramentalCoreLaws.2.2.1
  have hk := sacramental_never_ex_opere_operato hsp
  simp only [SacramentalSpecification.isCanonical, SacramentalSign.isCanonical,
    Bool.and_eq_true] at hsp
  exact ⟨hInst hk.1,
         ip1920.chiefEffectDispositionYieldsFruitReadiness
           hsp.1.1.1.1.1.1.2
           hsp.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hSanct hsp.1.1.1.1.1.2⟩

/-- @provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL -/
theorem body_entails_inBrief1678 {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M)
    (P : SacramentalsInBriefPredicates)
    (hImp : M.blessing.occupiesFirstPlace = true → P.ib1678_blessingsHoldImportantPlace)
    (hPraise : M.blessing.praisesGod = true → P.ib1678_praisesGodForGifts)
    (ip1921 : IP1921_PraiseAndUseToGospelSpiritBridge
      M.primarySacramental.directsMaterialUseToPraise
      M.blessing.petitionsDivineGifts
      M.primarySacramental.kernelSign.reliesOnChurchIntercession
      P.ib1678_intercedesForGospelAlignedUse) :
    P.ib1678_blessingsHoldImportantPlace ∧
    P.ib1678_praisesGodForGifts ∧
    P.ib1678_intercedesForGospelAlignedUse := by
  have hsp := hB.sacramentalCoreLaws.2.2.1
  have hbl := hB.blessingAndConsecrationLaws.1
  have hk := sacramental_never_ex_opere_operato hsp
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hsp
  simp only [BlessingRite.isCanonical, Bool.and_eq_true] at hbl
  exact ⟨hImp hbl.1.1.1.1,
         hPraise hbl.1.1.1.2,
         ip1921.materialPraiseAndPetitionToGospelEthos hsp.2 hbl.1.1.2 hk.2.2.2.1⟩

/-- @provenance ccc_id=1679 span=0..313 register=R4_PASTORAL -/
theorem body_entails_inBrief1679 {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M)
    (P : SacramentalsInBriefPredicates)
    (hExt : M.popularPiety.extendsLiturgicalLife = true → P.ib1679_nourishedBeyondLiturgy)
    (ip1922 : IP1922_WisdomToCulturallyRootedPietyBridge
      M.popularPiety.purifiedWhenNeeded
      M.popularPiety.subjectToEpiscopalDiscernment
      M.popularPiety.sustainsChristianHumanism
      (M.popularPiety.anchor1676.node.cccId = 1676)
      P.ib1679_clarifiedInLightOfFaith
      P.ib1679_fosteredAsCulturallyRootedWisdom) :
    M.anchor1679.node.cccId = 1679 ∧
    P.ib1679_nourishedBeyondLiturgy ∧
    P.ib1679_clarifiedInLightOfFaith ∧
    P.ib1679_fosteredAsCulturallyRootedWisdom := by
  rcases hB.popularPietyAndAnchorLaws with ⟨hpi, _, _, ha76, ha79⟩
  simp only [PopularPietyFramework.isOrdered, Bool.and_eq_true] at hpi
  have hcf := ip1922.discernmentAndHumanismToCulturalFostering
    hpi.1.2 hpi.1.1.1.2 hpi.2 ha76
  exact ⟨ha79, hExt hpi.1.1.1.1.1.1.1.2, hcf.1, hcf.2⟩

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Full *In Brief* block `B45` (`1677..1679`) entailment bundling all three summaries
with isolated bridge premises `IP-1920 .. IP-1922`.
-/
theorem body_entails_sacramentals_inBrief {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M)
    (P : SacramentalsInBriefPredicates)
    (hInst : M.primarySacramental.kernelSign.institutedByChurch = true →
      P.ib1677_churchInstitutedSacredSign)
    (hSanct : M.primarySacramental.sanctifiesLifeOccasions = true →
      P.ib1677_sanctifiesLifeCircumstances)
    (ip1920 : IP1920_ChiefEffectToSacramentalFruitBridge
      M.primarySacramental.disposesToChiefSacramentalEffect
      M.primarySacramental.kernelSign.preparesForSacraments
      P.ib1677_preparesForFruitOfSacraments)
    (hImp : M.blessing.occupiesFirstPlace = true → P.ib1678_blessingsHoldImportantPlace)
    (hPraise : M.blessing.praisesGod = true → P.ib1678_praisesGodForGifts)
    (ip1921 : IP1921_PraiseAndUseToGospelSpiritBridge
      M.primarySacramental.directsMaterialUseToPraise
      M.blessing.petitionsDivineGifts
      M.primarySacramental.kernelSign.reliesOnChurchIntercession
      P.ib1678_intercedesForGospelAlignedUse)
    (hExt : M.popularPiety.extendsLiturgicalLife = true → P.ib1679_nourishedBeyondLiturgy)
    (ip1922 : IP1922_WisdomToCulturallyRootedPietyBridge
      M.popularPiety.purifiedWhenNeeded
      M.popularPiety.subjectToEpiscopalDiscernment
      M.popularPiety.sustainsChristianHumanism
      (M.popularPiety.anchor1676.node.cccId = 1676)
      P.ib1679_clarifiedInLightOfFaith
      P.ib1679_fosteredAsCulturallyRootedWisdom) :
    P.ib1677_churchInstitutedSacredSign ∧
    P.ib1677_preparesForFruitOfSacraments ∧
    P.ib1677_sanctifiesLifeCircumstances ∧
    P.ib1678_blessingsHoldImportantPlace ∧
    P.ib1678_praisesGodForGifts ∧
    P.ib1678_intercedesForGospelAlignedUse ∧
    M.anchor1679.node.cccId = 1679 ∧
    P.ib1679_nourishedBeyondLiturgy ∧
    P.ib1679_clarifiedInLightOfFaith ∧
    P.ib1679_fosteredAsCulturallyRootedWisdom := by
  have h77 := body_entails_inBrief1677 hB P hInst hSanct ip1920
  have h78 := body_entails_inBrief1678 hB P hImp hPraise ip1921
  have h79 := body_entails_inBrief1679 hB P hExt ip1922
  exact ⟨h77.1, h77.2.1, h77.2.2, h78.1, h78.2.1, h78.2.2, h79.1, h79.2.1, h79.2.2.1, h79.2.2.2⟩

/-! ## Section 5: Projection to `BlindA.Pillar2.Sacramentals` -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Projects any canonical adjudicated `P2_14` model into `BlindA`'s `SacramentalsDoctrine`.
-/
def canonical_to_blindA (M : CanonicalSacramentalsModel) : SacramentalsDoctrine :=
  { primarySacramental := M.primarySacramental
    derivedFromBaptismalPriesthood := M.derivedFromBaptismalPriesthood
    layMinisterExample := M.layMinisterExample
    ordainedMinisterExample := M.ordainedMinisterExample
    blessing := M.blessing
    consecratoryPerson := M.consecratoryPerson
    dedicatedObject := M.dedicatedObject
    majorExorcism := M.majorExorcism
    popularPiety := M.popularPiety }

theorem canonical_to_blindA_isCanonical {M : CanonicalSacramentalsModel}
    (hB : CanonicalSacramentalsBody M) :
    (canonical_to_blindA M).isCanonical = true := by
  rcases hB.sacramentalCoreLaws with ⟨_, _, hsp, _, _, hder⟩
  rcases hB.ministryAndGraceDecouplingLaws with ⟨hld, hle, ho, _, _, _, _, _, _⟩
  rcases hB.blessingAndConsecrationLaws with ⟨hbl, _, hcp, _, hdo, _, _⟩
  have hex := hB.exorcismLaws.2.1
  have hpi := hB.popularPietyAndAnchorLaws.1
  simp only [SacramentalsDoctrine.isCanonical, canonical_to_blindA,
    Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hder⟩, hld⟩, hle⟩, ho⟩, hbl⟩, hcp⟩, hdo⟩, hex⟩, hpi⟩

end FormalCCC.Adjudicated.Pillar2.Sacramentals
