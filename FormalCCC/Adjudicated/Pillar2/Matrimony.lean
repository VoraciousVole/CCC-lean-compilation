import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.Matrimony
import FormalCCC.BlindB.Pillar2.Matrimony
import FormalCCC.ImplicitPremises.Pillar2.Matrimony

/-!
Adjudicated canonical formalization of Cluster `P2_13_Matrimony`
(`CCC 1601..1666`, Tier 1, `inBriefBlock_44` / `B44`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `66/66` paragraphs (`1601..1658` body + `1659..1666` *In Brief*)
   with exact register counts (`R1=7, R2=30, R3=17, R4=12`) and verified
   provenance spans strictly within Pillar 2 (`1601..1666`).
2. Anchors all `12` `R4_PASTORAL` paragraphs (`1609, 1610, 1611, 1618, 1619,
   1636, 1654, 1655, 1656, 1657, 1658, 1666`) via `Kernel.PastoralAnchor`,
   attaching `LiturgicalPrayerAnchor` to all `6` scripture-backed nodes
   (`1609, 1610, 1611, 1618, 1619, 1655`) and retaining `TypologicalPrefiguration`
   and pastoral practice wrappers.
3. Preserves `BlindA`'s sharper Eastern ministerial validity rule (`CCC 1623`):
   beyond mutual spousal consent, Eastern validity requires public ecclesial
   expression, an assisting bishop or priest (not deacon/lay), and the priestly
   blessing; Latin validity requires mutual consent before the Church without
   making priestly blessing a validity condition.
4. Decouples `isBaptized`, `hasBaptismalCharacter`, `hasSanctifyingGrace`, and
   `inValidLivingBond` across both `SpousalPersonState` and the `Ω₀`-compatible
   `Person` predicates; fruitfulness reads `personHasSanctifyingGrace`, never
   `personIsBaptized`.
5. Unifies `BlindA`'s 2-way `NullityDetermination` and `BlindB`'s 3-way
   `TribunalDetermination` into `UnifiedTribunalDetermination` (`CCC 1629`),
   explicitly separating presumed validity, declared nullity (never existed),
   civil divorce with a standing valid bond, and the rejected claim of
   dissolving a valid marriage.
6. Preserves Matrimony's non-character status (`hasCharacter = false`,
   `isRepeatable = true` after widowhood) alongside absolute lifetime
   indissolubility for ratified and consummated sacramental unions (`CCC 1638..1640`).
7. Leaves `CanonicalMatrimonyModel` completely unconstrained (only data carriers,
   records, predicates, and `Prop` fields) so Stage 3 can instantiate it over
   `Ω₀` by `= rfl` AND construct counterfeit heresy witnesses without
   `CanonicalMatrimonyBody`.
8. Isolates all eight uncovered *In Brief* `B44` bridge premises strictly inside
   `FormalCCC.ImplicitPremises.Pillar2.Matrimony` (`IP-1900..IP-1907`).
-/

namespace FormalCCC.Adjudicated.Pillar2.Matrimony

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.Matrimony

/-! ## Section 0: Re-Exported Domain Taxonomies (`BlindA` & `BlindB` Unified) -/

abbrev MarriageTradition := FormalCCC.BlindA.Pillar2.Matrimony.MarriageTradition
abbrev BlindBTradition := FormalCCC.BlindB.Pillar2.Matrimony.MarriageRiteTradition
abbrev ConfessionalUnionKind := FormalCCC.BlindA.Pillar2.Matrimony.ConfessionalUnionKind
abbrev BlindBUnionKind := FormalCCC.BlindB.Pillar2.Matrimony.UnionConfessionalKind
abbrev SpousalSex := FormalCCC.BlindA.Pillar2.Matrimony.SpousalSex
abbrev BlindBSpousalSex := FormalCCC.BlindB.Pillar2.Matrimony.SpousalSex
abbrev SpousalPersonState := FormalCCC.BlindA.Pillar2.Matrimony.SpousalPersonState
abbrev RelationalDisorderOrigin := FormalCCC.BlindA.Pillar2.Matrimony.RelationalDisorderOrigin
abbrev BlindBDisorderSource := FormalCCC.BlindB.Pillar2.Matrimony.DisorderSource
abbrev CovenantEpoch := FormalCCC.BlindB.Pillar2.Matrimony.CovenantEpoch
abbrev CommunionCondition := FormalCCC.BlindB.Pillar2.Matrimony.CommunionCondition
abbrev MatrimonialCreationOrder := FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialCreationOrder
abbrev MarriageUnderSin := FormalCCC.BlindA.Pillar2.Matrimony.MarriageUnderSin
abbrev SpousalOntologyRecord := FormalCCC.BlindB.Pillar2.Matrimony.SpousalOntologyRecord
abbrev MarriageInTheLord := FormalCCC.BlindA.Pillar2.Matrimony.MarriageInTheLord
abbrev DivorceNormLayer := FormalCCC.BlindA.Pillar2.Matrimony.DivorceNormLayer
abbrev ChristianVocationState := FormalCCC.BlindA.Pillar2.Matrimony.ChristianVocationState
abbrev VocationComplementarity := FormalCCC.BlindA.Pillar2.Matrimony.VocationComplementarity
abbrev MarriageLiturgicalCelebration := FormalCCC.BlindA.Pillar2.Matrimony.MarriageLiturgicalCelebration
abbrev MarriageMinisterProfile := FormalCCC.BlindA.Pillar2.Matrimony.MarriageMinisterProfile
abbrev MatrimonialEpiclesis := FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialEpiclesis
abbrev SpousalConsent := FormalCCC.BlindA.Pillar2.Matrimony.SpousalConsent
abbrev NullityDetermination := FormalCCC.BlindA.Pillar2.Matrimony.NullityDetermination
abbrev BlindBTribunalDetermination := FormalCCC.BlindB.Pillar2.Matrimony.TribunalDetermination
abbrev TribunalNullityProcess := FormalCCC.BlindA.Pillar2.Matrimony.TribunalNullityProcess
abbrev EcclesiasticalForm := FormalCCC.BlindA.Pillar2.Matrimony.EcclesiasticalForm
abbrev MarriagePreparation := FormalCCC.BlindA.Pillar2.Matrimony.MarriagePreparation
abbrev CrossConfessionalCase := FormalCCC.BlindA.Pillar2.Matrimony.CrossConfessionalCase
abbrev CrossConfessionalTensionAssessment := FormalCCC.BlindA.Pillar2.Matrimony.CrossConfessionalTensionAssessment
abbrev MatrimonialBondEffect := FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialBondEffect
abbrev MatrimonialBondProfile := FormalCCC.BlindB.Pillar2.Matrimony.MatrimonialBondProfile
abbrev MatrimonialGraceEffect := FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialGraceEffect
abbrev SpousalGraceProfile := FormalCCC.BlindB.Pillar2.Matrimony.SpousalGraceProfile
abbrev ConjugalLoveSpecification := FormalCCC.BlindA.Pillar2.Matrimony.ConjugalLoveSpecification
abbrev ConjugalMoralNorms := FormalCCC.BlindB.Pillar2.Matrimony.ConjugalMoralNorms
abbrev PhysicalSeparationCase := FormalCCC.BlindA.Pillar2.Matrimony.PhysicalSeparationCase
abbrev DivorcedRemarriedStatus := FormalCCC.BlindA.Pillar2.Matrimony.DivorcedRemarriedStatus
abbrev MaritalIrregularSituation := FormalCCC.BlindB.Pillar2.Matrimony.MaritalIrregularSituation
abbrev FecundityAndEducationDuty := FormalCCC.BlindA.Pillar2.Matrimony.FecundityAndEducationDuty
abbrev EcumenicalMixedMarriagePractice := FormalCCC.BlindA.Pillar2.Matrimony.EcumenicalMixedMarriagePractice
abbrev ChildlessSpousesFruitfulness := FormalCCC.BlindA.Pillar2.Matrimony.ChildlessSpousesFruitfulness
abbrev DomesticChurchProfile := FormalCCC.BlindA.Pillar2.Matrimony.DomesticChurchProfile
abbrev SinglePersonsSolicitude := FormalCCC.BlindA.Pillar2.Matrimony.SinglePersonsSolicitude
abbrev ContractingParty := FormalCCC.BlindB.Pillar2.Matrimony.ContractingParty
abbrev CelebrationForm := FormalCCC.BlindB.Pillar2.Matrimony.CelebrationForm
abbrev MatrimonialOrderModel := FormalCCC.BlindB.Pillar2.Matrimony.MatrimonialOrderModel

/--
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
Unified four-way tribunal classification reconciling `BlindA.NullityDetermination`
and `BlindB.TribunalDetermination` (`CCC 1629`).
-/
inductive UnifiedTribunalDetermination where
  | presumedValid
  | nullityDeclaredNeverExisted
  | civillyDivorcedBondStillStanding
  | validMarriageDissolved
  deriving DecidableEq, Repr, BEq

/-! ## Section 1: Cluster `B44` Alignment & Verified `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Cluster descriptor for `P2_13_Matrimony` (`CCC 1601..1666`).
-/
def adjClusterRef_P2_13 : ClusterRef :=
  { clusterId := "P2_13_Matrimony"
    pillar := 2
    startId := 1601
    endId := 1666
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Ordered slice of all `66` structural nodes (`CCC 1601..1666`) across
`p2Chunk10`, `p2Chunk11`, and `p2Chunk12`.
-/
def adjMatrimonyNodes : List ParagraphNode :=
  p2Chunk10.drop 35 ++ p2Chunk11 ++ p2Chunk12.take 1

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Alignment theorem verifying `inBriefBlock_44` (`B44`), exact `66`-node range,
and exact primary register counts (`7 R1_ONTOLOGY`, `30 R2_SACRAMENTAL`,
`17 R3_DEONTIC`, `12 R4_PASTORAL`).
-/
theorem adjudicated_inBriefBlock_B44_aligned :
    adjClusterRef_P2_13.isValid = true ∧
    inBriefBlock_44.blockId = "B44" ∧
    inBriefBlock_44.pillar = 2 ∧
    blockValid inBriefBlock_44 = true ∧
    inBriefBlock_44.isCrossArticle = false ∧
    inBriefBlock_44.bodyIds = List.range' 1601 58 ∧
    inBriefBlock_44.inBriefIds = [1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666] ∧
    adjMatrimonyNodes.length = 66 ∧
    adjMatrimonyNodes.map (·.cccId) = List.range' 1601 66 ∧
    adjMatrimonyNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 7 ∧
    adjMatrimonyNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 30 ∧
    adjMatrimonyNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 17 ∧
    adjMatrimonyNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 12 ∧
    adjMatrimonyNodes.all nodeValid = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=1609 span=0..371 register=R4_PASTORAL -/
def adjPastoralAnchor_1609 : PastoralAnchor :=
  { node := p2Chunk10[43]'(by decide)
    span := { cccId := 1609, spanStart := 0, spanEnd := 371, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1609 span=0..371 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1609 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1609
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1609 span=0..371 register=R4_PASTORAL -/
def adjTypology_1609 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1609
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1615, 1642]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1610 span=0..471 register=R4_PASTORAL -/
def adjPastoralAnchor_1610 : PastoralAnchor :=
  { node := p2Chunk10[44]'(by decide)
    span := { cccId := 1610, spanStart := 0, spanEnd := 471, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1610 span=0..471 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1610 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1610
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1610 span=0..471 register=R4_PASTORAL -/
def adjTypology_1610 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1610
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1614]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1611 span=0..531 register=R4_PASTORAL -/
def adjPastoralAnchor_1611 : PastoralAnchor :=
  { node := p2Chunk10[45]'(by decide)
    span := { cccId := 1611, spanStart := 0, spanEnd := 531, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1611 span=0..531 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1611 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1611
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1611 span=0..531 register=R4_PASTORAL -/
def adjTypology_1611 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1611
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1612, 1616]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1618 span=0..751 register=R4_PASTORAL -/
def adjPastoralAnchor_1618 : PastoralAnchor :=
  { node := p2Chunk11[2]'(by decide)
    span := { cccId := 1618, spanStart := 0, spanEnd := 751, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1618 span=0..751 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1618 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1618
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1619 span=0..281 register=R4_PASTORAL -/
def adjPastoralAnchor_1619 : PastoralAnchor :=
  { node := p2Chunk11[3]'(by decide)
    span := { cccId := 1619, spanStart := 0, spanEnd := 281, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1619 span=0..281 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1619 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1619
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1619 span=0..281 register=R4_PASTORAL -/
def adjTypology_1619 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1619
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1620]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=1636 span=0..449 register=R4_PASTORAL -/
def adjPastoralAnchor_1636 : PastoralAnchor :=
  { node := p2Chunk11[20]'(by decide)
    span := { cccId := 1636, spanStart := 0, spanEnd := 449, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1636 span=0..449 register=R4_PASTORAL -/
def adjEcumenicalPractice_1636 : EcumenicalMixedMarriagePractice :=
  { anchor := adjPastoralAnchor_1636
    fostersCommonFaith := true
    respectsDifferences := true
    helpsResolveEcclesialTensions := true }

/-- @provenance ccc_id=1654 span=0..222 register=R4_PASTORAL -/
def adjPastoralAnchor_1654 : PastoralAnchor :=
  { node := p2Chunk11[38]'(by decide)
    span := { cccId := 1654, spanStart := 0, spanEnd := 222, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1654 span=0..222 register=R4_PASTORAL -/
def adjChildlessFruitfulness_1654 : ChildlessSpousesFruitfulness :=
  { anchor := adjPastoralAnchor_1654
    humanAndChristianMeaning := true
    fruitfulInCharityHospitalitySacrifice := true }

/-- @provenance ccc_id=1655 span=0..461 register=R4_PASTORAL -/
def adjPastoralAnchor_1655 : PastoralAnchor :=
  { node := p2Chunk11[39]'(by decide)
    span := { cccId := 1655, spanStart := 0, spanEnd := 461, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1655 span=0..461 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1655 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1655
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- @provenance ccc_id=1656 span=0..526 register=R4_PASTORAL -/
def adjPastoralAnchor_1656 : PastoralAnchor :=
  { node := p2Chunk11[40]'(by decide)
    span := { cccId := 1656, spanStart := 0, spanEnd := 526, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1657 span=0..543 register=R4_PASTORAL -/
def adjPastoralAnchor_1657 : PastoralAnchor :=
  { node := p2Chunk11[41]'(by decide)
    span := { cccId := 1657, spanStart := 0, spanEnd := 543, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
    @provenance ccc_id=1657 span=0..543 register=R4_PASTORAL -/
def adjDomesticChurchProfile : DomesticChurchProfile :=
  { anchor1656 := adjPastoralAnchor_1656
    anchor1657 := adjPastoralAnchor_1657
    firstHeraldsOfFaith := true
    fostersVocations := true
    exercisesBaptismalPriesthood := true
    communityOfGraceAndPrayer := true
    schoolOfVirtuesAndCharity := true }

/-- @provenance ccc_id=1658 span=0..736 register=R4_PASTORAL -/
def adjPastoralAnchor_1658 : PastoralAnchor :=
  { node := p2Chunk11[42]'(by decide)
    span := { cccId := 1658, spanStart := 0, spanEnd := 736, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1658 span=0..736 register=R4_PASTORAL -/
def adjSinglePersonsSolicitude_1658 : SinglePersonsSolicitude :=
  { anchor := adjPastoralAnchor_1658
    doorsOfHomesAndChurchOpen := true
    pastorsShowActiveCare := true
    noOneWithoutEcclesialFamily := true }

/-- @provenance ccc_id=1666 span=0..249 register=R4_PASTORAL -/
def adjPastoralAnchor_1666 : PastoralAnchor :=
  { node := p2Chunk12[0]'(by decide)
    span := { cccId := 1666, spanStart := 0, spanEnd := 249, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1609 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1610 span=0..471 register=R4_PASTORAL
@provenance ccc_id=1611 span=0..531 register=R4_PASTORAL
@provenance ccc_id=1618 span=0..751 register=R4_PASTORAL
@provenance ccc_id=1619 span=0..281 register=R4_PASTORAL
@provenance ccc_id=1636 span=0..449 register=R4_PASTORAL
@provenance ccc_id=1654 span=0..222 register=R4_PASTORAL
@provenance ccc_id=1655 span=0..461 register=R4_PASTORAL
@provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
@provenance ccc_id=1657 span=0..543 register=R4_PASTORAL
@provenance ccc_id=1658 span=0..736 register=R4_PASTORAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Canonical collection of all twelve verified `R4_PASTORAL` anchors in `CCC 1601..1666`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1609, adjPastoralAnchor_1610, adjPastoralAnchor_1611
  , adjPastoralAnchor_1618, adjPastoralAnchor_1619, adjPastoralAnchor_1636
  , adjPastoralAnchor_1654, adjPastoralAnchor_1655, adjPastoralAnchor_1656
  , adjPastoralAnchor_1657, adjPastoralAnchor_1658, adjPastoralAnchor_1666 ]

/--
@provenance ccc_id=1609 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Every `R4_PASTORAL` anchor satisfies exact ID match, bounded span, and `R4_PASTORAL` register.
-/
theorem adjudicatedPastoralAnchors_verified :
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) =
      [1609, 1610, 1611, 1618, 1619, 1636, 1654, 1655, 1656, 1657, 1658, 1666] ∧
    adjudicatedPastoralAnchors.length = 12 ∧
    ∀ pa ∈ adjudicatedPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL := by
  refine ⟨rfl, rfl, ?_⟩
  intro pa _
  exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩

/-! ## Section 2: Locked Canonical Structures (Counterfeit-Satisfiable Model + Body + B44) -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
@provenance ccc_id=1606 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL
@provenance ccc_id=1613 span=0..354 register=R2_SACRAMENTAL
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1624 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1627 span=0..264 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1631 span=0..702 register=R2_SACRAMENTAL
@provenance ccc_id=1632 span=0..948 register=R2_SACRAMENTAL
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1642 span=0..1131 register=R2_SACRAMENTAL
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1647 span=0..295 register=R3_DEONTIC
@provenance ccc_id=1648 span=0..513 register=R3_DEONTIC
@provenance ccc_id=1649 span=0..566 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
@provenance ccc_id=1653 span=0..311 register=R3_DEONTIC
Unconstrained semantic model signature for `P2_13_Matrimony`.
Shared Kernel singletons (`trinity`, `creator`, `creature`, `humanNature`,
`privatio`, `ecclesial`, `eschatology`, `grace`, `freedom`,
`matrimonialCovenant`), `exemplar*Cfg`, `Person` predicates (decoupling
`isBaptized`, `hasBaptismalCharacter`, `hasSanctifyingGrace`, and
`inValidLivingBond`), and `Act` / `toKernelAct` / `faithfulMaritalConsentAct`
project directly from `Ω₀` by `= rfl`. All doctrinal laws reside exclusively
in `CanonicalMatrimonyBody` so counterfeit heresy witnesses are satisfiable.
-/
structure CanonicalMatrimonyModel where
  -- Direct `Ω₀`-compatible Kernel singletons and carriers
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  privatio : PrivatioBoni
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  grace : GraceGift
  freedom : HumanFreedom
  matrimonialCovenant : MatrimonialCovenant
  exemplarSacramentalCfg : SacramentalConfig
  exemplarNaturalCfg : SacramentalConfig
  exemplarInvalidNoConsentCfg : SacramentalConfig
  -- Decoupled `Ω₀`-compatible Person carrier and predicates
  Person : Type
  personIsBaptized : Person → Prop
  personHasBaptismalCharacter : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personInValidLivingBond : Person → Prop
  personOpenToFruitfulReception : Person → Prop
  disposedSpouseSample : Person
  undisposedSpouseSample : Person
  unbaptizedPartnerSample : Person
  -- `Ω₀`-compatible moral action carrier
  Act : Type
  toKernelAct : Act → MoralAct
  faithfulMaritalConsentAct : Act
  -- Cluster-specific unconstrained moral act slots
  divorceValidBondAct : MoralAct
  coercedConversionAct : MoralAct
  polygamyAct : MoralAct
  provisionalUnionAct : MoralAct
  remarriageWhileBoundAct : MoralAct
  remarriageInvincibleIgnoranceAct : MoralAct
  refusalOfFertilityAct : MoralAct
  physicalSeparationOnlyAct : MoralAct
  -- Unconstrained domain carrier (permits 1-element collapse mutants without Body)
  MarriageInstance : Type
  sampleLatinInstance : MarriageInstance
  sampleEasternInstance : MarriageInstance
  instanceTradition : MarriageInstance → MarriageTradition
  -- Creation order, Fall, Christological economy & vocation (`1602..1620`)
  /-- @provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY -/
  creationOrder : MatrimonialCreationOrder
  /-- @provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY -/
  underSin : MarriageUnderSin
  /-- @provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL -/
  marriageInTheLord : MarriageInTheLord
  /-- @provenance ccc_id=1614 span=0..382 register=R3_DEONTIC -/
  divorceNormLayer : DivorceNormLayer
  /-- @provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL -/
  vocationComplementarity : VocationComplementarity
  -- Liturgy, Latin vs. Eastern ministers, & epiclesis (`1621..1624`)
  /-- @provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL -/
  liturgicalCelebration : MarriageLiturgicalCelebration
  /-- @provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL -/
  latinMinisterNoBlessing : MarriageMinisterProfile
  easternMinisterNoBlessing : MarriageMinisterProfile
  easternMinisterDeaconOnly : MarriageMinisterProfile
  easternMinisterWithBlessing : MarriageMinisterProfile
  /-- @provenance ccc_id=1624 span=0..389 register=R2_SACRAMENTAL -/
  epiclesis : MatrimonialEpiclesis
  -- Consent essence, tribunal nullity, canonical form, preparation (`1625..1632`)
  /-- @provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL -/
  validConsentSample : SpousalConsent
  missingConsentSample : SpousalConsent
  coercedConsentSample : SpousalConsent
  fearConsentSample : SpousalConsent
  substitutedConsentSample : SpousalConsent
  sameSexConsentSample : SpousalConsent
  /-- @provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL -/
  tribunalProcess : TribunalNullityProcess
  tribunalUnifiedOutcome : UnifiedTribunalDetermination
  civilDivorceStandingOutcome : UnifiedTribunalDetermination
  /-- @provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL -/
  ecclesiasticalForm : EcclesiasticalForm
  /-- @provenance ccc_id=1632 span=0..948 register=R2_SACRAMENTAL -/
  marriagePreparation : MarriagePreparation
  -- Cross-confessional unions & disparity of cult (`1633..1637`)
  /-- @provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL -/
  mixedNoPermissionCase : CrossConfessionalCase
  mixedWithPermissionCase : CrossConfessionalCase
  disparityNoDispensationCase : CrossConfessionalCase
  disparityWithDispensationCase : CrossConfessionalCase
  disparityKernelCovenant : MatrimonialCovenant
  /-- @provenance ccc_id=1634 span=0..843 register=R3_DEONTIC -/
  crossConfessionalTension : CrossConfessionalTensionAssessment
  -- Bond effects, non-character, & proper grace (`1638..1642`)
  /-- @provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL -/
  bondEffect : MatrimonialBondEffect
  /-- @provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL -/
  graceEffect : MatrimonialGraceEffect
  bondFruitfulWhenInGrace : Person → Person → Prop
  -- Conjugal love, separation, irregular status, & fecundity (`1643..1653`)
  /-- @provenance ccc_id=1643 span=0..660 register=R3_DEONTIC -/
  conjugalLove : ConjugalLoveSpecification
  /-- @provenance ccc_id=1649 span=0..566 register=R3_DEONTIC -/
  physicalSeparation : PhysicalSeparationCase
  /-- @provenance ccc_id=1650 span=0..918 register=R3_DEONTIC -/
  divorcedRemarried : DivorcedRemarriedStatus
  /-- @provenance ccc_id=1651 span=0..670 register=R3_DEONTIC -/
  irregularSituation : MaritalIrregularSituation
  /-- @provenance ccc_id=1652 span=0..850 register=R3_DEONTIC -/
  fecundityDuty : FecundityAndEducationDuty
  /-- @provenance ccc_id=1653 span=0..311 register=R3_DEONTIC -/
  moralNorms : ConjugalMoralNorms
  -- Toggleable summary properties for mutant refutation
  nonCharacterFlag : Bool
  repeatableAfterDeathFlag : Bool
  churchCanDissolveFlag : Bool

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
@provenance ccc_id=1606 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL
@provenance ccc_id=1613 span=0..354 register=R2_SACRAMENTAL
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1624 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1627 span=0..264 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1631 span=0..702 register=R2_SACRAMENTAL
@provenance ccc_id=1632 span=0..948 register=R2_SACRAMENTAL
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1642 span=0..1131 register=R2_SACRAMENTAL
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1647 span=0..295 register=R3_DEONTIC
@provenance ccc_id=1648 span=0..513 register=R3_DEONTIC
@provenance ccc_id=1649 span=0..566 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
@provenance ccc_id=1653 span=0..311 register=R3_DEONTIC
Doctrinal body constraints for `CCC 1601..1658`. Deliberately excludes all
eight *In Brief* `B44` bridge conclusions (`IP-1900..IP-1907`).
-/
structure CanonicalMatrimonyBody (M : CanonicalMatrimonyModel) : Prop where
  -- Kernel & `Ω₀` coherence
  covenantMatchesExemplar : M.matrimonialCovenant.baseConfig = M.exemplarSacramentalCfg
  sacramentalCfgValid : M.exemplarSacramentalCfg.isValid = true
  naturalCfgValid : M.exemplarNaturalCfg.isValid = true
  noConsentCfgInvalid : M.exemplarInvalidNoConsentCfg.isValid = false
  covenantIndissoluble : M.matrimonialCovenant.isAbsolutelyIndissoluble = true
  humanNatureMatchesCreature : M.humanNature.creatureProfile = M.creature
  privatioIsDueGood : M.privatio.evilOrigin = .privationOfDueGood
  godNotAuthorOfEvil : M.privatio.godIsAuthorOfMoralEvil = false
  ecclesialFullnessHolds : M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch
  newHeavensHolds : M.eschatology.newHeavensAndNewEarth = true
  graceIsSanctifying : M.grace.sanctifyingGrace = true
  freedomAuthentic : M.freedom.isAuthenticExercise = true
  -- Distinct marriage instances across traditions (`1623`)
  distinctTraditionInstances : M.sampleLatinInstance ≠ M.sampleEasternInstance
  latinInstanceTrad : M.instanceTradition M.sampleLatinInstance = .latinRite
  easternInstanceTrad : M.instanceTradition M.sampleEasternInstance = .easternChurches
  -- Creation order & Fall diagnosis (`1602..1608`)
  creationOrderCanonical : M.creationOrder.isCanonical = true
  underSinOrthodox : M.underSin.isOrthodoxDiagnosis = true
  -- Marriage in the Lord, Mosaic concession layer, & vocation (`1612..1617, 1620`)
  marriageInTheLordCanonical : M.marriageInTheLord.isCanonical = true
  divorceNormIsRestoration : M.divorceNormLayer = .christDefinitiveRestoration
  vocationBalanced : M.vocationComplementarity.isBalanced = true
  -- Liturgical celebration, Latin vs. Eastern minister rule, & epiclesis (`1621..1624`)
  liturgicalCelebrationExemplary : M.liturgicalCelebration.isExemplary = true
  liturgicalTradLatin : M.liturgicalCelebration.tradition = .latinRite
  liturgicalBothCatholic : M.liturgicalCelebration.bothPartiesCatholic = true
  latinProfileTrad : M.latinMinisterNoBlessing.tradition = .latinRite
  latinProfileNoBlessing : M.latinMinisterNoBlessing.priestlyBlessingConferred = false
  latinProfileValid : M.latinMinisterNoBlessing.isValidMinisterialConferral = true
  easternNoBlessTrad : M.easternMinisterNoBlessing.tradition = .easternChurches
  easternNoBlessFlag : M.easternMinisterNoBlessing.priestlyBlessingConferred = false
  easternNoBlessInvalid : M.easternMinisterNoBlessing.isValidMinisterialConferral = false
  easternDeaconTrad : M.easternMinisterDeaconOnly.tradition = .easternChurches
  easternDeaconFlag : M.easternMinisterDeaconOnly.assistingClericIsPriestOrBishop = false
  easternDeaconInvalid : M.easternMinisterDeaconOnly.isValidMinisterialConferral = false
  easternBlessTrad : M.easternMinisterWithBlessing.tradition = .easternChurches
  easternBlessValid : M.easternMinisterWithBlessing.isValidMinisterialConferral = true
  epiclesisCanonical : M.epiclesis.isCanonical = true
  -- Consent essence, tribunal nullity, canonical form, preparation (`1625..1632`)
  validConsentOk : M.validConsentSample.isValid = true
  missingConsentFlag : M.missingConsentSample.consentExchanged = false
  missingConsentInvalid : M.missingConsentSample.isValid = false
  coercedConsentFlag : M.coercedConsentSample.freedomA.coercedOrCompelled = true
  coercedConsentInvalid : M.coercedConsentSample.isValid = false
  fearConsentFlag : M.fearConsentSample.graveExternalFearAbsent = false
  fearConsentInvalid : M.fearConsentSample.isValid = false
  substitutedConsentFlag : M.substitutedConsentSample.substitutedByExternalPower = true
  substitutedConsentInvalid : M.substitutedConsentSample.isValid = false
  sameSexNotComplement :
    FormalCCC.BlindA.Pillar2.Matrimony.isManWomanPair
      M.sameSexConsentSample.partyA M.sameSexConsentSample.partyB = false
  sameSexConsentInvalid : M.sameSexConsentSample.isValid = false
  tribunalCanonical : M.tribunalProcess.isCanonical = true
  tribunalOutcomeNullity : M.tribunalUnifiedOutcome = .nullityDeclaredNeverExisted
  civilDivorceOutcomeStanding :
    M.civilDivorceStandingOutcome = .civillyDivorcedBondStillStanding
  ecclesiasticalFormComplete : M.ecclesiasticalForm.isComplete = true
  marriagePreparationAdequate : M.marriagePreparation.isAdequate = true
  -- Mixed marriages & disparity of cult (`1633..1637`)
  mixedNoPermKind : M.mixedNoPermissionCase.unionKind = .mixedMarriage
  mixedNoPermFlag : M.mixedNoPermissionCase.expressPermissionGranted = false
  mixedNoPermValid : M.mixedNoPermissionCase.isValid = true
  mixedNoPermIllicit : M.mixedNoPermissionCase.isLicit = false
  mixedWithPermKind : M.mixedWithPermissionCase.unionKind = .mixedMarriage
  mixedWithPermLicit : M.mixedWithPermissionCase.isLicit = true
  disparityNoDispKind : M.disparityNoDispensationCase.unionKind = .disparityOfCult
  disparityNoDispFlag : M.disparityNoDispensationCase.expressDispensationGranted = false
  disparityNoDispInvalid : M.disparityNoDispensationCase.isValid = false
  disparityWithDispKind : M.disparityWithDispensationCase.unionKind = .disparityOfCult
  disparityWithDispValid : M.disparityWithDispensationCase.isValid = true
  disparityNotBaptized : M.disparityKernelCovenant.bothSpousesBaptized = false
  disparityNotSacramental : M.disparityKernelCovenant.isSacramentalMarriage = false
  tensionBalanced : M.crossConfessionalTension.isBalanced = true
  -- Bond effects, non-character, & grace (`1638..1642`)
  bondEffectCanonical : M.bondEffect.isCanonical = true
  nonCharacterMatchesKernel : M.nonCharacterFlag = SacramentKind.matrimony.hasCharacter
  repeatableMatchesKernel : M.repeatableAfterDeathFlag = SacramentKind.matrimony.isRepeatable
  churchCannotDissolve : M.churchCanDissolveFlag = false
  graceEffectFruitful : M.graceEffect.isFruitful = true
  -- Decoupled person-state checks (`hasSanctifyingGrace` ≠ `isBaptized`)
  disposedSpouseSpec :
    M.personIsBaptized M.disposedSpouseSample ∧
    M.personHasBaptismalCharacter M.disposedSpouseSample ∧
    M.personHasSanctifyingGrace M.disposedSpouseSample ∧
    M.personInValidLivingBond M.disposedSpouseSample ∧
    M.personOpenToFruitfulReception M.disposedSpouseSample
  undisposedSpouseSpec :
    M.personIsBaptized M.undisposedSpouseSample ∧
    M.personHasBaptismalCharacter M.undisposedSpouseSample ∧
    ¬ M.personHasSanctifyingGrace M.undisposedSpouseSample
  unbaptizedPartnerSpec :
    ¬ M.personIsBaptized M.unbaptizedPartnerSample ∧
    ¬ M.personHasBaptismalCharacter M.unbaptizedPartnerSample
  openRequiresSanctifyingGrace :
    ∀ p : M.Person, M.personOpenToFruitfulReception p → M.personHasSanctifyingGrace p
  fruitfulReadsGraceOnly :
    ∀ a b : M.Person, M.bondFruitfulWhenInGrace a b →
      M.personHasSanctifyingGrace a ∧ M.personHasSanctifyingGrace b
  -- Moral acts via `Kernel.Deontic` (`1614, 1637, 1645..1652`)
  faithfulActGood : (M.toKernelAct M.faithfulMaritalConsentAct).evaluateObjective = .morallyGood
  divorceActEvil : M.divorceValidBondAct.evaluateObjective = .morallyEvil
  coercedConversionActEvil : M.coercedConversionAct.evaluateObjective = .morallyEvil
  polygamyActEvil : M.polygamyAct.evaluateObjective = .morallyEvil
  provisionalUnionActEvil : M.provisionalUnionAct.evaluateObjective = .morallyEvil
  remarriageActEvil : M.remarriageWhileBoundAct.evaluateObjective = .morallyEvil
  remarriageIgnoranceSplit :
    M.remarriageInvincibleIgnoranceAct.evaluateObjective = .morallyEvil ∧
    M.remarriageInvincibleIgnoranceAct.evaluateSubjectiveCulpability = .nonImputable
  refusalOfFertilityActEvil : M.refusalOfFertilityAct.evaluateObjective = .morallyEvil
  physicalSeparationActGood : M.physicalSeparationOnlyAct.evaluateObjective = .morallyGood
  -- Conjugal love, separation, irregular situation, fecundity (`1643..1653`)
  conjugalLoveAuthentic : M.conjugalLove.isAuthentic = true
  physicalSeparationCanonical : M.physicalSeparation.isCanonical = true
  divorcedRemarriedCanonical : M.divorcedRemarried.isCanonical = true
  divorcedRemarriedDecoupled :
    M.divorcedRemarried.spouse.isBaptized = true ∧
    M.divorcedRemarried.spouse.hasBaptismalCharacter = true ∧
    M.divorcedRemarried.spouse.hasSanctifyingGrace = false ∧
    M.divorcedRemarried.spouse.inValidLivingBond = true
  irregularSynced :
    M.irregularSituation.firstMarriageValid = true ∧
    M.irregularSituation.contractedCivilRemarriage = true ∧
    M.irregularSituation.repentedAndCommittedToContinence = false ∧
    M.irregularSituation.separatedFromChurch = false ∧
    M.irregularSituation.encouragedToEducateChildrenInFaith = true
  fecundityDutyCanonical : M.fecundityDuty.isCanonical = true
  moralNormsUpheld : M.moralNorms.allUpheld = true

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
@provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Target *In Brief* `B44` (`CCC 1659..1666`) summary propositions. All eight
bridge targets isolated in `IP-1900..IP-1907` remain external to `Body`.
-/
structure MatrimonyInBriefPredicates (M : CanonicalMatrimonyModel) where
  /-- @provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL -/
  inBrief1659_paulineMysterySummary : Prop
  /-- @provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL -/
  inBrief1660_raisedCovenantDefinition : Prop
  /-- @provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL -/
  inBrief1661_sanctifiesTowardEternalLife : Prop
  /-- @provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL -/
  inBrief1662_irrevocableSelfGiftFormula : Prop
  /-- @provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL -/
  inBrief1663_publicAssemblyFormula : Prop
  /-- @provenance ccc_id=1664 span=0..274 register=R3_DEONTIC -/
  inBrief1664_triadExcludesCounterActs : Prop
  /-- @provenance ccc_id=1665 span=0..291 register=R3_DEONTIC -/
  inBrief1665_childFaithEducationDuty : Prop
  /-- @provenance ccc_id=1666 span=0..249 register=R4_PASTORAL -/
  inBrief1666_domesticChurchDefinition : Prop

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Explicit bundle of all eight non-redundant implicit bridge premises
(`IP-1900..IP-1907`) linking `CCC 1601..1658` to `inBriefBlock_44` (`1659..1666`).
-/
structure MatrimonyBridges
    (M : CanonicalMatrimonyModel)
    (IB : MatrimonyInBriefPredicates M) : Prop where
  ip1900 : IP1900_PaulineMysterySummaryBridge
    (M.marriageInTheLord.signifiesChristAndChurchUnion = true)
    IB.inBrief1659_paulineMysterySummary
  ip1901 : IP1901_CreatorCovenantElevatedBridge
    (M.creationOrder.authoredByCreator = true)
    (M.matrimonialCovenant.bothSpousesBaptized = true)
    (M.matrimonialCovenant.orderedToGoodOfSpouses = true)
    (M.fecundityDuty.orderedToProcreation = true)
    IB.inBrief1660_raisedCovenantDefinition
  ip1902 : IP1902_SpousalGraceSanctificationBridge
    (M.marriageInTheLord.signifiesChristAndChurchUnion = true)
    (M.graceEffect.perfectsConjugalLove = true)
    (M.graceEffect.strengthensIndissolubleUnity = true)
    IB.inBrief1661_sanctifiesTowardEternalLife
  ip1903 : IP1903_DefinitiveConsentSummaryBridge
    (M.matrimonialCovenant.freeInformedConsent = true)
    (M.validConsentSample.graveExternalFearAbsent = true)
    (M.validConsentSample.mutualSelfGift = true)
    IB.inBrief1662_irrevocableSelfGiftFormula
  ip1904 : IP1904_PublicEcclesialFormBridge
    (M.ecclesiasticalForm.ministerReceivesInChurchName = true)
    (M.ecclesiasticalForm.witnessesPresent = true)
    (M.ecclesiasticalForm.celebratedInPublicLiturgy = true)
    IB.inBrief1663_publicAssemblyFormula
  ip1905 : IP1905_EssentialTriadSynthesisBridge
    (M.matrimonialCovenant.unityMonogamous = true)
    (M.matrimonialCovenant.isAbsolutelyIndissoluble = true)
    (M.conjugalLove.opennessToFertility = true)
    IB.inBrief1664_triadExcludesCounterActs
  ip1906 : IP1906_RemarriedEcclesialDutyBridge
    (M.irregularSituation.contravenesDivineLaw = true)
    (M.divorcedRemarried.mayReceiveEucharisticCommunion = false)
    (M.divorcedRemarried.separatedFromChurch = false)
    IB.inBrief1665_childFaithEducationDuty
  ip1907 : IP1907_DomesticChurchSummaryBridge
    adjPastoralAnchor_1655
    adjPastoralAnchor_1656
    adjPastoralAnchor_1657
    (adjDomesticChurchProfile.exercisesBaptismalPriesthood = true)
    IB.inBrief1666_domesticChurchDefinition

/-! ## Section 3: Key Non-Collapse & Doctrinal Separation Theorems -/

/--
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
Relational disorder originates from primal sin, never from created nature;
the original order persists and requires divine grace.
-/
theorem adjudicated_fall_disorder_not_nature
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.underSin.disorderOrigin ≠ .createdNatureItself ∧
    M.underSin.creationOrderPersistsThoughWounded = true ∧
    M.underSin.graceRefusedByGod = false ∧
    M.underSin.graceRequiredForOriginalUnion = true :=
  FormalCCC.BlindA.Pillar2.Matrimony.fall_disorder_from_sin_not_nature body.underSinOrthodox

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Latin and Eastern traditions remain strictly separated in ministerial validity:
omitting the priestly blessing or using a deacon invalidates Eastern matrimony,
while Latin spouses validly confer the sacrament without that blessing.
-/
theorem adjudicated_latin_eastern_minister_separation
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.sampleLatinInstance ≠ M.sampleEasternInstance ∧
    M.latinMinisterNoBlessing.isValidMinisterialConferral = true ∧
    M.easternMinisterNoBlessing.isValidMinisterialConferral = false ∧
    M.easternMinisterDeaconOnly.isValidMinisterialConferral = false ∧
    M.easternMinisterWithBlessing.isValidMinisterialConferral = true :=
  ⟨body.distinctTraditionInstances, body.latinProfileValid,
   body.easternNoBlessInvalid, body.easternDeaconInvalid, body.easternBlessValid⟩

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Uncoerced consent between man and woman is strictly essential: lacking consent,
coercion, grave fear, substitution, or lacking sexual complementarity invalidates.
-/
theorem adjudicated_consent_essence_and_defects
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.validConsentSample.isValid = true ∧
    M.missingConsentSample.isValid = false ∧
    M.coercedConsentSample.isValid = false ∧
    M.fearConsentSample.isValid = false ∧
    M.substitutedConsentSample.isValid = false ∧
    M.sameSexConsentSample.isValid = false ∧
    M.exemplarInvalidNoConsentCfg.isValid = false :=
  ⟨body.validConsentOk, body.missingConsentInvalid, body.coercedConsentInvalid,
   body.fearConsentInvalid, body.substitutedConsentInvalid, body.sameSexConsentInvalid,
   body.noConsentCfgInvalid⟩

/--
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
Declared nullity asserts no valid union existed, strictly distinct from both a
standing bond after civil divorce and the rejected claim of dissolving a valid bond.
-/
theorem adjudicated_tribunal_nullity_vs_divorce
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.tribunalProcess.determination = .marriageNeverExisted ∧
    M.tribunalUnifiedOutcome = .nullityDeclaredNeverExisted ∧
    M.civilDivorceStandingOutcome = .civillyDivorcedBondStillStanding ∧
    M.tribunalUnifiedOutcome ≠ .validMarriageDissolved ∧
    M.civilDivorceStandingOutcome ≠ .nullityDeclaredNeverExisted := by
  have htn := FormalCCC.BlindA.Pillar2.Matrimony.nullity_never_dissolves_valid_marriage
    body.tribunalCanonical
  refine ⟨htn.1, body.tribunalOutcomeNullity, body.civilDivorceOutcomeStanding, ?_, ?_⟩
  · rw [body.tribunalOutcomeNullity]; intro h; cases h
  · rw [body.civilDivorceOutcomeStanding]; intro h; cases h

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Mixed marriage permission governs liceity, whereas disparity of cult dispensation
governs validity; disparity of cult remains non-sacramental.
-/
theorem adjudicated_mixed_vs_disparity_separation
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.mixedNoPermissionCase.isValid = true ∧
    M.mixedNoPermissionCase.isLicit = false ∧
    M.mixedWithPermissionCase.isLicit = true ∧
    M.disparityNoDispensationCase.isValid = false ∧
    M.disparityWithDispensationCase.isValid = true ∧
    M.disparityKernelCovenant.isSacramentalMarriage = false :=
  ⟨body.mixedNoPermValid, body.mixedNoPermIllicit, body.mixedWithPermLicit,
   body.disparityNoDispInvalid, body.disparityWithDispValid, body.disparityNotSacramental⟩

/--
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Core anti-collapse theorem: Matrimony imprints NO indelible character (and is
repeatable after widowhood), yet a ratified and consummated sacramental bond
cannot be dissolved by any human or ecclesial power.
-/
theorem adjudicated_non_character_yet_indissoluble_bond
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    SacramentKind.matrimony.hasCharacter = false ∧
    SacramentKind.matrimony.isRepeatable = true ∧
    M.nonCharacterFlag = false ∧
    M.repeatableAfterDeathFlag = true ∧
    M.churchCanDissolveFlag = false ∧
    M.bondEffect.imprintsSacramentalCharacter = false ∧
    M.bondEffect.repeatableAfterDeathOfSpouse = true ∧
    M.bondEffect.churchCanDissolveRatifiedConsummated = false ∧
    M.bondEffect.covenant.ratified = true ∧
    M.bondEffect.covenant.consummated = true := by
  have hb := FormalCCC.BlindA.Pillar2.Matrimony.matrimony_no_character_yet_enduring_bond
    body.bondEffectCanonical
  exact ⟨hb.1, hb.2.1,
    body.nonCharacterMatchesKernel.trans rfl,
    body.repeatableMatchesKernel.trans rfl,
    body.churchCannotDissolve,
    hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
Grace and baptismal status stay decoupled: a baptized person lacking sanctifying
grace is barred from fruitful reception, and an unrepentant civilly remarried
Catholic remains inside the Church yet cannot receive Eucharistic communion.
-/
theorem adjudicated_grace_decoupled_and_irregular_status
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    M.disposedSpouseSample ≠ M.undisposedSpouseSample ∧
    M.personIsBaptized M.undisposedSpouseSample ∧
    ¬ M.personHasSanctifyingGrace M.undisposedSpouseSample ∧
    ¬ M.personOpenToFruitfulReception M.undisposedSpouseSample ∧
    M.divorcedRemarried.separatedFromChurch = false ∧
    M.divorcedRemarried.mayReceiveEucharisticCommunion = false ∧
    M.irregularSituation.contravenesDivineLaw = true ∧
    M.irregularSituation.mayReceiveEucharist = false ∧
    M.irregularSituation.mayReceiveAbsolution = false := by
  have hne : M.disposedSpouseSample ≠ M.undisposedSpouseSample := by
    intro heq
    have hg := body.disposedSpouseSpec.2.2.1
    rw [heq] at hg
    exact body.undisposedSpouseSpec.2.2 hg
  have hnopen : ¬ M.personOpenToFruitfulReception M.undisposedSpouseSample := by
    intro ho
    exact body.undisposedSpouseSpec.2.2 (body.openRequiresSanctifyingGrace _ ho)
  have hdr := FormalCCC.BlindA.Pillar2.Matrimony.divorced_remarried_not_separated_yet_barred_communion
    body.divorcedRemarriedCanonical
  have hir := FormalCCC.BlindB.Pillar2.Matrimony.divorced_remarried_status_consequences
    M.irregularSituation
    body.irregularSynced.1 body.irregularSynced.2.1
    body.irregularSynced.2.2.1 body.irregularSynced.2.2.2.1
  exact ⟨hne, body.undisposedSpouseSpec.1, body.undisposedSpouseSpec.2.2,
    hnopen, hdr.1, hdr.2.1, hir.1, hir.2.1, hir.2.2.1⟩

/--
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1649 span=0..566 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
All `R3_DEONTIC` moral-act evaluations agree with `Kernel.Deontic`, separating
intrinsically disordered acts from faithful self-gift and protective separation.
-/
theorem adjudicated_deontic_evaluations_complete
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    (M.toKernelAct M.faithfulMaritalConsentAct).evaluateObjective = .morallyGood ∧
    M.physicalSeparationOnlyAct.evaluateObjective = .morallyGood ∧
    M.divorceValidBondAct.evaluateObjective = .morallyEvil ∧
    M.coercedConversionAct.evaluateObjective = .morallyEvil ∧
    M.polygamyAct.evaluateObjective = .morallyEvil ∧
    M.provisionalUnionAct.evaluateObjective = .morallyEvil ∧
    M.remarriageWhileBoundAct.evaluateObjective = .morallyEvil ∧
    M.remarriageInvincibleIgnoranceAct.evaluateObjective = .morallyEvil ∧
    M.remarriageInvincibleIgnoranceAct.evaluateSubjectiveCulpability = .nonImputable ∧
    M.refusalOfFertilityAct.evaluateObjective = .morallyEvil :=
  ⟨body.faithfulActGood, body.physicalSeparationActGood, body.divorceActEvil,
   body.coercedConversionActEvil, body.polygamyActEvil, body.provisionalUnionActEvil,
   body.remarriageActEvil, body.remarriageIgnoranceSplit.1,
   body.remarriageIgnoranceSplit.2, body.refusalOfFertilityActEvil⟩

/-! ## Section 4: *In Brief* `B44` (`CCC 1659..1666`) Entailment Theorems -/

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1659`, consuming `IP-1900`.
-/
theorem body_entails_inBrief1659
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.marriageInTheLord.signifiesChristAndChurchUnion = true ∧
    IB.inBrief1659_paulineMysterySummary := by
  have hsig := (FormalCCC.BlindA.Pillar2.Matrimony.marriageInTheLord_requires_baptized_spouses
    body.marriageInTheLordCanonical).2.1
  exact ⟨hsig, bridges.ip1900.typologyCondensesToEph5Formula hsig⟩

/--
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
Body-to-*In Brief* entailment for `CCC 1660`, consuming `IP-1901`.
-/
theorem body_entails_inBrief1660
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.creationOrder.authoredByCreator = true ∧
    M.matrimonialCovenant.bothSpousesBaptized = true ∧
    M.matrimonialCovenant.isValidMarriage = true ∧
    IB.inBrief1660_raisedCovenantDefinition := by
  have hcr := (FormalCCC.BlindA.Pillar2.Matrimony.creation_order_not_reducible_to_convention
    body.creationOrderCanonical).1
  have hind := body.covenantIndissoluble
  simp only [MatrimonialCovenant.isAbsolutelyIndissoluble,
    MatrimonialCovenant.isSacramentalMarriage, MatrimonialCovenant.isValidMarriage,
    Bool.and_eq_true] at hind
  have hval : M.matrimonialCovenant.isValidMarriage = true := by
    simp only [MatrimonialCovenant.isValidMarriage, Bool.and_eq_true]
    exact hind.1.1.1
  have hbap : M.matrimonialCovenant.bothSpousesBaptized = true := hind.1.1.2
  have hgood : M.matrimonialCovenant.orderedToGoodOfSpouses = true := hind.1.1.1.2
  have hpro : M.fecundityDuty.orderedToProcreation = true := by
    have hf := body.fecundityDutyCanonical
    simp only [FormalCCC.BlindA.Pillar2.Matrimony.FecundityAndEducationDuty.isCanonical,
      Bool.and_eq_true] at hf
    exact hf.1.1.1.1
  exact ⟨hcr, hbap, hval,
    bridges.ip1901.creationAndBaptismYieldCanonicalDefinition hcr hbap hgood hpro⟩

/--
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1642 span=0..1131 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1661`, consuming `IP-1902`.
-/
theorem body_entails_inBrief1661
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.graceEffect.perfectsConjugalLove = true ∧
    M.graceEffect.strengthensIndissolubleUnity = true ∧
    IB.inBrief1661_sanctifiesTowardEternalLife := by
  have hsig := (FormalCCC.BlindA.Pillar2.Matrimony.marriageInTheLord_requires_baptized_spouses
    body.marriageInTheLordCanonical).2.1
  have hg := body.graceEffectFruitful
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialGraceEffect.isFruitful,
    Bool.and_eq_true] at hg
  exact ⟨hg.1.1.1.2, hg.1.1.2,
    bridges.ip1902.graceAndSignYieldEternalSanctification hsig hg.1.1.1.2 hg.1.1.2⟩

/--
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1662`, consuming `IP-1903`.
-/
theorem body_entails_inBrief1662
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.matrimonialCovenant.freeInformedConsent = true ∧
    M.validConsentSample.graveExternalFearAbsent = true ∧
    IB.inBrief1662_irrevocableSelfGiftFormula := by
  have hind := body.covenantIndissoluble
  simp only [MatrimonialCovenant.isAbsolutelyIndissoluble,
    MatrimonialCovenant.isSacramentalMarriage, MatrimonialCovenant.isValidMarriage,
    Bool.and_eq_true] at hind
  have hcons := hind.1.1.1.1.1.1.1.2
  have hsc := body.validConsentOk
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.SpousalConsent.isValid,
    Bool.and_eq_true] at hsc
  exact ⟨hcons, hsc.1.2,
    bridges.ip1903.consentAndTotalityYieldIrrevocableFormula hcons hsc.1.2 hsc.1.1.1.1.2⟩

/--
@provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1631 span=0..702 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1663`, consuming `IP-1904`.
-/
theorem body_entails_inBrief1663
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.ecclesiasticalForm.witnessesPresent = true ∧
    M.ecclesiasticalForm.celebratedInPublicLiturgy = true ∧
    IB.inBrief1663_publicAssemblyFormula := by
  have hef := body.ecclesiasticalFormComplete
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.EcclesiasticalForm.isComplete,
    Bool.and_eq_true] at hef
  exact ⟨hef.1.1.1.1.2, hef.1.1.1.2,
    bridges.ip1904.liturgicalNormsYieldPublicSummary hef.1.1.1.1.1.1 hef.1.1.1.1.2 hef.1.1.1.2⟩

/--
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
Body-to-*In Brief* entailment for `CCC 1664`, consuming `IP-1905`.
-/
theorem body_entails_inBrief1664
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.matrimonialCovenant.unityMonogamous = true ∧
    M.matrimonialCovenant.isAbsolutelyIndissoluble = true ∧
    M.polygamyAct.evaluateObjective = .morallyEvil ∧
    M.refusalOfFertilityAct.evaluateObjective = .morallyEvil ∧
    IB.inBrief1664_triadExcludesCounterActs := by
  have huni := (ratified_consummated_marriage_indissoluble body.covenantIndissoluble).2.1
  have hcl := body.conjugalLoveAuthentic
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.ConjugalLoveSpecification.isAuthentic,
    Bool.and_eq_true] at hcl
  exact ⟨huni, body.covenantIndissoluble, body.polygamyActEvil, body.refusalOfFertilityActEvil,
    bridges.ip1905.threePropertiesFormExcludingTriad huni body.covenantIndissoluble hcl.1.2⟩

/--
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
Body-to-*In Brief* entailment for `CCC 1665`, consuming `IP-1906`.
-/
theorem body_entails_inBrief1665
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    M.irregularSituation.contravenesDivineLaw = true ∧
    M.divorcedRemarried.mayReceiveEucharisticCommunion = false ∧
    M.divorcedRemarried.separatedFromChurch = false ∧
    IB.inBrief1665_childFaithEducationDuty := by
  have hir := FormalCCC.BlindB.Pillar2.Matrimony.divorced_remarried_status_consequences
    M.irregularSituation
    body.irregularSynced.1 body.irregularSynced.2.1
    body.irregularSynced.2.2.1 body.irregularSynced.2.2.2.1
  have hdr := FormalCCC.BlindA.Pillar2.Matrimony.divorced_remarried_not_separated_yet_barred_communion
    body.divorcedRemarriedCanonical
  exact ⟨hir.1, hdr.2.1, hdr.1,
    bridges.ip1906.irregularStatusRetainsParentalFaithDuty hir.1 hdr.2.1 hdr.1⟩

/--
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
@provenance ccc_id=1655 span=0..461 register=R4_PASTORAL
@provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
@provenance ccc_id=1657 span=0..543 register=R4_PASTORAL
Body-to-*In Brief* entailment for `CCC 1666`, consuming `IP-1907`.
-/
theorem body_entails_inBrief1666
    (M : CanonicalMatrimonyModel) (IB : MatrimonyInBriefPredicates M)
    (bridges : MatrimonyBridges M IB) :
    adjPastoralAnchor_1666.span.cccId = 1666 ∧
    adjDomesticChurchProfile.communityOfGraceAndPrayer = true ∧
    adjDomesticChurchProfile.schoolOfVirtuesAndCharity = true ∧
    IB.inBrief1666_domesticChurchDefinition :=
  ⟨rfl, rfl, rfl,
   bridges.ip1907.promotePastoralHomeToDomesticChurchSummary rfl rfl rfl rfl⟩

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Combined entailment theorem covering the entire `inBriefBlock_44` (`B44`: `CCC 1659..1666`).
-/
theorem body_entails_matrimony_inBrief
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M)
    (IB : MatrimonyInBriefPredicates M) (bridges : MatrimonyBridges M IB) :
    IB.inBrief1659_paulineMysterySummary ∧
    IB.inBrief1660_raisedCovenantDefinition ∧
    IB.inBrief1661_sanctifiesTowardEternalLife ∧
    IB.inBrief1662_irrevocableSelfGiftFormula ∧
    IB.inBrief1663_publicAssemblyFormula ∧
    IB.inBrief1664_triadExcludesCounterActs ∧
    IB.inBrief1665_childFaithEducationDuty ∧
    IB.inBrief1666_domesticChurchDefinition :=
  ⟨(body_entails_inBrief1659 M body IB bridges).2,
   (body_entails_inBrief1660 M body IB bridges).2.2.2,
   (body_entails_inBrief1661 M body IB bridges).2.2,
   (body_entails_inBrief1662 M body IB bridges).2.2,
   (body_entails_inBrief1663 M body IB bridges).2.2,
   (body_entails_inBrief1664 M body IB bridges).2.2.2.2,
   (body_entails_inBrief1665 M body IB bridges).2.2.2,
   (body_entails_inBrief1666 M IB bridges).2.2.2⟩

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/-- @provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL -/
def traditionAtoB : MarriageTradition → BlindBTradition
  | .latinRite => .latinRite
  | .easternChurches => .easternRite

/-- @provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL -/
def traditionBtoA : BlindBTradition → MarriageTradition
  | .latinRite => .latinRite
  | .easternRite => .easternChurches

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Exact bijection between `BlindA.MarriageTradition` and `BlindB.MarriageRiteTradition`.
-/
theorem canonical_blindA_blindB_traditions_equiv
    (ta : MarriageTradition) (tb : BlindBTradition) :
    traditionBtoA (traditionAtoB ta) = ta ∧
    traditionAtoB (traditionBtoA tb) = tb := by
  constructor
  · cases ta <;> rfl
  · cases tb <;> rfl

/-- @provenance ccc_id=1633 span=0..325 register=R3_DEONTIC -/
def unionKindAtoB : ConfessionalUnionKind → BlindBUnionKind
  | .bothCatholic => .twoCatholics
  | .mixedMarriage => .mixedBaptizedNonCatholic
  | .disparityOfCult => .disparityOfCult
  | .bothUnbaptized => .naturalNonCatholic

/-- @provenance ccc_id=1633 span=0..325 register=R3_DEONTIC -/
def unionKindBtoA : BlindBUnionKind → ConfessionalUnionKind
  | .twoCatholics => .bothCatholic
  | .mixedBaptizedNonCatholic => .mixedMarriage
  | .disparityOfCult => .disparityOfCult
  | .naturalNonCatholic => .bothUnbaptized

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
Exact bijection between `BlindA.ConfessionalUnionKind` and `BlindB.UnionConfessionalKind`.
-/
theorem canonical_blindA_blindB_union_kinds_equiv
    (ua : ConfessionalUnionKind) (ub : BlindBUnionKind) :
    unionKindBtoA (unionKindAtoB ua) = ua ∧
    unionKindAtoB (unionKindBtoA ub) = ub := by
  constructor
  · cases ua <;> rfl
  · cases ub <;> rfl

/-- @provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY -/
def disorderOriginAtoB : RelationalDisorderOrigin → BlindBDisorderSource
  | .createdNatureItself => .createdNatureItself
  | .primalSinRupture => .ancestralAndPersonalSin

/-- @provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY -/
def disorderOriginBtoA : BlindBDisorderSource → RelationalDisorderOrigin
  | .createdNatureItself => .createdNatureItself
  | .ancestralAndPersonalSin => .primalSinRupture

/--
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
Exact bijection between `BlindA.RelationalDisorderOrigin` and `BlindB.DisorderSource`.
-/
theorem canonical_blindA_blindB_disorder_origin_equiv
    (da : RelationalDisorderOrigin) (db : BlindBDisorderSource) :
    disorderOriginBtoA (disorderOriginAtoB da) = da ∧
    disorderOriginAtoB (disorderOriginBtoA db) = db := by
  constructor
  · cases da <;> rfl
  · cases db <;> rfl

/-- @provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL -/
def spousalSexAtoB : SpousalSex → BlindBSpousalSex
  | .man => .man
  | .woman => .woman

/-- @provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL -/
def spousalSexBtoA : BlindBSpousalSex → SpousalSex
  | .man => .man
  | .woman => .woman

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
Exact bijection between `BlindA.SpousalSex` and `BlindB.SpousalSex`.
-/
theorem canonical_blindA_blindB_spousal_sex_equiv
    (sa : SpousalSex) (sb : BlindBSpousalSex) :
    spousalSexBtoA (spousalSexAtoB sa) = sa ∧
    spousalSexAtoB (spousalSexBtoA sb) = sb := by
  constructor
  · cases sa <;> rfl
  · cases sb <;> rfl

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Refinement theorem confirming `BlindA.MarriageMinisterProfile.isValidMinisterialConferral`
strictly strengthens `BlindB`'s minister check by requiring `expressedBeforeChurch` and
`assistingClericIsPriestOrBishop` in the Eastern Churches.
-/
theorem canonical_blindA_refines_blindB_minister_rule (mp : MarriageMinisterProfile)
    (h : mp.isValidMinisterialConferral = true) :
    mp.spousesMutuallyConferConsent = true ∧
    mp.expressedBeforeChurch = true ∧
    (mp.tradition = .easternChurches →
      mp.assistingClericIsPriestOrBishop = true ∧ mp.priestlyBlessingConferred = true) := by
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.MarriageMinisterProfile.isValidMinisterialConferral,
    Bool.and_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro heast
  have hr := h.2
  rw [heast] at hr
  simpa [Bool.and_eq_true] using hr

/--
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
Forward projection constructing a `BlindB.SpousalOntologyRecord` from any valid `(M, body)`.
-/
def canonical_to_blindB_ontology (M : CanonicalMatrimonyModel) : SpousalOntologyRecord :=
  { epoch := .christicRenewal
    scripturalArcSpansCreationToFeast := M.creationOrder.spansCreationToLambFeast
    creatorAuthoredInstitution := M.creationOrder.authoredByCreator
    notPurelyHumanConvention := !M.creationOrder.merelyHumanConvention
    universalCulturalRecognition := M.creationOrder.culturalVariationsExist
    humanCreatedForLoveAsImage := M.creationOrder.imageOfDivineFaithfulLove
    maleFemaleEqualComplementary := M.creationOrder.manAndWomanEqualDignity
    intendedFecundStewardship := M.creationOrder.blessedForFecundityAndStewardship
    oneFleshUnbreakableDesign := M.creationOrder.twoBecomeOneFlesh
    threatenedByDiscordAndDomination := M.underSin.discordThreatensUnion
    disorderSource := disorderOriginAtoB M.underSin.disorderOrigin
    creationOrderPersists := M.underSin.creationOrderPersistsThoughWounded
    condition := .healedThroughGrace
    divineGraceNeverRefused := !M.underSin.graceRefusedByGod
    graceNeededToAchieveFullUnion := M.underSin.graceRequiredForOriginalUnion }

/--
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Equivalence theorem confirming `Canonical`, `BlindA`, and `BlindB` agree on
spousal ontology coherence, non-character status, and absolute indissolubility.
-/
theorem canonical_blindA_blindB_core_equiv
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    (canonical_to_blindB_ontology M).isDoctrinallyCoherent = true ∧
    M.bondEffect.imprintsSacramentalCharacter = SacramentKind.matrimony.hasCharacter ∧
    M.matrimonialCovenant.isAbsolutelyIndissoluble = true ∧
    M.disparityKernelCovenant.isSacramentalMarriage = false := by
  have hco := body.creationOrderCanonical
  have hus := body.underSinOrthodox
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.MatrimonialCreationOrder.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hco
  simp only [FormalCCC.BlindA.Pillar2.Matrimony.MarriageUnderSin.isOrthodoxDiagnosis,
    Bool.and_eq_true, Bool.not_eq_true'] at hus
  have hsrc : disorderOriginAtoB M.underSin.disorderOrigin = .ancestralAndPersonalSin := by
    have hbeq := hus.1.1.1.1.1.1
    cases hd : M.underSin.disorderOrigin
    · rw [hd] at hbeq; cases hbeq
    · rfl
  have hont : (canonical_to_blindB_ontology M).isDoctrinallyCoherent = true := by
    simp only [FormalCCC.BlindB.Pillar2.Matrimony.SpousalOntologyRecord.isDoctrinallyCoherent,
      canonical_to_blindB_ontology, Bool.and_eq_true, Bool.not_eq_true', hsrc]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hco.1.2, hco.1.1.1.1.1.1.1.1.1⟩, hco.1.1.1.1.1.1.1.1.2⟩,
      hco.1.1.1.2⟩, hco.1.1.1.1.1.1.2⟩, hco.1.1.2⟩, hco.1.1.1.1.2⟩, rfl⟩,
      hus.1.1.2⟩, hus.1.2⟩, hus.2⟩
  have hb := FormalCCC.BlindA.Pillar2.Matrimony.matrimony_no_character_yet_enduring_bond
    body.bondEffectCanonical
  exact ⟨hont, hb.2.2.1, body.covenantIndissoluble, body.disparityNotSacramental⟩

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Forward agreement between `CanonicalMatrimonyBody` and `BlindB.MatrimonialOrderModel`
using `BlindA`'s `MatrimonialBondEffect` mapped to `BlindB.MatrimonialBondProfile`.
-/
def canonical_to_blindB_bond_profile (M : CanonicalMatrimonyModel) : MatrimonialBondProfile :=
  { sealedByGod := M.bondEffect.sealedByGod
    perpetualAndExclusive := M.bondEffect.perpetualAndExclusive
    ratified := M.bondEffect.covenant.ratified
    consummated := M.bondEffect.covenant.consummated
    imprintsSacramentalCharacter := M.bondEffect.imprintsSacramentalCharacter
    churchCanDissolveRatifiedConsummated := M.bondEffect.churchCanDissolveRatifiedConsummated }

/--
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Projected `BlindB.MatrimonialBondProfile` preserves non-character and indissolubility flags.
-/
theorem canonical_to_blindB_bond_profile_coherent
    (M : CanonicalMatrimonyModel) (body : CanonicalMatrimonyBody M) :
    (canonical_to_blindB_bond_profile M).imprintsSacramentalCharacter = false ∧
    (canonical_to_blindB_bond_profile M).churchCanDissolveRatifiedConsummated = false ∧
    (canonical_to_blindB_bond_profile M).ratified = true ∧
    (canonical_to_blindB_bond_profile M).consummated = true := by
  have hb := FormalCCC.BlindA.Pillar2.Matrimony.matrimony_no_character_yet_enduring_bond
    body.bondEffectCanonical
  exact ⟨hb.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩

end FormalCCC.Adjudicated.Pillar2.Matrimony
