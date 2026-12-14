import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.FourMarksOfChurch
import FormalCCC.BlindB.Pillar1.FourMarksOfChurch
import FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch

/-!
Adjudicated canonical formalization of Cluster `P1_26_FourMarksOfChurch`
(`CCC 811..870`, Tier 1, `inBriefBlock_27` / `B27`):
- Locks strictly three structures (`CanonicalFourMarksOfChurchModel`,
  `CanonicalFourMarksOfChurchBody` over `CCC 811..865`, and
  `FourMarksOfChurchInBriefPredicates` over `CCC 866..870`).
- Verifies all `60` structural nodes (`39 R1_ONTOLOGY`, `5 R2_SACRAMENTAL`
  [`815, 833, 837, 861, 862`], `7 R3_DEONTIC` [`817, 818, 821, 848, 849, 851, 863`],
  `9 R4_PASTORAL` [`822, 826, 828, 852..856, 864`]) and all secondary register
  distributions (`15 R1`, `18 R2`, `9 R3`, `2 R4`).
- Anchors all `9` `R4_PASTORAL` paragraphs non-vacuously via `Kernel.Pastoral.PastoralAnchor`
  and `TypologicalPrefiguration` (`822, 826, 864`), plus explicit `SupernaturalLife`,
  `SacramentalConfig`, and `MoralAct` witnesses (`FourMarksPastoralWitness`), and proves
  no `LiturgicalPrayerAnchor` inhabits `R4_PASTORAL` inside `811..870` (whereas
  `839` and `857` carry `LITURGICAL` citations in `R1_ONTOLOGY`).
- Unifies Track A (`EensInterpretation` rejection of rigorism and relativism on `846`,
  `knowingRefusalAct` `.fullCulpability` via `responsibilityModifier == .none`,
  `inBodyWithoutCharityAct` on `837`, `idolatryErrorAct` on `844`, `ApostolicDimension`
  threefold mode on `857`, `trinity.generates` / `spirates` on `850`, and `FourMarksPastoralWitness`)
  and Track B (`AnalogicalPredicationSystem` on `823`, multi-element `MarkCarrier` /
  `CommunionTierCarrier` / `ParticularChurchCarrier` / `ApostolicAspectCarrier` /
  `SalvationCaseCarrier`, `Holy Orders` indelible character & `Eucharist` non-character,
  `sincereInvincibleSeekerAct.evaluateObjective = .morallyGood` + `GraceGift` on `847`,
  `GraceFreeWillCooperation` on `851`, `r4Anchors` / `clusterNodes` body binding, and the
  stricter `IP-1521` non-smoothing threshold on `CCC 867`).
- Derives `InBrief868` and `InBrief870` with zero bridges, exports direct Body cores
  (`866, 867, 869`), catalogs `IP-1520 .. IP-1523`, and proves dual-blind equivalence
  `BlindA ↔ Canonical ↔ BlindB` exposing `IP-1521`.
-/

namespace FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch
open FormalCCC.BlindA.Pillar1.FourMarksOfChurch
  (EcclesialNote UnityRuptureKind EcumenicalRequirement CatholicitySense
   ConcentricBelongingCircle EensInterpretation isOrthodoxEensReading
   ApostolicDimension ApostolicOfficeAspect FourMarksBodyDoctrine)
open FormalCCC.BlindB.Pillar1.FourMarksOfChurch
  (EcclesialUnityBondKind UnityRuptureSpecies EcclesialSanctityMode
   CatholicityAspect EcclesialRelationTier SalvationNecessityCase
   ApostolicOfficeDimension FourMarksSystem FourMarksBody)

/-! ## Section 1: Block `B27` Alignment, All 9 `R4_PASTORAL` Anchors, & Enum Isomorphisms -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_26_FourMarksOfChurch` (`CCC 811..870`).
-/
def adjClusterRef_P1_26 : ClusterRef :=
  { clusterId := "P1_26_FourMarksOfChurch"
    pillar := 1
    startId := 811
    endId := 870
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Ordered sequence of all `60` structural nodes (`CCC 811..870`) from `p1Chunk16` and `p1Chunk17`.
-/
def adjFourMarksNodes : List ParagraphNode :=
  p1Chunk16.drop 10 ++ p1Chunk17.take 20

private def mkAdjPa16 (idx : Nat) (hidx : idx < p1Chunk16.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk16[idx]'hidx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk16[idx]'hidx) = true) : PastoralAnchor where
  node := p1Chunk16[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk16_valid _ (List.getElem_mem hidx)
  validSpan := hSpan

private def mkAdjPa17 (idx : Nat) (hidx : idx < p1Chunk17.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk17[idx]'hidx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk17[idx]'hidx) = true) : PastoralAnchor where
  node := p1Chunk17[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk17_valid _ (List.getElem_mem hidx)
  validSpan := hSpan

/-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
def adjPa822 : PastoralAnchor := mkAdjPa16 21 (by decide) 822 403 rfl rfl
/-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
def adjPa826 : PastoralAnchor := mkAdjPa16 25 (by decide) 826 642 rfl rfl
/-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
def adjPa828 : PastoralAnchor := mkAdjPa16 27 (by decide) 828 529 rfl rfl
/-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
def adjPa852 : PastoralAnchor := mkAdjPa17 1 (by decide) 852 586 rfl rfl
/-- @provenance ccc_id=853 span=0..495 register=R4_PASTORAL -/
def adjPa853 : PastoralAnchor := mkAdjPa17 2 (by decide) 853 495 rfl rfl
/-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
def adjPa854 : PastoralAnchor := mkAdjPa17 3 (by decide) 854 860 rfl rfl
/-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
def adjPa855 : PastoralAnchor := mkAdjPa17 4 (by decide) 855 419 rfl rfl
/-- @provenance ccc_id=856 span=0..584 register=R4_PASTORAL -/
def adjPa856 : PastoralAnchor := mkAdjPa17 5 (by decide) 856 584 rfl rfl
/-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
def adjPa864 : PastoralAnchor := mkAdjPa17 13 (by decide) 864 465 rfl rfl

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Complete ordered list of all `9` verified `R4_PASTORAL` structural anchors (`CCC 822, 826, 828, 852..856, 864`).
-/
def adjFourMarksPastoralAnchors : List PastoralAnchor :=
  [adjPa822, adjPa826, adjPa828, adjPa852, adjPa853, adjPa854, adjPa855, adjPa856, adjPa864]

/-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
def adjTypo822 : TypologicalPrefiguration :=
  { anchor := adjPa822
    figureKind := .petitionaryPrayer
    fulfillmentCccIds := [813, 820, 821, 866]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
def adjTypo826 : TypologicalPrefiguration :=
  { anchor := adjPa826
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [815, 824, 864]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
def adjTypo864 : TypologicalPrefiguration :=
  { anchor := adjPa864
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [824, 828, 863, 1324]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Structural alignment verifying `inBriefBlock_27` (`B27`), `55` body IDs (`811..865`),
`5` *In Brief* IDs (`866..870`), `60` valid consecutive nodes, exact primary counts
(`39 R1`, `5 R2`, `7 R3`, `9 R4`), and exact secondary register ID distributions
(`15 R1`, `18 R2`, `9 R3`, `2 R4`).
-/
theorem adjudicated_inBriefBlock_B27_aligned :
    adjClusterRef_P1_26.isValid = true ∧
    inBriefBlock_27.blockId = "B27" ∧
    inBriefBlock_27.pillar = 1 ∧
    blockValid inBriefBlock_27 = true ∧
    inBriefBlock_27.isCrossArticle = false ∧
    inBriefBlock_27.bodyIds = List.range' 811 55 ∧
    inBriefBlock_27.inBriefIds = [866, 867, 868, 869, 870] ∧
    adjFourMarksNodes.length = 60 ∧
    adjFourMarksNodes.map (·.cccId) = List.range' 811 60 ∧
    adjFourMarksNodes.all nodeValid = true ∧
    adjFourMarksNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 39 ∧
    adjFourMarksNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 5 ∧
    adjFourMarksNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 7 ∧
    adjFourMarksNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 9 ∧
    (adjFourMarksNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map
      (·.cccId) = [815, 833, 837, 861, 862] ∧
    (adjFourMarksNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map
      (·.cccId) = [817, 818, 821, 848, 849, 851, 863] ∧
    (adjFourMarksNodes.filter (fun n => n.primaryRegister == .R4_PASTORAL)).map
      (·.cccId) = [822, 826, 828, 852, 853, 854, 855, 856, 864] ∧
    (adjFourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map
      (·.cccId) = [815, 817, 818, 822, 826, 828, 833, 837, 848, 851, 852, 855, 861, 862, 863] ∧
    (adjFourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map
      (·.cccId) = [816, 817, 818, 824, 828, 830, 832, 834, 838, 846, 849, 857, 858, 859, 860, 864, 869, 870] ∧
    (adjFourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map
      (·.cccId) = [820, 825, 827, 837, 844, 846, 847, 853, 856] ∧
    (adjFourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map
      (·.cccId) = [821, 829] :=
  ⟨rfl, rfl, rfl, inBriefBlock_27_valid, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=852 span=0..586 register=R4_PASTORAL
@provenance ccc_id=853 span=0..495 register=R4_PASTORAL
@provenance ccc_id=854 span=0..860 register=R4_PASTORAL
@provenance ccc_id=855 span=0..419 register=R4_PASTORAL
@provenance ccc_id=856 span=0..584 register=R4_PASTORAL
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Non-vacuous verification of all `9` `R4_PASTORAL` structural anchors, unified
`TypologicalPrefiguration` anchors (`822, 826, 864`), secondary registers, and the
impossibility of any `LiturgicalPrayerAnchor` over `adjFourMarksNodes` (while `839`
and `857` carry `LITURGICAL` footnotes inside `R1_ONTOLOGY`).
-/
theorem adjudicated_fourMarks_pastoral_anchors_verified :
    adjFourMarksPastoralAnchors.length = 9 ∧
    adjFourMarksPastoralAnchors.map (·.node.cccId) =
      [822, 826, 828, 852, 853, 854, 855, 856, 864] ∧
    (adjFourMarksPastoralAnchors.map (·.node.cccId)).Nodup ∧
    (∀ pa ∈ adjFourMarksPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_27.inBriefIds) ∧
    adjTypo822.fulfillmentCccIds = [813, 820, 821, 866] ∧
    adjTypo826.fulfillmentCccIds = [815, 824, 864] ∧
    adjTypo864.fulfillmentCccIds = [824, 828, 863, 1324] ∧
    (∀ lpa : LiturgicalPrayerAnchor, lpa.anchor.node ∈ adjFourMarksNodes → False) ∧
    (p1Chunk16[38]'(by decide)).footnotes.any (fun f => f.category == .LITURGICAL) = true ∧
    (p1Chunk17[6]'(by decide)).footnotes.any (fun f => f.category == .LITURGICAL) = true := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · intro pa hmem
    have hall :
        adjFourMarksPastoralAnchors.all (fun a =>
          decide (a.node.summarizedByInBriefIds = inBriefBlock_27.inBriefIds)) = true := rfl
    have hsum := List.all_eq_true.mp hall pa hmem
    simp only [decide_eq_true_eq] at hsum
    exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral, hsum⟩
  · have hno :
        adjFourMarksNodes.all (fun n =>
          n.primaryRegister != .R4_PASTORAL ||
          !n.footnotes.any (fun f => f.category == .LITURGICAL || f.category == .SCRIPTURE)) = true :=
      rfl
    intro lpa hmem
    have hchk := List.all_eq_true.mp hno lpa.anchor.node hmem
    rw [lpa.anchor.isPastoral, lpa.hasLiturgicalOrScripturalSource] at hchk
    cases hchk

/-! ### Bijective Enum Maps Between Blind Track A and Blind Track B -/

def ruptureAToB : UnityRuptureKind → UnityRuptureSpecies
  | .heresy => .heresyDoctrinalRefusal
  | .apostasy => .apostasyTotalRepudiation
  | .schism => .schismCommunionBreach

def ruptureBToA : UnityRuptureSpecies → UnityRuptureKind
  | .heresyDoctrinalRefusal => .heresy
  | .apostasyTotalRepudiation => .apostasy
  | .schismCommunionBreach => .schism

theorem rupture_iso_left (r : UnityRuptureKind) : ruptureBToA (ruptureAToB r) = r := by
  cases r <;> rfl

theorem rupture_iso_right (s : UnityRuptureSpecies) : ruptureAToB (ruptureBToA s) = s := by
  cases s <;> rfl

def catholicityAToB : CatholicitySense → CatholicityAspect
  | .internalFullnessOfMeans => .ontologicalChristologicalFullness
  | .universalHumanMission => .universalMissionarySending

def catholicityBToA : CatholicityAspect → CatholicitySense
  | .ontologicalChristologicalFullness => .internalFullnessOfMeans
  | .universalMissionarySending => .universalHumanMission

theorem catholicity_iso_left (s : CatholicitySense) :
    catholicityBToA (catholicityAToB s) = s := by
  cases s <;> rfl

theorem catholicity_iso_right (a : CatholicityAspect) :
    catholicityAToB (catholicityBToA a) = a := by
  cases a <;> rfl

def circleAToTierB : ConcentricBelongingCircle → EcclesialRelationTier
  | .catholicFull => .catholicFullIncorporation
  | .baptizedSeparated => .baptizedImperfectCommunion
  | .jewishCovenant => .jewishIrrevocableCovenant
  | .muslimMonotheism => .islamicAbrahamicAdoration
  | .otherTraditions => .otherReligionsSeekingUnknownGod

def tierBToCircleA : EcclesialRelationTier → ConcentricBelongingCircle
  | .catholicFullIncorporation => .catholicFull
  | .baptizedImperfectCommunion => .baptizedSeparated
  | .jewishIrrevocableCovenant => .jewishCovenant
  | .islamicAbrahamicAdoration => .muslimMonotheism
  | .otherReligionsSeekingUnknownGod => .otherTraditions

theorem circle_iso_left (c : ConcentricBelongingCircle) :
    tierBToCircleA (circleAToTierB c) = c := by
  cases c <;> rfl

theorem circle_iso_right (t : EcclesialRelationTier) :
    circleAToTierB (tierBToCircleA t) = t := by
  cases t <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalFourMarksOfChurchModel`, `CanonicalFourMarksOfChurchBody`, `FourMarksOfChurchInBriefPredicates`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
@provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY
Canonical adjudicated model for `P1_26_FourMarksOfChurch` (`CCC 811..870`), unifying
all Track A and Track B carriers, `Kernel.Core`, `Kernel.Ontology`, `Kernel.CreedExt`,
`Kernel.Sacramental`, `Kernel.Deontic`, and all `9` `Kernel.Pastoral` anchors while
keeping uncovered *In Brief* bridge targets (`IP-1520 .. IP-1523`) strictly unassumed.
-/
structure CanonicalFourMarksOfChurchModel where
  -- Verified structural slices & `R4_PASTORAL` anchors (`822, 826, 828, 852..856, 864`)
  clusterNodes : List ParagraphNode
  r4Anchors : List PastoralAnchor
  pa822 : PastoralAnchor
  pa826 : PastoralAnchor
  pa828 : PastoralAnchor
  pa852 : PastoralAnchor
  pa853 : PastoralAnchor
  pa854 : PastoralAnchor
  pa855 : PastoralAnchor
  pa856 : PastoralAnchor
  pa864 : PastoralAnchor
  typo822 : TypologicalPrefiguration
  typo826 : TypologicalPrefiguration
  typo864 : TypologicalPrefiguration
  -- Kernel foundations
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineHolinessSource : analogical.Entity
  pilgrimMemberSubject : analogical.Entity
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  humanConscience : ConscienceJudgment
  invincibleIgnoranceGrace : GraceGift
  baptizedGraceLife : SupernaturalLife
  ecumenicalHopeLife : SupernaturalLife
  charityHeartLife : SupernaturalLife
  missionFreedom : HumanFreedom
  apostolicCooperation : GraceFreeWillCooperation
  -- Multi-element typed domain carriers (`|D| > 1`)
  MarkCarrier : Type
  oneCarrier : MarkCarrier
  holyCarrier : MarkCarrier
  catholicCarrier : MarkCarrier
  apostolicCarrier : MarkCarrier
  marksDistinct :
    oneCarrier ≠ holyCarrier ∧ holyCarrier ≠ catholicCarrier ∧
    catholicCarrier ≠ apostolicCarrier ∧ oneCarrier ≠ catholicCarrier ∧
    oneCarrier ≠ apostolicCarrier ∧ holyCarrier ≠ apostolicCarrier
  CommunionTierCarrier : Type
  catholicFullTier : CommunionTierCarrier
  baptizedImperfectTier : CommunionTierCarrier
  jewishCovenantTier : CommunionTierCarrier
  islamicAbrahamicTier : CommunionTierCarrier
  otherReligionsTier : CommunionTierCarrier
  tiersPairwiseDistinct :
    catholicFullTier ≠ baptizedImperfectTier ∧
    baptizedImperfectTier ≠ jewishCovenantTier ∧
    jewishCovenantTier ≠ islamicAbrahamicTier ∧
    islamicAbrahamicTier ≠ otherReligionsTier ∧
    catholicFullTier ≠ jewishCovenantTier ∧
    catholicFullTier ≠ islamicAbrahamicTier ∧
    catholicFullTier ≠ otherReligionsTier ∧
    baptizedImperfectTier ≠ islamicAbrahamicTier ∧
    baptizedImperfectTier ≠ otherReligionsTier ∧
    jewishCovenantTier ≠ otherReligionsTier
  tierKindOf : CommunionTierCarrier → EcclesialRelationTier
  ParticularChurchCarrier : Type
  romanSee : ParticularChurchCarrier
  dioceseSee : ParticularChurchCarrier
  seesDistinct : romanSee ≠ dioceseSee
  ApostolicAspectCarrier : Type
  uniqueEyewitnessFoundation : ApostolicAspectCarrier
  transmissibleBishopOffice : ApostolicAspectCarrier
  universalLaityApostolate : ApostolicAspectCarrier
  apostolicAspectsDistinct :
    uniqueEyewitnessFoundation ≠ transmissibleBishopOffice ∧
    transmissibleBishopOffice ≠ universalLaityApostolate ∧
    uniqueEyewitnessFoundation ≠ universalLaityApostolate
  apostolicKindOf : ApostolicAspectCarrier → ApostolicOfficeDimension
  SalvationCaseCarrier : Type
  knowingRefusalCase : SalvationCaseCarrier
  inculpableSeekingCase : SalvationCaseCarrier
  salvationCasesDistinct : knowingRefusalCase ≠ inculpableSeekingCase
  salvationCaseKindOf : SalvationCaseCarrier → SalvationNecessityCase
  -- Taxonomy predicate maps
  noteActive : EcclesialNote → Prop
  unityBondActive : EcclesialUnityBondKind → Prop
  ruptureDistinguished : UnityRuptureKind → Prop
  ecumenicalDuty : EcumenicalRequirement → Prop
  sanctityModeActive : EcclesialSanctityMode → Prop
  catholicitySenseHolds : CatholicitySense → Prop
  circleRelated : ConcentricBelongingCircle → Prop
  eensReadingHeld : EensInterpretation → Prop
  apostolicDimensionActive : ApostolicDimension → Prop
  apostolicAspectActive : ApostolicOfficeAspect → Prop
  -- `R2_SACRAMENTAL` configs (`815, 818, 828, 832, 833, 837, 838, 847, 849, 861, 864`)
  unityBaptismCfg : SacramentalConfig
  unityEucharistCfg : SacramentalConfig
  unityOrdersCfg : SacramentalConfig
  separatedBaptismCfg : SacramentalConfig
  saintsHopeEucharistCfg : SacramentalConfig
  apostolateEucharistCfg : SacramentalConfig
  localEucharistCfg : SacramentalConfig
  particularBishopOrdersCfg : SacramentalConfig
  apostolicOrdersCfg : SacramentalConfig
  fullCommunionBaptismCfg : SacramentalConfig
  nonCatholicBaptismCfg : SacramentalConfig
  greatCommissionBaptismCfg : SacramentalConfig
  sacramentalChurchIntention : MinisterialIntention
  implicitDesireGrace : ExtraordinaryGraceWitness
  -- `R3_DEONTIC` acts (`817, 818, 821, 825, 827, 837, 844, 846..848, 851, 853, 856, 863`)
  sinfulDivisionAct : MoralAct
  bornIntoSeparationAct : MoralAct
  ecumenicalRenewalAct : MoralAct
  universalHolinessAct : MoralAct
  penanceRenewalAct : MoralAct
  inBodyWithoutCharityAct : MoralAct
  idolatryErrorAct : MoralAct
  knowingRefusalAct : MoralAct
  inculpableIgnoranceSeekerAct : MoralAct
  evangelizeObligationAct : MoralAct
  missionaryCharityUrgeAct : MoralAct
  pilgrimCrossPenanceAct : MoralAct
  respectfulDialogueAct : MoralAct
  layApostolateAct : MoralAct
  -- I. Introduction & Eschatological Identity (`811..812, 865`)
  /-- @provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY -/
  fourMarksInseparableAndChristGivenThroughSpirit : Prop
  marksNotSelfDerivedCalledToRealize : Prop
  /-- @provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY -/
  faithDiscernsOriginReasonSeesCredibilitySign : Prop
  /-- @provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY -/
  kingdomAlreadyPresentAndGrowingTowardParousia : Prop
  ultimateIdentityOfFourMarksInEschatologicalKingdom : Prop
  -- II. Unity (`813..821`)
  /-- @provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY -/
  unityRootedInTrinityCrossAndSpiritSoul : Prop
  unityEssentialToChurch : Prop
  /-- @provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY -/
  richDiversityCompatibleWithUnity : Prop
  sinConstantlyThreatensUnity : Prop
  /-- @provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY -/
  soleChurchEntrustedToPeterSubsistsInCatholicChurch : Prop
  fullnessOfMeansObtainedSolelyThroughCatholicChurch : Prop
  /-- @provenance ccc_id=817 span=0..707 register=R3_DEONTIC -/
  historicalRiftsInvolvedMutualBlameAndSin : Prop
  /-- @provenance ccc_id=818 span=0..511 register=R3_DEONTIC -/
  descendantsNotChargedWithSeparationSin : Prop
  justifiedByFaithAndBaptismRecognizedAsBrothers : Prop
  /-- @provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY -/
  genuineSanctifyingElementsOutsideVisibleConfines : Prop
  outsideElementsDerivePowerFromCatholicFullness : Prop
  /-- @provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY -/
  indefectibleUnitySubsistsYetCallsForIncrease : Prop
  christHighPriestlyPrayerUrgesUnityRecovery : Prop
  /-- @provenance ccc_id=821 span=0..951 register=R3_DEONTIC -/
  spiritualEcumenismConversionAndCommonPrayerSoul : Prop
  -- III. Holiness (`823..825, 827, 829`)
  /-- @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY -/
  unfailingHolinessFromChristBridegroomAndSpirit : Prop
  /-- @provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY -/
  sanctifiedAndSanctifyingFullnessOfMeans : Prop
  /-- @provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY -/
  realYetImperfectEarthlySanctityUniversalCall : Prop
  /-- @provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY -/
  christSinlessWhileChurchClaspsSinnersInPenance : Prop
  wheatAndTaresMixedInMembersUntilEndOfTime : Prop
  evenMinistersAcknowledgeSinfulness : Prop
  /-- @provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY -/
  inBlessedVirginAlreadyAllHolyPerfection : Prop
  -- IV. Catholicity & Relations (`830..851`)
  /-- @provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY -/
  fullnessOfFaithSacramentsAndApostolicMinistryPresent : Prop
  /-- @provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY -/
  sentToAllHumanityAcrossAllPlacesAndAges : Prop
  /-- @provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY -/
  presentInLegitimateLocalEucharisticAssemblies : Prop
  /-- @provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL -/
  particularChurchInApostolicBishopCommunion : Prop
  /-- @provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY -/
  communionWithRomePresidingInCharityNecessary : Prop
  /-- @provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY -/
  notFederationOfLocalsRichRiteDiversity : Prop
  /-- @provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL -/
  fullIncorporationBondsAndCharityPerseverance : Prop
  inBodyNotInHeartFailsSalvation : Prop
  /-- @provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY -/
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity : Prop
  /-- @provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY -/
  jewishPeopleIrrevocableCovenantAndGifts : Prop
  jewishResponseToOldCovenantDistinctFromOtherReligions : Prop
  /-- @provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY -/
  christiansAwaitReturnedLordVsHiddenMessiahWait : Prop
  /-- @provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY -/
  muslimsAcknowledgeCreatorHoldAbrahamicFaith : Prop
  /-- @provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY -/
  commonHumanOriginAndDestinyAcrossAllNations : Prop
  /-- @provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY -/
  truthAndGoodnessAsPraeparatioEvangelica : Prop
  /-- @provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY -/
  humanReligiousErrorsDisfigureImagoAndRiskDespair : Prop
  /-- @provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY -/
  noahArkPrefiguresChurchReconciledWorld : Prop
  /-- @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY -/
  salvationThroughChristHeadAndChurchBodyViaBaptism : Prop
  knowingRefusalPrecludesSalvation : Prop
  /-- @provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY -/
  inculpableIgnoranceSeekerMayAchieveSalvation : Prop
  /-- @provenance ccc_id=848 span=0..263 register=R3_DEONTIC -/
  hiddenDivineWaysPreserveEvangelizationDutyAndRight : Prop
  /-- @provenance ccc_id=849 span=0..526 register=R3_DEONTIC -/
  greatCommissionUniversalSacramentAndTriuneBaptism : Prop
  /-- @provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY -/
  missionOriginatesInEternalTrinitarianLove : Prop
  missionAimShareCommunionOfFatherSonSpirit : Prop
  /-- @provenance ccc_id=851 span=0..692 register=R3_DEONTIC -/
  universalSalvificWillUrgesTruthProclamation : Prop
  -- V. Apostolicity (`857..863`)
  /-- @provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY -/
  threefoldApostolicFoundationDepositAndSuccession : Prop
  /-- @provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY -/
  twelveApostlesContinueMissionFromFather : Prop
  /-- @provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY -/
  mandateAndPowerDerivedSolelyFromChrist : Prop
  /-- @provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY -/
  uniqueEyewitnessFoundationCannotBeTransmitted : Prop
  ongoingPastoralMissionAppointedWithProvenSuccessors : Prop
  /-- @provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL -/
  permanentPetrineAndEpiscopalDivineInstitution : Prop
  hearingOrDespisingBishopsReachesChristAndFather : Prop
  /-- @provenance ccc_id=863 span=0..498 register=R3_DEONTIC -/
  wholeChurchApostolicViaOriginCommunionAndUniversalSending : Prop
  everyChristianVocationEntailsBodyApostolate : Prop
  -- VI. `R4_PASTORAL` Thematic Witnesses (`822, 826, 828, 852..856, 864`)
  /-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
  unityInvolvesClergyAndLaityAlike : Prop
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower : Prop
  /-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
  charityHeartAndMotiveForceOfAllVocations : Prop
  /-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
  canonizedSaintsSourceOfRenewalAndApostolicMeasure : Prop
  /-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
  spiritPrincipalAgentLeadsKenoticMartyrWay : Prop
  /-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
  missionRequiresPatienceInculturationAndDegrees : Prop
  /-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
  christianDivisionsHinderFullCatholicExpression : Prop
  -- VII. Unassumed *In Brief* Bridge Targets (`IP-1520 .. IP-1523`)
  /-- @provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY -/
  eph4OneHopeOvercomesAllDivisions : Prop
  /-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
  mostHolyGodIsHerAuthor : Prop
  /-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
  sinlessOneMadeUpOfSinnersParadox : Prop
  /-- @provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY -/
  upheldInfalliblyInTruth : Prop

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Canonical Body specification strictly scoped to `CCC 811..865` (`inBriefBlock_27.bodyIds`),
binding all `60` structural nodes, all `9` `R4_PASTORAL` anchors, Kernel coherence,
and zero smuggling of uncovered *In Brief* bridge premises (`IP-1520 .. IP-1523`).
-/
structure CanonicalFourMarksOfChurchBody
    (M : CanonicalFourMarksOfChurchModel) : Prop where
  /--
  @provenance ccc_id=822 span=0..403 register=R4_PASTORAL
  @provenance ccc_id=826 span=0..642 register=R4_PASTORAL
  @provenance ccc_id=828 span=0..529 register=R4_PASTORAL
  @provenance ccc_id=852 span=0..586 register=R4_PASTORAL
  @provenance ccc_id=853 span=0..495 register=R4_PASTORAL
  @provenance ccc_id=854 span=0..860 register=R4_PASTORAL
  @provenance ccc_id=855 span=0..419 register=R4_PASTORAL
  @provenance ccc_id=856 span=0..584 register=R4_PASTORAL
  @provenance ccc_id=864 span=0..465 register=R4_PASTORAL
  -/
  nodesAndAnchorsMatch :
    M.clusterNodes = adjFourMarksNodes ∧
    M.r4Anchors = adjFourMarksPastoralAnchors ∧
    M.pa822.node.cccId = 822 ∧ M.pa826.node.cccId = 826 ∧ M.pa828.node.cccId = 828 ∧
    M.pa852.node.cccId = 852 ∧ M.pa853.node.cccId = 853 ∧ M.pa854.node.cccId = 854 ∧
    M.pa855.node.cccId = 855 ∧ M.pa856.node.cccId = 856 ∧ M.pa864.node.cccId = 864 ∧
    M.typo822.anchor = M.pa822 ∧
    M.typo826.anchor = M.pa826 ∧
    M.typo864.anchor = M.pa864 ∧
    M.typo822.fulfillmentCccIds = [813, 820, 821, 866] ∧
    M.typo826.fulfillmentCccIds = [815, 824, 864] ∧
    M.typo864.fulfillmentCccIds = [824, 828, 863, 1324]
  /-- @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY -/
  kernelCoherence :
    M.christology.trinity = M.trinity ∧
    M.christology.isCanonical = true ∧
    M.ecclesial.isCanonical = true ∧
    M.eschatology.isCanonical = true ∧
    M.analogical.isCreator M.divineHolinessSource ∧
    M.analogical.isCreature M.pilgrimMemberSubject ∧
    M.analogical.analogicallyGood M.divineHolinessSource ∧
    M.apostolicCooperation.isAuthenticMerit = true ∧
    M.missionFreedom.isAuthenticExercise = true ∧
    M.sacramentalChurchIntention.isSufficient = true
  /--
  @provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
  @provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY
  @provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
  -/
  notesAndEschatologyLaws :
    M.fourMarksInseparableAndChristGivenThroughSpirit ∧
    M.ecclesial.marks.allFourHold = true ∧
    (∀ n : EcclesialNote, M.noteActive n) ∧
    M.marksNotSelfDerivedCalledToRealize ∧
    M.faithDiscernsOriginReasonSeesCredibilitySign ∧
    M.kingdomAlreadyPresentAndGrowingTowardParousia ∧
    M.ultimateIdentityOfFourMarksInEschatologicalKingdom ∧
    M.eschatology.newHeavensAndNewEarth = true ∧
    M.eschatology.generalRevealsCosmicMeaning = true
  /--
  @provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
  @provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY
  @provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
  @provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
  @provenance ccc_id=817 span=0..707 register=R3_DEONTIC
  @provenance ccc_id=818 span=0..511 register=R3_DEONTIC
  @provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
  @provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
  @provenance ccc_id=821 span=0..951 register=R3_DEONTIC
  -/
  unityAndEcumenismLaws :
    M.unityRootedInTrinityCrossAndSpiritSoul ∧
    (∀ o : M.trinity.DivineOusia, o = M.trinity.godOusia) ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.godOusia ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia ∧
    M.trinity.ousiaOf M.trinity.holySpirit = M.trinity.godOusia ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.unityEssentialToChurch ∧
    M.richDiversityCompatibleWithUnity ∧
    M.sinConstantlyThreatensUnity ∧
    (∀ b : EcclesialUnityBondKind, M.unityBondActive b) ∧
    M.unityBaptismCfg.sacrament = .baptism ∧
    M.unityBaptismCfg.isValid = true ∧
    M.unityBaptismCfg.isLicit = true ∧
    M.unityBaptismCfg.isFruitful = true ∧
    M.unityBaptismCfg.form.trinitarianInvocation = true ∧
    M.unityEucharistCfg.sacrament = .eucharist ∧
    M.unityEucharistCfg.isValid = true ∧
    M.unityEucharistCfg.isLicit = true ∧
    M.unityEucharistCfg.isFruitful = true ∧
    M.unityOrdersCfg.sacrament = .holyOrders ∧
    M.unityOrdersCfg.isValid = true ∧
    M.unityOrdersCfg.isLicit = true ∧
    M.unityOrdersCfg.minister.role = .bishop ∧
    M.unityOrdersCfg.minister.hasCanonicalJurisdictionOrNecessity = true ∧
    M.soleChurchEntrustedToPeterSubsistsInCatholicChurch ∧
    M.fullnessOfMeansObtainedSolelyThroughCatholicChurch ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.historicalRiftsInvolvedMutualBlameAndSin ∧
    (∀ r : UnityRuptureKind, M.ruptureDistinguished r) ∧
    M.sinfulDivisionAct.isDeliberate = true ∧
    M.sinfulDivisionAct.object.isIntrinsicallyDisordered = true ∧
    M.descendantsNotChargedWithSeparationSin ∧
    M.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
    M.bornIntoSeparationAct.isDeliberate = true ∧
    M.bornIntoSeparationAct.object.isIntrinsicallyDisordered = true ∧
    M.bornIntoSeparationAct.conscience.invincibleIgnorance = true ∧
    M.bornIntoSeparationAct.conscience.culpableNegligence = false ∧
    M.separatedBaptismCfg.sacrament = .baptism ∧
    M.separatedBaptismCfg.isValid = true ∧
    M.separatedBaptismCfg.isFruitful = true ∧
    M.genuineSanctifyingElementsOutsideVisibleConfines ∧
    M.outsideElementsDerivePowerFromCatholicFullness ∧
    M.ecclesial.elementsDerivePowerFromFullness = true ∧
    M.indefectibleUnitySubsistsYetCallsForIncrease ∧
    M.christHighPriestlyPrayerUrgesUnityRecovery ∧
    (∀ req : EcumenicalRequirement, M.ecumenicalDuty req) ∧
    M.spiritualEcumenismConversionAndCommonPrayerSoul ∧
    M.ecumenicalRenewalAct.isDeliberate = true ∧
    M.ecumenicalRenewalAct.isIntegralGood = true ∧
    M.ecumenicalRenewalAct.evaluateObjective = .morallyGood
  /--
  @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
  @provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY
  @provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
  @provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
  @provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
  -/
  holinessLaws :
    M.unfailingHolinessFromChristBridegroomAndSpirit ∧
    M.ecclesial.marks.isHoly = true ∧
    M.baptizedGraceLife.isActive = true ∧
    M.baptizedGraceLife.grace.indwellingTrinity = true ∧
    M.sanctifiedAndSanctifyingFullnessOfMeans ∧
    M.realYetImperfectEarthlySanctityUniversalCall ∧
    (∀ m : EcclesialSanctityMode, M.sanctityModeActive m) ∧
    M.universalHolinessAct.isDeliberate = true ∧
    M.universalHolinessAct.isIntegralGood = true ∧
    M.universalHolinessAct.evaluateObjective = .morallyGood ∧
    M.christSinlessWhileChurchClaspsSinnersInPenance ∧
    M.wheatAndTaresMixedInMembersUntilEndOfTime ∧
    M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    M.christology.humanSpec.likeUsExceptSin = true ∧
    M.penanceRenewalAct.isDeliberate = true ∧
    M.penanceRenewalAct.isIntegralGood = true ∧
    M.penanceRenewalAct.evaluateObjective = .morallyGood ∧
    M.evenMinistersAcknowledgeSinfulness ∧
    M.inBlessedVirginAlreadyAllHolyPerfection
  /--
  @provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
  @provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
  @provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY
  @provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
  @provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
  @provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
  @provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
  @provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
  @provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
  @provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
  @provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY
  @provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY
  @provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY
  @provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY
  @provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY
  @provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY
  @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
  @provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
  @provenance ccc_id=848 span=0..263 register=R3_DEONTIC
  @provenance ccc_id=849 span=0..526 register=R3_DEONTIC
  @provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
  @provenance ccc_id=851 span=0..692 register=R3_DEONTIC
  -/
  catholicityAndMissionLaws :
    M.catholicitySenseHolds .internalFullnessOfMeans ∧
    M.ecclesial.marks.isCatholic = true ∧
    M.fullnessOfFaithSacramentsAndApostolicMinistryPresent ∧
    M.catholicitySenseHolds .universalHumanMission ∧
    M.sentToAllHumanityAcrossAllPlacesAndAges ∧
    M.presentInLegitimateLocalEucharisticAssemblies ∧
    M.localEucharistCfg.sacrament = .eucharist ∧
    M.localEucharistCfg.isValid = true ∧
    M.localEucharistCfg.isLicit = true ∧
    M.localEucharistCfg.isFruitful = true ∧
    M.particularChurchInApostolicBishopCommunion ∧
    M.particularBishopOrdersCfg.sacrament = .holyOrders ∧
    M.particularBishopOrdersCfg.isValid = true ∧
    M.particularBishopOrdersCfg.isLicit = true ∧
    M.communionWithRomePresidingInCharityNecessary ∧
    M.notFederationOfLocalsRichRiteDiversity ∧
    M.ecclesial.universalNotMereFederationOfLocals = true ∧
    (∀ c : ConcentricBelongingCircle, M.circleRelated c) ∧
    M.tierKindOf M.catholicFullTier = .catholicFullIncorporation ∧
    M.tierKindOf M.baptizedImperfectTier = .baptizedImperfectCommunion ∧
    M.tierKindOf M.jewishCovenantTier = .jewishIrrevocableCovenant ∧
    M.tierKindOf M.islamicAbrahamicTier = .islamicAbrahamicAdoration ∧
    M.tierKindOf M.otherReligionsTier = .otherReligionsSeekingUnknownGod ∧
    M.fullIncorporationBondsAndCharityPerseverance ∧
    M.inBodyNotInHeartFailsSalvation ∧
    M.fullCommunionBaptismCfg.sacrament = .baptism ∧
    M.fullCommunionBaptismCfg.isValid = true ∧
    M.inBodyWithoutCharityAct.isDeliberate = true ∧
    M.inBodyWithoutCharityAct.object.isIntrinsicallyDisordered = true ∧
    M.imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity ∧
    M.nonCatholicBaptismCfg.sacrament = .baptism ∧
    M.nonCatholicBaptismCfg.isValid = true ∧
    M.jewishPeopleIrrevocableCovenantAndGifts ∧
    M.jewishResponseToOldCovenantDistinctFromOtherReligions ∧
    M.christiansAwaitReturnedLordVsHiddenMessiahWait ∧
    M.muslimsAcknowledgeCreatorHoldAbrahamicFaith ∧
    M.commonHumanOriginAndDestinyAcrossAllNations ∧
    M.truthAndGoodnessAsPraeparatioEvangelica ∧
    M.humanReligiousErrorsDisfigureImagoAndRiskDespair ∧
    M.idolatryErrorAct.isDeliberate = true ∧
    M.idolatryErrorAct.object.isIntrinsicallyDisordered = true ∧
    M.noahArkPrefiguresChurchReconciledWorld ∧
    M.salvationThroughChristHeadAndChurchBodyViaBaptism ∧
    M.knowingRefusalPrecludesSalvation ∧
    M.salvationCaseKindOf M.knowingRefusalCase = .explicitRefusalWhileKnowing ∧
    M.eensReadingHeld .positiveChristBodyMediation ∧
    (∀ r : EensInterpretation, isOrthodoxEensReading r = false → ¬ M.eensReadingHeld r) ∧
    M.knowingRefusalAct.isDeliberate = true ∧
    M.knowingRefusalAct.object.isIntrinsicallyDisordered = true ∧
    M.knowingRefusalAct.conscience.invincibleIgnorance = false ∧
    M.knowingRefusalAct.conscience.culpableNegligence = true ∧
    M.knowingRefusalAct.circumstances.all (fun c => c.responsibilityModifier == .none) = true ∧
    M.inculpableIgnoranceSeekerMayAchieveSalvation ∧
    M.salvationCaseKindOf M.inculpableSeekingCase = .inculpableIgnoranceSincereSeeking ∧
    M.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
    M.implicitDesireGrace.isCanonical = true ∧
    M.implicitDesireGrace.mode = .implicitDesire ∧
    M.humanConscience.invincibleIgnorance = true ∧
    M.humanConscience.culpableNegligence = false ∧
    M.humanConscience.followsJudgmentInGoodFaith = true ∧
    M.invincibleIgnoranceGrace.gratuitouslyGiven = true ∧
    M.inculpableIgnoranceSeekerAct.isDeliberate = true ∧
    M.inculpableIgnoranceSeekerAct.isIntegralGood = true ∧
    M.inculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood ∧
    M.inculpableIgnoranceSeekerAct.conscience.invincibleIgnorance = true ∧
    M.inculpableIgnoranceSeekerAct.conscience.culpableNegligence = false ∧
    M.inculpableIgnoranceSeekerAct.conscience.followsJudgmentInGoodFaith = true ∧
    M.hiddenDivineWaysPreserveEvangelizationDutyAndRight ∧
    M.evangelizeObligationAct.isDeliberate = true ∧
    M.evangelizeObligationAct.isIntegralGood = true ∧
    M.evangelizeObligationAct.evaluateObjective = .morallyGood ∧
    M.greatCommissionUniversalSacramentAndTriuneBaptism ∧
    M.greatCommissionBaptismCfg.sacrament = .baptism ∧
    M.greatCommissionBaptismCfg.isValid = true ∧
    M.greatCommissionBaptismCfg.isLicit = true ∧
    M.greatCommissionBaptismCfg.form.trinitarianInvocation = true ∧
    M.missionOriginatesInEternalTrinitarianLove ∧
    M.missionAimShareCommunionOfFatherSonSpirit ∧
    M.trinity.generates M.trinity.father M.trinity.son ∧
    M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit ∧
    M.universalSalvificWillUrgesTruthProclamation ∧
    M.missionaryCharityUrgeAct.isDeliberate = true ∧
    M.missionaryCharityUrgeAct.isIntegralGood = true ∧
    M.missionaryCharityUrgeAct.evaluateObjective = .morallyGood
  /--
  @provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
  @provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY
  @provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY
  @provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
  @provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
  @provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
  @provenance ccc_id=863 span=0..498 register=R3_DEONTIC
  @provenance ccc_id=864 span=0..465 register=R4_PASTORAL
  -/
  apostolicityAndPastoralLaws :
    M.threefoldApostolicFoundationDepositAndSuccession ∧
    M.ecclesial.marks.isApostolic = true ∧
    M.ecclesial.foundation.isValid = true ∧
    (∀ d : ApostolicDimension, M.apostolicDimensionActive d) ∧
    M.twelveApostlesContinueMissionFromFather ∧
    M.mandateAndPowerDerivedSolelyFromChrist ∧
    M.uniqueEyewitnessFoundationCannotBeTransmitted ∧
    M.ongoingPastoralMissionAppointedWithProvenSuccessors ∧
    (∀ a : ApostolicOfficeAspect, M.apostolicAspectActive a) ∧
    M.apostolicKindOf M.uniqueEyewitnessFoundation = .nonTransmissibleWitnessFoundation ∧
    M.apostolicKindOf M.transmissibleBishopOffice = .transmissiblePastoralSuccession ∧
    M.apostolicOrdersCfg.sacrament = .holyOrders ∧
    M.apostolicOrdersCfg.isValid = true ∧
    M.apostolicOrdersCfg.isLicit = true ∧
    M.permanentPetrineAndEpiscopalDivineInstitution ∧
    M.hearingOrDespisingBishopsReachesChristAndFather ∧
    M.wholeChurchApostolicViaOriginCommunionAndUniversalSending ∧
    M.everyChristianVocationEntailsBodyApostolate ∧
    M.apostolicKindOf M.universalLaityApostolate = .universalBaptismalApostolate ∧
    M.layApostolateAct.isDeliberate = true ∧
    M.layApostolateAct.isIntegralGood = true ∧
    M.layApostolateAct.evaluateObjective = .morallyGood ∧
    M.unityInvolvesClergyAndLaityAlike ∧
    M.ecumenicalHopeInChristPrayerFatherLoveSpiritPower ∧
    M.ecumenicalHopeLife.isActive = true ∧
    M.ecumenicalHopeLife.hope = true ∧
    M.ecumenicalHopeLife.charity = true ∧
    M.charityHeartAndMotiveForceOfAllVocations ∧
    M.charityHeartLife.isActive = true ∧
    M.charityHeartLife.charity = true ∧
    M.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
    M.saintsHopeEucharistCfg.sacrament = .eucharist ∧
    M.saintsHopeEucharistCfg.isValid = true ∧
    M.saintsHopeEucharistCfg.isFruitful = true ∧
    M.spiritPrincipalAgentLeadsKenoticMartyrWay ∧
    M.pilgrimCrossPenanceAct.isDeliberate = true ∧
    M.pilgrimCrossPenanceAct.isIntegralGood = true ∧
    M.pilgrimCrossPenanceAct.evaluateObjective = .morallyGood ∧
    M.missionRequiresPatienceInculturationAndDegrees ∧
    M.christianDivisionsHinderFullCatholicExpression ∧
    M.respectfulDialogueAct.isDeliberate = true ∧
    M.respectfulDialogueAct.isIntegralGood = true ∧
    M.respectfulDialogueAct.evaluateObjective = .morallyGood ∧
    M.apostolateEucharistCfg.sacrament = .eucharist ∧
    M.apostolateEucharistCfg.isValid = true ∧
    M.apostolateEucharistCfg.isLicit = true ∧
    M.apostolateEucharistCfg.isFruitful = true

/-! ### Locked *In Brief* Target Predicates (`B27: CCC 866..870`) -/

/-- @provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY -/
def InBrief866 (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.ecclesial.marks.isOne = true ∧
  M.trinity.son ≠ M.trinity.holySpirit ∧
  M.unityBaptismCfg.sacrament = .baptism ∧
  M.unityBaptismCfg.isValid = true ∧
  M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
  M.unityRootedInTrinityCrossAndSpiritSoul ∧
  M.unityBondActive .apostolicFaithProfession ∧
  M.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
  M.indefectibleUnitySubsistsYetCallsForIncrease ∧
  M.eph4OneHopeOvercomesAllDivisions

/-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
def InBrief867 (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.ecclesial.marks.isHoly = true ∧
  M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
  M.baptizedGraceLife.isActive = true ∧
  M.unfailingHolinessFromChristBridegroomAndSpirit ∧
  M.christSinlessWhileChurchClaspsSinnersInPenance ∧
  M.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
  M.inBlessedVirginAlreadyAllHolyPerfection ∧
  M.saintsHopeEucharistCfg.sacrament = .eucharist ∧
  M.mostHolyGodIsHerAuthor ∧
  M.sinlessOneMadeUpOfSinnersParadox

/-- @provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY -/
def InBrief868 (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.ecclesial.marks.isCatholic = true ∧
  M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
  M.catholicitySenseHolds .internalFullnessOfMeans ∧
  M.catholicitySenseHolds .universalHumanMission ∧
  M.fullnessOfFaithSacramentsAndApostolicMinistryPresent ∧
  M.fullnessOfMeansObtainedSolelyThroughCatholicChurch ∧
  M.sentToAllHumanityAcrossAllPlacesAndAges ∧
  M.universalSalvificWillUrgesTruthProclamation ∧
  M.missionOriginatesInEternalTrinitarianLove ∧
  M.trinity.generates M.trinity.father M.trinity.son ∧
  M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit

/-- @provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY -/
def InBrief869 (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.ecclesial.marks.isApostolic = true ∧
  M.ecclesial.foundation.builtOnTwelveApostles = true ∧
  M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
  M.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
  M.threefoldApostolicFoundationDepositAndSuccession ∧
  M.communionWithRomePresidingInCharityNecessary ∧
  M.permanentPetrineAndEpiscopalDivineInstitution ∧
  M.upheldInfalliblyInTruth

/-- @provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY -/
def InBrief870 (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.ecclesial.marks.allFourHold = true ∧
  M.fourMarksInseparableAndChristGivenThroughSpirit ∧
  M.soleChurchEntrustedToPeterSubsistsInCatholicChurch ∧
  M.genuineSanctifyingElementsOutsideVisibleConfines ∧
  M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
  M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
  M.ecclesial.hasRealSanctifyingElements M.ecclesial.separatedCommunity ∧
  M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_27` / `B27`: `CCC 866..870`).
-/
structure FourMarksOfChurchInBriefPredicates
    (M : CanonicalFourMarksOfChurchModel) : Prop where
  ib866 : InBrief866 M
  ib867 : InBrief867 M
  ib868 : InBrief868 M
  ib869 : InBrief869 M
  ib870 : InBrief870 M

/-! ## Section 3: Anti-Collapse, Sacramental, Deontic, & Pastoral Theorems -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
Trinitarian, analogical, Christological, and *subsistit in* anti-collapse theorem:
- `TrinitarianOntology` separates `father ≠ son ≠ holySpirit` under one indivisible Essence;
- `AnalogicalPredicationSystem` separates uncreated Holiness from finite pilgrim members (`823`);
- `EcclesialCommunion` proves *subsistit in*, blocks relativism/exclusivism, and rejects federalism.
-/
theorem adjudicated_fourMarks_trinitarian_analogical_and_subsistit
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    (M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
     M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit ∧
     ¬ (∀ x y : M.trinity.DivineHypostasis, x = y)) ∧
    (M.divineHolinessSource ≠ M.pilgrimMemberSubject ∧
     ¬ (∀ x : M.analogical.Entity,
         M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x)) ∧
    (M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
     M.ecclesial.hasRealSanctifyingElements M.ecclesial.separatedCommunity ∧
     ¬ M.ecclesial.hasFullnessOfMeans M.ecclesial.separatedCommunity ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     ¬ (∀ c : M.ecclesial.Community,
         M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c) ∧
     ¬ (∀ c : M.ecclesial.Community,
         M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.inVisiblePetrineCommunion c) ∧
     M.ecclesial.universalNotMereFederationOfLocals = true) := by
  have hk := hBody.kernelCoherence
  have htr := ousia_identity_does_not_collapse_hypostases M.trinity
  have hnonsol := no_hypostasis_one_element_collapse M.trinity
  have hsep := analogical_separates_creator_and_creature M.analogical
    hk.2.2.2.2.1 hk.2.2.2.2.2.1
  have hblk := analogical_blocks_univocal_leak M.analogical
    hk.2.2.2.2.1 hk.2.2.2.2.2.2.1
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  exact ⟨⟨htr.1, htr.2.2.1, htr.2.2.2.1, hnonsol⟩,
    ⟨hsep, hblk⟩,
    ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2, hrel.1, hrel.2,
     hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
Sacramental character, *ex opere operato* validity invariance across Baptism, Eucharist,
and Holy Orders, extraordinary implicit-desire witness (`847`), and fivefold concentric
relation-tier distinctness (`836..843`).
-/
theorem adjudicated_fourMarks_sacramental_and_relation_tiers
    (M : CanonicalFourMarksOfChurchModel)
    (hBody : CanonicalFourMarksOfChurchBody M) (g : Bool) :
    ((evaluateSacrament M.unityBaptismCfg).character.indelible = true ∧
     (evaluateSacrament M.unityOrdersCfg).character.indelible = true ∧
     (evaluateSacrament M.unityEucharistCfg).character.imprintsCharacter = false ∧
     ({ M.unityBaptismCfg with minister := { M.unityBaptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.unityEucharistCfg with minister := { M.unityEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.unityOrdersCfg with minister := { M.unityOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    (M.implicitDesireGrace.isSacrament = false ∧
     M.implicitDesireGrace.confersFruitsOfBaptism = true ∧
     M.tierKindOf M.catholicFullTier ≠ M.tierKindOf M.baptizedImperfectTier ∧
     M.tierKindOf M.baptizedImperfectTier ≠ M.tierKindOf M.jewishCovenantTier ∧
     M.tierKindOf M.jewishCovenantTier ≠ M.tierKindOf M.islamicAbrahamicTier ∧
     M.tierKindOf M.islamicAbrahamicTier ≠ M.tierKindOf M.otherReligionsTier) := by
  have hu := hBody.unityAndEcumenismLaws
  have hc := hBody.catholicityAndMissionLaws
  have hbSac := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbVal := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heSac := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heVal := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoSac := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoVal := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hchB := valid_baptism_imprints_indelible_nonrepeatable_character hbSac hbVal
  have hchO : (evaluateSacrament M.unityOrdersCfg).character.indelible = true := by
    simp [evaluateSacrament, hoVal, hoSac, SacramentKind.hasCharacter]
  have hchE : (evaluateSacrament M.unityEucharistCfg).character.imprintsCharacter = false := by
    simp [evaluateSacrament, heSac, SacramentKind.hasCharacter]
  have hinvB := valid_independent_of_minister_holiness M.unityBaptismCfg g
  rw [hbVal] at hinvB
  have hinvE := valid_independent_of_minister_holiness M.unityEucharistCfg g
  rw [heVal] at hinvE
  have hinvO := valid_independent_of_minister_holiness M.unityOrdersCfg g
  rw [hoVal] at hinvO
  have himpCan := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at himpCan
  have ht1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht3 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht4 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht5 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hne1 : M.tierKindOf M.catholicFullTier ≠ M.tierKindOf M.baptizedImperfectTier := by
    rw [ht1, ht2]; intro h; cases h
  have hne2 : M.tierKindOf M.baptizedImperfectTier ≠ M.tierKindOf M.jewishCovenantTier := by
    rw [ht2, ht3]; intro h; cases h
  have hne3 : M.tierKindOf M.jewishCovenantTier ≠ M.tierKindOf M.islamicAbrahamicTier := by
    rw [ht3, ht4]; intro h; cases h
  have hne4 : M.tierKindOf M.islamicAbrahamicTier ≠ M.tierKindOf M.otherReligionsTier := by
    rw [ht4, ht5]; intro h; cases h
  exact ⟨⟨hchB.2.1, hchO, hchE, hinvB, hinvE, hinvO⟩,
    ⟨himpCan.1.1.1, himpCan.1.1.2, hne1, hne2, hne3, hne4⟩⟩

/--
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
Unified `R3_DEONTIC`, *extra ecclesiam*, and eschatological theorem:
- Rejects rigorist and relativist readings of *extra ecclesiam*;
- Evaluates ecumenical renewal, charity persistence, sincere seeking, evangelization,
  and lay apostolate as `.morallyGood`;
- Evaluates schism, body-without-charity, idolatry, and knowing refusal (`.fullCulpability`)
  as `.morallyEvil`, while separating `bornIntoSeparationAct` into `.morallyEvil` + `.nonImputable`;
- Verifies eschatological non-universalism (`eschatology_blocks_resurrection_denial_and_mechanical_universalism`).
-/
theorem adjudicated_fourMarks_deontic_eens_and_eschatology
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    (¬ M.eensReadingHeld .rigoristExclusiveDamnation ∧
     ¬ M.eensReadingHeld .relativistIndifferentism ∧
     M.knowingRefusalAct.evaluateObjective = .morallyEvil ∧
     M.knowingRefusalAct.evaluateSubjectiveCulpability = .fullCulpability) ∧
    (M.bornIntoSeparationAct.evaluateObjective = .morallyEvil ∧
     M.bornIntoSeparationAct.evaluateSubjectiveCulpability = .nonImputable ∧
     M.sinfulDivisionAct.evaluateObjective = .morallyEvil ∧
     M.inBodyWithoutCharityAct.isIntegralGood = false ∧
     M.idolatryErrorAct.evaluateObjective = .morallyEvil) ∧
    (M.ecumenicalRenewalAct.evaluateObjective = .morallyGood ∧
     M.inculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood ∧
     M.evangelizeObligationAct.evaluateObjective = .morallyGood ∧
     M.missionaryCharityUrgeAct.evaluateObjective = .morallyGood ∧
     M.layApostolateAct.evaluateObjective = .morallyGood) ∧
    (M.eschatology.particularTiming ≠ M.eschatology.generalTiming ∧
     M.eschatology.godPredestinesNoneToHell = true ∧
     ¬ (∀ diesInGrace fullyPurified : Bool,
         (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
           .eternalBeatitudeHeaven)) := by
  have hk := hBody.kernelCoherence
  rcases hBody.unityAndEcumenismLaws with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, hSinDivDel, hSinDivObj, _, _, hBornDel, hBornObj, hBornIgn, hBornNon,
     _, _, _, _, _, _, _, _, _, _, _, _, hEcumGood⟩
  rcases hBody.catholicityAndMissionLaws with
    ⟨_, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _,
     _, _, _, hInBodyObj, _, _, _, _, _, _, _, _, _,
     _, hIdolDel, hIdolObj, _, _, _, _, _, hRej,
     hRefDel, hRefObj, hRefInv, _, hRefNone, _, _, _, _, _,
     _, _, _, _, _, _, hSeekGood, _, _, _,
     _, _, _, hEvGood, _, _, _, _, _,
     _, _, _, _, _, _, _, hMisGood⟩
  rcases hBody.apostolicityAndPastoralLaws with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLayGood,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hSchEv := intrinsic_evil_object_never_good M.sinfulDivisionAct hSinDivDel hSinDivObj
  have hBornSep := invincible_ignorance_separates_objective_from_subjective
    M.bornIntoSeparationAct hBornDel hBornObj hBornIgn hBornNon
  have hInBodyFail := good_end_and_consequences_cannot_redeem_intrinsic_evil
    M.inBodyWithoutCharityAct hInBodyObj
  have hIdolEv := intrinsic_evil_object_never_good M.idolatryErrorAct hIdolDel hIdolObj
  have hKnowEv := intrinsic_evil_object_never_good M.knowingRefusalAct hRefDel hRefObj
  have hKnowCulp : M.knowingRefusalAct.evaluateSubjectiveCulpability = .fullCulpability := by
    have hnoNeg :
        M.knowingRefusalAct.circumstances.any
          (fun c => c.responsibilityModifier == .negated) = false := by
      rw [List.any_eq_false]
      intro c hcMem
      have hcn := List.all_eq_true.mp hRefNone c hcMem
      cases hmod : c.responsibilityModifier <;> rw [hmod] at hcn
      · decide
      · exact absurd hcn (by decide)
      · exact absurd hcn (by decide)
    have hnoDim :
        M.knowingRefusalAct.circumstances.any
          (fun c => c.responsibilityModifier == .diminished) = false := by
      rw [List.any_eq_false]
      intro c hcMem
      have hcn := List.all_eq_true.mp hRefNone c hcMem
      cases hmod : c.responsibilityModifier <;> rw [hmod] at hcn
      · decide
      · exact absurd hcn (by decide)
      · exact absurd hcn (by decide)
    simp [MoralAct.evaluateSubjectiveCulpability, hKnowEv, hRefInv, hnoNeg, hnoDim]
    decide
  have hPart := particular_vs_final_judgment_distinct M.eschatology hk.2.2.2.1
  have hNoUniv := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    M.eschatology hk.2.2.2.1
  exact ⟨⟨hRej .rigoristExclusiveDamnation rfl, hRej .relativistIndifferentism rfl,
      hKnowEv, hKnowCulp⟩,
    ⟨hBornSep.1, hBornSep.2, hSchEv, hInBodyFail.1, hIdolEv⟩,
    ⟨hEcumGood, hSeekGood, hEvGood, hMisGood, hLayGood⟩,
    ⟨hPart.1, hNoUniv.2.2.2.2, hNoUniv.2.2.2.1⟩⟩

/-! ## Section 4: Direct Entailments (`868, 870`), Direct Cores, & Audited Bridge Entailments -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 866`: one Lord, one faith, one Baptism, one Body,
one Spirit, and unlosable unity growing in hope (`813, 815, 818, 820`).
-/
theorem body_directly_entails_inBrief866_core
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    M.ecclesial.marks.isOne = true ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.unityBaptismCfg.sacrament = .baptism ∧
    M.unityBaptismCfg.isValid = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.unityRootedInTrinityCrossAndSpiritSoul ∧
    M.unityBondActive .apostolicFaithProfession ∧
    M.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
    M.indefectibleUnitySubsistsYetCallsForIncrease := by
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hBody.kernelCoherence.2.2.1
  have hu := hBody.unityAndEcumenismLaws
  exact ⟨hmk.1,
    hu.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.1,
    hu.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.1 .apostolicFaithProfession,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
Entailment of `InBrief866` isolating `IP-1520` (`IP1520_Eph4OneHopeOvercomesDivisionsBridge`).
-/
theorem body_entails_inBrief866
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1520 : IP1520_Eph4OneHopeOvercomesDivisionsBridge M.trinity M.ecclesial M.unityBaptismCfg
      (M.indefectibleUnitySubsistsYetCallsForIncrease ∧
       M.ecumenicalHopeInChristPrayerFatherLoveSpiritPower)
      M.eph4OneHopeOvercomesAllDivisions) :
    InBrief866 M :=
  have hc := body_directly_entails_inBrief866_core M hBody
  have ha := hBody.apostolicityAndPastoralLaws
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2,
   hip1520.ecclesialUnityHopeToOvercomingAllDivisions
     hc.2.1 hc.1 hc.2.2.2.2.1 hc.2.2.1 hc.2.2.2.1
     ⟨hc.2.2.2.2.2.2.2.2,
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 867`: unfailing holiness from Bridegroom and Spirit,
sinless Christ embracing penitent sinners, saintly renewal, and Marian spotless perfection
(`823, 827..829`).
-/
theorem body_directly_entails_inBrief867_core
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    M.ecclesial.marks.isHoly = true ∧
    M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    M.baptizedGraceLife.isActive = true ∧
    M.unfailingHolinessFromChristBridegroomAndSpirit ∧
    M.christSinlessWhileChurchClaspsSinnersInPenance ∧
    M.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
    M.inBlessedVirginAlreadyAllHolyPerfection ∧
    M.saintsHopeEucharistCfg.sacrament = .eucharist := by
  have hh := hBody.holinessLaws
  have ha := hBody.apostolicityAndPastoralLaws
  exact ⟨hh.2.1,
    hh.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hh.2.2.1,
    hh.1,
    hh.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Entailment of `InBrief867` isolating both `IP-1521` (`IP1521_MostHolyGodAuthorBridge`,
Track B's stricter non-smoothing threshold) and `IP-1522`
(`IP1522_SinlessFromSinnersParadoxBridge`).
-/
theorem body_entails_inBrief867
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1521 : IP1521_MostHolyGodAuthorBridge M.ecclesial
      (M.unfailingHolinessFromChristBridegroomAndSpirit ∧ M.sanctifiedAndSanctifyingFullnessOfMeans)
      M.mostHolyGodIsHerAuthor)
    (hip1522 : IP1522_SinlessFromSinnersParadoxBridge M.ecclesial
      M.christSinlessWhileChurchClaspsSinnersInPenance
      M.sinlessOneMadeUpOfSinnersParadox) :
    InBrief867 M :=
  have hc := body_directly_entails_inBrief867_core M hBody
  have hh := hBody.holinessLaws
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
   hip1521.triuneSanctificationToMostHolyAuthor hc.1 ⟨hc.2.2.2.1, hh.2.2.2.2.1⟩,
   hip1522.penitentHolyChurchToAmbrosianParadox hc.1 hc.2.1 hc.2.2.2.2.1⟩

/--
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
Pure zero-bridge direct entailment of `InBrief868` (`100%` aligned across Track A and Track B)
from `CCC 816, 830..831, 850..851`.
-/
theorem body_directly_entails_inBrief868
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    InBrief868 M :=
  have hu := hBody.unityAndEcumenismLaws
  have hc := hBody.catholicityAndMissionLaws
  ⟨hc.2.1,
   M.ecclesial.catholicHasFullness,
   hc.1,
   hc.2.2.2.1,
   hc.2.2.1,
   hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 869`: twelve apostolic foundations, Petrine primacy,
collegial episcopal succession, apostolic deposit preservation, and Roman indefectibility
(`834, 857, 862`).
-/
theorem body_directly_entails_inBrief869_core
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    M.ecclesial.marks.isApostolic = true ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
    M.threefoldApostolicFoundationDepositAndSuccession ∧
    M.communionWithRomePresidingInCharityNecessary ∧
    M.permanentPetrineAndEpiscopalDivineInstitution := by
  have ha := hBody.apostolicityAndPastoralLaws
  have hc := hBody.catholicityAndMissionLaws
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hBody.kernelCoherence.2.2.1
  have hf := ha.2.2.1
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hf
  exact ⟨hmk.2.2.2.1, hf.1.1.1.1, hf.1.1.1.2, hf.1.1.2, hf.1.2,
    ha.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Entailment of `InBrief869` isolating `IP-1523` (`IP1523_InfalliblyUpheldInTruthBridge`).
-/
theorem body_entails_inBrief869
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1523 : IP1523_InfalliblyUpheldInTruthBridge M.ecclesial
      (M.communionWithRomePresidingInCharityNecessary ∧
       M.permanentPetrineAndEpiscopalDivineInstitution)
      M.upheldInfalliblyInTruth) :
    InBrief869 M :=
  have hc := body_directly_entails_inBrief869_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
   hip1523.apostolicDepositToInfallibleTruth
     hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
     ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Pure zero-bridge direct entailment of `InBrief870` (`100%` aligned across Track A and Track B)
from `CCC 811, 816, 819`.
-/
theorem body_directly_entails_inBrief870
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    InBrief870 M :=
  have hn := hBody.notesAndEschatologyLaws
  have hu := hBody.unityAndEcumenismLaws
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hBody.kernelCoherence.2.2.1
  ⟨hn.2.1,
   hn.1,
   hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hsub.1,
   hmk.2.2.2.2.1,
   hmk.2.2.2.2.2.1,
   hsub.2.1,
   hsub.2.2.2⟩

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `FourMarksOfChurchInBriefPredicates M`
(`B27: CCC 866..870`) from `CanonicalFourMarksOfChurchBody M` plus `IP-1520 .. IP-1523`.
-/
theorem body_entails_fourMarks_inBrief
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1520 : IP1520_Eph4OneHopeOvercomesDivisionsBridge M.trinity M.ecclesial M.unityBaptismCfg
      (M.indefectibleUnitySubsistsYetCallsForIncrease ∧
       M.ecumenicalHopeInChristPrayerFatherLoveSpiritPower)
      M.eph4OneHopeOvercomesAllDivisions)
    (hip1521 : IP1521_MostHolyGodAuthorBridge M.ecclesial
      (M.unfailingHolinessFromChristBridegroomAndSpirit ∧ M.sanctifiedAndSanctifyingFullnessOfMeans)
      M.mostHolyGodIsHerAuthor)
    (hip1522 : IP1522_SinlessFromSinnersParadoxBridge M.ecclesial
      M.christSinlessWhileChurchClaspsSinnersInPenance
      M.sinlessOneMadeUpOfSinnersParadox)
    (hip1523 : IP1523_InfalliblyUpheldInTruthBridge M.ecclesial
      (M.communionWithRomePresidingInCharityNecessary ∧
       M.permanentPetrineAndEpiscopalDivineInstitution)
      M.upheldInfalliblyInTruth) :
    FourMarksOfChurchInBriefPredicates M :=
  { ib866 := body_entails_inBrief866 M hBody hip1520
    ib867 := body_entails_inBrief867 M hBody hip1521 hip1522
    ib868 := body_directly_entails_inBrief868 M hBody
    ib869 := body_entails_inBrief869 M hBody hip1523
    ib870 := body_directly_entails_inBrief870 M hBody }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.FourMarksOfChurch.FourMarksBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    FourMarksBodyDoctrine where
  notes :=
    { ecclesial := M.ecclesial
      christology := M.christology
      eschatology := M.eschatology
      noteActive := M.noteActive
      fourMarksInseparableAndChristSpiritGiven :=
        ⟨hBody.kernelCoherence.2.2.1,
         hBody.notesAndEschatologyLaws.2.1,
         hBody.kernelCoherence.2.1,
         hBody.notesAndEschatologyLaws.2.2.1⟩
      marksNotSelfDerivedCalledToRealize := true
      faithDiscernsOriginReasonSeesCredibilitySign := true
      kingdomAlreadyPresentAndGrowingTowardParousia := true
      eschatologicalBrideAndTwelveFoundations :=
        ⟨hBody.kernelCoherence.2.2.2.1,
         hBody.notesAndEschatologyLaws.2.2.2.2.2.2.2.1,
         hBody.notesAndEschatologyLaws.2.2.2.2.2.2.2.2⟩ }
  unity :=
    { trinity := M.trinity
      ecclesial := M.ecclesial
      unityBaptismCfg := M.unityBaptismCfg
      unityEucharistCfg := M.unityEucharistCfg
      unityOrdersCfg := M.unityOrdersCfg
      separatedBaptismCfg := M.separatedBaptismCfg
      sinfulDivisionAct := M.sinfulDivisionAct
      bornIntoSeparationAct := M.bornIntoSeparationAct
      ecumenicalRenewalAct := M.ecumenicalRenewalAct
      ruptureDistinguished := M.ruptureDistinguished
      ecumenicalDuty := M.ecumenicalDuty
      trinitarianExemplarChristCrossAndSpiritSoul :=
        ⟨hBody.unityAndEcumenismLaws.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.1⟩
      unityEssentialToChurch := true
      richDiversityCompatibleWithUnity := true
      sinConstantlyThreatensUnity := true
      visibleBondsOfFaithSacramentsAndOrders :=
        ⟨hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      soleChurchSubsistsInPetrineCatholicCommunion :=
        ⟨hBody.kernelCoherence.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      historicalRiftsInvolvedMutualBlameAndSin :=
        ⟨hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      bornSeparatedExemptFromSinAndBaptizedBrothers :=
        ⟨hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      outsideElementsDerivePowerAndImpelToUnity :=
        hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      indefectibleUnitySubsistsYetCallsForIncrease := true
      allSevenEcumenicalDutiesRequired :=
        ⟨hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  holiness :=
    { ecclesial := M.ecclesial
      baptizedGraceLife := M.baptizedGraceLife
      universalHolinessAct := M.universalHolinessAct
      penanceRenewalAct := M.penanceRenewalAct
      unfailingHolinessFromChristBridegroomAndSpirit :=
        ⟨hBody.holinessLaws.2.1, hBody.holinessLaws.2.2.1, hBody.holinessLaws.2.2.2.1⟩
      sanctifiedAndSanctifyingFullnessOfMeans := true
      realYetImperfectEarthlySanctityUniversalCall :=
        ⟨hBody.holinessLaws.2.2.2.2.2.2.2.1,
         hBody.holinessLaws.2.2.2.2.2.2.2.2.1,
         hBody.holinessLaws.2.2.2.2.2.2.2.2.2.1⟩
      christSinlessWhileChurchClaspsSinnersInPenance :=
        ⟨hBody.holinessLaws.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.holinessLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.holinessLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.holinessLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      evenMinistersAcknowledgeSinfulness := true
      inBlessedVirginAlreadyAllHolyPerfection := true }
  catholicity :=
    { trinity := M.trinity
      ecclesial := M.ecclesial
      localEucharistCfg := M.localEucharistCfg
      particularBishopOrdersCfg := M.particularBishopOrdersCfg
      fullCommunionBaptismCfg := M.fullCommunionBaptismCfg
      nonCatholicBaptismCfg := M.nonCatholicBaptismCfg
      greatCommissionBaptismCfg := M.greatCommissionBaptismCfg
      implicitDesireGrace := M.implicitDesireGrace
      inBodyWithoutCharityAct := M.inBodyWithoutCharityAct
      idolatryErrorAct := M.idolatryErrorAct
      knowingRefusalAct := M.knowingRefusalAct
      inculpableIgnoranceSeekerAct := M.inculpableIgnoranceSeekerAct
      evangelizeObligationAct := M.evangelizeObligationAct
      missionaryCharityUrgeAct := M.missionaryCharityUrgeAct
      catholicitySenseHolds := M.catholicitySenseHolds
      circleRelated := M.circleRelated
      eensReadingHeld := M.eensReadingHeld
      internalFullnessFromPentecostToParousia :=
        ⟨hBody.catholicityAndMissionLaws.1, hBody.catholicityAndMissionLaws.2.1⟩
      universalMissionGatheringHumanityAsOnePeople :=
        hBody.catholicityAndMissionLaws.2.2.2.1
      universalChurchPresentInLocalEucharisticAssemblies :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.1⟩
      particularChurchInApostolicBishopCommunion :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      fullCatholicityViaCommunionWithChurchOfRome :=
        hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      notFederationOfLocalsRichRiteDiversity :=
        hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      allHumanityCalledOrOrderedToCatholicUnity :=
        hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      fullIncorporationBondsAndCharityPerseverance :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      imperfectBaptizedCommunionAndOrthodoxCloseness :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         rfl⟩
      orthodoxProfoundEucharisticProximity := true
      jewishPeopleIrrevocableCovenantAndGifts := true
      christiansAwaitReturnedLordVsHiddenMessiahWait := true
      muslimsAcknowledgeCreatorHoldAbrahamicFaith := true
      commonHumanOriginAndDestinyAcrossAllNations := true
      truthAndGoodnessAsPraeparatioEvangelica := true
      religiousErrorIdolatryAndDespairDisfigureImage :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      noahArkPrefiguresChurchReconciledWorld := true
      positiveExtraEcclesiamAndCulpableKnowingRefusal :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      invincibleIgnoranceSeekerMayAchieveSalvation :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hiddenDivineWaysPreserveEvangelizationDutyAndRight :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      greatCommissionUniversalSacramentAndTriuneBaptism :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      missionOriginatesInSonAndSpiritEternalMissions :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      universalSalvificWillUrgesTruthProclamation :=
        ⟨hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.catholicityAndMissionLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  apostolicity :=
    { ecclesial := M.ecclesial
      apostolicOrdersCfg := M.apostolicOrdersCfg
      layApostolateAct := M.layApostolateAct
      apostolateFreedom := M.missionFreedom
      dimensionActive := M.apostolicDimensionActive
      aspectActive := M.apostolicAspectActive
      threefoldApostolicityHolds :=
        ⟨hBody.apostolicityAndPastoralLaws.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.1⟩
      twelveApostlesContinueMissionFromFather := true
      mandateAndPowerDerivedSolelyFromChrist := true
      intransmissibleWitnessVsPermanentPastoralOffice :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.1, by intro h; cases h⟩
      testamentarySuccessionOfProvenShepherds :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      permanentPetrineAndEpiscopalDivineInstitution :=
        ⟨hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.unityAndEcumenismLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      christianVocationInherentlyApostolic :=
        ⟨hBody.kernelCoherence.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  pastoral :=
    { ecumenicalHopeLife := M.ecumenicalHopeLife
      charityHeartLife := M.charityHeartLife
      saintsHopeEucharistCfg := M.saintsHopeEucharistCfg
      apostolateEucharistCfg := M.apostolateEucharistCfg
      pilgrimCrossPenanceAct := M.pilgrimCrossPenanceAct
      respectfulDialogueAct := M.respectfulDialogueAct
      ecumenicalHopeSurpassesHumanPower :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      unityInvolvesClergyAndLaityAlike := true
      charityIsHeartDrivingAllMembers :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      canonizedSaintsSustainHopeAndRenewal :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      holinessIsHiddenSourceOfApostolicZeal := true
      spiritPrincipalAgentLeadsKenoticMartyrWay := true
      pilgrimPenanceAndCrossOvercomesWeakness :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      missionRequiresPatienceInculturationAndDegrees := true
      christianDivisionsHinderFullCatholicExpression := true
      dialogueDiscernsHiddenGraceAndPurifiesError :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      apostolicFruitfulnessFromUnionAndEucharisticCharity :=
        ⟨hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.apostolicityAndPastoralLaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  sharedEcclesialAlignment := ⟨rfl, rfl, rfl, rfl⟩
  sharedTrinityAlignment := rfl
  eph4OneHopeOvercomesAllDivisions := M.eph4OneHopeOvercomesAllDivisions
  sinlessOneMadeUpOfSinnersFormulation := M.sinlessOneMadeUpOfSinnersParadox
  upheldInfalliblyInTruthClause := M.upheldInfalliblyInTruth
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.FourMarksOfChurch.FourMarksBodyDoctrine` into
`CanonicalFourMarksOfChurchModel`. -/
def blindAToCanonical
    (B : FourMarksBodyDoctrine)
    (analogical : AnalogicalPredicationSystem)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (divineHolinessSource : analogical.Entity)
    (pilgrimMemberSubject : analogical.Entity)
    (humanConscience : ConscienceJudgment)
    (invincibleIgnoranceGrace : GraceGift)
    (apostolicCooperation : GraceFreeWillCooperation)
    (sacramentalChurchIntention : MinisterialIntention) :
    CanonicalFourMarksOfChurchModel where
  clusterNodes := adjFourMarksNodes
  r4Anchors := adjFourMarksPastoralAnchors
  pa822 := adjPa822
  pa826 := adjPa826
  pa828 := adjPa828
  pa852 := adjPa852
  pa853 := adjPa853
  pa854 := adjPa854
  pa855 := adjPa855
  pa856 := adjPa856
  pa864 := adjPa864
  typo822 := adjTypo822
  typo826 := adjTypo826
  typo864 := adjTypo864
  trinity := B.unity.trinity
  analogical := analogical
  creatorProfile := creatorProfile
  creatureProfile := creatureProfile
  divineHolinessSource := divineHolinessSource
  pilgrimMemberSubject := pilgrimMemberSubject
  christology := B.notes.christology
  ecclesial := B.notes.ecclesial
  eschatology := B.notes.eschatology
  humanConscience := humanConscience
  invincibleIgnoranceGrace := invincibleIgnoranceGrace
  baptizedGraceLife := B.holiness.baptizedGraceLife
  ecumenicalHopeLife := B.pastoral.ecumenicalHopeLife
  charityHeartLife := B.pastoral.charityHeartLife
  missionFreedom := B.apostolicity.apostolateFreedom
  apostolicCooperation := apostolicCooperation
  MarkCarrier := EcclesialNote
  oneCarrier := .one
  holyCarrier := .holy
  catholicCarrier := .catholic
  apostolicCarrier := .apostolic
  marksDistinct := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  CommunionTierCarrier := EcclesialRelationTier
  catholicFullTier := .catholicFullIncorporation
  baptizedImperfectTier := .baptizedImperfectCommunion
  jewishCovenantTier := .jewishIrrevocableCovenant
  islamicAbrahamicTier := .islamicAbrahamicAdoration
  otherReligionsTier := .otherReligionsSeekingUnknownGod
  tiersPairwiseDistinct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  tierKindOf := id
  ParticularChurchCarrier := Bool
  romanSee := true
  dioceseSee := false
  seesDistinct := by intro h; cases h
  ApostolicAspectCarrier := ApostolicOfficeDimension
  uniqueEyewitnessFoundation := .nonTransmissibleWitnessFoundation
  transmissibleBishopOffice := .transmissiblePastoralSuccession
  universalLaityApostolate := .universalBaptismalApostolate
  apostolicAspectsDistinct := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  apostolicKindOf := id
  SalvationCaseCarrier := SalvationNecessityCase
  knowingRefusalCase := .explicitRefusalWhileKnowing
  inculpableSeekingCase := .inculpableIgnoranceSincereSeeking
  salvationCasesDistinct := by intro h; cases h
  salvationCaseKindOf := id
  noteActive := B.notes.noteActive
  unityBondActive := fun
    | .charitySupremeBond => B.unity.unityEssentialToChurch = true
    | .apostolicFaithProfession => B.notes.ecclesial.marks.isOne = true
    | .commonSacramentalWorship => B.unity.unityEucharistCfg.isValid = true
    | .apostolicSuccessionOrders => B.unity.unityOrdersCfg.isValid = true
  ruptureDistinguished := B.unity.ruptureDistinguished
  ecumenicalDuty := B.unity.ecumenicalDuty
  sanctityModeActive := fun
    | .unfailingChristologicalSource => B.holiness.ecclesial.marks.isHoly = true
    | .pilgrimImperfectPenitent => B.holiness.universalHolinessAct.evaluateObjective = .morallyGood
    | .immaculateMarianPerfection => B.holiness.inBlessedVirginAlreadyAllHolyPerfection = true
  catholicitySenseHolds := B.catholicity.catholicitySenseHolds
  circleRelated := B.catholicity.circleRelated
  eensReadingHeld := B.catholicity.eensReadingHeld
  apostolicDimensionActive := B.apostolicity.dimensionActive
  apostolicAspectActive := B.apostolicity.aspectActive
  unityBaptismCfg := B.unity.unityBaptismCfg
  unityEucharistCfg := B.unity.unityEucharistCfg
  unityOrdersCfg := B.unity.unityOrdersCfg
  separatedBaptismCfg := B.unity.separatedBaptismCfg
  saintsHopeEucharistCfg := B.pastoral.saintsHopeEucharistCfg
  apostolateEucharistCfg := B.pastoral.apostolateEucharistCfg
  localEucharistCfg := B.catholicity.localEucharistCfg
  particularBishopOrdersCfg := B.catholicity.particularBishopOrdersCfg
  apostolicOrdersCfg := B.apostolicity.apostolicOrdersCfg
  fullCommunionBaptismCfg := B.catholicity.fullCommunionBaptismCfg
  nonCatholicBaptismCfg := B.catholicity.nonCatholicBaptismCfg
  greatCommissionBaptismCfg := B.catholicity.greatCommissionBaptismCfg
  sacramentalChurchIntention := sacramentalChurchIntention
  implicitDesireGrace := B.catholicity.implicitDesireGrace
  sinfulDivisionAct := B.unity.sinfulDivisionAct
  bornIntoSeparationAct := B.unity.bornIntoSeparationAct
  ecumenicalRenewalAct := B.unity.ecumenicalRenewalAct
  universalHolinessAct := B.holiness.universalHolinessAct
  penanceRenewalAct := B.holiness.penanceRenewalAct
  inBodyWithoutCharityAct := B.catholicity.inBodyWithoutCharityAct
  idolatryErrorAct := B.catholicity.idolatryErrorAct
  knowingRefusalAct := B.catholicity.knowingRefusalAct
  inculpableIgnoranceSeekerAct := B.catholicity.inculpableIgnoranceSeekerAct
  evangelizeObligationAct := B.catholicity.evangelizeObligationAct
  missionaryCharityUrgeAct := B.catholicity.missionaryCharityUrgeAct
  pilgrimCrossPenanceAct := B.pastoral.pilgrimCrossPenanceAct
  respectfulDialogueAct := B.pastoral.respectfulDialogueAct
  layApostolateAct := B.apostolicity.layApostolateAct
  fourMarksInseparableAndChristGivenThroughSpirit :=
    B.notes.ecclesial.marks.allFourHold = true ∧ B.notes.christology.isCanonical = true
  marksNotSelfDerivedCalledToRealize := B.notes.marksNotSelfDerivedCalledToRealize = true
  faithDiscernsOriginReasonSeesCredibilitySign := B.notes.faithDiscernsOriginReasonSeesCredibilitySign = true
  kingdomAlreadyPresentAndGrowingTowardParousia := B.notes.kingdomAlreadyPresentAndGrowingTowardParousia = true
  ultimateIdentityOfFourMarksInEschatologicalKingdom := B.notes.eschatology.newHeavensAndNewEarth = true
  unityRootedInTrinityCrossAndSpiritSoul :=
    B.unity.trinity.son ≠ B.unity.trinity.holySpirit ∧
    B.unity.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  unityEssentialToChurch := B.unity.unityEssentialToChurch = true
  richDiversityCompatibleWithUnity := B.unity.richDiversityCompatibleWithUnity = true
  sinConstantlyThreatensUnity := B.unity.sinConstantlyThreatensUnity = true
  soleChurchEntrustedToPeterSubsistsInCatholicChurch :=
    B.notes.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.notes.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  fullnessOfMeansObtainedSolelyThroughCatholicChurch :=
    B.notes.ecclesial.hasFullnessOfMeans B.notes.ecclesial.catholicChurch
  historicalRiftsInvolvedMutualBlameAndSin := B.unity.sinfulDivisionAct.isDeliberate = true
  descendantsNotChargedWithSeparationSin :=
    B.unity.bornIntoSeparationAct.conscience.invincibleIgnorance = true
  justifiedByFaithAndBaptismRecognizedAsBrothers := B.unity.separatedBaptismCfg.isValid = true
  genuineSanctifyingElementsOutsideVisibleConfines :=
    B.notes.ecclesial.hasRealSanctifyingElements B.notes.ecclesial.separatedCommunity
  outsideElementsDerivePowerFromCatholicFullness :=
    B.notes.ecclesial.elementsDerivePowerFromFullness = true
  indefectibleUnitySubsistsYetCallsForIncrease :=
    B.unity.indefectibleUnitySubsistsYetCallsForIncrease = true
  christHighPriestlyPrayerUrgesUnityRecovery :=
    B.unity.indefectibleUnitySubsistsYetCallsForIncrease = true
  spiritualEcumenismConversionAndCommonPrayerSoul :=
    B.unity.ecumenicalRenewalAct.evaluateObjective = .morallyGood
  unfailingHolinessFromChristBridegroomAndSpirit :=
    B.holiness.ecclesial.marks.isHoly = true ∧ B.holiness.baptizedGraceLife.isActive = true
  sanctifiedAndSanctifyingFullnessOfMeans :=
    B.holiness.sanctifiedAndSanctifyingFullnessOfMeans = true
  realYetImperfectEarthlySanctityUniversalCall :=
    B.holiness.universalHolinessAct.evaluateObjective = .morallyGood
  christSinlessWhileChurchClaspsSinnersInPenance :=
    B.holiness.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    B.holiness.penanceRenewalAct.evaluateObjective = .morallyGood
  wheatAndTaresMixedInMembersUntilEndOfTime :=
    B.notes.eschatology.isCanonical = true
  evenMinistersAcknowledgeSinfulness := B.holiness.evenMinistersAcknowledgeSinfulness = true
  inBlessedVirginAlreadyAllHolyPerfection := B.holiness.inBlessedVirginAlreadyAllHolyPerfection = true
  fullnessOfFaithSacramentsAndApostolicMinistryPresent :=
    B.catholicity.catholicitySenseHolds .internalFullnessOfMeans
  sentToAllHumanityAcrossAllPlacesAndAges :=
    B.catholicity.catholicitySenseHolds .universalHumanMission
  presentInLegitimateLocalEucharisticAssemblies :=
    B.catholicity.localEucharistCfg.isValid = true
  particularChurchInApostolicBishopCommunion :=
    B.catholicity.particularBishopOrdersCfg.isValid = true
  communionWithRomePresidingInCharityNecessary :=
    B.notes.ecclesial.foundation.petrinePrimacyAndSuccession = true
  notFederationOfLocalsRichRiteDiversity :=
    B.notes.ecclesial.universalNotMereFederationOfLocals = true
  fullIncorporationBondsAndCharityPerseverance :=
    B.catholicity.fullCommunionBaptismCfg.isValid = true
  inBodyNotInHeartFailsSalvation :=
    B.catholicity.inBodyWithoutCharityAct.object.isIntrinsicallyDisordered = true
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity :=
    B.catholicity.orthodoxProfoundEucharisticProximity = true
  jewishPeopleIrrevocableCovenantAndGifts :=
    B.catholicity.jewishPeopleIrrevocableCovenantAndGifts = true
  jewishResponseToOldCovenantDistinctFromOtherReligions :=
    B.catholicity.jewishPeopleIrrevocableCovenantAndGifts = true
  christiansAwaitReturnedLordVsHiddenMessiahWait :=
    B.catholicity.christiansAwaitReturnedLordVsHiddenMessiahWait = true
  muslimsAcknowledgeCreatorHoldAbrahamicFaith :=
    B.catholicity.muslimsAcknowledgeCreatorHoldAbrahamicFaith = true
  commonHumanOriginAndDestinyAcrossAllNations :=
    B.catholicity.commonHumanOriginAndDestinyAcrossAllNations = true
  truthAndGoodnessAsPraeparatioEvangelica :=
    B.catholicity.truthAndGoodnessAsPraeparatioEvangelica = true
  humanReligiousErrorsDisfigureImagoAndRiskDespair :=
    B.catholicity.idolatryErrorAct.object.isIntrinsicallyDisordered = true
  noahArkPrefiguresChurchReconciledWorld :=
    B.catholicity.noahArkPrefiguresChurchReconciledWorld = true
  salvationThroughChristHeadAndChurchBodyViaBaptism :=
    B.catholicity.eensReadingHeld .positiveChristBodyMediation
  knowingRefusalPrecludesSalvation :=
    B.catholicity.knowingRefusalAct.object.isIntrinsicallyDisordered = true
  inculpableIgnoranceSeekerMayAchieveSalvation :=
    B.catholicity.implicitDesireGrace.isCanonical = true
  hiddenDivineWaysPreserveEvangelizationDutyAndRight :=
    B.catholicity.evangelizeObligationAct.evaluateObjective = .morallyGood
  greatCommissionUniversalSacramentAndTriuneBaptism :=
    B.catholicity.greatCommissionBaptismCfg.form.trinitarianInvocation = true
  missionOriginatesInEternalTrinitarianLove :=
    B.unity.trinity.generates B.unity.trinity.father B.unity.trinity.son ∧
    B.unity.trinity.spirates B.unity.trinity.father B.unity.trinity.son B.unity.trinity.holySpirit
  missionAimShareCommunionOfFatherSonSpirit :=
    B.unity.trinity.spirates B.unity.trinity.father B.unity.trinity.son B.unity.trinity.holySpirit
  universalSalvificWillUrgesTruthProclamation :=
    B.catholicity.missionaryCharityUrgeAct.evaluateObjective = .morallyGood
  threefoldApostolicFoundationDepositAndSuccession :=
    B.notes.ecclesial.marks.isApostolic = true ∧ B.notes.ecclesial.foundation.isValid = true
  twelveApostlesContinueMissionFromFather :=
    B.apostolicity.twelveApostlesContinueMissionFromFather = true
  mandateAndPowerDerivedSolelyFromChrist :=
    B.apostolicity.mandateAndPowerDerivedSolelyFromChrist = true
  uniqueEyewitnessFoundationCannotBeTransmitted :=
    B.apostolicity.aspectActive .intransmissibleWitness
  ongoingPastoralMissionAppointedWithProvenSuccessors :=
    B.apostolicity.aspectActive .permanentPastoralOffice
  permanentPetrineAndEpiscopalDivineInstitution :=
    B.notes.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    B.notes.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  hearingOrDespisingBishopsReachesChristAndFather :=
    B.notes.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  wholeChurchApostolicViaOriginCommunionAndUniversalSending :=
    B.apostolicity.layApostolateAct.evaluateObjective = .morallyGood
  everyChristianVocationEntailsBodyApostolate :=
    B.apostolicity.layApostolateAct.evaluateObjective = .morallyGood
  unityInvolvesClergyAndLaityAlike := B.pastoral.unityInvolvesClergyAndLaityAlike = true
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower :=
    B.pastoral.ecumenicalHopeLife.isActive = true ∧ B.pastoral.ecumenicalHopeLife.hope = true
  charityHeartAndMotiveForceOfAllVocations :=
    B.pastoral.charityHeartLife.isActive = true ∧ B.pastoral.charityHeartLife.charity = true
  canonizedSaintsSourceOfRenewalAndApostolicMeasure :=
    B.pastoral.saintsHopeEucharistCfg.sacrament = .eucharist ∧
    B.pastoral.saintsHopeEucharistCfg.isFruitful = true
  spiritPrincipalAgentLeadsKenoticMartyrWay :=
    B.pastoral.spiritPrincipalAgentLeadsKenoticMartyrWay = true
  missionRequiresPatienceInculturationAndDegrees :=
    B.pastoral.missionRequiresPatienceInculturationAndDegrees = true
  christianDivisionsHinderFullCatholicExpression :=
    B.pastoral.christianDivisionsHinderFullCatholicExpression = true
  eph4OneHopeOvercomesAllDivisions := B.eph4OneHopeOvercomesAllDivisions
  mostHolyGodIsHerAuthor :=
    B.holiness.ecclesial.marks.isHoly = true ∧
    B.holiness.baptizedGraceLife.isActive = true
  sinlessOneMadeUpOfSinnersParadox := B.sinlessOneMadeUpOfSinnersFormulation
  upheldInfalliblyInTruth := B.upheldInfalliblyInTruthClause

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
Blind Track A (`FourMarksBodyDoctrine`) lifts cleanly into
`CanonicalFourMarksOfChurchBody` when enriched with Track B's
`AnalogicalPredicationSystem` (`823`), `GraceFreeWillCooperation` (`851`),
`inculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood` (`847`),
`unityBaptismCfg` / `unityEucharistCfg` / `unityOrdersCfg` canonical attributes
(`815, 818`), `christology.trinity` alignment, and `christology.humanSpec.likeUsExceptSin`.
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (B : FourMarksBodyDoctrine)
    (analogical : AnalogicalPredicationSystem)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (divineHolinessSource : analogical.Entity)
    (pilgrimMemberSubject : analogical.Entity)
    (humanConscience : ConscienceJudgment)
    (invincibleIgnoranceGrace : GraceGift)
    (apostolicCooperation : GraceFreeWillCooperation)
    (sacramentalChurchIntention : MinisterialIntention)
    (hKernelEnrich :
      B.notes.christology.trinity = B.unity.trinity ∧
      analogical.isCreator divineHolinessSource ∧
      analogical.isCreature pilgrimMemberSubject ∧
      analogical.analogicallyGood divineHolinessSource ∧
      apostolicCooperation.isAuthenticMerit = true ∧
      sacramentalChurchIntention.isSufficient = true ∧
      humanConscience.invincibleIgnorance = true ∧
      humanConscience.culpableNegligence = false ∧
      humanConscience.followsJudgmentInGoodFaith = true ∧
      invincibleIgnoranceGrace.gratuitouslyGiven = true)
    (hSacrDeonticEnrich :
      B.unity.unityBaptismCfg.isLicit = true ∧
      B.unity.unityBaptismCfg.isFruitful = true ∧
      B.unity.unityBaptismCfg.form.trinitarianInvocation = true ∧
      B.unity.unityEucharistCfg.isFruitful = true ∧
      B.unity.unityOrdersCfg.minister.role = .bishop ∧
      B.unity.unityOrdersCfg.minister.hasCanonicalJurisdictionOrNecessity = true ∧
      B.notes.christology.humanSpec.likeUsExceptSin = true ∧
      B.catholicity.inculpableIgnoranceSeekerAct.isDeliberate = true ∧
      B.catholicity.inculpableIgnoranceSeekerAct.isIntegralGood = true ∧
      B.catholicity.inculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood) :
    CanonicalFourMarksOfChurchBody
      (blindAToCanonical B analogical creatorProfile creatureProfile
        divineHolinessSource pilgrimMemberSubject humanConscience
        invincibleIgnoranceGrace apostolicCooperation sacramentalChurchIntention) := by
  have hfl := B.bodyFlagsHold
  have hno := B.notes.fourMarksInseparableAndChristSpiritGiven
  have hes := B.notes.eschatologicalBrideAndTwelveFoundations
  have htr := B.unity.trinitarianExemplarChristCrossAndSpiritSoul
  have hvis := B.unity.visibleBondsOfFaithSacramentsAndOrders
  have hsub := B.unity.soleChurchSubsistsInPetrineCatholicCommunion
  have hrif := B.unity.historicalRiftsInvolvedMutualBlameAndSin
  have hbor := B.unity.bornSeparatedExemptFromSinAndBaptizedBrothers
  have hecu := B.unity.allSevenEcumenicalDutiesRequired
  have hunf := B.holiness.unfailingHolinessFromChristBridegroomAndSpirit
  have hrea := B.holiness.realYetImperfectEarthlySanctityUniversalCall
  have hchr := B.holiness.christSinlessWhileChurchClaspsSinnersInPenance
  have hint := B.catholicity.internalFullnessFromPentecostToParousia
  have hloc := B.catholicity.universalChurchPresentInLocalEucharisticAssemblies
  have hpar := B.catholicity.particularChurchInApostolicBishopCommunion
  have hful := B.catholicity.fullIncorporationBondsAndCharityPerseverance
  have himp := B.catholicity.imperfectBaptizedCommunionAndOrthodoxCloseness
  have hidl := B.catholicity.religiousErrorIdolatryAndDespairDisfigureImage
  have heen := B.catholicity.positiveExtraEcclesiamAndCulpableKnowingRefusal
  have hign := B.catholicity.invincibleIgnoranceSeekerMayAchieveSalvation
  have hevg := B.catholicity.hiddenDivineWaysPreserveEvangelizationDutyAndRight
  have hgrc := B.catholicity.greatCommissionUniversalSacramentAndTriuneBaptism
  have hmis := B.catholicity.missionOriginatesInSonAndSpiritEternalMissions
  have hmch := B.catholicity.universalSalvificWillUrgesTruthProclamation
  have hap3 := B.apostolicity.threefoldApostolicityHolds
  have hasp := B.apostolicity.intransmissibleWitnessVsPermanentPastoralOffice
  have hord := B.apostolicity.testamentarySuccessionOfProvenShepherds
  have hlay := B.apostolicity.christianVocationInherentlyApostolic
  have heho := B.pastoral.ecumenicalHopeSurpassesHumanPower
  have hcha := B.pastoral.charityIsHeartDrivingAllMembers
  have hsan := B.pastoral.canonizedSaintsSustainHopeAndRenewal
  have hpen := B.pastoral.pilgrimPenanceAndCrossOvercomesWeakness
  have hdia := B.pastoral.dialogueDiscernsHiddenGraceAndPurifiesError
  have hapo := B.pastoral.apostolicFruitfulnessFromUnionAndEucharisticCharity
  have hSharedEc := B.sharedEcclesialAlignment
  have hSharedTr := B.sharedTrinityAlignment
  have hOus := B.unity.trinity.threeDistinctHypostases
  have hIsOne := (ecclesial_four_marks_and_petrine_foundation B.notes.ecclesial hno.1).1
  have hHolyEq : B.holiness.ecclesial = B.notes.ecclesial := hSharedEc.2.1
  have hCatEq : B.catholicity.ecclesial = B.notes.ecclesial := hSharedEc.2.2.1
  have hApoEq : B.apostolicity.ecclesial = B.notes.ecclesial := hSharedEc.2.2.2
  have hUniEq : B.unity.ecclesial = B.notes.ecclesial := hSharedEc.1
  exact
    { nodesAndAnchorsMatch :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      kernelCoherence :=
        ⟨hKernelEnrich.1, hno.2.2.1, hno.1, hes.1,
         hKernelEnrich.2.1, hKernelEnrich.2.2.1, hKernelEnrich.2.2.2.1,
         hKernelEnrich.2.2.2.2.1, hlay.1, hKernelEnrich.2.2.2.2.2.1⟩
      notesAndEschatologyLaws :=
        ⟨⟨hno.2.1, hno.2.2.1⟩, hno.2.1, hno.2.2.2,
         hfl.1, hfl.2.1, hfl.2.2.1, hes.2.1, hes.2.1, hes.2.2⟩
      unityAndEcumenismLaws :=
        ⟨⟨htr.2.2.1, hUniEq ▸ htr.2.2.2.2⟩,
         htr.1, B.unity.trinity.fatherIsGod, B.unity.trinity.sonIsGod, B.unity.trinity.spiritIsGod,
         htr.2.1, htr.2.2.1, htr.2.2.2.1,
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact htr.2.2.2.2),
         hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2.1,
         (fun b => by
           cases b
           · exact hfl.2.2.2.1
           · exact hIsOne
           · exact hvis.2.2.2.1
           · exact hvis.2.2.2.2.2.2.1),
         hvis.1, hvis.2.1, hSacrDeonticEnrich.1, hSacrDeonticEnrich.2.1,
         hSacrDeonticEnrich.2.2.1,
         hvis.2.2.1, hvis.2.2.2.1, hvis.2.2.2.2.1, hSacrDeonticEnrich.2.2.2.1,
         hvis.2.2.2.2.2.1, hvis.2.2.2.2.2.2.1, hvis.2.2.2.2.2.2.2,
         hSacrDeonticEnrich.2.2.2.2.1, hSacrDeonticEnrich.2.2.2.2.2.1,
         ⟨hUniEq ▸ hsub.2.1, hUniEq ▸ hsub.2.2⟩,
         B.notes.ecclesial.catholicHasFullness,
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact hsub.2.1),
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact hsub.2.2),
         hrif.2.1, hrif.1, hrif.2.1, hrif.2.2,
         hbor.2.2.1, hbor.2.2.2.2.2.1,
         hbor.1, hbor.2.1, hbor.2.2.1, hbor.2.2.2.1,
         hbor.2.2.2.2.1, hbor.2.2.2.2.2.1, hbor.2.2.2.2.2.2,
         B.notes.ecclesial.outsideElementsReal,
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact B.unity.outsideElementsDerivePowerAndImpelToUnity),
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact B.unity.outsideElementsDerivePowerAndImpelToUnity),
         hfl.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.1,
         hecu.1, hecu.2.2.2, hecu.2.1, hecu.2.2.1, hecu.2.2.2⟩
      holinessLaws :=
        ⟨⟨hunf.1, hunf.2.1⟩,
         (by dsimp only [blindAToCanonical]; rw [← hHolyEq]; exact hunf.1),
         hunf.2.1, hunf.2.2, hfl.2.2.2.2.2.2.2.1,
         hrea.2.2,
         (fun m => by
           cases m
           · exact hunf.1
           · exact hrea.2.2
           · exact hfl.2.2.2.2.2.2.2.2.2.1),
         hrea.1, hrea.2.1, hrea.2.2,
         ⟨hchr.1, hchr.2.2.2⟩, hes.1,
         (by dsimp only [blindAToCanonical]; rw [← hHolyEq]; exact hchr.1),
         hSacrDeonticEnrich.2.2.2.2.2.2.1,
         hchr.2.1, hchr.2.2.1, hchr.2.2.2,
         hfl.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.1⟩
      catholicityAndMissionLaws :=
        ⟨hint.1,
         (by dsimp only [blindAToCanonical]; rw [← hCatEq]; exact hint.2),
         hint.1, B.catholicity.universalMissionGatheringHumanityAsOnePeople,
         B.catholicity.universalMissionGatheringHumanityAsOnePeople,
         hloc.2.1, hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2,
         hpar.2.1, hpar.1, hpar.2.1, hpar.2.2,
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact hsub.2.1),
         (by dsimp only [blindAToCanonical]; rw [← hCatEq]; exact B.catholicity.notFederationOfLocalsRichRiteDiversity),
         (by dsimp only [blindAToCanonical]; rw [← hCatEq]; exact B.catholicity.notFederationOfLocalsRichRiteDiversity),
         B.catholicity.allHumanityCalledOrOrderedToCatholicUnity,
         rfl, rfl, rfl, rfl, rfl,
         hful.2.1, hful.2.2.2, hful.1, hful.2.1, hful.2.2.1, hful.2.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.1, himp.1, himp.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hidl.2, hidl.1, hidl.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         heen.1, heen.2.2.2.1, rfl, heen.1, heen.2.1,
         heen.2.2.1, heen.2.2.2.1, heen.2.2.2.2.1, heen.2.2.2.2.2.1, heen.2.2.2.2.2.2,
         hign.2.1, rfl,
         (by dsimp only [blindAToCanonical]; rw [← hCatEq]; exact hign.1),
         hign.2.1, hign.2.2.1,
         hKernelEnrich.2.2.2.2.2.2.1, hKernelEnrich.2.2.2.2.2.2.2.1,
         hKernelEnrich.2.2.2.2.2.2.2.2.1, hKernelEnrich.2.2.2.2.2.2.2.2.2,
         hSacrDeonticEnrich.2.2.2.2.2.2.2.1,
         hSacrDeonticEnrich.2.2.2.2.2.2.2.2.1,
         hSacrDeonticEnrich.2.2.2.2.2.2.2.2.2,
         hign.2.2.2.1, hign.2.2.2.2.1, hign.2.2.2.2.2,
         hevg.2.2, hevg.1, hevg.2.1, hevg.2.2,
         hgrc.2.2.2, hgrc.1, hgrc.2.1, hgrc.2.2.1, hgrc.2.2.2,
         ⟨hSharedTr ▸ hmis.1, hSharedTr ▸ hmis.2⟩,
         (by dsimp only [blindAToCanonical]; rw [← hSharedTr]; exact hmis.2),
         (by dsimp only [blindAToCanonical]; rw [← hSharedTr]; exact hmis.1),
         (by dsimp only [blindAToCanonical]; rw [← hSharedTr]; exact hmis.2),
         hmch.2.2, hmch.1, hmch.2.1, hmch.2.2⟩
      apostolicityAndPastoralLaws :=
        ⟨⟨hApoEq ▸ hap3.1, hApoEq ▸ hap3.2.1⟩,
         (by dsimp only [blindAToCanonical]; rw [← hApoEq]; exact hap3.1),
         (by dsimp only [blindAToCanonical]; rw [← hApoEq]; exact hap3.2.1),
         hap3.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hasp.1 .intransmissibleWitness, hasp.1 .permanentPastoralOffice,
         hasp.1, rfl, rfl,
         hord.1, hord.2.1, hord.2.2,
         ⟨hUniEq ▸ hsub.2.1, hUniEq ▸ hsub.2.2⟩,
         (by dsimp only [blindAToCanonical]; rw [← hUniEq]; exact hsub.2.2),
         hlay.2.2.2, hlay.2.2.2, rfl,
         hlay.2.1, hlay.2.2.1, hlay.2.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         ⟨heho.1, heho.2.1⟩, heho.1, heho.2.1, heho.2.2,
         ⟨hcha.1, hcha.2⟩, hcha.1, hcha.2,
         ⟨hsan.1, hsan.2.2⟩, hsan.1, hsan.2.1, hsan.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hpen.1, hpen.2.1, hpen.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hdia.1, hdia.2.1, hdia.2.2,
         hapo.1, hapo.2.1, hapo.2.2.1, hapo.2.2.2⟩ }

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Project `(M, hBody)` into `FormalCCC.BlindB.Pillar1.FourMarksOfChurch.FourMarksSystem`.
-/
def toBlindBSystem
    (M : CanonicalFourMarksOfChurchModel) (_hBody : CanonicalFourMarksOfChurchBody M) :
    FourMarksSystem where
  trinity := M.trinity
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineHolinessSource := M.divineHolinessSource
  pilgrimMemberSubject := M.pilgrimMemberSubject
  hypostatic := M.christology
  ecclesial := M.ecclesial
  eschatological := M.eschatology
  humanConscience := M.humanConscience
  invincibleIgnoranceGrace := M.invincibleIgnoranceGrace
  ecclesialLife := M.baptizedGraceLife
  missionFreedom := M.missionFreedom
  apostolicCooperation := M.apostolicCooperation
  baptismBondConfig := M.unityBaptismCfg
  eucharistCommunionConfig := M.unityEucharistCfg
  holyOrdersSuccessionConfig := M.unityOrdersCfg
  sacramentalChurchIntention := M.sacramentalChurchIntention
  extraordinarySalvationWitness := M.implicitDesireGrace
  schismHeresyRuptureObject := M.sinfulDivisionAct.object
  schismRuptureAct := M.sinfulDivisionAct
  inculpableBornSeparatedAct :=
    { M.bornIntoSeparationAct with object := M.sinfulDivisionAct.object }
  ecumenicalRenewalAct := M.ecumenicalRenewalAct
  charityPersistenceAct := M.universalHolinessAct
  knowinglyRefusingChurchObject := M.knowingRefusalAct.object
  knowinglyRefusingChurchAct := M.knowingRefusalAct
  sincereInvincibleSeekerAct := M.inculpableIgnoranceSeekerAct
  evangelizingMissionAct := M.evangelizeObligationAct
  clusterNodes := M.clusterNodes
  r4Anchors := M.r4Anchors
  MarkCarrier := M.MarkCarrier
  oneCarrier := M.oneCarrier
  holyCarrier := M.holyCarrier
  catholicCarrier := M.catholicCarrier
  apostolicCarrier := M.apostolicCarrier
  marksDistinct := M.marksDistinct
  CommunionTierCarrier := M.CommunionTierCarrier
  catholicFullTier := M.catholicFullTier
  baptizedImperfectTier := M.baptizedImperfectTier
  jewishCovenantTier := M.jewishCovenantTier
  islamicAbrahamicTier := M.islamicAbrahamicTier
  otherReligionsTier := M.otherReligionsTier
  tiersPairwiseDistinct := M.tiersPairwiseDistinct
  tierKindOf := M.tierKindOf
  ParticularChurchCarrier := M.ParticularChurchCarrier
  romanSee := M.romanSee
  dioceseSee := M.dioceseSee
  seesDistinct := M.seesDistinct
  ApostolicAspectCarrier := M.ApostolicAspectCarrier
  uniqueEyewitnessFoundation := M.uniqueEyewitnessFoundation
  transmissibleBishopOffice := M.transmissibleBishopOffice
  universalLaityApostolate := M.universalLaityApostolate
  apostolicAspectsDistinct := M.apostolicAspectsDistinct
  apostolicKindOf := M.apostolicKindOf
  SalvationCaseCarrier := M.SalvationCaseCarrier
  knowingRefusalCase := M.knowingRefusalCase
  inculpableSeekingCase := M.inculpableSeekingCase
  salvationCasesDistinct := M.salvationCasesDistinct
  salvationCaseKindOf := M.salvationCaseKindOf
  fourMarksInseparableAndChristGivenThroughSpirit :=
    M.fourMarksInseparableAndChristGivenThroughSpirit ∧ M.ecclesial.marks.allFourHold = true
  fourMarksCalledToRealization := M.marksNotSelfDerivedCalledToRealize
  recognizedByFaithYetHistoricallyIrrefutableWitness := M.faithDiscernsOriginReasonSeesCredibilitySign
  unityRootedInTrinityCrossAndSpiritSoul :=
    M.unityRootedInTrinityCrossAndSpiritSoul ∧
    M.ecclesial.marks.isOne = true ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.unityBaptismCfg.sacrament = .baptism ∧
    M.unityBaptismCfg.isValid = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  unityEmbracesDiversePeoplesGiftsAndParticularTraditions := M.richDiversityCompatibleWithUnity
  sinConstantlyThreatensGiftOfUnity := M.sinConstantlyThreatensUnity
  allFourUnityBondsActive := M.unityBondActive
  soleChurchEntrustedToPeterSubsistsInCatholicChurch :=
    M.soleChurchEntrustedToPeterSubsistsInCatholicChurch ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  fullnessOfMeansObtainedSolelyThroughCatholicChurch :=
    M.fullnessOfMeansObtainedSolelyThroughCatholicChurch ∧
    M.ecclesial.marks.isCatholic = true ∧
    M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
    M.catholicitySenseHolds .internalFullnessOfMeans
  historicalRiftsInvolveHumanSinAndOftenMutualBlame := M.historicalRiftsInvolvedMutualBlameAndSin
  ruptureSpeciesDistinguished := fun sp => M.ruptureDistinguished (ruptureBToA sp)
  descendantsNotChargedWithSeparationSin := M.descendantsNotChargedWithSeparationSin
  justifiedByFaithAndBaptismRecognizedAsBrothers := M.justifiedByFaithAndBaptismRecognizedAsBrothers
  genuineSanctifyingElementsOutsideVisibleConfines :=
    M.genuineSanctifyingElementsOutsideVisibleConfines ∧
    M.ecclesial.hasRealSanctifyingElements M.ecclesial.separatedCommunity ∧
    M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity
  outsideElementsDerivePowerFromCatholicFullness := M.outsideElementsDerivePowerFromCatholicFullness
  unlosableUnityGiftMustIncreaseUntilEndOfTime := M.indefectibleUnitySubsistsYetCallsForIncrease
  christHighPriestlyPrayerUrgesUnityRecovery := M.christHighPriestlyPrayerUrgesUnityRecovery
  sevenEcumenicalRequirementsActive := ∀ req : EcumenicalRequirement, M.ecumenicalDuty req
  spiritualEcumenismConversionAndCommonPrayerSoul := M.spiritualEcumenismConversionAndCommonPrayerSoul
  churchHeldUnfailinglyHolyThroughBridegroomAndSpirit :=
    M.unfailingHolinessFromChristBridegroomAndSpirit ∧
    M.ecclesial.marks.isHoly = true ∧
    M.baptizedGraceLife.isActive = true
  sanctifiedAndSanctifyingWithDepositedMeans := M.sanctifiedAndSanctifyingFullnessOfMeans
  terrestrialSanctityRealYetImperfectUniversalCall := M.realYetImperfectEarthlySanctityUniversalCall
  sanctityModesDistinguished := M.sanctityModeActive
  christSinlessWhileChurchClaspsSinnersInPenance :=
    M.christSinlessWhileChurchClaspsSinnersInPenance ∧
    M.ecclesial.includesSinnersWhileRemainingHoly = true
  wheatAndTaresMixedInMembersUntilEndOfTime := M.wheatAndTaresMixedInMembersUntilEndOfTime
  maryAlreadyAllHolyWhileFaithfulStrive := M.inBlessedVirginAlreadyAllHolyPerfection
  catholicityAspectsActive := fun asp => M.catholicitySenseHolds (catholicityBToA asp)
  fullnessOfFaithSacramentsAndApostolicMinistryPresent :=
    M.fullnessOfFaithSacramentsAndApostolicMinistryPresent
  sentToAllHumanityAcrossAllPlacesAndAges :=
    M.sentToAllHumanityAcrossAllPlacesAndAges ∧
    M.catholicitySenseHolds .universalHumanMission
  presentInLegitimateLocalEucharisticAssemblies := M.presentInLegitimateLocalEucharisticAssemblies
  particularChurchInCommunionWithApostolicBishop := M.particularChurchInApostolicBishopCommunion
  communionWithRomePresidingInCharityNecessary := M.communionWithRomePresidingInCharityNecessary
  universalChurchNotSumOrFederationOfParticulars := M.notFederationOfLocalsRichRiteDiversity
  richDiversityOfRitesDisciplinesResplendent := M.notFederationOfLocalsRichRiteDiversity
  allHumanityDifferentlyOrderedToCatholicUnity := ∀ c : ConcentricBelongingCircle, M.circleRelated c
  fullIncorporationRequiresSpiritBondsAndCharityPerseverance :=
    M.fullIncorporationBondsAndCharityPerseverance
  inBodyNotInHeartFailsSalvation := M.inBodyNotInHeartFailsSalvation
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity :=
    M.imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity
  uniqueLinkWithJewishPeopleIrrevocableCovenant := M.jewishPeopleIrrevocableCovenantAndGifts
  jewishResponseToOldCovenantDistinctFromOtherReligions :=
    M.jewishResponseToOldCovenantDistinctFromOtherReligions
  sharedMessianicHorizonWithChristologicalDrama :=
    M.christiansAwaitReturnedLordVsHiddenMessiahWait
  islamicAbrahamicMonotheismAndLastDayAdoration := M.muslimsAcknowledgeCreatorHoldAbrahamicFaith
  commonHumanOriginAndDestinyUnderProvidence := M.commonHumanOriginAndDestinyAcrossAllNations
  goodnessAndTruthInReligionsAsGospelPreparation := M.truthAndGoodnessAsPraeparatioEvangelica
  humanReligiousErrorsDisfigureImagoAndRiskDespair := M.humanReligiousErrorsDisfigureImagoAndRiskDespair
  churchWorldReconciledPrefiguredByNoahArk := M.noahArkPrefiguresChurchReconciledWorld
  salvationThroughChristHeadAndChurchBodyViaBaptism :=
    M.salvationThroughChristHeadAndChurchBodyViaBaptism
  knowingRefusalPrecludesSalvation := M.knowingRefusalPrecludesSalvation
  inculpableIgnoranceAndGraceMovedConscienceMaySave := M.inculpableIgnoranceSeekerMayAchieveSalvation
  divineExtraordinaryGuidanceKeepsEvangelizationBinding :=
    M.hiddenDivineWaysPreserveEvangelizationDutyAndRight
  greatCommissionUniversalSacramentAndTrinitarianBaptism :=
    M.greatCommissionUniversalSacramentAndTriuneBaptism
  missionOriginatesInEternalTrinitarianLove :=
    M.missionOriginatesInEternalTrinitarianLove ∧
    M.trinity.generates M.trinity.father M.trinity.son ∧
    M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit
  missionAimShareCommunionOfFatherSonSpirit := M.missionAimShareCommunionOfFatherSonSpirit
  universalSalvationWillAndTruthCompelMissionaryDuty := M.universalSalvificWillUrgesTruthProclamation
  threefoldApostolicFoundationDepositAndSuccession :=
    M.threefoldApostolicFoundationDepositAndSuccession ∧
    M.ecclesial.marks.isApostolic = true ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  fatherSendsSonWhoSendsApostoloiToContinueMission := M.twelveApostlesContinueMissionFromFather
  apostlesShareFilialDependenceAndMysteryStewardship := M.mandateAndPowerDerivedSolelyFromChrist
  uniqueEyewitnessFoundationCannotBeTransmitted := M.uniqueEyewitnessFoundationCannotBeTransmitted
  ongoingPastoralMissionAppointedWithProvenSuccessors :=
    M.ongoingPastoralMissionAppointedWithProvenSuccessors
  petrineAndEpiscopalOfficeEnduresByDivineInstitution := M.permanentPetrineAndEpiscopalDivineInstitution
  hearingOrDespisingBishopsReachesChristAndFather := M.hearingOrDespisingBishopsReachesChristAndFather
  wholeChurchApostolicViaOriginCommunionAndUniversalSending :=
    M.wholeChurchApostolicViaOriginCommunionAndUniversalSending
  everyChristianVocationEntailsBodyApostolate := M.everyChristianVocationEntailsBodyApostolate
  ultimateIdentityOfFourMarksInEschatologicalKingdom :=
    M.ultimateIdentityOfFourMarksInEschatologicalKingdom
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower :=
    M.ecumenicalHopeInChristPrayerFatherLoveSpiritPower
  charityHeartAndMotiveForceOfAllVocations := M.charityHeartAndMotiveForceOfAllVocations
  canonizedSaintsSourceOfRenewalAndApostolicMeasure :=
    M.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
    M.saintsHopeEucharistCfg.sacrament = .eucharist
  spiritProtagonistLeadsAlongChristKenoticMartyrWay := M.spiritPrincipalAgentLeadsKenoticMartyrWay
  crossAndPenanceOvercomeHumanFrailtyDiscrepancy :=
    M.pilgrimCrossPenanceAct.evaluateObjective = .morallyGood
  patientInculturationLeavenAmidstDefeats := M.missionRequiresPatienceInculturationAndDegrees
  missionaryEffortStimulatesEcumenism := M.christianDivisionsHinderFullCatholicExpression
  respectfulDialogueAppreciatingSeedsAndPurifyingError :=
    M.respectfulDialogueAct.evaluateObjective = .morallyGood
  christSourceAndEucharisticCharitySoulOfApostolate :=
    M.apostolateEucharistCfg.isFruitful = true
  oneLordFaithBaptismBodySpiritHopeOvercomingDivisions := M.eph4OneHopeOvercomesAllDivisions
  mostHolyGodAuthorAndSinlessOneMadeOfSinners :=
    M.mostHolyGodIsHerAuthor ∧ M.sinlessOneMadeUpOfSinnersParadox
  upheldInfalliblyInTruthByChristThroughPopeAndBishops := M.upheldInfalliblyInTruth

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Every `(M, hBody)` directly satisfies Blind Track B's `FourMarksBody` (with `toBlindBSystem`).
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    FourMarksBody (toBlindBSystem M hBody) := by
  rcases hBody.nodesAndAnchorsMatch with
    ⟨hNodesExact, hAnchorsExact, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hBody.kernelCoherence with
    ⟨_, hChrCan, hEccCan, hEscCan, hAnCre, hAnCtr, hAnGood, hCoopMer, hFreEx, hIntSuf⟩
  rcases hBody.notesAndEschatologyLaws with
    ⟨h4Sep, hAll4, _, hNotSelf, hCred, hKingPr, hUltId, hEscNew, _⟩
  rcases hBody.unityAndEcumenismLaws with
    ⟨hUnRoot, hAllOus, hFatOus, hSonOus, hSpiOus, hNeFS, hNeSSp, hNeFSp, hSpiSoul,
     hUnEss, hRichDiv, hSinThr, hAllBnd, hBapSac, hBapVal, hBapLic, hBapFruit, hBapTri,
     hEucSac, hEucVal, hEucLic, hEucFruit, hOrdSac, hOrdVal, hOrdLic, hOrdRole, hOrdJur,
     hSubCath, hFullObt, hPetPr, hColBish, hRifts, hAllRup, hSinDivDel, hSinDivObj,
     hDescIncul, hJustBap, hBornDel, hBornObj, hBornIgn, hBornNon,
     hSepBapSac, hSepBapVal, hSepBapFr, hGenOut, hOutDer, hElDer, hIndef, hHighPr,
     hAllReq, hSpEcum, hEcuDel, _, hEcuGood⟩
  rcases hBody.holinessLaws with
    ⟨hUnfHol, hIsHol, hLifeAct, hIndw, hSanctMeans, hRealImp, hAllSanct,
     hHolActDel, _, hHolActGood, hChrSin, hWheat, hInclSin, hLikeUs, _, _, _, _, hMary⟩
  rcases hBody.catholicityAndMissionLaws with
    ⟨hIntFull, hIsCath, hFullFaith, hUnivMiss, hSentAll, hLocPres,
     _, _, hLocEucLic, hLocEucFr, hPartCh, _, _, _, hRomeNec, hNotFed, hUnivNotFed,
     hAllCirc, hTier1, hTier2, hTier3, hTier4, hTier5, hFullInc, hInBodyFail,
     _, _, _, _, hImperf, _, _, hJewCov, hJewDist, hChrWait, hMusl, hComOrig, hPraep,
     hRelErr, _, _, hNoah, hSalvChr, hKnowRef, hRefCase, _, _,
     hRefDel, hRefObj, _, _, _, hIgnSave, hIgnCase, hIgnNotFor, hImpCan, _,
     hHumIgn, hHumNon, hHumFaith, hIgnGr, hSeekDel, _, hSeekGood, _, _, _,
     hEvgHid, hEvgDel, _, hEvgGood, hGreatCom, _, _, _, _,
     hMisOrig, hMisAim, _, _, hUnivWill, _, _, _⟩
  rcases hBody.apostolicityAndPastoralLaws with
    ⟨hAp3, hIsAp, hFoundVal, _, hTwelve, hMandate, hUniqWit, hOngoing, _,
     hApK1, hApK2, _, _, _, hPermPet, hHearBish, hWholeAp, hEvChrVoc, hApK3,
     _, _, _, _, hEcHope, _, _, _, hCharHeart, _, _, hSaints, hSaEucSac, _, _,
     hSpKen, hCrossDel, _, hCrossGood, hPatInc, hDivHind, hDialDel, _, hDialGood,
     _, _, _, hApoEucFr⟩
  have hna := hBody.nodesAndAnchorsMatch
  have hk := hBody.kernelCoherence
  have hn := hBody.notesAndEschatologyLaws
  have hu := hBody.unityAndEcumenismLaws
  have hh := hBody.holinessLaws
  have hc := hBody.catholicityAndMissionLaws
  have ha := hBody.apostolicityAndPastoralLaws
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hEccCan
  have hf := hFoundVal
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hf
  have hAnchorsAll :
      M.r4Anchors.all (fun a =>
        decide (a.node.primaryRegister = .R4_PASTORAL) &&
        nodeValid a.node &&
        a.span.fitsNode a.node &&
        !a.node.isInBrief &&
        (a.node.summarizedByInBriefIds == inBriefBlock_27.inBriefIds)) = true := by
    rw [hAnchorsExact]
    rfl
  exact
    { nodesMatchStructure := hNodesExact
      anchorsMatchStructure := hAnchorsExact
      unityAndIntro :=
        { fourMarksOriginAndCall := ⟨⟨h4Sep, hAll4⟩, hNotSelf, hAll4, hEccCan⟩
          faithRecognitionAndCredibilitySign := hCred
          trinitarianChristologicalPneumatologicalUnity :=
            ⟨⟨hUnRoot, hmk.1, hNeSSp, hBapSac, hBapVal, hSpiSoul⟩,
             hFatOus, hSonOus, hSpiOus, hChrCan, hSpiSoul⟩
          diversityWithinUnityAndSinThreat := ⟨hRichDiv, hSinThr⟩
          charityAndVisibleSacramentalUnityBonds :=
            ⟨hAllBnd, hBapSac, hBapVal, hEucSac, hEucVal, hOrdSac, hOrdVal, hIntSuf⟩
          subsistitInCatholicFullness :=
            ⟨⟨hSubCath, hPetPr, hColBish⟩,
             ⟨hFullObt, hIsCath, hsub.1, hIntFull⟩,
             hPetPr, hColBish⟩
          ecclesialRupturesRequireHumanSin :=
            ⟨hRifts, (fun sp => hAllRup (ruptureBToA sp)), hSinDivObj, hSinDivDel, rfl⟩
          descendantsInculpableAndBaptizedBrothers :=
            ⟨hDescIncul, hJustBap, hBornDel, rfl, hBornIgn, hBornNon, hBapFruit⟩
          outsideElementsDerivingFromFullness :=
            ⟨⟨hGenOut, hsub.2.1, hsub.2.2.2⟩, hOutDer, hElDer⟩
          unlosableUnityGiftAndHighPriestlyPrayer := ⟨hIndef, hHighPr⟩
          ecumenicalConversionPrayerAndDialogueDuties := ⟨hAllReq, hSpEcum, hEcuDel, hEcuGood⟩ }
      holiness :=
        { unfailingChristologicalBridalHoliness :=
            ⟨⟨hUnfHol, hIsHol, hLifeAct⟩, hAnCre, hAnCtr, hAnGood⟩
          sanctifiedAndSanctifyingMeans := ⟨hSanctMeans, hLifeAct, hIndw⟩
          imperfectTerrestrialHolinessAndUniversalCall := ⟨hRealImp, hAllSanct⟩
          sinlessHeadAndPenitentSinnersAmidWheatTares :=
            ⟨⟨hChrSin, hInclSin⟩, hWheat, hInclSin, hLikeUs, hEscCan⟩
          marianAllHolyPerfectionAndPilgrimStriving := hMary }
      catholicityAndMission :=
        { catholicityChristologicalPlenitude :=
            ⟨hc.1, hc.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          catholicityUniversalSending := ⟨hc.2.2.2.1, ⟨hc.2.2.2.2.1, hc.2.2.2.1⟩⟩
          localEucharisticAssemblyPresence :=
            ⟨hc.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          particularDiocesanBishopCommunion :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          romanSeeCommunionAndIndefectibility :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          universalPrecedenceOverFederation :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          universalCallAndDifferentiatedOrdering :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          fullIncorporationAndCharityPerseverance :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hh.2.2.2.2.2.2.2.1,
             hh.2.2.2.2.2.2.2.2.2.1⟩
          imperfectBaptizedAndOrthodoxProximity :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          jewishIrrevocableCovenantBond :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          sharedMessianicExpectationAndChristologicalDrama :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          islamicAbrahamicMonotheism :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          nonChristianCommonOriginAndDestiny :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          otherReligionsSeedsAsGospelPreparation :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          religiousLimitsErrorAndCreatureIdolatry :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          reconciledWorldAndArkPrefiguration :=
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          extraEcclesiamPositiveAndKnowingRefusal :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             rfl,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          inculpableIgnoranceAndGraceMovedSeeking :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          evangelizationDutyRemainsBinding :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          missionaryMandateAndTrinitarianBaptism :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          trinitarianOriginAndGoalOfMission :=
            ⟨⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
             hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          universalSalvationWillAndMissionUrgency :=
            ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1⟩ }
      apostolicity :=
        { threefoldApostolicStructure :=
            ⟨⟨ha.1, hIsAp, hf.1.1.1.1, hf.1.1.1.2, hf.1.1.2, hf.1.2⟩, ha.2.2.1⟩
          emissaryMissionOfSonAndTwelve := ha.2.2.2.2.1
          filialDependenceAndMysteryStewardship := ha.2.2.2.2.2.1
          nonTransmissibleWitnessVsPermanentMission :=
            ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1⟩
          testamentarySuccessionOfProvenMinisters :=
            ⟨hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          enduringPetrineAndEpiscopalShepherding :=
            ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          universalChristianApostolateVocation :=
            ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          eschatologicalIdentityOfFourMarks :=
            ⟨hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1⟩ }
      pastoralAnchoring :=
        { allNineAnchorsVerified :=
            ⟨by dsimp only [toBlindBSystem]; rw [hAnchorsExact]; rfl,
             by dsimp only [toBlindBSystem]; rw [hAnchorsExact]; rfl,
             by dsimp only [toBlindBSystem]; rw [hAnchorsExact]; decide,
             hAnchorsAll⟩
          pastoralCrossRegisterThemes :=
            ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ } }

/-- Lift `BlindB.Pillar1.FourMarksOfChurch.FourMarksSystem` into
`CanonicalFourMarksOfChurchModel`. -/
def blindBToCanonical
    (S : FourMarksSystem)
    (saintsHopeEucharistCfg : SacramentalConfig)
    (apostolateEucharistCfg : SacramentalConfig)
    (inBodyWithoutCharityAct : MoralAct)
    (idolatryErrorAct : MoralAct)
    (pilgrimCrossPenanceAct : MoralAct)
    (respectfulDialogueAct : MoralAct)
    (layApostolateAct : MoralAct) :
    CanonicalFourMarksOfChurchModel where
  clusterNodes := S.clusterNodes
  r4Anchors := S.r4Anchors
  pa822 := adjPa822
  pa826 := adjPa826
  pa828 := adjPa828
  pa852 := adjPa852
  pa853 := adjPa853
  pa854 := adjPa854
  pa855 := adjPa855
  pa856 := adjPa856
  pa864 := adjPa864
  typo822 := adjTypo822
  typo826 := adjTypo826
  typo864 := adjTypo864
  trinity := S.trinity
  analogical := S.analogical
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  divineHolinessSource := S.divineHolinessSource
  pilgrimMemberSubject := S.pilgrimMemberSubject
  christology := S.hypostatic
  ecclesial := S.ecclesial
  eschatology := S.eschatological
  humanConscience := S.humanConscience
  invincibleIgnoranceGrace := S.invincibleIgnoranceGrace
  baptizedGraceLife := S.ecclesialLife
  ecumenicalHopeLife := S.ecclesialLife
  charityHeartLife := S.ecclesialLife
  missionFreedom := S.missionFreedom
  apostolicCooperation := S.apostolicCooperation
  MarkCarrier := S.MarkCarrier
  oneCarrier := S.oneCarrier
  holyCarrier := S.holyCarrier
  catholicCarrier := S.catholicCarrier
  apostolicCarrier := S.apostolicCarrier
  marksDistinct := S.marksDistinct
  CommunionTierCarrier := S.CommunionTierCarrier
  catholicFullTier := S.catholicFullTier
  baptizedImperfectTier := S.baptizedImperfectTier
  jewishCovenantTier := S.jewishCovenantTier
  islamicAbrahamicTier := S.islamicAbrahamicTier
  otherReligionsTier := S.otherReligionsTier
  tiersPairwiseDistinct := S.tiersPairwiseDistinct
  tierKindOf := S.tierKindOf
  ParticularChurchCarrier := S.ParticularChurchCarrier
  romanSee := S.romanSee
  dioceseSee := S.dioceseSee
  seesDistinct := S.seesDistinct
  ApostolicAspectCarrier := S.ApostolicAspectCarrier
  uniqueEyewitnessFoundation := S.uniqueEyewitnessFoundation
  transmissibleBishopOffice := S.transmissibleBishopOffice
  universalLaityApostolate := S.universalLaityApostolate
  apostolicAspectsDistinct := S.apostolicAspectsDistinct
  apostolicKindOf := S.apostolicKindOf
  SalvationCaseCarrier := S.SalvationCaseCarrier
  knowingRefusalCase := S.knowingRefusalCase
  inculpableSeekingCase := S.inculpableSeekingCase
  salvationCasesDistinct := S.salvationCasesDistinct
  salvationCaseKindOf := S.salvationCaseKindOf
  noteActive := fun _ => S.fourMarksInseparableAndChristGivenThroughSpirit
  unityBondActive := S.allFourUnityBondsActive
  ruptureDistinguished := fun k => S.ruptureSpeciesDistinguished (ruptureAToB k)
  ecumenicalDuty := fun _ => S.sevenEcumenicalRequirementsActive
  sanctityModeActive := S.sanctityModesDistinguished
  catholicitySenseHolds := fun s => S.catholicityAspectsActive (catholicityAToB s)
  circleRelated := fun _ => S.allHumanityDifferentlyOrderedToCatholicUnity
  eensReadingHeld := fun r => r = .positiveChristBodyMediation
  apostolicDimensionActive := fun _ => S.threefoldApostolicFoundationDepositAndSuccession
  apostolicAspectActive := fun
    | .intransmissibleWitness => S.uniqueEyewitnessFoundationCannotBeTransmitted
    | .permanentPastoralOffice => S.ongoingPastoralMissionAppointedWithProvenSuccessors
  unityBaptismCfg := S.baptismBondConfig
  unityEucharistCfg := S.eucharistCommunionConfig
  unityOrdersCfg := S.holyOrdersSuccessionConfig
  separatedBaptismCfg := S.baptismBondConfig
  saintsHopeEucharistCfg := saintsHopeEucharistCfg
  apostolateEucharistCfg := apostolateEucharistCfg
  localEucharistCfg := S.eucharistCommunionConfig
  particularBishopOrdersCfg := S.holyOrdersSuccessionConfig
  apostolicOrdersCfg := S.holyOrdersSuccessionConfig
  fullCommunionBaptismCfg := S.baptismBondConfig
  nonCatholicBaptismCfg := S.baptismBondConfig
  greatCommissionBaptismCfg := S.baptismBondConfig
  sacramentalChurchIntention := S.sacramentalChurchIntention
  implicitDesireGrace := S.extraordinarySalvationWitness
  sinfulDivisionAct := S.schismRuptureAct
  bornIntoSeparationAct := S.inculpableBornSeparatedAct
  ecumenicalRenewalAct := S.ecumenicalRenewalAct
  universalHolinessAct := S.charityPersistenceAct
  penanceRenewalAct := S.charityPersistenceAct
  inBodyWithoutCharityAct := inBodyWithoutCharityAct
  idolatryErrorAct := idolatryErrorAct
  knowingRefusalAct := S.knowinglyRefusingChurchAct
  inculpableIgnoranceSeekerAct := S.sincereInvincibleSeekerAct
  evangelizeObligationAct := S.evangelizingMissionAct
  missionaryCharityUrgeAct := S.evangelizingMissionAct
  pilgrimCrossPenanceAct := pilgrimCrossPenanceAct
  respectfulDialogueAct := respectfulDialogueAct
  layApostolateAct := layApostolateAct
  fourMarksInseparableAndChristGivenThroughSpirit := S.fourMarksInseparableAndChristGivenThroughSpirit
  marksNotSelfDerivedCalledToRealize := S.fourMarksCalledToRealization
  faithDiscernsOriginReasonSeesCredibilitySign := S.recognizedByFaithYetHistoricallyIrrefutableWitness
  kingdomAlreadyPresentAndGrowingTowardParousia := S.fourMarksCalledToRealization
  ultimateIdentityOfFourMarksInEschatologicalKingdom :=
    S.ultimateIdentityOfFourMarksInEschatologicalKingdom
  unityRootedInTrinityCrossAndSpiritSoul := S.unityRootedInTrinityCrossAndSpiritSoul
  unityEssentialToChurch := S.unityRootedInTrinityCrossAndSpiritSoul
  richDiversityCompatibleWithUnity := S.unityEmbracesDiversePeoplesGiftsAndParticularTraditions
  sinConstantlyThreatensUnity := S.sinConstantlyThreatensGiftOfUnity
  soleChurchEntrustedToPeterSubsistsInCatholicChurch :=
    S.soleChurchEntrustedToPeterSubsistsInCatholicChurch
  fullnessOfMeansObtainedSolelyThroughCatholicChurch :=
    S.fullnessOfMeansObtainedSolelyThroughCatholicChurch
  historicalRiftsInvolvedMutualBlameAndSin := S.historicalRiftsInvolveHumanSinAndOftenMutualBlame
  descendantsNotChargedWithSeparationSin := S.descendantsNotChargedWithSeparationSin
  justifiedByFaithAndBaptismRecognizedAsBrothers := S.justifiedByFaithAndBaptismRecognizedAsBrothers
  genuineSanctifyingElementsOutsideVisibleConfines :=
    S.genuineSanctifyingElementsOutsideVisibleConfines
  outsideElementsDerivePowerFromCatholicFullness := S.outsideElementsDerivePowerFromCatholicFullness
  indefectibleUnitySubsistsYetCallsForIncrease := S.unlosableUnityGiftMustIncreaseUntilEndOfTime
  christHighPriestlyPrayerUrgesUnityRecovery := S.christHighPriestlyPrayerUrgesUnityRecovery
  spiritualEcumenismConversionAndCommonPrayerSoul := S.spiritualEcumenismConversionAndCommonPrayerSoul
  unfailingHolinessFromChristBridegroomAndSpirit := S.churchHeldUnfailinglyHolyThroughBridegroomAndSpirit
  sanctifiedAndSanctifyingFullnessOfMeans := S.sanctifiedAndSanctifyingWithDepositedMeans
  realYetImperfectEarthlySanctityUniversalCall := S.terrestrialSanctityRealYetImperfectUniversalCall
  christSinlessWhileChurchClaspsSinnersInPenance := S.christSinlessWhileChurchClaspsSinnersInPenance
  wheatAndTaresMixedInMembersUntilEndOfTime := S.wheatAndTaresMixedInMembersUntilEndOfTime
  evenMinistersAcknowledgeSinfulness := S.christSinlessWhileChurchClaspsSinnersInPenance
  inBlessedVirginAlreadyAllHolyPerfection := S.maryAlreadyAllHolyWhileFaithfulStrive
  fullnessOfFaithSacramentsAndApostolicMinistryPresent :=
    S.fullnessOfFaithSacramentsAndApostolicMinistryPresent
  sentToAllHumanityAcrossAllPlacesAndAges := S.sentToAllHumanityAcrossAllPlacesAndAges
  presentInLegitimateLocalEucharisticAssemblies := S.presentInLegitimateLocalEucharisticAssemblies
  particularChurchInApostolicBishopCommunion := S.particularChurchInCommunionWithApostolicBishop
  communionWithRomePresidingInCharityNecessary := S.communionWithRomePresidingInCharityNecessary
  notFederationOfLocalsRichRiteDiversity := S.universalChurchNotSumOrFederationOfParticulars
  fullIncorporationBondsAndCharityPerseverance :=
    S.fullIncorporationRequiresSpiritBondsAndCharityPerseverance
  inBodyNotInHeartFailsSalvation := S.inBodyNotInHeartFailsSalvation
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity :=
    S.imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity
  jewishPeopleIrrevocableCovenantAndGifts := S.uniqueLinkWithJewishPeopleIrrevocableCovenant
  jewishResponseToOldCovenantDistinctFromOtherReligions :=
    S.jewishResponseToOldCovenantDistinctFromOtherReligions
  christiansAwaitReturnedLordVsHiddenMessiahWait := S.sharedMessianicHorizonWithChristologicalDrama
  muslimsAcknowledgeCreatorHoldAbrahamicFaith := S.islamicAbrahamicMonotheismAndLastDayAdoration
  commonHumanOriginAndDestinyAcrossAllNations := S.commonHumanOriginAndDestinyUnderProvidence
  truthAndGoodnessAsPraeparatioEvangelica := S.goodnessAndTruthInReligionsAsGospelPreparation
  humanReligiousErrorsDisfigureImagoAndRiskDespair := S.humanReligiousErrorsDisfigureImagoAndRiskDespair
  noahArkPrefiguresChurchReconciledWorld := S.churchWorldReconciledPrefiguredByNoahArk
  salvationThroughChristHeadAndChurchBodyViaBaptism :=
    S.salvationThroughChristHeadAndChurchBodyViaBaptism
  knowingRefusalPrecludesSalvation := S.knowingRefusalPrecludesSalvation
  inculpableIgnoranceSeekerMayAchieveSalvation := S.inculpableIgnoranceAndGraceMovedConscienceMaySave
  hiddenDivineWaysPreserveEvangelizationDutyAndRight :=
    S.divineExtraordinaryGuidanceKeepsEvangelizationBinding
  greatCommissionUniversalSacramentAndTriuneBaptism :=
    S.greatCommissionUniversalSacramentAndTrinitarianBaptism
  missionOriginatesInEternalTrinitarianLove := S.missionOriginatesInEternalTrinitarianLove
  missionAimShareCommunionOfFatherSonSpirit := S.missionAimShareCommunionOfFatherSonSpirit
  universalSalvificWillUrgesTruthProclamation := S.universalSalvationWillAndTruthCompelMissionaryDuty
  threefoldApostolicFoundationDepositAndSuccession :=
    S.threefoldApostolicFoundationDepositAndSuccession
  twelveApostlesContinueMissionFromFather := S.fatherSendsSonWhoSendsApostoloiToContinueMission
  mandateAndPowerDerivedSolelyFromChrist := S.apostlesShareFilialDependenceAndMysteryStewardship
  uniqueEyewitnessFoundationCannotBeTransmitted := S.uniqueEyewitnessFoundationCannotBeTransmitted
  ongoingPastoralMissionAppointedWithProvenSuccessors :=
    S.ongoingPastoralMissionAppointedWithProvenSuccessors
  permanentPetrineAndEpiscopalDivineInstitution := S.petrineAndEpiscopalOfficeEnduresByDivineInstitution
  hearingOrDespisingBishopsReachesChristAndFather := S.hearingOrDespisingBishopsReachesChristAndFather
  wholeChurchApostolicViaOriginCommunionAndUniversalSending :=
    S.wholeChurchApostolicViaOriginCommunionAndUniversalSending
  everyChristianVocationEntailsBodyApostolate := S.everyChristianVocationEntailsBodyApostolate
  unityInvolvesClergyAndLaityAlike := S.ecumenicalHopeInChristPrayerFatherLoveSpiritPower
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower := S.ecumenicalHopeInChristPrayerFatherLoveSpiritPower
  charityHeartAndMotiveForceOfAllVocations := S.charityHeartAndMotiveForceOfAllVocations
  canonizedSaintsSourceOfRenewalAndApostolicMeasure :=
    S.canonizedSaintsSourceOfRenewalAndApostolicMeasure
  spiritPrincipalAgentLeadsKenoticMartyrWay := S.spiritProtagonistLeadsAlongChristKenoticMartyrWay
  missionRequiresPatienceInculturationAndDegrees := S.patientInculturationLeavenAmidstDefeats
  christianDivisionsHinderFullCatholicExpression := S.missionaryEffortStimulatesEcumenism
  eph4OneHopeOvercomesAllDivisions := S.oneLordFaithBaptismBodySpiritHopeOvercomingDivisions
  mostHolyGodIsHerAuthor := S.mostHolyGodAuthorAndSinlessOneMadeOfSinners
  sinlessOneMadeUpOfSinnersParadox := S.mostHolyGodAuthorAndSinlessOneMadeOfSinners
  upheldInfalliblyInTruth := S.upheldInfalliblyInTruthByChristThroughPopeAndBishops

/--
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Blind Track B (`FourMarksBody S`) lifts cleanly into `CanonicalFourMarksOfChurchBody`
when enriched with Track A's `inBodyWithoutCharityAct` (`837`), `idolatryErrorAct` (`844`),
`knowingRefusalAct` pure-responsibility check (`846`), `saintsHopeEucharistCfg`/`apostolateEucharistCfg`
(`828, 864`), `pilgrimCrossPenanceAct`/`respectfulDialogueAct`/`layApostolateAct` (`853, 856, 863`),
`eschatology.generalRevealsCosmicMeaning` (`865`), and `isIntegralGood` on `Good` acts.
-/
theorem blindB_withBodyEnrichment_implies_canonicalBody
    (S : FourMarksSystem) (hB : FourMarksBody S)
    (saintsHopeEucharistCfg : SacramentalConfig)
    (apostolateEucharistCfg : SacramentalConfig)
    (inBodyWithoutCharityAct : MoralAct)
    (idolatryErrorAct : MoralAct)
    (pilgrimCrossPenanceAct : MoralAct)
    (respectfulDialogueAct : MoralAct)
    (layApostolateAct : MoralAct)
    (hKernelAlign :
      S.hypostatic.trinity = S.trinity ∧
      S.ecclesialLife.hope = true ∧
      S.ecclesialLife.charity = true ∧
      S.eschatological.generalRevealsCosmicMeaning = true ∧
      S.baptismBondConfig.isLicit = true ∧
      S.ecumenicalRenewalAct.isIntegralGood = true ∧
      S.charityPersistenceAct.isIntegralGood = true ∧
      S.sincereInvincibleSeekerAct.isIntegralGood = true ∧
      S.evangelizingMissionAct.isIntegralGood = true ∧
      S.extraordinarySalvationWitness.mode = .implicitDesire)
    (hDeonticEnrich :
      inBodyWithoutCharityAct.isDeliberate = true ∧
      inBodyWithoutCharityAct.object.isIntrinsicallyDisordered = true ∧
      idolatryErrorAct.isDeliberate = true ∧
      idolatryErrorAct.object.isIntrinsicallyDisordered = true ∧
      S.knowinglyRefusingChurchAct.conscience.invincibleIgnorance = false ∧
      S.knowinglyRefusingChurchAct.conscience.culpableNegligence = true ∧
      S.knowinglyRefusingChurchAct.circumstances.all (fun c => c.responsibilityModifier == .none) = true ∧
      S.sincereInvincibleSeekerAct.conscience.invincibleIgnorance = true ∧
      S.sincereInvincibleSeekerAct.conscience.culpableNegligence = false ∧
      S.sincereInvincibleSeekerAct.conscience.followsJudgmentInGoodFaith = true ∧
      layApostolateAct.isDeliberate = true ∧
      layApostolateAct.isIntegralGood = true ∧
      layApostolateAct.evaluateObjective = .morallyGood)
    (hPastoralEnrich :
      saintsHopeEucharistCfg.sacrament = .eucharist ∧
      saintsHopeEucharistCfg.isValid = true ∧
      saintsHopeEucharistCfg.isFruitful = true ∧
      apostolateEucharistCfg.sacrament = .eucharist ∧
      apostolateEucharistCfg.isValid = true ∧
      apostolateEucharistCfg.isLicit = true ∧
      apostolateEucharistCfg.isFruitful = true ∧
      pilgrimCrossPenanceAct.isDeliberate = true ∧
      pilgrimCrossPenanceAct.isIntegralGood = true ∧
      pilgrimCrossPenanceAct.evaluateObjective = .morallyGood ∧
      respectfulDialogueAct.isDeliberate = true ∧
      respectfulDialogueAct.isIntegralGood = true ∧
      respectfulDialogueAct.evaluateObjective = .morallyGood) :
    CanonicalFourMarksOfChurchBody
      (blindBToCanonical S saintsHopeEucharistCfg apostolateEucharistCfg
        inBodyWithoutCharityAct idolatryErrorAct pilgrimCrossPenanceAct
        respectfulDialogueAct layApostolateAct) := by
  have hu := hB.unityAndIntro
  have hh := hB.holiness
  have hc := hB.catholicityAndMission
  have ha := hB.apostolicity
  have hp := hB.pastoralAnchoring
  have h4 := hu.fourMarksOriginAndCall
  have hTri := hu.trinitarianChristologicalPneumatologicalUnity
  have hDiv := hu.diversityWithinUnityAndSinThreat
  have hBon := hu.charityAndVisibleSacramentalUnityBonds
  have hSub := hu.subsistitInCatholicFullness
  have hRup := hu.ecclesialRupturesRequireHumanSin
  have hDes := hu.descendantsInculpableAndBaptizedBrothers
  have hOut := hu.outsideElementsDerivingFromFullness
  have hUnl := hu.unlosableUnityGiftAndHighPriestlyPrayer
  have hEcu := hu.ecumenicalConversionPrayerAndDialogueDuties
  have hHol := hh.unfailingChristologicalBridalHoliness
  have hMea := hh.sanctifiedAndSanctifyingMeans
  have hImp := hh.imperfectTerrestrialHolinessAndUniversalCall
  have hSin := hh.sinlessHeadAndPenitentSinnersAmidWheatTares
  have hLoc := hc.localEucharisticAssemblyPresence
  have hPar := hc.particularDiocesanBishopCommunion
  have hRom := hc.romanSeeCommunionAndIndefectibility
  have hFed := hc.universalPrecedenceOverFederation
  have hCal := hc.universalCallAndDifferentiatedOrdering
  have hFul := hc.fullIncorporationAndCharityPerseverance
  have hJew := hc.jewishIrrevocableCovenantBond
  have hEen := hc.extraEcclesiamPositiveAndKnowingRefusal
  have hIgn := hc.inculpableIgnoranceAndGraceMovedSeeking
  have hEvg := hc.evangelizationDutyRemainsBinding
  have hMan := hc.missionaryMandateAndTrinitarianBaptism
  have hOri := hc.trinitarianOriginAndGoalOfMission
  have hUrg := hc.universalSalvationWillAndMissionUrgency
  have hAp3 := ha.threefoldApostolicStructure
  have hNon := ha.nonTransmissibleWitnessVsPermanentMission
  have hTes := ha.testamentarySuccessionOfProvenMinisters
  have hEnd := ha.enduringPetrineAndEpiscopalShepherding
  have hVoc := ha.universalChristianApostolateVocation
  have hEsc := ha.eschatologicalIdentityOfFourMarks
  have hPaT := hp.pastoralCrossRegisterThemes
  have hSchObj : S.schismRuptureAct.object.isIntrinsicallyDisordered = true := by
    rw [hRup.2.2.2.2]; exact hRup.2.2.1
  have hBorObj : S.inculpableBornSeparatedAct.object.isIntrinsicallyDisordered = true := by
    rw [hDes.2.2.2.1]; exact hRup.2.2.1
  have hRefObj : S.knowinglyRefusingChurchAct.object.isIntrinsicallyDisordered = true := by
    rw [hEen.2.2.2.2.2.1]; exact hEen.2.2.2.1
  have hNodesExact : S.clusterNodes = adjFourMarksNodes := hB.nodesMatchStructure
  have hAnchorsExact : S.r4Anchors = adjFourMarksPastoralAnchors := hB.anchorsMatchStructure
  have hOus := S.trinity.threeDistinctHypostases
  exact
    { nodesAndAnchorsMatch :=
        ⟨hNodesExact, hAnchorsExact,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      kernelCoherence :=
        ⟨hKernelAlign.1, hTri.2.2.2.2.1, h4.2.2.2, hSin.2.2.2.2,
         hHol.2.1, hHol.2.2.1, hHol.2.2.2, hUrg.2.2, hUrg.2.1, hBon.2.2.2.2.2.2.2⟩
      notesAndEschatologyLaws :=
        ⟨h4.1, h4.2.2.1, fun _ => h4.1, h4.2.1,
         hu.faithRecognitionAndCredibilitySign, h4.2.1, hEsc.1, hEsc.2,
         hKernelAlign.2.2.2.1⟩
      unityAndEcumenismLaws :=
        ⟨hTri.1, S.trinity.oneIndivisibleOusia,
         hTri.2.1, hTri.2.2.1, hTri.2.2.2.1,
         hOus.1, hOus.2.1, hOus.2.2, hTri.2.2.2.2.2,
         hTri.1, hDiv.1, hDiv.2, hBon.1,
         hBon.2.1, hBon.2.2.1, hKernelAlign.2.2.2.2.1, hDes.2.2.2.2.2.2,
         hMan.2,
         hBon.2.2.2.1, hBon.2.2.2.2.1, hLoc.2.1, hLoc.2.2,
         hBon.2.2.2.2.2.1, hBon.2.2.2.2.2.2.1, hTes.2.2,
         hPar.2.1, hPar.2.2,
         hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2,
         hRup.1, fun k => hRup.2.1 (ruptureAToB k), hRup.2.2.2.1, hSchObj,
         hDes.1, hDes.2.1, hDes.2.2.1, hBorObj, hDes.2.2.2.2.1, hDes.2.2.2.2.2.1,
         hBon.2.1, hBon.2.2.1, hDes.2.2.2.2.2.2,
         hOut.1, hOut.2.1, hOut.2.2, hUnl.1, hUnl.2,
         fun _ => hEcu.1, hEcu.2.1, hEcu.2.2.1, hKernelAlign.2.2.2.2.2.1, hEcu.2.2.2⟩
      holinessLaws :=
        ⟨hHol.1,
         (ecclesial_four_marks_and_petrine_foundation S.ecclesial h4.2.2.2).2.1,
         hMea.2.1, hMea.2.2, hMea.1, hImp.1, hImp.2,
         hFul.2.2.1, hKernelAlign.2.2.2.2.2.2.1, hFul.2.2.2,
         hSin.1, hSin.2.1, hSin.2.2.1, hSin.2.2.2.1,
         hFul.2.2.1, hKernelAlign.2.2.2.2.2.2.1, hFul.2.2.2,
         hSin.1, hh.marianAllHolyPerfectionAndPilgrimStriving⟩
      catholicityAndMissionLaws :=
        ⟨hc.catholicityChristologicalPlenitude.1,
         (ecclesial_four_marks_and_petrine_foundation S.ecclesial h4.2.2.2).2.2.1,
         hc.catholicityChristologicalPlenitude.2.1,
         hc.catholicityUniversalSending.1, hc.catholicityUniversalSending.2,
         hLoc.1, hBon.2.2.2.1, hBon.2.2.2.2.1, hLoc.2.1, hLoc.2.2,
         hPar.1, hBon.2.2.2.2.2.1, hBon.2.2.2.2.2.2.1, hTes.2.2,
         hRom.1, hFed.1, hFed.2.2, fun _ => hCal.1,
         hCal.2.1, hCal.2.2.1, hCal.2.2.2.1, hCal.2.2.2.2.1, hCal.2.2.2.2.2,
         hFul.1, hFul.2.1, hBon.2.1, hBon.2.2.1,
         hDeonticEnrich.1, hDeonticEnrich.2.1,
         hc.imperfectBaptizedAndOrthodoxProximity, hBon.2.1, hBon.2.2.1,
         hJew.1, hJew.2, hc.sharedMessianicExpectationAndChristologicalDrama,
         hc.islamicAbrahamicMonotheism, hc.nonChristianCommonOriginAndDestiny,
         hc.otherReligionsSeedsAsGospelPreparation, hc.religiousLimitsErrorAndCreatureIdolatry,
         hDeonticEnrich.2.2.1, hDeonticEnrich.2.2.2.1,
         hc.reconciledWorldAndArkPrefiguration,
         hEen.1, hEen.2.1, hEen.2.2.1, rfl,
         (fun r hbad heq => by
           cases r <;> simp [isOrthodoxEensReading, blindBToCanonical] at hbad heq),
         hEen.2.2.2.2.1, hRefObj,
         hDeonticEnrich.2.2.2.2.1, hDeonticEnrich.2.2.2.2.2.1, hDeonticEnrich.2.2.2.2.2.2.1,
         hIgn.1, hIgn.2.1, hIgn.2.2.1, hIgn.2.2.2.2.2.2.2.2.2, hKernelAlign.2.2.2.2.2.2.2.2.2,
         hIgn.2.2.2.1, hIgn.2.2.2.2.1, hIgn.2.2.2.2.2.1, hIgn.2.2.2.2.2.2.1,
         hIgn.2.2.2.2.2.2.2.1, hKernelAlign.2.2.2.2.2.2.2.1, hIgn.2.2.2.2.2.2.2.2.1,
         hDeonticEnrich.2.2.2.2.2.2.2.1,
         hDeonticEnrich.2.2.2.2.2.2.2.2.1,
         hDeonticEnrich.2.2.2.2.2.2.2.2.2.1,
         hEvg.1, hEvg.2.1, hKernelAlign.2.2.2.2.2.2.2.2.1, hEvg.2.2,
         hMan.1, hBon.2.1, hBon.2.2.1, hKernelAlign.2.2.2.2.1, hMan.2,
         hOri.1, hOri.2, S.trinity.fatherGeneratesSon, S.trinity.onePrincipleSpiration,
         hUrg.1, hEvg.2.1, hKernelAlign.2.2.2.2.2.2.2.2.1, hEvg.2.2⟩
      apostolicityAndPastoralLaws :=
        ⟨hAp3.1,
         (ecclesial_four_marks_and_petrine_foundation S.ecclesial h4.2.2.2).2.2.2.1,
         hAp3.2, fun _ => hAp3.1,
         ha.emissaryMissionOfSonAndTwelve, ha.filialDependenceAndMysteryStewardship,
         hNon.1, hNon.2.1,
         (fun a => by cases a; exact hNon.1; exact hNon.2.1),
         hNon.2.2.1, hNon.2.2.2,
         hTes.1, hTes.2.1, hTes.2.2,
         hEnd.1, hEnd.2, hVoc.1, hVoc.2.1, hVoc.2.2,
         hDeonticEnrich.2.2.2.2.2.2.2.2.2.2.1,
         hDeonticEnrich.2.2.2.2.2.2.2.2.2.2.2.1,
         hDeonticEnrich.2.2.2.2.2.2.2.2.2.2.2.2,
         hPaT.1, hPaT.1, hMea.2.1, hKernelAlign.2.1, hKernelAlign.2.2.1,
         hPaT.2.1, hMea.2.1, hKernelAlign.2.2.1,
         hPaT.2.2.1, hPastoralEnrich.1, hPastoralEnrich.2.1, hPastoralEnrich.2.2.1,
         hPaT.2.2.2.1,
         hPastoralEnrich.2.2.2.2.2.2.2.1, hPastoralEnrich.2.2.2.2.2.2.2.2.1,
         hPastoralEnrich.2.2.2.2.2.2.2.2.2.1,
         hPaT.2.2.2.2.2.1, hPaT.2.2.2.2.2.2.1,
         hPastoralEnrich.2.2.2.2.2.2.2.2.2.2.1, hPastoralEnrich.2.2.2.2.2.2.2.2.2.2.2.1,
         hPastoralEnrich.2.2.2.2.2.2.2.2.2.2.2.2,
         hPastoralEnrich.2.2.2.1, hPastoralEnrich.2.2.2.2.1,
         hPastoralEnrich.2.2.2.2.2.1, hPastoralEnrich.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `5` *In Brief* propositions (`CCC 866..870`)
between `CanonicalFourMarksOfChurchModel` and `BlindB.Pillar1.FourMarksOfChurch`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    let S := toBlindBSystem M hBody
    (InBrief866 M ↔ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief866 S) ∧
    (InBrief867 M ↔ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief867 S) ∧
    (InBrief868 M ↔ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief868 S) ∧
    (InBrief869 M ↔ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief869 S) ∧
    (InBrief870 M ↔ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief870 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc66 := body_directly_entails_inBrief866_core M hBody
  have hc67 := body_directly_entails_inBrief867_core M hBody
  have hd68 := body_directly_entails_inBrief868 M hBody
  have hc69 := body_directly_entails_inBrief869_core M hBody
  have hd70 := body_directly_entails_inBrief870 M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨h.2.2.2.2.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc66.1, hc66.2.1, hc66.2.2.1, hc66.2.2.2.1, hc66.2.2.2.2.1,
        hc66.2.2.2.2.2.1, hc66.2.2.2.2.2.2.1, hc66.2.2.2.2.2.2.2.1, hc66.2.2.2.2.2.2.2.2,
        h.2.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.2.2.2.1, h.1, h.2.2.1⟩,
        ⟨h.2.2.2.2.1, h.2.1⟩,
        ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
        h.2.2.2.2.2.2.1,
        ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc67.1, hc67.2.1, hc67.2.2.1, hc67.2.2.2.1, hc67.2.2.2.2.1,
        hc67.2.2.2.2.2.1, hc67.2.2.2.2.2.2.1, hc67.2.2.2.2.2.2.2,
        h.2.2.2.2.1, h.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.FourMarksOfChurch.body_entails_inBrief_868 S hBB
    · intro _; exact hd68
  · constructor
    · intro h
      exact ⟨⟨h.2.2.2.2.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hc69.1, hc69.2.1, hc69.2.2.1, hc69.2.2.2.1, hc69.2.2.2.2.1,
        hc69.2.2.2.2.2.1, hc69.2.2.2.2.2.2.1, hc69.2.2.2.2.2.2.2, h.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.FourMarksOfChurch.body_entails_inBrief_870 S hBB
    · intro _; exact hd70

/--
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
Direct zero-bridge correspondence on the `867` *In Brief* core between
`CanonicalFourMarksOfChurchModel` and `BlindA.Pillar1.FourMarksOfChurch.InBrief867`.
-/
theorem canonical_inBrief867_core_iff_blindA
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    let A := toBlindADoctrine M hBody
    (M.ecclesial.marks.isHoly = true ∧
     M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
     M.baptizedGraceLife.isActive = true ∧
     M.unfailingHolinessFromChristBridegroomAndSpirit ∧
     M.christSinlessWhileChurchClaspsSinnersInPenance ∧
     M.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
     M.inBlessedVirginAlreadyAllHolyPerfection ∧
     M.saintsHopeEucharistCfg.sacrament = .eucharist ∧
     M.sinlessOneMadeUpOfSinnersParadox) ↔
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867 A := by
  intro A
  have hc67 := body_directly_entails_inBrief867_core M hBody
  constructor
  · intro h
    exact ⟨⟨hc67.1, hc67.2.1, hc67.2.2.1, rfl, hc67.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2⟩⟩
  · intro h
    exact ⟨hc67.1, hc67.2.1, hc67.2.2.1, hc67.2.2.2.1, hc67.2.2.2.2.1,
      hc67.2.2.2.2.2.1, hc67.2.2.2.2.2.2.1, hc67.2.2.2.2.2.2.2,
      h.triuneAuthorSaintsMaryAndSinlessFromSinners.2.2.2.2.2⟩

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `5` *In Brief* propositions (`CCC 866..870`)
between `CanonicalFourMarksOfChurchModel` and `BlindA.Pillar1.FourMarksOfChurch`,
explicitly exposing Track B's stricter `IP-1521` non-smoothing boundary on `867`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1521 : IP1521_MostHolyGodAuthorBridge M.ecclesial
      (M.unfailingHolinessFromChristBridegroomAndSpirit ∧ M.sanctifiedAndSanctifyingFullnessOfMeans)
      M.mostHolyGodIsHerAuthor) :
    let A := toBlindADoctrine M hBody
    (InBrief866 M ↔ FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief866 A) ∧
    (InBrief867 M ↔ FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867 A) ∧
    (InBrief868 M ↔ FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief868 A) ∧
    (InBrief869 M ↔ FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief869 A) ∧
    (InBrief870 M ↔ FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief870 A) := by
  intro A
  have hc66 := body_directly_entails_inBrief866_core M hBody
  have hc67 := body_directly_entails_inBrief867_core M hBody
  have hd68 := body_directly_entails_inBrief868 M hBody
  have hc69 := body_directly_entails_inBrief869_core M hBody
  have hd70 := body_directly_entails_inBrief870 M hBody
  have hAuth : M.mostHolyGodIsHerAuthor :=
    hip1521.triuneSanctificationToMostHolyAuthor hc67.1
      ⟨hc67.2.2.2.1, hBody.holinessLaws.2.2.2.2.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨hc66.1, hc66.2.1, hc66.2.2.1, hc66.2.2.2.1, hc66.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc66.1, hc66.2.1, hc66.2.2.1, hc66.2.2.2.1, hc66.2.2.2.2.1,
        hc66.2.2.2.2.2.1, hc66.2.2.2.2.2.2.1, hc66.2.2.2.2.2.2.2.1, hc66.2.2.2.2.2.2.2.2,
        h.oneLordFaithBaptismBodySpiritAndEschaHope.2.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨hc67.1, hc67.2.1, hc67.2.2.1, rfl, hc67.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc67.1, hc67.2.1, hc67.2.2.1, hc67.2.2.2.1, hc67.2.2.2.2.1,
        hc67.2.2.2.2.2.1, hc67.2.2.2.2.2.2.1, hc67.2.2.2.2.2.2.2,
        hAuth, h.triuneAuthorSaintsMaryAndSinlessFromSinners.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.FourMarksOfChurch.body_directly_entails_inBrief868 A
    · intro _; exact hd68
  · constructor
    · intro h
      exact ⟨⟨hc69.1, hc69.2.1, hc69.2.2.1, hc69.2.2.2.1, hc69.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc69.1, hc69.2.1, hc69.2.2.1, hc69.2.2.2.1, hc69.2.2.2.2.1,
        hc69.2.2.2.2.2.1, hc69.2.2.2.2.2.2.1, hc69.2.2.2.2.2.2.2,
        h.twelveFoundationsIndestructiblePetrineBishopsAndInfallibility.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.FourMarksOfChurch.body_directly_entails_inBrief870 A
    · intro _; exact hd70

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Transitive `BlindA ↔ BlindB` equivalence across all `5` *In Brief* propositions
(`CCC 866..870`) mediated by `CanonicalFourMarksOfChurchModel`, explicitly parameterized
by `IP-1521` on `867`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M)
    (hip1521 : IP1521_MostHolyGodAuthorBridge M.ecclesial
      (M.unfailingHolinessFromChristBridegroomAndSpirit ∧ M.sanctifiedAndSanctifyingFullnessOfMeans)
      M.mostHolyGodIsHerAuthor) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief866 A ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief866 S) ∧
    (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867 A ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief867 S) ∧
    (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief868 A ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief868 S) ∧
    (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief869 A ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief869 S) ∧
    (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief870 A ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief870 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody hip1521
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.symm.trans hB.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch
