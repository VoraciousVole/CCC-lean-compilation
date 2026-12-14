import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_26_FourMarksOfChurch` (`CCC 811..870`,
`60` paragraphs, Tier 1, `inBriefBlock_27` `B27: 866..870`):
- Structural verification over `FormalCCC.Structure.p1Chunk16`, `p1Chunk17`, and
  `FormalCCC.Structure.InBriefMap` establishing `60` consecutive paragraphs
  (`811..870`), exact primary counts (`39 R1_ONTOLOGY`, `5 R2_SACRAMENTAL`,
  `7 R3_DEONTIC`, `9 R4_PASTORAL`), exact secondary counts (`15 R1_ONTOLOGY`,
  `18 R2_SACRAMENTAL`, `9 R3_DEONTIC`, `2 R4_PASTORAL`), and exact `B27`
  correspondence (`811..865` Body, `866..870` *In Brief*).
- Substantive formalization of all doctrinal, sacramental, and deontic themes
  across the four ecclesial marks (One, Holy, Catholic, Apostolic) over
  `Kernel.Core`, `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Sacramental`,
  and `Kernel.Deontic`.
- Non-vacuous `Kernel.Pastoral` anchoring for all `9` `R4_PASTORAL` paragraphs
  (`822, 826, 828, 852, 853, 854, 855, 856, 864`) via `PastoralAnchor` and
  `TypologicalPrefiguration`, plus structural proof that zero `R4_PASTORAL` nodes
  in `811..870` possess `LITURGICAL` or `SCRIPTURE` footnotes required for
  `LiturgicalPrayerAnchor`.
- Audited *In Brief* entailment theorems (`B27: 866..870`) separating zero-bridge
  derivations (`868, 870`) from explicit unassumed bridge premises (`866, 867, 869`),
  paired with a constructive non-trivial model witness (`|D| > 1`).
-/

namespace FormalCCC.BlindB.Pillar1.FourMarksOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Domain Discriminators -/

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
Distinct visible and spiritual bonds preserving pilgrim ecclesial unity:
charity, apostolic faith profession, common liturgical sacraments, and
ministerial succession in Holy Orders.
-/
inductive EcclesialUnityBondKind where
  | charitySupremeBond
  | apostolicFaithProfession
  | commonSacramentalWorship
  | apostolicSuccessionOrders
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
Species of ecclesial rupture wounding visible communion: doctrinal heresy,
total apostasy, and canonical schism.
-/
inductive UnityRuptureSpecies where
  | heresyDoctrinalRefusal
  | apostasyTotalRepudiation
  | schismCommunionBreach
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Modes of ecclesial sanctity: unfailing christological source, pilgrim
holiness embracing penitent sinners, and Marian spotless perfection.
-/
inductive EcclesialSanctityMode where
  | unfailingChristologicalSource
  | pilgrimImperfectPenitent
  | immaculateMarianPerfection
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
Twofold meaning of catholicity: internal plenitude of Christ and salvific
means versus universal geographic and temporal missionary sending.
-/
inductive CatholicityAspect where
  | ontologicalChristologicalFullness
  | universalMissionarySending
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY
Differentiated theological tiers relating humanity to catholic unity:
full Catholic incorporation, imperfect baptized communion, irrevocable
Old Covenant Israelite bond, Abrahamic Islamic monotheism, and seekers
across other religious traditions.
-/
inductive EcclesialRelationTier where
  | catholicFullIncorporation
  | baptizedImperfectCommunion
  | jewishIrrevocableCovenant
  | islamicAbrahamicAdoration
  | otherReligionsSeekingUnknownGod
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
Moral-theological cases governing ecclesial necessity for salvation:
knowing refusal, inculpable ignorance paired with grace-moved seeking,
and enduring evangelization duty.
-/
inductive SalvationNecessityCase where
  | explicitRefusalWhileKnowing
  | inculpableIgnoranceSincereSeeking
  | evangelizationObligationStillBinding
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
Three apostolic dimensions: unrepeatable eyewitness foundation, uninterrupted
Petrine and episcopal succession, and universal lay-ordained apostolate.
-/
inductive ApostolicOfficeDimension where
  | nonTransmissibleWitnessFoundation
  | transmissiblePastoralSuccession
  | universalBaptismalApostolate
  deriving DecidableEq, Repr, BEq

/-! ### Verified Structural Metadata & Register Audit (`CCC 811..870`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Exact slice of `60` consecutive `ParagraphNode`s (`CCC 811..870`) assembled
from `FormalCCC.Structure.p1Chunk16` (`801..850`) and `p1Chunk17` (`851..900`).
-/
def fourMarksNodes : List ParagraphNode :=
  p1Chunk16.drop 10 ++ p1Chunk17.take 20

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Verified structural alignment between `fourMarksNodes` and `inBriefBlock_27` (`B27`):
`55` Body nodes (`811..865`) and `5` *In Brief* nodes (`866..870`).
-/
theorem fourMarksCluster_structure_and_inBrief_valid :
    fourMarksNodes.length = 60 ∧
    isConsecutiveFrom 811 fourMarksNodes = true ∧
    fourMarksNodes.all nodeValid = true ∧
    blockValid inBriefBlock_27 = true ∧
    inBriefBlock_27.bodyIds.head? = some 811 ∧
    inBriefBlock_27.bodyIds.getLast? = some 865 ∧
    inBriefBlock_27.bodyIds.length = 55 ∧
    inBriefBlock_27.inBriefIds = [866, 867, 868, 869, 870] ∧
    (fourMarksNodes.take 55).all (fun n =>
      !n.isInBrief && (n.summarizedByInBriefIds == inBriefBlock_27.inBriefIds)) = true ∧
    (fourMarksNodes.drop 55).all (fun n =>
      n.isInBrief && (n.summarizesBodyIds == inBriefBlock_27.bodyIds)) = true := by
  exact ⟨rfl, rfl, rfl, inBriefBlock_27_valid, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Exact structural verification of primary (`39 R1, 5 R2, 7 R3, 9 R4`) and
secondary (`15 R1, 18 R2, 9 R3, 2 R4`) register counts and paragraph IDs
across `CCC 811..870`.
-/
theorem fourMarksCluster_registers_and_secondary_verified :
    fourMarksNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 39 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 5 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 7 ∧
    fourMarksNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 9 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 15 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 18 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 9 ∧
    fourMarksNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 ∧
    (fourMarksNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map (·.cccId) =
      [815, 833, 837, 861, 862] ∧
    (fourMarksNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map (·.cccId) =
      [817, 818, 821, 848, 849, 851, 863] ∧
    (fourMarksNodes.filter (fun n => n.primaryRegister == .R4_PASTORAL)).map (·.cccId) =
      [822, 826, 828, 852, 853, 854, 855, 856, 864] ∧
    (fourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map (·.cccId) =
      [815, 817, 818, 822, 826, 828, 833, 837, 848, 851, 852, 855, 861, 862, 863] ∧
    (fourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
      [816, 817, 818, 824, 828, 830, 832, 834, 838, 846, 849, 857, 858, 859, 860, 864, 869, 870] ∧
    (fourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map (·.cccId) =
      [820, 825, 827, 837, 844, 846, 847, 853, 856] ∧
    (fourMarksNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
      [821, 829] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Verified `Kernel.Pastoral` Anchors for All 9 `R4_PASTORAL` Paragraphs -/

private def mkPastoralAnchor16 (idx : Nat) (hIdx : idx < p1Chunk16.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk16[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk16[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk16[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk16_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

private def mkPastoralAnchor17 (idx : Nat) (hIdx : idx < p1Chunk17.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk17[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk17[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk17[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk17_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

/-- @provenance ccc_id=822 span=0..403 register=R4_PASTORAL -/
def pastoralAnchor822 : PastoralAnchor :=
  mkPastoralAnchor16 21 (by decide) 822 403 rfl rfl

/-- @provenance ccc_id=826 span=0..642 register=R4_PASTORAL -/
def pastoralAnchor826 : PastoralAnchor :=
  mkPastoralAnchor16 25 (by decide) 826 642 rfl rfl

/-- @provenance ccc_id=828 span=0..529 register=R4_PASTORAL -/
def pastoralAnchor828 : PastoralAnchor :=
  mkPastoralAnchor16 27 (by decide) 828 529 rfl rfl

/-- @provenance ccc_id=852 span=0..586 register=R4_PASTORAL -/
def pastoralAnchor852 : PastoralAnchor :=
  mkPastoralAnchor17 1 (by decide) 852 586 rfl rfl

/-- @provenance ccc_id=853 span=0..495 register=R4_PASTORAL -/
def pastoralAnchor853 : PastoralAnchor :=
  mkPastoralAnchor17 2 (by decide) 853 495 rfl rfl

/-- @provenance ccc_id=854 span=0..860 register=R4_PASTORAL -/
def pastoralAnchor854 : PastoralAnchor :=
  mkPastoralAnchor17 3 (by decide) 854 860 rfl rfl

/-- @provenance ccc_id=855 span=0..419 register=R4_PASTORAL -/
def pastoralAnchor855 : PastoralAnchor :=
  mkPastoralAnchor17 4 (by decide) 855 419 rfl rfl

/-- @provenance ccc_id=856 span=0..584 register=R4_PASTORAL -/
def pastoralAnchor856 : PastoralAnchor :=
  mkPastoralAnchor17 5 (by decide) 856 584 rfl rfl

/-- @provenance ccc_id=864 span=0..465 register=R4_PASTORAL -/
def pastoralAnchor864 : PastoralAnchor :=
  mkPastoralAnchor17 13 (by decide) 864 465 rfl rfl

/-- Ordered list of all `9` verified `R4_PASTORAL` structural anchors in `CCC 811..870`. -/
def r4FourMarksAnchors : List PastoralAnchor :=
  [ pastoralAnchor822, pastoralAnchor826, pastoralAnchor828,
    pastoralAnchor852, pastoralAnchor853, pastoralAnchor854,
    pastoralAnchor855, pastoralAnchor856, pastoralAnchor864 ]

/-- Exact `9` `R4_PASTORAL` paragraph IDs in `P1_26_FourMarksOfChurch`. -/
def expectedR4Ids811_870 : List Nat :=
  [822, 826, 828, 852, 853, 854, 855, 856, 864]

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
Petitionary ecumenical prayer anchor (`822`) grounded in Christ's Passion prayer
for unity (`820`, `821`, `866`).
-/
def typological822 : TypologicalPrefiguration where
  anchor := pastoralAnchor822
  figureKind := .petitionaryPrayer
  fulfillmentCccIds := [820, 821, 866]
  fulfillmentIdsValid := rfl

/--
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
Contemplative ecclesial charity anchor (`826`) pointing toward the sacramental
and apostolic centrality of love (`815`, `824`, `864`).
-/
def typological826 : TypologicalPrefiguration where
  anchor := pastoralAnchor826
  figureKind := .liturgicalDoxology
  fulfillmentCccIds := [815, 824, 864]
  fulfillmentIdsValid := rfl

/-- Canonical `TypologicalPrefiguration` anchors within `CCC 811..870`. -/
def fourMarksTypologicalAnchors : List TypologicalPrefiguration :=
  [typological822, typological826]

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
Non-vacuous structural verification of all `9` `R4_PASTORAL` anchors in `CCC 811..870`,
including unique IDs, bounded byte spans, `B27` linkage, exact secondary registers,
typological prefiguration fulfillment IDs, and proof that zero `R4_PASTORAL` nodes
in `811..870` have `LITURGICAL` or `SCRIPTURE` footnotes (so no `LiturgicalPrayerAnchor`
exists over `fourMarksNodes`, whereas liturgical citations in `839` and `857` live on
`R1_ONTOLOGY` nodes).
-/
theorem r4_pastoral_anchors_four_marks_verified :
    r4FourMarksAnchors.length = 9 ∧
    r4FourMarksAnchors.map (·.node.cccId) = expectedR4Ids811_870 ∧
    (r4FourMarksAnchors.map (·.node.cccId)).Nodup ∧
    r4FourMarksAnchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node &&
      decide (a.span.spanStart ≤ a.span.spanEnd) &&
      decide (a.span.spanEnd ≤ a.node.charLength) &&
      !a.node.isInBrief &&
      (a.node.summarizedByInBriefIds == inBriefBlock_27.inBriefIds)) = true ∧
    pastoralAnchor828.node.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    pastoralAnchor853.node.secondaryRegisters = [.R3_DEONTIC] ∧
    pastoralAnchor854.node.secondaryRegisters = [] ∧
    pastoralAnchor856.node.secondaryRegisters = [.R3_DEONTIC] ∧
    pastoralAnchor864.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    fourMarksTypologicalAnchors.all (fun t =>
      !t.fulfillmentCccIds.isEmpty && t.fulfillmentCccIds.all validParagraphId) = true ∧
    (∀ l : LiturgicalPrayerAnchor, l.anchor.node ∈ fourMarksNodes → False) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · decide
  · have hno :
        fourMarksNodes.all (fun n =>
          n.primaryRegister != .R4_PASTORAL ||
          !n.footnotes.any (fun f => f.category == .LITURGICAL || f.category == .SCRIPTURE)) = true :=
      rfl
    intro l hmem
    have hchk := List.all_eq_true.mp hno l.anchor.node hmem
    have hp := l.anchor.isPastoral
    have hlit := l.hasLiturgicalOrScripturalSource
    simp [hp, hlit] at hchk
    cases hchk

/-! ### Semantic Signature & Doctrinal Laws (`CCC 811..870`) -/

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
Semantic signature formalizing all `60` paragraphs (`CCC 811..870`) over
`Kernel.Core`, `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Sacramental`,
`Kernel.Deontic`, and `Kernel.Pastoral` without theological smoothing.
-/
structure FourMarksSystem where
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineHolinessSource : analogical.Entity
  pilgrimMemberSubject : analogical.Entity
  hypostatic : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatological : EschatologicalJudgment
  humanConscience : ConscienceJudgment
  invincibleIgnoranceGrace : GraceGift
  ecclesialLife : SupernaturalLife
  missionFreedom : HumanFreedom
  apostolicCooperation : GraceFreeWillCooperation
  -- R2_SACRAMENTAL anchors (`815..818, 824, 828, 830, 832..834, 837..838, 846..849, 857..862, 864, 869..870`)
  baptismBondConfig : SacramentalConfig
  eucharistCommunionConfig : SacramentalConfig
  holyOrdersSuccessionConfig : SacramentalConfig
  sacramentalChurchIntention : MinisterialIntention
  extraordinarySalvationWitness : ExtraordinaryGraceWitness
  -- R3_DEONTIC anchors (`817, 818, 820, 821, 825, 827, 837, 844, 846..849, 851, 853, 856, 863`)
  schismHeresyRuptureObject : MoralObject
  schismRuptureAct : MoralAct
  inculpableBornSeparatedAct : MoralAct
  ecumenicalRenewalAct : MoralAct
  charityPersistenceAct : MoralAct
  knowinglyRefusingChurchObject : MoralObject
  knowinglyRefusingChurchAct : MoralAct
  sincereInvincibleSeekerAct : MoralAct
  evangelizingMissionAct : MoralAct
  -- Verified structural slices
  clusterNodes : List ParagraphNode
  r4Anchors : List PastoralAnchor
  -- Distinct typed domain carriers (`|D| > 1`)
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
  -- I. Four Marks Introduction & Credibility (`811..812`)
  fourMarksInseparableAndChristGivenThroughSpirit : Prop
  fourMarksCalledToRealization : Prop
  recognizedByFaithYetHistoricallyIrrefutableWitness : Prop
  -- II. The Church Is One (`813..822`)
  unityRootedInTrinityCrossAndSpiritSoul : Prop
  unityEmbracesDiversePeoplesGiftsAndParticularTraditions : Prop
  sinConstantlyThreatensGiftOfUnity : Prop
  allFourUnityBondsActive : EcclesialUnityBondKind → Prop
  soleChurchEntrustedToPeterSubsistsInCatholicChurch : Prop
  fullnessOfMeansObtainedSolelyThroughCatholicChurch : Prop
  historicalRiftsInvolveHumanSinAndOftenMutualBlame : Prop
  ruptureSpeciesDistinguished : UnityRuptureSpecies → Prop
  descendantsNotChargedWithSeparationSin : Prop
  justifiedByFaithAndBaptismRecognizedAsBrothers : Prop
  genuineSanctifyingElementsOutsideVisibleConfines : Prop
  outsideElementsDerivePowerFromCatholicFullness : Prop
  unlosableUnityGiftMustIncreaseUntilEndOfTime : Prop
  christHighPriestlyPrayerUrgesUnityRecovery : Prop
  sevenEcumenicalRequirementsActive : Prop
  spiritualEcumenismConversionAndCommonPrayerSoul : Prop
  -- III. The Church Is Holy (`823..829`)
  churchHeldUnfailinglyHolyThroughBridegroomAndSpirit : Prop
  sanctifiedAndSanctifyingWithDepositedMeans : Prop
  terrestrialSanctityRealYetImperfectUniversalCall : Prop
  sanctityModesDistinguished : EcclesialSanctityMode → Prop
  christSinlessWhileChurchClaspsSinnersInPenance : Prop
  wheatAndTaresMixedInMembersUntilEndOfTime : Prop
  maryAlreadyAllHolyWhileFaithfulStrive : Prop
  -- IV. The Church Is Catholic (`830..856`)
  catholicityAspectsActive : CatholicityAspect → Prop
  fullnessOfFaithSacramentsAndApostolicMinistryPresent : Prop
  sentToAllHumanityAcrossAllPlacesAndAges : Prop
  presentInLegitimateLocalEucharisticAssemblies : Prop
  particularChurchInCommunionWithApostolicBishop : Prop
  communionWithRomePresidingInCharityNecessary : Prop
  universalChurchNotSumOrFederationOfParticulars : Prop
  richDiversityOfRitesDisciplinesResplendent : Prop
  allHumanityDifferentlyOrderedToCatholicUnity : Prop
  fullIncorporationRequiresSpiritBondsAndCharityPerseverance : Prop
  inBodyNotInHeartFailsSalvation : Prop
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity : Prop
  uniqueLinkWithJewishPeopleIrrevocableCovenant : Prop
  jewishResponseToOldCovenantDistinctFromOtherReligions : Prop
  sharedMessianicHorizonWithChristologicalDrama : Prop
  islamicAbrahamicMonotheismAndLastDayAdoration : Prop
  commonHumanOriginAndDestinyUnderProvidence : Prop
  goodnessAndTruthInReligionsAsGospelPreparation : Prop
  humanReligiousErrorsDisfigureImagoAndRiskDespair : Prop
  churchWorldReconciledPrefiguredByNoahArk : Prop
  salvationThroughChristHeadAndChurchBodyViaBaptism : Prop
  knowingRefusalPrecludesSalvation : Prop
  inculpableIgnoranceAndGraceMovedConscienceMaySave : Prop
  divineExtraordinaryGuidanceKeepsEvangelizationBinding : Prop
  greatCommissionUniversalSacramentAndTrinitarianBaptism : Prop
  missionOriginatesInEternalTrinitarianLove : Prop
  missionAimShareCommunionOfFatherSonSpirit : Prop
  universalSalvationWillAndTruthCompelMissionaryDuty : Prop
  -- V. The Church Is Apostolic (`857..865`)
  threefoldApostolicFoundationDepositAndSuccession : Prop
  fatherSendsSonWhoSendsApostoloiToContinueMission : Prop
  apostlesShareFilialDependenceAndMysteryStewardship : Prop
  uniqueEyewitnessFoundationCannotBeTransmitted : Prop
  ongoingPastoralMissionAppointedWithProvenSuccessors : Prop
  petrineAndEpiscopalOfficeEnduresByDivineInstitution : Prop
  hearingOrDespisingBishopsReachesChristAndFather : Prop
  wholeChurchApostolicViaOriginCommunionAndUniversalSending : Prop
  everyChristianVocationEntailsBodyApostolate : Prop
  ultimateIdentityOfFourMarksInEschatologicalKingdom : Prop
  -- VI. R4_PASTORAL Secondary Contexts (`822, 826, 828, 852..856, 864`)
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower : Prop
  charityHeartAndMotiveForceOfAllVocations : Prop
  canonizedSaintsSourceOfRenewalAndApostolicMeasure : Prop
  spiritProtagonistLeadsAlongChristKenoticMartyrWay : Prop
  crossAndPenanceOvercomeHumanFrailtyDiscrepancy : Prop
  patientInculturationLeavenAmidstDefeats : Prop
  missionaryEffortStimulatesEcumenism : Prop
  respectfulDialogueAppreciatingSeedsAndPurifyingError : Prop
  christSourceAndEucharisticCharitySoulOfApostolate : Prop
  -- VII. Distinct *In Brief* `B27` Target Claims (`866, 867, 869`)
  oneLordFaithBaptismBodySpiritHopeOvercomingDivisions : Prop
  mostHolyGodAuthorAndSinlessOneMadeOfSinners : Prop
  upheldInfalliblyInTruthByChristThroughPopeAndBishops : Prop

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
Doctrinal, sacramental, and deontic laws for the Four Marks introduction and
Ecclesial Unity (`CCC 811..821`), grounding *subsistit in* (`816, 819`),
visible unity bonds (`815`), rupture species and non-imputable separation
(`817, 818`), and concrete ecumenical obligations (`820, 821`).
-/
structure UnityAndFourMarksIntroLaws (S : FourMarksSystem) : Prop where
  /-- @provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY -/
  fourMarksOriginAndCall :
    S.fourMarksInseparableAndChristGivenThroughSpirit ∧
    S.fourMarksCalledToRealization ∧
    S.ecclesial.marks.allFourHold = true ∧
    S.ecclesial.isCanonical = true
  /-- @provenance ccc_id=812 span=0..479 register=R1_ONTOLOGY -/
  faithRecognitionAndCredibilitySign :
    S.recognizedByFaithYetHistoricallyIrrefutableWitness
  /-- @provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY -/
  trinitarianChristologicalPneumatologicalUnity :
    S.unityRootedInTrinityCrossAndSpiritSoul ∧
    S.trinity.ousiaOf S.trinity.father = S.trinity.godOusia ∧
    S.trinity.ousiaOf S.trinity.son = S.trinity.godOusia ∧
    S.trinity.ousiaOf S.trinity.holySpirit = S.trinity.godOusia ∧
    S.hypostatic.isCanonical = true ∧
    S.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  /-- @provenance ccc_id=814 span=0..748 register=R1_ONTOLOGY -/
  diversityWithinUnityAndSinThreat :
    S.unityEmbracesDiversePeoplesGiftsAndParticularTraditions ∧
    S.sinConstantlyThreatensGiftOfUnity
  /-- @provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL -/
  charityAndVisibleSacramentalUnityBonds :
    (∀ b : EcclesialUnityBondKind, S.allFourUnityBondsActive b) ∧
    S.baptismBondConfig.sacrament = .baptism ∧
    S.baptismBondConfig.isValid = true ∧
    S.eucharistCommunionConfig.sacrament = .eucharist ∧
    S.eucharistCommunionConfig.isValid = true ∧
    S.holyOrdersSuccessionConfig.sacrament = .holyOrders ∧
    S.holyOrdersSuccessionConfig.isValid = true ∧
    S.sacramentalChurchIntention.isSufficient = true
  /-- @provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY -/
  subsistitInCatholicFullness :
    S.soleChurchEntrustedToPeterSubsistsInCatholicChurch ∧
    S.fullnessOfMeansObtainedSolelyThroughCatholicChurch ∧
    S.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    S.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  /-- @provenance ccc_id=817 span=0..707 register=R3_DEONTIC -/
  ecclesialRupturesRequireHumanSin :
    S.historicalRiftsInvolveHumanSinAndOftenMutualBlame ∧
    (∀ r : UnityRuptureSpecies, S.ruptureSpeciesDistinguished r) ∧
    S.schismHeresyRuptureObject.isIntrinsicallyDisordered = true ∧
    S.schismRuptureAct.isDeliberate = true ∧
    S.schismRuptureAct.object = S.schismHeresyRuptureObject
  /-- @provenance ccc_id=818 span=0..511 register=R3_DEONTIC -/
  descendantsInculpableAndBaptizedBrothers :
    S.descendantsNotChargedWithSeparationSin ∧
    S.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
    S.inculpableBornSeparatedAct.isDeliberate = true ∧
    S.inculpableBornSeparatedAct.object = S.schismHeresyRuptureObject ∧
    S.inculpableBornSeparatedAct.conscience.invincibleIgnorance = true ∧
    S.inculpableBornSeparatedAct.conscience.culpableNegligence = false ∧
    S.baptismBondConfig.isFruitful = true
  /-- @provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY -/
  outsideElementsDerivingFromFullness :
    S.genuineSanctifyingElementsOutsideVisibleConfines ∧
    S.outsideElementsDerivePowerFromCatholicFullness ∧
    S.ecclesial.elementsDerivePowerFromFullness = true
  /-- @provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY -/
  unlosableUnityGiftAndHighPriestlyPrayer :
    S.unlosableUnityGiftMustIncreaseUntilEndOfTime ∧
    S.christHighPriestlyPrayerUrgesUnityRecovery
  /-- @provenance ccc_id=821 span=0..951 register=R3_DEONTIC -/
  ecumenicalConversionPrayerAndDialogueDuties :
    S.sevenEcumenicalRequirementsActive ∧
    S.spiritualEcumenismConversionAndCommonPrayerSoul ∧
    S.ecumenicalRenewalAct.isDeliberate = true ∧
    S.ecumenicalRenewalAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Doctrinal laws for Ecclesial Holiness (`CCC 823..825, 827, 829`): Triune
sanctifying source purified analogically, imperfect terrestrial perfection,
penitent embrace of sinners amid wheat and tares until Parousia, and Marian
already-consummated holiness.
-/
structure EcclesialHolinessLaws (S : FourMarksSystem) : Prop where
  /-- @provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY -/
  unfailingChristologicalBridalHoliness :
    S.churchHeldUnfailinglyHolyThroughBridegroomAndSpirit ∧
    S.analogical.isCreator S.divineHolinessSource ∧
    S.analogical.isCreature S.pilgrimMemberSubject ∧
    S.analogical.analogicallyGood S.divineHolinessSource
  /-- @provenance ccc_id=824 span=0..388 register=R1_ONTOLOGY -/
  sanctifiedAndSanctifyingMeans :
    S.sanctifiedAndSanctifyingWithDepositedMeans ∧
    S.ecclesialLife.isActive = true ∧
    S.ecclesialLife.grace.indwellingTrinity = true
  /-- @provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY -/
  imperfectTerrestrialHolinessAndUniversalCall :
    S.terrestrialSanctityRealYetImperfectUniversalCall ∧
    (∀ m : EcclesialSanctityMode, S.sanctityModesDistinguished m)
  /-- @provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY -/
  sinlessHeadAndPenitentSinnersAmidWheatTares :
    S.christSinlessWhileChurchClaspsSinnersInPenance ∧
    S.wheatAndTaresMixedInMembersUntilEndOfTime ∧
    S.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    S.hypostatic.humanSpec.likeUsExceptSin = true ∧
    S.eschatological.isCanonical = true
  /-- @provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY -/
  marianAllHolyPerfectionAndPilgrimStriving :
    S.maryAlreadyAllHolyWhileFaithfulStrive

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
Doctrinal, sacramental, and deontic laws for Catholicity, Particular Churches,
Graduated Relations (non-Catholic Christians, Jews, Muslims, other religions),
*Extra Ecclesiam Nulla Salus*, and Missionary Mandate (`CCC 830..851`).
-/
structure CatholicityAndMissionLaws (S : FourMarksSystem) : Prop where
  /-- @provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY -/
  catholicityChristologicalPlenitude :
    S.catholicityAspectsActive .ontologicalChristologicalFullness ∧
    S.fullnessOfFaithSacramentsAndApostolicMinistryPresent ∧
    S.holyOrdersSuccessionConfig.isLicit = true
  /-- @provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY -/
  catholicityUniversalSending :
    S.catholicityAspectsActive .universalMissionarySending ∧
    S.sentToAllHumanityAcrossAllPlacesAndAges
  /-- @provenance ccc_id=832 span=0..578 register=R1_ONTOLOGY -/
  localEucharisticAssemblyPresence :
    S.presentInLegitimateLocalEucharisticAssemblies ∧
    S.eucharistCommunionConfig.isLicit = true ∧
    S.eucharistCommunionConfig.isFruitful = true
  /-- @provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL -/
  particularDiocesanBishopCommunion :
    S.particularChurchInCommunionWithApostolicBishop ∧
    S.holyOrdersSuccessionConfig.minister.role = .bishop ∧
    S.holyOrdersSuccessionConfig.minister.hasCanonicalJurisdictionOrNecessity = true
  /-- @provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY -/
  romanSeeCommunionAndIndefectibility :
    S.communionWithRomePresidingInCharityNecessary ∧
    S.ecclesial.foundation.petrinePrimacyAndSuccession = true
  /-- @provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY -/
  universalPrecedenceOverFederation :
    S.universalChurchNotSumOrFederationOfParticulars ∧
    S.richDiversityOfRitesDisciplinesResplendent ∧
    S.ecclesial.universalNotMereFederationOfLocals = true
  /-- @provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY -/
  universalCallAndDifferentiatedOrdering :
    S.allHumanityDifferentlyOrderedToCatholicUnity ∧
    S.tierKindOf S.catholicFullTier = .catholicFullIncorporation ∧
    S.tierKindOf S.baptizedImperfectTier = .baptizedImperfectCommunion ∧
    S.tierKindOf S.jewishCovenantTier = .jewishIrrevocableCovenant ∧
    S.tierKindOf S.islamicAbrahamicTier = .islamicAbrahamicAdoration ∧
    S.tierKindOf S.otherReligionsTier = .otherReligionsSeekingUnknownGod
  /-- @provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL -/
  fullIncorporationAndCharityPerseverance :
    S.fullIncorporationRequiresSpiritBondsAndCharityPerseverance ∧
    S.inBodyNotInHeartFailsSalvation ∧
    S.charityPersistenceAct.isDeliberate = true ∧
    S.charityPersistenceAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY -/
  imperfectBaptizedAndOrthodoxProximity :
    S.imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity
  /-- @provenance ccc_id=839 span=0..694 register=R1_ONTOLOGY -/
  jewishIrrevocableCovenantBond :
    S.uniqueLinkWithJewishPeopleIrrevocableCovenant ∧
    S.jewishResponseToOldCovenantDistinctFromOtherReligions
  /-- @provenance ccc_id=840 span=0..490 register=R1_ONTOLOGY -/
  sharedMessianicExpectationAndChristologicalDrama :
    S.sharedMessianicHorizonWithChristologicalDrama
  /-- @provenance ccc_id=841 span=0..297 register=R1_ONTOLOGY -/
  islamicAbrahamicMonotheism :
    S.islamicAbrahamicMonotheismAndLastDayAdoration
  /-- @provenance ccc_id=842 span=0..439 register=R1_ONTOLOGY -/
  nonChristianCommonOriginAndDestiny :
    S.commonHumanOriginAndDestinyUnderProvidence
  /-- @provenance ccc_id=843 span=0..385 register=R1_ONTOLOGY -/
  otherReligionsSeedsAsGospelPreparation :
    S.goodnessAndTruthInReligionsAsGospelPreparation
  /-- @provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY -/
  religiousLimitsErrorAndCreatureIdolatry :
    S.humanReligiousErrorsDisfigureImagoAndRiskDespair
  /-- @provenance ccc_id=845 span=0..510 register=R1_ONTOLOGY -/
  reconciledWorldAndArkPrefiguration :
    S.churchWorldReconciledPrefiguredByNoahArk
  /-- @provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY -/
  extraEcclesiamPositiveAndKnowingRefusal :
    S.salvationThroughChristHeadAndChurchBodyViaBaptism ∧
    S.knowingRefusalPrecludesSalvation ∧
    S.salvationCaseKindOf S.knowingRefusalCase = .explicitRefusalWhileKnowing ∧
    S.knowinglyRefusingChurchObject.isIntrinsicallyDisordered = true ∧
    S.knowinglyRefusingChurchAct.isDeliberate = true ∧
    S.knowinglyRefusingChurchAct.object = S.knowinglyRefusingChurchObject ∧
    S.baptismBondConfig.isLicit = true
  /-- @provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY -/
  inculpableIgnoranceAndGraceMovedSeeking :
    S.inculpableIgnoranceAndGraceMovedConscienceMaySave ∧
    S.salvationCaseKindOf S.inculpableSeekingCase = .inculpableIgnoranceSincereSeeking ∧
    S.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true ∧
    S.humanConscience.invincibleIgnorance = true ∧
    S.humanConscience.culpableNegligence = false ∧
    S.humanConscience.followsJudgmentInGoodFaith = true ∧
    S.invincibleIgnoranceGrace.gratuitouslyGiven = true ∧
    S.sincereInvincibleSeekerAct.isDeliberate = true ∧
    S.sincereInvincibleSeekerAct.evaluateObjective = .morallyGood ∧
    S.extraordinarySalvationWitness.isCanonical = true
  /-- @provenance ccc_id=848 span=0..263 register=R3_DEONTIC -/
  evangelizationDutyRemainsBinding :
    S.divineExtraordinaryGuidanceKeepsEvangelizationBinding ∧
    S.evangelizingMissionAct.isDeliberate = true ∧
    S.evangelizingMissionAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=849 span=0..526 register=R3_DEONTIC -/
  missionaryMandateAndTrinitarianBaptism :
    S.greatCommissionUniversalSacramentAndTrinitarianBaptism ∧
    S.baptismBondConfig.form.trinitarianInvocation = true
  /-- @provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY -/
  trinitarianOriginAndGoalOfMission :
    S.missionOriginatesInEternalTrinitarianLove ∧
    S.missionAimShareCommunionOfFatherSonSpirit
  /-- @provenance ccc_id=851 span=0..692 register=R3_DEONTIC -/
  universalSalvationWillAndMissionUrgency :
    S.universalSalvationWillAndTruthCompelMissionaryDuty ∧
    S.missionFreedom.isAuthenticExercise = true ∧
    S.apostolicCooperation.isAuthenticMerit = true

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Doctrinal, sacramental, and deontic laws for Apostolicity (`CCC 857..863, 865`),
distinguishing unrepeatable witness foundation from uninterrupted episcopal and
Petrine succession, universal Christian apostolate, and eschatological fulfillment.
-/
structure ApostolicityAndEschatologicalLaws (S : FourMarksSystem) : Prop where
  /-- @provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY -/
  threefoldApostolicStructure :
    S.threefoldApostolicFoundationDepositAndSuccession ∧
    S.ecclesial.foundation.isValid = true
  /-- @provenance ccc_id=858 span=0..496 register=R1_ONTOLOGY -/
  emissaryMissionOfSonAndTwelve :
    S.fatherSendsSonWhoSendsApostoloiToContinueMission
  /-- @provenance ccc_id=859 span=0..499 register=R1_ONTOLOGY -/
  filialDependenceAndMysteryStewardship :
    S.apostlesShareFilialDependenceAndMysteryStewardship
  /-- @provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY -/
  nonTransmissibleWitnessVsPermanentMission :
    S.uniqueEyewitnessFoundationCannotBeTransmitted ∧
    S.ongoingPastoralMissionAppointedWithProvenSuccessors ∧
    S.apostolicKindOf S.uniqueEyewitnessFoundation = .nonTransmissibleWitnessFoundation ∧
    S.apostolicKindOf S.transmissibleBishopOffice = .transmissiblePastoralSuccession
  /-- @provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL -/
  testamentarySuccessionOfProvenMinisters :
    S.holyOrdersSuccessionConfig.sacrament = .holyOrders ∧
    S.holyOrdersSuccessionConfig.isValid = true ∧
    S.holyOrdersSuccessionConfig.isLicit = true
  /-- @provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL -/
  enduringPetrineAndEpiscopalShepherding :
    S.petrineAndEpiscopalOfficeEnduresByDivineInstitution ∧
    S.hearingOrDespisingBishopsReachesChristAndFather
  /-- @provenance ccc_id=863 span=0..498 register=R3_DEONTIC -/
  universalChristianApostolateVocation :
    S.wholeChurchApostolicViaOriginCommunionAndUniversalSending ∧
    S.everyChristianVocationEntailsBodyApostolate ∧
    S.apostolicKindOf S.universalLaityApostolate = .universalBaptismalApostolate
  /-- @provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY -/
  eschatologicalIdentityOfFourMarks :
    S.ultimateIdentityOfFourMarksInEschatologicalKingdom ∧
    S.eschatological.newHeavensAndNewEarth = true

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
Structural integrity and cross-register contextualization for all `9`
`R4_PASTORAL` paragraphs in `CCC 811..870`, anchored via `Kernel.Pastoral`.
-/
structure FourMarksPastoralAnchoringLaws (S : FourMarksSystem) : Prop where
  allNineAnchorsVerified :
    S.r4Anchors.length = 9 ∧
    S.r4Anchors.map (·.node.cccId) = expectedR4Ids811_870 ∧
    (S.r4Anchors.map (·.node.cccId)).Nodup ∧
    S.r4Anchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node &&
      !a.node.isInBrief &&
      (a.node.summarizedByInBriefIds == inBriefBlock_27.inBriefIds)) = true
  pastoralCrossRegisterThemes :
    S.ecumenicalHopeInChristPrayerFatherLoveSpiritPower ∧
    S.charityHeartAndMotiveForceOfAllVocations ∧
    S.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
    S.spiritProtagonistLeadsAlongChristKenoticMartyrWay ∧
    S.crossAndPenanceOvercomeHumanFrailtyDiscrepancy ∧
    S.patientInculturationLeavenAmidstDefeats ∧
    S.missionaryEffortStimulatesEcumenism ∧
    S.respectfulDialogueAppreciatingSeedsAndPurifyingError ∧
    S.christSourceAndEucharisticCharitySoulOfApostolate

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
Complete Body specification for `P1_26_FourMarksOfChurch` (`CCC 811..865`),
binding all `60` structural nodes (`811..870`), all `46` Body `R1..R3`
paragraphs, and all `9` `R4_PASTORAL` structural anchors.
-/
structure FourMarksBody (S : FourMarksSystem) : Prop where
  nodesMatchStructure : S.clusterNodes = fourMarksNodes
  anchorsMatchStructure : S.r4Anchors = r4FourMarksAnchors
  unityAndIntro : UnityAndFourMarksIntroLaws S
  holiness : EcclesialHolinessLaws S
  catholicityAndMission : CatholicityAndMissionLaws S
  apostolicity : ApostolicityAndEschatologicalLaws S
  pastoralAnchoring : FourMarksPastoralAnchoringLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
Trinitarian, Christological, and *subsistit in* anti-collapse theorem
(`CCC 813, 816, 819, 835` via `Kernel.Ontology` and `Kernel.CreedExt`):
the divine Persons share the single indivisible divine Essence without
hypostatic collapse, Christ's two unconfused natures belong to the single
Son (blocking five classical heresies), fullness of salvific means subsists
in the Catholic Church while separated communities retain genuine sanctifying
elements without fullness (blocking both relativism and exclusivism), and the
universal Church never collapses into a mere federation of local churches.
-/
theorem fourMarksBody_trinitarian_hypostatic_and_subsistit_in
    {S : FourMarksSystem} (h : FourMarksBody S) :
    S.trinity.ousiaOf S.trinity.father = S.trinity.ousiaOf S.trinity.son ∧
    S.trinity.ousiaOf S.trinity.son = S.trinity.ousiaOf S.trinity.holySpirit ∧
    S.trinity.father ≠ S.trinity.son ∧
    S.trinity.son ≠ S.trinity.holySpirit ∧
    ¬ (∀ x y : S.trinity.DivineHypostasis, x = y) ∧
    S.hypostatic.divineNature ≠ S.hypostatic.humanNature ∧
    S.hypostatic.natureOwner S.hypostatic.humanNature = S.hypostatic.trinity.son ∧
    S.ecclesial.hasFullnessOfMeans S.ecclesial.catholicChurch ∧
    S.ecclesial.hasRealSanctifyingElements S.ecclesial.separatedCommunity ∧
    ¬ S.ecclesial.hasFullnessOfMeans S.ecclesial.separatedCommunity ∧
    S.ecclesial.catholicChurch ≠ S.ecclesial.separatedCommunity ∧
    ¬ (∀ c : S.ecclesial.Community,
        S.ecclesial.hasRealSanctifyingElements c → S.ecclesial.hasFullnessOfMeans c) ∧
    ¬ (∀ c : S.ecclesial.Community,
        S.ecclesial.hasRealSanctifyingElements c → S.ecclesial.inVisiblePetrineCommunion c) ∧
    S.ecclesial.universalNotMereFederationOfLocals = true := by
  have htr := ousia_identity_does_not_collapse_hypostases S.trinity
  have hnocoll := no_hypostasis_one_element_collapse S.trinity
  have hnat := hypostaticUnion_distinct_natures_one_person S.hypostatic
  have hecc := subsistitIn_preserves_fullness_and_outside_elements S.ecclesial
  have hblk := ecclesial_blocks_relativism_and_exclusivism S.ecclesial
  exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, hnocoll, hnat.1, hnat.2.2,
    hecc.1, hecc.2.1, hecc.2.2.1, hecc.2.2.2, hblk.1, hblk.2,
    h.catholicityAndMission.universalPrecedenceOverFederation.2.2⟩

/--
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=825 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Holiness, analogical separation, and eschatological anti-universalism theorem
(`CCC 823, 825, 827, 829` via `Kernel.Ontology` and `Kernel.CreedExt`):
uncreated divine Holiness never collapses univocally into created finite
members, the Church embraces sinners while remaining unfailingly holy via
active sanctifying grace, Marian spotless perfection stays distinct from
pilgrim striving, and eschatological judgment preserves particular vs. final
distinction without mechanical universalism.
-/
theorem fourMarksBody_holiness_analogical_and_eschatological
    {S : FourMarksSystem} (h : FourMarksBody S) :
    S.divineHolinessSource ≠ S.pilgrimMemberSubject ∧
    ¬ (∀ x : S.analogical.Entity,
        S.analogical.analogicallyGood x → S.analogical.finiteSpatiotemporal x) ∧
    S.ecclesialLife.isActive = true ∧
    S.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    S.hypostatic.humanSpec.likeUsExceptSin = true ∧
    S.eschatological.particularTiming ≠ S.eschatological.generalTiming ∧
    S.eschatological.godPredestinesNoneToHell = true ∧
    ¬ (∀ diesInGrace fullyPurified : Bool,
        (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
          .eternalBeatitudeHeaven) := by
  have h823 := h.holiness.unfailingChristologicalBridalHoliness
  have hsep := analogical_separates_creator_and_creature S.analogical
    h823.2.1 h823.2.2.1
  have hblk := analogical_blocks_univocal_leak S.analogical
    h823.2.1 h823.2.2.2
  have heschCan := h.holiness.sinlessHeadAndPenitentSinnersAmidWheatTares.2.2.2.2
  have hpart := particular_vs_final_judgment_distinct S.eschatological heschCan
  have hnoUniv := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    S.eschatological heschCan
  exact ⟨hsep, hblk, h.holiness.sanctifiedAndSanctifyingMeans.2.1,
    h.holiness.sinlessHeadAndPenitentSinnersAmidWheatTares.2.2.1,
    h.holiness.sinlessHeadAndPenitentSinnersAmidWheatTares.2.2.2.1,
    hpart.1, hnoUniv.2.2.2.2, hnoUniv.2.2.2.1⟩

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=838 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
Sacramental character, anti-Donatist invariance, extraordinary grace, and
graduated catholicity theorem (`CCC 815, 833, 836, 838, 847, 861` via
`Kernel.Sacramental`): Baptism and Holy Orders imprint indelible
non-repeatable character whereas Eucharist does not, all three remain valid
independently of the minister's subjective state of grace, extraordinary
salvation operates outside sacramental rite for inculpable seekers, and all
five ecclesial relation tiers remain strictly distinct.
-/
theorem fourMarksBody_sacramental_character_and_relation_tiers
    {S : FourMarksSystem} (h : FourMarksBody S) (g : Bool) :
    (evaluateSacrament S.baptismBondConfig).character.indelible = true ∧
    (evaluateSacrament S.baptismBondConfig).character.nonRepeatable = true ∧
    (evaluateSacrament S.holyOrdersSuccessionConfig).character.indelible = true ∧
    (evaluateSacrament S.holyOrdersSuccessionConfig).character.nonRepeatable = true ∧
    (evaluateSacrament S.eucharistCommunionConfig).character.imprintsCharacter = false ∧
    ({ S.baptismBondConfig with
         minister := { S.baptismBondConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ S.eucharistCommunionConfig with
         minister := { S.eucharistCommunionConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ S.holyOrdersSuccessionConfig with
         minister := { S.holyOrdersSuccessionConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    S.extraordinarySalvationWitness.isSacrament = false ∧
    S.extraordinarySalvationWitness.confersFruitsOfBaptism = true ∧
    S.tierKindOf S.catholicFullTier ≠ S.tierKindOf S.baptizedImperfectTier ∧
    S.tierKindOf S.baptizedImperfectTier ≠ S.tierKindOf S.jewishCovenantTier ∧
    S.tierKindOf S.jewishCovenantTier ≠ S.tierKindOf S.islamicAbrahamicTier ∧
    S.tierKindOf S.islamicAbrahamicTier ≠ S.tierKindOf S.otherReligionsTier := by
  have hbapSac := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.1
  have hbapVal := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.2.1
  have heucSac := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.2.2.1
  have heucVal := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.2.2.2.1
  have hordSac := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.2.2.2.2.1
  have hordVal := h.unityAndIntro.charityAndVisibleSacramentalUnityBonds.2.2.2.2.2.2.1
  have hchBap := valid_baptism_imprints_indelible_nonrepeatable_character hbapSac hbapVal
  have hchOrd :
      (evaluateSacrament S.holyOrdersSuccessionConfig).character.indelible = true ∧
      (evaluateSacrament S.holyOrdersSuccessionConfig).character.nonRepeatable = true := by
    simp [evaluateSacrament, hordVal, hordSac, SacramentKind.hasCharacter]
  have hchEuc :
      (evaluateSacrament S.eucharistCommunionConfig).character.imprintsCharacter = false := by
    simp [evaluateSacrament, heucSac, SacramentKind.hasCharacter]
  have hinvB := valid_independent_of_minister_holiness S.baptismBondConfig g
  rw [hbapVal] at hinvB
  have hinvE := valid_independent_of_minister_holiness S.eucharistCommunionConfig g
  rw [heucVal] at hinvE
  have hinvO := valid_independent_of_minister_holiness S.holyOrdersSuccessionConfig g
  rw [hordVal] at hinvO
  have hextCan := h.catholicityAndMission.inculpableIgnoranceAndGraceMovedSeeking.2.2.2.2.2.2.2.2.2
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hextCan
  have h836 := h.catholicityAndMission.universalCallAndDifferentiatedOrdering
  have ht1 : S.tierKindOf S.catholicFullTier ≠ S.tierKindOf S.baptizedImperfectTier := by
    rw [h836.2.1, h836.2.2.1]; intro heq; cases heq
  have ht2 : S.tierKindOf S.baptizedImperfectTier ≠ S.tierKindOf S.jewishCovenantTier := by
    rw [h836.2.2.1, h836.2.2.2.1]; intro heq; cases heq
  have ht3 : S.tierKindOf S.jewishCovenantTier ≠ S.tierKindOf S.islamicAbrahamicTier := by
    rw [h836.2.2.2.1, h836.2.2.2.2.1]; intro heq; cases heq
  have ht4 : S.tierKindOf S.islamicAbrahamicTier ≠ S.tierKindOf S.otherReligionsTier := by
    rw [h836.2.2.2.2.1, h836.2.2.2.2.2]; intro heq; cases heq
  exact ⟨hchBap.2.1, hchBap.2.2, hchOrd.1, hchOrd.2, hchEuc,
    hinvB, hinvE, hinvO, hextCan.1.1.1, hextCan.1.1.2, ht1, ht2, ht3, ht4⟩

/--
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
Deontic ecumenism, *extra ecclesiam* culpability separation, and missionary
cooperation theorem (`CCC 817, 818, 821, 837, 846..848, 851` via
`Kernel.Deontic` and `GraceFreeWillCooperation`):
ecumenical renewal, persevering charity, sincere conscience seeking, and
evangelizing mission evaluate objectively to `.morallyGood`; schism rupture
and knowing refusal of the Church have intrinsically disordered objects and
evaluate to `.morallyEvil`; yet those born and raised in separated communities
without culpable negligence have `.nonImputable` subjective culpability;
and authentic missionary merit requires both gratuitous grace and free consent.
-/
theorem fourMarksBody_deontic_ecumenism_culpability_and_mission
    {S : FourMarksSystem} (h : FourMarksBody S) :
    S.ecumenicalRenewalAct.evaluateObjective = .morallyGood ∧
    S.charityPersistenceAct.evaluateObjective = .morallyGood ∧
    S.sincereInvincibleSeekerAct.evaluateObjective = .morallyGood ∧
    S.evangelizingMissionAct.evaluateObjective = .morallyGood ∧
    S.schismRuptureAct.evaluateObjective = .morallyEvil ∧
    S.knowinglyRefusingChurchAct.evaluateObjective = .morallyEvil ∧
    S.inculpableBornSeparatedAct.evaluateObjective = .morallyEvil ∧
    S.inculpableBornSeparatedAct.evaluateSubjectiveCulpability = .nonImputable ∧
    S.salvationCaseKindOf S.knowingRefusalCase ≠
      S.salvationCaseKindOf S.inculpableSeekingCase ∧
    S.apostolicCooperation.grace.gratuitouslyGiven = true ∧
    S.apostolicCooperation.freedom.freeConsent = true := by
  have h817 := h.unityAndIntro.ecclesialRupturesRequireHumanSin
  have hSchObj : S.schismRuptureAct.object.isIntrinsicallyDisordered = true := by
    rw [h817.2.2.2.2]
    exact h817.2.2.1
  have hSchEv := intrinsic_evil_object_never_good S.schismRuptureAct
    h817.2.2.2.1 hSchObj
  have h846 := h.catholicityAndMission.extraEcclesiamPositiveAndKnowingRefusal
  have hRefObj : S.knowinglyRefusingChurchAct.object.isIntrinsicallyDisordered = true := by
    rw [h846.2.2.2.2.2.1]
    exact h846.2.2.2.1
  have hRefEv := intrinsic_evil_object_never_good S.knowinglyRefusingChurchAct
    h846.2.2.2.2.1 hRefObj
  have h818 := h.unityAndIntro.descendantsInculpableAndBaptizedBrothers
  have hSepObj : S.inculpableBornSeparatedAct.object.isIntrinsicallyDisordered = true := by
    rw [h818.2.2.2.1]
    exact h817.2.2.1
  have hSepIgn := invincible_ignorance_separates_objective_from_subjective
    S.inculpableBornSeparatedAct
    h818.2.2.1
    hSepObj
    h818.2.2.2.2.1
    h818.2.2.2.2.2.1
  have hSalCases : S.salvationCaseKindOf S.knowingRefusalCase ≠
      S.salvationCaseKindOf S.inculpableSeekingCase := by
    rw [h846.2.2.1, h.catholicityAndMission.inculpableIgnoranceAndGraceMovedSeeking.2.1]
    intro heq
    cases heq
  have hMer := authentic_merit_requires_grace_and_freedom S.apostolicCooperation
    h.catholicityAndMission.universalSalvationWillAndMissionUrgency.2.2
  exact ⟨h.unityAndIntro.ecumenicalConversionPrayerAndDialogueDuties.2.2.2,
    h.catholicityAndMission.fullIncorporationAndCharityPerseverance.2.2.2,
    h.catholicityAndMission.inculpableIgnoranceAndGraceMovedSeeking.2.2.2.2.2.2.2.2.1,
    h.catholicityAndMission.evangelizationDutyRemainsBinding.2.2,
    hSchEv,
    hRefEv,
    hSepIgn.1,
    hSepIgn.2,
    hSalCases,
    hMer.1,
    hMer.2⟩

/--
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=863 span=0..498 register=R3_DEONTIC
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Apostolicity, Petrine-episcopal continuity, and verified `R4_PASTORAL` structural
anchoring theorem (`CCC 857, 860, 862..864`): non-transmissible Resurrection
eyewitness foundation remains distinct from transmissible episcopal succession
and universal Christian apostolate, Petrine and collegial episcopal governance
hold together, and all `60` structural nodes and `9` `R4_PASTORAL` anchors are
verified directly from `FourMarksBody S`.
-/
theorem fourMarksBody_apostolicity_and_verified_pastoral_anchors
    {S : FourMarksSystem} (h : FourMarksBody S) :
    S.apostolicKindOf S.uniqueEyewitnessFoundation ≠
      S.apostolicKindOf S.transmissibleBishopOffice ∧
    S.apostolicKindOf S.transmissibleBishopOffice ≠
      S.apostolicKindOf S.universalLaityApostolate ∧
    S.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    S.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    S.clusterNodes.length = 60 ∧
    S.r4Anchors.length = 9 ∧
    S.clusterNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 5 ∧
    S.clusterNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 7 ∧
    S.clusterNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 9 ∧
    S.clusterNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 18 ∧
    S.clusterNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 9 ∧
    S.clusterNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 := by
  have h860 := h.apostolicity.nonTransmissibleWitnessVsPermanentMission
  have h863 := h.apostolicity.universalChristianApostolateVocation
  have hap1 : S.apostolicKindOf S.uniqueEyewitnessFoundation ≠
      S.apostolicKindOf S.transmissibleBishopOffice := by
    rw [h860.2.2.1, h860.2.2.2]; intro heq; cases heq
  have hap2 : S.apostolicKindOf S.transmissibleBishopOffice ≠
      S.apostolicKindOf S.universalLaityApostolate := by
    rw [h860.2.2.2, h863.2.2]; intro heq; cases heq
  rw [h.nodesMatchStructure, h.anchorsMatchStructure]
  exact ⟨hap1, hap2,
    h.unityAndIntro.subsistitInCatholicFullness.2.2.1,
    h.unityAndIntro.subsistitInCatholicFullness.2.2.2,
    fourMarksCluster_structure_and_inBrief_valid.1,
    r4_pastoral_anchors_four_marks_verified.1,
    fourMarksCluster_registers_and_secondary_verified.2.1,
    fourMarksCluster_registers_and_secondary_verified.2.2.1,
    fourMarksCluster_registers_and_secondary_verified.2.2.2.1,
    fourMarksCluster_registers_and_secondary_verified.2.2.2.2.2.1,
    fourMarksCluster_registers_and_secondary_verified.2.2.2.2.2.2.1,
    fourMarksCluster_registers_and_secondary_verified.2.2.2.2.2.2.2.1⟩

/-! ### *In Brief* `B27` (`CCC 866..870`) Propositions & Audited Entailments -/

/-- @provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY -/
def InBrief866 (S : FourMarksSystem) : Prop :=
  S.unityRootedInTrinityCrossAndSpiritSoul ∧
  S.allFourUnityBondsActive .apostolicFaithProfession ∧
  S.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
  S.unlosableUnityGiftMustIncreaseUntilEndOfTime ∧
  S.oneLordFaithBaptismBodySpiritHopeOvercomingDivisions

/-- @provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY -/
def InBrief867 (S : FourMarksSystem) : Prop :=
  S.churchHeldUnfailinglyHolyThroughBridegroomAndSpirit ∧
  S.christSinlessWhileChurchClaspsSinnersInPenance ∧
  S.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
  S.maryAlreadyAllHolyWhileFaithfulStrive ∧
  S.mostHolyGodAuthorAndSinlessOneMadeOfSinners

/-- @provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY -/
def InBrief868 (S : FourMarksSystem) : Prop :=
  S.fullnessOfFaithSacramentsAndApostolicMinistryPresent ∧
  S.fullnessOfMeansObtainedSolelyThroughCatholicChurch ∧
  S.sentToAllHumanityAcrossAllPlacesAndAges ∧
  S.universalSalvationWillAndTruthCompelMissionaryDuty ∧
  S.missionOriginatesInEternalTrinitarianLove

/-- @provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY -/
def InBrief869 (S : FourMarksSystem) : Prop :=
  S.threefoldApostolicFoundationDepositAndSuccession ∧
  S.communionWithRomePresidingInCharityNecessary ∧
  S.petrineAndEpiscopalOfficeEnduresByDivineInstitution ∧
  S.upheldInfalliblyInTruthByChristThroughPopeAndBishops

/-- @provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY -/
def InBrief870 (S : FourMarksSystem) : Prop :=
  S.fourMarksInseparableAndChristGivenThroughSpirit ∧
  S.soleChurchEntrustedToPeterSubsistsInCatholicChurch ∧
  S.genuineSanctifyingElementsOutsideVisibleConfines ∧
  S.ecclesial.hasFullnessOfMeans S.ecclesial.catholicChurch ∧
  S.ecclesial.hasRealSanctifyingElements S.ecclesial.separatedCommunity

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=820 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
Entailment of `InBrief866` (`B27`): Trinitarian/Christ/Spirit unity (`813`),
one professed faith (`815`), baptismal incorporation (`818`), and hope for
growing unity (`820`) hold directly; `hEph4OneBaptismHopeOvercomingDivisionsBridge`
isolates synthesizing `Eph 4:3-5`'s explicit sevenfold formula where the one
eschatological hope explicitly overcomes all divisions (`822` + `Eph 4:3-5`).
-/
theorem body_entails_inBrief_866 (S : FourMarksSystem)
    (hBody : FourMarksBody S)
    (hEph4OneBaptismHopeOvercomingDivisionsBridge :
      S.unityRootedInTrinityCrossAndSpiritSoul →
      S.allFourUnityBondsActive .apostolicFaithProfession →
      S.justifiedByFaithAndBaptismRecognizedAsBrothers →
      S.unlosableUnityGiftMustIncreaseUntilEndOfTime →
      S.ecumenicalHopeInChristPrayerFatherLoveSpiritPower →
      S.oneLordFaithBaptismBodySpiritHopeOvercomingDivisions) :
    InBrief866 S :=
  ⟨hBody.unityAndIntro.trinitarianChristologicalPneumatologicalUnity.1,
   hBody.unityAndIntro.charityAndVisibleSacramentalUnityBonds.1 .apostolicFaithProfession,
   hBody.unityAndIntro.descendantsInculpableAndBaptizedBrothers.2.1,
   hBody.unityAndIntro.unlosableUnityGiftAndHighPriestlyPrayer.1,
   hEph4OneBaptismHopeOvercomingDivisionsBridge
     hBody.unityAndIntro.trinitarianChristologicalPneumatologicalUnity.1
     (hBody.unityAndIntro.charityAndVisibleSacramentalUnityBonds.1 .apostolicFaithProfession)
     hBody.unityAndIntro.descendantsInculpableAndBaptizedBrothers.2.1
     hBody.unityAndIntro.unlosableUnityGiftAndHighPriestlyPrayer.1
     hBody.pastoralAnchoring.pastoralCrossRegisterThemes.1⟩

/--
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=827 span=0..1030 register=R1_ONTOLOGY
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=829 span=0..279 register=R1_ONTOLOGY
Entailment of `InBrief867` (`B27`): Christ's bridal sanctification (`823`),
sinless Head embracing penitent sinners (`827`), saintly renewal (`828`),
and Marian already-all-holy perfection (`829`) hold directly;
`hMostHolyAuthorAndSinlessOfSinnersBridge` isolates formulating God explicitly
as author together with the Ambrosian paradox of sinlessness within sinners.
-/
theorem body_entails_inBrief_867 (S : FourMarksSystem)
    (hBody : FourMarksBody S)
    (hMostHolyAuthorAndSinlessOfSinnersBridge :
      S.churchHeldUnfailinglyHolyThroughBridegroomAndSpirit →
      S.christSinlessWhileChurchClaspsSinnersInPenance →
      S.mostHolyGodAuthorAndSinlessOneMadeOfSinners) :
    InBrief867 S :=
  ⟨hBody.holiness.unfailingChristologicalBridalHoliness.1,
   hBody.holiness.sinlessHeadAndPenitentSinnersAmidWheatTares.1,
   hBody.pastoralAnchoring.pastoralCrossRegisterThemes.2.2.1,
   hBody.holiness.marianAllHolyPerfectionAndPilgrimStriving,
   hMostHolyAuthorAndSinlessOfSinnersBridge
     hBody.holiness.unfailingChristologicalBridalHoliness.1
     hBody.holiness.sinlessHeadAndPenitentSinnersAmidWheatTares.1⟩

/--
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=830 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=831 span=0..750 register=R1_ONTOLOGY
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
Direct zero-bridge entailment of `InBrief868` (`B27`): complete faith and
sacramental fullness (`830, 816`), sending to all peoples across all ages
(`831`), universal Gospel proclamation (`851`), and intrinsic missionary
nature (`850`) follow immediately from the Body laws.
-/
theorem body_entails_inBrief_868 (S : FourMarksSystem)
    (hBody : FourMarksBody S) :
    InBrief868 S :=
  ⟨hBody.catholicityAndMission.catholicityChristologicalPlenitude.2.1,
   hBody.unityAndIntro.subsistitInCatholicFullness.2.1,
   hBody.catholicityAndMission.catholicityUniversalSending.2,
   hBody.catholicityAndMission.universalSalvationWillAndMissionUrgency.1,
   hBody.catholicityAndMission.trinitarianOriginAndGoalOfMission.1⟩

/--
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=834 span=0..541 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
Entailment of `InBrief869` (`B27`): apostolic foundation (`857`), Petrine
indefectibility against the gates of hell (`834`), and uninterrupted episcopal
and Petrine governance (`862`) hold directly; `hInfallibilityInTruthBridge`
isolates the doctrinal infallibility claim (`CCC 889..891`) extending beyond
the preservation-of-deposit teaching inside `811..865`.
-/
theorem body_entails_inBrief_869 (S : FourMarksSystem)
    (hBody : FourMarksBody S)
    (hInfallibilityInTruthBridge :
      S.threefoldApostolicFoundationDepositAndSuccession →
      S.communionWithRomePresidingInCharityNecessary →
      S.petrineAndEpiscopalOfficeEnduresByDivineInstitution →
      S.upheldInfalliblyInTruthByChristThroughPopeAndBishops) :
    InBrief869 S :=
  ⟨hBody.apostolicity.threefoldApostolicStructure.1,
   hBody.catholicityAndMission.romanSeeCommunionAndIndefectibility.1,
   hBody.apostolicity.enduringPetrineAndEpiscopalShepherding.1,
   hInfallibilityInTruthBridge
     hBody.apostolicity.threefoldApostolicStructure.1
     hBody.catholicityAndMission.romanSeeCommunionAndIndefectibility.1
     hBody.apostolicity.enduringPetrineAndEpiscopalShepherding.1⟩

/--
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief870` (`B27`) uniting `811` (sole
Church professed in the Creed), `816` (*subsistit in* the Catholic Church
under Peter's successor and bishops), and `819` (genuine elements of
sanctification and truth beyond visible confines), verified jointly with
`EcclesialCommunion` anti-collapse.
-/
theorem body_entails_inBrief_870 (S : FourMarksSystem)
    (hBody : FourMarksBody S) :
    InBrief870 S := by
  have hecc := subsistitIn_preserves_fullness_and_outside_elements S.ecclesial
  exact ⟨hBody.unityAndIntro.fourMarksOriginAndCall.1,
    hBody.unityAndIntro.subsistitInCatholicFullness.1,
    hBody.unityAndIntro.outsideElementsDerivingFromFullness.1,
    hecc.1,
    hecc.2.1⟩

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private inductive FmMarkCarrier where
  | one
  | holy
  | catholic
  | apostolic
  deriving DecidableEq, Repr, BEq

private inductive FmTierCarrier where
  | catholicFull
  | baptizedImperfect
  | jewishCovenant
  | islamicAbrahamic
  | otherReligions
  deriving DecidableEq, Repr, BEq

private inductive FmSeeCarrier where
  | rome
  | localDiocese
  deriving DecidableEq, Repr, BEq

private inductive FmApostolicCarrier where
  | eyewitnessStone
  | bishopSuccessor
  | laityApostle
  deriving DecidableEq, Repr, BEq

private inductive FmSalvationCaseCarrier where
  | knowingRefusal
  | inculpableSeeker
  deriving DecidableEq, Repr, BEq

private def fmCreatorDomain : CreatorDomain :=
  { label := "MostHolyTriuneAuthor", isInfinite := true, isSimple := true, isEternal := true }

private def fmCreatureDomain : CreatureDomain :=
  { label := "PilgrimEcclesialMember", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def fmTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => ⟨Classical.em (h1 = h2), id⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ op => op = ()
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def fmAnalogical : AnalogicalPredicationSystem where
  Entity := DomainSubject
  isCreator := fun x => ∃ c, x = .divine c
  isCreature := fun x => ∃ cr, x = .creature cr
  analogicallyGood := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature cr => cr.isFinite = true
  finiteSpatiotemporal := fun x =>
    match x with
    | .divine _ => False
    | .creature cr => cr.isFinite = true
  creatorCreatureDisjoint := fun x h => by
    rcases h with ⟨⟨c, hc⟩, ⟨cr, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun x hx hfin => by
    rcases hx with ⟨c, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun x hx hgood => by
    rcases hx with ⟨cr, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun g c hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

private def fmCompositeHuman : CompositeHumanNature :=
  { creatureProfile := fmCreatureDomain
    hasMaterialBody := true
    hasSpiritualSoul := true
    soulIsFormOfBody := true
    formsSingleHumanNature := true
    soulOrigin := .immediateCreationByGod
    soulIsImmortal := true
    bodyReunitedAtResurrection := true
    spiritOrderedToSupernaturalEnd := true
    noDualityInSoul := true
    bodyIsGood := true }

private def fmHypostatic : HypostaticUnion where
  trinity := fmTrinity
  divineSpec :=
    { creator := fmCreatorDomain
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := fmCompositeHuman
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := by intro h; cases h
  completeDualNatures := fun n => by
    cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

private def fmEcclesial : EcclesialCommunion where
  Community := Bool
  catholicChurch := true
  separatedCommunity := false
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = true
  hasRealSanctifyingElements := fun _ => True
  inVisiblePetrineCommunion := fun c => c = true
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ _ => trivial
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := trivial
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def fmEschatological : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def fmGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def fmFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def fmConscienceGood : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def fmConscienceInvincible : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := true
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def fmGoodAct (objLabel endLabel : String) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := fmConscienceGood
    object :=
      { objectLabel := objLabel
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := endLabel
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true } }
    circumstances := [] }

private def fmDisorderedAct (obj : MoralObject) (c : ConscienceJudgment)
    (endLabel : String) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := c.followsJudgmentInGoodFaith
    conscience := c
    object := obj
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := endLabel
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def fmChurchIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "ecclesialSacrament"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def fmRecipient : RecipientDisposition :=
  { isLivingHuman := true
    eligibleRecipient := true
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true }

private def fmSchismObj : MoralObject :=
  { objectLabel := "ruptureCommunion"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def fmRefusalObj : MoralObject :=
  { objectLabel := "knowingRefusalOfChurch"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def fmWitnessSystem : FourMarksSystem where
  trinity := fmTrinity
  analogical := fmAnalogical
  creatorProfile := fmCreatorDomain
  creatureProfile := fmCreatureDomain
  divineHolinessSource := .divine fmCreatorDomain
  pilgrimMemberSubject := .creature fmCreatureDomain
  hypostatic := fmHypostatic
  ecclesial := fmEcclesial
  eschatological := fmEschatological
  humanConscience := fmConscienceInvincible
  invincibleIgnoranceGrace := fmGrace
  ecclesialLife :=
    { grace := fmGrace
      faith := true
      hope := true
      charity := true
      adoptedFilialStatus := true }
  missionFreedom := fmFreedom
  apostolicCooperation :=
    { grace := fmGrace
      freedom := fmFreedom
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  baptismBondConfig :=
    { sacrament := .baptism
      matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
      form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := fmChurchIntention
      recipient := fmRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  eucharistCommunionConfig :=
    { sacrament := .eucharist
      matter := { kind := .eucharist, isProperMatter := true, physicalSign := "breadWine" }
      form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := fmChurchIntention
      recipient := fmRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  holyOrdersSuccessionConfig :=
    { sacrament := .holyOrders
      matter := { kind := .holyOrders, isProperMatter := true, physicalSign := "impositionHands" }
      form := { kind := .holyOrders, isProperForm := true, trinitarianInvocation := false }
      minister := { role := .bishop, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := fmChurchIntention
      recipient := fmRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  sacramentalChurchIntention := fmChurchIntention
  extraordinarySalvationWitness :=
    { mode := .implicitDesire
      isSacrament := false
      confersFruitsOfBaptism := true
      imprintsCharacter := false
      divineFreedomNotBound := true }
  schismHeresyRuptureObject := fmSchismObj
  schismRuptureAct := fmDisorderedAct fmSchismObj
    { attunedToObjectiveOrder := false, invincibleIgnorance := false,
      culpableNegligence := true, followsJudgmentInGoodFaith := false }
    "separateFactionalism"
  inculpableBornSeparatedAct := fmDisorderedAct fmSchismObj fmConscienceInvincible "inheritedPractice"
  ecumenicalRenewalAct := fmGoodAct "ecumenicalPrayerAndRenewal" "restoreVisibleUnity"
  charityPersistenceAct := fmGoodAct "persevereInEcclesialCharity" "remainInHeart"
  knowinglyRefusingChurchObject := fmRefusalObj
  knowinglyRefusingChurchAct := fmDisorderedAct fmRefusalObj
    { attunedToObjectiveOrder := false, invincibleIgnorance := false,
      culpableNegligence := true, followsJudgmentInGoodFaith := false }
    "rejectKnownNecessity"
  sincereInvincibleSeekerAct := fmGoodAct "seekGodInSincereConscience" "obeyGracePrompting"
  evangelizingMissionAct := fmGoodAct "proclaimGospelToNations" "shareTriuneCommunion"
  clusterNodes := fourMarksNodes
  r4Anchors := r4FourMarksAnchors
  MarkCarrier := FmMarkCarrier
  oneCarrier := .one
  holyCarrier := .holy
  catholicCarrier := .catholic
  apostolicCarrier := .apostolic
  marksDistinct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  CommunionTierCarrier := FmTierCarrier
  catholicFullTier := .catholicFull
  baptizedImperfectTier := .baptizedImperfect
  jewishCovenantTier := .jewishCovenant
  islamicAbrahamicTier := .islamicAbrahamic
  otherReligionsTier := .otherReligions
  tiersPairwiseDistinct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  tierKindOf := fun
    | .catholicFull => .catholicFullIncorporation
    | .baptizedImperfect => .baptizedImperfectCommunion
    | .jewishCovenant => .jewishIrrevocableCovenant
    | .islamicAbrahamic => .islamicAbrahamicAdoration
    | .otherReligions => .otherReligionsSeekingUnknownGod
  ParticularChurchCarrier := FmSeeCarrier
  romanSee := .rome
  dioceseSee := .localDiocese
  seesDistinct := by intro h; cases h
  ApostolicAspectCarrier := FmApostolicCarrier
  uniqueEyewitnessFoundation := .eyewitnessStone
  transmissibleBishopOffice := .bishopSuccessor
  universalLaityApostolate := .laityApostle
  apostolicAspectsDistinct := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  apostolicKindOf := fun
    | .eyewitnessStone => .nonTransmissibleWitnessFoundation
    | .bishopSuccessor => .transmissiblePastoralSuccession
    | .laityApostle => .universalBaptismalApostolate
  SalvationCaseCarrier := FmSalvationCaseCarrier
  knowingRefusalCase := .knowingRefusal
  inculpableSeekingCase := .inculpableSeeker
  salvationCasesDistinct := by intro h; cases h
  salvationCaseKindOf := fun
    | .knowingRefusal => .explicitRefusalWhileKnowing
    | .inculpableSeeker => .inculpableIgnoranceSincereSeeking
  fourMarksInseparableAndChristGivenThroughSpirit := FmMarkCarrier.one ≠ .apostolic
  fourMarksCalledToRealization := FmMarkCarrier.holy ≠ .catholic
  recognizedByFaithYetHistoricallyIrrefutableWitness := FmMarkCarrier.catholic ≠ .apostolic
  unityRootedInTrinityCrossAndSpiritSoul := CanonicalDivineHypostasis.father ≠ .son
  unityEmbracesDiversePeoplesGiftsAndParticularTraditions := FmSeeCarrier.rome ≠ .localDiocese
  sinConstantlyThreatensGiftOfUnity := UnityRuptureSpecies.schismCommunionBreach ≠ .heresyDoctrinalRefusal
  allFourUnityBondsActive := fun b =>
    b = .charitySupremeBond ∨ b = .apostolicFaithProfession ∨
    b = .commonSacramentalWorship ∨ b = .apostolicSuccessionOrders
  soleChurchEntrustedToPeterSubsistsInCatholicChurch := FmTierCarrier.catholicFull ≠ .baptizedImperfect
  fullnessOfMeansObtainedSolelyThroughCatholicChurch := FmTierCarrier.catholicFull ≠ .otherReligions
  historicalRiftsInvolveHumanSinAndOftenMutualBlame := ObjectiveMorality.morallyEvil ≠ .morallyGood
  ruptureSpeciesDistinguished := fun r =>
    r = .heresyDoctrinalRefusal ∨ r = .apostasyTotalRepudiation ∨ r = .schismCommunionBreach
  descendantsNotChargedWithSeparationSin := SubjectiveCulpability.nonImputable ≠ .fullCulpability
  justifiedByFaithAndBaptismRecognizedAsBrothers := SacramentKind.baptism ≠ .holyOrders
  genuineSanctifyingElementsOutsideVisibleConfines := FmTierCarrier.baptizedImperfect ≠ .otherReligions
  outsideElementsDerivePowerFromCatholicFullness := FmTierCarrier.catholicFull ≠ .baptizedImperfect
  unlosableUnityGiftMustIncreaseUntilEndOfTime := JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia
  christHighPriestlyPrayerUrgesUnityRecovery := CanonicalDivineHypostasis.son ≠ .father
  sevenEcumenicalRequirementsActive := ObjectiveMorality.morallyGood ≠ .morallyEvil
  spiritualEcumenismConversionAndCommonPrayerSoul := ObjectiveMorality.morallyGood ≠ .nonDeliberate
  churchHeldUnfailinglyHolyThroughBridegroomAndSpirit := EcclesialSanctityMode.unfailingChristologicalSource ≠ .pilgrimImperfectPenitent
  sanctifiedAndSanctifyingWithDepositedMeans := SacramentKind.baptism ≠ .eucharist
  terrestrialSanctityRealYetImperfectUniversalCall := EcclesialSanctityMode.pilgrimImperfectPenitent ≠ .immaculateMarianPerfection
  sanctityModesDistinguished := fun m =>
    m = .unfailingChristologicalSource ∨ m = .pilgrimImperfectPenitent ∨ m = .immaculateMarianPerfection
  christSinlessWhileChurchClaspsSinnersInPenance := EcclesialSanctityMode.unfailingChristologicalSource ≠ .immaculateMarianPerfection
  wheatAndTaresMixedInMembersUntilEndOfTime := JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia
  maryAlreadyAllHolyWhileFaithfulStrive := EcclesialSanctityMode.immaculateMarianPerfection ≠ .pilgrimImperfectPenitent
  catholicityAspectsActive := fun a =>
    a = .ontologicalChristologicalFullness ∨ a = .universalMissionarySending
  fullnessOfFaithSacramentsAndApostolicMinistryPresent := CatholicityAspect.ontologicalChristologicalFullness ≠ .universalMissionarySending
  sentToAllHumanityAcrossAllPlacesAndAges := CatholicityAspect.universalMissionarySending ≠ .ontologicalChristologicalFullness
  presentInLegitimateLocalEucharisticAssemblies := SacramentKind.eucharist ≠ .baptism
  particularChurchInCommunionWithApostolicBishop := FmSeeCarrier.localDiocese ≠ .rome
  communionWithRomePresidingInCharityNecessary := FmSeeCarrier.rome ≠ .localDiocese
  universalChurchNotSumOrFederationOfParticulars := FmSeeCarrier.rome ≠ .localDiocese
  richDiversityOfRitesDisciplinesResplendent := FmSeeCarrier.localDiocese ≠ .rome
  allHumanityDifferentlyOrderedToCatholicUnity := FmTierCarrier.catholicFull ≠ .otherReligions
  fullIncorporationRequiresSpiritBondsAndCharityPerseverance := ObjectiveMorality.morallyGood ≠ .morallyEvil
  inBodyNotInHeartFailsSalvation := ObjectiveMorality.morallyGood ≠ .nonDeliberate
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity := FmTierCarrier.baptizedImperfect ≠ .catholicFull
  uniqueLinkWithJewishPeopleIrrevocableCovenant := FmTierCarrier.jewishCovenant ≠ .otherReligions
  jewishResponseToOldCovenantDistinctFromOtherReligions := FmTierCarrier.jewishCovenant ≠ .islamicAbrahamic
  sharedMessianicHorizonWithChristologicalDrama := FmTierCarrier.jewishCovenant ≠ .catholicFull
  islamicAbrahamicMonotheismAndLastDayAdoration := FmTierCarrier.islamicAbrahamic ≠ .otherReligions
  commonHumanOriginAndDestinyUnderProvidence := FmTierCarrier.otherReligions ≠ .catholicFull
  goodnessAndTruthInReligionsAsGospelPreparation := FmTierCarrier.otherReligions ≠ .jewishCovenant
  humanReligiousErrorsDisfigureImagoAndRiskDespair := ObjectiveMorality.morallyEvil ≠ .morallyGood
  churchWorldReconciledPrefiguredByNoahArk := TypologicalFigureKind.floodArk ≠ .creationWaters
  salvationThroughChristHeadAndChurchBodyViaBaptism := SacramentKind.baptism ≠ .confirmation
  knowingRefusalPrecludesSalvation := FmSalvationCaseCarrier.knowingRefusal ≠ .inculpableSeeker
  inculpableIgnoranceAndGraceMovedConscienceMaySave := FmSalvationCaseCarrier.inculpableSeeker ≠ .knowingRefusal
  divineExtraordinaryGuidanceKeepsEvangelizationBinding := SalvationNecessityCase.evangelizationObligationStillBinding ≠ .explicitRefusalWhileKnowing
  greatCommissionUniversalSacramentAndTrinitarianBaptism := CanonicalDivineHypostasis.father ≠ .holySpirit
  missionOriginatesInEternalTrinitarianLove := CanonicalDivineHypostasis.father ≠ .son
  missionAimShareCommunionOfFatherSonSpirit := CanonicalDivineHypostasis.son ≠ .holySpirit
  universalSalvationWillAndTruthCompelMissionaryDuty := ObjectiveMorality.morallyGood ≠ .morallyEvil
  threefoldApostolicFoundationDepositAndSuccession := FmApostolicCarrier.eyewitnessStone ≠ .bishopSuccessor
  fatherSendsSonWhoSendsApostoloiToContinueMission := CanonicalDivineHypostasis.father ≠ .son
  apostlesShareFilialDependenceAndMysteryStewardship := FmApostolicCarrier.eyewitnessStone ≠ .laityApostle
  uniqueEyewitnessFoundationCannotBeTransmitted := ApostolicOfficeDimension.nonTransmissibleWitnessFoundation ≠ .transmissiblePastoralSuccession
  ongoingPastoralMissionAppointedWithProvenSuccessors := ApostolicOfficeDimension.transmissiblePastoralSuccession ≠ .nonTransmissibleWitnessFoundation
  petrineAndEpiscopalOfficeEnduresByDivineInstitution := FmSeeCarrier.rome ≠ .localDiocese
  hearingOrDespisingBishopsReachesChristAndFather := FmApostolicCarrier.bishopSuccessor ≠ .laityApostle
  wholeChurchApostolicViaOriginCommunionAndUniversalSending := FmApostolicCarrier.laityApostle ≠ .eyewitnessStone
  everyChristianVocationEntailsBodyApostolate := ApostolicOfficeDimension.universalBaptismalApostolate ≠ .nonTransmissibleWitnessFoundation
  ultimateIdentityOfFourMarksInEschatologicalKingdom := FinalEschatologicalState.eternalBeatitudeHeaven ≠ .eternalDamnationHell
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower := CanonicalDivineHypostasis.son ≠ .holySpirit
  charityHeartAndMotiveForceOfAllVocations := ObjectiveMorality.morallyGood ≠ .morallyEvil
  canonizedSaintsSourceOfRenewalAndApostolicMeasure := EcclesialSanctityMode.unfailingChristologicalSource ≠ .pilgrimImperfectPenitent
  spiritProtagonistLeadsAlongChristKenoticMartyrWay := CanonicalDivineHypostasis.holySpirit ≠ .father
  crossAndPenanceOvercomeHumanFrailtyDiscrepancy := EcclesialSanctityMode.pilgrimImperfectPenitent ≠ .immaculateMarianPerfection
  patientInculturationLeavenAmidstDefeats := CatholicityAspect.universalMissionarySending ≠ .ontologicalChristologicalFullness
  missionaryEffortStimulatesEcumenism := FmTierCarrier.catholicFull ≠ .baptizedImperfect
  respectfulDialogueAppreciatingSeedsAndPurifyingError := FmTierCarrier.otherReligions ≠ .catholicFull
  christSourceAndEucharisticCharitySoulOfApostolate := SacramentKind.eucharist ≠ .holyOrders
  oneLordFaithBaptismBodySpiritHopeOvercomingDivisions := FmMarkCarrier.one ≠ .catholic
  mostHolyGodAuthorAndSinlessOneMadeOfSinners := FmMarkCarrier.holy ≠ .apostolic
  upheldInfalliblyInTruthByChristThroughPopeAndBishops := FmMarkCarrier.apostolic ≠ .one

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
Constructive non-triviality witness (`|MarkCarrier| > 1`, `|CommunionTierCarrier| > 1`,
`|ParticularChurchCarrier| > 1`, `|ApostolicAspectCarrier| > 1`,
`|SalvationCaseCarrier| > 1`, `|DivineHypostasis| = 3`, `|Community| > 1`)
establishing joint satisfiability of `FourMarksBody` without domain collapse.
-/
theorem fourMarksBody_consistent_nontrivial :
    ∃ S : FourMarksSystem,
      FourMarksBody S ∧
      S.oneCarrier ≠ S.holyCarrier ∧
      S.catholicFullTier ≠ S.baptizedImperfectTier ∧
      S.jewishCovenantTier ≠ S.islamicAbrahamicTier ∧
      S.romanSee ≠ S.dioceseSee ∧
      S.uniqueEyewitnessFoundation ≠ S.transmissibleBishopOffice ∧
      S.knowingRefusalCase ≠ S.inculpableSeekingCase ∧
      S.trinity.father ≠ S.trinity.son ∧
      S.ecclesial.catholicChurch ≠ S.ecclesial.separatedCommunity := by
  have htr := canonicalHypostasis_distinct
  have hmk1 : FmMarkCarrier.one ≠ .apostolic := by intro h; cases h
  have hmk2 : FmMarkCarrier.holy ≠ .catholic := by intro h; cases h
  have hmk3 : FmMarkCarrier.catholic ≠ .apostolic := by intro h; cases h
  have hsee : FmSeeCarrier.rome ≠ .localDiocese := by intro h; cases h
  have hrup : UnityRuptureSpecies.schismCommunionBreach ≠ .heresyDoctrinalRefusal := by intro h; cases h
  have hsac1 : SacramentKind.baptism ≠ .holyOrders := by intro h; cases h
  have hsac2 : SacramentKind.baptism ≠ .eucharist := by intro h; cases h
  have hsac3 : SacramentKind.baptism ≠ .confirmation := by intro h; cases h
  have hsac4 : SacramentKind.eucharist ≠ .holyOrders := by intro h; cases h
  have hmor1 : ObjectiveMorality.morallyEvil ≠ .morallyGood := by intro h; cases h
  have hmor2 : ObjectiveMorality.morallyGood ≠ .nonDeliberate := by intro h; cases h
  have hculp : SubjectiveCulpability.nonImputable ≠ .fullCulpability := by intro h; cases h
  have hjud : JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia := by intro h; cases h
  have hfin : FinalEschatologicalState.eternalBeatitudeHeaven ≠ .eternalDamnationHell := by intro h; cases h
  have htier1 : FmTierCarrier.catholicFull ≠ .baptizedImperfect := by intro h; cases h
  have htier2 : FmTierCarrier.catholicFull ≠ .otherReligions := by intro h; cases h
  have htier3 : FmTierCarrier.baptizedImperfect ≠ .otherReligions := by intro h; cases h
  have htier4 : FmTierCarrier.jewishCovenant ≠ .otherReligions := by intro h; cases h
  have htier5 : FmTierCarrier.jewishCovenant ≠ .islamicAbrahamic := by intro h; cases h
  have htier6 : FmTierCarrier.jewishCovenant ≠ .catholicFull := by intro h; cases h
  have htier7 : FmTierCarrier.islamicAbrahamic ≠ .otherReligions := by intro h; cases h
  have hsan1 : EcclesialSanctityMode.unfailingChristologicalSource ≠ .pilgrimImperfectPenitent := by
    intro h; cases h
  have hsan2 : EcclesialSanctityMode.pilgrimImperfectPenitent ≠ .immaculateMarianPerfection := by
    intro h; cases h
  have hsan3 : EcclesialSanctityMode.unfailingChristologicalSource ≠ .immaculateMarianPerfection := by
    intro h; cases h
  have hcat : CatholicityAspect.ontologicalChristologicalFullness ≠ .universalMissionarySending := by
    intro h; cases h
  have htyp : TypologicalFigureKind.floodArk ≠ .creationWaters := by intro h; cases h
  have hsalc : FmSalvationCaseCarrier.knowingRefusal ≠ .inculpableSeeker := by intro h; cases h
  have hsaln : SalvationNecessityCase.evangelizationObligationStillBinding ≠ .explicitRefusalWhileKnowing := by
    intro h; cases h
  have hapc1 : FmApostolicCarrier.eyewitnessStone ≠ .bishopSuccessor := by intro h; cases h
  have hapc2 : FmApostolicCarrier.eyewitnessStone ≠ .laityApostle := by intro h; cases h
  have hapc3 : FmApostolicCarrier.bishopSuccessor ≠ .laityApostle := by intro h; cases h
  have hapd1 : ApostolicOfficeDimension.nonTransmissibleWitnessFoundation ≠ .transmissiblePastoralSuccession := by
    intro h; cases h
  have hapd2 : ApostolicOfficeDimension.universalBaptismalApostolate ≠ .nonTransmissibleWitnessFoundation := by
    intro h; cases h
  have hbody : FourMarksBody fmWitnessSystem :=
    { nodesMatchStructure := rfl
      anchorsMatchStructure := rfl
      unityAndIntro :=
        { fourMarksOriginAndCall := ⟨hmk1, hmk2, rfl, rfl⟩
          faithRecognitionAndCredibilitySign := hmk3
          trinitarianChristologicalPneumatologicalUnity := ⟨htr.1, rfl, rfl, rfl, rfl, rfl⟩
          diversityWithinUnityAndSinThreat := ⟨hsee, hrup⟩
          charityAndVisibleSacramentalUnityBonds :=
            ⟨fun b => by
               cases b
               · exact Or.inl rfl
               · exact Or.inr (Or.inl rfl)
               · exact Or.inr (Or.inr (Or.inl rfl))
               · exact Or.inr (Or.inr (Or.inr rfl)),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          subsistitInCatholicFullness := ⟨htier1, htier2, rfl, rfl⟩
          ecclesialRupturesRequireHumanSin :=
            ⟨hmor1,
             fun r => by
               cases r
               · exact Or.inl rfl
               · exact Or.inr (Or.inl rfl)
               · exact Or.inr (Or.inr rfl),
             rfl, rfl, rfl⟩
          descendantsInculpableAndBaptizedBrothers :=
            ⟨hculp, hsac1, rfl, rfl, rfl, rfl, rfl⟩
          outsideElementsDerivingFromFullness := ⟨htier3, htier1, rfl⟩
          unlosableUnityGiftAndHighPriestlyPrayer := ⟨hjud, htr.1.symm⟩
          ecumenicalConversionPrayerAndDialogueDuties := ⟨hmor1.symm, hmor2, rfl, rfl⟩ }
      holiness :=
        { unfailingChristologicalBridalHoliness :=
            ⟨hsan1, ⟨fmCreatorDomain, rfl⟩, ⟨fmCreatureDomain, rfl⟩, rfl⟩
          sanctifiedAndSanctifyingMeans := ⟨hsac2, rfl, rfl⟩
          imperfectTerrestrialHolinessAndUniversalCall :=
            ⟨hsan2,
             fun m => by
               cases m
               · exact Or.inl rfl
               · exact Or.inr (Or.inl rfl)
               · exact Or.inr (Or.inr rfl)⟩
          sinlessHeadAndPenitentSinnersAmidWheatTares := ⟨hsan3, hjud, rfl, rfl, rfl⟩
          marianAllHolyPerfectionAndPilgrimStriving := hsan2.symm }
      catholicityAndMission :=
        { catholicityChristologicalPlenitude := ⟨Or.inl rfl, hcat, rfl⟩
          catholicityUniversalSending := ⟨Or.inr rfl, hcat.symm⟩
          localEucharisticAssemblyPresence := ⟨hsac2.symm, rfl, rfl⟩
          particularDiocesanBishopCommunion := ⟨hsee.symm, rfl, rfl⟩
          romanSeeCommunionAndIndefectibility := ⟨hsee, rfl⟩
          universalPrecedenceOverFederation := ⟨hsee, hsee.symm, rfl⟩
          universalCallAndDifferentiatedOrdering := ⟨htier2, rfl, rfl, rfl, rfl, rfl⟩
          fullIncorporationAndCharityPerseverance := ⟨hmor1.symm, hmor2, rfl, rfl⟩
          imperfectBaptizedAndOrthodoxProximity := htier1.symm
          jewishIrrevocableCovenantBond := ⟨htier4, htier5⟩
          sharedMessianicExpectationAndChristologicalDrama := htier6
          islamicAbrahamicMonotheism := htier7
          nonChristianCommonOriginAndDestiny := htier2.symm
          otherReligionsSeedsAsGospelPreparation := htier4.symm
          religiousLimitsErrorAndCreatureIdolatry := hmor1
          reconciledWorldAndArkPrefiguration := htyp
          extraEcclesiamPositiveAndKnowingRefusal :=
            ⟨hsac3, hsalc, rfl, rfl, rfl, rfl, rfl⟩
          inculpableIgnoranceAndGraceMovedSeeking :=
            ⟨hsalc.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          evangelizationDutyRemainsBinding := ⟨hsaln, rfl, rfl⟩
          missionaryMandateAndTrinitarianBaptism := ⟨htr.2.2, rfl⟩
          trinitarianOriginAndGoalOfMission := ⟨htr.1, htr.2.1⟩
          universalSalvationWillAndMissionUrgency := ⟨hmor1.symm, rfl, rfl⟩ }
      apostolicity :=
        { threefoldApostolicStructure := ⟨hapc1, rfl⟩
          emissaryMissionOfSonAndTwelve := htr.1
          filialDependenceAndMysteryStewardship := hapc2
          nonTransmissibleWitnessVsPermanentMission := ⟨hapd1, hapd1.symm, rfl, rfl⟩
          testamentarySuccessionOfProvenMinisters := ⟨rfl, rfl, rfl⟩
          enduringPetrineAndEpiscopalShepherding := ⟨hsee, hapc3⟩
          universalChristianApostolateVocation := ⟨hapc2.symm, hapd2, rfl⟩
          eschatologicalIdentityOfFourMarks := ⟨hfin, rfl⟩ }
      pastoralAnchoring :=
        { allNineAnchorsVerified := ⟨rfl, rfl, by decide, rfl⟩
          pastoralCrossRegisterThemes :=
            ⟨htr.2.1, hmor1.symm, hsan1, htr.2.2.symm, hsan2, hcat.symm, htier1, htier2.symm, hsac4⟩ } }
  refine ⟨fmWitnessSystem, hbody, ?_, ?_, ?_, hsee, hapc1, hsalc, htr.1, ?_⟩
  · intro hEq; cases hEq
  · intro hEq; cases hEq
  · intro hEq; cases hEq
  · intro hEq; cases hEq

end FormalCCC.BlindB.Pillar1.FourMarksOfChurch
