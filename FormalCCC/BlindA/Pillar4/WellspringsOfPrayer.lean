import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Pillar4

/-!
Track-A (`BlindA`) formalization of Pillar 4, Cluster `P4_04_WellspringsOfPrayer`
(`CCC 2650..2662`, `13` paragraphs: `R1=1` [`2655`], `R4=12` [`2650..2654, 2656..2662`],
including *In Brief* block `B74:2661..2662`).

Covers:
1. Ontological grounding of sacramental liturgy as a wellspring of Christian prayer:
   Christ and the Holy Spirit proclaim, make present, and communicate the mystery of
   salvation, which continues in the praying heart ("altar"), assimilating liturgy
   during and after celebration, and remaining ecclesial Trinitarian communion even
   in hidden prayer (`CCC 2655`).
2. Non-vacuous `PastoralAnchor` and `LiturgicalPrayerAnchor` anchors paired with a
   typed `WellspringCategory` classifier for all `12` `R4_PASTORAL` paragraphs
   (`CCC 2650..2654, 2656..2662`), including the `2` *In Brief* nodes of `B74`.

Strict epistemic silo: imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All docstrings and comments are original formal paraphrases.
-/

namespace FormalCCC.BlindA.Pillar4.WellspringsOfPrayer

open FormalCCC.Kernel
open FormalCCC.Structure

/-!
### 1. Liturgical-Trinitarian Wellspring of Prayer (`CCC 2655`)
@provenance ccc_id=2655 span=0..463 register=R1_ONTOLOGY
-/

/-- The threefold sacramental operation uniting Christ and the Spirit in liturgy (`CCC 2655`). -/
inductive LiturgicalMissionOperation where
  | proclaims
  | makesPresent
  | communicates
  deriving DecidableEq, Repr, BEq

/-- The three liturgical operations are pairwise distinct (`CCC 2655`). -/
theorem liturgicalMissionOperation_distinct :
    LiturgicalMissionOperation.proclaims ≠ .makesPresent ∧
    LiturgicalMissionOperation.makesPresent ≠ .communicates ∧
    LiturgicalMissionOperation.proclaims ≠ .communicates := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Structural node reference for `CCC 2655` in `FormalCCC.Structure.p4Chunk01`. -/
def node2655 : ParagraphNode := p4Chunk01[47]'(by decide)

theorem node2655_valid_and_r1 :
    nodeValid node2655 = true ∧
    node2655.cccId = 2655 ∧
    node2655.primaryRegister = .R1_ONTOLOGY ∧
    node2655.secondaryRegisters.contains .R4_PASTORAL = true ∧
    node2655.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true := by
  refine ⟨List.all_eq_true.mp p4Chunk01_valid _ (List.getElem_mem (by decide)), ?_, ?_, ?_, ?_⟩ <;> decide

/--
Ontological model of `CCC 2655`: the joint mission of Christ and the Spirit in the
Church's sacramental liturgy continues inside the praying heart (likened to an altar),
internalizing liturgy during and after celebration, so that even secret prayer remains
ecclesial prayer and communion with the Trinity.
-/
structure LiturgicalWellspring where
  mediation : PrayerMediation
  taxonomy : PrayerTaxonomy
  sourceNode : ParagraphNode
  validSourceNode : nodeValid sourceNode = true
  jointMissionChristAndSpirit : Bool
  performsOperation : LiturgicalMissionOperation → Bool
  continuesInPrayingHeart : Bool
  heartLikenedToAltar : Bool
  internalizesDuringCelebration : Bool
  assimilatesAfterCelebration : Bool
  secretPrayerRemainsEcclesial : Bool
  communionWithHolyTrinity : Bool

/-- Canonical check for `LiturgicalWellspring`. -/
def LiturgicalWellspring.isCanonical (lw : LiturgicalWellspring) : Bool :=
  lw.mediation.isCanonical &&
  lw.taxonomy.isCanonical &&
  lw.jointMissionChristAndSpirit &&
  lw.performsOperation .proclaims &&
  lw.performsOperation .makesPresent &&
  lw.performsOperation .communicates &&
  lw.continuesInPrayingHeart &&
  lw.heartLikenedToAltar &&
  lw.internalizesDuringCelebration &&
  lw.assimilatesAfterCelebration &&
  lw.secretPrayerRemainsEcclesial &&
  lw.communionWithHolyTrinity

/-- Canonical liturgical wellspring exercises all three sacramental mission operations (`CCC 2655`). -/
theorem wellspring_performs_all_operations {lw : LiturgicalWellspring}
    (h : lw.isCanonical = true) (op : LiturgicalMissionOperation) :
    lw.performsOperation op = true := by
  simp only [LiturgicalWellspring.isCanonical, Bool.and_eq_true] at h
  cases op
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2

/-- Canonical prayer assimilates liturgy both during and after celebration (`CCC 2655`). -/
theorem wellspring_internalizes_during_and_after {lw : LiturgicalWellspring}
    (h : lw.isCanonical = true) :
    lw.continuesInPrayingHeart = true ∧
    lw.heartLikenedToAltar = true ∧
    lw.internalizesDuringCelebration = true ∧
    lw.assimilatesAfterCelebration = true := by
  simp only [LiturgicalWellspring.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- Even prayer lived in secret remains prayer of the Church and Trinitarian communion (`CCC 2655`). -/
theorem secret_prayer_remains_ecclesial_and_trinitarian {lw : LiturgicalWellspring}
    (h : lw.isCanonical = true) :
    lw.secretPrayerRemainsEcclesial = true ∧
    lw.communionWithHolyTrinity = true ∧
    lw.taxonomy.rootedInHeart = true ∧
    lw.taxonomy.openToChurchTradition = true := by
  simp only [LiturgicalWellspring.isCanonical, PrayerTaxonomy.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2, h.1.1.1.1.1.1.1.1.1.1.2.1.1, h.1.1.1.1.1.1.1.1.1.1.2.2⟩

/-- `LiturgicalWellspring` preserves real distinction of the three divine Persons (`CCC 2655`). -/
theorem wellspring_distinct_divine_persons (lw : LiturgicalWellspring) :
    lw.mediation.addresseePerson ≠ lw.mediation.mediatingPerson ∧
    lw.mediation.mediatingPerson ≠ lw.mediation.indwellingPerson ∧
    lw.mediation.addresseePerson ≠ lw.mediation.indwellingPerson :=
  prayerMediation_distinct_persons lw.mediation

/-- Canonical liturgical wellspring excludes anti-Trinitarian, magical, and Pelagian distortions (`CCC 2655`). -/
theorem wellspring_rejects_prayer_distortions {lw : LiturgicalWellspring}
    (h : lw.isCanonical = true) :
    lw.mediation.primaryTarget ≠ .toCreatureAsMediator ∧
    lw.mediation.primaryTarget ≠ .toIdolOrSelf ∧
    lw.mediation.mediationMode ≠ .antiTrinitarianAddress ∧
    lw.mediation.mediationMode ≠ .mechanicalMagicFormula ∧
    lw.mediation.mediationMode ≠ .byHumanEffortAlone ∧
    lw.mediation.grace.indwellingTrinity = true := by
  simp only [LiturgicalWellspring.isCanonical, Bool.and_eq_true] at h
  have hmed := h.1.1.1.1.1.1.1.1.1.1.1
  have hnt := prayerMediation_rejects_nonTrinitarian hmed
  have hmp := prayerMediation_rejects_magic_or_pelagian hmed
  have hgr := prayerMediation_requires_grace hmed
  exact ⟨hnt.1, hnt.2.1, hnt.2.2, hmp.1, hmp.2.1, hgr.2.2⟩

/-- Purely individualistic secret prayer detached from the Church fails canonical validity (`CCC 2655`). -/
theorem non_ecclesial_secret_prayer_not_canonical (lw : LiturgicalWellspring)
    (hnon : lw.secretPrayerRemainsEcclesial = false) :
    lw.isCanonical = false := by
  simp [LiturgicalWellspring.isCanonical, hnon]

/-!
### 2. Register-4 Pastoral and Liturgical Anchors (`CCC 2650..2654, 2656..2662`)
Every one of the `12` `R4_PASTORAL` paragraphs (including the `2` *In Brief* nodes of
`B74:2661..2662`) is anchored verbatim to `FormalCCC.Structure.p4Chunk01` and
`FormalCCC.Structure.p4Chunk02` via `Kernel.Pastoral` types and classified by
`WellspringCategory`.
-/

/-- Thematic classification of the wellsprings and tradition-of-prayer paragraphs (`CCC 2650..2662`). -/
inductive WellspringCategory where
  | traditionPedagogy
  | livingWaterSpirit
  | sacredScripture
  | lectioDivinaLadder
  | faithVirtue
  | hopeVirtue
  | charityVirtue
  | dailyEventsToday
  | inBriefSummary
  deriving DecidableEq, Repr, BEq

/-- Key wellspring categories remain distinct (no degenerate single-bucket collapse). -/
theorem wellspringCategory_core_distinct :
    WellspringCategory.sacredScripture ≠ .faithVirtue ∧
    WellspringCategory.faithVirtue ≠ .hopeVirtue ∧
    WellspringCategory.hopeVirtue ≠ .charityVirtue ∧
    WellspringCategory.charityVirtue ≠ .dailyEventsToday := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Typed record pairing a verified `PastoralAnchor` with its thematic `WellspringCategory`. -/
structure WellspringAnchorRecord where
  anchor : PastoralAnchor
  category : WellspringCategory

private def p404NodeC1 (offset : Nat) (h : offset < p4Chunk01.length) : ParagraphNode :=
  p4Chunk01[offset]

private theorem p404NodeC1_valid (offset : Nat) (h : offset < p4Chunk01.length) :
    nodeValid (p404NodeC1 offset h) = true :=
  List.all_eq_true.mp p4Chunk01_valid _ (List.getElem_mem h)

private def p404NodeC2 (offset : Nat) (h : offset < p4Chunk02.length) : ParagraphNode :=
  p4Chunk02[offset]

private theorem p404NodeC2_valid (offset : Nat) (h : offset < p4Chunk02.length) :
    nodeValid (p404NodeC2 offset h) = true :=
  List.all_eq_true.mp p4Chunk02_valid _ (List.getElem_mem h)

private def mkAnchorC1 (offset : Nat) (h : offset < p4Chunk01.length)
    (hpast : (p404NodeC1 offset h).primaryRegister = .R4_PASTORAL := by decide) :
    PastoralAnchor where
  node := p404NodeC1 offset h
  span := {
    cccId := (p404NodeC1 offset h).cccId
    spanStart := 0
    spanEnd := (p404NodeC1 offset h).charLength
    register := .R4_PASTORAL
  }
  isPastoral := hpast
  validNode := p404NodeC1_valid offset h
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hpast]
    exact Or.inl rfl

private def mkAnchorC2 (offset : Nat) (h : offset < p4Chunk02.length)
    (hpast : (p404NodeC2 offset h).primaryRegister = .R4_PASTORAL := by decide) :
    PastoralAnchor where
  node := p404NodeC2 offset h
  span := {
    cccId := (p404NodeC2 offset h).cccId
    spanStart := 0
    spanEnd := (p404NodeC2 offset h).charLength
    register := .R4_PASTORAL
  }
  isPastoral := hpast
  validNode := p404NodeC2_valid offset h
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hpast]
    exact Or.inl rfl

private def mkLitAnchorC1 (offset : Nat) (h : offset < p4Chunk01.length)
    (hpast : (p404NodeC1 offset h).primaryRegister = .R4_PASTORAL := by decide)
    (hsrc : (p404NodeC1 offset h).footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true := by decide) :
    LiturgicalPrayerAnchor where
  anchor := mkAnchorC1 offset h hpast
  hasLiturgicalOrScripturalSource := hsrc
  disposesToOpenReception := true

private def mkLitAnchorC2 (offset : Nat) (h : offset < p4Chunk02.length)
    (hpast : (p404NodeC2 offset h).primaryRegister = .R4_PASTORAL := by decide)
    (hsrc : (p404NodeC2 offset h).footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true := by decide) :
    LiturgicalPrayerAnchor where
  anchor := mkAnchorC2 offset h hpast
  hasLiturgicalOrScripturalSource := hsrc
  disposesToOpenReception := true

/-!
@provenance ccc_id=2650 span=0..373 register=R4_PASTORAL
@provenance ccc_id=2651 span=0..323 register=R4_PASTORAL
@provenance ccc_id=2652 span=0..273 register=R4_PASTORAL
@provenance ccc_id=2653 span=0..417 register=R4_PASTORAL
@provenance ccc_id=2654 span=0..260 register=R4_PASTORAL
@provenance ccc_id=2656 span=0..212 register=R4_PASTORAL
@provenance ccc_id=2657 span=0..518 register=R4_PASTORAL
@provenance ccc_id=2658 span=0..809 register=R4_PASTORAL
@provenance ccc_id=2659 span=0..490 register=R4_PASTORAL
@provenance ccc_id=2660 span=0..462 register=R4_PASTORAL
-/

/-- Anchors for `CCC 2650..2654` and `2656..2660`. -/
def pa2650 : PastoralAnchor := mkAnchorC1 42 (by decide)
def pa2651 : PastoralAnchor := mkAnchorC1 43 (by decide)
def pa2652 : LiturgicalPrayerAnchor := mkLitAnchorC1 44 (by decide)
def pa2653 : LiturgicalPrayerAnchor := mkLitAnchorC1 45 (by decide)
def pa2654 : PastoralAnchor := mkAnchorC1 46 (by decide)
def pa2656 : PastoralAnchor := mkAnchorC1 48 (by decide)
def pa2657 : LiturgicalPrayerAnchor := mkLitAnchorC1 49 (by decide)
def pa2658 : LiturgicalPrayerAnchor := mkLitAnchorC2 0 (by decide)
def pa2659 : LiturgicalPrayerAnchor := mkLitAnchorC2 1 (by decide)
def pa2660 : LiturgicalPrayerAnchor := mkLitAnchorC2 2 (by decide)

/-!
*In Brief* block `B74` (`CCC 2661..2662`, summarizing `2652..2660`, all `R4_PASTORAL`).
@provenance ccc_id=2661 span=0..105 register=R4_PASTORAL
@provenance ccc_id=2662 span=0..110 register=R4_PASTORAL
-/

/-- Anchors for the `2` *In Brief* `R4_PASTORAL` summary nodes of `B74` (`CCC 2661..2662`). -/
def pa2661_ib : PastoralAnchor := mkAnchorC2 3 (by decide)
def pa2662_ib : PastoralAnchor := mkAnchorC2 4 (by decide)

/-- Collected `B74` *In Brief* pastoral anchors (`CCC 2661..2662`). -/
def inBriefB74Anchors : List PastoralAnchor := [pa2661_ib, pa2662_ib]

/-- All `6` scripturally or liturgically backed `P4_04` `R4_PASTORAL` anchors. -/
def p404LiturgicalAnchors : List LiturgicalPrayerAnchor := [
  pa2652, pa2653, pa2657, pa2658, pa2659, pa2660
]

/-- Complete list of all `12` `R4_PASTORAL` anchors in `P4_04` (`CCC 2650..2654, 2656..2662`). -/
def allP404PastoralAnchors : List PastoralAnchor := [
  pa2650, pa2651, pa2652.anchor, pa2653.anchor, pa2654,
  pa2656, pa2657.anchor, pa2658.anchor, pa2659.anchor, pa2660.anchor,
  pa2661_ib, pa2662_ib
]

/-- Typed thematic mapping for all `12` `R4_PASTORAL` anchors of `P4_04`. -/
def wellspringAnchorRecords : List WellspringAnchorRecord := [
  { anchor := pa2650, category := .traditionPedagogy },
  { anchor := pa2651, category := .traditionPedagogy },
  { anchor := pa2652.anchor, category := .livingWaterSpirit },
  { anchor := pa2653.anchor, category := .sacredScripture },
  { anchor := pa2654, category := .lectioDivinaLadder },
  { anchor := pa2656, category := .faithVirtue },
  { anchor := pa2657.anchor, category := .hopeVirtue },
  { anchor := pa2658.anchor, category := .charityVirtue },
  { anchor := pa2659.anchor, category := .dailyEventsToday },
  { anchor := pa2660.anchor, category := .dailyEventsToday },
  { anchor := pa2661_ib, category := .inBriefSummary },
  { anchor := pa2662_ib, category := .inBriefSummary }
]

theorem allP404PastoralAnchors_count : allP404PastoralAnchors.length = 12 := rfl

theorem allP404PastoralAnchors_ids :
    allP404PastoralAnchors.map (·.node.cccId) =
      [2650, 2651, 2652, 2653, 2654, 2656, 2657, 2658, 2659, 2660, 2661, 2662] := by
  decide

theorem allP404PastoralAnchors_all_pastoral :
    allP404PastoralAnchors.all (fun a => a.node.primaryRegister == .R4_PASTORAL) = true := by
  decide

theorem p404LiturgicalAnchors_count : p404LiturgicalAnchors.length = 6 := rfl

theorem inBriefB74_count : inBriefB74Anchors.length = 2 := rfl

theorem inBriefB74_all_isInBrief :
    inBriefB74Anchors.all (·.node.isInBrief) = true := by
  decide

theorem inBriefB74_summarizes_2652_2660 :
    inBriefB74Anchors.all (fun a => a.node.summarizesBodyIds == List.range' 2652 9) = true := by
  decide

theorem wellspringAnchorRecords_count : wellspringAnchorRecords.length = 12 := rfl

end FormalCCC.BlindA.Pillar4.WellspringsOfPrayer
