import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Pillar4

/-!
Track-A (`BlindA`) formalization of Pillar 4, Cluster `P4_01_RevelationOfPrayer_OT`
(`CCC 2558..2597`, `40` paragraphs: `R1=8` [`2558..2565`], `R4=32` [`2566..2597`],
including *In Brief* block `B71:2590..2597`).

Covers:
1. Integration of Creed, liturgy, and moral life as personal relation with God, plus
   creaturely humility as foundation of prayer (`CCC 2558..2559`).
2. Prayer as the meeting of God's prior desire with human thirst, and petition as faith's
   response rejecting broken self-made cisterns (`CCC 2560..2561`).
3. Biblical anthropology of the human heart as hidden center, image-of-God covenant locus,
   and necessary source of interior prayer (`CCC 2562..2563`).
4. Dogmatic Trinitarian covenant definition of Christian prayer and New Covenant baptismal
   communion extending through the Church (`CCC 2564..2565`).
5. Non-vacuous `PastoralAnchor`, `LiturgicalPrayerAnchor`, and `TypologicalPrefiguration`
   anchors for all `32` `R4_PASTORAL` paragraphs (`CCC 2566..2597`), including the `8`
   *In Brief* nodes of `B71` (`CCC 2590..2597`).

Strict epistemic silo: imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All docstrings and comments are original formal paraphrases.
-/

namespace FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT

open FormalCCC.Kernel
open FormalCCC.Structure

/-!
### 1. Mystery of Faith and Humility Foundation (`CCC 2558..2559`)
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2559 span=0..459 register=R1_ONTOLOGY
-/

/-- Structural integration of the first three Pillars into vital relational prayer (`CCC 2558`). -/
structure MysteryOfFaithIntegration where
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  professedInCreed : Bool
  celebratedInLiturgy : Bool
  livedInSpiritToFather : Bool
  vitalPersonalRelationWithGod : Bool

/-- Canonical check for `MysteryOfFaithIntegration`. -/
def MysteryOfFaithIntegration.isCanonical (m : MysteryOfFaithIntegration) : Bool :=
  m.creator.isInfinite &&
  m.creator.isSimple &&
  m.creator.isEternal &&
  m.creature.isFinite &&
  m.professedInCreed &&
  m.celebratedInLiturgy &&
  m.livedInSpiritToFather &&
  m.vitalPersonalRelationWithGod

/-- The living divine Creator remains distinct from the praying finite creature (`CCC 2558`). -/
theorem mystery_creator_creature_distinct (m : MysteryOfFaithIntegration) :
    DomainSubject.divine m.creator ≠ DomainSubject.creature m.creature :=
  creator_ne_creature m.creator m.creature

/-- Canonical integration binds Creed, liturgy, moral conformity, and relational prayer (`CCC 2558`). -/
theorem mystery_integrates_three_pillars {m : MysteryOfFaithIntegration}
    (h : m.isCanonical = true) :
    m.professedInCreed = true ∧
    m.celebratedInLiturgy = true ∧
    m.livedInSpiritToFather = true ∧
    m.vitalPersonalRelationWithGod = true := by
  simp only [MysteryOfFaithIntegration.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Posture from which a praying subject addresses God (`CCC 2559`). -/
inductive PrayerStance where
  | humbleContriteBeggar
  | pridefulSelfReliance
  deriving DecidableEq, Repr, BEq

/-- Classical definition and humility prerequisite of prayer (`CCC 2559`). -/
structure HumilityPrayerFoundation where
  raisesMindAndHeartToGod : Bool
  requestsGoodThingsFromGod : Bool
  stance : PrayerStance
  acknowledgesIgnoranceWithoutGrace : Bool
  readyToReceiveFreeGift : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `HumilityPrayerFoundation`. -/
def HumilityPrayerFoundation.isCanonical (hf : HumilityPrayerFoundation) : Bool :=
  (hf.raisesMindAndHeartToGod || hf.requestsGoodThingsFromGod) &&
  (hf.stance == .humbleContriteBeggar) &&
  hf.acknowledgesIgnoranceWithoutGrace &&
  hf.readyToReceiveFreeGift

/-- Humble contrite stance and prideful self-reliance are strictly distinct (`CCC 2559`). -/
theorem prayerStance_distinct :
    PrayerStance.humbleContriteBeggar ≠ PrayerStance.pridefulSelfReliance := by
  intro h; cases h

/-- Canonical prayer excludes prideful self-reliance and requires receptivity to free gift (`CCC 2559`). -/
theorem humility_excludes_pride_and_prepares_gift {hf : HumilityPrayerFoundation}
    (h : hf.isCanonical = true) :
    hf.stance ≠ .pridefulSelfReliance ∧
    hf.acknowledgesIgnoranceWithoutGrace = true ∧
    hf.readyToReceiveFreeGift = true := by
  simp only [HumilityPrayerFoundation.isCanonical, Bool.and_eq_true] at h
  have hs : hf.stance = .humbleContriteBeggar := by
    have hbeq := h.1.1.2
    cases hst : hf.stance <;> rw [hst] at hbeq <;> first | rfl | cases hbeq
  refine ⟨?_, h.1.2, h.2⟩
  rw [hs]; exact prayerStance_distinct

/-- Humility entails either uplifting of mind and heart or petition for genuine goods (`CCC 2559`). -/
theorem humility_preserves_prayer_act {hf : HumilityPrayerFoundation}
    (h : hf.isCanonical = true) :
    hf.raisesMindAndHeartToGod = true ∨ hf.requestsGoodThingsFromGod = true := by
  simp only [HumilityPrayerFoundation.isCanonical, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1.1.1

/-!
### 2. Encounter of Divine Thirst and Petition as Response (`CCC 2560..2561`)
@provenance ccc_id=2560 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2561 span=0..416 register=R1_ONTOLOGY
-/

/-- Reciprocal encounter where divine initiative precedes human longing (`CCC 2560`). -/
structure EncounterOfThirst where
  grace : GraceGift
  christInitiatesFirst : Bool
  arisesFromDivineDesire : Bool
  meetsHumanThirst : Bool
  precedesHumanAwareness : Bool
  directedTowardMutualThirst : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `EncounterOfThirst`. -/
def EncounterOfThirst.isCanonical (et : EncounterOfThirst) : Bool :=
  et.grace.gratuitouslyGiven &&
  et.christInitiatesFirst &&
  et.arisesFromDivineDesire &&
  et.meetsHumanThirst &&
  et.directedTowardMutualThirst

/-- Divine initiative and gratuitous grace strictly ground the prayer encounter (`CCC 2560`). -/
theorem encounter_requires_divine_initiative {et : EncounterOfThirst}
    (h : et.isCanonical = true) :
    et.grace.gratuitouslyGiven = true ∧
    et.christInitiatesFirst = true ∧
    et.arisesFromDivineDesire = true ∧
    et.meetsHumanThirst = true := by
  simp only [EncounterOfThirst.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- Source to which a creature turns seeking fulfillment (`CCC 2561`). -/
inductive WaterSourceKind where
  | livingFountainGod
  | selfHewnBrokenCistern
  deriving DecidableEq, Repr, BEq

/-- Petitionary prayer construed as faith and love answering God's salvific plea (`CCC 2561`). -/
structure PetitionAsFaithResponse where
  encounter : EncounterOfThirst
  chosenSource : WaterSourceKind
  answersGodsPriorPlea : Bool
  faithInFreeSalvationPromise : Bool
  loveForSonsThirst : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `PetitionAsFaithResponse`. -/
def PetitionAsFaithResponse.isCanonical (pr : PetitionAsFaithResponse) : Bool :=
  pr.encounter.isCanonical &&
  (pr.chosenSource == .livingFountainGod) &&
  pr.answersGodsPriorPlea &&
  pr.faithInFreeSalvationPromise &&
  pr.loveForSonsThirst

/-- Living fountain and broken self-made cistern are mutually exclusive (`CCC 2561`). -/
theorem waterSource_distinct :
    WaterSourceKind.livingFountainGod ≠ WaterSourceKind.selfHewnBrokenCistern := by
  intro h; cases h

/-- Canonical petition rejects broken cisterns and unites faith with love (`CCC 2561`). -/
theorem petition_rejects_broken_cisterns {pr : PetitionAsFaithResponse}
    (h : pr.isCanonical = true) :
    pr.chosenSource ≠ .selfHewnBrokenCistern ∧
    pr.answersGodsPriorPlea = true ∧
    pr.faithInFreeSalvationPromise = true ∧
    pr.loveForSonsThirst = true := by
  simp only [PetitionAsFaithResponse.isCanonical, Bool.and_eq_true] at h
  have hs : pr.chosenSource = .livingFountainGod := by
    have hbeq := h.1.1.1.2
    cases hsrc : pr.chosenSource <;> rw [hsrc] at hbeq <;> first | rfl | cases hbeq
  refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
  rw [hs]; exact waterSource_distinct

/-!
### 3. Biblical Anthropology of the Heart (`CCC 2562..2563`)
@provenance ccc_id=2562 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=2563 span=0..528 register=R1_ONTOLOGY
-/

/-- Biblical locus terms referring to the praying human subject (`CCC 2562`). -/
inductive PrayerSubjectSource where
  | externalWordsOrGestures
  | soulOrSpirit
  | heart
  deriving DecidableEq, Repr, BEq

/-- Integral subject profile binding verbal/gestural expression to the interior heart (`CCC 2562`). -/
structure WholePersonPrayerSubject where
  primarySource : PrayerSubjectSource
  wholePersonEngaged : Bool
  heartNearToGod : Bool
  verbalWordsPresent : Bool
  gesturesPresent : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the exterior expression is genuinely animated by the heart (`CCC 2562`). -/
def WholePersonPrayerSubject.isFruitful (wp : WholePersonPrayerSubject) : Bool :=
  (wp.primarySource == .heart) && wp.wholePersonEngaged && wp.heartNearToGod

/-- External words/gestures are ontologically distinct from the interior heart (`CCC 2562`). -/
theorem heart_ne_external_expression :
    PrayerSubjectSource.heart ≠ PrayerSubjectSource.externalWordsOrGestures := by
  intro h; cases h

/-- When the heart stands distant from God, prayer cannot be fruitful (`CCC 2562`). -/
theorem distant_heart_renders_prayer_unfruitful (wp : WholePersonPrayerSubject)
    (hdist : wp.heartNearToGod = false) :
    wp.isFruitful = false := by
  simp [WholePersonPrayerSubject.isFruitful, hdist]

/-- Ontological profile of the human heart as hidden center and covenant locus (`CCC 2563`). -/
structure HumanHeartAnthropology where
  subject : WholePersonPrayerSubject
  hiddenInteriorDwelling : Bool
  beyondUnaidedReasonAndOthers : Bool
  fullyFathomedOnlyBySpirit : Bool
  deeperThanPsychicDrives : Bool
  placeOfTruthAndDecision : Bool
  bearsImageOfGodInRelation : Bool
  locusOfCovenant : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `HumanHeartAnthropology`. -/
def HumanHeartAnthropology.isCanonical (ha : HumanHeartAnthropology) : Bool :=
  ha.subject.isFruitful &&
  ha.hiddenInteriorDwelling &&
  ha.beyondUnaidedReasonAndOthers &&
  ha.fullyFathomedOnlyBySpirit &&
  ha.deeperThanPsychicDrives &&
  ha.placeOfTruthAndDecision &&
  ha.bearsImageOfGodInRelation &&
  ha.locusOfCovenant

/-- Canonical heart anthropology preserves transcendence beyond psychic drives and unaided grasping (`CCC 2563`). -/
theorem heart_depth_and_spirit_knowledge {ha : HumanHeartAnthropology}
    (h : ha.isCanonical = true) :
    ha.beyondUnaidedReasonAndOthers = true ∧
    ha.fullyFathomedOnlyBySpirit = true ∧
    ha.deeperThanPsychicDrives = true ∧
    ha.placeOfTruthAndDecision = true := by
  simp only [HumanHeartAnthropology.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- Image-of-God relation establishes the heart as the covenant locus (`CCC 2563`). -/
theorem heart_is_covenant_locus {ha : HumanHeartAnthropology}
    (h : ha.isCanonical = true) :
    ha.bearsImageOfGodInRelation = true ∧ ha.locusOfCovenant = true := by
  simp only [HumanHeartAnthropology.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Fruitful heart anthropology satisfies the `rootedInHeart` requirement of `Kernel.PrayerTaxonomy` (`CCC 2562..2563`). -/
theorem heart_grounds_prayer_taxonomy {ha : HumanHeartAnthropology}
    (pt : PrayerTaxonomy) (h : ha.isCanonical = true) (hpt : pt.isCanonical = true) :
    ha.subject.primarySource = .heart ∧
    ha.subject.heartNearToGod = true ∧
    pt.rootedInHeart = true := by
  simp only [HumanHeartAnthropology.isCanonical, WholePersonPrayerSubject.isFruitful,
    Bool.and_eq_true] at h
  have hs : ha.subject.primarySource = .heart := by
    have hbeq := h.1.1.1.1.1.1.1.1.1
    cases hsrc : ha.subject.primarySource <;> rw [hsrc] at hbeq <;> first | rfl | cases hbeq
  exact ⟨hs, h.1.1.1.1.1.1.1.2, prayerTaxonomy_requires_heart pt hpt⟩

/-!
### 4. Trinitarian Covenant Definition & New Covenant Communion (`CCC 2564..2565`)
@provenance ccc_id=2564 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=2565 span=0..663 register=R1_ONTOLOGY
-/

/-- Dogmatic definition of Christian prayer as divine-human covenant action (`CCC 2564`). -/
structure CovenantPrayerAction where
  mediation : PrayerMediation
  cooperation : GraceFreeWillCooperation
  heart : HumanHeartAnthropology
  jointActionGodAndMan : Bool
  springsFromSpiritAndBeliever : Bool
  whollyDirectedToFather : Bool
  unitedToSonsHumanWill : Bool

/-- Canonical check for `CovenantPrayerAction`. -/
def CovenantPrayerAction.isCanonical (cp : CovenantPrayerAction) : Bool :=
  cp.mediation.isCanonical &&
  cp.cooperation.precedingDivineInitiative &&
  cp.cooperation.freedom.cooperatingWithGrace &&
  cp.heart.isCanonical &&
  cp.jointActionGodAndMan &&
  cp.springsFromSpiritAndBeliever &&
  cp.whollyDirectedToFather &&
  cp.unitedToSonsHumanWill

/-- Covenant prayer keeps all three divine hypostatic roles distinct (`CCC 2564`). -/
theorem covenant_prayer_distinct_hypostases (cp : CovenantPrayerAction) :
    cp.mediation.addresseePerson ≠ cp.mediation.mediatingPerson ∧
    cp.mediation.mediatingPerson ≠ cp.mediation.indwellingPerson ∧
    cp.mediation.addresseePerson ≠ cp.mediation.indwellingPerson :=
  prayerMediation_distinct_persons cp.mediation

/-- Canonical covenant prayer rejects anti-Trinitarian, magical, and Pelagian distortions (`CCC 2564`). -/
theorem covenant_prayer_rejects_distortions {cp : CovenantPrayerAction}
    (h : cp.isCanonical = true) :
    cp.mediation.primaryTarget ≠ .toCreatureAsMediator ∧
    cp.mediation.primaryTarget ≠ .toIdolOrSelf ∧
    cp.mediation.mediationMode ≠ .antiTrinitarianAddress ∧
    cp.mediation.mediationMode ≠ .mechanicalMagicFormula ∧
    cp.mediation.mediationMode ≠ .byHumanEffortAlone ∧
    cp.cooperation.precedingDivineInitiative = true := by
  simp only [CovenantPrayerAction.isCanonical, Bool.and_eq_true] at h
  have hmed := h.1.1.1.1.1.1.1
  have hnt := prayerMediation_rejects_nonTrinitarian hmed
  have hmp := prayerMediation_rejects_magic_or_pelagian hmed
  exact ⟨hnt.1, hnt.2.1, hnt.2.2, hmp.1, hmp.2.1, h.1.1.1.1.1.1.2⟩

/-- New Covenant filial prayer grounded in Baptism and extending across the Church (`CCC 2565`). -/
structure NewCovenantCommunion where
  covenant : CovenantPrayerAction
  supernaturalLife : SupernaturalLife
  habitOfPresenceAndCommunion : Bool
  unitedToChristByBaptism : Bool
  extendsThroughoutChurchBody : Bool
  measuredByChristsLove : Bool

/-- Canonical check for `NewCovenantCommunion`. -/
def NewCovenantCommunion.isCanonical (nc : NewCovenantCommunion) : Bool :=
  nc.covenant.isCanonical &&
  nc.supernaturalLife.isActive &&
  nc.supernaturalLife.adoptedFilialStatus &&
  nc.habitOfPresenceAndCommunion &&
  nc.unitedToChristByBaptism &&
  nc.extendsThroughoutChurchBody &&
  nc.measuredByChristsLove

/-- New Covenant prayer presupposes active sanctifying grace, baptismal union, and ecclesial scope (`CCC 2565`). -/
theorem new_covenant_requires_baptism_and_church {nc : NewCovenantCommunion}
    (h : nc.isCanonical = true) :
    nc.supernaturalLife.adoptedFilialStatus = true ∧
    nc.unitedToChristByBaptism = true ∧
    nc.extendsThroughoutChurchBody = true ∧
    nc.measuredByChristsLove = true ∧
    nc.covenant.mediation.grace.indwellingTrinity = true := by
  simp only [NewCovenantCommunion.isCanonical, CovenantPrayerAction.isCanonical,
    Bool.and_eq_true] at h
  have hgrace := prayerMediation_requires_grace h.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨h.1.1.1.1.2, h.1.1.2, h.1.2, h.2, hgrace.2.2⟩

/-!
### 5. Non-Degenerate Separation Checks (`CCC 2558..2565`)
-/

/-- The three biblical locus categories remain pairwise distinct (`CCC 2562`). -/
theorem prayerSubjectSource_pairwise_distinct :
    PrayerSubjectSource.externalWordsOrGestures ≠ PrayerSubjectSource.soulOrSpirit ∧
    PrayerSubjectSource.soulOrSpirit ≠ PrayerSubjectSource.heart ∧
    PrayerSubjectSource.externalWordsOrGestures ≠ PrayerSubjectSource.heart := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- A prayer foundation with prideful self-reliance never passes canonical verification (`CCC 2559`). -/
theorem prideful_foundation_not_canonical (hf : HumilityPrayerFoundation)
    (hp : hf.stance = .pridefulSelfReliance) :
    hf.isCanonical = false := by
  simp only [HumilityPrayerFoundation.isCanonical, hp]
  have hfalse : (PrayerStance.pridefulSelfReliance == PrayerStance.humbleContriteBeggar) = false := rfl
  simp [hfalse]

/-- A petition choosing self-hewn broken cisterns never passes canonical verification (`CCC 2561`). -/
theorem broken_cistern_petition_not_canonical (pr : PetitionAsFaithResponse)
    (hb : pr.chosenSource = .selfHewnBrokenCistern) :
    pr.isCanonical = false := by
  simp only [PetitionAsFaithResponse.isCanonical, hb]
  have hfalse : (WaterSourceKind.selfHewnBrokenCistern == WaterSourceKind.livingFountainGod) = false := rfl
  simp [hfalse]

/-!
### 6. Register-4 Pastoral, Liturgical, and Typological Anchors (`CCC 2566..2597`)
Every one of the `32` `R4_PASTORAL` paragraphs (including the `8` *In Brief* nodes of
`B71:2590..2597`) is anchored verbatim to `FormalCCC.Structure.p4Chunk00` via
`Kernel.Pastoral` types without fabricating vacuous propositions.
-/

private def p401Node (offset : Nat) (h : offset < p4Chunk00.length) : ParagraphNode :=
  p4Chunk00[offset]

private theorem p401Node_valid (offset : Nat) (h : offset < p4Chunk00.length) :
    nodeValid (p401Node offset h) = true :=
  List.all_eq_true.mp p4Chunk00_valid _ (List.getElem_mem h)

private def mkP401PastoralAnchor (offset : Nat) (h : offset < p4Chunk00.length)
    (hpast : (p401Node offset h).primaryRegister = .R4_PASTORAL := by decide) :
    PastoralAnchor where
  node := p401Node offset h
  span := {
    cccId := (p401Node offset h).cccId
    spanStart := 0
    spanEnd := (p401Node offset h).charLength
    register := .R4_PASTORAL
  }
  isPastoral := hpast
  validNode := p401Node_valid offset h
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hpast]
    exact Or.inl rfl

private def mkP401LiturgicalAnchor (offset : Nat) (h : offset < p4Chunk00.length)
    (hpast : (p401Node offset h).primaryRegister = .R4_PASTORAL := by decide)
    (hsrc : (p401Node offset h).footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true := by decide)
    (hdisp : Bool := true) :
    LiturgicalPrayerAnchor where
  anchor := mkP401PastoralAnchor offset h hpast
  hasLiturgicalOrScripturalSource := hsrc
  disposesToOpenReception := hdisp

private def mkP401TypoAnchor (offset : Nat) (h : offset < p4Chunk00.length)
    (kind : TypologicalFigureKind) (fulfillments : List Nat)
    (hpast : (p401Node offset h).primaryRegister = .R4_PASTORAL := by decide)
    (hful : fulfillments.all validParagraphId = true := by decide) :
    TypologicalPrefiguration where
  anchor := mkP401PastoralAnchor offset h hpast
  figureKind := kind
  fulfillmentCccIds := fulfillments
  fulfillmentIdsValid := hful

/-!
@provenance ccc_id=2566 span=0..462 register=R4_PASTORAL
@provenance ccc_id=2567 span=0..582 register=R4_PASTORAL
@provenance ccc_id=2568 span=0..412 register=R4_PASTORAL
@provenance ccc_id=2569 span=0..726 register=R4_PASTORAL
@provenance ccc_id=2570 span=0..659 register=R4_PASTORAL
@provenance ccc_id=2571 span=0..416 register=R4_PASTORAL
@provenance ccc_id=2572 span=0..562 register=R4_PASTORAL
@provenance ccc_id=2573 span=0..398 register=R4_PASTORAL
@provenance ccc_id=2574 span=0..289 register=R4_PASTORAL
@provenance ccc_id=2575 span=0..923 register=R4_PASTORAL
@provenance ccc_id=2576 span=0..544 register=R4_PASTORAL
@provenance ccc_id=2577 span=0..821 register=R4_PASTORAL
@provenance ccc_id=2578 span=0..636 register=R4_PASTORAL
@provenance ccc_id=2579 span=0..605 register=R4_PASTORAL
@provenance ccc_id=2580 span=0..617 register=R4_PASTORAL
@provenance ccc_id=2581 span=0..506 register=R4_PASTORAL
@provenance ccc_id=2582 span=0..343 register=R4_PASTORAL
@provenance ccc_id=2583 span=0..974 register=R4_PASTORAL
@provenance ccc_id=2584 span=0..370 register=R4_PASTORAL
@provenance ccc_id=2585 span=0..293 register=R4_PASTORAL
@provenance ccc_id=2586 span=0..670 register=R4_PASTORAL
@provenance ccc_id=2587 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2588 span=0..565 register=R4_PASTORAL
@provenance ccc_id=2589 span=0..1090 register=R4_PASTORAL
-/

/-- Universal desire for God and covenant call intro anchors (`CCC 2566..2567`). -/
def pa2566 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 8 (by decide)
def pa2567 : PastoralAnchor := mkP401PastoralAnchor 9 (by decide)

/-- Old Testament patriarchs, Moses, kings, Temple, prophets, and Psalter anchors (`CCC 2568..2589`). -/
def pa2568 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 10 (by decide)
def pa2569 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 11 (by decide)
def pa2570 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 12 (by decide)
def pa2571 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 13 (by decide)
def pa2572 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 14 (by decide)
def pa2573 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 15 (by decide)
def pa2574 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 16 (by decide)
def pa2575 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 17 (by decide)
def pa2576 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 18 (by decide)
def pa2577 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 19 (by decide)
def pa2578 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 20 (by decide)
def pa2579 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 21 (by decide)
def pa2580 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 22 (by decide)
def pa2581 : PastoralAnchor := mkP401PastoralAnchor 23 (by decide)
def pa2582 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 24 (by decide)
def pa2583 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 25 (by decide)
def pa2584 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 26 (by decide)
def pa2585 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 27 (by decide)
def pa2586 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 28 (by decide)
def pa2587 : PastoralAnchor := mkP401PastoralAnchor 29 (by decide)
def pa2588 : PastoralAnchor := mkP401PastoralAnchor 30 (by decide)
def pa2589 : LiturgicalPrayerAnchor := mkP401LiturgicalAnchor 31 (by decide)

/-- Key Old Testament typological prefigurations pointing to New Covenant fulfillments (`CCC 2568..2586`). -/
def otTypologicalPrefigurations : List TypologicalPrefiguration := [
  mkP401TypoAnchor 10 (by decide) .petitionaryPrayer [2600, 2738],
  mkP401TypoAnchor 14 (by decide) .petitionaryPrayer [603, 2564],
  mkP401TypoAnchor 16 (by decide) .petitionaryPrayer [2564, 2602],
  mkP401TypoAnchor 19 (by decide) .petitionaryPrayer [2604, 2635],
  mkP401TypoAnchor 21 (by decide) .liturgicalDoxology [2597, 2641],
  mkP401TypoAnchor 25 (by decide) .liturgicalDoxology [555, 696],
  mkP401TypoAnchor 28 (by decide) .liturgicalDoxology [1177, 2641]
]

/-!
*In Brief* block `B71` (`CCC 2590..2597`, summarizing `2568..2589`, all `R4_PASTORAL`).
@provenance ccc_id=2590 span=0..152 register=R4_PASTORAL
@provenance ccc_id=2591 span=0..174 register=R4_PASTORAL
@provenance ccc_id=2592 span=0..161 register=R4_PASTORAL
@provenance ccc_id=2593 span=0..172 register=R4_PASTORAL
@provenance ccc_id=2594 span=0..229 register=R4_PASTORAL
@provenance ccc_id=2595 span=0..146 register=R4_PASTORAL
@provenance ccc_id=2596 span=0..268 register=R4_PASTORAL
@provenance ccc_id=2597 span=0..165 register=R4_PASTORAL
-/

/-- Anchors for the `8` *In Brief* `R4_PASTORAL` summary nodes of `B71` (`CCC 2590..2597`). -/
def pa2590_ib : PastoralAnchor := mkP401PastoralAnchor 32 (by decide)
def pa2591_ib : PastoralAnchor := mkP401PastoralAnchor 33 (by decide)
def pa2592_ib : PastoralAnchor := mkP401PastoralAnchor 34 (by decide)
def pa2593_ib : PastoralAnchor := mkP401PastoralAnchor 35 (by decide)
def pa2594_ib : PastoralAnchor := mkP401PastoralAnchor 36 (by decide)
def pa2595_ib : PastoralAnchor := mkP401PastoralAnchor 37 (by decide)
def pa2596_ib : PastoralAnchor := mkP401PastoralAnchor 38 (by decide)
def pa2597_ib : PastoralAnchor := mkP401PastoralAnchor 39 (by decide)

/-- Collected `B71` *In Brief* pastoral anchors (`CCC 2590..2597`). -/
def inBriefB71Anchors : List PastoralAnchor := [
  pa2590_ib, pa2591_ib, pa2592_ib, pa2593_ib,
  pa2594_ib, pa2595_ib, pa2596_ib, pa2597_ib
]

/-- Complete list of all `32` `R4_PASTORAL` anchors in `P4_01` (`CCC 2566..2597`). -/
def allP401PastoralAnchors : List PastoralAnchor := [
  pa2566.anchor, pa2567,
  pa2568.anchor, pa2569.anchor, pa2570.anchor, pa2571.anchor, pa2572.anchor, pa2573.anchor,
  pa2574.anchor, pa2575.anchor, pa2576.anchor, pa2577.anchor, pa2578.anchor, pa2579.anchor,
  pa2580.anchor, pa2581, pa2582.anchor, pa2583.anchor, pa2584.anchor, pa2585.anchor,
  pa2586.anchor, pa2587, pa2588, pa2589.anchor,
  pa2590_ib, pa2591_ib, pa2592_ib, pa2593_ib,
  pa2594_ib, pa2595_ib, pa2596_ib, pa2597_ib
]

/-- All `20` scripturally or liturgically backed `P4_01` anchors. -/
def p401LiturgicalAnchors : List LiturgicalPrayerAnchor := [
  pa2566, pa2568, pa2569, pa2570, pa2571, pa2572, pa2573, pa2574, pa2575, pa2576,
  pa2577, pa2578, pa2579, pa2580, pa2582, pa2583, pa2584, pa2585, pa2586, pa2589
]

theorem allP401PastoralAnchors_count : allP401PastoralAnchors.length = 32 := rfl

theorem allP401PastoralAnchors_ids :
    allP401PastoralAnchors.map (·.node.cccId) = List.range' 2566 32 := by
  decide

theorem allP401PastoralAnchors_all_pastoral :
    allP401PastoralAnchors.all (fun a => a.node.primaryRegister == .R4_PASTORAL) = true := by
  decide

theorem p401LiturgicalAnchors_count : p401LiturgicalAnchors.length = 20 := rfl

theorem inBriefB71_count : inBriefB71Anchors.length = 8 := rfl

theorem inBriefB71_all_isInBrief :
    inBriefB71Anchors.all (·.node.isInBrief) = true := by
  decide

theorem inBriefB71_summarizes_2568_2589 :
    inBriefB71Anchors.all (fun a => a.node.summarizesBodyIds == List.range' 2568 22) = true := by
  decide

theorem otTypologicalPrefigurations_count : otTypologicalPrefigurations.length = 7 := rfl

theorem otTypologicalPrefigurations_fulfillments_valid :
    otTypologicalPrefigurations.all (fun t => t.fulfillmentCccIds.all validParagraphId) = true := by
  decide

end FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT
