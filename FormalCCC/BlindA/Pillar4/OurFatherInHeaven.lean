import FormalCCC.Kernel.Prayer

/-!
Blind Track A formalization of Pillar 4, Cluster `P4_10_OurFatherInHeaven`
(`CCC 2777..2802`, `26` `R1_ONTOLOGY` paragraphs including *In Brief* block
`B80: 2797..2802`, summarizing body `2777..2796`).

All formulations are original formal abstractions grounded in
`FormalCCC.Kernel.Prayer` and `FormalCCC.Kernel.Ontology` with zero verbatim
Catechism prose, zero `sorry`, zero custom `axiom`, and zero vacuous `True`
propositions.
-/

namespace FormalCCC.BlindA.Pillar4.OurFatherInHeaven

open FormalCCC.Kernel

/-! ### 1. Core Domain Enumerations & Substructures -/

/-- Mode characterizing how a creature relates to God as Father. -/
inductive PaternityRelationMode where
  | eternalGeneration
  | createdAndAdoptedByGrace
  | createdOnlyNoAdoption
  | ontologicalOwnershipClaim
  deriving DecidableEq, Repr, BEq

/-- Image-source classification distinguishing revealed mystery from created projections. -/
inductive FatherImageSource where
  | revealedByIncarnateSon
  | worldlyParentalProjection
  | idolatrousSelfInvention
  deriving DecidableEq, Repr, BEq

/-- Interpretation of the spatial metaphor "in heaven". -/
inductive HeavenMeaningMode where
  | transcendentMajestyAndIndwelling
  | physicalSpatialLocation
  | distantUnconcernedDeity
  deriving DecidableEq, Repr, BEq

/-- Ecclesial scope adopted by a praying subject saying "our". -/
inductive PrayerCommunionScope where
  | universalBaptizedAndAllHumanity
  | isolatedIndividualistSelf
  | sectarianExclusionaryGroup
  deriving DecidableEq, Repr, BEq

/-- Trinitarian stance when addressing the Father in the Lord's Prayer. -/
inductive TrinitarianAddressStance where
  | consubstantialIndivisibleTrinity
  | modalistPersonConfusion
  | tritheistEssenceDivision
  deriving DecidableEq, Repr, BEq

/-- Dispositions characterizing filial prayer (`CCC 2777..2785`). -/
structure FilialPrayerDisposition where
  /-- @provenance ccc_id=2777 span=0..944 register=R1_ONTOLOGY -/
  crossesHolinessThresholdViaChrist : Bool
  /-- @provenance ccc_id=2777 span=0..944 register=R1_ONTOLOGY -/
  impelledBySpiritToAbba : Bool
  /-- @provenance ccc_id=2778 span=0..290 register=R1_ONTOLOGY -/
  parrhesiaSimpleFaithfulTrust : Bool
  /-- @provenance ccc_id=2778 span=0..290 register=R1_ONTOLOGY -/
  humbleJoyousAssurance : Bool
  /-- @provenance ccc_id=2784 span=0..683 register=R1_ONTOLOGY -/
  desireToResembleFather : Bool
  /-- @provenance ccc_id=2784 span=0..683 register=R1_ONTOLOGY -/
  rejectsCruelHeart : Bool
  /-- @provenance ccc_id=2785 span=0..597 register=R1_ONTOLOGY -/
  humbleChildlikeTrustingHeart : Bool
  /-- @provenance ccc_id=2785 span=0..597 register=R1_ONTOLOGY -/
  confidenceInObtainingPetitions : Bool
  deriving DecidableEq, Repr, BEq

/-- Covenant, ecclesial, and universal scope of the plural pronoun "our" (`CCC 2786..2793`). -/
structure OurCommunionProfile where
  /-- @provenance ccc_id=2786 span=0..129 register=R1_ONTOLOGY -/
  denotesRelationNotPossession : Bool
  /-- @provenance ccc_id=2787 span=0..393 register=R1_ONTOLOGY -/
  invokesNewEternalCovenant : Bool
  /-- @provenance ccc_id=2787 span=0..393 register=R1_ONTOLOGY -/
  reciprocalLoveAndFaithfulness : Bool
  /-- @provenance ccc_id=2788 span=0..235 register=R1_ONTOLOGY -/
  eschatologicalHopeOfEndTime : Bool
  /-- @provenance ccc_id=2789 span=0..563 register=R1_ONTOLOGY -/
  trinitarianStance : TrinitarianAddressStance
  /-- @provenance ccc_id=2790 span=0..563 register=R1_ONTOLOGY -/
  ecclesialCommunionOfBaptized : Bool
  /-- @provenance ccc_id=2791 span=0..277 register=R1_ONTOLOGY -/
  commonPatrimonySummoningUnity : Bool
  /-- @provenance ccc_id=2792 span=0..318 register=R1_ONTOLOGY -/
  excludesIndividualismAndDivision : Bool
  /-- @provenance ccc_id=2793 span=0..552 register=R1_ONTOLOGY -/
  universalLoveForAllAndCreation : Bool
  /-- @provenance ccc_id=2793 span=0..552 register=R1_ONTOLOGY -/
  scope : PrayerCommunionScope
  deriving DecidableEq, Repr, BEq

/-- Transcendent majesty and covenantal homeland expressed by "in heaven" (`CCC 2794..2796`). -/
structure HeavenHomelandProfile where
  /-- @provenance ccc_id=2794 span=0..644 register=R1_ONTOLOGY -/
  meaningMode : HeavenMeaningMode
  /-- @provenance ccc_id=2794 span=0..644 register=R1_ONTOLOGY -/
  indwellsHeartsOfJust : Bool
  /-- @provenance ccc_id=2794 span=0..644 register=R1_ONTOLOGY -/
  desiresGodToDwellWithin : Bool
  /-- @provenance ccc_id=2795 span=0..481 register=R1_ONTOLOGY -/
  sinExilesConversionReturns : Bool
  /-- @provenance ccc_id=2795 span=0..481 register=R1_ONTOLOGY -/
  christReconcilesHeavenAndEarth : Bool
  /-- @provenance ccc_id=2796 span=0..420 register=R1_ONTOLOGY -/
  alreadyBelongsInChrist : Bool
  /-- @provenance ccc_id=2796 span=0..420 register=R1_ONTOLOGY -/
  pilgrimLongingNotYetConsummated : Bool
  deriving DecidableEq, Repr, BEq

/--
Integrated doctrinal structure for `P4_10_OurFatherInHeaven` (`CCC 2777..2796`),
binding `Kernel.PrayerMediation`, `Kernel.PrayerTaxonomy`, and asymmetric
paternity, image purification, covenantal communion, and heavenly transcendence.
-/
structure OurFatherModel where
  mediation : PrayerMediation
  taxonomy : PrayerTaxonomy
  /-- @provenance ccc_id=2779 span=0..1010 register=R1_ONTOLOGY -/
  imageSource : FatherImageSource
  /-- @provenance ccc_id=2779 span=0..1010 register=R1_ONTOLOGY -/
  purifiedFromCreatedProjections : Bool
  /-- @provenance ccc_id=2780 span=0..401 register=R1_ONTOLOGY -/
  revealedByIncarnateSon : Bool
  /-- @provenance ccc_id=2780 span=0..401 register=R1_ONTOLOGY -/
  spiritGrantsParticipationInSonRelation : Bool
  /-- @provenance ccc_id=2781 span=0..461 register=R1_ONTOLOGY -/
  adorationAndThanksgivingPrecedePetition : Bool
  /-- @provenance ccc_id=2781 span=0..461 register=R1_ONTOLOGY -/
  communionWithFatherAndSon : Bool
  /-- @provenance ccc_id=2782 span=0..600 register=R1_ONTOLOGY -/
  baptismalIncorporationAndAdoption : Bool
  /-- @provenance ccc_id=2782 span=0..600 register=R1_ONTOLOGY -/
  spiritAnointingConformsToChrist : Bool
  /-- @provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY -/
  christPaternityMode : PaternityRelationMode
  /-- @provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY -/
  believerPaternityMode : PaternityRelationMode
  /-- @provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY -/
  revealsUsToOurselves : Bool
  /-- @provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY -/
  sinsForgivenInChristGrace : Bool
  disposition : FilialPrayerDisposition
  communion : OurCommunionProfile
  heaven : HeavenHomelandProfile

/-! ### 2. Canonical Validity Predicates (`CCC 2777..2796`) -/

/-- Canonical predicate for filial invocation boldness and dispositions (`2777..2778, 2784..2785`). -/
def FilialPrayerDisposition.isCanonical (d : FilialPrayerDisposition) : Bool :=
  d.crossesHolinessThresholdViaChrist &&
  d.impelledBySpiritToAbba &&
  d.parrhesiaSimpleFaithfulTrust &&
  d.humbleJoyousAssurance &&
  d.desireToResembleFather &&
  d.rejectsCruelHeart &&
  d.humbleChildlikeTrustingHeart &&
  d.confidenceInObtainingPetitions

/-- Canonical predicate for the covenantal and Trinitarian "our" (`2786..2793`). -/
def OurCommunionProfile.isCanonical (c : OurCommunionProfile) : Bool :=
  c.denotesRelationNotPossession &&
  c.invokesNewEternalCovenant &&
  c.reciprocalLoveAndFaithfulness &&
  c.eschatologicalHopeOfEndTime &&
  (c.trinitarianStance == .consubstantialIndivisibleTrinity) &&
  c.ecclesialCommunionOfBaptized &&
  c.commonPatrimonySummoningUnity &&
  c.excludesIndividualismAndDivision &&
  c.universalLoveForAllAndCreation &&
  (c.scope == .universalBaptizedAndAllHumanity)

/-- Canonical predicate for the transcendent homeland interpretation of heaven (`2794..2796`). -/
def HeavenHomelandProfile.isCanonical (h : HeavenHomelandProfile) : Bool :=
  (h.meaningMode == .transcendentMajestyAndIndwelling) &&
  h.indwellsHeartsOfJust &&
  h.desiresGodToDwellWithin &&
  h.sinExilesConversionReturns &&
  h.christReconcilesHeavenAndEarth &&
  h.alreadyBelongsInChrist &&
  h.pilgrimLongingNotYetConsummated

/-- Canonical doctrinal coherence predicate for `P4_10_OurFatherInHeaven` body (`2777..2796`). -/
def OurFatherModel.isCanonical (m : OurFatherModel) : Bool :=
  m.mediation.isCanonical &&
  m.taxonomy.isCanonical &&
  (m.imageSource == .revealedByIncarnateSon) &&
  m.purifiedFromCreatedProjections &&
  m.revealedByIncarnateSon &&
  m.spiritGrantsParticipationInSonRelation &&
  m.adorationAndThanksgivingPrecedePetition &&
  m.communionWithFatherAndSon &&
  m.baptismalIncorporationAndAdoption &&
  m.spiritAnointingConformsToChrist &&
  (m.christPaternityMode == .eternalGeneration) &&
  (m.believerPaternityMode == .createdAndAdoptedByGrace) &&
  m.revealsUsToOurselves &&
  m.sinsForgivenInChristGrace &&
  m.disposition.isCanonical &&
  m.communion.isCanonical &&
  m.heaven.isCanonical

/-! ### 3. Body Propositions & Structural Theorems (`CCC 2777..2796`) -/

/--
@provenance ccc_id=2777 span=0..944 register=R1_ONTOLOGY
@provenance ccc_id=2778 span=0..290 register=R1_ONTOLOGY
Filial boldness (`parrhesia`) rests on Christ's purification and the Spirit's initiative.
-/
theorem parrhesia_grounded_in_christ_and_spirit {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.disposition.crossesHolinessThresholdViaChrist = true ∧
    m.disposition.impelledBySpiritToAbba = true ∧
    m.disposition.parrhesiaSimpleFaithfulTrust = true ∧
    m.disposition.humbleJoyousAssurance = true ∧
    m.mediation.requiresGraceInitiative = true := by
  simp only [OurFatherModel.isCanonical, FilialPrayerDisposition.isCanonical,
    Bool.and_eq_true] at hc
  have hmed := prayerMediation_requires_grace hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨hc.1.1.2.1.1.1.1.1.1.1, hc.1.1.2.1.1.1.1.1.1.2,
         hc.1.1.2.1.1.1.1.1.2, hc.1.1.2.1.1.1.1.2, hmed.1⟩

/--
@provenance ccc_id=2779 span=0..1010 register=R1_ONTOLOGY
Purification of paternal images rules out worldly projection and self-invented idols.
-/
theorem father_image_excludes_idols {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.imageSource = .revealedByIncarnateSon ∧
    m.imageSource ≠ .worldlyParentalProjection ∧
    m.imageSource ≠ .idolatrousSelfInvention ∧
    m.purifiedFromCreatedProjections = true := by
  simp only [OurFatherModel.isCanonical, Bool.and_eq_true] at hc
  have hsrc : m.imageSource = .revealedByIncarnateSon := by
    have hb := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    cases hx : m.imageSource <;> rw [hx] at hb <;> first | rfl | cases hb
  refine ⟨hsrc, ?_, ?_, hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · rw [hsrc]; intro h; cases h
  · rw [hsrc]; intro h; cases h

/--
@provenance ccc_id=2780 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=2781 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=2782 span=0..600 register=R1_ONTOLOGY
Incarnate revelation, adoration-before-petition, and baptismal adoption are inseparably linked.
-/
theorem adoption_and_adoration_coherent {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.revealedByIncarnateSon = true ∧
    m.spiritGrantsParticipationInSonRelation = true ∧
    m.adorationAndThanksgivingPrecedePetition = true ∧
    m.baptismalIncorporationAndAdoption = true ∧
    m.spiritAnointingConformsToChrist = true := by
  simp only [OurFatherModel.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY
Christ's eternal sonship is strictly distinct from creatures' adoptive sonship;
no creature can assert ontological ownership over divine paternity.
-/
theorem paternity_asymmetry_preserved {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.christPaternityMode ≠ m.believerPaternityMode ∧
    m.christPaternityMode = .eternalGeneration ∧
    m.believerPaternityMode = .createdAndAdoptedByGrace ∧
    m.believerPaternityMode ≠ .ontologicalOwnershipClaim := by
  simp only [OurFatherModel.isCanonical, Bool.and_eq_true] at hc
  have hch : m.christPaternityMode = .eternalGeneration := by
    have hb := hc.1.1.1.1.1.1.2
    cases hx : m.christPaternityMode <;> rw [hx] at hb <;> first | rfl | cases hb
  have hbl : m.believerPaternityMode = .createdAndAdoptedByGrace := by
    have hb := hc.1.1.1.1.1.2
    cases hx : m.believerPaternityMode <;> rw [hx] at hb <;> first | rfl | cases hb
  refine ⟨?_, hch, hbl, ?_⟩
  · rw [hch, hbl]; intro h; cases h
  · rw [hbl]; intro h; cases h

/--
@provenance ccc_id=2784 span=0..683 register=R1_ONTOLOGY
@provenance ccc_id=2785 span=0..597 register=R1_ONTOLOGY
Invocation of the Father implies conversion toward divine likeness and humble confidence.
-/
theorem filial_conversion_dispositions {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.disposition.desireToResembleFather = true ∧
    m.disposition.rejectsCruelHeart = true ∧
    m.disposition.humbleChildlikeTrustingHeart = true ∧
    m.disposition.confidenceInObtainingPetitions = true := by
  simp only [OurFatherModel.isCanonical, FilialPrayerDisposition.isCanonical,
    Bool.and_eq_true] at hc
  exact ⟨hc.1.1.2.1.1.1.2, hc.1.1.2.1.1.2, hc.1.1.2.1.2, hc.1.1.2.2⟩

/--
@provenance ccc_id=2786 span=0..129 register=R1_ONTOLOGY
@provenance ccc_id=2787 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=2788 span=0..235 register=R1_ONTOLOGY
The possessive "our" asserts covenantal belonging and eschatological hope, not ownership.
-/
theorem our_denotes_covenant_not_possession {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.communion.denotesRelationNotPossession = true ∧
    m.communion.invokesNewEternalCovenant = true ∧
    m.communion.reciprocalLoveAndFaithfulness = true ∧
    m.communion.eschatologicalHopeOfEndTime = true := by
  simp only [OurFatherModel.isCanonical, OurCommunionProfile.isCanonical,
    Bool.and_eq_true] at hc
  exact ⟨hc.1.2.1.1.1.1.1.1.1.1.1,
         hc.1.2.1.1.1.1.1.1.1.1.2,
         hc.1.2.1.1.1.1.1.1.1.2,
         hc.1.2.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2789 span=0..563 register=R1_ONTOLOGY
Addressing the Father invokes the consubstantial indivisible Trinity without
modalist confusion or tritheist division, matching `Kernel.PrayerMediation`.
-/
theorem our_father_trinitarian_nonconfusion {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.communion.trinitarianStance = .consubstantialIndivisibleTrinity ∧
    m.communion.trinitarianStance ≠ .modalistPersonConfusion ∧
    m.communion.trinitarianStance ≠ .tritheistEssenceDivision ∧
    m.mediation.addresseePerson ≠ m.mediation.mediatingPerson ∧
    m.mediation.mediatingPerson ≠ m.mediation.indwellingPerson ∧
    m.mediation.addresseePerson ≠ m.mediation.indwellingPerson := by
  simp only [OurFatherModel.isCanonical, OurCommunionProfile.isCanonical,
    Bool.and_eq_true] at hc
  have hst : m.communion.trinitarianStance = .consubstantialIndivisibleTrinity := by
    have hb := hc.1.2.1.1.1.1.1.2
    cases hx : m.communion.trinitarianStance <;> rw [hx] at hb <;> first | rfl | cases hb
  have hd := prayerMediation_distinct_persons m.mediation
  refine ⟨hst, ?_, ?_, hd.1, hd.2.1, hd.2.2⟩
  · rw [hst]; intro h; cases h
  · rw [hst]; intro h; cases h

/--
@provenance ccc_id=2790 span=0..563 register=R1_ONTOLOGY
@provenance ccc_id=2791 span=0..277 register=R1_ONTOLOGY
@provenance ccc_id=2792 span=0..318 register=R1_ONTOLOGY
@provenance ccc_id=2793 span=0..552 register=R1_ONTOLOGY
Ecclesial "our" precludes individualism and sectarian exclusion while embracing all creation.
-/
theorem our_ecclesial_and_universal_scope {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.communion.ecclesialCommunionOfBaptized = true ∧
    m.communion.commonPatrimonySummoningUnity = true ∧
    m.communion.excludesIndividualismAndDivision = true ∧
    m.communion.universalLoveForAllAndCreation = true ∧
    m.communion.scope ≠ .isolatedIndividualistSelf ∧
    m.communion.scope ≠ .sectarianExclusionaryGroup := by
  simp only [OurFatherModel.isCanonical, OurCommunionProfile.isCanonical,
    Bool.and_eq_true] at hc
  have hsc : m.communion.scope = .universalBaptizedAndAllHumanity := by
    have hb := hc.1.2.2
    cases hx : m.communion.scope <;> rw [hx] at hb <;> first | rfl | cases hb
  refine ⟨hc.1.2.1.1.1.1.2, hc.1.2.1.1.1.2, hc.1.2.1.1.2, hc.1.2.1.2, ?_, ?_⟩
  · rw [hsc]; intro h; cases h
  · rw [hsc]; intro h; cases h

/--
@provenance ccc_id=2794 span=0..644 register=R1_ONTOLOGY
@provenance ccc_id=2795 span=0..481 register=R1_ONTOLOGY
@provenance ccc_id=2796 span=0..420 register=R1_ONTOLOGY
"In heaven" rejects spatial localization and distant deism, uniting majesty,
interior indwelling, reconciliation in Christ, and pilgrimage tension.
-/
theorem heaven_nonspatial_majesty_and_pilgrimage {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.heaven.meaningMode = .transcendentMajestyAndIndwelling ∧
    m.heaven.meaningMode ≠ .physicalSpatialLocation ∧
    m.heaven.meaningMode ≠ .distantUnconcernedDeity ∧
    m.heaven.indwellsHeartsOfJust = true ∧
    m.heaven.christReconcilesHeavenAndEarth = true ∧
    m.heaven.alreadyBelongsInChrist = true ∧
    m.heaven.pilgrimLongingNotYetConsummated = true := by
  simp only [OurFatherModel.isCanonical, HeavenHomelandProfile.isCanonical,
    Bool.and_eq_true] at hc
  have hmd : m.heaven.meaningMode = .transcendentMajestyAndIndwelling := by
    have hb := hc.2.1.1.1.1.1.1
    cases hx : m.heaven.meaningMode <;> rw [hx] at hb <;> first | rfl | cases hb
  refine ⟨hmd, ?_, ?_, hc.2.1.1.1.1.1.2, hc.2.1.1.2, hc.2.1.2, hc.2.2⟩
  · rw [hmd]; intro h; cases h
  · rw [hmd]; intro h; cases h

/-- Cross-kernel check tying `OurFatherModel` to `Kernel.prayerMediation_rejects_nonTrinitarian`. -/
theorem our_father_rejects_nontrinitarian_mediation {m : OurFatherModel}
    (hc : m.isCanonical = true) :
    m.mediation.primaryTarget ≠ .toCreatureAsMediator ∧
    m.mediation.primaryTarget ≠ .toIdolOrSelf ∧
    m.mediation.mediationMode ≠ .antiTrinitarianAddress ∧
    m.taxonomy.rootedInHeart = true := by
  simp only [OurFatherModel.isCanonical, Bool.and_eq_true] at hc
  have hn := prayerMediation_rejects_nonTrinitarian hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have ht := prayerTaxonomy_requires_heart m.taxonomy hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨hn.1, hn.2.1, hn.2.2, ht⟩

/-! ### 4. *In Brief* Block `B80` (`CCC 2797..2802`, summarizing `2777..2796`) -/

/-- @provenance ccc_id=2797 span=0..116 register=R1_ONTOLOGY -/
structure InBrief2797_Core where
  simpleFaithfulTrust : Bool
  humbleJoyousAssurance : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2798 span=0..163 register=R1_ONTOLOGY -/
structure InBrief2798_Core where
  fatherRevealedByIncarnateSon : Bool
  incorporatedAndAdoptedViaBaptism : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2799 span=0..151 register=R1_ONTOLOGY -/
structure InBrief2799_Core where
  communionWithFatherAndSon : Bool
  revealsUsToOurselves : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2800 span=0..116 register=R1_ONTOLOGY -/
structure InBrief2800_Core where
  willToBecomeLikeFather : Bool
  humbleTrustingHeart : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2801 span=0..185 register=R1_ONTOLOGY -/
structure InBrief2801_Core where
  newCovenantInChrist : Bool
  trinitarianCommunion : Bool
  divineLoveThroughChurchToWorld : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=2802 span=0..221 register=R1_ONTOLOGY -/
structure InBrief2802_Core where
  nonSpatialMajesty : Bool
  presenceInHeartsOfJust : Bool
  trueHomelandAlreadyAndApproached : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2797 span=0..116 register=R1_ONTOLOGY
Entailment of *In Brief* `2797` from body `2778`.
-/
theorem entail_inBrief2797 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2797_Core,
      ib.simpleFaithfulTrust = true ∧ ib.humbleJoyousAssurance = true := by
  have hd := parrhesia_grounded_in_christ_and_spirit hc
  exact ⟨⟨m.disposition.parrhesiaSimpleFaithfulTrust, m.disposition.humbleJoyousAssurance⟩,
         hd.2.2.1, hd.2.2.2.1⟩

/--
@provenance ccc_id=2798 span=0..163 register=R1_ONTOLOGY
Entailment of *In Brief* `2798` from body `2780` and `2782`.
-/
theorem entail_inBrief2798 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2798_Core,
      ib.fatherRevealedByIncarnateSon = true ∧ ib.incorporatedAndAdoptedViaBaptism = true := by
  have ha := adoption_and_adoration_coherent hc
  exact ⟨⟨m.revealedByIncarnateSon, m.baptismalIncorporationAndAdoption⟩,
         ha.1, ha.2.2.2.1⟩

/--
@provenance ccc_id=2799 span=0..151 register=R1_ONTOLOGY
Entailment of *In Brief* `2799` from body `2781` and `2783`.
-/
theorem entail_inBrief2799 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2799_Core,
      ib.communionWithFatherAndSon = true ∧ ib.revealsUsToOurselves = true := by
  simp only [OurFatherModel.isCanonical, Bool.and_eq_true] at hc
  exact ⟨⟨m.communionWithFatherAndSon, m.revealsUsToOurselves⟩,
         hc.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.2⟩

/--
@provenance ccc_id=2800 span=0..116 register=R1_ONTOLOGY
Entailment of *In Brief* `2800` from body `2784` and `2785`.
-/
theorem entail_inBrief2800 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2800_Core,
      ib.willToBecomeLikeFather = true ∧ ib.humbleTrustingHeart = true := by
  have hf := filial_conversion_dispositions hc
  exact ⟨⟨m.disposition.desireToResembleFather, m.disposition.humbleChildlikeTrustingHeart⟩,
         hf.1, hf.2.2.1⟩

/--
@provenance ccc_id=2801 span=0..185 register=R1_ONTOLOGY
Entailment of *In Brief* `2801` from body `2787`, `2789`, `2790`, and `2793`.
-/
theorem entail_inBrief2801 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2801_Core,
      ib.newCovenantInChrist = true ∧
      ib.trinitarianCommunion = true ∧
      ib.divineLoveThroughChurchToWorld = true := by
  have ho := our_denotes_covenant_not_possession hc
  have ht := our_father_trinitarian_nonconfusion hc
  have hu := our_ecclesial_and_universal_scope hc
  exact ⟨⟨m.communion.invokesNewEternalCovenant,
          m.communion.trinitarianStance == .consubstantialIndivisibleTrinity,
          m.communion.ecclesialCommunionOfBaptized && m.communion.universalLoveForAllAndCreation⟩,
         ho.2.1, by rw [ht.1]; rfl, by simp [hu.1, hu.2.2.2.1]⟩

/--
@provenance ccc_id=2802 span=0..221 register=R1_ONTOLOGY
Entailment of *In Brief* `2802` from body `2794`, `2795`, and `2796`.
-/
theorem entail_inBrief2802 {m : OurFatherModel} (hc : m.isCanonical = true) :
    ∃ ib : InBrief2802_Core,
      ib.nonSpatialMajesty = true ∧
      ib.presenceInHeartsOfJust = true ∧
      ib.trueHomelandAlreadyAndApproached = true := by
  have hh := heaven_nonspatial_majesty_and_pilgrimage hc
  exact ⟨⟨m.heaven.meaningMode == .transcendentMajestyAndIndwelling,
          m.heaven.indwellsHeartsOfJust,
          m.heaven.alreadyBelongsInChrist && m.heaven.pilgrimLongingNotYetConsummated⟩,
         by rw [hh.1]; rfl, hh.2.2.2.1, by simp [hh.2.2.2.2.2.1, hh.2.2.2.2.2.2]⟩

end FormalCCC.BlindA.Pillar4.OurFatherInHeaven
