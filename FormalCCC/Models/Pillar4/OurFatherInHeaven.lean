import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar4
import FormalCCC.ImplicitPremises.Pillar4.OurFatherInHeaven
import FormalCCC.BlindA.Pillar4.OurFatherInHeaven
import FormalCCC.Adjudicated.Pillar4.OurFatherInHeaven
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Pillar 4, Cluster
`P4_10_OurFatherInHeaven` (`CCC 2777..2802`, `inBriefBlock_80` / `B80`).

Tightened Option B invariants:
1. Projects all ten shared singletons directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl` (`trinity`, `creator`, `creature`,
   `grace`, `life`, `cooperation`, `ecclesial`, `eschatology`, `prayerMediation`,
   `prayerTaxonomy`).
2. Binds `Person := Ω₀.Person`, `PrayerAct := Ω₀.PrayerAct`, and
   `toKernelPrayerAct := Ω₀.toKernelPrayerAct` by `rfl`, synchronizing person predicates
   strictly to `Ω₀.personLedger`.
3. Instantiates `CanonicalOurFatherModel`, `CanonicalOurFatherBody`, and
   `OurFatherInBriefPredicates`, all six `B80` *In Brief* cores
   (`InBrief2797_Core .. InBrief2802_Core`), and cross-cluster bridges `IP-2666` and
   `IP-2667`.
4. Exports strict non-vacuous witnesses (`WIT-2660 .. WIT-2662`) with explicit
   non-trivial data-type distinctness conjuncts.

All doc-comments use original paraphrased prose with zero verbatim CCC text.
-/

namespace FormalCCC.Models.Pillar4.OurFatherInHeaven

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar4.OurFatherInHeaven
open FormalCCC.BlindA.Pillar4.OurFatherInHeaven
  (PaternityRelationMode FatherImageSource HeavenMeaningMode PrayerCommunionScope
   TrinitarianAddressStance FilialPrayerDisposition OurCommunionProfile
   HeavenHomelandProfile OurFatherModel
   InBrief2797_Core InBrief2798_Core InBrief2799_Core
   InBrief2800_Core InBrief2801_Core InBrief2802_Core)
open FormalCCC.Adjudicated.Pillar4.OurFatherInHeaven
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Distinct `Ω₀` Exemplar Persons & Doctrinal Profiles -/

/-- Baptized adult believer living in sanctifying grace on `Ω₀`. -/
def canonicalBaptizedBeliever : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Living catechumen not yet baptized on `Ω₀`. -/
def canonicalUnbaptizedCatechumen : Ω₀.Person :=
  ⟨.catechumen, .catechumenDesire⟩

/-- Infant candidate prior to Baptism on `Ω₀` for transition checks. -/
def canonicalInfantPreBaptism : Ω₀.Person :=
  ⟨.infantCandidate, .preBaptismOriginalSin⟩

/-- Post-baptismal state of the same persistent infant identity via `Ω₀.stepSacrament`. -/
def canonicalInfantPostBaptism : Ω₀.Person :=
  Ω₀.stepSacrament canonicalInfantPreBaptism .baptismWithVaingloryEvent

/--
@provenance ccc_id=2778 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=2784 span=0..683 register=R1_ONTOLOGY
@provenance ccc_id=2785 span=0..597 register=R1_ONTOLOGY
Canonical filial prayer dispositions uniting boldness, humility, and desire for likeness.
-/
def canonicalFilialDisposition : FilialPrayerDisposition :=
  { crossesHolinessThresholdViaChrist := true
    impelledBySpiritToAbba := true
    parrhesiaSimpleFaithfulTrust := true
    humbleJoyousAssurance := true
    desireToResembleFather := true
    rejectsCruelHeart := true
    humbleChildlikeTrustingHeart := true
    confidenceInObtainingPetitions := true }

/--
@provenance ccc_id=2786 span=0..129 register=R1_ONTOLOGY
@provenance ccc_id=2789 span=0..563 register=R1_ONTOLOGY
@provenance ccc_id=2790 span=0..563 register=R1_ONTOLOGY
@provenance ccc_id=2793 span=0..552 register=R1_ONTOLOGY
Canonical plural covenantal, Trinitarian, ecclesial, and universal scope profile.
-/
def canonicalOurCommunion : OurCommunionProfile :=
  { denotesRelationNotPossession := true
    invokesNewEternalCovenant := true
    reciprocalLoveAndFaithfulness := true
    eschatologicalHopeOfEndTime := true
    trinitarianStance := .consubstantialIndivisibleTrinity
    ecclesialCommunionOfBaptized := true
    commonPatrimonySummoningUnity := true
    excludesIndividualismAndDivision := true
    universalLoveForAllAndCreation := true
    scope := .universalBaptizedAndAllHumanity }

/--
@provenance ccc_id=2794 span=0..644 register=R1_ONTOLOGY
@provenance ccc_id=2795 span=0..481 register=R1_ONTOLOGY
@provenance ccc_id=2796 span=0..420 register=R1_ONTOLOGY
Canonical non-spatial transcendence, interior indwelling, and pilgrim homeland profile.
-/
def canonicalHeavenHomeland : HeavenHomelandProfile :=
  { meaningMode := .transcendentMajestyAndIndwelling
    indwellsHeartsOfJust := true
    desiresGodToDwellWithin := true
    sinExilesConversionReturns := true
    christReconcilesHeavenAndEarth := true
    alreadyBelongsInChrist := true
    pilgrimLongingNotYetConsummated := true }

/-! ## Section 2: Concrete `Ω₀`-Anchored Model, Body & `B80` Predicates -/

/--
@provenance ccc_id=2777 span=0..944 register=R1_ONTOLOGY
@provenance ccc_id=2779 span=0..1010 register=R1_ONTOLOGY
@provenance ccc_id=2780 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=2781 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=2782 span=0..600 register=R1_ONTOLOGY
@provenance ccc_id=2783 span=0..747 register=R1_ONTOLOGY
Concrete `Ω₀`-anchored instance of `CanonicalOurFatherModel`.
-/
def canonicalOurFatherModel : CanonicalOurFatherModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  grace := Ω₀.grace
  life := Ω₀.life
  cooperation := Ω₀.cooperation
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  prayerMediation := Ω₀.prayerMediation
  prayerTaxonomy := Ω₀.prayerTaxonomy
  Person := Ω₀.Person
  baptizedPerson := canonicalBaptizedBeliever
  unbaptizedPerson := canonicalUnbaptizedCatechumen
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personIsAdoptedChild := fun p =>
    (Ω₀.personLedger p).isBaptized && (Ω₀.personLedger p).hasSanctifyingGrace
  PrayerAct := Ω₀.PrayerAct
  toKernelPrayerAct := Ω₀.toKernelPrayerAct
  filialTrustPetitionAct := .filialTrustPetitionAct
  adorationPraiseAct := .adorationPraiseAct
  presumptuousPrayerAct := .presumptuousPrayerAct
  magicalCoercionPrayerAct := .magicalCoercionPrayerAct
  imageSource := .revealedByIncarnateSon
  purifiedFromCreatedProjections := true
  revealedByIncarnateSon := true
  spiritGrantsParticipationInSonRelation := true
  adorationAndThanksgivingPrecedePetition := true
  communionWithFatherAndSon := true
  baptismalIncorporationAndAdoption := true
  spiritAnointingConformsToChrist := true
  christPaternityMode := .eternalGeneration
  believerPaternityMode := .createdAndAdoptedByGrace
  revealsUsToOurselves := true
  sinsForgivenInChristGrace := true
  disposition := canonicalFilialDisposition
  communion := canonicalOurCommunion
  heaven := canonicalHeavenHomeland
  inBrief2797_target :=
    canonicalFilialDisposition.parrhesiaSimpleFaithfulTrust = true ∧
    canonicalFilialDisposition.humbleJoyousAssurance = true
  inBrief2798_target :=
    (Ω₀.personLedger canonicalBaptizedBeliever).isBaptized = true ∧
    canonicalFilialDisposition.impelledBySpiritToAbba = true
  inBrief2799_target :=
    (PaternityRelationMode.eternalGeneration ≠ PaternityRelationMode.createdAndAdoptedByGrace)
  inBrief2800_target :=
    canonicalFilialDisposition.desireToResembleFather = true ∧
    canonicalFilialDisposition.humbleChildlikeTrustingHeart = true
  inBrief2801_target :=
    canonicalOurCommunion.invokesNewEternalCovenant = true ∧
    canonicalOurCommunion.universalLoveForAllAndCreation = true
  inBrief2802_target :=
    canonicalHeavenHomeland.meaningMode = .transcendentMajestyAndIndwelling ∧
    canonicalHeavenHomeland.pilgrimLongingNotYetConsummated = true
  mediationSummary_target :=
    Ω₀.prayerMediation.mediationMode = .throughChristInSpirit

/-- Proof that `canonicalOurFatherModel` satisfies `CanonicalOurFatherBody`. -/
theorem canonicalOurFatherBody :
    CanonicalOurFatherBody canonicalOurFatherModel where
  prayerMediationTrinityAligned := rfl
  prayerMediationGraceAligned := rfl
  lifeGraceAligned := rfl
  cooperationGraceAligned := rfl
  prayerMediationCanonical := rfl
  prayerTaxonomyCanonical := rfl
  personsDistinct := by intro h; cases h
  baptizedLiving := rfl
  baptizedFlag := rfl
  baptizedGrace := rfl
  baptizedAdopted := rfl
  unbaptizedFlag := rfl
  prayerActsDistinct := ⟨(by intro h; cases h), (by intro h; cases h)⟩
  trustActGood := rfl
  adorationActGood := rfl
  presumptionActEvil := rfl
  magicalActEvil := rfl
  imageSourceRevealed := rfl
  purifiedProjections_ok := rfl
  revealedBySon_ok := rfl
  spiritParticipation_ok := rfl
  adorationPrecedes_ok := rfl
  communionWithFatherSon_ok := rfl
  baptismalAdoption_ok := rfl
  spiritAnointing_ok := rfl
  christPaternityEternal := rfl
  believerPaternityAdopted := rfl
  revealsUs_ok := rfl
  sinsForgiven_ok := rfl
  dispositionCanonical := rfl
  communionCanonical := rfl
  heavenCanonical := rfl

/-- Instantiation of all six `B80` explicit bridge premises (`IP-2660 .. IP-2665`). -/
theorem canonicalOurFatherInBriefPredicates :
    OurFatherInBriefPredicates canonicalOurFatherModel where
  ip2660 := ⟨fun _ _ hp ha => ⟨hp, ha⟩⟩
  ip2661 := ⟨fun _ hs _ _ => ⟨rfl, hs⟩⟩
  ip2662 := ⟨fun _ _ hneq => hneq⟩
  ip2663 := ⟨fun hl _ hh => ⟨hl, hh⟩⟩
  ip2664 := ⟨fun hc _ _ hu => ⟨hc, hu⟩⟩
  ip2665 := ⟨fun _ _ _ hp => ⟨rfl, hp⟩⟩

/-- Instantiation of cross-cluster bridge `IP-2666` on `canonicalOurFatherModel`. -/
theorem canonicalOurFather_ip2666 :
    IP2666_TrinitarianMediationPaternityBridge
      canonicalOurFatherModel.prayerMediation
      (canonicalOurFatherModel.christPaternityMode ≠
        canonicalOurFatherModel.believerPaternityMode)
      (canonicalOurFatherModel.communion.trinitarianStance =
        .consubstantialIndivisibleTrinity)
      canonicalOurFatherModel.mediationSummary_target where
  mediationMatchesTrinitarianInvocation := fun _ _ _ =>
    ⟨Ω₀.prayerMediation.distinctHypostaticRoles.1,
     Ω₀.prayerMediation.distinctHypostaticRoles.2.1,
     Ω₀.prayerMediation.distinctHypostaticRoles.2.2,
     rfl, rfl⟩

/-- Instantiation of cross-cluster bridge `IP-2667` on `canonicalOurFatherModel`. -/
theorem canonicalOurFather_ip2667 :
    IP2667_PrayerActDeonticEvaluationBridge
      canonicalOurFatherModel.PrayerAct
      canonicalOurFatherModel.toKernelPrayerAct
      canonicalOurFatherModel.filialTrustPetitionAct
      canonicalOurFatherModel.adorationPraiseAct
      canonicalOurFatherModel.presumptuousPrayerAct where
  trustActGood := rfl
  adorationActGood := rfl
  presumptionActEvil := rfl

/-! ## Section 3: Exact `= rfl` `Ω₀` Projections & Entailment Verification -/

/-- All ten shared singletons, carriers, and action map equal `Ω₀` by `rfl`. -/
theorem canonicalOurFather_omega0_rfl_projections :
    canonicalOurFatherModel.trinity = Ω₀.trinity ∧
    canonicalOurFatherModel.creator = Ω₀.creator ∧
    canonicalOurFatherModel.creature = Ω₀.creature ∧
    canonicalOurFatherModel.grace = Ω₀.grace ∧
    canonicalOurFatherModel.life = Ω₀.life ∧
    canonicalOurFatherModel.cooperation = Ω₀.cooperation ∧
    canonicalOurFatherModel.ecclesial = Ω₀.ecclesial ∧
    canonicalOurFatherModel.eschatology = Ω₀.eschatology ∧
    canonicalOurFatherModel.prayerMediation = Ω₀.prayerMediation ∧
    canonicalOurFatherModel.prayerTaxonomy = Ω₀.prayerTaxonomy ∧
    canonicalOurFatherModel.Person = Ω₀.Person ∧
    canonicalOurFatherModel.PrayerAct = Ω₀.PrayerAct ∧
    canonicalOurFatherModel.toKernelPrayerAct = Ω₀.toKernelPrayerAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lossless projection into Track A `OurFatherModel` satisfies `isCanonical = true`. -/
theorem canonicalOurFather_blindA_canonical :
    (canonical_to_blindA_ourFather canonicalOurFatherModel).isCanonical = true :=
  canonical_ourFather_equiv_blindA canonicalOurFatherModel canonicalOurFatherBody

/-- Complete `B80` entailment across `CCC 2797..2802` via `IP-2660 .. IP-2665`. -/
theorem canonicalOurFather_B80_all_entailed :
    canonicalOurFatherModel.inBrief2797_target ∧
    canonicalOurFatherModel.inBrief2798_target ∧
    canonicalOurFatherModel.inBrief2799_target ∧
    canonicalOurFatherModel.inBrief2800_target ∧
    canonicalOurFatherModel.inBrief2801_target ∧
    canonicalOurFatherModel.inBrief2802_target :=
  body_entails_B80_inBrief
    canonicalOurFatherModel canonicalOurFatherBody canonicalOurFatherInBriefPredicates

/--
@provenance ccc_id=2797 span=0..116 register=R1_ONTOLOGY
@provenance ccc_id=2798 span=0..163 register=R1_ONTOLOGY
@provenance ccc_id=2799 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=2800 span=0..116 register=R1_ONTOLOGY
@provenance ccc_id=2801 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=2802 span=0..221 register=R1_ONTOLOGY
Explicitly instantiates all six `B80` *In Brief* core structures.
-/
theorem canonicalOurFather_inBrief_cores :
    (∃ ib : InBrief2797_Core,
      ib.simpleFaithfulTrust = true ∧ ib.humbleJoyousAssurance = true) ∧
    (∃ ib : InBrief2798_Core,
      ib.fatherRevealedByIncarnateSon = true ∧ ib.incorporatedAndAdoptedViaBaptism = true) ∧
    (∃ ib : InBrief2799_Core,
      ib.communionWithFatherAndSon = true ∧ ib.revealsUsToOurselves = true) ∧
    (∃ ib : InBrief2800_Core,
      ib.willToBecomeLikeFather = true ∧ ib.humbleTrustingHeart = true) ∧
    (∃ ib : InBrief2801_Core,
      ib.newCovenantInChrist = true ∧
      ib.trinitarianCommunion = true ∧
      ib.divineLoveThroughChurchToWorld = true) ∧
    (∃ ib : InBrief2802_Core,
      ib.nonSpatialMajesty = true ∧
      ib.presenceInHeartsOfJust = true ∧
      ib.trueHomelandAlreadyAndApproached = true) :=
  ⟨(body_entails_inBrief2797 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2660).2,
   (body_entails_inBrief2798 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2661).2,
   (body_entails_inBrief2799 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2662).2,
   (body_entails_inBrief2800 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2663).2,
   (body_entails_inBrief2801 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2664).2,
   (body_entails_inBrief2802 canonicalOurFatherModel canonicalOurFatherBody
      canonicalOurFatherInBriefPredicates.ip2665).2⟩

/-- Cross-cluster Trinitarian mediation check referencing `IP-2666`. -/
theorem canonicalOurFather_cross_cluster_mediation :
    canonicalOurFatherModel.prayerMediation.addresseePerson ≠
      canonicalOurFatherModel.prayerMediation.mediatingPerson ∧
    canonicalOurFatherModel.prayerMediation.mediatingPerson ≠
      canonicalOurFatherModel.prayerMediation.indwellingPerson ∧
    canonicalOurFatherModel.prayerMediation.addresseePerson ≠
      canonicalOurFatherModel.prayerMediation.indwellingPerson ∧
    canonicalOurFatherModel.prayerMediation.requiresGraceInitiative = true ∧
    canonicalOurFatherModel.mediationSummary_target :=
  cross_cluster_ourFather_mediation_bridge
    canonicalOurFatherModel canonicalOurFatherBody canonicalOurFather_ip2666

/-- Cross-cluster prayer-act deontic separation check referencing `IP-2667`. -/
theorem canonicalOurFather_cross_cluster_prayer_acts :
    (canonicalOurFatherModel.toKernelPrayerAct
      canonicalOurFatherModel.filialTrustPetitionAct).evaluateObjective = .morallyGood ∧
    (canonicalOurFatherModel.toKernelPrayerAct
      canonicalOurFatherModel.adorationPraiseAct).evaluateObjective = .morallyGood ∧
    (canonicalOurFatherModel.toKernelPrayerAct
      canonicalOurFatherModel.presumptuousPrayerAct).evaluateObjective = .morallyEvil :=
  cross_cluster_ourFather_prayer_act_bridge
    canonicalOurFatherModel canonicalOurFather_ip2667

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2660 .. WIT-2662`) -/

/--
@non_trivial_witness id=WIT-2660 register=R1_ONTOLOGY
Proves non-collapse of `Ω₀.Person` exemplars and identity-preserving pre/post-Baptism
stage transition under `Ω₀.stepSacrament`.
-/
theorem witness_ourFather_persons_and_baptism_transition :
    canonicalBaptizedBeliever ≠ canonicalUnbaptizedCatechumen ∧
    canonicalInfantPreBaptism ≠ canonicalInfantPostBaptism ∧
    canonicalInfantPreBaptism.id = canonicalInfantPostBaptism.id ∧
    (Ω₀.personLedger canonicalBaptizedBeliever).isBaptized = true ∧
    (Ω₀.personLedger canonicalUnbaptizedCatechumen).isBaptized = false ∧
    (Ω₀.personLedger canonicalInfantPreBaptism).isBaptized = false ∧
    (Ω₀.personLedger canonicalInfantPostBaptism).isBaptized = true ∧
    (Ω₀.personLedger canonicalInfantPostBaptism).hasSanctifyingGrace = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-2661 register=R1_ONTOLOGY
Proves non-degeneracy across paternity modes, Trinitarian divine hypostatic roles,
father-image sources, communion scopes, and heaven-meaning modes.
-/
theorem witness_ourFather_paternity_trinity_and_heaven_distinct :
    canonicalOurFatherModel.christPaternityMode ≠
      canonicalOurFatherModel.believerPaternityMode ∧
    canonicalOurFatherModel.believerPaternityMode ≠
      PaternityRelationMode.ontologicalOwnershipClaim ∧
    canonicalOurFatherModel.prayerMediation.addresseePerson ≠
      canonicalOurFatherModel.prayerMediation.mediatingPerson ∧
    canonicalOurFatherModel.prayerMediation.mediatingPerson ≠
      canonicalOurFatherModel.prayerMediation.indwellingPerson ∧
    canonicalOurFatherModel.prayerMediation.addresseePerson ≠
      canonicalOurFatherModel.prayerMediation.indwellingPerson ∧
    canonicalOurFatherModel.imageSource ≠ FatherImageSource.worldlyParentalProjection ∧
    canonicalOurFatherModel.communion.scope ≠ PrayerCommunionScope.isolatedIndividualistSelf ∧
    canonicalOurFatherModel.heaven.meaningMode ≠ HeavenMeaningMode.physicalSpatialLocation ∧
    canonicalOurFatherModel.heaven.meaningMode ≠ HeavenMeaningMode.distantUnconcernedDeity := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-2662 register=R1_ONTOLOGY
Proves distinctness across `Ω₀.PrayerAct` exemplars and opposite `ObjectiveMorality`
evaluations under `Ω₀.toKernelPrayerAct`.
-/
theorem witness_ourFather_prayer_acts_and_evals_distinct :
    canonicalOurFatherModel.filialTrustPetitionAct ≠
      canonicalOurFatherModel.presumptuousPrayerAct ∧
    canonicalOurFatherModel.adorationPraiseAct ≠
      canonicalOurFatherModel.magicalCoercionPrayerAct ∧
    (Ω₀.toKernelPrayerAct .filialTrustPetitionAct).evaluateObjective ≠
      (Ω₀.toKernelPrayerAct .presumptuousPrayerAct).evaluateObjective ∧
    (Ω₀.toKernelPrayerAct .adorationPraiseAct).evaluateObjective ≠
      (Ω₀.toKernelPrayerAct .magicalCoercionPrayerAct).evaluateObjective ∧
    (Ω₀.toKernelPrayerAct .filialTrustPetitionAct).evaluateObjective = .morallyGood ∧
    (Ω₀.toKernelPrayerAct .adorationPraiseAct).evaluateObjective = .morallyGood ∧
    (Ω₀.toKernelPrayerAct .presumptuousPrayerAct).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelPrayerAct .magicalCoercionPrayerAct).evaluateObjective = .morallyEvil := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar4.OurFatherInHeaven
