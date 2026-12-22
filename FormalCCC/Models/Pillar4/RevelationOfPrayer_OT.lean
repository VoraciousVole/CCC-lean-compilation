import FormalCCC.Kernel
import FormalCCC.Structure.Pillar4
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT
import FormalCCC.ImplicitPremises.Pillar4.RevelationOfPrayer_OT
import FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B71` bridge instantiation,
and `= rfl` projection theorems for Pillar 4 Cluster `P4_01_RevelationOfPrayer_OT`
(`CCC 2558..2597`, Tier 3, `WIT-2480..2482`).

Verifies:
1. All three top-level structures declared in
   `FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT`
   (`CanonicalRevelationOfPrayerOTModel`, `CanonicalRevelationOfPrayerOTBody`,
   `RevelationOfPrayerOTInBriefPredicates`) are instantiated directly over `Ω₀`
   (`T2-F12-05`).
2. All 18 shared `Ω₀` singletons (`trinity`, `creator`, `creature`,
   `primaryCausality`, `creationGoodness`, `analogical`, `privatio`, `humanNature`,
   `hypostaticUnion`, `ecclesial`, `eschatology`, `grace`, `life`, `cooperation`,
   `prayerMediation`, `prayerTaxonomy`, `filialPetitionOrder`, `prayerPerseverance`),
   plus `Person`, `PrayerAct`, and `toKernelPrayerAct`, project directly from `Ω₀`
   by `= rfl`.
3. All eight `B71` `implicit-premise` bridges (`IP-2480..IP-2487`) are instantiated
   to entail `inBrief2590_target..inBrief2597_target`, alongside cross-cluster bridges
   `IP-2488..IP-2489` and lossless `BlindA` projections.
4. Three strict non-triviality witnesses (`WIT-2480..WIT-2482`) establish distinct
   divine hypostases, distinct prayer stances/sources/loci, multi-state `Ω₀.Person`
   and `Ω₀.PrayerAct` separation, and `B71` structural alignment.

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar4.RevelationOfPrayer_OT

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT
open FormalCCC.ImplicitPremises.Pillar4.RevelationOfPrayer_OT
open FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT

/-! ## Section 1: Concrete `Ω₀`-Synchronized Samples & `BlindA` Records -/

/-- Baptized adult living in sanctifying grace drawn directly from `Ω₀`. -/
def prayingPersonInGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Pre-baptismal adult candidate bearing contracted original sin. -/
def preBaptismCandidateSample : Ω₀.Person :=
  ⟨.adultConvert, .preBaptismOriginalSin⟩

/-- Baptized adult in mortal sin whose indelible character persists without grace. -/
def lapsedPersonSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedMortalSinCharacterIntact⟩

/-- Concrete humility foundation record for `CCC 2559`. -/
def canonicalHumilityFoundation : HumilityPrayerFoundation :=
  { raisesMindAndHeartToGod := true
    requestsGoodThingsFromGod := true
    stance := .humbleContriteBeggar
    acknowledgesIgnoranceWithoutGrace := true
    readyToReceiveFreeGift := true }

/-- Concrete encounter of divine and human thirst grounded in `Ω₀.grace` (`CCC 2560`). -/
def canonicalEncounterOfThirst : EncounterOfThirst :=
  { grace := Ω₀.grace
    christInitiatesFirst := true
    arisesFromDivineDesire := true
    meetsHumanThirst := true
    precedesHumanAwareness := true
    directedTowardMutualThirst := true }

/-- Concrete petition-as-faith-response record grounded in `canonicalEncounterOfThirst` (`CCC 2561`). -/
def canonicalPetitionResponse : PetitionAsFaithResponse :=
  { encounter := canonicalEncounterOfThirst
    chosenSource := .livingFountainGod
    answersGodsPriorPlea := true
    faithInFreeSalvationPromise := true
    loveForSonsThirst := true }

/-- Concrete whole-person prayer subject animated by the heart (`CCC 2562`). -/
def canonicalWholePersonSubject : WholePersonPrayerSubject :=
  { primarySource := .heart
    wholePersonEngaged := true
    heartNearToGod := true
    verbalWordsPresent := true
    gesturesPresent := true }

/-- Concrete biblical anthropology of the human heart (`CCC 2563`). -/
def canonicalHeartAnthropology : HumanHeartAnthropology :=
  { subject := canonicalWholePersonSubject
    hiddenInteriorDwelling := true
    beyondUnaidedReasonAndOthers := true
    fullyFathomedOnlyBySpirit := true
    deeperThanPsychicDrives := true
    placeOfTruthAndDecision := true
    bearsImageOfGodInRelation := true
    locusOfCovenant := true }

/-! ## Section 2: Concrete `Ω₀` Model & `CanonicalRevelationOfPrayerOTBody` Proof -/

/--
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2559 span=0..459 register=R1_ONTOLOGY
@provenance ccc_id=2560 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2561 span=0..416 register=R1_ONTOLOGY
@provenance ccc_id=2562 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=2563 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2564 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=2565 span=0..663 register=R1_ONTOLOGY
Concrete `CanonicalRevelationOfPrayerOTModel` projecting all 18 shared singletons,
`Person`, `PrayerAct`, and `toKernelPrayerAct` directly from `Ω₀` by `rfl`.
-/
def canonicalRevelationOfPrayerOTModel : CanonicalRevelationOfPrayerOTModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  primaryCausality := Ω₀.primaryCausality
  creationGoodness := Ω₀.creationGoodness
  analogical := Ω₀.analogical
  privatio := Ω₀.privatio
  humanNature := Ω₀.humanNature
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  grace := Ω₀.grace
  life := Ω₀.life
  cooperation := Ω₀.cooperation
  prayerMediation := Ω₀.prayerMediation
  prayerTaxonomy := Ω₀.prayerTaxonomy
  filialPetitionOrder := Ω₀.filialPetitionOrder
  prayerPerseverance := Ω₀.prayerPerseverance
  Person := Ω₀.Person
  prayingPerson := prayingPersonInGraceSample
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personOpenToGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  PrayerAct := Ω₀.PrayerAct
  toKernelPrayerAct := Ω₀.toKernelPrayerAct
  filialPrayerAct := .filialTrustPetitionAct
  presumptuousPrayerAct := .presumptuousPrayerAct
  magicalPrayerAct := .magicalCoercionPrayerAct
  professedInCreed := true
  celebratedInLiturgy := true
  livedInSpiritToFather := true
  vitalPersonalRelationWithGod := true
  humilityFoundation := canonicalHumilityFoundation
  encounterOfThirst := canonicalEncounterOfThirst
  petitionResponse := canonicalPetitionResponse
  heartAnthropology := canonicalHeartAnthropology
  jointActionGodAndMan := true
  springsFromSpiritAndBeliever := true
  whollyDirectedToFather := true
  unitedToSonsHumanWill := true
  habitOfPresenceAndCommunion := true
  unitedToChristByBaptism := true
  extendsThroughoutChurchBody := true
  measuredByChristsLove := true
  universalDesireForGod := true
  godInitiatesCovenantCall := true
  patriarchalNarrativesAnchored := true
  trustInDivineFidelity := true
  perseveranceAssuredVictory := true
  mosesAnswersGodsInitiative := true
  mosesPrefiguresChristMediator := true
  arkAndTemplePresence := true
  davidAndProphetsGuidance := true
  callsToHeartConversion := true
  elijahZealousIntercession := true
  psalterAnchored := true
  inseparablePersonalAndCommunal := true
  recallsPastAwaitsMessiah := true
  psalmsFulfilledInChrist := true
  permanentEcclesialElement := true
  suitableAcrossTimesAndConditions := true
  inBrief2590_target :=
    canonicalHumilityFoundation.raisesMindAndHeartToGod = true ∧
    canonicalHumilityFoundation.stance ≠ .pridefulSelfReliance
  inBrief2591_target :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  inBrief2592_target :=
    canonicalPetitionResponse.chosenSource ≠ .selfHewnBrokenCistern
  inBrief2593_target :=
    Ω₀.prayerMediation.addresseePerson ≠ Ω₀.prayerMediation.mediatingPerson
  inBrief2594_target :=
    canonicalHeartAnthropology.subject.primarySource ≠ .externalWordsOrGestures
  inBrief2595_target :=
    canonicalHeartAnthropology.locusOfCovenant = true
  inBrief2596_target :=
    CanonicalPrayerAct.filialTrustPetitionAct ≠ CanonicalPrayerAct.presumptuousPrayerAct
  inBrief2597_target :=
    (Ω₀.toKernelPrayerAct .filialTrustPetitionAct).evaluateObjective = .morallyGood

/--
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2564 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=2565 span=0..663 register=R1_ONTOLOGY
Proof that `canonicalRevelationOfPrayerOTModel` satisfies every constraint of
`CanonicalRevelationOfPrayerOTBody`.
-/
theorem canonicalRevelationOfPrayerOTBody :
    CanonicalRevelationOfPrayerOTBody canonicalRevelationOfPrayerOTModel where
  creatorCanonical := ⟨rfl, rfl, rfl⟩
  creatureFinite := rfl
  primaryCausalityCreatorAligned := Ω₀_primaryCausality_creator
  creationGoodnessAligned := Ω₀_creationGoodness_primaryCause
  humanNatureAligned := Ω₀_humanNature_creatureProfile
  hypostaticTrinityAligned := Ω₀_hypostaticUnion_trinity
  prayerMediationTrinityAligned := Ω₀_prayerMediation_trinity
  prayerMediationGraceAligned := Ω₀_prayerMediation_grace
  prayerMediationCanonical := rfl
  prayerTaxonomyCanonical := rfl
  filialPetitionOrderCanonical := rfl
  prayerPerseveranceCanonical := rfl
  prayerNoHeresy := Ω₀_prayer_no_heresy
  graceCooperationActive := ⟨rfl, rfl⟩
  supernaturalLifeActive := ⟨rfl, rfl⟩
  personLiving := rfl
  personBaptized := rfl
  personInGrace := rfl
  personOpen := rfl
  distinctPrayerActs := ⟨(by intro h; cases h), (by intro h; cases h)⟩
  filialActGood := rfl
  presumptuousActEvil := rfl
  magicalActEvil := rfl
  professedInCreed_ok := rfl
  celebratedInLiturgy_ok := rfl
  livedInSpiritToFather_ok := rfl
  vitalPersonalRelation_ok := rfl
  humilityCanonical := rfl
  encounterCanonical := rfl
  petitionCanonical := rfl
  petitionEncounterAligned := rfl
  heartCanonical := rfl
  jointAction_ok := rfl
  springsFromSpirit_ok := rfl
  whollyDirectedToFather_ok := rfl
  unitedToSonsWill_ok := rfl
  habitOfPresence_ok := rfl
  unitedToChristByBaptism_ok := rfl
  extendsThroughoutChurch_ok := rfl
  measuredByChristsLove_ok := rfl
  universalDesire_ok := rfl
  godInitiatesCall_ok := rfl
  patriarchalAnchored_ok := rfl
  trustFidelity_ok := rfl
  perseveranceVictory_ok := rfl
  mosesInitiative_ok := rfl
  mosesTypology_ok := rfl
  arkTemple_ok := rfl
  davidProphets_ok := rfl
  heartConversion_ok := rfl
  elijahIntercession_ok := rfl
  psalterAnchored_ok := rfl
  personalCommunal_ok := rfl
  pastAndMessiah_ok := rfl
  psalmsFulfilled_ok := rfl
  permanentEcclesial_ok := rfl
  suitableAllTimes_ok := rfl

/-! ## Section 3: `B71` *In Brief* Bridge Instantiation (`IP-2480..IP-2487`) -/

/--
@provenance ccc_id=2590 span=0..152 register=R4_PASTORAL
@provenance ccc_id=2597 span=0..165 register=R4_PASTORAL
Concrete instantiation of `RevelationOfPrayerOTInBriefPredicates` over
`canonicalRevelationOfPrayerOTModel`, supplying all eight `B71` bridges.
-/
theorem canonicalRevelationOfPrayerOTInBriefPredicates :
    RevelationOfPrayerOTInBriefPredicates canonicalRevelationOfPrayerOTModel where
  ip2480 :=
    { humilityDefinitionEntailsSummary := fun _ =>
        ⟨rfl, by intro h; cases h⟩ }
  ip2481 :=
    { universalCallEntailsReciprocalHistory := fun _ _ =>
        creator_ne_creature Ω₀.creator Ω₀.creature }
  ip2482 :=
    { narrativesSynthesizeFaithCombat := fun _ _ _ =>
        by intro h; cases h }
  ip2483 :=
    { exodusIntercessionPrefiguresChrist := fun _ _ =>
        Ω₀.prayerMediation.distinctHypostaticRoles.1 }
  ip2484 :=
    { dwellingAndLeadershipUnify := fun _ _ =>
        by intro h; cases h }
  ip2485 :=
    { conversionAndIntercessionFuse := fun _ _ => rfl }
  ip2486 :=
    { psalmsAbstractToPolarityAndSpan := fun _ _ _ =>
        by intro h; cases h }
  ip2487 :=
    { christologicalFulfillmentGroundsUniversality := fun _ _ _ => rfl }

/-- All eight `B71` *In Brief* target propositions follow from `Body` plus the explicit bridges. -/
theorem revelationOfPrayerOT_inBrief_entailed :
    canonicalRevelationOfPrayerOTModel.inBrief2590_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2591_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2592_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2593_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2594_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2595_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2596_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2597_target :=
  body_entails_revelationOfPrayerOT_inBrief
    canonicalRevelationOfPrayerOTModel
    canonicalRevelationOfPrayerOTBody
    canonicalRevelationOfPrayerOTInBriefPredicates

/-! ## Section 4: Exact `= rfl` `Ω₀` Projection & Cross-Cluster Bridge Theorems -/

/-- Exact `= rfl` projection of all 18 shared singletons, `Person`, and `PrayerAct` from `Ω₀`. -/
theorem revelationOfPrayerOT_projects_omega0_rfl :
    canonicalRevelationOfPrayerOTModel.trinity = Ω₀.trinity ∧
    canonicalRevelationOfPrayerOTModel.creator = Ω₀.creator ∧
    canonicalRevelationOfPrayerOTModel.creature = Ω₀.creature ∧
    canonicalRevelationOfPrayerOTModel.primaryCausality = Ω₀.primaryCausality ∧
    canonicalRevelationOfPrayerOTModel.creationGoodness = Ω₀.creationGoodness ∧
    canonicalRevelationOfPrayerOTModel.analogical = Ω₀.analogical ∧
    canonicalRevelationOfPrayerOTModel.privatio = Ω₀.privatio ∧
    canonicalRevelationOfPrayerOTModel.humanNature = Ω₀.humanNature ∧
    canonicalRevelationOfPrayerOTModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalRevelationOfPrayerOTModel.ecclesial = Ω₀.ecclesial ∧
    canonicalRevelationOfPrayerOTModel.eschatology = Ω₀.eschatology ∧
    canonicalRevelationOfPrayerOTModel.grace = Ω₀.grace ∧
    canonicalRevelationOfPrayerOTModel.life = Ω₀.life ∧
    canonicalRevelationOfPrayerOTModel.cooperation = Ω₀.cooperation ∧
    canonicalRevelationOfPrayerOTModel.prayerMediation = Ω₀.prayerMediation ∧
    canonicalRevelationOfPrayerOTModel.prayerTaxonomy = Ω₀.prayerTaxonomy ∧
    canonicalRevelationOfPrayerOTModel.filialPetitionOrder = Ω₀.filialPetitionOrder ∧
    canonicalRevelationOfPrayerOTModel.prayerPerseverance = Ω₀.prayerPerseverance ∧
    canonicalRevelationOfPrayerOTModel.Person = Ω₀.Person ∧
    canonicalRevelationOfPrayerOTModel.PrayerAct = Ω₀.PrayerAct ∧
    canonicalRevelationOfPrayerOTModel.toKernelPrayerAct = Ω₀.toKernelPrayerAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

/-- Exercises cross-cluster bridges `IP-2488`, `IP-2489`, and lossless `BlindA` soundness. -/
theorem revelationOfPrayerOT_blindA_and_bridges_verified :
    IP2488_TrinitarianCovenantPrayerMediationBridge
      Ω₀.prayerMediation Ω₀.trinity Ω₀.grace Ω₀.cooperation Ω₀.life ∧
    IP2489_HeartAnthropologyToPrayerActBridge
      Ω₀.PrayerAct Ω₀.toKernelPrayerAct
      .filialTrustPetitionAct .presumptuousPrayerAct .magicalCoercionPrayerAct
      Ω₀.prayerTaxonomy ∧
    (canonical_to_blindA_newCovenant canonicalRevelationOfPrayerOTModel).unitedToChristByBaptism = true ∧
    (canonical_to_blindA_newCovenant canonicalRevelationOfPrayerOTModel).extendsThroughoutChurchBody = true := by
  have hb := canonical_to_blindA_sound
    canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody
  exact ⟨cross_cluster_trinitarian_covenant_bridge
           canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody,
         cross_cluster_heart_and_prayer_act_bridge
           canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody,
         hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-2480..2482`) -/

/--
@non_trivial_witness id=WIT-2480 register=R1_ONTOLOGY
Proves non-degeneracy of Trinitarian prayer mediation, Creator-creature distinction,
humility stance separation, living-water vs. broken-cistern separation, and interior
heart vs. external gesture separation on `canonicalRevelationOfPrayerOTModel`.
-/
theorem witness_p401_mediation_stance_source_and_heart_distinct :
    canonicalRevelationOfPrayerOTModel.prayerMediation.addresseePerson ≠
      canonicalRevelationOfPrayerOTModel.prayerMediation.mediatingPerson ∧
    canonicalRevelationOfPrayerOTModel.prayerMediation.mediatingPerson ≠
      canonicalRevelationOfPrayerOTModel.prayerMediation.indwellingPerson ∧
    DomainSubject.divine canonicalRevelationOfPrayerOTModel.creator ≠
      DomainSubject.creature canonicalRevelationOfPrayerOTModel.creature ∧
    canonicalRevelationOfPrayerOTModel.humilityFoundation.stance ≠
      .pridefulSelfReliance ∧
    canonicalRevelationOfPrayerOTModel.petitionResponse.chosenSource ≠
      .selfHewnBrokenCistern ∧
    canonicalRevelationOfPrayerOTModel.heartAnthropology.subject.primarySource ≠
      .externalWordsOrGestures ∧
    evaluatePrayerHeresy
      canonicalRevelationOfPrayerOTModel.prayerMediation
      canonicalRevelationOfPrayerOTModel.filialPetitionOrder
      canonicalRevelationOfPrayerOTModel.prayerPerseverance = none := by
  have hmed := body_mediation_rejects_heresy
    canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody
  have hbs := canonical_to_blindA_sound
    canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody
  refine ⟨Ω₀.prayerMediation.distinctHypostaticRoles.1,
    Ω₀.prayerMediation.distinctHypostaticRoles.2.1,
    body_creator_creature_distinct canonicalRevelationOfPrayerOTModel,
    hbs.1, hbs.2.1, ?_, hmed.2.2.2.2.2⟩
  intro h; cases h

/--
@non_trivial_witness id=WIT-2481 register=R1_ONTOLOGY
Proves three-state separation on `Ω₀.Person` sharing the identical `.adultConvert`
identity alongside three-way `Ω₀.PrayerAct` separation and opposite objective moral
evaluations (`morallyGood` vs. `morallyEvil`).
-/
theorem witness_p401_omega0_persons_and_prayer_acts_distinct :
    prayingPersonInGraceSample ≠ preBaptismCandidateSample ∧
    prayingPersonInGraceSample ≠ lapsedPersonSample ∧
    preBaptismCandidateSample ≠ lapsedPersonSample ∧
    prayingPersonInGraceSample.id = preBaptismCandidateSample.id ∧
    prayingPersonInGraceSample.id = lapsedPersonSample.id ∧
    (Ω₀.personLedger prayingPersonInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger lapsedPersonSample).hasSanctifyingGrace = false ∧
    canonicalRevelationOfPrayerOTModel.filialPrayerAct ≠
      canonicalRevelationOfPrayerOTModel.presumptuousPrayerAct ∧
    canonicalRevelationOfPrayerOTModel.filialPrayerAct ≠
      canonicalRevelationOfPrayerOTModel.magicalPrayerAct ∧
    (Ω₀.toKernelPrayerAct .filialTrustPetitionAct).evaluateObjective ≠
      (Ω₀.toKernelPrayerAct .magicalCoercionPrayerAct).evaluateObjective := by
  have hsep := body_prayer_acts_separated
    canonicalRevelationOfPrayerOTModel canonicalRevelationOfPrayerOTBody
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, hsep.2.2.2⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-2482 register=R4_PASTORAL
Confirms `B71` block integrity (`22` body vs. `8` *In Brief* IDs), `32` `R4_PASTORAL`
anchors, and non-vacuous action separation paired with full `B71` bridge entailments.
-/
theorem witness_p401_b71_structure_and_inBrief_separation :
    inBriefBlock_71.bodyIds.length ≠ inBriefBlock_71.inBriefIds.length ∧
    allP401PastoralAnchors.length ≠ inBriefB71Anchors.length ∧
    canonicalRevelationOfPrayerOTModel.filialPrayerAct ≠
      canonicalRevelationOfPrayerOTModel.magicalPrayerAct ∧
    inBriefBlock_71.bodyIds.length = 22 ∧
    inBriefBlock_71.inBriefIds.length = 8 ∧
    allP401PastoralAnchors.length = 32 ∧
    canonicalRevelationOfPrayerOTModel.inBrief2590_target ∧
    canonicalRevelationOfPrayerOTModel.inBrief2597_target := by
  have halign := adjudicated_inBriefBlock_B71_aligned
  have hpast := adjudicated_all_thirtytwo_r4_pastoral_anchors_verified
  have hent := revelationOfPrayerOT_inBrief_entailed
  have hblen : inBriefBlock_71.bodyIds.length = 22 := by
    rw [halign.2.2.2.2.2.1]; rfl
  have hilen : inBriefBlock_71.inBriefIds.length = 8 := by
    rw [halign.2.2.2.2.2.2.1]; rfl
  refine ⟨?_, ?_, ?_, hblen, hilen, hpast.1, hent.1, hent.2.2.2.2.2.2.2⟩
  · rw [hblen, hilen]; intro h; cases h
  · rw [hpast.1, hpast.2.2.2.2.2.2.1]; intro h; cases h
  · intro h; cases h

end FormalCCC.Models.Pillar4.RevelationOfPrayer_OT
