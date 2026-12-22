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
import FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT
import FormalCCC.ImplicitPremises.Pillar4.RevelationOfPrayer_OT

/-!
Adjudicated canonical formalization of Cluster `P4_01_RevelationOfPrayer_OT`
(`CCC 2558..2597`, Tier 3, `dom=R4_PASTORAL`, `inBriefBlock_71` / `B71`):
- Independently verifies and canonicalizes `FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT`
  against `FormalCCC.Kernel.Prayer` and `FormalCCC.Structure.Pillar4` (note:
  `FormalCCC.BlindB.Pillar4.RevelationOfPrayer_OT` was absent from the workspace tree
  at adjudication time, recorded transparently in the handoff `DIV-P4-*` entries).
- Covers all `40 / 40` paragraphs (`8 R1, 0 R2, 0 R3, 32 R4`), verifying primary
  registers, secondary registers (`R1=9, R2=5, R3=7, R4=6`), margin cross-references
  (`39` outgoing, `0` internal), and `inBriefBlock_71` (`B71:2590..2597`) alignment.
- Anchors all `32 / 32` `R4_PASTORAL` paragraphs (`2566..2597`) via `PastoralAnchor`,
  `20` scripturally/liturgically backed `LiturgicalPrayerAnchor`s, `7`
  `TypologicalPrefiguration`s, and `8` `B71` *In Brief* anchors, with zero vacuous
  `True` theorems.
- Keeps `CanonicalRevelationOfPrayerOTModel` completely free of doctrinal proof fields
  and locked booleans so Stage 3 counterfeit `M_heretic` mutants (one-element collapse,
  anti-Trinitarian mediation, Pelagian self-sufficiency, magical coercion, prideful or
  broken-cistern prayer, distant-heart formalism) remain freely inhabited without
  `CanonicalRevelationOfPrayerOTBody`.
- Exposes `Ω₀`-ready shared singletons (`trinity`, `creator`, `creature`,
  `primaryCausality`, `creationGoodness`, `analogical`, `privatio`, `humanNature`,
  `hypostaticUnion`, `ecclesial`, `eschatology`, `grace`, `life`, `cooperation`,
  `prayerMediation`, `prayerTaxonomy`, `filialPetitionOrder`, `prayerPerseverance`),
  `Person`, `PrayerAct`, and `toKernelPrayerAct`.
- Isolates all eight `B71` summary bridges (`IP-2480 .. IP-2487`, explicitly noting the
  `B71.bodyIds = 2568..2589` omission of `2559` and `2566..2567`) plus two cross-cluster
  bridges (`IP-2488`, `IP-2489`) in `FormalCCC.ImplicitPremises.Pillar4.RevelationOfPrayer_OT`.

All comments use original paraphrased prose.
-/

namespace FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar4.RevelationOfPrayer_OT
open FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT
  (MysteryOfFaithIntegration PrayerStance HumilityPrayerFoundation
   EncounterOfThirst WaterSourceKind PetitionAsFaithResponse
   PrayerSubjectSource WholePersonPrayerSubject HumanHeartAnthropology
   CovenantPrayerAction NewCovenantCommunion
   allP401PastoralAnchors p401LiturgicalAnchors otTypologicalPrefigurations
   inBriefB71Anchors)

/-! ## Section 1: Block `B71` Structural Alignment (`CCC 2558..2597`) -/

/--
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2597 span=0..165 register=R4_PASTORAL
Verified cluster descriptor for `P4_01_RevelationOfPrayer_OT` (`CCC 2558..2597`).
-/
def adjClusterRef_P4_01 : ClusterRef :=
  { clusterId := "P4_01_RevelationOfPrayer_OT"
    pillar := 4
    startId := 2558
    endId := 2597
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2597 span=0..165 register=R4_PASTORAL
Ordered slice of all `40` structural nodes (`CCC 2558..2597`) from `p4Chunk00`.
-/
def adjRevelationOfPrayerOTNodes : List ParagraphNode :=
  p4Chunk00.take 40

/--
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2559 span=0..459 register=R1_ONTOLOGY
@provenance ccc_id=2560 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2561 span=0..416 register=R1_ONTOLOGY
@provenance ccc_id=2562 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=2563 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2564 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=2565 span=0..663 register=R1_ONTOLOGY
@provenance ccc_id=2590 span=0..152 register=R4_PASTORAL
@provenance ccc_id=2591 span=0..174 register=R4_PASTORAL
@provenance ccc_id=2592 span=0..161 register=R4_PASTORAL
@provenance ccc_id=2593 span=0..172 register=R4_PASTORAL
@provenance ccc_id=2594 span=0..229 register=R4_PASTORAL
@provenance ccc_id=2595 span=0..146 register=R4_PASTORAL
@provenance ccc_id=2596 span=0..268 register=R4_PASTORAL
@provenance ccc_id=2597 span=0..165 register=R4_PASTORAL
Verifies `inBriefBlock_71` (`B71`), consecutive `40`-node IDs (`2558..2597`), primary
registers (`8 R1, 0 R2, 0 R3, 32 R4`), `R4_PASTORAL` dominance, secondary registers, and
margin cross-references (`39` external, `0` internal).
-/
theorem adjudicated_inBriefBlock_B71_aligned :
    adjClusterRef_P4_01.isValid = true ∧
    inBriefBlock_71.blockId = "B71" ∧
    inBriefBlock_71.pillar = 4 ∧
    blockValid inBriefBlock_71 = true ∧
    inBriefBlock_71.isCrossArticle = false ∧
    inBriefBlock_71.bodyIds = List.range' 2568 22 ∧
    inBriefBlock_71.inBriefIds = List.range' 2590 8 ∧
    adjRevelationOfPrayerOTNodes.length = 40 ∧
    adjRevelationOfPrayerOTNodes.map (·.cccId) = List.range' 2558 40 ∧
    adjRevelationOfPrayerOTNodes.all nodeValid = true ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 8 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 32 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 9 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 5 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 7 ∧
    adjRevelationOfPrayerOTNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 6 ∧
    (adjRevelationOfPrayerOTNodes.flatMap nodeEdges).length = 39 ∧
    ((adjRevelationOfPrayerOTNodes.flatMap nodeEdges).filter
      (fun e => 2558 <= e.dst && e.dst <= 2597)).length = 0 := by
  decide

/-! ## Section 2: Complete `R4_PASTORAL` Structural Anchoring (`32 / 32`) -/

/--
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
Verifies that all `32` `R4_PASTORAL` paragraphs (`2566..2597`) match the exact IDs in
`p4Chunk00`, with no duplicates, `20` liturgical/scriptural anchors, `7` typological
prefigurations, and `8` `B71` *In Brief* nodes.
-/
theorem adjudicated_all_thirtytwo_r4_pastoral_anchors_verified :
    allP401PastoralAnchors.length = 32 ∧
    allP401PastoralAnchors.map (fun pa => pa.node.cccId) =
      (adjRevelationOfPrayerOTNodes.filter (fun n => n.primaryRegister == .R4_PASTORAL)).map (·.cccId) ∧
    (allP401PastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    p401LiturgicalAnchors.length = 20 ∧
    otTypologicalPrefigurations.length = 7 ∧
    otTypologicalPrefigurations.all (fun t => t.fulfillmentCccIds.all validParagraphId) = true ∧
    inBriefB71Anchors.length = 8 ∧
    inBriefB71Anchors.map (fun pa => pa.node.cccId) = List.range' 2590 8 := by
  decide

/-! ## Section 3: Unconstrained Canonical Model (`CanonicalRevelationOfPrayerOTModel`) -/

/--
Unconstrained Stage 2 model reconciling `P4_01_RevelationOfPrayer_OT` (`CCC 2558..2597`).
Carries zero proof fields and zero locked booleans so Stage 3 counterfeit `M_heretic`
mutants remain freely inhabited without `CanonicalRevelationOfPrayerOTBody`.
Every shared singleton field matches `Ω₀` (`CanonicalUniverse`) directly for `rfl` binding.
-/
structure CanonicalRevelationOfPrayerOTModel : Type 1 where
  -- Ω₀-alignable shared singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  primaryCausality : PrimaryCausality
  creationGoodness : CreationGoodness
  analogical : AnalogicalPredicationSystem
  privatio : PrivatioBoni
  humanNature : CompositeHumanNature
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  grace : GraceGift
  life : SupernaturalLife
  cooperation : GraceFreeWillCooperation
  prayerMediation : PrayerMediation
  prayerTaxonomy : PrayerTaxonomy
  filialPetitionOrder : FilialPetitionOrder
  prayerPerseverance : PrayerPerseverance
  -- Decoupled Person / Ledger view
  Person : Type
  prayingPerson : Person
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personOpenToGrace : Person → Bool
  -- Decoupled PrayerAct / Kernel MoralAct map
  PrayerAct : Type
  toKernelPrayerAct : PrayerAct → MoralAct
  filialPrayerAct : PrayerAct
  presumptuousPrayerAct : PrayerAct
  magicalPrayerAct : PrayerAct
  -- R1_ONTOLOGY: Mystery of faith integration (2558)
  professedInCreed : Bool
  celebratedInLiturgy : Bool
  livedInSpiritToFather : Bool
  vitalPersonalRelationWithGod : Bool
  -- R1_ONTOLOGY: Humility foundation (2559)
  humilityFoundation : HumilityPrayerFoundation
  -- R1_ONTOLOGY: Encounter of thirst & petition as faith response (2560..2561)
  encounterOfThirst : EncounterOfThirst
  petitionResponse : PetitionAsFaithResponse
  -- R1_ONTOLOGY: Biblical anthropology of the heart (2562..2563)
  heartAnthropology : HumanHeartAnthropology
  -- R1_ONTOLOGY: Trinitarian covenant prayer & New Covenant communion (2564..2565)
  jointActionGodAndMan : Bool
  springsFromSpiritAndBeliever : Bool
  whollyDirectedToFather : Bool
  unitedToSonsHumanWill : Bool
  habitOfPresenceAndCommunion : Bool
  unitedToChristByBaptism : Bool
  extendsThroughoutChurchBody : Bool
  measuredByChristsLove : Bool
  -- R4_PASTORAL: Old Testament covenant & B71 historical scope flags (2566..2589)
  universalDesireForGod : Bool
  godInitiatesCovenantCall : Bool
  patriarchalNarrativesAnchored : Bool
  trustInDivineFidelity : Bool
  perseveranceAssuredVictory : Bool
  mosesAnswersGodsInitiative : Bool
  mosesPrefiguresChristMediator : Bool
  arkAndTemplePresence : Bool
  davidAndProphetsGuidance : Bool
  callsToHeartConversion : Bool
  elijahZealousIntercession : Bool
  psalterAnchored : Bool
  inseparablePersonalAndCommunal : Bool
  recallsPastAwaitsMessiah : Bool
  psalmsFulfilledInChrist : Bool
  permanentEcclesialElement : Bool
  suitableAcrossTimesAndConditions : Bool
  -- Unconstrained B71 In Brief targets (2590..2597; left unconstrained by Body)
  inBrief2590_target : Prop
  inBrief2591_target : Prop
  inBrief2592_target : Prop
  inBrief2593_target : Prop
  inBrief2594_target : Prop
  inBrief2595_target : Prop
  inBrief2596_target : Prop
  inBrief2597_target : Prop

/-! ## Section 4: Frozen Canonical Body (`CanonicalRevelationOfPrayerOTBody`) -/

/-- Frozen doctrinal body constraints for `P4_01_RevelationOfPrayer_OT` (`CCC 2558..2589`),
leaving all eight `inBrief2590_target .. inBrief2597_target` targets unconstrained. -/
structure CanonicalRevelationOfPrayerOTBody (M : CanonicalRevelationOfPrayerOTModel) : Prop where
  -- Shared singleton validity and cross-singleton alignments
  creatorCanonical :
    M.creator.isInfinite = true ∧ M.creator.isSimple = true ∧ M.creator.isEternal = true
  creatureFinite : M.creature.isFinite = true
  primaryCausalityCreatorAligned : M.primaryCausality.creator = M.creator
  creationGoodnessAligned : M.creationGoodness.primaryCause = M.primaryCausality
  humanNatureAligned : M.humanNature.creatureProfile = M.creature
  hypostaticTrinityAligned : M.hypostaticUnion.trinity = M.trinity
  prayerMediationTrinityAligned : M.prayerMediation.trinity = M.trinity
  prayerMediationGraceAligned : M.prayerMediation.grace = M.grace
  prayerMediationCanonical : M.prayerMediation.isCanonical = true
  prayerTaxonomyCanonical : M.prayerTaxonomy.isCanonical = true
  filialPetitionOrderCanonical : M.filialPetitionOrder.isCanonical = true
  prayerPerseveranceCanonical : M.prayerPerseverance.isCanonical = true
  prayerNoHeresy :
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none
  graceCooperationActive :
    M.cooperation.precedingDivineInitiative = true ∧
    M.cooperation.freedom.cooperatingWithGrace = true
  supernaturalLifeActive :
    M.life.isActive = true ∧ M.life.adoptedFilialStatus = true
  -- Decoupled Person & PrayerAct constraints
  personLiving : M.personIsLiving M.prayingPerson = true
  personBaptized : M.personIsBaptized M.prayingPerson = true
  personInGrace : M.personHasSanctifyingGrace M.prayingPerson = true
  personOpen : M.personOpenToGrace M.prayingPerson = true
  distinctPrayerActs :
    M.filialPrayerAct ≠ M.presumptuousPrayerAct ∧
    M.filialPrayerAct ≠ M.magicalPrayerAct
  filialActGood : (M.toKernelPrayerAct M.filialPrayerAct).evaluateObjective = .morallyGood
  presumptuousActEvil : (M.toKernelPrayerAct M.presumptuousPrayerAct).evaluateObjective = .morallyEvil
  magicalActEvil : (M.toKernelPrayerAct M.magicalPrayerAct).evaluateObjective = .morallyEvil
  -- R1_ONTOLOGY: 2558..2565
  professedInCreed_ok : M.professedInCreed = true
  celebratedInLiturgy_ok : M.celebratedInLiturgy = true
  livedInSpiritToFather_ok : M.livedInSpiritToFather = true
  vitalPersonalRelation_ok : M.vitalPersonalRelationWithGod = true
  humilityCanonical : M.humilityFoundation.isCanonical = true
  encounterCanonical : M.encounterOfThirst.isCanonical = true
  petitionCanonical : M.petitionResponse.isCanonical = true
  petitionEncounterAligned : M.petitionResponse.encounter = M.encounterOfThirst
  heartCanonical : M.heartAnthropology.isCanonical = true
  jointAction_ok : M.jointActionGodAndMan = true
  springsFromSpirit_ok : M.springsFromSpiritAndBeliever = true
  whollyDirectedToFather_ok : M.whollyDirectedToFather = true
  unitedToSonsWill_ok : M.unitedToSonsHumanWill = true
  habitOfPresence_ok : M.habitOfPresenceAndCommunion = true
  unitedToChristByBaptism_ok : M.unitedToChristByBaptism = true
  extendsThroughoutChurch_ok : M.extendsThroughoutChurchBody = true
  measuredByChristsLove_ok : M.measuredByChristsLove = true
  -- R4_PASTORAL: OT narrative & B71 factual flags (2566..2589)
  universalDesire_ok : M.universalDesireForGod = true
  godInitiatesCall_ok : M.godInitiatesCovenantCall = true
  patriarchalAnchored_ok : M.patriarchalNarrativesAnchored = true
  trustFidelity_ok : M.trustInDivineFidelity = true
  perseveranceVictory_ok : M.perseveranceAssuredVictory = true
  mosesInitiative_ok : M.mosesAnswersGodsInitiative = true
  mosesTypology_ok : M.mosesPrefiguresChristMediator = true
  arkTemple_ok : M.arkAndTemplePresence = true
  davidProphets_ok : M.davidAndProphetsGuidance = true
  heartConversion_ok : M.callsToHeartConversion = true
  elijahIntercession_ok : M.elijahZealousIntercession = true
  psalterAnchored_ok : M.psalterAnchored = true
  personalCommunal_ok : M.inseparablePersonalAndCommunal = true
  pastAndMessiah_ok : M.recallsPastAwaitsMessiah = true
  psalmsFulfilled_ok : M.psalmsFulfilledInChrist = true
  permanentEcclesial_ok : M.permanentEcclesialElement = true
  suitableAllTimes_ok : M.suitableAcrossTimesAndConditions = true

/-! ## Section 5: Core Doctrinal Theorems & `B71` Bridge Entailments -/

/-- Bundle of the eight explicit `implicit-premise` bridges for `B71` (`IP-2480 .. IP-2487`). -/
structure RevelationOfPrayerOTInBriefPredicates
    (M : CanonicalRevelationOfPrayerOTModel) : Prop where
  ip2480 : IP2480_DamasceneSummaryFromHumilityBridge
    M.humilityFoundation.raisesMindAndHeartToGod
    M.humilityFoundation.requestsGoodThingsFromGod
    M.inBrief2590_target
  ip2481 : IP2481_ReciprocalCallThroughoutHistoryBridge
    M.universalDesireForGod M.godInitiatesCovenantCall M.inBrief2591_target
  ip2482 : IP2482_PatriarchalCombatOfFaithBridge
    M.patriarchalNarrativesAnchored M.trustInDivineFidelity
    M.perseveranceAssuredVictory M.inBrief2592_target
  ip2483 : IP2483_MosesIntercessionTypologyBridge
    M.mosesAnswersGodsInitiative M.mosesPrefiguresChristMediator M.inBrief2593_target
  ip2484 : IP2484_TempleArkDavidProphetsGuidanceBridge
    M.arkAndTemplePresence M.davidAndProphetsGuidance M.inBrief2594_target
  ip2485 : IP2485_PropheticConversionAndElijahIntercessionBridge
    M.callsToHeartConversion M.elijahZealousIntercession M.inBrief2595_target
  ip2486 : IP2486_PsalterPersonalCommunalHistoricalBridge
    M.psalterAnchored M.inseparablePersonalAndCommunal
    M.recallsPastAwaitsMessiah M.inBrief2596_target
  ip2487 : IP2487_PsalmsFulfilledInChristEcclesialBridge
    M.psalmsFulfilledInChrist M.permanentEcclesialElement
    M.suitableAcrossTimesAndConditions M.inBrief2597_target

theorem body_creator_creature_distinct (M : CanonicalRevelationOfPrayerOTModel) :
    DomainSubject.divine M.creator ≠ DomainSubject.creature M.creature :=
  creator_ne_creature M.creator M.creature

theorem body_prayer_acts_separated (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    (M.toKernelPrayerAct M.filialPrayerAct).evaluateObjective = .morallyGood ∧
    (M.toKernelPrayerAct M.presumptuousPrayerAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelPrayerAct M.magicalPrayerAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelPrayerAct M.filialPrayerAct).evaluateObjective ≠
      (M.toKernelPrayerAct M.magicalPrayerAct).evaluateObjective := by
  refine ⟨hB.filialActGood, hB.presumptuousActEvil, hB.magicalActEvil, ?_⟩
  rw [hB.filialActGood, hB.magicalActEvil]
  intro h; cases h

theorem body_mediation_rejects_heresy (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    M.prayerMediation.primaryTarget ≠ .toCreatureAsMediator ∧
    M.prayerMediation.primaryTarget ≠ .toIdolOrSelf ∧
    M.prayerMediation.mediationMode ≠ .antiTrinitarianAddress ∧
    M.prayerMediation.mediationMode ≠ .mechanicalMagicFormula ∧
    M.prayerMediation.mediationMode ≠ .byHumanEffortAlone ∧
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none := by
  have hnt := prayerMediation_rejects_nonTrinitarian hB.prayerMediationCanonical
  have hmp := prayerMediation_rejects_magic_or_pelagian hB.prayerMediationCanonical
  exact ⟨hnt.1, hnt.2.1, hnt.2.2, hmp.1, hmp.2.1, hB.prayerNoHeresy⟩

theorem body_heart_grounds_taxonomy (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    M.heartAnthropology.subject.primarySource = .heart ∧
    M.heartAnthropology.subject.heartNearToGod = true ∧
    M.prayerTaxonomy.rootedInHeart = true :=
  FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.heart_grounds_prayer_taxonomy
    M.prayerTaxonomy hB.heartCanonical hB.prayerTaxonomyCanonical

-- Bridge-parameterized B71 entailments (CCC 2590..2597)
theorem body_entails_inBrief2590 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2480_DamasceneSummaryFromHumilityBridge
      M.humilityFoundation.raisesMindAndHeartToGod
      M.humilityFoundation.requestsGoodThingsFromGod
      M.inBrief2590_target) :
    M.inBrief2590_target :=
  hIP.humilityDefinitionEntailsSummary
    (FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.humility_preserves_prayer_act
      hB.humilityCanonical)

theorem body_entails_inBrief2591 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2481_ReciprocalCallThroughoutHistoryBridge
      M.universalDesireForGod M.godInitiatesCovenantCall M.inBrief2591_target) :
    M.inBrief2591_target :=
  hIP.universalCallEntailsReciprocalHistory hB.universalDesire_ok hB.godInitiatesCall_ok

theorem body_entails_inBrief2592 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2482_PatriarchalCombatOfFaithBridge
      M.patriarchalNarrativesAnchored M.trustInDivineFidelity
      M.perseveranceAssuredVictory M.inBrief2592_target) :
    M.inBrief2592_target :=
  hIP.narrativesSynthesizeFaithCombat
    hB.patriarchalAnchored_ok hB.trustFidelity_ok hB.perseveranceVictory_ok

theorem body_entails_inBrief2593 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2483_MosesIntercessionTypologyBridge
      M.mosesAnswersGodsInitiative M.mosesPrefiguresChristMediator M.inBrief2593_target) :
    M.inBrief2593_target :=
  hIP.exodusIntercessionPrefiguresChrist hB.mosesInitiative_ok hB.mosesTypology_ok

theorem body_entails_inBrief2594 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2484_TempleArkDavidProphetsGuidanceBridge
      M.arkAndTemplePresence M.davidAndProphetsGuidance M.inBrief2594_target) :
    M.inBrief2594_target :=
  hIP.dwellingAndLeadershipUnify hB.arkTemple_ok hB.davidProphets_ok

theorem body_entails_inBrief2595 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2485_PropheticConversionAndElijahIntercessionBridge
      M.callsToHeartConversion M.elijahZealousIntercession M.inBrief2595_target) :
    M.inBrief2595_target :=
  hIP.conversionAndIntercessionFuse hB.heartConversion_ok hB.elijahIntercession_ok

theorem body_entails_inBrief2596 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2486_PsalterPersonalCommunalHistoricalBridge
      M.psalterAnchored M.inseparablePersonalAndCommunal
      M.recallsPastAwaitsMessiah M.inBrief2596_target) :
    M.inBrief2596_target :=
  hIP.psalmsAbstractToPolarityAndSpan
    hB.psalterAnchored_ok hB.personalCommunal_ok hB.pastAndMessiah_ok

theorem body_entails_inBrief2597 (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIP : IP2487_PsalmsFulfilledInChristEcclesialBridge
      M.psalmsFulfilledInChrist M.permanentEcclesialElement
      M.suitableAcrossTimesAndConditions M.inBrief2597_target) :
    M.inBrief2597_target :=
  hIP.christologicalFulfillmentGroundsUniversality
    hB.psalmsFulfilled_ok hB.permanentEcclesial_ok hB.suitableAllTimes_ok

theorem body_entails_revelationOfPrayerOT_inBrief (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M)
    (hIPs : RevelationOfPrayerOTInBriefPredicates M) :
    M.inBrief2590_target ∧ M.inBrief2591_target ∧ M.inBrief2592_target ∧
    M.inBrief2593_target ∧ M.inBrief2594_target ∧ M.inBrief2595_target ∧
    M.inBrief2596_target ∧ M.inBrief2597_target :=
  ⟨body_entails_inBrief2590 M hB hIPs.ip2480,
   body_entails_inBrief2591 M hB hIPs.ip2481,
   body_entails_inBrief2592 M hB hIPs.ip2482,
   body_entails_inBrief2593 M hB hIPs.ip2483,
   body_entails_inBrief2594 M hB hIPs.ip2484,
   body_entails_inBrief2595 M hB hIPs.ip2485,
   body_entails_inBrief2596 M hB hIPs.ip2486,
   body_entails_inBrief2597 M hB hIPs.ip2487⟩

/-! ## Section 6: Cross-Cluster Bridges (`IP-2488`, `IP-2489`) -/

theorem cross_cluster_trinitarian_covenant_bridge (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    IP2488_TrinitarianCovenantPrayerMediationBridge
      M.prayerMediation M.trinity M.grace M.cooperation M.life :=
  { mediationMatchesTrinity := hB.prayerMediationTrinityAligned
    mediationMatchesGrace := hB.prayerMediationGraceAligned
    mediationCanonical := hB.prayerMediationCanonical
    distinctThreePersons := prayerMediation_distinct_persons M.prayerMediation
    graceInitiativeAndCooperation := hB.graceCooperationActive
    filialBaptismalLifeActive := hB.supernaturalLifeActive }

theorem cross_cluster_heart_and_prayer_act_bridge (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    IP2489_HeartAnthropologyToPrayerActBridge
      M.PrayerAct M.toKernelPrayerAct
      M.filialPrayerAct M.presumptuousPrayerAct M.magicalPrayerAct
      M.prayerTaxonomy :=
  { taxonomyCanonicalAndHeartRooted :=
      ⟨hB.prayerTaxonomyCanonical, prayerTaxonomy_requires_heart M.prayerTaxonomy hB.prayerTaxonomyCanonical⟩
    filialActGood := hB.filialActGood
    presumptuousActEvil := hB.presumptuousActEvil
    magicalActEvil := hB.magicalActEvil }

/-! ## Section 7: Lossless Reconciliation with `BlindA` -/

/-- Lossless projection to `BlindA.MysteryOfFaithIntegration`. -/
def canonical_to_blindA_mystery (M : CanonicalRevelationOfPrayerOTModel) :
    MysteryOfFaithIntegration :=
  { trinity := M.trinity
    creator := M.creator
    creature := M.creature
    professedInCreed := M.professedInCreed
    celebratedInLiturgy := M.celebratedInLiturgy
    livedInSpiritToFather := M.livedInSpiritToFather
    vitalPersonalRelationWithGod := M.vitalPersonalRelationWithGod }

/-- Lossless projection to `BlindA.CovenantPrayerAction`. -/
def canonical_to_blindA_covenant (M : CanonicalRevelationOfPrayerOTModel) :
    CovenantPrayerAction :=
  { mediation := M.prayerMediation
    cooperation := M.cooperation
    heart := M.heartAnthropology
    jointActionGodAndMan := M.jointActionGodAndMan
    springsFromSpiritAndBeliever := M.springsFromSpiritAndBeliever
    whollyDirectedToFather := M.whollyDirectedToFather
    unitedToSonsHumanWill := M.unitedToSonsHumanWill }

/-- Lossless projection to `BlindA.NewCovenantCommunion`. -/
def canonical_to_blindA_newCovenant (M : CanonicalRevelationOfPrayerOTModel) :
    NewCovenantCommunion :=
  { covenant := canonical_to_blindA_covenant M
    supernaturalLife := M.life
    habitOfPresenceAndCommunion := M.habitOfPresenceAndCommunion
    unitedToChristByBaptism := M.unitedToChristByBaptism
    extendsThroughoutChurchBody := M.extendsThroughoutChurchBody
    measuredByChristsLove := M.measuredByChristsLove }

theorem canonical_to_blindA_all_canonical (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    (canonical_to_blindA_mystery M).isCanonical = true ∧
    M.humilityFoundation.isCanonical = true ∧
    M.encounterOfThirst.isCanonical = true ∧
    M.petitionResponse.isCanonical = true ∧
    M.heartAnthropology.isCanonical = true ∧
    (canonical_to_blindA_covenant M).isCanonical = true ∧
    (canonical_to_blindA_newCovenant M).isCanonical = true := by
  refine ⟨?_, hB.humilityCanonical, hB.encounterCanonical, hB.petitionCanonical,
    hB.heartCanonical, ?_, ?_⟩
  · simp [canonical_to_blindA_mystery, MysteryOfFaithIntegration.isCanonical,
      hB.creatorCanonical.1, hB.creatorCanonical.2.1, hB.creatorCanonical.2.2,
      hB.creatureFinite, hB.professedInCreed_ok, hB.celebratedInLiturgy_ok,
      hB.livedInSpiritToFather_ok, hB.vitalPersonalRelation_ok]
  · simp [canonical_to_blindA_covenant, CovenantPrayerAction.isCanonical,
      hB.prayerMediationCanonical, hB.graceCooperationActive.1, hB.graceCooperationActive.2,
      hB.heartCanonical, hB.jointAction_ok, hB.springsFromSpirit_ok,
      hB.whollyDirectedToFather_ok, hB.unitedToSonsWill_ok]
  · simp [canonical_to_blindA_newCovenant, NewCovenantCommunion.isCanonical,
      canonical_to_blindA_covenant, CovenantPrayerAction.isCanonical,
      hB.prayerMediationCanonical, hB.graceCooperationActive.1, hB.graceCooperationActive.2,
      hB.heartCanonical, hB.jointAction_ok, hB.springsFromSpirit_ok,
      hB.whollyDirectedToFather_ok, hB.unitedToSonsWill_ok,
      hB.supernaturalLifeActive.1, hB.supernaturalLifeActive.2,
      hB.habitOfPresence_ok, hB.unitedToChristByBaptism_ok,
      hB.extendsThroughoutChurch_ok, hB.measuredByChristsLove_ok]

theorem canonical_to_blindA_sound (M : CanonicalRevelationOfPrayerOTModel)
    (hB : CanonicalRevelationOfPrayerOTBody M) :
    M.humilityFoundation.stance ≠ .pridefulSelfReliance ∧
    M.petitionResponse.chosenSource ≠ .selfHewnBrokenCistern ∧
    M.heartAnthropology.bearsImageOfGodInRelation = true ∧
    M.heartAnthropology.locusOfCovenant = true ∧
    (canonical_to_blindA_newCovenant M).unitedToChristByBaptism = true ∧
    (canonical_to_blindA_newCovenant M).extendsThroughoutChurchBody = true ∧
    (canonical_to_blindA_newCovenant M).covenant.mediation.grace.indwellingTrinity = true := by
  have hall := canonical_to_blindA_all_canonical M hB
  have hhum := FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.humility_excludes_pride_and_prepares_gift
    hall.2.1
  have hpet := FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.petition_rejects_broken_cisterns
    hall.2.2.2.1
  have hcov := FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.heart_is_covenant_locus
    hall.2.2.2.2.1
  have hnc := FormalCCC.BlindA.Pillar4.RevelationOfPrayer_OT.new_covenant_requires_baptism_and_church
    hall.2.2.2.2.2.2
  exact ⟨hhum.1, hpet.1, hcov.1, hcov.2, hnc.2.1, hnc.2.2.1, hnc.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT
