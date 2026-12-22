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
import FormalCCC.BlindA.Pillar4.WellspringsOfPrayer
import FormalCCC.ImplicitPremises.Pillar4.WellspringsOfPrayer

/-!
Adjudicated canonical formalization of Cluster `P4_04_WellspringsOfPrayer`
(`CCC 2650..2662`, Tier 3, `dom=R4_PASTORAL`, `inBriefBlock_74` / `B74`):
- Independently verifies and canonicalizes `FormalCCC.BlindA.Pillar4.WellspringsOfPrayer`
  against `FormalCCC.Kernel.Prayer` and `FormalCCC.Structure.Pillar4` (note:
  `FormalCCC.BlindB.Pillar4.WellspringsOfPrayer` was absent from the workspace tree
  at adjudication time, recorded transparently in the handoff `DIV-P4-*` entries).
- Covers all `13 / 13` paragraphs (`1 R1` [`2655`], `0 R2`, `0 R3`, `12 R4`), verifying
  primary registers, secondary registers (`R1=5, R2=3, R3=5, R4=1`), margin
  cross-references (`31` outgoing, `0` internal), and `inBriefBlock_74` (`B74:2661..2662`).
- Anchors all `12 / 12` `R4_PASTORAL` paragraphs (`2650..2654, 2656..2662`) via
  `PastoralAnchor`, `6` scripturally/liturgically backed `LiturgicalPrayerAnchor`s,
  typed `WellspringAnchorRecord` classifications, and `2` `B74` *In Brief* anchors,
  with zero vacuous `True` theorems.
- Keeps `CanonicalWellspringsOfPrayerModel` completely free of doctrinal proof fields
  and locked booleans so Stage 3 counterfeit `M_heretic` mutants (one-element collapse,
  anti-Trinitarian mediation, Pelagian self-sufficiency, magical coercion, non-ecclesial
  secret prayer) remain freely inhabited without `CanonicalWellspringsOfPrayerBody`.
- Exposes `Ω₀`-ready shared singletons (`trinity`, `creator`, `creature`,
  `primaryCausality`, `creationGoodness`, `analogical`, `privatio`, `humanNature`,
  `hypostaticUnion`, `ecclesial`, `eschatology`, `grace`, `life`, `cooperation`,
  `prayerMediation`, `prayerTaxonomy`, `filialPetitionOrder`, `prayerPerseverance`),
  `Person`, `PrayerAct`, and `toKernelPrayerAct`.
- Isolates both `B74` summary bridges (`IP-2540`, noting the `B74.bodyIds = 2652..2660`
  omission of `2650..2651`, and `IP-2541`) plus four cross-cluster bridges
  (`IP-2542 .. IP-2545`) in `FormalCCC.ImplicitPremises.Pillar4.WellspringsOfPrayer`.

All comments use original paraphrased prose.
-/

namespace FormalCCC.Adjudicated.Pillar4.WellspringsOfPrayer

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar4.WellspringsOfPrayer
open FormalCCC.BlindA.Pillar4.WellspringsOfPrayer
  (LiturgicalMissionOperation node2655 node2655_valid_and_r1 LiturgicalWellspring
   WellspringCategory WellspringAnchorRecord allP404PastoralAnchors
   p404LiturgicalAnchors inBriefB74Anchors wellspringAnchorRecords)

/-! ## Section 1: Block `B74` Structural Alignment (`CCC 2650..2662`) -/

/--
@provenance ccc_id=2650 span=0..373 register=R4_PASTORAL
@provenance ccc_id=2662 span=0..110 register=R4_PASTORAL
Verified cluster descriptor for `P4_04_WellspringsOfPrayer` (`CCC 2650..2662`).
-/
def adjClusterRef_P4_04 : ClusterRef :=
  { clusterId := "P4_04_WellspringsOfPrayer"
    pillar := 4
    startId := 2650
    endId := 2662
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=2650 span=0..373 register=R4_PASTORAL
@provenance ccc_id=2662 span=0..110 register=R4_PASTORAL
Ordered slice of all `13` structural nodes (`CCC 2650..2662`) from `p4Chunk01` and `p4Chunk02`.
-/
def adjWellspringsOfPrayerNodes : List ParagraphNode :=
  (p4Chunk01.drop 42) ++ (p4Chunk02.take 5)

/--
@provenance ccc_id=2655 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=2661 span=0..105 register=R4_PASTORAL
@provenance ccc_id=2662 span=0..110 register=R4_PASTORAL
Verifies `inBriefBlock_74` (`B74`), consecutive `13`-node IDs (`2650..2662`), primary
registers (`1 R1, 0 R2, 0 R3, 12 R4`), `R4_PASTORAL` dominance, secondary registers, and
margin cross-references (`31` external, `0` internal).
-/
theorem adjudicated_inBriefBlock_B74_aligned :
    adjClusterRef_P4_04.isValid = true ∧
    inBriefBlock_74.blockId = "B74" ∧
    inBriefBlock_74.pillar = 4 ∧
    blockValid inBriefBlock_74 = true ∧
    inBriefBlock_74.isCrossArticle = false ∧
    inBriefBlock_74.bodyIds = List.range' 2652 9 ∧
    inBriefBlock_74.inBriefIds = List.range' 2661 2 ∧
    adjWellspringsOfPrayerNodes.length = 13 ∧
    adjWellspringsOfPrayerNodes.map (·.cccId) = List.range' 2650 13 ∧
    adjWellspringsOfPrayerNodes.all nodeValid = true ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 1 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 12 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 5 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 3 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 5 ∧
    adjWellspringsOfPrayerNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 1 ∧
    (adjWellspringsOfPrayerNodes.flatMap nodeEdges).length = 31 ∧
    ((adjWellspringsOfPrayerNodes.flatMap nodeEdges).filter
      (fun e => 2650 <= e.dst && e.dst <= 2662)).length = 0 := by
  decide

/-! ## Section 2: Complete `R4_PASTORAL` Structural Anchoring (`12 / 12`) -/

/--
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
Verifies that all `12` `R4_PASTORAL` paragraphs (`2650..2654, 2656..2662`) match the exact
IDs in `p4Chunk01` and `p4Chunk02`, with `6` liturgical/scriptural anchors, `12` typed
records, and `2` `B74` *In Brief* nodes.
-/
theorem adjudicated_all_twelve_r4_pastoral_anchors_verified :
    allP404PastoralAnchors.length = 12 ∧
    allP404PastoralAnchors.map (fun pa => pa.node.cccId) =
      (adjWellspringsOfPrayerNodes.filter (fun n => n.primaryRegister == .R4_PASTORAL)).map (·.cccId) ∧
    (allP404PastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    p404LiturgicalAnchors.length = 6 ∧
    wellspringAnchorRecords.length = 12 ∧
    inBriefB74Anchors.length = 2 ∧
    inBriefB74Anchors.map (fun pa => pa.node.cccId) = [2661, 2662] := by
  decide

/-! ## Section 3: Unconstrained Canonical Model (`CanonicalWellspringsOfPrayerModel`) -/

/--
Unconstrained Stage 2 model for `P4_04_WellspringsOfPrayer` (`CCC 2650..2662`).
Carries zero proof fields and zero locked booleans so Stage 3 counterfeit `M_heretic`
mutants remain freely inhabited without `CanonicalWellspringsOfPrayerBody`.
Every shared singleton field matches `Ω₀` (`CanonicalUniverse`) directly for `rfl` binding.
-/
structure CanonicalWellspringsOfPrayerModel : Type 1 where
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
  intercessoryAct : PrayerAct
  adorationAct : PrayerAct
  magicalAct : PrayerAct
  -- R1_ONTOLOGY: Sacramental liturgy as wellspring (CCC 2655)
  jointMissionChristAndSpirit : Bool
  performsOperation : LiturgicalMissionOperation → Bool
  continuesInPrayingHeart : Bool
  heartLikenedToAltar : Bool
  internalizesDuringCelebration : Bool
  assimilatesAfterCelebration : Bool
  secretPrayerRemainsEcclesial : Bool
  communionWithHolyTrinity : Bool
  -- R4_PASTORAL: Tradition & wellspring source flags (2650..2660)
  spiritTransmitsLivingTradition : Bool
  churchTeachesChildrenToPray : Bool
  wordOfGodSource : Bool
  sacramentalLiturgySource : Bool
  faithWellspring : Bool
  hopeWellspring : Bool
  charityWellspring : Bool
  theologicalVirtuesSource : Bool
  -- Unconstrained B74 In Brief targets (2661..2662; left unconstrained by Body)
  inBrief2661_target : Prop
  inBrief2662_target : Prop

/-! ## Section 4: Frozen Canonical Body (`CanonicalWellspringsOfPrayerBody`) -/

/-- Frozen doctrinal body constraints for `P4_04_WellspringsOfPrayer` (`CCC 2650..2660`),
leaving both `inBrief2661_target` and `inBrief2662_target` unconstrained. -/
structure CanonicalWellspringsOfPrayerBody (M : CanonicalWellspringsOfPrayerModel) : Prop where
  -- Shared singleton validity and alignments
  prayerMediationTrinityAligned : M.prayerMediation.trinity = M.trinity
  prayerMediationGraceAligned : M.prayerMediation.grace = M.grace
  prayerMediationCanonical : M.prayerMediation.isCanonical = true
  prayerTaxonomyCanonical : M.prayerTaxonomy.isCanonical = true
  filialPetitionOrderCanonical : M.filialPetitionOrder.isCanonical = true
  prayerPerseveranceCanonical : M.prayerPerseverance.isCanonical = true
  prayerNoHeresy :
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none
  ecclesialFullnessPreserved : M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch
  humanHeartOrderedToSpirit : M.humanNature.spiritOrderedToSupernaturalEnd = true
  supernaturalLifeVirtuesActive :
    M.life.isActive = true ∧ M.life.faith = true ∧ M.life.hope = true ∧ M.life.charity = true
  -- Decoupled Person & PrayerAct constraints
  personLiving : M.personIsLiving M.prayingPerson = true
  personBaptized : M.personIsBaptized M.prayingPerson = true
  personInGrace : M.personHasSanctifyingGrace M.prayingPerson = true
  personOpen : M.personOpenToGrace M.prayingPerson = true
  distinctPrayerActs :
    M.intercessoryAct ≠ M.magicalAct ∧ M.adorationAct ≠ M.magicalAct
  intercessoryActGood : (M.toKernelPrayerAct M.intercessoryAct).evaluateObjective = .morallyGood
  adorationActGood : (M.toKernelPrayerAct M.adorationAct).evaluateObjective = .morallyGood
  magicalActEvil : (M.toKernelPrayerAct M.magicalAct).evaluateObjective = .morallyEvil
  -- R1_ONTOLOGY: CCC 2655
  jointMission_ok : M.jointMissionChristAndSpirit = true
  performsProclaims_ok : M.performsOperation .proclaims = true
  performsMakesPresent_ok : M.performsOperation .makesPresent = true
  performsCommunicates_ok : M.performsOperation .communicates = true
  continuesInHeart_ok : M.continuesInPrayingHeart = true
  heartAltar_ok : M.heartLikenedToAltar = true
  internalizesDuring_ok : M.internalizesDuringCelebration = true
  assimilatesAfter_ok : M.assimilatesAfterCelebration = true
  secretEcclesial_ok : M.secretPrayerRemainsEcclesial = true
  trinitarianCommunion_ok : M.communionWithHolyTrinity = true
  -- R4_PASTORAL: Tradition & wellspring sources (2650..2660)
  spiritTradition_ok : M.spiritTransmitsLivingTradition = true
  churchTeaches_ok : M.churchTeachesChildrenToPray = true
  wordSource_ok : M.wordOfGodSource = true
  liturgySource_ok : M.sacramentalLiturgySource = true
  faithSource_ok : M.faithWellspring = true
  hopeSource_ok : M.hopeWellspring = true
  charitySource_ok : M.charityWellspring = true
  virtuesSource_ok : M.theologicalVirtuesSource = true

/-! ## Section 5: Core Doctrinal Theorems & `B74` Bridge Entailments -/

/-- Bundle of the two explicit `implicit-premise` bridges for `B74` (`IP-2540`, `IP-2541`). -/
structure WellspringsOfPrayerInBriefPredicates
    (M : CanonicalWellspringsOfPrayerModel) : Prop where
  ip2540 : IP2540_LivingTraditionPedagogyScopeBridge
    M.spiritTransmitsLivingTradition M.churchTeachesChildrenToPray M.inBrief2661_target
  ip2541 : IP2541_WordLiturgyVirtuesUnifiedSourcesBridge
    M.wordOfGodSource M.sacramentalLiturgySource
    M.theologicalVirtuesSource M.inBrief2662_target

theorem body_prayer_acts_separated (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    (M.toKernelPrayerAct M.intercessoryAct).evaluateObjective = .morallyGood ∧
    (M.toKernelPrayerAct M.adorationAct).evaluateObjective = .morallyGood ∧
    (M.toKernelPrayerAct M.magicalAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelPrayerAct M.intercessoryAct).evaluateObjective ≠
      (M.toKernelPrayerAct M.magicalAct).evaluateObjective := by
  refine ⟨hB.intercessoryActGood, hB.adorationActGood, hB.magicalActEvil, ?_⟩
  rw [hB.intercessoryActGood, hB.magicalActEvil]
  intro h; cases h

theorem body_liturgical_operations_complete (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) (op : LiturgicalMissionOperation) :
    M.performsOperation op = true := by
  cases op
  · exact hB.performsProclaims_ok
  · exact hB.performsMakesPresent_ok
  · exact hB.performsCommunicates_ok

theorem body_entails_inBrief2661 (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M)
    (hIP : IP2540_LivingTraditionPedagogyScopeBridge
      M.spiritTransmitsLivingTradition M.churchTeachesChildrenToPray M.inBrief2661_target) :
    M.inBrief2661_target :=
  hIP.traditionEntailsSummary hB.spiritTradition_ok hB.churchTeaches_ok

theorem body_entails_inBrief2662 (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M)
    (hIP : IP2541_WordLiturgyVirtuesUnifiedSourcesBridge
      M.wordOfGodSource M.sacramentalLiturgySource
      M.theologicalVirtuesSource M.inBrief2662_target) :
    M.inBrief2662_target :=
  hIP.distinctWellspringsUnify hB.wordSource_ok hB.liturgySource_ok hB.virtuesSource_ok

theorem body_entails_wellsprings_inBrief (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M)
    (hIPs : WellspringsOfPrayerInBriefPredicates M) :
    M.inBrief2661_target ∧ M.inBrief2662_target :=
  ⟨body_entails_inBrief2661 M hB hIPs.ip2540,
   body_entails_inBrief2662 M hB hIPs.ip2541⟩

/-! ## Section 6: Cross-Cluster Bridges (`IP-2542 .. IP-2545`) -/

theorem cross_cluster_liturgical_mission_bridge (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    IP2542_LiturgicalMissionToSecretEcclesialBridge
      M.prayerMediation M.prayerTaxonomy
      M.secretPrayerRemainsEcclesial M.communionWithHolyTrinity := by
  have ht := hB.prayerTaxonomyCanonical
  simp only [PrayerTaxonomy.isCanonical, Bool.and_eq_true] at ht
  exact
    { mediationCanonical := hB.prayerMediationCanonical
      taxonomyEcclesialAndHeartRooted := ⟨hB.prayerTaxonomyCanonical, ht.1.1, ht.2⟩
      secretPrayerEcclesialAndTrinitarian := ⟨hB.secretEcclesial_ok, hB.trinitarianCommunion_ok⟩ }

theorem cross_cluster_sacramental_continuity_bridge (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    IP2543_SacramentalCelebrationContinuityBridge
      M.ecclesial M.humanNature
      M.continuesInPrayingHeart M.internalizesDuringCelebration :=
  { ecclesialFullnessPreserved := hB.ecclesialFullnessPreserved
    humanHeartOrderedToSpirit := hB.humanHeartOrderedToSpirit
    continuityDuringAndAfter := ⟨hB.continuesInHeart_ok, hB.internalizesDuring_ok⟩ }

theorem cross_cluster_theological_virtues_wellspring_bridge
    (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    IP2544_TheologicalVirtuesPrayerSourceBridge
      M.life M.faithWellspring M.hopeWellspring M.charityWellspring :=
  { supernaturalLifeActive := hB.supernaturalLifeVirtuesActive
    virtueWellspringsEnabled := ⟨hB.faithSource_ok, hB.hopeSource_ok, hB.charitySource_ok⟩ }

theorem cross_cluster_wellspring_prayer_act_bridge (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    IP2545_WellspringPrayerActBridge
      M.PrayerAct M.toKernelPrayerAct
      M.intercessoryAct M.adorationAct M.magicalAct :=
  { intercessoryGood := hB.intercessoryActGood
    adorationGood := hB.adorationActGood
    magicalEvil := hB.magicalActEvil }

/-! ## Section 7: Lossless Reconciliation with `BlindA` -/

/-- Lossless projection to `BlindA.LiturgicalWellspring` grounded in `node2655`. -/
def canonical_to_blindA_wellspring (M : CanonicalWellspringsOfPrayerModel) :
    LiturgicalWellspring :=
  { mediation := M.prayerMediation
    taxonomy := M.prayerTaxonomy
    sourceNode := node2655
    validSourceNode := node2655_valid_and_r1.1
    jointMissionChristAndSpirit := M.jointMissionChristAndSpirit
    performsOperation := M.performsOperation
    continuesInPrayingHeart := M.continuesInPrayingHeart
    heartLikenedToAltar := M.heartLikenedToAltar
    internalizesDuringCelebration := M.internalizesDuringCelebration
    assimilatesAfterCelebration := M.assimilatesAfterCelebration
    secretPrayerRemainsEcclesial := M.secretPrayerRemainsEcclesial
    communionWithHolyTrinity := M.communionWithHolyTrinity }

theorem canonical_to_blindA_wellspring_isCanonical (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    (canonical_to_blindA_wellspring M).isCanonical = true := by
  simp [canonical_to_blindA_wellspring, LiturgicalWellspring.isCanonical,
    hB.prayerMediationCanonical, hB.prayerTaxonomyCanonical, hB.jointMission_ok,
    hB.performsProclaims_ok, hB.performsMakesPresent_ok, hB.performsCommunicates_ok,
    hB.continuesInHeart_ok, hB.heartAltar_ok, hB.internalizesDuring_ok,
    hB.assimilatesAfter_ok, hB.secretEcclesial_ok, hB.trinitarianCommunion_ok]

theorem canonical_to_blindA_wellspring_sound (M : CanonicalWellspringsOfPrayerModel)
    (hB : CanonicalWellspringsOfPrayerBody M) :
    (∀ op : LiturgicalMissionOperation,
      (canonical_to_blindA_wellspring M).performsOperation op = true) ∧
    (canonical_to_blindA_wellspring M).continuesInPrayingHeart = true ∧
    (canonical_to_blindA_wellspring M).heartLikenedToAltar = true ∧
    (canonical_to_blindA_wellspring M).internalizesDuringCelebration = true ∧
    (canonical_to_blindA_wellspring M).assimilatesAfterCelebration = true ∧
    (canonical_to_blindA_wellspring M).secretPrayerRemainsEcclesial = true ∧
    (canonical_to_blindA_wellspring M).communionWithHolyTrinity = true ∧
    (canonical_to_blindA_wellspring M).mediation.primaryTarget ≠ .toCreatureAsMediator ∧
    (canonical_to_blindA_wellspring M).mediation.mediationMode ≠ .mechanicalMagicFormula ∧
    (canonical_to_blindA_wellspring M).mediation.mediationMode ≠ .byHumanEffortAlone := by
  have hcan := canonical_to_blindA_wellspring_isCanonical M hB
  have hint := FormalCCC.BlindA.Pillar4.WellspringsOfPrayer.wellspring_internalizes_during_and_after hcan
  have hsec := FormalCCC.BlindA.Pillar4.WellspringsOfPrayer.secret_prayer_remains_ecclesial_and_trinitarian hcan
  have hdis := FormalCCC.BlindA.Pillar4.WellspringsOfPrayer.wellspring_rejects_prayer_distortions hcan
  refine ⟨fun op => FormalCCC.BlindA.Pillar4.WellspringsOfPrayer.wellspring_performs_all_operations hcan op,
    hint.1, hint.2.1, hint.2.2.1, hint.2.2.2,
    hsec.1, hsec.2.1,
    hdis.1, hdis.2.2.2.1, hdis.2.2.2.2.1⟩

end FormalCCC.Adjudicated.Pillar4.WellspringsOfPrayer
