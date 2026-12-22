import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar4
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.ImplicitPremises.Pillar4.BattleOfPrayer_HourOfJesus

/-!
Adjudicated canonical formalization of Pillar 4 Cluster
`P4_08_BattleOfPrayer_HourOfJesus` (`CCC 2725..2758`, cross-article
`inBriefBlock_78` / `B78*`, `isCrossArticle := true`):
- Independent adjudication and textual audit from
  `FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus` (`BlindB` track not
  assigned/present for this Tier 3 cluster; divergences and cross-article
  bridges recorded as `DIV-P4-08xx` in the adjudication handoff).
- Covers all `34 / 34` paragraphs: `18` `R3_DEONTIC` (`13` body:
  `2725, 2727..2730, 2732..2733, 2736..2737, 2742..2745` + `5` *In Brief*:
  `2752, 2753, 2754, 2755, 2757`) and `16` `R4_PASTORAL` (`2726, 2731,
  2734..2735, 2738..2741, 2746..2751, 2756, 2758`, with `11`
  `LiturgicalPrayerAnchor` wrappers).
- Separates unconstrained `CanonicalBattleOfPrayerModel : Type 1` (exposing
  `Ω₀`-ready singletons, `Person`, `PrayerAct`, `toKernelPrayerAct`, and
  toggleable booleans with zero proof fields) from frozen
  `CanonicalBattleOfPrayerBody : Prop` so every Stage 3 heresy mutant
  (acedia, presumption/Pelagianism, fatalistic quietism, magical coercion,
  unforgiving petition, and `OneElementBattleCollapse`) is
  counterfeit-satisfiable without `Body`.
- Explicitly imports and applies `IP-2620 .. IP-2624` from
  `FormalCCC.ImplicitPremises.Pillar4.BattleOfPrayer_HourOfJesus` for `2726`/`2731`
  cross-register bridges, `2744` `openToGrace`, `2755` acedia warning, and the
  `B78*` cross-article boundary (`2746..2751 -> 2758`).
-/

namespace FormalCCC.Adjudicated.Pillar4.BattleOfPrayer_HourOfJesus

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar4.BattleOfPrayer_HourOfJesus

/-! ## Section 0: Re-Exported Unified Taxonomies & *In Brief* Cores (`BlindA`) -/

abbrev SpiritualCombatEnemy :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.SpiritualCombatEnemy
abbrev WorldlyMentalityError :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.WorldlyMentalityError
abbrev PerceivedFailureSource :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.PerceivedFailureSource
abbrev RemedialVirtue :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.RemedialVirtue
abbrev DistractionDomain :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.DistractionDomain
abbrev LackOfFaithManifestation :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.LackOfFaithManifestation
abbrev PetitionDistortion :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.PetitionDistortion
abbrev LifeSituation :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.LifeSituation
abbrev BattleFactOfFaith :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.BattleFactOfFaith
abbrev BattleOfPrayer_BodyCore :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.BattleOfPrayer_BodyCore
abbrev InBrief2752_Core :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.InBrief2752_Core
abbrev InBrief2753_Core :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.InBrief2753_Core
abbrev InBrief2754_Core :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.InBrief2754_Core
abbrev InBrief2755_Core :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.InBrief2755_Core
abbrev InBrief2757_Core :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.InBrief2757_Core

/-! ## Section 1: Cross-Article Block `B78*` Alignment & `R4_PASTORAL` Anchors (`16/16`) -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Verified cluster descriptor for `P4_08_BattleOfPrayer_HourOfJesus` (`CCC 2725..2758`).
-/
def adjClusterRef_P4_08 : ClusterRef :=
  { clusterId := "P4_08_BattleOfPrayer_HourOfJesus"
    pillar := 4
    startId := 2725
    endId := 2758
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Ordered slice of all `34` structural nodes (`CCC 2725..2758`) across
`p4Chunk03` (offsets `17..49`) and `p4Chunk04` (offset `0`).
-/
def adjBattleNodes : List ParagraphNode :=
  p4Chunk03.drop 17 ++ p4Chunk04.take 1

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2726 span=0..577 register=R4_PASTORAL
@provenance ccc_id=2727 span=0..794 register=R3_DEONTIC
@provenance ccc_id=2728 span=0..569 register=R3_DEONTIC
@provenance ccc_id=2729 span=0..642 register=R3_DEONTIC
@provenance ccc_id=2730 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2731 span=0..551 register=R4_PASTORAL
@provenance ccc_id=2732 span=0..607 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
@provenance ccc_id=2734 span=0..366 register=R4_PASTORAL
@provenance ccc_id=2735 span=0..392 register=R4_PASTORAL
@provenance ccc_id=2736 span=0..331 register=R3_DEONTIC
@provenance ccc_id=2737 span=0..753 register=R3_DEONTIC
@provenance ccc_id=2738 span=0..278 register=R4_PASTORAL
@provenance ccc_id=2739 span=0..220 register=R4_PASTORAL
@provenance ccc_id=2740 span=0..272 register=R4_PASTORAL
@provenance ccc_id=2741 span=0..458 register=R4_PASTORAL
@provenance ccc_id=2742 span=0..676 register=R3_DEONTIC
@provenance ccc_id=2743 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
@provenance ccc_id=2746 span=0..336 register=R4_PASTORAL
@provenance ccc_id=2747 span=0..229 register=R4_PASTORAL
@provenance ccc_id=2748 span=0..326 register=R4_PASTORAL
@provenance ccc_id=2749 span=0..573 register=R4_PASTORAL
@provenance ccc_id=2750 span=0..372 register=R4_PASTORAL
@provenance ccc_id=2751 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2752 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2753 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2754 span=0..143 register=R3_DEONTIC
@provenance ccc_id=2755 span=0..156 register=R3_DEONTIC
@provenance ccc_id=2756 span=0..184 register=R4_PASTORAL
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Full structural verification of cross-article block `inBriefBlock_78` (`B78*`),
exact `34`-node IDs, `nodeValid`, and register totals (`0 R1, 0 R2, 18 R3, 16 R4`).
-/
theorem adjudicated_inBriefBlock_B78_cross_article_aligned :
    adjClusterRef_P4_08.isValid = true ∧
    inBriefBlock_78.blockId = "B78" ∧
    inBriefBlock_78.pillar = 4 ∧
    blockValid inBriefBlock_78 = true ∧
    inBriefBlock_78.isCrossArticle = true ∧
    inBriefBlock_78.bodyIds = List.range' 2725 27 ∧
    inBriefBlock_78.inBriefIds = List.range' 2752 7 ∧
    adjBattleNodes.length = 34 ∧
    adjBattleNodes.map (·.cccId) = List.range' 2725 34 ∧
    adjBattleNodes.all nodeValid = true ∧
    adjBattleNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjBattleNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjBattleNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 18 ∧
    adjBattleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 16 := by
  decide

abbrev adjPastoralAnchor2726 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.pastoralAnchor2726
abbrev adjLiturgicalAnchor2731 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.liturgicalAnchor2731
abbrev adjLiturgicalAnchor2746 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.liturgicalAnchor2746
abbrev adjLiturgicalAnchor2750 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.liturgicalAnchor2750
abbrev adjPastoralAnchor2756 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.pastoralAnchor2756
abbrev adjLiturgicalAnchor2758 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.liturgicalAnchor2758
abbrev adjAllPastoralAnchors := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.allPastoralAnchors
abbrev adjAllLiturgicalAnchors := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.allLiturgicalAnchors

/--
@provenance ccc_id=2726 span=0..577 register=R4_PASTORAL
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Confirms all `16` `R4_PASTORAL` anchors and `11` `LiturgicalPrayerAnchor` wrappers
for `P4_08_BattleOfPrayer_HourOfJesus` remain verified, unique, and properly typed.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjAllPastoralAnchors.length = 16 ∧
    adjAllLiturgicalAnchors.length = 11 ∧
    (adjAllPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    adjAllPastoralAnchors.all (fun pa => pa.node.primaryRegister == .R4_PASTORAL) = true ∧
    adjAllPastoralAnchors.all (fun pa => pa.span.fitsNode pa.node) = true ∧
    adjAllLiturgicalAnchors.all (fun la => la.disposesToOpenReception) = true :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.pastoral_anchors_verified

/-! ## Section 2: Unconstrained `Ω₀`-Ready Canonical Model -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Unconstrained model signature for `P4_08_BattleOfPrayer_HourOfJesus`.
Zero proof fields: every heresy mutant (acedia, presumption/Pelagianism,
fatalistic quietism, magical coercion, unforgiving petition, and one-element
collapse) is counterfeit-satisfiable without `CanonicalBattleOfPrayerBody`.
Shared `Ω₀` singletons and carriers (`Person`, `PrayerAct`, `toKernelPrayerAct`)
bind directly by `rfl` in Stage 3 `Models/Pillar4/BattleOfPrayer_HourOfJesus.lean`.
-/
structure CanonicalBattleOfPrayerModel : Type 1 where
  -- Shared `Ω₀` ontological & prayer singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  primaryCausality : PrimaryCausality
  grace : GraceGift
  cooperation : GraceFreeWillCooperation
  prayerMediation : PrayerMediation
  prayerTaxonomy : PrayerTaxonomy
  filialPetitionOrder : FilialPetitionOrder
  prayerPerseverance : PrayerPerseverance
  -- Shared `Ω₀` carriers & exemplars
  Person : Type
  PrayerAct : Type
  toKernelPrayerAct : PrayerAct → MoralAct
  perseveringPerson : Person
  acediaPerson : Person
  personOpenToGrace : Person → Prop
  perseveringAct : PrayerAct
  presumptuousAct : PrayerAct
  acediaAct : PrayerAct
  -- Verified `R4_PASTORAL` anchor slots used in `B78*` bridges
  anchor2726 : PastoralAnchor
  anchor2731 : LiturgicalPrayerAnchor
  anchor2746 : LiturgicalPrayerAnchor
  anchor2750 : LiturgicalPrayerAnchor
  anchor2756 : PastoralAnchor
  anchor2758 : LiturgicalPrayerAnchor
  -- Toggleable `R3_DEONTIC` body fields (`13` body paragraphs)
  graceGiftAndDeterminedEffort : Bool
  enemyResisted : SpiritualCombatEnemy → Bool
  habitualLifeMatchesHabitualPrayer : Bool
  rejectsWorldlyError : WorldlyMentalityError → Bool
  failureSourceConfronted : PerceivedFailureSource → Bool
  coreVirtueCultivated : RemedialVirtue → Bool
  distractionDomainRecognized : DistractionDomain → Bool
  turnBackToHeartNotHuntingDistraction : Bool
  distractionRevealsAttachment : Bool
  vigilanceTowardParousiaAndToday : Bool
  unbeliefManifestationDiagnosed : LackOfFaithManifestation → Bool
  apartFromChristNothingAdmitted : Bool
  presumptionOpensToAcedia : Bool
  discouragementOppositeOfPresumption : Bool
  humbleDistressYieldsConstancy : Bool
  humanIgnoranceOfRightPetition : Bool
  fatherAwaitsPetitionForFilialFreedom : Bool
  spiritTeachesDivineWill : Bool
  petitionDistortionAvoided : PetitionDistortion → Bool
  alignedWithSpiritIsHeard : Bool
  delayExercisesDesireForGreaterGift : Bool
  unceasingPrayerDistinctFromConstantLabor : Bool
  loveSustainsUnceasingFervor : Bool
  factOfFaithAffirmed : BattleFactOfFaith → Bool
  possibleInSituation : LifeSituation → Bool
  christianTimeUnderRisenChrist : Bool
  prayingPreventsReturnToSinSlavery : Bool
  vitalNecessityMaximAcknowledged : Bool
  prayerUnitedWithGoodWorks : Bool
  sameLoveAndConformityInLifeAndPrayer : Bool
  -- Unconstrained `IP-2620 .. IP-2624` targets (NOT locked in `Body`)
  erroneousConceptions2726Summary : Prop
  drynessConversion2731Summary : Prop
  vitalNecessityMercyContext : Prop
  acediaPresumptionSummary2755 : Prop
  article3PriestlyHour2758Summary : Prop

/-! ## Section 3: Frozen Canonical Body (`CCC 2725..2751`) -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2727 span=0..794 register=R3_DEONTIC
@provenance ccc_id=2728 span=0..569 register=R3_DEONTIC
@provenance ccc_id=2729 span=0..642 register=R3_DEONTIC
@provenance ccc_id=2730 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2732 span=0..607 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
@provenance ccc_id=2736 span=0..331 register=R3_DEONTIC
@provenance ccc_id=2737 span=0..753 register=R3_DEONTIC
@provenance ccc_id=2742 span=0..676 register=R3_DEONTIC
@provenance ccc_id=2743 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Frozen canonical Body specification for `P4_08_BattleOfPrayer_HourOfJesus`.
The five `IP-2620 .. IP-2624` target propositions remain deliberately
unconstrained so each `implicit-premise` stays strictly non-redundant.
-/
structure CanonicalBattleOfPrayerBody (M : CanonicalBattleOfPrayerModel) : Prop where
  -- Shared `Ω₀` singleton coherence & canonicality
  mediationTrinityEq : M.prayerMediation.trinity = M.trinity
  mediationGraceEq : M.prayerMediation.grace = M.grace
  petitionCreatorEq : M.filialPetitionOrder.creator = M.creator
  petitionCausalityEq : M.filialPetitionOrder.primaryCausality = M.primaryCausality
  perseveranceCooperationEq : M.prayerPerseverance.cooperation = M.cooperation
  perseveranceAnchor2750 : M.prayerPerseverance.liturgicalAnchor.anchor.node.cccId = 2750
  mediationCanonical : M.prayerMediation.isCanonical = true
  taxonomyCanonical : M.prayerTaxonomy.isCanonical = true
  petitionOrderCanonical : M.filialPetitionOrder.isCanonical = true
  perseveranceCanonical : M.prayerPerseverance.isCanonical = true
  -- Non-degenerate `Person` & `PrayerAct` witnesses
  distinctPersons : M.perseveringPerson ≠ M.acediaPerson
  perseveringOpen : M.personOpenToGrace M.perseveringPerson
  acediaClosed : ¬ M.personOpenToGrace M.acediaPerson
  distinctActs : M.perseveringAct ≠ M.acediaAct ∧ M.perseveringAct ≠ M.presumptuousAct
  perseveringGood : (M.toKernelPrayerAct M.perseveringAct).evaluateObjective = .morallyGood
  presumptuousEvil : (M.toKernelPrayerAct M.presumptuousAct).evaluateObjective = .morallyEvil
  acediaEvil : (M.toKernelPrayerAct M.acediaAct).evaluateObjective = .morallyEvil
  -- Verified `R4_PASTORAL` anchor bindings
  anchor2726Id : M.anchor2726.node.cccId = 2726
  anchor2731Id : M.anchor2731.anchor.node.cccId = 2731
  anchor2731Open : M.anchor2731.disposesToOpenReception = true
  anchor2746Id : M.anchor2746.anchor.node.cccId = 2746
  anchor2750Id : M.anchor2750.anchor.node.cccId = 2750
  anchor2756Id : M.anchor2756.node.cccId = 2756
  anchor2758Id : M.anchor2758.anchor.node.cccId = 2758
  -- Body `R3_DEONTIC` obligations (`13` body paragraphs)
  graceAndEffort : M.graceGiftAndDeterminedEffort = true
  enemiesAll : ∀ e, M.enemyResisted e = true
  habitualMatch : M.habitualLifeMatchesHabitualPrayer = true
  worldlyErrorsAll : ∀ err, M.rejectsWorldlyError err = true
  failuresAll : ∀ f, M.failureSourceConfronted f = true
  virtuesCore :
    M.coreVirtueCultivated .humility = true ∧
    M.coreVirtueCultivated .trust = true ∧
    M.coreVirtueCultivated .perseverance = true ∧
    M.coreVirtueCultivated .vigilance = true ∧
    M.coreVirtueCultivated .faith = true
  distractionDomainsAll : ∀ d, M.distractionDomainRecognized d = true
  turnBackHeart : M.turnBackToHeartNotHuntingDistraction = true
  revealsAttachment : M.distractionRevealsAttachment = true
  vigilanceParousia : M.vigilanceTowardParousiaAndToday = true
  unbeliefAll : ∀ u, M.unbeliefManifestationDiagnosed u = true
  apartFromChrist : M.apartFromChristNothingAdmitted = true
  presumptionAcedia : M.presumptionOpensToAcedia = true
  discouragementOpposite : M.discouragementOppositeOfPresumption = true
  humbleConstancy : M.humbleDistressYieldsConstancy = true
  humanIgnorance : M.humanIgnoranceOfRightPetition = true
  fatherAwaitsFreedom : M.fatherAwaitsPetitionForFilialFreedom = true
  spiritTeachesWill : M.spiritTeachesDivineWill = true
  distortionsAll : ∀ pd, M.petitionDistortionAvoided pd = true
  alignedHeard : M.alignedWithSpiritIsHeard = true
  delayExercises : M.delayExercisesDesireForGreaterGift = true
  distinctFromLabor : M.unceasingPrayerDistinctFromConstantLabor = true
  loveFervor : M.loveSustainsUnceasingFervor = true
  factsAll : ∀ ff, M.factOfFaithAffirmed ff = true
  situationsAll : ∀ s, M.possibleInSituation s = true
  risenChristTime : M.christianTimeUnderRisenChrist = true
  preventsSinSlavery : M.prayingPreventsReturnToSinSlavery = true
  vitalNecessityMaxim : M.vitalNecessityMaximAcknowledged = true
  unitedWithWorks : M.prayerUnitedWithGoodWorks = true
  sameLoveConformity : M.sameLoveAndConformityInLifeAndPrayer = true

/-! ## Section 4: Lossless Projection to `BlindA` & Substantive Body Theorems -/

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Lossless projection from an adjudicated `(M, hB)` pair into
`FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.BattleOfPrayer_BodyCore`.
-/
def canonical_to_blindA_bodyCore (M : CanonicalBattleOfPrayerModel)
    (hB : CanonicalBattleOfPrayerBody M) : BattleOfPrayer_BodyCore where
  perseverance := M.prayerPerseverance
  perseveranceCanonical := hB.perseveranceCanonical
  petitionOrder := M.filialPetitionOrder
  petitionOrderCanonical := hB.petitionOrderCanonical
  graceGiftAndDeterminedEffort := M.graceGiftAndDeterminedEffort
  enemyResisted := M.enemyResisted
  habitualLifeMatchesHabitualPrayer := M.habitualLifeMatchesHabitualPrayer
  rejectsWorldlyError := M.rejectsWorldlyError
  failureSourceConfronted := M.failureSourceConfronted
  coreVirtueCultivated := M.coreVirtueCultivated
  distractionDomainRecognized := M.distractionDomainRecognized
  turnBackToHeartNotHuntingDistraction := M.turnBackToHeartNotHuntingDistraction
  distractionRevealsAttachment := M.distractionRevealsAttachment
  vigilanceTowardParousiaAndToday := M.vigilanceTowardParousiaAndToday
  unbeliefManifestationDiagnosed := M.unbeliefManifestationDiagnosed
  apartFromChristNothingAdmitted := M.apartFromChristNothingAdmitted
  presumptionOpensToAcedia := M.presumptionOpensToAcedia
  discouragementOppositeOfPresumption := M.discouragementOppositeOfPresumption
  humbleDistressYieldsConstancy := M.humbleDistressYieldsConstancy
  humanIgnoranceOfRightPetition := M.humanIgnoranceOfRightPetition
  fatherAwaitsPetitionForFilialFreedom := M.fatherAwaitsPetitionForFilialFreedom
  spiritTeachesDivineWill := M.spiritTeachesDivineWill
  petitionDistortionAvoided := M.petitionDistortionAvoided
  alignedWithSpiritIsHeard := M.alignedWithSpiritIsHeard
  delayExercisesDesireForGreaterGift := M.delayExercisesDesireForGreaterGift
  unceasingPrayerDistinctFromConstantLabor := M.unceasingPrayerDistinctFromConstantLabor
  loveSustainsUnceasingFervor := M.loveSustainsUnceasingFervor
  factOfFaithAffirmed := M.factOfFaithAffirmed
  possibleInSituation := M.possibleInSituation
  christianTimeUnderRisenChrist := M.christianTimeUnderRisenChrist
  prayingPreventsReturnToSinSlavery := M.prayingPreventsReturnToSinSlavery
  vitalNecessityMaximAcknowledged := M.vitalNecessityMaximAcknowledged
  prayerUnitedWithGoodWorks := M.prayerUnitedWithGoodWorks
  sameLoveAndConformityInLifeAndPrayer := M.sameLoveAndConformityInLifeAndPrayer

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Every model satisfying `CanonicalBattleOfPrayerBody` projects to a canonical
`BlindA.BattleOfPrayer_BodyCore`.
-/
theorem canonical_to_blindA_isCanonical {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M) :
    (canonical_to_blindA_bodyCore M hB).isCanonical = true := by
  simp [FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.BattleOfPrayer_BodyCore.isCanonical,
    canonical_to_blindA_bodyCore,
    hB.graceAndEffort, hB.enemiesAll, hB.habitualMatch, hB.worldlyErrorsAll,
    hB.failuresAll, hB.virtuesCore.1, hB.virtuesCore.2.1, hB.virtuesCore.2.2.1,
    hB.virtuesCore.2.2.2.1, hB.virtuesCore.2.2.2.2,
    hB.distractionDomainsAll, hB.turnBackHeart, hB.revealsAttachment,
    hB.vigilanceParousia, hB.unbeliefAll, hB.apartFromChrist,
    hB.presumptionAcedia, hB.discouragementOpposite, hB.humbleConstancy,
    hB.humanIgnorance, hB.fatherAwaitsFreedom, hB.spiritTeachesWill,
    hB.distortionsAll, hB.alignedHeard, hB.delayExercises,
    hB.distinctFromLabor, hB.loveFervor, hB.factsAll, hB.situationsAll,
    hB.risenChristTime, hB.preventsSinSlavery, hB.vitalNecessityMaxim,
    hB.unitedWithWorks, hB.sameLoveConformity]

/--
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2736 span=0..331 register=R3_DEONTIC
Zero heresy modes for any canonical `P4_08_BattleOfPrayer_HourOfJesus` model
under `Kernel.evaluatePrayerHeresy`.
-/
theorem adjudicated_p4_08_zero_heresy {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M) :
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none :=
  canonical_prayer_has_no_heresy hB.mediationCanonical hB.petitionOrderCanonical hB.perseveranceCanonical

/--
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
Applies explicit premise `IP-2622` to preserve `RecipientDisposition.openToGrace`
and preceding divine grace initiative alongside the moral-necessity maxim in `CCC 2744`.
-/
theorem ccc2744_openToGrace_via_ip2622 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP22 : IP2622_PrayerVitalNecessityOpenToGraceBridge
      M.prayerPerseverance
      (M.vitalNecessityMaximAcknowledged = true)
      M.vitalNecessityMercyContext) :
    M.prayerPerseverance.disposition.openToGrace = true ∧
    M.prayerPerseverance.disposition.freeOfMoralObstacle = true ∧
    M.prayerPerseverance.cooperation.precedingDivineInitiative = true ∧
    M.vitalNecessityMercyContext := by
  have hog := prayerPerseverance_entails_openToGrace hB.perseveranceCanonical
  have hgi := prayerPerseverance_requires_grace_initiative hB.perseveranceCanonical
  have hdry := prayerPerseverance_blocks_combat_failure hB.perseveranceCanonical .drynessDespair
  exact ⟨hog.1, hog.2, hgi.1,
         hIP22.contextualizeVitalNecessityInGrace hB.vitalNecessityMaxim hog.1 hgi.1 hdry⟩

/-! ## Section 5: Cross-Article `B78*` (`2752..2758`) Entailments Using `IP-2620 .. IP-2624` -/

/--
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
@provenance ccc_id=2746 span=0..336 register=R4_PASTORAL
@provenance ccc_id=2750 span=0..372 register=R4_PASTORAL
Summary core capturing the cross-article `B78*` boundary linking Article 3
(`2746..2751`, incl. `2750`) into *In Brief* `2758`.
-/
structure InBrief2758_Core where
  anchor2758Id : Nat
  article3Anchor2746Id : Nat
  article3Anchor2750Id : Nat
  isCrossArticle : Bool
  unitedWithHourOfJesus : Bool
  bridgeConfirmed : Prop

/--
@provenance ccc_id=2752 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
Direct entailment of `InBrief2752_Core` from `R3_DEONTIC` body `2725`.
-/
theorem body_entails_inBrief2752 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M) :
    ∃ s : InBrief2752_Core,
      s.presupposesEffortAndGrace = true ∧
      s.resistsSelfAndTempter = true ∧
      s.liveAsWePrayInseparable = true :=
  FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.battleOfPrayer_2752_from_body
    (canonical_to_blindA_isCanonical hB)

/--
@provenance ccc_id=2753 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2726 span=0..577 register=R4_PASTORAL
@provenance ccc_id=2727 span=0..794 register=R3_DEONTIC
@provenance ccc_id=2728 span=0..569 register=R3_DEONTIC
Entails `InBrief2753_Core` via explicit cross-register premise `IP-2620` (`2726` `R4`).
-/
theorem body_entails_inBrief2753_via_ip2620 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP20 : IP2620_ErroneousConceptionsFrom2726Bridge
      M.anchor2726
      (∀ err, M.rejectsWorldlyError err = true)
      (M.failureSourceConfronted .discouragementInDryness = true)
      M.erroneousConceptions2726Summary) :
    ∃ s : InBrief2753_Core,
      s.confrontsErroneousConceptionsFromR4 = true ∧
      s.confrontsWorldlyCurrents = true ∧
      s.confrontsExperienceOfFailure = true ∧
      s.remedyHumilityTrustPerseverance = true ∧
      M.erroneousConceptions2726Summary := by
  have hsum : M.erroneousConceptions2726Summary :=
    hIP20.promoteErroneousConceptionsAnchor hB.anchor2726Id
      hB.worldlyErrorsAll (hB.failuresAll .discouragementInDryness)
  exact ⟨{ confrontsErroneousConceptionsFromR4 := M.anchor2726.node.cccId == 2726
           confrontsWorldlyCurrents :=
             M.rejectsWorldlyError .scientisticVerificationism &&
             M.rejectsWorldlyError .utilitarianProductivism &&
             M.rejectsWorldlyError .hedonisticComfortCriterion &&
             M.rejectsWorldlyError .escapistFlightFromReality
           confrontsExperienceOfFailure := M.failureSourceConfronted .discouragementInDryness
           remedyHumilityTrustPerseverance :=
             M.coreVirtueCultivated .humility &&
             M.coreVirtueCultivated .trust &&
             M.coreVirtueCultivated .perseverance },
         by rw [hB.anchor2726Id]; rfl,
         by simp [hB.worldlyErrorsAll],
         hB.failuresAll .discouragementInDryness,
         by simp [hB.virtuesCore.1, hB.virtuesCore.2.1, hB.virtuesCore.2.2.1],
         hsum⟩

/--
@provenance ccc_id=2754 span=0..143 register=R3_DEONTIC
@provenance ccc_id=2729 span=0..642 register=R3_DEONTIC
@provenance ccc_id=2730 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2731 span=0..551 register=R4_PASTORAL
Entails `InBrief2754_Core` via explicit cross-register premise `IP-2621` (`2731` `R4`).
-/
theorem body_entails_inBrief2754_via_ip2621 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP21 : IP2621_DrynessAndConversionFrom2731Bridge
      M.anchor2731
      (M.prayerPerseverance.hasCombatFailure .distractionUnchecked = false)
      (M.prayerPerseverance.hasCombatFailure .drynessDespair = false)
      M.drynessConversion2731Summary) :
    ∃ s : InBrief2754_Core,
      s.identifiesDistraction = true ∧
      s.identifiesDrynessFromR4 = true ∧
      s.remedyFaithVigilance = true ∧
      s.remedyConversionFromR4 = true ∧
      M.drynessConversion2731Summary := by
  have hdist := prayerPerseverance_blocks_combat_failure hB.perseveranceCanonical .distractionUnchecked
  have hdry := prayerPerseverance_blocks_combat_failure hB.perseveranceCanonical .drynessDespair
  have hsum : M.drynessConversion2731Summary :=
    hIP21.promoteDrynessConversionAnchor hB.anchor2731Id hB.anchor2731Open hdist hdry
  exact ⟨{ identifiesDistraction := M.distractionDomainRecognized .contemplativePrayer
           identifiesDrynessFromR4 := !M.prayerPerseverance.hasCombatFailure .drynessDespair
           remedyFaithVigilance :=
             M.coreVirtueCultivated .faith && M.vigilanceTowardParousiaAndToday
           remedyConversionFromR4 := M.anchor2731.disposesToOpenReception },
         hB.distractionDomainsAll .contemplativePrayer,
         by simp [hdry],
         by simp [hB.virtuesCore.2.2.2.2, hB.vigilanceParousia],
         hB.anchor2731Open,
         hsum⟩

/--
@provenance ccc_id=2755 span=0..156 register=R3_DEONTIC
@provenance ccc_id=2732 span=0..607 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
Entails `InBrief2755_Core` via explicit premise `IP-2623` (unbelief, presumption, and acedia).
-/
theorem body_entails_inBrief2755_via_ip2623 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP23 : IP2623_AcediaFromPresumptionAndFaithLossBridge
      (M.unbeliefManifestationDiagnosed .godAsLastResort = true)
      (M.presumptionOpensToAcedia = true)
      (M.prayerPerseverance.hasCombatFailure .acediaSloth = false)
      M.acediaPresumptionSummary2755) :
    ∃ s : InBrief2755_Core,
      s.warnsLackOfFaith = true ∧
      s.warnsAcediaFromLaxAscesis = true ∧
      s.blocksPresumptionAndAcedia = true ∧
      M.acediaPresumptionSummary2755 := by
  have h55 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.battleOfPrayer_2755_from_body
    (canonical_to_blindA_isCanonical hB)
  have haced := prayerPerseverance_blocks_combat_failure hB.perseveranceCanonical .acediaSloth
  have hsum : M.acediaPresumptionSummary2755 :=
    hIP23.condenseUnbeliefAndAcediaWarning
      (hB.unbeliefAll .godAsLastResort) hB.presumptionAcedia haced
  rcases h55 with ⟨s, hs1, hs2, hs3⟩
  exact ⟨s, hs1, hs2, hs3, hsum⟩

/--
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2742 span=0..676 register=R3_DEONTIC
@provenance ccc_id=2743 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
Entails `InBrief2757_Core` from `2742..2745` while explicitly applying `IP-2622`
so `CCC 2744` preserves `RecipientDisposition.openToGrace`.
-/
theorem body_entails_inBrief2757_via_ip2622 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP22 : IP2622_PrayerVitalNecessityOpenToGraceBridge
      M.prayerPerseverance
      (M.vitalNecessityMaximAcknowledged = true)
      M.vitalNecessityMercyContext) :
    ∃ s : InBrief2757_Core,
      s.alwaysPossibleAffirmed = true ∧
      s.vitalNecessityAffirmed = true ∧
      s.inseparableFromLifeAffirmed = true ∧
      M.prayerPerseverance.disposition.openToGrace = true ∧
      M.vitalNecessityMercyContext := by
  have h57 := FormalCCC.BlindA.Pillar4.BattleOfPrayer_HourOfJesus.battleOfPrayer_2757_from_body
    (canonical_to_blindA_isCanonical hB)
  have h44 := ccc2744_openToGrace_via_ip2622 hB hIP22
  rcases h57 with ⟨s, hs1, hs2, hs3⟩
  exact ⟨s, hs1, hs2, hs3, h44.1, h44.2.2.2⟩

/--
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
@provenance ccc_id=2746 span=0..336 register=R4_PASTORAL
@provenance ccc_id=2750 span=0..372 register=R4_PASTORAL
@provenance ccc_id=2756 span=0..184 register=R4_PASTORAL
Entails `InBrief2758_Core` across the `B78*` article boundary via explicit
premise `IP-2624` (`2746..2751 -> 2758`, linked to `2750` in `PrayerPerseverance`).
-/
theorem body_entails_b78_article3_boundary_via_ip2624 {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP24 : IP2624_B78CrossArticlePriestlyHourBridge
      M.anchor2746 M.anchor2750 M.anchor2758 M.prayerPerseverance
      M.article3PriestlyHour2758Summary) :
    ∃ s : InBrief2758_Core,
      s.anchor2758Id = 2758 ∧
      s.article3Anchor2746Id = 2746 ∧
      s.article3Anchor2750Id = 2750 ∧
      s.isCrossArticle = true ∧
      s.unitedWithHourOfJesus = true ∧
      M.anchor2756.node.cccId = 2756 ∧
      s.bridgeConfirmed ∧
      M.article3PriestlyHour2758Summary := by
  have hpp := hB.perseveranceCanonical
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at hpp
  have hunited : M.prayerPerseverance.unitedWithHourOfJesus = true := hpp.1.2
  have hsum : M.article3PriestlyHour2758Summary :=
    hIP24.linkArticle3PriestlyPrayerToB78Summary
      hB.anchor2746Id hB.anchor2750Id hB.anchor2758Id
      hB.perseveranceAnchor2750 hunited
  exact ⟨{ anchor2758Id := M.anchor2758.anchor.node.cccId
           article3Anchor2746Id := M.anchor2746.anchor.node.cccId
           article3Anchor2750Id := M.anchor2750.anchor.node.cccId
           isCrossArticle := inBriefBlock_78.isCrossArticle
           unitedWithHourOfJesus := M.prayerPerseverance.unitedWithHourOfJesus
           bridgeConfirmed := M.article3PriestlyHour2758Summary },
         hB.anchor2758Id, hB.anchor2746Id, hB.anchor2750Id,
         rfl, hunited, hB.anchor2756Id, hsum, hsum⟩

/--
@provenance ccc_id=2752 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2753 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2754 span=0..143 register=R3_DEONTIC
@provenance ccc_id=2755 span=0..156 register=R3_DEONTIC
@provenance ccc_id=2756 span=0..184 register=R4_PASTORAL
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2758 span=0..186 register=R4_PASTORAL
Master cross-article `B78*` entailment theorem integrating `IP-2620 .. IP-2624`,
preserving `openToGrace`, and verifying zero heresy modes under
`Kernel.evaluatePrayerHeresy`.
-/
theorem body_entails_b78_complete {M : CanonicalBattleOfPrayerModel}
    (hB : CanonicalBattleOfPrayerBody M)
    (hIP20 : IP2620_ErroneousConceptionsFrom2726Bridge
      M.anchor2726
      (∀ err, M.rejectsWorldlyError err = true)
      (M.failureSourceConfronted .discouragementInDryness = true)
      M.erroneousConceptions2726Summary)
    (hIP21 : IP2621_DrynessAndConversionFrom2731Bridge
      M.anchor2731
      (M.prayerPerseverance.hasCombatFailure .distractionUnchecked = false)
      (M.prayerPerseverance.hasCombatFailure .drynessDespair = false)
      M.drynessConversion2731Summary)
    (hIP22 : IP2622_PrayerVitalNecessityOpenToGraceBridge
      M.prayerPerseverance
      (M.vitalNecessityMaximAcknowledged = true)
      M.vitalNecessityMercyContext)
    (hIP23 : IP2623_AcediaFromPresumptionAndFaithLossBridge
      (M.unbeliefManifestationDiagnosed .godAsLastResort = true)
      (M.presumptionOpensToAcedia = true)
      (M.prayerPerseverance.hasCombatFailure .acediaSloth = false)
      M.acediaPresumptionSummary2755)
    (hIP24 : IP2624_B78CrossArticlePriestlyHourBridge
      M.anchor2746 M.anchor2750 M.anchor2758 M.prayerPerseverance
      M.article3PriestlyHour2758Summary) :
    M.erroneousConceptions2726Summary ∧
    M.drynessConversion2731Summary ∧
    M.vitalNecessityMercyContext ∧
    M.acediaPresumptionSummary2755 ∧
    M.article3PriestlyHour2758Summary ∧
    M.prayerPerseverance.disposition.openToGrace = true ∧
    inBriefBlock_78.isCrossArticle = true ∧
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none := by
  have h53 := body_entails_inBrief2753_via_ip2620 hB hIP20
  have h54 := body_entails_inBrief2754_via_ip2621 hB hIP21
  have h55 := body_entails_inBrief2755_via_ip2623 hB hIP23
  have h57 := body_entails_inBrief2757_via_ip2622 hB hIP22
  have h58 := body_entails_b78_article3_boundary_via_ip2624 hB hIP24
  rcases h53 with ⟨_, _, _, _, _, s53⟩
  rcases h54 with ⟨_, _, _, _, _, s54⟩
  rcases h55 with ⟨_, _, _, _, s55⟩
  rcases h57 with ⟨_, _, _, _, hog, s57⟩
  rcases h58 with ⟨_, _, _, _, _, _, _, _, s58⟩
  exact ⟨s53, s54, s57, s55, s58, hog, rfl, adjudicated_p4_08_zero_heresy hB⟩

end FormalCCC.Adjudicated.Pillar4.BattleOfPrayer_HourOfJesus
