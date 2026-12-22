import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.ImageOfGod
import FormalCCC.ImplicitPremises.Pillar3.ImageOfGod

/-!
Adjudicated canonical formalization of Cluster `P3_02_ImageOfGod`
(`CCC 1701..1715`, Tier 2, `inBriefBlock_46` / `B46`):
- Independently audits `FormalCCC.BlindA.Pillar3.ImageOfGod` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, and `FormalCCC.Kernel.MoralLawExt`.
- Covers all `15 / 15` paragraphs (`1701..1709` body + `1710..1715` *In Brief*;
  all `15` primary `R1_ONTOLOGY`, with `6` carrying secondary `R3_DEONTIC`).
- Hardens Track A (`DIV-P3-0201 .. DIV-P3-0205`):
  1. Separates unconstrained `CanonicalImageOfGodModel : Type 1` from
     `CanonicalImageOfGodBody : Prop` for upfront counterfeit-satisfiability.
  2. Promotes all seven explicit `B46` bridge hypotheses from inline `BlindA`
     definitions into cataloged `implicit-premise` structures
     (`IP-1980 .. IP-1986`) with non-redundancy countermodels.
  3. Verifies all `15` `secondaryRegisters` entries and all `9` non-empty
     `marginCrossRefs` lists (`1701..1709`) alongside `inBriefBlock_46`.
  4. Exposes `Ω₀`-compatible singleton fields (`trinity`, `creator`, `creature`,
     `humanNature`, `originalSin`, `beatitudeTeleology`, `freedom`, `conscience`,
     `life`, `Person`, `Act`, `toKernelAct`) plus decoupled `personIsBaptized` /
     `personHasSanctifyingGrace` / `personIsBeliever` predicates for exact
     `= rfl` instantiation over `Ω₀` in Stage 3.
  5. Proves clean projection into `BlindA.Pillar3.ImageOfGod.ImageOfGodBody`.
-/

namespace FormalCCC.Adjudicated.Pillar3.ImageOfGod

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.ImageOfGod

/-! ## Section 0: Re-Exported Domain Taxonomies -/

abbrev ImageCondition := FormalCCC.BlindA.Pillar3.ImageOfGod.ImageCondition
abbrev SpiritualFaculty := FormalCCC.BlindA.Pillar3.ImageOfGod.SpiritualFaculty
abbrev LibertyMode := FormalCCC.BlindA.Pillar3.ImageOfGod.LibertyMode
abbrev AnthropologicalState := FormalCCC.BlindA.Pillar3.ImageOfGod.AnthropologicalState
abbrev LawDesignation := FormalCCC.BlindA.Pillar3.ImageOfGod.LawDesignation
abbrev StruggleDomain := FormalCCC.BlindA.Pillar3.ImageOfGod.StruggleDomain
abbrev RedemptiveGift := FormalCCC.BlindA.Pillar3.ImageOfGod.RedemptiveGift

/-! ## Section 1: Cluster `B46` Alignment & Full Metadata Verification -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Verified cluster descriptor for `P3_02_ImageOfGod` (`CCC 1701..1715`).
-/
def adjClusterRef_P3_02 : ClusterRef :=
  { clusterId := "P3_02_ImageOfGod"
    pillar := 3
    startId := 1701
    endId := 1715
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Ordered slice of all `15` structural nodes (`CCC 1701..1715`) from `p3Chunk00`.
-/
def adjImageOfGodNodes : List ParagraphNode :=
  (p3Chunk00.drop 10).take 15

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
@provenance ccc_id=1710 span=0..106 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
@provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Full structural verification of `inBriefBlock_46` (`B46`), exact `15`-node IDs,
primary register counts (`15 R1, 0 R2, 0 R3, 0 R4`), all `15` `secondaryRegisters`,
and all `9` non-empty `marginCrossRefs` lists (`1701..1709`).
-/
theorem adjudicated_inBriefBlock_B46_aligned :
    adjClusterRef_P3_02.isValid = true ∧
    inBriefBlock_46.blockId = "B46" ∧
    inBriefBlock_46.pillar = 3 ∧
    blockValid inBriefBlock_46 = true ∧
    inBriefBlock_46.isCrossArticle = false ∧
    inBriefBlock_46.bodyIds = List.range' 1701 9 ∧
    inBriefBlock_46.inBriefIds = [1710, 1711, 1712, 1713, 1714, 1715] ∧
    adjImageOfGodNodes.length = 15 ∧
    adjImageOfGodNodes.map (·.cccId) = List.range' 1701 15 ∧
    adjImageOfGodNodes.all nodeValid = true ∧
    adjImageOfGodNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 15 ∧
    adjImageOfGodNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjImageOfGodNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjImageOfGodNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (p3Chunk00[10]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[11]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[12]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[13]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[14]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[15]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[16]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[17]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[18]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[19]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[20]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[21]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk00[22]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[23]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[24]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk00[10]'(by decide)).marginCrossRefs = [359] ∧
    (p3Chunk00[11]'(by decide)).marginCrossRefs = [1878] ∧
    (p3Chunk00[12]'(by decide)).marginCrossRefs = [2258, 363] ∧
    (p3Chunk00[13]'(by decide)).marginCrossRefs = [30, 339] ∧
    (p3Chunk00[14]'(by decide)).marginCrossRefs = [1730] ∧
    (p3Chunk00[15]'(by decide)).marginCrossRefs = [1776] ∧
    (p3Chunk00[16]'(by decide)).marginCrossRefs = [397] ∧
    (p3Chunk00[17]'(by decide)).marginCrossRefs = [617] ∧
    (p3Chunk00[18]'(by decide)).marginCrossRefs = [1050, 1265] := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Unconstrained carrier model for `P3_02_ImageOfGod`. Contains NO doctrinal proof
fields so Stage 3 mutant refutations can construct explicit counterfeit `M_heretic`
instances without `CanonicalImageOfGodBody`. Every singleton and carrier type
matches `FormalCCC.Models.CanonicalUniverse.Ω₀` for exact `= rfl` projection.
-/
structure CanonicalImageOfGodModel : Type 1 where
  -- Shared `Ω₀` singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  originalSin : OriginalSinTransmission
  beatitudeTeleology : BeatitudeTeleology
  freedom : HumanFreedom
  conscience : ConscienceJudgment
  life : SupernaturalLife
  -- Shared `Ω₀` carriers & decoupled person predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  inCommunionWith : Person → Person → Prop
  personIsBeliever : Person → Prop
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personHasOriginalSinWound : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- 1701: Christological revelation, creation, disfigurement, restoration
  christRevealsHumanityAndVocation : Bool
  christRevealsInFatherMysteryAndLove : Bool
  createdInChristImageAndLikeness : Person → Prop
  imageConditionPossible : ImageCondition → Prop
  christRestoresAndEnnoblesImageByGrace : Prop
  -- 1702: Universal image and Trinitarian communion likeness
  hasDivineImage : Person → Prop
  imageShinesInCommunionLikeTrinity : Person → Person → Prop
  -- 1703: Spiritual immortal soul, willed for own sake, eternal beatitude destiny
  hasSpiritualImmortalSoul : Person → Prop
  onlyEarthlyCreatureWilledForOwnSake : Person → Prop
  destinedForEternalBeatitudeFromConception : Person → Prop
  orderedToGodFromConception : Person → Prop
  -- 1704: Spirit's light and power, intellect, free will, perfection in truth/good
  sharesInDivineSpiritLightAndPower : Person → Prop
  hasFaculty : Person → SpiritualFaculty → Prop
  reasonUnderstandsCreatedOrder : Person → Prop
  freeWillDirectsTowardTrueGood : Person → Prop
  findsPerfectionInSeekingLovingTrueGood : Person → Prop
  pursuesPerfectionInSeekingLovingTrueGood : Person → Prop
  -- 1705: Freedom as outstanding sign of divine image
  endowedWithFreedom : Person → Prop
  freedomIsOutstandingSignOfImage : Person → Prop
  trueFreedomIsOutstandingSignOfImage : LibertyMode → Prop
  -- 1706: Voice of God, obligation, conscience, love fulfillment, dignity witness
  recognizesDivineVoiceByReason : Person → Prop
  lawUrgesGoodAndAvoidEvil : LawDesignation → Prop
  obligedToFollowLaw : Person → LawDesignation → Prop
  lawHeardInConscience : Person → LawDesignation → Prop
  lawFulfilledInLoveOfGodAndNeighbor : LawDesignation → Prop
  moralLifeWitnessesPersonalDignity : Person → Prop
  -- 1707: Primal abuse, original-sin wound, inclination to evil, error, struggle
  enticedByEvilOneAbusedFreedom : Prop
  succumbedDidEvil : Prop
  stillDesiresGood : Person → Prop
  bearsWoundOfOriginalSin : Person → Prop
  inclinedToEvil : Person → Prop
  subjectToError : Person → Prop
  interiorlyDivided : Person → Prop
  woundedInExercisingFreedom : Person → LibertyMode → Prop
  lifeIsDramaticStruggle : StruggleDomain → Prop
  -- 1708: Christ's Passion, deliverance, merited Spirit life, restorative grace
  passionDeliversFromSatanAndSin : Prop
  passionMeritsNewSpiritLifeForUs : Prop
  graceRestoresDamagedNature : Prop
  -- 1709: Believer adoption, imitation, right action, charity, eternal glory
  becomesChildOfGodByAdoption : Person → Prop
  hasRedemptiveGift : Person → RedemptiveGift → Prop
  maturedInGraceBlossomsIntoEternalGlory : Person → Prop
  moralLifeIncreasedAndToReachFulfillment : Person → Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 1701..1709`) -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Frozen doctrinal body constraints covering every literal assertion of `CCC 1701..1709`
plus Kernel canonicity and cross-singleton equalities. The seven *In Brief* `B46`
extension predicates (`orderedToGodFromConception`,
`pursuesPerfectionInSeekingLovingTrueGood`, `trueFreedomIsOutstandingSignOfImage`,
`moralLaw` entries, `woundedInExercisingFreedom`, `.meritedNewSpiritLife`, and
`moralLifeIncreasedAndToReachFulfillment`) remain deliberately unconstrained here.
-/
structure CanonicalImageOfGodBody (M : CanonicalImageOfGodModel) : Prop where
  -- Kernel & singleton coherence
  humanNatureCanonical : M.humanNature.isCanonical = true
  originalSinCanonical : M.originalSin.isCanonical = true
  beatitudeCanonical : M.beatitudeTeleology.isCanonical = true
  freedomAuthentic : M.freedom.isAuthenticExercise = true
  conscienceAttuned : M.conscience.attunedToObjectiveOrder = true
  lifeActive : M.life.isActive = true
  humanNatureMatchesCreature : M.humanNature.creatureProfile = M.creature
  originalSinMatchesHumanNature : M.originalSin.humanNature = M.humanNature
  beatitudeMatchesCreator : M.beatitudeTeleology.creator = M.creator
  -- Non-degenerate human person domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  -- Literal assertions of CCC 1701..1709
  h1701_christologicalImage :
    M.christRevealsHumanityAndVocation = true ∧
    M.christRevealsInFatherMysteryAndLove = true ∧
    (∀ p, M.createdInChristImageAndLikeness p) ∧
    (∀ c : ImageCondition, M.imageConditionPossible c) ∧
    M.christRestoresAndEnnoblesImageByGrace
  h1702_universalImageAndCommunion :
    (∀ p, M.hasDivineImage p) ∧
    (∀ p q, M.inCommunionWith p q → M.imageShinesInCommunionLikeTrinity p q) ∧
    M.inCommunionWith M.firstPerson M.secondPerson
  h1703_spiritualImmortalSoul :
    (∀ p, M.hasSpiritualImmortalSoul p) ∧
    (∀ p, M.onlyEarthlyCreatureWilledForOwnSake p) ∧
    (∀ p, M.destinedForEternalBeatitudeFromConception p)
  h1704_spiritualPowers :
    (∀ p, M.sharesInDivineSpiritLightAndPower p) ∧
    (∀ p f, M.hasFaculty p f) ∧
    (∀ p, M.reasonUnderstandsCreatedOrder p) ∧
    (∀ p, M.freeWillDirectsTowardTrueGood p) ∧
    (∀ p, M.findsPerfectionInSeekingLovingTrueGood p)
  h1705_freedomAsImageSign :
    (∀ p, M.endowedWithFreedom p) ∧
    (∀ p, M.hasSpiritualImmortalSoul p → M.hasFaculty p .intellectReason →
      M.hasFaculty p .freeWill → M.freedomIsOutstandingSignOfImage p)
  h1706_moralVoiceAndConscience :
    (∀ p, M.recognizesDivineVoiceByReason p) ∧
    M.lawUrgesGoodAndAvoidEvil .divineVoiceUrgingGood ∧
    (∀ p, M.obligedToFollowLaw p .divineVoiceUrgingGood) ∧
    (∀ p, M.lawHeardInConscience p .divineVoiceUrgingGood) ∧
    M.lawFulfilledInLoveOfGodAndNeighbor .divineVoiceUrgingGood ∧
    (∀ p, M.moralLifeWitnessesPersonalDignity p)
  h1707_primalFallAndWound :
    M.enticedByEvilOneAbusedFreedom ∧
    M.succumbedDidEvil ∧
    (∀ p, M.stillDesiresGood p) ∧
    (∀ p, M.bearsWoundOfOriginalSin p) ∧
    (∀ p, M.inclinedToEvil p) ∧
    (∀ p, M.subjectToError p) ∧
    (∀ p, M.interiorlyDivided p) ∧
    (∀ d : StruggleDomain, M.lifeIsDramaticStruggle d)
  h1708_redemptivePassion :
    M.passionDeliversFromSatanAndSin ∧
    M.passionMeritsNewSpiritLifeForUs ∧
    M.graceRestoresDamagedNature
  h1709_filialAdoptionAndHoliness :
    (∀ p, M.personIsBeliever p → M.becomesChildOfGodByAdoption p) ∧
    (∀ p, M.personIsBeliever p → M.hasRedemptiveGift p .filialAdoption) ∧
    (∀ p, M.personIsBeliever p → M.hasRedemptiveGift p .abilityToImitateChrist) ∧
    (∀ p, M.personIsBeliever p → M.hasRedemptiveGift p .capacityForRightAction) ∧
    (∀ p, M.personIsBeliever p → M.hasRedemptiveGift p .perfectionOfCharityHoliness) ∧
    (∀ p, M.personIsBeliever p → M.maturedInGraceBlossomsIntoEternalGlory p)
  -- Decoupled grace invariant: `personIsBaptized` never implies `personHasSanctifyingGrace`
  graceSyncWithRedemption :
    ∀ p, M.personIsBeliever p → M.personHasSanctifyingGrace p → M.hasRedemptiveGift p .graceRestoresDamage

/-! ## Section 4: Frozen *In Brief* `B46` Predicates (`CCC 1710..1715`) -/

/-- @provenance ccc_id=1710 span=0..106 register=R1_ONTOLOGY -/
structure InBrief1710 (M : CanonicalImageOfGodModel) : Prop where
  christManifestsHumanityAndVocation : M.christRevealsHumanityAndVocation = true

/-- @provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY -/
structure InBrief1711_Core (M : CanonicalImageOfGodModel) : Prop where
  spiritualSoul : ∀ p, M.hasSpiritualImmortalSoul p
  intellectAndWill : ∀ p, M.hasFaculty p .intellectReason ∧ M.hasFaculty p .freeWill
  destinedForBeatitudeFromConception : ∀ p, M.destinedForEternalBeatitudeFromConception p
  findsPerfectionInTrueGood : ∀ p, M.findsPerfectionInSeekingLovingTrueGood p

/-- @provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY -/
structure InBrief1711_Full (M : CanonicalImageOfGodModel) : Prop extends InBrief1711_Core M where
  orderedToGodFromConception : ∀ p, M.orderedToGodFromConception p
  pursuesPerfectionInTrueGood : ∀ p, M.pursuesPerfectionInSeekingLovingTrueGood p

/-- @provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY -/
structure InBrief1712_Core (M : CanonicalImageOfGodModel) : Prop where
  freedomIsImageSign : ∀ p, M.freedomIsOutstandingSignOfImage p

/-- @provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY -/
structure InBrief1712_Full (M : CanonicalImageOfGodModel) : Prop extends InBrief1712_Core M where
  trueFreedomIsImageSign : M.trueFreedomIsOutstandingSignOfImage .orderedTrueFreedom

/-- @provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY -/
structure InBrief1713_Core (M : CanonicalImageOfGodModel) : Prop where
  obligedToDivineVoiceLaw : ∀ p, M.obligedToFollowLaw p .divineVoiceUrgingGood
  urgesGoodAvoidEvil : M.lawUrgesGoodAndAvoidEvil .divineVoiceUrgingGood
  heardInConscience : ∀ p, M.lawHeardInConscience p .divineVoiceUrgingGood

/-- @provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY -/
structure InBrief1713_Full (M : CanonicalImageOfGodModel) : Prop extends InBrief1713_Core M where
  obligedToMoralLaw : ∀ p, M.obligedToFollowLaw p .moralLaw
  moralLawUrgesGoodAvoidEvil : M.lawUrgesGoodAndAvoidEvil .moralLaw
  moralLawHeardInConscience : ∀ p, M.lawHeardInConscience p .moralLaw

/-- @provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY -/
structure InBrief1714_Core (M : CanonicalImageOfGodModel) : Prop where
  woundedByOriginalSin : ∀ p, M.bearsWoundOfOriginalSin p
  subjectToError : ∀ p, M.subjectToError p
  inclinedToEvil : ∀ p, M.inclinedToEvil p

/-- @provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY -/
structure InBrief1714_Full (M : CanonicalImageOfGodModel) : Prop extends InBrief1714_Core M where
  woundedInExercisingFreedom : ∀ p, M.woundedInExercisingFreedom p .orderedTrueFreedom

/-- @provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY -/
structure InBrief1715_Core (M : CanonicalImageOfGodModel) : Prop where
  meritedNewSpiritLifeForUs : M.passionMeritsNewSpiritLifeForUs
  believerAdopted : ∀ p, M.personIsBeliever p → M.becomesChildOfGodByAdoption p
  maturedBlossomsIntoGlory : ∀ p, M.personIsBeliever p → M.maturedInGraceBlossomsIntoEternalGlory p

/-- @provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY -/
structure InBrief1715_Full (M : CanonicalImageOfGodModel) : Prop extends InBrief1715_Core M where
  believerHasNewSpiritLife : ∀ p, M.personIsBeliever p → M.hasRedemptiveGift p .meritedNewSpiritLife
  moralLifeIncreasedToFulfillment :
    ∀ p, M.personIsBeliever p → M.moralLifeIncreasedAndToReachFulfillment p

/--
@provenance ccc_id=1710 span=0..106 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
@provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Joint *In Brief* `B46` summary predicate bundle (`CCC 1710..1715`).
-/
structure ImageOfGodInBriefPredicates (M : CanonicalImageOfGodModel) : Prop where
  ib1710 : InBrief1710 M
  ib1711 : InBrief1711_Full M
  ib1712 : InBrief1712_Full M
  ib1713 : InBrief1713_Full M
  ib1714 : InBrief1714_Full M
  ib1715 : InBrief1715_Full M

/-! ## Section 5: Direct & `IP`-Bridged `B46` Entailment Theorems -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1710 span=0..106 register=R1_ONTOLOGY
Direct zero-bridge entailment of `CCC 1710` from `CCC 1701`.
-/
theorem body_directly_entails_inBrief1710
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1710 M :=
  { christManifestsHumanityAndVocation := hB.h1701_christologicalImage.1 }

/--
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
Direct core of `CCC 1711` from `CCC 1703..1704`.
-/
theorem body_directly_entails_inBrief1711_core
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1711_Core M :=
  { spiritualSoul := hB.h1703_spiritualImmortalSoul.1
    intellectAndWill := fun p =>
      ⟨hB.h1704_spiritualPowers.2.1 p .intellectReason,
       hB.h1704_spiritualPowers.2.1 p .freeWill⟩
    destinedForBeatitudeFromConception := hB.h1703_spiritualImmortalSoul.2.2
    findsPerfectionInTrueGood := hB.h1704_spiritualPowers.2.2.2.2 }

/--
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
Full `CCC 1711` derived via `IP-1980` and `IP-1981`.
-/
theorem body_entails_inBrief1711
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1980 : ∀ p, IP1980_BeatitudeToGodOrderingBridge
      (M.destinedForEternalBeatitudeFromConception p) (M.orderedToGodFromConception p))
    (hip1981 : ∀ p, IP1981_FindingPerfectionImpliesPursuitBridge
      (M.findsPerfectionInSeekingLovingTrueGood p) (M.pursuesPerfectionInSeekingLovingTrueGood p)) :
    InBrief1711_Full M :=
  { toInBrief1711_Core := body_directly_entails_inBrief1711_core M hB
    orderedToGodFromConception := fun p =>
      (hip1980 p).beatitudeDestinyOrdersToGod (hB.h1703_spiritualImmortalSoul.2.2 p)
    pursuesPerfectionInTrueGood := fun p =>
      (hip1981 p).findingPerfectionEntailsPursuit (hB.h1704_spiritualPowers.2.2.2.2 p) }

/--
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY
Direct core of `CCC 1712` from `CCC 1703..1705`.
-/
theorem body_directly_entails_inBrief1712_core
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1712_Core M :=
  { freedomIsImageSign := fun p =>
      hB.h1705_freedomAsImageSign.2 p
        (hB.h1703_spiritualImmortalSoul.1 p)
        (hB.h1704_spiritualPowers.2.1 p .intellectReason)
        (hB.h1704_spiritualPowers.2.1 p .freeWill) }

/--
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY
Full `CCC 1712` derived via `IP-1982`.
-/
theorem body_entails_inBrief1712
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1982 : IP1982_EndowedFreedomIsTrueFreedomBridge
      (∀ p, M.freedomIsOutstandingSignOfImage p)
      (M.trueFreedomIsOutstandingSignOfImage .orderedTrueFreedom)) :
    InBrief1712_Full M :=
  let hcore := body_directly_entails_inBrief1712_core M hB
  { toInBrief1712_Core := hcore
    trueFreedomIsImageSign := hip1982.endowedFreedomSpecifiesOrderedTrueFreedom hcore.freedomIsImageSign }

/--
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
Direct core of `CCC 1713` from `CCC 1706`.
-/
theorem body_directly_entails_inBrief1713_core
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1713_Core M :=
  { obligedToDivineVoiceLaw := hB.h1706_moralVoiceAndConscience.2.2.1
    urgesGoodAvoidEvil := hB.h1706_moralVoiceAndConscience.2.1
    heardInConscience := hB.h1706_moralVoiceAndConscience.2.2.2.1 }

/--
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
Full `CCC 1713` derived via `IP-1983`.
-/
theorem body_entails_inBrief1713
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1983 : IP1983_DivineVoiceLawIsMoralLawBridge
      (M.lawUrgesGoodAndAvoidEvil .divineVoiceUrgingGood)
      (∀ p, M.obligedToFollowLaw p .divineVoiceUrgingGood)
      (∀ p, M.lawHeardInConscience p .divineVoiceUrgingGood)
      (M.lawUrgesGoodAndAvoidEvil .moralLaw)
      (∀ p, M.obligedToFollowLaw p .moralLaw)
      (∀ p, M.lawHeardInConscience p .moralLaw)) :
    InBrief1713_Full M :=
  let hres := hip1983.identifyDivineVoiceWithMoralLaw
    hB.h1706_moralVoiceAndConscience.2.1
    hB.h1706_moralVoiceAndConscience.2.2.1
    hB.h1706_moralVoiceAndConscience.2.2.2.1
  { toInBrief1713_Core := body_directly_entails_inBrief1713_core M hB
    obligedToMoralLaw := hres.2.1
    moralLawUrgesGoodAvoidEvil := hres.1
    moralLawHeardInConscience := hres.2.2 }

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
Direct core of `CCC 1714` from `CCC 1707`.
-/
theorem body_directly_entails_inBrief1714_core
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1714_Core M :=
  { woundedByOriginalSin := hB.h1707_primalFallAndWound.2.2.2.1
    subjectToError := hB.h1707_primalFallAndWound.2.2.2.2.2.1
    inclinedToEvil := hB.h1707_primalFallAndWound.2.2.2.2.1 }

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
Full `CCC 1714` derived via `IP-1984`.
-/
theorem body_entails_inBrief1714
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1984 : ∀ p, IP1984_WoundAffectsExerciseOfFreedomBridge
      (M.bearsWoundOfOriginalSin p)
      (M.subjectToError p)
      (M.inclinedToEvil p)
      (M.woundedInExercisingFreedom p .orderedTrueFreedom)) :
    InBrief1714_Full M :=
  { toInBrief1714_Core := body_directly_entails_inBrief1714_core M hB
    woundedInExercisingFreedom := fun p =>
      (hip1984 p).postFallWoundImpairsFreedomExercise
        (hB.h1707_primalFallAndWound.2.2.2.1 p)
        (hB.h1707_primalFallAndWound.2.2.2.2.2.1 p)
        (hB.h1707_primalFallAndWound.2.2.2.2.1 p) }

/--
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Direct core of `CCC 1715` from `CCC 1708..1709`.
-/
theorem body_directly_entails_inBrief1715_core
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    InBrief1715_Core M :=
  { meritedNewSpiritLifeForUs := hB.h1708_redemptivePassion.2.1
    believerAdopted := hB.h1709_filialAdoptionAndHoliness.1
    maturedBlossomsIntoGlory := hB.h1709_filialAdoptionAndHoliness.2.2.2.2.2 }

/--
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Full `CCC 1715` derived via `IP-1985` and `IP-1986`.
-/
theorem body_entails_inBrief1715
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1985 : ∀ p, IP1985_AdoptionConfersMeritedSpiritLifeBridge
      M.passionMeritsNewSpiritLifeForUs
      (M.becomesChildOfGodByAdoption p)
      (M.hasRedemptiveGift p .meritedNewSpiritLife))
    (hip1986 : ∀ p, IP1986_MoralLifeGrowthAndFulfillmentBridge
      (M.maturedInGraceBlossomsIntoEternalGlory p)
      (M.moralLifeIncreasedAndToReachFulfillment p)) :
    InBrief1715_Full M :=
  { toInBrief1715_Core := body_directly_entails_inBrief1715_core M hB
    believerHasNewSpiritLife := fun p hbel =>
      (hip1985 p).filialAdoptionImpartsMeritedSpiritLife
        hB.h1708_redemptivePassion.2.1
        (hB.h1709_filialAdoptionAndHoliness.1 p hbel)
    moralLifeIncreasedToFulfillment := fun p hbel =>
      (hip1986 p).graceMaturationEntailsGrowthAndFulfillment
        (hB.h1709_filialAdoptionAndHoliness.2.2.2.2.2 p hbel) }

/--
@provenance ccc_id=1710 span=0..106 register=R1_ONTOLOGY
@provenance ccc_id=1711 span=0..246 register=R1_ONTOLOGY
@provenance ccc_id=1712 span=0..83 register=R1_ONTOLOGY
@provenance ccc_id=1713 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=1714 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=1715 span=0..170 register=R1_ONTOLOGY
Joint entailment of all *In Brief* `B46` summary propositions (`1710..1715`)
under explicit cataloged premises `IP-1980 .. IP-1986`.
-/
theorem body_entails_imageOfGod_inBrief
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (hip1980 : ∀ p, IP1980_BeatitudeToGodOrderingBridge
      (M.destinedForEternalBeatitudeFromConception p) (M.orderedToGodFromConception p))
    (hip1981 : ∀ p, IP1981_FindingPerfectionImpliesPursuitBridge
      (M.findsPerfectionInSeekingLovingTrueGood p) (M.pursuesPerfectionInSeekingLovingTrueGood p))
    (hip1982 : IP1982_EndowedFreedomIsTrueFreedomBridge
      (∀ p, M.freedomIsOutstandingSignOfImage p)
      (M.trueFreedomIsOutstandingSignOfImage .orderedTrueFreedom))
    (hip1983 : IP1983_DivineVoiceLawIsMoralLawBridge
      (M.lawUrgesGoodAndAvoidEvil .divineVoiceUrgingGood)
      (∀ p, M.obligedToFollowLaw p .divineVoiceUrgingGood)
      (∀ p, M.lawHeardInConscience p .divineVoiceUrgingGood)
      (M.lawUrgesGoodAndAvoidEvil .moralLaw)
      (∀ p, M.obligedToFollowLaw p .moralLaw)
      (∀ p, M.lawHeardInConscience p .moralLaw))
    (hip1984 : ∀ p, IP1984_WoundAffectsExerciseOfFreedomBridge
      (M.bearsWoundOfOriginalSin p)
      (M.subjectToError p)
      (M.inclinedToEvil p)
      (M.woundedInExercisingFreedom p .orderedTrueFreedom))
    (hip1985 : ∀ p, IP1985_AdoptionConfersMeritedSpiritLifeBridge
      M.passionMeritsNewSpiritLifeForUs
      (M.becomesChildOfGodByAdoption p)
      (M.hasRedemptiveGift p .meritedNewSpiritLife))
    (hip1986 : ∀ p, IP1986_MoralLifeGrowthAndFulfillmentBridge
      (M.maturedInGraceBlossomsIntoEternalGlory p)
      (M.moralLifeIncreasedAndToReachFulfillment p)) :
    ImageOfGodInBriefPredicates M :=
  { ib1710 := body_directly_entails_inBrief1710 M hB
    ib1711 := body_entails_inBrief1711 M hB hip1980 hip1981
    ib1712 := body_entails_inBrief1712 M hB hip1982
    ib1713 := body_entails_inBrief1713 M hB hip1983
    ib1714 := body_entails_inBrief1714 M hB hip1984
    ib1715 := body_entails_inBrief1715 M hB hip1985 hip1986 }

/-! ## Section 6: Adjudicated Doctrinal Theorems (`CCC 1701..1709`) -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
Universal divine image, Trinitarian communion likeness over two distinct human
persons, spiritual immortal soul, and beatitude destiny.
-/
theorem adjudicated_universal_dignity_and_communion
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    M.firstPerson ≠ M.secondPerson ∧
    M.hasDivineImage M.firstPerson ∧
    M.hasDivineImage M.secondPerson ∧
    M.imageShinesInCommunionLikeTrinity M.firstPerson M.secondPerson ∧
    M.hasSpiritualImmortalSoul M.firstPerson ∧
    M.destinedForEternalBeatitudeFromConception M.firstPerson ∧
    M.christRestoresAndEnnoblesImageByGrace :=
  ⟨hB.distinctPersons,
   hB.h1702_universalImageAndCommunion.1 M.firstPerson,
   hB.h1702_universalImageAndCommunion.1 M.secondPerson,
   hB.h1702_universalImageAndCommunion.2.1 M.firstPerson M.secondPerson
     hB.h1702_universalImageAndCommunion.2.2,
   hB.h1703_spiritualImmortalSoul.1 M.firstPerson,
   hB.h1703_spiritualImmortalSoul.2.2 M.firstPerson,
   hB.h1701_christologicalImage.2.2.2.2⟩

/--
@provenance ccc_id=1702 span=0..173 register=R1_ONTOLOGY
Trinitarian unity of essence preserves three distinct divine Hypostases.
-/
theorem adjudicated_trinitarian_likeness_distinct_persons (M : CanonicalImageOfGodModel) :
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit :=
  ousia_identity_does_not_collapse_hypostases M.trinity

/--
@provenance ccc_id=1703 span=0..191 register=R1_ONTOLOGY
Immediate creation and immortality of the spiritual soul paired with God as the
sole infinite ultimate end.
-/
theorem adjudicated_spiritual_soul_and_beatitude_end
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    M.humanNature.soulOrigin = .immediateCreationByGod ∧
    M.humanNature.soulIsImmortal = true ∧
    M.humanNature.formsSingleHumanNature = true ∧
    M.beatitudeTeleology.godUltimateEnd ≠ M.beatitudeTeleology.createdGoodEnd ∧
    ¬ M.beatitudeTeleology.satisfiesInfiniteDesire M.beatitudeTeleology.createdGoodEnd := by
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanNature hB.humanNatureCanonical
  exact ⟨hcomp.2.2.1, hcomp.2.2.2.2.2.2.2, hcomp.1,
    M.beatitudeTeleology.distinctEnds,
    beatitude_blocks_secular_reduction M.beatitudeTeleology⟩

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
Original sin deprives original holiness and wounds freedom without destroying
created goodness or collapsing contracted sin into personal sin.
-/
theorem adjudicated_original_sin_wound_preserves_goodness
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    M.originalSin.deprivedOfOriginalHolinessAndJustice = true ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.originalSin.freedomWoundedNotAnnihilated = true ∧
    M.originalSin.sinMode = .contractedOriginalState ∧
    M.originalSin.sinMode ≠ .committedPersonalAct := by
  have hp := originalSin_privation_preserves_nature_goodness
    M.originalSin hB.originalSinCanonical
  have hd := originalSin_distinct_from_personal_sin
    M.originalSin hB.originalSinCanonical
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hd.1, hd.2.1⟩

/--
@provenance ccc_id=1704 span=0..310 register=R1_ONTOLOGY
@provenance ccc_id=1705 span=0..150 register=R1_ONTOLOGY
@provenance ccc_id=1706 span=0..303 register=R1_ONTOLOGY
Rational faculties ground freedom as an outstanding image-sign and enable
recognizing the binding inner law fulfilled in love of God and neighbor.
-/
theorem adjudicated_faculties_freedom_and_conscience
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) (p : M.Person) :
    M.reasonUnderstandsCreatedOrder p ∧
    M.freeWillDirectsTowardTrueGood p ∧
    M.freedomIsOutstandingSignOfImage p ∧
    M.obligedToFollowLaw p .divineVoiceUrgingGood ∧
    M.lawHeardInConscience p .divineVoiceUrgingGood ∧
    M.lawFulfilledInLoveOfGodAndNeighbor .divineVoiceUrgingGood ∧
    M.moralLifeWitnessesPersonalDignity p :=
  ⟨hB.h1704_spiritualPowers.2.2.1 p,
   hB.h1704_spiritualPowers.2.2.2.1 p,
   hB.h1705_freedomAsImageSign.2 p
     (hB.h1703_spiritualImmortalSoul.1 p)
     (hB.h1704_spiritualPowers.2.1 p .intellectReason)
     (hB.h1704_spiritualPowers.2.1 p .freeWill),
   hB.h1706_moralVoiceAndConscience.2.2.1 p,
   hB.h1706_moralVoiceAndConscience.2.2.2.1 p,
   hB.h1706_moralVoiceAndConscience.2.2.2.2.1,
   hB.h1706_moralVoiceAndConscience.2.2.2.2.2 p⟩

/--
@provenance ccc_id=1707 span=0..451 register=R1_ONTOLOGY
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Post-lapsarian injury leaves desire for good intact; Christ's Passion repairs the
wound and transforms believers through filial adoption into holiness and glory.
-/
theorem adjudicated_fall_redemption_and_adoption
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (p : M.Person) (hbel : M.personIsBeliever p) :
    M.stillDesiresGood p ∧
    M.bearsWoundOfOriginalSin p ∧
    M.inclinedToEvil p ∧
    M.subjectToError p ∧
    M.lifeIsDramaticStruggle .individualLife ∧
    M.lifeIsDramaticStruggle .socialLife ∧
    M.graceRestoresDamagedNature ∧
    M.becomesChildOfGodByAdoption p ∧
    M.hasRedemptiveGift p .perfectionOfCharityHoliness ∧
    M.maturedInGraceBlossomsIntoEternalGlory p :=
  ⟨hB.h1707_primalFallAndWound.2.2.1 p,
   hB.h1707_primalFallAndWound.2.2.2.1 p,
   hB.h1707_primalFallAndWound.2.2.2.2.1 p,
   hB.h1707_primalFallAndWound.2.2.2.2.2.1 p,
   hB.h1707_primalFallAndWound.2.2.2.2.2.2.2 .individualLife,
   hB.h1707_primalFallAndWound.2.2.2.2.2.2.2 .socialLife,
   hB.h1708_redemptivePassion.2.2,
   hB.h1709_filialAdoptionAndHoliness.1 p hbel,
   hB.h1709_filialAdoptionAndHoliness.2.2.2.2.1 p hbel,
   hB.h1709_filialAdoptionAndHoliness.2.2.2.2.2 p hbel⟩

/--
@provenance ccc_id=1708 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Active believer in sanctifying grace receives restorative grace gift; baptismal
status alone is never conflated with sanctifying grace.
-/
theorem adjudicated_believer_grace_restores
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M)
    (p : M.Person) (hbel : M.personIsBeliever p)
    (hgrace : M.personHasSanctifyingGrace p) :
    M.hasRedemptiveGift p .graceRestoresDamage ∧
    M.becomesChildOfGodByAdoption p :=
  ⟨hB.graceSyncWithRedemption p hbel hgrace,
   hB.h1709_filialAdoptionAndHoliness.1 p hbel⟩

/-! ## Section 7: Projection to `BlindA.Pillar3.ImageOfGod.ImageOfGodBody` -/

/--
@provenance ccc_id=1701 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=1709 span=0..380 register=R1_ONTOLOGY
Lossless projection from the adjudicated `CanonicalImageOfGodModel` +
`CanonicalImageOfGodBody` into `BlindA`'s `ImageOfGodBody`.
-/
def canonical_to_blindA_body
    (M : CanonicalImageOfGodModel) (hB : CanonicalImageOfGodBody M) :
    FormalCCC.BlindA.Pillar3.ImageOfGod.ImageOfGodBody :=
  { kernel :=
      { trinity := M.trinity
        humanNature := M.humanNature
        originalSin := M.originalSin
        beatitude := M.beatitudeTeleology
        freedom := M.freedom
        conscience := M.conscience
        supernaturalLife := M.life
        humanNatureCanonical := hB.humanNatureCanonical
        originalSinCanonical := hB.originalSinCanonical
        beatitudeCanonical := hB.beatitudeCanonical
        freedomAuthentic := hB.freedomAuthentic
        conscienceAttuned := hB.conscienceAttuned
        supernaturalActive := hB.lifeActive }
    Person := M.Person
    firstPerson := M.firstPerson
    secondPerson := M.secondPerson
    distinctPersons := hB.distinctPersons
    inCommunionWith := M.inCommunionWith
    isBelieverInChrist := M.personIsBeliever
    christRevealsHumanityAndVocation := M.christRevealsHumanityAndVocation
    christRevealsInFatherMysteryAndLove := M.christRevealsInFatherMysteryAndLove
    createdInChristImageAndLikeness := M.createdInChristImageAndLikeness
    imageConditionPossible := M.imageConditionPossible
    christRestoresAndEnnoblesImageByGrace := M.christRestoresAndEnnoblesImageByGrace
    hasDivineImage := M.hasDivineImage
    imageShinesInCommunionLikeTrinity := M.imageShinesInCommunionLikeTrinity
    hasSpiritualImmortalSoul := M.hasSpiritualImmortalSoul
    onlyEarthlyCreatureWilledForOwnSake := M.onlyEarthlyCreatureWilledForOwnSake
    destinedForEternalBeatitudeFromConception := M.destinedForEternalBeatitudeFromConception
    orderedToGodFromConception := M.orderedToGodFromConception
    sharesInDivineSpiritLightAndPower := M.sharesInDivineSpiritLightAndPower
    hasFaculty := M.hasFaculty
    reasonUnderstandsCreatedOrder := M.reasonUnderstandsCreatedOrder
    freeWillDirectsTowardTrueGood := M.freeWillDirectsTowardTrueGood
    findsPerfectionInSeekingLovingTrueGood := M.findsPerfectionInSeekingLovingTrueGood
    pursuesPerfectionInSeekingLovingTrueGood := M.pursuesPerfectionInSeekingLovingTrueGood
    endowedWithFreedom := M.endowedWithFreedom
    freedomIsOutstandingSignOfImage := M.freedomIsOutstandingSignOfImage
    trueFreedomIsOutstandingSignOfImage := M.trueFreedomIsOutstandingSignOfImage
    recognizesDivineVoiceByReason := M.recognizesDivineVoiceByReason
    lawUrgesGoodAndAvoidEvil := M.lawUrgesGoodAndAvoidEvil
    obligedToFollowLaw := M.obligedToFollowLaw
    lawHeardInConscience := M.lawHeardInConscience
    lawFulfilledInLoveOfGodAndNeighbor := M.lawFulfilledInLoveOfGodAndNeighbor
    moralLifeWitnessesPersonalDignity := M.moralLifeWitnessesPersonalDignity
    enticedByEvilOneAbusedFreedom := M.enticedByEvilOneAbusedFreedom
    succumbedDidEvil := M.succumbedDidEvil
    stillDesiresGood := M.stillDesiresGood
    bearsWoundOfOriginalSin := M.bearsWoundOfOriginalSin
    inclinedToEvil := M.inclinedToEvil
    subjectToError := M.subjectToError
    interiorlyDivided := M.interiorlyDivided
    woundedInExercisingFreedom := M.woundedInExercisingFreedom
    lifeIsDramaticStruggle := M.lifeIsDramaticStruggle
    passionDeliversFromSatanAndSin := M.passionDeliversFromSatanAndSin
    passionMeritsNewSpiritLifeForUs := M.passionMeritsNewSpiritLifeForUs
    graceRestoresDamagedNature := M.graceRestoresDamagedNature
    becomesChildOfGodByAdoption := M.becomesChildOfGodByAdoption
    hasRedemptiveGift := M.hasRedemptiveGift
    maturedInGraceBlossomsIntoEternalGlory := M.maturedInGraceBlossomsIntoEternalGlory
    moralLifeIncreasedAndToReachFulfillment := M.moralLifeIncreasedAndToReachFulfillment
    h1701 := hB.h1701_christologicalImage
    h1702 := hB.h1702_universalImageAndCommunion
    h1703 := hB.h1703_spiritualImmortalSoul
    h1704 := hB.h1704_spiritualPowers
    h1705 := hB.h1705_freedomAsImageSign
    h1706 := hB.h1706_moralVoiceAndConscience
    h1707 := hB.h1707_primalFallAndWound
    h1708 := hB.h1708_redemptivePassion
    h1709 := hB.h1709_filialAdoptionAndHoliness }

end FormalCCC.Adjudicated.Pillar3.ImageOfGod
