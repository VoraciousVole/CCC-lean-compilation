import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.VocationToBeatitude
import FormalCCC.BlindA.Pillar3.VocationToBeatitude
import FormalCCC.BlindB.Pillar3.VocationToBeatitude
import FormalCCC.Adjudicated.Pillar3.VocationToBeatitude
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_03_VocationToBeatitude` (`CCC 1716..1729`, `B47: 1725..1729`).

Tightened Option B invariants:
1. Projects all shared ontological and `MoralLawExt` singletons directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl` (`creator`, `creature`,
   `grace`, `life`, `beatitudeTeleology`, `lawHierarchy`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing `personHasSanctifyingGrace` strictly to
   `Ω₀.personLedger`.
3. Reuses the verified `R4_PASTORAL` anchors (`1716, 1717`) from
   `Adjudicated/Pillar3/VocationToBeatitude.lean` without vacuous `True` theorems.
4. Instantiates every structure declared in
   `Adjudicated/Pillar3/VocationToBeatitude.lean`
   (`CanonicalVocationToBeatitudeModel`, `CanonicalVocationToBeatitudeBody`,
   `InBrief1725_Core`, `InBrief1725_Full`, `InBrief1726_Core`, `InBrief1726_Full`,
   `InBrief1727_Core`, `InBrief1727_Full`, `InBrief1728_Core`, `InBrief1728_Full`,
   `InBrief1729`, `VocationToBeatitudeInBriefPredicates`) plus both dual-blind
   projections (`BlindA` and `BlindB`).
5. Exports strict non-vacuous witnesses (`WIT-2000 .. WIT-2002`).
-/

namespace FormalCCC.Models.Pillar3.VocationToBeatitude

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.VocationToBeatitude
open FormalCCC.Adjudicated.Pillar3.VocationToBeatitude
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete `Ω₀`-Anchored Model Instantiation -/

/-- Individual baptized exemplar on `Ω₀` (`.adultConvert`). -/
def canonicalIndividualExemplar : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Ecclesial ordained exemplar on `Ω₀` (`.parishPriest`). -/
def canonicalEcclesialExemplar : Ω₀.Person :=
  ⟨.parishPriest, .ordainedMinisterInGrace⟩

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Concrete `Ω₀`-anchored witness instantiating `CanonicalVocationToBeatitudeModel`.
-/
def canonicalVocationToBeatitudeModel : CanonicalVocationToBeatitudeModel where
  creator := Ω₀.creator
  creature := Ω₀.creature
  grace := Ω₀.grace
  life := Ω₀.life
  beatitudeTeleology := Ω₀.beatitudeTeleology
  lawHierarchy := Ω₀.lawHierarchy
  Person := Ω₀.Person
  individualExemplar := canonicalIndividualExemplar
  ecclesialExemplar := canonicalEcclesialExemplar
  personDesiresHappiness := fun _ => True
  personCalledToBeatitude := fun _ => True
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  anchor1716 := adjPastoralAnchor_1716
  anchor1717 := adjPastoralAnchor_1717
  scripturalAnchor1716 := adjScripturalAnchor_1716
  takesUpAbrahamicPromises := True
  takesUpAbrahamicPromisesBool := true
  promiseOrder := .kingdomOfHeaven
  ordersPromisesBeyondTerritoryToKingdom := True
  seventhBeatitudeCallsPeacemakersChildren := True
  namesPeacemakersAsGodsChildrenBool := true
  portraysChristsCharityAndHopeInTrials := True
  portraysChristsCharityBool := true
  associatesWithPaschalGloryBool := true
  illuminatesChristianActionsBool := true
  sustainsHopeInTribulationBool := true
  begunInMaryAndSaints := True
  begunInMaryAndSaintsBool := true
  beatitudesAnswerNaturalHappinessDesire := True
  desireIsGodImplanted := True
  desireImplantedByGodBool := true
  bodyDependsOnSoulBool := true
  soulDependsOnGodBool := true
  universalAssentToWantingHappiness := True
  desireDrawsToGodAlone := True
  calledToDivineBeatitude := fun _ => True
  isFinalEndOfExistenceAndActs := True
  revealsUltimateEndOfHumanActsBool := true
  churchLivesFromPromiseInFaith := True
  churchLivesFromPromiseInFaithBool := true
  characterizesBeatitude := fun _ => True
  includesExpressionBool := fun _ => true
  endWithoutEndBool := true
  restSeeLovePraiseCycleBool := true
  createdToKnowLoveAndServeGod := True
  knowGodBool := true
  loveGodBool := true
  serveGodBool := true
  orderedToParadiseBool := true
  partakerOfDivineNatureBool := true
  confersEternalLifeBool := true
  entersGloryOfChristBool := true
  entersTrinitarianJoyBool := true
  originMode := .gratuitousSupernaturalGift
  surpassesHumanUnderstandingAndPower := True
  surpassesHumanUnderstandingBool := true
  surpassesHumanPowersBool := true
  beatitudeIsGratuitousGift := True
  beatitudeIsSupernatural := True
  beatitudeIsSupernaturalBool := true
  disposingGraceIsSupernatural := True
  disposingGraceIsSupernaturalBool := true
  divineEssenceNaturallyUngraspableBool := true
  divineLoveAndPowerGrantVision := True
  grantedThroughDivineLoveAndPowerBool := true
  confrontsWithDecisiveMoralChoices := True
  confrontsDecisiveChoicesBool := true
  invitesHeartPurification := True
  requiresHeartPurificationBool := true
  callsToLoveGodAboveAll := True
  loveGodAboveAllElseBool := true
  trueHappinessTarget := .godSourceOfGoodAndLove
  trueHappinessNotInEarthlyGood := fun _ => True
  critiquesWealthAndNotorietyIdols := True
  rejectsWealthIdolatryBool := true
  rejectsNotorietyIdolatryBool := true
  isPathToKingdom := fun _ => True
  recognizesGuideBool := fun _ => true
  everydayActsSustainedBySpiritGrace := True
  sustainedByHolySpiritGraceBool := true
  walkedViaEverydayActsBool := true
  bearsFruitInChurchForGodsGlory := True
  bearsFruitInChurchUnderWordBool := true
  orderedToGloryOfGodBool := true
  fulfillsPromisesInKingdomSummary := True
  graceActivelyLeadsToBeatitude := True
  eternalLifeBeatitudeIsGratuitousAndSupernatural := True
  activelyPurifiesHeartToTeachSupremeLove := True
  setsUseDiscernmentStandardUnderGodsLaw := True

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
Proves all six shared singletons, `Person`, `Act`, `toKernelAct`, and
`personHasSanctifyingGrace` project from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_vocationToBeatitude :
    canonicalVocationToBeatitudeModel.creator = Ω₀.creator ∧
    canonicalVocationToBeatitudeModel.creature = Ω₀.creature ∧
    canonicalVocationToBeatitudeModel.grace = Ω₀.grace ∧
    canonicalVocationToBeatitudeModel.life = Ω₀.life ∧
    canonicalVocationToBeatitudeModel.beatitudeTeleology = Ω₀.beatitudeTeleology ∧
    canonicalVocationToBeatitudeModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalVocationToBeatitudeModel.Person = Ω₀.Person ∧
    canonicalVocationToBeatitudeModel.Act = Ω₀.Act ∧
    canonicalVocationToBeatitudeModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalVocationToBeatitudeModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalVocationToBeatitudeModel.anchor1716 = adjPastoralAnchor_1716 ∧
    canonicalVocationToBeatitudeModel.anchor1717 = adjPastoralAnchor_1717 ∧
    canonicalVocationToBeatitudeModel.scripturalAnchor1716 = adjScripturalAnchor_1716 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Body, `IP-2000..2005`, All `B47` Structures, & Dual-Blind Projections -/

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Proves `canonicalVocationToBeatitudeModel` satisfies `CanonicalVocationToBeatitudeBody`.
-/
theorem canonicalVocationToBeatitudeBody :
    CanonicalVocationToBeatitudeBody canonicalVocationToBeatitudeModel where
  teleologyCanonical := rfl
  lawHierarchyCanonical := rfl
  lifeActive := rfl
  teleologyMatchesCreator := rfl
  lifeMatchesGrace := rfl
  creatorInfinite := rfl
  creatureFinite := rfl
  anchorsMatch := ⟨rfl, rfl⟩
  scripturalAnchorMatches := rfl
  distinctExemplars := by intro h; cases h
  allPersonsDesireHappiness := fun _ => trivial
  exemplarsCalled := ⟨trivial, trivial⟩
  h1716_promises := ⟨trivial, rfl, rfl, trivial, trivial, rfl⟩
  h1717_portrait := ⟨trivial, rfl, rfl, rfl, rfl, trivial, rfl⟩
  h1718_naturalDesire := ⟨trivial, trivial, rfl, rfl, rfl, trivial, trivial⟩
  h1719_vocation := ⟨trivial, rfl, trivial, trivial, trivial, rfl⟩
  h1720_descriptors := ⟨trivial, trivial, trivial, trivial, fun _ => rfl, rfl, rfl⟩
  h1721_participation :=
    ⟨trivial, rfl, rfl, rfl, rfl, trivial, rfl, trivial, rfl, rfl, trivial, rfl⟩
  h1722_supernaturalGratuity :=
    ⟨rfl, trivial, rfl, rfl, trivial, trivial, rfl, trivial, rfl, rfl, trivial, rfl⟩
  h1723_moralChoice :=
    ⟨trivial, rfl, trivial, rfl, trivial, rfl, rfl, fun _ => trivial, trivial, rfl, rfl⟩
  h1724_kingdomPaths := ⟨fun _ => trivial, fun _ => rfl, trivial, rfl, rfl, trivial, rfl, rfl⟩

/-- @provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY -/
theorem canonicalInBrief1725_Core : InBrief1725_Core canonicalVocationToBeatitudeModel :=
  body_directly_entails_inBrief1725_core
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/-- @provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY -/
theorem canonicalInBrief1725_Full : InBrief1725_Full canonicalVocationToBeatitudeModel :=
  body_entails_inBrief1725
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ _ _ => trivial⟩

/-- @provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY -/
theorem canonicalInBrief1726_Core : InBrief1726_Core canonicalVocationToBeatitudeModel :=
  body_directly_entails_inBrief1726_core
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/-- @provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY -/
theorem canonicalInBrief1726_Full : InBrief1726_Full canonicalVocationToBeatitudeModel :=
  body_entails_inBrief1726
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ _ => trivial⟩

/-- @provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY -/
theorem canonicalInBrief1727_Core : InBrief1727_Core canonicalVocationToBeatitudeModel :=
  body_directly_entails_inBrief1727_core
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/-- @provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY -/
theorem canonicalInBrief1727_Full : InBrief1727_Full canonicalVocationToBeatitudeModel :=
  body_entails_inBrief1727
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ => trivial⟩
    ⟨fun _ _ => trivial⟩

/-- @provenance ccc_id=1728 span=0..148 register=R3_DEONTIC -/
theorem canonicalInBrief1728_Core : InBrief1728_Core canonicalVocationToBeatitudeModel :=
  body_directly_entails_inBrief1728_core
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/-- @provenance ccc_id=1728 span=0..148 register=R3_DEONTIC -/
theorem canonicalInBrief1728_Full : InBrief1728_Full canonicalVocationToBeatitudeModel :=
  body_entails_inBrief1728
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ _ => trivial⟩

/-- @provenance ccc_id=1729 span=0..118 register=R3_DEONTIC -/
theorem canonicalInBrief1729 : InBrief1729 canonicalVocationToBeatitudeModel :=
  body_entails_inBrief1729
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ _ _ => trivial⟩

/--
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
Master *In Brief* `B47` entailment invoked on `canonicalVocationToBeatitudeModel`
with explicit instances of `IP-2000 .. IP-2005`.
-/
theorem canonicalVocationToBeatitudeInBrief :
    VocationToBeatitudeInBriefPredicates canonicalVocationToBeatitudeModel :=
  body_entails_vocation_inBrief
    canonicalVocationToBeatitudeModel
    canonicalVocationToBeatitudeBody
    ⟨fun _ _ _ => trivial⟩
    ⟨fun _ _ => trivial⟩
    ⟨fun _ => trivial⟩
    ⟨fun _ _ => trivial⟩
    ⟨fun _ _ => trivial⟩
    ⟨fun _ _ _ => trivial⟩

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
Lossless projection to `BlindA`'s `BeatitudeProclamationLink`.
-/
def canonical_vocation_blindA_proclamation :
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.BeatitudeProclamationLink :=
  canonical_to_blindA_proclamation
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/--
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Lossless projection to `BlindA`'s `VocationToBeatitudeBody`.
-/
def canonical_vocation_blindA_body :
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationToBeatitudeBody :=
  canonical_to_blindA_body
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Lossless projection to `BlindB`'s `VocationToBeatitudeSystem`.
-/
def canonical_vocation_blindB_system :
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.VocationToBeatitudeSystem :=
  canonical_to_blindB_system
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/--
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
Confirms the projected `BlindB` system satisfies `isCanonical = true`.
-/
theorem canonical_vocation_blindB_isCanonical :
    canonical_vocation_blindB_system.isCanonical = true :=
  canonical_to_blindB_isCanonical
    canonicalVocationToBeatitudeModel canonicalVocationToBeatitudeBody

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2000 .. WIT-2002`) -/

/--
@non_trivial_witness id=WIT-2000 register=R1_ONTOLOGY
Proves separation between individual and ecclesial exemplars on `Ω₀`, promise and
origin modes, earthly-good idolatry targets vs. God, and identity-preserving
mortal-sin/penance transitions on `.adultConvert` toggling `hasSanctifyingGrace`
as `true → false → true`.
-/
theorem witness_vocation_exemplars_modes_and_grace_lifecycle :
    let p0 := canonicalVocationToBeatitudeModel.individualExemplar
    let p1 := Ω₀.stepAct p0 .mortalSinFullConsentAct
    let p2 := Ω₀.stepSacrament p1 .validPenanceAbsolution
    canonicalVocationToBeatitudeModel.individualExemplar ≠
      canonicalVocationToBeatitudeModel.ecclesialExemplar ∧
    p0 ≠ p1 ∧ p1 ≠ p2 ∧
    p0.id = p1.id ∧ p1.id = p2.id ∧
    (Ω₀.personLedger p0).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger p1).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger p2).hasSanctifyingGrace = true ∧
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.CovenantPromiseOrder.kingdomOfHeaven ≠
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.CovenantPromiseOrder.territorialPossessionOnly ∧
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeOriginMode.gratuitousSupernaturalGift ≠
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.BeatitudeOriginMode.naturalHumanAchievement ∧
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.HappinessTarget.godSourceOfGoodAndLove ≠
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.HappinessTarget.finiteGood .wealthOrWellBeing ∧
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationAddressee.individualPerson ≠
      FormalCCC.BlindA.Pillar3.VocationToBeatitude.VocationAddressee.ecclesialCommunity := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2001 register=R3_DEONTIC
Proves non-degeneracy of the `Ω₀`-projected `beatitudeTeleology` and 4-level
`lawHierarchy`, plus opposite `ObjectiveMorality` evaluations across `Ω₀.Act`
(`.virtuousPrudenceAct`, `.baptismWithVainglory`, and `.idolatrousSubstitutionAct`).
-/
theorem witness_vocation_teleology_law_and_acts_distinct :
    canonicalVocationToBeatitudeModel.beatitudeTeleology.godUltimateEnd ≠
      canonicalVocationToBeatitudeModel.beatitudeTeleology.createdGoodEnd ∧
    canonicalVocationToBeatitudeModel.lawHierarchy.eternalLaw ≠
      canonicalVocationToBeatitudeModel.lawHierarchy.naturalLaw ∧
    canonicalVocationToBeatitudeModel.lawHierarchy.naturalLaw ≠
      canonicalVocationToBeatitudeModel.lawHierarchy.oldLaw ∧
    canonicalVocationToBeatitudeModel.lawHierarchy.oldLaw ≠
      canonicalVocationToBeatitudeModel.lawHierarchy.newLaw ∧
    (canonicalVocationToBeatitudeModel.toKernelAct .virtuousPrudenceAct).evaluateObjective =
      .morallyGood ∧
    (canonicalVocationToBeatitudeModel.toKernelAct .baptismWithVainglory).evaluateObjective =
      .morallyEvil ∧
    (canonicalVocationToBeatitudeModel.toKernelAct .idolatrousSubstitutionAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalVocationToBeatitudeModel.toKernelAct .virtuousPrudenceAct).evaluateObjective ≠
      (canonicalVocationToBeatitudeModel.toKernelAct .idolatrousSubstitutionAct).evaluateObjective := by
  refine ⟨Ω₀.beatitudeTeleology.distinctEnds,
    Ω₀.lawHierarchy.eternalNeNatural,
    Ω₀.lawHierarchy.naturalNeOld,
    Ω₀.lawHierarchy.oldNeNew,
    rfl, rfl, rfl, ?_⟩
  intro h; cases h

/--
@non_trivial_witness id=WIT-2002 register=R4_PASTORAL
Proves distinct verified `R4_PASTORAL` anchor IDs (`1716 ≠ 1717`), distinct
`BeatitudeAspect`, `EarthlyGoodCategory`, and `KingdomPathKind` values, and
`canonical_vocation_blindB_system.isCanonical = true`.
-/
theorem witness_vocation_pastoral_anchors_and_taxonomies :
    canonicalVocationToBeatitudeModel.anchor1716.node.cccId = 1716 ∧
    canonicalVocationToBeatitudeModel.anchor1717.node.cccId = 1717 ∧
    canonicalVocationToBeatitudeModel.anchor1716.node.cccId ≠
      canonicalVocationToBeatitudeModel.anchor1717.node.cccId ∧
    canonicalVocationToBeatitudeModel.anchor1716.node.primaryRegister = .R4_PASTORAL ∧
    canonicalVocationToBeatitudeModel.anchor1717.node.primaryRegister = .R4_PASTORAL ∧
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.BeatitudeAspect.kingdomOfGod ≠
      FormalCCC.BlindA.Pillar3.VocationToBeatitude.BeatitudeAspect.divineFiliation ∧
    FormalCCC.BlindB.Pillar3.VocationToBeatitude.EarthlyGoodCategory.wealthOrWellBeing ≠
      FormalCCC.BlindB.Pillar3.VocationToBeatitude.EarthlyGoodCategory.fameOrNotoriety ∧
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.KingdomPathKind.decalogue ≠
      FormalCCC.BlindA.Pillar3.VocationToBeatitude.KingdomPathKind.sermonOnMount ∧
    FormalCCC.BlindA.Pillar3.VocationToBeatitude.KingdomPathKind.sermonOnMount ≠
      FormalCCC.BlindA.Pillar3.VocationToBeatitude.KingdomPathKind.apostolicCatechesis ∧
    canonical_vocation_blindB_system.isCanonical = true := by
  refine ⟨rfl, rfl, (by intro h; cases h), rfl, rfl, ?_, ?_, ?_, ?_,
    canonical_vocation_blindB_isCanonical⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar3.VocationToBeatitude
