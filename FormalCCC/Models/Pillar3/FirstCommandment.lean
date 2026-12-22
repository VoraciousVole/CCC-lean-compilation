import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.FirstCommandment
import FormalCCC.BlindA.Pillar3.FirstCommandment
import FormalCCC.Adjudicated.Pillar3.FirstCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_17_FirstCommandment` (`CCC 2083..2141`, `B61: 2133..2141`).

Tightened Option B invariants:
1. Projects all five shared ontological, Christological (`CreedExt`), grace, and
   supernatural-life singletons directly from `FormalCCC.Models.CanonicalUniverse.Ω₀`
   by `rfl` (`creator`, `creature`, `hypostaticUnion`, `cooperation`, `supernaturalLife`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing `personIsBaptized`, `personHasSanctifyingGrace`, and
   `personIsInvinciblyIgnorant` strictly to `Ω₀.personLedger`.
3. Instantiates `CanonicalFirstCommandmentModel`, `CanonicalFirstCommandmentBody`,
   all `B61` *In Brief* predicates (`2133..2141`), all nine cataloged bridges
   `IP-2280 .. IP-2288`, and lossless projection into Track A's `FirstCommandmentSystem`.
4. Exports strict non-vacuous witnesses (`WIT-2280 .. WIT-2282`).
-/

namespace FormalCCC.Models.Pillar3.FirstCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.FirstCommandment
open FormalCCC.Adjudicated.Pillar3.FirstCommandment
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Distinct `Ω₀` Exemplar Persons & Concrete Model -/

/-- First distinct human exemplar on `Ω₀`: baptized adult convert in sanctifying grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: sincere seeker in invincible ignorance and good faith. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩

/-- Post-baptismal stage for `.sincereSeeker` produced by `Ω₀.stepSacrament`. -/
def canonicalSecondPersonPostBaptism : Ω₀.Person :=
  Ω₀.stepSacrament canonicalSecondPerson .validLicitFruitfulAdultBaptism

/-- Canonical faith duty specification (`CCC 2087..2089`). -/
def canonicalFaithDuty : FaithDutySpec :=
  { moralLifeRootedInFaith := true
    obligationToBelieveAndWitness := true
    mustNourishAndProtectFaith := true
    involuntaryDoubtNotSameAsIncredulity := true
    heresyRequiresPostBaptismalObstinacy := true
    apostasyIsTotalRepudiation := true
    schismRefusesCommunionWithPontiff := true }

/-- Canonical charity duty specification (`CCC 2093..2094`). -/
def canonicalCharityDuty : CharityDutySpec :=
  { respondsToDivineLove := true
    lovesGodAboveAllThings := true
    lovesCreaturesForGod := true
    rejectsIndifference := true
    rejectsIngratitude := true
    rejectsLukewarmness := true
    rejectsAcedia := true
    rejectsHatredOfGod := true }

/-- Canonical valid religious vow (`CCC 2102..2103`). -/
def canonicalExemplarVow : VowSpec :=
  { isDeliberate := true
    isFree := true
    madeToGod := true
    possibleGood := true
    betterGood := true
    evangelicalCounsel := true
    churchMayDispenseForProportionateReason := true }

/-- Canonical individual/social worship duty and bounded religious liberty (`CCC 2104..2109`). -/
def canonicalDutyAndLiberty : ReligiousDutyAndLiberty :=
  { dutyToSeekAndEmbraceTruth := true
    respectForRaysOfTruthInOtherReligions := true
    charityAndPatienceTowardErring := true
    individualWorshipDuty := true
    socialWorshipDuty := true
    freeFromCoercionInPrivateAndPublic := true
    rootedInHumanPersonDignity := true
    appliesEvenWhenOneFailsToSeekTruth := true
    civilRecognitionRespectsAllReligiousFreedom := true
    isNaturalCivilImmunity := true
    isMoralLicenseForError := false
    limitsSetByCommonGoodAndMoralOrder := true
    notPositivistUnlimitedOrArbitrary := true }

/-- Canonical legitimate non-simoniacal ministerial offering configuration (`CCC 2121..2122`). -/
def canonicalOfferingConfig : MinisterialOfferingConfig :=
  { isPurchaseOrSaleOfSpiritualGood := false
    determinedByCompetentAuthority := true
    needyDeprivedByPoverty := false }

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2130 span=0..234 register=R4_PASTORAL
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Concrete `Ω₀`-anchored witness instantiating `CanonicalFirstCommandmentModel`.
-/
def canonicalFirstCommandmentModel : CanonicalFirstCommandmentModel where
  -- Shared `Ω₀` singletons
  creator := Ω₀.creator
  creature := Ω₀.creature
  hypostaticUnion := Ω₀.hypostaticUnion
  cooperation := Ω₀.cooperation
  supernaturalLife := Ω₀.life
  -- Shared `Ω₀` carriers & decoupled person ledger predicates
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personIsInvinciblyIgnorant := fun p => (Ω₀.personLedger p).ignorantOfGospelSeeksTruth = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  -- 2083..2086
  godLovesFirst := true
  oneTrueGodOnly := true
  savingActionRevealsGod := true
  manReflectsDivineImage := true
  unchangingFaithfulJust := true
  almightyMercifulBeneficent := true
  groundsTheologicalVirtues := true
  -- 2087..2094
  faithDuty := canonicalFaithDuty
  manCannotRespondByOwnPowersAlone := true
  expectsDivineBlessingAndBeatificVision := true
  fearsOffendingDivineLove := true
  despairViolatesGoodnessJusticeMercy := true
  rejectsSelfSavingPresumption := true
  rejectsMercyWithoutConversionPresumption := true
  charityDuty := canonicalCharityDuty
  informMoralVirtues := true
  coversAllThreeVirtues := fun _ => true
  -- 2095..2103
  justiceRendersDueToGod := true
  adorationIsFirstAct := true
  adorationAnchor2097 := adjPastoralAnchor_2097
  prayerIndispensableForObedience := true
  prayerFormsCovered := fun _ => true
  outwardSacrificeNeedsInteriorHeart := true
  christsCrossIsOnlyPerfectSacrifice := true
  sacrificeAnchor2100 := adjPastoralAnchor_2100
  sacramentalPromisesCovered := fun _ => true
  exemplarVow := canonicalExemplarVow
  evangelicalCounselsExemplary := true
  dispensationAllowedWithProportionateReason := true
  -- 2104..2109
  dutyAndLiberty := canonicalDutyAndLiberty
  -- 2110..2122
  superstitionIsExcess := true
  irreligionIsDefect := true
  magicViewOfExternalSignsIsSuperstition := true
  polytheismRejected := true
  idolatryIncompatibleWithCommunion := true
  idolatryTargetsForbidden := fun _ => true
  godAloneOwnsFutureProvidence := true
  allDivinationRejected := fun _ => true
  allMagicGravelyContrary := fun _ => true
  magicEvenForHealingEndIsEvil := true
  irreligionForbidden := fun _ => true
  sacrilegeAggravatedAgainstEucharist := true
  spiritualGoodsNotPurchasable := true
  authorizedOfferingsSupportMinistersWithoutExcludingPoor := true
  offeringConfig := canonicalOfferingConfig
  -- 2123..2128
  atheismIsSinAgainstReligion := true
  imputabilityCanBeDiminishedByCircumstances := true
  believersWitnessCanObscureGod := true
  dignityGroundedInGodNotOpposed := true
  exaggeratedAutonomyDistorted := true
  agnosticismCanSearchYetOftenPracticalAtheism := true
  atheismFormsDistinguished := fun _ => true
  agnosticismFormsDistinguished := fun _ => true
  -- 2129..2132
  otTranscendenceForbadeDirectDivineRepresentation := true
  otAnchor2130 := adjPastoralAnchor_2130
  otSymbols := [.bronzeSerpent, .arkOfCovenant, .cherubim]
  otFulfillmentIds := [1159, 1160, 1161, 1162, 2500, 300]
  nicaea787JustifiedVeneration := true
  newEconomyGroundedInIncarnation := true
  honorPassesToPrototype := true
  directedToPrototypeNotMaterialThing := true
  adorationReservedToGodAlone := true
  -- Unconstrained B61 bridge targets grounded in `Ω₀`
  firstCommandmentSumsDutyToGodAsSupremeEnd :=
    Ω₀.creator.isInfinite = true ∧ Ω₀.creator.isSimple = true
  theologicalVirtuesUnifiedInFirstCommandment :=
    Ω₀.life.faith = true ∧ Ω₀.life.hope = true ∧ Ω₀.life.charity = true
  religionActsConstituteUnifiedWorshipDuty :=
    (Ω₀.toKernelAct .monotheisticOrderAct).evaluateObjective = .morallyGood
  socialWorshipExtendsPersonalDutyWithoutCoercion :=
    Ω₀.cooperation.freedom.coercedOrCompelled = false
  civilReligiousLibertyBoundedPublicRight :=
    Ω₀.lawHierarchy.humanLawBindingIffConsistentWithNatural = true
  superstitionUmbrellaCapturesDeviations :=
    (Ω₀.toKernelAct .idolatrousSubstitutionAct).evaluateObjective = .morallyEvil
  irreligionDefectUnifiesTemptingSacrilegeSimony :=
    (Ω₀.toKernelAct .unworthyCommunionAct).evaluateObjective = .morallyEvil
  atheismAlwaysObjectivelyOpposesReligion :=
    (Ω₀.toKernelAct .idolatrousSubstitutionAct).evaluateObjective = .morallyEvil
  incarnationJustifiesDuliaNotMaterialLatria :=
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature ∧
    isPermissibleImageAct .venerateDulia .christIncarnate = true ∧
    isPermissibleImageAct .adoreLatria .christIncarnate = false

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Proves all five shared singletons (`creator`, `creature`, `hypostaticUnion`,
`cooperation`, `supernaturalLife`), `Person`, `Act`, `toKernelAct`, all three
`personLedger` predicates, and identity-preserving `Ω₀.stepSacrament` project
directly from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_firstCommandment :
    canonicalFirstCommandmentModel.creator = Ω₀.creator ∧
    canonicalFirstCommandmentModel.creature = Ω₀.creature ∧
    canonicalFirstCommandmentModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalFirstCommandmentModel.cooperation = Ω₀.cooperation ∧
    canonicalFirstCommandmentModel.supernaturalLife = Ω₀.life ∧
    canonicalFirstCommandmentModel.Person = Ω₀.Person ∧
    canonicalFirstCommandmentModel.Act = Ω₀.Act ∧
    canonicalFirstCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalFirstCommandmentModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalFirstCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalFirstCommandmentModel.personIsInvinciblyIgnorant =
      (fun p => (Ω₀.personLedger p).ignorantOfGospelSeeksTruth = true) ∧
    canonicalSecondPersonPostBaptism =
      Ω₀.stepSacrament canonicalFirstCommandmentModel.secondPerson .validLicitFruitfulAdultBaptism ∧
    canonicalSecondPersonPostBaptism.id =
      canonicalFirstCommandmentModel.secondPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Body, `IP-2280..2288`, `B61` Predicates & Track A Projection -/

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Proves `canonicalFirstCommandmentModel` satisfies `CanonicalFirstCommandmentBody`.
-/
theorem canonicalFirstCommandmentBody :
    CanonicalFirstCommandmentBody canonicalFirstCommandmentModel where
  creatorInfinite := rfl
  creatorSimple := rfl
  creatorEternal := rfl
  creatureFinite := rfl
  hypostaticCanonical := rfl
  hypostaticDivineMatchesCreator := rfl
  cooperationGraceMatchesLife := rfl
  supernaturalLifeActive := rfl
  distinctPersons := by intro h; cases h
  h2083_2086 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2087_2094 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2095_2103 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2104_2109 := rfl
  h2110_2122 :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl,
     rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  h2123_2128 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  h2129_2132 :=
    ⟨rfl, rfl,
     List.Mem.head _,
     List.Mem.tail _ (List.Mem.head _),
     List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
     by decide,
     rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=2133 span=0..117 register=R3_DEONTIC -/
theorem canonicalInBrief2133_Full : InBrief2133_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2133
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- @provenance ccc_id=2134 span=0..100 register=R3_DEONTIC -/
theorem canonicalInBrief2134_Full : InBrief2134_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2134
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- @provenance ccc_id=2135 span=0..256 register=R3_DEONTIC -/
theorem canonicalInBrief2135_Full : InBrief2135_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2135
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2136 span=0..97 register=R3_DEONTIC -/
theorem canonicalInBrief2136_Full : InBrief2136_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2136
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ => rfl⟩

/-- @provenance ccc_id=2137 span=0..96 register=R3_DEONTIC -/
theorem canonicalInBrief2137_Full : InBrief2137_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2137
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2138 span=0..157 register=R3_DEONTIC -/
theorem canonicalInBrief2138_Full : InBrief2138_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2138
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2139 span=0..112 register=R3_DEONTIC -/
theorem canonicalInBrief2139_Full : InBrief2139_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2139
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2140 span=0..96 register=R3_DEONTIC -/
theorem canonicalInBrief2140_Full : InBrief2140_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2140
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY -/
theorem canonicalInBrief2141_Full : InBrief2141_Full canonicalFirstCommandmentModel :=
  body_entails_inBrief2141
    canonicalFirstCommandmentModel canonicalFirstCommandmentBody
    ⟨fun _ _ => ⟨Ω₀.hypostaticUnion.twoDistinctNatures, rfl, rfl⟩⟩

/-- @provenance ccc_id=2133 span=0..117 register=R3_DEONTIC -/
theorem canonicalInBrief2133_Core : InBrief2133_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2133_Full.toInBrief2133_Core

/-- @provenance ccc_id=2134 span=0..100 register=R3_DEONTIC -/
theorem canonicalInBrief2134_Core : InBrief2134_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2134_Full.toInBrief2134_Core

/-- @provenance ccc_id=2135 span=0..256 register=R3_DEONTIC -/
theorem canonicalInBrief2135_Core : InBrief2135_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2135_Full.toInBrief2135_Core

/-- @provenance ccc_id=2136 span=0..97 register=R3_DEONTIC -/
theorem canonicalInBrief2136_Core : InBrief2136_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2136_Full.toInBrief2136_Core

/-- @provenance ccc_id=2137 span=0..96 register=R3_DEONTIC -/
theorem canonicalInBrief2137_Core : InBrief2137_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2137_Full.toInBrief2137_Core

/-- @provenance ccc_id=2138 span=0..157 register=R3_DEONTIC -/
theorem canonicalInBrief2138_Core : InBrief2138_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2138_Full.toInBrief2138_Core

/-- @provenance ccc_id=2139 span=0..112 register=R3_DEONTIC -/
theorem canonicalInBrief2139_Core : InBrief2139_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2139_Full.toInBrief2139_Core

/-- @provenance ccc_id=2140 span=0..96 register=R3_DEONTIC -/
theorem canonicalInBrief2140_Core : InBrief2140_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2140_Full.toInBrief2140_Core

/-- @provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY -/
theorem canonicalInBrief2141_Core : InBrief2141_Core canonicalFirstCommandmentModel :=
  canonicalInBrief2141_Full.toInBrief2141_Core

/--
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Master *In Brief* `B61` entailment invoked on `canonicalFirstCommandmentModel`
with concrete instances of `IP-2280 .. IP-2288`.
-/
theorem canonicalFirstCommandmentInBrief :
    FirstCommandmentInBriefPredicates canonicalFirstCommandmentModel :=
  body_entails_firstCommandment_inBrief
    canonicalFirstCommandmentModel
    canonicalFirstCommandmentBody
    ⟨fun _ _ => ⟨rfl, rfl⟩⟩
    ⟨fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => ⟨Ω₀.hypostaticUnion.twoDistinctNatures, rfl, rfl⟩⟩

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Canonical `BlindA` system projected losslessly from `canonicalFirstCommandmentModel`.
-/
def canonicalBlindAFirstCommandmentSystem :
    FormalCCC.BlindA.Pillar3.FirstCommandment.FirstCommandmentSystem :=
  canonical_to_blindA_system canonicalFirstCommandmentModel canonicalFirstCommandmentBody

/--
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
Verifies the projected `BlindA` system satisfies `isCanonical = true`.
-/
theorem canonicalBlindAFirstCommandment_isCanonical :
    canonicalBlindAFirstCommandmentSystem.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalFirstCommandmentModel canonicalFirstCommandmentBody

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2280 .. WIT-2282`) -/

/--
@non_trivial_witness id=WIT-2280 register=R1_ONTOLOGY
Proves distinct human exemplars (`firstPerson ≠ secondPerson`), identity-preserving
Baptism transition from `.invincibleIgnoranceGoodFaith` to `.baptizedInGrace` on
`Ω₀.personLedger`, Creator-creature separation, and distinct Chalcedonian divine vs.
human natures enabling icon veneration (*dulia*) while excluding adoration (*latria*).
-/
theorem witness_firstCommandment_persons_incarnation_and_icons :
    let p_pre := canonicalFirstCommandmentModel.secondPerson
    let p_post := Ω₀.stepSacrament p_pre .validLicitFruitfulAdultBaptism
    canonicalFirstCommandmentModel.firstPerson ≠ canonicalFirstCommandmentModel.secondPerson ∧
    DomainSubject.divine canonicalFirstCommandmentModel.creator ≠
      DomainSubject.creature canonicalFirstCommandmentModel.creature ∧
    canonicalFirstCommandmentModel.hypostaticUnion.divineNature ≠
      canonicalFirstCommandmentModel.hypostaticUnion.humanNature ∧
    isPermissibleImageAct .venerateDulia .christIncarnate = true ∧
    isPermissibleImageAct .adoreLatria .christIncarnate = false ∧
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    canonicalFirstCommandmentModel.personIsInvinciblyIgnorant p_pre ∧
    ¬ canonicalFirstCommandmentModel.personIsBaptized p_pre ∧
    canonicalFirstCommandmentModel.personIsBaptized p_post ∧
    canonicalFirstCommandmentModel.personHasSanctifyingGrace p_post := by
  refine ⟨?_, creator_ne_creature _ _, Ω₀.hypostaticUnion.twoDistinctNatures,
    rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2281 register=R3_DEONTIC
Proves non-collapse of `Ω₀.Act` evaluations (`monotheisticOrderAct` vs.
`idolatrousSubstitutionAct`), opposite classification of simony vs. legitimate
ministerial offering (`CCC 2121..2122`), and separation of involuntary doubt from
willful incredulity (`CCC 2088`).
-/
theorem witness_firstCommandment_acts_simony_and_doubt :
    CanonicalAct.monotheisticOrderAct ≠ CanonicalAct.idolatrousSubstitutionAct ∧
    (canonicalFirstCommandmentModel.toKernelAct .monotheisticOrderAct).evaluateObjective =
      .morallyGood ∧
    (canonicalFirstCommandmentModel.toKernelAct .idolatrousSubstitutionAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalFirstCommandmentModel.toKernelAct .monotheisticOrderAct).evaluateObjective ≠
      (canonicalFirstCommandmentModel.toKernelAct .idolatrousSubstitutionAct).evaluateObjective ∧
    canonicalFirstCommandmentModel.offeringConfig.isLegitimateOffering = true ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.MinisterialOfferingConfig.isLegitimateOffering
      { isPurchaseOrSaleOfSpiritualGood := true
        determinedByCompetentAuthority := true
        needyDeprivedByPoverty := false } = false ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.FaithOffenseCase.isSinAgainstFaith
      { kind := .involuntaryDoubt, isBaptized := true, deliberatelyCultivated := false } = false ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.FaithOffenseCase.isSinAgainstFaith
      { kind := .heresy, isBaptized := true, deliberatelyCultivated := true } = true := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2282 register=R4_PASTORAL
Proves all three `R4_PASTORAL` structural anchors (`2097, 2100, 2130`) are pairwise
distinct and properly bound, alongside non-collapse across `ReligionDefectMode`,
`FaithSinKind`, `HopeSinKind`, `CharitySinKind`, and `IrreligionSinKind`.
-/
theorem witness_firstCommandment_pastoral_anchors_and_taxonomies :
    canonicalFirstCommandmentModel.adorationAnchor2097.node.cccId = 2097 ∧
    canonicalFirstCommandmentModel.sacrificeAnchor2100.node.cccId = 2100 ∧
    canonicalFirstCommandmentModel.otAnchor2130.node.cccId = 2130 ∧
    canonicalFirstCommandmentModel.adorationAnchor2097.node.cccId ≠
      canonicalFirstCommandmentModel.sacrificeAnchor2100.node.cccId ∧
    canonicalFirstCommandmentModel.sacrificeAnchor2100.node.cccId ≠
      canonicalFirstCommandmentModel.otAnchor2130.node.cccId ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionDefectMode.virtueOfReligion ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionDefectMode.superstitionExcess ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionDefectMode.superstitionExcess ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.ReligionDefectMode.irreligionDefect ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.FaithSinKind.heresy ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.FaithSinKind.apostasy ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.HopeSinKind.despair ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.HopeSinKind.presumptionOwnCapacity ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.CharitySinKind.indifference ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.CharitySinKind.hatredOfGod ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.IrreligionSinKind.temptingGod ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.IrreligionSinKind.simony ∧
    FormalCCC.BlindA.Pillar3.FirstCommandment.IrreligionSinKind.sacrilege ≠
      FormalCCC.BlindA.Pillar3.FirstCommandment.IrreligionSinKind.simony := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.FirstCommandment
