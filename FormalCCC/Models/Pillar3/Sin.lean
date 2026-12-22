import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar3.Sin
import FormalCCC.Adjudicated.Pillar3.Sin

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B53` bridge instantiation,
and `= rfl` projection theorems for Pillar 3 Cluster `P3_09_Sin`
(`CCC 1846..1876`, Tier 1, `WIT-2120..2122`).

Verifies:
1. All three structures declared in `FormalCCC.Adjudicated.Pillar3.Sin`
   (`CanonicalSinModel`, `CanonicalSinBody`, `SinInBriefPredicates`) are
   instantiated directly over `Ω₀` (`T2-F12-05`).
2. `sinGravity`, `Person`, `personHasSanctifyingGrace`, `Act`, `toKernelAct`,
   `mortalSinAct`, `venialSinAct`, and `goodAct` project directly from `Ω₀` by
   `= rfl`, witnessed in `sin_projects_omega0_rfl`.
3. All four `IP-2120..IP-2123` background bridges are instantiated cleanly to close
   `body_entails_sin_inBrief` for `CCC 1870..1876`.
4. Three strict non-triviality witnesses (`WIT-2120..WIT-2122`) establish anti-laxism,
   anti-rigorism, `Ω₀.Person` three-state separation (grace, venial-in-grace, mortal),
   `Ω₀.Act` evaluation separation, and completeness of capital (`7`) and crying (`5`) lists.
-/

namespace FormalCCC.Models.Pillar3.Sin

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar3.Sin
open FormalCCC.Adjudicated.Pillar3.Sin

/-! ## Section 1: Concrete `Ω₀`-Synchronized Person Samples & Helper Records -/

/-- Confirmed adult in sanctifying grace drawn directly from `Ω₀`. -/
def personInGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .confirmedInGrace⟩

/-- Baptized adult committing only venial sin, retaining sanctifying grace. -/
def personVenialSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Baptized adult in mortal sin who lost sanctifying grace while keeping character. -/
def personInMortalSinSample : Ω₀.Person :=
  ⟨.lapsedAdult, .baptizedMortalSinCharacterIntact⟩

/-- Canonical mortal sin profile fulfilling grave matter, full knowledge, and deliberate consent. -/
def canonicalMortalProfile : FormalCCC.BlindA.Pillar3.Sin.SinActProfile :=
  { evalInput :=
      { graveMatter := true
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := true }
    mode := .deed
    recipient := .neighbor
    knowledgePosture := .fullAwareness
    imputabilityModifier := .none
    hasGraveObject := true
    incompatibleWithCharity := true
    involvesMoralDisorder := true
    opposedToReason := true
    opposedToEternalLaw := true
    rootedInFreeWillHeart := true
    wrongedParty := .parentOrFilial
    objWeight := 10 }

/-- Canonical venial sin profile with light matter leaving sanctifying grace intact. -/
def canonicalVenialProfile : FormalCCC.BlindA.Pillar3.Sin.SinActProfile :=
  { evalInput :=
      { graveMatter := false
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := false }
    mode := .utterance
    recipient := .neighbor
    knowledgePosture := .fullAwareness
    imputabilityModifier := .none
    hasGraveObject := false
    incompatibleWithCharity := false
    involvesMoralDisorder := true
    opposedToReason := true
    opposedToEternalLaw := true
    rootedInFreeWillHeart := true
    wrongedParty := .stranger
    objWeight := 1 }

/-- All six classification axes required for multi-axis sin taxonomy (`CCC 1853`). -/
def allSupportedAxes : List FormalCCC.BlindA.Pillar3.Sin.SinClassificationAxis :=
  [.byObject, .byOpposedVirtue, .byCommandment, .byRecipient,
   .bySpiritualOrCarnal, .byExpressionMode]

/-! ## Section 2: Concrete `Ω₀` Model & `CanonicalSinBody` Proof -/

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Concrete `CanonicalSinModel` projecting `sinGravity`, `Person`,
`personHasSanctifyingGrace`, `Act`, and `toKernelAct` directly from `Ω₀` by `rfl`.
-/
def canonicalSinModel : CanonicalSinModel where
  sinGravity := Ω₀.sinGravity
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  personInGrace := personInGraceSample
  personInMortalSin := personInMortalSinSample
  personVenialState := personVenialSample
  mortalSinAct := .mortalSinFullConsentAct
  venialSinAct := .venialImperfectionAct
  goodAct := .virtuousPrudenceAct
  mercyState :=
    { createdWithoutAgentConsent := true
      savingRequiresFreeCooperation := true
      admitsAndConfessesFaults := true
      deniesPossessingSin := false
      receivesForgivenessAndCleansing := true
      selfDeceivedWithoutTruth := false }
  convictionProfile :=
    { graceSuperaboundsOverSin := true
      graceUncoversWoundBeforeHealing := true
      conscienceJudgesInternally := true
      spiritOfTruthActsAsConsoler := true
      giftTruthOfConscience := true
      giftCertaintyOfRedemption := true
      confersNewGraceAndLove := true }
  sinDefinition :=
    { mode := .deed
      offendsReason := true
      offendsTruth := true
      offendsRightConscience := true
      failsGenuineLoveGodAndNeighbor := true
      causedByPerverseAttachment := true
      woundsHumanNature := true
      injuresHumanSolidarity := true
      contraryToEternalLaw := true }
  theologicalOffense :=
    { offenseAgainstGod := true
      setsItselfAgainstGodsLove := true
      disobedienceLikeFirstSin := true
      proudSelfExaltationOverGod := true
      selfLoveUntoContemptOfGod := true
      opposedToChristsObedience := true
      christsObedienceSaves := true }
  passionParadox :=
    { manifestations := [.unbelief, .murderousHatred, .betrayalByJudas, .denialByPeter]
      exposesSinViolenceClearly := true
      mercyVanquishesSin := true
      sacrificeBecomesInexhaustibleSourceOfPardon := true }
  paulineVariety :=
    { category := .enmityStrifeAndAnger
      contrastsWithFruitOfSpirit := true
      excludesFromKingdomIfPracticed := true }
  taxonomyEntry :=
    { object :=
        { objectLabel := "graveInjustice"
          conformsToTrueGood := false
          intrinsicallyEvil := true
          intrinsicallyDisordered := true }
      opposedVirtueLabel := "justice"
      violatedByExcess := false
      violatedCommandmentNum := 7
      target := .againstNeighbor
      axis := .spiritual
      mode := .deed
      rootInHumanHeartAndFreeWill := true
      charityAlsoResidesInHeart := true
      sinWoundsCharityInHeart := true }
  supportedAxes := allSupportedAxes
  gravityBasis :=
    { evidentInScripture := true
      partOfChurchTradition := true
      corroboratedByHumanExperience := true
      mortalVenialDistinct := true }
  mortalCharityImpact :=
    { gravity := .mortal
      destroysCharity := true
      turnsFromUltimateEndToInferiorGood := true
      allowsCharityToSubsist := false
      offendsAndWoundsCharity := true }
  venialCharityImpact :=
    { gravity := .venial
      destroysCharity := false
      turnsFromUltimateEndToInferiorGood := false
      allowsCharityToSubsist := true
      offendsAndWoundsCharity := true }
  objectCompatibility :=
    { gravity := .mortal
      objectIncompatibleWithCharity := true
      contradictsLoveOfGodOrNeighbor := true
      requiresNewMercyInitiative := true
      normallyRestoredViaReconciliation := true
      involvesNonOpposingDisorder := false }
  mortalProfile := canonicalMortalProfile
  venialProfile := canonicalVenialProfile
  graveMatterSpec :=
    { decalogueCommandment := 4
      objectRank := 10
      victim := .parentOrKin
      isGraveByDecalogue := true }
  knowledgeConsent :=
    { knowsSinfulCharacter := true
      knowsOppositionToGodsLaw := true
      consentSufficientlyDeliberate := true
      feignedIgnorance := false
      hardnessOfHeart := false
      voluntarinessHeightened := false }
  imputability :=
    { unintentionalIgnorance := false
      ignorantOfCoreMoralPrinciples := false
      passionsOrFeelingsPressure := false
      externalDuress := false
      pathologicalDisorder := false
      deliberateMalice := true
      modifier := .none
      gravestCulpability := true }
  maliceMitigatesClaimed := false
  mortalConsequence :=
    { isRadicalPossibilityOfFreedom := true
      losesCharity := true
      deprivedOfSanctifyingGrace := true
      isRepentedAndForgiven := false
      excludedFromKingdom := true
      eternalDeathRisk := true
      canJudgeActObjectivelyGrave := true
      entrustsPersonJudgmentToGod := true }
  venialEffects :=
    { weakensCharity := true
      disorderedAffectionForCreatedGoods := true
      impedesVirtueProgress := true
      meritsTemporalPunishment := true
      deliberateUnrepentedCount := 1
      disposesTowardMortalSin := true
      breaksCovenantWithGod := false
      deprivesSanctifyingGraceOrFriendship := false
      humanlyReparableWithGrace := true
      remedyViaConfession := true }
  mercyVsImpenitence :=
    { godMercyHasNoLimit := true
      deliberatelyRefusesMercyByRepenting := false
      rejectsSpiritSalvationAndPardon := false
      hardnessLeadsToFinalImpenitence := false
      eternalLossPossible := false }
  repentedExcludedClaimed := false
  viceProliferation :=
    { repeatedSinActs := 3
      createsProclivityAndVice := true
      cloudsConscience := true
      corruptsConcreteJudgment := true
      destroysMoralSenseAtRoot := false }
  capitalSinList := FormalCCC.BlindB.Pillar3.Sin.allCapitalSins
  cryingSinList := FormalCCC.BlindB.Pillar3.Sin.allSinsCryingToHeaven
  cooperationSample :=
    { isPersonalAct := true
      hasObligationToPreventOrDisclose := true
      cooperationModes := [.directVoluntaryParticipation]
      responsibleForOthersSin := true }
  omissionAlwaysCulpableClaimed := false
  socialSin :=
    { fostersComplicity := true
      spreadsConcupiscenceViolenceInjustice := true
      originatesFromPersonalSins := true
      generatesInstitutionsContraryToGood := true
      inducesVictimsTowardEvil := true
      socialSinIsAnalogousNotReplacingPersonal := true }
  augustinianTriadFlag := true
  objectPrimacyFlag := true
  beatitudeRequiresCharityFlag := true
  venialRepetitionEngendersViceFlag := true
  anchor1846 := adjPrayerAnchor_1846
  anchor1870 := adjPrayerAnchor_1870
  pastoralBridge := FormalCCC.BlindA.Pillar3.Sin.verifiedMercyPastoralBridge

/--
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Proof that `canonicalSinModel` satisfies every invariant of `CanonicalSinBody`.
-/
theorem canonicalSinBody :
    CanonicalSinBody canonicalSinModel where
  kernelAndOmegaLaws := by
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
      intro h <;> cases h
  mercyAndConvictionLaws := by
    refine ⟨⟨rfl, rfl, by simp [canonicalSinModel], by simp [canonicalSinModel]⟩, rfl,
      ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  natureAndPaschalLaws := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inr (Or.inl rfl),
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨by decide, rfl, rfl, rfl⟩⟩
  taxonomyLaws := by
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, by decide, by decide⟩, ?_⟩
    intro ax; cases ax <;> simp [canonicalSinModel, allSupportedAxes]
  gravityAndImpactLaws := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl⟩,
      ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl, ?_⟩
    intro h; cases h
  imputabilityAndConsequenceLaws := by
    refine ⟨rfl,
      ⟨by simp [canonicalSinModel], fun h => by rcases h with h | h <;> cases h⟩,
      ⟨rfl, (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h), (fun _ => rfl)⟩,
      rfl,
      ⟨rfl, rfl, rfl, (fun _ => ⟨rfl, rfl⟩), rfl, rfl⟩,
      rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl)⟩,
      ⟨rfl, (fun h => by cases h), (fun _ => rfl)⟩,
      rfl⟩
  proliferationAndSocialLaws := by
    refine ⟨⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩, by decide, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  bridgeFlagLaws := ⟨rfl, rfl, rfl, rfl⟩
  pastoralAnchorLaws := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 3: *In Brief* `B53` Predicate & Bridge Instantiations (`IP-2120..2123`) -/

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Instantiation of `SinInBriefPredicates` over `canonicalSinModel`.
-/
def canonicalSinInBriefPredicates :
    SinInBriefPredicates canonicalSinModel := {}

/-- @provenance ccc_id=1871 span=0..215 register=R3_DEONTIC -/
theorem canonicalIP2120 :
    IP2120_AugustinianTriadModeRestrictionBridge
      BB_Mode (fun m => m = .utterance ∨ m = .deed ∨ m = .desire)
      canonicalSinModel.sinDefinition.mode
      (canonicalSinModel.sinDefinition.contraryToEternalLaw = true)
      (canonicalSinModel.augustinianTriadFlag = true) :=
  { triadModesMatchEternalLawFormulation := fun _ _ => rfl }

/-- @provenance ccc_id=1873 span=0..120 register=R3_DEONTIC -/
theorem canonicalIP2121 :
    IP2121_ObjectDeterminesSpeciesAndGravityBridge
      canonicalSinModel.mortalProfile.hasGraveObject
      (FormalCCC.BlindA.Pillar3.Sin.SinClassificationAxis.byObject ∈
        canonicalSinModel.supportedAxes)
      canonicalSinModel.mortalProfile.evalInput.graveMatter
      (canonicalSinModel.objectPrimacyFlag = true) :=
  { objectPrimacyForKindAndGravity := fun _ _ => ⟨rfl, rfl⟩ }

/-- @provenance ccc_id=1874 span=0..285 register=R3_DEONTIC -/
theorem canonicalIP2122 :
    IP2122_BeatitudeRequiresCharityBridge
      canonicalSinModel.Person
      canonicalSinModel.personHasSanctifyingGrace
      (fun p => ¬ canonicalSinModel.personHasSanctifyingGrace p)
      (canonicalSinModel.beatitudeRequiresCharityFlag = true) :=
  { noCharityExcludesFromBeatitude := fun _ => rfl }

/-- @provenance ccc_id=1876 span=0..94 register=R3_DEONTIC -/
theorem canonicalIP2123 :
    IP2123_VenialRepetitionEngendersViceBridge
      canonicalSinModel.Person
      canonicalSinModel.Act
      BB_Capital
      (fun a => a = canonicalSinModel.venialSinAct)
      (fun p a =>
        p = canonicalSinModel.personVenialState ∧ a = canonicalSinModel.venialSinAct)
      (fun _ c => c ∈ canonicalSinModel.capitalSinList)
      (canonicalSinModel.venialRepetitionEngendersViceFlag = true) :=
  { repeatedVenialEngendersVice := fun _ _ _ _ =>
      ⟨⟨.pride, by simp [canonicalSinModel, FormalCCC.BlindB.Pillar3.Sin.allCapitalSins]⟩, rfl⟩ }

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Closed *In Brief* `B53` entailment verifying all seven summary items on `Ω₀`.
-/
theorem canonical_sin_entails_inBrief_B53 :
    canonicalSinInBriefPredicates.ib1870 ∧
    canonicalSinInBriefPredicates.ib1871 ∧
    canonicalSinInBriefPredicates.ib1872 ∧
    canonicalSinInBriefPredicates.ib1873 ∧
    canonicalSinInBriefPredicates.ib1874 ∧
    canonicalSinInBriefPredicates.ib1875 ∧
    canonicalSinInBriefPredicates.ib1876 :=
  body_entails_sin_inBrief
    canonicalSinModel
    canonicalSinBody
    canonicalIP2120
    canonicalIP2121
    canonicalIP2122
    canonicalIP2123

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Verifies that `sinGravity`, `Person`, `personHasSanctifyingGrace`, `Act`,
`toKernelAct`, `mortalSinAct`, `venialSinAct`, `goodAct`, and both `kernelEval`
arms project directly from `Ω₀` by `rfl`.
-/
theorem sin_projects_omega0_rfl :
    canonicalSinModel.sinGravity = Ω₀.sinGravity ∧
    canonicalSinModel.Person = Ω₀.Person ∧
    canonicalSinModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalSinModel.Act = Ω₀.Act ∧
    canonicalSinModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalSinModel.mortalSinAct = .mortalSinFullConsentAct ∧
    canonicalSinModel.venialSinAct = .venialImperfectionAct ∧
    canonicalSinModel.goodAct = .virtuousPrudenceAct ∧
    canonicalSinModel.sinGravity.kernelEval .mortal =
      Ω₀.toKernelAct .mortalSinFullConsentAct ∧
    canonicalSinModel.sinGravity.kernelEval .venial =
      Ω₀.toKernelAct .venialImperfectionAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   Ω₀_sinGravity_mortal_kernelAct, Ω₀_sinGravity_venial_kernelAct⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-2120..2122`) -/

/--
@non_trivial_witness id=WIT-2120 register=R3_DEONTIC
Blocks laxism (collapsing mortal to venial) and rigorism (treating venial as
destroying sanctifying grace) while preserving God's mercy on repentance.
-/
theorem witness_sin_anti_laxism_and_anti_rigorism :
    canonicalSinModel.sinGravity.gravityOf canonicalSinModel.sinGravity.mortalSample ≠ .venial ∧
    canonicalSinModel.mortalCharityImpact.destroysCharity = true ∧
    canonicalSinModel.venialCharityImpact.allowsCharityToSubsist = true ∧
    canonicalSinModel.sinGravity.noSinBeyondGodsMercyIfRepented = true ∧
    canonicalSinModel.mortalProfile ≠ canonicalSinModel.venialProfile ∧
    canonicalSinModel.repentedExcludedClaimed = false :=
  sin_blocks_laxism_and_rigorism canonicalSinModel canonicalSinBody

/--
@non_trivial_witness id=WIT-2121 register=R3_DEONTIC
Proves three-way separation on `Ω₀.Person` (grace, venial-in-grace, mortal sin)
and three-way separation on `Ω₀.Act` (mortal, venial, good) alongside the mortal
gravity triad (`graveMatter ∧ fullKnowledge ∧ deliberateConsent`).
-/
theorem witness_sin_omega0_three_states_and_gravity_triad :
    personInGraceSample ≠ personInMortalSinSample ∧
    personInGraceSample ≠ personVenialSample ∧
    personVenialSample ≠ personInMortalSinSample ∧
    (Ω₀.personLedger personInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger personVenialSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger personInMortalSinSample).hasSanctifyingGrace = false ∧
    CanonicalAct.mortalSinFullConsentAct ≠ CanonicalAct.venialImperfectionAct ∧
    CanonicalAct.mortalSinFullConsentAct ≠ CanonicalAct.virtuousPrudenceAct ∧
    (Ω₀.toKernelAct .mortalSinFullConsentAct).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .virtuousPrudenceAct).evaluateObjective = .morallyGood ∧
    canonicalSinModel.mortalProfile.evalInput.graveMatter = true ∧
    canonicalSinModel.mortalProfile.evalInput.fullKnowledge = true ∧
    canonicalSinModel.mortalProfile.evalInput.deliberateConsent = true := by
  have hm := (mortal_and_venial_profiles_classified canonicalSinModel canonicalSinBody).1
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, hm.1, hm.2.1, hm.2.2⟩ <;>
    intro h <;> cases h

/--
@non_trivial_witness id=WIT-2122 register=R3_DEONTIC
Confirms completeness of capital (`7`) and crying (`5`) sin lists, non-destruction
of the moral sense at its root, non-excusing malice, and analogical social sin.
-/
theorem witness_sin_proliferation_lists_and_social_sin :
    canonicalSinModel.viceProliferation.createsProclivityAndVice = true ∧
    canonicalSinModel.viceProliferation.destroysMoralSenseAtRoot = false ∧
    canonicalSinModel.capitalSinList.length = 7 ∧
    canonicalSinModel.cryingSinList.length = 5 ∧
    canonicalSinModel.maliceMitigatesClaimed = false ∧
    canonicalSinModel.omissionAlwaysCulpableClaimed = false ∧
    canonicalSinModel.socialSin.socialSinIsAnalogousNotReplacingPersonal = true ∧
    canonicalSinModel.capitalSinList.length ≠ canonicalSinModel.cryingSinList.length ∧
    canonicalSinModel.viceProliferation.createsProclivityAndVice ≠
      canonicalSinModel.viceProliferation.destroysMoralSenseAtRoot := by
  have hp := proliferation_cooperation_and_social_sin canonicalSinModel canonicalSinBody
  have hm := malice_and_feigned_ignorance_do_not_excuse canonicalSinModel canonicalSinBody
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hm.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2,
    (by rw [hp.2.2.1, hp.2.2.2.1]; intro h; cases h),
    (by rw [hp.1, hp.2.1]; intro h; cases h)⟩

end FormalCCC.Models.Pillar3.Sin
