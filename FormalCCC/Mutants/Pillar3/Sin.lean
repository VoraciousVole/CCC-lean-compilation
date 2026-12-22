import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar3.Sin

/-!
Adversarial Red-Team Mutant Suite for Pillar 3 Cluster `P3_09_Sin`
(`CCC 1846..1876`, reserved IDs `MUT-2120..MUT-2139`).

Every mutant `Mutant_<Name> (M : CanonicalSinModel)` satisfies the upfront
**counterfeit-satisfiability contract**:
1. `exists_counterfeit_<name> : ∃ M_heretic : CanonicalSinModel, Mutant_<Name> M_heretic`
   exhibits a concrete inhabiting model *without* `CanonicalSinBody`.
2. `refutes_<name> (M : CanonicalSinModel) (hB : CanonicalSinBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the counter-position.

Mutants covered (`10` substantive mutants):
- `MUT-2120`: `OneElementCollapse` (`CCC 1855, 1857, 1862`)
- `MUT-2121`: `LaxismCollapsesMortalToVenial` (`CCC 1855, 1857`)
- `MUT-2122`: `RigorismVenialDestroysGrace` (`CCC 1855, 1862, 1863`)
- `MUT-2123`: `DenialOfGodsMercyOnRepentance` (`CCC 1864`)
- `MUT-2124`: `DenialOfGravityTriad` (`CCC 1857`)
- `MUT-2125`: `ManichaeanSinAsSubstance` (`CCC 1853, 1865`)
- `MUT-2126`: `MaliceMitigatesCulpability` (`CCC 1860`)
- `MUT-2127`: `OmissionAlwaysCulpable` (`CCC 1868`)
- `MUT-2128`: `SocialSinReplacesPersonal` (`CCC 1869`)
- `MUT-2129`: `TruncatedCapitalOrCryingLists` (`CCC 1866, 1867`)
-/

namespace FormalCCC.Mutants.Pillar3.Sin

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.Sin

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Counterfeit `MoralAct` populating heretic action slots. -/
private def counterfeitGoodAct : MoralAct :=
  Ω₀.toKernelAct .virtuousPrudenceAct

/-- Counterfeit `SinActProfile` missing grave matter, knowledge, and consent. -/
private def counterfeitEmptyProfile : FormalCCC.BlindA.Pillar3.Sin.SinActProfile :=
  { evalInput :=
      { graveMatter := false
        fullKnowledge := false
        deliberateConsent := false
        isMoralDefect := true
        destroysCharity := false }
    mode := .omission
    recipient := .neighbor
    knowledgePosture := .unintentionalIgnorance
    imputabilityModifier := .unintentionalIgnorance
    hasGraveObject := false
    incompatibleWithCharity := false
    involvesMoralDisorder := false
    opposedToReason := false
    opposedToEternalLaw := false
    rootedInFreeWillHeart := false
    wrongedParty := .stranger
    objWeight := 0 }

/-- Base unconstrained `CanonicalSinModel` violating doctrinal clauses without `Body`. -/
private def baseCounterfeitModel : CanonicalSinModel where
  sinGravity := Ω₀.sinGravity
  Person := PUnit
  personHasSanctifyingGrace := fun _ => True
  Act := PUnit
  toKernelAct := fun _ => counterfeitGoodAct
  personInGrace := ()
  personInMortalSin := ()
  personVenialState := ()
  mortalSinAct := ()
  venialSinAct := ()
  goodAct := ()
  mercyState :=
    { createdWithoutAgentConsent := false
      savingRequiresFreeCooperation := false
      admitsAndConfessesFaults := false
      deniesPossessingSin := true
      receivesForgivenessAndCleansing := false
      selfDeceivedWithoutTruth := true }
  convictionProfile :=
    { graceSuperaboundsOverSin := false
      graceUncoversWoundBeforeHealing := false
      conscienceJudgesInternally := false
      spiritOfTruthActsAsConsoler := false
      giftTruthOfConscience := false
      giftCertaintyOfRedemption := false
      confersNewGraceAndLove := false }
  sinDefinition :=
    { mode := .omission
      offendsReason := false
      offendsTruth := false
      offendsRightConscience := false
      failsGenuineLoveGodAndNeighbor := false
      causedByPerverseAttachment := false
      woundsHumanNature := false
      injuresHumanSolidarity := false
      contraryToEternalLaw := false }
  theologicalOffense :=
    { offenseAgainstGod := false
      setsItselfAgainstGodsLove := false
      disobedienceLikeFirstSin := false
      proudSelfExaltationOverGod := false
      selfLoveUntoContemptOfGod := false
      opposedToChristsObedience := false
      christsObedienceSaves := false }
  passionParadox :=
    { manifestations := []
      exposesSinViolenceClearly := false
      mercyVanquishesSin := false
      sacrificeBecomesInexhaustibleSourceOfPardon := false }
  paulineVariety :=
    { category := .enmityStrifeAndAnger
      contrastsWithFruitOfSpirit := false
      excludesFromKingdomIfPracticed := false }
  taxonomyEntry :=
    { object :=
        { objectLabel := "neutral"
          conformsToTrueGood := true
          intrinsicallyEvil := false
          intrinsicallyDisordered := false }
      opposedVirtueLabel := "none"
      violatedByExcess := false
      violatedCommandmentNum := 0
      target := .againstSelf
      axis := .carnal
      mode := .omission
      rootInHumanHeartAndFreeWill := false
      charityAlsoResidesInHeart := false
      sinWoundsCharityInHeart := false }
  supportedAxes := []
  gravityBasis :=
    { evidentInScripture := false
      partOfChurchTradition := false
      corroboratedByHumanExperience := false
      mortalVenialDistinct := false }
  mortalCharityImpact :=
    { gravity := .venial
      destroysCharity := false
      turnsFromUltimateEndToInferiorGood := false
      allowsCharityToSubsist := true
      offendsAndWoundsCharity := false }
  venialCharityImpact :=
    { gravity := .mortal
      destroysCharity := true
      turnsFromUltimateEndToInferiorGood := true
      allowsCharityToSubsist := false
      offendsAndWoundsCharity := true }
  objectCompatibility :=
    { gravity := .venial
      objectIncompatibleWithCharity := false
      contradictsLoveOfGodOrNeighbor := false
      requiresNewMercyInitiative := false
      normallyRestoredViaReconciliation := false
      involvesNonOpposingDisorder := false }
  mortalProfile := counterfeitEmptyProfile
  venialProfile := counterfeitEmptyProfile
  graveMatterSpec :=
    { decalogueCommandment := 0
      objectRank := 0
      victim := .stranger
      isGraveByDecalogue := false }
  knowledgeConsent :=
    { knowsSinfulCharacter := false
      knowsOppositionToGodsLaw := false
      consentSufficientlyDeliberate := false
      feignedIgnorance := true
      hardnessOfHeart := true
      voluntarinessHeightened := false }
  imputability :=
    { unintentionalIgnorance := true
      ignorantOfCoreMoralPrinciples := true
      passionsOrFeelingsPressure := true
      externalDuress := true
      pathologicalDisorder := true
      deliberateMalice := true
      modifier := .none
      gravestCulpability := false }
  maliceMitigatesClaimed := true
  mortalConsequence :=
    { isRadicalPossibilityOfFreedom := false
      losesCharity := false
      deprivedOfSanctifyingGrace := false
      isRepentedAndForgiven := true
      excludedFromKingdom := false
      eternalDeathRisk := false
      canJudgeActObjectivelyGrave := false
      entrustsPersonJudgmentToGod := false }
  venialEffects :=
    { weakensCharity := false
      disorderedAffectionForCreatedGoods := false
      impedesVirtueProgress := false
      meritsTemporalPunishment := false
      deliberateUnrepentedCount := 2
      disposesTowardMortalSin := false
      breaksCovenantWithGod := true
      deprivesSanctifyingGraceOrFriendship := true
      humanlyReparableWithGrace := false
      remedyViaConfession := false }
  mercyVsImpenitence :=
    { godMercyHasNoLimit := false
      deliberatelyRefusesMercyByRepenting := true
      rejectsSpiritSalvationAndPardon := false
      hardnessLeadsToFinalImpenitence := false
      eternalLossPossible := false }
  repentedExcludedClaimed := true
  viceProliferation :=
    { repeatedSinActs := 3
      createsProclivityAndVice := false
      cloudsConscience := false
      corruptsConcreteJudgment := false
      destroysMoralSenseAtRoot := true }
  capitalSinList := [.pride]
  cryingSinList := [.wageInjustice]
  cooperationSample :=
    { isPersonalAct := false
      hasObligationToPreventOrDisclose := false
      cooperationModes := []
      responsibleForOthersSin := false }
  omissionAlwaysCulpableClaimed := true
  socialSin :=
    { fostersComplicity := false
      spreadsConcupiscenceViolenceInjustice := false
      originatesFromPersonalSins := false
      generatesInstitutionsContraryToGood := false
      inducesVictimsTowardEvil := false
      socialSinIsAnalogousNotReplacingPersonal := false }
  augustinianTriadFlag := false
  objectPrimacyFlag := false
  beatitudeRequiresCharityFlag := false
  venialRepetitionEngendersViceFlag := false
  anchor1846 := adjPrayerAnchor_1846
  anchor1870 := adjPrayerAnchor_1870
  pastoralBridge := FormalCCC.BlindA.Pillar3.Sin.verifiedMercyPastoralBridge

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-2120..2129`) -/

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
One-element collapse mutant: collapses `Person` and `Act` to single points.
-/
def Mutant_OneElementCollapse (M : CanonicalSinModel) : Prop :=
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧ (∀ a₁ a₂ : M.Act, a₁ = a₂)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalSinModel, Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-2120 target=OneElementCollapse target_ccc=[1855,1857,1862] -/
theorem refutes_one_element_collapse
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hp, _⟩
  exact hB.kernelAndOmegaLaws.2.1 (hp M.personInGrace M.personInMortalSin)

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
Laxism mutant (`CCC 1855, 1857`): collapses mortal sin into venial or denies
that mortal sin destroys charity.
-/
def Mutant_LaxismCollapsesMortalToVenial (M : CanonicalSinModel) : Prop :=
  M.mortalCharityImpact.destroysCharity = false ∨ M.mortalProfile.gravity = .venial

theorem exists_counterfeit_laxism_collapses_mortal_to_venial :
    ∃ M_heretic : CanonicalSinModel, Mutant_LaxismCollapsesMortalToVenial M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2121 target=LaxismCollapsesMortalToVenial target_ccc=[1855,1857] -/
theorem refutes_laxism_collapses_mortal_to_venial
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_LaxismCollapsesMortalToVenial M := by
  have hs := sin_blocks_laxism_and_rigorism M hB
  rintro (hd | hg)
  · rw [hs.2.1] at hd; cases hd
  · rw [hB.gravityAndImpactLaws.2.2.2.2.2.2.2.1] at hg; cases hg

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
Rigorism mutant (`CCC 1855, 1862, 1863`): treats venial sin as destroying
charity or depriving the soul of sanctifying grace.
-/
def Mutant_RigorismVenialDestroysGrace (M : CanonicalSinModel) : Prop :=
  M.venialCharityImpact.allowsCharityToSubsist = false ∨
  M.venialEffects.deprivesSanctifyingGraceOrFriendship = true

theorem exists_counterfeit_rigorism_venial_destroys_grace :
    ∃ M_heretic : CanonicalSinModel, Mutant_RigorismVenialDestroysGrace M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2122 target=RigorismVenialDestroysGrace target_ccc=[1855,1862,1863] -/
theorem refutes_rigorism_venial_destroys_grace
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_RigorismVenialDestroysGrace M := by
  have hs := sin_blocks_laxism_and_rigorism M hB
  rintro (ha | hd)
  · rw [hs.2.2.1] at ha; cases ha
  · have hve := hB.imputabilityAndConsequenceLaws.2.2.2.2.2.2.1.2.2.2.2.2.1
    rw [hve] at hd; cases hd

/--
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
Mercy-denial mutant (`CCC 1864`): asserts God's mercy is limited or excludes
repented sinners from pardon.
-/
def Mutant_DenialOfGodsMercyOnRepentance (M : CanonicalSinModel) : Prop :=
  M.mercyVsImpenitence.godMercyHasNoLimit = false ∨ M.repentedExcludedClaimed = true

theorem exists_counterfeit_denial_of_gods_mercy_on_repentance :
    ∃ M_heretic : CanonicalSinModel, Mutant_DenialOfGodsMercyOnRepentance M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2123 target=DenialOfGodsMercyOnRepentance target_ccc=[1864] -/
theorem refutes_denial_of_gods_mercy_on_repentance
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_DenialOfGodsMercyOnRepentance M := by
  rintro (hl | hr)
  · rw [hB.imputabilityAndConsequenceLaws.2.2.2.2.2.2.2.1.1] at hl; cases hl
  · rw [hB.imputabilityAndConsequenceLaws.2.2.2.2.2.2.2.2] at hr; cases hr

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
Gravity-triad denial mutant (`CCC 1857`): claims `mortalProfile` lacks grave
matter, full knowledge, or deliberate consent.
-/
def Mutant_DenialOfGravityTriad (M : CanonicalSinModel) : Prop :=
  M.mortalProfile.evalInput.graveMatter = false ∨
  M.mortalProfile.evalInput.fullKnowledge = false ∨
  M.mortalProfile.evalInput.deliberateConsent = false

theorem exists_counterfeit_denial_of_gravity_triad :
    ∃ M_heretic : CanonicalSinModel, Mutant_DenialOfGravityTriad M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2124 target=DenialOfGravityTriad target_ccc=[1857] -/
theorem refutes_denial_of_gravity_triad
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_DenialOfGravityTriad M := by
  have hm := (mortal_and_venial_profiles_classified M hB).1
  rintro (hg | hk | hc)
  · rw [hm.1] at hg; cases hg
  · rw [hm.2.1] at hk; cases hk
  · rw [hm.2.2] at hc; cases hc

/--
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
Manichaean sin-as-substance mutant (`CCC 1853, 1865`): claims sin is not rooted
in human free will or destroys the moral sense at its root.
-/
def Mutant_ManichaeanSinAsSubstance (M : CanonicalSinModel) : Prop :=
  M.taxonomyEntry.rootInHumanHeartAndFreeWill = false ∨
  M.viceProliferation.destroysMoralSenseAtRoot = true

theorem exists_counterfeit_manichaean_sin_as_substance :
    ∃ M_heretic : CanonicalSinModel, Mutant_ManichaeanSinAsSubstance M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2125 target=ManichaeanSinAsSubstance target_ccc=[1853,1865] -/
theorem refutes_manichaean_sin_as_substance
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_ManichaeanSinAsSubstance M := by
  rintro (hr | hd)
  · rw [hB.taxonomyLaws.2.1.1] at hr; cases hr
  · rw [hB.proliferationAndSocialLaws.1.2] at hd; cases hd

/--
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
Malice-excusing mutant (`CCC 1860`): claims deliberate malice mitigates culpability.
-/
def Mutant_MaliceMitigatesCulpability (M : CanonicalSinModel) : Prop :=
  M.maliceMitigatesClaimed = true

theorem exists_counterfeit_malice_mitigates_culpability :
    ∃ M_heretic : CanonicalSinModel, Mutant_MaliceMitigatesCulpability M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2126 target=MaliceMitigatesCulpability target_ccc=[1860] -/
theorem refutes_malice_mitigates_culpability
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_MaliceMitigatesCulpability M := by
  intro ht
  dsimp only [Mutant_MaliceMitigatesCulpability] at ht
  rw [(malice_and_feigned_ignorance_do_not_excuse M hB).2.2.2.1] at ht
  cases ht

/--
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
Cooperation mutant (`CCC 1868`): claims every omission is culpable regardless of
duty to disclose or prevent.
-/
def Mutant_OmissionAlwaysCulpable (M : CanonicalSinModel) : Prop :=
  M.omissionAlwaysCulpableClaimed = true

theorem exists_counterfeit_omission_always_culpable :
    ∃ M_heretic : CanonicalSinModel, Mutant_OmissionAlwaysCulpable M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2127 target=OmissionAlwaysCulpable target_ccc=[1868] -/
theorem refutes_omission_always_culpable
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_OmissionAlwaysCulpable M := by
  intro ht
  dsimp only [Mutant_OmissionAlwaysCulpable] at ht
  rw [hB.proliferationAndSocialLaws.2.2.2.2.1] at ht
  cases ht

/--
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Social-sin reduction mutant (`CCC 1869`): denies that social sin is analogous
and personal sin remains primary.
-/
def Mutant_SocialSinReplacesPersonal (M : CanonicalSinModel) : Prop :=
  M.socialSin.socialSinIsAnalogousNotReplacingPersonal = false

theorem exists_counterfeit_social_sin_replaces_personal :
    ∃ M_heretic : CanonicalSinModel, Mutant_SocialSinReplacesPersonal M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2128 target=SocialSinReplacesPersonal target_ccc=[1869] -/
theorem refutes_social_sin_replaces_personal
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_SocialSinReplacesPersonal M := by
  intro hf
  dsimp only [Mutant_SocialSinReplacesPersonal] at hf
  rw [(proliferation_cooperation_and_social_sin M hB).2.2.2.2.2.2] at hf
  cases hf

/--
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
List-truncation mutant (`CCC 1866, 1867`): drops capital sins below `7` or crying
sins below `5`.
-/
def Mutant_TruncatedCapitalOrCryingLists (M : CanonicalSinModel) : Prop :=
  M.capitalSinList.length < 7 ∨ M.cryingSinList.length < 5

theorem exists_counterfeit_truncated_capital_or_crying_lists :
    ∃ M_heretic : CanonicalSinModel, Mutant_TruncatedCapitalOrCryingLists M_heretic :=
  ⟨baseCounterfeitModel, Or.inl (by decide)⟩

/-- @mutant id=MUT-2129 target=TruncatedCapitalOrCryingLists target_ccc=[1866,1867] -/
theorem refutes_truncated_capital_or_crying_lists
    (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ¬ Mutant_TruncatedCapitalOrCryingLists M := by
  have hp := proliferation_cooperation_and_social_sin M hB
  rintro (hc | hcr)
  · rw [hp.2.2.1] at hc; omega
  · rw [hp.2.2.2.1] at hcr; omega

end FormalCCC.Mutants.Pillar3.Sin
