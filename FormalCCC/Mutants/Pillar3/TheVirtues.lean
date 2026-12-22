import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar3.TheVirtues

/-!
Adversarial Red-Team Mutant Suite for Pillar 3 Cluster `P3_08_TheVirtues`
(`CCC 1803..1845`, reserved IDs `MUT-2100..MUT-2119`).

Every mutant `Mutant_<Name> (M : CanonicalTheVirtuesModel)` satisfies the upfront
**counterfeit-satisfiability contract**:
1. `exists_counterfeit_<name> : ∃ M_heretic : CanonicalTheVirtuesModel, Mutant_<Name> M_heretic`
   exhibits a concrete inhabiting model *without* `CanonicalTheVirtuesBody`.
2. `refutes_<name> (M : CanonicalTheVirtuesModel) (hB : CanonicalTheVirtuesBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the counter-position.

Mutants covered (`10` substantive mutants):
- `MUT-2100`: `OneElementCollapse` (`CCC 1806, 1813`)
- `MUT-2101`: `PelagianTheologicalAcquisition` (`CCC 1813`)
- `MUT-2102`: `StoicVirtueWithoutCharityAsForm` (`CCC 1826, 1827`)
- `MUT-2103`: `ViceOrTimidityConflatedWithPrudence` (`CCC 1806`)
- `MUT-2104`: `DeadFaithUnitesToChrist` (`CCC 1815`)
- `MUT-2105`: `HopeSelfRelianceOrSelfish` (`CCC 1817, 1818`)
- `MUT-2106`: `ServileOrMercenaryCharityStance` (`CCC 1828`)
- `MUT-2107`: `TruncatedSpiritGiftsOrFruits` (`CCC 1831, 1832`)
- `MUT-2108`: `HumanVirtuesSeveredFromTheological` (`CCC 1812`)
- `MUT-2109`: `PractitionerWithoutGraceHasGrace` (`CCC 1813, 1827`)
-/

namespace FormalCCC.Mutants.Pillar3.TheVirtues

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.TheVirtues

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Counterfeit `MoralAct` populating heretic action slots. -/
private def counterfeitGoodAct : MoralAct :=
  Ω₀.toKernelAct .virtuousPrudenceAct

/-- Counterfeit `VirtueDefinition` with all flags disabled. -/
private def counterfeitVirtueDef : FormalCCC.BlindA.Pillar3.TheVirtues.VirtueDefinition :=
  { habitualAndFirmDispositionToGood := false
    enablesGoodActs := false
    enablesGivingBestOfSelf := false
    engagesSensoryAndSpiritualPowers := false
    pursuesAndChoosesGoodInConcreteActs := false
    goalIsLikenessToGod := false }

/-- Counterfeit `PrudenceSpec` conflating prudence with timidity and duplicity. -/
private def counterfeitPrudence : FormalCCC.BlindA.Pillar3.TheVirtues.PrudenceSpec :=
  { disposesPracticalReason := false
    discernsTrueGoodEveryCircumstance := false
    choosesRightMeans := false
    isRightReasonInAction := false
    confusedWithTimidityOrFear := true
    confusedWithDuplicityOrDissimulation := true
    isCharioteerGuidingOtherVirtues := false
    setsRuleAndMeasure := false
    immediatelyGuidesConscience := false
    appliesMoralPrinciplesWithoutError := false
    overcomesDoubtsGoodVsEvil := false }

/-- Counterfeit `JusticeSpec` with all flags disabled. -/
private def counterfeitJustice : FormalCCC.BlindA.Pillar3.TheVirtues.JusticeSpec :=
  { steadfastAndFirmWill := false
    givesDueToGod := false
    godJusticeIsReligion := false
    givesDueToNeighbor := false
    respectsRightsOfEach := false
    promotesEquityAndCommonGood := false
    habitualRightThinkingAndUprightness := false
    impartialToPoorAndGreat := false }

/-- Counterfeit `FortitudeSpec` with all flags disabled. -/
private def counterfeitFortitude : FormalCCC.BlindA.Pillar3.TheVirtues.FortitudeSpec :=
  { firmnessInDifficulties := false
    constancyInPursuitOfGood := false
    resistsTemptationsAndObstacles := false
    conquersFearEvenDeath := false
    facesTrialsAndPersecutions := false
    disposesToSacrificeLifeForJustCause := false }

/-- Counterfeit `TemperanceSpec` with all flags disabled. -/
private def counterfeitTemperance : FormalCCC.BlindA.Pillar3.TheVirtues.TemperanceSpec :=
  { moderatesAttractionOfPleasures := false
    balancesUseOfCreatedGoods := false
    willsMasteryOverInstincts := false
    keepsDesiresWithinHonorableLimits := false
    directsSensitiveAppetitesToGood := false
    ntSobrietyAndModeration := false
    augustinianLoveWholeUncorrupted := false
    augustinianFortitudeUndisturbed := false
    augustinianJusticeObeysGodAlone := false
    augustinianPrudenceDiscernsDeceit := false }

/-- Counterfeit `PaulineCharityAttributes` with all flags disabled. -/
private def counterfeitPauline : FormalCCC.BlindA.Pillar3.TheVirtues.PaulineCharityAttributes :=
  { lovesEnemies := false
    neighborsFarthestAway := false
    lovesChildrenAndPoorAsChrist := false
    patientAndKind := false
    notJealousOrBoastful := false
    notArrogantOrRude := false
    notSelfSeeking := false
    notIrritableOrResentful := false
    rejoicesInRightNotWrong := false
    bearsBelievesHopesEnduresAll := false }

/-- Counterfeit `CharityFruitsProfile` with all flags disabled. -/
private def counterfeitCharityFruits : FormalCCC.BlindA.Pillar3.TheVirtues.CharityFruitsProfile :=
  { bringsJoy := false
    bringsPeace := false
    bringsMercy := false
    demandsBeneficence := false
    demandsFraternalCorrection := false
    isBenevolence := false
    fostersReciprocity := false
    remainsDisinterestedAndGenerous := false
    isFriendshipAndCommunion := false
    isGoalAndRestOfWorks := false }

/-- Base unconstrained `CanonicalTheVirtuesModel` violating doctrinal clauses without `Body`. -/
private def baseCounterfeitModel : CanonicalTheVirtuesModel where
  virtueHabit := Ω₀.virtueHabit
  life := Ω₀.life
  Person := PUnit
  personHasSanctifyingGrace := fun _ => True
  Act := PUnit
  toKernelAct := fun _ => counterfeitGoodAct
  practitionerInGrace := ()
  practitionerWithoutGrace := ()
  prudentAct := ()
  evilAct := ()
  definition := counterfeitVirtueDef
  stableDispositionsIntellectWill := false
  governsActions := false
  ordersPassions := false
  guidesConductByReasonAndFaith := false
  yieldsEaseSelfMasteryJoy := false
  humanFreedom := Ω₀.freedom
  humanVirtueOrigin := .infusedByGod
  fruitAndSeedOfGoodActs := false
  disposesPowersForDivineLove := false
  cardinalsGroupAllOthers := false
  cardinalSet := []
  formedByEducation := false
  formedByDeliberateActs := false
  formedByRenewedPerseverance := false
  purifiedAndElevatedByGrace := false
  forgesCharacterAndFacility := false
  virtuousPersonHappyToPractice := false
  prudence := counterfeitPrudence
  prudenceMode := .timidityOrFear
  prudenceConscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  justice := counterfeitJustice
  fortitude := counterfeitFortitude
  temperance := counterfeitTemperance
  humanVirtuesRootedInTheological := false
  adaptsFacultiesForDivineNature := false
  relatesDirectlyToTrinity := false
  triuneGodIsOriginMotiveObject := false
  foundationOfChristianMoralActivity := false
  informsAndAnimatesAllMoralVirtues := false
  theologicalVirtueOrigin := .acquiredByHumanEffort
  infusedOriginClaimedByHumanEffort := true
  enablesActingAsGodsChildren := false
  enablesMeritingEternalLife := false
  pledgeOfHolySpiritPresence := false
  theologicalSet := []
  cooperation := Ω₀.cooperation
  believesInGod := false
  believesAllGodRevealed := false
  believesWhatChurchProposes := false
  motiveIsGodAsTruthItself := false
  freeTotalCommitmentToGod := false
  seeksToKnowAndDoGodsWill := false
  faithCondition := .unformedWithoutHopeOrLove
  sinnedAgainstFaith := true
  livingFaithWorksThroughCharity := false
  deadFaithLacksHopeAndLove := true
  deadFaithFullyUnitesToChrist := true
  deadFaithMakesLivingMember := true
  mustKeepAndLiveOnFaith := false
  mustProfessWitnessAndSpread := false
  preparedToConfessInPersecution := false
  serviceAndWitnessNecessaryForSalvation := false
  hopeTarget := .selfCenteredAttachment
  desiresKingdomAndEternalLife := false
  trustsInChristsPromises := false
  reliesOnHolySpiritGrace := false
  reliesOnOwnStrengthAlone := true
  justifiedByGraceAsHeirsInHope := false
  respondsToInnateHappinessDesire := false
  purifiesAndOrdersHumanHopes := false
  keepsFromDiscouragement := false
  sustainsDuringAbandonment := false
  opensHeartToEternalBeatitude := false
  preservesFromSelfishness := false
  leadsToHappinessFromCharity := false
  hopesForGloryPromisedToObedientLovers := false
  hopesWithGraceToPersevereToEnd := false
  eternalRewardForGraceAssistedWorks := false
  churchPraysForAllToBeSaved := false
  longsForUnionWithChristBridegroom := false
  lovesGodAboveAllForOwnSake := false
  lovesNeighborAsSelfForGodsSake := false
  isNewCommandmentOfJesus := false
  manifestsFathersLoveToTheEnd := false
  disciplesImitateReceivedLove := false
  isFruitOfSpiritAndFullnessOfLaw := false
  keepsCommandmentsAbidesInLove := false
  paulineCharity := counterfeitPauline
  withoutCharityPrivilegeOrVirtueGainsNothing := false
  spiritualGainWithoutCharityValue := 1
  superiorToAllVirtues := false
  firstAndGreatestTheologicalVirtue := false
  isFormOfAllVirtues := false
  bindsInPerfectHarmony := false
  articulatesAndOrdersOtherVirtues := false
  sourceAndGoalOfChristianPractice := false
  purifiesAndElevatesHumanLove := false
  motiveStance := .servileFearSlave
  givesFilialSpiritualFreedom := false
  charityFruits := counterfeitCharityFruits
  sustainsChristianMoralLife := false
  permanentDispositionsForDocility := false
  giftsList := [.wisdom]
  belongInFullnessToChrist := false
  completeAndPerfectVirtues := false
  docileToDivineInspirations := false
  signOfFilialAdoptionAndCoheirship := false
  fruitsAreFirstFruitsOfGlory := false
  fruitsList := [.fruitCharity]
  humanVirtuesGroupedAroundCardinalsFlag := false
  sensoryPleasureScopeFlag := false
  moralVirtuesInStruggleFlag := false
  trinitarianThreeActsFlag := false
  hopeMeritGracesFlag := false
  charityCol314LinkFlag := false
  christianRecipientsFlag := false
  anchor1811 := adjPastoralAnchor_1811
  anchor1819 := adjPrayerAnchor_1819
  anchor1820 := adjPrayerAnchor_1820

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-2100..2109`) -/

/--
@provenance ccc_id=1806 span=0..830 register=R3_DEONTIC
@provenance ccc_id=1813 span=0..472 register=R3_DEONTIC
One-element collapse mutant: collapses `Person` and `Act` to single points.
-/
def Mutant_OneElementCollapse (M : CanonicalTheVirtuesModel) : Prop :=
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧ (∀ a₁ a₂ : M.Act, a₁ = a₂)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalTheVirtuesModel, Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-2100 target=OneElementCollapse target_ccc=[1806,1813] -/
theorem refutes_one_element_collapse
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hp, _⟩
  exact hB.kernelAndOmegaLaws.2.2.2.1 (hp M.practitionerInGrace M.practitionerWithoutGrace)

/--
@provenance ccc_id=1813 span=0..472 register=R3_DEONTIC
Pelagian mutant (`CCC 1813`): claims theological virtues are acquired by human
effort rather than infused by God.
-/
def Mutant_PelagianTheologicalAcquisition (M : CanonicalTheVirtuesModel) : Prop :=
  M.theologicalVirtueOrigin = .acquiredByHumanEffort ∨
  M.infusedOriginClaimedByHumanEffort = true

theorem exists_counterfeit_pelagian_theological_acquisition :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_PelagianTheologicalAcquisition M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2101 target=PelagianTheologicalAcquisition target_ccc=[1813] -/
theorem refutes_pelagian_theological_acquisition
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_PelagianTheologicalAcquisition M := by
  rintro (horig | hclaim)
  · rw [hB.theologicalFoundationLaws.2.2.2.2.2.2.1] at horig; cases horig
  · have hnp := (virtue_orders_distinct_and_non_pelagian M hB).2.2.2.2
    rw [hnp] at hclaim; cases hclaim

/--
@provenance ccc_id=1826 span=0..323 register=R3_DEONTIC
@provenance ccc_id=1827 span=0..378 register=R3_DEONTIC
Stoic-virtue mutant (`CCC 1826, 1827`): denies charity is the form of all virtues
or claims positive spiritual gain without charity.
-/
def Mutant_StoicVirtueWithoutCharityAsForm (M : CanonicalTheVirtuesModel) : Prop :=
  M.isFormOfAllVirtues = false ∨ M.spiritualGainWithoutCharityValue > 0

theorem exists_counterfeit_stoic_virtue_without_charity_as_form :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_StoicVirtueWithoutCharityAsForm M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2102 target=StoicVirtueWithoutCharityAsForm target_ccc=[1826,1827] -/
theorem refutes_stoic_virtue_without_charity_as_form
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_StoicVirtueWithoutCharityAsForm M := by
  have hc := charity_supremacy_filial_and_zero_gain M hB
  rintro (hform | hgain)
  · rw [hc.2.1] at hform; cases hform
  · rw [hc.2.2.1] at hgain; omega

/--
@provenance ccc_id=1806 span=0..830 register=R3_DEONTIC
Prudence-counterfeit mutant (`CCC 1806`): conflates prudence with timidity or
duplicity instead of right reason in action.
-/
def Mutant_ViceOrTimidityConflatedWithPrudence (M : CanonicalTheVirtuesModel) : Prop :=
  M.prudenceMode = .timidityOrFear ∨ M.prudenceMode = .duplicityOrDissimulation

theorem exists_counterfeit_vice_or_timidity_conflated_with_prudence :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_ViceOrTimidityConflatedWithPrudence M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2103 target=ViceOrTimidityConflatedWithPrudence target_ccc=[1806] -/
theorem refutes_vice_or_timidity_conflated_with_prudence
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_ViceOrTimidityConflatedWithPrudence M := by
  have hp := prudence_blocks_counterfeits M hB
  rintro (ht | hd)
  · exact hp.1 ht
  · exact hp.2.1 hd

/--
@provenance ccc_id=1815 span=0..240 register=R3_DEONTIC
Dead-faith mutant (`CCC 1815`): decouples faith from hope and charity, asserting
unformed dead faith fully unites to Christ or makes a living member.
-/
def Mutant_DeadFaithUnitesToChrist (M : CanonicalTheVirtuesModel) : Prop :=
  M.deadFaithFullyUnitesToChrist = true ∨ M.deadFaithMakesLivingMember = true

theorem exists_counterfeit_dead_faith_unites_to_christ :
    ∃ M_heretic : CanonicalTheVirtuesModel, Mutant_DeadFaithUnitesToChrist M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2104 target=DeadFaithUnitesToChrist target_ccc=[1815] -/
theorem refutes_dead_faith_unites_to_christ
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_DeadFaithUnitesToChrist M := by
  have hf := faith_blocks_dead_union_and_requires_witness M hB
  rintro (hu | hm)
  · rw [hf.2.2.1] at hu; cases hu
  · rw [hf.2.2.2.1] at hm; cases hm

/--
@provenance ccc_id=1817 span=0..497 register=R3_DEONTIC
@provenance ccc_id=1818 span=0..462 register=R1_ONTOLOGY
Self-reliant hope mutant (`CCC 1817, 1818`): claims hope relies on one's own
strength alone or terminates in self-centered attachment.
-/
def Mutant_HopeSelfRelianceOrSelfish (M : CanonicalTheVirtuesModel) : Prop :=
  M.reliesOnOwnStrengthAlone = true ∨ M.hopeTarget = .selfCenteredAttachment

theorem exists_counterfeit_hope_self_reliance_or_selfish :
    ∃ M_heretic : CanonicalTheVirtuesModel, Mutant_HopeSelfRelianceOrSelfish M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2105 target=HopeSelfRelianceOrSelfish target_ccc=[1817,1818] -/
theorem refutes_hope_self_reliance_or_selfish
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_HopeSelfRelianceOrSelfish M := by
  have hh := hope_blocks_self_reliance_and_selfishness M hB
  rintro (hs | ht)
  · rw [hh.2.2.1] at hs; cases hs
  · exact hh.1 ht

/--
@provenance ccc_id=1828 span=0..563 register=R3_DEONTIC
Motivation mutant (`CCC 1828`): replaces filial charity with servile fear or
mercenary wage-seeking.
-/
def Mutant_ServileOrMercenaryCharityStance (M : CanonicalTheVirtuesModel) : Prop :=
  M.motiveStance = .servileFearSlave ∨ M.motiveStance = .mercenaryWageSeeker

theorem exists_counterfeit_servile_or_mercenary_charity_stance :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_ServileOrMercenaryCharityStance M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2106 target=ServileOrMercenaryCharityStance target_ccc=[1828] -/
theorem refutes_servile_or_mercenary_charity_stance
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_ServileOrMercenaryCharityStance M := by
  have hc := charity_supremacy_filial_and_zero_gain M hB
  rintro (hs | hm)
  · exact hc.2.2.2.2.1 hs
  · exact hc.2.2.2.2.2 hm

/--
@provenance ccc_id=1831 span=0..487 register=R1_ONTOLOGY
@provenance ccc_id=1832 span=0..285 register=R1_ONTOLOGY
Pneumatology truncation mutant (`CCC 1831, 1832`): drops gifts below `7` or
fruits below `12`.
-/
def Mutant_TruncatedSpiritGiftsOrFruits (M : CanonicalTheVirtuesModel) : Prop :=
  M.giftsList.length < 7 ∨ M.fruitsList.length < 12

theorem exists_counterfeit_truncated_spirit_gifts_or_fruits :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_TruncatedSpiritGiftsOrFruits M_heretic :=
  ⟨baseCounterfeitModel, Or.inl (by decide)⟩

/-- @mutant id=MUT-2107 target=TruncatedSpiritGiftsOrFruits target_ccc=[1831,1832] -/
theorem refutes_truncated_spirit_gifts_or_fruits
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_TruncatedSpiritGiftsOrFruits M := by
  rintro (hg | hf)
  · rw [hB.giftsAndFruitsLaws.2.2.1] at hg
    have hl : FormalCCC.BlindA.Pillar3.TheVirtues.allSpiritGifts.length = 7 := rfl
    omega
  · rw [hB.giftsAndFruitsLaws.2.2.2.2.2.2.2.2] at hf
    have hl : FormalCCC.BlindA.Pillar3.TheVirtues.allSpiritFruits.length = 12 := rfl
    omega

/--
@provenance ccc_id=1812 span=0..320 register=R1_ONTOLOGY
Autonomous-virtue mutant (`CCC 1812`): severs human virtues from theological
rooting or denies the Trinity as their origin, motive, and object.
-/
def Mutant_HumanVirtuesSeveredFromTheological (M : CanonicalTheVirtuesModel) : Prop :=
  M.humanVirtuesRootedInTheological = false ∨ M.triuneGodIsOriginMotiveObject = false

theorem exists_counterfeit_human_virtues_severed_from_theological :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_HumanVirtuesSeveredFromTheological M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-2108 target=HumanVirtuesSeveredFromTheological target_ccc=[1812] -/
theorem refutes_human_virtues_severed_from_theological
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_HumanVirtuesSeveredFromTheological M := by
  rintro (hr | ht)
  · rw [hB.theologicalFoundationLaws.1] at hr; cases hr
  · rw [hB.theologicalFoundationLaws.2.2.2.1] at ht; cases ht

/--
@provenance ccc_id=1813 span=0..472 register=R3_DEONTIC
@provenance ccc_id=1827 span=0..378 register=R3_DEONTIC
Grace-conflation mutant (`CCC 1813, 1827`): falsely assigns sanctifying grace
to the practitioner without grace.
-/
def Mutant_PractitionerWithoutGraceHasGrace (M : CanonicalTheVirtuesModel) : Prop :=
  M.personHasSanctifyingGrace M.practitionerWithoutGrace

theorem exists_counterfeit_practitioner_without_grace_has_grace :
    ∃ M_heretic : CanonicalTheVirtuesModel,
      Mutant_PractitionerWithoutGraceHasGrace M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-2109 target=PractitionerWithoutGraceHasGrace target_ccc=[1813,1827] -/
theorem refutes_practitioner_without_grace_has_grace
    (M : CanonicalTheVirtuesModel)
    (hB : CanonicalTheVirtuesBody M) :
    ¬ Mutant_PractitionerWithoutGraceHasGrace M :=
  hB.kernelAndOmegaLaws.2.2.2.2.2.1

end FormalCCC.Mutants.Pillar3.TheVirtues
