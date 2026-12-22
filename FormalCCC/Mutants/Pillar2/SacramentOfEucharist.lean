import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_09_SacramentOfEucharist`
(`CCC 1322..1419`, reserved IDs `MUT-1820..MUT-1839`).

Every mutant `Mutant_<Name> (M : CanonicalSacramentOfEucharistModel)` obeys the
upfront **counterfeit-satisfiability contract**:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalSacramentOfEucharistModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalSacramentOfEucharistBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalSacramentOfEucharistModel) (hB : CanonicalSacramentOfEucharistBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely excludes the heresy.

Mutants covered (`10` substantive mutants):
- `MUT-1820`: `MerelySymbolicPresence` (`CCC 1376, 1413`)
- `MUT-1821`: `ConsubstantiationPresence` (`CCC 1376, 1413`)
- `MUT-1822`: `DeaconConsecrator` (`CCC 1348, 1411`)
- `MUT-1823`: `LayConsecrator` (`CCC 1348, 1411`)
- `MUT-1824`: `EucharistForgivesMortalSin` (`CCC 1395, 1416`)
- `MUT-1825`: `CollapsedVictimManner` (`CCC 1367`)
- `MUT-1826`: `BaptizedWithoutGraceWorthy` (`CCC 1385, 1415`)
- `MUT-1827`: `FlattenedSubstantialPresenceMode` (`CCC 1374`)
- `MUT-1828`: `EcumenicalOrdersCollapse` (`CCC 1399, 1400`)
- `MUT-1829`: `OneElementSubstanceCollapse` (`CCC 1367, 1376, 1385`)
-/

namespace FormalCCC.Mutants.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Base unconstrained `CanonicalSacramentOfEucharistModel` on `PUnit` carriers. -/
private def baseCounterfeitModel : CanonicalSacramentOfEucharistModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  kernelPresence := Ω₀.eucharisticPresence
  exemplarSacramentCfg := Ω₀.toSacramentalConfig .validEucharistWorthy
  Person := PUnit
  personIsBaptized := fun _ => True
  personHasSanctifyingGrace := fun _ => False
  personConsciousOfMortalSin := fun _ => True
  personAbsolvedInPenance := fun _ => False
  personInFullCommunion := fun _ => True
  personHoldsCatholicFaith := fun _ => True
  personCanReceiveWorthily := fun _ => True
  disposedPersonSample := ()
  undisposedPersonSample := ()
  SubstanceCarrier := PUnit
  priorSubstanceSample := ()
  consecratedSubstanceSample := ()
  AccidentsCarrier := PUnit
  priorAccidentsSample := ()
  consecratedAccidentsSample := ()
  presenceModeClaim := .merelySymbolic
  ministerRoleClaim := .deacon
  Victim := PUnit
  crossVictim := ()
  eucharistVictim := ()
  crossManner := .bloodyOnCross
  altarManner := .bloodyOnCross
  modeIsSubstantialUnique := fun _ => True
  wholeChristInPart := fun _ => True
  fullGraceUnderReceptionForm := fun _ => True
  moreCompleteMealSign := fun _ => True
  latinCommonForm := .breadAlone
  easternUsualForm := .bothKinds
  hasValidApostolicSuccession := fun _ => True
  hasValidEucharist := fun _ => True
  ordinaryIntercommunionAllowed := fun _ => True
  graveNecessityPermitsAdmission := fun _ _ _ _ => false
  recognizedTitles := []
  liturgicalPartsPresent := []
  adorationPractices := []
  fruitsPresent := []
  eschatologicalDimensions := []
  completesInitiationAfterBaptismAndConfirmation := True
  institutedAtLastSupper := True
  perpetuatesSacrificeOfCross := True
  isSourceAndSummitOfChristianLife := True
  otherSacramentsOrderedToIt := True
  signAndCauseOfEcclesialUnity := True
  anticipatesHeavenlyLiturgy := True
  summaryOfCatholicFaith := True
  breadAndWineCentralSigns := True
  christWordsAndSpiritEpiclesis := True
  lovingUntoTheEndWashingFeet := True
  attestedBySynopticsPaulAndJohn := True
  fulfillsOldCovenantPassover := True
  constitutesApostlesNewCovenantPriests := True
  commandToRepeatLiturgically := True
  apostolicBreakingOfBreadContinuity := True
  sundayResurrectionDayGathering := True
  pilgrimAdvanceUntilReturn := True
  attestedSinceJustinMartyr := True
  unifiesWordAndTable := True
  mirrorsEmmausJourney := True
  christPrincipalAgentThroughOrdained := True
  activeLaityAmenParticipation := True
  includesScriptureHomilyAndPrayers := True
  presentsBreadAndWineAtAltar := True
  includesAnaphoraPrefaceThanksgiving := True
  includesEpiclesisOnGiftsAndAssembly := True
  includesAnamnesisAndIntercessions := True
  includesLordsPrayerFractionAndCommunion := True
  ancientAdmissionRequiresFaithBaptismAndLife := True
  boundByLordsCommand := True
  offersCreationGiftsConverted := True
  isThanksgivingAndPraiseToFather := True
  makesPresentUniquePassover := True
  anamnesisMakesPresentNotBareMemory := True
  trulyPropitiatory := True
  appliesRedemptiveFruit := True
  churchParticipatesInHeadOffering := True
  unitesPopeAndLocalBishop := True
  presbyteriumAndDeaconsAssociated := True
  unitesMaryAndSaintsInGlory := True
  offeredForFaithfulDeparted := True
  churchOfferedInWhatSheOffers := True
  efficaciousWordAndSpiritConversion := True
  beginsAtConsecration := True
  persistsWhileSpeciesRemain := True
  breakingDoesNotDivideChrist := True
  sensesDetectChangeOfSubstance := False
  faithAssentsToSubstantialPresence := True
  reliesOnDivineAuthority := True
  christCannotLie := True
  worshipOfLatriaDue := True
  tabernacleForSickAndAdoration := True
  adorationDuringAndOutsideMass := True
  inseparablySacrificeAndBanquet := True
  altarRepresentsSacrificeAndTable := True
  lordInvitesToReceive := True
  requiresStateOfGraceAndExamination := True
  fastAndDemeanorRecommended := True
  frequentCommunionRecommended := True
  sundayAndAnnualPrecept := True
  servesAsViaticumAtDeath := True
  eucharistForgivesExistingMortalSin := True
  existingMortalSinProperToPenance := True
  mustRecognizeChristInPoor := True
  withholdingMercyDishonorsTable := True
  limitedEasternCommunionWithApproval := True
  reformationRetainsMemorialHope := True
  pledgeOfLifeToCome := True
  awaitsKingdomPassoverFulfillment := True
  presenceVeiledUntilParousia := True
  echoesMaranaThaInvocation := True
  medicineOfImmortality := True
  pastoralAnchorCount := 7

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1820..MUT-1829`) -/

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
Merely symbolic Eucharistic presence mutant (`CCC 1376, 1413`).
-/
def Mutant_MerelySymbolicPresence (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.presenceModeClaim = .merelySymbolic

theorem exists_counterfeit_merely_symbolic_presence :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_MerelySymbolicPresence M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1820 target=MerelySymbolicPresence target_ccc=[1376,1413] -/
theorem refutes_merely_symbolic_presence
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_MerelySymbolicPresence M :=
  fun hsym => canonical_body_blocks_symbolic_and_consubstantiation (Or.inl hsym) hB

/--
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
Consubstantiation mutant (`CCC 1376, 1413`).
-/
def Mutant_ConsubstantiationPresence (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.presenceModeClaim = .consubstantiation

theorem exists_counterfeit_consubstantiation_presence :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_ConsubstantiationPresence M_heretic :=
  ⟨{ baseCounterfeitModel with presenceModeClaim := .consubstantiation }, rfl⟩

/-- @mutant id=MUT-1821 target=ConsubstantiationPresence target_ccc=[1376,1413] -/
theorem refutes_consubstantiation_presence
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_ConsubstantiationPresence M :=
  fun hcon => canonical_body_blocks_symbolic_and_consubstantiation (Or.inr hcon) hB

/--
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Deacon consecrator mutant (`CCC 1348, 1411`).
-/
def Mutant_DeaconConsecrator (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.ministerRoleClaim = .deacon

theorem exists_counterfeit_deacon_consecrator :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_DeaconConsecrator M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1822 target=DeaconConsecrator target_ccc=[1348,1411] -/
theorem refutes_deacon_consecrator
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_DeaconConsecrator M :=
  fun hdeac => canonical_body_blocks_non_ordained_consecration (Or.inl hdeac) hB

/--
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
Lay consecrator mutant (`CCC 1348, 1411`).
-/
def Mutant_LayConsecrator (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.ministerRoleClaim = .layOrUnbaptized

theorem exists_counterfeit_lay_consecrator :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_LayConsecrator M_heretic :=
  ⟨{ baseCounterfeitModel with ministerRoleClaim := .layOrUnbaptized }, rfl⟩

/-- @mutant id=MUT-1823 target=LayConsecrator target_ccc=[1348,1411] -/
theorem refutes_lay_consecrator
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_LayConsecrator M :=
  fun hlay => canonical_body_blocks_non_ordained_consecration (Or.inr hlay) hB

/--
@provenance ccc_id=1395 span=0..436 register=R2_SACRAMENTAL
@provenance ccc_id=1416 span=0..328 register=R2_SACRAMENTAL
Mutant claiming the Eucharist directly forgives existing mortal sin without Penance.
-/
def Mutant_EucharistForgivesMortalSin (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.eucharistForgivesExistingMortalSin

theorem exists_counterfeit_eucharist_forgives_mortal_sin :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_EucharistForgivesMortalSin M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1824 target=EucharistForgivesMortalSin target_ccc=[1395,1416] -/
theorem refutes_eucharist_forgives_mortal_sin
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_EucharistForgivesMortalSin M :=
  fun hforgive => canonical_body_blocks_mortal_sin_forgiveness_without_penance hforgive hB

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
Collapsed offering manner mutant: equates Calvary's bloody manner with the
unbloody sacramental manner of the altar.
-/
def Mutant_CollapsedVictimManner (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.crossManner = M.altarManner

theorem exists_counterfeit_collapsed_victim_manner :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_CollapsedVictimManner M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1825 target=CollapsedVictimManner target_ccc=[1367] -/
theorem refutes_collapsed_victim_manner
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_CollapsedVictimManner M :=
  fun hsame => canonical_body_blocks_collapsed_victim_manner hsame hB

/--
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
Mutant permitting an undisposed baptized person lacking sanctifying grace to receive worthily.
-/
def Mutant_BaptizedWithoutGraceWorthy (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.personCanReceiveWorthily M.undisposedPersonSample

theorem exists_counterfeit_baptized_without_grace_worthy :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_BaptizedWithoutGraceWorthy M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1826 target=BaptizedWithoutGraceWorthy target_ccc=[1385,1415] -/
theorem refutes_baptized_without_grace_worthy
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_BaptizedWithoutGraceWorthy M :=
  hB.undisposedSampleBaptizedYetUnworthy.2.2.2.2

/--
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
Flattened presence mode mutant: claims the proclaimed Word shares the unique
substantial presence mode reserved to the Eucharistic species.
-/
def Mutant_FlattenedSubstantialPresenceMode (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.modeIsSubstantialUnique .inWord

theorem exists_counterfeit_flattened_substantial_presence_mode :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_FlattenedSubstantialPresenceMode M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1827 target=FlattenedSubstantialPresenceMode target_ccc=[1374] -/
theorem refutes_flattened_substantial_presence_mode
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_FlattenedSubstantialPresenceMode M := by
  intro hw
  have heq := (hB.substantialUniqueIffEucharist .inWord).mp hw
  cases heq

/--
@provenance ccc_id=1399 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1400 span=0..566 register=R2_SACRAMENTAL
Ecumenical orders-collapse mutant erasing the boundary on valid Eucharistic celebration
for Reformation ecclesial communities.
-/
def Mutant_EcumenicalOrdersCollapse (M : CanonicalSacramentOfEucharistModel) : Prop :=
  M.hasValidEucharist .reformationEcclesialCommunity

theorem exists_counterfeit_ecumenical_orders_collapse :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_EcumenicalOrdersCollapse M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1828 target=EcumenicalOrdersCollapse target_ccc=[1399,1400] -/
theorem refutes_ecumenical_orders_collapse
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_EcumenicalOrdersCollapse M :=
  fun hre => canonical_body_blocks_ecumenical_orders_collapse hre hB

/--
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
One-element collapse mutant collapsing substance, accidents, victim, and person
carriers to a single point.
-/
def Mutant_OneElementSubstanceCollapse (M : CanonicalSacramentOfEucharistModel) : Prop :=
  (∀ s₁ s₂ : M.SubstanceCarrier, s₁ = s₂) ∧
  (∀ a₁ a₂ : M.AccidentsCarrier, a₁ = a₂) ∧
  (∀ v₁ v₂ : M.Victim, v₁ = v₂) ∧
  (∀ p₁ p₂ : M.Person, p₁ = p₂)

theorem exists_counterfeit_one_element_substance_collapse :
    ∃ M_heretic : CanonicalSacramentOfEucharistModel,
      Mutant_OneElementSubstanceCollapse M_heretic :=
  ⟨baseCounterfeitModel,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-1829 target=OneElementSubstanceCollapse target_ccc=[1367,1376,1385] -/
theorem refutes_one_element_substance_collapse
    (M : CanonicalSacramentOfEucharistModel)
    (hB : CanonicalSacramentOfEucharistBody M) :
    ¬ Mutant_OneElementSubstanceCollapse M := by
  rintro ⟨hsub, _, _, _⟩
  exact hB.substanceActuallyChanged
    (hsub M.priorSubstanceSample M.consecratedSubstanceSample)

end FormalCCC.Mutants.Pillar2.SacramentOfEucharist
