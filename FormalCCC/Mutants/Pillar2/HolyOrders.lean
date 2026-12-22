import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.HolyOrders

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_12_HolyOrders`
(`CCC 1533..1600`, reserved IDs `MUT-1880..MUT-1899`).

Every mutant `Mutant_<Name> (M : CanonicalHolyOrdersModel)` satisfies the upfront
**counterfeit-satisfiability contract**:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalHolyOrdersBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalHolyOrdersModel) (hB : CanonicalHolyOrdersBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the heresy.

Mutants covered (`10` substantive mutants):
- `MUT-1880`: `OneElementCollapse` (`CCC 1544, 1545, 1577`)
- `MUT-1881`: `NonBishopOrdinaryMinister` (`CCC 1576, 1600`)
- `MUT-1882`: `DonatistUnworthyInvalidates` (`CCC 1584`)
- `MUT-1883`: `LaicizationErasesCharacter` (`CCC 1583`)
- `MUT-1884`: `CollapseCommonAndMinisterialPriesthood` (`CCC 1547`)
- `MUT-1885`: `RivalSourcePriesthood` (`CCC 1545`)
- `MUT-1886`: `DiaconateIsSacerdotal` (`CCC 1569, 1570`)
- `MUT-1887`: `FemaleValidOrdinand` (`CCC 1577`)
- `MUT-1888`: `PostOrdinationMarriageAllowed` (`CCC 1580`)
- `MUT-1889`: `IndividualClaimRightToOrders` (`CCC 1578`)
-/

namespace FormalCCC.Mutants.Pillar2.HolyOrders

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.HolyOrders

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Base unconstrained `CanonicalHolyOrdersModel` on `PUnit` carriers. -/
private def baseCounterfeitSubject : OrdinationSubject :=
  { isLivingHuman := true
    isBaptized := true
    biologicalSex := .male
    hasSanctifyingGrace := true
    hasIndelibleHolyOrdersCharacter := false
    ordainedDegree := none
    exerciseStatus := .dischargedOrProhibited
    isMarried := false
    freelyAcceptsCelibacy := false
    publicCelibacyIntention := false
    suitabilityRecognized := false
    calledByChurchAuthority := false
    claimsOfficeAsRight := true }

/-- Base unconstrained `CanonicalHolyOrdersModel` on `PUnit` carriers. -/
private def baseCounterfeitModel : CanonicalHolyOrdersModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  hypostaticUnion := Ω₀.hypostaticUnion
  holyOrdersConfig :=
    { baseConfig := Ω₀.toSacramentalConfig .invalidHolyOrdersPriestMinister
      degree := .presbyterate
      layingOnOfHands := true
      consecratoryPrayerSpoken := true
      candidateIsBaptizedMale := true
      imprintsIndelibleCharacter := true
      actsInPersonaChristiCapitis := true }
  Person := PUnit
  personIsLiving := fun _ => True
  personIsBaptized := fun _ => True
  personHasSanctifyingGrace := fun _ => False
  personHasBaptismCharacter := fun _ => True
  personIsConfirmed := fun _ => True
  personIsOrdained := fun _ => True
  personHasOrdersCharacter := fun _ => False
  personIsBishop := fun _ => False
  personIsMarriedInCovenant := fun _ => False
  personSex := fun _ => .male
  personExerciseStatus := fun _ => .dischargedOrProhibited
  personOrdainedDegree := fun _ => none
  personFreelyAcceptsCelibacy := fun _ => false
  personPublicCelibacyIntention := fun _ => false
  personSuitabilityRecognized := fun _ => false
  personCalledByChurchAuthority := fun _ => false
  personClaimsOfficeAsRight := fun _ => true
  layCandidateInGraceSample := ()
  presbyterInGraceSample := ()
  dischargedUnworthyPriestSample := ()
  marriedEasternCandidateSample := ()
  femaleCandidateSample := ()
  personAfterOrdination := fun _ _ => ()
  personAfterGraveSin := fun _ => ()
  activePriestSubject := baseCounterfeitSubject
  dischargedPriestSubject := baseCounterfeitSubject
  SacrificeAct := PUnit
  PriestAgent := PUnit
  christCrossSacrifice := ()
  eucharisticCelebration := ()
  christHighPriest := ()
  ordainedMinister := ()
  isTrueSourcePriest := fun _ => True
  participatesAsMinister := fun _ => True
  initiation :=
    { baptismKind := .baptism
      confirmationKind := .confirmation
      eucharistKind := .eucharist
      groundsCommonHolinessVocation := false
      groundsEvangelizingMission := false
      grantsPilgrimSpiritualGrace := false }
  serviceProfile :=
    { sacrament := .holyOrders
      isOrderedToOthersSalvation := false
      buildsUpPeopleOfGod := false
      personalSalvationViaService := false
      presupposesBaptismAndConfirmation := false
      consecratesForParticularMission := false }
  serviceOrientationHolyOrders :=
    FormalCCC.BlindB.Pillar2.HolyOrders.sacramentOrientation .holyOrders
  apostolicMinistry :=
    FormalCCC.BlindB.Pillar2.HolyOrders.canonicalApostolicMinistry
  ordinationConcept :=
    { targetOrder := .ordoPresbyterorum
      continuesApostolicMission := false
      confersSacredPowerFromChrist := false
      merelyCommunityElection := true
      isSettingApartConsecratio := false
      visibleSignLayingHandsAndPrayer := false }
  designationModeUsed := .communityElection
  oldCovenant :=
    { tribeOfLeviSetApart := false
      actsForPeopleTowardGod := false
      proclaimsWordAndSacrifices := false
      repeatsSacrificesCeaselessly := false
      achievesDefinitiveSanctification := true
      prefiguresEpiscopate := .melchizedek
      prefiguresPresbyterate := .melchizedek
      prefiguresDiaconate := .melchizedek }
  christPriesthood :=
    { sourceMode := .ministerialHierarchical
      prefiguredBy := .aaronAndLevites
      isUniqueMediator := false
      onceForAllRedemptiveSacrifice := false
      perfectsSanctifiedDefinitively := false
      madePresentInEucharist := false
      ministerialParticipationDiminishesUniqueness := true
      truePriestIsChristAlone := false }
  twoPriesthoods :=
    { commonMode := .commonBaptismal
      ministerialMode := .commonBaptismal
      bothShareOnePriesthoodOfChrist := true
      orderedOneToAnother := false
      differEssentially := false
      commonUnfoldsBaptismalGrace := false
      ministerialServesCommon := false
      transmittedByOwnSacrament := false }
  representation :=
    { actsInPersonaChristiCapitis := false
      bishopLivingImageOfFather := false
      preservedFromAllHumanWeakness := true
      spiritGuaranteesSacraments := false
      spiritGuaranteesAllPersonalActs := true
      personalSinCanHarmApostolicFruit := false
      serviceMeasuredByChristHumility := false
      actsInNameOfWholeChurch := false
      isMereCommunityDelegate := true
      representsChurchBecauseRepresentsChrist := false }
  bishopIsTyposTouPatros := false
  triad :=
    { episcopateDegree := .presbyterate
      presbyterateDegree := .presbyterate
      diaconateDegree := .presbyterate
      allThreeConferredByOrdination := false
      irreplaceableForChurchStructure := false }
  episcopate :=
    { degree := .episcopate
      inApostolicSuccession := false
      transmitsGiftOfSpirit := false
      fullnessOfHolyOrders := false
      confersTeachingOffice := false
      confersSanctifyingOffice := false
      confersRulingOffice := false
      inHierarchicalCommunionWithCollege := false
      interventionOfBishopOfRomeForLawfulness := false
      visibleHeadOfParticularChurch := false
      collegialSolicitudeForAllChurches := false
      specialEucharisticPresidency := false }
  presbyterate :=
    { degree := .presbyterate
      coWorkerOfEpiscopalOrder := false
      hasSupremePontificalDegree := true
      presupposesInitiationSacraments := false
      actsInPersonaChristiCapitis := false
      universalMissionScope := false
      supremeExerciseInEucharist := false
      memberOfDiocesanPresbyterium := false
      dependentOnBishopCommunion := false
      promiseOfObedienceAndPeace := false
      presbytersImposeHandsAfterBishop := false }
  diaconate :=
    { degree := .diaconate
      ordainedUntoPriesthood := true
      onlyBishopLaysHands := false
      imprintsIndelibleCharacter := false
      assistsInEucharistAndCommunion := false
      assistsAtMarriagesAndFunerals := false
      proclaimsGospelAndPreaches := false
      dedicatesToCharityMinistries := false
      restoredAsPermanentRankInLatin := false
      alwaysMaintainedInEast := false
      canBeConferredOnMarriedMen := false }
  bishopCollegialStatus :=
    { hasSacramentalConsecration := false
      inHierarchicalCommunionWithHead := false
      hasRomanPontiffIntervention := false
      headsParticularChurch := false
      bearsUniversalSolicitude := false
      eucharistManifestsLocalChurch := false }
  presbyteriumBond :=
    { unitedInSacerdotalDignity := false
      dependsOnOwnBishop := false
      promisedObedience := false
      coWorkersImposeHandsLiturgically := false }
  diaconalScope :=
    { assistsAtEucharist := false
      distributesCommunion := false
      assistsAndBlessesMarriages := false
      proclaimsGospelAndPreaches := false
      presidesFunerals := false
      performsCharityMinistries := false
      underBishopAuthority := false
      isPermanentRank := false }
  setting :=
    { degree := .diaconate
      preferablyOnSunday := false
      inCathedralWithSolemnity := false
      broadFaithfulParticipation := false
      withinEucharisticLiturgy := false }
  tradition := .latinWest
  preparatoryRites := []
  explanatoryRites := []
  bishopImposesHandsOnHead := false
  consecratoryPrayerAsksSpiritGifts := false
  episcopateSampleCfg :=
    { baseConfig := Ω₀.toSacramentalConfig .invalidHolyOrdersPriestMinister
      degree := .episcopate
      layingOnOfHands := true
      consecratoryPrayerSpoken := true
      candidateIsBaptizedMale := true
      imprintsIndelibleCharacter := true
      actsInPersonaChristiCapitis := true }
  presbyterateSampleCfg :=
    { baseConfig := Ω₀.toSacramentalConfig .invalidHolyOrdersPriestMinister
      degree := .presbyterate
      layingOnOfHands := true
      consecratoryPrayerSpoken := true
      candidateIsBaptizedMale := true
      imprintsIndelibleCharacter := true
      actsInPersonaChristiCapitis := true }
  diaconateSampleCfg :=
    { baseConfig := Ω₀.toSacramentalConfig .invalidHolyOrdersPriestMinister
      degree := .diaconate
      layingOnOfHands := true
      consecratoryPrayerSpoken := true
      candidateIsBaptizedMale := true
      imprintsIndelibleCharacter := true
      actsInPersonaChristiCapitis := true }
  invalidNonBishopSampleCfg := Ω₀.holyOrdersConfig
  apostolicMinister :=
    { ministerConfig := Ω₀.holyOrdersConfig.baseConfig.minister
      inApostolicSuccessionLine := false
      christContinuesActingThrough := false }
  latinCelibacyRuleActive := False
  celibacyIndependentOfValidity := False
  additionalRitesDoNotAlterValidity := False
  unworthyEfficacy :=
    { ministerInGrace := false
      christActsUltimately := false
      giftRemainsPure := false
      validityPreserved := false }
  bishopEffects :=
    { degree := .episcopate
      configuresToChristPriestTeacherPastor := false
      episcopalGoverningStrengthGrace := false
      episcopalPreferentialLoveForPoor := false
      presbyteralAltarAndWordGrace := false
      presbyteralSacrificeAndRebirthGrace := false
      diaconalLiturgyGospelCharityGrace := false
      callsMinisterToConversionAndPurity := false }
  presbyterEffects :=
    { degree := .presbyterate
      configuresToChristPriestTeacherPastor := false
      episcopalGoverningStrengthGrace := false
      episcopalPreferentialLoveForPoor := false
      presbyteralAltarAndWordGrace := false
      presbyteralSacrificeAndRebirthGrace := false
      diaconalLiturgyGospelCharityGrace := false
      callsMinisterToConversionAndPurity := false }
  deaconEffects :=
    { degree := .diaconate
      configuresToChristPriestTeacherPastor := false
      episcopalGoverningStrengthGrace := false
      episcopalPreferentialLoveForPoor := false
      presbyteralAltarAndWordGrace := false
      presbyteralSacrificeAndRebirthGrace := false
      diaconalLiturgyGospelCharityGrace := false
      callsMinisterToConversionAndPurity := false }
  holinessCall :=
    { callsToInteriorConversion := false
      callsToConformLifeToChrist := false
      holinessRequiredForValidSacrament := true }
  postOrdinationMarriageBlocked := False
  noIndividualRightClaim := False
  unworthyMinisterValidInKernel := False
  triadIrreplaceableClaim := False

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1880..MUT-1889`) -/

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
One-element collapse mutant: collapses `Person`, `SacrificeAct`, and `PriestAgent`
to single-point carriers.
-/
def Mutant_OneElementCollapse (M : CanonicalHolyOrdersModel) : Prop :=
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧
  (∀ s₁ s₂ : M.SacrificeAct, s₁ = s₂) ∧
  (∀ a₁ a₂ : M.PriestAgent, a₁ = a₂)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-1880 target=OneElementCollapse target_ccc=[1544,1545,1577] -/
theorem refutes_one_element_collapse
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨_, hs, _⟩
  exact hB.distinct_ritual_moment (hs M.christCrossSacrifice M.eucharisticCelebration)

/--
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Non-bishop ordinary minister mutant (`CCC 1576, 1600`): allows a presbyter to act
as the minister of presbyteral ordination instead of a bishop.
-/
def Mutant_NonBishopOrdinaryMinister (M : CanonicalHolyOrdersModel) : Prop :=
  M.presbyterateSampleCfg.baseConfig.minister.role = .priest

theorem exists_counterfeit_non_bishop_ordinary_minister :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_NonBishopOrdinaryMinister M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1881 target=NonBishopOrdinaryMinister target_ccc=[1576,1600] -/
theorem refutes_non_bishop_ordinary_minister
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_NonBishopOrdinaryMinister M := by
  intro hp
  have hb := (adjudicated_bishop_only_validity M hB).2.1
  rw [hp] at hb
  cases hb

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Donatism mutant (`CCC 1584`): asserts that lack of personal sanctifying grace in
the minister invalidates the sacrament of Holy Orders.
-/
def Mutant_DonatistUnworthyInvalidates (M : CanonicalHolyOrdersModel) : Prop :=
  M.unworthyEfficacy.ministerInGrace = false ∧
  M.unworthyEfficacy.validityPreserved = false

theorem exists_counterfeit_donatist_unworthy_invalidates :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_DonatistUnworthyInvalidates M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1882 target=DonatistUnworthyInvalidates target_ccc=[1584] -/
theorem refutes_donatist_unworthy_invalidates
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_DonatistUnworthyInvalidates M := by
  rintro ⟨_, hinv⟩
  have hv := hB.unworthy_efficacy_canonical.2.2.2
  rw [hv] at hinv
  cases hinv

/--
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Character-erasure mutant (`CCC 1583`): claims canonical discharge or laicization
erases the indelible Holy Orders character.
-/
def Mutant_LaicizationErasesCharacter (M : CanonicalHolyOrdersModel) : Prop :=
  M.dischargedPriestSubject.exerciseStatus = .dischargedOrProhibited ∧
  M.dischargedPriestSubject.hasIndelibleHolyOrdersCharacter = false

theorem exists_counterfeit_laicization_erases_character :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_LaicizationErasesCharacter M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1883 target=LaicizationErasesCharacter target_ccc=[1583] -/
theorem refutes_laicization_erases_character
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_LaicizationErasesCharacter M := by
  rintro ⟨_, hfalse⟩
  have htrue := (adjudicated_state_and_sex_decoupled M hB).2.2.2.1
  rw [htrue] at hfalse
  cases hfalse

/--
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Collapsed priesthood mutant (`CCC 1547`): collapses the common baptismal priesthood
and the ministerial hierarchical priesthood into the same mode or denies essential difference.
-/
def Mutant_CollapseCommonAndMinisterialPriesthood (M : CanonicalHolyOrdersModel) : Prop :=
  M.twoPriesthoods.commonMode = M.twoPriesthoods.ministerialMode ∨
  M.twoPriesthoods.differEssentially = false

theorem exists_counterfeit_collapse_common_and_ministerial_priesthood :
    ∃ M_heretic : CanonicalHolyOrdersModel,
      Mutant_CollapseCommonAndMinisterialPriesthood M_heretic :=
  ⟨baseCounterfeitModel, Or.inl rfl⟩

/-- @mutant id=MUT-1884 target=CollapseCommonAndMinisterialPriesthood target_ccc=[1547] -/
theorem refutes_collapse_common_and_ministerial_priesthood
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_CollapseCommonAndMinisterialPriesthood M := by
  have hd := FormalCCC.BlindA.Pillar2.HolyOrders.two_priesthoods_distinct_and_ordered
    hB.twoPriesthoods_canonical
  rintro (heq | hdiff)
  · exact hd.1 heq
  · rw [hd.2.1] at hdiff; cases hdiff

/--
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Rival source priesthood mutant (`CCC 1545`): treats the ordained human minister as
a true source priest competing with Christ.
-/
def Mutant_RivalSourcePriesthood (M : CanonicalHolyOrdersModel) : Prop :=
  M.isTrueSourcePriest M.ordainedMinister

theorem exists_counterfeit_rival_source_priesthood :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_RivalSourcePriesthood M_heretic :=
  ⟨baseCounterfeitModel, trivial⟩

/-- @mutant id=MUT-1885 target=RivalSourcePriesthood target_ccc=[1545] -/
theorem refutes_rival_source_priesthood
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_RivalSourcePriesthood M :=
  (adjudicated_unique_priesthood_non_collapse M hB).2.2.2.1

/--
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
Diaconate-as-priesthood mutant (`CCC 1569..1570`): asserts deacons are ordained unto
the sacerdotal priesthood rather than for ministry of service.
-/
def Mutant_DiaconateIsSacerdotal (M : CanonicalHolyOrdersModel) : Prop :=
  M.diaconate.ordainedUntoPriesthood = true

theorem exists_counterfeit_diaconate_is_sacerdotal :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_DiaconateIsSacerdotal M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1886 target=DiaconateIsSacerdotal target_ccc=[1569,1570] -/
theorem refutes_diaconate_is_sacerdotal
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_DiaconateIsSacerdotal M := by
  intro ht
  dsimp only [Mutant_DiaconateIsSacerdotal] at ht
  have hf := (FormalCCC.BlindA.Pillar2.HolyOrders.three_degrees_hierarchical_distinction
    hB.episcopate_canonical hB.presbyterate_canonical hB.diaconate_canonical).2.2.1
  rw [hf] at ht
  cases ht

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
Female-ordinand mutant (`CCC 1577`): claims the female sample satisfies the
ordinary validity predicate for Holy Orders.
-/
def Mutant_FemaleValidOrdinand (M : CanonicalHolyOrdersModel) : Prop :=
  M.isValidOrdinand M.femaleCandidateSample

theorem exists_counterfeit_female_valid_ordinand :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_FemaleValidOrdinand M_heretic :=
  ⟨baseCounterfeitModel, ⟨trivial, trivial, rfl⟩⟩

/-- @mutant id=MUT-1887 target=FemaleValidOrdinand target_ccc=[1577] -/
theorem refutes_female_valid_ordinand
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_FemaleValidOrdinand M :=
  (adjudicated_state_and_sex_decoupled M hB).2.2.1.2

/--
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Post-ordination marriage mutant (`CCC 1580`): denies the universal rule blocking
marriage after valid reception of Holy Orders.
-/
def Mutant_PostOrdinationMarriageAllowed (M : CanonicalHolyOrdersModel) : Prop :=
  ¬ M.postOrdinationMarriageBlocked

theorem exists_counterfeit_post_ordination_marriage_allowed :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_PostOrdinationMarriageAllowed M_heretic :=
  ⟨baseCounterfeitModel, id⟩

/-- @mutant id=MUT-1888 target=PostOrdinationMarriageAllowed target_ccc=[1580] -/
theorem refutes_post_ordination_marriage_allowed
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_PostOrdinationMarriageAllowed M := by
  intro hn
  exact hn hB.post_ordination_marriage_blocked

/--
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
Claim-right mutant (`CCC 1578`): denies that no individual holds a unilateral right
to demand ordination without ecclesial call.
-/
def Mutant_IndividualClaimRightToOrders (M : CanonicalHolyOrdersModel) : Prop :=
  ¬ M.noIndividualRightClaim

theorem exists_counterfeit_individual_claim_right_to_orders :
    ∃ M_heretic : CanonicalHolyOrdersModel, Mutant_IndividualClaimRightToOrders M_heretic :=
  ⟨baseCounterfeitModel, id⟩

/-- @mutant id=MUT-1889 target=IndividualClaimRightToOrders target_ccc=[1578] -/
theorem refutes_individual_claim_right_to_orders
    (M : CanonicalHolyOrdersModel)
    (hB : CanonicalHolyOrdersBody M) :
    ¬ Mutant_IndividualClaimRightToOrders M := by
  intro hn
  exact hn hB.no_claim_right

end FormalCCC.Mutants.Pillar2.HolyOrders
