import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.HolyOrders
import FormalCCC.Adjudicated.Pillar2.HolyOrders

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B43` bridge instantiation,
unbridged non-redundancy countermodel, and `= rfl` projection theorems for Cluster
`P2_12_HolyOrders` (`CCC 1533..1600`, Tier 1).

Verifies:
1. All 4 structures declared in `FormalCCC.Adjudicated.Pillar2.HolyOrders`
   (`CanonicalHolyOrdersModel`, `CanonicalHolyOrdersBody`,
   `HolyOrdersInBriefPredicates`, `HolyOrdersBridges`) are instantiated over the
   shared concrete universe `Ω₀` (`T2-F12-05`).
2. Shared singletons (`trinity`, `ecclesial`, `hypostaticUnion`, `holyOrdersConfig`),
   `Person`, `personIsLiving`, `personIsBaptized`, `personHasSanctifyingGrace`,
   `personHasBaptismCharacter`, `personIsConfirmed`, `personIsOrdained`,
   `personHasOrdersCharacter`, `personIsBishop`, `personIsMarriedInCovenant`, and
   `presbyterateSampleCfg` project directly from `Ω₀` by `= rfl`, witnessed in
   top-level theorem `holyOrders_projects_omega0_rfl`.
3. `personHasSanctifyingGrace` reads `(Ω₀.personLedger p).hasSanctifyingGrace = true`
   (never `isBaptized`), and `.parishPriest` tracks the full identity-preserving
   lifecycle from `.confirmedInGrace` through `.ordainedMinisterInGrace` to
   `.unworthyOrdainedMinister`.
4. Three strict non-triviality witness theorems (`WIT-1880..WIT-1882`) prove
   multi-element separation across Christ's unique sacrifice and priesthood, the
   three degrees, the `Ω₀.Person` ordination/grave-sin lifecycle, biological sex,
   celibacy discipline, and valid vs. non-bishop ordination configs.
-/

namespace FormalCCC.Models.Pillar2.HolyOrders

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.HolyOrders
open FormalCCC.Adjudicated.Pillar2.HolyOrders

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers (`|D| > 1`) -/

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Two-element carrier separating Christ's once-for-all sacrifice on Calvary from
its sacramental re-presentation in the Eucharistic celebration.
-/
inductive HolyOrdersSacrificeMoment where
  | calvaryOnceForAll
  | eucharisticMemorial
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Two-element carrier separating Christ the sole true High Priest from the human
minister participating without rivalry.
-/
inductive HolyOrdersPriestAgent where
  | christSourcePriest
  | ordainedHumanMinister
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person Samples & Helpers -/

/-- Well-formed `.parishPriest` candidate before ordination (`confirmedInGrace`). -/
def layCandidateInGraceSample : Ω₀.Person :=
  ⟨.parishPriest, .confirmedInGrace⟩

/-- Well-formed `.parishPriest` after valid presbyteral ordination. -/
def presbyterInGraceSample : Ω₀.Person :=
  Ω₀.stepSacrament layCandidateInGraceSample .validHolyOrdersPresbyterate

/-- Well-formed `.parishPriest` after grave personal sin: grace cleared, character intact. -/
def dischargedUnworthyPriestSample : Ω₀.Person :=
  Ω₀.stepAct presbyterInGraceSample .calumnyAct

/-- Well-formed married baptized male sample representing Eastern married candidates. -/
def marriedEasternCandidateSample : Ω₀.Person :=
  ⟨.adultConvert, .marriedCovenantInGrace⟩

/-- Well-formed baptized female sample confirming recipient-sex separation. -/
def femaleCandidateSample : Ω₀.Person :=
  ⟨.separatedChristian, .baptizedInGrace⟩

/-- Maps `HolyOrdersDegree` to `Ω₀.stepSacrament` preserving `CanonicalPersonId`. -/
def holyOrdersStepOrdination (p : Ω₀.Person) : HolyOrdersDegree → Ω₀.Person
  | .episcopate => Ω₀.stepSacrament p .validHolyOrdersEpiscopate
  | .presbyterate => Ω₀.stepSacrament p .validHolyOrdersPresbyterate
  | .diaconate => Ω₀.stepSacrament p .validHolyOrdersDiaconate

/-- Helper deriving `HolyOrdersConfig` from `Ω₀.toSacramentalConfig` for each degree. -/
def sampleHolyOrdersCfg (d : HolyOrdersDegree) (ev : CanonicalSacramentEvent) :
    HolyOrdersConfig :=
  { baseConfig := Ω₀.toSacramentalConfig ev
    degree := d
    layingOnOfHands := true
    consecratoryPrayerSpoken := true
    candidateIsBaptizedMale := true
    imprintsIndelibleCharacter := true
    actsInPersonaChristiCapitis := true }

/-- Active priest `OrdinationSubject` carrying character and sanctifying grace. -/
def canonicalActivePriestSubject : OrdinationSubject :=
  { isLivingHuman := true
    isBaptized := true
    biologicalSex := .male
    hasSanctifyingGrace := true
    hasIndelibleHolyOrdersCharacter := true
    ordainedDegree := some .presbyterate
    exerciseStatus := .activeMinistry
    isMarried := false
    freelyAcceptsCelibacy := true
    publicCelibacyIntention := true
    suitabilityRecognized := true
    calledByChurchAuthority := true
    claimsOfficeAsRight := false }

/-- Discharged priest `OrdinationSubject` preserving both character and grace. -/
def canonicalDischargedPriestSubject : OrdinationSubject :=
  FormalCCC.BlindA.Pillar2.HolyOrders.dischargeFromExercise canonicalActivePriestSubject

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B43`, & Bridge Instances -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Concrete `CanonicalHolyOrdersModel` projecting all shared singletons, `Person`,
ledger predicates (with `personHasSanctifyingGrace` reading `hasSanctifyingGrace`,
never `isBaptized`), and `presbyterateSampleCfg` directly from `Ω₀`.
-/
def canonicalHolyOrdersModel : CanonicalHolyOrdersModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  hypostaticUnion := Ω₀.hypostaticUnion
  holyOrdersConfig := Ω₀.holyOrdersConfig
  Person := Ω₀.Person
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving = true
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personHasBaptismCharacter := fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  personIsConfirmed := fun p => (Ω₀.personLedger p).isConfirmed = true
  personIsOrdained := fun p => (Ω₀.personLedger p).isOrdained = true
  personHasOrdersCharacter := fun p => (Ω₀.personLedger p).hasIndelibleHolyOrdersCharacter = true
  personIsBishop := fun p => (Ω₀.personLedger p).isBishop = true
  personIsMarriedInCovenant := fun p => (Ω₀.personLedger p).isMarriedInCovenant = true
  personSex := fun p =>
    match p.id with
    | .separatedChristian => .female
    | _ => .male
  personExerciseStatus := fun p =>
    match p.stage with
    | .ordainedDeaconInGrace | .ordainedMinisterInGrace | .ordainedBishopInGrace => .activeMinistry
    | .unworthyOrdainedMinister => .dischargedOrProhibited
    | _ => .notYetOrdained
  personOrdainedDegree := fun p =>
    match p.stage with
    | .ordainedDeaconInGrace => some .diaconate
    | .ordainedMinisterInGrace | .unworthyOrdainedMinister => some .presbyterate
    | .ordainedBishopInGrace => some .episcopate
    | _ => none
  personFreelyAcceptsCelibacy := fun _ => true
  personPublicCelibacyIntention := fun _ => true
  personSuitabilityRecognized := fun _ => true
  personCalledByChurchAuthority := fun _ => true
  personClaimsOfficeAsRight := fun _ => false
  layCandidateInGraceSample := layCandidateInGraceSample
  presbyterInGraceSample := presbyterInGraceSample
  dischargedUnworthyPriestSample := dischargedUnworthyPriestSample
  marriedEasternCandidateSample := marriedEasternCandidateSample
  femaleCandidateSample := femaleCandidateSample
  personAfterOrdination := holyOrdersStepOrdination
  personAfterGraveSin := fun p => Ω₀.stepAct p .calumnyAct
  activePriestSubject := canonicalActivePriestSubject
  dischargedPriestSubject := canonicalDischargedPriestSubject
  SacrificeAct := HolyOrdersSacrificeMoment
  PriestAgent := HolyOrdersPriestAgent
  christCrossSacrifice := .calvaryOnceForAll
  eucharisticCelebration := .eucharisticMemorial
  christHighPriest := .christSourcePriest
  ordainedMinister := .ordainedHumanMinister
  isTrueSourcePriest := fun a => a = .christSourcePriest
  participatesAsMinister := fun a => a = .ordainedHumanMinister
  initiation :=
    { baptismKind := .baptism
      confirmationKind := .confirmation
      eucharistKind := .eucharist
      groundsCommonHolinessVocation := true
      groundsEvangelizingMission := true
      grantsPilgrimSpiritualGrace := true }
  serviceProfile :=
    { sacrament := .holyOrders
      isOrderedToOthersSalvation := true
      buildsUpPeopleOfGod := true
      personalSalvationViaService := true
      presupposesBaptismAndConfirmation := true
      consecratesForParticularMission := true }
  serviceOrientationHolyOrders :=
    FormalCCC.BlindB.Pillar2.HolyOrders.sacramentOrientation .holyOrders
  apostolicMinistry :=
    FormalCCC.BlindB.Pillar2.HolyOrders.canonicalApostolicMinistry
  ordinationConcept :=
    { targetOrder := .ordoPresbyterorum
      continuesApostolicMission := true
      confersSacredPowerFromChrist := true
      merelyCommunityElection := false
      isSettingApartConsecratio := true
      visibleSignLayingHandsAndPrayer := true }
  designationModeUsed := .sacramentalOrdination
  oldCovenant :=
    { tribeOfLeviSetApart := true
      actsForPeopleTowardGod := true
      proclaimsWordAndSacrifices := true
      repeatsSacrificesCeaselessly := true
      achievesDefinitiveSanctification := false
      prefiguresEpiscopate := .aaronAndLevites
      prefiguresPresbyterate := .seventyElders
      prefiguresDiaconate := .aaronAndLevites }
  christPriesthood :=
    { sourceMode := .christUniqueSource
      prefiguredBy := .melchizedek
      isUniqueMediator := true
      onceForAllRedemptiveSacrifice := true
      perfectsSanctifiedDefinitively := true
      madePresentInEucharist := true
      ministerialParticipationDiminishesUniqueness := false
      truePriestIsChristAlone := true }
  twoPriesthoods :=
    { commonMode := .commonBaptismal
      ministerialMode := .ministerialHierarchical
      bothShareOnePriesthoodOfChrist := true
      orderedOneToAnother := true
      differEssentially := true
      commonUnfoldsBaptismalGrace := true
      ministerialServesCommon := true
      transmittedByOwnSacrament := true }
  representation :=
    { actsInPersonaChristiCapitis := true
      bishopLivingImageOfFather := true
      preservedFromAllHumanWeakness := false
      spiritGuaranteesSacraments := true
      spiritGuaranteesAllPersonalActs := false
      personalSinCanHarmApostolicFruit := true
      serviceMeasuredByChristHumility := true
      actsInNameOfWholeChurch := true
      isMereCommunityDelegate := false
      representsChurchBecauseRepresentsChrist := true }
  bishopIsTyposTouPatros := true
  triad :=
    { episcopateDegree := .episcopate
      presbyterateDegree := .presbyterate
      diaconateDegree := .diaconate
      allThreeConferredByOrdination := true
      irreplaceableForChurchStructure := true }
  episcopate :=
    { degree := .episcopate
      inApostolicSuccession := true
      transmitsGiftOfSpirit := true
      fullnessOfHolyOrders := true
      confersTeachingOffice := true
      confersSanctifyingOffice := true
      confersRulingOffice := true
      inHierarchicalCommunionWithCollege := true
      interventionOfBishopOfRomeForLawfulness := true
      visibleHeadOfParticularChurch := true
      collegialSolicitudeForAllChurches := true
      specialEucharisticPresidency := true }
  presbyterate :=
    { degree := .presbyterate
      coWorkerOfEpiscopalOrder := true
      hasSupremePontificalDegree := false
      presupposesInitiationSacraments := true
      actsInPersonaChristiCapitis := true
      universalMissionScope := true
      supremeExerciseInEucharist := true
      memberOfDiocesanPresbyterium := true
      dependentOnBishopCommunion := true
      promiseOfObedienceAndPeace := true
      presbytersImposeHandsAfterBishop := true }
  diaconate :=
    { degree := .diaconate
      ordainedUntoPriesthood := false
      onlyBishopLaysHands := true
      imprintsIndelibleCharacter := true
      assistsInEucharistAndCommunion := true
      assistsAtMarriagesAndFunerals := true
      proclaimsGospelAndPreaches := true
      dedicatesToCharityMinistries := true
      restoredAsPermanentRankInLatin := true
      alwaysMaintainedInEast := true
      canBeConferredOnMarriedMen := true }
  bishopCollegialStatus :=
    { hasSacramentalConsecration := true
      inHierarchicalCommunionWithHead := true
      hasRomanPontiffIntervention := true
      headsParticularChurch := true
      bearsUniversalSolicitude := true
      eucharistManifestsLocalChurch := true }
  presbyteriumBond :=
    { unitedInSacerdotalDignity := true
      dependsOnOwnBishop := true
      promisedObedience := true
      coWorkersImposeHandsLiturgically := true }
  diaconalScope :=
    { assistsAtEucharist := true
      distributesCommunion := true
      assistsAndBlessesMarriages := true
      proclaimsGospelAndPreaches := true
      presidesFunerals := true
      performsCharityMinistries := true
      underBishopAuthority := true
      isPermanentRank := true }
  setting :=
    { degree := .presbyterate
      preferablyOnSunday := true
      inCathedralWithSolemnity := true
      broadFaithfulParticipation := true
      withinEucharisticLiturgy := true }
  tradition := .latinWest
  preparatoryRites := [.presentationAndElection, .bishopInstruction, .candidateExamination, .litanyOfSaints]
  explanatoryRites := [.chrismAnointing, .patenAndChalice]
  bishopImposesHandsOnHead := true
  consecratoryPrayerAsksSpiritGifts := true
  episcopateSampleCfg := sampleHolyOrdersCfg .episcopate .validHolyOrdersEpiscopate
  presbyterateSampleCfg := Ω₀.holyOrdersConfig
  diaconateSampleCfg := sampleHolyOrdersCfg .diaconate .validHolyOrdersDiaconate
  invalidNonBishopSampleCfg := sampleHolyOrdersCfg .presbyterate .invalidHolyOrdersPriestMinister
  apostolicMinister :=
    { ministerConfig := Ω₀.holyOrdersConfig.baseConfig.minister
      inApostolicSuccessionLine := true
      christContinuesActingThrough := true }
  latinCelibacyRuleActive :=
    FormalCCC.BlindA.Pillar2.HolyOrders.satisfiesCelibacyDiscipline
      .latinWest .presbyterate canonicalActivePriestSubject false = true
  celibacyIndependentOfValidity :=
    ∀ g : Bool,
      ({ Ω₀.holyOrdersConfig with
          baseConfig :=
            { Ω₀.holyOrdersConfig.baseConfig with
                minister := { Ω₀.holyOrdersConfig.baseConfig.minister with isInStateOfGrace := g } } }).isValid =
      Ω₀.holyOrdersConfig.isValid
  additionalRitesDoNotAlterValidity :=
    ∀ (t2 : OrdinationTradition) (prep2 exp2 : List AdditionalRiteKind),
      FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationCelebration.isValid
        { essential := Ω₀.holyOrdersConfig
          setting :=
            { degree := .presbyterate
              preferablyOnSunday := true
              inCathedralWithSolemnity := true
              broadFaithfulParticipation := true
              withinEucharisticLiturgy := true }
          tradition := t2
          preparatoryRites := prep2
          explanatoryRites := exp2
          settingMatchesDegree := rfl
          bishopImposesHandsOnHead := true
          consecratoryPrayerAsksSpiritGifts := true } = true
  unworthyEfficacy := FormalCCC.BlindA.Pillar2.HolyOrders.canonicalUnworthyEfficacy false
  bishopEffects :=
    { degree := .episcopate
      configuresToChristPriestTeacherPastor := true
      episcopalGoverningStrengthGrace := true
      episcopalPreferentialLoveForPoor := true
      presbyteralAltarAndWordGrace := false
      presbyteralSacrificeAndRebirthGrace := false
      diaconalLiturgyGospelCharityGrace := false
      callsMinisterToConversionAndPurity := true }
  presbyterEffects :=
    { degree := .presbyterate
      configuresToChristPriestTeacherPastor := true
      episcopalGoverningStrengthGrace := false
      episcopalPreferentialLoveForPoor := false
      presbyteralAltarAndWordGrace := true
      presbyteralSacrificeAndRebirthGrace := true
      diaconalLiturgyGospelCharityGrace := false
      callsMinisterToConversionAndPurity := true }
  deaconEffects :=
    { degree := .diaconate
      configuresToChristPriestTeacherPastor := true
      episcopalGoverningStrengthGrace := false
      episcopalPreferentialLoveForPoor := false
      presbyteralAltarAndWordGrace := false
      presbyteralSacrificeAndRebirthGrace := false
      diaconalLiturgyGospelCharityGrace := true
      callsMinisterToConversionAndPurity := true }
  holinessCall := FormalCCC.BlindB.Pillar2.HolyOrders.canonicalHolinessCall
  postOrdinationMarriageBlocked :=
    FormalCCC.BlindB.Pillar2.HolyOrders.postOrdinationMarriagePermitted .latinChurch = false ∧
    FormalCCC.BlindB.Pillar2.HolyOrders.postOrdinationMarriagePermitted .easternChurches = false
  noIndividualRightClaim :=
    ∀ s : OrdinationSubject, s.claimsOfficeAsRight = true → s.isDulyCalled = false
  unworthyMinisterValidInKernel :=
    ({ Ω₀.holyOrdersConfig with
        baseConfig :=
          { Ω₀.holyOrdersConfig.baseConfig with
              minister := { Ω₀.holyOrdersConfig.baseConfig.minister with isInStateOfGrace := false } } }).isValid = true
  triadIrreplaceableClaim := True

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Constructive proof that `canonicalHolyOrdersModel` satisfies every constraint in
`CanonicalHolyOrdersBody`.
-/
theorem canonicalHolyOrdersBody :
    CanonicalHolyOrdersBody canonicalHolyOrdersModel where
  hypostaticUnion_trinity_eq := rfl
  ecclesial_petrine_primacy := rfl
  ecclesial_college_communion := rfl
  holyOrdersConfig_valid := rfl
  holyOrdersConfig_isPresbyterate := rfl
  presbyterateSampleCfg_eq := rfl
  initiation_canonical := rfl
  serviceProfile_canonical := rfl
  serviceOrientation_holyOrders := ⟨rfl, rfl, rfl⟩
  apostolicMinistry_canonical := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  ordinationConcept_canonical := rfl
  designation_is_sacramental_ordination := rfl
  oldCovenant_canonical := rfl
  distinct_ritual_moment := by intro h; cases h
  distinct_priest_agent := by intro h; cases h
  only_christ_is_source := fun _ => Iff.rfl
  minister_participates_without_rivalry := ⟨rfl, by intro h; cases h⟩
  christPriesthood_canonical := rfl
  twoPriesthoods_canonical := rfl
  representation_canonical := rfl
  representation_typos_tou_patros := rfl
  triad_three_degrees := ⟨rfl, rfl, rfl, rfl⟩
  episcopate_canonical := rfl
  presbyterate_canonical := rfl
  diaconate_canonical := rfl
  bishop_college_lawfully_installed := rfl
  presbyterium_regular_exercise := rfl
  diaconal_under_bishop_authority := rfl
  setting_canonical := rfl
  setting_matches_degree := rfl
  celebration_valid := rfl
  episcopateSample_valid := ⟨rfl, rfl⟩
  diaconateSample_valid := ⟨rfl, rfl⟩
  invalidNonBishopSample_rejected := ⟨rfl, by intro h; cases h⟩
  additional_rites_invariant := fun _ _ _ => rfl
  apostolic_minister_valid := ⟨rfl, rfl, rfl⟩
  lay_candidate_state :=
    ⟨rfl, rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h), rfl,
     (by intro h; cases h), rfl, rfl, rfl⟩
  presbyter_in_grace_state := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  discharged_unworthy_priest_state :=
    ⟨rfl, rfl, (by intro h; cases h), rfl, rfl, rfl⟩
  married_eastern_candidate_state := ⟨rfl, rfl, rfl, rfl⟩
  female_candidate_state := ⟨rfl, rfl, rfl⟩
  samples_distinct := ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  latin_celibacy_rule := rfl
  celibacy_distinct_from_validity := fun g =>
    FormalCCC.BlindA.Pillar2.HolyOrders.unworthy_minister_does_not_invalidate_orders
      Ω₀.holyOrdersConfig g
  post_ordination_marriage_blocked := ⟨rfl, rfl⟩
  no_claim_right :=
    FormalCCC.BlindA.Pillar2.HolyOrders.no_individual_right_to_ordination
  ordination_imprints_character_preserves_grace := ⟨rfl, rfl, rfl⟩
  grave_sin_clears_grace_keeps_character := ⟨rfl, (by intro h; cases h), rfl⟩
  discharge_preserves_character_and_grace := ⟨rfl, rfl, rfl⟩
  unworthy_efficacy_canonical := ⟨rfl, rfl, rfl, rfl⟩
  unworthy_valid_in_kernel := rfl
  bishopEffects_canonical := ⟨rfl, rfl⟩
  presbyterEffects_canonical := ⟨rfl, rfl⟩
  deaconEffects_canonical := ⟨rfl, rfl⟩
  holinessCall_canonical := ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Canonical *In Brief* `B43` target predicate bundle instantiated positively.
-/
def canonicalHolyOrdersInBriefPredicates :
    HolyOrdersInBriefPredicates canonicalHolyOrdersModel where
  inBrief1590_paulineWitnessLayingHands :=
    canonicalHolyOrdersModel.ordinationConcept.visibleSignLayingHandsAndPrayer = true ∧
    canonicalHolyOrdersModel.apostolicMinistry.includesEpiscopate = true ∧
    canonicalHolyOrdersModel.apostolicMinistry.includesPresbyterate = true
  inBrief1593_ignatianOrganicNecessity :=
    canonicalHolyOrdersModel.triad.episcopateDegree ≠ canonicalHolyOrdersModel.triad.presbyterateDegree ∧
    canonicalHolyOrdersModel.triad.presbyterateDegree ≠ canonicalHolyOrdersModel.triad.diaconateDegree ∧
    canonicalHolyOrdersModel.triad.episcopateDegree ≠ canonicalHolyOrdersModel.triad.diaconateDegree
  inBrief1594_collegeUnderPetrineSuccessor :=
    canonicalHolyOrdersModel.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    canonicalHolyOrdersModel.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  inBrief1595_parishOrDeterminateOfficeCharge :=
    canonicalHolyOrdersModel.presbyterate.coWorkerOfEpiscopalOrder = true ∧
    canonicalHolyOrdersModel.presbyterate.memberOfDiocesanPresbyterium = true ∧
    canonicalHolyOrdersModel.presbyterate.dependentOnBishopCommunion = true
  inBrief1596_diaconalServiceUnifiedUnderBishop :=
    canonicalHolyOrdersModel.diaconate.ordainedUntoPriesthood = false ∧
    canonicalHolyOrdersModel.diaconate.proclaimsGospelAndPreaches = true ∧
    canonicalHolyOrdersModel.diaconate.dedicatesToCharityMinistries = true
  inBrief1599_latinPresbyterFreePublicCelibacy :=
    canonicalHolyOrdersModel.latinCelibacyRuleActive ∧
    ¬ canonicalHolyOrdersModel.personIsMarriedInCovenant
        canonicalHolyOrdersModel.layCandidateInGraceSample

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Instantiated `IP-1880..IP-1885` bridge bundle closing *In Brief* `B43` over `Ω₀`.
-/
theorem canonicalHolyOrdersBridges :
    HolyOrdersBridges canonicalHolyOrdersModel canonicalHolyOrdersInBriefPredicates where
  ip1880 := { pastoralEpistlesAttestOrdination := fun hv _ hincl => ⟨hv, hincl.1, hincl.2⟩ }
  ip1881 := { threeDegreesAreOrganicallyIrreplaceable := fun _ hdist => hdist }
  ip1882 := { collegeActsUnderPetrineHead := fun hpet hcol _ _ => ⟨hpet, hcol⟩ }
  ip1883 := { presbyterReceivesParishOrOffice := fun hc hm hd => ⟨hc, hm, hd⟩ }
  ip1884 := { synthesizeDiakoniaUnderBishop := fun hns hpd => ⟨hns, hpd.1, hpd.2⟩ }
  ip1885 := { freePublicCelibacyRequiredNormally := fun hcel hnm => ⟨hcel, hnm⟩ }

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Unbridged `B43` predicate instance where all six external target propositions are false.
-/
def unbridgedHolyOrdersInBriefPredicates :
    HolyOrdersInBriefPredicates canonicalHolyOrdersModel where
  inBrief1590_paulineWitnessLayingHands := False
  inBrief1593_ignatianOrganicNecessity := False
  inBrief1594_collegeUnderPetrineSuccessor := False
  inBrief1595_parishOrDeterminateOfficeCharge := False
  inBrief1596_diaconalServiceUnifiedUnderBishop := False
  inBrief1599_latinPresbyterFreePublicCelibacy := False

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Closed *In Brief* `B43` entailment instantiated on the concrete `Ω₀` model and bridges.
-/
theorem canonical_holyOrders_entails_inBrief_B43 :
    canonicalHolyOrdersInBriefPredicates.inBrief1590_paulineWitnessLayingHands ∧
    canonicalHolyOrdersModel.twoPriesthoods.ministerialServesCommon = true ∧
    canonicalHolyOrdersModel.twoPriesthoods.differEssentially = true ∧
    canonicalHolyOrdersInBriefPredicates.inBrief1593_ignatianOrganicNecessity ∧
    canonicalHolyOrdersInBriefPredicates.inBrief1594_collegeUnderPetrineSuccessor ∧
    canonicalHolyOrdersInBriefPredicates.inBrief1595_parishOrDeterminateOfficeCharge ∧
    canonicalHolyOrdersInBriefPredicates.inBrief1596_diaconalServiceUnifiedUnderBishop ∧
    (evaluateSacrament canonicalHolyOrdersModel.presbyterateSampleCfg.baseConfig).character.indelible = true ∧
    canonicalHolyOrdersModel.isValidOrdinand canonicalHolyOrdersModel.layCandidateInGraceSample ∧
    canonicalHolyOrdersInBriefPredicates.inBrief1599_latinPresbyterFreePublicCelibacy ∧
    canonicalHolyOrdersModel.presbyterateSampleCfg.baseConfig.minister.role = .bishop :=
  body_entails_holyOrders_inBrief
    canonicalHolyOrdersModel
    canonicalHolyOrdersBody
    canonicalHolyOrdersInBriefPredicates
    canonicalHolyOrdersBridges

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
Non-redundancy witness confirming `unbridgedHolyOrdersInBriefPredicates` rejects the
bridge bundle while `canonicalHolyOrdersBody` continues to hold.
-/
theorem unbridged_holyOrders_blocks_bridges :
    CanonicalHolyOrdersBody canonicalHolyOrdersModel ∧
    (HolyOrdersBridges canonicalHolyOrdersModel unbridgedHolyOrdersInBriefPredicates → False) := by
  refine ⟨canonicalHolyOrdersBody, ?_⟩
  intro hb
  exact hb.ip1880.pastoralEpistlesAttestOrdination rfl rfl ⟨rfl, rfl⟩

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Verifies that all shared ontological singletons, `Person`, decoupled ledger predicates
(`personHasSanctifyingGrace` reading `hasSanctifyingGrace`, never `isBaptized`), and
`presbyterateSampleCfg` project directly from `Ω₀` by `rfl`.
-/
theorem holyOrders_projects_omega0_rfl :
    canonicalHolyOrdersModel.trinity = Ω₀.trinity ∧
    canonicalHolyOrdersModel.ecclesial = Ω₀.ecclesial ∧
    canonicalHolyOrdersModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalHolyOrdersModel.holyOrdersConfig = Ω₀.holyOrdersConfig ∧
    canonicalHolyOrdersModel.presbyterateSampleCfg = Ω₀.holyOrdersConfig ∧
    canonicalHolyOrdersModel.presbyterateSampleCfg.baseConfig =
      Ω₀.toSacramentalConfig .validHolyOrdersPresbyterate ∧
    canonicalHolyOrdersModel.Person = Ω₀.Person ∧
    canonicalHolyOrdersModel.personIsLiving =
      (fun p => (Ω₀.personLedger p).isLiving = true) ∧
    canonicalHolyOrdersModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalHolyOrdersModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalHolyOrdersModel.personHasBaptismCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true) ∧
    canonicalHolyOrdersModel.personIsConfirmed =
      (fun p => (Ω₀.personLedger p).isConfirmed = true) ∧
    canonicalHolyOrdersModel.personIsOrdained =
      (fun p => (Ω₀.personLedger p).isOrdained = true) ∧
    canonicalHolyOrdersModel.personHasOrdersCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleHolyOrdersCharacter = true) ∧
    canonicalHolyOrdersModel.personIsBishop =
      (fun p => (Ω₀.personLedger p).isBishop = true) ∧
    canonicalHolyOrdersModel.personIsMarriedInCovenant =
      (fun p => (Ω₀.personLedger p).isMarriedInCovenant = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-1880..WIT-1882`) -/

/--
@non_trivial_witness id=WIT-1880 register=R1_ONTOLOGY
Proves multi-element separation across Christ's unique Calvary sacrifice vs. the
Eucharistic memorial (`CCC 1544`), Christ vs. human minister (`CCC 1545`), the two
priesthood modes (`CCC 1547`), the three ordained degrees (`CCC 1554`), and the
three Trinitarian hypostases sharing one indivisible divine Ousia.
-/
theorem witness_holy_orders_unique_priesthood_and_degrees_distinct :
    canonicalHolyOrdersModel.christCrossSacrifice ≠
      canonicalHolyOrdersModel.eucharisticCelebration ∧
    canonicalHolyOrdersModel.christHighPriest ≠
      canonicalHolyOrdersModel.ordainedMinister ∧
    canonicalHolyOrdersModel.twoPriesthoods.commonMode ≠
      canonicalHolyOrdersModel.twoPriesthoods.ministerialMode ∧
    canonicalHolyOrdersModel.triad.episcopateDegree ≠
      canonicalHolyOrdersModel.triad.presbyterateDegree ∧
    canonicalHolyOrdersModel.triad.presbyterateDegree ≠
      canonicalHolyOrdersModel.triad.diaconateDegree ∧
    canonicalHolyOrdersModel.triad.episcopateDegree ≠
      canonicalHolyOrdersModel.triad.diaconateDegree ∧
    canonicalHolyOrdersModel.trinity.father ≠ canonicalHolyOrdersModel.trinity.son ∧
    canonicalHolyOrdersModel.trinity.son ≠ canonicalHolyOrdersModel.trinity.holySpirit ∧
    canonicalHolyOrdersModel.trinity.ousiaOf canonicalHolyOrdersModel.trinity.father =
      canonicalHolyOrdersModel.trinity.ousiaOf canonicalHolyOrdersModel.trinity.son := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1881 register=R2_SACRAMENTAL
Proves on `Ω₀.Person` that `.parishPriest` remains identical across the lifecycle
`.confirmedInGrace → .ordainedMinisterInGrace → .unworthyOrdainedMinister`, all three
states are pairwise distinct, Holy Orders character is imprinted and persists after
grave sin while `hasSanctifyingGrace` flips from `true` to `false`, and canonical
discharge preserves both character and grace (`CCC 1581..1584`).
-/
theorem witness_holy_orders_omega0_ordination_and_grave_sin_lifecycle :
    layCandidateInGraceSample ≠ presbyterInGraceSample ∧
    presbyterInGraceSample ≠ dischargedUnworthyPriestSample ∧
    layCandidateInGraceSample ≠ dischargedUnworthyPriestSample ∧
    layCandidateInGraceSample.id = presbyterInGraceSample.id ∧
    presbyterInGraceSample.id = dischargedUnworthyPriestSample.id ∧
    layCandidateInGraceSample.id = .parishPriest ∧
    layCandidateInGraceSample.isWellFormed = true ∧
    presbyterInGraceSample.isWellFormed = true ∧
    dischargedUnworthyPriestSample.isWellFormed = true ∧
    (Ω₀.personLedger layCandidateInGraceSample).hasIndelibleHolyOrdersCharacter = false ∧
    (Ω₀.personLedger presbyterInGraceSample).hasIndelibleHolyOrdersCharacter = true ∧
    (Ω₀.personLedger presbyterInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger dischargedUnworthyPriestSample).hasIndelibleHolyOrdersCharacter = true ∧
    (Ω₀.personLedger dischargedUnworthyPriestSample).hasSanctifyingGrace = false ∧
    canonicalDischargedPriestSubject.hasIndelibleHolyOrdersCharacter = true ∧
    canonicalDischargedPriestSubject.hasSanctifyingGrace = true ∧
    canonicalDischargedPriestSubject.exerciseStatus = .dischargedOrProhibited := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1882 register=R2_SACRAMENTAL
Proves non-collapse across biological sex (`male ≠ female`), valid bishop-conferred
ordination configs vs. invalid priest-minister config (`CCC 1576`), East vs. West
married-presbyter discipline (`CCC 1579..1580`), and post-ordination marriage bars.
-/
theorem witness_holy_orders_sex_celibacy_and_configs_distinct :
    canonicalHolyOrdersModel.personSex layCandidateInGraceSample ≠
      canonicalHolyOrdersModel.personSex femaleCandidateSample ∧
    canonicalHolyOrdersModel.marriedEasternCandidateSample ≠
      canonicalHolyOrdersModel.layCandidateInGraceSample ∧
    canonicalHolyOrdersModel.episcopateSampleCfg.isValid = true ∧
    canonicalHolyOrdersModel.presbyterateSampleCfg.isValid = true ∧
    canonicalHolyOrdersModel.diaconateSampleCfg.isValid = true ∧
    canonicalHolyOrdersModel.invalidNonBishopSampleCfg.isValid = false ∧
    canonicalHolyOrdersModel.presbyterateSampleCfg.baseConfig.minister.role ≠
      canonicalHolyOrdersModel.invalidNonBishopSampleCfg.baseConfig.minister.role ∧
    FormalCCC.BlindB.Pillar2.HolyOrders.celibacyDisciplinePermits
      .easternChurches .presbyterate .married false = true ∧
    FormalCCC.BlindB.Pillar2.HolyOrders.celibacyDisciplinePermits
      .latinChurch .presbyterate .married false = false ∧
    FormalCCC.BlindB.Pillar2.HolyOrders.postOrdinationMarriagePermitted .latinChurch = false ∧
    FormalCCC.BlindB.Pillar2.HolyOrders.postOrdinationMarriagePermitted .easternChurches = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar2.HolyOrders
