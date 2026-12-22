import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
import FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation
import FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P2_08_SacramentOfConfirmation` (`CCC 1285..1321`, `B39: 1315..1321`).

Tightened Option B invariants:
1. Imports `FormalCCC.Models.CanonicalUniverse` and projects all 11 shared
   ontological singletons (`trinity`, `creator`, `creature`, `analogical`,
   `primaryCausality`, `creationGoodness`, `privatio`, `humanNature`,
   `hypostaticUnion`, `ecclesial`, `eschatology`) directly from `Ω₀` by `rfl`.
2. Reuses `Ω₀.confirmationConfig` and factors every `ConfirmationConfig.baseConfig`
   through `Ω₀.toSacramentalConfig` by `rfl`.
3. Binds `Person := Ω₀.Person` with `personHasSanctifyingGrace` read strictly from
   `(Ω₀.personLedger p).hasSanctifyingGrace` (NOT `isBaptized`), demonstrating
   `preConfirmPerson := ⟨.infantCandidate, .baptizedInGrace⟩` transitioning via
   `Ω₀.stepSacrament preConfirmPerson .validConfirmation` to `postConfirmPerson`
   (same `.infantCandidate` id, `hasIndelibleConfirmationCharacter` flips
   `false → true`, both `hasSanctifyingGrace = true`).
4. Instantiates all three declared structures (`CanonicalConfirmationModel`,
   `CanonicalConfirmationBody`, `ConfirmationInBriefPredicates`) plus
   `toBlindAConfirmationModel`, and exports strict non-triviality witness theorems
   (`WIT-1800..WIT-1802`).
-/

namespace FormalCCC.Models.Pillar2.SacramentOfConfirmation

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation
open FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
  (RiteTradition ConfirmationTitle ChrismConsecrator OilAnointingKind OilSymbolAspect
   SealSignification SpiritOutpouringStage ConfirmationRiteStep ByzantineAnointingPart
   EssentialFormulaForm SevenfoldSpiritGift ConfirmationEffectItem CharacterAttribute
   PreparationElement CandidateState ConfirmationModel)
open FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation

/-! ## Section 1: Concrete `ConfirmationConfig` Cases Factored Through `Ω₀` -/

/-- Valid, fruitful Byzantine priest Confirmation factored through `Ω₀.toSacramentalConfig`. -/
def canonicalByzantinePriestCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with
    baseConfig := Ω₀.toSacramentalConfig .validDelegatedPriestConfirmation }

/-- Valid, fruitful delegated Latin priest Confirmation factored through `Ω₀.toSacramentalConfig`. -/
def canonicalDelegatedPriestCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with
    baseConfig := Ω₀.toSacramentalConfig .validDelegatedPriestConfirmation }

/-- Valid emergency Confirmation by an ungraced priest (*ex opere operato*). -/
def canonicalDangerOfDeathPriestCfg : ConfirmationConfig :=
  let bc := Ω₀.toSacramentalConfig .validDelegatedPriestConfirmation
  { Ω₀.confirmationConfig with
    baseConfig :=
      { bc with
        minister := { bc.minister with isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        context := { bc.context with isEmergencyNecessity := true, followsLiturgicalNorms := true } } }

/-- Valid yet unfruitful Confirmation (recipient retains moral obstacle). -/
def canonicalUnfruitfulCfg : ConfirmationConfig :=
  let bc := Ω₀.toSacramentalConfig .validConfirmation
  { Ω₀.confirmationConfig with
    baseConfig :=
      { bc with
        recipient := { bc.recipient with freeOfMoralObstacle := false, openToGrace := false } } }

/-- Invalid Confirmation attempted by a priest lacking faculty outside danger of death. -/
def canonicalNoFacultyPriestCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with
    baseConfig := Ω₀.toSacramentalConfig .invalidConfirmationUnauthorizedPriest }

/-- Invalid Confirmation attempted by a deacon. -/
def canonicalDeaconAttemptCfg : ConfirmationConfig :=
  let bc := Ω₀.toSacramentalConfig .validConfirmation
  { Ω₀.confirmationConfig with
    baseConfig := { bc with minister := { bc.minister with role := .deacon } }
    ministerIsBishopOrDelegatedPriest := false }

/-- Invalid Confirmation attempted by a layperson. -/
def canonicalLayAttemptCfg : ConfirmationConfig :=
  let bc := Ω₀.toSacramentalConfig .validConfirmation
  { Ω₀.confirmationConfig with
    baseConfig := { bc with minister := { bc.minister with role := .layOrUnbaptized } }
    ministerIsBishopOrDelegatedPriest := false }

/-- Invalid Confirmation attempted on an unbaptized subject. -/
def canonicalUnbaptizedAttemptCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with
    baseConfig := Ω₀.toSacramentalConfig .invalidConfirmationUnbaptized
    subjectAlreadyBaptized := false }

/-- Invalid repeated Confirmation attempt on an ineligible already-confirmed subject. -/
def canonicalReconfirmAttemptCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with
    baseConfig := Ω₀.toSacramentalConfig .invalidConfirmationUnbaptized
    subjectAlreadyBaptized := true }

/-- Invalid Confirmation omitting sacred chrism anointing. -/
def canonicalMissingChrismCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with sacredChrismAnointing := false }

/-- Invalid Confirmation omitting laying on of hands. -/
def canonicalMissingHandsCfg : ConfirmationConfig :=
  { Ω₀.confirmationConfig with layingOnOfHands := false }

/-- Stage-based age-of-reason predicate synchronized cleanly with `CanonicalSoulStage`. -/
def canonicalReachedAgeOfReason (p : Ω₀.Person) : Bool :=
  match p.stage with
  | .baptizedInGrace | .confirmedInGrace | .reconciledPostPenance
  | .confirmedReconciledPostPenance | .eucharisticCommunicantInGrace
  | .ordainedDeaconInGrace | .ordainedMinisterInGrace | .ordainedBishopInGrace => true
  | _ => false

/-- Pre-Confirmation baptized candidate on persistent identity `.infantCandidate`. -/
def canonicalPreConfirmPerson : Ω₀.Person :=
  ⟨.infantCandidate, .baptizedInGrace⟩

/-- Post-Confirmation person produced by `Ω₀.stepSacrament` preserving `.infantCandidate`. -/
def canonicalPostConfirmPerson : Ω₀.Person :=
  Ω₀.stepSacrament canonicalPreConfirmPerson .validConfirmation

/-- Unbaptized candidate sharing `.infantCandidate` identity prior to Baptism. -/
def canonicalUnbaptizedPerson : Ω₀.Person :=
  ⟨.infantCandidate, .preBaptismOriginalSin⟩

/-- Disposed candidate at age of reason (CCC 1307, 1309..1311). -/
def canonicalAgeOfReasonCandidate : CandidateState :=
  { isBaptized := true
    alreadyConfirmed := false
    reachedAgeOfReason := true
    inDangerOfDeath := false
    inStateOfGrace := true
    professesFaith := true
    intendsToReceive := true
    preparedForWitness := true
    hasSponsor := true
    prayedWithDocility := true }

/-- Under-age baptized child in danger of death (CCC 1307, 1314). -/
def canonicalDangerChildCandidate : CandidateState :=
  { isBaptized := true
    alreadyConfirmed := false
    reachedAgeOfReason := false
    inDangerOfDeath := true
    inStateOfGrace := true
    professesFaith := false
    intendsToReceive := false
    preparedForWitness := false
    hasSponsor := true
    prayedWithDocility := false }

/-! ## Section 2: Concrete `Ω₀`-Anchored Model Instantiation -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
Concrete `Ω₀`-anchored witness for `CanonicalConfirmationModel`.
-/
def canonicalConfirmationModel : CanonicalConfirmationModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  analogical := Ω₀.analogical
  primaryCausality := Ω₀.primaryCausality
  creationGoodness := Ω₀.creationGoodness
  privatio := Ω₀.privatio
  humanNature := Ω₀.humanNature
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  Person := Ω₀.Person
  preConfirmPerson := canonicalPreConfirmPerson
  postConfirmPerson := canonicalPostConfirmPerson
  unbaptizedPerson := canonicalUnbaptizedPerson
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personHasConfirmCharacter := fun p => (Ω₀.personLedger p).hasIndelibleConfirmationCharacter
  personReachedAgeOfReason := canonicalReachedAgeOfReason
  RiteCarrier := RiteTradition
  latinRite := .romanLatin
  easternRite := .byzantineEastern
  titleForRite := fun
    | .romanLatin => .confirmation
    | .byzantineEastern => .chrismationMyron
  consecratorForRite := fun
    | .romanLatin => .diocesanBishop
    | .byzantineEastern => .easternPatriarch
  latinFormula := .romanSealFormula
  byzantineFormula := .byzantineSealFormula
  latinBishopCfg := Ω₀.confirmationConfig
  byzantinePriestCfg := canonicalByzantinePriestCfg
  delegatedPriestCfg := canonicalDelegatedPriestCfg
  dangerOfDeathPriestCfg := canonicalDangerOfDeathPriestCfg
  unfruitfulCfg := canonicalUnfruitfulCfg
  noFacultyPriestCfg := canonicalNoFacultyPriestCfg
  deaconAttemptCfg := canonicalDeaconAttemptCfg
  layAttemptCfg := canonicalLayAttemptCfg
  unbaptizedAttemptCfg := canonicalUnbaptizedAttemptCfg
  reconfirmAttemptCfg := canonicalReconfirmAttemptCfg
  missingChrismCfg := canonicalMissingChrismCfg
  missingHandsCfg := canonicalMissingHandsCfg
  initiationTriadUnified := true
  completesBaptismalGrace := true
  tightensEcclesialBond := true
  confersSpecialSpiritStrength := true
  obligesFaithWitnessAndDefense := true
  stageWitnessed := fun _ => true
  hebrewsListsBaptismAndHands := true
  perpetuatesPentecostGrace := true
  chrismAddedEarlyToHands := true
  christianMeansAnointed := true
  earlyUnityDoubleSacrament := true
  temporalSeparationForBishop := true
  priestNeedsBishopConsecratedMyron := true
  romanPriestlyChrismSignifiesOffices := true
  romanAdultSinglePostBaptismalAnointing := true
  easternHighlightsInitiationUnity := true
  westernHighlightsApostolicEpiscopalBond := true
  oilAspectPresent := fun _ => true
  distinctOilPurposes := OilAnointingKind.signifies
  fullerShareInChristMission := true
  lifeRadiatesChristAroma := true
  sealIndicatesAuthorityAndOwnership := true
  sealMarksSoldierOrServant := true
  sealAuthenticatesJuridicalAct := true
  christMarkedWithFathersSeal := true
  sealMeaning := fun _ => true
  consecrationBelongsToCelebration := true
  holyThursdayChrismMass := true
  epiclesisConsecratesChrism := true
  antiocheneProtectiveIndelibleImagery := true
  byzantinePartAnointed := fun _ => true
  renewsBaptismalPromisesWhenSeparate := true
  adultImmediateConfirmationEucharist := true
  extensionOfHandsGesture := true
  epiclesisInvokesGift := fun _ => true
  concludingSignOfPeaceShowsCommunion := true
  riteStepPresent := fun _ => true
  specialPentecostOutpouring := true
  increasesAndDeepensBaptismalGrace := true
  effectActive := fun _ => true
  giftIncreased := fun _ => true
  boldConfessionNotAshamedOfCross := true
  givenOnlyOnce := true
  imprintsIndelibleCharacterOnSoul := true
  characterAttributeHolds := fun _ => true
  perfectsCommonPriesthood := true
  quasiExOfficioPublicWitness := true
  biologicalAgeEqualsSpiritualMaturity := false
  baptismalGraceNeedsRatification := false
  exOpereOperatoDependsOnMinisterHoliness := false
  confirmationIsRepeatable := false
  baptizedNotYetConfirmedCanAndShould := true
  faithfulObligedAtAppropriateTime := true
  baptismValidWithoutConfirmation := true
  initiationIncompleteWithoutConfirmAndEuch := true
  latinCustomAgeOfDiscretion := true
  dangerOfDeathChildShouldBeConfirmed := true
  childrenCapableOfSpiritualMaturityAndMartyrdom := true
  prepPresent := fun _ => true
  mustBeInStateOfGraceForFruitfulReception := true
  penanceRecommendedForCleansing := true
  intensePrayerPreparesDocility := true
  sponsorFittinglySought := true
  baptismalGodparentPreferred := true
  sampleAgeOfReasonCandidate := canonicalAgeOfReasonCandidate
  sampleDangerChildCandidate := canonicalDangerChildCandidate
  originalMinisterIsBishop := true
  easternPriestConfirmsWithBlessedMyron := true
  latinAdultBaptismOrReceptionSameRule := true
  latinOrdinaryMinisterIsBishop := true
  bishopMayDelegateFacultyToPriest := true
  temporalSeparationHighlightsBishopRole := true
  bishopsAreApostolicSuccessorsFullOrders := true
  bishopAdministrationShowsApostolicBond := true
  anyPriestCanConfirmInDangerOfDeath := true
  churchDesiresNoChildDiesUnconfirmed := true
  actsSamaritanNarration := (Ω₀.toSacramentalConfig .validConfirmation).minister.role = .bishop
  easternImmediateEucharist := (Ω₀.toSacramentalConfig .validEucharistWorthy).sacrament = .eucharist
  confirmandPersonalIntention := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  witnessInEcclesialAndTemporalAffairs := Ω₀.confirmationConfig.strengthensMissionaryWitness = true
  celebratedDuringEucharist := Ω₀.sevenSacramentsTaxonomy.eucharistIsCulminationOfInitiation = true

/-! ## Section 3: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
Proves all 11 shared singletons, `Person`, `personLedger` accessors, `Ω₀.confirmationConfig`,
`Ω₀.toSacramentalConfig`, and identity-preserving `Ω₀.stepSacrament` project by `rfl`.
-/
theorem confirmation_projects_omega0_by_rfl :
    canonicalConfirmationModel.trinity = Ω₀.trinity ∧
    canonicalConfirmationModel.creator = Ω₀.creator ∧
    canonicalConfirmationModel.creature = Ω₀.creature ∧
    canonicalConfirmationModel.analogical = Ω₀.analogical ∧
    canonicalConfirmationModel.primaryCausality = Ω₀.primaryCausality ∧
    canonicalConfirmationModel.creationGoodness = Ω₀.creationGoodness ∧
    canonicalConfirmationModel.privatio = Ω₀.privatio ∧
    canonicalConfirmationModel.humanNature = Ω₀.humanNature ∧
    canonicalConfirmationModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalConfirmationModel.ecclesial = Ω₀.ecclesial ∧
    canonicalConfirmationModel.eschatology = Ω₀.eschatology ∧
    canonicalConfirmationModel.Person = Ω₀.Person ∧
    canonicalConfirmationModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalConfirmationModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalConfirmationModel.personHasConfirmCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleConfirmationCharacter) ∧
    canonicalConfirmationModel.latinBishopCfg = Ω₀.confirmationConfig ∧
    canonicalConfirmationModel.latinBishopCfg.baseConfig =
      Ω₀.toSacramentalConfig .validConfirmation ∧
    canonicalConfirmationModel.byzantinePriestCfg.baseConfig =
      Ω₀.toSacramentalConfig .validDelegatedPriestConfirmation ∧
    canonicalConfirmationModel.noFacultyPriestCfg.baseConfig =
      Ω₀.toSacramentalConfig .invalidConfirmationUnauthorizedPriest ∧
    canonicalConfirmationModel.postConfirmPerson =
      Ω₀.stepSacrament canonicalConfirmationModel.preConfirmPerson .validConfirmation ∧
    canonicalConfirmationModel.postConfirmPerson.id =
      canonicalConfirmationModel.preConfirmPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Body, Implicit-Premise Bundle, `B39` *In Brief*, & `BlindA` Instantiation -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
Proves `canonicalConfirmationModel` satisfies `CanonicalConfirmationBody`.
-/
theorem canonicalConfirmationBody :
    CanonicalConfirmationBody canonicalConfirmationModel where
  ontologicalAndPersonIntegrity := by
    refine ⟨Ω₀.trinity.threeDistinctHypostases.1, rfl, ?_, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h
  economyValid :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  anointingAndSealValid :=
    ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun _ => rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩
  celebrationAndEssentialRiteValid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  effectsAndCharacterValid :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  recipientsAndMinistersValid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Concrete `IP-1800..IP-1804` bundle closing `B39` on `canonicalConfirmationModel`.
-/
theorem canonicalConfirmationIPs :
    ConfirmationImplicitPremiseBundle
      canonicalConfirmationModel.Person
      (canonicalConfirmationModel.stageWitnessed .apostolicLayingOnOfHands = true)
      canonicalConfirmationModel.actsSamaritanNarration
      (canonicalConfirmationModel.earlyUnityDoubleSacrament = true)
      (canonicalConfirmationModel.adultImmediateConfirmationEucharist = true)
      canonicalConfirmationModel.easternImmediateEucharist
      (fun p => canonicalConfirmationModel.personHasSanctifyingGrace p = true ∧
        canonicalConfirmationModel.personReachedAgeOfReason p = true)
      canonicalConfirmationModel.confirmandPersonalIntention
      (canonicalConfirmationModel.effectActive .strengthForWitnessAndDefense = true)
      canonicalConfirmationModel.witnessInEcclesialAndTemporalAffairs
      (canonicalConfirmationModel.initiationTriadUnified = true)
      canonicalConfirmationModel.celebratedDuringEucharist where
  ip1800 := ⟨fun _ => rfl⟩
  ip1801 := ⟨fun _ _ => rfl⟩
  ip1802 := ⟨fun _ hp => hp.1⟩
  ip1803 := ⟨fun _ => rfl⟩
  ip1804 := ⟨fun _ _ => rfl⟩

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Instantiates `ConfirmationInBriefPredicates` over `canonicalConfirmationModel`.
-/
theorem canonicalConfirmationInBrief :
    ConfirmationInBriefPredicates canonicalConfirmationModel :=
  adjudicated_entails_B39_complete
    canonicalConfirmationModel
    canonicalConfirmationBody
    canonicalConfirmationIPs

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
Canonical `BlindA` Confirmation model derived from `canonicalConfirmationModel`.
-/
def canonicalBlindAConfirmationModel : ConfirmationModel :=
  toBlindAConfirmationModel canonicalConfirmationModel canonicalConfirmationBody

/-! ## Section 5: Strict Non-Vacuous Witnesses (`WIT-1800..WIT-1802`) -/

/--
@non_trivial_witness id=WIT-1800 register=R2_SACRAMENTAL
Proves pre-Confirmation vs. post-Confirmation non-collision on shared identity
`.infantCandidate`: `preConfirmPerson ≠ postConfirmPerson`, same `.id`,
`hasSanctifyingGrace = true` for both, `hasIndelibleConfirmationCharacter` flips
`false → true`, and `unbaptizedPerson` lacks both baptism and grace.
-/
theorem witness_pre_post_confirmation_identity_and_character :
    let p_pre := canonicalConfirmationModel.preConfirmPerson
    let p_post := Ω₀.stepSacrament p_pre .validConfirmation
    let p_unb := canonicalConfirmationModel.unbaptizedPerson
    p_pre ≠ p_post ∧
    p_pre ≠ p_unb ∧
    p_pre.id = p_post.id ∧
    p_pre.id = .infantCandidate ∧
    canonicalConfirmationModel.personIsBaptized p_pre = true ∧
    canonicalConfirmationModel.personIsBaptized p_post = true ∧
    canonicalConfirmationModel.personIsBaptized p_unb = false ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_pre = true ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_post = true ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_unb = false ∧
    canonicalConfirmationModel.personHasConfirmCharacter p_pre = false ∧
    canonicalConfirmationModel.personHasConfirmCharacter p_post = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1801 register=R2_SACRAMENTAL
Proves separation of distinct liturgical rites (`romanLatin ≠ byzantineEastern`),
valid vs. invalid minister/matter/form configurations, *ex opere operato* validity
under an ungraced emergency priest, and valid-vs-unfruitful separation.
-/
theorem witness_confirmation_rites_ministers_and_validity_split :
    canonicalConfirmationModel.latinRite ≠ canonicalConfirmationModel.easternRite ∧
    canonicalConfirmationModel.latinBishopCfg.isValid = true ∧
    canonicalConfirmationModel.byzantinePriestCfg.isValid = true ∧
    canonicalConfirmationModel.delegatedPriestCfg.isValid = true ∧
    canonicalConfirmationModel.dangerOfDeathPriestCfg.isValid = true ∧
    canonicalConfirmationModel.dangerOfDeathPriestCfg.baseConfig.minister.isInStateOfGrace = false ∧
    canonicalConfirmationModel.unfruitfulCfg.isValid = true ∧
    canonicalConfirmationModel.unfruitfulCfg.isFruitful = false ∧
    canonicalConfirmationModel.noFacultyPriestCfg.isValid = false ∧
    canonicalConfirmationModel.deaconAttemptCfg.isValid = false ∧
    canonicalConfirmationModel.layAttemptCfg.isValid = false ∧
    canonicalConfirmationModel.unbaptizedAttemptCfg.isValid = false ∧
    canonicalConfirmationModel.reconfirmAttemptCfg.isValid = false ∧
    canonicalConfirmationModel.missingChrismCfg.isValid = false ∧
    canonicalConfirmationModel.missingHandsCfg.isValid = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h; cases h

/--
@non_trivial_witness id=WIT-1802 register=R2_SACRAMENTAL
Proves post-Confirmation mortal sin (`Ω₀.stepAct .calumnyAct`) and Penance
absolution (`Ω₀.stepSacrament .validPenanceAbsolution`) preserve `.infantCandidate`
and both indelible characters while toggling `hasSanctifyingGrace` `true → false → true`.
-/
theorem witness_confirmed_mortal_sin_and_penance_preserve_characters :
    let p_conf := canonicalConfirmationModel.postConfirmPerson
    let p_sin := Ω₀.stepAct p_conf .calumnyAct
    let p_rec := Ω₀.stepSacrament p_sin .validPenanceAbsolution
    p_conf ≠ p_sin ∧
    p_sin ≠ p_rec ∧
    p_conf.id = p_sin.id ∧
    p_sin.id = p_rec.id ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_conf = true ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_sin = false ∧
    canonicalConfirmationModel.personHasSanctifyingGrace p_rec = true ∧
    (Ω₀.personLedger p_sin).hasIndelibleBaptismalCharacter = true ∧
    canonicalConfirmationModel.personHasConfirmCharacter p_sin = true ∧
    (Ω₀.personLedger p_rec).hasIndelibleBaptismalCharacter = true ∧
    canonicalConfirmationModel.personHasConfirmCharacter p_rec = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar2.SacramentOfConfirmation
