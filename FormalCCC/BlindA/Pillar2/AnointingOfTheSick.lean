import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_11_AnointingOfTheSick` (`CCC 1499..1532`):
- Body paragraphs: `CCC 1499..1525` (27 paragraphs)
- *In Brief* block `B42`: `CCC 1526..1532` (7 paragraphs)
- Total: 34 paragraphs (`R1=0, R2=28, R3=0, R4=6`).

Design principles:
1. Imports exclusively `FormalCCC.Kernel`, `FormalCCC.Structure.Pillar2`, and
   `FormalCCC.Structure.InBriefMap`.
2. Reuses `FormalCCC.Kernel.Sacramental` (`SacramentalConfig`, `evaluateSacrament`,
   `valid_independent_of_minister_holiness`) and `FormalCCC.Kernel.SacramentsExt`
   (`AnointingConfig`, `anointing_minister_bishop_or_priest`,
   `anointing_is_repeatable_and_no_character`, `SacramentCategory`).
3. Strictly decouples `isBaptized` (and indelible baptismal character) from
   `hasSanctifyingGrace` inside `SickRecipientState` and effects computation.
4. Anchors all six `R4_PASTORAL` paragraphs (`1500, 1501, 1502, 1503, 1505, 1508`)
   non-vacuously through `Kernel.Pastoral` bound to exact `p2Chunk08` nodes.
5. Proves all seven *In Brief* (`B42: 1526..1532`) entailments with explicit typed
   bridge-premise records isolating every background assumption.
6. Exports distinct constructive non-`Unit` witnesses and checks all 34 span bounds
   via `ProvenanceSpan.fitsNode` over `p2Chunk08 ++ p2Chunk09`.
-/

namespace FormalCCC.BlindA.Pillar2.AnointingOfTheSick

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Core Domain Enumerations -/

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
Cluster descriptor for `P2_11_AnointingOfTheSick` (`CCC 1499..1532`).
-/
def clusterRef_P2_11 : ClusterRef :=
  { clusterId := "P2_11_AnointingOfTheSick"
    pillar := 2
    startId := 1499
    endId := 1532
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
Verification that `clusterRef_P2_11` stays within Pillar 2 bounds.
-/
theorem clusterRef_P2_11_valid : clusterRef_P2_11.isValid = true := rfl

/--
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Liturgical rite families governing concrete anointing locations.
-/
inductive LiturgicalRiteVariant where
  | romanRite
  | easternRite
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
Botanical provenance of the sacramental oil pressed for anointing.
-/
inductive OilBotanicalOrigin where
  | oliveOil
  | otherPlantOil
  | nonPlantSubstance
  deriving DecidableEq, Repr, BEq

/-- True iff the oil meets valid vegetal-origin discipline. -/
def OilBotanicalOrigin.isValidOrigin : OilBotanicalOrigin → Bool
  | .oliveOil => true
  | .otherPlantOil => true
  | .nonPlantSubstance => false

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Authority by which the oil of the sick receives blessing.
-/
inductive AnointingOilBlessingSource where
  | blessedByBishop
  | blessedByPresbyterInNecessity
  | unblessedOil
  deriving DecidableEq, Repr, BEq

/-- True iff the oil carries lawful blessing (episcopal or necessary presbyteral). -/
def AnointingOilBlessingSource.isLawfullyBlessed : AnointingOilBlessingSource → Bool
  | .blessedByBishop => true
  | .blessedByPresbyterInNecessity => true
  | .unblessedOil => false

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Bodily sites anointed according to Roman or Eastern liturgical practice.
-/
inductive AnointingBodyTarget where
  | foreheadAndHands
  | otherBodyPartsEastern
  | omittedTarget
  deriving DecidableEq, Repr, BEq

/-- Checks compatibility between liturgical rite family and anointed body sites. -/
def validBodyTargetForRite : LiturgicalRiteVariant → AnointingBodyTarget → Bool
  | .romanRite, .foreheadAndHands => true
  | .easternRite, .foreheadAndHands => true
  | .easternRite, .otherBodyPartsEastern => true
  | _, _ => false

/--
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
Pastoral environments in which communal anointing may occur.
-/
inductive AnointingSetting where
  | familyHome
  | hospital
  | churchBuilding
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
Health condition justifying reception prior to or near life's close.
-/
inductive AnointingEligibilityCondition where
  | graveIllness
  | dangerOfDeathFromSickness
  | dangerOfDeathFromOldAge
  | priorToSeriousSurgery
  | pronouncedElderlyFrailty
  | minorPassingAilment
  deriving DecidableEq, Repr, BEq

/-- True iff the recipient's bodily condition merits sacramental anointing. -/
def AnointingEligibilityCondition.isEligible : AnointingEligibilityCondition → Bool
  | .minorPassingAilment => false
  | _ => true

/-- True iff the condition explicitly represents peril of death rather than earlier serious illness. -/
def AnointingEligibilityCondition.isImmediateDeathPeril : AnointingEligibilityCondition → Bool
  | .dangerOfDeathFromSickness => true
  | .dangerOfDeathFromOldAge => true
  | _ => false

/--
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
Occasion legitimating an initial or repeated administration of the rite.
-/
inductive RepeatabilityTrigger where
  | initialGraveIllness
  | newGraveIllnessAfterRecovery
  | worseningWithinSameIllness
  | beforeMajorOperation
  | deepeningOldAgeWeakness
  | routineWithoutChange
  deriving DecidableEq, Repr, BEq

/-- True iff the occasion allows initial or repeated reception. -/
def RepeatabilityTrigger.isPermitted : RepeatabilityTrigger → Bool
  | .routineWithoutChange => false
  | _ => true

/--
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Complementary sacramental triads framing entry into and completion of Christian life.
-/
inductive SacramentTriadKind where
  | initiationTriad
  | finalJourneyTriad
  deriving DecidableEq, Repr, BEq

/-- Ordered triple of sacraments forming either initiation or final-journey unity. -/
structure SacramentTriad where
  kind : SacramentTriadKind
  first : SacramentKind
  second : SacramentKind
  third : SacramentKind
  thirdAsViaticum : Bool
  deriving DecidableEq, Repr, BEq

/-- Christian initiation triad: Baptism, Confirmation, Eucharist. -/
def christianInitiationTriad : SacramentTriad :=
  { kind := .initiationTriad
    first := .baptism
    second := .confirmation
    third := .eucharist
    thirdAsViaticum := false }

/-- Final-journey triad: Penance, Anointing of the Sick, Eucharist as Viaticum. -/
def heavenlyHomelandTriad : SacramentTriad :=
  { kind := .finalJourneyTriad
    first := .penance
    second := .anointingOfSick
    third := .eucharist
    thirdAsViaticum := true }

/--
@provenance ccc_id=1525 span=0..378 register=R2_SACRAMENTAL
Both triads are distinct, contain three distinct sacrament kinds, and culminate in the Eucharist.
-/
theorem sacrament_triads_parallel_and_eucharistic :
    christianInitiationTriad.kind ≠ heavenlyHomelandTriad.kind ∧
    christianInitiationTriad.third = .eucharist ∧
    heavenlyHomelandTriad.third = .eucharist ∧
    heavenlyHomelandTriad.thirdAsViaticum = true ∧
    christianInitiationTriad.thirdAsViaticum = false ∧
    christianInitiationTriad.first = .baptism ∧
    christianInitiationTriad.second = .confirmation ∧
    heavenlyHomelandTriad.first = .penance ∧
    heavenlyHomelandTriad.second = .anointingOfSick := by
  decide

/-! ## Section 1: Decoupled Recipient State (`isBaptized` vs. `hasSanctifyingGrace`) -/

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Spiritual and human condition of a sick recipient. Explicitly separates baptismal
incorporation (`isBaptized`, `hasBaptismalCharacter`) from current possession of
sanctifying grace (`hasSanctifyingGrace`) and from ability to confess via Penance.
-/
structure SickRecipientState where
  isLivingHuman : Bool
  isBaptized : Bool
  hasBaptismalCharacter : Bool
  hasSanctifyingGrace : Bool
  hasUnconfessedSins : Bool
  ableToObtainPenance : Bool
  hasGoodDispositions : Bool
  deriving DecidableEq, Repr, BEq

/-- Recipient eligibility for Anointing requires a living baptized person (without demanding sinlessness). -/
def SickRecipientState.isCapableSubject (r : SickRecipientState) : Bool :=
  r.isLivingHuman && r.isBaptized && r.hasBaptismalCharacter

/--
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Baptismal status is strictly decoupled from sanctifying grace: a validly baptized believer
may lack sanctifying grace through post-baptismal grave sin yet remain eligible for anointing.
-/
theorem baptized_decoupled_from_sanctifying_grace :
    ∃ r1 r2 : SickRecipientState,
      r1.isBaptized = true ∧ r1.hasSanctifyingGrace = true ∧
      r2.isBaptized = true ∧ r2.hasSanctifyingGrace = false ∧
      r2.isCapableSubject = true ∧ r1 ≠ r2 := by
  let r1 : SickRecipientState :=
    { isLivingHuman := true
      isBaptized := true
      hasBaptismalCharacter := true
      hasSanctifyingGrace := true
      hasUnconfessedSins := false
      ableToObtainPenance := true
      hasGoodDispositions := true }
  let r2 : SickRecipientState :=
    { isLivingHuman := true
      isBaptized := true
      hasBaptismalCharacter := true
      hasSanctifyingGrace := false
      hasUnconfessedSins := true
      ableToObtainPenance := false
      hasGoodDispositions := true }
  refine ⟨r1, r2, rfl, rfl, rfl, rfl, by decide, ?_⟩
  intro h
  have := congrArg SickRecipientState.hasSanctifyingGrace h
  cases this

/--
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
Unbaptized persons are not ordinary subjects of Anointing of the Sick because
the sacrament completes conformity begun in Baptism.
-/
theorem unbaptized_not_ordinary_subject (r : SickRecipientState)
    (h : r.isBaptized = false) :
    r.isCapableSubject = false := by
  simp [SickRecipientState.isCapableSubject, h]

/-! ## Section 2: Healing Taxonomy, Christological & Apostolic Foundations -/

/--
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1511 span=0..428 register=R2_SACRAMENTAL
Anointing of the Sick is one of the seven sacraments, belongs to the healing category,
imprints no character, and may be repeated.
-/
theorem anointing_taxonomy_and_repeatability :
    SacramentKind.anointingOfSick.category = .healing ∧
    SacramentKind.anointingOfSick.hasCharacter = false ∧
    SacramentKind.anointingOfSick.isRepeatable = true :=
  ⟨rfl, anointing_is_repeatable_and_no_character.1, anointing_is_repeatable_and_no_character.2⟩

/--
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1504 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1506 span=0..424 register=R2_SACRAMENTAL
@provenance ccc_id=1507 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1511 span=0..428 register=R2_SACRAMENTAL
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
Structured record of scriptural, Christological, apostolic, and liturgical foundations
for the Sacrament of Anointing of the Sick.
-/
structure ApostolicInstitutionModel where
  wholeChurchCommendsSick : Bool
  exhortsUnionWithPassion : Bool
  faithAndSensibleSignsUsed : Bool
  sacramentsContinueHealingTouch : Bool
  disciplesSentWithOil : Bool
  risenLordRenewsHealingMission : Bool
  churchCarriesHealingCharge : Bool
  eucharistActiveForSoulAndBody : Bool
  attestedByJamesPresbytersRite : Bool
  institutedByChristTrueSacrament : Bool
  alludedInMarkPromulgatedInJames : Bool
  ancientEastWestOilTestimony : Bool
  liturgyAlwaysAsksRecoveryIfSalutary : Bool
  deriving DecidableEq, Repr, BEq

/-- Checks that every foundational element of the apostolic sacrament is affirmed. -/
def ApostolicInstitutionModel.isComplete (m : ApostolicInstitutionModel) : Bool :=
  m.wholeChurchCommendsSick &&
  m.exhortsUnionWithPassion &&
  m.faithAndSensibleSignsUsed &&
  m.sacramentsContinueHealingTouch &&
  m.disciplesSentWithOil &&
  m.risenLordRenewsHealingMission &&
  m.churchCarriesHealingCharge &&
  m.eucharistActiveForSoulAndBody &&
  m.attestedByJamesPresbytersRite &&
  m.institutedByChristTrueSacrament &&
  m.alludedInMarkPromulgatedInJames &&
  m.ancientEastWestOilTestimony &&
  m.liturgyAlwaysAsksRecoveryIfSalutary

/--
@provenance ccc_id=1504 span=0..278 register=R2_SACRAMENTAL
@provenance ccc_id=1506 span=0..424 register=R2_SACRAMENTAL
@provenance ccc_id=1507 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
@provenance ccc_id=1510 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1511 span=0..428 register=R2_SACRAMENTAL
Completeness of the institution record entails Christ's true-sacrament institution,
Markan/Jacobean witness, and continuing healing action through ecclesial sacraments.
-/
theorem apostolic_institution_entails_sacrament {m : ApostolicInstitutionModel}
    (h : m.isComplete = true) :
    m.sacramentsContinueHealingTouch = true ∧
    m.disciplesSentWithOil = true ∧
    m.risenLordRenewsHealingMission = true ∧
    m.churchCarriesHealingCharge = true ∧
    m.attestedByJamesPresbytersRite = true ∧
    m.institutedByChristTrueSacrament = true := by
  simp only [ApostolicInstitutionModel.isComplete, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ht⟩, hoil⟩, hris⟩, hchg⟩, _⟩, hjas⟩, hinst⟩, _⟩, _⟩, _⟩
  exact ⟨ht, hoil, hris, hchg, hjas, hinst⟩

/--
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
Historical profile contrasting narrow point-of-death usage ("Extreme Unction") with
perennial liturgical prayer for salutary restoration of health.
-/
structure ExtremeUnctionHistoricalNote where
  historicallyNamedExtremeUnction : Bool
  liturgyRestrictedToDyingOnly : Bool
  liturgyPetitionsRecoveryIfSalutary : Bool
  eastAndWestAttestBlessedOil : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical faithfulness of the historical development (`CCC 1512`). -/
def ExtremeUnctionHistoricalNote.isFaithful (n : ExtremeUnctionHistoricalNote) : Bool :=
  n.historicallyNamedExtremeUnction &&
  !n.liturgyRestrictedToDyingOnly &&
  n.liturgyPetitionsRecoveryIfSalutary &&
  n.eastAndWestAttestBlessedOil

/--
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
Even while called Extreme Unction, authentic liturgy never excluded prayer for
bodily recovery conducive to salvation.
-/
theorem extreme_unction_preserves_recovery_prayer {n : ExtremeUnctionHistoricalNote}
    (h : n.isFaithful = true) :
    n.liturgyRestrictedToDyingOnly = false ∧ n.liturgyPetitionsRecoveryIfSalutary = true := by
  simp only [ExtremeUnctionHistoricalNote.isFaithful, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2⟩

/--
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
Christ's healing presence operates across the sacraments and especially in the Eucharist,
linking eternal life with bodily wellbeing in ecclesial intercession.
-/
structure EcclesialHealingPresence where
  followsLordsHealingMandate : Bool
  accompaniesSickWithIntercession : Bool
  activeInSacraments : Bool
  speciallyActiveInEucharist : Bool
  eucharistLinkedToBodilyHealth : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical coherence of ecclesial healing care (`CCC 1509`). -/
def EcclesialHealingPresence.isCoherent (p : EcclesialHealingPresence) : Bool :=
  p.followsLordsHealingMandate &&
  p.accompaniesSickWithIntercession &&
  p.activeInSacraments &&
  p.speciallyActiveInEucharist &&
  p.eucharistLinkedToBodilyHealth

/--
@provenance ccc_id=1509 span=0..484 register=R2_SACRAMENTAL
A coherent ecclesial healing posture integrates intercession with sacramental and
Eucharistic presence.
-/
theorem ecclesial_healing_integrates_eucharist {p : EcclesialHealingPresence}
    (h : p.isCoherent = true) :
    p.accompaniesSickWithIntercession = true ∧ p.speciallyActiveInEucharist = true := by
  simp only [EcclesialHealingPresence.isCoherent, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.2⟩

/-! ## Section 3: Minister, Recipient, Matter, Form, Repeatability & Rite -/

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
Complementary responsibilities of pastors, faithful, sick person, and community,
strictly distinct from the exclusive sacramental power of ordained bishops and priests.
-/
structure PastoralCareDuties where
  pastorsInstructOnBenefits : Bool
  faithfulEncourageCallingPriest : Bool
  sickPrepareWithGoodDispositions : Bool
  communitySurroundsWithPrayer : Bool
  deriving DecidableEq, Repr, BEq

/-- All four community-care responsibilities fulfilled (`CCC 1516`). -/
def PastoralCareDuties.allFulfilled (d : PastoralCareDuties) : Bool :=
  d.pastorsInstructOnBenefits &&
  d.faithfulEncourageCallingPriest &&
  d.sickPrepareWithGoodDispositions &&
  d.communitySurroundsWithPrayer

/--
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1518 span=0..282 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
Liturgical structure uniting proclamation of the Word, silent imposition of hands,
epiclesis prayer in the Church's faith, and communal celebration settings.
-/
structure AnointingLiturgyStructure where
  setting : AnointingSetting
  isCommunalCelebration : Bool
  forGroupPossible : Bool
  celebratedWithinEucharistFitting : Bool
  precededByPenanceIfSuggested : Bool
  openedByActOfRepentance : Bool
  liturgyOfWordAwakensFaith : Bool
  silentLayingOnOfHands : Bool
  epiclesisPrayerInChurchFaith : Bool
  oilBlessedByBishopIfPossible : Bool
  deriving DecidableEq, Repr, BEq

/-- Full integration of Word, gesture, epiclesis, and communal liturgy (`CCC 1517..1519`). -/
def AnointingLiturgyStructure.isIntegral (ls : AnointingLiturgyStructure) : Bool :=
  ls.isCommunalCelebration &&
  ls.openedByActOfRepentance &&
  ls.liturgyOfWordAwakensFaith &&
  ls.silentLayingOnOfHands &&
  ls.epiclesisPrayerInChurchFaith &&
  ls.oilBlessedByBishopIfPossible

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1518 span=0..282 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Full cluster configuration extending `Kernel.AnointingConfig` with rite-specific oil
origin/blessing, bodily anointing sites, eligibility, repeatability, recipient state,
and liturgical context.
-/
structure ExtendedAnointingConfig where
  kernelConfig : AnointingConfig
  rite : LiturgicalRiteVariant
  oilOrigin : OilBotanicalOrigin
  oilBlessing : AnointingOilBlessingSource
  anointedTarget : AnointingBodyTarget
  singleRomanFormulaSaid : Bool
  eligibility : AnointingEligibilityCondition
  trigger : RepeatabilityTrigger
  recipientState : SickRecipientState
  liturgy : AnointingLiturgyStructure
  duties : PastoralCareDuties
  godWillsBodilyHealingForSalvation : Bool
  personInFinalPassage : Bool
  deriving DecidableEq, Repr, BEq

/-- Essential verbal form validity across Roman (single formula) and Eastern rites. -/
def ExtendedAnointingConfig.hasProperForm (cfg : ExtendedAnointingConfig) : Bool :=
  cfg.kernelConfig.prayerOfFaithSpoken &&
  match cfg.rite with
  | .romanRite => cfg.singleRomanFormulaSaid
  | .easternRite => true

/--
Comprehensive validity predicate for Anointing of the Sick respecting both Roman
(`Sacram unctionem infirmorum`) and Eastern rite variations while reusing
`Kernel.SacramentalConfig.isValid` (thus enforcing bishop/priest-only ministry,
proper intention, living eligible recipient, and matching sacrament kind).
-/
def ExtendedAnointingConfig.isValidExtended (cfg : ExtendedAnointingConfig) : Bool :=
  (cfg.kernelConfig.baseConfig.sacrament == .anointingOfSick) &&
  cfg.kernelConfig.baseConfig.isValid &&
  cfg.kernelConfig.oilOfTheSickUsed &&
  cfg.oilOrigin.isValidOrigin &&
  cfg.oilBlessing.isLawfullyBlessed &&
  validBodyTargetForRite cfg.rite cfg.anointedTarget &&
  cfg.hasProperForm &&
  cfg.kernelConfig.subjectInGraveIllnessOrOldAge &&
  cfg.eligibility.isEligible &&
  cfg.trigger.isPermitted &&
  cfg.recipientState.isCapableSubject

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
Every valid Roman Rite configuration satisfies `Kernel.AnointingConfig.isValid` whenever
the Roman forehead-and-hands flag agrees with `anointedTarget`.
-/
theorem valid_extended_roman_implies_kernel_valid {cfg : ExtendedAnointingConfig}
    (hrite : cfg.rite = .romanRite)
    (hmatch : cfg.anointedTarget = .foreheadAndHands →
      cfg.kernelConfig.anointingForeheadAndHands = true)
    (hval : cfg.isValidExtended = true) :
    cfg.kernelConfig.isValid = true := by
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsac, hbv⟩, hoil⟩, _⟩, _⟩, htarget⟩, hform⟩, hsubj⟩, _⟩, _⟩, _⟩
  rw [hrite] at htarget
  have hfh_target : cfg.anointedTarget = .foreheadAndHands := by
    cases ht : cfg.anointedTarget
    · rfl
    · simp [ht, validBodyTargetForRite] at htarget
    · simp [ht, validBodyTargetForRite] at htarget
  have hfh : cfg.kernelConfig.anointingForeheadAndHands = true := hmatch hfh_target
  simp only [ExtendedAnointingConfig.hasProperForm, Bool.and_eq_true] at hform
  simp [AnointingConfig.isValid, hsac, hbv, hoil, hfh, hform.1, hsubj]

private theorem sacKind_beq_iff (a b : SacramentKind) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

private theorem minRole_beq_iff (a b : MinisterialRole) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Only bishops and priests can validly administer Anointing of the Sick.
-/
theorem extended_minister_bishop_or_priest {cfg : ExtendedAnointingConfig}
    (hval : cfg.isValidExtended = true) :
    cfg.kernelConfig.baseConfig.minister.role = .bishop ∨
    cfg.kernelConfig.baseConfig.minister.role = .priest := by
  simp only [ExtendedAnointingConfig.isValidExtended, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, Bool.and_eq_true, sacKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsac, ⟨⟨⟨⟨_, hmin⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rw [hsac] at hmin
  simp only [Bool.or_eq_true, minRole_beq_iff] at hmin
  exact hmin

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Neither deacons nor laypersons (or unbaptized individuals) can validly confer Anointing.
-/
theorem deacon_or_lay_cannot_anoint (cfg : ExtendedAnointingConfig)
    (hrole : cfg.kernelConfig.baseConfig.minister.role = .deacon ∨
      cfg.kernelConfig.baseConfig.minister.role = .layOrUnbaptized) :
    cfg.isValidExtended = false := by
  cases hv : cfg.isValidExtended with
  | false => rfl
  | true =>
    have hbp := extended_minister_bishop_or_priest hv
    rcases hrole with hd | hl <;> rcases hbp with hb | hp <;> simp_all

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
Anti-Donatist validity invariance lifted from `Kernel.valid_independent_of_minister_holiness`:
toggling the minister's personal state of grace leaves validity unchanged.
-/
theorem extended_valid_independent_of_minister_grace (cfg : ExtendedAnointingConfig) (g : Bool) :
    ({ cfg with kernelConfig := { cfg.kernelConfig with
        baseConfig := { cfg.kernelConfig.baseConfig with
          minister := { cfg.kernelConfig.baseConfig.minister with isInStateOfGrace := g } } } }
    ).isValidExtended = cfg.isValidExtended := by
  simp only [ExtendedAnointingConfig.isValidExtended, ExtendedAnointingConfig.hasProperForm]
  have h := valid_independent_of_minister_holiness cfg.kernelConfig.baseConfig g
  rw [h]

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Non-plant substances invalidate the matter of Anointing of the Sick.
-/
theorem non_plant_oil_invalid (cfg : ExtendedAnointingConfig)
    (h : cfg.oilOrigin = .nonPlantSubstance) :
    cfg.isValidExtended = false := by
  simp [ExtendedAnointingConfig.isValidExtended, h, OilBotanicalOrigin.isValidOrigin]

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Unblessed oil fails lawful blessing discipline; either episcopal blessing or necessary
presbyteral blessing satisfies the requirement.
-/
theorem oil_blessing_requirement (cfg : ExtendedAnointingConfig) :
    (cfg.oilBlessing = .unblessedOil → cfg.isValidExtended = false) ∧
    (cfg.oilBlessing = .blessedByBishop ∨ cfg.oilBlessing = .blessedByPresbyterInNecessity →
      cfg.oilBlessing.isLawfullyBlessed = true) := by
  constructor
  · intro hu
    simp [ExtendedAnointingConfig.isValidExtended, hu, AnointingOilBlessingSource.isLawfullyBlessed]
  · intro hb
    rcases hb with h1 | h2
    · simp [h1, AnointingOilBlessingSource.isLawfullyBlessed]
    · simp [h2, AnointingOilBlessingSource.isLawfullyBlessed]

/--
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Valid Roman Rite celebrations anoint forehead and hands and pronounce the single formula;
valid Eastern Rite celebrations may also anoint other parts of the body.
-/
theorem roman_and_eastern_anointing_sites {cfg : ExtendedAnointingConfig}
    (hval : cfg.isValidExtended = true) :
    (cfg.rite = .romanRite →
      cfg.anointedTarget = .foreheadAndHands ∧ cfg.singleRomanFormulaSaid = true) ∧
    (cfg.rite = .easternRite →
      cfg.anointedTarget = .foreheadAndHands ∨ cfg.anointedTarget = .otherBodyPartsEastern) := by
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, htarget⟩, hform⟩, _⟩, _⟩, _⟩, _⟩
  constructor
  · intro hr
    rw [hr] at htarget
    simp only [ExtendedAnointingConfig.hasProperForm, hr, Bool.and_eq_true] at hform
    cases ht : cfg.anointedTarget <;> simp [ht, validBodyTargetForRite] at htarget
    exact ⟨rfl, hform.2⟩
  · intro he
    rw [he] at htarget
    cases ht : cfg.anointedTarget <;> simp [ht, validBodyTargetForRite] at htarget
    · exact Or.inl rfl
    · exact Or.inr rfl

/--
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
Anointing is not confined to the final moment of dying: serious illness, upcoming major
surgery, and pronounced elderly frailty all qualify prior to immediate peril of death.
-/
theorem anointing_not_only_point_of_death :
    (AnointingEligibilityCondition.graveIllness.isEligible = true ∧
      AnointingEligibilityCondition.graveIllness.isImmediateDeathPeril = false) ∧
    (AnointingEligibilityCondition.priorToSeriousSurgery.isEligible = true ∧
      AnointingEligibilityCondition.priorToSeriousSurgery.isImmediateDeathPeril = false) ∧
    (AnointingEligibilityCondition.pronouncedElderlyFrailty.isEligible = true ∧
      AnointingEligibilityCondition.pronouncedElderlyFrailty.isImmediateDeathPeril = false) ∧
    AnointingEligibilityCondition.dangerOfDeathFromSickness.isImmediateDeathPeril = true ∧
    AnointingEligibilityCondition.dangerOfDeathFromOldAge.isImmediateDeathPeril = true ∧
    AnointingEligibilityCondition.minorPassingAilment.isEligible = false := by
  decide

/--
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
Repeatability governs recurring grave illness, worsening condition, upcoming serious
operation, and advancing elderly frailty, while ruling out routine unchanged repetition.
-/
theorem repeatability_rules_characterized :
    SacramentKind.anointingOfSick.isRepeatable = true ∧
    RepeatabilityTrigger.newGraveIllnessAfterRecovery.isPermitted = true ∧
    RepeatabilityTrigger.worseningWithinSameIllness.isPermitted = true ∧
    RepeatabilityTrigger.beforeMajorOperation.isPermitted = true ∧
    RepeatabilityTrigger.deepeningOldAgeWeakness.isPermitted = true ∧
    RepeatabilityTrigger.routineWithoutChange.isPermitted = false := by
  decide

/--
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
Lay community duties (encouragement, prayer, preparation) remain intact even while
ordained ministry is strictly required: fulfilling duties never substitutes for ordination.
-/
theorem community_duties_cannot_substitute_for_ordination (cfg : ExtendedAnointingConfig)
    (hduties : cfg.duties.allFulfilled = true)
    (hlay : cfg.kernelConfig.baseConfig.minister.role = .layOrUnbaptized) :
    cfg.duties.communitySurroundsWithPrayer = true ∧ cfg.isValidExtended = false := by
  simp only [PastoralCareDuties.allFulfilled, Bool.and_eq_true] at hduties
  exact ⟨hduties.2, deacon_or_lay_cannot_anoint cfg (Or.inr hlay)⟩

/--
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1518 span=0..282 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
An integral celebration unites repentance, Word, silent laying on of hands,
and epiclesis prayer across home, hospital, or church settings.
-/
theorem integral_liturgy_includes_word_and_epiclesis {cfg : ExtendedAnointingConfig}
    (hint : cfg.liturgy.isIntegral = true) :
    cfg.liturgy.isCommunalCelebration = true ∧
    cfg.liturgy.openedByActOfRepentance = true ∧
    cfg.liturgy.liturgyOfWordAwakensFaith = true ∧
    cfg.liturgy.silentLayingOnOfHands = true ∧
    cfg.liturgy.epiclesisPrayerInChurchFaith = true ∧
    (cfg.liturgy.setting = .familyHome ∨
      cfg.liturgy.setting = .hospital ∨
      cfg.liturgy.setting = .churchBuilding) := by
  simp only [AnointingLiturgyStructure.isIntegral, Bool.and_eq_true] at hint
  rcases hint with ⟨⟨⟨⟨⟨hcomm, hrep⟩, hword⟩, hhands⟩, hepi⟩, _⟩
  refine ⟨hcomm, hrep, hword, hhands, hepi, ?_⟩
  cases cfg.liturgy.setting <;> simp

/-! ## Section 4: Fivefold Effects, Ecclesial Grace, Final Journey & Viaticum -/

/--
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1521 span=0..392 register=R2_SACRAMENTAL
@provenance ccc_id=1522 span=0..502 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Structured outcome record capturing the special graces of Anointing of the Sick.
-/
structure AnointingEffectsOutcome where
  unitesWithChristsPassion : Bool
  goodForSelfAndWholeChurch : Bool
  strengthensPeaceAndCourage : Bool
  forgivesSinsIfUnableToConfess : Bool
  restoresHealthIfSalvationConducive : Bool
  preparesForFinalJourney : Bool
  completesPaschalConformity : Bool
  deriving DecidableEq, Repr, BEq

/--
Evaluates fruitful sacramental effects for an `ExtendedAnointingConfig`.
- Validity + good dispositions confer strengthening, Passion union, ecclesial fruit,
  and preparation for passing over.
- Sin forgiveness occurs when the recipient had unconfessed sins and could not obtain Penance.
- Bodily restoration depends on whether healing is conducive to the soul's salvation.
-/
def computeAnointingEffects (cfg : ExtendedAnointingConfig) : AnointingEffectsOutcome :=
  let fruitful := cfg.isValidExtended && cfg.recipientState.hasGoodDispositions
  { unitesWithChristsPassion := fruitful
    goodForSelfAndWholeChurch := fruitful
    strengthensPeaceAndCourage := fruitful
    forgivesSinsIfUnableToConfess :=
      fruitful && cfg.recipientState.hasUnconfessedSins && !cfg.recipientState.ableToObtainPenance
    restoresHealthIfSalvationConducive :=
      fruitful && cfg.godWillsBodilyHealingForSalvation
    preparesForFinalJourney := fruitful && (cfg.personInFinalPassage || cfg.eligibility.isEligible)
    completesPaschalConformity := fruitful }

/--
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1521 span=0..392 register=R2_SACRAMENTAL
@provenance ccc_id=1522 span=0..502 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
A valid and fruitfully disposed anointing confers Passion union (for personal and ecclesial
good), strengthening/peace/courage, Paschal conformity completion, and final-journey preparation.
-/
theorem fruitful_anointing_confers_core_effects {cfg : ExtendedAnointingConfig}
    (hval : cfg.isValidExtended = true)
    (hdisp : cfg.recipientState.hasGoodDispositions = true) :
    let eff := computeAnointingEffects cfg
    eff.unitesWithChristsPassion = true ∧
    eff.goodForSelfAndWholeChurch = true ∧
    eff.strengthensPeaceAndCourage = true ∧
    eff.preparesForFinalJourney = true ∧
    eff.completesPaschalConformity = true := by
  have helig : cfg.eligibility.isEligible = true := by
    simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hval
    exact hval.1.1.2
  simp [computeAnointingEffects, hval, hdisp, helig]

/--
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Forgiveness of sins through Anointing applies precisely when the valid, disposed recipient
had unconfessed sins and could not obtain absolution through Penance.
-/
theorem anointing_forgives_sins_iff_unable_to_confess {cfg : ExtendedAnointingConfig}
    (hval : cfg.isValidExtended = true)
    (hdisp : cfg.recipientState.hasGoodDispositions = true) :
    (computeAnointingEffects cfg).forgivesSinsIfUnableToConfess = true ↔
      cfg.recipientState.hasUnconfessedSins = true ∧
      cfg.recipientState.ableToObtainPenance = false := by
  simp [computeAnointingEffects, hval, hdisp, Bool.and_eq_true]

/--
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Bodily health restoration is conditional upon conduciveness to salvation rather than
unconditionally guaranteed by valid reception.
-/
theorem bodily_healing_conditional_on_salvation {cfg : ExtendedAnointingConfig}
    (hval : cfg.isValidExtended = true)
    (hdisp : cfg.recipientState.hasGoodDispositions = true) :
    (computeAnointingEffects cfg).restoresHealthIfSalvationConducive = true ↔
      cfg.godWillsBodilyHealingForSalvation = true := by
  simp [computeAnointingEffects, hval, hdisp]

/--
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
Sequence of the three holy anointings marking the whole Christian life:
Baptism (sealing new life), Confirmation (strengthening for combat), and
Anointing of the Sick (`sacramentumExeuntium`, fortifying the final struggles).
-/
structure PaschalAnointingArc where
  baptismSealedNewLife : Bool
  confirmationStrengthenedCombat : Bool
  anointingFortifiesFinalStruggles : Bool
  calledSacramentumExeuntium : Bool
  deriving DecidableEq, Repr, BEq

/-- Complete Paschal anointing arc (`CCC 1523`). -/
def PaschalAnointingArc.isComplete (a : PaschalAnointingArc) : Bool :=
  a.baptismSealedNewLife &&
  a.confirmationStrengthenedCombat &&
  a.anointingFortifiesFinalStruggles &&
  a.calledSacramentumExeuntium

/--
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
Eucharist received as *viaticum* at the threshold of eternal life: distinct from
Anointing itself, serving as the final sacrament of the earthly pilgrimage.
-/
structure ViaticumReception where
  sacrament : SacramentKind
  isForDepartingBeliever : Bool
  isSeedOfEternalLife : Bool
  isPowerOfResurrection : Bool
  lastSacramentOfEarthlyJourney : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check identifying valid Eucharist-as-viaticum (`CCC 1517, 1524`). -/
def ViaticumReception.isCanonicalViaticum (v : ViaticumReception) : Bool :=
  (v.sacrament == .eucharist) &&
  v.isForDepartingBeliever &&
  v.isSeedOfEternalLife &&
  v.isPowerOfResurrection &&
  v.lastSacramentOfEarthlyJourney

/--
@provenance ccc_id=1517 span=0..626 register=R2_SACRAMENTAL
@provenance ccc_id=1524 span=0..623 register=R2_SACRAMENTAL
Canonical viaticum is necessarily the Eucharist (never Anointing) and is the final
sacrament of the earthly journey.
-/
theorem viaticum_is_eucharist_last_sacrament {v : ViaticumReception}
    (h : v.isCanonicalViaticum = true) :
    v.sacrament = .eucharist ∧
    v.sacrament ≠ .anointingOfSick ∧
    v.isSeedOfEternalLife = true ∧
    v.isPowerOfResurrection = true ∧
    v.lastSacramentOfEarthlyJourney = true := by
  simp only [ViaticumReception.isCanonicalViaticum, Bool.and_eq_true, sacKind_beq_iff] at h
  rcases h with ⟨⟨⟨⟨hs, _⟩, hseed⟩, hres⟩, hlast⟩
  refine ⟨hs, ?_, hseed, hres, hlast⟩
  rw [hs]; intro heq; cases heq

/-! ## Section 5: Non-Vacuous `R4_PASTORAL` Anchors (`CCC 1500, 1501, 1502, 1503, 1505, 1508`) -/

/--
@provenance ccc_id=1500 span=0..214 register=R4_PASTORAL
Structural anchor for `CCC 1500` (human finitude and limitation experienced in illness).
-/
def pastoralAnchor_1500 : PastoralAnchor :=
  { node := p2Chunk08[34]'(by decide)
    span := { cccId := 1500, spanStart := 0, spanEnd := 214, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1501 span=0..293 register=R4_PASTORAL
Structural anchor for `CCC 1501` (spiritual crisis and potential return to God in sickness).
-/
def pastoralAnchor_1501 : PastoralAnchor :=
  { node := p2Chunk08[35]'(by decide)
    span := { cccId := 1501, spanStart := 0, spanEnd := 293, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
Structural anchor for `CCC 1502` (Old Testament lament, forgiveness, and prophetic promise).
-/
def pastoralAnchor_1502 : PastoralAnchor :=
  { node := p2Chunk08[36]'(by decide)
    span := { cccId := 1502, spanStart := 0, spanEnd := 664, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
Typological prefiguration anchor linking Old Testament prophetic healing to New Covenant fulfillment.
-/
def typological_1502 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1502
    figureKind := .petitionaryPrayer
    fulfillmentCccIds := [1505, 1520, 1521]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1502 span=0..664 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 1502` backed by verified Scripture footnotes.
-/
def prayerAnchor_1502 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1502
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1503 span=0..685 register=R4_PASTORAL
Structural anchor for `CCC 1503` (Christ's compassion and holistic healing ministry).
-/
def pastoralAnchor_1503 : PastoralAnchor :=
  { node := p2Chunk08[37]'(by decide)
    span := { cccId := 1503, spanStart := 0, spanEnd := 685, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1503 span=0..685 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 1503` backed by verified Scripture footnotes.
-/
def prayerAnchor_1503 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1503
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
Structural anchor for `CCC 1505` (bearing human infirmities and Passover transformation of suffering).
-/
def pastoralAnchor_1505 : PastoralAnchor :=
  { node := p2Chunk08[39]'(by decide)
    span := { cccId := 1505, spanStart := 0, spanEnd := 661, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
Typological fulfillment anchor connecting Christ's cross to redemptive participation in `1521..1524`.
-/
def typological_1505 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1505
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1521, 1523, 1524]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1505 span=0..661 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 1505` backed by verified Scripture footnotes.
-/
def prayerAnchor_1505 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1505
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1508 span=0..492 register=R4_PASTORAL
Structural anchor for `CCC 1508` (healing charism, sufficiency of grace in weakness, ecclesial offering).
-/
def pastoralAnchor_1508 : PastoralAnchor :=
  { node := p2Chunk08[42]'(by decide)
    span := { cccId := 1508, spanStart := 0, spanEnd := 492, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1508 span=0..492 register=R4_PASTORAL
Scriptural prayer anchor for `CCC 1508` backed by verified Scripture footnotes.
-/
def prayerAnchor_1508 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1508
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- Collection of all six `R4_PASTORAL` structural anchors in `P2_11_AnointingOfTheSick`. -/
def allPastoralAnchors_P2_11 : List PastoralAnchor :=
  [pastoralAnchor_1500, pastoralAnchor_1501, pastoralAnchor_1502,
   pastoralAnchor_1503, pastoralAnchor_1505, pastoralAnchor_1508]

/-- All six `R4_PASTORAL` paragraphs have bounded, ID-matched, valid structural anchors. -/
theorem allPastoralAnchors_P2_11_verified :
    allPastoralAnchors_P2_11.length = 6 ∧
    (∀ pa ∈ allPastoralAnchors_P2_11,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.span.cccId = pa.node.cccId) := by
  refine ⟨rfl, ?_⟩
  intro pa hmem
  exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
    pa.span_bounded.1, pa.span_bounded.2, pa.matches_node_id⟩

/-- Explicit check of the exact paragraph IDs covered by the six pastoral anchors. -/
theorem allPastoralAnchors_P2_11_ids :
    allPastoralAnchors_P2_11.map (fun pa => pa.node.cccId) =
      [1500, 1501, 1502, 1503, 1505, 1508] := rfl

/-! ## Section 6: *In Brief* Block `B42` (`CCC 1526..1532`) & Typed Bridge Premises -/

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
Structural confirmation that `inBriefBlock_42` matches `P2_11_AnointingOfTheSick`.
-/
theorem inBriefBlock_42_structure_verified :
    inBriefBlock_42.blockId = "B42" ∧
    inBriefBlock_42.pillar = 2 ∧
    inBriefBlock_42.inBriefIds = [1526, 1527, 1528, 1529, 1530, 1531, 1532] ∧
    blockValid inBriefBlock_42 = true :=
  ⟨rfl, rfl, rfl, inBriefBlock_42_valid⟩

/-- Typed bridge premise for `CCC 1526`: canonical identification of apostolic presbyters with ordained priests. -/
structure Bridge_IB1526 where
  presbytersEquatedWithOrdainedPriests : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
Entailment of *In Brief* `1526` (apostolic prayer-and-oil rite from James 5:14-15) from body `1510`.
-/
theorem inBrief_1526_entailed {m : ApostolicInstitutionModel} {b : Bridge_IB1526}
    (hm : m.isComplete = true)
    (hb : b.presbytersEquatedWithOrdainedPriests = true) :
    m.attestedByJamesPresbytersRite = true ∧
    m.institutedByChristTrueSacrament = true ∧
    b.presbytersEquatedWithOrdainedPriests = true := by
  have h := apostolic_institution_entails_sacrament hm
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2, hb⟩

/-- Typed bridge premise for `CCC 1527`: teleological summary linking purpose to the first grace of `1520`. -/
structure Bridge_IB1527 where
  purposeSummarizedAsSpecialGrace : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
Entailment of *In Brief* `1527` (special grace for grave illness or old age) from body `1514, 1520`.
-/
theorem inBrief_1527_entailed {cfg : ExtendedAnointingConfig} {b : Bridge_IB1527}
    (hval : cfg.isValidExtended = true)
    (hdisp : cfg.recipientState.hasGoodDispositions = true)
    (hb : b.purposeSummarizedAsSpecialGrace = true) :
    cfg.eligibility.isEligible = true ∧
    (computeAnointingEffects cfg).strengthensPeaceAndCourage = true ∧
    b.purposeSummarizedAsSpecialGrace = true := by
  have heff := fruitful_anointing_confers_core_effects hval hdisp
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hval
  exact ⟨hval.1.1.2, heff.2.2.1, hb⟩

/-- Typed bridge premise for `CCC 1528`: canonical equivalence between fitting time and danger of death. -/
structure Bridge_IB1528 where
  dangerOfDeathSufficientForFittingTime : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
Entailment of *In Brief* `1528` (proper time at onset of danger of death) from body `1514`.
-/
theorem inBrief_1528_entailed {cond : AnointingEligibilityCondition} {b : Bridge_IB1528}
    (hdanger : cond.isImmediateDeathPeril = true)
    (hb : b.dangerOfDeathSufficientForFittingTime = true) :
    cond.isEligible = true ∧ b.dangerOfDeathSufficientForFittingTime = true := by
  cases cond <;> simp [AnointingEligibilityCondition.isImmediateDeathPeril] at hdanger
  · exact ⟨rfl, hb⟩
  · exact ⟨rfl, hb⟩

/-- Typed bridge premise for `CCC 1529`: omission of surgical/elderly examples preserves core repeatability. -/
structure Bridge_IB1529 where
  recurrenceAndWorseningCoverCoreCases : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1529 span=0..146 register=R2_SACRAMENTAL
Entailment of *In Brief* `1529` (repeatability upon new serious illness or worsening) from body `1515`.
-/
theorem inBrief_1529_entailed {b : Bridge_IB1529}
    (hb : b.recurrenceAndWorseningCoverCoreCases = true) :
    SacramentKind.anointingOfSick.isRepeatable = true ∧
    RepeatabilityTrigger.newGraveIllnessAfterRecovery.isPermitted = true ∧
    RepeatabilityTrigger.worseningWithinSameIllness.isPermitted = true ∧
    b.recurrenceAndWorseningCoverCoreCases = true :=
  ⟨rfl, rfl, rfl, hb⟩

/-- Typed bridge premise for `CCC 1530`: canonical necessity permission allowing the celebrating presbyter to bless oil. -/
structure Bridge_IB1530 where
  necessityPermitsPresbyterOilBlessing : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
Entailment of *In Brief* `1530` (bishops/priests only; episcopal or necessary presbyteral oil blessing).
-/
theorem inBrief_1530_entailed {cfg : ExtendedAnointingConfig} {b : Bridge_IB1530}
    (hval : cfg.isValidExtended = true)
    (hb : b.necessityPermitsPresbyterOilBlessing = true) :
    (cfg.kernelConfig.baseConfig.minister.role = .bishop ∨
      cfg.kernelConfig.baseConfig.minister.role = .priest) ∧
    cfg.oilBlessing.isLawfullyBlessed = true ∧
    b.necessityPermitsPresbyterOilBlessing = true := by
  have hmin := extended_minister_bishop_or_priest hval
  simp only [ExtendedAnointingConfig.isValidExtended, Bool.and_eq_true] at hval
  exact ⟨hmin, hval.1.1.1.1.1.1.2, hb⟩

/-- Typed bridge premise for `CCC 1531`: canonical equivalence of Eastern body-part anointing variations. -/
structure Bridge_IB1531 where
  easternRiteBodyVariantsLegitimate : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
Entailment of *In Brief* `1531` (essential anointing of forehead/hands or Eastern variants with prayer).
-/
theorem inBrief_1531_entailed {cfg : ExtendedAnointingConfig} {b : Bridge_IB1531}
    (hval : cfg.isValidExtended = true)
    (hb : b.easternRiteBodyVariantsLegitimate = true) :
    validBodyTargetForRite cfg.rite cfg.anointedTarget = true ∧
    cfg.kernelConfig.prayerOfFaithSpoken = true ∧
    b.easternRiteBodyVariantsLegitimate = true := by
  simp only [ExtendedAnointingConfig.isValidExtended,
    ExtendedAnointingConfig.hasProperForm, Bool.and_eq_true] at hval
  exact ⟨hval.1.1.1.1.1.2, hval.1.1.1.1.2.1, hb⟩

/-- Typed bridge premise for `CCC 1532`: fivefold effects bundle synthesizing `1520..1523` with inability-to-confess clause. -/
structure Bridge_IB1532 where
  forgivenessClauseExplicitlyConditionsOnPenanceInability : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
Entailment of *In Brief* `1532` (fivefold effects of special grace) from body `1520..1523`.
-/
theorem inBrief_1532_entailed {cfg : ExtendedAnointingConfig} {b : Bridge_IB1532}
    (hval : cfg.isValidExtended = true)
    (hdisp : cfg.recipientState.hasGoodDispositions = true)
    (hb : b.forgivenessClauseExplicitlyConditionsOnPenanceInability = true) :
    let eff := computeAnointingEffects cfg
    eff.unitesWithChristsPassion = true ∧
    eff.goodForSelfAndWholeChurch = true ∧
    eff.strengthensPeaceAndCourage = true ∧
    (eff.forgivesSinsIfUnableToConfess = true ↔
      cfg.recipientState.hasUnconfessedSins = true ∧
      cfg.recipientState.ableToObtainPenance = false) ∧
    (eff.restoresHealthIfSalvationConducive = true ↔
      cfg.godWillsBodilyHealingForSalvation = true) ∧
    eff.preparesForFinalJourney = true ∧
    b.forgivenessClauseExplicitlyConditionsOnPenanceInability = true := by
  have hcore := fruitful_anointing_confers_core_effects hval hdisp
  have hsin := anointing_forgives_sins_iff_unable_to_confess hval hdisp
  have hheal := bodily_healing_conditional_on_salvation hval hdisp
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hsin, hheal, hcore.2.2.2.1, hb⟩

/-! ## Section 7: Constructive Non-`Unit` Witnesses & Provenance Registry -/

private def sampleChurchIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "anointSick"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def sampleBaseConfig (role : MinisterialRole) (inGrace : Bool) : SacramentalConfig :=
  { sacrament := .anointingOfSick
    matter := { kind := .anointingOfSick, isProperMatter := true, physicalSign := "oliveOil" }
    form := { kind := .anointingOfSick, isProperForm := true, trinitarianInvocation := false }
    minister :=
      { role := role
        isInStateOfGrace := inGrace
        hasCanonicalJurisdictionOrNecessity := true }
    intention := sampleChurchIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-- Valid Roman Rite witness: priest anointing forehead and hands prior to serious surgery. -/
def witnessAnointingRomanOrdinary : ExtendedAnointingConfig :=
  { kernelConfig :=
      { baseConfig := sampleBaseConfig .priest true
        oilOfTheSickUsed := true
        anointingForeheadAndHands := true
        prayerOfFaithSpoken := true
        subjectInGraveIllnessOrOldAge := true
        forgivesSinsIfNecessary := false
        givesStrengthAndPeace := true
        unitesWithPassion := true }
    rite := .romanRite
    oilOrigin := .oliveOil
    oilBlessing := .blessedByBishop
    anointedTarget := .foreheadAndHands
    singleRomanFormulaSaid := true
    eligibility := .priorToSeriousSurgery
    trigger := .beforeMajorOperation
    recipientState :=
      { isLivingHuman := true
        isBaptized := true
        hasBaptismalCharacter := true
        hasSanctifyingGrace := true
        hasUnconfessedSins := false
        ableToObtainPenance := true
        hasGoodDispositions := true }
    liturgy :=
      { setting := .hospital
        isCommunalCelebration := true
        forGroupPossible := false
        celebratedWithinEucharistFitting := true
        precededByPenanceIfSuggested := true
        openedByActOfRepentance := true
        liturgyOfWordAwakensFaith := true
        silentLayingOnOfHands := true
        epiclesisPrayerInChurchFaith := true
        oilBlessedByBishopIfPossible := true }
    duties :=
      { pastorsInstructOnBenefits := true
        faithfulEncourageCallingPriest := true
        sickPrepareWithGoodDispositions := true
        communitySurroundsWithPrayer := true }
    godWillsBodilyHealingForSalvation := true
    personInFinalPassage := false }

/--
Valid Eastern Rite witness: bishop anointing other body parts in danger of death from old age,
with a baptized recipient lacking sanctifying grace and unable to confess via Penance.
-/
def witnessAnointingEasternDanger : ExtendedAnointingConfig :=
  { kernelConfig :=
      { baseConfig := sampleBaseConfig .bishop false
        oilOfTheSickUsed := true
        anointingForeheadAndHands := false
        prayerOfFaithSpoken := true
        subjectInGraveIllnessOrOldAge := true
        forgivesSinsIfNecessary := true
        givesStrengthAndPeace := true
        unitesWithPassion := true }
    rite := .easternRite
    oilOrigin := .otherPlantOil
    oilBlessing := .blessedByPresbyterInNecessity
    anointedTarget := .otherBodyPartsEastern
    singleRomanFormulaSaid := false
    eligibility := .dangerOfDeathFromOldAge
    trigger := .deepeningOldAgeWeakness
    recipientState :=
      { isLivingHuman := true
        isBaptized := true
        hasBaptismalCharacter := true
        hasSanctifyingGrace := false
        hasUnconfessedSins := true
        ableToObtainPenance := false
        hasGoodDispositions := true }
    liturgy :=
      { setting := .familyHome
        isCommunalCelebration := true
        forGroupPossible := false
        celebratedWithinEucharistFitting := true
        precededByPenanceIfSuggested := false
        openedByActOfRepentance := true
        liturgyOfWordAwakensFaith := true
        silentLayingOnOfHands := true
        epiclesisPrayerInChurchFaith := true
        oilBlessedByBishopIfPossible := true }
    duties :=
      { pastorsInstructOnBenefits := true
        faithfulEncourageCallingPriest := true
        sickPrepareWithGoodDispositions := true
        communitySurroundsWithPrayer := true }
    godWillsBodilyHealingForSalvation := false
    personInFinalPassage := true }

/--
Both witnesses are valid, distinct, exercise both rites and ministerial roles,
and illustrate conditional sin forgiveness and conditional bodily healing.
-/
theorem witnessAnointing_both_valid_and_distinct :
    witnessAnointingRomanOrdinary.isValidExtended = true ∧
    witnessAnointingEasternDanger.isValidExtended = true ∧
    witnessAnointingRomanOrdinary ≠ witnessAnointingEasternDanger ∧
    (computeAnointingEffects witnessAnointingRomanOrdinary).restoresHealthIfSalvationConducive = true ∧
    (computeAnointingEffects witnessAnointingRomanOrdinary).forgivesSinsIfUnableToConfess = false ∧
    (computeAnointingEffects witnessAnointingEasternDanger).restoresHealthIfSalvationConducive = false ∧
    (computeAnointingEffects witnessAnointingEasternDanger).forgivesSinsIfUnableToConfess = true := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro h
  have := congrArg ExtendedAnointingConfig.rite h
  cases this

/-- Complete provenance registry covering all 34 unique paragraphs (`CCC 1499..1532`). -/
def provenanceSpans_P2_11 : List ProvenanceSpan := [
  { cccId := 1499, spanStart := 0, spanEnd := 329, register := .R2_SACRAMENTAL },
  { cccId := 1500, spanStart := 0, spanEnd := 214, register := .R4_PASTORAL },
  { cccId := 1501, spanStart := 0, spanEnd := 293, register := .R4_PASTORAL },
  { cccId := 1502, spanStart := 0, spanEnd := 664, register := .R4_PASTORAL },
  { cccId := 1503, spanStart := 0, spanEnd := 685, register := .R4_PASTORAL },
  { cccId := 1504, spanStart := 0, spanEnd := 278, register := .R2_SACRAMENTAL },
  { cccId := 1505, spanStart := 0, spanEnd := 661, register := .R4_PASTORAL },
  { cccId := 1506, spanStart := 0, spanEnd := 424, register := .R2_SACRAMENTAL },
  { cccId := 1507, spanStart := 0, spanEnd := 274, register := .R2_SACRAMENTAL },
  { cccId := 1508, spanStart := 0, spanEnd := 492, register := .R4_PASTORAL },
  { cccId := 1509, spanStart := 0, spanEnd := 484, register := .R2_SACRAMENTAL },
  { cccId := 1510, spanStart := 0, spanEnd := 440, register := .R2_SACRAMENTAL },
  { cccId := 1511, spanStart := 0, spanEnd := 428, register := .R2_SACRAMENTAL },
  { cccId := 1512, spanStart := 0, spanEnd := 486, register := .R2_SACRAMENTAL },
  { cccId := 1513, spanStart := 0, spanEnd := 554, register := .R2_SACRAMENTAL },
  { cccId := 1514, spanStart := 0, spanEnd := 273, register := .R2_SACRAMENTAL },
  { cccId := 1515, spanStart := 0, spanEnd := 398, register := .R2_SACRAMENTAL },
  { cccId := 1516, spanStart := 0, spanEnd := 489, register := .R2_SACRAMENTAL },
  { cccId := 1517, spanStart := 0, spanEnd := 626, register := .R2_SACRAMENTAL },
  { cccId := 1518, spanStart := 0, spanEnd := 282, register := .R2_SACRAMENTAL },
  { cccId := 1519, spanStart := 0, spanEnd := 390, register := .R2_SACRAMENTAL },
  { cccId := 1520, spanStart := 0, spanEnd := 635, register := .R2_SACRAMENTAL },
  { cccId := 1521, spanStart := 0, spanEnd := 392, register := .R2_SACRAMENTAL },
  { cccId := 1522, spanStart := 0, spanEnd := 502, register := .R2_SACRAMENTAL },
  { cccId := 1523, spanStart := 0, spanEnd := 747, register := .R2_SACRAMENTAL },
  { cccId := 1524, spanStart := 0, spanEnd := 623, register := .R2_SACRAMENTAL },
  { cccId := 1525, spanStart := 0, spanEnd := 378, register := .R2_SACRAMENTAL },
  { cccId := 1526, spanStart := 0, spanEnd := 292, register := .R2_SACRAMENTAL },
  { cccId := 1527, spanStart := 0, spanEnd := 192, register := .R2_SACRAMENTAL },
  { cccId := 1528, spanStart := 0, spanEnd := 152, register := .R2_SACRAMENTAL },
  { cccId := 1529, spanStart := 0, spanEnd := 146, register := .R2_SACRAMENTAL },
  { cccId := 1530, spanStart := 0, spanEnd := 177, register := .R2_SACRAMENTAL },
  { cccId := 1531, spanStart := 0, spanEnd := 322, register := .R2_SACRAMENTAL },
  { cccId := 1532, spanStart := 0, spanEnd := 538, register := .R2_SACRAMENTAL }
]

/-- Exactly 34 unique paragraphs are covered inside Pillar 2 (`1499..1532`). -/
theorem provenanceSpans_P2_11_count : provenanceSpans_P2_11.length = 34 := rfl

theorem provenanceSpans_P2_11_nodup : (provenanceSpans_P2_11.map (·.cccId)).Nodup := by
  decide

theorem provenanceSpans_P2_11_all_pillar2 :
    provenanceSpans_P2_11.all (fun s => inRangeForPillar 2 s.cccId) = true := by
  decide

/-- Every provenance span in `P2_11` matches its exact `ParagraphNode` bounds and register. -/
theorem provenanceSpans_P2_11_fit_nodes :
    provenanceSpans_P2_11.all (fun s =>
      (p2Chunk08 ++ p2Chunk09).any (fun n => s.fitsNode n)) = true := by
  decide

end FormalCCC.BlindA.Pillar2.AnointingOfTheSick
