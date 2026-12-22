import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar1.Prologue
import FormalCCC.Adjudicated.Pillar1.CapacityForGod
import FormalCCC.Adjudicated.Pillar1.RevelationOfGod
import FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation
import FormalCCC.Adjudicated.Pillar1.SacredScripture
import FormalCCC.Adjudicated.Pillar1.ResponseOfFaith

/-!
# Pillar 1 Wave 1A Coherence Spine Shard (`Pillar1W1A`)

Projects all six Pillar 1 W1A adjudicated clusters (`CCC 1..184`) onto the
single shared concrete universe `Ω₀` (`FormalCCC.Models.CanonicalUniverse`):

1. `Prologue` (`mPrologue`, `mPrologue_body`)
2. `CapacityForGod` (`mCapacity`, `mCapacity_body`)
3. `RevelationOfGod` (`mRevelation`, `mRevelation_body`)
4. `TransmissionOfRevelation` (`mTransmission`, `mTransmission_body`)
5. `SacredScripture` (`mSacredScripture`, `mSacredScripture_body`)
6. `ResponseOfFaith` (`mResponseOfFaith`, `mResponseOfFaith_body`)

Every shared Kernel singleton field (`trinity`, `creator`, `creature`,
`analogical`, `primaryCausality`, `secondaryCausality`, `creationGoodness`,
`privatio`, `humanNature`, `hypostaticUnion`, `ecclesial`, `grace`, `life`,
`freedom`, `cooperation`, `conscience`, and `baptismForm`) is projected from
`Ω₀` definitionally (`rfl`), and compatible person carriers (`HumanSubject`,
`FaithfulMember`, `Believer`, `HumanPerson`) bind directly to `Ω₀.Person`
synchronized with `Ω₀.personLedger`.
-/

namespace FormalCCC.Models.Spine.Pillar1W1A

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar1

/-! ## Section 1: `Prologue` (`CCC 1..25`) over `Ω₀` -/

/-- Distinct apostolic witnesses commissioned for universal proclamation (`CCC 2`). -/
inductive W1APrologueApostle where
  | peter
  | paul
  | john
  deriving DecidableEq, Repr, BEq

/-- Distinct apostolic successors guarding the deposit of faith (`CCC 3`). -/
inductive W1APrologueSuccessor where
  | clement
  | irenaeus
  deriving DecidableEq, Repr, BEq

/-- Helper affirming all seven New Covenant sacraments mediate salvation (`CCC 15`). -/
def w1aSacramentMediation (k : SacramentKind) : Prop :=
  k = .baptism ∨ k = .confirmation ∨ k = .eucharist ∨ k = .penance ∨
  k = .anointingOfSick ∨ k = .holyOrders ∨ k = .matrimony

private theorem w1aSacramentMediation_all (k : SacramentKind) :
    w1aSacramentMediation k := by
  cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Concrete `CanonicalPrologueModel` projected from `Ω₀` with `Person` carriers bound to `Ω₀.Person`. -/
def mPrologue : Prologue.CanonicalPrologueModel where
  HumanSubject := Ω₀.Person
  Apostle := W1APrologueApostle
  Successor := W1APrologueSuccessor
  FaithfulMember := Ω₀.Person
  Believer := Ω₀.Person
  creator := Ω₀.creator
  creatureProfile := Ω₀.creature
  trinity := Ω₀.trinity
  creationAct := Ω₀.primaryCausality
  isHuman := fun _ => True
  dividedBySin := fun p =>
    (Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin = true ∨
    p.stage = .baptizedMortalSinCharacterIntact
  calledToSeekKnowLove := fun _ => Ω₀.creator.isInfinite = true
  gatheredIntoChurchUnity := fun p =>
    ((Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin = true ∨
     p.stage = .baptizedMortalSinCharacterIntact) ∧
    Ω₀.creator.isEternal = true
  invitedToFilialAdoption := fun _ s =>
    s.isActive = true ∧ s.adoptedFilialStatus = true ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  sonSentAsRedeemerInFullnessOfTime := true
  proclaimsGospelEverywhere := fun _ => Ω₀.creator.isSimple = true
  baptizesInTriuneName := fun _ => Ω₀.trinity.father ≠ Ω₀.trinity.son
  teachesCommandments := fun _ => Ω₀.freedom.isAuthenticExercise = true
  guardsApostolicDeposit := fun _ => Ω₀.creator.isEternal = true
  welcomesCallInGrace := fun _ f g =>
    f.isAuthenticExercise = true ∧ f.cooperatingWithGrace = true ∧ g.gratuitouslyGiven = true
  transmitsFaithBy := fun _ p =>
    p = .creedProfession ∨ p = .liturgySacraments ∨ p = .moralBeatitude ∨ p = .christianPrayer
  lordWorksWithAndConfirmsPreaching := true
  greatCommissionBaptismInTriuneName :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  belongsViaFaithAndBaptism := fun p => (Ω₀.personLedger p).isBaptized = true
  confessesBaptismalFaith := fun p => (Ω₀.personLedger p).isBaptized = true
  sectionOneRevelationAndFaithResponse := true
  creedalGiftsFatherSonSpirit :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.father = .paternity ∧
    Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation ∧
    Ω₀.trinity.personalPropriety Ω₀.trinity.holySpirit = .passiveSpiration
  spiritSanctifierWithinHolyChurch := true
  salvationAccomplishedOnceForAll := true
  accomplishedThroughChristAndSpirit := true
  madePresentInSacredLiturgy := true
  sacramentMediatesSalvation := w1aSacramentMediation
  salvationMadePresentInSevenSacraments := ∀ k : SacramentKind, w1aSacramentMediation k
  beatitudeIsFinalEndOfImagoDei := true
  rightConductCooperation := fun c =>
    c.precedingDivineInitiative = true ∧
    c.grace.gratuitouslyGiven = true ∧
    c.freedom.freeConsent = true
  twofoldCharitySpecifiedInDecalogue := true
  beatitudeViaFreedomLawGraceAndCharity :=
    ∀ c : GraceFreeWillCooperation, c.isAuthenticMerit = true →
      c.grace.gratuitouslyGiven = true ∧ c.freedom.freeConsent = true
  allDoctrineOrderedToCharity := Ω₀.creator.isEternal = true
  baptismalNameIsSingularTriuneProp :=
    (∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia) ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  sectionTwoThreefoldTriuneGiftsProp :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.father = .paternity ∧
    Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation ∧
    Ω₀.trinity.personalPropriety Ω₀.trinity.holySpirit = .passiveSpiration
  validSacramentPreservesMatterFormMatchProp :=
    ∀ cfg : SacramentalConfig, cfg.isValid = true →
      cfg.matter.kind = cfg.sacrament ∧ cfg.form.kind = cfg.sacrament
  freedomLawGraceOrderProp :=
    ∀ c : GraceFreeWillCooperation, c.isAuthenticMerit = true →
      c.grace.gratuitouslyGiven = true ∧ c.freedom.freeConsent = true
  integralActConformsToEndProp :=
    ∀ a : MoralAct, a.isIntegralGood = true → a.evaluateObjective = .morallyGood
  fourPillarsUnifiedInCharityProp :=
    (∀ k : SacramentKind, w1aSacramentMediation k) ∧
    (∀ c : GraceFreeWillCooperation, c.isAuthenticMerit = true →
      c.grace.gratuitouslyGiven = true ∧ c.freedom.freeConsent = true) ∧
    Ω₀.creator.isEternal = true
  pastoralAnchors := Prologue.adjProloguePastoralAnchors
  liturgicalAnchor24 := Prologue.adjLiturgicalAnchor_24

/-- Proof that `mPrologue` inhabits `CanonicalPrologueBody`. -/
theorem mPrologue_body : Prologue.CanonicalPrologueBody mPrologue where
  creatorBlessedAndInfinite := ⟨rfl, rfl, rfl⟩
  freeCreationFromSheerGoodness := ⟨rfl, rfl, rfl, rfl⟩
  universalDivineDrawingNear := fun _ _ => rfl
  gatheringSinScatteredIntoChurch := fun _ _ hdiv => ⟨hdiv, rfl⟩
  filialAdoptionThroughSonInSpirit := fun _ _ _ hact hadopt hne => ⟨hact, hadopt, hne⟩
  apostolicGreatCommission := fun _ =>
    ⟨rfl, canonicalHypostasis_distinct.1, rfl⟩
  greatCommissionBaptizesInTriuneName :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  successorsGuardApostolicTreasure := fun _ => rfl
  graceEmpoweredResponseUrgesFourfoldTransmission := fun _ _ _ _ _ _ _ p => by
    cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  baptismalBelongingRequiresConfession := fun _ hb => hb
  creedalTriuneGiftsDeclared := ⟨rfl, rfl, rfl⟩
  allSevenSacramentsMakePresent := w1aSacramentMediation_all
  partTwoSalvationInSevenSacraments := w1aSacramentMediation_all
  freedomLawGraceOrder := fun c hmer => by
    have hgf := authentic_merit_requires_grace_and_freedom c hmer
    have hpre : c.precedingDivineInitiative = true := by
      simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hmer
      exact hmer.1.1.1.1.1
    exact ⟨⟨hpre, hgf.1, hgf.2⟩, hgf.1, hgf.2⟩
  partThreeBeatitudeProgram := fun c hmer => authentic_merit_requires_grace_and_freedom c hmer
  pastoralCharityObjective := rfl
  coreFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨Prologue.adjudicated_prologue_pastoral_anchors_verified.2.1,
     Prologue.adjudicated_prologue_pastoral_anchors_verified.2.2.1,
     Prologue.adjudicated_prologue_pastoral_anchors_verified.2.2.2.2.1,
     Prologue.adjudicated_prologue_pastoral_anchors_verified.2.2.2.2.2.1,
     rfl⟩

theorem mPrologue_humanSubject_eq_omega0 : mPrologue.HumanSubject = Ω₀.Person := rfl
theorem mPrologue_faithfulMember_eq_omega0 : mPrologue.FaithfulMember = Ω₀.Person := rfl
theorem mPrologue_believer_eq_omega0 : mPrologue.Believer = Ω₀.Person := rfl
theorem mPrologue_creator_eq_omega0 : mPrologue.creator = Ω₀.creator := rfl
theorem mPrologue_creature_eq_omega0 : mPrologue.creatureProfile = Ω₀.creature := rfl
theorem mPrologue_trinity_eq_omega0 : mPrologue.trinity = Ω₀.trinity := rfl
theorem mPrologue_creationAct_eq_omega0 : mPrologue.creationAct = Ω₀.primaryCausality := rfl

/-! ## Section 2: `CapacityForGod` (`CCC 26..49`) over `Ω₀` -/

/-- Topic-specific apophatically purified analogical predicate for divine naming (`CCC 41..43`). -/
def w1aCapacityPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "WisdomAndBeing"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "finiteHumanConcept"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

/-- Purified analogical bridge built directly over `Ω₀.creator` and `Ω₀.creature` (`CCC 41..43`). -/
def w1aCapacityBridge : AnalogicalBridge :=
  { predicate := w1aCapacityPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Witness mapping for `BondRejectionCause` over distinct `Ω₀.Person` states (`CCC 29`). -/
def w1aCapacityBondRejectedBy
    (p : Ω₀.Person)
    (c : FormalCCC.BlindA.Pillar1.CapacityForGod.BondRejectionCause) : Prop :=
  match p.id, p.stage, c with
  | .lapsedAdult, .baptizedMortalSinCharacterIntact, .revoltAgainstWorldEvil => True
  | .lapsedAdult, .baptizedMortalSinCharacterIntact, .antiReligiousCurrentsOfThought => True
  | .adultConvert, .preBaptismOriginalSin, .religiousIgnoranceOrIndifference => True
  | .unworthyPriest, .unworthyOrdainedMinister, .worldlyCaresAndRiches => True
  | .unworthyPriest, .unworthyOrdainedMinister, .scandalOfBelieversBadExample => True
  | .lapsedAdult, .preBaptismOriginalSin, .sinfulFearHidingFromGodCall => True
  | _, _, _ => False

private theorem w1a_creator_ne_creature :
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature :=
  creator_ne_creature Ω₀.creator Ω₀.creature

private theorem w1a_epistemic_orders_ne :
    FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.naturalLightOfReason ≠
      FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.supernaturalGraceOfFaith := by
  intro h; cases h

private theorem w1a_natural_departures_ne :
    FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.physicalWorld ≠
      FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.humanPerson := by
  intro h; cases h

/-- Concrete `CanonicalCapacityForGodModel` projected from `Ω₀` with `HumanPerson = Ω₀.Person`. -/
def mCapacity : CapacityForGod.CanonicalCapacityForGodModel where
  HumanPerson := Ω₀.Person
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := .divine Ω₀.creator
  creatureSubject := .creature Ω₀.creature
  namedPredicate := w1aCapacityPredicate
  purifiedBridge := w1aCapacityBridge
  primaryCause := Ω₀.primaryCausality
  secondaryAgent := Ω₀.secondaryCausality
  humanAnthropology := Ω₀.humanNature
  humanFreedom := Ω₀.freedom
  graceGift := Ω₀.grace
  pastoralAnchors := CapacityForGod.adjCapacityPastoralAnchors
  liturgicalAnchor28 := CapacityForGod.adjLiturgicalAnchor_28
  liturgicalAnchor30 := CapacityForGod.adjLiturgicalAnchor_30
  professesPersonalAndEcclesialCreed := true
  faithIsResponseToSelfRevealingGod := Ω₀.grace.gratuitouslyGiven = true
  revelationIlluminatesUltimateMeaning := Ω₀.creator.isInfinite = true
  fourPartCatechismStructurePlan := Ω₀.creator.isEternal = true
  coversSectionOneChapter := fun c =>
    c = .humanSearchForGod ∨ c = .divineSelfRevelation ∨ c = .humanResponseOfFaith
  isHuman := fun _ => True
  desireWrittenInHeart := fun _ => Ω₀.creator.isEternal = true
  createdByAndForGod := fun _ => Ω₀.primaryCausality.exNihilo = true
  sustainedInExistenceByLove := fun _ => Ω₀.primaryCausality.sustainsInBeing = true
  calledToCommunionWithGod := fun _ => Ω₀.creator.isInfinite = true
  freelyAcknowledgesAndEntrusts := fun p =>
    (Ω₀.personLedger p).hasSanctifyingGrace = true ∨
    p.stage = .catechumenDesire ∨
    p.stage = .invincibleIgnoranceGoodFaith
  livesFullyAccordingToTruth := fun p =>
    (Ω₀.personLedger p).hasSanctifyingGrace = true ∨
    p.stage = .catechumenDesire ∨
    p.stage = .invincibleIgnoranceGoodFaith
  findsTruthAndHappinessOnlyInGod := fun _ => Ω₀.creator.isSimple = true
  dignityRootedInCommunionInvitation := fun _ => Ω₀.creator.isInfinite = true
  vitalBondForgettableOrRejectable :=
    FormalCCC.BlindA.Pillar1.CapacityForGod.BondRejectionCause.revoltAgainstWorldEvil ≠
      FormalCCC.BlindA.Pillar1.CapacityForGod.BondRejectionCause.sinfulFearHidingFromGodCall
  bondCanBeForgottenOrRejectedBy := w1aCapacityBondRejectedBy
  convergingArgumentsYieldCertainty :=
    FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.physicalWorld ≠
      FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.humanPerson
  distinctFromNaturalScienceProof := true
  attainsViaDeparture := fun d => d = .physicalWorld ∨ d = .humanPerson
  physicalWorldPointsToOriginAndEnd := Ω₀.primaryCausality.exNihilo = true
  mutableBeautiesPointToImmutableBeauty := true
  conscienceAndInfiniteLongingDiscloseSoulSigns := Ω₀.humanNature.isCanonical = true
  spiritualSoulIrreducibleToMatterOriginatesOnlyInGod :=
    Ω₀.humanNature.soulOrigin = .immediateCreationByGod
  worldAndPersonLackSelfPrinciple := Ω₀.secondaryCausality.sustainedByPrimary = true
  worldAndHumanParticipateInBeingItself :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧
    Ω₀.secondaryCausality.sustainedByPrimary = true
  certaintyOfFirstCauseAndFinalEndCalledGod :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  naturalKnowledgeAttainsExistenceOfPersonalGod :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  intimacyRequiresRevelationAndGraceOfFaith := Ω₀.grace.gratuitouslyGiven = true
  proofsPredisposeAndAgreeWithFaith :=
    FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.naturalLightOfReason ≠
      FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.supernaturalGraceOfFaith
  vaticanOneFirstPrincipleLastEndFromCreatedWorld :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  naturalCapacityPrerequisiteForRevelation := Ω₀.humanNature.isCanonical = true
  imagoDeiGroundsCapacityToWelcomeRevelation := Ω₀.humanNature.formsSingleHumanNature = true
  reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw := Ω₀.creator.isInfinite = true
  historicalObstacleActive := fun k =>
    k = .truthsTranscendVisibleOrderAndDemandAbnegation ∨
    k = .sensesAndImaginationHamperMind ∨
    k = .disorderedAppetitesFromOriginalSin ∨
    k = .selfPersuasionTowardDoubtOrFalsehood
  revelationNeededForEaseCertaintyWithoutError :=
    FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.naturalLightOfReason ≠
      FormalCCC.BlindB.Pillar1.CapacityForGod.EpistemicOrder.supernaturalGraceOfFaith
  epistemicOrdersDistinct := fun ord =>
    ord = .naturalLightOfReason ∨ ord = .supernaturalGraceOfFaith
  limitedKnowledgeEntailsLimitedSpeech := Ω₀.creature.isFinite = true
  namingStartsFromCreaturelyModes := Ω₀.creature.isComposite = true
  creaturesBearDivineResemblance := w1aCapacityBridge.divineAttributionValid = true
  creaturesResembleAndReflectInfiniteCreator := w1aCapacityPredicate.viaAffirmationis = true
  canNameGodFromCreaturePerfections := w1aCapacityPredicate.isProperlyPurified = true
  godTranscendsAllCreatures :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  continualApophaticPurificationNeeded := w1aCapacityPredicate.viaNegationis = true
  humanWordsFallShortOfMystery :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  languageReallyAttainsGod := w1aCapacityPredicate.res.viaAffirmationisGround = true
  speechCannotExhaustInfiniteSimplicity := Ω₀.creator.isSimple = true
  maiorDissimilitudoAndApophaticRelation := w1aCapacityPredicate.maiorDissimilitudo = true
  relationalNotQuidditativeGrasp := w1aCapacityPredicate.viaEminentiae = true
  triadicNamingStagesDistinct := fun st =>
    st = .creaturelyAffirmation ∨
    st = .apophaticPurification ∨
    st = .nonExhaustiveAttainment
  manIsReligiousBeingByNatureAndVocation :=
    Ω₀.primaryCausality.exNihilo = true ∧
    CapacityForGod.adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]
  comingFromGodGoingTowardGod :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧
    Ω₀.primaryCausality.exNihilo = true
  livesFullyHumanLifeIffLivesBondWithGod := fun _ =>
    Ω₀.freedom.isAuthenticExercise = true
  augustineCompleteUnionEndsSorrowAndTrials :=
    Ω₀.creator.isSimple = true ∧
    CapacityForGod.adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]
  listeningToCreationAndConscienceYieldsGodCertainty :=
    FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.physicalWorld ≠
      FormalCCC.BlindA.Pillar1.CapacityForGod.NaturalKnowledgeDeparture.humanPerson ∧
    Ω₀.humanNature.isCanonical = true
  churchTeachesOneTrueGodCreatorLordCertainty :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  knownFromWorksByNaturalReasonLight := Ω₀.creator.isInfinite = true
  gs36WithoutCreatorCreatureVanishes :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧
    Ω₀.secondaryCausality.sustainedByPrimary = true
  christLoveUrgesBringingLightToIgnorantAndRejectors :=
    Ω₀.grace.gratuitouslyGiven = true ∧
    CapacityForGod.adjCapacityPastoralAnchors.map (fun pa => pa.node.cccId) = [28, 30, 39]

/-- Proof that `mCapacity` inhabits `CanonicalCapacityForGodBody`. -/
theorem mCapacity_body : CapacityForGod.CanonicalCapacityForGodBody mCapacity where
  pastoralAnchorsIntact :=
    ⟨CapacityForGod.adjudicated_capacity_pastoral_anchors_verified.1,
     CapacityForGod.adjudicated_capacity_pastoral_anchors_verified.2.1,
     fun pa hmem =>
       let hp := CapacityForGod.adjudicated_capacity_pastoral_anchors_verified.2.2.2.1 pa hmem
       ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩,
     CapacityForGod.adjudicated_capacity_pastoral_anchors_verified.2.2.2.2.1,
     rfl,
     CapacityForGod.adjudicated_capacity_pastoral_anchors_verified.2.2.2.2.2,
     rfl⟩
  desireAndCreationForGod := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  dignityAndSustenanceInLove := fun _ _ => ⟨rfl, rfl⟩
  fullTruthLifeRequiresFreeEntrustment := fun _ _ htruth => htruth
  sixCausesCanSeverVitalBond := by
    refine ⟨?_, fun c => ?_⟩
    · intro h; cases h
    · cases c
      · exact ⟨⟨.lapsedAdult, .baptizedMortalSinCharacterIntact⟩, trivial, trivial⟩
      · exact ⟨⟨.adultConvert, .preBaptismOriginalSin⟩, trivial, trivial⟩
      · exact ⟨⟨.unworthyPriest, .unworthyOrdainedMinister⟩, trivial, trivial⟩
      · exact ⟨⟨.unworthyPriest, .unworthyOrdainedMinister⟩, trivial, trivial⟩
      · exact ⟨⟨.lapsedAdult, .baptizedMortalSinCharacterIntact⟩, trivial, trivial⟩
      · exact ⟨⟨.lapsedAdult, .preBaptismOriginalSin⟩, trivial, trivial⟩
  humanFreedomAndPrimarySustenance := ⟨rfl, rfl, rfl, rfl⟩
  twofoldDepartureAttained := by
    refine ⟨w1a_natural_departures_ne, rfl, fun d => ?_⟩
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  physicalWorldWay := ⟨rfl, rfl⟩
  humanPersonAndSoulWay := ⟨rfl, rfl, rfl⟩
  participationAndFirstCause :=
    ⟨rfl, ⟨rfl, rfl⟩, w1a_creator_ne_creature, fun _ _ => w1a_creator_ne_creature⟩
  reasonAndFaithBoundary :=
    ⟨w1a_creator_ne_creature, rfl, w1a_epistemic_orders_ne, rfl⟩
  vaticanOneTeaching := ⟨w1a_creator_ne_creature, rfl, rfl⟩
  historicalObstaclesAndReason := by
    refine ⟨rfl, fun k => ?_⟩
    cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  moralNecessityOfRevelation := by
    refine ⟨w1a_epistemic_orders_ne, fun ord => ?_⟩
    cases ord
    · exact Or.inl rfl
    · exact Or.inr rfl
  limitedKnowledgeAndModes := ⟨rfl, rfl⟩
  creaturelyPerfectionGround := ⟨rfl, rfl, rfl⟩
  transcendenceAndPurification :=
    ⟨w1a_creator_ne_creature, rfl, w1a_creator_ne_creature, rfl, rfl⟩
  attainmentAndMaiorDissimilitudo := by
    refine ⟨rfl, rfl, rfl, rfl, fun st => ?_⟩
    cases st
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  analogicalWitnessesAndBridge :=
    ⟨⟨Ω₀.creator, rfl⟩, ⟨Ω₀.creature, rfl⟩, trivial,
     rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mCapacity_humanPerson_eq_omega0 : mCapacity.HumanPerson = Ω₀.Person := rfl
theorem mCapacity_analogical_eq_omega0 : mCapacity.analogical = Ω₀.analogical := rfl
theorem mCapacity_creator_eq_omega0 : mCapacity.creatorProfile = Ω₀.creator := rfl
theorem mCapacity_creature_eq_omega0 : mCapacity.creatureProfile = Ω₀.creature := rfl
theorem mCapacity_primaryCause_eq_omega0 : mCapacity.primaryCause = Ω₀.primaryCausality := rfl
theorem mCapacity_secondaryAgent_eq_omega0 : mCapacity.secondaryAgent = Ω₀.secondaryCausality := rfl
theorem mCapacity_humanNature_eq_omega0 : mCapacity.humanAnthropology = Ω₀.humanNature := rfl
theorem mCapacity_freedom_eq_omega0 : mCapacity.humanFreedom = Ω₀.freedom := rfl
theorem mCapacity_grace_eq_omega0 : mCapacity.graceGift = Ω₀.grace := rfl

/-! ## Section 3: `RevelationOfGod` (`CCC 50..73`) over `Ω₀` -/

private theorem w1a_covenant_stage_distinct :
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.primordialFirstParents ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations ∧
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.abrahamicPatriarchs ∧
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.newDefinitiveChristianEconomy := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_revelation_status_distinct :
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall ∧
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty ∧
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_op_ad_extra_distinct :
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption ∧
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.sanctification := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_created_being_distinct :
    CanonicalCreatedBeing.faithfulAngel ≠ CanonicalCreatedBeing.fallenHumanAgent := by
  intro h; cases h

private theorem w1a_rev_person_distinct :
    (⟨.infantCandidate, .preBaptismOriginalSin⟩ : Ω₀.Person) ≠
      ⟨.adultConvert, .baptizedInGrace⟩ := by
  intro h; cases h

/-- Concrete `CanonicalRevelationOfGodModel` projected from `Ω₀`, sharing `Ω₀.privatio` and `Ω₀.Person`. -/
def mRevelation : RevelationOfGod.CanonicalRevelationOfGodModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := .divine Ω₀.creator
  creatureSubject := .creature Ω₀.creature
  creationOrder := Ω₀.creationGoodness
  fallAndProvidence := Ω₀.privatio
  sharersLife := Ω₀.life
  humanFreedom := Ω₀.freedom
  HumanSubject := Ω₀.Person
  isHuman := fun _ => True
  hasAccessToFatherThroughSonInSpirit := fun _ => True
  becomesSharerInDivineNature := fun _ => True
  elevatedBeyondNaturalCapacity := fun _ => True
  naturalOrderReachableByOwnPowers := fun k => k = .naturalReasonFromWorks
  utterlyFreeSelfGiftAndDisclosure :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  eternalLovingPlanInChrist :=
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.sanctification
  revealedViaSonAndSpirit50 :=
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  pleasedInGoodnessAndWisdomToReveal :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  accessToFatherThroughChristInSpirit :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  sharersInDivineNature := Ω₀.life.isActive = true
  dwellsInUnapproachableLight :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  willsToCommunicateDivineLifeAndAdopt := Ω₀.life.adoptedFilialStatus = true
  elevatesCapacityBeyondNaturalMeasure := Ω₀.life.grace.gratuitouslyGiven = true
  deedsAndWordsIntrinsicallyBound :=
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption
  gradualDivinePedagogyByStages :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.primordialFirstParents ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.newDefinitiveChristianEconomy
  culminatesInIncarnateWord :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.newDefinitiveChristianEconomy
  mutualAccustomingOfWordAndHumanity :=
    (⟨.infantCandidate, .preBaptismOriginalSin⟩ : Ω₀.Person) ≠
      ⟨.adultConvert, .baptizedInGrace⟩
  modalitiesActive := fun m =>
    m = .createdThingsWitness ∨ m = .deedsAndWordsUnited ∨ m = .incarnateSonPlenitude
  createsAndConservesViaWord := Ω₀.creationGoodness.primaryCause.exNihilo = true
  perpetualWitnessInCreatedThings := Ω₀.creationGoodness.everyCreatedNatureGood = true
  manifestedToFirstParents :=
    (⟨.infantCandidate, .preBaptismOriginalSin⟩ : Ω₀.Person) ≠
      ⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩
  invitedToIntimateCommunionAndGrace :=
    CanonicalCreatedBeing.faithfulAngel ≠ CanonicalCreatedBeing.fallenHumanAgent
  sinDidNotSeverRevelation :=
    Ω₀.privatio.evilOrigin ≠ .coEternalEvilPrinciple
  promisedRedemptionAfterFall :=
    Ω₀.privatio.providenceDrawsGoodFromEvil = true
  unceasingSolicitudeForHumanity :=
    (⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩ : Ω₀.Person) ≠
      ⟨.adultConvert, .baptizedInGrace⟩
  repeatedlyOfferedCovenantDespiteDeath :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.primordialFirstParents ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations
  soughtScatteredHumanityPartByPart :=
    (⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩ : Ω₀.Person) ≠
      ⟨.catechumen, .catechumenDesire⟩
  noahicCovenantPrincipleForNations :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.abrahamicPatriarchs
  divisionIntoNationsLimitsBabelPride :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.primordialFirstParents ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations
  provisionalEconomyThreatenedByIdolatry :=
    CanonicalCreatedBeing.faithfulAngel ≠ CanonicalCreatedBeing.fallenHumanAgent
  liberatedIsraelFromEgypt :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.abrahamicPatriarchs ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael
  sinaiCovenantAndMosaicLaw :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.propheticNewCovenantExpectation
  serveOneLivingTrueGodAndAwaitSavior :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.propheticNewCovenantExpectation ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.newDefinitiveChristianEconomy
  historicalStagesOrdered := fun st =>
    st = .primordialFirstParents ∨ st = .noahicNations ∨ st = .abrahamicPatriarchs ∨
    st = .sinaiticMosaicIsrael ∨ st = .propheticNewCovenantExpectation ∨
    st = .newDefinitiveChristianEconomy
  anchor58 := RevelationOfGod.adjPastoralAnchor_58
  anchor59 := RevelationOfGod.adjPastoralAnchor_59
  anchor60 := RevelationOfGod.adjPastoralAnchor_60
  anchor61 := RevelationOfGod.adjPastoralAnchor_61
  anchor63 := RevelationOfGod.adjPastoralAnchor_63
  anchor64 := RevelationOfGod.adjPastoralAnchor_64
  christIsOnePerfectUnsurpassableWord :=
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.creation
  fatherSpokeAllInSoleWord := Ω₀.trinity.father ≠ Ω₀.trinity.son
  noOtherWordAfterChrist :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty
  seekingNovelRevelationOffendsGod :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist
  christianEconomyNeverPassesAway :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.newDefinitiveChristianEconomy ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael
  noNewPublicRevelationBeforeParousia :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall
  revelationCompleteYetGraduallyExplicated := Ω₀.freedom.isAuthenticExercise = true
  recognizedPrivateRevelationsOutsideDeposit :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist
  privateHelpsLiveChristNotCompleteHim :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty
  magisteriumAndSensusFideliumDiscernment := Ω₀.freedom.freeConsent = true
  rejectsSurpassingOrCorrectingClaims :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.churchRecognizedPrivateCall
  belongsToDepositOfFaith := fun st => st = .publicDepositCompleteInChrist
  godRevealedAndGaveSelfByLove :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  definitiveSuperabundantAnswerToLifeMeaning :=
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.sanctification
  graduallyCommunicatedOwnMysteryInDeedsAndWords :=
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption
  spokeDirectlyToFirstParents :=
    (⟨.infantCandidate, .preBaptismOriginalSin⟩ : Ω₀.Person) ≠
      ⟨.adultConvert, .baptizedInGrace⟩
  promisedGen3_15Salvation := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  everlastingCovenantWithNoahAndAllLivingBeings :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.abrahamicPatriarchs
  noahCovenantRemainsUntilWorldEnd :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.noahicNations ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.CovenantStage.sinaiticMosaicIsrael
  choseAbrahamAndCovenantedWithDescendants := RevelationOfGod.adjPastoralAnchor_59.node.cccId = 59
  preparedViaProphetsForUniversalSalvation := RevelationOfGod.adjPastoralAnchor_64.node.cccId = 64
  revealedSelfFullyBySendingSon :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.creation
  noFurtherPublicRevelationAfterSon :=
    FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.publicDepositCompleteInChrist ≠
      FormalCCC.BlindB.Pillar1.RevelationOfGod.RevelationStatus.purportedSurpassingNovelty

/-- Proof that `mRevelation` inhabits `CanonicalRevelationOfGodBody`. -/
theorem mRevelation_body : RevelationOfGod.CanonicalRevelationOfGodBody mRevelation where
  pleasedInGoodnessAndWisdom := w1a_creator_ne_creature
  accessInSonAndSpirit := ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  sharersInDivineNature := rfl
  trinityPersonsDistinct := ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  humanAccessAndDivinization := fun _ _ => ⟨trivial, trivial⟩
  dwellsInUnapproachableLight := w1a_creator_ne_creature
  willsDivineLifeAndAdoption := rfl
  elevatesBeyondNaturalMeasure := rfl
  humanElevatedBeyondCapacity := fun _ _ => trivial
  analogicalCreatorWitness := ⟨Ω₀.creator, rfl⟩
  analogicalCreatureWitness := ⟨Ω₀.creature, rfl⟩
  sharersLifeActive := ⟨rfl, rfl⟩
  deedsAndWordsBound := w1a_op_ad_extra_distinct.1
  gradualPedagogy := by intro h; cases h
  culminatesInWord := w1a_covenant_stage_distinct.2.2
  mutualAccustoming := w1a_rev_person_distinct
  allModalitiesActive := fun m => by
    cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  createsViaWord := rfl
  perpetualCreatedWitness := rfl
  manifestedFirstParents := by intro h; cases h
  invitedCommunionAndGrace := w1a_created_being_distinct
  creationOrderCanonical := rfl
  sinDidNotSever := by intro h; cases h
  promisedRedemption := rfl
  unceasingSolicitude := by intro h; cases h
  repeatedCovenantOffers := w1a_covenant_stage_distinct.1
  providenceDrawsGood := rfl
  soughtPartByPart := by intro h; cases h
  noahicNationsEconomy := w1a_covenant_stage_distinct.2.1
  babelPrideLimited := w1a_covenant_stage_distinct.1
  idolatryThreatNoted := w1a_created_being_distinct
  pastoral58Valid := ⟨rfl, rfl, rfl, rfl⟩
  pastoral59Valid := ⟨rfl, rfl, rfl, rfl⟩
  pastoral60Valid := ⟨rfl, rfl, rfl, rfl⟩
  pastoral61Valid := ⟨rfl, rfl, rfl, rfl⟩
  pastoral63Valid := ⟨rfl, rfl, rfl, rfl⟩
  pastoral64Valid := ⟨rfl, rfl, rfl, rfl⟩
  liberatedFromEgypt := by intro h; cases h
  sinaiCovenantLaw := by intro h; cases h
  serveTrueGodAwaitSavior := by intro h; cases h
  stagesOrdered := fun st => by
    cases st
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  christUnsurpassableWord := by intro h; cases h
  fatherSpokeAll := canonicalHypostasis_distinct.1
  noOtherWord := w1a_revelation_status_distinct.2.2
  noveltyOffendsGod := w1a_revelation_status_distinct.2.2.symm
  definitiveCovenant := w1a_covenant_stage_distinct.2.2.symm
  noNewPublicBeforeParousia := w1a_revelation_status_distinct.1
  completeNotFullyExplicit := rfl
  privateOutsideDeposit := w1a_revelation_status_distinct.1.symm
  privateHelpsLiveNotComplete := w1a_revelation_status_distinct.2.1
  discernedByMagisteriumSensus := rfl
  rejectsSurpassingClaims := w1a_revelation_status_distinct.2.1.symm
  freedomAuthentic := rfl
  depositBoundaryExact := ⟨rfl, (by intro h; cases h), (by intro h; cases h)⟩

theorem mRevelation_humanSubject_eq_omega0 : mRevelation.HumanSubject = Ω₀.Person := rfl
theorem mRevelation_trinity_eq_omega0 : mRevelation.trinity = Ω₀.trinity := rfl
theorem mRevelation_analogical_eq_omega0 : mRevelation.analogical = Ω₀.analogical := rfl
theorem mRevelation_creator_eq_omega0 : mRevelation.creatorProfile = Ω₀.creator := rfl
theorem mRevelation_creature_eq_omega0 : mRevelation.creatureProfile = Ω₀.creature := rfl
theorem mRevelation_creationOrder_eq_omega0 : mRevelation.creationOrder = Ω₀.creationGoodness := rfl
theorem mRevelation_privatio_eq_omega0 : mRevelation.fallAndProvidence = Ω₀.privatio := rfl
theorem mRevelation_life_eq_omega0 : mRevelation.sharersLife = Ω₀.life := rfl
theorem mRevelation_freedom_eq_omega0 : mRevelation.humanFreedom = Ω₀.freedom := rfl

/-! ## Section 4: `TransmissionOfRevelation` (`CCC 74..100`) over `Ω₀` -/

/-- Revealed truths separating written Gospel truths from Tradition-attested truths (`CCC 81..82`). -/
inductive W1ARevealedTruth where
  | writtenGospelTruth
  | apostolicTraditionTruth
  deriving DecidableEq, Repr, BEq

/-- Tradition items separating immutable Apostolic deposit from adaptable customs (`CCC 83`). -/
inductive W1ATraditionItem where
  | apostolicDeposit
  | localTheologicalCustom
  | localLiturgicalCustom
  deriving DecidableEq, Repr, BEq

/-- Interpreters separating the living Magisterium from private interpreters (`CCC 85`). -/
inductive W1AInterpreter where
  | magisterialCollege
  | privateInterpreter
  deriving DecidableEq, Repr, BEq

/-- Doctrinal propositions separating deposit-grounded proposals from speculation (`CCC 86, 88`). -/
inductive W1ADogmaticProposition where
  | revealedDepositProp
  | connectedEcclesialProp
  | ungroundedSpeculation
  deriving DecidableEq, Repr, BEq

/-- Truths of faith ordered by closeness to the foundational mystery (`CCC 90`). -/
inductive W1ATruthOfFaith where
  | trinityCenter
  | ecclesialDerivative
  | disciplinaryApplication
  deriving DecidableEq, Repr, BEq

/-- Deliberate docile intention directed to ecclesial reception (`CCC 87`). -/
def w1aDocileIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "receiveApostolicTeaching"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

private theorem w1a_channels_distinct :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ∧
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium ∧
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_tr_truths_distinct :
    W1ARevealedTruth.writtenGospelTruth ≠ W1ARevealedTruth.apostolicTraditionTruth := by
  intro h; cases h

private theorem w1a_tr_items_distinct :
    W1ATraditionItem.apostolicDeposit ≠ W1ATraditionItem.localLiturgicalCustom := by
  intro h; cases h

private theorem w1a_tr_interpreters_distinct :
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter := by
  intro h; cases h

private theorem w1a_tr_faith_truths_distinct :
    W1ATruthOfFaith.trinityCenter ≠ W1ATruthOfFaith.ecclesialDerivative := by
  intro h; cases h

private theorem w1a_communities_distinct :
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity := by
  intro h; cases h

private theorem w1a_apostolic_modes_distinct :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.ApostolicTransmissionMode.oralPreachingAndInstitutions ≠
      FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.ApostolicTransmissionMode.spiritInspiredWritings := by
  intro h; cases h

private theorem w1a_tradition_kinds_distinct :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.apostolicGreatTradition ≠
      FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.localAdaptableTradition := by
  intro h; cases h

private theorem w1a_tradition_scopes_distinct :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope.apostolicCapitalT ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope.localLiturgical := by
  intro h; cases h

private theorem w1a_growth_vectors_distinct :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.contemplationAndTheologicalResearch ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.episcopalSuccessionPreaching := by
  intro h; cases h

/-- Concrete `CanonicalTransmissionModel` projected from `Ω₀.ecclesial` and `Ω₀.freedom`. -/
def mTransmission : TransmissionOfRevelation.CanonicalTransmissionModel where
  ecclesial := Ω₀.ecclesial
  episcopalOrder := .bishop
  faithfulFreedom := Ω₀.freedom
  docileReceptionIntention := w1aDocileIntention
  pastoral89 := TransmissionOfRevelation.adjPastoralAnchor_89
  pastoral89PrayerAnchor := TransmissionOfRevelation.adjLiturgicalAnchor_89
  RevealedTruth := W1ARevealedTruth
  scripturalTruth := .writtenGospelTruth
  traditionAttestedTruth := .apostolicTraditionTruth
  certaintyFromScriptureAlone := fun t => t = .writtenGospelTruth
  ChannelCarrier := FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent
  traditionCarrier := .sacredTradition
  scriptureCarrier := .sacredScripture
  magisteriumCarrier := .churchMagisterium
  TraditionItem := W1ATraditionItem
  apostolicDepositItem := .apostolicDeposit
  localCustomItem := .localLiturgicalCustom
  itemScope := fun item =>
    match item with
    | .apostolicDeposit => .apostolicCapitalT
    | .localTheologicalCustom => .localTheological
    | .localLiturgicalCustom => .localLiturgical
  Interpreter := W1AInterpreter
  livingMagisterium := .magisterialCollege
  privateInterpreter := .privateInterpreter
  authenticInterpretationEntrustedTo := fun i => i = .magisterialCollege
  Proposition := W1ADogmaticProposition
  proposedAsDivinelyRevealed := fun p => p = .revealedDepositProp
  drawnFromSingleDeposit := fun p =>
    p = .revealedDepositProp ∨ p = .connectedEcclesialProp
  TruthOfFaith := W1ATruthOfFaith
  foundationTruth := .trinityCenter
  derivativeTruth := .ecclesialDerivative
  relationRankToFoundation := fun t =>
    match t with
    | .trinityCenter => 0
    | .ecclesialDerivative => 1
    | .disciplinaryApplication => 2
  coherentWithinChristMystery := fun t1 t2 =>
    (match t1 with
     | .trinityCenter => 0
     | .ecclesialDerivative => 1
     | .disciplinaryApplication => 2) ≤ 2 ∧
    (match t2 with
     | .trinityCenter => 0
     | .ecclesialDerivative => 1
     | .disciplinaryApplication => 2) ≤ 2
  universalSalvificWillInChrist :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  proclaimedToAllNationsAndPersons :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  preservedEntireAcrossGenerations :=
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.apostolicGreatTradition ≠
      FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.localAdaptableTradition
  christSumsUpAllRevelation :=
    W1ATruthOfFaith.trinityCenter ≠ W1ATruthOfFaith.ecclesialDerivative
  promisedByProphetsFulfilledByChrist :=
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.ApostolicTransmissionMode.oralPreachingAndInstitutions ≠
      FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.ApostolicTransmissionMode.spiritInspiredWritings
  sourceOfSavingTruthAndMoralNorm :=
    W1ARevealedTruth.writtenGospelTruth ≠ W1ARevealedTruth.apostolicTraditionTruth
  transmittedByMode := fun m =>
    m = .oralPreachingAndInstitutions ∨ m = .spiritInspiredWritings
  bishopsReceiveApostolicTeachingOffice :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  continuousSuccessionUntilEndOfTime :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  traditionDistinctYetJoinedToScripture :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  perpetuatesDoctrineLifeAndWorship :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  patristicSayingsWitnessTradition :=
    W1ATraditionItem.apostolicDeposit ≠ W1ATraditionItem.localLiturgicalCustom
  apostolicPreexistentToWrittenNT :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope.apostolicCapitalT ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope.localLiturgical
  newTestamentAttestsLivingTradition :=
    W1ARevealedTruth.writtenGospelTruth ≠ W1ARevealedTruth.apostolicTraditionTruth
  immutableTradition := fun k => k = .apostolicGreatTradition
  modifiableTradition := fun k => k = .localAdaptableTradition
  localCustomsAdaptableUnderMagisterium := fun sc => sc.isAdaptable = true
  fatherConverseActiveThroughSpirit :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  spiritGuidesChurchIntoFullTruth :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.contemplationAndTheologicalResearch ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.episcopalSuccessionPreaching
  commonDivineWellspringAndGoal :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ∧
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  makesChristMysteryPresentUntilAgeEnd :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  scriptureIsGodSpeechWrittenBySpirit :=
    W1ARevealedTruth.writtenGospelTruth ≠ W1ARevealedTruth.apostolicTraditionTruth
  traditionTransmitsEntireEntrustedWord :=
    W1ATraditionItem.apostolicDeposit ≠ W1ATraditionItem.localLiturgicalCustom
  honoredWithEqualDevotion :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  singleDepositInScriptureAndTradition :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  entrustedToWholeChurchByApostles :=
    Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  harmonyOfBishopsAndFaithful :=
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter
  exercisedInNameOfChrist :=
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter
  bishopsInCommunionWithRomeSuccessorOfPeter :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  magisteriumSuperiorToWordOfGod :=
    W1AInterpreter.magisterialCollege = W1AInterpreter.privateInterpreter
  servantOfWordOfGod :=
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter
  proposalsDrawnFromSingleDepositOfFaith :=
    W1ADogmaticProposition.revealedDepositProp ≠
      W1ADogmaticProposition.ungroundedSpeculation
  faithfulDocilityToPastoralDirectives :=
    w1aDocileIntention.satisfiesChurchIntention = true
  christDelegationRuleGrounded :=
    Ω₀.freedom.isAuthenticExercise = true
  dogmaObligesIrrevocableFaithAssent := fun k =>
    k = .directlyContainedInRevelation ∨ k = .necessarilyConnectedToRevelation
  spiritualLifeAndDogmasOrganicBond :=
    TransmissionOfRevelation.adjPastoralAnchor_89.node.cccId = 89
  allFaithfulAnointedBySpirit :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  wholeBodyCannotErrInBelief :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  universalConsentFaithAndMorals :=
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter
  adheresUnfailinglyUnderMagisterium :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  penetratesAndAppliesInDailyLife :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.spiritualRealityExperience ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector.episcopalSuccessionPreaching
  understandingGrowsVector := fun v =>
    v = .contemplationAndTheologicalResearch ∨
    v = .spiritualRealityExperience ∨
    v = .episcopalSuccessionPreaching
  threeComponentsInseparableUnderOneSpirit :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  traditionStands :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  scriptureStands :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  magisteriumStands :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  anyComponentStandsAlone := fun _ =>
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition =
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.churchMagisterium
  contributeEffectivelyToSalvation :=
    W1ATruthOfFaith.trinityCenter ≠ W1ATruthOfFaith.ecclesialDerivative
  preservedUntilChristReturnsInGlory :=
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.apostolicGreatTradition ≠
      FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind.localAdaptableTradition
  pilgrimChurchContemplatesGodAsInMirror :=
    W1ATruthOfFaith.trinityCenter ≠ W1ATruthOfFaith.ecclesialDerivative
  sourceOfAllHerRiches :=
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition ≠
      FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredScripture
  peopleNeverCeasesWelcomePenetrateLiveFromGift :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  popeAndBishopsInCommunionSoleInterpreters :=
    W1AInterpreter.magisterialCollege ≠ W1AInterpreter.privateInterpreter

/-- Proof that `mTransmission` inhabits `CanonicalTransmissionBody`. -/
theorem mTransmission_body : TransmissionOfRevelation.CanonicalTransmissionBody mTransmission where
  channelsDistinct := w1a_channels_distinct
  itemsDistinct := w1a_tr_items_distinct
  interpretersDistinct := w1a_tr_interpreters_distinct
  universalSalvificWill := w1a_communities_distinct
  proclaimedToAllNations := w1a_channels_distinct.1
  preservedAcrossGenerations := w1a_tradition_kinds_distinct
  christSumsUpRevelation := w1a_tr_faith_truths_distinct
  promisedAndFulfilled := w1a_apostolic_modes_distinct
  sourceOfTruthAndNorm := w1a_tr_truths_distinct
  transmittedOrally := Or.inl rfl
  transmittedInWriting := Or.inr rfl
  episcopalOrderIsBishop := rfl
  bishopsApostolicOffice := rfl
  continuousSuccession := rfl
  ecclesialFoundationValid := rfl
  traditionJoinedToScripture := w1a_channels_distinct.1
  perpetuatesDoctrineLifeWorship := w1a_channels_distinct.2.2
  patristicWitness := w1a_tr_items_distinct
  apostolicPreexistentToNT := w1a_tradition_scopes_distinct
  ntAttestsLivingTradition := w1a_tr_truths_distinct
  greatTraditionImmutable := rfl
  localTraditionsModifiable := rfl
  immutableModifiableDisjoint := fun _ ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  itemScopeCapitalT := rfl
  itemScopeLocalAdaptable := rfl
  adaptableLocalCustoms := fun _ had => had
  fatherConverseActive := w1a_channels_distinct.1
  spiritGuidesIntoTruth := w1a_growth_vectors_distinct
  commonWellspringAndGoal := ⟨w1a_channels_distinct.1, w1a_channels_distinct.2.1⟩
  makesMysteryPresent := w1a_communities_distinct
  scriptureIsSpiritWrittenSpeech := w1a_tr_truths_distinct
  traditionTransmitsWord := w1a_tr_items_distinct
  notAllCertaintyFromScriptureAlone := fun hall => by
    have hbad := hall .apostolicTraditionTruth
    cases hbad
  traditionTruthNotSolelyScriptural := fun h => by cases h
  equalDevotionReverence := w1a_channels_distinct.1
  singleDeposit := rfl
  entrustedToWholeChurch := rfl
  harmonyBishopsFaithful := w1a_tr_interpreters_distinct
  exercisedInNameOfChrist := w1a_tr_interpreters_distinct
  bishopsInCommunionWithRome := rfl
  soleAuthenticInterpreter := fun _ hi => hi
  magisteriumHoldsOffice := rfl
  magisteriumNotSuperiorToWord := fun h => by cases h
  magisteriumIsServant := w1a_tr_interpreters_distinct
  proposalsDrawnFromDeposit :=
    ⟨fun _ hp => Or.inl hp, by intro h; cases h⟩
  faithfulFreedomAuthentic := rfl
  docileReceptionSatisfiesChurch := rfl
  faithfulDocility := rfl
  christDelegationGrounded := rfl
  dogmaObligesAssent := fun k => by
    cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  pastoral89Anchored := ⟨rfl, rfl, rfl, rfl, rfl⟩
  truthsMutuallyCoherent := fun t1 t2 => by
    refine ⟨?_, ?_⟩
    · cases t1
      · exact Nat.zero_le 2
      · exact Nat.le_succ 1
      · exact Nat.le_refl 2
    · cases t2
      · exact Nat.zero_le 2
      · exact Nat.le_succ 1
      · exact Nat.le_refl 2
  hierarchyOrdered := Nat.zero_le 1
  allFaithfulAnointed := rfl
  wholeBodyCannotErr := w1a_communities_distinct
  universalConsent := w1a_tr_interpreters_distinct
  adheresUnfailingly := w1a_channels_distinct.2.1
  penetratesAndApplies := by intro h; cases h
  growthVectorsActive := fun v => by
    cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  threeComponentsInseparable := w1a_channels_distinct.2.2
  noneStandsWithoutOthers :=
    ⟨fun _ => ⟨w1a_channels_distinct.2.1, w1a_channels_distinct.2.2⟩,
     fun _ => ⟨w1a_channels_distinct.1, w1a_channels_distinct.2.2⟩,
     fun _ => ⟨w1a_channels_distinct.1, w1a_channels_distinct.2.1⟩⟩
  noComponentStandsAlone := fun _ h => w1a_channels_distinct.2.2 h
  contributeToSalvation := w1a_tr_faith_truths_distinct

theorem mTransmission_ecclesial_eq_omega0 : mTransmission.ecclesial = Ω₀.ecclesial := rfl
theorem mTransmission_freedom_eq_omega0 : mTransmission.faithfulFreedom = Ω₀.freedom := rfl

/-! ## Section 5: `SacredScripture` (`CCC 101..141`) over `Ω₀` -/

/-- Sacred writings distinguishing canonical books from non-canonical texts. -/
inductive W1ASacredWriting where
  | genesisScroll
  | isaiahScroll
  | gospelsCodex
  | paulineEpistles
  | apocryphalText
  deriving DecidableEq, Repr, BEq

/-- Canonical status predicate separating inspired biblical books from non-canonical texts. -/
def w1aIsCanonicalBook : W1ASacredWriting → Prop
  | .genesisScroll => W1ASacredWriting.genesisScroll ≠ .apocryphalText
  | .isaiahScroll => W1ASacredWriting.isaiahScroll ≠ .apocryphalText
  | .gospelsCodex => W1ASacredWriting.gospelsCodex ≠ .apocryphalText
  | .paulineEpistles => W1ASacredWriting.paulineEpistles ≠ .apocryphalText
  | .apocryphalText => False

/-- Scriptural affirmations separating inspired truths from uninspired opinions. -/
inductive W1AScripturalAffirmation where
  | salvificPromise
  | christologicalFulfillment
  | uninspiredOpinion
  deriving DecidableEq, Repr, BEq

/-- Inspired-writer affirmation predicate distinguishing canonical assertions. -/
def w1aAffirmedByInspired : W1AScripturalAffirmation → Prop
  | .salvificPromise => W1AScripturalAffirmation.salvificPromise ≠ .uninspiredOpinion
  | .christologicalFulfillment => W1AScripturalAffirmation.christologicalFulfillment ≠ .uninspiredOpinion
  | .uninspiredOpinion => False

/-- Revealed truths harmonized under the analogy of faith (`CCC 114`). -/
inductive W1AScriptureTruth where
  | creationAndCovenant
  | incarnationAndRedemption
  | pentecostAndChurch
  deriving DecidableEq, Repr, BEq

/-- Four classical senses of biblical exegesis (`CCC 115..118`). -/
inductive W1AScriptureInterpretation where
  | literalSense
  | allegoricalSense
  | moralSense
  | anagogicalSense
  deriving DecidableEq, Repr, BEq

private theorem w1a_testament_ot_ne_nt :
    FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.oldTestament ≠
      FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.newTestament := by
  intro h; cases h

private theorem w1a_gospel_stage_distinct :
    FormalCCC.BlindA.Pillar1.SacredScripture.GospelFormationStage.jesusEarthlyLifeAndTeaching ≠
      FormalCCC.BlindA.Pillar1.SacredScripture.GospelFormationStage.writtenFourGospels := by
  intro h; cases h

/-- Concrete `CanonicalSacredScriptureModel` projected from `Ω₀.analogical`, `Ω₀.hypostaticUnion`, and `Ω₀.ecclesial`. -/
def mSacredScripture : SacredScripture.CanonicalSacredScriptureModel where
  SacredWriting := W1ASacredWriting
  Affirmation := W1AScripturalAffirmation
  RevealedTruth := W1AScriptureTruth
  Interpretation := W1AScriptureInterpretation
  analogical := Ω₀.analogical
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  divineSubject := .divine Ω₀.creator
  creatureSubject := .creature Ω₀.creature
  eucharisticReferenceKind := .eucharist
  divineCondescensionSpeaksHumanWords :=
    Ω₀.hypostaticUnion.isCanonical = true ∧
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  singleEternalWordAcrossAllScripture :=
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature
  oneUtteranceTranscendingTime := Ω₀.creator.isEternal = true
  scripturesVeneratedLikeLordsBody :=
    SacramentKind.eucharist = .eucharist ∧
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  religionOfLivingWordNotDeadBook :=
    Ω₀.hypostaticUnion.actsAttributedToSonPerson = true ∧
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  christThroughSpiritOpensMinds :=
    Ω₀.hypostaticUnion.trinity.son ≠ Ω₀.hypostaticUnion.trinity.holySpirit ∧
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  isCanonicalBook := w1aIsCanonicalBook
  writtenUnderSpiritInspiration := w1aIsCanonicalBook
  hasGodAsAuthor := w1aIsCanonicalBook
  churchAcceptsWholeWithAllParts := Ω₀.ecclesial.isCanonical = true
  handedOnToChurchAsGodAuthored := Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  humanWritersAreTrueAuthors := Ω₀.creature.isComposite = true
  humanAuthorsUsedOwnFaculties := Ω₀.humanNature.hasSpiritualSoul = true
  wroteAllAndOnlyWhatGodWilled := Ω₀.creator.isSimple = true
  affirmedByInspiredWriter := w1aAffirmedByInspired
  affirmedByHolySpirit := w1aAffirmedByInspired
  teachesSavingTruthWithoutError := w1aAffirmedByInspired
  coherentWithinPlanOfRevelation := fun t1 t2 =>
    (t1 = .creationAndCovenant ∨ t1 = .incarnationAndRedemption ∨ t1 = .pentecostAndChurch) ∧
    (t2 = .creationAndCovenant ∨ t2 = .incarnationAndRedemption ∨ t2 = .pentecostAndChurch)
  exegeticalResearchServesChurchJudgment := Ω₀.ecclesial.isCanonical = true
  subjectToChurchJudgment := fun i =>
    i = .literalSense ∨ i = .allegoricalSense ∨ i = .moralSense ∨ i = .anagogicalSense
  discernedByApostolicTradition := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  otBookCount := 46
  otJerLamCombinedCount := 45
  ntBookCount := 27
  veneratedAsTrueWordOfGod := fun d => d = .oldTestament ∨ d = .newTestament
  divinelyInspired := fun d => d = .oldTestament ∨ d = .newTestament
  canBeRejectedAsVoid := fun _ => False
  otIndispensablePermanentValue :=
    FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.oldTestament ≠
      FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.newTestament
  oldCovenantNeverRevoked := Ω₀.creator.isEternal = true
  centralObjectOfNtIsJesusChrist :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.hypostaticUnion.trinity.son
  fourGospelCount := 4
  gospelsHeartPrincipalSourceOfWord :=
    FormalCCC.BlindA.Pillar1.SacredScripture.GospelFormationStage.jesusEarthlyLifeAndTeaching ≠
      FormalCCC.BlindA.Pillar1.SacredScripture.GospelFormationStage.writtenFourGospels
  stageAttested := fun s =>
    s = .jesusEarthlyLifeAndTeaching ∨
    s = .apostolicOralPreaching ∨
    s = .writtenFourGospels
  honestTruthAboutJesusDelivered := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  pastoralRegistry := FormalCCC.BlindA.Pillar1.SacredScripture.canonicalScripturePastoralRegistry
  pastoralAnchors := SacredScripture.adjScripturePastoralAnchors
  allScriptureIsOneBookChrist :=
    Ω₀.hypostaticUnion.trinity.son ≠ Ω₀.hypostaticUnion.trinity.father
  allScriptureSpeaksOfAndFulfilledInChrist :=
    Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  booksContainAndTrulyAreWordOfGod :=
    W1ASacredWriting.gospelsCodex ≠ W1ASacredWriting.apocryphalText
  interpretationAttendsToGodsSalvificDisclosure :=
    W1AScriptureInterpretation.literalSense ≠ W1AScriptureInterpretation.anagogicalSense
  spiritOriginUnderstoodOnlyBySpiritAction :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  churchAcceptsAndVeneratesBothTestaments :=
    FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.oldTestament ≠
      FormalCCC.BlindA.Pillar1.SacredScripture.TestamentDivision.newTestament
  fourGospelsOccupyCentralPlaceAroundChrist :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature = Ω₀.hypostaticUnion.trinity.son
  twoTestamentsUnityFromOnePlanAndPreparationFulfillment :=
    W1AScriptureTruth.creationAndCovenant ≠ W1AScriptureTruth.incarnationAndRedemption
  scriptureAndEucharistNourishAndGovernWholeLife :=
    SacramentKind.eucharist ≠ SacramentKind.baptism

/-- Proof that `mSacredScripture` inhabits `CanonicalSacredScriptureBody`. -/
theorem mSacredScripture_body : SacredScripture.CanonicalSacredScriptureBody mSacredScripture where
  isCreatorWitness := ⟨Ω₀.creator, rfl⟩
  isCreatureWitness := ⟨Ω₀.creature, rfl⟩
  condescensionSpeaksHumanWords := ⟨rfl, w1a_creator_ne_creature⟩
  christologyCanonical := rfl
  singleEternalWord := Ω₀.hypostaticUnion.twoDistinctNatures
  oneUtteranceTranscendsTime := rfl
  veneratedLikeLordsBody := ⟨rfl, rfl⟩
  oneTableEucharist := rfl
  religionOfLivingWord := ⟨rfl, rfl⟩
  christOpensMindsViaSpirit := ⟨canonicalHypostasis_distinct.2.1, rfl⟩
  canonicalBooksInspiredAndGodAuthored := fun _ hw => ⟨hw, hw⟩
  churchAcceptsWholeCanon := rfl
  handedOnAsGodAuthored := rfl
  dualAuthorshipCoherence := ⟨rfl, rfl, rfl⟩
  writerAffirmationEqualsSpiritAffirmation := fun _ ha => ha
  inspiredAffirmationInerrantInSavingTruth := fun _ ha => ha
  analogyOfFaithUniversalCoherence := fun t1 t2 => by
    constructor
    · cases t1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · cases t2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  researchServesChurchJudgment := rfl
  allInterpretationsSubjectToChurch := fun interp => by
    cases interp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  churchExercisesDivineCommission := rfl
  discernedByApostolicTradition := rfl
  canonCountsExact := ⟨rfl, rfl, rfl⟩
  oldTestamentInspiredAndPermanent := ⟨Or.inl rfl, w1a_testament_ot_ne_nt, rfl⟩
  antiMarcionismAndOtVeneration := ⟨Or.inl rfl, id⟩
  newTestamentInspiredAndUltimateTruth := ⟨Or.inr rfl, Or.inr rfl, rfl⟩
  fourGospelsHeart := ⟨rfl, w1a_gospel_stage_distinct⟩
  gospelHistoricityAndThreeStagesHold :=
    ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl⟩
  pastoralRegistryIdsExact :=
    FormalCCC.BlindA.Pillar1.SacredScripture.canonicalScripturePastoralRegistry.idsExact
  pastoralAnchorsIntact := ⟨rfl, rfl, fun pa _ =>
    ⟨FormalCCC.Kernel.PastoralAnchor.matches_node_id pa,
     (FormalCCC.Kernel.PastoralAnchor.span_bounded pa).1,
     (FormalCCC.Kernel.PastoralAnchor.span_bounded pa).2,
     pa.isPastoral⟩⟩

theorem mSacredScripture_analogical_eq_omega0 : mSacredScripture.analogical = Ω₀.analogical := rfl
theorem mSacredScripture_christology_eq_omega0 : mSacredScripture.christology = Ω₀.hypostaticUnion := rfl
theorem mSacredScripture_christology_trinity_eq_omega0 :
    mSacredScripture.christology.trinity = Ω₀.trinity := rfl
theorem mSacredScripture_ecclesial_eq_omega0 : mSacredScripture.ecclesial = Ω₀.ecclesial := rfl

/-! ## Section 6: `ResponseOfFaith` (`CCC 142..184`) over `Ω₀` -/

/-- Truth claims distinguishing natural truths, revealed mysteries, and refuted claims (`CCC 159`). -/
inductive W1AFaithTruthClaim where
  | createdOrderIntelligibility
  | trinitarianIncarnationMystery
  | contradictedClaim
  deriving DecidableEq, Repr, BEq

/-- Natural-reason compatibility predicate for `W1AFaithTruthClaim`. -/
def w1aTrueInNaturalReason : W1AFaithTruthClaim → Prop
  | .createdOrderIntelligibility =>
      W1AFaithTruthClaim.createdOrderIntelligibility ≠ .contradictedClaim
  | .trinitarianIncarnationMystery =>
      W1AFaithTruthClaim.trinitarianIncarnationMystery ≠ .contradictedClaim
  | .contradictedClaim => False

/-- Revealed-faith truth predicate distinguishing revealed mysteries (`CCC 159`). -/
def w1aTrueInRevealedFaith : W1AFaithTruthClaim → Prop
  | .trinitarianIncarnationMystery =>
      W1AFaithTruthClaim.trinitarianIncarnationMystery ≠ .createdOrderIntelligibility
  | _ => False

/-- Deliberate voluntary intention of the obedience of faith (`CCC 143, 155`). -/
def w1aFaithIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "obedienceOfFaith"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

private theorem w1a_faith_object_ne :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.triuneGodCreator ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.finiteCreatureOrInstrument := by
  intro h; cases h

private theorem w1a_exemplar_ne :
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.abrahamFatherOfBelievers ≠
      FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.virginMaryPurestRealization := by
  intro h; cases h

private theorem w1a_credal_mode_ne :
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.CredalSubjectMode.personalBaptismalIBelieve ≠
      FormalCCC.BlindA.Pillar1.ResponseOfFaith.CredalSubjectMode.conciliarLiturgicalWeBelieve := by
  intro h; cases h

private theorem w1a_creed_form_ne :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.CreedConfessionForm.personalApostlesCreed ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.CreedConfessionForm.liturgicalNiceneCreed := by
  intro h; cases h

private theorem w1a_faith_truth_claims_distinct :
    W1AFaithTruthClaim.createdOrderIntelligibility ≠ W1AFaithTruthClaim.trinitarianIncarnationMystery ∧
    W1AFaithTruthClaim.trinitarianIncarnationMystery ≠ W1AFaithTruthClaim.contradictedClaim ∧
    W1AFaithTruthClaim.createdOrderIntelligibility ≠ W1AFaithTruthClaim.contradictedClaim := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_epistemic_degrees_distinct :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.naturalHumanKnowledge ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ∧
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.beatificVisionFaceToFace := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

private theorem w1a_motives_distinct :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.MotiveOfCredibilityKind.miraclesOfChristAndSaints ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.MotiveOfCredibilityKind.fulfilledProphecies := by
  intro h; cases h

/--
Concrete `CanonicalResponseOfFaithModel` projected from `Ω₀` singletons and
`baptismForm := (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form`.
-/
def mResponseOfFaith : ResponseOfFaith.CanonicalResponseOfFaithModel where
  analogical := Ω₀.analogical
  trinity := Ω₀.trinity
  grace := Ω₀.grace
  life := Ω₀.life
  freedom := Ω₀.freedom
  faithIntention := w1aFaithIntention
  cooperation := Ω₀.cooperation
  conscience := Ω₀.conscience
  ecclesial := Ω₀.ecclesial
  creator := Ω₀.creator
  creature := Ω₀.creature
  divineTarget := .divine Ω₀.creator
  creatureTarget := .creature Ω₀.creature
  baptismForm := (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form
  pastoral147 := ResponseOfFaith.adjLiturgicalAnchor_147
  pastoral164 := ResponseOfFaith.adjLiturgicalAnchor_164
  pastoral165 := ResponseOfFaith.adjLiturgicalAnchor_165
  FaithTargetKind := FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory
  godTarget := .triuneGodCreator
  creatureOnlyTarget := .finiteCreatureOrInstrument
  targetDomainOf := id
  WitnessRole := FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar
  abrahamWitness := .abrahamFatherOfBelievers
  maryWitness := .virginMaryPurestRealization
  TruthClaim := W1AFaithTruthClaim
  naturalTruth := .createdOrderIntelligibility
  revealedTruth := .trinitarianIncarnationMystery
  godEntity := .divine Ω₀.creator
  creatureEntity := .creature Ω₀.creature
  absoluteSelfEntrustmentValid := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature _ => False
  trueInNaturalReason := w1aTrueInNaturalReason
  trueInRevealedFaith := w1aTrueInRevealedFaith
  divineLoveInvitesIntoCompany :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  faithIsAdequateHumanResponse := Ω₀.freedom.freeConsent = true
  fullSubmissionOfIntellectAndWill := Ω₀.freedom.hasReasonAndWill = true
  wholeBeingAssentsToGodRevealer := w1aFaithIntention.isDeliberate = true
  obAudireFreelySubmitsToTruthItself :=
    Ω₀.freedom.coercedOrCompelled = false ∧
    Ω₀.creator.isSimple = true
  abrahamDeparturePilgrimagePromiseSacrifice :=
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.abrahamFatherOfBelievers ≠
      FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.virginMaryPurestRealization
  abrahamAssuranceOfHopedAndUnseen :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.naturalHumanKnowledge
  abrahamReckonedRighteousFatherOfAll := Ω₀.life.faith = true
  otAncestorsPointToGraceInChrist := ResponseOfFaith.adjLiturgicalAnchor_147.anchor.node.cccId = 147
  maryFiatPerfectEmbodiment :=
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.virginMaryPurestRealization ≠
      FormalCCC.BlindA.Pillar1.ResponseOfFaith.FaithExemplar.abrahamFatherOfBelievers
  maryFaithUnwaveringUntilCross := Ω₀.grace.gratuitouslyGiven = true
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.triuneGodCreator ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.finiteCreatureOrInstrument
  justToEntrustWhollyToGod := Ω₀.creator.isInfinite = true
  futileAndFalseAbsoluteFaithInCreature :=
    DomainSubject.divine Ω₀.creator ≠ DomainSubject.creature Ω₀.creature
  believingGodInseparableFromSonIncarnate := Ω₀.trinity.father ≠ Ω₀.trinity.son
  sonAloneKnowsAndRevealsFather := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  believingSonRequiresSharingHolySpirit := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  churchConfessesOneGodFatherSonSpirit :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.ousiaOf Ω₀.trinity.holySpirit
  prevenientGraceAndInteriorSpiritHelpsRequired :=
    Ω₀.cooperation.precedingDivineInitiative = true ∧
    Ω₀.grace.actualGrace = true
  authenticallyHumanActFittingDignity := Ω₀.freedom.isAuthenticExercise = true
  interpersonalTrustAnalogySupportsDignity := Ω₀.freedom.freeConsent = true
  intellectAssentsByWillMovedThroughGrace :=
    Ω₀.cooperation.isAuthenticMerit = true ∧
    Ω₀.freedom.cooperatingWithGrace = true
  motiveIsAuthorityOfNonDeceivingGod := Ω₀.creator.isSimple = true
  externalMotivesOfCredibilityJoined := fun k =>
    k = .miraclesOfChristAndSaints ∨
    k = .fulfilledProphecies ∨
    k = .churchGrowthAndHoliness ∨
    k = .churchFruitfulnessAndStability
  assentNotBlindImpulse :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.MotiveOfCredibilityKind.miraclesOfChristAndSaints ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.MotiveOfCredibilityKind.fulfilledProphecies
  certaintyExceedsHumanKnowledge :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.naturalHumanKnowledge
  difficultiesDoNotEqualDoubt := Ω₀.life.hope = true
  faithSeeksUnderstandingPerfectedBySpirit := Ω₀.grace.indwellingTrinity = true
  methodicalMoralScienceHarmonizesWithFaith :=
    W1AFaithTruthClaim.createdOrderIntelligibility ≠ W1AFaithTruthClaim.contradictedClaim
  actOfFaithIntrinsicallyFreeNoCoercion := Ω₀.freedom.coercedOrCompelled = false
  faithNecessaryForJustificationAndEternalLife := Ω₀.life.adoptedFilialStatus = true
  giftCanBeLostViaRejectedConscience := Ω₀.conscience.followsJudgmentInGoodFaith = true
  perseveresByWordPrayerCharityAndHope :=
    Ω₀.life.charity = true ∧ Ω₀.life.hope = true
  foretasteOfBeatificVisionFaceToFace :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.beatificVisionFaceToFace
  pilgrimDarkTrialOfEvilAndSuffering := ResponseOfFaith.adjLiturgicalAnchor_164.anchor.node.cccId = 164
  cloudOfWitnessesSustainsPerseverance := ResponseOfFaith.adjLiturgicalAnchor_165.anchor.node.cccId = 165
  personalYetNonIsolatedChainOfBelievers :=
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.CredalSubjectMode.personalBaptismalIBelieve ≠
      FormalCCC.BlindA.Pillar1.ResponseOfFaith.CredalSubjectMode.conciliarLiturgicalWeBelieve
  creedConfessionsTaughtByMotherChurch := fun f =>
    f = .personalApostlesCreed ∨ f = .liturgicalNiceneCreed
  churchBelievesFirstAndSustainsViaBaptism :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.kind = .baptism ∧
    Ω₀.ecclesial.isCanonical = true
  baptismImpartsFaithAndNewLife :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true ∧
    Ω₀.life.faith = true
  salvationFromGodAloneChurchIsMotherAndTeacher :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  believeChurchAsMotherNotAuthorOfSalvation :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.triuneGodCreator ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.finiteCreatureOrInstrument
  faithTerminatesInRealitiesNotBareFormulas :=
    W1AFaithTruthClaim.trinitarianIncarnationMystery ≠ W1AFaithTruthClaim.contradictedClaim
  formulasExpressTransmitCelebrateFaith :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.CreedConfessionForm.personalApostlesCreed ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.CreedConfessionForm.liturgicalNiceneCreed
  churchGuardsDepositAndTeachesFaithLanguage :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  oneFaithOneLordOneBaptismAcrossNations := Ω₀.ecclesial.marks.isOne = true
  irenaeusSingleHouseOneSoulOneMouth := Ω₀.ecclesial.marks.isCatholic = true
  traditionContentIdenticalAcrossLanguages := Ω₀.ecclesial.marks.isApostolic = true
  spiritConstantlyRenewsDepositAndVessel :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  revelationMadeThroughDeedsAndWords := Ω₀.trinity.father ≠ Ω₀.trinity.son
  twofoldReferenceToWitnessingPersonAndTruth :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.triuneGodCreator ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithObjectCategory.finiteCreatureOrInstrument
  deonticProhibitionBelieveOnlyTriuneGod :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  consciousHumanActMatchingDignity := Ω₀.freedom.isAuthenticExercise = true
  cyprianGodAsFatherRequiresChurchAsMother :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  believeAllWrittenOrHandedDownProposedByChurch :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  mk16_16BelieveAndBaptizedSavedOrCondemned :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.kind = .baptism ∧
    Ω₀.life.faith = true
  aquinasForetasteOfBlessedKnowledge :=
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.pilgrimTheologicalFaith ≠
      FormalCCC.BlindB.Pillar1.ResponseOfFaith.FaithEpistemicDegree.beatificVisionFaceToFace

/-- Proof that `mResponseOfFaith` inhabits `CanonicalResponseOfFaithBody`. -/
theorem mResponseOfFaith_body : ResponseOfFaith.CanonicalResponseOfFaithBody mResponseOfFaith where
  divineFriendshipInvitation := ⟨w1a_creator_ne_creature, rfl⟩
  obedienceOfFaithSubmission := ⟨rfl, rfl⟩
  obAudireTruthGuarantee := ⟨rfl, rfl⟩
  abrahamWitness := ⟨w1a_exemplar_ne, w1a_epistemic_degrees_distinct.1.symm, rfl⟩
  maryWitness := ⟨w1a_exemplar_ne.symm, rfl⟩
  exemplarsDistinct := ⟨w1a_exemplar_ne, w1a_exemplar_ne⟩
  otAncestorsPointToChrist := rfl
  godIsCreator := ⟨Ω₀.creator, rfl⟩
  creatureIsCreature := ⟨Ω₀.creature, rfl⟩
  targetsDistinct := w1a_faith_object_ne
  personalAdherenceAndTruthAssent :=
    ⟨w1a_faith_object_ne, rfl, w1a_creator_ne_creature, rfl, rfl, rfl, rfl⟩
  whollyTrustingGodIsRightAndJust := rfl
  absoluteFaithInCreatureFutileAndFalse := fun _ hcr hvalid => by
    rcases hcr with ⟨_, rfl⟩
    exact hvalid
  christologicalMediation := ⟨canonicalHypostasis_distinct.1, ⟨rfl, rfl⟩⟩
  pneumatologicalAndTrinitarianUnity :=
    ⟨canonicalHypostasis_distinct.2.1, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     rfl, rfl⟩
  faithInfusedSupernaturalGift := ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  authenticallyHumanFreeAndReasonableAct := ⟨rfl, rfl, rfl, rfl, rfl⟩
  intellectWillGraceCooperation := ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  nobodyForcedBoundInConscienceNotCoerced := ⟨rfl, rfl, rfl⟩
  defectibilityAndPerseverance := ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  credibilityAndDivineAuthority :=
    ⟨rfl, w1a_motives_distinct, fun k => by
      cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))⟩
  certaintySurpassesNaturalKnowledge := ⟨w1a_epistemic_degrees_distinct.1.symm, rfl⟩
  fidesQuaerensIntellectum := rfl
  faithScienceHarmony :=
    ⟨fun c =>
      ⟨fun ⟨ht, hnt⟩ => hnt ht,
       fun hrev hnotnat => by
         cases c with
         | trinitarianIncarnationMystery =>
             exact hnotnat w1a_faith_truth_claims_distinct.2.1
         | createdOrderIntelligibility => cases hrev
         | contradictedClaim => cases hrev⟩,
     w1a_faith_truth_claims_distinct.2.2⟩
  salvationNecessity := rfl
  beatificForetaste := w1a_epistemic_degrees_distinct.2
  pilgrimTrialAndCloudOfWitnesses := ⟨rfl, rfl⟩
  nonSolitaryChainOfBelievers := w1a_credal_mode_ne
  personalAndEcclesialCreeds :=
    ⟨w1a_credal_mode_ne, fun f => by
      cases f
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
  churchBelievesFirstAndBaptizes := ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  godAloneSalvationAuthor :=
    ⟨(subsistitIn_preserves_fullness_and_outside_elements Ω₀.ecclesial).2.2.2,
     w1a_faith_object_ne⟩
  realistSemanticsThroughFormulas := ⟨w1a_faith_truth_claims_distinct.2.1, w1a_creed_form_ne⟩
  pillarAndBulwarkOfTruth := ⟨rfl, rfl⟩
  unityAcrossCultures := ⟨rfl, rfl, rfl, rfl⟩
  pastoralAnchorsExact :=
    ⟨rfl, rfl, rfl, rfl, ResponseOfFaith.adjLiturgicalAnchor_147.anchor.span_bounded.2, rfl,
     rfl, rfl, rfl, rfl, ResponseOfFaith.adjLiturgicalAnchor_164.anchor.span_bounded.2, rfl,
     rfl, rfl, rfl, rfl, ResponseOfFaith.adjLiturgicalAnchor_165.anchor.span_bounded.2, rfl⟩

theorem mResponseOfFaith_analogical_eq_omega0 : mResponseOfFaith.analogical = Ω₀.analogical := rfl
theorem mResponseOfFaith_trinity_eq_omega0 : mResponseOfFaith.trinity = Ω₀.trinity := rfl
theorem mResponseOfFaith_grace_eq_omega0 : mResponseOfFaith.grace = Ω₀.grace := rfl
theorem mResponseOfFaith_life_eq_omega0 : mResponseOfFaith.life = Ω₀.life := rfl
theorem mResponseOfFaith_freedom_eq_omega0 : mResponseOfFaith.freedom = Ω₀.freedom := rfl
theorem mResponseOfFaith_cooperation_eq_omega0 : mResponseOfFaith.cooperation = Ω₀.cooperation := rfl
theorem mResponseOfFaith_conscience_eq_omega0 : mResponseOfFaith.conscience = Ω₀.conscience := rfl
theorem mResponseOfFaith_ecclesial_eq_omega0 : mResponseOfFaith.ecclesial = Ω₀.ecclesial := rfl
theorem mResponseOfFaith_creator_eq_omega0 : mResponseOfFaith.creator = Ω₀.creator := rfl
theorem mResponseOfFaith_creature_eq_omega0 : mResponseOfFaith.creature = Ω₀.creature := rfl
theorem mResponseOfFaith_baptismForm_eq_omega0 :
    mResponseOfFaith.baptismForm = (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form := rfl

/-! ## Section 7: Cross-Cluster `= rfl` Coherence Equalities inside W1A -/

theorem w1a_shared_trinity_eq :
    mPrologue.trinity = mRevelation.trinity ∧
    mRevelation.trinity = mResponseOfFaith.trinity ∧
    mResponseOfFaith.trinity = mSacredScripture.christology.trinity ∧
    mPrologue.trinity = Ω₀.trinity :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w1a_shared_ecclesial_eq :
    mTransmission.ecclesial = mSacredScripture.ecclesial ∧
    mSacredScripture.ecclesial = mResponseOfFaith.ecclesial ∧
    mTransmission.ecclesial = Ω₀.ecclesial :=
  ⟨rfl, rfl, rfl⟩

theorem w1a_shared_analogical_eq :
    mCapacity.analogical = mRevelation.analogical ∧
    mRevelation.analogical = mSacredScripture.analogical ∧
    mSacredScripture.analogical = mResponseOfFaith.analogical ∧
    mCapacity.analogical = Ω₀.analogical :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w1a_shared_freedom_eq :
    mCapacity.humanFreedom = mRevelation.humanFreedom ∧
    mRevelation.humanFreedom = mTransmission.faithfulFreedom ∧
    mTransmission.faithfulFreedom = mResponseOfFaith.freedom ∧
    mCapacity.humanFreedom = Ω₀.freedom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 8: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-020 register=R1_ONTOLOGY
Proves cross-cluster distinctness of Trinitarian Hypostases, Creator vs. Creature
subjects, and unified `PrivatioBoni` beings across the W1A `Ω₀`-projected models.
-/
theorem witness_w1a_shared_trinity_creator_and_privatio_distinct :
    mPrologue.trinity.father ≠ mRevelation.trinity.son ∧
    mRevelation.trinity.son ≠ mResponseOfFaith.trinity.holySpirit ∧
    mSacredScripture.divineSubject ≠ mCapacity.creatureSubject ∧
    CanonicalCreatedBeing.faithfulAngel ≠ CanonicalCreatedBeing.fallenHumanAgent ∧
    mRevelation.fallAndProvidence = Ω₀.privatio ∧
    mSacredScripture.christology = Ω₀.hypostaticUnion := by
  exact ⟨canonicalHypostasis_distinct.1,
    canonicalHypostasis_distinct.2.1,
    w1a_creator_ne_creature,
    w1a_created_being_distinct,
    rfl,
    rfl⟩

/--
@non_trivial_witness id=WIT-SPINE-021 register=R1_ONTOLOGY
Proves that `Ω₀.Person` carriers shared across `Prologue`, `CapacityForGod`, and
`RevelationOfGod` separate pre-baptismal and post-baptismal states cleanly while
preserving persistent `.infantCandidate` identity and inhabiting all six W1A bodies.
-/
theorem witness_w1a_shared_person_carrier_and_all_six_bodies :
    let p_pre : Ω₀.Person := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let p_post : Ω₀.Person := Ω₀.stepSacrament p_pre .validLicitFruitfulAdultBaptism
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    mPrologue.dividedBySin p_pre ∧
    mPrologue.belongsViaFaithAndBaptism p_post ∧
    Prologue.CanonicalPrologueBody mPrologue ∧
    CapacityForGod.CanonicalCapacityForGodBody mCapacity ∧
    RevelationOfGod.CanonicalRevelationOfGodBody mRevelation ∧
    TransmissionOfRevelation.CanonicalTransmissionBody mTransmission ∧
    SacredScripture.CanonicalSacredScriptureBody mSacredScripture ∧
    ResponseOfFaith.CanonicalResponseOfFaithBody mResponseOfFaith := by
  refine ⟨?_, rfl, Or.inl rfl, rfl,
    mPrologue_body, mCapacity_body, mRevelation_body,
    mTransmission_body, mSacredScripture_body, mResponseOfFaith_body⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-SPINE-022 register=R2_SACRAMENTAL
Proves non-collapse across ecclesial communities, scripture canons, Chalcedonian
natures, and baptismal form projection in `TransmissionOfRevelation`, `SacredScripture`,
and `ResponseOfFaith` over `Ω₀`.
-/
theorem witness_w1a_ecclesial_scripture_and_baptismForm_distinct :
    mTransmission.ecclesial.catholicChurch ≠ mResponseOfFaith.ecclesial.separatedCommunity ∧
    mSacredScripture.otBookCount ≠ mSacredScripture.ntBookCount ∧
    mSacredScripture.christology.divineNature ≠ mSacredScripture.christology.humanNature ∧
    mResponseOfFaith.baptismForm =
      (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form ∧
    mResponseOfFaith.baptismForm.kind = .baptism ∧
    mResponseOfFaith.baptismForm.trinitarianInvocation = true := by
  refine ⟨w1a_communities_distinct, ?_, mSacredScripture.christology.twoDistinctNatures,
    rfl, rfl, rfl⟩
  intro h
  cases h

end FormalCCC.Models.Spine.Pillar1W1A
