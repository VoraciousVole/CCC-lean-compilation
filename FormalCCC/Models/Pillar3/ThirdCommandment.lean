import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment
import FormalCCC.BlindA.Pillar3.ThirdCommandment
import FormalCCC.Adjudicated.Pillar3.ThirdCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_19_ThirdCommandment` (`CCC 2168..2195`, `B63: 2189..2195`).

Tightened Option B invariants:
1. Projects all ten shared ontological, ecclesial, eschatological, grace, and
   moral-law singletons directly from `FormalCCC.Models.CanonicalUniverse.Ω₀`
   by `rfl` (`trinity`, `creator`, `creature`, `ecclesial`, `eschatology`,
   `life`, `virtueHabit`, `sinGravity`, `lawHierarchy`, `moralPreceptPolarity`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, `toKernelAct := Ω₀.toKernelAct`,
   `SacramentEvent := Ω₀.SacramentEvent`, and
   `toSacramentalConfig := Ω₀.toSacramentalConfig` by `rfl`, synchronizing every
   `personIs*` / `personHas*` predicate directly to `(Ω₀.personLedger p).*`
   by `rfl`.
3. Proves `CanonicalThirdCommandmentBody` inhabitation, instantiates
   `IP-2320 .. IP-2324` and all `B63` *In Brief* structures (`2189..2195`), and
   projects losslessly into `BlindA.Pillar3.ThirdCommandment`.
4. Exports strict non-vacuous witnesses (`WIT-2320 .. WIT-2322`).
-/

namespace FormalCCC.Models.Pillar3.ThirdCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment
open FormalCCC.Adjudicated.Pillar3.ThirdCommandment
open FormalCCC.BlindA.Pillar3.ThirdCommandment (
  SacredDayKind DayCreationRole ParishFunction CommunalWitnessDimension
  ImpossibilityAlternative LifeCultivationDimension SundaySanctificationPractice
  SocialDutyAgent
)
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete `Ω₀` Exemplars & Model Instantiation -/

/-- First distinct human exemplar on `Ω₀`: baptized adult Eucharistic communicant in grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.adultConvert, .eucharisticCommunicantInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: infant candidate prior to Baptism. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.infantCandidate, .preBaptismOriginalSin⟩

/-- Post-baptismal stage for `.infantCandidate` produced by `Ω₀.stepSacrament`. -/
def canonicalSecondPersonPostBaptism : Ω₀.Person :=
  Ω₀.stepSacrament canonicalSecondPerson .baptismWithVaingloryEvent

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2172 span=0..327 register=R3_DEONTIC
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2178 span=0..622 register=R2_SACRAMENTAL
@provenance ccc_id=2179 span=0..859 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2182 span=0..355 register=R2_SACRAMENTAL
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2186 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Concrete `Ω₀`-anchored witness instantiating `CanonicalThirdCommandmentModel`.
-/
def canonicalThirdCommandmentModel : CanonicalThirdCommandmentModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  life := Ω₀.life
  virtueHabit := Ω₀.virtueHabit
  sinGravity := Ω₀.sinGravity
  lawHierarchy := Ω₀.lawHierarchy
  moralPreceptPolarity := Ω₀.moralPreceptPolarity
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  personIsChild := fun p => (Ω₀.personLedger p).isChild
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personHasIndelibleBaptismalCharacter :=
    fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter
  personHasReceivedEucharist := fun p => (Ω₀.personLedger p).hasReceivedEucharist
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  unexcusedSundayNeglectAct := .mortalSinFullConsentAct
  excusedSundayAbsenceAct := .virtuousPrudenceAct
  SacramentEvent := Ω₀.SacramentEvent
  toSacramentalConfig := Ω₀.toSacramentalConfig
  sundayEucharistEvent := .validEucharistWorthy
  thirdCommandmentRecallsSabbathHoliness := adjPastoralAnchor_2170.node.cccId = 2170
  seventhDaySolemnRestHolyToLord :=
    DayCreationRole.seventhDayCreationRest ≠ DayCreationRole.firstDayFirstCreation
  groundedInSixDayCreationAndSeventhRest :=
    DayCreationRole.firstDayFirstCreation ≠ DayCreationRole.seventhDayCreationRest
  godBlessedAndHallowedSeventhDay :=
    DayCreationRole.seventhDayCreationRest ≠ DayCreationRole.eighthDayNewCreation
  divineActionModelsHumanRest := forbiddenBySundayRest .wholesomeRestAndLeisure = false
  haltsWorkSoOthersEspeciallyPoorRefreshed :=
    forbiddenBySundayRest .laborHinderingWorshipOrRest = true
  protestsServitudeOfWorkAndMoneyWorship :=
    forbiddenBySundayRest .businessConcernHinderingCore = true
  jesusRespectsSabbathHoliness := jesusApprovesOnSacredDay .showingMercyAndHonoringGod = true
  sabbathMadeForManNotManForSabbath :=
    jesusApprovesOnSacredDay .doingGoodAndSavingLife = true
  orientedToGoodMercyAndDivineHonor :=
    jesusApprovesOnSacredDay .doingHarmOrDestroyingLife = false
  sonOfManLordOfSabbath := SacredDayKind.sundayLordsDay ≠ SacredDayKind.seventhDaySabbath
  christRoseOnFirstDay :=
    DayCreationRole.firstDayFirstCreation ≠ DayCreationRole.eighthDayNewCreation
  firstDayRecallsFirstCreation :=
    DayCreationRole.firstDayFirstCreation = DayCreationRole.firstDayFirstCreation
  eighthDaySymbolizesNewCreation :=
    DayCreationRole.eighthDayNewCreation ≠ DayCreationRole.seventhDayCreationRest
  celebratedAsLordsDayForemostFeast :=
    allUniversalHolyDays.contains .sundayForemost = true
  sundayExpresslyDistinctFromSabbath :=
    SacredDayKind.sundayLordsDay ≠ SacredDayKind.seventhDaySabbath
  sundayFollowsSabbathChronologically :=
    aspectStatusOnSunday .ceremonialForm = (true, false)
  ceremonialObservanceReplacedBySunday :=
    aspectStatusOnSunday .ceremonialForm = (true, false)
  oldLawPrefiguredChristPassover := adjExodusPrefiguration_2170.fulfillmentCccIds = [2174, 2175]
  announcesEternalRestInGod :=
    aspectStatusOnSunday .moralWorshipDuty = (false, true)
  fulfillsNaturalMoralWorshipCommand :=
    aspectStatusOnSunday .moralWorshipDuty = (false, true)
  worshipIsOutwardVisiblePublicRegular :=
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .catholicRite = true
  preservesRhythmOfCreatorRedeemerPraise :=
    satisfiesMassPrecept .seventhDaySabbath .holyDayItself .catholicRite = false
  sundayEucharistHeartOfChurchLife :=
    (Ω₀.toSacramentalConfig .validEucharistWorthy).sacrament = .eucharist
  sundayForemostHolyDayOfObligation :=
    allUniversalHolyDays.length = 11
  observesUniversalHolyDay := fun d => d ∈ allUniversalHolyDays
  apostolicAssemblyNotNeglected :=
    evaluateMassObligation false false false false true = .graveSinDeliberateNeglect
  fullLiturgicalParticipationUntilDismissal :=
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .catholicRite = true
  dayGivenForPrayerRestAndJoy :=
    forbiddenBySundayRest .wholesomeRestAndLeisure = false
  parishStableCommunityUnderPastorAndBishop :=
    ParishFunction.gatherForSundayEucharist ≠ ParishFunction.practiceCharityAndBrotherlyLove
  parishPerformsFunction := fun
    | .gatherForSundayEucharist => true = true
    | .teachSavingDoctrine => true = true
    | .practiceCharityAndBrotherlyLove => true = true
  communalAssemblyPrayerSurpassesSolitaryHome :=
    CommunalWitnessDimension.communionInFaithAndCharity ≠
      CommunalWitnessDimension.mutualStrengtheningInHolySpirit
  faithfulBoundToParticipateInMass :=
    evaluateMassObligation true false false false true = .preceptFulfilled
  catholicRiteSameDayOrVigilSatisfies :=
    satisfiesMassPrecept .sundayLordsDay .precedingEveningVigil .catholicRite = true
  eucharistFoundationOfChristianPractice :=
    (Ω₀.toSacramentalConfig .validEucharistWorthy).isValid = true
  excusedBySeriousReason := fun c => excusesMassObligation c = true
  dispensableByOwnPastor :=
    evaluateMassObligation false false false true false = .pastorallyDispensed
  deliberateFailureIsGraveSin :=
    classifySinGravity (massAbsenceSinInput false false false true true) = .mortal
  manifestsCommunalWitness := fun
    | .belongingAndFidelityToChristAndChurch => true = true
    | .communionInFaithAndCharity => true = true
    | .testimonyToDivineHolinessAndHope => true = true
    | .mutualStrengtheningInHolySpirit => true = true
  recommendsAlternativeWhenImpossible := fun
    | .liturgyOfTheWordPerBishop =>
        evaluateMassObligation false true false false true = .impossibleUseAlternative
    | .personalPrayer =>
        ImpossibilityAlternative.personalPrayer ≠ ImpossibilityAlternative.familyPrayer
    | .familyPrayer =>
        ImpossibilityAlternative.familyPrayer ≠ ImpossibilityAlternative.groupOfFamiliesPrayer
    | .groupOfFamiliesPrayer =>
        ImpossibilityAlternative.groupOfFamiliesPrayer ≠
          ImpossibilityAlternative.liturgyOfTheWordPerBishop
  humanLifeWorkRestRhythm :=
    forbiddenBySundayRest .laborHinderingWorshipOrRest ≠
      forbiddenBySundayRest .wholesomeRestAndLeisure
  helpsEnjoyRestForDimension := fun
    | .familial => LifeCultivationDimension.familial ≠ LifeCultivationDimension.cultural
    | .cultural => LifeCultivationDimension.cultural ≠ LifeCultivationDimension.social
    | .social => LifeCultivationDimension.social ≠ LifeCultivationDimension.religious
    | .religious => LifeCultivationDimension.religious ≠ LifeCultivationDimension.familial
  refrainFromHinderingWorkAndActivities :=
    forbiddenBySundayRest .laborHinderingWorshipOrRest = true
  protectsWorshipJoyMercyAndRelaxation :=
    forbiddenBySundayRest .workOfMercy = false
  restExcusedByNeed := fun c => excusesRestObligation c = true
  excusesMustNotFormPrejudicialHabits :=
    excusesRestObligation .mereConvenience = false
  charitySeeksLeisureAcceptsJustWork :=
    forbiddenBySundayRest .justWorkFromCharityNecessity = false
  mindfulOfPoorUnableToRest :=
    SundaySanctificationPractice.goodWorksAndMercy ≠
      SundaySanctificationPractice.reflectionSilenceAndMeditation
  sanctifiesByPractice := fun
    | .goodWorksAndMercy =>
        SundaySanctificationPractice.goodWorksAndMercy ≠
          SundaySanctificationPractice.careForFamilyAndRelatives
    | .humbleServiceOfSickInfirmElderly =>
        SundaySanctificationPractice.humbleServiceOfSickInfirmElderly ≠
          SundaySanctificationPractice.goodWorksAndMercy
    | .careForFamilyAndRelatives =>
        SundaySanctificationPractice.careForFamilyAndRelatives ≠
          SundaySanctificationPractice.reflectionSilenceAndMeditation
    | .reflectionSilenceAndMeditation =>
        SundaySanctificationPractice.reflectionSilenceAndMeditation ≠
          SundaySanctificationPractice.humbleServiceOfSickInfirmElderly
  avoidUnnecessaryDemandsOnOthers :=
    forbiddenBySundayRest .unnecessaryDemandOnOthers = true
  temperanceAvoidsLeisureExcesses :=
    forbiddenBySundayRest .leisureExcessOrViolence = true
  dutyHolderEnsuresRestAndWorship := fun
    | .individualChristian => SocialDutyAgent.individualChristian ≠ SocialDutyAgent.publicAuthority
    | .publicAuthority => SocialDutyAgent.publicAuthority ≠ SocialDutyAgent.employer
    | .employer => SocialDutyAgent.employer ≠ SocialDutyAgent.individualChristian
  seekLegalHolidayRecognitionRespectingLiberty :=
    SocialDutyAgent.publicAuthority ≠ SocialDutyAgent.employer
  givePublicExampleAndDefendTraditions :=
    SocialDutyAgent.individualChristian ≠ SocialDutyAgent.employer
  requiredWorkLivedAsDayOfDeliverance :=
    forbiddenBySundayRest .justWorkFromCharityNecessity = false
  explicitObserveImperativeQuotedInBody := adjPastoralAnchor_2170.span.cccId = 2170
  sabbathRepresentsFirstCreationCompletion :=
    DayCreationRole.seventhDayCreationRest ≠ DayCreationRole.firstDayFirstCreation
  summaryUnqualifiedReplacementClaim :=
    aspectStatusOnSunday .ceremonialForm = (true, false)
  refrainFromBusinessConcernsByName :=
    forbiddenBySundayRest .businessConcernHinderingCore = true
  unconditionallyGuaranteesAllowance :=
    SocialDutyAgent.publicAuthority ≠ SocialDutyAgent.employer

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
Proves all ten shared singletons, `Person`, `Act`, `toKernelAct`, `SacramentEvent`,
`toSacramentalConfig`, all six `personLedger` predicates, and identity-preserving
`Ω₀.stepSacrament` project directly from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_thirdCommandment :
    canonicalThirdCommandmentModel.trinity = Ω₀.trinity ∧
    canonicalThirdCommandmentModel.creator = Ω₀.creator ∧
    canonicalThirdCommandmentModel.creature = Ω₀.creature ∧
    canonicalThirdCommandmentModel.ecclesial = Ω₀.ecclesial ∧
    canonicalThirdCommandmentModel.eschatology = Ω₀.eschatology ∧
    canonicalThirdCommandmentModel.life = Ω₀.life ∧
    canonicalThirdCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalThirdCommandmentModel.sinGravity = Ω₀.sinGravity ∧
    canonicalThirdCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalThirdCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity ∧
    canonicalThirdCommandmentModel.Person = Ω₀.Person ∧
    canonicalThirdCommandmentModel.Act = Ω₀.Act ∧
    canonicalThirdCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalThirdCommandmentModel.SacramentEvent = Ω₀.SacramentEvent ∧
    canonicalThirdCommandmentModel.toSacramentalConfig = Ω₀.toSacramentalConfig ∧
    canonicalThirdCommandmentModel.personIsChild = (fun p => (Ω₀.personLedger p).isChild) ∧
    canonicalThirdCommandmentModel.personIsLiving = (fun p => (Ω₀.personLedger p).isLiving) ∧
    canonicalThirdCommandmentModel.personIsBaptized = (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalThirdCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalThirdCommandmentModel.personHasIndelibleBaptismalCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter) ∧
    canonicalThirdCommandmentModel.personHasReceivedEucharist =
      (fun p => (Ω₀.personLedger p).hasReceivedEucharist) ∧
    canonicalSecondPersonPostBaptism =
      Ω₀.stepSacrament canonicalThirdCommandmentModel.secondPerson .baptismWithVaingloryEvent ∧
    canonicalSecondPersonPostBaptism.id = canonicalThirdCommandmentModel.secondPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

/-! ## Section 3: Body, `IP-2320..2324`, `B63` Entailments & `BlindA` Projection -/

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2169 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2172 span=0..327 register=R3_DEONTIC
@provenance ccc_id=2173 span=0..499 register=R3_DEONTIC
@provenance ccc_id=2174 span=0..641 register=R2_SACRAMENTAL
@provenance ccc_id=2175 span=0..591 register=R2_SACRAMENTAL
@provenance ccc_id=2176 span=0..374 register=R3_DEONTIC
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2178 span=0..622 register=R2_SACRAMENTAL
@provenance ccc_id=2179 span=0..859 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2181 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2182 span=0..355 register=R2_SACRAMENTAL
@provenance ccc_id=2183 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=2184 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2185 span=0..581 register=R3_DEONTIC
@provenance ccc_id=2186 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2187 span=0..729 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Proves `canonicalThirdCommandmentModel` satisfies `CanonicalThirdCommandmentBody`.
-/
theorem canonicalThirdCommandmentBody :
    CanonicalThirdCommandmentBody canonicalThirdCommandmentModel where
  lawHierarchyCanonical := rfl
  sinGravityCanonical := rfl
  preceptPolarityCanonical := rfl
  virtueHabitCanonical := rfl
  virtueHabitMatchesLife := rfl
  distinctPersons := by intro h; cases h
  neglectActEvil := rfl
  excusedActGood := rfl
  eucharistConfigIsEucharist := rfl
  eucharistConfigValid := rfl
  h2168 := ⟨rfl, (by intro h; cases h)⟩
  h2169 := ⟨(by intro h; cases h), (by intro h; cases h)⟩
  h2172 := ⟨rfl, rfl, rfl⟩
  h2173 := ⟨rfl, rfl, rfl, (by intro h; cases h)⟩
  h2174 := ⟨(by intro h; cases h), rfl, (by intro h; cases h), rfl⟩
  h2175 := ⟨(by intro h; cases h), rfl, rfl, rfl, rfl⟩
  h2176 := ⟨rfl, rfl, rfl⟩
  h2177 := ⟨rfl, rfl, fun d => by
    dsimp [canonicalThirdCommandmentModel, allUniversalHolyDays,
      FormalCCC.BlindA.Pillar3.ThirdCommandment.allUniversalHolyDays]
    cases d <;> simp⟩
  h2178 := ⟨rfl, rfl, rfl⟩
  h2179 := ⟨(by intro h; cases h), fun fn => by cases fn <;> rfl, (by intro h; cases h)⟩
  h2180 := ⟨rfl, rfl⟩
  h2181 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  h2182 := fun w => by cases w <;> rfl
  h2183 := fun alt => by cases alt <;> first | rfl | (intro h; cases h)
  h2184 := ⟨(by intro h; cases h), fun dim => by cases dim <;> (intro h; cases h)⟩
  h2185 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2186 :=
    ⟨(by intro h; cases h),
     fun p => by cases p <;> (intro h; cases h)⟩
  h2187 := ⟨rfl, rfl, fun a => by cases a <;> (intro h; cases h)⟩
  h2188 := ⟨(by intro h; cases h), (by intro h; cases h), rfl⟩
  eucharistImpliesBaptized := fun p h => by
    rcases p with ⟨_, st⟩
    cases st <;> (try cases h) <;> rfl

/-- @provenance ccc_id=2189 span=0..131 register=R3_DEONTIC -/
theorem canonicalInBrief2189_Core : InBrief2189_Core canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2189_core canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2189 span=0..131 register=R3_DEONTIC -/
theorem canonicalInBrief2189_Full : InBrief2189_Full canonicalThirdCommandmentModel :=
  body_entails_inBrief2189
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2190_Core : InBrief2190_Core canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2190_core canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2190_Full : InBrief2190_Full canonicalThirdCommandmentModel :=
  body_entails_inBrief2190
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => by intro h; cases h⟩

/-- @provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2191 : InBrief2191 canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2191 canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2192 span=0..230 register=R3_DEONTIC -/
theorem canonicalInBrief2192 : InBrief2192 canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2192 canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2193 span=0..275 register=R3_DEONTIC -/
theorem canonicalInBrief2193_Core : InBrief2193_Core canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2193_core canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2193 span=0..275 register=R3_DEONTIC -/
theorem canonicalInBrief2193_Full : InBrief2193_Full canonicalThirdCommandmentModel :=
  body_entails_inBrief2193
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    ⟨fun _ => rfl⟩

/-- @provenance ccc_id=2194 span=0..159 register=R3_DEONTIC -/
theorem canonicalInBrief2194_Core : InBrief2194_Core canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2194_core canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/-- @provenance ccc_id=2194 span=0..159 register=R3_DEONTIC -/
theorem canonicalInBrief2194_Full : InBrief2194_Full canonicalThirdCommandmentModel :=
  body_entails_inBrief2194
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    ⟨fun _ _ => by intro h; cases h⟩

/-- @provenance ccc_id=2195 span=0..119 register=R3_DEONTIC -/
theorem canonicalInBrief2195 : InBrief2195 canonicalThirdCommandmentModel :=
  body_directly_entails_inBrief2195 canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/--
@provenance ccc_id=2189 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2190 span=0..170 register=R2_SACRAMENTAL
@provenance ccc_id=2191 span=0..136 register=R2_SACRAMENTAL
@provenance ccc_id=2192 span=0..230 register=R3_DEONTIC
@provenance ccc_id=2193 span=0..275 register=R3_DEONTIC
@provenance ccc_id=2194 span=0..159 register=R3_DEONTIC
@provenance ccc_id=2195 span=0..119 register=R3_DEONTIC
Master *In Brief* `B63` entailment invoked on `canonicalThirdCommandmentModel`
with explicit concrete witnesses for `IP-2320 .. IP-2324`.
-/
theorem canonicalThirdCommandmentInBrief :
    ThirdCommandmentInBriefPredicates canonicalThirdCommandmentModel :=
  body_entails_thirdCommandment_inBrief
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ => rfl⟩
    ⟨fun _ _ => by intro h; cases h⟩
    ⟨fun _ _ => by intro h; cases h⟩

/--
@provenance ccc_id=2170 span=0..315 register=R4_PASTORAL
@provenance ccc_id=2171 span=0..219 register=R4_PASTORAL
Lossless covenant proclamation link projected from `Adjudicated`.
-/
def canonicalBlindAThirdCommandmentProclamation :
    FormalCCC.BlindA.Pillar3.ThirdCommandment.SabbathCovenantProclamationLink :=
  canonical_to_blindA_proclamation

/--
@provenance ccc_id=2168 span=0..140 register=R3_DEONTIC
@provenance ccc_id=2188 span=0..556 register=R3_DEONTIC
Lossless projection into `BlindA.Pillar3.ThirdCommandment.ThirdCommandmentBody`.
-/
def canonicalBlindAThirdCommandmentBody :
    FormalCCC.BlindA.Pillar3.ThirdCommandment.ThirdCommandmentBody :=
  canonical_to_blindA_body canonicalThirdCommandmentModel canonicalThirdCommandmentBody

/--
@provenance ccc_id=2177 span=0..625 register=R2_SACRAMENTAL
@provenance ccc_id=2180 span=0..360 register=R3_DEONTIC
Concrete instantiation of `adjudicated_sunday_eucharist_ex_opere_operato` on `Ω₀`.
-/
theorem canonical_sunday_eucharist_ex_opere_operato (g : Bool) :
    (canonicalThirdCommandmentModel.toSacramentalConfig
      canonicalThirdCommandmentModel.sundayEucharistEvent).sacrament = .eucharist ∧
    ({ canonicalThirdCommandmentModel.toSacramentalConfig
         canonicalThirdCommandmentModel.sundayEucharistEvent with
         minister :=
           { (canonicalThirdCommandmentModel.toSacramentalConfig
               canonicalThirdCommandmentModel.sundayEucharistEvent).minister with
             isInStateOfGrace := g } }).isValid = true :=
  adjudicated_sunday_eucharist_ex_opere_operato
    canonicalThirdCommandmentModel
    canonicalThirdCommandmentBody
    g

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2320 .. WIT-2322`) -/

/--
@non_trivial_witness id=WIT-2320 register=R1_ONTOLOGY
Proves distinct human exemplars (`firstPerson ≠ secondPerson`), Eucharistic
communicant ledger synchronization (`hasReceivedEucharist = true → isBaptized = true`),
identity-preserving Baptism transition on `.infantCandidate`, and pairwise distinct
Trinitarian Hypostases sharing one indivisible `Ousia`.
-/
theorem witness_thirdCommandment_persons_eucharist_and_trinity :
    let p_pre := canonicalThirdCommandmentModel.secondPerson
    let p_post := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    canonicalThirdCommandmentModel.firstPerson ≠ canonicalThirdCommandmentModel.secondPerson ∧
    canonicalThirdCommandmentModel.personHasReceivedEucharist
      canonicalThirdCommandmentModel.firstPerson = true ∧
    canonicalThirdCommandmentModel.personIsBaptized
      canonicalThirdCommandmentModel.firstPerson = true ∧
    canonicalThirdCommandmentModel.personHasReceivedEucharist p_pre = false ∧
    canonicalThirdCommandmentModel.personIsBaptized p_pre = false ∧
    canonicalThirdCommandmentModel.personIsBaptized p_post = true ∧
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    canonicalThirdCommandmentModel.trinity.father ≠
      canonicalThirdCommandmentModel.trinity.son ∧
    canonicalThirdCommandmentModel.trinity.son ≠
      canonicalThirdCommandmentModel.trinity.holySpirit ∧
    canonicalThirdCommandmentModel.trinity.father ≠
      canonicalThirdCommandmentModel.trinity.holySpirit ∧
    canonicalThirdCommandmentModel.trinity.ousiaOf
        canonicalThirdCommandmentModel.trinity.father =
      canonicalThirdCommandmentModel.trinity.ousiaOf
        canonicalThirdCommandmentModel.trinity.son := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2321 register=R3_DEONTIC
Proves opposite objective moral evaluations on `Ω₀.Act` (`unexcusedSundayNeglectAct`
vs. `excusedSundayAbsenceAct`), Mass obligation gravity vs. serious excuse and
impossibility routing, and *ex opere operato* validity of Sunday Eucharist independent
of the minister's state of grace.
-/
theorem witness_thirdCommandment_mass_gravity_and_eucharist :
    CanonicalAct.mortalSinFullConsentAct ≠ CanonicalAct.virtuousPrudenceAct ∧
    (canonicalThirdCommandmentModel.toKernelAct
      canonicalThirdCommandmentModel.unexcusedSundayNeglectAct).evaluateObjective = .morallyEvil ∧
    (canonicalThirdCommandmentModel.toKernelAct
      canonicalThirdCommandmentModel.excusedSundayAbsenceAct).evaluateObjective = .morallyGood ∧
    (canonicalThirdCommandmentModel.toKernelAct
      canonicalThirdCommandmentModel.unexcusedSundayNeglectAct).evaluateObjective ≠
      (canonicalThirdCommandmentModel.toKernelAct
        canonicalThirdCommandmentModel.excusedSundayAbsenceAct).evaluateObjective ∧
    evaluateMassObligation false false false false true = .graveSinDeliberateNeglect ∧
    evaluateMassObligation false true false false true = .impossibleUseAlternative ∧
    classifySinGravity (massAbsenceSinInput false false false true true) = .mortal ∧
    classifySinGravity (massAbsenceSinInput true false false true true) = .none ∧
    classifySinGravity (massAbsenceSinInput false true false true true) = .none ∧
    (canonicalThirdCommandmentModel.toSacramentalConfig
      canonicalThirdCommandmentModel.sundayEucharistEvent).sacrament = .eucharist ∧
    ({ canonicalThirdCommandmentModel.toSacramentalConfig
         canonicalThirdCommandmentModel.sundayEucharistEvent with
         minister :=
           { (canonicalThirdCommandmentModel.toSacramentalConfig
               canonicalThirdCommandmentModel.sundayEucharistEvent).minister with
             isInStateOfGrace := false } }).isValid = true := by
  have hm := adjudicated_mass_obligation_gravity_and_excusal
    canonicalThirdCommandmentModel canonicalThirdCommandmentBody
  have he := canonical_sunday_eucharist_ex_opere_operato false
  refine ⟨?_, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, ?_, hm.1, hm.2.2.2.2.1,
    hm.2.1, hm.2.2.1, hm.2.2.2.1, he.1, he.2⟩
  · intro h; cases h
  · rw [hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]; intro h; cases h

/--
@non_trivial_witness id=WIT-2322 register=R2_SACRAMENTAL
Proves all eleven universal holy days of obligation are pairwise distinct, Sabbath
ceremonial replacement vs. moral worship continuity, Catholic-rite vigil vs.
non-Catholic/Sabbath boundaries, hindering labor vs. works of mercy, and Kernel
separations (`LawHierarchy`, `SinGravity`, `MoralPreceptPolarity`).
-/
theorem witness_thirdCommandment_holydays_precepts_and_kernel :
    allUniversalHolyDays.length = 11 ∧
    allUniversalHolyDays.Nodup ∧
    aspectStatusOnSunday .ceremonialForm = (true, false) ∧
    aspectStatusOnSunday .moralWorshipDuty = (false, true) ∧
    satisfiesMassPrecept .sundayLordsDay .precedingEveningVigil .catholicRite = true ∧
    satisfiesMassPrecept .sundayLordsDay .holyDayItself .nonCatholicRite = false ∧
    satisfiesMassPrecept .seventhDaySabbath .holyDayItself .catholicRite = false ∧
    forbiddenBySundayRest .laborHinderingWorshipOrRest = true ∧
    forbiddenBySundayRest .workOfMercy = false ∧
    forbiddenBySundayRest .justWorkFromCharityNecessity = false ∧
    canonicalThirdCommandmentModel.lawHierarchy.oldLaw ≠
      canonicalThirdCommandmentModel.lawHierarchy.newLaw ∧
    canonicalThirdCommandmentModel.sinGravity.mortalSample ≠
      canonicalThirdCommandmentModel.sinGravity.venialSample ∧
    canonicalThirdCommandmentModel.moralPreceptPolarity.negativeSample.polarity ≠
      canonicalThirdCommandmentModel.moralPreceptPolarity.positiveSample.polarity := by
  have hs := adjudicated_sunday_structure_and_precept_rules
  have hk := adjudicated_kernel_distinctions_and_mercy_rest
    canonicalThirdCommandmentModel canonicalThirdCommandmentBody
  exact ⟨hs.2.2.1, hs.2.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2,
    hk.1, hk.2.1, hk.2.2.1⟩

end FormalCCC.Models.Pillar3.ThirdCommandment
