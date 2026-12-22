import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar1.CreedsIntro
import FormalCCC.Adjudicated.Pillar1.BelieveInOneGod
import FormalCCC.Adjudicated.Pillar1.GodTheAlmighty
import FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence
import FormalCCC.Adjudicated.Pillar1.HeavenAndEarth
import FormalCCC.Adjudicated.Pillar1.CreationOfMan
import FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

/-!
# Pillar 1 Wave 1B Spine Bundle over `Ω₀`

Wave-sharded Tightened Option B spine instantiating all 7 Pillar 1 Wave 1B clusters
(`P1_07_CreedsIntro`, `P1_08_BelieveInOneGod`, `P1_10_GodTheAlmighty`,
`P1_11_CreatorAndProvidence`, `P1_12_HeavenAndEarth`, `P1_13_CreationOfMan`,
`P1_14_TheFall_OriginalSin`) directly over the shared canonical universe `Ω₀`
(`FormalCCC.Models.CanonicalUniverse`), with zero modifications to any pre-spine module.

- All shared ontological singletons (`trinity`, `creator`, `creature`, `analogical`,
  `primaryCausality`, `secondaryCausality`, `creationGoodness`, `privatio`,
  `humanNature`, `originalSin`, `hypostaticUnion`, `ecclesial`, `grace`, `life`,
  `freedom`, `postFallFreedom`, `cooperation`) project from `Ω₀` by `rfl`.
- All `MoralAct` fields factor through `Ω₀.toKernelAct` by `rfl`.
- All `SacramentalConfig` fields factor through `Ω₀.toSacramentalConfig` by `rfl`.
- `CreatorAndProvidence.privatioBoni` and `TheFall_OriginalSin.privatio` (plus
  `GodTheAlmighty.privatio`) are definitionally equal to `Ω₀.privatio` (`rfl`).
- `mFall.adamNatureHost = .fallenAdamNature` (`suffersPrivation ∧ ¬ defectedFreedom`)
  is explicitly verified distinct from `.fallenHumanAgent`, `.fallenSatan`, and
  `.immaculateMary`.
-/

namespace FormalCCC.Models.Spine.Pillar1W1B

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Cluster 1 — `P1_07_CreedsIntro` (`CCC 185..198`) -/

/-- Historical creedal symbol carrier for `mCreedsIntro`. -/
inductive W1BHistoricalCreed where
  | romanApostlesSymbol
  | nicaeaConstantinopleSymbol
  | athanasianQuicumque
  | conciliarProfession
  | papalProfession
  deriving DecidableEq, Repr, BEq

private def w1bGenreMap :
    FormalCCC.BlindA.Pillar1.CreedsIntro.HistoricalCreedGenre → W1BHistoricalCreed
  | .ancientApostolicChurches => .romanApostlesSymbol
  | .quicumqueAthanasian => .athanasianQuicumque
  | .ecumenicalAndRegionalCouncils => .conciliarProfession
  | .papalProfessions => .papalProfession

private theorem w1bGenreMap_injective :
    ∀ g1 g2 : FormalCCC.BlindA.Pillar1.CreedsIntro.HistoricalCreedGenre,
      g1 ≠ g2 → w1bGenreMap g1 ≠ w1bGenreMap g2 := by
  intro g1 g2 hne
  cases g1 <;> cases g2 <;>
    first
    | exact absurd rfl hne
    | (intro h; cases h)

/-- Canonical `CreedsIntro` witness projected directly from `Ω₀`. -/
def mCreedsIntro : FormalCCC.Adjudicated.Pillar1.CreedsIntro.CanonicalCreedsIntroModel where
  Believer := Ω₀.Person
  Catechumen := Ω₀.Person
  HistoricalSymbol := W1BHistoricalCreed
  trinity := Ω₀.trinity
  baptismalConfig := Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  creation := Ω₀.creationGoodness
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  pastoral188 := FormalCCC.Adjudicated.Pillar1.CreedsIntro.adjPastoralAnchor_188
  liturgical197 := FormalCCC.Adjudicated.Pillar1.CreedsIntro.adjLiturgicalAnchor_197
  symbolonRoleHeld := fun s =>
    s = .recognitionSealHalves ∨ s = .catecheticalSummaryCollection
  creedFostersTriuneAndEcclesialCommunion := true
  pledgesPersonalToEcclesial := fun b => (Ω₀.personLedger b).isBaptized = true
  sharesNormativeConfessionLanguage := fun b => (Ω₀.personLedger b).isBaptized = true
  normativeLanguageUnitesAllInSameConfession :=
    ({ id := .adultConvert, stage := .baptizedInGrace } : CanonicalPerson) ≠
      ({ id := .infantCandidate, stage := .preBaptismOriginalSin } : CanonicalPerson)
  apostolicBriefNormativeFormulaForAll :=
    ({ id := .catechumen, stage := .catechumenDesire } : CanonicalPerson) ≠
      ({ id := .adultConvert, stage := .baptizedInGrace } : CanonicalPerson)
  receivesBaptismalSynthesis := fun _ => Ω₀.ecclesial.isCanonical = true
  scriptureSuppliesEssentialTruths := fun s =>
    s = .oldTestamentCorpus ∨ s = .newTestamentCorpus
  mustardSeedCompactnessHoldingTrueReligion := true
  validDesignation := fun d =>
    d = .professionOfFaith ∨ d = .creedCredo ∨ d = .symbolOfFaith
  creedNamedFromLatinCredo :=
    FormalCCC.BlindA.Pillar1.CreedsIntro.CreedDesignation.creedCredo ≠
      .professionOfFaith
  chapterPerson := fun
    | .firstPersonCreation => .father
    | .secondPersonRedemption => .son
    | .thirdPersonSanctification => .holySpirit
  threefoldChapterWorksDeclared :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  threePartsDistinctYetInterconnected := true
  bodilyMembersArticulationAnalogy :=
    FormalCCC.BlindA.Pillar1.CreedsIntro.CreedThreefoldChapter.firstPersonCreation ≠
      .thirdPersonSanctification
  articleCount := 12
  twelveSymbolizesApostolicFullness :=
    Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  godIsFirstAndLastAlphaOmega :=
    canonicalCreatorSubject ≠ canonicalCreatureSubject
  genreWitnessed := w1bGenreMap
  respondsToDifferentErasNeeds :=
    FormalCCC.BlindA.Pillar1.CreedsIntro.HistoricalCreedGenre.ancientApostolicChurches ≠
      .papalProfessions
  supersededOrIrrelevant := fun _ => False
  deepensFaithOfAllEras := fun s =>
    s = .romanApostlesSymbol ∨ s = .nicaeaConstantinopleSymbol ∨
    s = .athanasianQuicumque ∨ s = .conciliarProfession ∨ s = .papalProfession
  majorSymbolOf := fun
    | .apostlesCreed => .romanApostlesSymbol
    | .nicenoConstantinopolitanCreed => .nicaeaConstantinopleSymbol
  twoSpecialCreedsInChurchLife :=
    FormalCCC.BlindA.Pillar1.CreedsIntro.MajorCreedKind.apostlesCreed ≠
      .nicenoConstantinopolitanCreed
  apostlesCreedAncientRomanBaptismalSymbol :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  nicaeaYear := 325
  constantinopleYear := 381
  commonToGreatChurchesEastAndWest := Ω₀.ecclesial.isCanonical = true
  apostlesCreedOldestRomanCatechism :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  apostlesOutlineCompletedByNiceneDetail := true
  niceneMoreExplicitAndDetailed :=
    W1BHistoricalCreed.romanApostlesSymbol ≠ .nicaeaConstantinopleSymbol
  baptismalCharacterIndelibleNonRepeatableProp :=
    (evaluateSacrament (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism)).character.indelible = true ∧
    (evaluateSacrament (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism)).character.nonRepeatable = true
  triuneEssenceAndHypostasesNonCollapseProp :=
    (∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia) ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  threeWorksFullyCanonicalProp :=
    Ω₀.creationGoodness.isCanonical = true ∧
    Ω₀.hypostaticUnion.isCanonical = true ∧
    Ω₀.ecclesial.isCanonical = true
  petrineCollegialEcclesialFullnessProp :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true

/-- Proof that `mCreedsIntro` satisfies `CanonicalCreedsIntroBody`. -/
theorem mCreedsIntro_body :
    FormalCCC.Adjudicated.Pillar1.CreedsIntro.CanonicalCreedsIntroBody mCreedsIntro where
  personalPledgeRequiresCommonLanguage :=
    ⟨fun _ h => h, (by intro h; cases h)⟩
  apostolicBriefAndBaptismalSynthesis :=
    ⟨(by intro h; cases h),
     (fun _ => rfl),
     (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl),
     (by intro h; cases h),
     rfl⟩
  allThreeDesignationsHold :=
    ⟨(fun d => by
       cases d
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl)),
     (by intro h; cases h)⟩
  baptismalRuleValidAndTriune :=
    ⟨rfl, rfl, rfl,
     canonicalHypostasis_distinct.1,
     canonicalHypostasis_distinct.2.1,
     canonicalHypostasis_distinct.2.2,
     Ω₀.trinity.oneIndivisibleOusia⟩
  threeChaptersMapDistinctlyToTriad :=
    ⟨rfl, rfl, rfl, ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩⟩
  twelveApostolicArticlesHold :=
    ⟨rfl, (by intro h; cases h), rfl, rfl⟩
  historicalGenresPairwiseDistinct :=
    ⟨w1bGenreMap_injective, (by intro h; cases h)⟩
  noEarlierCreedSuperseded :=
    ⟨(fun sym => by
       refine ⟨id, ?_⟩
       cases sym <;> simp [mCreedsIntro]),
     (by intro h; cases h),
     (by intro h; cases h)⟩
  apostlesCreedRomanBaptismalAndPetrine := ⟨rfl, rfl, rfl⟩
  niceneFirstTwoCouncilsAndEastWestCommon := ⟨rfl, rfl, by show 325 < 381; omega, rfl⟩
  apostlesOutlineCompletedByNiceneDetailHolds := ⟨rfl, rfl, (by intro h; cases h)⟩
  beginsWithGodAlphaOmegaFatherAndCreation :=
    ⟨rfl, rfl, rfl, Ω₀_analogical_creator_and_two_creatures_distinct.1⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreedsIntro.adjPastoralAnchor_188.span_bounded.2,
     rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreedsIntro.adjLiturgicalAnchor_197.anchor.span_bounded.2,
     rfl,
     (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl),
     rfl⟩

/-! ## Section 2: Cluster 2 — `P1_08_BelieveInOneGod` (`CCC 199..231`) -/

/-- Two-element deity-candidate carrier separating the one true God from a rival idol. -/
inductive W1BDeityCandidate where
  | oneTrueLord
  | rivalIdol
  deriving DecidableEq, Repr, BEq

/-- Two-element worship-target carrier separating Creator worship from creaturely substitution. -/
inductive W1BWorshipTarget where
  | creatorAdoration
  | creaturelySubstitute
  deriving DecidableEq, Repr, BEq

private def w1bOneGodPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "SubsistentBeingTruthLove"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "finiteCreatureSpeech"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

private def w1bOneGodBridge : AnalogicalBridge :=
  { predicate := w1bOneGodPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

private def w1bIdolatrousEnd : IntentionEnd :=
  { targetLabel := "preferCreatureOverGod"
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := true }

/-- Canonical `BelieveInOneGod` witness projected directly from `Ω₀`. -/
def mBelieveInOneGod : FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.CanonicalBelieveInOneGodModel where
  DeityCandidate := W1BDeityCandidate
  trueGod := .oneTrueLord
  rivalIdol := .rivalIdol
  isTrueGod := fun d => d = .oneTrueLord
  WorshipTarget := W1BWorshipTarget
  oneTrueCreatorTarget := .creatorAdoration
  createdSubstituteTarget := .creaturelySubstitute
  HumanPerson := Ω₀.Person
  isHuman := fun _ => True
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  godEntity := canonicalCreatorSubject
  creatureEntity := canonicalCreatureSubject
  namedPredicate := w1bOneGodPredicate
  purifiedBridge := w1bOneGodBridge
  humanFreedom := Ω₀.freedom
  rightOrderingIntention := (Ω₀.toKernelAct .monotheisticOrderAct).intention.voluntary
  monotheisticOrderAct := Ω₀.toKernelAct .monotheisticOrderAct
  idolatrousSubstitutionAct := Ω₀.toKernelAct .idolatrousSubstitutionAct
  idolatrousAttachmentEnd := w1bIdolatrousEnd
  pastoral209 := FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.adjPastoralAnchor_209
  pastoral227 := FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.adjPastoralAnchor_227
  reverentialTitleUsed := fun t => t = .hebrewAdonai ∨ t = .greekKyrios
  titleModesObserved := fun m =>
    m = .unutteredSacredTetragrammaton ∨
    m = .reverentSubstitutionAdonaiKyrios ∨
    m = .christianConfessionJesusIsLord
  jesusAcclaimedUnderKyriosTitle :=
    FormalCCC.BlindA.Pillar1.BelieveInOneGod.SacredNameLiturgicalTitle.hebrewAdonai ≠ .greekKyrios
  trustsProvidenceInAllCircumstances := Ω₀.freedom.isAuthenticExercise = true
  godAloneSufficientAmidPassingWorld := Ω₀.creator.isEternal = true
  firstArticleFoundationForAllOthers := W1BDeityCandidate.oneTrueLord ≠ .rivalIdol
  subsequentArticlesDependOnFirst := Ω₀.creator.isSimple = true
  creedSituatesWorldAndHumanityInGod := canonicalCreatorSubject ≠ canonicalCreatureSubject
  niceneOnenessInseparableFromExistence :=
    ∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia
  oneInNatureSubstanceEssence :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.godOusia
  shemaWholeHeartSoulMightLove :=
    W1BWorshipTarget.creatorAdoration ≠ .creaturelySubstitute
  prophetsSummonAllNationsToSoleGod := Ω₀.creator.isInfinite = true
  jesusConfirmsShemaAndDisclosesSelfAsLord := Ω₀.trinity.father ≠ Ω₀.trinity.son
  spiritLordAndLifegiverNoDivision := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  lateranIVOneSimpleInfiniteImmutableTrinity :=
    Ω₀.creator.isSimple = true ∧ Ω₀.creator.isInfinite = true
  receivesAllBeingFromGod := fun e => ∃ cr, e = .creature cr
  isSelfSubsistentBeing := fun e => ∃ c, e = .divine c
  nameDimensionsActive := fun d =>
    d = .transcendentPlenitudeOfBeing ∨ d = .abidingCovenantalPresence ∨
    d = .forgivingSteadfastMercy ∨ d = .unfailingGoverningTruth
  nameDisclosesPersonalEssenceNotAnonymousForce :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.father = .paternity
  namingRendersAccessibleAndAddressable := w1bOneGodPredicate.viaAffirmationis = true
  burningBushSinaiFundamentalForBothCovenants := Ω₀.creator.isEternal = true
  patriarchalGodTranscendsSpaceTimeToLiberate := canonicalCreatorSubject ≠ canonicalCreatureSubject
  yhwhRevealedYetHiddenIneffableMystery :=
    w1bOneGodPredicate.viaNegationis = true ∧ w1bOneGodPredicate.maiorDissimilitudo = true
  hiddenGodAboveHumanGraspYetNear := w1bOneGodPredicate.isProperlyPurified = true
  everlastingFaithfulnessPastAndSavingPresenceFuture := Ω₀.creator.isEternal = true
  holinessExposesSinAndEmpowersMercifulPardon :=
    (Ω₀.toKernelAct .monotheisticOrderAct).isIntegralGood = true
  ex34ProclaimsMercifulGraciousAboundingHesedEmet := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  crossLiftedUpDisclosesJesusBearsIAmName :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  transcendentImmutabilityAcrossPerishableCosmos := Ω₀.creator.isInfinite = true
  uniqueGodWithoutRivalsTranscendsHistory := W1BDeityCandidate.oneTrueLord ≠ .rivalIdol
  godAloneIsPlenitudeOfBeing := canonicalCreatorSubject ≠ canonicalCreatureSubject
  heWhoIsAboundsInSteadfastLoveAndFaithfulness := Ω₀.creator.isSimple = true
  everyWorkDisplaysKindnessAndConstancy := Ω₀.creator.isEternal = true
  godIsTruthItselfWhosePromisesNeverDeceive := w1bOneGodBridge.divineAttributionValid = true
  originalFallRootedInTemptersLieDoubtingWord :=
    (Ω₀.toKernelAct .idolatrousSubstitutionAct).object.isIntrinsicallyDisordered = true
  truthAsCreativeWisdomGoverningAndImpartingKnowledge := Ω₀.creator.isInfinite = true
  trueInstructionAndSonWitnessingToTruth :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  sheerGratuitousLoveSoleMotiveForElectionAndPardon := Ω₀.creator.isSimple = true
  covenantLoveImagesActive := fun img =>
    img = .fatherlyAffection ∨ img = .surpassingMaternalTenderness ∨ img = .enduringNuptialFidelity
  paternalMaternalNuptialLoveGivesOnlySon := Ω₀.trinity.father ≠ Ω₀.trinity.son
  everlastingLoveEnduresBeyondMountains := Ω₀.creator.isEternal = true
  deusCaritasEstVeryBeingIsLove :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  eternalTriuneLoveExchange :=
    ∀ h1 h2 : Ω₀.trinity.DivineHypostasis, Ω₀.trinity.perichoresis h1 h2
  humanityDestinedToShareExchange :=
    ({ id := .adultConvert, stage := .baptizedInGrace } : CanonicalPerson) ≠
      ({ id := .infantCandidate, stage := .preBaptismOriginalSin } : CanonicalPerson)
  consequenceActive := fun k =>
    k = .recognizeMajestyAndServeFirst ∨ k = .liveInThanksgiving ∨
    k = .recognizeUniversalHumanDignity ∨ k = .detachedOrderedUseOfCreatures ∨
    k = .trustProvidenceInAdversity
  faithAndWholeLoveShapeAllLife := Ω₀.freedom.isAuthenticExercise = true
  knowsGreatnessAndServesGodFirst :=
    (Ω₀.toKernelAct .monotheisticOrderAct).isIntegralGood = true
  livesInThanksgivingAsTotalRecipient := Ω₀.creature.isFinite = true
  bearsGodImageAndLikeness := fun _ => Ω₀.humanNature.formsSingleHumanNature = true
  sharesEqualUnityAndDignity := fun _ => Ω₀.humanNature.bodyIsGood = true
  orderedUseOfCreaturesTowardGod :=
    (Ω₀.toKernelAct .monotheisticOrderAct).evaluateObjective = .morallyGood
  detachFromAnythingTurningAwayFromGod :=
    (Ω₀.toKernelAct .idolatrousSubstitutionAct).evaluateObjective = .morallyEvil
  supremeBeingUniqueWithoutEqual := W1BDeityCandidate.oneTrueLord ≠ .rivalIdol
  ifNotOneThenNotGod := ∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia
  turnToGodAloneAsFirstOriginAndUltimateGoal := canonicalCreatorSubject ≠ canonicalCreatureSubject
  neitherPreferNorSubstituteAnythingForGod :=
    (Ω₀.toKernelAct .monotheisticOrderAct).evaluateObjective = .morallyGood ∧
    (Ω₀.toKernelAct .idolatrousSubstitutionAct).evaluateObjective = .morallyEvil
  augustineIfYouUnderstoodNotGod :=
    Ω₀.creator.isInfinite = true ∧ w1bOneGodPredicate.isProperlyPurified = true

/-- Proof that `mBelieveInOneGod` satisfies `CanonicalBelieveInOneGodBody`. -/
theorem mBelieveInOneGod_body :
    FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.CanonicalBelieveInOneGodBody mBelieveInOneGod where
  creedFirstArticlePrimacy :=
    ⟨(by intro h; cases h), rfl, Ω₀_analogical_creator_and_two_creatures_distinct.1⟩
  niceneUnityAndExistence :=
    ⟨Ω₀.trinity.oneIndivisibleOusia, rfl, (by intro h; cases h), rfl, fun _ hd => hd⟩
  shemaAndPropheticCall := ⟨(by intro h; cases h), rfl⟩
  trinitarianOneSimpleGod :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     ⟨rfl, rfl⟩, rfl, rfl, rfl,
     Ω₀.trinity.oneIndivisibleOusia,
     canonicalHypostasis_distinct.1,
     canonicalHypostasis_distinct.2.1,
     canonicalHypostasis_distinct.2.2⟩
  nameRevelationAndHoliness :=
    ⟨rfl, rfl, rfl,
     Ω₀_analogical_creator_and_two_creatures_distinct.1,
     ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  sinaiMercyAndPlenitudeOfBeing :=
    ⟨canonicalHypostasis_distinct.2.2, rfl, rfl, (by intro h; cases h),
     Ω₀_analogical_creator_and_two_creatures_distinct.1,
     (fun d => by
       cases d
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl))),
     ⟨Ω₀.creator, rfl⟩,
     ⟨Ω₀.creature, rfl⟩,
     trivial,
     ⟨Ω₀.creator, rfl⟩,
     (fun _ ⟨cr, hcr⟩ => ⟨⟨cr, hcr⟩, by rintro ⟨_, hc⟩; rw [hc] at hcr; cases hcr⟩),
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  truthAndLoveEssence :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun img => by
       cases img
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl)),
     canonicalHypostasis_distinct.1, rfl,
     ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩,
     Ω₀.trinity.perichoresisTotal,
     (by intro h; cases h),
     Ω₀.trinity.perichoresisTotal⟩
  deonticAndImagoDeiConsequences :=
    ⟨rfl,
     (fun k => by
       cases k
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
     rfl, rfl,
     (fun _ _ => ⟨rfl, rfl⟩),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.adjPastoralAnchor_209.span_bounded.2,
     (fun t => by cases t <;> first | exact Or.inl rfl | exact Or.inr rfl),
     (fun m => by
       cases m
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl)),
     (by intro h; cases h),
     rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.BelieveInOneGod.adjPastoralAnchor_227.span_bounded.2,
     rfl, rfl⟩

/-! ## Section 3: Cluster 3 — `P1_10_GodTheAlmighty` (`CCC 268..278`) -/

/-- Action-proposal carrier separating wise, just omnipotent acts from arbitrary proposals. -/
inductive W1BAlmightyProposal where
  | wiseJustCreationAndPardon
  | arbitraryUnjustProposal
  deriving DecidableEq, Repr, BEq

/-- Two-element creed-article carrier separating natural truths from supernatural mysteries. -/
inductive W1BAlmightyArticle where
  | visibleCreationOrder
  | paschalResurrectionMystery
  deriving DecidableEq, Repr, BEq

private def w1bAlmightyPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "NonArbitraryWiseJustOmnipotence"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "finiteCreaturePower"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

private def w1bAlmightyBridge : AnalogicalBridge :=
  { predicate := w1bAlmightyPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Canonical `GodTheAlmighty` witness projected directly from `Ω₀`. -/
def mGodTheAlmighty : FormalCCC.Adjudicated.Pillar1.GodTheAlmighty.CanonicalGodTheAlmightyModel where
  ActionProposal := W1BAlmightyProposal
  HumanBeliever := Ω₀.Person
  CreedArticle := W1BAlmightyArticle
  creator := Ω₀.creator
  creationCausality := Ω₀.primaryCausality
  adoptionLife := Ω₀.life
  analogical := Ω₀.analogical
  powerBridge := w1bAlmightyBridge
  godEntity := canonicalCreatorSubject
  creatureEntity := canonicalCreatureSubject
  trinity := Ω₀.trinity
  privatio := Ω₀.privatio
  soleAttributeNamedInCreedWithVitalImpact :=
    FormalCCC.BlindA.Pillar1.GodTheAlmighty.OmnipotenceMark.universalScope ≠ .paternalLove
  markAffirmed := fun m =>
    m = .universalScope ∨ m = .paternalLove ∨ m = .mysteriousWeaknessParadox
  scriptureConfessesUniversalLordship := Ω₀.primaryCausality.exNihilo = true
  nothingImpossibleWithGod := canonicalCreatorSubject ≠ canonicalCreatureSubject
  disposesCosmicOrderAndHistoryByWill := Ω₀.primaryCausality.sustainsInBeing = true
  heavenAndEarthOrderWhollySubjectToGod := Ω₀.primaryCausality.movesWithoutViolatingFreedom = true
  governsHeartsAndHistoricalEvents := Ω₀.creator.isEternal = true
  noneCanWithstandDivineStrength := Ω₀.creator.isInfinite = true
  fatherhoodAndPowerCoIlluminate :=
    FormalCCC.BlindA.Pillar1.GodTheAlmighty.FatherlyOmnipotenceMode.providentNeedCare ≠
      .mercifulSinForgiveness
  fatherlyModeReal := fun f =>
    f = .providentNeedCare ∨ f = .filialAdoptionGift ∨ f = .mercifulSinForgiveness
  mercyForgivenessIsZenithOfPower :=
    Ω₀.life.adoptedFilialStatus = true ∧ Ω₀.life.grace.gratuitouslyGiven = true
  inDivinePower := fun p => p = .wiseJustCreationAndPardon
  withinDivineEssence := fun p => p = .wiseJustCreationAndPardon
  withinDivineWill := fun p => p = .wiseJustCreationAndPardon
  withinDivineIntellect := fun p => p = .wiseJustCreationAndPardon
  withinDivineWisdom := fun p => p = .wiseJustCreationAndPardon
  withinDivineJustice := fun p => p = .wiseJustCreationAndPardon
  evilExperienceTestsFaithAndCanSuggestAbsence :=
    CanonicalCreatedBeing.faithfulAngel ≠ .fallenSatan
  sonVoluntaryHumiliationAndResurrectionConquersEvil :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.privatio.providenceDrawsGoodFromEvil = true
  crucifiedChristManifestsDivinePowerAndWisdom :=
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  christWeaknessStrongerAndFoolishnessWiser := Ω₀.creator.isSimple = true
  resurrectionDisplaysImmeasurablePowerInBelievers := Ω₀.life.isActive = true
  faithAloneDiscernsMysteriousPowerAmidWeakness :=
    FormalCCC.BlindA.Pillar1.GodTheAlmighty.OmnipotenceMark.mysteriousWeaknessParadox ≠
      .universalScope
  faithGloriesInWeaknessDrawingChristPower :=
    ({ id := .adultConvert, stage := .baptizedInGrace } : CanonicalPerson) ≠
      ({ id := .infantCandidate, stage := .preBaptismOriginalSin } : CanonicalPerson)
  virginMarySupremeExemplarOfOmnipotenceFaith :=
    CanonicalCreatedBeing.immaculateMary ≠ .fallenAdamNature
  maryBelievedNothingImpossibleAndMagnifiedLord :=
    W1BAlmightyArticle.visibleCreationOrder ≠ .paschalResurrectionMystery
  isBeliever := fun h => (Ω₀.personLedger h).hasSanctifyingGrace = true
  hasGraspedDivineOmnipotence := fun h => (Ω₀.personLedger h).hasSanctifyingGrace = true
  ordinaryNaturalOrder := fun a => a = .visibleCreationOrder
  surpassesNaturalOrder := fun a => a = .paschalResurrectionMystery
  reasonAssentsWithoutHesitation := fun h a =>
    (Ω₀.personLedger h).hasSanctifyingGrace = true ∧
    (a = .visibleCreationOrder ∨ a = .paschalResurrectionMystery)
  fixatingOmnipotenceConfirmsFaithAndHope := Ω₀.life.faith = true ∧ Ω₀.life.hope = true
  jobConfessesUnthwartedPurpose :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧ Ω₀.creator.isInfinite = true
  churchLiturgicalPrayerInvokesAlmightyEternal :=
    Ω₀.creator.isEternal = true ∧ w1bAlmightyBridge.divineAttributionValid = true
  convertsFromSinRestoresFriendshipByGrace :=
    Ω₀.life.adoptedFilialStatus = true ∧ Ω₀.life.grace.gratuitouslyGiven = true
  missalCollectHighlightsMercyAndPardon := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  believingAlmightyLoveGroundsTriuneEconomy :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit

/-- Proof that `mGodTheAlmighty` satisfies `CanonicalGodTheAlmightyBody`. -/
theorem mGodTheAlmighty_body :
    FormalCCC.Adjudicated.Pillar1.GodTheAlmighty.CanonicalGodTheAlmightyBody mGodTheAlmighty where
  creedAlmightyMarks :=
    ⟨(by intro h; cases h),
     (fun m => by
       cases m
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl))⟩
  universalLordshipAndCreationGround :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     Ω₀_analogical_creator_and_two_creatures_distinct.1,
     rfl, rfl, rfl, rfl⟩
  paternalMercyAndAdoption :=
    ⟨(by intro h; cases h),
     (fun f => by
       cases f
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl)),
     rfl, rfl, ⟨rfl, rfl⟩⟩
  simplicityAndNonArbitrariness :=
    ⟨rfl, rfl, rfl, fun _ hp => ⟨hp, hp, hp, hp, hp⟩⟩
  analogicalPurificationHolds :=
    ⟨⟨Ω₀.creator, rfl⟩, ⟨Ω₀.creature, rfl⟩, trivial, rfl, rfl, rfl, rfl, rfl⟩
  paschalVictoryOverEvil :=
    ⟨(by intro h; cases h), rfl, rfl,
     canonicalHypostasis_distinct.1, rfl,
     ⟨canonicalHypostasis_distinct.1, rfl⟩,
     canonicalHypostasis_distinct.2.1, rfl, rfl⟩
  marianExemplarFaith :=
    ⟨(by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h)⟩
  creedalAssentAboveNature :=
    ⟨⟨rfl, rfl⟩, fun _ hh => hh, fun _ _ hh _ hdisj => ⟨hh, hdisj⟩⟩

/-! ## Section 4: Cluster 4 — `P1_11_CreatorAndProvidence` (`CCC 279..324`) -/

/-- Two-element ontological principle carrier separating Creator from created universe. -/
inductive W1BOntologicalPrinciple where
  | transcendentCreator
  | createdUniverse
  deriving DecidableEq, Repr, BEq

/-- Two-element evil classification carrier distinguishing physical defect from moral sin. -/
inductive W1BEvilCategory where
  | finitePhysicalDefect
  | freeMoralSin
  deriving DecidableEq, Repr, BEq

private theorem w1b_principle_ne :
    W1BOntologicalPrinciple.transcendentCreator ≠ .createdUniverse := by
  intro h; cases h

private theorem w1b_evil_cat_ne :
    W1BEvilCategory.finitePhysicalDefect ≠ .freeMoralSin := by
  intro h; cases h

/-- Canonical `CreatorAndProvidence` witness projected directly from `Ω₀`. -/
def mCreator :
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.CanonicalCreatorAndProvidenceModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := canonicalCreatorSubject
  creatureSubject := canonicalCreatureSubject
  creationGoodness := Ω₀.creationGoodness
  privatioBoni := Ω₀.privatio
  primaryCause := Ω₀.primaryCausality
  secondaryAgent := Ω₀.secondaryCausality
  humanFreedom := Ω₀.freedom
  graceCoop := Ω₀.cooperation
  creationOp := .creation
  CreatureAgent := Ω₀.Person
  isCreatureAgent := fun _ => True
  isHumanAgent := fun p => (Ω₀.personLedger p).isBaptized = true
  humanImpliesCreature := fun _ _ => trivial
  sustainedAtEveryMoment := fun _ => Ω₀.primaryCausality.sustainsInBeing = true
  actsWithCreatedEfficacy := fun _ => Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  freelyCollaboratesInProvidence := fun _ => Ω₀.freedom.isAuthenticExercise = true
  vanishesIfSeveredFromCreator := fun _ => Ω₀.primaryCausality.sustainsInBeing = true
  OntologicalPrinciple := W1BOntologicalPrinciple
  transcendentCreator := .transcendentCreator
  createdUniverse := .createdUniverse
  EvilCategory := W1BEvilCategory
  physicalDefect := .finitePhysicalDefect
  moralSin := .freeMoralSin
  pastoral281 := FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_281
  pastoral305 := FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_305
  pastoral313 := FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_313
  pastoral322 := FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_322
  worldviewHeld := fun w => w = .christianCreationExNihilo
  genesisTruthAffirmed := fun t =>
    t = .divineOriginAndEnd ∨ t = .cosmicOrderAndGoodness ∨
    t = .humanVocation ∨ t = .dramaOfSin ∨ t = .promiseOfSalvation
  creedConfessesAlmightyMakerOfSeenAndUnseen := Ω₀.creator.isInfinite = true
  expositionOrderCreatorCreationFallRedemption := Ω₀.creator.isSimple = true
  creationBeginsSalvationHistoryAndEnvisagesNewCreationInChrist :=
    Ω₀.primaryCausality.exNihilo = true
  christMysteryIlluminatesCreation := Ω₀.trinity.father ≠ Ω₀.trinity.son
  originAndDestinyInseparableDecidingLifeDirection :=
    W1BOntologicalPrinciple.transcendentCreator ≠ .createdUniverse
  empiricalScienceEnrichesWonderAndGratitude := Ω₀.creature.isFinite = true
  meaningOfOriginAndEvilTranscendNaturalScience :=
    canonicalCreatorSubject ≠ canonicalCreatureSubject
  transcendentWisdomVsBlindChance := Ω₀.creationGoodness.orderedByDivineWisdom = true
  raisesEvilAndLiberationQuestion := W1BEvilCategory.finitePhysicalDefect ≠ .freeMoralSin
  originInquiryUniversallyHuman := Ω₀.creature.isTemporal = true
  naturalReasonCertaintyConfirmedAndEnlightenedByFaith := Ω₀.creator.isEternal = true
  reasonOftenObscuredByError := Ω₀.creature.isFallible = true
  progressiveRevelationToIsraelCreatorOfAllPeoples := Ω₀.creator.isInfinite = true
  firstStepTowardCovenantAndUniversalLoveWitness := Ω₀.primaryCausality.sustainsInBeing = true
  creationInseparableFromCovenant := Ω₀.creationGoodness.everyCreatedNatureGood = true
  genesis1To3PrincipalCatecheticalSource := Ω₀.creator.isSimple = true
  readInLightOfChristAndTradition := Ω₀.trinity.father ≠ Ω₀.trinity.son
  corollaryAffirmed := fun c =>
    c = .pureHeartCreationInSinners ∨ c = .bodilyResurrectionForDead ∨ c = .lightOfFaithViaWord
  trinitarianRolesActive := fun r =>
    r = .fatherOriginatingSource ∨ r = .eternalWordMediator ∨ r = .lifeGivingCreatorSpirit
  eternalGodGaveBeginningToAllOutsideSelf :=
    Ω₀.creator.isEternal = true ∧ Ω₀.primaryCausality.exNihilo = true
  godAloneSubjectOfBara := Ω₀.primaryCausality.exNihilo = true
  totalityDependsOnCreator := W1BOntologicalPrinciple.transcendentCreator ≠ .createdUniverse
  ntRevealsCreationThroughWordAndSpirit := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  sonUpholdsAndHoldsAllTogether := Ω₀.trinity.son ≠ Ω₀.trinity.father
  spiritIsCreatorGiverOfLife := Ω₀.trinity.holySpirit ≠ Ω₀.trinity.father
  creationIsCommonWorkOfTrinity := Ω₀.trinity.actsAdExtra .father .creation
  sonAndSpiritAsFathersHands :=
    Ω₀.trinity.actsAdExtra .son .creation ∧ Ω₀.trinity.actsAdExtra .holySpirit .creation
  worldMadeForGodsGlory := Ω₀.creationGoodness.isCanonical = true
  notToIncreaseOwnBeatitudeOrAttainPerfection := Ω₀.creator.isInfinite = true
  manifestsGoodnessInSpiritualAndCorporealOrders :=
    Ω₀.creationGoodness.everyCreatedNatureGood = true
  gloryIsCommunicationOfGoodness := Ω₀.creationGoodness.orderedByDivineWisdom = true
  filialAdoptionAndLivingHumanVision := Ω₀.cooperation.isAuthenticMerit = true
  gloryAssuredSimultaneouslyWithFilialBeatitude := Ω₀.creator.isSimple = true
  createdByFreeWillAndWisdomNotNecessityFateChance :=
    Ω₀.creationGoodness.orderedByDivineWisdom = true
  creaturesShareBeingWisdomGoodness := Ω₀.creationGoodness.everyCreatedNatureGood = true
  needsNoPreexistentMatterOrHelpNorEmanation := Ω₀.primaryCausality.exNihilo = true
  notNecessaryEmanationFromSubstance := canonicalCreatorSubject ≠ canonicalCreatureSubject
  exNihiloGroundsMartyrResurrectionHope := Ω₀.primaryCausality.exNihilo = true
  creationOrderedByMeasureNumberWeight := Ω₀.creationGoodness.orderedByDivineWisdom = true
  addressedToHumanImagoDei := Ω₀.creature.isComposite = true
  everyCreatedNatureIncludingBodyGood := Ω₀.creationGoodness.everyCreatedNatureGood = true
  cooperationModesActive := fun m =>
    m = .unwittingCosmicExecution ∨ m = .deliberateDeedsPrayersSufferings
  infinitelyGreaterYetPresentToInmostBeing := canonicalCreatorSubject ≠ canonicalCreatureSubject
  godSustainsInBeingAtEveryMoment := Ω₀.primaryCausality.sustainsInBeing = true
  neverAbandonsCreationToItself := Ω₀.primaryCausality.sustainsInBeing = true
  providenceDispositionsGuideToPerfection := Ω₀.creationGoodness.inStateOfJourneying = true
  encompassesFutureFreeCreatureActs := Ω₀.primaryCausality.movesWithoutViolatingFreedom = true
  concreteImmediateSolicitudeAndHistorySovereignty := Ω₀.creator.isInfinite = true
  scripturalDirectAttributionTeachesPrimacyAndTrust := Ω₀.primaryCausality.sustainsInBeing = true
  childlikeAbandonmentToFather :=
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_305.node.cccId = 305
  cooperationTokenOfGoodnessNotWeakness := Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  creaturesGrantedDignityOfRealCausality := Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  humanStewardshipAndDeliberateCooperation := Ω₀.freedom.isAuthenticExercise = true
  firstCauseOperatesInAndThroughSecondary :=
    Ω₀.primaryCausality.movesWithoutViolatingFreedom = true ∧
    Ω₀.secondaryCausality.sustainedByPrimary = true
  dependenceEnhancesCreatureDignity := Ω₀.secondaryCausality.autonomousWithinCreatedOrder = true
  withoutCreatorCreatureVanishes := Ω₀.primaryCausality.sustainsInBeing = true
  graceRequiredForUltimateEnd := Ω₀.cooperation.isAuthenticMerit = true
  liturgicalCreationReadingsWitness :=
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_281.node.cccId = 281
  evilPermitted := fun s => s = .physicalEvil ∨ s = .moralEvil
  evilCalledGood := fun _ => False
  wholeChristianFaithAnswersEvilQuestion := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  consentInvitedYetFreeRefusalPossible := Ω₀.creationGoodness.permitsFreeConsentAndTrial = true
  omnipotenceCouldAlwaysMakeBetter := Ω₀.creator.isInfinite = true
  wisdomWilledJourneyingCosmosWithBecoming := Ω₀.creationGoodness.inStateOfJourneying = true
  physicalEvilAccompaniesBecomingUntilPerfection := EvilSpecies.physicalEvil ≠ .moralEvil
  moralEvilFromFreeChoiceDefect := Ω₀.privatio.evilOrigin = .privationOfDueGood
  moralEvilIncommensurablyWorseThanPhysical := W1BEvilCategory.finitePhysicalDefect ≠ .freeMoralSin
  godNeverCauseOfMoralEvil := Ω₀.privatio.godIsAuthorOfMoralEvil = false
  permitsToRespectFreedomAndDrawGood := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  providenceDrawsGoodFromEvilConsequences := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  crossOfChristSupremeRedemptionFromGreatestEvil := Ω₀.cooperation.isAuthenticMerit = true
  evilNeverBecomesGood := Ω₀.privatio.evilOrigin = .privationOfDueGood
  saintsConfirmAllWorksForGood :=
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_313.node.cccId = 313
  godMasterOfWorldAndHistory := Ω₀.creator.isEternal = true
  fullWaysKnownOnlyInFaceToFaceSabbathRest := Ω₀.creator.isInfinite = true
  proclaimsPlanOfLovingGoodness := Ω₀.creationGoodness.orderedByDivineWisdom = true
  creationAppropriatedToFather := Ω₀.trinity.personalPropriety .father = .paternity
  trinityOneIndivisiblePrincipleOfCreation := Ω₀.trinity.father ≠ Ω₀.trinity.son
  createdDirectlyWithoutIntermediary := Ω₀.primaryCausality.exNihilo = true
  noCreatureHasInfinitePowerToCreate_DS3624 := Ω₀.creator.isInfinite = true
  createMeansGivingBeingOutOfNothing := Ω₀.primaryCausality.exNihilo = true
  creaturesShareTruthGoodnessBeautyGlory := fun sh =>
    sh = .truthShare ∨ sh = .goodnessShare ∨ sh = .beautyShare
  conservedThroughWordHeb1_3AndSpirit := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  guidesAllCreaturesWithWisdomAndLoveToUltimateEnd :=
    Ω₀.creationGoodness.orderedByDivineWisdom = true ∧ Ω₀.primaryCausality.sustainsInBeing = true
  christFilialTrustInFather :=
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_305.node.cccId = 305
  peterExhortsCastingAnxieties_1Pet5_7 :=
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_322.node.cccId = 322
  permissionOfPhysicalAndMoralEvilIsMystery := W1BEvilCategory.finitePhysicalDefect ≠ .freeMoralSin
  illuminatedByChristWhoDiedAndRoseToVanquishEvil := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  permitsOnlyToDrawGoodFromEvil := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  waysKnownFullyInEternalLife := Ω₀.creator.isEternal = true

/-- Proof that `mCreator` satisfies `CanonicalCreatorAndProvidenceBody`. -/
theorem mCreator_body :
    FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.CanonicalCreatorAndProvidenceBody mCreator where
  creatorDistinctFromWorld := w1b_principle_ne
  evilCategoriesDistinct := w1b_evil_cat_ne
  isCreatorWitness := ⟨Ω₀.creator, rfl⟩
  isCreatureWitness := ⟨Ω₀.creature, rfl⟩
  creatorAnalogicalGood := trivial
  creedAndChristologicalTelos := ⟨rfl, rfl, rfl, canonicalHypostasis_distinct.1⟩
  originEndAndScienceDistinction :=
    ⟨w1b_principle_ne, rfl, Ω₀_analogical_creator_and_two_creatures_distinct.1, rfl, w1b_evil_cat_ne⟩
  worldviewOrthodoxyAndRejection :=
    ⟨rfl, (fun w hbad hw => by
      cases w
      · simp [FormalCCC.BlindA.Pillar1.CreatorAndProvidence.isOrthodoxOriginAccount] at hbad
      all_goals cases hw),
     rfl⟩
  reasonFaithCovenantAndGenesis := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t => ?_, canonicalHypostasis_distinct.1⟩
    cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  eternalExNihiloCreation := ⟨⟨rfl, rfl⟩, rfl, w1b_principle_ne, rfl, rfl, rfl, rfl, rfl⟩
  trinitarianCreativeOperation := by
    refine ⟨canonicalHypostasis_distinct.2.1, canonicalHypostasis_distinct.1.symm,
      canonicalHypostasis_distinct.2.2.symm, rfl, ⟨rfl, rfl⟩, fun r => ?_,
      canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
      canonicalHypostasis_distinct.2.2, rfl, rfl, rfl,
      fun h1 h2 _ => by cases h1 <;> cases h2 <;> exact Iff.rfl⟩
    cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  gloryFreedomAndCorollaries := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Ω₀_analogical_creator_and_two_creatures_distinct.1, rfl, fun c => ?_⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  wisdomOrderAndGoodness := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  transcendenceAndConservation :=
    ⟨Ω₀_analogical_creator_and_two_creatures_distinct.1, rfl, rfl, rfl, fun _ _ => rfl⟩
  providenceGovernanceAndTrust := ⟨rfl, rfl, rfl, rfl⟩
  secondaryCausalityAndGraceCooperation := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun m => ?_, fun _ _ => ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
    cases m
    · exact Or.inl rfl
    · exact Or.inr rfl
  evilAndProvidenceTheodicy :=
    ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), Or.inl rfl, Or.inr rfl, rfl,
     w1b_evil_cat_ne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun _ h => h, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_281.span_bounded.2, rfl,
     rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_305.span_bounded.2, rfl,
     rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_313.span_bounded.2, rfl,
     rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence.adjPastoralAnchor_322.span_bounded.2⟩

/-! ## Section 5: Cluster 5 — `P1_12_HeavenAndEarth` (`CCC 325..354`) -/

/-- Three-element carrier distinguishing pure spiritual angels from corporeal figures. -/
inductive W1BAngelEntity where
  | seraphimAdorer
  | guardianMessenger
  | corporealNonAngel
  deriving DecidableEq, Repr, BEq

/-- Three-element visible creature carrier distinguishing human summit from non-human creatures. -/
inductive W1BVisibleCreature where
  | humanSteward
  | sparrowCreature
  | cedarTree
  deriving DecidableEq, Repr, BEq

/-- Canonical `HeavenAndEarth` witness projected directly from `Ω₀`. -/
def mHeavenAndEarth :
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.CanonicalHeavenAndEarthModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  primaryCause := Ω₀.primaryCausality
  goodness := Ω₀.creationGoodness
  humanAnthropology := Ω₀.humanNature
  worshipContext := { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  respectfulStewardshipAct := Ω₀.toKernelAct .respectfulStewardshipAct
  disorderedExploitationAct := Ω₀.toKernelAct .disorderedExploitationAct
  AngelEntity := W1BAngelEntity
  isAngel := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  isNonCorporealSpirit := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  hasMaterialBody := fun a => a = .corporealNonAngel
  hasIntellectAndWill := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  isPersonalAndImmortal := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  surpassesVisibleCreatures := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  createdThroughAndForSon := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  beholdsFatherFaceAndObeys := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  sentForHeirsOfSalvation := fun a => a = .seraphimAdorer ∨ a = .guardianMessenger
  angelAsCreature := fun _ => canonicalSecondCreatureSubject
  VisibleCreature := W1BVisibleCreature
  isVisibleCreature := fun _ => True
  isHumanVertex := fun v => v = .humanSteward
  isSparrowOrNonHuman := fun v => v = .sparrowCreature ∨ v = .cedarTree
  owesExistenceToCreator := fun _ => Ω₀.primaryCausality.exNihilo = true
  possessesProperGoodnessAndLaws := fun _ => Ω₀.creationGoodness.everyCreatedNatureGood = true
  dependsMutuallyOnOtherCreatures := fun _ => Ω₀.creationGoodness.orderedByDivineWisdom = true
  caredForByGod := fun _ => Ω₀.primaryCausality.sustainsInBeing = true
  surpassedInValueByHuman := fun v => v = .sparrowCreature ∨ v = .cedarTree
  createdInOrder := fun o =>
    o = .purelySpiritualAngelic ∨ o = .corporealEarthly ∨ o = .compositeHumanSpiritAndBody
  heavenSenseActive := fun m =>
    m = .cosmologicalFirmament ∨ m = .divineTranscendentGlory ∨ m = .saintsAndAngelsCommunion
  dayAttained := fun d =>
    d = .sixDaysOrderedWork ∨ d = .seventhDaySabbathRest ∨ d = .eighthDayNewCreationInChrist
  creedsConfessMakerOfSeenAndUnseen := true
  angelsExistAsDogmaOfFaith := ⟨.seraphimAdorer, Or.inl rfl⟩
  timeBegunWithCreation := Ω₀.creature.isTemporal = true
  disorderedUseInsultsCreatorAndHarmsCosmos := true
  orderedDiversityBeautyAndScientificNaturalLaws := true
  nothingTakesPrecedenceOverOpusDei := Ω₀.ecclesial.isCanonical = true
  rightOrderOfHumanConcerns := Ω₀.creationGoodness.orderedByDivineWisdom = true
  commandmentsCorrespondToCreationWisdom := true
  redemptionSurpassesFirstCreationSplendor :=
    FormalCCC.BlindA.Pillar1.HeavenAndEarth.CreationDayHorizon.seventhDaySabbathRest ≠
      .eighthDayNewCreationInChrist
  pastoralRegistry := FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry
  pastoralAnchors :=
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjPastoralAnchorsFromRegistry
      FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry
  aquinasUniversalAngelicCooperationForAllBenefit := Ω₀.trinity.father ≠ Ω₀.trinity.son
  angelsServeChristEspeciallyInHumanSavingMission :=
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry.lpa333.anchor.node.cccId = 333
  churchVeneratesAndAngelsProtectEveryHumanBeing :=
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry.liturgy335.pastoral.node.cccId = 335
  materialCreaturesDestinedForHumanRaceGoodAndGloryViaMan :=
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry.pa344.node.cccId = 344
  natureDerivedRelationsAsFoundationForMorality :=
    (Ω₀.toKernelAct .respectfulStewardshipAct).evaluateObjective = .morallyGood

/-- Proof that `mHeavenAndEarth` satisfies `CanonicalHeavenAndEarthBody`. -/
theorem mHeavenAndEarth_body :
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.CanonicalHeavenAndEarthBody mHeavenAndEarth where
  creedsConfessMakerOfSeenAndUnseen := rfl
  heavenAndEarthUniteAndDistinguishTotality := fun m => by
    cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  lateranFourSimultaneousSpiritualCorporealAndHuman := by
    refine ⟨rfl, rfl, fun o => ?_, rfl⟩
    cases o
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  angelsPurelySpiritualNonCorporeal := fun _ ha =>
    ⟨ha, (fun hb => by
      rcases ha with h1 | h2
      · rw [h1] at hb; cases hb
      · rw [h2] at hb; cases hb),
     ⟨canonicalSecondCreature, rfl⟩⟩
  augustineSpiritNatureMessengerOffice :=
    ⟨(fun h => by cases h), fun _ ha => ha⟩
  personalImmortalSurpassingVisible := fun _ ha => ⟨ha, ha, ha⟩
  christCenterOfAngelicWorld := ⟨canonicalHypostasis_distinct.1, fun _ ha => ⟨ha, ha⟩⟩
  symbolicSixDaysSalvificTruthsAndPraiseOrder := ⟨rfl, rfl, rfl, rfl⟩
  primordialExNihiloRootsCosmosAndTime := ⟨rfl, rfl, fun _ _ => rfl⟩
  particularGoodnessStabilityAndAntiAbuseDuty := ⟨fun _ _ => rfl, rfl⟩
  interdependencePrecludesSelfSufficiency := fun _ _ => rfl
  orderedDiversityBeautyAndScientificNaturalLaws := rfl
  hierarchyCaresForLeastYetElevatesHumanity := ⟨fun _ _ => rfl, fun _ hs => ⟨trivial, hs⟩⟩
  humanityIsSummitOfVisibleCreation :=
    ⟨.humanSteward, trivial, rfl, fun h => by
      rcases h with h1 | h2
      · cases h1
      · cases h2⟩
  covenantSignLawsDemandHumanFidelity := ⟨rfl, rfl, rfl⟩
  disorderedCreatureAbuseIntrinsicallyEvil := ⟨rfl, rfl⟩
  worshipInscribedInCreationAndOpusDeiFirst := ⟨rfl, rfl, rfl, rfl⟩
  commandmentsCorrespondToCreationWisdom := rfl
  eighthDaySurpassesFirstCreation := by
    refine ⟨fun d => ?_, (fun h => by cases h), (fun h => by cases h)⟩
    cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  pastoralRegistryIdsExact :=
    FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjHeavenPastoralRegistry.idsExact
  liturgy335Normative := rfl
  pastoralAnchorsIntact := by
    refine ⟨rfl, rfl, fun pa hmem => ?_⟩
    dsimp only [mHeavenAndEarth,
      FormalCCC.Adjudicated.Pillar1.HeavenAndEarth.adjPastoralAnchorsFromRegistry] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨PastoralAnchor.matches_node_id _,
        (PastoralAnchor.span_bounded _).1,
        (PastoralAnchor.span_bounded _).2,
        PastoralAnchor.isPastoral _⟩

/-! ## Section 6: Cluster 6 — `P1_13_CreationOfMan` (`CCC 355..384`) -/

/-- Three-element partnership carrier distinguishing human persons from non-human animals. -/
inductive W1BPartnerCandidate where
  | manPerson
  | womanPerson
  | nonHumanAnimal
  deriving DecidableEq, Repr, BEq

/-- Two-element typed sex-bearer carrier. -/
inductive W1BSexBearer where
  | maleBearer
  | femaleBearer
  deriving DecidableEq, Repr, BEq

private def w1bMaleCreatureDomain : CreatureDomain :=
  { Ω₀.creature with label := "MaleHumanCreature" }

private def w1bFemaleCreatureDomain : CreatureDomain :=
  { Ω₀.creature with label := "FemaleHumanCreature" }

private def w1bMaleEntity : DomainSubject := .creature w1bMaleCreatureDomain
private def w1bFemaleEntity : DomainSubject := .creature w1bFemaleCreatureDomain

private theorem w1b_male_ne_female_entity : w1bMaleEntity ≠ w1bFemaleEntity := by
  intro h
  injection h with hcr
  have hlab : ("MaleHumanCreature" : String) = "FemaleHumanCreature" :=
    congrArg CreatureDomain.label hcr
  exact absurd hlab (by decide)

private def w1bCreationPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "PaternalAndMaternalPerfection"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "sexedCreaturelyMode"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

private def w1bCreationBridge : AnalogicalBridge :=
  { predicate := w1bCreationPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Canonical `CreationOfMan` witness projected directly from `Ω₀`, factoring all 6 `MoralAct`s. -/
def mCreationOfMan :
    FormalCCC.Adjudicated.Pillar1.CreationOfMan.CanonicalCreationOfManModel where
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := canonicalCreatorSubject
  maleEntity := w1bMaleEntity
  femaleEntity := w1bFemaleEntity
  namedPredicate := w1bCreationPredicate
  purifiedBridge := w1bCreationBridge
  primaryCause := Ω₀.primaryCausality
  secondarySteward := Ω₀.secondaryCausality
  humanNature := Ω₀.humanNature
  maleAnthropology := { Ω₀.humanNature with creatureProfile := w1bMaleCreatureDomain }
  femaleAnthropology := { Ω₀.humanNature with creatureProfile := w1bFemaleCreatureDomain }
  freedom := Ω₀.freedom
  originalGrace := Ω₀.grace
  originalSupernaturalLife := Ω₀.life
  solidarityAct := Ω₀.toKernelAct .solidarityAct
  exclusionaryDiscriminationAct := Ω₀.toKernelAct .exclusionaryDiscriminationAct
  bodyHonorAct := Ω₀.toKernelAct .bodyHonorAct
  bodyDespisingAct := Ω₀.toKernelAct .bodyDespisingAct
  stewardshipAct := Ω₀.toKernelAct .stewardshipAct
  arbitraryDominationAct := Ω₀.toKernelAct .arbitraryDominationAct
  PartnerCandidate := W1BPartnerCandidate
  isHumanPerson := fun p => p = .manPerson ∨ p = .womanPerson
  isAnimalCreature := fun p => p = .nonHumanAnimal
  eligibleHumanPartner := fun p => p = .manPerson ∨ p = .womanPerson
  SexBearer := W1BSexBearer
  malePerson := .maleBearer
  femalePerson := .femaleBearer
  sexOf := fun
    | .maleBearer => .male
    | .femaleBearer => .female
  facetAffirmed := fun f =>
    f = .imagoDei ∨ f = .spiritualMaterialSynthesis ∨
    f = .maleAndFemale ∨ f = .divineFriendship
  unityAffirmed := fun u =>
    u = .commonOriginInGod ∨ u = .sharedBodySoulNature ∨
    u = .sharedMissionAndEarthRight ∨ u = .sharedSupernaturalEndAndMeans ∨
    u = .universalRedemptionInChrist
  capableOfKnowingAndLovingCreator := Ω₀.life.isActive = true
  willedForOwnSakeAmongVisible := Ω₀.humanNature.isCanonical = true
  calledToShareDivineLifeByKnowledgeLove := Ω₀.life.adoptedFilialStatus = true
  loveGroundsHumanDignity := Ω₀.grace.gratuitouslyGiven = true
  personalSubjectNotMereThing := Ω₀.freedom.isAuthenticExercise = true
  selfKnowledgeSelfPossessionFreeSelfGift := Ω₀.freedom.hasReasonAndWill = true
  covenantCallToFaithAndLove := Ω₀.freedom.cooperatingWithGrace = true
  cosmosOrderedForManAndManOffersCosmosToGod := Ω₀.primaryCausality.exNihilo = true
  divineSalvationCareRaisesToGlory := Ω₀.primaryCausality.sustainsInBeing = true
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology :=
    Ω₀.humanNature.spiritOrderedToSupernaturalEnd = true
  firstAdamPatternedOnLastAdam := Ω₀.humanNature.formsSingleHumanNature = true
  secondAdamAssumesRoleToSaveImage := Ω₀.humanNature.bodyReunitedAtResurrection = true
  solidarityAndCharityRespectingCulturalVariety :=
    (Ω₀.toKernelAct .solidarityAct).evaluateObjective = .morallyGood
  allHumanPersonsTrulyKindred := W1BPartnerCandidate.manPerson ≠ .nonHumanAnimal
  corporealAndSpiritualUnityWilledWhole := Ω₀.humanNature.isCanonical = true
  soulPolysemySenses := fun s =>
    s = .wholeLivingPerson ∨ s = .innermostSpiritualPrinciple
  innermostPrincipleBearsImagoPrimacy :=
    FormalCCC.BlindB.Pillar1.CreationOfMan.SoulTermSense.wholeLivingPerson ≠
      .innermostSpiritualPrinciple
  templeOfSpiritSumsMaterialWorld := Ω₀.humanNature.bodyIsGood = true
  dutyToHonorBodyForResurrection :=
    (Ω₀.toKernelAct .bodyHonorAct).evaluateObjective = .morallyGood
  heartIsExistentialCenterOfDecisionForOrAgainstGod := Ω₀.freedom.freeConsent = true
  personalDignityEqual := fun s => s = .maleSex ∨ s = .femaleSex
  reflectsDivinePerfections := fun s => s = .maleSex ∨ s = .femaleSex
  godTranscendsSexualDifferentiation :=
    canonicalCreatorSubject ≠ w1bMaleEntity ∧ canonicalCreatorSubject ≠ w1bFemaleEntity
  paternalAndMaternalTraitsMirrorGod := w1bCreationPredicate.isProperlyPurified = true
  createdTogetherEachForOther := W1BPartnerCandidate.manPerson ≠ .womanPerson
  mutualLoveRecognitionAsOtherSelf := W1BSexBearer.maleBearer ≠ .femaleBearer
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation :=
    FormalCCC.BlindB.Pillar1.CreationOfMan.HumanSexMode.male ≠ .female
  stewardshipPractices := fun p => p = .providentCultivationAndCare
  stewardshipVocationSharesDivineProvidence := Ω₀.secondaryCausality.sustainedByPrimary = true
  arbitraryDestructiveDominationForbidden :=
    (Ω₀.toKernelAct .arbitraryDominationAct).object.isIntrinsicallyDisordered = true
  moralResponsibilityForEntrustedEarth := (Ω₀.toKernelAct .stewardshipAct).isIntegralGood = true
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation := Ω₀.life.charity = true
  firstParentsConstitutedInOriginalHolinessAndJustice := Ω₀.life.isActive = true
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate := Ω₀.humanNature.soulIsImmortal = true
  originalHarmonyAxes := fun ax =>
    ax = .creatorFriendship ∨ ax = .interiorSelfMastery ∨
    ax = .manWomanHarmony ∨ ax = .cosmicCreationHarmony
  interiorSelfMasteryGroundsExternalDominion := Ω₀.freedom.isAuthenticExercise = true
  immuneFromConcupiscence := fun k =>
    k = .sensualPleasureSubjugation ∨ k = .earthlyGoodsCovetousness ∨
    k = .antiRationalSelfAssertion
  gardenWorkAsJoyfulCollaborationWithCreator := Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  originalHarmonyForeseenYetLostByFirstParentsSin :=
    FormalCCC.BlindB.Pillar1.CreationOfMan.OriginalHarmonyAxis.creatorFriendship ≠
      .cosmicCreationHarmony
  epFourFatherFormedLikenessAndRuleOverCreatures :=
    (Ω₀.toKernelAct .stewardshipAct).evaluateObjective = .morallyGood ∧
    Ω₀.primaryCausality.sustainsInBeing = true
  predestinedToReproduceImageOfIncarnateSon :=
    Ω₀.life.adoptedFilialStatus = true ∧ Ω₀.humanNature.formsSingleHumanNature = true
  christFirstbornAmongManySiblings :=
    W1BPartnerCandidate.manPerson ≠ .womanPerson ∧
    (Ω₀.toKernelAct .solidarityAct).evaluateObjective = .morallyGood
  partnershipConstitutesFirstFormOfCommunionGS12 :=
    W1BSexBearer.maleBearer ≠ .femaleBearer ∧
    FormalCCC.BlindB.Pillar1.CreationOfMan.HumanSexMode.male ≠ .female
  fromFriendshipFlowedHappinessInParadiseForManAndWoman :=
    Ω₀.life.isActive = true ∧ Ω₀.secondaryCausality.genuineCreatedEfficacy = true

/-- Proof that `mCreationOfMan` satisfies `CanonicalCreationOfManBody`. -/
theorem mCreationOfMan_body :
    FormalCCC.Adjudicated.Pillar1.CreationOfMan.CanonicalCreationOfManBody mCreationOfMan where
  fourfoldGenesisPlaceAffirmed := fun f => by
    cases f
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  capaxDeiAndCreativeLove := ⟨rfl, rfl, rfl, rfl, rfl⟩
  personalCovenantAndFreedom := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cosmicOfferingAndGlory := ⟨rfl, rfl⟩
  christologicalArchetype := ⟨rfl, rfl, rfl⟩
  fivefoldHumanUnity := fun u => by
    cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  solidarityDeonticLaw := ⟨rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl⟩
  corporealSpiritualWhole := ⟨rfl, rfl, rfl, rfl⟩
  soulSemanticRange :=
    ⟨(fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl),
     (by intro h; cases h)⟩
  bodilyDignityAndHonorDuty := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  animaFormaCorporisSingleNature := ⟨rfl, rfl⟩
  immediateDivineSoulCreationAndResurrection := ⟨rfl, rfl, rfl⟩
  spiritNonDualityAndSupernaturalEnd := ⟨rfl, rfl⟩
  heartExistentialCenter := rfl
  equalDignityAndGoodDifferentiation :=
    ⟨rfl, rfl, rfl, (by intro h; cases h), rfl, rfl,
     (fun s => by cases s <;> first | exact ⟨Or.inl rfl, Or.inl rfl⟩ | exact ⟨Or.inr rfl, Or.inr rfl⟩)⟩
  divineTranscendenceOverSexAndAnalogy :=
    ⟨⟨Ω₀.creator, rfl⟩, ⟨w1bMaleCreatureDomain, rfl⟩, ⟨w1bFemaleCreatureDomain, rfl⟩,
     trivial, w1b_male_ne_female_entity, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨(by intro h; cases h), (by intro h; cases h)⟩, rfl⟩
  willedForEachOtherAndAnimalExclusion :=
    ⟨(by intro h; cases h),
     (by intro h; cases h),
     (fun _ han hel => by
       subst han
       rcases hel with h1 | h2
       · cases h1
       · cases h2),
     ⟨.manPerson, .womanPerson, Or.inl rfl, Or.inr rfl,
      (by intro h; cases h), Or.inl rfl, Or.inr rfl⟩⟩
  spousalComplementarity := by intro h; cases h
  providentStewardshipDuty :=
    ⟨rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  originalFriendshipHarmony := rfl
  originalHolinessAndJustice := ⟨rfl, rfl, rfl, rfl, rfl⟩
  tripartiteHarmonyAndImmortality :=
    ⟨rfl,
     (fun ax => by
       cases ax
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl)))⟩
  selfMasteryImmuneConcupiscence :=
    ⟨rfl,
     (fun k => by
       cases k
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl))⟩
  gardenCollaborationAndSustenance := ⟨rfl, rfl, rfl⟩
  forfeitedByFirstParentsSin := by intro h; cases h

/-! ## Section 7: Cluster 7 — `P1_14_TheFall_OriginalSin` (`CCC 385..421`) -/

/-- Canonical `TheFall_OriginalSin` witness projected directly from `Ω₀`. -/
def mFall :
    FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin.CanonicalFallAndOriginalSinModel where
  creator := Ω₀.creator
  providenceCause := Ω₀.primaryCausality
  creationGoodness := Ω₀.creationGoodness
  privatio := Ω₀.privatio
  humanNature := Ω₀.humanNature
  transmission := Ω₀.originalSin
  infantBaptismConfig := Ω₀.toSacramentalConfig .infantBaptismInGrace
  originalGrace := Ω₀.grace
  baptizedLife := Ω₀.life
  sinFreedom := Ω₀.postFallFreedom
  preFallFreedom := Ω₀.freedom
  firstSinFreedom := Ω₀.postFallFreedom
  postFallFreedom := Ω₀.postFallFreedom
  spiritualBattleFreedom := Ω₀.freedom
  firstSinDisorderedIntention := (Ω₀.toKernelAct .primalDisobedienceAct).intention.voluntary
  primalSinAct := Ω₀.toKernelAct .primalDisobedienceAct
  subsequentSinAct := Ω₀.toKernelAct .subsequentPersonalSinAct
  spiritualBattleIntention := (Ω₀.toKernelAct .spiritualCombatCharityAct).intention.voluntary
  spiritualBattleAct := Ω₀.toKernelAct .spiritualCombatCharityAct
  graceCombatCooperation := Ω₀.cooperation
  faithfulAngelHost := .faithfulAngel
  satanHost := .fallenSatan
  adamNatureHost := .fallenAdamNature
  immaculateMaryHost := .immaculateMary
  sufferingAndMoralEvilExperience := CanonicalCreatedBeing.faithfulAngel ≠ .fallenSatan
  evilOriginResolvedOnlyInLivingGod :=
    EvilOriginKind.privationOfDueGood ≠ .coEternalEvilPrinciple
  revelationManifestsSinExtentAndGraceSuperabundance := Ω₀.creationGoodness.isCanonical = true
  faithFixesEyesOnConqueror :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.RedemptiveCounterpart.newAdamChristObedient ≠
      .newEveMaryPreserved
  demonEnvyAndOtherDemonsExistInFallenHost := CanonicalCreatedBeing.fallenSatan ≠ .faithfulAngel
  seductiveVoiceBehindFirstDisobedience := Ω₀.privatio.defectedFreedom .fallenSatan
  angelicFallFreeRadicalIrrevocableRejectionOfGodAndReign :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.AngelicUnforgivabilityGround.irrevocableChoiceCharacter ≠
      .defectInInfiniteMercy
  tempterEchoesRebellionWithFalseAutonomyAndLies :=
    CanonicalCreatedBeing.fallenSatan ≠ .immaculateMary
  angelicUnforgivabilityGround := .irrevocableChoiceCharacter
  postMortemHumanIrrevocabilityAnalogy :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.AngelicUnforgivabilityGround.irrevocableChoiceCharacter ≠
      .defectInInfiniteMercy
  murdererTriedToDivertJesusAndSonDestroysDevilWorks :=
    (Ω₀.toKernelAct .spiritualCombatCharityAct).evaluateObjective = .morallyGood
  sonAppearedToDestroyWorksOfDevil := Ω₀.life.isActive = true
  gravestWorkWasMendaciousSeductionToDisobedience :=
    (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil
  satanFiniteCreatureCannotPreventGodReign :=
    Ω₀.primaryCausality.movesWithoutViolatingFreedom = true
  diabolicInjuriesPermittedByProvidenceForGood := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  sinPresentAndUnmaskedInRelationToGodAsOpposition :=
    (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil
  sinDefinedOnlyThroughRelationToGod :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.SinExplanationKind.freeAbuseOfLoveCapacity ≠
      .mereCognitiveMistake
  revelationAloneClarifiesOriginSin :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.SinExplanationKind.freeAbuseOfLoveCapacity ≠
      .developmentalFlaw
  sinExplanationHeld := fun k => k = .freeAbuseOfLoveCapacity
  ultimateMeaningRevealedInChristDeathResurrectionAndParaclete := Ω₀.life.adoptedFilialStatus = true
  knowChristGraceSourceToKnowAdamSinSource := Ω₀.grace.gratuitouslyGiven = true
  paracleteConvictsByRevealingRedeemer := Ω₀.cooperation.isAuthenticMerit = true
  originalSinReverseSideOfUniversalSalvationInChrist :=
    SinMode.contractedOriginalState ≠ .committedPersonalAct
  tamperingWithOriginalSinUnderminesChristMystery :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.OriginalSinDoctrineKind.catholicConciliarTeaching ≠
      .pelagianNaturalAutonomy
  genesisThreeAffirmsPrimevalFaultMarkingAllHistory :=
    Ω₀.toKernelAct .primalDisobedienceAct ≠ Ω₀.toKernelAct .subsequentPersonalSinAct
  entireHistoryMarkedByFirstParentsFault := Ω₀.originalSin.transmittedByPropagation = true
  primordialFriendshipRequiresFreeSubmission := Ω₀.freedom.cooperatingWithGrace = true
  treeSignifiesInsurmountableCreaturelyLimits := Ω₀.creature.isFinite = true
  dependentCreatureSubjectToLawsAndMoralNorms := Ω₀.creature.isFallible = true
  preferredSelfOverGodAgainstCreatureStatusAndOwnGood :=
    (Ω₀.toKernelAct .primalDisobedienceAct).intention.voluntary.allEndsGood = false
  destinedForDivinizationSoughtLikenessApartFromGod :=
    (Ω₀.toKernelAct .primalDisobedienceAct).object.isIntrinsicallyDisordered = true
  immediatelyLostOriginalHolinessGraceAndFearedDistortedGod :=
    Ω₀.originalSin.deprivedOfOriginalHolinessAndJustice = true
  distortedFearOfJealousGod := CanonicalCreatedBeing.fallenAdamNature ≠ .immaculateMary
  harmonyLost := fun h =>
    h = .spiritualControlOverBodyBroken ∨
    h = .spousalUnionMarkedByTensionAndLust ∨
    h = .visibleCreationAlienAndSubjectToDecay ∨
    h = .bodilyDeathEnteredHistory
  universalInundationOfSinThroughHistoryAndExperience :=
    (Ω₀.toKernelAct .subsequentPersonalSinAct).evaluateObjective = .morallyEvil
  experienceConfirmsInteriorInclinationToWrong :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.FallenWoundAspect.concupiscenceInclination ≠
      .weakenedNaturalPowers
  refusalOfSourceBreaksLastEndAndCosmicOrder :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.ShatteredOriginalHarmony.visibleCreationAlienAndSubjectToDecay ≠
      .bodilyDeathEnteredHistory
  allImplicatedInAdamSinAndUniversalChristAcquittal :=
    Ω₀.originalSin.adamReceivedHolinessForAllNature = true
  universalSinContrastedWithChristRighteousness :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.RedemptiveCounterpart.newAdamChristObedient ≠
      .newEveMaryPreserved
  transmittedSinIsDeathOfSoul :=
    (Ω₀.toSacramentalConfig .infantBaptismInGrace).sacrament = .baptism
  infantBaptismForRemissionDespiteNoPersonalSin :=
    (Ω₀.toSacramentalConfig .infantBaptismInGrace).isFruitful = true
  humanRaceUnifiedInAdamAndMysteryKnownByRevelation := Ω₀.originalSin.isCanonical = true
  personalActTransmittedFallenNatureByPropagation := Ω₀.originalSin.transmittedByPropagation = true
  transmissionMysteryNotFullyFathomable := Ω₀.originalSin.analogicalSenseOfSin = true
  properToEachWithoutPersonalFault := SinMode.contractedOriginalState ≠ .committedPersonalAct
  natureWoundedAspects := fun w =>
    w = .weakenedNaturalPowers ∨ w = .ignorance ∨ w = .suffering ∨
    w = .dominionOfDeath ∨ w = .concupiscenceInclination
  baptismErasesOriginalSinTurnsToGod := Ω₀.life.isActive = true
  consequencesPersistCallingToSpiritualBattle :=
    (Ω₀.toKernelAct .spiritualCombatCharityAct).evaluateObjective = .morallyGood
  concupiscenceDistinctFromInheritedSin :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.FallenWoundAspect.concupiscenceInclination ≠
      .dominionOfDeath
  doctrineHeld := fun d => d = .catholicConciliarTeaching
  orangeIIAndTrentDogmaticJudgments :=
    FormalCCC.BlindA.Pillar1.TheFall_OriginalSin.OriginalSinDoctrineKind.catholicConciliarTeaching ≠
      .reformationalTotalDepravity
  devilCaptivityUnderDeathWhileManRemainsFree := Ω₀.postFallFreedom.isAuthenticExercise = true
  ignoringWoundedNatureCausesEducationalPoliticalSocialMoralErrors :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.FallenWoundAspect.ignorance ≠ .suffering
  sinOfWorldDimensions := fun d => d = .globalSinCondition ∨ d = .sinfulCommunalStructures
  humanHistoryAsCombatWithEvilPowers :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.SocialSinDimension.globalSinCondition ≠
      .sinfulCommunalStructures
  struggleWithGraceAchievesInnerIntegrity := Ω₀.cooperation.isAuthenticMerit = true
  godCallsFallenManAndHeraldsMessiahBattleAndVictory := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  redemptiveCounterparts := fun c => c = .newAdamChristObedient ∨ c = .newEveMaryPreserved
  newAdamObedientUntoCrossAmendsSuperabundantly :=
    FormalCCC.BlindB.Pillar1.TheFall_OriginalSin.RedemptiveCounterpart.newAdamChristObedient ≠
      .newEveMaryPreserved
  maryNewEvePreservedImmaculateAndSinlessByGrace :=
    CanonicalCreatedBeing.immaculateMary ≠ .fallenAdamNature
  leoGreaterBlessingsThanDemonEnvyTookAway := Ω₀.grace.gratuitouslyGiven = true
  aquinasAndPaulGraceSuperaboundedWhereSinIncreased := Ω₀.life.adoptedFilialStatus = true
  wis1_13GodDidNotMakeNorDelightInDeath :=
    Ω₀.privatio.godIsAuthorOfMoralEvil = false ∧
    CanonicalCreatedBeing.faithfulAngel ≠ .fallenSatan
  demonsTryToAssociateHumanityInRevolt :=
    CanonicalCreatedBeing.fallenSatan ≠ .faithfulAngel ∧
    (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil
  gs13_1StateOfRectitudeAndGoalApartFromGod :=
    Ω₀.freedom.cooperatingWithGrace = true ∧
    (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil
  cpg16TrentPropagationNotImitation :=
    Ω₀.originalSin.transmittedByPropagation = true ∧
    SinMode.contractedOriginalState ≠ .committedPersonalAct
  christVictoryBlessingsExceedSinLoss :=
    Ω₀.grace.gratuitouslyGiven = true ∧ Ω₀.life.adoptedFilialStatus = true
  worldEstablishedAndKeptByLove :=
    Ω₀.creationGoodness.isCanonical = true ∧ Ω₀.primaryCausality.sustainsInBeing = true
  freedByCrucifiedAndRisenChrist :=
    Ω₀.life.isActive = true ∧
    (Ω₀.toKernelAct .spiritualCombatCharityAct).evaluateObjective = .morallyGood

/-- Proof that `mFall` satisfies `CanonicalFallAndOriginalSinBody`. -/
theorem mFall_body :
    FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin.CanonicalFallAndOriginalSinBody mFall where
  godInfinitelyGoodAllWorksGood :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), rfl, (by intro h; cases h)⟩
  satanCreatedGoodBecameEvilByOwnDoing :=
    ⟨trivial, trivial, Or.inl rfl, trivial, Or.inl rfl,
     (by intro h; cases h), Or.inl rfl⟩
  angelicRebellionIrrevocable :=
    ⟨(by intro h; cases h), (by intro h; cases h), rfl, (by intro h; cases h)⟩
  christDestroysDevilWorks := ⟨rfl, rfl, rfl⟩
  satanFiniteUnderProvidence := ⟨rfl, rfl, rfl, rfl, rfl⟩
  sinRelationToGod := ⟨rfl, (by intro h; cases h)⟩
  revelationAntiReductionism :=
    ⟨(by intro h; cases h), rfl,
     (fun _ hnon hk => by subst hk; cases hnon), rfl⟩
  christAndParacleteIlluminateSin :=
    ⟨rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩
  primevalHistoricalDeed :=
    ⟨(fun heq => by
        have hlab : ("primalDisobedienceAndDistrust" : String) = "subsequentDisobedientAct" :=
          congrArg (fun a : MoralAct => a.object.objectLabel) heq
        exact absurd hlab (by decide)),
     rfl⟩
  creaturelyFreedomAndMoralLimits := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  disobedienceAndDisorderedSelfPreference := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  lossOfHolinessAndShatteredHarmony :=
    ⟨rfl, (by intro h; cases h),
     (fun h => by
       cases h
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl)))⟩
  universalSinInundation := ⟨rfl, (by intro h; cases h), (by intro h; cases h)⟩
  universalAdamChristContrast := ⟨rfl, (by intro h; cases h)⟩
  infantBaptismRemissionRule := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  contractedAnalogicalPropagation := ⟨rfl, rfl, trivial, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
  woundedNatureAndBaptismalGrace :=
    ⟨(by intro h; cases h), rfl, rfl, rfl,
     (fun w => by
       cases w
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
     rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h)⟩
  antiPelagianAndAntiTotalDepravity :=
    ⟨rfl, (fun _ hnon hd => by subst hd; cases hnon), (by intro h; cases h)⟩
  captivityYetRemainingFreedom := ⟨rfl, rfl, rfl, (by intro h; cases h)⟩
  sinOfWorldAndCombat :=
    ⟨(fun d => by cases d <;> first | exact Or.inl rfl | exact Or.inr rfl),
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl⟩
  protoevangeliumAndNewAdamEve :=
    ⟨rfl,
     (fun c => by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl),
     (by intro h; cases h), (by intro h; cases h),
     trivial, Or.inr (Or.inl rfl)⟩
  felixCulpaAndSuperabundantGrace := ⟨rfl, rfl⟩

/-! ## Section 8: Required Exact `= rfl` Coherence & Projection Theorems -/

theorem mCreator_privatio_eq_omega0 :
    mCreator.privatioBoni = Ω₀.privatio := rfl

theorem mFall_privatio_eq_omega0 :
    mFall.privatio = Ω₀.privatio := rfl

theorem mCreator_privatio_eq_mFall_privatio :
    mCreator.privatioBoni = mFall.privatio := rfl

theorem mFall_primalSinAct_eq_omega0 :
    mFall.primalSinAct = Ω₀.toKernelAct .primalDisobedienceAct := rfl

theorem mFall_subsequentSinAct_eq_omega0 :
    mFall.subsequentSinAct = Ω₀.toKernelAct .subsequentPersonalSinAct := rfl

theorem mFall_spiritualBattleAct_eq_omega0 :
    mFall.spiritualBattleAct = Ω₀.toKernelAct .spiritualCombatCharityAct := rfl

theorem mFall_infantBaptismConfig_eq_omega0 :
    mFall.infantBaptismConfig = Ω₀.toSacramentalConfig .infantBaptismInGrace := rfl

theorem mGodTheAlmighty_privatio_eq_omega0 :
    mGodTheAlmighty.privatio = Ω₀.privatio := rfl

theorem mCreedsIntro_baptismalConfig_eq_omega0 :
    mCreedsIntro.baptismalConfig = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism := rfl

theorem mBelieveInOneGod_monotheisticOrderAct_eq_omega0 :
    mBelieveInOneGod.monotheisticOrderAct = Ω₀.toKernelAct .monotheisticOrderAct := rfl

theorem mBelieveInOneGod_idolatrousSubstitutionAct_eq_omega0 :
    mBelieveInOneGod.idolatrousSubstitutionAct = Ω₀.toKernelAct .idolatrousSubstitutionAct := rfl

theorem mHeavenAndEarth_respectfulStewardshipAct_eq_omega0 :
    mHeavenAndEarth.respectfulStewardshipAct = Ω₀.toKernelAct .respectfulStewardshipAct := rfl

theorem mHeavenAndEarth_disorderedExploitationAct_eq_omega0 :
    mHeavenAndEarth.disorderedExploitationAct = Ω₀.toKernelAct .disorderedExploitationAct := rfl

theorem mCreationOfMan_acts_eq_omega0 :
    mCreationOfMan.solidarityAct = Ω₀.toKernelAct .solidarityAct ∧
    mCreationOfMan.exclusionaryDiscriminationAct = Ω₀.toKernelAct .exclusionaryDiscriminationAct ∧
    mCreationOfMan.bodyHonorAct = Ω₀.toKernelAct .bodyHonorAct ∧
    mCreationOfMan.bodyDespisingAct = Ω₀.toKernelAct .bodyDespisingAct ∧
    mCreationOfMan.stewardshipAct = Ω₀.toKernelAct .stewardshipAct ∧
    mCreationOfMan.arbitraryDominationAct = Ω₀.toKernelAct .arbitraryDominationAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mCreator_creationOp_eq_creation :
    mCreator.creationOp = .creation := rfl

theorem mFall_transmission_eq_omega0 :
    mFall.transmission = Ω₀.originalSin := rfl

theorem mFall_postFallFreedom_eq_omega0 :
    mFall.postFallFreedom = Ω₀.postFallFreedom := rfl

theorem mFall_adamNatureHost_contracted_not_defected :
    mFall.adamNatureHost = .fallenAdamNature ∧
    Ω₀.privatio.suffersPrivation .fallenAdamNature ∧
    ¬ Ω₀.privatio.defectedFreedom .fallenAdamNature ∧
    mFall.adamNatureHost ≠ CanonicalCreatedBeing.fallenHumanAgent ∧
    mFall.adamNatureHost ≠ CanonicalCreatedBeing.fallenSatan ∧
    mFall.adamNatureHost ≠ mFall.immaculateMaryHost := by
  refine ⟨rfl, Or.inr (Or.inl rfl), ?_, ?_, ?_, ?_⟩
  · intro hdef
    rcases hdef with h1 | h2
    · cases h1
    · cases h2
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ## Section 9: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-030 register=R1_ONTOLOGY
Proves that `mFall.adamNatureHost` (`.fallenAdamNature`, contracted privation without
personal defection) is strictly distinct from `.fallenHumanAgent`, `.fallenSatan`,
`.faithfulAngel`, and `.immaculateMary` inside the shared `Ω₀.privatio.Being` carrier
projected equally into `mCreator` and `mGodTheAlmighty`.
-/
theorem witness_w1b_adam_nature_host_separated :
    mFall.adamNatureHost ≠ CanonicalCreatedBeing.fallenHumanAgent ∧
    mFall.adamNatureHost ≠ CanonicalCreatedBeing.fallenSatan ∧
    mFall.adamNatureHost ≠ mFall.faithfulAngelHost ∧
    mFall.adamNatureHost ≠ mFall.immaculateMaryHost ∧
    mCreator.privatioBoni = mFall.privatio ∧
    mGodTheAlmighty.privatio = Ω₀.privatio := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-031 register=R3_DEONTIC
Proves non-collapse across the W1B moral actions and sacramental configurations
factored through `Ω₀.toKernelAct` and `Ω₀.toSacramentalConfig`.
-/
theorem witness_w1b_actions_and_sacraments_distinct :
    mFall.primalSinAct.evaluateObjective ≠ mFall.spiritualBattleAct.evaluateObjective ∧
    mBelieveInOneGod.monotheisticOrderAct.evaluateObjective ≠
      mBelieveInOneGod.idolatrousSubstitutionAct.evaluateObjective ∧
    mHeavenAndEarth.respectfulStewardshipAct.evaluateObjective ≠
      mHeavenAndEarth.disorderedExploitationAct.evaluateObjective ∧
    mCreationOfMan.stewardshipAct.evaluateObjective ≠
      mCreationOfMan.arbitraryDominationAct.evaluateObjective ∧
    mCreedsIntro.baptismalConfig ≠ mFall.infantBaptismConfig := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hlen :
        mCreedsIntro.baptismalConfig.intention.voluntary.primaryEnd.targetLabel.length =
        mFall.infantBaptismConfig.intention.voluntary.primaryEnd.targetLabel.length :=
      congrArg (fun c : SacramentalConfig => c.intention.voluntary.primaryEnd.targetLabel.length) h
    have h21 : mCreedsIntro.baptismalConfig.intention.voluntary.primaryEnd.targetLabel.length = 21 := rfl
    have h31 : mFall.infantBaptismConfig.intention.voluntary.primaryEnd.targetLabel.length = 31 := rfl
    omega

/--
@non_trivial_witness id=WIT-SPINE-032 register=R1_ONTOLOGY
Proves non-collapse between pre-fall and post-fall freedom states, Trinitarian
hypostases, and baptized vs. pre-baptismal `Ω₀.Person` instances across W1B models.
-/
theorem witness_w1b_freedom_hypostases_and_persons_distinct :
    mFall.preFallFreedom ≠ mFall.postFallFreedom ∧
    mCreedsIntro.trinity.father ≠ mCreedsIntro.trinity.son ∧
    mCreator.trinity.son ≠ mCreator.trinity.holySpirit ∧
    ({ id := .infantCandidate, stage := .preBaptismOriginalSin } : CanonicalPerson) ≠
      ({ id := .infantCandidate, stage := .baptizedInGrace } : CanonicalPerson) ∧
    mCreationOfMan.maleEntity ≠ mCreationOfMan.femaleEntity := by
  refine ⟨?_, canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, ?_,
    w1b_male_ne_female_entity⟩
  · intro h
    have hc := congrArg HumanFreedom.cooperatingWithGrace h
    cases hc
  · intro h; cases h

end FormalCCC.Models.Spine.Pillar1W1B
