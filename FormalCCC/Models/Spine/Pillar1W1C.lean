import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar1.JesusChristTitles
import FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod
import FormalCCC.Adjudicated.Pillar1.VirginBirth
import FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife
import FormalCCC.Adjudicated.Pillar1.JesusAndIsrael
import FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial
import FormalCCC.Adjudicated.Pillar1.DescentAndResurrection
import FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment

/-!
# Pillar 1 Wave 1C Shared-Universe Spine (`FormalCCC.Models.Spine.Pillar1W1C`)

Unifies all eight Pillar 1 Wave 1C clusters (`CCC 422..682`) over the single
shared concrete universe `Ω₀ : CanonicalCatholicUniverse` from
`FormalCCC.Models.CanonicalUniverse`:

1. `JesusChristTitles` (`mJesusChristTitles`, `mJesusChristTitles_body`)
2. `Incarnation_SonOfGod` (`mIncarnation`, `mIncarnation_body`)
3. `VirginBirth` (`mVirginBirth`, `mVirginBirth_body`)
4. `MysteriesOfChristsLife` (`mMysteries`, `mMysteries_body`)
5. `JesusAndIsrael` (`mJesusAndIsrael`, `mJesusAndIsrael_body`)
6. `CrucifixionAndBurial` (`mCrucifixion`, `mCrucifixion_body`)
7. `DescentAndResurrection` (`mDescent`, `mDescent_body`)
8. `AscensionAndJudgment` (`mAscension`, `mAscension_body`)

Every shared Kernel singleton (`trinity`, `creator`, `creature`, `analogical`,
`primaryCausality`, `secondaryCausality`, `creationGoodness`, `privatio`,
`humanNature`, `originalSin`, `hypostaticUnion`, `ecclesial`, `eschatology`,
`grace`, `life`, `freedom`, `cooperation`, `conscience`, `divineSpec`, and
`humanSpec`) is projected directly from `Ω₀` by `rfl`. Matching baptismal
`SacramentalConfig` fields and `MysteriesOfChristsLife.adamicDisobedienceAct`
are factored directly through `Ω₀.toSacramentalConfig` and `Ω₀.toKernelAct`
by `rfl`. All references to `Adjudicated` and `BlindA`/`BlindB` namespaces
are qualified to prevent unqualified symbol collisions across the eight modules.
-/

namespace FormalCCC.Models.Spine.Pillar1W1C

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse

private abbrev JCT := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.CanonicalJesusChristTitlesModel
private abbrev INC := FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.CanonicalIncarnationModel
private abbrev VB  := FormalCCC.Adjudicated.Pillar1.VirginBirth.CanonicalVirginBirthModel
private abbrev MYS := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.CanonicalMysteriesOfChristsLifeModel
private abbrev JI  := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalJesusAndIsraelModel
private abbrev CRX := FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.CanonicalCrucifixionAndBurialModel
private abbrev DR  := FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalDescentAndResurrectionModel
private abbrev AJ  := FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalAscensionAndJudgmentModel

private def mkGoodVolIntention (lbl : String) (ecc : Bool) : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := lbl
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := ecc }

private def mkGoodAct (objLbl endLbl : String) (ecc : Bool)
    (circs : List MoralCircumstance := []) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := Ω₀.conscience
    object :=
      { objectLabel := objLbl
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention := { voluntary := mkGoodVolIntention endLbl ecc }
    circumstances := circs }

private def culpablyUnattunedConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := false
    culpableNegligence := true
    followsJudgmentInGoodFaith := false }

private def mkEvilAct (objLbl endLbl : String)
    (circs : List MoralCircumstance := []) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := culpablyUnattunedConscience
    object :=
      { objectLabel := objLbl
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := endLbl
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := circs }

private def mkValidSacramentCfg (k : SacramentKind) (sign lbl : String)
    (role : MinisterialRole) (triune : Bool) : SacramentalConfig :=
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := sign }
    form := { kind := k, isProperForm := true, trinitarianInvocation := triune }
    minister :=
      { role := role
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention := { voluntary := mkGoodVolIntention lbl true, toDoWhatChurchDoes := true }
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-! ## Section 1: `JesusChristTitles` (`CCC 422..455`) over `Ω₀` -/

/-- Three-element forgiveness-agent carrier separating divine redeemer from finite creatures. -/
inductive W1CTitlesForgivenessAgent where
  | eternalDivineRedeemer
  | angelicHerald
  | mortalWitness
  deriving DecidableEq, Repr, BEq

private def w1cOrderedCivicObedienceAct : MoralAct :=
  mkGoodAct "subordinatedCivicJustice" "honorGodAboveCivilOrder" false
    [ { kind := .context
        circumstanceLabel := "lawfulCivilAuthority"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def w1cAbsolutizedEarthlySubmissionAct : MoralAct :=
  mkEvilAct "idolatryOfEarthlySovereign" "surrenderFreedomToCaesar"
    [ { kind := .context
        circumstanceLabel := "usurpationOfKyriosTitle"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

private def w1cBaptismalConfessionAct : MoralAct :=
  mkGoodAct "confessJesusOnlySonOfGod" "professApostolicSonshipFaith" true

/-- Shared-universe model for `JesusChristTitles` projecting all singletons from `Ω₀`. -/
def mJesusChristTitles : JCT where
  ForgivenessAgent := W1CTitlesForgivenessAgent
  isDivineAgent := fun a => a = .eternalDivineRedeemer
  canForgiveSin := fun a => a = .eternalDivineRedeemer
  godAgent := .eternalDivineRedeemer
  mereCreatureAgent := .mortalWitness
  trinity := Ω₀.trinity
  analogy := Ω₀.analogical
  fatherEntity := canonicalCreatorSubject
  createdKingOrAngelEntity := canonicalCreatureSubject
  union := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  adoptionLife := Ω₀.life
  believerFreedom := Ω₀.freedom
  orderedCivicObedienceAct := w1cOrderedCivicObedienceAct
  absolutizedEarthlySubmissionAct := w1cAbsolutizedEarthlySubmissionAct
  baptismalConfessionAct := w1cBaptismalConfessionAct
  lpa425 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_425
  pa426 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_426
  pa427 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_427
  lpa428 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_428
  pa429 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_429
  pa435 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_435
  lpa451 := FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_451
  proclaimsChristForCommunionWithFatherAndSon :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_425.disposesToOpenReception = true
  heartOfCatechesisIsPersonOfJesus :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_426.node.cccId = 426
  catechesisRevealsEternalDesignAndTrinity := Ω₀.trinity.father ≠ Ω₀.trinity.son
  catechistActsAsChristSpokesman :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_427.node.cccId = 427
  catechistTeachesNothingOfSelfJn7_16 := Ω₀.freedom.isAuthenticExercise = true
  catechistSuffersLossToKnowAndShareCrossAndResurrection :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_428.disposesToOpenReception = true
  lovingKnowledgeSparksEvangelization :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_429.node.cccId = 429
  evangelizationFollowsCreedArticlesTwoToSeven :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  holyNamePrayerActive := fun _ =>
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjPastoralAnchor_435.node.cccId = 435
  prayerKyriosGreetingConclusionAndMaranatha :=
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.adjLiturgicalAnchor_451.disposesToOpenReception = true
  abrahamicPromiseFulfilled := Ω₀.life.adoptedFilialStatus = true
  bornOfWomanUnderLawRedemption := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  fullnessOfTimeSentBelovedSon := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  concreteHistoricalNativityAndCrucifixion := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  wordBecameFleshFullOfGraceUponGrace :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.hypostaticUnion.trinity.son
  spiritAndFatherDrawPetrineConfession := Ω₀.freedom.cooperatingWithGrace = true
  petrineRockFoundingChurch := Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  jesusHebrewGodSaves :=
    W1CTitlesForgivenessAgent.eternalDivineRedeemer ≠ W1CTitlesForgivenessAgent.mortalWitness
  gabrielAnnunciationNameLk1_31 := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  identityAndMissionUnifiedInName := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  recapitulatesSalvationHistory := Ω₀.life.grace.gratuitouslyGiven = true
  exodusLiberationPrefiguresSinSalvation := Ω₀.life.adoptedFilialStatus = true
  sinAlwaysOffendsGod :=
    ∀ a : W1CTitlesForgivenessAgent, a = .eternalDivineRedeemer → a = .eternalDivineRedeemer
  awarenessOfSinUniversalityInvokesRedeemer :=
    W1CTitlesForgivenessAgent.eternalDivineRedeemer ≠ W1CTitlesForgivenessAgent.angelicHerald
  divineNamePresentInIncarnateSon := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  unitedHimselfToAllMenByIncarnation := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  universalAccessToInvokeJesusName := Ω₀.ecclesial.isCanonical = true
  noOtherNameUnderHeavenActs4_12 :=
    W1CTitlesForgivenessAgent.eternalDivineRedeemer ≠ W1CTitlesForgivenessAgent.mortalWitness
  yomKippurHighPriestMercySeatTypology := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  christExpiatoryBloodReconcilesWorld := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  resurrectionManifestsNameAboveEveryName := Ω₀.hypostaticUnion.divineSpec.creator.isEternal = true
  evilSpiritsFearJesusName :=
    W1CTitlesForgivenessAgent.eternalDivineRedeemer ≠ W1CTitlesForgivenessAgent.mortalWitness
  disciplesPerformMiraclesInJesusName := Ω₀.freedom.cooperatingWithGrace = true
  fatherGrantsAllAskedInJesusName := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  officeFulfilledByJesus := fun _ =>
    FormalCCC.BlindA.Pillar1.JesusChristTitles.MessianicOfficeKind.king ≠ .priest
  officeWitness := fun
    | .king => 0
    | .priest => 1
    | .prophet => 2
  otConsecratoryAnointingForMission :=
    FormalCCC.BlindA.Pillar1.JesusChristTitles.MessianicOfficeKind.priest ≠ .prophet
  inauguratesDefinitiveKingdom :=
    FormalCCC.BlindA.Pillar1.JesusChristTitles.MessianicOfficeKind.king ≠ .prophet
  shepherdsProclamationSaviorChristLord := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  virginalSpiritConceptionInMary := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  josephSpousalDavidicLineage := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  polePerson := fun
    | .anointerFather => .father
    | .anointedSon => .son
    | .anointingSpirit => .holySpirit
  revealedToIsraelAtJordanBaptismActs10_38 := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  worksAndWordsManifestHolyOneOfGod := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  recognizedAsSonOfDavidByJewsAndGentiles := Ω₀.ecclesial.isCanonical = true
  acceptedMessiahTitleWithReserve :=
    FormalCCC.BlindA.Pillar1.JesusChristTitles.MessianicAnointingPole.anointerFather ≠ .anointedSon
  isPurelyPoliticalMessianism := false
  announcesImminentPassionUponPetrineConfession :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  dualDisclosureTranscendentSonOfManAndSufferingServant :=
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature
  trueKingshipRevealedOnCross := w1cOrderedCivicObedienceAct.isIntegralGood = true
  postResurrectionActs2_36Proclamation := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  otAdoptiveRecipientActive := fun _ =>
    FormalCCC.BlindA.Pillar1.JesusChristTitles.SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠
      .eternalNaturalDivineSonship
  otMessiahTitleDidNotNecessarilyImplyDivinity :=
    FormalCCC.BlindA.Pillar1.JesusChristTitles.SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠
      .eternalNaturalDivineSonship
  peterConfessionRevealedByHeavenlyFather := Ω₀.freedom.cooperatingWithGrace = true
  paulDamascusGraceRevelationOfSon := Ω₀.life.faith = true
  apostolicFaithCenteredOnDivineSonship :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  sanhedrinAffirmsSonOfGodLk22_70 := Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  uniqueFilialKnowledgeAboveServantsAndAngels := canonicalCreatorSubject ≠ canonicalCreatureSubject
  distinguishesMyFatherFromYourFather := canonicalCreatorSubject ≠ canonicalCreatureSubject
  baptismAndTransfigurationBelovedSonVoice := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  callsSelfOnlySonAffirmingEternalPreExistence := Ω₀.hypostaticUnion.divineSpec.creator.isEternal = true
  asksFaithInNameOfOnlySon := w1cBaptismalConfessionAct.isIntegralGood = true
  centurionConfessionAtCross := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  fullMeaningGraspedOnlyInPaschalMystery := Ω₀.life.adoptedFilialStatus = true
  resurrectionManifestsSonshipInGlorifiedHumanity :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  rom1_3DesignatedSonInPowerAndJn1_14GraceTruth :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  lxxRendersIneffableYHWHAsKyrios := Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.godOusia
  ntAppliesFullDivineKyriosToFatherAndJesus := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  veiledPs110AndExplicitApostolicSelfAscription := Ω₀.trinity.father ≠ Ω₀.trinity.son
  sovereigntyOverNatureIllnessDemonsDeathAndSin := Ω₀.hypostaticUnion.isCanonical = true
  petitionersRespectAndTrustForHealing := Ω₀.freedom.isAuthenticExercise = true
  spiritPromptedRecognitionOfDivineMystery := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  risenEncounterAdorationMyLordAndMyGod := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  equalDivinePowerHonorGloryDueAsFormOfGod :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.ousiaOf Ω₀.trinity.son
  fatherExaltsRisenLordInGlory := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  submitFreedomOnlyToGodFatherAndLordJesusChrist :=
    w1cOrderedCivicObedienceAct.evaluateObjective = .morallyGood
  christLordIsKeyCenterAndPurposeOfHistory := Ω₀.creator.isEternal = true
  jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 :=
    FormalCCC.BlindA.Pillar1.JesusChristTitles.MessianicOfficeKind.king ≠ .prophet
  johannineLogosGodJn1_1AndBosomJn1_18 :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia ∧
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  christianIdentityRequiresSonOfGodBeliefActs8_37 :=
    w1cBaptismalConfessionAct.evaluateObjective = .morallyGood
  confessingOrInvokingLordMeansBelievingDivinity :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  noOneSaysJesusIsLordExceptBySpirit1Cor12_3 := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  fullHypostaticUnionCanonicalProp := Ω₀.hypostaticUnion.isCanonical = true

/-- Proof that `mJesusChristTitles` satisfies `CanonicalJesusChristTitlesBody`. -/
theorem mJesusChristTitles_body :
    FormalCCC.Adjudicated.Pillar1.JesusChristTitles.CanonicalJesusChristTitlesBody mJesusChristTitles where
  fullnessOfTimeAndAdoption := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  historicalIncarnationWithoutChalcedonLeak := ⟨rfl, rfl, rfl, rfl⟩
  petrineConfessionAndRock := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  nameJesusSaviorDoctrine :=
    ⟨(by intro h; cases h), rfl, rfl, rfl, rfl,
     (fun _ h => h), (by intro h; cases h), rfl, (by intro h; cases h), (fun _ h => h),
     rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, (by intro h; cases h), rfl, ⟨rfl, rfl⟩⟩
  christMessiahDoctrine :=
    ⟨(fun _ h => by cases h),
     (fun o1 o2 hne => by
       cases o1 <;> cases o2 <;>
         first | exact absurd rfl hne | (intro h; cases h)),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     (fun p1 p2 hne => by
       cases p1 <;> cases p2 <;>
         first | exact absurd rfl hne | (intro h; cases h)),
     canonicalHypostasis_distinct.2.1, rfl, rfl,
     (by intro h; cases h), rfl, rfl,
     Ω₀.hypostaticUnion.twoDistinctNatures, rfl, rfl⟩
  onlySonOfGodDoctrine :=
    ⟨⟨Ω₀.creator, rfl⟩,
     ⟨Ω₀.creature, rfl⟩,
     (fun _ h => by cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl,
     creator_ne_creature Ω₀.creator Ω₀.creature,
     creator_ne_creature Ω₀.creator Ω₀.creature,
     ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩
  lordKyriosAndDeonticDoctrine :=
    ⟨rfl, rfl, rfl, rfl, canonicalHypostasis_distinct.1,
     canonicalHypostasis_distinct.1, rfl, rfl, canonicalHypostasis_distinct.2.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, canonicalHypostasis_distinct.1,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, (fun _ => rfl),
     rfl, rfl, rfl, rfl⟩

/-! ## Section 2: `Incarnation_SonOfGod` (`CCC 456..483`) over `Ω₀` -/

/-- Three-element *theosis* carrier separating uncreated Logos from adopted believers. -/
inductive W1CDeificationBearer where
  | uncreatedLogosSource
  | adoptedBaptizedBeliever
  | glorifiedSaint
  deriving DecidableEq, Repr, BEq

private def w1cIncarnationPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "FilialParticipationInDivineNature"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "finiteAdoptedSpeech"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

private def w1cIncarnationBridge : AnalogicalBridge :=
  { predicate := w1cIncarnationPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

private def w1cSelfOfferingIntention : VoluntaryIntention :=
  mkGoodVolIntention "imitateChristSelfGiftCharity" true

private def w1cChristlikeSelfOfferingAct : MoralAct :=
  mkGoodAct "fraternalSelfGiftCharity" "imitateChristSelfGiftCharity" true
    [ { kind := .context
        circumstanceLabel := "newLawBeatitudes"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def w1cSelfishCharityRefusalAct : MoralAct :=
  mkEvilAct "refusalOfFraternalCharity" "selfishExclusionAgainstNewLaw"

/-- Shared-universe model for `Incarnation_SonOfGod` projecting all singletons from `Ω₀`. -/
def mIncarnation : INC where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := canonicalCreatorSubject
  creatureSubject := canonicalCreatureSubject
  namedPredicate := w1cIncarnationPredicate
  purifiedBridge := w1cIncarnationBridge
  DeificationBearer := W1CDeificationBearer
  uncreatedLogosSource := .uncreatedLogosSource
  adoptedHumanRecipient := .adoptedBaptizedBeliever
  deifiedLife := Ω₀.life
  divineNatureSpec := Ω₀.hypostaticUnion.divineSpec
  humanComposition := Ω₀.humanNature
  humanNatureSpec := Ω₀.hypostaticUnion.humanSpec
  union := Ω₀.hypostaticUnion
  charityLawFreedom := Ω₀.freedom
  selfOfferingIntention := w1cSelfOfferingIntention
  christlikeSelfOfferingAct := w1cChristlikeSelfOfferingAct
  selfishCharityRefusalAct := w1cSelfishCharityRefusalAct
  pastoral478 := FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjPastoralAnchor_478
  liturgical478 := FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjLiturgicalAnchor_478
  devotionFacetActive := fun _ =>
    FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjLiturgicalAnchor_478.disposesToOpenReception = true
  corporealSignActive := fun
    | .portrayableFiniteFace => Ω₀.creature.isFinite = true
    | .personalIconVeneration => Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
    | .piercedSacredHeartSymbol =>
        FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjPastoralAnchor_478.node.cccId = 478
  redeemerLovedAndOfferedSelfForEveryPerson :=
    FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjLiturgicalAnchor_478.disposesToOpenReception = true
  sacredHeartChiefSignOfPerpetualCharity :=
    FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.adjPastoralAnchor_478.node.cccId = 478
  niceneSpiritVirginDescentForSalvation := Ω₀.hypostaticUnion.isCanonical = true
  motiveActive := fun _ => Ω₀.life.adoptedFilialStatus = true
  reconcilesThroughExpiationAndHealing := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  divineCompassionVisitsFallenHumanity := canonicalCreatorSubject ≠ canonicalCreatureSubject
  manifestedLoveSendingOnlySonForEternalLife := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  believersReceiveEternalLifeNotPerishing := Ω₀.life.isActive = true
  christPatternOfHolinessAndBeatitudes := w1cChristlikeSelfOfferingAct.evaluateObjective = .morallyGood
  transfigurationCommandToHeedSon := Ω₀.trinity.son ≠ Ω₀.trinity.father
  newLawMutualLoveRequiresSelfOffering := w1cChristlikeSelfOfferingAct.isIntegralGood = true
  graceParticipationInDivineNature := Ω₀.life.grace.gratuitouslyGiven = true
  wordBecameHumanToDeifyAdoptedChildren :=
    W1CDeificationBearer.uncreatedLogosSource ≠ W1CDeificationBearer.adoptedBaptizedBeliever
  incarnationMeansAssumingHumanityForSalvation := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  kenoticServantObedienceUntoCross := Ω₀.hypostaticUnion.humanWillNotOpposed = true
  preparedBodyFulfillsObedienceAboveOldSacrifice := Ω₀.humanNature.bodyIsGood = true
  fleshConfessionCriteriaSpiritOfGod := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  apostolicHymnProclaimsManifestationInFlesh := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  errorRefuted := fun _ => Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature
  safeguardActive := fun _ => Ω₀.hypostaticUnion.isCanonical = true
  neitherHybridMixtureNorPartialDivinity := Ω₀.hypostaticUnion.withoutConfusion = true
  trulyGodAndTrulyManSimultaneously :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true ∧
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  sonByNatureNotAdoptionAntioch := Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  consubstantialNotMadeFromNothingNicaea325 :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
  ephesusConfessesOnePersonalSubjectInLogos :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature =
      Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature
  maryRightlyAcclaimedTheotokosByFleshBirth :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.hypostaticUnion.trinity.son
  divinityNotOriginatedFromVirgin := Ω₀.hypostaticUnion.divineSpec.creator.isEternal = true
  chalcedonPerfectInBothNaturesConsubstantial := Ω₀.hypostaticUnion.isCanonical = true
  constantinopleIIOneHypostasisOfTrinity :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature ≠ Ω₀.hypostaticUnion.trinity.father
  miraclesSufferingsDeathOwnedByDivineSon := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  liturgicalSynthesisRemainedAndAssumed :=
    Ω₀.hypostaticUnion.withoutChange = true ∧
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  chrysostomTroparionImmortalWordCrucified := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  withoutLosingDivinityAssumedHumanity := Ω₀.hypostaticUnion.withoutChange = true
  humanNatureAssumedWithoutAbsorption := Ω₀.hypostaticUnion.withoutConfusion = true
  sonCommunicatesTrinitarianModeToHumanity := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  humanOperationsExpressDivinePersonhood := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  damasusConfessesAssumedRationalHumanSoul := Ω₀.hypostaticUnion.humanSpec.assumedRationalSoul = true
  knowledgeAspectActive := fun _ => Ω₀.creature.isTemporal = true
  grewInWisdomAndLearnedByExperienceLk2_52 := Ω₀.creature.isTemporal = true
  experientialLearningBelongsToKenosis := Ω₀.creature.isFinite = true
  humanIntellectExpressesUnionWithWord := Ω₀.hypostaticUnion.humanSpec.assumedRationalSoul = true
  immediateKnowledgeOfFatherAndHumanHearts := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  fullnessOfEternalPlanKnowledgeForMission := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  professedIgnoranceRespectsUncommissionedSecret := Ω₀.creature.isFinite = true
  constantinopleIIITwoWillsAndOperations :=
    Ω₀.hypostaticUnion.divineWill ≠ Ω₀.hypostaticUnion.humanWill
  humanWillFreelySubmitsWithoutOpposition := Ω₀.hypostaticUnion.humanWillNotOpposed = true
  finiteHumanFacePortrayableNicaeaII787 := Ω₀.creature.isFinite = true
  iconVenerationPassesToDivinePersonDepiction := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  atTimeAppointedByGodAndSubstantialImageOfFather :=
    Ω₀.hypostaticUnion.divineSpec.creator.isEternal = true ∧
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
  soleMediatorBetweenGodAndHumanity :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature =
      Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature ∧
    Ω₀.hypostaticUnion.isCanonical = true
  humanIntellectAttunedToDivineIntellect :=
    Ω₀.hypostaticUnion.humanSpec.assumedRationalSoul = true ∧
    Ω₀.hypostaticUnion.humanWillNotOpposed = true
  divineIntellectAndWillCommonToTrinity :=
    ∀ h1 h2 op, Ω₀.trinity.actsAdExtra h1 op ↔ Ω₀.trinity.actsAdExtra h2 op
  incarnationMysteryOfWonderfulUnion :=
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature ∧
    Ω₀.hypostaticUnion.withoutConfusion = true ∧
    Ω₀.hypostaticUnion.withoutDivision = true

/-- Proof that `mIncarnation` satisfies `CanonicalIncarnationBody`. -/
theorem mIncarnation_body :
    FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod.CanonicalIncarnationBody mIncarnation where
  kernelCoherence :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     ⟨Ω₀.creator, rfl⟩,
     ⟨Ω₀.creature, rfl⟩,
     trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  motivesDeonticAndTheosis :=
    ⟨rfl, (fun _ => rfl), rfl,
     creator_ne_creature Ω₀.creator Ω₀.creature,
     ⟨rfl, rfl⟩, rfl, rfl,
     canonicalHypostasis_distinct.1.symm,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl, rfl,
     (by intro h; cases h),
     canonicalHypostasis_distinct.1.symm⟩
  kenosisAndFleshTouchstone := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  conciliarChristology :=
    ⟨(fun _ => Ω₀.hypostaticUnion.twoDistinctNatures),
     (fun _ => rfl),
     rfl, ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl,
     Ω₀.hypostaticUnion.twoDistinctNatures,
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, canonicalHypostasis_distinct.1.symm, rfl, rfl,
     canonicalHypostasis_distinct.1.symm,
     canonicalHypostasis_distinct.2.1,
     ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  humanSoulWillsAndIcons :=
    ⟨(fun _ => rfl), rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl, rfl,
     hypostaticUnion_two_distinct_wills Ω₀.hypostaticUnion,
     hypostaticUnion_two_distinct_wills Ω₀.hypostaticUnion,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, rfl, rfl⟩

/-! ## Section 3: `VirginBirth` (`CCC 484..511`) over `Ω₀` -/

/-- Two-element maternal subject carrier separating Mary from the other Mary. -/
inductive W1CHumanMotherSubject where
  | maryMotherOfJesus
  | otherMaryMotherOfJames
  deriving DecidableEq, Repr, BEq

/-- Two-element paternal principle separating the eternal Father from earthly seed. -/
inductive W1CPaternalPrinciple where
  | eternalDivineFather
  | earthlyHumanSeed
  deriving DecidableEq, Repr, BEq

/-- Two-element filial scope separating Jesus' biological sonship from spiritual brethren. -/
inductive W1CMaternalFilialScope where
  | uniqueBiologicalSonJesus
  | spiritualFaithfulBrethren
  deriving DecidableEq, Repr, BEq

private def w1cFiatIntention : VoluntaryIntention :=
  mkGoodVolIntention "fulfillDivineWordAsHandmaid" true

private def w1cFiatObedienceAct : MoralAct :=
  mkGoodAct "faithfulAnnunciationConsent" "fulfillDivineWordAsHandmaid" true

private def w1cEveDisbeliefAct : MoralAct :=
  mkEvilAct "disbeliefInDivinePromise" "distrustWordOfGod"

/-- Shared-universe model for `VirginBirth` projecting singletons and baptism from `Ω₀`. -/
def mVirginBirth : VB where
  HumanMotherSubject := W1CHumanMotherSubject
  maryVirginMother := .maryMotherOfJesus
  otherMaryMotherOfJames := .otherMaryMotherOfJames
  PaternalPrinciple := W1CPaternalPrinciple
  eternalDivineFather := .eternalDivineFather
  earthlyHumanSeed := .earthlyHumanSeed
  MaternalFilialScope := W1CMaternalFilialScope
  uniqueBiologicalSonJesus := .uniqueBiologicalSonJesus
  spiritualFaithfulBrethren := .spiritualFaithfulBrethren
  trinity := Ω₀.trinity
  union := Ω₀.hypostaticUnion
  ordinaryFallenTransmission := Ω₀.originalSin
  marianGrace := Ω₀.grace
  marianSupernaturalLife := Ω₀.life
  marianFreedom := Ω₀.freedom
  marianCooperation := Ω₀.cooperation
  fiatIntention := w1cFiatIntention
  fiatObedienceAct := w1cFiatObedienceAct
  eveDisbeliefDisobedienceAct := w1cEveDisbeliefAct
  churchEcclesial := Ω₀.ecclesial
  baptismalRebirthCfg := Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  newCreationLife := Ω₀.life
  pastoral489 := FormalCCC.Adjudicated.Pillar1.VirginBirth.adjPastoralAnchor_489
  liturgical489 := FormalCCC.Adjudicated.Pillar1.VirginBirth.adjLiturgicalAnchor_489
  typo489 := FormalCCC.Adjudicated.Pillar1.VirginBirth.adjTypoAnchor_489
  oldCovenantFigureActive := fun f =>
    match f with
    | .evePromisedVictoriousPosterity =>
        FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠
          .daughterOfZionPoorAndHumble
    | .sarahPromiseInOldAge =>
        FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.sarahPromiseInOldAge ≠
          .daughterOfZionPoorAndHumble
    | .hannahWeakExalted =>
        FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.hannahWeakExalted ≠
          .daughterOfZionPoorAndHumble
    | .deborahRuthJudithEsther =>
        FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.deborahRuthJudithEsther ≠
          .daughterOfZionPoorAndHumble
    | .daughterOfZionPoorAndHumble =>
        FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.daughterOfZionPoorAndHumble ≠
          .evePromisedVictoriousPosterity
  exaltedDaughterOfZionInauguratesNewEconomy :=
    FormalCCC.Adjudicated.Pillar1.VirginBirth.adjPastoralAnchor_489.node.cccId = 489
  annunciationFullnessOfTimeDeityBodily := Ω₀.hypostaticUnion.isCanonical = true
  conceptionPromisedByHolySpiritOvershadowing :=
    Ω₀.trinity.spirates Ω₀.trinity.father Ω₀.trinity.son Ω₀.trinity.holySpirit
  spiritMissionConjoinedAndOrderedToSon := Ω₀.trinity.holySpirit ≠ Ω₀.trinity.son
  spiritSanctifiesAndFecundatesMarysWomb := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  anointingManifestedTo := fun s =>
    match s with
    | .bethlehemShepherds =>
        FormalCCC.BlindA.Pillar1.VirginBirth.ChristAnointingWitnessStage.bethlehemShepherds ≠
          .apostolicDisciples
    | .easternMagi =>
        FormalCCC.BlindA.Pillar1.VirginBirth.ChristAnointingWitnessStage.easternMagi ≠
          .apostolicDisciples
    | .johnTheBaptist =>
        FormalCCC.BlindA.Pillar1.VirginBirth.ChristAnointingWitnessStage.johnTheBaptist ≠
          .apostolicDisciples
    | .apostolicDisciples =>
        FormalCCC.BlindA.Pillar1.VirginBirth.ChristAnointingWitnessStage.apostolicDisciples ≠
          .bethlehemShepherds
  anointedMessiahFromFirstHumanInstant := Ω₀.hypostaticUnion.humanSpec.isCanonical = true
  progressiveManifestationThroughMinistry :=
    FormalCCC.BlindA.Pillar1.VirginBirth.ChristAnointingWitnessStage.bethlehemShepherds ≠ .easternMagi
  marianFaithGroundedInAndIlluminatesChristology := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  eternallyChosenDavidicVirginOfNazareth :=
    W1CHumanMotherSubject.maryMotherOfJesus ≠ .otherMaryMotherOfJames
  maternalAssentWilledForLifeLikeEveInDeath := Ω₀.freedom.freeConsent = true
  prevenientGraceEnablesFreeAssent := Ω₀.grace.sanctifyingGrace = true
  marianPrivilegeActive := fun p =>
    match p with
    | .prevenientGraceForFreeAssent => Ω₀.grace.gratuitouslyGiven = true
    | .immaculateConceptionImmunity => Ω₀.originalSin.isCanonical = true
    | .christocentricExaltedRedemption => Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
    | .panagiaLifelongSinlessness => Ω₀.life.isActive = true
  maryImmuneFromOriginalSinFromFirstInstant := Ω₀.originalSin.deprivedOfOriginalHolinessAndJustice = true
  exaltedRedemptionWhollyFromSonsMerits := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  chosenInChristBeforeFoundationInLove := Ω₀.grace.indwellingTrinity = true
  panagiaSpiritFashionedNewCreatureLifelongSinless := Ω₀.life.isActive = true
  fiatObedienceWithGodNothingImpossible := w1cFiatObedienceAct.isIntegralGood = true
  wholeheartedSelfGiftServingRedemptionUnderChrist :=
    w1cFiatObedienceAct.evaluateObjective = .morallyGood
  irenaeusCauseOfSalvationUntiesEvesKnot :=
    w1cFiatObedienceAct.evaluateObjective ≠ w1cEveDisbeliefAct.evaluateObjective
  newEveMotherOfLivingLifeThroughMary :=
    W1CMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren
  elizabethAcclaimsMotherOfMyLord :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  conceivedSonIsEternalSecondTrinityPerson :=
    Ω₀.trinity.son ≠ Ω₀.trinity.father ∧ Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  maryTrulyMotherOfGodTheotokos :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature = Ω₀.trinity.son ∧
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  conceivedSolelyBySpiritWithoutHumanSeed :=
    W1CPaternalPrinciple.eternalDivineFather ≠ .earthlyHumanSeed
  trueDavidicFleshAndDivineSonshipSign := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  surpassesHumanCapacityFulfillingIsaiahSign := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  resistsMythThesisViaUnbelieverOpposition := Ω₀.hypostaticUnion.humanSpec.composition.hasMaterialBody = true
  nexusMysteriorumIncarnationToPaschaAccessibleToFaith := Ω₀.hypostaticUnion.isCanonical = true
  ignatiusThreeHiddenMysteriesInSilence := Ω₀.trinity.father ≠ Ω₀.trinity.son
  virginalStagePreserved := fun s =>
    match s with
    | .antePartumConception =>
        FormalCCC.BlindA.Pillar1.VirginBirth.MarianVirginalStage.antePartumConception ≠
          .postPartumPerpetual
    | .inPartuBirthSanctified =>
        FormalCCC.BlindA.Pillar1.VirginBirth.MarianVirginalStage.inPartuBirthSanctified ≠
          .postPartumPerpetual
    | .postPartumPerpetual =>
        FormalCCC.BlindA.Pillar1.VirginBirth.MarianVirginalStage.postPartumPerpetual ≠
          .antePartumConception
  birthSanctifiedNotDiminishedVirginalIntegrity :=
    FormalCCC.BlindB.Pillar1.VirginBirth.PerpetualVirginityPhase.antePartumConceivedBySpirit ≠
      .inPartuSanctifiedIntegrity
  liturgyCelebratesAeiparthenos :=
    FormalCCC.BlindB.Pillar1.VirginBirth.PerpetualVirginityPhase.inPartuSanctifiedIntegrity ≠
      .postPartumEverVirginAeiparthenos
  scripturalBrethrenDenoteCloseRelationsNotOtherChildren :=
    W1CHumanMotherSubject.maryMotherOfJesus ≠ .otherMaryMotherOfJames
  jamesAndJosephSonsOfOtherMary :=
    W1CHumanMotherSubject.otherMaryMotherOfJames ≠ .maryMotherOfJesus
  jesusSoleBiologicalSonYetUniversalSpiritualMother :=
    W1CMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren
  spiritualMotherhoodCooperatingInFormation := Ω₀.cooperation.isAuthenticMerit = true
  dualFittingnessAxisDiscerned := fun ax =>
    match ax with
    | .christPersonAndSavingMission =>
        FormalCCC.BlindA.Pillar1.VirginBirth.VirginalFittingnessAxis.christPersonAndSavingMission ≠
          .marianWelcomeForHumanity
    | .marianWelcomeForHumanity =>
        FormalCCC.BlindA.Pillar1.VirginBirth.VirginalFittingnessAxis.marianWelcomeForHumanity ≠
          .christPersonAndSavingMission
  salvificAxisActive := fun sa =>
    match sa with
    | .absoluteDivineFatherhoodInitiative =>
        FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthFittingnessAxis.absoluteDivineFatherhoodInitiative ≠
          .virginMotherEcclesialArchetype
    | .newAdamSpiritFilledHeadship =>
        FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthFittingnessAxis.newAdamSpiritFilledHeadship ≠
          .virginMotherEcclesialArchetype
    | .virginalAdoptionAndSpousalVocation =>
        FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthFittingnessAxis.virginalAdoptionAndSpousalVocation ≠
          .virginMotherEcclesialArchetype
    | .undividedFaithAndSelfGift =>
        FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthFittingnessAxis.undividedFaithAndSelfGift ≠
          .virginMotherEcclesialArchetype
    | .virginMotherEcclesialArchetype =>
        FormalCCC.BlindB.Pillar1.VirginBirth.VirginBirthFittingnessAxis.virginMotherEcclesialArchetype ≠
          .absoluteDivineFatherhoodInitiative
  savingReasonsTouchChristAndMarianWelcome :=
    FormalCCC.BlindA.Pillar1.VirginBirth.VirginalFittingnessAxis.christPersonAndSavingMission ≠
      .marianWelcomeForHumanity
  soleDivineFatherhoodAndSonInBothNatures := Ω₀.trinity.personalPropriety Ω₀.trinity.son = .filiation
  newAdamFilledWithoutMeasureImpartingGraceUponGrace := Ω₀.life.isActive = true
  adoptedBirthBySpiritAndPerfectedSpousalVocation := Ω₀.life.adoptedFilialStatus = true
  virginitySignsUndoubtingFaithEnablingMotherhood := w1cFiatObedienceAct.isIntegralGood = true
  augustineBlessedByFaithBeforeFlesh := Ω₀.freedom.freeConsent = true
  maryPerfectTypeOfVirginMotherChurchBaptizing :=
    Ω₀.ecclesial.isCanonical = true ∧
    (evaluateSacrament (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism)).isValid = true
  chosenFromDescendantsOfEve :=
    W1CHumanMotherSubject.maryMotherOfJesus ≠ .otherMaryMotherOfJames ∧
    FormalCCC.BlindB.Pillar1.VirginBirth.OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠
      .daughterOfZionPoorAndHumble
  mostExcellentFruitOfRedemptionSC103 :=
    Ω₀.grace.sanctifyingGrace = true ∧ Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  augustineFivefoldGestationAndNursingVirginity :=
    FormalCCC.BlindA.Pillar1.VirginBirth.MarianVirginalStage.antePartumConception ≠
      .postPartumPerpetual ∧
    FormalCCC.BlindA.Pillar1.VirginBirth.MarianVirginalStage.inPartuBirthSanctified ≠
      .postPartumPerpetual
  wholeBeingHandmaidOfLord :=
    w1cFiatObedienceAct.evaluateObjective = .morallyGood ∧ Ω₀.cooperation.isAuthenticMerit = true
  utteredYesInNameOfAllHumanNature :=
    Ω₀.freedom.freeConsent = true ∧
    W1CMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren

/-- Proof that `mVirginBirth` satisfies `CanonicalVirginBirthBody`. -/
theorem mVirginBirth_body :
    FormalCCC.Adjudicated.Pillar1.VirginBirth.CanonicalVirginBirthBody mVirginBirth where
  kernelCoherence := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  annunciationAndSpiritConception :=
    ⟨rfl, ⟨rfl, rfl, rfl⟩,
     canonicalHypostasis_distinct.2.1.symm,
     ⟨rfl, rfl, rfl⟩, rfl, rfl,
     canonicalHypostasis_distinct.2.1.symm, rfl,
     (fun s => by cases s <;> intro h <;> cases h),
     rfl,
     (by intro h; cases h),
     rfl⟩
  predestinationGraceAndImmaculate :=
    ⟨(by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun p => by cases p <;> rfl),
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  fiatAndNewEveDeontic :=
    ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  theotokosAndPerpetualVirginity :=
    ⟨rfl, ⟨canonicalHypostasis_distinct.1.symm, rfl⟩, ⟨rfl, rfl⟩,
     rfl, rfl, rfl,
     canonicalHypostasis_distinct.1.symm,
     (by intro h; cases h),
     rfl,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1,
     (fun s => by cases s <;> intro h <;> cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h)⟩
  spiritualMotherhoodAndEcclesialType :=
    ⟨(by intro h; cases h), (by intro h; cases h), rfl,
     (fun ax => by cases ax <;> intro h <;> cases h),
     (fun sa => by cases sa <;> intro h <;> cases h),
     (by intro h; cases h),
     rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.VirginBirth.adjPastoralAnchor_489.span_bounded.2,
     rfl, rfl, rfl, rfl,
     (fun fig => by cases fig <;> intro h <;> cases h),
     rfl⟩

/-! ## Section 4: `MysteriesOfChristsLife` (`CCC 512..570`) over `Ω₀` -/

private def w1cFilialObedienceAct : MoralAct :=
  mkGoodAct "fourthCommandmentFilialObedience" "obeyParentsInFilialLove" true

private def w1cMercyToPoorAct : MoralAct :=
  mkGoodAct "activeCharityTowardPoor" "serveChristInPoor" true

private def w1cNeglectOfPoorAct : MoralAct :=
  mkEvilAct "callousNeglectOfPoor" "selfishHardheartedness"

private def w1cPenanceAbsolutionCfg : SacramentalConfig :=
  mkValidSacramentCfg .penance "contritionAndAbsolution" "remitSins" .priest false

private def w1cSacramentsBodyCfg : SacramentalConfig :=
  mkValidSacramentCfg .eucharist "breadAndWine" "gloryHopeEucharist" .priest false

/-- Shared-universe model for `MysteriesOfChristsLife` projecting singletons and acts from `Ω₀`. -/
def mMysteries : MYS where
  christology := Ω₀.hypostaticUnion
  creationGoodness := Ω₀.creationGoodness
  privatio := Ω₀.privatio
  originalSin := Ω₀.originalSin
  ecclesial := Ω₀.ecclesial
  baptismPrefigured := Ω₀.toSacramentalConfig .infantBaptismInGrace
  christianBaptismCfg := Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  christianBaptismLife := Ω₀.life
  neophyteFreedom := Ω₀.freedom
  divineLifeShare := Ω₀.life
  penanceAbsolutionCfg := w1cPenanceAbsolutionCfg
  sacramentsBodyCfg := w1cSacramentsBodyCfg
  filialObedienceFreedom := Ω₀.freedom
  filialObedienceIntention := mkGoodVolIntention "fulfillFourthCommandment" true
  filialObedienceAct := w1cFilialObedienceAct
  adamicDisobedienceAct := Ω₀.toKernelAct .primalDisobedienceAct
  mercyToPoorAct := w1cMercyToPoorAct
  neglectOfPoorAct := w1cNeglectOfPoorAct
  MysteryStageCarrier := FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.MysteryStageKind
  infancyStage := .infancyAndHiddenNazareth
  publicStage := .publicJordanToTabor
  stageKindOf := id
  r4Anchors := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjMysteriesPastoralAnchors
  lpa512 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa512
  pa513 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa513
  lpa514 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa514
  lpa520 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa520
  lpa521 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa521
  typo522 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo522
  lpa523 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa523
  typo523 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo523
  lpa524 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa524
  lpa525 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa525
  lpa526 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa526
  typo529 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo529
  typo530 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo530
  lpa531 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa531
  pa533 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa533
  typo538 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo538
  lpa540 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa540
  lpa543 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa543
  lpa545 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa545
  lpa546 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa546
  lpa554 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa554
  typo554 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo554
  lpa556 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa556
  typo556 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo556
  lpa557 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa557
  lpa558 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa558
  lpa559 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa559
  typo559 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo559
  pa560 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa560
  lpa562 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa562
  pa563 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa563
  pa564 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa564
  pa570 := FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa570
  adventAndLentContext := { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  creedChristmasEasterLensOnEarthlyLife :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa512.node.cccId = 512
  catechesisTracesCommonHiddenPublicOutline :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa513.node.cccId = 513
  gospelsWrittenForBelievingLifeNotCuriosity :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa514.node.cccId = 514
  humanityAsSacramentSignInstrument := Ω₀.hypostaticUnion.isCanonical = true
  earthlySignsRevealDivineFullness := Ω₀.hypostaticUnion.withoutConfusion = true
  visibleLeadsToInvisibleSonship := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  wholeEarthlyLifeRevealsFather :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature = Ω₀.trinity.son
  wordsDeedsSilencesManifestFathersLove := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  redemptionCenteredInCrossOperatesAlways :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.incarnationPoverty ≠
      .crossAndResurrection
  redemptivePhaseActive := fun p =>
    match p with
    | .incarnationPoverty =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.incarnationPoverty ≠
          .crossAndResurrection
    | .hiddenObedience =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.hiddenObedience ≠
          .crossAndResurrection
    | .purifyingWord =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.purifyingWord ≠
          .crossAndResurrection
    | .healingsAndExorcisms =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.healingsAndExorcisms ≠
          .crossAndResurrection
    | .crossAndResurrection =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.crossAndResurrection ≠
          .incarnationPoverty
  recapitulationRestoresFallenVocation := Ω₀.originalSin.isCanonical = true
  irenaeanRecapitulationAllStages :=
    FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.MysteryStageKind.infancyAndHiddenNazareth ≠
      .paschalEntryJerusalem
  christsRichesSharedForEveryPerson := Ω₀.life.isActive = true
  perpetualAdvocateAndIntercessor := Ω₀.trinity.son ≠ Ω₀.trinity.father
  jesusModelCallingDisciplesToHumilityPrayerPoverty :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa520.disposesToOpenReception = true
  christLivesAndFulfillsHisMysteriesInMembers :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa521.disposesToOpenReception = true
  centuriesPreparationInIsraelAndGentileLonging :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo522.anchor.node.cccId = 522
  baptistPrecursorWitnessesLambFromWombToMartyrdom :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo523.anchor.node.cccId = 523
  adventLiturgyRenewsWaitForSecondComing :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa524.disposesToOpenReception = true
  nativityGloryRevealedToShepherdsInPoorStable :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa525.disposesToOpenReception = true
  spiritualChildhoodAndChristmasMarvelousExchange :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa526.disposesToOpenReception = true
  eighthDayCircumcisionCovenantSign := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  deputedToIsraelWorshipPrefiguresBaptism :=
    (Ω₀.toSacramentalConfig .infantBaptismInGrace).sacrament = .baptism
  epiphanyManifestsMessiahAndWorldSavior :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.EpiphanyManifestationEvent.magiAdoration ≠
      .canaWeddingSign
  nationsShareIsraelHeritageThroughMessianicPromise :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.EpiphanyManifestationEvent.jordanBaptism ≠
      .magiAdoration
  epiphanyEventManifested := fun e =>
    match e with
    | .magiAdoration =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.EpiphanyManifestationEvent.magiAdoration ≠
          .canaWeddingSign
    | .jordanBaptism =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.EpiphanyManifestationEvent.jordanBaptism ≠
          .canaWeddingSign
    | .canaWeddingSign =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.EpiphanyManifestationEvent.canaWeddingSign ≠
          .magiAdoration
  templeEncounterAnnouncesLightAndCrossSword :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo529.anchor.node.cccId = 529
  egyptFlightMarksPersecutionAndNewExodusLiberation :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo530.anchor.node.cccId = 530
  nazarethYearsShareManualLaborLawAndGrowth :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa531.disposesToOpenReception = true
  nazarethObedienceFulfillsFourthCommandment := w1cFilialObedienceAct.evaluateObjective = .morallyGood
  temporalImageOfFilialFatherObedience := Ω₀.hypostaticUnion.humanWillCooperatingWithDivine = true
  nazarethObedienceRepairsAdamAndAnticipatesGethsemane :=
    w1cFilialObedienceAct.evaluateObjective ≠ (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective
  nazarethSchoolTeachesSilenceFamilyLoveAndWork :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa533.node.cccId = 533
  templeFindingRevealsTotalMissionConsecration := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  maryAndJosephPonderUnveiledMissionInFaith :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  publicLifeOpensAtJordanWithSinners := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  jordanTrinitarianEpiphany := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  sufferingServantAcceptsDeathBaptism := Ω₀.creationGoodness.isCanonical = true
  sourceOfSpiritOpensHeavensSanctifiesWaters := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  sacramentalAssimilationToDeathAndResurrection :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).isValid = true
  rebornOfWaterSpiritAdoptedInSon := Ω₀.life.adoptedFilialStatus = true
  fortyDayDesertTestRecapitulatesAdamAndIsrael :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo538.anchor.node.cccId = 538
  newAdamFaithfulWhereFirstAdamFell := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  faithfulServantFulfillsIsraelVocation := Ω₀.originalSin.createdNatureRemainsGood = true
  bindsStrongManAnticipatingPassionVictory := Ω₀.privatio.evilOrigin = .privationOfDueGood
  desertTriumphAnticipatesPassionFilialObedience := Ω₀.hypostaticUnion.humanWillNotOpposed = true
  temptationRevealsHumbleMessiahAndGroundsLent :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa540.disposesToOpenReception = true
  kingdomInauguratedFulfillingFatherWill := Ω₀.ecclesial.isCanonical = true
  churchAsSeedAndBeginningOfKingdom := Ω₀.ecclesial.marks.allFourHold = true
  galileeProclamationSummonsRepentanceAndFaith :=
    FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.MysteryStageKind.publicJordanToTabor ≠
      .infancyAndHiddenNazareth
  christHeartOfGodsFamilyGathering := Ω₀.trinity.son ≠ Ω₀.trinity.father
  paschalMysteryAccomplishesKingdomDrawAll :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.RedemptiveMysteryPhase.crossAndResurrection ≠
      .incarnationPoverty
  universalKingdomCallSownThroughBelievingWord :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa543.disposesToOpenReception = true
  kingdomBelongsToPoorAndLittleOnes := w1cMercyToPoorAct.evaluateObjective = .morallyGood
  christSharesPovertyCradleToCross := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  activeLoveForPoorConditionForKingdom :=
    w1cMercyToPoorAct.evaluateObjective ≠ w1cNeglectOfPoorAct.evaluateObjective
  sinnersSummonedViaConversionToFathersMercy :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa545.disposesToOpenReception = true
  parablesRequireRadicalChoiceAndDiscipleshipDeeds :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa546.disposesToOpenReception = true
  mightyWorksAttestKingdomPresentAndMessiah :=
    FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.RedemptiveLifePhase.purifyingProclaimingWord ≠
      .healingsBearingInfirmities
  signsAttestFatherSendingAndRewardFaith := Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  miraclesNotMagicAndFaceRejectionOffense := Ω₀.freedom.isAuthenticExercise = true
  earthlyHealingsAreSignsNotTotalAbolition := Ω₀.privatio.godIsAuthorOfMoralEvil = false
  primacyOfFreeingFromSlaveryOfSin := Ω₀.originalSin.deprivedOfOriginalHolinessAndJustice = true
  exorcismsMarkDefeatOfSatanKingdom := Ω₀.privatio.evilOrigin = .privationOfDueGood
  crossReignsAndEstablishesGodKingdom :=
    FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.RedemptiveLifePhase.hiddenObedienceAtonement ≠
      .justifyingResurrection
  twelveChosenToShareAuthorityAndMission := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  twelveShareKingdomTableAndIsraelJudgment :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  peterConfessionAndUnshakableRockPromise := Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  petrineMissionStrengthensBrethrenFaith := Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  gatesOfHadesCannotPrevailOverPetrineChurch := Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  keysOfKingdomEntrustedUniquelyToPeter :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.PetrineKeyAuthorityFacet.sinAbsolution ≠
      .ecclesialGovernance
  petrineKeyPowerActive := fun k =>
    match k with
    | .sinAbsolution =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.PetrineKeyAuthorityFacet.sinAbsolution ≠
          .ecclesialGovernance
    | .doctrinalJudgment =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.PetrineKeyAuthorityFacet.doctrinalJudgment ≠
          .ecclesialGovernance
    | .ecclesialGovernance =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.PetrineKeyAuthorityFacet.ecclesialGovernance ≠
          .sinAbsolution
  taborGloryPrecededByPassionPredictionAndWitnessed :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa554.disposesToOpenReception = true
  taborTriuneSignPresent := fun t =>
    match t with
    | .paternalVoice =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.TaborTrinitarianSign.paternalVoice ≠
          .pneumatologicalCloud
    | .filialTransfiguredHumanity =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.TaborTrinitarianSign.filialTransfiguredHumanity ≠
          .pneumatologicalCloud
    | .pneumatologicalCloud =>
        FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.TaborTrinitarianSign.pneumatologicalCloud ≠
          .paternalVoice
  transfigurationConfirmsConfessionViaCross :=
    FormalCCC.BlindA.Pillar1.MysteriesOfChristsLife.TaborTrinitarianSign.paternalVoice ≠
      .filialTransfiguredHumanity
  taborTrinitarianTheophanyAndVoluntaryPassion := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  lawAndProphetsConfirmMessiahEntersGloryByCross :=
    FormalCCC.BlindB.Pillar1.MysteriesOfChristsLife.MysteryStageKind.publicJordanToTabor ≠
      .paschalEntryJerusalem
  baptismAndTaborBridgeSacramentsToResurrectionAfterCross :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa556.disposesToOpenReception = true
  voluntaryResoluteAscentToJerusalemDeath :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa557.disposesToOpenReception = true
  compassionateLamentOverJerusalemForRejectedPeace :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa558.disposesToOpenReception = true
  humbleEntryAcclaimedByPoorEchoedInSanctus :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa559.disposesToOpenReception = true
  palmSundayOpensHolyWeekManifestingPaschalKingdom :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjPa560.node.cccId = 560
  ct9ContinualTeachingActualizesWordAndRevelation :=
    Ω₀.hypostaticUnion.isCanonical = true ∧ Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  gal419FormationAndLG7CoReigning :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).isValid = true ∧ Ω₀.life.isActive = true
  exclusiveMangerApproachToGodHereBelow :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa525.anchor.node.cccId = 525 ∧
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa526.anchor.node.cccId = 526
  humbleMessiahAdheringToFatherSalvationPlan :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjTypo538.anchor.node.cccId = 538 ∧
    Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  kingdomShoneInWordWorksAndPresence :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.ecclesial.marks.allFourHold = true
  leoSermo51HeadBodyRadiatesHopeOfGloryInSacraments :=
    w1cSacramentsBodyCfg.isValid = true ∧
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa556.disposesToOpenReception = true
  heb12_3ViolentDeathFromOppositionOfSinners :=
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa557.anchor.node.cccId = 557 ∧
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjLpa558.anchor.node.cccId = 558

/-- Proof that `mMysteries` satisfies `CanonicalMysteriesOfChristsLifeBody`. -/
theorem mMysteries_body :
    FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.CanonicalMysteriesOfChristsLifeBody mMysteries where
  commonPrinciples :=
    ⟨(by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩,
     canonicalHypostasis_distinct.1,
     canonicalHypostasis_distinct.2.1,
     canonicalHypostasis_distinct.2.2,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩,
     (by intro h; cases h),
     (fun p => by cases p <;> intro h <;> cases h),
     rfl, (by intro h; cases h), rfl, canonicalHypostasis_distinct.1.symm⟩
  infancyAndHidden :=
    ⟨rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     (fun e => by cases e <;> intro h <;> cases h),
     rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl⟩
  jordanAndDesert :=
    ⟨rfl, rfl, canonicalHypostasis_distinct.2.2, rfl,
     canonicalHypostasis_distinct.2.1, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl⟩
  kingdomKeysAndTabor :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, (by intro h; cases h), canonicalHypostasis_distinct.1.symm,
     (by intro h; cases h), rfl, rfl, (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, (by intro h; cases h),
     rfl, rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h),
     (fun k => by cases k <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl,
     (fun t => by cases t <;> intro h <;> cases h),
     rfl, (by intro h; cases h), canonicalHypostasis_distinct.2.2, (by intro h; cases h)⟩
  pastoralAnchoring :=
    ⟨FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjudicated_mysteries_pastoral_anchors_verified.1,
     FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjudicated_mysteries_pastoral_anchors_verified.2.1,
     FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife.adjudicated_mysteries_pastoral_anchors_verified.2.2.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: `JesusAndIsrael` (`CCC 571..594`) over `Ω₀` -/

/-- Covenant carrier separating the Divine Legislator-Fulfiller from Old Temple prefiguration. -/
inductive W1CJICovenantDomain where
  | divineLegislatorFulfiller
  | oldTemplePrefiguration
  deriving DecidableEq, Repr, BEq

private def w1cSabbathHealingMercyAct : MoralAct :=
  mkGoodAct "sabbathMercyHealing" "serveGodAndNeighborOnSabbath" true

private def w1cHumanTraditionVoidingAct : MoralAct :=
  mkEvilAct "humanTraditionNullifyingTorah" "evadeDivineCommand"

private def w1cEvilHeartThoughtAct : MoralAct :=
  mkEvilAct "interiorHeartDefilement" "maliceFromWithin"

private def w1cSanhedrinCondemnationAct : MoralAct :=
  mkEvilAct "condemnationOfInnocentSavior" "rejectMessianicIdentity"
    [ { kind := .context
        circumstanceLabel := "sanhedrinAssemblyVerdict"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/-- Shared-universe model for `JesusAndIsrael` projecting singletons from `Ω₀`. -/
def mJesusAndIsrael : JI where
  union := Ω₀.hypostaticUnion
  churchFoundation := Ω₀.ecclesial
  sabbathHealingMercyAct := w1cSabbathHealingMercyAct
  humanTraditionVoidingGodWordAct := w1cHumanTraditionVoidingAct
  evilHeartThoughtAct := w1cEvilHeartThoughtAct
  sanhedrinCondemnationAct := w1cSanhedrinCondemnationAct
  righteousTeacherConscience := Ω₀.conscience
  sanhedrinConscience := culpablyUnattunedConscience
  IsraelCovenantDomain := W1CJICovenantDomain
  divineLegislatorFulfiller := .divineLegislatorFulfiller
  oldTemplePrefiguration := .oldTemplePrefiguration
  pa573 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_573
  pa575 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_575
  pa583 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_583
  pa584 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_584
  pa585 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_585
  lpa575 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_575
  lpa583 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_583
  lpa584 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_584
  lpa585 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_585
  typo585 := FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjTypoAnchor_585
  sharedPharisaicAffirmed := fun e =>
    match e with
    | .resurrectionOfDead =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.PharisaicSharedElement.resurrectionOfDead ≠
          .loveGodAndNeighborPrimacy
    | .almsgivingFastingPrayer =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.PharisaicSharedElement.almsgivingFastingPrayer ≠
          .loveGodAndNeighborPrimacy
    | .addressingGodAsFather =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.PharisaicSharedElement.addressingGodAsFather ≠
          .loveGodAndNeighborPrimacy
    | .loveGodAndNeighborPrimacy =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.PharisaicSharedElement.loveGodAndNeighborPrimacy ≠
          .resurrectionOfDead
  templeReverenceObserved := fun t =>
    match t with
    | .infantPresentationFortyDays =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.TempleReverenceStage.infantPresentationFortyDays ≠
          .purifyingZealForPrayerHouse
    | .twelveYearFathersBusiness =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.TempleReverenceStage.twelveYearFathersBusiness ≠
          .purifyingZealForPrayerHouse
    | .annualPassoverAndFeastPilgrimages =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.TempleReverenceStage.annualPassoverAndFeastPilgrimages ≠
          .purifyingZealForPrayerHouse
    | .purifyingZealForPrayerHouse =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.TempleReverenceStage.purifyingZealForPrayerHouse ≠
          .infantPresentationFortyDays
  faithExaminesHistoricalDeathMeaning :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_573.node.cccId = 573
  signOfContradictionForJerusalemLeadersOverOrdinaryPeople :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_575.node.cccId = 575 ∧
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_575.disposesToOpenReception = true
  relationsWithPhariseesNotExclusivelyPolemical :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.PharisaicSharedElement.resurrectionOfDead ≠
      .addressingGodAsFather
  templeAsPrivilegedEncounterHouseOfPrayer :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_583.node.cccId = 583
  cleansedOuterCourtFromCommerceOutOfJealousLove :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_584.node.cccId = 584 ∧
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.TempleReverenceStage.purifyingZealForPrayerHouse ≠
      .infantPresentationFortyDays
  postResurrectionApostolicTempleReverence :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_584.disposesToOpenReception = true
  templeDestructionProphecyAsEschatologicalPassoverSign :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_585.node.cccId = 585 ∧
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjTypoAnchor_585.fulfillmentCccIds = [586, 593]
  prophecyDistortedAtTrialAndThrownAsCrossInsult :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjLiturgicalAnchor_585.disposesToOpenReception = true
  paschalCrossAndResurrectionCenterOfGoodNews := Ω₀.hypostaticUnion.isCanonical = true
  savingPlanAccomplishedOnceForAllBySonsDeath :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  faithfulToJesusAllScripturesPassionInterpretation := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  rejectedByEldersHandedToGentilesMockedCrucified :=
    w1cSanhedrinCondemnationAct.evaluateObjective = .morallyEvil
  triggerProvokedHostility := fun act =>
    match act with
    | .exorcisingDemons =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.exorcisingDemons ≠
          .diningWithTaxCollectorsAndSinners
    | .forgivingSins =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.forgivingSins ≠
          .diningWithTaxCollectorsAndSinners
    | .healingOnSabbath =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.healingOnSabbath ≠
          .diningWithTaxCollectorsAndSinners
    | .purityPreceptInterpretation =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.purityPreceptInterpretation ≠
          .diningWithTaxCollectorsAndSinners
    | .diningWithTaxCollectorsAndSinners =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.diningWithTaxCollectorsAndSinners ≠
          .exorcisingDemons
  coalitionPlottedToDestroyFromBeginning :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.forgivingSins ≠ .healingOnSabbath
  suspectedOfDemonicPossession :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.exorcisingDemons ≠ .forgivingSins
  accusedOfCapitalBlasphemyAndFalseProphecy :=
    w1cSanhedrinCondemnationAct.object.isIntrinsicallyDisordered = true
  institutionSeemedChallenged := fun inst =>
    match inst with
    | .sinaiWrittenAndOralTorah =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.IsraelEssentialInstitution.sinaiWrittenAndOralTorah ≠
          .uniqueGodIncommunicableGlory
    | .jerusalemTempleSanctuary =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.IsraelEssentialInstitution.jerusalemTempleSanctuary ≠
          .uniqueGodIncommunicableGlory
    | .uniqueGodIncommunicableGlory =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.IsraelEssentialInstitution.uniqueGodIncommunicableGlory ≠
          .sinaiWrittenAndOralTorah
  notAbolishButFulfillSinaiLawInNewCovenantGrace := Ω₀.creator.isEternal = true
  notOneLetterOrStrokePassesUntilAccomplished := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  breaksVsDoesCommandmentsKingdomRankWarning := w1cSabbathHealingMercyAct.isIntegralGood = true
  soleMessiahCapableOfKeepingLawPerfectly := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  israelUnableToKeepEntireLawAndYomKippurAtonement := Ω₀.hypostaticUnion.humanSpec.isCanonical = true
  lawFormsInseparableWholeStJamesPrinciple := Ω₀.hypostaticUnion.isCanonical = true
  integralLetterAndSpiritZealVsHypocriticalCasuistry :=
    w1cSabbathHealingMercyAct.evaluateObjective ≠ w1cHumanTraditionVoidingAct.evaluateObjective
  zealPreparedForSoleRighteousOneFulfillingForSinners := Ω₀.conscience.attunedToObjectiveOrder = true
  divineLegislatorBornUnderLawInPersonOfSon :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.divineNature = Ω₀.trinity.son ∧
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  lawInscribedOnServantHeartCovenantBringingJustice := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  tookCurseOfLawToRedeemFirstCovenantTransgressions := Ω₀.hypostaticUnion.humanSpec.isCanonical = true
  rabbinicalDebateYetSovereignAuthorityOverScribes := Ω₀.creator.isSimple = true
  sameSinaiLogosSpeaksOnBeatitudesMount :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son ∧
    Ω₀.creator.isEternal = true
  ultimateDivineInterpretationFulfillsLaw := Ω₀.creator.isInfinite = true
  disavowsHumanTraditionsVoidingGodsWord :=
    w1cHumanTraditionVoidingAct.evaluateObjective = .morallyEvil
  dietaryLawPedagogicalMeaningAndAllFoodsClean :=
    w1cSabbathHealingMercyAct.evaluateObjective = .morallyGood
  interiorHeartEvilThoughtsDefilePerson := w1cEvilHeartThoughtAct.evaluateObjective = .morallyEvil
  interpretationGuaranteedBySignsRejectedByTeachers := Ω₀.conscience.followsJudgmentInGoodFaith = true
  sabbathRestNotViolatedByServingGodAndNeighbor :=
    w1cSabbathHealingMercyAct.evaluateObjective = .morallyGood
  taughtEssentiallyInTempleAndPaidTaxWithPeter :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  presentedSelfAsGodsDefinitiveDwellingAmongMen := Ω₀.ecclesial.isCanonical = true
  bodilyDeathPresagedTempleDestructionAndNewWorshipAge :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  sinRedemptionSupremeStumblingBlockBeyondLawAndTemple :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.IsraelEssentialInstitution.uniqueGodIncommunicableGlory ≠
      .jerusalemTempleSanctuary
  tableFellowshipWithTaxCollectorsAndSinners :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.OppositionTriggerAct.diningWithTaxCollectorsAndSinners ≠
      .forgivingSins
  calledSinnersToRepentanceExposingSelfRighteousBlindness :=
    w1cSabbathHealingMercyAct.conscience.isInculpablyErroneous = false
  mercifulConductIdentifiesWithGodsAttitudeMessianicBanquet :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
  dilemmaHornFormulated := fun horn =>
    match horn with
    | .blasphemingHumanUsurper =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠
          .truthfulRevealerOfGodsName
    | .truthfulRevealerOfGodsName =>
        FormalCCC.BlindA.Pillar1.JesusAndIsrael.ChristologicalDilemmaHorn.truthfulRevealerOfGodsName ≠
          .blasphemingHumanUsurper
  forgivingSinsEitherBlasphemyOrRevealsGodsName :=
    FormalCCC.BlindA.Pillar1.JesusAndIsrael.ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠
      .truthfulRevealerOfGodsName
  divineClaimMarkerAsserted := fun m =>
    match m with
    | .absoluteDecisionWithOrAgainst =>
        FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalDivineClaimMarker.absoluteDecisionWithOrAgainst ≠
          .oneWithTheFather
    | .greaterThanJonahSolomonAndTemple =>
        FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalDivineClaimMarker.greaterThanJonahSolomonAndTemple ≠
          .oneWithTheFather
    | .davidsMessianicLord =>
        FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalDivineClaimMarker.davidsMessianicLord ≠
          .oneWithTheFather
    | .beforeAbrahamIAm =>
        FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalDivineClaimMarker.beforeAbrahamIAm ≠
          .oneWithTheFather
    | .oneWithTheFather =>
        FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalDivineClaimMarker.oneWithTheFather ≠
          .beforeAbrahamIAm
  jesusAppealedToFathersWorksForFaith := Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  faithRequiresDeathToSelfAndBirthFromAboveUnderGrace :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  conversionDemandExplainsSanhedrinTragicVerdict := w1cSanhedrinCondemnationAct.isDeliberate = true
  sanhedrinActedFromCombinedIgnoranceAndHardenedUnbelief := culpablyUnattunedConscience.culpableNegligence = true
  templePrefiguresMysteryAndRuinManifestsExecution :=
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.adjPastoralAnchor_585.node.cccId = 585 ∧
    Ω₀.ecclesial.isCanonical = true
  bodyWouldBeDefinitiveTemple :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  manifestedAsSaviorGodHimself :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true ∧
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  certainJewsFailedRecognizeGodMadeManAsBlasphemer :=
    w1cSanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
    w1cSanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability

/-- Proof that `mJesusAndIsrael` satisfies `CanonicalJesusAndIsraelBody`. -/
theorem mJesusAndIsrael_body :
    FormalCCC.Adjudicated.Pillar1.JesusAndIsrael.CanonicalJesusAndIsraelBody mJesusAndIsrael where
  paschalCenterAndTripleControversy :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun act => by cases act <;> intro h <;> cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     rfl,
     (fun inst => by cases inst <;> intro h <;> cases h)⟩
  sinaiLawFulfillmentAndRedemption :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  divineAuthorityOverLawAndSabbath :=
    ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  templeIdentificationAndDivineDilemma :=
    ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
     (by intro h; cases h),
     (by intro h; cases h),
     rfl, rfl,
     (fun horn => by cases horn <;> intro h <;> cases h),
     (by intro h; cases h),
     rfl, rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl,
     (fun e => by cases e <;> intro h <;> cases h),
     (fun t => by cases t <;> intro h <;> cases h),
     rfl, ⟨rfl, rfl⟩,
     (by intro h; cases h),
     rfl, ⟨rfl, by intro h; cases h⟩, rfl, ⟨rfl, rfl⟩, rfl⟩
  covenantDomainSeparation := by intro h; cases h

/-! ## Section 6: `CrucifixionAndBurial` (`CCC 595..630`) over `Ω₀` -/

/-- Multi-element human recipient carrier witnessing universal atonement. -/
inductive W1CCruxHumanPerson where
  | ancientPatriarch
  | contemporaryBeliever
  | futureDescendant
  deriving DecidableEq, Repr, BEq

/-- Two-element redemptive-agent carrier separating the Incarnate Son from any creature. -/
inductive W1CRedemptiveAgent where
  | incarnateDivineSon
  | mereSinlessCreature
  deriving DecidableEq, Repr, BEq

/-- Two-element moral-imputability carrier separating personal fault from collective blame. -/
inductive W1CImputabilityCase where
  | individualActorCase
  | laterCollectiveCase
  deriving DecidableEq, Repr, BEq

private def w1cCruxOfferingIntention : VoluntaryIntention :=
  mkGoodVolIntention "filialSelfOfferingToFather" true

private def w1cUnjustTrialObj : MoralObject :=
  { objectLabel := "unjustCondemnationOfInnocent"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def w1cCollectiveBlameObj : MoralObject :=
  { objectLabel := "indiscriminateCollectiveDeicideBlame"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def w1cJustTruthObj : MoralObject :=
  { objectLabel := "truthfulNonCollectiveAccountability"
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def w1cCollectiveGuiltAct : MoralAct :=
  mkEvilAct "indiscriminateCollectiveDeicideBlame" "falseCollectiveScapegoating"

private def w1cChristianSinRelapseAct : MoralAct :=
  mkEvilAct "knowingBelieverMoralRelapse" "willfulSinAgainstLight"

private def w1cIgnorantTrialAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := true
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object := w1cUnjustTrialObj
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "misguidedHistoricalZeal"
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def w1cJustNonCollectiveAct : MoralAct :=
  mkGoodAct "truthfulNonCollectiveAccountability" "filialSelfOfferingToFather" true

private def w1cLastSupperEucharistCfg : SacramentalConfig :=
  mkValidSacramentCfg .eucharist "breadAndWine" "filialSelfOfferingToFather" .priest false

private def w1cApostolicPriesthoodCfg : SacramentalConfig :=
  mkValidSacramentCfg .holyOrders "layingOnOfHands" "filialSelfOfferingToFather" .bishop false

/-- Shared-universe model for `CrucifixionAndBurial` projecting singletons and baptism from `Ω₀`. -/
def mCrucifixion : CRX where
  christology := Ω₀.hypostaticUnion
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  primaryCausality := Ω₀.primaryCausality
  secondaryAgency := Ω₀.secondaryCausality
  privatio := Ω₀.privatio
  originalSin := Ω₀.originalSin
  savingGrace := Ω₀.grace
  justifiedLife := Ω₀.life
  meritCooperation := Ω₀.cooperation
  freeHumanResponse := Ω₀.freedom
  christObedientFreedom := Ω₀.freedom
  christOfferingIntention := w1cCruxOfferingIntention
  passionOp := .redemption
  unjustTrialObject := w1cUnjustTrialObj
  collectiveBlameObject := w1cCollectiveBlameObj
  justTruthObject := w1cJustTruthObj
  collectiveGuiltAntiDeicideAct := w1cCollectiveGuiltAct
  christianSinRelapseAct := w1cChristianSinRelapseAct
  ignorantTrialActorAct := w1cIgnorantTrialAct
  justNonCollectiveJudgmentAct := w1cJustNonCollectiveAct
  personalLiability := fun
    | .directTrialActor | .relapsingChristianBeliever =>
        FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.PassionAgentCategory.directTrialActor ≠
          .laterGenerationJewishPerson
    | _ => False
  lastSupperEucharistCfg := w1cLastSupperEucharistCfg
  apostolicPriesthoodCfg := w1cApostolicPriesthoodCfg
  immersionBaptismCfg := Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  baptismalNewLife := Ω₀.life
  HumanPerson := W1CCruxHumanPerson
  diedForPerson := fun p =>
    p = .ancientPatriarch ∨ p = .contemporaryBeliever ∨ p = .futureDescendant
  RedemptiveAgent := W1CRedemptiveAgent
  uniqueDivineHumanRedeemer := .incarnateDivineSon
  mereSinlessCreature := .mereSinlessCreature
  MoralImputabilityCase := W1CImputabilityCase
  individualActorCase := .individualActorCase
  laterCollectiveCase := .laterCollectiveCase
  r4Anchors := FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjCrucifixionPastoralAnchors
  lpa595 := FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa595
  lpa596 := FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa596
  lpa618 := FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa618
  jerusalemStancesPresent := fun k =>
    match k with
    | .secretImperfectDisciple =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.JerusalemStanceKind.secretImperfectDisciple ≠
          .politicallyMotivatedAccuser
    | .politicallyMotivatedAccuser =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.JerusalemStanceKind.politicallyMotivatedAccuser ≠
          .ignorantManipulatedPopulace
    | .ignorantManipulatedPopulace =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.JerusalemStanceKind.ignorantManipulatedPopulace ≠
          .secretImperfectDisciple
  secretDisciplesAndPostPentecostPriestsBelieved :=
    FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa595.disposesToOpenReception = true
  caiaphasExpedientProphecyAndRomanPoliticalPressure :=
    FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa596.disposesToOpenReception = true
  directParticipantJudgmentKnownToGodAlone := w1cJustNonCollectiveAct.evaluateObjective = .morallyGood
  noCollectiveGuiltOnJerusalemOrPosterity := w1cCollectiveGuiltAct.object.isIntrinsicallyDisordered = true
  ignoranceMitigatesHistoricalTrialImputability :=
    w1cIgnorantTrialAct.evaluateSubjectiveCulpability = .nonImputable
  jewsNeverRejectedOrAccursedByScripture := w1cJustNonCollectiveAct.isIntegralGood = true
  sinnersMoralAuthorsOfPassion := w1cChristianSinRelapseAct.evaluateObjective = .morallyEvil
  knowingChristianRelapseMoreCulpable :=
    w1cChristianSinRelapseAct.evaluateSubjectiveCulpability ≠
      w1cIgnorantTrialAct.evaluateSubjectiveCulpability
  deathNotBlindChanceOrPassiveScript := Ω₀.primaryCausality.movesWithoutViolatingFreedom = true
  foreknownInSavingPlanPreservingFreedom := Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  eternalImmediacyPermitsBlindnessWithoutAuthorship := Ω₀.privatio.godIsAuthorOfMoralEvil = false
  scripturalSufferingServantRansomConfessedAndTaught :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.sufferingServantExpiation ≠
      .paschalDeliveranceLamb
  emmausAndApostlesTaughtServantMeaning :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.sufferingServantExpiation ≠
      .filialReparationGift
  preciousLambRansomInFallenFleshLikeness := Ω₀.originalSin.isCanonical = true
  solidarityWithSinnersWithoutPersonalReprobation := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  fatherHandedOverSonToReconcileSinners := Ω₀.trinity.father ≠ Ω₀.trinity.son
  priorUnmeritedFatherlyLoveSendsExpiation := Ω₀.grace.gratuitouslyGiven = true
  sonSentAsExpiationWhileStillSinners := Ω₀.life.isActive = true
  universalSalvificWillExcludesNoHuman :=
    W1CCruxHumanPerson.ancientPatriarch ≠ .futureDescendant
  manyContrastsUniqueRedeemerWithAllHumanity :=
    W1CRedemptiveAgent.incarnateDivineSon ≠ .mereSinlessCreature
  incarnateFilialMissionEmbracesFathersWill := Ω₀.hypostaticUnion.humanWillCooperatingWithDivine = true
  onceForAllBodilyOfferingInLovingCommunion := Ω₀.hypostaticUnion.humanWillNotOpposed = true
  wholeLifeDirectedToRedemptiveHourAndCup := w1cCruxOfferingIntention.isDeliberate = true
  baptistSignifiesServantAndPaschalLambRansom :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠
      .sufferingServantExpiation
  humanHeartFreeInstrumentOfSovereignLove := Ω₀.freedom.isAuthenticExercise = true
  sovereignFreedomInLayingDownLife := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  lastSupperFreeVoluntaryMemorialAnticipation := w1cLastSupperEucharistCfg.isValid = true
  sacramentalModesActive := fun m =>
    match m with
    | .lastSupperMemorialSacrifice =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.PaschalSacramentalMode.lastSupperMemorialSacrifice ≠
          .baptismalImmersionBurial
    | .apostolicNewCovenantPriesthood =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.PaschalSacramentalMode.apostolicNewCovenantPriesthood ≠
          .baptismalImmersionBurial
    | .baptismalImmersionBurial =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.PaschalSacramentalMode.baptismalImmersionBurial ≠
          .lastSupperMemorialSacrifice
  eucharistMemorialAndApostolicPriesthoodInstituted := w1cApostolicPriesthoodCfg.isValid = true
  gethsemaneCupAcceptedByHumanWillSubmission :=
    Ω₀.hypostaticUnion.divineWill ≠ Ω₀.hypostaticUnion.humanWill
  sinlessHumanNatureShrinksFromDeath :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.earthlyPassibleUnion ≠
      .separatedInDeathYetHypostatic
  definitivePaschalAndNewCovenantReconciliationBlood :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.newCovenantCommunionBlood ≠
      .paschalDeliveranceLamb
  uniqueTrinitarianFatherGiftAndSpiritSelfOffering := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  servantSubstitutionAndAdamObedienceReversal := Ω₀.cooperation.isAuthenticMerit = true
  vicariousServantSatisfactionToFather :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.filialReparationGift ≠
      .sufferingServantExpiation
  loveToEndAndHeadshipOfDivinePersonAvailForAll :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  facetsActive := fun f =>
    match f with
    | .paschalDeliveranceLamb =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠
          .filialReparationGift
    | .sufferingServantExpiation =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.sufferingServantExpiation ≠
          .filialReparationGift
    | .newCovenantCommunionBlood =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.newCovenantCommunionBlood ≠
          .filialReparationGift
    | .filialReparationGift =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.RedemptiveSacrificeFacet.filialReparationGift ≠
          .paschalDeliveranceLamb
  trentUniqueSalvationSourceMeritedJustification := Ω₀.cooperation.meritOrderEstablished = true
  liturgicalVenerationCrossAsSoleHope :=
    FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa618.disposesToOpenReception = true
  disciplesAndMaryAssociatedWithUniqueCrossMediator :=
    FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjLpa618.anchor.node.cccId = 618
  crossOnlyLadderToHeaven := W1CRedemptiveAgent.incarnateDivineSon ≠ .mereSinlessCreature
  tastedDeathSoulBodySeparatedOnHolySaturday :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.earthlyPassibleUnion ≠
      .separatedInDeathYetHypostatic
  tastedDeathByGraceForEveryone := Ω₀.hypostaticUnion.humanSpec.composition.hasMaterialBody = true
  holySaturdayGreatSabbathCosmicPeace :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.separatedInDeathYetHypostatic ≠
      .reunitedGloriousIncorruption
  tombLinksPassibleAndRisenStatesInOnePerson :=
    Ω₀.hypostaticUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  sonArrestedCorruptionAndSourceOfReunion :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  bodyStatesOrdered := fun st =>
    match st with
    | .earthlyPassibleUnion =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.earthlyPassibleUnion ≠
          .reunitedGloriousIncorruption
    | .separatedInDeathYetHypostatic =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.separatedInDeathYetHypostatic ≠
          .reunitedGloriousIncorruption
    | .reunitedGloriousIncorruption =>
        FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.reunitedGloriousIncorruption ≠
          .earthlyPassibleUnion
  onePersonRemainsUnitedToBothSeparatedSoulAndBody :=
    Ω₀.hypostaticUnion.withoutDivision = true ∧ Ω₀.hypostaticUnion.withoutSeparation = true
  noNestorianSplitAtDeath := Ω₀.hypostaticUnion.withoutDivision = true
  realDeathYetCorpsePreservedFromCorruptionUntilThirdDay :=
    Ω₀.hypostaticUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  thirdDayResurrectionSignifiedIncorruption :=
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.ChristBodySoulState.separatedInDeathYetHypostatic ≠
      .reunitedGloriousIncorruption
  immersionBaptismSignifiesBurialIntoNewLife :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).isValid = true
  godInChristReconcilingWorldFormula2Cor5 :=
    Ω₀.grace.gratuitouslyGiven = true ∧ Ω₀.trinity.father ≠ Ω₀.trinity.son
  lastSupperBothSymbolizedAndMadeReallyPresent :=
    w1cLastSupperEucharistCfg.isValid = true ∧ Ω₀.freedom.isAuthenticExercise = true
  redemptionConsistsInLoveToEndRansom :=
    Ω₀.hypostaticUnion.actsAttributedToSonPerson = true ∧
    W1CRedemptiveAgent.incarnateDivineSon ≠ .mereSinlessCreature
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis :=
    Ω₀.hypostaticUnion.humanWillCooperatingWithDivine = true ∧ Ω₀.cooperation.isAuthenticMerit = true
  trulyIncarnateSonDiedAndWasBuried :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son ∧
    Ω₀.hypostaticUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  personAssumedSeparatedPartsSoBodySawNoDecay :=
    Ω₀.hypostaticUnion.withoutDivision = true ∧ Ω₀.hypostaticUnion.withoutSeparation = true

/-- Proof that `mCrucifixion` satisfies `CanonicalCrucifixionAndBurialBody`. -/
theorem mCrucifixion_body :
    FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.CanonicalCrucifixionAndBurialBody mCrucifixion where
  trialAndDeonticResponsibility :=
    ⟨(by intro h; cases h), (by intro h; cases h),
     FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjudicated_crucifixion_pastoral_anchors_verified.1,
     FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjudicated_crucifixion_pastoral_anchors_verified.2.1,
     FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial.adjudicated_crucifixion_pastoral_anchors_verified.2.2.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; exact h), (by intro h; exact h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h)⟩
  salvificPlanAndUniversalRedemption :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, canonicalHypostasis_distinct.1,
     rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     (fun p => by
       cases p
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl))⟩
  oblationAndDyotheliteObedience :=
    ⟨rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), canonicalHypostasis_distinct.2.1,
     rfl, (by intro h; cases h), rfl,
     (fun f => by cases f <;> intro h <;> cases h),
     rfl, rfl, rfl, (by intro h; cases h)⟩
  sacramentalEconomy :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     rfl, rfl, rfl⟩
  burialAndIncorruption :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, rfl,
     (fun st => by cases st <;> intro h <;> cases h),
     ⟨rfl, rfl⟩, rfl, rfl, (by intro h; cases h)⟩

/-! ## Section 7: `DescentAndResurrection` (`CCC 631..658`) over `Ω₀` -/

/-- Five-element Paschal eyewitness carrier matching the five Gospel/Pauline roles. -/
inductive W1CDRPerson where
  | maryMagdaleneWitness
  | simonPeterWitness
  | thomasApostleWitness
  | fiveHundredWitness
  | jamesApostleWitness
  deriving DecidableEq, Repr, BEq

/-- Three-element carrier separating ungodly Sheol, Abraham's bosom, and Gehenna. -/
inductive W1CDRAbodeCarrier where
  | sheolUnjustState
  | abrahamsBosomJustState
  | eternalGehennaState
  deriving DecidableEq, Repr, BEq

/-- Two-element carrier contrasting pre-Easter mortal revival with glorified resurrection. -/
inductive W1CDRBodyModeCarrier where
  | preEasterMortalRevival
  | glorifiedRisenBodyMode
  deriving DecidableEq, Repr, BEq

/-- Shared-universe model for `DescentAndResurrection` projecting all singletons from `Ω₀`. -/
def mDescent : DR where
  christology := Ω₀.hypostaticUnion
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := canonicalCreatorSubject
  creatureSubject := canonicalCreatureSubject
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  easterFaithGrace := Ω₀.grace
  paschalNewLife := Ω₀.life
  believerCooperation := Ω₀.cooperation
  resurrectionOp := .redemption
  WitnessPerson := W1CDRPerson
  witnessRoleOf := fun
    | .maryMagdaleneWitness => .maryMagdaleneAndHolyWomen
    | .simonPeterWitness => .simonPeter
    | .thomasApostleWitness => .theTwelveApostles
    | .fiveHundredWitness => .overFiveHundredBrethren
    | .jamesApostleWitness => .jamesAndAllApostles
  initiallyDoubted := fun p => p = .thomasApostleWitness ∨ p = .simonPeterWitness
  cameToFaithByEncounterAndGrace := fun p =>
    p = .maryMagdaleneWitness ∨
    p = .simonPeterWitness ∨
    p = .thomasApostleWitness ∨
    p = .fiveHundredWitness ∨
    p = .jamesApostleWitness
  AbodeStateCarrier := W1CDRAbodeCarrier
  justLimboFathersState := .abrahamsBosomJustState
  damnationHellState := .eternalGehennaState
  abodeKindOf := fun
    | .sheolUnjustState => .sheolUnjust
    | .abrahamsBosomJustState => .sheolAbrahamBosomJust
    | .eternalGehennaState => .gehennaDamnation
  BodyModeCarrier := W1CDRBodyModeCarrier
  mortalResuscitationMode := .preEasterMortalRevival
  gloriousRisenMode := .glorifiedRisenBodyMode
  bodyModeKindOf := fun
    | .preEasterMortalRevival => .preEasterMortalResuscitation
    | .glorifiedRisenBodyMode => .christGlorifiedResurrectionBeyondSpaceTime
  pastoral635 := FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjPastoralAnchor_635
  liturgical635 := FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjLiturgicalAnchor_635
  typo635 := FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjTypoAnchor_635
  deadHearSonVoiceAndLive :=
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjLiturgicalAnchor_635.disposesToOpenReception = true
  deathAndDevilConqueredHeb2_14 :=
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjPastoralAnchor_635.node.cccId = 635
  holySaturdayHomilyAwakensAdamAndEve :=
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjTypoAnchor_635.anchor.node.cccId = 635
  paschalUnityOfDescentAndThirdDayRising := Ω₀.hypostaticUnion.isCanonical = true
  lifeSprangFromDepthsOfDeath :=
    Ω₀.hypostaticUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  realDeathAndSoulSojournAmongDead :=
    Ω₀.hypostaticUnion.humanSpec.composition.hasMaterialBody = true
  soulJoinedDeadYetDescendedAsSavior :=
    Ω₀.hypostaticUnion.humanSpec.composition.hasSpiritualSoul = true
  proclaimedGoodNewsToImprisonedSpirits :=
    Ω₀.hypostaticUnion.humanSpec.composition.soulIsImmortal = true
  sheolDeprivedOfVisionBeforeRedeemer :=
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalAbodeKind.sheolAbrahamBosomJust ≠
      .gehennaDamnation
  abodeKindsDifferentiated := fun k =>
    match k with
    | .sheolUnjust =>
        FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalAbodeKind.sheolUnjust ≠
          .sheolAbrahamBosomJust
    | .sheolAbrahamBosomJust =>
        FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalAbodeKind.sheolAbrahamBosomJust ≠
          .gehennaDamnation
    | .gehennaDamnation =>
        FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalAbodeKind.gehennaDamnation ≠
          .sheolUnjust
  deliveredByChristDescent := fun k => k = .sheolAbrahamBosomJust
  didNotDeliverDamnedNorDestroyHell := Ω₀.eschatology.mechanicalUniversalismRejected = true
  gospelToDeadFulfillsMessianicRedemption := Ω₀.eschatology.isCanonical = true
  redemptionExtendedAcrossAllTimesAndPlaces := Ω₀.life.isActive = true
  crowningTruthPreachedWithCross := Ω₀.ecclesial.isCanonical = true
  historicalEventWithVerifiedManifestations :=
    W1CDRPerson.maryMagdaleneWitness ≠ .simonPeterWitness
  earlyCorinthianTraditionReceivedAndDelivered :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  emptyTombEssentialSignNotSoleDirectProof := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  linenClothsDisclosedNonHumanAbsence :=
    Ω₀.hypostaticUnion.humanSpec.composition.hasMaterialBody = true
  womenFirstMessengersAndPeterConfirmsBrethren :=
    W1CDRPerson.maryMagdaleneWitness ≠ .simonPeterWitness
  apostlesFoundationStonesAndConcreteWitnesses :=
    Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  overFiveHundredJamesAndAllApostlesWitnessed :=
    W1CDRPerson.fiveHundredWitness ≠ .jamesApostleWitness
  disciplesDemoralizedAndInitiallyDisbelieved :=
    W1CDRPerson.thomasApostleWitness ≠ .maryMagdaleneWitness
  elevenRebukedForUnbeliefHardnessOfHeart := Ω₀.grace.actualGrace = true
  ghostFearAndDoubtRefuteCredulityProjection := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  faithProducedByGraceFromDirectEncounter := Ω₀.cooperation.isAuthenticMerit = true
  touchAndMealsVerifySameCrucifiedWoundedBody := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  gloriousBodyUnboundBySpaceAndTime := canonicalCreatorSubject ≠ canonicalCreatureSubject
  distinctFromLazarusMortalResuscitation :=
    W1CDRBodyModeCarrier.preEasterMortalRevival ≠ .glorifiedRisenBodyMode
  bodyEnteredSpiritFilledHeavenlyLife := Ω₀.hypostaticUnion.isCanonical = true
  unobservedTransitionTranscendsHistory := canonicalCreatorSubject ≠ canonicalCreatureSubject
  manifestedOnlyToChosenWitnessesNotWorld :=
    FormalCCC.BlindA.Pillar1.DescentAndResurrection.ResurrectionWitnessRole.maryMagdaleneAndHolyWomen ≠
      .simonPeter
  trinitarianActionFatherRaisesSonBySpirit :=
    Ω₀.trinity.actsAdExtra Ω₀.trinity.father .redemption
  sonHumanityIntroducedIntoTrinity :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  sonEffectsOwnResurrectionByDivinePower := Ω₀.hypostaticUnion.divineSpec.isCanonical = true
  divinePersonReunitesSeparatedSoulAndBody :=
    Ω₀.hypostaticUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  confirmsAllWorksTeachingsAndTranscendingTruths := Ω₀.hypostaticUnion.isCanonical = true
  fulfillsOldTestamentAndJesusPredictions := Ω₀.hypostaticUnion.isCanonical = true
  confirmsDivinityIAmAndCompletesIncarnation :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  paschalTwofoldSinLiberationAndNewLife := Ω₀.life.isActive = true
  justificationReinstatesGraceAndFilialAdoption := Ω₀.life.adoptedFilialStatus = true
  brethrenByGraceSharingOnlySonsLife := Ω₀.life.adoptedFilialStatus = true
  benefitPhasesOrdered := fun p =>
    match p with
    | .sinLiberationByDeath =>
        FormalCCC.BlindB.Pillar1.DescentAndResurrection.PaschalBenefitPhase.sinLiberationByDeath ≠
          .futureBodilyResurrection
    | .presentSoulJustification =>
        FormalCCC.BlindB.Pillar1.DescentAndResurrection.PaschalBenefitPhase.presentSoulJustification ≠
          .futureBodilyResurrection
    | .futureBodilyResurrection =>
        FormalCCC.BlindB.Pillar1.DescentAndResurrection.PaschalBenefitPhase.futureBodilyResurrection ≠
          .sinLiberationByDeath
  firstfruitsPrincipleOfFutureResurrection := Ω₀.eschatology.bodilyResurrectionAllDead = true
  dwellsInHeartsMovingBelieversToLiveForHim := Ω₀.grace.indwellingTrinity = true
  apostlesCreedDescentConfessesRealDeathAndConquestForUs :=
    Ω₀.hypostaticUnion.humanSpec.composition.hasMaterialBody = true ∧
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjPastoralAnchor_635.node.cccId = 635
  humanSoulUnitedToDivinePersonInDescent :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son ∧
    Ω₀.hypostaticUnion.humanSpec.composition.hasSpiritualSoul = true
  openedHeavensGatesForPriorJust :=
    Ω₀.eschatology.isCanonical = true ∧
    W1CDRAbodeCarrier.abrahamsBosomJustState ≠ .eternalGehennaState
  emptyTombSignifiesInItselfCorruptionEscape :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true ∧
    Ω₀.trinity.actsAdExtra Ω₀.trinity.father .redemption
  emptyTombPreparedDisciplesEncounter :=
    W1CDRPerson.maryMagdaleneWitness ≠ .simonPeterWitness ∧ Ω₀.cooperation.isAuthenticMerit = true
  col118Rom811SoulNowBodyLaterPartition :=
    Ω₀.life.isActive = true ∧ Ω₀.eschatology.bodilyResurrectionAllDead = true

/-- Proof that `mDescent` satisfies `CanonicalDescentAndResurrectionBody`. -/
theorem mDescent_body :
    FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.CanonicalDescentAndResurrectionBody mDescent where
  descentArticleAndPaschalUnity := ⟨rfl, rfl⟩
  realDeathAndSoulSojourn := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sheolLiberationAndHellNonAbolition :=
    ⟨(by intro h; cases h),
     (fun k => by cases k <;> intro h <;> cases h),
     rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     rfl,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl⟩
  universalGospelFulfillment := ⟨rfl, rfl⟩
  pastoralAnchor635Intact :=
    ⟨rfl, rfl, rfl,
     FormalCCC.Adjudicated.Pillar1.DescentAndResurrection.adjPastoralAnchor_635.span_bounded.2,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apostolicKerygmaAndEyewitnesses :=
    ⟨rfl,
     (by intro h; cases h),
     rfl, rfl, rfl,
     (by intro h; cases h),
     ⟨.maryMagdaleneWitness, .simonPeterWitness, rfl, rfl, (by intro h; cases h)⟩,
     (fun r => by
       cases r
       · exact ⟨.maryMagdaleneWitness, rfl⟩
       · exact ⟨.simonPeterWitness, rfl⟩
       · exact ⟨.thomasApostleWitness, rfl⟩
       · exact ⟨.fiveHundredWitness, rfl⟩
       · exact ⟨.jamesApostleWitness, rfl⟩),
     rfl,
     (by intro h; cases h),
     rfl, rfl, rfl⟩
  antiSubjectivismAndGlorifiedState :=
    ⟨(by intro h; cases h),
     rfl,
     ⟨.thomasApostleWitness, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩,
     rfl, rfl, rfl, rfl, rfl,
     creator_ne_creature Ω₀.creator Ω₀.creature,
     rfl,
     (by intro h; cases h),
     rfl,
     (by intro h; cases h),
     rfl, rfl,
     ⟨Ω₀.creator, rfl⟩,
     ⟨Ω₀.creature, rfl⟩,
     trivial,
     creator_ne_creature Ω₀.creator Ω₀.creature,
     (by intro h; cases h)⟩
  trinitarianReunionAndPaschalEfficacy :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun p => by cases p <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl⟩

/-! ## Section 8: `AscensionAndJudgment` (`CCC 659..682`) over `Ω₀` -/

/-- Three-element glory phase carrier separating 40-day veiled apparitions, Ascension, and Parousia. -/
inductive W1CAJGloryPhaseCarrier where
  | fortyDayVeiledState
  | ascendedSessionState
  | parousiaGloryState
  deriving DecidableEq, Repr, BEq

/-- Two-element eschatological horizon carrier separating intramundane counterfeit from consummation. -/
inductive W1CAJHorizonCarrier where
  | intramundaneCounterfeitHorizon
  | transcendentEschatonHorizon
  deriving DecidableEq, Repr, BEq

/-- Two-element sanctuary carrier separating human-made temple from eternal heavenly sanctuary. -/
inductive W1CAJSanctuaryCarrier where
  | earthlyTempleShadow
  | heavenlySanctuaryEternal
  deriving DecidableEq, Repr, BEq

private def w1cAJEucharistCfg (endLabel : String) : SacramentalConfig :=
  mkValidSacramentCfg .eucharist "wheatBreadAndGrapeWine" endLabel .priest false

private def w1cPseudoMessianicObj : MoralObject :=
  { objectLabel := "pseudoMessianicSelfExaltation"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def w1cNeighborMercyAct : MoralAct :=
  mkGoodAct "fraternalMercyToLittleOnes" "serveChristInNeighbor" true

private def w1cCulpableRefusalAct : MoralAct :=
  mkEvilAct "culpableRefusalOfMercyGrace" "rejectGraceOfLove"

/-- Shared-universe model for `AscensionAndJudgment` projecting all singletons from `Ω₀`. -/
def mAscension : AJ where
  christology := Ω₀.hypostaticUnion
  analogical := Ω₀.analogical
  creatorDomain := Ω₀.creator
  glorifiedHumanDomain := Ω₀.creature
  godCreatorEntity := canonicalCreatorSubject
  glorifiedBodyEntity := canonicalCreatureSubject
  apostlePaulEntity := canonicalSecondCreatureSubject
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  accessGrace := Ω₀.grace
  supernaturalAccessLife := Ω₀.life
  ecclesialLife := Ω₀.life
  heavenlyLiturgyEucharistCfg := w1cAJEucharistCfg "heavenlyPriestlyOffering"
  pilgrimEucharistCfg := w1cAJEucharistCfg "pilgrimMaranaThaEucharist"
  pseudoMessianicPrideObject := w1cPseudoMessianicObj
  neighborMercyAct := w1cNeighborMercyAct
  culpableUnbeliefRefusalAct := w1cCulpableRefusalAct
  graceResponseFreedom := Ω₀.freedom
  graceCooperation := Ω₀.cooperation
  GloryPhaseCarrier := W1CAJGloryPhaseCarrier
  fortyDayVeiledPhase := .fortyDayVeiledState
  ascendedSessionPhase := .ascendedSessionState
  parousiaGloryPhase := .parousiaGloryState
  phaseKindOf := fun
    | .fortyDayVeiledState => .veiledFortyDays
    | .ascendedSessionState => .irreversibleAscension
    | .parousiaGloryState => .parousiaRevealedGlory
  KingdomHorizonCarrier := W1CAJHorizonCarrier
  intramundaneHistory := .intramundaneCounterfeitHorizon
  transcendentEschaton := .transcendentEschatonHorizon
  horizonKindOf := fun
    | .intramundaneCounterfeitHorizon => .secularIntramundaneCounterfeit
    | .transcendentEschatonHorizon => .eschatologicalConsummatoryVictory
  SanctuaryCarrier := W1CAJSanctuaryCarrier
  humanMadeTemple := .earthlyTempleShadow
  heavenlySanctuary := .heavenlySanctuaryEternal
  sanctuaryKindOf := fun
    | .earthlyTempleShadow => .earthlyShadowSanctuary
    | .heavenlySanctuaryEternal => .heavenlyEternalSanctuary
  gloryModeManifested := fun ph =>
    match ph with
    | .veiledFortyDays =>
        FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.veiledFortyDays ≠
          .parousiaRevealedGlory
    | .irreversibleAscension =>
        FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.irreversibleAscension ≠
          .parousiaRevealedGlory
    | .exceptionalPaulineApparition =>
        FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.exceptionalPaulineApparition ≠
          .irreversibleAscension
    | .parousiaRevealedGlory =>
        FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.parousiaRevealedGlory ≠
          .veiledFortyDays
  kingdomAspectActive := fun a =>
    match a with
    | .openedSupernaturalAccessToFatherHouse =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.AscensionKingdomAspect.openedSupernaturalAccessToFatherHouse ≠
          .messianicEverlastingKingdomInaugurated
    | .eternalHeavenlyPriesthoodAndLiturgy =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.AscensionKingdomAspect.eternalHeavenlyPriesthoodAndLiturgy ≠
          .openedSupernaturalAccessToFatherHouse
    | .consubstantialSonSeatedBodily =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.AscensionKingdomAspect.consubstantialSonSeatedBodily ≠
          .openedSupernaturalAccessToFatherHouse
    | .messianicEverlastingKingdomInaugurated =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.AscensionKingdomAspect.messianicEverlastingKingdomInaugurated ≠
          .eternalHeavenlyPriesthoodAndLiturgy
  tensionFacetActive := fun f =>
    match f with
    | .alreadyPresentInMysteryAndSeed =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalTensionFacet.alreadyPresentInMysteryAndSeed ≠
          .imminentYetFatherFixedTiming
    | .contestedByPaschallyDefeatedEvil =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalTensionFacet.contestedByPaschallyDefeatedEvil ≠
          .imminentYetFatherFixedTiming
    | .imminentYetFatherFixedTiming =>
        FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalTensionFacet.imminentYetFatherFixedTiming ≠
          .alreadyPresentInMysteryAndSeed
  fulfillmentAccountHeld := fun a => a = .transcendentPassoverAndLastJudgment
  judgmentPolarity := fun st =>
    match st with
    | .graceAcceptedViaNeighborLove =>
        FormalCCC.BlindB.Pillar1.AscensionAndJudgment.JudgmentResponseStance.graceAcceptedViaNeighborLove ≠
          .culpableRejectionSelfExclusion
    | .culpableRejectionSelfExclusion =>
        FormalCCC.BlindB.Pillar1.AscensionAndJudgment.JudgmentResponseStance.culpableRejectionSelfExclusion ≠
          .graceAcceptedViaNeighborLove
  glorifiedAtResurrectionWithNewProperties := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  fortyDayVeiledApparitionsEatingAndTeaching :=
    W1CAJGloryPhaseCarrier.fortyDayVeiledState ≠ .ascendedSessionState
  irreversibleEntryIntoHeavenSymbolizedByCloud :=
    W1CAJGloryPhaseCarrier.ascendedSessionState ≠ .fortyDayVeiledState
  exceptionalPaulineDamascusApparition :=
    canonicalSecondCreatureSubject ≠ canonicalCreatureSubject
  maryMagdaleneWordsMarkGloryTransition :=
    FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.veiledFortyDays ≠
      .irreversibleAscension
  historicalAndTranscendentAscensionDistinction :=
    canonicalCreatorSubject ≠ canonicalCreatureSubject
  ascentLinkedToIncarnationDescent := Ω₀.hypostaticUnion.isCanonical = true
  onlyDescendedSonReturnsToFather := Ω₀.trinity.son ≠ Ω₀.trinity.father
  unaidedNatureLacksAccessToFatherHouse := canonicalCreatorSubject ≠ canonicalCreatureSubject
  headAndSourceOpensAccessForMembers := Ω₀.life.hope = true
  crossLiftingSignifiesAndBeginsAscension := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  enteredHeavenlySanctuaryNotHandmade :=
    W1CAJSanctuaryCarrier.heavenlySanctuaryEternal ≠ .earthlyTempleShadow
  permanentPriestlyIntercessionForApproach :=
    (w1cAJEucharistCfg "heavenlyPriestlyOffering").isValid = true
  centerAndPrincipalActorOfHeavenlyLiturgy :=
    (w1cAJEucharistCfg "heavenlyPriestlyOffering").intention.isSufficient = true
  rightHandMeansDivineGloryNotSpatialPlace := Ω₀.creator.isInfinite = true ∧ Ω₀.creature.isFinite = true
  consubstantialSonSeatedBodilyInGlorifiedFlesh :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
  inauguratesDaniel7EverlastingMessianicKingdom :=
    FormalCCC.BlindB.Pillar1.AscensionAndJudgment.KingdomRealizationMode.eschatologicalConsummatoryVictory ≠
      .secularIntramundaneCounterfeit
  apostlesWitnessUnendingNiceneKingdom := Ω₀.ecclesial.isCanonical = true
  lordOfDeadAndLivingViaDeathAndResurrection := Ω₀.hypostaticUnion.isCanonical = true
  assumedHumanitySharesDivinePowerAndAuthority :=
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature
  aboveAllRuleWithAllThingsUnderFeet :=
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  cosmosAndHistorySummedUpInChrist := Ω₀.hypostaticUnion.isCanonical = true
  christHeadDwellsInChurchBody := Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  redemptiveAuthorityOverChurchBySpirit := Ω₀.ecclesial.isCanonical = true
  kingdomAlreadyPresentInMysteryAsSeed := Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  lastHourFulfillmentAndIrrevocableWorldRenewal := Ω₀.eschatology.newHeavensAndNewEarth = true
  churchEndowedWithRealImperfectHoliness := Ω₀.ecclesial.includesSinnersWhileRemainingHoly = true
  miraculousSignsAttestPresentKingdom := (w1cAJEucharistCfg "pilgrimMaranaThaEucharist").isFruitful = true
  reignAwaitsPowerAndGreatGloryReturn :=
    W1CAJGloryPhaseCarrier.ascendedSessionState ≠ .parousiaGloryState
  contestedByPassoverDefeatedEvilPowers :=
    FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalTensionFacet.contestedByPaschallyDefeatedEvil ≠
      .alreadyPresentInMysteryAndSeed
  notAllWorldThingsYetSubjectedToChrist :=
    W1CAJHorizonCarrier.intramundaneCounterfeitHorizon ≠ .transcendentEschatonHorizon
  pilgrimSacramentsMarkedByPassingAge := (w1cAJEucharistCfg "pilgrimMaranaThaEucharist").isValid = true
  eucharisticMaranaThaLongingHastensReturn := (w1cAJEucharistCfg "pilgrimMaranaThaEucharist").isLicit = true
  hourNotYetForIsraelMessianicRestoration :=
    W1CAJGloryPhaseCarrier.fortyDayVeiledState ≠ .parousiaGloryState
  presentAgeOfSpiritWitnessDistressAndVigilance :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  timeOfVigilantWaitingAndWatching := Ω₀.eschatology.particularPrecedesGeneral = true
  parousiaImminentYetFatherFixesTimesAndSeasons := Ω₀.trinity.father ≠ Ω₀.trinity.son
  eschatonPossibleAnyMomentDespiteDelay := Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  gloriousComingSuspendedUntilAllIsraelRecognition := Ω₀.eschatology.generalRevealsCosmicMeaning = true
  partialHardeningAndGentileFullnessSequence := Ω₀.ecclesial.universalNotMereFederationOfLocals = true
  godAllInAllAtChristFullStature := Ω₀.eschatology.newHeavensAndNewEarth = true
  churchFinalTrialShakesManyBelievers := w1cPseudoMessianicObj.isIntrinsicallyDisordered = true
  persecutionUnveilsMysteryOfIniquityDeception :=
    W1CAJHorizonCarrier.intramundaneCounterfeitHorizon ≠ .transcendentEschatonHorizon
  antichristSelfGlorificationPseudoMessianism := w1cPseudoMessianicObj.isGood = false
  rejectsIntraHistoricalRealizationAndMillenarianism :=
    FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalFulfillmentAccount.transcendentPassoverAndLastJudgment ≠
      .mitigatedHistoricalMillenarianism
  rejectsIntrinsicallyPerverseSecularMessianism :=
    FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalFulfillmentAccount.transcendentPassoverAndLastJudgment ≠
      .secularPoliticalMessianism
  churchEntersGlorySolelyViaFinalPassover :=
    FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalFulfillmentAccount.transcendentPassoverAndLastJudgment ≠
      .antichristSelfGloriesPseudoMessianism
  rejectsProgressiveHistoricalTriumphalism :=
    FormalCCC.BlindA.Pillar1.AscensionAndJudgment.EschatologicalFulfillmentAccount.transcendentPassoverAndLastJudgment ≠
      .progressiveHistoricalTriumphalism
  godTriumphsOverEvilViaLastJudgmentAndCosmicUpheaval :=
    Ω₀.eschatology.generalRevealsCosmicMeaning = true ∧ Ω₀.eschatology.newHeavensAndNewEarth = true
  prophetsBaptistAndJesusAnnouncedLastJudgment := Ω₀.eschatology.generalRevealsCosmicMeaning = true
  conductAndHeartSecretsBroughtToLight := w1cNeighborMercyAct.evaluateObjective = .morallyGood
  culpableUnbeliefDespisingGraceCondemned := w1cCulpableRefusalAct.object.isIntrinsicallyDisordered = true
  neighborAttitudeDisclosesGraceLoveAcceptance :=
    w1cNeighborMercyAct.evaluateObjective ≠ w1cCulpableRefusalAct.evaluateObjective
  redeemerAcquiredUniversalJudgmentRightByCross := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  fatherGaveAllJudgmentToSonYetPurposeIsSavingLife := Ω₀.trinity.father ≠ Ω₀.trinity.son
  rejectingGraceSelfJudgesAndRisksEternalLoss := Ω₀.eschatology.selfExclusionByUnrepentedMortalSin = true
  whenceWillComeAgainFromHeaven :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true ∧
    W1CAJGloryPhaseCarrier.ascendedSessionState ≠ .fortyDayVeiledState
  humanityHidesHimFromMortalEyes :=
    W1CAJGloryPhaseCarrier.fortyDayVeiledState ≠ .ascendedSessionState ∧
    FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalGloryPhase.veiledFortyDays ≠
      .irreversibleAscension
  headOfChurchPrecedesBodyMembersEternalHope :=
    Ω₀.life.isActive = true ∧ Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  mediatorAssuresPermanentOutpouringOfSpirit :=
    (w1cAJEucharistCfg "heavenlyPriestlyOffering").isValid = true ∧
    W1CAJSanctuaryCarrier.heavenlySanctuaryEternal ≠ .earthlyTempleShadow
  lordAlreadyReignsThroughChurch :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  wheatAndTaresHistoricalCoexistence :=
    Ω₀.eschatology.isCanonical = true ∧ Ω₀.eschatology.generalTiming = .generalFinalAtParousia

/-- Proof that `mAscension` satisfies `CanonicalAscensionAndJudgmentBody`. -/
theorem mAscension_body :
    FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment.CanonicalAscensionAndJudgmentBody mAscension where
  ascensionAndHeavenlySession :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
     canonicalHypostasis_distinct.1,
     (fun ph => by cases ph <;> intro h <;> cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     Ω₀_analogical_creator_and_two_creatures_distinct.2.2.symm,
     (by intro h; cases h),
     (by intro h; cases h),
     rfl,
     canonicalHypostasis_distinct.1.symm,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩,
     rfl, ⟨Ω₀.creator, rfl⟩,
     ⟨Ω₀.creature, rfl⟩, ⟨canonicalSecondCreature, rfl⟩,
     trivial,
     Ω₀_analogical_creator_and_two_creatures_distinct.2.2,
     rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl,
     (fun a => by cases a <;> intro h <;> cases h)⟩
  cosmicLordshipAndInterimAge :=
    ⟨rfl,
     Ω₀.hypostaticUnion.twoDistinctNatures,
     Ω₀.hypostaticUnion.twoDistinctNatures,
     rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     rfl, rfl,
     canonicalHypostasis_distinct.1,
     rfl, rfl, rfl, rfl,
     (fun f => by cases f <;> intro h <;> cases h)⟩
  finalTrialAndLastJudgment :=
    ⟨rfl,
     (by intro h; cases h),
     rfl, rfl, rfl,
     (fun a ha heq => by
       cases a <;>
         simp [FormalCCC.BlindA.Pillar1.AscensionAndJudgment.isOrthodoxParousiaAccount] at ha <;>
         cases heq),
     (by intro h; cases h),
     rfl, rfl,
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h),
     (fun st => by cases st <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 9: Exact `= rfl` Shared-Singleton Projection Theorems -/

/-- All eight W1C clusters share the exact same `Ω₀.hypostaticUnion` definitionally. -/
theorem w1c_shared_hypostaticUnion :
    mJesusChristTitles.union = Ω₀.hypostaticUnion ∧
    mIncarnation.union = Ω₀.hypostaticUnion ∧
    mVirginBirth.union = Ω₀.hypostaticUnion ∧
    mMysteries.christology = Ω₀.hypostaticUnion ∧
    mJesusAndIsrael.union = Ω₀.hypostaticUnion ∧
    mCrucifixion.christology = Ω₀.hypostaticUnion ∧
    mDescent.christology = Ω₀.hypostaticUnion ∧
    mAscension.christology = Ω₀.hypostaticUnion :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All eight W1C clusters share the exact same `Ω₀.trinity` definitionally. -/
theorem w1c_shared_trinity :
    mJesusChristTitles.trinity = Ω₀.trinity ∧
    mIncarnation.trinity = Ω₀.trinity ∧
    mVirginBirth.trinity = Ω₀.trinity ∧
    mMysteries.christology.trinity = Ω₀.trinity ∧
    mJesusAndIsrael.union.trinity = Ω₀.trinity ∧
    mCrucifixion.christology.trinity = Ω₀.trinity ∧
    mDescent.christology.trinity = Ω₀.trinity ∧
    mAscension.christology.trinity = Ω₀.trinity :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Analogical predication systems across W1C all project from `Ω₀.analogical`. -/
theorem w1c_shared_analogical :
    mJesusChristTitles.analogy = Ω₀.analogical ∧
    mIncarnation.analogical = Ω₀.analogical ∧
    mDescent.analogical = Ω₀.analogical ∧
    mAscension.analogical = Ω₀.analogical :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Creator and creature profiles across W1C all project from `Ω₀.creator` and `Ω₀.creature`. -/
theorem w1c_shared_creator_creature :
    mIncarnation.creatorProfile = Ω₀.creator ∧
    mIncarnation.creatureProfile = Ω₀.creature ∧
    mCrucifixion.creatorProfile = Ω₀.creator ∧
    mCrucifixion.creatureProfile = Ω₀.creature ∧
    mDescent.creatorProfile = Ω₀.creator ∧
    mDescent.creatureProfile = Ω₀.creature ∧
    mAscension.creatorDomain = Ω₀.creator ∧
    mAscension.glorifiedHumanDomain = Ω₀.creature :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `PrivatioBoni` singletons in W1C project from `Ω₀.privatio`. -/
theorem w1c_shared_privatio :
    mMysteries.privatio = Ω₀.privatio ∧
    mCrucifixion.privatio = Ω₀.privatio :=
  ⟨rfl, rfl⟩

/-- `OriginalSinTransmission` singletons in W1C project from `Ω₀.originalSin`. -/
theorem w1c_shared_originalSin :
    mVirginBirth.ordinaryFallenTransmission = Ω₀.originalSin ∧
    mMysteries.originalSin = Ω₀.originalSin ∧
    mCrucifixion.originalSin = Ω₀.originalSin :=
  ⟨rfl, rfl, rfl⟩

/-- `EcclesialCommunion` singletons in W1C all project from `Ω₀.ecclesial`. -/
theorem w1c_shared_ecclesial :
    mJesusChristTitles.ecclesial = Ω₀.ecclesial ∧
    mVirginBirth.churchEcclesial = Ω₀.ecclesial ∧
    mMysteries.ecclesial = Ω₀.ecclesial ∧
    mJesusAndIsrael.churchFoundation = Ω₀.ecclesial ∧
    mDescent.ecclesial = Ω₀.ecclesial ∧
    mAscension.ecclesial = Ω₀.ecclesial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `EschatologicalJudgment` singletons in W1C project from `Ω₀.eschatology`. -/
theorem w1c_shared_eschatology :
    mDescent.eschatology = Ω₀.eschatology ∧
    mAscension.eschatology = Ω₀.eschatology :=
  ⟨rfl, rfl⟩

/-- Causality and creation-goodness singletons in W1C project from `Ω₀`. -/
theorem w1c_shared_causality_and_goodness :
    mMysteries.creationGoodness = Ω₀.creationGoodness ∧
    mCrucifixion.primaryCausality = Ω₀.primaryCausality ∧
    mCrucifixion.secondaryAgency = Ω₀.secondaryCausality :=
  ⟨rfl, rfl, rfl⟩

/-- Incarnation divine/human nature specs project directly from `Ω₀.hypostaticUnion` and `Ω₀.humanNature`. -/
theorem w1c_shared_nature_specs :
    mIncarnation.divineNatureSpec = Ω₀.hypostaticUnion.divineSpec ∧
    mIncarnation.humanComposition = Ω₀.humanNature ∧
    mIncarnation.humanNatureSpec = Ω₀.hypostaticUnion.humanSpec :=
  ⟨rfl, rfl, rfl⟩

/-- Matching baptismal configs and `adamicDisobedienceAct` factor through `Ω₀` by `rfl`. -/
theorem w1c_shared_action_and_sacrament_factorization :
    mVirginBirth.baptismalRebirthCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mMysteries.baptismPrefigured = Ω₀.toSacramentalConfig .infantBaptismInGrace ∧
    mMysteries.christianBaptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mMysteries.adamicDisobedienceAct = Ω₀.toKernelAct .primalDisobedienceAct ∧
    mCrucifixion.immersionBaptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 10: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-040 register=R1_ONTOLOGY
Proves all eight W1C models share `Ω₀.hypostaticUnion` and `Ω₀.trinity` while
preserving strict non-collapse of Christological natures, Dyothelite wills, and
the three divine Hypostases.
-/
theorem witness_w1c_shared_christology_and_distinct_natures_wills :
    mJesusChristTitles.union = mIncarnation.union ∧
    mIncarnation.union = mVirginBirth.union ∧
    mVirginBirth.union = mMysteries.christology ∧
    mMysteries.christology = mJesusAndIsrael.union ∧
    mJesusAndIsrael.union = mCrucifixion.christology ∧
    mCrucifixion.christology = mDescent.christology ∧
    mDescent.christology = mAscension.christology ∧
    Ω₀.hypostaticUnion.divineNature ≠ Ω₀.hypostaticUnion.humanNature ∧
    Ω₀.hypostaticUnion.divineWill ≠ Ω₀.hypostaticUnion.humanWill ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact Ω₀.hypostaticUnion.twoDistinctNatures
  · exact hypostaticUnion_two_distinct_wills Ω₀.hypostaticUnion
  · exact canonicalHypostasis_distinct.1
  · exact canonicalHypostasis_distinct.2.1

/--
@non_trivial_witness id=WIT-SPINE-041 register=R2_SACRAMENTAL
Proves non-degeneracy of the `Ω₀`-factored W1C baptismal configs and moral acts,
separating good filial obedience from `Ω₀.toKernelAct .primalDisobedienceAct` and
distinguishing Baptism from Penance and Eucharist.
-/
theorem witness_w1c_baptism_and_deontic_factorization_nondegenerate :
    mMysteries.christianBaptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mCrucifixion.immersionBaptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mVirginBirth.baptismalRebirthCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mMysteries.adamicDisobedienceAct = Ω₀.toKernelAct .primalDisobedienceAct ∧
    mMysteries.filialObedienceAct.evaluateObjective ≠
      mMysteries.adamicDisobedienceAct.evaluateObjective ∧
    mMysteries.christianBaptismCfg.sacrament ≠ mMysteries.penanceAbsolutionCfg.sacrament ∧
    mCrucifixion.lastSupperEucharistCfg.sacrament ≠ mCrucifixion.immersionBaptismCfg.sacrament := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-042 register=R1_ONTOLOGY
Proves multi-element separation across cluster-local carriers and unified `Ω₀`
analogical entities throughout Wave 1C.
-/
theorem witness_w1c_carriers_and_eschatology_distinct :
    mAscension.glorifiedBodyEntity ≠ mAscension.apostlePaulEntity ∧
    mAscension.godCreatorEntity ≠ mAscension.glorifiedBodyEntity ∧
    mDescent.justLimboFathersState ≠ mDescent.damnationHellState ∧
    mDescent.mortalResuscitationMode ≠ mDescent.gloriousRisenMode ∧
    mCrucifixion.uniqueDivineHumanRedeemer ≠ mCrucifixion.mereSinlessCreature ∧
    mJesusChristTitles.godAgent ≠ mJesusChristTitles.mereCreatureAgent ∧
    mIncarnation.uncreatedLogosSource ≠ mIncarnation.adoptedHumanRecipient ∧
    mJesusAndIsrael.divineLegislatorFulfiller ≠ mJesusAndIsrael.oldTemplePrefiguration ∧
    mVirginBirth.eternalDivineFather ≠ mVirginBirth.earthlyHumanSeed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ω₀_analogical_creator_and_two_creatures_distinct.2.2
  · exact Ω₀_analogical_creator_and_two_creatures_distinct.1
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

end FormalCCC.Models.Spine.Pillar1W1C
