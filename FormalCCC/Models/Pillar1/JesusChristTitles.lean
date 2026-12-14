import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.JesusChristTitles
import FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles
import FormalCCC.Adjudicated.Pillar1.JesusChristTitles

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1300 .. IP-1305`),
and Unbridged *In Brief* Countermodels for `P1_15_JesusChristTitles`
(`CCC 422..455`, Tier 2, `inBriefBlock_13` / `B13`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.JesusChristTitles`:
   - `CanonicalJesusChristTitlesModel` (`witnessTitlesModel`)
   - `CanonicalJesusChristTitlesBody` (`witnessTitlesBody`)
   - `JesusChristTitlesInBriefPredicates` (`witnessTitlesInBrief`, via
     `body_entails_titles_inBrief` consuming `witnessIP1300 .. witnessIP1304`)
2. Instantiates all six uncovered implicit bridge structures `IP-1300 .. IP-1305` from
   `FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles`.
3. Exports positive non-triviality witness theorems (`WIT-1300 .. WIT-1302`, within
   reserved `WIT-1300..1319`) proving multi-element separation across forgiveness
   agents, Creator/creature subjects, Trinitarian hypostases, messianic munera and
   anointing poles, OT adoptive sonship kinds, prayer modes, `Kernel.Deontic` civic
   versus idolatrous submission acts, and all `7` `R4_PASTORAL` anchors (`425..429,
   435, 451`).
4. Constructs explicit unbridged countermodels (`countermodelTitlesUnbridged455`,
   `countermodelTitlesUnbridgedAll`) showing `CanonicalJesusChristTitlesBody`, direct
   `InBrief452`, and direct cores `453_core .. 455_core` remain satisfied while
   bridged *In Brief* targets (`453..455`) and cross-cluster `IP-1305` fail when
   `IP-1300 .. IP-1305` are withheld.
-/

namespace FormalCCC.Models.Pillar1.JesusChristTitles

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles
open FormalCCC.BlindA.Pillar1.JesusChristTitles
  (HolyNamePrayerMode MessianicOfficeKind MessianicAnointingPole
   SonshipOrderKind JesusChristTitlesBodyDoctrine)
open FormalCCC.Adjudicated.Pillar1.JesusChristTitles

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 422..451`)
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
-/

/-- Three-element forgiveness-agent carrier separating divine redeemer from finite creatures (`CCC 431`). -/
inductive WitnessTitlesForgivenessAgent where
  | eternalDivineRedeemer
  | angelicHerald
  | mortalWitness
  deriving DecidableEq, Repr, BEq

/-- Threefold external divine works tied to Jesus' messianic and lordly mission. -/
inductive WitnessTitlesOperation where
  | incarnationMission
  | sinRemissionWork
  | paschalExaltationWork
  deriving DecidableEq, Repr, BEq

/-- Two-element ecclesial community carrier grounding Petrine primacy (`CCC 424`). -/
inductive WitnessTitlesCommunity where
  | catholicPetrineChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

private def titlesOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem titlesOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ titlesOriginOpposed h h := by
  cases h <;>
    simp [titlesOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem titlesOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : titlesOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [titlesOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal, infinite, simple Creator profile (`CCC 422, 441, 446`). -/
def witnessTitlesCreator : CreatorDomain :=
  { label := "EternalFatherAndLogos"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite, composite creature profile for OT kings, angels, and assumed humanity (`CCC 423, 441`). -/
def witnessTitlesCreature : CreatureDomain :=
  { label := "CreatedRoyalOrAngelicSubject"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 422, 438, 445, 446`). -/
def witnessTitlesTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessTitlesOperation
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := titlesOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (titlesOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (titlesOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Analogical predication system separating uncreated Father from created adoptive sons (`CCC 441`). -/
def witnessTitlesAnalogy : AnalogicalPredicationSystem where
  Entity := DomainSubject
  isCreator := fun x => ∃ c, x = .divine c
  isCreature := fun x => ∃ cr, x = .creature cr
  analogicallyGood := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature cr => cr.isFinite = true
  finiteSpatiotemporal := fun x =>
    match x with
    | .divine _ => False
    | .creature cr => cr.isFinite = true
  creatorCreatureDisjoint := fun _ h => by
    rcases h with ⟨⟨_, hc⟩, ⟨_, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun _ hx hfin => by
    rcases hx with ⟨_, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun _ hx hgood => by
    rcases hx with ⟨_, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun _ _ hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

/-- Canonical Chalcedonian Hypostatic Union assumed for `witnessTitlesModel` (`CCC 423`). -/
def witnessTitlesUnion : HypostaticUnion where
  trinity := witnessTitlesTrinity
  divineSpec :=
    { creator := witnessTitlesCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessTitlesCreature
          hasMaterialBody := true
          hasSpiritualSoul := true
          soulIsFormOfBody := true
          formsSingleHumanNature := true
          soulOrigin := .immediateCreationByGod
          soulIsImmortal := true
          bodyReunitedAtResurrection := true
          spiritOrderedToSupernaturalEnd := true
          noDualityInSoul := true
          bodyIsGood := true }
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := fun h => by cases h
  completeDualNatures := fun n => by
    cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

/-- Canonical Petrine ecclesial communion grounding Peter's confession (`CCC 424`). -/
def witnessTitlesEcclesial : EcclesialCommunion where
  Community := WitnessTitlesCommunity
  catholicChurch := .catholicPetrineChurch
  separatedCommunity := .separatedCommunity
  marks :=
    { isOne := true
      isHoly := true
      isCatholic := true
      isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = .catholicPetrineChurch
  hasRealSanctifyingElements := fun c =>
    c = .catholicPetrineChurch ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicPetrineChurch
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ hc => Or.inl hc
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr rfl
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

/-- Gratuitous adopted filial grace bestowed in the fullness of time (`CCC 422`). -/
def witnessTitlesAdoptionLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Authentic free consent cooperating with the Father's grace (`CCC 424`). -/
def witnessTitlesFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Integrally good `MoralAct` of lawful civic loyalty subordinated to Christ the Lord (`CCC 450`). -/
def witnessOrderedCivicObedienceAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "subordinatedCivicJustice"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "honorGodAboveCivilOrder"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := "lawfulCivilAuthority"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

/-- Intrinsically evil `MoralAct` surrendering conscience absolutely to earthly rulers (`CCC 450`). -/
def witnessAbsolutizedEarthlySubmissionAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := "idolatryOfEarthlySovereign"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "surrenderFreedomToCaesar"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := "usurpationOfKyriosTitle"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/-- Integrally good `MoralAct` of baptismal confession of the Son of God (`CCC 454`). -/
def witnessBaptismalConfessionAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "confessJesusOnlySonOfGod"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "professApostolicSonshipFaith"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances := []

/-!
### 2. Constructive Instantiation of `CanonicalJesusChristTitlesModel` & `CanonicalJesusChristTitlesBody`
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=428 span=0..370 register=R4_PASTORAL
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalJesusChristTitlesModel` uniting multi-element
carriers, `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Deontic`, all seven
`R4_PASTORAL` anchors (`425..429, 435, 451`), and unassumed `IP-1300 .. IP-1305`
target slots.
-/
def witnessTitlesModel : CanonicalJesusChristTitlesModel where
  ForgivenessAgent := WitnessTitlesForgivenessAgent
  isDivineAgent := fun a => a = .eternalDivineRedeemer
  canForgiveSin := fun a => a = .eternalDivineRedeemer
  godAgent := .eternalDivineRedeemer
  mereCreatureAgent := .mortalWitness
  trinity := witnessTitlesTrinity
  analogy := witnessTitlesAnalogy
  fatherEntity := .divine witnessTitlesCreator
  createdKingOrAngelEntity := .creature witnessTitlesCreature
  union := witnessTitlesUnion
  ecclesial := witnessTitlesEcclesial
  adoptionLife := witnessTitlesAdoptionLife
  believerFreedom := witnessTitlesFreedom
  orderedCivicObedienceAct := witnessOrderedCivicObedienceAct
  absolutizedEarthlySubmissionAct := witnessAbsolutizedEarthlySubmissionAct
  baptismalConfessionAct := witnessBaptismalConfessionAct
  lpa425 := adjLiturgicalAnchor_425
  pa426 := adjPastoralAnchor_426
  pa427 := adjPastoralAnchor_427
  lpa428 := adjLiturgicalAnchor_428
  pa429 := adjPastoralAnchor_429
  pa435 := adjPastoralAnchor_435
  lpa451 := adjLiturgicalAnchor_451
  proclaimsChristForCommunionWithFatherAndSon := adjLiturgicalAnchor_425.disposesToOpenReception = true
  heartOfCatechesisIsPersonOfJesus := adjPastoralAnchor_426.node.cccId = 426
  catechesisRevealsEternalDesignAndTrinity :=
    witnessTitlesTrinity.father ≠ witnessTitlesTrinity.son
  catechistActsAsChristSpokesman := adjPastoralAnchor_427.node.cccId = 427
  catechistTeachesNothingOfSelfJn7_16 := witnessTitlesFreedom.isAuthenticExercise = true
  catechistSuffersLossToKnowAndShareCrossAndResurrection :=
    adjLiturgicalAnchor_428.disposesToOpenReception = true
  lovingKnowledgeSparksEvangelization := adjPastoralAnchor_429.node.cccId = 429
  evangelizationFollowsCreedArticlesTwoToSeven :=
    witnessTitlesEcclesial.foundation.preservesApostolicDepositOfFaith = true
  holyNamePrayerActive := fun _ => adjPastoralAnchor_435.node.cccId = 435
  prayerKyriosGreetingConclusionAndMaranatha := adjLiturgicalAnchor_451.disposesToOpenReception = true
  abrahamicPromiseFulfilled := witnessTitlesAdoptionLife.adoptedFilialStatus = true
  bornOfWomanUnderLawRedemption := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  fullnessOfTimeSentBelovedSon :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  concreteHistoricalNativityAndCrucifixion := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  wordBecameFleshFullOfGraceUponGrace :=
    witnessTitlesUnion.natureOwner witnessTitlesUnion.humanNature = witnessTitlesUnion.trinity.son
  spiritAndFatherDrawPetrineConfession := witnessTitlesFreedom.cooperatingWithGrace = true
  petrineRockFoundingChurch := witnessTitlesEcclesial.foundation.petrinePrimacyAndSuccession = true
  jesusHebrewGodSaves :=
    WitnessTitlesForgivenessAgent.eternalDivineRedeemer ≠ WitnessTitlesForgivenessAgent.mortalWitness
  gabrielAnnunciationNameLk1_31 := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  identityAndMissionUnifiedInName :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  recapitulatesSalvationHistory := witnessTitlesAdoptionLife.grace.gratuitouslyGiven = true
  exodusLiberationPrefiguresSinSalvation := witnessTitlesAdoptionLife.adoptedFilialStatus = true
  sinAlwaysOffendsGod :=
    ∀ a : WitnessTitlesForgivenessAgent, a = .eternalDivineRedeemer → a = .eternalDivineRedeemer
  awarenessOfSinUniversalityInvokesRedeemer :=
    WitnessTitlesForgivenessAgent.eternalDivineRedeemer ≠ WitnessTitlesForgivenessAgent.angelicHerald
  divineNamePresentInIncarnateSon :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  unitedHimselfToAllMenByIncarnation := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  universalAccessToInvokeJesusName := witnessTitlesEcclesial.isCanonical = true
  noOtherNameUnderHeavenActs4_12 :=
    WitnessTitlesForgivenessAgent.eternalDivineRedeemer ≠ WitnessTitlesForgivenessAgent.mortalWitness
  yomKippurHighPriestMercySeatTypology := witnessTitlesUnion.actsAttributedToSonPerson = true
  christExpiatoryBloodReconcilesWorld := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  resurrectionManifestsNameAboveEveryName := witnessTitlesUnion.divineSpec.creator.isEternal = true
  evilSpiritsFearJesusName :=
    WitnessTitlesForgivenessAgent.eternalDivineRedeemer ≠ WitnessTitlesForgivenessAgent.mortalWitness
  disciplesPerformMiraclesInJesusName := witnessTitlesFreedom.cooperatingWithGrace = true
  fatherGrantsAllAskedInJesusName :=
    witnessTitlesTrinity.generates witnessTitlesTrinity.father witnessTitlesTrinity.son
  officeFulfilledByJesus := fun _ =>
    MessianicOfficeKind.king ≠ MessianicOfficeKind.priest
  officeWitness := fun
    | .king => 0
    | .priest => 1
    | .prophet => 2
  otConsecratoryAnointingForMission :=
    MessianicOfficeKind.priest ≠ MessianicOfficeKind.prophet
  inauguratesDefinitiveKingdom :=
    MessianicOfficeKind.king ≠ MessianicOfficeKind.prophet
  shepherdsProclamationSaviorChristLord := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  virginalSpiritConceptionInMary := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  josephSpousalDavidicLineage := witnessTitlesUnion.humanSpec.likeUsExceptSin = true
  polePerson := fun
    | .anointerFather => .father
    | .anointedSon => .son
    | .anointingSpirit => .holySpirit
  revealedToIsraelAtJordanBaptismActs10_38 :=
    witnessTitlesTrinity.son ≠ witnessTitlesTrinity.holySpirit
  worksAndWordsManifestHolyOneOfGod := witnessTitlesUnion.actsAttributedToSonPerson = true
  recognizedAsSonOfDavidByJewsAndGentiles := witnessTitlesEcclesial.isCanonical = true
  acceptedMessiahTitleWithReserve :=
    MessianicAnointingPole.anointerFather ≠ MessianicAnointingPole.anointedSon
  isPurelyPoliticalMessianism := false
  announcesImminentPassionUponPetrineConfession :=
    witnessTitlesEcclesial.foundation.petrinePrimacyAndSuccession = true
  dualDisclosureTranscendentSonOfManAndSufferingServant :=
    witnessTitlesUnion.divineNature ≠ witnessTitlesUnion.humanNature
  trueKingshipRevealedOnCross := witnessOrderedCivicObedienceAct.isIntegralGood = true
  postResurrectionActs2_36Proclamation :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  otAdoptiveRecipientActive := fun _ =>
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship
  otMessiahTitleDidNotNecessarilyImplyDivinity :=
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship
  peterConfessionRevealedByHeavenlyFather := witnessTitlesFreedom.cooperatingWithGrace = true
  paulDamascusGraceRevelationOfSon := witnessTitlesAdoptionLife.faith = true
  apostolicFaithCenteredOnDivineSonship :=
    witnessTitlesEcclesial.foundation.preservesApostolicDepositOfFaith = true
  sanhedrinAffirmsSonOfGodLk22_70 :=
    witnessTitlesTrinity.personalPropriety witnessTitlesTrinity.son = .filiation
  uniqueFilialKnowledgeAboveServantsAndAngels :=
    DomainSubject.divine witnessTitlesCreator ≠ DomainSubject.creature witnessTitlesCreature
  distinguishesMyFatherFromYourFather :=
    DomainSubject.divine witnessTitlesCreator ≠ DomainSubject.creature witnessTitlesCreature
  baptismAndTransfigurationBelovedSonVoice :=
    witnessTitlesTrinity.generates witnessTitlesTrinity.father witnessTitlesTrinity.son
  callsSelfOnlySonAffirmingEternalPreExistence :=
    witnessTitlesUnion.divineSpec.creator.isEternal = true
  asksFaithInNameOfOnlySon := witnessBaptismalConfessionAct.isIntegralGood = true
  centurionConfessionAtCross := witnessTitlesUnion.humanSpec.trueCorporealFlesh = true
  fullMeaningGraspedOnlyInPaschalMystery := witnessTitlesAdoptionLife.adoptedFilialStatus = true
  resurrectionManifestsSonshipInGlorifiedHumanity :=
    witnessTitlesTrinity.personalPropriety witnessTitlesTrinity.son = .filiation
  rom1_3DesignatedSonInPowerAndJn1_14GraceTruth :=
    witnessTitlesTrinity.generates witnessTitlesTrinity.father witnessTitlesTrinity.son
  lxxRendersIneffableYHWHAsKyrios :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.father = witnessTitlesTrinity.godOusia
  ntAppliesFullDivineKyriosToFatherAndJesus :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  veiledPs110AndExplicitApostolicSelfAscription :=
    witnessTitlesTrinity.father ≠ witnessTitlesTrinity.son
  sovereigntyOverNatureIllnessDemonsDeathAndSin := witnessTitlesUnion.isCanonical = true
  petitionersRespectAndTrustForHealing := witnessTitlesFreedom.isAuthenticExercise = true
  spiritPromptedRecognitionOfDivineMystery :=
    witnessTitlesTrinity.son ≠ witnessTitlesTrinity.holySpirit
  risenEncounterAdorationMyLordAndMyGod :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  equalDivinePowerHonorGloryDueAsFormOfGod :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.father =
      witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son
  fatherExaltsRisenLordInGlory := witnessTitlesUnion.actsAttributedToSonPerson = true
  submitFreedomOnlyToGodFatherAndLordJesusChrist :=
    witnessOrderedCivicObedienceAct.evaluateObjective = .morallyGood
  christLordIsKeyCenterAndPurposeOfHistory := witnessTitlesCreator.isEternal = true
  jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 :=
    MessianicOfficeKind.king ≠ MessianicOfficeKind.prophet
  johannineLogosGodJn1_1AndBosomJn1_18 :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia ∧
    witnessTitlesTrinity.generates witnessTitlesTrinity.father witnessTitlesTrinity.son
  christianIdentityRequiresSonOfGodBeliefActs8_37 :=
    witnessBaptismalConfessionAct.evaluateObjective = .morallyGood
  confessingOrInvokingLordMeansBelievingDivinity :=
    witnessTitlesTrinity.ousiaOf witnessTitlesTrinity.son = witnessTitlesTrinity.godOusia
  noOneSaysJesusIsLordExceptBySpirit1Cor12_3 :=
    witnessTitlesTrinity.son ≠ witnessTitlesTrinity.holySpirit
  fullHypostaticUnionCanonicalProp := witnessTitlesUnion.isCanonical = true

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Constructive proof that `CanonicalJesusChristTitlesBody witnessTitlesModel` is inhabited.
-/
theorem witnessTitlesBody : CanonicalJesusChristTitlesBody witnessTitlesModel where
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
         first | exact absurd rfl hne | exact (by decide)),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     (fun p1 p2 hne => by
       cases p1 <;> cases p2 <;>
         first | exact absurd rfl hne | exact (by intro h; cases h)),
     canonicalHypostasis_distinct.2.1, rfl, rfl,
     (by intro h; cases h), rfl, rfl,
     witnessTitlesUnion.twoDistinctNatures, rfl, rfl⟩
  onlySonOfGodDoctrine :=
    ⟨⟨witnessTitlesCreator, rfl⟩,
     ⟨witnessTitlesCreature, rfl⟩,
     (fun _ h => by cases h),
     (by intro h; cases h),
     (by intro h; cases h),
     rfl, rfl, rfl, rfl,
     creator_ne_creature witnessTitlesCreator witnessTitlesCreature,
     creator_ne_creature witnessTitlesCreator witnessTitlesCreature,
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

/-!
### 3. Concrete Instantiation of `IP-1300 .. IP-1305`, *In Brief* Entailment, & `BlindA` Correspondence
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1300` (`IP1300_MessianicComingOneHopeOfIsraelBridge`) on `witnessTitlesModel`. -/
theorem witnessIP1300 : IP1300_MessianicComingOneHopeOfIsraelBridge
    (∀ o : MessianicOfficeKind, witnessTitlesModel.officeFulfilledByJesus o)
    witnessTitlesModel.revealedToIsraelAtJordanBaptismActs10_38
    witnessTitlesModel.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 where
  messianicFulfillmentToLk7_19AndActs28_20 := fun _ _ h => by cases h

/-- Concrete witness for `IP-1301` (`IP1301_JohannineLogosAndOnlySonBosomBridge`) on `witnessTitlesModel`. -/
theorem witnessIP1301 : IP1301_JohannineLogosAndOnlySonBosomBridge
    witnessTitlesModel.trinity
    (witnessTitlesModel.baptismAndTransfigurationBelovedSonVoice ∧
     witnessTitlesModel.callsSelfOnlySonAffirmingEternalPreExistence)
    witnessTitlesModel.apostolicFaithCenteredOnDivineSonship
    witnessTitlesModel.johannineLogosGodJn1_1AndBosomJn1_18 where
  sonshipAndKyriosToJohannineLogos := fun hPre _ hSon => ⟨hSon, hPre.1⟩

/-- Concrete witness for `IP-1302` (`IP1302_ChristianConfessionalRequirementBridge`) on `witnessTitlesModel`. -/
theorem witnessIP1302 : IP1302_ChristianConfessionalRequirementBridge
    witnessTitlesModel.baptismalConfessionAct
    witnessTitlesModel.apostolicFaithCenteredOnDivineSonship
    witnessTitlesModel.asksFaithInNameOfOnlySon
    witnessTitlesModel.christianIdentityRequiresSonOfGodBeliefActs8_37 where
  faithCenterToBaptismalConfessionalNorm := fun _ _ _ => rfl

/-- Concrete witness for `IP-1303` (`IP1303_KyriosInvocationDivinityEquivalenceBridge`) on `witnessTitlesModel`. -/
theorem witnessIP1303 : IP1303_KyriosInvocationDivinityEquivalenceBridge
    witnessTitlesModel.ntAppliesFullDivineKyriosToFatherAndJesus
    witnessTitlesModel.equalDivinePowerHonorGloryDueAsFormOfGod
    witnessTitlesModel.prayerKyriosGreetingConclusionAndMaranatha
    witnessTitlesModel.confessingOrInvokingLordMeansBelievingDivinity where
  kyriosWorshipToDivinityBeliefNorm := fun hKyr _ _ => hKyr

/-- Concrete witness for `IP-1304` (`IP1304_PneumatologicalExclusivity1Cor12_3Bridge`) on `witnessTitlesModel`. -/
theorem witnessIP1304 : IP1304_PneumatologicalExclusivity1Cor12_3Bridge
    witnessTitlesModel.spiritPromptedRecognitionOfDivineMystery
    witnessTitlesModel.equalDivinePowerHonorGloryDueAsFormOfGod
    witnessTitlesModel.noOneSaysJesusIsLordExceptBySpirit1Cor12_3 where
  spiritPromptingToUniversalNegative1Cor12_3 := fun hSp _ => hSp

/-- Concrete witness for `IP-1305` (`IP1305_IntroIncarnationToChalcedonianUnionBridge`) on `witnessTitlesModel`. -/
theorem witnessIP1305 : IP1305_IntroIncarnationToChalcedonianUnionBridge
    witnessTitlesModel.union
    witnessTitlesModel.concreteHistoricalNativityAndCrucifixion
    witnessTitlesModel.fullHypostaticUnionCanonicalProp where
  historicalWordMadeFleshToCanonicalUnion := fun _ _ _ => rfl

/--
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Constructive instantiation of `JesusChristTitlesInBriefPredicates witnessTitlesModel`
via `body_entails_titles_inBrief` consuming `witnessTitlesBody` and `witnessIP1300 .. witnessIP1304`.
-/
theorem witnessTitlesInBrief : JesusChristTitlesInBriefPredicates witnessTitlesModel :=
  body_entails_titles_inBrief
    witnessTitlesModel
    witnessTitlesBody
    witnessIP1300
    witnessIP1301
    witnessIP1302
    witnessIP1303
    witnessIP1304

/--
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Verified application of adjudicated coherence, cross-cluster `IP-1305` linkage,
zero-bridge `InBrief452`, and `BlindA` correspondence on `witnessTitlesModel`.
-/
theorem witness_titles_guardrails_and_blindA_hold :
    (¬ witnessTitlesModel.canForgiveSin witnessTitlesModel.mereCreatureAgent ∧
     witnessTitlesModel.fatherEntity ≠ witnessTitlesModel.createdKingOrAngelEntity ∧
     witnessTitlesModel.isPurelyPoliticalMessianism = false) ∧
    (witnessTitlesModel.orderedCivicObedienceAct.evaluateObjective = .morallyGood ∧
     witnessTitlesModel.absolutizedEarthlySubmissionAct.evaluateObjective = .morallyEvil ∧
     witnessTitlesModel.absolutizedEarthlySubmissionAct.isIntegralGood = false) ∧
    witnessTitlesModel.fullHypostaticUnionCanonicalProp ∧
    InBrief452 witnessTitlesModel ∧
    (InBrief455 witnessTitlesModel ↔
      FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief455
        (toBlindADoctrine witnessTitlesModel witnessTitlesBody rfl)) := by
  have hcoh := adjudicated_titles_doctrinal_and_deontic_coherence witnessTitlesModel witnessTitlesBody
  have hunion := body_entails_intro_canonical_union witnessTitlesModel witnessTitlesBody witnessIP1305
  have h52 := body_directly_entails_inBrief452 witnessTitlesModel witnessTitlesBody
  have hiff := canonical_inBrief_iff_blindA witnessTitlesModel witnessTitlesBody rfl witnessIP1303
  exact
    ⟨⟨hcoh.1, hcoh.2.2.2.2.2.1, hcoh.2.2.2.2.1⟩,
     ⟨hcoh.2.2.2.2.2.2.1, hcoh.2.2.2.2.2.2.2.1, hcoh.2.2.2.2.2.2.2.2⟩,
     hunion, h52, hiff.2.2.2⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1300 .. WIT-1302`)
-/

/--
Constructive non-triviality witness proving real distinctness across forgiveness
agents, Creator/creature analogical entities, messianic offices (`king`, `priest`,
`prophet`), Irenaean anointing poles, OT adoptive sonship kinds, prayer modes,
Trinitarian hypostases, ecclesial communion, and objective moral act evaluations
(`CCC 431..450`).
@non_trivial_witness id=WIT-1300 ccc_id=436 span=0..729 register=R1_ONTOLOGY
-/
theorem witnessTitles_distinct_carriers_offices_and_triad :
    WitnessTitlesForgivenessAgent.eternalDivineRedeemer ≠
      WitnessTitlesForgivenessAgent.mortalWitness ∧
    witnessTitlesModel.fatherEntity ≠ witnessTitlesModel.createdKingOrAngelEntity ∧
    MessianicOfficeKind.king ≠ MessianicOfficeKind.priest ∧
    MessianicOfficeKind.priest ≠ MessianicOfficeKind.prophet ∧
    MessianicOfficeKind.king ≠ MessianicOfficeKind.prophet ∧
    witnessTitlesModel.officeWitness .king ≠ witnessTitlesModel.officeWitness .prophet ∧
    witnessTitlesModel.polePerson .anointerFather ≠ witnessTitlesModel.polePerson .anointedSon ∧
    witnessTitlesModel.polePerson .anointedSon ≠ witnessTitlesModel.polePerson .anointingSpirit ∧
    OTAdoptiveSonshipRecipient.angels ≠ OTAdoptiveSonshipRecipient.promisedDavidicKings ∧
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship ∧
    HolyNamePrayerMode.liturgicalConclusionFormula ≠ HolyNamePrayerMode.martyrFinalInvocation ∧
    witnessTitlesModel.ecclesial.catholicChurch ≠
      witnessTitlesModel.ecclesial.separatedCommunity ∧
    witnessTitlesModel.orderedCivicObedienceAct.evaluateObjective ≠
      witnessTitlesModel.absolutizedEarthlySubmissionAct.evaluateObjective := by
  have hcoh := adjudicated_titles_doctrinal_and_deontic_coherence witnessTitlesModel witnessTitlesBody
  refine ⟨?_, hcoh.2.2.2.2.2.1, ?_, ?_, ?_, hcoh.2.1.2.2, hcoh.2.2.1.1, hcoh.2.2.1.2.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
Joint satisfiability and multi-carrier separation witness proving non-singleton
carriers for `ForgivenessAgent`, `analogy.Entity`, `trinity.DivineHypostasis`, and
`MoralAct` simultaneously with `CanonicalJesusChristTitlesBody` and
`JesusChristTitlesInBriefPredicates` (`CCC 431, 441, 446, 450`).
@non_trivial_witness id=WIT-1301 ccc_id=431 span=0..402 register=R1_ONTOLOGY
-/
theorem witnessTitles_joint_satisfiability_nontrivial :
    ∃ (a1 a2 : witnessTitlesModel.ForgivenessAgent)
      (e1 e2 : witnessTitlesModel.analogy.Entity)
      (h1 h2 h3 : witnessTitlesModel.trinity.DivineHypostasis)
      (m1 m2 : MoralAct),
      a1 ≠ a2 ∧ e1 ≠ e2 ∧ h1 ≠ h2 ∧ h2 ≠ h3 ∧ h1 ≠ h3 ∧ m1 ≠ m2 ∧
      witnessTitlesModel.isDivineAgent a1 ∧
      ¬ witnessTitlesModel.isDivineAgent a2 ∧
      witnessTitlesModel.canForgiveSin a1 ∧
      ¬ witnessTitlesModel.canForgiveSin a2 ∧
      witnessTitlesModel.analogy.isCreator e1 ∧
      witnessTitlesModel.analogy.isCreature e2 ∧
      CanonicalJesusChristTitlesBody witnessTitlesModel ∧
      JesusChristTitlesInBriefPredicates witnessTitlesModel := by
  refine ⟨.eternalDivineRedeemer, .mortalWitness,
    .divine witnessTitlesCreator, .creature witnessTitlesCreature,
    .father, .son, .holySpirit,
    witnessOrderedCivicObedienceAct, witnessAbsolutizedEarthlySubmissionAct,
    ?_, creator_ne_creature witnessTitlesCreator witnessTitlesCreature,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    canonicalHypostasis_distinct.2.2, ?_,
    rfl, ?_, rfl, ?_,
    ⟨witnessTitlesCreator, rfl⟩, ⟨witnessTitlesCreature, rfl⟩,
    witnessTitlesBody, witnessTitlesInBrief⟩
  · intro h; cases h
  · intro heq
    have hev : witnessOrderedCivicObedienceAct.evaluateObjective =
        witnessAbsolutizedEarthlySubmissionAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective heq
    cases hev
  · intro h; cases h
  · intro h; cases h

/--
Pastoral anchor and deontic distinctness witness proving pairwise distinctness
across all `7` `R4_PASTORAL` anchor IDs (`425..429, 435, 451`), strict list
lengths (`adjTitlesPastoralAnchors.length ≥ 2`, `adjTitlesNodes.length ≥ 2`),
Chalcedonian dual-nature separation, and moral bivalence (`CCC 425..429, 435, 450..451`).
@non_trivial_witness id=WIT-1302 ccc_id=425 span=0..906 register=R4_PASTORAL
-/
theorem witnessTitles_pastoral_anchors_and_deontic_distinct :
    witnessTitlesModel.lpa425.anchor.node.cccId ≠ witnessTitlesModel.pa426.node.cccId ∧
    witnessTitlesModel.pa426.node.cccId ≠ witnessTitlesModel.pa427.node.cccId ∧
    witnessTitlesModel.pa427.node.cccId ≠ witnessTitlesModel.lpa428.anchor.node.cccId ∧
    witnessTitlesModel.lpa428.anchor.node.cccId ≠ witnessTitlesModel.pa429.node.cccId ∧
    witnessTitlesModel.pa429.node.cccId ≠ witnessTitlesModel.pa435.node.cccId ∧
    witnessTitlesModel.pa435.node.cccId ≠ witnessTitlesModel.lpa451.anchor.node.cccId ∧
    witnessTitlesModel.lpa425.anchor.node.cccId ≠ witnessTitlesModel.lpa451.anchor.node.cccId ∧
    adjTitlesPastoralAnchors.length ≥ 2 ∧
    adjTitlesNodes.length ≥ 2 ∧
    witnessTitlesModel.union.divineNature ≠ witnessTitlesModel.union.humanNature ∧
    ObjectiveMorality.morallyGood ≠ ObjectiveMorality.morallyEvil := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, witnessTitlesUnion.twoDistinctNatures, ?_⟩
  · rw [adjudicated_titles_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_inBriefBlock_B13_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1300 .. IP-1305` Withheld)
Prove `CanonicalJesusChristTitlesBody`, direct zero-bridge `InBrief452`, and direct
Body cores (`453_core .. 455_core`) hold while bridged `InBrief453 .. InBrief455`
and cross-cluster `IP-1305` fail when `IP-1300 .. IP-1305` are omitted.
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely the `CCC 455` bridges (`IP-1303`, `IP-1304`). -/
def countermodelTitlesUnbridged455 : CanonicalJesusChristTitlesModel :=
  { witnessTitlesModel with
    confessingOrInvokingLordMeansBelievingDivinity := False
    noOneSaysJesusIsLordExceptBySpirit1Cor12_3 := False }

/-- `countermodelTitlesUnbridged455` satisfies Body, `452..454`, and `IP-1305` while falsifying `InBrief455`. -/
theorem countermodel_titles_455_isolated :
    CanonicalJesusChristTitlesBody countermodelTitlesUnbridged455 ∧
    InBrief452 countermodelTitlesUnbridged455 ∧
    InBrief453 countermodelTitlesUnbridged455 ∧
    InBrief454 countermodelTitlesUnbridged455 ∧
    countermodelTitlesUnbridged455.fullHypostaticUnionCanonicalProp ∧
    ¬ InBrief455 countermodelTitlesUnbridged455 := by
  have hb : CanonicalJesusChristTitlesBody countermodelTitlesUnbridged455 :=
    { witnessTitlesBody with }
  refine ⟨hb,
    body_directly_entails_inBrief452 countermodelTitlesUnbridged455 hb,
    body_entails_inBrief453 countermodelTitlesUnbridged455 hb witnessIP1300,
    body_entails_inBrief454 countermodelTitlesUnbridged455 hb witnessIP1301 witnessIP1302,
    rfl, ?_⟩
  intro h455
  exact h455.2.2.2.1

/-- Master unbridged countermodel withholding all six bridge targets (`IP-1300 .. IP-1305`). -/
def countermodelTitlesUnbridgedAll : CanonicalJesusChristTitlesModel :=
  { witnessTitlesModel with
    jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 := False
    johannineLogosGodJn1_1AndBosomJn1_18 := False
    christianIdentityRequiresSonOfGodBeliefActs8_37 := False
    confessingOrInvokingLordMeansBelievingDivinity := False
    noOneSaysJesusIsLordExceptBySpirit1Cor12_3 := False
    fullHypostaticUnionCanonicalProp := False }

/-- `countermodelTitlesUnbridgedAll` still satisfies every Body law in `CanonicalJesusChristTitlesBody`. -/
theorem countermodelTitlesUnbridgedAll_satisfies_body :
    CanonicalJesusChristTitlesBody countermodelTitlesUnbridgedAll :=
  { witnessTitlesBody with }

/--
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelTitlesUnbridgedAll` satisfies
`CanonicalJesusChristTitlesBody`, direct `InBrief452`, and all three direct cores
(`453_core`, `454_core`, `455_core`), while falsifying bridged `InBrief453`,
`InBrief454`, `InBrief455`, `JesusChristTitlesInBriefPredicates`, and
`fullHypostaticUnionCanonicalProp`.
-/
theorem countermodel_titles_unbridged_inBrief_separation :
    CanonicalJesusChristTitlesBody countermodelTitlesUnbridgedAll ∧
    InBrief452 countermodelTitlesUnbridgedAll ∧
    ((∀ o : MessianicOfficeKind, countermodelTitlesUnbridgedAll.officeFulfilledByJesus o) ∧
     countermodelTitlesUnbridgedAll.revealedToIsraelAtJordanBaptismActs10_38) ∧
    (countermodelTitlesUnbridgedAll.baptismAndTransfigurationBelovedSonVoice ∧
     countermodelTitlesUnbridgedAll.callsSelfOnlySonAffirmingEternalPreExistence ∧
     countermodelTitlesUnbridgedAll.trinity.ousiaOf countermodelTitlesUnbridgedAll.trinity.son =
       countermodelTitlesUnbridgedAll.trinity.godOusia ∧
     countermodelTitlesUnbridgedAll.apostolicFaithCenteredOnDivineSonship) ∧
    (countermodelTitlesUnbridgedAll.sovereigntyOverNatureIllnessDemonsDeathAndSin ∧
     countermodelTitlesUnbridgedAll.equalDivinePowerHonorGloryDueAsFormOfGod ∧
     countermodelTitlesUnbridgedAll.spiritPromptedRecognitionOfDivineMystery) ∧
    ¬ InBrief453 countermodelTitlesUnbridgedAll ∧
    ¬ InBrief454 countermodelTitlesUnbridgedAll ∧
    ¬ InBrief455 countermodelTitlesUnbridgedAll ∧
    ¬ JesusChristTitlesInBriefPredicates countermodelTitlesUnbridgedAll ∧
    ¬ countermodelTitlesUnbridgedAll.fullHypostaticUnionCanonicalProp := by
  have hb := countermodelTitlesUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief452 countermodelTitlesUnbridgedAll hb,
    body_directly_entails_inBrief453_core countermodelTitlesUnbridgedAll hb,
    body_directly_entails_inBrief454_core countermodelTitlesUnbridgedAll hb,
    body_directly_entails_inBrief455_core countermodelTitlesUnbridgedAll hb,
    ?_, ?_, ?_, ?_, id⟩
  · intro h453; exact h453.2.2
  · intro h454; exact h454.2.2.2.2.1
  · intro h455; exact h455.2.2.2.1
  · intro hbun; exact hbun.ib453.2.2

/--
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Proves all six implicit bridge structures (`IP-1300 .. IP-1305`) are strictly
uninhabitable on `countermodelTitlesUnbridgedAll`.
-/
theorem countermodel_titles_bridges_uninhabitable :
    ¬ IP1300_MessianicComingOneHopeOfIsraelBridge
        (∀ o : MessianicOfficeKind, countermodelTitlesUnbridgedAll.officeFulfilledByJesus o)
        countermodelTitlesUnbridgedAll.revealedToIsraelAtJordanBaptismActs10_38
        countermodelTitlesUnbridgedAll.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 ∧
    ¬ IP1301_JohannineLogosAndOnlySonBosomBridge
        countermodelTitlesUnbridgedAll.trinity
        (countermodelTitlesUnbridgedAll.baptismAndTransfigurationBelovedSonVoice ∧
         countermodelTitlesUnbridgedAll.callsSelfOnlySonAffirmingEternalPreExistence)
        countermodelTitlesUnbridgedAll.apostolicFaithCenteredOnDivineSonship
        countermodelTitlesUnbridgedAll.johannineLogosGodJn1_1AndBosomJn1_18 ∧
    ¬ IP1302_ChristianConfessionalRequirementBridge
        countermodelTitlesUnbridgedAll.baptismalConfessionAct
        countermodelTitlesUnbridgedAll.apostolicFaithCenteredOnDivineSonship
        countermodelTitlesUnbridgedAll.asksFaithInNameOfOnlySon
        countermodelTitlesUnbridgedAll.christianIdentityRequiresSonOfGodBeliefActs8_37 ∧
    ¬ IP1303_KyriosInvocationDivinityEquivalenceBridge
        countermodelTitlesUnbridgedAll.ntAppliesFullDivineKyriosToFatherAndJesus
        countermodelTitlesUnbridgedAll.equalDivinePowerHonorGloryDueAsFormOfGod
        countermodelTitlesUnbridgedAll.prayerKyriosGreetingConclusionAndMaranatha
        countermodelTitlesUnbridgedAll.confessingOrInvokingLordMeansBelievingDivinity ∧
    ¬ IP1304_PneumatologicalExclusivity1Cor12_3Bridge
        countermodelTitlesUnbridgedAll.spiritPromptedRecognitionOfDivineMystery
        countermodelTitlesUnbridgedAll.equalDivinePowerHonorGloryDueAsFormOfGod
        countermodelTitlesUnbridgedAll.noOneSaysJesusIsLordExceptBySpirit1Cor12_3 ∧
    ¬ IP1305_IntroIncarnationToChalcedonianUnionBridge
        countermodelTitlesUnbridgedAll.union
        countermodelTitlesUnbridgedAll.concreteHistoricalNativityAndCrucifixion
        countermodelTitlesUnbridgedAll.fullHypostaticUnionCanonicalProp := by
  have hb := countermodelTitlesUnbridgedAll_satisfies_body
  have hc53 := body_directly_entails_inBrief453_core countermodelTitlesUnbridgedAll hb
  have hc54 := body_directly_entails_inBrief454_core countermodelTitlesUnbridgedAll hb
  have hc55 := body_directly_entails_inBrief455_core countermodelTitlesUnbridgedAll hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.messianicFulfillmentToLk7_19AndActs28_20 hc53.1 hc53.2
  · intro hip1
    exact hip1.sonshipAndKyriosToJohannineLogos ⟨hc54.1, hc54.2.1⟩ hc54.2.2.2 hc54.2.2.1
  · intro hip2
    exact hip2.faithCenterToBaptismalConfessionalNorm
      hb.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hc54.2.2.2
      hb.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip3
    exact hip3.kyriosWorshipToDivinityBeliefNorm
      hb.lordKyriosAndDeonticDoctrine.2.1
      hc55.2.1
      hb.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro hip4
    exact hip4.spiritPromptingToUniversalNegative1Cor12_3 hc55.2.2 hc55.2.1
  · intro hip5
    exact hip5.historicalWordMadeFleshToCanonicalUnion
      hb.historicalIncarnationWithoutChalcedonLeak.1
      hb.historicalIncarnationWithoutChalcedonLeak.2.2.1
      hb.historicalIncarnationWithoutChalcedonLeak.2.2.2

end FormalCCC.Models.Pillar1.JesusChristTitles
