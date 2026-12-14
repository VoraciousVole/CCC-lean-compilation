import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.JesusAndIsrael
import FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael
import FormalCCC.Adjudicated.Pillar1.JesusAndIsrael

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1380 .. IP-1383`),
and Unbridged *In Brief* Countermodels for `P1_19_JesusAndIsrael`
(`CCC 571..594`, Tier 2, `inBriefBlock_17` / `B17`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.JesusAndIsrael`:
   - `CanonicalJesusAndIsraelModel` (`witnessJesusAndIsraelModel`)
   - `CanonicalJesusAndIsraelBody` (`witnessJesusAndIsraelBody`)
   - `JesusAndIsraelInBriefPredicates` (`witnessJesusAndIsraelInBrief`, derived via
     `body_entails_jesusAndIsrael_inBrief` consuming `witnessIP1380 .. witnessIP1383`)
2. Instantiates all four uncovered implicit bridges `IP-1380 .. IP-1383` from
   `FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael`.
3. Exports positive non-triviality witness theorems (`WIT-1380 .. WIT-1382`) proving
   multi-element separation across Trinitarian hypostases, Christological natures,
   ecclesial communities, essential Israelite institutions, opposition triggers,
   dilemma horns, canonical divine-claim markers, deontic acts, conscience profiles,
   and all five `R4_PASTORAL` anchors (`573, 575, 583..585`, `length ≥ 2`).
4. Constructs explicit unbridged countermodels (`countermodelJI_Unbridged593`,
   `countermodelJI_UnbridgedAll`) proving `CanonicalJesusAndIsraelBody`, zero-bridge
   `InBrief592`, and direct cores (`593_core, 594_core`) hold while bridged
   `InBrief593, InBrief594` fail when `IP-1380 .. IP-1383` are withheld.
-/

namespace FormalCCC.Models.Pillar1.JesusAndIsrael

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael
open FormalCCC.BlindA.Pillar1.JesusAndIsrael
  (PharisaicSharedElement TempleReverenceStage OppositionTriggerAct
   IsraelEssentialInstitution ChristologicalDilemmaHorn)
open FormalCCC.Adjudicated.Pillar1.JesusAndIsrael

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 571..591`)
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
-/

/-- External Trinitarian operations across Jesus' ministry toward Israel (`CCC 571, 580, 586`). -/
inductive WitnessJI_Operation where
  | paschalRedemption
  | sinaiFulfillment
  | definitiveSanctuaryIndwelling
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier distinguishing the Catholic Church on Peter's rock (`CCC 586`). -/
inductive WitnessJI_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Covenant carrier distinguishing the Divine Legislator-Fulfiller from Old Temple prefiguration (`CCC 580, 586`). -/
inductive WitnessJI_CovenantDomain where
  | divineLegislatorFulfiller
  | oldTemplePrefiguration
  deriving DecidableEq, Repr, BEq

private def jiOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem jiOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ jiOriginOpposed h h := by
  cases h <;>
    simp [jiOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem jiOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : jiOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [jiOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal Creator profile of the Divine Legislator (`CCC 580..581`). -/
def witnessJI_Creator : CreatorDomain :=
  { label := "SinaiLegislatorLogos"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Sinless assumed human nature profile of Israel's Messiah (`CCC 571, 578, 580`). -/
def witnessJI_HumanCreature : CreatureDomain :=
  { label := "MessiahTrueFlesh"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 580, 590`). -/
def witnessJI_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessJI_Operation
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
  opposedByOrigin := jiOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (jiOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (jiOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Chalcedonian Hypostatic Union for the Son born under the Law (`CCC 571, 580, 590`). -/
def witnessJI_Union : HypostaticUnion where
  trinity := witnessJI_Trinity
  divineSpec :=
    { creator := witnessJI_Creator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessJI_HumanCreature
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

/-- Canonical Ecclesial Communion built on Petrine rock foundation (`CCC 586`). -/
def witnessJI_ChurchFoundation : EcclesialCommunion where
  Community := WitnessJI_Community
  catholicChurch := .catholicChurch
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
  hasFullnessOfMeans := fun c => c = .catholicChurch
  hasRealSanctifyingElements := fun c => c = .catholicChurch ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicChurch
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

/-- Good-faith conscience attuned to objective moral order (`CCC 582`). -/
def witnessRighteousTeacherConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

/-- Culpably unattuned conscience behind the Sanhedrin condemnation (`CCC 591`). -/
def witnessSanhedrinConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

/-- Integrally good `MoralAct` of Sabbath healing mercy bound to `witnessRighteousTeacherConscience` (`CCC 582`). -/
def witnessSabbathHealingMercyAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessRighteousTeacherConscience
  object :=
    { objectLabel := "sabbathMercyHealing"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "serveGodAndNeighborOnSabbath"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances := []

/-- Intrinsically disordered `MoralAct` of human tradition voiding God's word (`CCC 581`). -/
def witnessHumanTraditionVoidingAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessSanhedrinConscience
  object :=
    { objectLabel := "humanTraditionNullifyingTorah"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "evadeDivineCommand"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/-- Intrinsically disordered interior evil heart thought (`CCC 582`). -/
def witnessEvilHeartThoughtAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessSanhedrinConscience
  object :=
    { objectLabel := "interiorHeartDefilement"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "maliceFromWithin"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/-- Objectively evil and fully culpable Sanhedrin condemnation `MoralAct` (`CCC 591`). -/
def witnessSanhedrinCondemnationAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessSanhedrinConscience
  object :=
    { objectLabel := "condemnationOfInnocentSavior"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "rejectMessianicIdentity"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [{ kind := .context
       circumstanceLabel := "sanhedrinAssemblyVerdict"
       isFitting := false
       hasGoodConsequence := false
       responsibilityModifier := .none }]

/-!
### 2. Constructive Instantiation of `CanonicalJesusAndIsraelModel` & `CanonicalJesusAndIsraelBody`
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=575 span=0..741 register=R4_PASTORAL
@provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=583 span=0..472 register=R4_PASTORAL
@provenance ccc_id=584 span=0..505 register=R4_PASTORAL
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalJesusAndIsraelModel` uniting `HypostaticUnion`,
`EcclesialCommunion`, deontic `MoralAct`s and consciences (`581..582, 591`), all five
`R4_PASTORAL` anchors (`573, 575, 583..585`), and bridged *In Brief* targets (`593..594`).
-/
def witnessJesusAndIsraelModel : CanonicalJesusAndIsraelModel where
  union := witnessJI_Union
  churchFoundation := witnessJI_ChurchFoundation
  sabbathHealingMercyAct := witnessSabbathHealingMercyAct
  humanTraditionVoidingGodWordAct := witnessHumanTraditionVoidingAct
  evilHeartThoughtAct := witnessEvilHeartThoughtAct
  sanhedrinCondemnationAct := witnessSanhedrinCondemnationAct
  righteousTeacherConscience := witnessRighteousTeacherConscience
  sanhedrinConscience := witnessSanhedrinConscience
  IsraelCovenantDomain := WitnessJI_CovenantDomain
  divineLegislatorFulfiller := .divineLegislatorFulfiller
  oldTemplePrefiguration := .oldTemplePrefiguration
  pa573 := adjPastoralAnchor_573
  pa575 := adjPastoralAnchor_575
  pa583 := adjPastoralAnchor_583
  pa584 := adjPastoralAnchor_584
  pa585 := adjPastoralAnchor_585
  lpa575 := adjLiturgicalAnchor_575
  lpa583 := adjLiturgicalAnchor_583
  lpa584 := adjLiturgicalAnchor_584
  lpa585 := adjLiturgicalAnchor_585
  typo585 := adjTypoAnchor_585
  sharedPharisaicAffirmed := fun e =>
    match e with
    | .resurrectionOfDead =>
        PharisaicSharedElement.resurrectionOfDead ≠ .loveGodAndNeighborPrimacy
    | .almsgivingFastingPrayer =>
        PharisaicSharedElement.almsgivingFastingPrayer ≠ .loveGodAndNeighborPrimacy
    | .addressingGodAsFather =>
        PharisaicSharedElement.addressingGodAsFather ≠ .loveGodAndNeighborPrimacy
    | .loveGodAndNeighborPrimacy =>
        PharisaicSharedElement.loveGodAndNeighborPrimacy ≠ .resurrectionOfDead
  templeReverenceObserved := fun t =>
    match t with
    | .infantPresentationFortyDays =>
        TempleReverenceStage.infantPresentationFortyDays ≠ .purifyingZealForPrayerHouse
    | .twelveYearFathersBusiness =>
        TempleReverenceStage.twelveYearFathersBusiness ≠ .purifyingZealForPrayerHouse
    | .annualPassoverAndFeastPilgrimages =>
        TempleReverenceStage.annualPassoverAndFeastPilgrimages ≠ .purifyingZealForPrayerHouse
    | .purifyingZealForPrayerHouse =>
        TempleReverenceStage.purifyingZealForPrayerHouse ≠ .infantPresentationFortyDays
  faithExaminesHistoricalDeathMeaning := adjPastoralAnchor_573.node.cccId = 573
  signOfContradictionForJerusalemLeadersOverOrdinaryPeople :=
    adjPastoralAnchor_575.node.cccId = 575 ∧
    adjLiturgicalAnchor_575.disposesToOpenReception = true
  relationsWithPhariseesNotExclusivelyPolemical :=
    PharisaicSharedElement.resurrectionOfDead ≠ PharisaicSharedElement.addressingGodAsFather
  templeAsPrivilegedEncounterHouseOfPrayer := adjPastoralAnchor_583.node.cccId = 583
  cleansedOuterCourtFromCommerceOutOfJealousLove :=
    adjPastoralAnchor_584.node.cccId = 584 ∧
    TempleReverenceStage.purifyingZealForPrayerHouse ≠ .infantPresentationFortyDays
  postResurrectionApostolicTempleReverence := adjLiturgicalAnchor_584.disposesToOpenReception = true
  templeDestructionProphecyAsEschatologicalPassoverSign :=
    adjPastoralAnchor_585.node.cccId = 585 ∧
    adjTypoAnchor_585.fulfillmentCccIds = [586, 593]
  prophecyDistortedAtTrialAndThrownAsCrossInsult := adjLiturgicalAnchor_585.disposesToOpenReception = true
  paschalCrossAndResurrectionCenterOfGoodNews := witnessJI_Union.isCanonical = true
  savingPlanAccomplishedOnceForAllBySonsDeath :=
    witnessJI_Union.natureOwner witnessJI_Union.humanNature = witnessJI_Trinity.son
  faithfulToJesusAllScripturesPassionInterpretation := witnessJI_Union.humanSpec.trueCorporealFlesh = true
  rejectedByEldersHandedToGentilesMockedCrucified :=
    witnessSanhedrinCondemnationAct.evaluateObjective = .morallyEvil
  triggerProvokedHostility := fun act =>
    match act with
    | .exorcisingDemons => OppositionTriggerAct.exorcisingDemons ≠ .diningWithTaxCollectorsAndSinners
    | .forgivingSins => OppositionTriggerAct.forgivingSins ≠ .diningWithTaxCollectorsAndSinners
    | .healingOnSabbath => OppositionTriggerAct.healingOnSabbath ≠ .diningWithTaxCollectorsAndSinners
    | .purityPreceptInterpretation =>
        OppositionTriggerAct.purityPreceptInterpretation ≠ .diningWithTaxCollectorsAndSinners
    | .diningWithTaxCollectorsAndSinners =>
        OppositionTriggerAct.diningWithTaxCollectorsAndSinners ≠ .exorcisingDemons
  coalitionPlottedToDestroyFromBeginning :=
    OppositionTriggerAct.forgivingSins ≠ OppositionTriggerAct.healingOnSabbath
  suspectedOfDemonicPossession := OppositionTriggerAct.exorcisingDemons ≠ .forgivingSins
  accusedOfCapitalBlasphemyAndFalseProphecy :=
    witnessSanhedrinCondemnationAct.object.isIntrinsicallyDisordered = true
  institutionSeemedChallenged := fun inst =>
    match inst with
    | .sinaiWrittenAndOralTorah =>
        IsraelEssentialInstitution.sinaiWrittenAndOralTorah ≠ .uniqueGodIncommunicableGlory
    | .jerusalemTempleSanctuary =>
        IsraelEssentialInstitution.jerusalemTempleSanctuary ≠ .uniqueGodIncommunicableGlory
    | .uniqueGodIncommunicableGlory =>
        IsraelEssentialInstitution.uniqueGodIncommunicableGlory ≠ .sinaiWrittenAndOralTorah
  notAbolishButFulfillSinaiLawInNewCovenantGrace := witnessJI_Creator.isEternal = true
  notOneLetterOrStrokePassesUntilAccomplished := witnessJI_Union.divineSpec.isCanonical = true
  breaksVsDoesCommandmentsKingdomRankWarning := witnessSabbathHealingMercyAct.isIntegralGood = true
  soleMessiahCapableOfKeepingLawPerfectly := witnessJI_Union.humanSpec.likeUsExceptSin = true
  israelUnableToKeepEntireLawAndYomKippurAtonement :=
    witnessJI_Union.humanSpec.isCanonical = true
  lawFormsInseparableWholeStJamesPrinciple := witnessJI_Union.isCanonical = true
  integralLetterAndSpiritZealVsHypocriticalCasuistry :=
    witnessSabbathHealingMercyAct.evaluateObjective ≠ witnessHumanTraditionVoidingAct.evaluateObjective
  zealPreparedForSoleRighteousOneFulfillingForSinners :=
    witnessRighteousTeacherConscience.attunedToObjectiveOrder = true
  divineLegislatorBornUnderLawInPersonOfSon :=
    witnessJI_Union.natureOwner witnessJI_Union.divineNature = witnessJI_Trinity.son ∧
    witnessJI_Union.natureOwner witnessJI_Union.humanNature = witnessJI_Trinity.son
  lawInscribedOnServantHeartCovenantBringingJustice := witnessJI_Union.divineSpec.isCanonical = true
  tookCurseOfLawToRedeemFirstCovenantTransgressions := witnessJI_Union.humanSpec.isCanonical = true
  rabbinicalDebateYetSovereignAuthorityOverScribes := witnessJI_Creator.isSimple = true
  sameSinaiLogosSpeaksOnBeatitudesMount :=
    witnessJI_Union.natureOwner witnessJI_Union.humanNature = witnessJI_Trinity.son ∧
    witnessJI_Creator.isEternal = true
  ultimateDivineInterpretationFulfillsLaw := witnessJI_Creator.isInfinite = true
  disavowsHumanTraditionsVoidingGodsWord :=
    witnessHumanTraditionVoidingAct.evaluateObjective = .morallyEvil
  dietaryLawPedagogicalMeaningAndAllFoodsClean :=
    witnessSabbathHealingMercyAct.evaluateObjective = .morallyGood
  interiorHeartEvilThoughtsDefilePerson :=
    witnessEvilHeartThoughtAct.evaluateObjective = .morallyEvil
  interpretationGuaranteedBySignsRejectedByTeachers :=
    witnessRighteousTeacherConscience.followsJudgmentInGoodFaith = true
  sabbathRestNotViolatedByServingGodAndNeighbor :=
    witnessSabbathHealingMercyAct.evaluateObjective = .morallyGood
  taughtEssentiallyInTempleAndPaidTaxWithPeter :=
    witnessJI_ChurchFoundation.foundation.petrinePrimacyAndSuccession = true
  presentedSelfAsGodsDefinitiveDwellingAmongMen := witnessJI_ChurchFoundation.isCanonical = true
  bodilyDeathPresagedTempleDestructionAndNewWorshipAge :=
    witnessJI_ChurchFoundation.isCanonical = true ∧
    witnessJI_Union.humanSpec.trueCorporealFlesh = true
  sinRedemptionSupremeStumblingBlockBeyondLawAndTemple :=
    IsraelEssentialInstitution.uniqueGodIncommunicableGlory ≠ .jerusalemTempleSanctuary
  tableFellowshipWithTaxCollectorsAndSinners :=
    OppositionTriggerAct.diningWithTaxCollectorsAndSinners ≠ .forgivingSins
  calledSinnersToRepentanceExposingSelfRighteousBlindness :=
    witnessSabbathHealingMercyAct.conscience.isInculpablyErroneous = false
  mercifulConductIdentifiesWithGodsAttitudeMessianicBanquet :=
    witnessJI_Union.divineSpec.consubstantialWithFather = true
  dilemmaHornFormulated := fun horn =>
    match horn with
    | .blasphemingHumanUsurper =>
        ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠ .truthfulRevealerOfGodsName
    | .truthfulRevealerOfGodsName =>
        ChristologicalDilemmaHorn.truthfulRevealerOfGodsName ≠ .blasphemingHumanUsurper
  forgivingSinsEitherBlasphemyOrRevealsGodsName :=
    ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠
    ChristologicalDilemmaHorn.truthfulRevealerOfGodsName
  divineClaimMarkerAsserted := fun m =>
    match m with
    | .absoluteDecisionWithOrAgainst =>
        CanonicalDivineClaimMarker.absoluteDecisionWithOrAgainst ≠ .oneWithTheFather
    | .greaterThanJonahSolomonAndTemple =>
        CanonicalDivineClaimMarker.greaterThanJonahSolomonAndTemple ≠ .oneWithTheFather
    | .davidsMessianicLord =>
        CanonicalDivineClaimMarker.davidsMessianicLord ≠ .oneWithTheFather
    | .beforeAbrahamIAm =>
        CanonicalDivineClaimMarker.beforeAbrahamIAm ≠ .oneWithTheFather
    | .oneWithTheFather =>
        CanonicalDivineClaimMarker.oneWithTheFather ≠ .beforeAbrahamIAm
  jesusAppealedToFathersWorksForFaith :=
    witnessJI_Trinity.ousiaOf witnessJI_Trinity.son = witnessJI_Trinity.godOusia
  faithRequiresDeathToSelfAndBirthFromAboveUnderGrace :=
    witnessJI_ChurchFoundation.catholicChurch ≠ witnessJI_ChurchFoundation.separatedCommunity
  conversionDemandExplainsSanhedrinTragicVerdict :=
    witnessSanhedrinCondemnationAct.isDeliberate = true
  sanhedrinActedFromCombinedIgnoranceAndHardenedUnbelief :=
    witnessSanhedrinConscience.culpableNegligence = true
  templePrefiguresMysteryAndRuinManifestsExecution :=
    adjPastoralAnchor_585.node.cccId = 585 ∧
    witnessJI_ChurchFoundation.isCanonical = true
  bodyWouldBeDefinitiveTemple :=
    witnessJI_ChurchFoundation.isCanonical = true ∧
    witnessJI_Union.humanSpec.trueCorporealFlesh = true
  manifestedAsSaviorGodHimself :=
    witnessJI_Union.divineSpec.consubstantialWithFather = true ∧
    witnessJI_Trinity.ousiaOf witnessJI_Trinity.son = witnessJI_Trinity.godOusia
  certainJewsFailedRecognizeGodMadeManAsBlasphemer :=
    witnessSanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
    witnessSanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
Constructive witness proving `CanonicalJesusAndIsraelBody witnessJesusAndIsraelModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessJesusAndIsraelBody : CanonicalJesusAndIsraelBody witnessJesusAndIsraelModel where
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

/-!
### 3. Concrete Instantiation of `IP-1380 .. IP-1383` & `JesusAndIsraelInBriefPredicates` (`CCC 592..594`)
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1380` (`IP1380_TemplePrefiguresMysteryAndExecutionBridge`). -/
theorem witnessIP1380 : IP1380_TemplePrefiguresMysteryAndExecutionBridge
    witnessJesusAndIsraelModel.templeDestructionProphecyAsEschatologicalPassoverSign
    witnessJesusAndIsraelModel.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
    witnessJesusAndIsraelModel.templePrefiguresMysteryAndRuinManifestsExecution where
  passoverSignAndDeathToTypologicalManifestation := fun h1 h2 => ⟨h1.1, h2.1⟩

/-- Concrete witness for `IP-1381` (`IP1381_RisenBodyDefinitiveTempleBridge`). -/
theorem witnessIP1381 : IP1381_RisenBodyDefinitiveTempleBridge
    witnessJesusAndIsraelModel.churchFoundation
    witnessJesusAndIsraelModel.presentedSelfAsGodsDefinitiveDwellingAmongMen
    witnessJesusAndIsraelModel.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
    witnessJesusAndIsraelModel.bodyWouldBeDefinitiveTemple where
  definitiveDwellingToBodyTemple := fun h1 _ h3 => ⟨h1, h3.2⟩

/-- Concrete witness for `IP-1382` (`IP1382_PardoningSinsManifestsSaviorGodBridge`). -/
theorem witnessIP1382 : IP1382_PardoningSinsManifestsSaviorGodBridge
    witnessJesusAndIsraelModel.union
    witnessJesusAndIsraelModel.sinRedemptionSupremeStumblingBlockBeyondLawAndTemple
    witnessJesusAndIsraelModel.forgivingSinsEitherBlasphemyOrRevealsGodsName
    witnessJesusAndIsraelModel.manifestedAsSaviorGodHimself where
  absolutionAndDivineIdentityToSaviorGod := fun h1 h2 _ _ => ⟨h2, h1⟩

/-- Concrete witness for `IP-1383` (`IP1383_IncarnateNonRecognitionAndCertainJewsBridge`). -/
theorem witnessIP1383 : IP1383_IncarnateNonRecognitionAndCertainJewsBridge
    witnessJesusAndIsraelModel.sanhedrinCondemnationAct
    witnessJesusAndIsraelModel.signOfContradictionForJerusalemLeadersOverOrdinaryPeople
    witnessJesusAndIsraelModel.forgivingSinsEitherBlasphemyOrRevealsGodsName
    witnessJesusAndIsraelModel.certainJewsFailedRecognizeGodMadeManAsBlasphemer where
  sanhedrinVerdictAndDilemmaToIncarnateNonRecognition := fun h1 h2 _ _ => ⟨h1, h2⟩

/--
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Constructive instantiation of `JesusAndIsraelInBriefPredicates witnessJesusAndIsraelModel`
via `body_entails_jesusAndIsrael_inBrief` consuming `witnessJesusAndIsraelBody` and `witnessIP1380 .. witnessIP1383`.
-/
theorem witnessJesusAndIsraelInBrief : JesusAndIsraelInBriefPredicates witnessJesusAndIsraelModel :=
  body_entails_jesusAndIsrael_inBrief
    witnessJesusAndIsraelModel
    witnessJesusAndIsraelBody
    witnessIP1380
    witnessIP1381
    witnessIP1382
    witnessIP1383

/--
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
Verified application of adjudicated Divine Legislator, deontic Sabbath/Sanhedrin
evaluations, zero-bridge `InBrief592`, and `BlindA ↔ Canonical` equivalence on
`witnessJesusAndIsraelModel`.
-/
theorem witness_jesusAndIsrael_guardrails_and_blindA_hold :
    (witnessJesusAndIsraelModel.union.trinity.son ≠ witnessJesusAndIsraelModel.union.trinity.father ∧
     witnessJesusAndIsraelModel.union.trinity.ousiaOf witnessJesusAndIsraelModel.union.trinity.son =
       witnessJesusAndIsraelModel.union.trinity.godOusia ∧
     witnessJesusAndIsraelModel.churchFoundation.catholicChurch ≠
       witnessJesusAndIsraelModel.churchFoundation.separatedCommunity) ∧
    (witnessJesusAndIsraelModel.sabbathHealingMercyAct.evaluateObjective = .morallyGood ∧
     witnessJesusAndIsraelModel.humanTraditionVoidingGodWordAct.evaluateObjective = .morallyEvil ∧
     witnessJesusAndIsraelModel.sanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
     witnessJesusAndIsraelModel.sanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability) ∧
    InBrief592 witnessJesusAndIsraelModel ∧
    (InBrief593 witnessJesusAndIsraelModel ↔
      FormalCCC.BlindA.Pillar1.JesusAndIsrael.InBrief593
        (toBlindADoctrine witnessJesusAndIsraelModel witnessJesusAndIsraelBody)) := by
  have hleg := adjudicated_jesusAndIsrael_divine_legislator_and_ecclesial_rock
    witnessJesusAndIsraelModel witnessJesusAndIsraelBody
  have hdeo := adjudicated_jesusAndIsrael_deontic_law_sabbath_and_sanhedrin_verdict
    witnessJesusAndIsraelModel witnessJesusAndIsraelBody
  have hiff := canonical_inBrief_iff_blindA
    witnessJesusAndIsraelModel witnessJesusAndIsraelBody
  exact
    ⟨⟨hleg.1, hleg.2.2.1, hleg.2.2.2.2.2.2.2.2⟩,
     ⟨hdeo.1, hdeo.2.1, hdeo.2.2.2.1, hdeo.2.2.2.2.1⟩,
     body_directly_entails_inBrief592 witnessJesusAndIsraelModel witnessJesusAndIsraelBody,
     hiff.2.1⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1380 .. WIT-1382`)
-/

/--
Constructive non-triviality witness proving real distinctness across Trinitarian
hypostases, Christological natures, ecclesial communities, Israelite institutions,
opposition triggers, dilemma horns, canonical divine-claim markers, Pharisaic points,
Temple reverence stages, objective moral evaluations, and agent consciences (`CCC 574..591`).
@non_trivial_witness id=WIT-1380 ccc_id=576 span=0..401 register=R1_ONTOLOGY
-/
theorem witnessJesusAndIsrael_distinct_carriers_claims_and_acts :
    witnessJesusAndIsraelModel.union.trinity.father ≠ witnessJesusAndIsraelModel.union.trinity.son ∧
    witnessJesusAndIsraelModel.union.trinity.son ≠ witnessJesusAndIsraelModel.union.trinity.holySpirit ∧
    witnessJesusAndIsraelModel.union.divineNature ≠ witnessJesusAndIsraelModel.union.humanNature ∧
    witnessJesusAndIsraelModel.churchFoundation.catholicChurch ≠
      witnessJesusAndIsraelModel.churchFoundation.separatedCommunity ∧
    IsraelEssentialInstitution.sinaiWrittenAndOralTorah ≠
      IsraelEssentialInstitution.jerusalemTempleSanctuary ∧
    IsraelEssentialInstitution.jerusalemTempleSanctuary ≠
      IsraelEssentialInstitution.uniqueGodIncommunicableGlory ∧
    OppositionTriggerAct.forgivingSins ≠ OppositionTriggerAct.healingOnSabbath ∧
    ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠
      ChristologicalDilemmaHorn.truthfulRevealerOfGodsName ∧
    CanonicalDivineClaimMarker.beforeAbrahamIAm ≠ CanonicalDivineClaimMarker.oneWithTheFather ∧
    PharisaicSharedElement.resurrectionOfDead ≠ PharisaicSharedElement.loveGodAndNeighborPrimacy ∧
    TempleReverenceStage.infantPresentationFortyDays ≠
      TempleReverenceStage.purifyingZealForPrayerHouse ∧
    witnessJesusAndIsraelModel.sabbathHealingMercyAct.evaluateObjective ≠
      witnessJesusAndIsraelModel.sanhedrinCondemnationAct.evaluateObjective ∧
    witnessJesusAndIsraelModel.sabbathHealingMercyAct.conscience ≠
      witnessJesusAndIsraelModel.sanhedrinCondemnationAct.conscience := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    witnessJI_Union.twoDistinctNatures,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hatt : witnessSabbathHealingMercyAct.conscience.attunedToObjectiveOrder =
        witnessSanhedrinCondemnationAct.conscience.attunedToObjectiveOrder :=
      congrArg ConscienceJudgment.attunedToObjectiveOrder h
    cases hatt

/--
Joint satisfiability and domain cardinality witness (`|Community| >= 2`, `|Nature| >= 2`,
distinct `MoralAct` species, `adjJesusAndIsraelPastoralAnchors.length ≥ 2`) proving
`CanonicalJesusAndIsraelBody` and `JesusAndIsraelInBriefPredicates` hold simultaneously.
@non_trivial_witness id=WIT-1381 ccc_id=571 span=0..271 register=R1_ONTOLOGY
-/
theorem witnessJesusAndIsrael_joint_satisfiability_nontrivial :
    ∃ (c1 c2 : witnessJesusAndIsraelModel.churchFoundation.Community)
      (n1 n2 : witnessJesusAndIsraelModel.union.Nature)
      (a1 a2 : MoralAct),
      c1 ≠ c2 ∧ n1 ≠ n2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      a2.evaluateSubjectiveCulpability = .fullCulpability ∧
      adjJesusAndIsraelPastoralAnchors.length ≥ 2 ∧
      CanonicalJesusAndIsraelBody witnessJesusAndIsraelModel ∧
      JesusAndIsraelInBriefPredicates witnessJesusAndIsraelModel := by
  refine ⟨.catholicChurch, .separatedCommunity,
    .divineNature, .humanNature,
    witnessSabbathHealingMercyAct, witnessSanhedrinCondemnationAct,
    ?_, ?_, ?_, rfl, rfl, rfl, ?_,
    witnessJesusAndIsraelBody, witnessJesusAndIsraelInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessSabbathHealingMercyAct.evaluateObjective =
        witnessSanhedrinCondemnationAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_jesusAndIsrael_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and deontic non-collapse witness verifying pairwise distinct IDs
across all five `R4_PASTORAL` anchors (`573, 575, 583..585`), strict list length
(`adjJesusAndIsraelPastoralAnchors.length ≥ 2`), and distinct objective evaluations
(`sabbathHealingMercyAct.evaluateObjective ≠ evilHeartThoughtAct.evaluateObjective`).
@non_trivial_witness id=WIT-1382 ccc_id=573 span=0..206 register=R4_PASTORAL
-/
theorem witnessJesusAndIsrael_pastoral_anchors_and_conscience_distinct :
    witnessJesusAndIsraelModel.pa573.node.cccId ≠ witnessJesusAndIsraelModel.pa575.node.cccId ∧
    witnessJesusAndIsraelModel.pa575.node.cccId ≠ witnessJesusAndIsraelModel.pa583.node.cccId ∧
    witnessJesusAndIsraelModel.pa583.node.cccId ≠ witnessJesusAndIsraelModel.pa584.node.cccId ∧
    witnessJesusAndIsraelModel.pa584.node.cccId ≠ witnessJesusAndIsraelModel.pa585.node.cccId ∧
    adjJesusAndIsraelPastoralAnchors.length ≥ 2 ∧
    witnessJesusAndIsraelModel.sabbathHealingMercyAct.evaluateObjective ≠
      witnessJesusAndIsraelModel.evilHeartThoughtAct.evaluateObjective ∧
    witnessJesusAndIsraelModel.righteousTeacherConscience.isInculpablyErroneous = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, rfl⟩
  · rw [adjudicated_jesusAndIsrael_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1380 .. IP-1383` Withheld)
Prove `CanonicalJesusAndIsraelBody`, pure zero-bridge `InBrief592`, and both direct
Body cores (`593_core, 594_core`) hold while bridged `InBrief593` and `InBrief594`
fail when `IP-1380 .. IP-1383` are omitted.
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1380` and `IP-1381` (`CCC 593`). -/
def countermodelJI_Unbridged593 : CanonicalJesusAndIsraelModel :=
  { witnessJesusAndIsraelModel with
    templePrefiguresMysteryAndRuinManifestsExecution := False
    bodyWouldBeDefinitiveTemple := False }

/-- `countermodelJI_Unbridged593` satisfies Body, `InBrief592`, and `InBrief594` while falsifying `InBrief593`. -/
theorem countermodel_jesusAndIsrael_593_isolated :
    CanonicalJesusAndIsraelBody countermodelJI_Unbridged593 ∧
    InBrief592 countermodelJI_Unbridged593 ∧
    InBrief594 countermodelJI_Unbridged593 ∧
    ¬ InBrief593 countermodelJI_Unbridged593 := by
  have hb : CanonicalJesusAndIsraelBody countermodelJI_Unbridged593 :=
    { witnessJesusAndIsraelBody with }
  refine ⟨hb,
    body_directly_entails_inBrief592 countermodelJI_Unbridged593 hb,
    body_entails_inBrief594 countermodelJI_Unbridged593 hb witnessIP1382 witnessIP1383,
    ?_⟩
  intro h593
  exact h593.2.2.2.1

/-- Master unbridged countermodel withholding all four bridge targets (`IP-1380 .. IP-1383`). -/
def countermodelJI_UnbridgedAll : CanonicalJesusAndIsraelModel :=
  { witnessJesusAndIsraelModel with
    templePrefiguresMysteryAndRuinManifestsExecution := False
    bodyWouldBeDefinitiveTemple := False
    manifestedAsSaviorGodHimself := False
    certainJewsFailedRecognizeGodMadeManAsBlasphemer := False }

/-- `countermodelJI_UnbridgedAll` still satisfies every Body law in `CanonicalJesusAndIsraelBody`. -/
theorem countermodelJI_UnbridgedAll_satisfies_body :
    CanonicalJesusAndIsraelBody countermodelJI_UnbridgedAll :=
  { witnessJesusAndIsraelBody with }

/--
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelJI_UnbridgedAll` satisfies
`CanonicalJesusAndIsraelBody`, direct zero-bridge `InBrief592`, and both direct cores
(`593_core, 594_core`), while falsifying `InBrief593`, `InBrief594`, and
`JesusAndIsraelInBriefPredicates`.
-/
theorem countermodel_jesusAndIsrael_unbridged_inBrief_separation :
    CanonicalJesusAndIsraelBody countermodelJI_UnbridgedAll ∧
    InBrief592 countermodelJI_UnbridgedAll ∧
    ((∀ t : TempleReverenceStage, countermodelJI_UnbridgedAll.templeReverenceObserved t) ∧
     countermodelJI_UnbridgedAll.cleansedOuterCourtFromCommerceOutOfJealousLove ∧
     countermodelJI_UnbridgedAll.bodilyDeathPresagedTempleDestructionAndNewWorshipAge) ∧
    (countermodelJI_UnbridgedAll.forgivingSinsEitherBlasphemyOrRevealsGodsName ∧
     countermodelJI_UnbridgedAll.union.trinity.ousiaOf countermodelJI_UnbridgedAll.union.trinity.son =
       countermodelJI_UnbridgedAll.union.trinity.godOusia ∧
     countermodelJI_UnbridgedAll.sanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
     countermodelJI_UnbridgedAll.sanhedrinCondemnationAct.evaluateSubjectiveCulpability =
       .fullCulpability) ∧
    ¬ InBrief593 countermodelJI_UnbridgedAll ∧
    ¬ InBrief594 countermodelJI_UnbridgedAll ∧
    ¬ JesusAndIsraelInBriefPredicates countermodelJI_UnbridgedAll := by
  have hb := countermodelJI_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief592 countermodelJI_UnbridgedAll hb,
    body_directly_entails_inBrief593_core countermodelJI_UnbridgedAll hb,
    body_directly_entails_inBrief594_core countermodelJI_UnbridgedAll hb,
    ?_, ?_, ?_⟩
  · intro h593; exact h593.2.2.2.1
  · intro h594; exact h594.2.2.2.2.1
  · intro hbun; exact hbun.ib593.2.2.2.1

/--
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Proves all four implicit bridge structures (`IP-1380 .. IP-1383`) are strictly
uninhabitable on `countermodelJI_UnbridgedAll`.
-/
theorem countermodel_jesusAndIsrael_bridges_uninhabitable :
    ¬ IP1380_TemplePrefiguresMysteryAndExecutionBridge
        countermodelJI_UnbridgedAll.templeDestructionProphecyAsEschatologicalPassoverSign
        countermodelJI_UnbridgedAll.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
        countermodelJI_UnbridgedAll.templePrefiguresMysteryAndRuinManifestsExecution ∧
    ¬ IP1381_RisenBodyDefinitiveTempleBridge
        countermodelJI_UnbridgedAll.churchFoundation
        countermodelJI_UnbridgedAll.presentedSelfAsGodsDefinitiveDwellingAmongMen
        countermodelJI_UnbridgedAll.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
        countermodelJI_UnbridgedAll.bodyWouldBeDefinitiveTemple ∧
    ¬ IP1382_PardoningSinsManifestsSaviorGodBridge
        countermodelJI_UnbridgedAll.union
        countermodelJI_UnbridgedAll.sinRedemptionSupremeStumblingBlockBeyondLawAndTemple
        countermodelJI_UnbridgedAll.forgivingSinsEitherBlasphemyOrRevealsGodsName
        countermodelJI_UnbridgedAll.manifestedAsSaviorGodHimself ∧
    ¬ IP1383_IncarnateNonRecognitionAndCertainJewsBridge
        countermodelJI_UnbridgedAll.sanhedrinCondemnationAct
        countermodelJI_UnbridgedAll.signOfContradictionForJerusalemLeadersOverOrdinaryPeople
        countermodelJI_UnbridgedAll.forgivingSinsEitherBlasphemyOrRevealsGodsName
        countermodelJI_UnbridgedAll.certainJewsFailedRecognizeGodMadeManAsBlasphemer := by
  have hb := countermodelJI_UnbridgedAll_satisfies_body
  have hc93 := body_directly_entails_inBrief593_core countermodelJI_UnbridgedAll hb
  have hc94 := body_directly_entails_inBrief594_core countermodelJI_UnbridgedAll hb
  have ht := hb.templeIdentificationAndDivineDilemma
  rcases hb.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSign, _, _, _, _, hDestr, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.passoverSignAndDeathToTypologicalManifestation hDestr hc93.2.2
  · intro hip1
    exact hip1.definitiveDwellingToBodyTemple ht.1 ht.2.2.2.1 hc93.2.2
  · intro hip2
    exact hip2.absolutionAndDivineIdentityToSaviorGod
      hc94.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.1 hc94.1
  · intro hip3
    exact hip3.sanhedrinVerdictAndDilemmaToIncarnateNonRecognition
      hc94.2.2.1 hc94.2.2.2 hSign hc94.1

end FormalCCC.Models.Pillar1.JesusAndIsrael
