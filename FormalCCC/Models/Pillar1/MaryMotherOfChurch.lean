import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
import FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch
import FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1580 .. IP-1582`),
and Unbridged *In Brief* Countermodels for `P1_29_MaryMotherOfChurch`
(`CCC 963..975`, Tier 2, `inBriefBlock_30` / `B30`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch`:
   - `CanonicalMaryMotherOfChurchModel` (`witnessMaryMotherOfChurchModel`)
   - `CanonicalMaryMotherOfChurchBody` (`witnessMaryMotherOfChurchBody`)
   - `MaryMotherOfChurchInBriefPredicates` (`witnessMaryMotherOfChurchInBrief`, derived via
     `body_entails_maryMotherOfChurch_inBrief` consuming `witnessIP1580 .. witnessIP1582`
     while preserving direct zero-bridge `InBrief974`)
2. Instantiates all three uncovered implicit bridges `IP-1580 .. IP-1582` from
   `FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch`.
3. Exports positive non-triviality witness theorems (`WIT-1580 .. WIT-1582`, within
   reserved `WIT-1580..1599`) proving multi-element separation across analogical
   Creator/Mary/faithful entities, Christological natures, Trinitarian hypostases,
   ecclesial communities, five Marian titles, three mediation modes, worship modes,
   all five `R4_PASTORAL` anchors (`964, 965, 967, 971, 972`, `length ≥ 2`), and
   `adjMaryNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelMM_Unbridged973`,
   `countermodelMM_Unbridged975`, `countermodelMM_UnbridgedAll`) proving
   `CanonicalMaryMotherOfChurchBody`, direct zero-bridge `InBrief974`, and direct
   Body cores (`973_core, 975_core`) hold while bridged `InBrief973, InBrief975`
   fail when `IP-1580 .. IP-1582` are withheld.
-/

namespace FormalCCC.Models.Pillar1.MaryMotherOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch
open FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
  (MarianPastoralGenre MarianPastoralAnchor MarianEcclesialTitle MediationMode
   ChristianWorshipMode)
open FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 963..972`)
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
-/

/-- External Trinitarian operations across redemptive Incarnation and Marian glorification (`CCC 963, 971`). -/
inductive WitnessMM_Operation where
  | redemptiveIncarnation
  | immaculatePreservation
  | assumptionGlorification
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier preserving *subsistit in* distinction (`CCC 963, 967`). -/
inductive WitnessMM_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical entity carrier separating Christ the Redeemer from Mary and faithful members (`CCC 970..971`). -/
inductive WitnessMM_Entity where
  | christRedeemerCreator
  | maryMotherCreature
  | faithfulBelieverCreature
  deriving DecidableEq, Repr, BEq

private def mmOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem mmOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ mmOriginOpposed h h := by
  cases h <;>
    simp [mmOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem mmOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : mmOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [mmOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal Creator domain profile (`CCC 963, 970..971`). -/
def witnessMM_Creator : CreatorDomain where
  label := "EternalLogosRedeemer"
  isInfinite := true
  isSimple := true
  isEternal := true

/-- Created human nature assumed by the Son (`CCC 963`). -/
def witnessMM_AssumedHumanCreature : CreatureDomain where
  label := "AssumedDavidicHumanity"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := false

/-- Ordinary human nature transmitting original sin by propagation (`CCC 966`). -/
def witnessMM_OrdinaryHumanCreature : CreatureDomain where
  label := "PropagatedHumanNature"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := true

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 963, 971..972`). -/
def witnessMM_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessMM_Operation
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
  opposedByOrigin := mmOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (mmOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (mmOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Chalcedonian Hypostatic Union grounding *Theotokos* (`CCC 963`). -/
def witnessMM_Union : HypostaticUnion where
  trinity := witnessMM_Trinity
  divineSpec :=
    { creator := witnessMM_Creator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessMM_AssumedHumanCreature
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

/-- Canonical Ecclesial Communion profile (`CCC 963, 967`). -/
def witnessMM_Ecclesial : EcclesialCommunion where
  Community := WitnessMM_Community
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

/-- Canonical Eschatological Judgment profile for Assumption and resurrection anticipation (`CCC 966, 972`). -/
def witnessMM_Eschatology : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

/-- Ordinary original sin transmission contrasted with Mary's singular preservation (`CCC 966`). -/
def witnessMM_OrdinaryOriginalSin : OriginalSinTransmission where
  humanNature :=
    { creatureProfile := witnessMM_OrdinaryHumanCreature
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
  adamReceivedHolinessForAllNature := true
  transmittedByPropagation := true
  deprivedOfOriginalHolinessAndJustice := true
  sinMode := .contractedOriginalState
  analogicalSenseOfSin := true
  createdNatureRemainsGood := true
  freedomWoundedNotAnnihilated := true

/-- Analogical predication system guarding Christ's unique autonomous mediation and adoration (`CCC 970..971`). -/
def witnessMM_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessMM_Entity
  isCreator := fun e => e = .christRedeemerCreator
  isCreature := fun e => e = .maryMotherCreature ∨ e = .faithfulBelieverCreature
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .christRedeemerCreator
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

/-- Purified analogical bridge for participated mediation and goodness (`CCC 970`). -/
def witnessMM_MediationBridge : AnalogicalBridge where
  predicate :=
    { res :=
        { perfectionName := "participatedGoodnessAndMediation"
          compatibleWithSimplicity := true
          viaAffirmationisGround := true
          viaNegationisPurified := true }
      creatureModus :=
        { conceptualMode := "subordinateParticipatedCooperation"
          boundedByFinitude := true
          carriesComposition := true
          carriesCreaturelyDefect := false }
      viaAffirmationis := true
      viaNegationis := true
      viaEminentiae := true
      maiorDissimilitudo := true }
  creator := witnessMM_Creator
  creature := witnessMM_AssumedHumanCreature
  divineAttributionValid := true
  purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩

/-- Marian supernatural grace life (`CCC 968`). -/
def witnessMM_GraceLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Marian free consent cooperating with preceding divine grace (`CCC 968`). -/
def witnessMM_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Grace-freedom merit cooperation record (`CCC 968`). -/
def witnessMM_Cooperation : GraceFreeWillCooperation where
  grace := witnessMM_GraceLife.grace
  freedom := witnessMM_Freedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

/-- Canonical ministerial priest sharing subordinately in Christ's one priesthood (`CCC 970`). -/
def witnessMM_MinisterialShare : SacramentalMinister where
  role := .priest
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

/-- Valid, licit, fruitful Eucharistic celebration on Marian feasts (`CCC 971`). -/
def witnessMM_FeastEucharistCfg : SacramentalConfig where
  sacrament := .eucharist
  matter := { kind := .eucharist, isProperMatter := true, physicalSign := "breadAndWine" }
  form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
  minister := witnessMM_MinisterialShare
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "marianFeastEucharist"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true }
      toDoWhatChurchDoes := true }
  recipient :=
    { isLivingHuman := true
      eligibleRecipient := true
      hasFaithOrEcclesialProxy := true
      freeOfMoralObstacle := true
      openToGrace := true }
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/-!
### 2. Constructive Instantiation of `CanonicalMaryMotherOfChurchModel` & `CanonicalMaryMotherOfChurchBody`
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalMaryMotherOfChurchModel` uniting Christological
*Theotokos* union, *subsistit in* ecclesiology, immaculate preservation, Assumption
eschatology, analogical non-additive mediation, Trinitarian adoration vs. Marian
devotion, and all `5` `R4_PASTORAL` anchors (`964, 965, 967, 971, 972`).
-/
def witnessMaryMotherOfChurchModel : CanonicalMaryMotherOfChurchModel where
  christology := witnessMM_Union
  ecclesial := witnessMM_Ecclesial
  eschatology := witnessMM_Eschatology
  ordinaryOriginalSin := witnessMM_OrdinaryOriginalSin
  trinity := witnessMM_Trinity
  analogical := witnessMM_Analogical
  mediationBridge := witnessMM_MediationBridge
  marianGraceLife := witnessMM_GraceLife
  marianFreedom := witnessMM_Freedom
  marianCooperation := witnessMM_Cooperation
  ministerialPriesthoodShare := witnessMM_MinisterialShare
  marianFeastEucharistCfg := witnessMM_FeastEucharistCfg
  christRedeemerEntity := .christRedeemerCreator
  maryCreatureEntity := .maryMotherCreature
  faithfulCreatureEntity := .faithfulBelieverCreature
  titleHeld := fun t =>
    match t with
    | .motherOfGod => MarianEcclesialTitle.motherOfGod ≠ .motherOfTheChurch
    | .motherOfRedeemer => MarianEcclesialTitle.motherOfRedeemer ≠ .motherOfTheChurch
    | .motherOfChristsMembers => MarianEcclesialTitle.motherOfChristsMembers ≠ .motherOfTheChurch
    | .motherOfTheChurch => MarianEcclesialTitle.motherOfTheChurch ≠ .motherOfGod
    | .advocateHelperBenefactressMediatrix =>
        MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠ .motherOfTheChurch
  titleWitness := fun
    | .motherOfGod => 0
    | .motherOfRedeemer => 1
    | .motherOfChristsMembers => 2
    | .motherOfTheChurch => 3
    | .advocateHelperBenefactressMediatrix => 4
  isSoleAutonomousMediator := fun e => e = .christRedeemerCreator
  participatesSubordinateCooperation := fun e =>
    e = .maryMotherCreature ∨ e = .faithfulBelieverCreature
  mediationModeValid := fun m =>
    match m with
    | .christUniquePrimaryMediation =>
        MediationMode.christUniquePrimaryMediation ≠ .ministerialAndFaithfulCooperation
    | .marianSubordinateParticipatedCooperation =>
        MediationMode.marianSubordinateParticipatedCooperation ≠ .ministerialAndFaithfulCooperation
    | .ministerialAndFaithfulCooperation =>
        MediationMode.ministerialAndFaithfulCooperation ≠ .christUniquePrimaryMediation
  mediationModeWitness := fun
    | .christUniquePrimaryMediation => 0
    | .marianSubordinateParticipatedCooperation => 1
    | .ministerialAndFaithfulCooperation => 2
  worshipDirectedTo := fun w e =>
    match w with
    | .divineAdorationToTrinity => e = .christRedeemerCreator
    | .specialMarianDevotion => e = .maryMotherCreature
  pa964 := adjPastoralAnchor_964
  pa965 := adjPastoralAnchor_965
  pa967 := adjPastoralAnchor_967
  pa971 := adjPastoralAnchor_971
  pa972 := adjPastoralAnchor_972
  inseparableUnionFromConceptionToCross :=
    adjPastoralAnchor_964.node.cccId = 964 ∧
    witnessMM_Union.natureOwner witnessMM_Union.humanNature = witnessMM_Trinity.son
  pilgrimageOfFaithConsentingLovinglyToVictimsImmolation :=
    adjPastoralAnchor_964.node.cccId = 964 ∧ witnessMM_Freedom.freeConsent = true
  givenAtCrossAsMotherToDisciple := adjPastoralAnchor_964.node.cccId = 964
  aidedChurchBeginningsWithApostlesAndWomen := adjPastoralAnchor_965.node.cccId = 965
  upperRoomPrayerForOvershadowingSpirit :=
    adjPastoralAnchor_965.node.cccId = 965 ∧
    witnessMM_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  completeAdherenceToFatherSonAndSpiritPromptings :=
    adjPastoralAnchor_967.node.cccId = 967 ∧ witnessMM_Trinity.father ≠ witnessMM_Trinity.son
  preeminentUniqueMemberAndTypusOfChurch := adjPastoralAnchor_967.node.cccId = 967
  allGenerationsCallBlessedAndIntrinsicToWorship := adjPastoralAnchor_971.node.cccId = 971
  faithfulFlyToProtectionInDangersAndNeeds :=
    adjPastoralAnchor_971.node.cccId = 971 ∧
    MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠ .motherOfGod
  devotionFostersEqualAdorationOfFatherSonSpirit :=
    ChristianWorshipMode.divineAdorationToTrinity ≠ .specialMarianDevotion
  liturgicalFeastsAndRosaryGospelEpitomeExpressDevotion :=
    witnessMM_FeastEucharistCfg.isValid = true
  contemplatedMysteryOfPilgrimAndHomelandChurch := adjPastoralAnchor_972.node.cccId = 972
  awaitedInTrinityAndSaintsGloryAsLordAndOwnMother :=
    adjPastoralAnchor_972.node.cccId = 972 ∧
    witnessMM_Eschatology.newHeavensAndNewEarth = true
  eschatologicalImageAndBeginningOfPerfectedChurch :=
    witnessMM_Eschatology.bodilyResurrectionAllDead = true
  shinesAsCertainHopeAndComfortToPilgrims := adjPastoralAnchor_972.node.cccId = 972
  charityCooperatedInBirthOfBelieversInChurch :=
    witnessMM_GraceLife.charity = true ∧ witnessMM_Ecclesial.isCanonical = true
  immaculatelyPreservedFromOriginalSinStain := witnessMM_Union.humanSpec.likeUsExceptSin = true
  immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful :=
    witnessMM_OrdinaryOriginalSin.transmittedByPropagation = true ∧
    witnessMM_Union.humanSpec.likeUsExceptSin = true
  earthlyLifeCompletedTakenUpBodyAndSoul := witnessMM_Eschatology.soulReunitedWithOwnBody = true
  exaltedAsQueenConformedToConquerorSon := witnessMM_Union.humanSpec.trueCorporealFlesh = true
  dormitionByzantineTroparionLiturgicalWitness :=
    witnessMM_FeastEucharistCfg.isLicit = true
  obedientFaithHopeCharityRestoringSupernaturalLife :=
    witnessMM_GraceLife.isActive = true ∧ witnessMM_GraceLife.faith = true
  motherInOrderOfGrace :=
    witnessMM_Cooperation.isAuthenticMerit = true ∧ witnessMM_Ecclesial.isCanonical = true
  uninterruptedMotherhoodFromConsentToFulfillment :=
    witnessMM_Freedom.cooperatingWithGrace = true ∧
    witnessMM_Eschatology.particularAppliesToImmortalSoulAtDeath = true
  heavenlyManifoldIntercessionBringsSalvationGifts :=
    MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠ .motherOfTheChurch ∧
    witnessMM_GraceLife.charity = true
  salutaryInfluenceDrawsAllPowerFromChristMerits :=
    witnessMM_MediationBridge.predicate.isProperlyPurified = true
  neitherObscuresNorDiminishesUniqueMediation :=
    MediationMode.christUniquePrimaryMediation ≠ .marianSubordinateParticipatedCooperation
  priesthoodAndOneGoodnessSharedSubordinately :=
    witnessMM_MinisterialShare.role = .priest
  annunciationFiatCollaboratesWithWholeWork :=
    witnessMM_Freedom.freeConsent = true ∧ adjPastoralAnchor_964.node.cccId = 964
  motherWhereverChristIsSaviorAndHead :=
    witnessMM_Ecclesial.isCanonical = true ∧
    MarianEcclesialTitle.motherOfChristsMembers ≠ .motherOfTheChurch
  cpg15NewEveCredalConfession :=
    MarianEcclesialTitle.motherOfGod ≠ .motherOfTheChurch ∧
    witnessMM_Trinity.father ≠ witnessMM_Trinity.son

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Constructive witness proving `CanonicalMaryMotherOfChurchBody witnessMaryMotherOfChurchModel`
is inhabited with zero gaps and zero custom axioms.
-/
theorem witnessMaryMotherOfChurchBody :
    CanonicalMaryMotherOfChurchBody witnessMaryMotherOfChurchModel where
  christologyEcclesialAndAssumption :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun t => by cases t <;> intro h <;> cases h),
     (fun t1 t2 hne => by cases t1 <;> cases t2 <;> simp [witnessMaryMotherOfChurchModel] at hne ⊢),
     ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl⟩
  graceCooperationAndSubordinateMediation :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨(by intro h; cases h), rfl⟩,
     rfl, Or.inl rfl, Or.inr rfl, trivial, (by intro h; cases h),
     rfl, rfl, rfl,
     (fun e he hsole => by
       rcases he with h1 | h2
       · rw [h1] at hsole; cases hsole
       · rw [h2] at hsole; cases hsole),
     Or.inl rfl, Or.inr rfl, rfl, rfl,
     rfl, (by intro h; cases h), rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     (fun m1 m2 hne => by cases m1 <;> cases m2 <;> simp [witnessMaryMotherOfChurchModel] at hne ⊢)⟩
  trinitarianAdorationVsMarianDevotion :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     canonicalHypostasis_distinct.2.2, rfl, rfl, rfl,
     (fun e he hlat => by
       rcases he with h1 | h2
       · rw [h1] at hlat; cases hlat
       · rw [h2] at hlat; cases hlat),
     rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩,
     ⟨rfl, canonicalHypostasis_distinct.1⟩, rfl, rfl,
     ⟨rfl, (by intro h; cases h)⟩, (by intro h; cases h), rfl, rfl,
     ⟨rfl, rfl⟩, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1580 .. IP-1582` & `MaryMotherOfChurchInBriefPredicates` (`CCC 973..975`)
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1580` (`IP1580_AnnunciationFiatWholeWorkCollaborationBridge`). -/
theorem witnessIP1580 : IP1580_AnnunciationFiatWholeWorkCollaborationBridge
    witnessMaryMotherOfChurchModel.marianFreedom
    witnessMaryMotherOfChurchModel.inseparableUnionFromConceptionToCross
    witnessMaryMotherOfChurchModel.uninterruptedMotherhoodFromConsentToFulfillment
    witnessMaryMotherOfChurchModel.annunciationFiatCollaboratesWithWholeWork where
  annunciationAssentToFiatWholeWork := fun _ _ huni _ => ⟨rfl, huni.1⟩

/-- Concrete witness for `IP-1581` (`IP1581_UniversalSaviorHeadMysticalMotherhoodBridge`). -/
theorem witnessIP1581 : IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
    witnessMaryMotherOfChurchModel.ecclesial
    (witnessMaryMotherOfChurchModel.titleHeld .motherOfChristsMembers)
    witnessMaryMotherOfChurchModel.motherInOrderOfGrace
    witnessMaryMotherOfChurchModel.motherWhereverChristIsSaviorAndHead where
  ecclesialHeadshipToUniversalMaternity := fun hec _ htit _ => ⟨hec, htit⟩

/-- Concrete witness for `IP-1582` (`IP1582_CPG15NewEveCredalConfessionBridge`). -/
theorem witnessIP1582 : IP1582_CPG15NewEveCredalConfessionBridge
    (witnessMaryMotherOfChurchModel.titleHeld .motherOfGod)
    (witnessMaryMotherOfChurchModel.titleHeld .motherOfTheChurch)
    witnessMaryMotherOfChurchModel.heavenlyManifoldIntercessionBringsSalvationGifts
    witnessMaryMotherOfChurchModel.cpg15NewEveCredalConfession where
  titlesAndIntercessionToCPG15NewEve := fun htheo _ _ =>
    ⟨htheo, canonicalHypostasis_distinct.1⟩

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Constructive instantiation of `MaryMotherOfChurchInBriefPredicates witnessMaryMotherOfChurchModel`
via `body_entails_maryMotherOfChurch_inBrief` consuming `witnessMaryMotherOfChurchBody`
and `witnessIP1580 .. witnessIP1582` (with `InBrief974` remaining strictly bridge-free).
-/
theorem witnessMaryMotherOfChurchInBrief :
    MaryMotherOfChurchInBriefPredicates witnessMaryMotherOfChurchModel :=
  body_entails_maryMotherOfChurch_inBrief
    witnessMaryMotherOfChurchModel
    witnessMaryMotherOfChurchBody
    witnessIP1580
    witnessIP1581
    witnessIP1582

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
Verified application of adjudicated non-additive mediation, Trinitarian adoration vs.
Marian devotion, *Theotokos* Christology, immaculate preservation, `5`-anchor
`R4_PASTORAL` alignment, direct zero-bridge `InBrief974`, and `BlindA ↔ Canonical`
equivalence on `witnessMaryMotherOfChurchModel`.
-/
theorem witness_maryMotherOfChurch_guardrails_and_blindA_hold :
    (witnessMaryMotherOfChurchModel.christRedeemerEntity ≠
       witnessMaryMotherOfChurchModel.maryCreatureEntity ∧
     ¬ witnessMaryMotherOfChurchModel.isSoleAutonomousMediator
         witnessMaryMotherOfChurchModel.maryCreatureEntity ∧
     ¬ witnessMaryMotherOfChurchModel.worshipDirectedTo
         .divineAdorationToTrinity witnessMaryMotherOfChurchModel.maryCreatureEntity ∧
     ({ witnessMaryMotherOfChurchModel.marianFeastEucharistCfg with
        minister :=
          { witnessMaryMotherOfChurchModel.marianFeastEucharistCfg.minister with
            isInStateOfGrace := false } }).isValid = true) ∧
    (witnessMaryMotherOfChurchModel.ordinaryOriginalSin.sinMode = .contractedOriginalState ∧
     witnessMaryMotherOfChurchModel.eschatology.bodilyResurrectionAllDead = true) ∧
    adjMaryPastoralAnchors.map (fun pa => pa.node.cccId) = [964, 965, 967, 971, 972] ∧
    InBrief974 witnessMaryMotherOfChurchModel ∧
    (InBrief973 witnessMaryMotherOfChurchModel ↔
      FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.InBrief973
        (toBlindADoctrine witnessMaryMotherOfChurchModel witnessMaryMotherOfChurchBody)) := by
  have hmed := adjudicated_mary_mediation_worship_and_christology
    witnessMaryMotherOfChurchModel witnessMaryMotherOfChurchBody false
  have himm := adjudicated_mary_immaculate_and_assumption_coherence
    witnessMaryMotherOfChurchModel witnessMaryMotherOfChurchBody
  have hpa := adjudicated_mary_pastoral_anchors_verified
  have hiff := canonical_inBrief_iff_blindA
    witnessMaryMotherOfChurchModel witnessMaryMotherOfChurchBody
  exact
    ⟨⟨hmed.1.1, hmed.1.2.2.2.1, hmed.2.2.2.1, hmed.2.2.2.2.2.2.2⟩,
     ⟨himm.1, himm.2.2.2.2.2.1⟩,
     hpa.2.1,
     body_directly_entails_inBrief974 witnessMaryMotherOfChurchModel witnessMaryMotherOfChurchBody,
     hiff.1⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1580 .. WIT-1582`)
-/

/--
Constructive non-triviality witness proving pairwise distinctness across analogical
Redeemer/Mary/member entities, Christological natures, Trinitarian hypostases,
ecclesial communities, five Marian titles, three mediation modes, worship modes,
and sin/judgment classifications (`CCC 963..972`).
@non_trivial_witness id=WIT-1580 ccc_id=970 span=0..743 register=R1_ONTOLOGY
-/
theorem witnessMaryMotherOfChurch_distinct_carriers_and_titles :
    witnessMaryMotherOfChurchModel.christRedeemerEntity ≠
      witnessMaryMotherOfChurchModel.maryCreatureEntity ∧
    witnessMaryMotherOfChurchModel.maryCreatureEntity ≠
      witnessMaryMotherOfChurchModel.faithfulCreatureEntity ∧
    witnessMaryMotherOfChurchModel.christology.divineNature ≠
      witnessMaryMotherOfChurchModel.christology.humanNature ∧
    witnessMaryMotherOfChurchModel.trinity.father ≠
      witnessMaryMotherOfChurchModel.trinity.son ∧
    witnessMaryMotherOfChurchModel.trinity.son ≠
      witnessMaryMotherOfChurchModel.trinity.holySpirit ∧
    witnessMaryMotherOfChurchModel.ecclesial.catholicChurch ≠
      witnessMaryMotherOfChurchModel.ecclesial.separatedCommunity ∧
    witnessMaryMotherOfChurchModel.titleWitness .motherOfGod ≠
      witnessMaryMotherOfChurchModel.titleWitness .motherOfTheChurch ∧
    witnessMaryMotherOfChurchModel.titleWitness .motherOfChristsMembers ≠
      witnessMaryMotherOfChurchModel.titleWitness .advocateHelperBenefactressMediatrix ∧
    witnessMaryMotherOfChurchModel.mediationModeWitness .christUniquePrimaryMediation ≠
      witnessMaryMotherOfChurchModel.mediationModeWitness .marianSubordinateParticipatedCooperation ∧
    ChristianWorshipMode.divineAdorationToTrinity ≠ .specialMarianDevotion ∧
    witnessMaryMotherOfChurchModel.ordinaryOriginalSin.sinMode ≠ .committedPersonalAct ∧
    witnessMaryMotherOfChurchModel.eschatology.particularTiming ≠
      witnessMaryMotherOfChurchModel.eschatology.generalTiming := by
  refine ⟨?_, ?_, witnessMM_Union.twoDistinctNatures,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|Entity| >= 2`, `|Nature| >= 2`,
`|MarianEcclesialTitle| >= 2`, `|MediationMode| >= 2`, `adjMaryNodes.length ≥ 2`)
proving `CanonicalMaryMotherOfChurchBody` and `MaryMotherOfChurchInBriefPredicates`
hold simultaneously.
@non_trivial_witness id=WIT-1581 ccc_id=963 span=0..490 register=R1_ONTOLOGY
-/
theorem witnessMaryMotherOfChurch_joint_satisfiability_nontrivial :
    ∃ (e1 e2 : witnessMaryMotherOfChurchModel.analogical.Entity)
      (n1 n2 : witnessMaryMotherOfChurchModel.christology.Nature)
      (t1 t2 : MarianEcclesialTitle)
      (m1 m2 : MediationMode),
      e1 ≠ e2 ∧ n1 ≠ n2 ∧ t1 ≠ t2 ∧ m1 ≠ m2 ∧
      adjMaryNodes.length ≥ 2 ∧
      CanonicalMaryMotherOfChurchBody witnessMaryMotherOfChurchModel ∧
      MaryMotherOfChurchInBriefPredicates witnessMaryMotherOfChurchModel := by
  refine ⟨.christRedeemerCreator, .maryMotherCreature,
    .divineNature, .humanNature,
    .motherOfGod, .motherOfTheChurch,
    .christUniquePrimaryMediation, .marianSubordinateParticipatedCooperation,
    ?_, ?_, ?_, ?_, ?_,
    witnessMaryMotherOfChurchBody, witnessMaryMotherOfChurchInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [adjudicated_inBriefBlock_B30_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and liturgical non-collapse witness proving pairwise distinct IDs
across all five `R4_PASTORAL` anchors (`964, 965, 967, 971, 972`), strict list length
(`adjMaryPastoralAnchors.length ≥ 2`), and distinct pastoral genres.
@non_trivial_witness id=WIT-1582 ccc_id=964 span=0..805 register=R4_PASTORAL
-/
theorem witnessMaryMotherOfChurch_pastoral_anchors_distinct :
    witnessMaryMotherOfChurchModel.pa964.node.cccId ≠
      witnessMaryMotherOfChurchModel.pa965.node.cccId ∧
    witnessMaryMotherOfChurchModel.pa965.node.cccId ≠
      witnessMaryMotherOfChurchModel.pa967.node.cccId ∧
    witnessMaryMotherOfChurchModel.pa967.node.cccId ≠
      witnessMaryMotherOfChurchModel.pa971.node.cccId ∧
    witnessMaryMotherOfChurchModel.pa971.node.cccId ≠
      witnessMaryMotherOfChurchModel.pa972.node.cccId ∧
    adjMaryPastoralAnchors.length ≥ 2 ∧
    MarianPastoralGenre.calvaryFaithPilgrimage ≠ .eschatologicalSignOfHope ∧
    witnessMaryMotherOfChurchModel.marianFeastEucharistCfg.isValid = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, (by intro h; cases h), rfl⟩
  rw [adjudicated_mary_pastoral_anchors_verified.1]
  exact Nat.le_of_ble_eq_true rfl

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1580 .. IP-1582` Withheld)
Prove `CanonicalMaryMotherOfChurchBody`, pure zero-bridge `InBrief974`, and direct
Body cores (`973_core, 975_core`) hold while bridged `InBrief973` and `InBrief975`
fail when `IP-1580 .. IP-1582` are withheld.
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1580` and `IP-1581` (`CCC 973`). -/
def countermodelMM_Unbridged973 : CanonicalMaryMotherOfChurchModel :=
  { witnessMaryMotherOfChurchModel with
    annunciationFiatCollaboratesWithWholeWork := False
    motherWhereverChristIsSaviorAndHead := False }

/-- `countermodelMM_Unbridged973` satisfies Body, zero-bridge `InBrief974`, and `InBrief975` while falsifying `InBrief973`. -/
theorem countermodel_maryMotherOfChurch_973_isolated :
    CanonicalMaryMotherOfChurchBody countermodelMM_Unbridged973 ∧
    InBrief974 countermodelMM_Unbridged973 ∧
    InBrief975 countermodelMM_Unbridged973 ∧
    ¬ InBrief973 countermodelMM_Unbridged973 := by
  have hb : CanonicalMaryMotherOfChurchBody countermodelMM_Unbridged973 :=
    { witnessMaryMotherOfChurchBody with }
  refine ⟨hb,
    body_directly_entails_inBrief974 countermodelMM_Unbridged973 hb,
    body_entails_inBrief975 countermodelMM_Unbridged973 hb witnessIP1582,
    ?_⟩
  intro h973
  exact h973.2.2.2.1

/-- Partial unbridged countermodel withholding solely `IP-1582` (`CCC 975`). -/
def countermodelMM_Unbridged975 : CanonicalMaryMotherOfChurchModel :=
  { witnessMaryMotherOfChurchModel with
    cpg15NewEveCredalConfession := False }

/-- `countermodelMM_Unbridged975` satisfies Body, `InBrief973`, and zero-bridge `InBrief974` while falsifying `InBrief975`. -/
theorem countermodel_maryMotherOfChurch_975_isolated :
    CanonicalMaryMotherOfChurchBody countermodelMM_Unbridged975 ∧
    InBrief973 countermodelMM_Unbridged975 ∧
    InBrief974 countermodelMM_Unbridged975 ∧
    ¬ InBrief975 countermodelMM_Unbridged975 := by
  have hb : CanonicalMaryMotherOfChurchBody countermodelMM_Unbridged975 :=
    { witnessMaryMotherOfChurchBody with }
  refine ⟨hb,
    body_entails_inBrief973 countermodelMM_Unbridged975 hb witnessIP1580 witnessIP1581,
    body_directly_entails_inBrief974 countermodelMM_Unbridged975 hb,
    ?_⟩
  intro h975
  exact h975.2.2.2.2

/-- Master unbridged countermodel withholding all three bridge targets (`IP-1580 .. IP-1582`). -/
def countermodelMM_UnbridgedAll : CanonicalMaryMotherOfChurchModel :=
  { witnessMaryMotherOfChurchModel with
    annunciationFiatCollaboratesWithWholeWork := False
    motherWhereverChristIsSaviorAndHead := False
    cpg15NewEveCredalConfession := False }

/-- `countermodelMM_UnbridgedAll` still satisfies every Body law in `CanonicalMaryMotherOfChurchBody`. -/
theorem countermodelMM_UnbridgedAll_satisfies_body :
    CanonicalMaryMotherOfChurchBody countermodelMM_UnbridgedAll :=
  { witnessMaryMotherOfChurchBody with }

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelMM_UnbridgedAll` satisfies
`CanonicalMaryMotherOfChurchBody`, direct zero-bridge `InBrief974`, and both
direct cores (`973_core, 975_core`), while falsifying `InBrief973`, `InBrief975`,
and `MaryMotherOfChurchInBriefPredicates`.
-/
theorem countermodel_maryMotherOfChurch_unbridged_inBrief_separation :
    CanonicalMaryMotherOfChurchBody countermodelMM_UnbridgedAll ∧
    InBrief974 countermodelMM_UnbridgedAll ∧
    (countermodelMM_UnbridgedAll.inseparableUnionFromConceptionToCross ∧
     countermodelMM_UnbridgedAll.uninterruptedMotherhoodFromConsentToFulfillment ∧
     countermodelMM_UnbridgedAll.titleHeld .motherOfChristsMembers) ∧
    (countermodelMM_UnbridgedAll.titleHeld .motherOfGod ∧
     countermodelMM_UnbridgedAll.titleHeld .motherOfTheChurch ∧
     countermodelMM_UnbridgedAll.titleHeld .motherOfChristsMembers ∧
     countermodelMM_UnbridgedAll.heavenlyManifoldIntercessionBringsSalvationGifts) ∧
    ¬ InBrief973 countermodelMM_UnbridgedAll ∧
    ¬ InBrief975 countermodelMM_UnbridgedAll ∧
    ¬ MaryMotherOfChurchInBriefPredicates countermodelMM_UnbridgedAll := by
  have hb := countermodelMM_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief974 countermodelMM_UnbridgedAll hb,
    body_directly_entails_inBrief973_core countermodelMM_UnbridgedAll hb,
    body_directly_entails_inBrief975_core countermodelMM_UnbridgedAll hb,
    ?_, ?_, ?_⟩
  · intro h73; exact h73.2.2.2.1
  · intro h75; exact h75.2.2.2.2
  · intro hbun; exact hbun.ib973.2.2.2.1

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Proves all three implicit bridge structures (`IP-1580 .. IP-1582`) are strictly
uninhabitable on `countermodelMM_UnbridgedAll`.
-/
theorem countermodel_maryMotherOfChurch_bridges_uninhabitable :
    ¬ IP1580_AnnunciationFiatWholeWorkCollaborationBridge
        countermodelMM_UnbridgedAll.marianFreedom
        countermodelMM_UnbridgedAll.inseparableUnionFromConceptionToCross
        countermodelMM_UnbridgedAll.uninterruptedMotherhoodFromConsentToFulfillment
        countermodelMM_UnbridgedAll.annunciationFiatCollaboratesWithWholeWork ∧
    ¬ IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
        countermodelMM_UnbridgedAll.ecclesial
        (countermodelMM_UnbridgedAll.titleHeld .motherOfChristsMembers)
        countermodelMM_UnbridgedAll.motherInOrderOfGrace
        countermodelMM_UnbridgedAll.motherWhereverChristIsSaviorAndHead ∧
    ¬ IP1582_CPG15NewEveCredalConfessionBridge
        (countermodelMM_UnbridgedAll.titleHeld .motherOfGod)
        (countermodelMM_UnbridgedAll.titleHeld .motherOfTheChurch)
        countermodelMM_UnbridgedAll.heavenlyManifoldIntercessionBringsSalvationGifts
        countermodelMM_UnbridgedAll.cpg15NewEveCredalConfession := by
  have hb := countermodelMM_UnbridgedAll_satisfies_body
  have hc73 := body_directly_entails_inBrief973_core countermodelMM_UnbridgedAll hb
  have hc75 := body_directly_entails_inBrief975_core countermodelMM_UnbridgedAll hb
  have hca := hb.christologyEcclesialAndAssumption
  have hgr := hb.graceCooperationAndSubordinateMediation
  refine ⟨?_, ?_, ?_⟩
  · intro hip0
    exact hip0.annunciationAssentToFiatWholeWork
      hgr.2.2.2.2.1 hgr.2.2.2.2.2.1 hc73.1 hc73.2.1
  · intro hip1
    exact hip1.ecclesialHeadshipToUniversalMaternity
      hca.2.2.2.2.2.1 hca.2.2.2.2.2.2.1 hc73.2.2 hgr.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip2
    exact hip2.titlesAndIntercessionToCPG15NewEve
      hc75.1 hc75.2.1 hc75.2.2.2

end FormalCCC.Models.Pillar1.MaryMotherOfChurch
