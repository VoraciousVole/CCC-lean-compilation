import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.VirginBirth
import FormalCCC.BlindB.Pillar1.VirginBirth
import FormalCCC.ImplicitPremises.Pillar1.VirginBirth
import FormalCCC.Adjudicated.Pillar1.VirginBirth

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1340 .. IP-1344`),
and Unbridged *In Brief* Countermodels for `P1_17_VirginBirth`
(`CCC 484..511`, Tier 1, `inBriefBlock_15` / `B15`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.VirginBirth`:
   - `CanonicalVirginBirthModel` (`witnessVirginBirthModel`)
   - `CanonicalVirginBirthBody` (`witnessVirginBirthBody`)
   - `VirginBirthInBriefPredicates` (`witnessVirginBirthInBrief`, derived via
     `body_entails_virginBirth_inBrief` consuming `witnessIP1340 .. witnessIP1344`)
2. Instantiates all five uncovered implicit bridges `IP-1340 .. IP-1344` from
   `FormalCCC.ImplicitPremises.Pillar1.VirginBirth`.
3. Exports positive non-triviality witness theorems (`WIT-1340 .. WIT-1342`) proving
   multi-element separation across maternal subjects, paternal origins, filial scopes,
   Christological natures, Trinitarian hypostases, virginal stages, Old Covenant figures,
   deontic acts, sacramental rebirth, and `adjVirginBirthNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelVirginBirthUnbridged508`,
   `countermodelVirginBirthUnbridgedAll`) proving `CanonicalVirginBirthBody`, direct
   `InBrief509`, and direct cores (`508_core, 510_core, 511_core`) remain satisfied
   while bridged `InBrief508, InBrief510, InBrief511` fail when `IP-1340 .. IP-1344`
   are withheld.
-/

namespace FormalCCC.Models.Pillar1.VirginBirth

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.VirginBirth
open FormalCCC.BlindA.Pillar1.VirginBirth
  (ChristAnointingWitnessStage MarianVirginalStage VirginalFittingnessAxis)
open FormalCCC.BlindB.Pillar1.VirginBirth
  (OldCovenantMarianFigure MarianGracePrivilege PerpetualVirginityPhase
   VirginBirthFittingnessAxis)
open FormalCCC.Adjudicated.Pillar1.VirginBirth

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 484..507`)
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
-/

/-- Two-element maternal subject carrier separating Mary from the other Mary (`CCC 500`). -/
inductive WitnessHumanMotherSubject where
  | maryMotherOfJesus
  | otherMaryMotherOfJames
  deriving DecidableEq, Repr, BEq

/-- Two-element paternal principle separating the eternal Father from earthly seed (`CCC 496, 503`). -/
inductive WitnessPaternalPrinciple where
  | eternalDivineFather
  | earthlyHumanSeed
  deriving DecidableEq, Repr, BEq

/-- Two-element filial scope separating Jesus' unique biological sonship from spiritual brethren (`CCC 501`). -/
inductive WitnessMaternalFilialScope where
  | uniqueBiologicalSonJesus
  | spiritualFaithfulBrethren
  deriving DecidableEq, Repr, BEq

/-- External Trinitarian operations active in the Virginal Conception mystery. -/
inductive WitnessVirginBirthOp where
  | spiritConceptionAnnunciation
  | immaculatePreservation
  | baptismalRegeneration
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier distinguishing the Catholic Church from separated bodies (`CCC 507`). -/
inductive WitnessVirginBirthCommunity where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

private def vbOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem vbOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ vbOriginOpposed h h := by
  cases h <;>
    simp [vbOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem vbOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : vbOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [vbOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal, infinite, simple Creator profile for the Word (`CCC 484, 495`). -/
def witnessVBCreator : CreatorDomain :=
  { label := "EternalWordLogos"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Sinless assumed human nature profile (`CCC 484, 495`). -/
def witnessVBChristCreature : CreatureDomain :=
  { label := "SinlessAssumedHumanity"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

/-- Ordinary fallen Adamic creature profile (`CCC 491`). -/
def witnessVBFallenCreature : CreatureDomain :=
  { label := "OrdinaryAdamicNature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 485, 495, 503`). -/
def witnessVBTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessVirginBirthOp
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
  opposedByOrigin := vbOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (vbOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (vbOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Chalcedonian Hypostatic Union for the Son conceived of Mary (`CCC 484, 495`). -/
def witnessVBUnion : HypostaticUnion where
  trinity := witnessVBTrinity
  divineSpec :=
    { creator := witnessVBCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessVBChristCreature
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

/-- Ordinary Adamic propagation baseline contrasted with Immaculate Conception (`CCC 491`). -/
def witnessOrdinaryFallenTransmission : OriginalSinTransmission where
  humanNature :=
    { creatureProfile := witnessVBFallenCreature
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

/-- Prevenient and full sanctifying grace bestowed upon Mary (`CCC 490..492`). -/
def witnessMarianGrace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

/-- Active Marian supernatural life in faith, hope, and charity (`CCC 490, 493`). -/
def witnessMarianSupernaturalLife : SupernaturalLife where
  grace := witnessMarianGrace
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Authentic uncoerced human freedom cooperating with grace (`CCC 488, 490, 494`). -/
def witnessMarianFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Authentic graced merit cooperation in Mary's consent (`CCC 490, 494`). -/
def witnessMarianCooperation : GraceFreeWillCooperation where
  grace := witnessMarianGrace
  freedom := witnessMarianFreedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

/-- Ordered voluntary intention of Mary's Annunciation fiat (`CCC 494`). -/
def witnessFiatIntention : VoluntaryIntention where
  isDeliberate := true
  primaryEnd :=
    { targetLabel := "fulfillDivineWordAsHandmaid"
      conformsToTrueGood := true
      orderedToUltimateEnd := true
      isIntrinsicallyEvil := false }
  secondaryEnds := []
  directedToEcclesialAct := true

/-- Integrally good `MoralAct` of Marian fiat obedience evaluating `.morallyGood` (`CCC 494`). -/
def witnessFiatObedienceAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "faithfulAnnunciationConsent"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention := { voluntary := witnessFiatIntention }
  circumstances := []

/-- Contrasting intrinsically disordered `MoralAct` of Eve's disbelief evaluating `.morallyEvil` (`CCC 494`). -/
def witnessEveDisbeliefAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := "disbeliefInDivinePromise"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "distrustWordOfGod"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/-- Canonical Ecclesial Communion witnessing Virgin Mother Church (`CCC 507`). -/
def witnessVBEcclesial : EcclesialCommunion where
  Community := WitnessVirginBirthCommunity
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

/-- Valid Baptismal rebirth configuration with Trinitarian invocation (`CCC 505, 507`). -/
def witnessVBBaptismCfg : SacramentalConfig where
  sacrament := .baptism
  matter := { kind := .baptism, isProperMatter := true, physicalSign := "naturalWater" }
  form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
  minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "baptismalNewCreationRebirth"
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
### 2. Constructive Instantiation of `CanonicalVirginBirthModel` & `CanonicalVirginBirthBody`
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=488 span=0..577 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalVirginBirthModel` instantiating multi-element
maternal/paternal/filial carriers, `HypostaticUnion`, `OriginalSinTransmission`,
`GraceFreeWillCooperation`, deontic acts, `EcclesialCommunion`, `SacramentalConfig`,
the `R4_PASTORAL` anchor (`489`), and bridged *In Brief* propositions (`508, 510, 511`).
-/
def witnessVirginBirthModel : CanonicalVirginBirthModel where
  HumanMotherSubject := WitnessHumanMotherSubject
  maryVirginMother := .maryMotherOfJesus
  otherMaryMotherOfJames := .otherMaryMotherOfJames
  PaternalPrinciple := WitnessPaternalPrinciple
  eternalDivineFather := .eternalDivineFather
  earthlyHumanSeed := .earthlyHumanSeed
  MaternalFilialScope := WitnessMaternalFilialScope
  uniqueBiologicalSonJesus := .uniqueBiologicalSonJesus
  spiritualFaithfulBrethren := .spiritualFaithfulBrethren
  trinity := witnessVBTrinity
  union := witnessVBUnion
  ordinaryFallenTransmission := witnessOrdinaryFallenTransmission
  marianGrace := witnessMarianGrace
  marianSupernaturalLife := witnessMarianSupernaturalLife
  marianFreedom := witnessMarianFreedom
  marianCooperation := witnessMarianCooperation
  fiatIntention := witnessFiatIntention
  fiatObedienceAct := witnessFiatObedienceAct
  eveDisbeliefDisobedienceAct := witnessEveDisbeliefAct
  churchEcclesial := witnessVBEcclesial
  baptismalRebirthCfg := witnessVBBaptismCfg
  newCreationLife := witnessMarianSupernaturalLife
  pastoral489 := adjPastoralAnchor_489
  liturgical489 := adjLiturgicalAnchor_489
  typo489 := adjTypoAnchor_489
  oldCovenantFigureActive := fun f =>
    match f with
    | .evePromisedVictoriousPosterity =>
        OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠ .daughterOfZionPoorAndHumble
    | .sarahPromiseInOldAge =>
        OldCovenantMarianFigure.sarahPromiseInOldAge ≠ .daughterOfZionPoorAndHumble
    | .hannahWeakExalted =>
        OldCovenantMarianFigure.hannahWeakExalted ≠ .daughterOfZionPoorAndHumble
    | .deborahRuthJudithEsther =>
        OldCovenantMarianFigure.deborahRuthJudithEsther ≠ .daughterOfZionPoorAndHumble
    | .daughterOfZionPoorAndHumble =>
        OldCovenantMarianFigure.daughterOfZionPoorAndHumble ≠ .evePromisedVictoriousPosterity
  exaltedDaughterOfZionInauguratesNewEconomy := adjPastoralAnchor_489.node.cccId = 489
  annunciationFullnessOfTimeDeityBodily := witnessVBUnion.isCanonical = true
  conceptionPromisedByHolySpiritOvershadowing :=
    witnessVBTrinity.spirates witnessVBTrinity.father witnessVBTrinity.son witnessVBTrinity.holySpirit
  spiritMissionConjoinedAndOrderedToSon :=
    witnessVBTrinity.holySpirit ≠ witnessVBTrinity.son
  spiritSanctifiesAndFecundatesMarysWomb := witnessVBUnion.humanSpec.trueCorporealFlesh = true
  anointingManifestedTo := fun s =>
    match s with
    | .bethlehemShepherds => ChristAnointingWitnessStage.bethlehemShepherds ≠ .apostolicDisciples
    | .easternMagi => ChristAnointingWitnessStage.easternMagi ≠ .apostolicDisciples
    | .johnTheBaptist => ChristAnointingWitnessStage.johnTheBaptist ≠ .apostolicDisciples
    | .apostolicDisciples => ChristAnointingWitnessStage.apostolicDisciples ≠ .bethlehemShepherds
  anointedMessiahFromFirstHumanInstant := witnessVBUnion.humanSpec.isCanonical = true
  progressiveManifestationThroughMinistry :=
    ChristAnointingWitnessStage.bethlehemShepherds ≠ ChristAnointingWitnessStage.easternMagi
  marianFaithGroundedInAndIlluminatesChristology :=
    witnessVBUnion.divineSpec.isCanonical = true
  eternallyChosenDavidicVirginOfNazareth :=
    WitnessHumanMotherSubject.maryMotherOfJesus ≠ WitnessHumanMotherSubject.otherMaryMotherOfJames
  maternalAssentWilledForLifeLikeEveInDeath := witnessMarianFreedom.freeConsent = true
  prevenientGraceEnablesFreeAssent := witnessMarianGrace.sanctifyingGrace = true
  marianPrivilegeActive := fun p =>
    match p with
    | .prevenientGraceForFreeAssent => witnessMarianGrace.gratuitouslyGiven = true
    | .immaculateConceptionImmunity => witnessOrdinaryFallenTransmission.isCanonical = true
    | .christocentricExaltedRedemption => witnessVBUnion.divineSpec.consubstantialWithFather = true
    | .panagiaLifelongSinlessness => witnessMarianSupernaturalLife.isActive = true
  maryImmuneFromOriginalSinFromFirstInstant :=
    witnessOrdinaryFallenTransmission.deprivedOfOriginalHolinessAndJustice = true
  exaltedRedemptionWhollyFromSonsMerits := witnessVBUnion.divineSpec.isCanonical = true
  chosenInChristBeforeFoundationInLove := witnessMarianGrace.indwellingTrinity = true
  panagiaSpiritFashionedNewCreatureLifelongSinless := witnessMarianSupernaturalLife.isActive = true
  fiatObedienceWithGodNothingImpossible := witnessFiatObedienceAct.isIntegralGood = true
  wholeheartedSelfGiftServingRedemptionUnderChrist :=
    witnessFiatObedienceAct.evaluateObjective = .morallyGood
  irenaeusCauseOfSalvationUntiesEvesKnot :=
    witnessFiatObedienceAct.evaluateObjective ≠ witnessEveDisbeliefAct.evaluateObjective
  newEveMotherOfLivingLifeThroughMary :=
    WitnessMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren
  elizabethAcclaimsMotherOfMyLord := witnessVBUnion.natureOwner witnessVBUnion.humanNature = witnessVBTrinity.son
  conceivedSonIsEternalSecondTrinityPerson :=
    witnessVBTrinity.son ≠ witnessVBTrinity.father ∧
    witnessVBTrinity.ousiaOf witnessVBTrinity.son = witnessVBTrinity.godOusia
  maryTrulyMotherOfGodTheotokos :=
    witnessVBUnion.natureOwner witnessVBUnion.divineNature = witnessVBTrinity.son ∧
    witnessVBUnion.natureOwner witnessVBUnion.humanNature = witnessVBTrinity.son
  conceivedSolelyBySpiritWithoutHumanSeed :=
    WitnessPaternalPrinciple.eternalDivineFather ≠ WitnessPaternalPrinciple.earthlyHumanSeed
  trueDavidicFleshAndDivineSonshipSign := witnessVBUnion.humanSpec.trueCorporealFlesh = true
  surpassesHumanCapacityFulfillingIsaiahSign := witnessVBUnion.divineSpec.isCanonical = true
  resistsMythThesisViaUnbelieverOpposition := witnessVBUnion.humanSpec.composition.hasMaterialBody = true
  nexusMysteriorumIncarnationToPaschaAccessibleToFaith := witnessVBUnion.isCanonical = true
  ignatiusThreeHiddenMysteriesInSilence := witnessVBTrinity.father ≠ witnessVBTrinity.son
  virginalStagePreserved := fun s =>
    match s with
    | .antePartumConception => MarianVirginalStage.antePartumConception ≠ .postPartumPerpetual
    | .inPartuBirthSanctified => MarianVirginalStage.inPartuBirthSanctified ≠ .postPartumPerpetual
    | .postPartumPerpetual => MarianVirginalStage.postPartumPerpetual ≠ .antePartumConception
  birthSanctifiedNotDiminishedVirginalIntegrity :=
    PerpetualVirginityPhase.antePartumConceivedBySpirit ≠ .inPartuSanctifiedIntegrity
  liturgyCelebratesAeiparthenos :=
    PerpetualVirginityPhase.inPartuSanctifiedIntegrity ≠ .postPartumEverVirginAeiparthenos
  scripturalBrethrenDenoteCloseRelationsNotOtherChildren :=
    WitnessHumanMotherSubject.maryMotherOfJesus ≠ WitnessHumanMotherSubject.otherMaryMotherOfJames
  jamesAndJosephSonsOfOtherMary :=
    WitnessHumanMotherSubject.otherMaryMotherOfJames ≠ WitnessHumanMotherSubject.maryMotherOfJesus
  jesusSoleBiologicalSonYetUniversalSpiritualMother :=
    WitnessMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren
  spiritualMotherhoodCooperatingInFormation := witnessMarianCooperation.isAuthenticMerit = true
  dualFittingnessAxisDiscerned := fun ax =>
    match ax with
    | .christPersonAndSavingMission =>
        VirginalFittingnessAxis.christPersonAndSavingMission ≠ .marianWelcomeForHumanity
    | .marianWelcomeForHumanity =>
        VirginalFittingnessAxis.marianWelcomeForHumanity ≠ .christPersonAndSavingMission
  salvificAxisActive := fun sa =>
    match sa with
    | .absoluteDivineFatherhoodInitiative =>
        VirginBirthFittingnessAxis.absoluteDivineFatherhoodInitiative ≠ .virginMotherEcclesialArchetype
    | .newAdamSpiritFilledHeadship =>
        VirginBirthFittingnessAxis.newAdamSpiritFilledHeadship ≠ .virginMotherEcclesialArchetype
    | .virginalAdoptionAndSpousalVocation =>
        VirginBirthFittingnessAxis.virginalAdoptionAndSpousalVocation ≠ .virginMotherEcclesialArchetype
    | .undividedFaithAndSelfGift =>
        VirginBirthFittingnessAxis.undividedFaithAndSelfGift ≠ .virginMotherEcclesialArchetype
    | .virginMotherEcclesialArchetype =>
        VirginBirthFittingnessAxis.virginMotherEcclesialArchetype ≠ .absoluteDivineFatherhoodInitiative
  savingReasonsTouchChristAndMarianWelcome :=
    VirginalFittingnessAxis.christPersonAndSavingMission ≠ .marianWelcomeForHumanity
  soleDivineFatherhoodAndSonInBothNatures :=
    witnessVBTrinity.personalPropriety witnessVBTrinity.son = .filiation
  newAdamFilledWithoutMeasureImpartingGraceUponGrace := witnessMarianSupernaturalLife.isActive = true
  adoptedBirthBySpiritAndPerfectedSpousalVocation := witnessMarianSupernaturalLife.adoptedFilialStatus = true
  virginitySignsUndoubtingFaithEnablingMotherhood := witnessFiatObedienceAct.isIntegralGood = true
  augustineBlessedByFaithBeforeFlesh := witnessMarianFreedom.freeConsent = true
  maryPerfectTypeOfVirginMotherChurchBaptizing :=
    witnessVBEcclesial.isCanonical = true ∧ (evaluateSacrament witnessVBBaptismCfg).isValid = true
  chosenFromDescendantsOfEve :=
    WitnessHumanMotherSubject.maryMotherOfJesus ≠ WitnessHumanMotherSubject.otherMaryMotherOfJames ∧
    OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠ .daughterOfZionPoorAndHumble
  mostExcellentFruitOfRedemptionSC103 :=
    witnessMarianGrace.sanctifyingGrace = true ∧ witnessVBUnion.divineSpec.isCanonical = true
  augustineFivefoldGestationAndNursingVirginity :=
    MarianVirginalStage.antePartumConception ≠ .postPartumPerpetual ∧
    MarianVirginalStage.inPartuBirthSanctified ≠ .postPartumPerpetual
  wholeBeingHandmaidOfLord :=
    witnessFiatObedienceAct.evaluateObjective = .morallyGood ∧
    witnessMarianCooperation.isAuthenticMerit = true
  utteredYesInNameOfAllHumanNature :=
    witnessMarianFreedom.freeConsent = true ∧
    WitnessMaternalFilialScope.uniqueBiologicalSonJesus ≠ .spiritualFaithfulBrethren

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Constructive witness proving `CanonicalVirginBirthBody witnessVirginBirthModel` is
inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessVirginBirthBody : CanonicalVirginBirthBody witnessVirginBirthModel where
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
    ⟨rfl, rfl, rfl, adjPastoralAnchor_489.span_bounded.2,
     rfl, rfl, rfl, rfl,
     (fun fig => by cases fig <;> intro h <;> cases h),
     rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1340 .. IP-1344` & `VirginBirthInBriefPredicates` (`CCC 508..511`)
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1340` (`IP1340_EveDescendantElectionBridge`) on `witnessVirginBirthModel`. -/
theorem witnessIP1340 : IP1340_EveDescendantElectionBridge
    witnessVirginBirthModel.eternallyChosenDavidicVirginOfNazareth
    (witnessVirginBirthModel.pastoral489.node.cccId = 489 ∧
     witnessVirginBirthModel.oldCovenantFigureActive .evePromisedVictoriousPosterity)
    witnessVirginBirthModel.chosenFromDescendantsOfEve where
  davidicAndTypologicalChoiceToEvePosterity := fun h1 h2 => ⟨h1, h2.2⟩

/-- Concrete witness for `IP-1341` (`IP1341_SC103MostExcellentFruitBridge`) on `witnessVirginBirthModel`. -/
theorem witnessIP1341 : IP1341_SC103MostExcellentFruitBridge
    witnessVirginBirthModel.marianGrace
    witnessVirginBirthModel.exaltedRedemptionWhollyFromSonsMerits
    witnessVirginBirthModel.chosenInChristBeforeFoundationInLove
    witnessVirginBirthModel.mostExcellentFruitOfRedemptionSC103 where
  exaltedRedemptionToSC103LiturgicalTitle := fun h1 _ h3 _ => ⟨h1, h3⟩

/-- Concrete witness for `IP-1342` (`IP1342_AugustineSerm186GestationNursingBridge`) on `witnessVirginBirthModel`. -/
theorem witnessIP1342 : IP1342_AugustineSerm186GestationNursingBridge
    witnessVirginBirthModel.conceivedSolelyBySpiritWithoutHumanSeed
    (∀ s : MarianVirginalStage, witnessVirginBirthModel.virginalStagePreserved s)
    witnessVirginBirthModel.birthSanctifiedNotDiminishedVirginalIntegrity
    witnessVirginBirthModel.augustineFivefoldGestationAndNursingVirginity where
  perpetualVirginityToAugustineSerm186 := fun _ h2 _ =>
    ⟨h2 .antePartumConception, h2 .inPartuBirthSanctified⟩

/-- Concrete witness for `IP-1343` (`IP1343_WholeBeingHandmaidLk1_38Bridge`) on `witnessVirginBirthModel`. -/
theorem witnessIP1343 : IP1343_WholeBeingHandmaidLk1_38Bridge
    witnessVirginBirthModel.fiatObedienceAct
    witnessVirginBirthModel.virginitySignsUndoubtingFaithEnablingMotherhood
    witnessVirginBirthModel.wholeBeingHandmaidOfLord where
  fiatAndUndividedFaithToTotalHandmaid := fun h1 _ => ⟨h1, rfl⟩

/-- Concrete witness for `IP-1344` (`IP1344_AquinasRepresentativeFiatBridge`) on `witnessVirginBirthModel`. -/
theorem witnessIP1344 : IP1344_AquinasRepresentativeFiatBridge
    witnessVirginBirthModel.marianCooperation
    witnessVirginBirthModel.fiatObedienceAct
    (witnessVirginBirthModel.maternalAssentWilledForLifeLikeEveInDeath ∧
     witnessVirginBirthModel.savingReasonsTouchChristAndMarianWelcome)
    witnessVirginBirthModel.utteredYesInNameOfAllHumanNature where
  marianFiatToAquinasRepresentativeHumanNature := fun _ _ h3 =>
    ⟨h3.1, by intro h; cases h⟩

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Constructive instantiation of `VirginBirthInBriefPredicates witnessVirginBirthModel`
via `body_entails_virginBirth_inBrief` consuming `witnessVirginBirthBody` and `witnessIP1340 .. witnessIP1344`.
-/
theorem witnessVirginBirthInBrief : VirginBirthInBriefPredicates witnessVirginBirthModel :=
  body_entails_virginBirth_inBrief
    witnessVirginBirthModel
    witnessVirginBirthBody
    witnessIP1340
    witnessIP1341
    witnessIP1342
    witnessIP1343
    witnessIP1344

/--
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
Verified application of adjudicated *Theotokos*, Immaculate Conception, deontic
fiat, Baptismal character, *subsistit in*, zero-bridge `InBrief509`, and transitive
`BlindA ↔ BlindB` equivalence on `witnessVirginBirthModel`.
-/
theorem witness_virginBirth_guardrails_and_dual_blind_hold :
    (witnessVirginBirthModel.union.trinity.son ≠ witnessVirginBirthModel.union.trinity.father ∧
     witnessVirginBirthModel.union.natureOwner witnessVirginBirthModel.union.humanNature =
       witnessVirginBirthModel.union.trinity.son ∧
     witnessVirginBirthModel.maryVirginMother ≠ witnessVirginBirthModel.otherMaryMotherOfJames) ∧
    (witnessVirginBirthModel.ordinaryFallenTransmission.sinMode = .contractedOriginalState ∧
     witnessVirginBirthModel.marianCooperation.freedom.freeConsent = true) ∧
    (witnessVirginBirthModel.fiatObedienceAct.evaluateObjective = .morallyGood ∧
     witnessVirginBirthModel.eveDisbeliefDisobedienceAct.evaluateObjective = .morallyEvil ∧
     (evaluateSacrament witnessVirginBirthModel.baptismalRebirthCfg).character.indelible = true ∧
     witnessVirginBirthModel.churchEcclesial.catholicChurch ≠
       witnessVirginBirthModel.churchEcclesial.separatedCommunity) ∧
    InBrief509 witnessVirginBirthModel ∧
    ((FormalCCC.BlindA.Pillar1.VirginBirth.InBrief508
        (toBlindADoctrine witnessVirginBirthModel witnessVirginBirthBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief508
        (toBlindBSystem witnessVirginBirthModel witnessVirginBirthBody)) ∧
     (FormalCCC.BlindA.Pillar1.VirginBirth.InBrief509
        (toBlindADoctrine witnessVirginBirthModel witnessVirginBirthBody) ↔
      FormalCCC.BlindB.Pillar1.VirginBirth.InBrief509
        (toBlindBSystem witnessVirginBirthModel witnessVirginBirthBody))) := by
  have htheo := adjudicated_virginBirth_theotokos_and_anti_docetism
    witnessVirginBirthModel witnessVirginBirthBody
  have himm := adjudicated_virginBirth_immaculate_and_grace_cooperation
    witnessVirginBirthModel witnessVirginBirthBody
  have hdeo := adjudicated_virginBirth_deontic_fiat_and_ecclesial_baptism
    witnessVirginBirthModel witnessVirginBirthBody
  have hib := blinda_inBrief_iff_blindb_via_canonical
    witnessVirginBirthModel witnessVirginBirthBody
  exact
    ⟨⟨htheo.1, htheo.2.2.2.2.1, htheo.2.2.2.2.2.2.2.2.2.1⟩,
     ⟨himm.1, himm.2.2.2.2.2.2.2.1⟩,
     ⟨hdeo.1, hdeo.2.1, hdeo.2.2.2.1, hdeo.2.2.2.2.2⟩,
     body_directly_entails_inBrief509 witnessVirginBirthModel witnessVirginBirthBody,
     ⟨hib.1, hib.2.1⟩⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1340 .. WIT-1342`)
-/

/--
Constructive non-triviality witness proving distinctness across maternal subjects,
paternal origins, filial scopes, Christological natures, Trinitarian hypostases,
ecclesial communities, virginal stages, Old Covenant figures, grace privileges,
and fittingness axes (`CCC 485..507`).
@non_trivial_witness id=WIT-1340 ccc_id=496 span=0..767 register=R1_ONTOLOGY
-/
theorem witnessVirginBirth_distinct_carriers_and_stages :
    witnessVirginBirthModel.maryVirginMother ≠ witnessVirginBirthModel.otherMaryMotherOfJames ∧
    witnessVirginBirthModel.eternalDivineFather ≠ witnessVirginBirthModel.earthlyHumanSeed ∧
    witnessVirginBirthModel.uniqueBiologicalSonJesus ≠ witnessVirginBirthModel.spiritualFaithfulBrethren ∧
    witnessVirginBirthModel.union.divineNature ≠ witnessVirginBirthModel.union.humanNature ∧
    witnessVirginBirthModel.union.trinity.father ≠ witnessVirginBirthModel.union.trinity.son ∧
    witnessVirginBirthModel.union.trinity.son ≠ witnessVirginBirthModel.union.trinity.holySpirit ∧
    witnessVirginBirthModel.churchEcclesial.catholicChurch ≠
      witnessVirginBirthModel.churchEcclesial.separatedCommunity ∧
    MarianVirginalStage.antePartumConception ≠ MarianVirginalStage.postPartumPerpetual ∧
    OldCovenantMarianFigure.evePromisedVictoriousPosterity ≠
      OldCovenantMarianFigure.daughterOfZionPoorAndHumble ∧
    MarianGracePrivilege.prevenientGraceForFreeAssent ≠
      MarianGracePrivilege.immaculateConceptionImmunity ∧
    PerpetualVirginityPhase.antePartumConceivedBySpirit ≠
      PerpetualVirginityPhase.postPartumEverVirginAeiparthenos ∧
    VirginBirthFittingnessAxis.absoluteDivineFatherhoodInitiative ≠
      VirginBirthFittingnessAxis.virginMotherEcclesialArchetype ∧
    VirginalFittingnessAxis.christPersonAndSavingMission ≠
      VirginalFittingnessAxis.marianWelcomeForHumanity := by
  refine ⟨?_, ?_, ?_, witnessVBUnion.twoDistinctNatures,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and cardinality witness (`|HumanMotherSubject| >= 2`,
`|PaternalPrinciple| >= 2`, `|MaternalFilialScope| >= 2`, `|Nature| >= 2`,
`adjVirginBirthNodes.length >= 2`) proving `CanonicalVirginBirthBody` and
`VirginBirthInBriefPredicates` hold jointly without domain collapse.
@non_trivial_witness id=WIT-1341 ccc_id=495 span=0..445 register=R1_ONTOLOGY
-/
theorem witnessVirginBirth_joint_satisfiability_nontrivial :
    ∃ (m1 m2 : witnessVirginBirthModel.HumanMotherSubject)
      (p1 p2 : witnessVirginBirthModel.PaternalPrinciple)
      (f1 f2 : witnessVirginBirthModel.MaternalFilialScope)
      (n1 n2 : witnessVirginBirthModel.union.Nature),
      m1 ≠ m2 ∧ p1 ≠ p2 ∧ f1 ≠ f2 ∧ n1 ≠ n2 ∧
      adjVirginBirthNodes.length ≥ 2 ∧
      CanonicalVirginBirthBody witnessVirginBirthModel ∧
      VirginBirthInBriefPredicates witnessVirginBirthModel := by
  refine ⟨.maryMotherOfJesus, .otherMaryMotherOfJames,
    .eternalDivineFather, .earthlyHumanSeed,
    .uniqueBiologicalSonJesus, .spiritualFaithfulBrethren,
    .divineNature, .humanNature,
    ?_, ?_, ?_, ?_, ?_,
    witnessVirginBirthBody, witnessVirginBirthInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [adjudicated_inBriefBlock_B15_aligned.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral, deontic, and sacramental non-collapse witness proving distinctness between
Mary's fiat obedience act and Eve's disbelief act (`morallyGood ≠ morallyEvil`),
distinct Old Covenant typological figures (`489`), valid Baptismal character (`507`),
and `adjVirginBirthNodes.length ≥ 2`.
@non_trivial_witness id=WIT-1342 ccc_id=489 span=0..849 register=R4_PASTORAL
-/
theorem witnessVirginBirth_pastoral_deontic_and_sacramental_distinct :
    witnessVirginBirthModel.fiatObedienceAct ≠ witnessVirginBirthModel.eveDisbeliefDisobedienceAct ∧
    witnessVirginBirthModel.fiatObedienceAct.evaluateObjective ≠
      witnessVirginBirthModel.eveDisbeliefDisobedienceAct.evaluateObjective ∧
    witnessVirginBirthModel.pastoral489.node.cccId = 489 ∧
    adjVirginBirthNodes.length ≥ 2 ∧
    (evaluateSacrament witnessVirginBirthModel.baptismalRebirthCfg).character.indelible = true ∧
    ChristAnointingWitnessStage.bethlehemShepherds ≠ ChristAnointingWitnessStage.apostolicDisciples := by
  refine ⟨?_, ?_, rfl, ?_, rfl, ?_⟩
  · intro h
    have hev : witnessVirginBirthModel.fiatObedienceAct.evaluateObjective =
        witnessVirginBirthModel.eveDisbeliefDisobedienceAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · intro h; cases h
  · rw [adjudicated_inBriefBlock_B15_aligned.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1340 .. IP-1344` Withheld)
Prove `CanonicalVirginBirthBody`, pure zero-bridge `InBrief509`, and all three direct
Body cores (`508_core, 510_core, 511_core`) hold while bridged `InBrief508`, `InBrief510`,
and `InBrief511` fail when `IP-1340 .. IP-1344` are omitted.
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1340` and `IP-1341` (`CCC 508`). -/
def countermodelVirginBirthUnbridged508 : CanonicalVirginBirthModel :=
  { witnessVirginBirthModel with
    chosenFromDescendantsOfEve := False
    mostExcellentFruitOfRedemptionSC103 := False }

/-- `countermodelVirginBirthUnbridged508` satisfies Body, `509`, `510`, and `511` while falsifying `InBrief508`. -/
theorem countermodel_virginBirth_508_isolated :
    CanonicalVirginBirthBody countermodelVirginBirthUnbridged508 ∧
    InBrief509 countermodelVirginBirthUnbridged508 ∧
    InBrief510 countermodelVirginBirthUnbridged508 ∧
    InBrief511 countermodelVirginBirthUnbridged508 ∧
    ¬ InBrief508 countermodelVirginBirthUnbridged508 := by
  have hb : CanonicalVirginBirthBody countermodelVirginBirthUnbridged508 :=
    { witnessVirginBirthBody with }
  refine ⟨hb,
    body_directly_entails_inBrief509 countermodelVirginBirthUnbridged508 hb,
    body_entails_inBrief510 countermodelVirginBirthUnbridged508 hb witnessIP1342 witnessIP1343,
    body_entails_inBrief511 countermodelVirginBirthUnbridged508 hb witnessIP1344,
    ?_⟩
  intro h508
  exact h508.2.2.2.2.2.1

/-- Master unbridged countermodel withholding all five bridge targets (`IP-1340 .. IP-1344`). -/
def countermodelVirginBirthUnbridgedAll : CanonicalVirginBirthModel :=
  { witnessVirginBirthModel with
    chosenFromDescendantsOfEve := False
    mostExcellentFruitOfRedemptionSC103 := False
    augustineFivefoldGestationAndNursingVirginity := False
    wholeBeingHandmaidOfLord := False
    utteredYesInNameOfAllHumanNature := False }

/-- `countermodelVirginBirthUnbridgedAll` still satisfies every Body law in `CanonicalVirginBirthBody`. -/
theorem countermodelVirginBirthUnbridgedAll_satisfies_body :
    CanonicalVirginBirthBody countermodelVirginBirthUnbridgedAll :=
  { witnessVirginBirthBody with }

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=509 span=0..109 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelVirginBirthUnbridgedAll` satisfies
`CanonicalVirginBirthBody`, direct zero-bridge `InBrief509`, and all three direct cores
(`508_core, 510_core, 511_core`), while falsifying `InBrief508`, `InBrief510`,
`InBrief511`, and `VirginBirthInBriefPredicates`.
-/
theorem countermodel_virginBirth_unbridged_inBrief_separation :
    CanonicalVirginBirthBody countermodelVirginBirthUnbridgedAll ∧
    InBrief509 countermodelVirginBirthUnbridgedAll ∧
    (countermodelVirginBirthUnbridgedAll.eternallyChosenDavidicVirginOfNazareth ∧
     countermodelVirginBirthUnbridgedAll.marianGrace.sanctifyingGrace = true ∧
     countermodelVirginBirthUnbridgedAll.prevenientGraceEnablesFreeAssent ∧
     countermodelVirginBirthUnbridgedAll.maryImmuneFromOriginalSinFromFirstInstant ∧
     countermodelVirginBirthUnbridgedAll.panagiaSpiritFashionedNewCreatureLifelongSinless) ∧
    ((∀ s : MarianVirginalStage, countermodelVirginBirthUnbridgedAll.virginalStagePreserved s) ∧
     countermodelVirginBirthUnbridgedAll.birthSanctifiedNotDiminishedVirginalIntegrity ∧
     countermodelVirginBirthUnbridgedAll.fiatObedienceAct.evaluateObjective = .morallyGood) ∧
    (countermodelVirginBirthUnbridgedAll.marianCooperation.freedom.freeConsent = true ∧
     countermodelVirginBirthUnbridgedAll.fiatObedienceAct.evaluateObjective = .morallyGood ∧
     countermodelVirginBirthUnbridgedAll.newEveMotherOfLivingLifeThroughMary) ∧
    ¬ InBrief508 countermodelVirginBirthUnbridgedAll ∧
    ¬ InBrief510 countermodelVirginBirthUnbridgedAll ∧
    ¬ InBrief511 countermodelVirginBirthUnbridgedAll ∧
    ¬ VirginBirthInBriefPredicates countermodelVirginBirthUnbridgedAll := by
  have hb := countermodelVirginBirthUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief509 countermodelVirginBirthUnbridgedAll hb,
    body_directly_entails_inBrief508_core countermodelVirginBirthUnbridgedAll hb,
    body_directly_entails_inBrief510_core countermodelVirginBirthUnbridgedAll hb,
    body_directly_entails_inBrief511_core countermodelVirginBirthUnbridgedAll hb,
    ?_, ?_, ?_, ?_⟩
  · intro h508; exact h508.2.2.2.2.2.1
  · intro h510; exact h510.2.2.2.1
  · intro h511; exact h511.2.2.2
  · intro hbun; exact hbun.ib508.2.2.2.2.2.1

/--
@provenance ccc_id=508 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=510 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=511 span=0..244 register=R1_ONTOLOGY
Proves all five implicit bridge structures (`IP-1340 .. IP-1344`) are strictly
uninhabitable on `countermodelVirginBirthUnbridgedAll`.
-/
theorem countermodel_virginBirth_bridges_uninhabitable :
    ¬ IP1340_EveDescendantElectionBridge
        countermodelVirginBirthUnbridgedAll.eternallyChosenDavidicVirginOfNazareth
        (countermodelVirginBirthUnbridgedAll.pastoral489.node.cccId = 489 ∧
         countermodelVirginBirthUnbridgedAll.oldCovenantFigureActive .evePromisedVictoriousPosterity)
        countermodelVirginBirthUnbridgedAll.chosenFromDescendantsOfEve ∧
    ¬ IP1341_SC103MostExcellentFruitBridge
        countermodelVirginBirthUnbridgedAll.marianGrace
        countermodelVirginBirthUnbridgedAll.exaltedRedemptionWhollyFromSonsMerits
        countermodelVirginBirthUnbridgedAll.chosenInChristBeforeFoundationInLove
        countermodelVirginBirthUnbridgedAll.mostExcellentFruitOfRedemptionSC103 ∧
    ¬ IP1342_AugustineSerm186GestationNursingBridge
        countermodelVirginBirthUnbridgedAll.conceivedSolelyBySpiritWithoutHumanSeed
        (∀ s : MarianVirginalStage, countermodelVirginBirthUnbridgedAll.virginalStagePreserved s)
        countermodelVirginBirthUnbridgedAll.birthSanctifiedNotDiminishedVirginalIntegrity
        countermodelVirginBirthUnbridgedAll.augustineFivefoldGestationAndNursingVirginity ∧
    ¬ IP1343_WholeBeingHandmaidLk1_38Bridge
        countermodelVirginBirthUnbridgedAll.fiatObedienceAct
        countermodelVirginBirthUnbridgedAll.virginitySignsUndoubtingFaithEnablingMotherhood
        countermodelVirginBirthUnbridgedAll.wholeBeingHandmaidOfLord ∧
    ¬ IP1344_AquinasRepresentativeFiatBridge
        countermodelVirginBirthUnbridgedAll.marianCooperation
        countermodelVirginBirthUnbridgedAll.fiatObedienceAct
        (countermodelVirginBirthUnbridgedAll.maternalAssentWilledForLifeLikeEveInDeath ∧
         countermodelVirginBirthUnbridgedAll.savingReasonsTouchChristAndMarianWelcome)
        countermodelVirginBirthUnbridgedAll.utteredYesInNameOfAllHumanNature := by
  have hb := countermodelVirginBirthUnbridgedAll_satisfies_body
  have hc08 := body_directly_entails_inBrief508_core countermodelVirginBirthUnbridgedAll hb
  have hc10 := body_directly_entails_inBrief510_core countermodelVirginBirthUnbridgedAll hb
  have hc11 := body_directly_entails_inBrief511_core countermodelVirginBirthUnbridgedAll hb
  have hp := hb.predestinationGraceAndImmaculate
  have hpa := hb.pastoralAnchorsIntact
  have htv := hb.theotokosAndPerpetualVirginity
  have hs := hb.spiritualMotherhoodAndEcclesialType
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.davidicAndTypologicalChoiceToEvePosterity hc08.1
      ⟨hpa.1, hpa.2.2.2.2.2.2.2.2.1 .evePromisedVictoriousPosterity⟩
  · intro hip1
    exact hip1.exaltedRedemptionToSC103LiturgicalTitle
      hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip2
    exact hip2.perpetualVirginityToAugustineSerm186
      htv.2.2.2.2.2.2.2.2.2.1 hc10.1 hc10.2.1
  · intro hip3
    exact hip3.fiatAndUndividedFaithToTotalHandmaid
      hc10.2.2 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip4
    exact hip4.marianFiatToAquinasRepresentativeHumanNature
      hp.2.2.2.2.2.2.2.2.1 hc11.2.1 ⟨hp.2.1, hs.2.2.2.2.2.1⟩

end FormalCCC.Models.Pillar1.VirginBirth
