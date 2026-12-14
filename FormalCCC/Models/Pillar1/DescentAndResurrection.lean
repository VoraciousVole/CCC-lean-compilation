import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.DescentAndResurrection
import FormalCCC.BlindB.Pillar1.DescentAndResurrection
import FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
import FormalCCC.Adjudicated.Pillar1.DescentAndResurrection

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1420 .. IP-1425`),
and Unbridged *In Brief* Countermodels for `P1_21_DescentAndResurrection`
(`CCC 631..658`, Tier 1, `inBriefBlock_20` / `B20` `636..637` and `inBriefBlock_21` /
`B21` `656..658`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.DescentAndResurrection`:
   - `CanonicalDescentAndResurrectionModel` (`witnessDescentModel`)
   - `CanonicalDescentAndResurrectionBody` (`witnessDescentBody`)
   - `DescentAndResurrectionInBriefPredicates` (`witnessDescentInBrief`, derived via
     `body_entails_descentAndResurrection_inBrief` consuming `witnessIP1420 .. witnessIP1425`)
2. Instantiates all six uncovered implicit bridges `IP-1420 .. IP-1425` from
   `FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection`.
3. Exports positive non-triviality witness theorems (`WIT-1420 .. WIT-1422`, within
   reserved `WIT-1420..1439`) proving multi-element separation across eyewitness roles,
   abodes of the dead, raising modes, Christological natures, Trinitarian hypostases,
   Creator/creature entities, ecclesial communities, eschatological timings, and
   `adjDescentAndResurrectionNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelDRUnbridged636`,
   `countermodelDRUnbridged657Prep`, `countermodelDRUnbridgedAll`) proving
   `CanonicalDescentAndResurrectionBody`, direct zero-bridge `InBrief656`, and direct
   Body cores (`636_core, 637_core, 657_core, 658_core`) hold while bridged
   *In Brief* conclusions fail when `IP-1420 .. IP-1425` are withheld.
-/

namespace FormalCCC.Models.Pillar1.DescentAndResurrection

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
open FormalCCC.BlindA.Pillar1.DescentAndResurrection
  (SheolOccupantGroup ResurrectionWitnessRole RaisingModeKind)
open FormalCCC.BlindB.Pillar1.DescentAndResurrection
  (AbodeOfDeadKind RisenBodyContrast ResurrectionWitnessTier PaschalBenefitPhase)
open FormalCCC.Adjudicated.Pillar1.DescentAndResurrection

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 631..655`)
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=645 span=0..829 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
-/

/-- Five-element Paschal eyewitness carrier matching the five Gospel/Pauline roles (`CCC 641..642`). -/
inductive WitnessDRPerson where
  | maryMagdaleneWitness
  | simonPeterWitness
  | thomasApostleWitness
  | fiveHundredWitness
  | jamesApostleWitness
  deriving DecidableEq, Repr, BEq

/-- Three-element carrier separating ungodly Sheol, Abraham's bosom, and Gehenna (`CCC 633`). -/
inductive WitnessDRAbodeCarrier where
  | sheolUnjustState
  | abrahamsBosomJustState
  | eternalGehennaState
  deriving DecidableEq, Repr, BEq

/-- Two-element carrier contrasting pre-Easter mortal revival with glorified resurrection (`CCC 646`). -/
inductive WitnessDRBodyModeCarrier where
  | preEasterMortalRevival
  | glorifiedRisenBodyMode
  deriving DecidableEq, Repr, BEq

/-- External Trinitarian operations in the Paschal Descent and Resurrection (`CCC 648..650`). -/
inductive WitnessDROperation where
  | descentLiberation
  | paschalRaising
  | filialAdoptionBestowal
  deriving DecidableEq, Repr, BEq

/-- Two-element ecclesial community carrier contrasting Catholic fullness with separated bodies (`CCC 642`). -/
inductive WitnessDRCommunity where
  | catholicApostolicChurch
  | separatedEcclesialBody
  deriving DecidableEq, Repr, BEq

private def drOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem drOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ drOriginOpposed h h := by
  cases h <;>
    simp [drOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem drOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : drOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [drOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal, infinite, simple Creator domain profile (`CCC 648..649`). -/
def witnessDRCreator : CreatorDomain :=
  { label := "TriuneRisenLordCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite, composite, sinless assumed human domain profile (`CCC 632, 645..646`). -/
def witnessDRCreature : CreatureDomain :=
  { label := "PaschalAssumedHumanity"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 648..650`). -/
def witnessDRTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessDROperation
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
  opposedByOrigin := drOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (drOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (drOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Domain-separated analogical predication guarding glorified transcendence (`CCC 645..646`). -/
def witnessDRAnalogical : AnalogicalPredicationSystem where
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

/-- Canonical Chalcedonian Hypostatic Union preserving body-soul reunion (`CCC 632, 645, 650`). -/
def witnessDRUnion : HypostaticUnion where
  trinity := witnessDRTrinity
  divineSpec :=
    { creator := witnessDRCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessDRCreature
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

/-- Apostolic-Petrine `EcclesialCommunion` witness grounded in Resurrection testimony (`CCC 642`). -/
def witnessDREcclesial : EcclesialCommunion where
  Community := WitnessDRCommunity
  catholicChurch := .catholicApostolicChurch
  separatedCommunity := .separatedEcclesialBody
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
  hasFullnessOfMeans := fun c => c = .catholicApostolicChurch
  hasRealSanctifyingElements := fun c =>
    c = .catholicApostolicChurch ∨ c = .separatedEcclesialBody
  inVisiblePetrineCommunion := fun c => c = .catholicApostolicChurch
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

/-- Canonical eschatology distinguishing particular/final judgment and eternal Gehenna (`CCC 633, 655`). -/
def witnessDREschatology : EschatologicalJudgment where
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

/-- Actual and sanctifying grace awakening Easter faith (`CCC 644, 654`). -/
def witnessDREasterGrace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

/-- Filial new life imparted by Paschal justification (`CCC 654..655`). -/
def witnessDRPaschalLife : SupernaturalLife where
  grace := witnessDREasterGrace
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Free believer cooperation responding to Paschal grace (`CCC 644, 654`). -/
def witnessDRBelieverCooperation : GraceFreeWillCooperation where
  grace := witnessDREasterGrace
  freedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  precedingDivineInitiative := true
  meritOrderEstablished := true

/-!
### 2. Constructive Instantiation of `CanonicalDescentAndResurrectionModel` & `CanonicalDescentAndResurrectionBody`
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=645 span=0..829 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=650 span=0..429 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalDescentAndResurrectionModel` unifying five-role
eyewitness carriers, three-way abode carriers, two-mode raising carriers, Chalcedonian
hypostatic reunion, Trinitarian inseparable operation, `EcclesialCommunion`,
`EschatologicalJudgment`, `R4_PASTORAL` anchor (`635`), and bridged *In Brief* slots
(`636, 637, 657, 658`).
-/
def witnessDescentModel : CanonicalDescentAndResurrectionModel where
  christology := witnessDRUnion
  analogical := witnessDRAnalogical
  creatorProfile := witnessDRCreator
  creatureProfile := witnessDRCreature
  divineSubject := .divine witnessDRCreator
  creatureSubject := .creature witnessDRCreature
  ecclesial := witnessDREcclesial
  eschatology := witnessDREschatology
  easterFaithGrace := witnessDREasterGrace
  paschalNewLife := witnessDRPaschalLife
  believerCooperation := witnessDRBelieverCooperation
  resurrectionOp := .paschalRaising
  WitnessPerson := WitnessDRPerson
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
  AbodeStateCarrier := WitnessDRAbodeCarrier
  justLimboFathersState := .abrahamsBosomJustState
  damnationHellState := .eternalGehennaState
  abodeKindOf := fun
    | .sheolUnjustState => .sheolUnjust
    | .abrahamsBosomJustState => .sheolAbrahamBosomJust
    | .eternalGehennaState => .gehennaDamnation
  BodyModeCarrier := WitnessDRBodyModeCarrier
  mortalResuscitationMode := .preEasterMortalRevival
  gloriousRisenMode := .glorifiedRisenBodyMode
  bodyModeKindOf := fun
    | .preEasterMortalRevival => .preEasterMortalResuscitation
    | .glorifiedRisenBodyMode => .christGlorifiedResurrectionBeyondSpaceTime
  pastoral635 := adjPastoralAnchor_635
  liturgical635 := adjLiturgicalAnchor_635
  typo635 := adjTypoAnchor_635
  deadHearSonVoiceAndLive := adjLiturgicalAnchor_635.disposesToOpenReception = true
  deathAndDevilConqueredHeb2_14 := adjPastoralAnchor_635.node.cccId = 635
  holySaturdayHomilyAwakensAdamAndEve := adjTypoAnchor_635.anchor.node.cccId = 635
  paschalUnityOfDescentAndThirdDayRising := witnessDRUnion.isCanonical = true
  lifeSprangFromDepthsOfDeath := witnessDRUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  realDeathAndSoulSojournAmongDead := witnessDRUnion.humanSpec.composition.hasMaterialBody = true
  soulJoinedDeadYetDescendedAsSavior := witnessDRUnion.humanSpec.composition.hasSpiritualSoul = true
  proclaimedGoodNewsToImprisonedSpirits := witnessDRUnion.humanSpec.composition.soulIsImmortal = true
  sheolDeprivedOfVisionBeforeRedeemer :=
    CanonicalAbodeKind.sheolAbrahamBosomJust ≠ CanonicalAbodeKind.gehennaDamnation
  abodeKindsDifferentiated := fun k =>
    match k with
    | .sheolUnjust => CanonicalAbodeKind.sheolUnjust ≠ .sheolAbrahamBosomJust
    | .sheolAbrahamBosomJust => CanonicalAbodeKind.sheolAbrahamBosomJust ≠ .gehennaDamnation
    | .gehennaDamnation => CanonicalAbodeKind.gehennaDamnation ≠ .sheolUnjust
  deliveredByChristDescent := fun k => k = .sheolAbrahamBosomJust
  didNotDeliverDamnedNorDestroyHell := witnessDREschatology.mechanicalUniversalismRejected = true
  gospelToDeadFulfillsMessianicRedemption := witnessDREschatology.isCanonical = true
  redemptionExtendedAcrossAllTimesAndPlaces := witnessDRPaschalLife.isActive = true
  crowningTruthPreachedWithCross := witnessDREcclesial.isCanonical = true
  historicalEventWithVerifiedManifestations :=
    WitnessDRPerson.maryMagdaleneWitness ≠ WitnessDRPerson.simonPeterWitness
  earlyCorinthianTraditionReceivedAndDelivered :=
    witnessDREcclesial.foundation.preservesApostolicDepositOfFaith = true
  emptyTombEssentialSignNotSoleDirectProof := witnessDRUnion.humanSpec.trueCorporealFlesh = true
  linenClothsDisclosedNonHumanAbsence := witnessDRUnion.humanSpec.composition.hasMaterialBody = true
  womenFirstMessengersAndPeterConfirmsBrethren :=
    WitnessDRPerson.maryMagdaleneWitness ≠ WitnessDRPerson.simonPeterWitness
  apostlesFoundationStonesAndConcreteWitnesses :=
    witnessDREcclesial.foundation.builtOnTwelveApostles = true
  overFiveHundredJamesAndAllApostlesWitnessed :=
    WitnessDRPerson.fiveHundredWitness ≠ WitnessDRPerson.jamesApostleWitness
  disciplesDemoralizedAndInitiallyDisbelieved :=
    WitnessDRPerson.thomasApostleWitness ≠ WitnessDRPerson.maryMagdaleneWitness
  elevenRebukedForUnbeliefHardnessOfHeart := witnessDREasterGrace.actualGrace = true
  ghostFearAndDoubtRefuteCredulityProjection := witnessDRUnion.humanSpec.trueCorporealFlesh = true
  faithProducedByGraceFromDirectEncounter := witnessDRBelieverCooperation.isAuthenticMerit = true
  touchAndMealsVerifySameCrucifiedWoundedBody := witnessDRUnion.humanSpec.trueCorporealFlesh = true
  gloriousBodyUnboundBySpaceAndTime :=
    DomainSubject.divine witnessDRCreator ≠ DomainSubject.creature witnessDRCreature
  distinctFromLazarusMortalResuscitation :=
    WitnessDRBodyModeCarrier.preEasterMortalRevival ≠ .glorifiedRisenBodyMode
  bodyEnteredSpiritFilledHeavenlyLife := witnessDRUnion.isCanonical = true
  unobservedTransitionTranscendsHistory :=
    DomainSubject.divine witnessDRCreator ≠ DomainSubject.creature witnessDRCreature
  manifestedOnlyToChosenWitnessesNotWorld :=
    ResurrectionWitnessRole.maryMagdaleneAndHolyWomen ≠ .simonPeter
  trinitarianActionFatherRaisesSonBySpirit :=
    witnessDRTrinity.actsAdExtra witnessDRTrinity.father .paschalRaising
  sonHumanityIntroducedIntoTrinity :=
    witnessDRUnion.natureOwner witnessDRUnion.humanNature = witnessDRTrinity.son
  sonEffectsOwnResurrectionByDivinePower := witnessDRUnion.divineSpec.isCanonical = true
  divinePersonReunitesSeparatedSoulAndBody :=
    witnessDRUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  confirmsAllWorksTeachingsAndTranscendingTruths := witnessDRUnion.isCanonical = true
  fulfillsOldTestamentAndJesusPredictions := witnessDRUnion.isCanonical = true
  confirmsDivinityIAmAndCompletesIncarnation :=
    witnessDRTrinity.ousiaOf witnessDRTrinity.son = witnessDRTrinity.godOusia
  paschalTwofoldSinLiberationAndNewLife := witnessDRPaschalLife.isActive = true
  justificationReinstatesGraceAndFilialAdoption := witnessDRPaschalLife.adoptedFilialStatus = true
  brethrenByGraceSharingOnlySonsLife := witnessDRPaschalLife.adoptedFilialStatus = true
  benefitPhasesOrdered := fun p =>
    match p with
    | .sinLiberationByDeath => PaschalBenefitPhase.sinLiberationByDeath ≠ .futureBodilyResurrection
    | .presentSoulJustification =>
        PaschalBenefitPhase.presentSoulJustification ≠ .futureBodilyResurrection
    | .futureBodilyResurrection =>
        PaschalBenefitPhase.futureBodilyResurrection ≠ .sinLiberationByDeath
  firstfruitsPrincipleOfFutureResurrection := witnessDREschatology.bodilyResurrectionAllDead = true
  dwellsInHeartsMovingBelieversToLiveForHim := witnessDREasterGrace.indwellingTrinity = true
  apostlesCreedDescentConfessesRealDeathAndConquestForUs :=
    witnessDRUnion.humanSpec.composition.hasMaterialBody = true ∧
    adjPastoralAnchor_635.node.cccId = 635
  humanSoulUnitedToDivinePersonInDescent :=
    witnessDRUnion.natureOwner witnessDRUnion.humanNature = witnessDRTrinity.son ∧
    witnessDRUnion.humanSpec.composition.hasSpiritualSoul = true
  openedHeavensGatesForPriorJust :=
    witnessDREschatology.isCanonical = true ∧
    WitnessDRAbodeCarrier.abrahamsBosomJustState ≠ .eternalGehennaState
  emptyTombSignifiesInItselfCorruptionEscape :=
    witnessDRUnion.humanSpec.trueCorporealFlesh = true ∧
    witnessDRTrinity.actsAdExtra witnessDRTrinity.father .paschalRaising
  emptyTombPreparedDisciplesEncounter :=
    WitnessDRPerson.maryMagdaleneWitness ≠ WitnessDRPerson.simonPeterWitness ∧
    witnessDRBelieverCooperation.isAuthenticMerit = true
  col118Rom811SoulNowBodyLaterPartition :=
    witnessDRPaschalLife.isActive = true ∧
    witnessDREschatology.bodilyResurrectionAllDead = true

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Constructive witness proving `CanonicalDescentAndResurrectionBody witnessDescentModel` is
inhabited with zero gaps and zero custom axioms.
-/
theorem witnessDescentBody : CanonicalDescentAndResurrectionBody witnessDescentModel where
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
  pastoralAnchor635Intact := ⟨rfl, rfl, rfl, adjPastoralAnchor_635.span_bounded.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
     creator_ne_creature witnessDRCreator witnessDRCreature,
     rfl,
     (by intro h; cases h),
     rfl,
     (by intro h; cases h),
     rfl, rfl,
     ⟨witnessDRCreator, rfl⟩,
     ⟨witnessDRCreature, rfl⟩,
     rfl,
     creator_ne_creature witnessDRCreator witnessDRCreature,
     (by intro h; cases h)⟩
  trinitarianReunionAndPaschalEfficacy :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun p => by cases p <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1420 .. IP-1425` & `DescentAndResurrectionInBriefPredicates` (`CCC 636..637, 656..658`)
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1420` (`IP1420_ApostlesCreedDescentVictoryFormulaBridge`). -/
theorem witnessIP1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
    witnessDescentModel.christology
    witnessDescentModel.pastoral635
    witnessDescentModel.paschalUnityOfDescentAndThirdDayRising
    witnessDescentModel.realDeathAndSoulSojournAmongDead
    witnessDescentModel.deathAndDevilConqueredHeb2_14
    witnessDescentModel.apostlesCreedDescentConfessesRealDeathAndConquestForUs where
  creedAndPastoralVictoryToInBrief636 := fun hMat _ h635 _ _ _ => ⟨hMat, h635⟩

/-- Concrete witness for `IP-1421` (`IP1421_SoulUnitedToDivinePersonInDescentBridge`). -/
theorem witnessIP1421 : IP1421_SoulUnitedToDivinePersonInDescentBridge
    witnessDescentModel.christology
    witnessDescentModel.soulJoinedDeadYetDescendedAsSavior
    witnessDescentModel.divinePersonReunitesSeparatedSoulAndBody
    witnessDescentModel.humanSoulUnitedToDivinePersonInDescent where
  tombHypostaticContinuityToDescent := fun hOwn _ _ hSoul _ => ⟨hOwn, hSoul⟩

/-- Concrete witness for `IP-1422` (`IP1422_SheolDeliveranceToHeavenGatesBridge`). -/
theorem witnessIP1422 : IP1422_SheolDeliveranceToHeavenGatesBridge
    witnessDescentModel.eschatology
    witnessDescentModel.sheolDeprivedOfVisionBeforeRedeemer
    (witnessDescentModel.deliveredByChristDescent .sheolAbrahamBosomJust)
    witnessDescentModel.openedHeavensGatesForPriorJust where
  abrahamsBosomReleaseToHeavenGates := fun hCan _ _ =>
    ⟨hCan, fun h => by cases h⟩

/-- Concrete witness for `IP-1423` (`IP1423_EmptyTombIncorruptionSignBridge`). -/
theorem witnessIP1423 : IP1423_EmptyTombIncorruptionSignBridge
    witnessDescentModel.emptyTombEssentialSignNotSoleDirectProof
    witnessDescentModel.linenClothsDisclosedNonHumanAbsence
    witnessDescentModel.trinitarianActionFatherRaisesSonBySpirit
    witnessDescentModel.emptyTombSignifiesInItselfCorruptionEscape where
  essentialSignToIncorruptionEscape := fun hSign _ hTri => ⟨hSign, hTri⟩

/-- Concrete witness for `IP-1424` (`IP1424_EmptyTombPreparesEncounterBridge`). -/
theorem witnessIP1424 : IP1424_EmptyTombPreparesEncounterBridge
    witnessDescentModel.emptyTombEssentialSignNotSoleDirectProof
    witnessDescentModel.womenFirstMessengersAndPeterConfirmsBrethren
    witnessDescentModel.faithProducedByGraceFromDirectEncounter
    witnessDescentModel.emptyTombPreparedDisciplesEncounter where
  tombDiscoveryToEncounterPreparation := fun _ hWom hFaith => ⟨hWom, hFaith⟩

/-- Concrete witness for `IP-1425` (`IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge`). -/
theorem witnessIP1425 : IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
    witnessDescentModel.paschalNewLife
    witnessDescentModel.eschatology
    witnessDescentModel.justificationReinstatesGraceAndFilialAdoption
    witnessDescentModel.firstfruitsPrincipleOfFutureResurrection
    witnessDescentModel.col118Rom811SoulNowBodyLaterPartition where
  graceAndFirstfruitsToSoulBodyPartition := fun hLife hRes _ _ _ => ⟨hLife, hRes⟩

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Constructive instantiation of `DescentAndResurrectionInBriefPredicates witnessDescentModel`
via `body_entails_descentAndResurrection_inBrief` consuming `witnessDescentBody` and
`witnessIP1420 .. witnessIP1425`.
-/
theorem witnessDescentInBrief :
    DescentAndResurrectionInBriefPredicates witnessDescentModel :=
  body_entails_descentAndResurrection_inBrief
    witnessDescentModel
    witnessDescentBody
    witnessIP1420
    witnessIP1421
    witnessIP1422
    witnessIP1423
    witnessIP1424
    witnessIP1425

/--
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
Verified application of adjudicated hypostatic/Sheol distinction, Trinitarian
inseparable raising, anti-subjectivism, paschal grace, zero-bridge `InBrief656`,
round-trip Track B lifting (`blindB_withTrinityAlign_implies_canonicalBody`), and
transitive `BlindA ↔ BlindB` equivalence (`blinda_inBrief_iff_blindb_via_canonical`).
-/
theorem witness_descentAndResurrection_guardrails_and_dual_blind_hold :
    (witnessDescentModel.justLimboFathersState ≠ witnessDescentModel.damnationHellState ∧
     witnessDescentModel.deliveredByChristDescent .sheolAbrahamBosomJust ∧
     ¬ witnessDescentModel.deliveredByChristDescent .gehennaDamnation ∧
     witnessDescentModel.pastoral635.node.cccId = 635) ∧
    (witnessDescentModel.christology.trinity.father ≠ witnessDescentModel.christology.trinity.son ∧
     witnessDescentModel.divineSubject ≠ witnessDescentModel.creatureSubject ∧
     witnessDescentModel.ecclesial.catholicChurch ≠ witnessDescentModel.ecclesial.separatedCommunity) ∧
    (witnessDescentModel.paschalNewLife.isActive = true ∧
     witnessDescentModel.eschatology.bodilyResurrectionAllDead = true) ∧
    InBrief656 witnessDescentModel ∧
    CanonicalDescentAndResurrectionBody
      (blindBToCanonical (toBlindBSystem witnessDescentModel witnessDescentBody)
        witnessDescentModel.resurrectionOp) ∧
    ((FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief636
        (toBlindADoctrine witnessDescentModel witnessDescentBody) ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief636
        (toBlindBSystem witnessDescentModel witnessDescentBody)) ∧
     (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief656
        (toBlindADoctrine witnessDescentModel witnessDescentBody) ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief656
        (toBlindBSystem witnessDescentModel witnessDescentBody)) ∧
     (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief657
        (toBlindADoctrine witnessDescentModel witnessDescentBody) ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief657
        (toBlindBSystem witnessDescentModel witnessDescentBody))) := by
  have hsh := adjudicated_descent_hypostatic_and_sheol_distinction
    witnessDescentModel witnessDescentBody
  have htr := adjudicated_resurrection_trinitarian_and_anti_subjectivism
    witnessDescentModel witnessDescentBody
  have hpas := adjudicated_paschal_grace_and_general_resurrection
    witnessDescentModel witnessDescentBody
  have hbb := canonicalBody_implies_blindB witnessDescentModel witnessDescentBody
  have hround := blindB_withTrinityAlign_implies_canonicalBody
    (toBlindBSystem witnessDescentModel witnessDescentBody)
    hbb
    witnessDescentModel.resurrectionOp
    rfl rfl rfl rfl rfl rfl rfl
  have hib := blinda_inBrief_iff_blindb_via_canonical
    witnessDescentModel witnessDescentBody witnessIP1420 witnessIP1424
  exact
    ⟨⟨hsh.2.1.2.2.2.1, hsh.2.1.1, hsh.2.1.2.2.1, hsh.2.2.1⟩,
     ⟨htr.1.1, htr.2.2.2.1, htr.2.2.2.2.2.2.1⟩,
     ⟨hpas.1, hpas.2.2.2.2.2.1⟩,
     body_directly_entails_inBrief656 witnessDescentModel witnessDescentBody,
     hround,
     ⟨hib.1, hib.2.2.1, hib.2.2.2.1⟩⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1420 .. WIT-1422`)
-/

/--
Constructive non-triviality witness proving pairwise distinctness across Paschal
eyewitnesses, abode states, raising modes, Christological natures and wills,
Trinitarian hypostases, Creator/creature subjects, ecclesial communities,
eschatological timings, and all Cluster `P1_21` enum taxonomies (`CCC 633..655`).
@non_trivial_witness id=WIT-1420 ccc_id=633 span=0..704 register=R1_ONTOLOGY
-/
theorem witnessDescent_distinct_carriers_and_taxonomies :
    witnessDescentModel.justLimboFathersState ≠ witnessDescentModel.damnationHellState ∧
    witnessDescentModel.mortalResuscitationMode ≠ witnessDescentModel.gloriousRisenMode ∧
    witnessDescentModel.divineSubject ≠ witnessDescentModel.creatureSubject ∧
    witnessDescentModel.christology.divineNature ≠ witnessDescentModel.christology.humanNature ∧
    witnessDescentModel.christology.divineWill ≠ witnessDescentModel.christology.humanWill ∧
    witnessDescentModel.christology.trinity.father ≠ witnessDescentModel.christology.trinity.son ∧
    witnessDescentModel.christology.trinity.son ≠ witnessDescentModel.christology.trinity.holySpirit ∧
    witnessDescentModel.ecclesial.catholicChurch ≠ witnessDescentModel.ecclesial.separatedCommunity ∧
    witnessDescentModel.eschatology.particularTiming ≠ witnessDescentModel.eschatology.generalTiming ∧
    WitnessDRPerson.maryMagdaleneWitness ≠ WitnessDRPerson.simonPeterWitness ∧
    CanonicalAbodeKind.sheolAbrahamBosomJust ≠ CanonicalAbodeKind.gehennaDamnation ∧
    AbodeOfDeadKind.sheolUnjust ≠ AbodeOfDeadKind.sheolAbrahamBosomJust ∧
    ResurrectionWitnessRole.maryMagdaleneAndHolyWomen ≠ ResurrectionWitnessRole.simonPeter ∧
    RaisingModeKind.preEasterMortalResuscitation ≠
      RaisingModeKind.christGlorifiedResurrectionBeyondSpaceTime ∧
    RisenBodyContrast.resuscitatedMortalEarthly ≠ RisenBodyContrast.glorifiedRisenBeyondSpaceTime ∧
    PaschalBenefitPhase.sinLiberationByDeath ≠ PaschalBenefitPhase.futureBodilyResurrection := by
  refine ⟨?_, ?_, creator_ne_creature witnessDRCreator witnessDRCreature,
    witnessDRUnion.twoDistinctNatures,
    hypostaticUnion_two_distinct_wills witnessDRUnion,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and cardinality witness (`|WitnessPerson| >= 2`,
`|AbodeStateCarrier| >= 2`, `|BodyModeCarrier| >= 2`, `|Nature| >= 2`,
`adjDescentAndResurrectionNodes.length >= 2`) proving `CanonicalDescentAndResurrectionBody`
and `DescentAndResurrectionInBriefPredicates` hold simultaneously without domain collapse.
@non_trivial_witness id=WIT-1421 ccc_id=648 span=0..666 register=R1_ONTOLOGY
-/
theorem witnessDescent_joint_satisfiability_nontrivial :
    ∃ (w1 w2 : witnessDescentModel.WitnessPerson)
      (a1 a2 : witnessDescentModel.AbodeStateCarrier)
      (b1 b2 : witnessDescentModel.BodyModeCarrier)
      (n1 n2 : witnessDescentModel.christology.Nature),
      w1 ≠ w2 ∧ a1 ≠ a2 ∧ b1 ≠ b2 ∧ n1 ≠ n2 ∧
      witnessDescentModel.witnessRoleOf w1 = .maryMagdaleneAndHolyWomen ∧
      witnessDescentModel.witnessRoleOf w2 = .simonPeter ∧
      adjDescentAndResurrectionNodes.length ≥ 2 ∧
      CanonicalDescentAndResurrectionBody witnessDescentModel ∧
      DescentAndResurrectionInBriefPredicates witnessDescentModel := by
  refine ⟨.maryMagdaleneWitness, .simonPeterWitness,
    .abrahamsBosomJustState, .eternalGehennaState,
    .preEasterMortalRevival, .glorifiedRisenBodyMode,
    .divineNature, .humanNature,
    ?_, ?_, ?_, ?_, rfl, rfl, ?_,
    witnessDescentBody, witnessDescentInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [adjudicated_inBriefBlock_B20_B21_aligned.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral, ecclesial, and eschatological non-collapse witness verifying `CCC 635`
(`R4_PASTORAL`) anchor linkage, `adjDescentAndResurrectionNodes.length ≥ 2`, distinct
apostolic witness tiers, and distinct `ParticularOutcome` / `FinalEschatologicalState`
destinies (`CCC 633, 635, 642, 655`).
@non_trivial_witness id=WIT-1422 ccc_id=635 span=0..1215 register=R4_PASTORAL
-/
theorem witnessDescent_pastoral_ecclesial_and_eschatology_distinct :
    witnessDescentModel.pastoral635.node.cccId = 635 ∧
    witnessDescentModel.pastoral635.node.primaryRegister = .R4_PASTORAL ∧
    witnessDescentModel.liturgical635.disposesToOpenReception = true ∧
    adjDescentAndResurrectionNodes.length ≥ 2 ∧
    ResurrectionWitnessTier.maryMagdaleneAndWomen ≠ ResurrectionWitnessTier.fiveHundredAndJames ∧
    ParticularOutcome.immediateBeatificVision ≠ ParticularOutcome.eternalExclusion ∧
    FinalEschatologicalState.eternalBeatitudeHeaven ≠ FinalEschatologicalState.eternalDamnationHell := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [adjudicated_inBriefBlock_B20_B21_aligned.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1420 .. IP-1425` Withheld)
Prove `CanonicalDescentAndResurrectionBody`, pure zero-bridge `InBrief656`, and all four
direct Body cores (`636_core, 637_core, 657_core, 658_core`) hold while bridged
`InBrief636, InBrief637, InBrief657, InBrief658` fail when `IP-1420 .. IP-1425` are omitted.
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
-/

/-- Track A vs. Track B smoothing-boundary countermodel withholding solely `IP-1420` (`CCC 636`). -/
def countermodelDRUnbridged636 : CanonicalDescentAndResurrectionModel :=
  { witnessDescentModel with
    apostlesCreedDescentConfessesRealDeathAndConquestForUs := False }

/-- `countermodelDRUnbridged636` satisfies Body and Track B's `InBrief636` while falsifying Canonical/Track A `InBrief636`. -/
theorem countermodel_descent_636_trackB_boundary :
    CanonicalDescentAndResurrectionBody countermodelDRUnbridged636 ∧
    InBrief637 countermodelDRUnbridged636 ∧
    InBrief656 countermodelDRUnbridged636 ∧
    InBrief657 countermodelDRUnbridged636 ∧
    InBrief658 countermodelDRUnbridged636 ∧
    FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief636
      (toBlindBSystem countermodelDRUnbridged636 { witnessDescentBody with }) ∧
    ¬ InBrief636 countermodelDRUnbridged636 ∧
    ¬ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief636
      (toBlindADoctrine countermodelDRUnbridged636 { witnessDescentBody with }) := by
  have hb : CanonicalDescentAndResurrectionBody countermodelDRUnbridged636 :=
    { witnessDescentBody with }
  refine ⟨hb,
    body_entails_inBrief637 countermodelDRUnbridged636 hb witnessIP1421 witnessIP1422,
    body_directly_entails_inBrief656 countermodelDRUnbridged636 hb,
    body_entails_inBrief657 countermodelDRUnbridged636 hb witnessIP1423 witnessIP1424,
    body_entails_inBrief658 countermodelDRUnbridged636 hb witnessIP1425,
    ⟨hb.realDeathAndSoulSojourn.1, hb.pastoralAnchor635Intact.2.2.2.2.2.2.2.2.2.1⟩,
    ?_, ?_⟩
  · intro h636; exact h636.2.2.2.2
  · intro hA636; exact hA636.creedalDescentConfessesRealDeathAndDevilConquest.2.2.2

/-- Track A vs. Track B smoothing-boundary countermodel withholding solely `IP-1424` (`CCC 657`). -/
def countermodelDRUnbridged657Prep : CanonicalDescentAndResurrectionModel :=
  { witnessDescentModel with
    emptyTombPreparedDisciplesEncounter := False }

/-- `countermodelDRUnbridged657Prep` satisfies Body and Track B's `InBrief657` while falsifying Canonical/Track A `InBrief657`. -/
theorem countermodel_descent_657_trackB_boundary :
    CanonicalDescentAndResurrectionBody countermodelDRUnbridged657Prep ∧
    FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief657
      (toBlindBSystem countermodelDRUnbridged657Prep { witnessDescentBody with }) ∧
    ¬ InBrief657 countermodelDRUnbridged657Prep ∧
    ¬ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief657
      (toBlindADoctrine countermodelDRUnbridged657Prep { witnessDescentBody with }) := by
  have hb : CanonicalDescentAndResurrectionBody countermodelDRUnbridged657Prep :=
    { witnessDescentBody with }
  have hBB := canonicalBody_implies_blindB countermodelDRUnbridged657Prep hb
  refine ⟨hb,
    ⟨hBB.historicalResurrection.emptyTombSignAndLinenCloths.1,
     hBB.historicalResurrection.emptyTombSignAndLinenCloths.2,
     ⟨rfl, rfl⟩⟩,
    ?_, ?_⟩
  · intro h657; exact h657.2.2.2
  · intro hA657; exact hA657.emptyTombSignifiesCorruptionEscapeAndPreparesEncounter.2.2

/-- Master unbridged countermodel withholding all six bridge targets (`IP-1420 .. IP-1425`). -/
def countermodelDRUnbridgedAll : CanonicalDescentAndResurrectionModel :=
  { witnessDescentModel with
    apostlesCreedDescentConfessesRealDeathAndConquestForUs := False
    humanSoulUnitedToDivinePersonInDescent := False
    openedHeavensGatesForPriorJust := False
    emptyTombSignifiesInItselfCorruptionEscape := False
    emptyTombPreparedDisciplesEncounter := False
    col118Rom811SoulNowBodyLaterPartition := False }

/-- `countermodelDRUnbridgedAll` satisfies every Body law in `CanonicalDescentAndResurrectionBody`. -/
theorem countermodelDRUnbridgedAll_satisfies_body :
    CanonicalDescentAndResurrectionBody countermodelDRUnbridgedAll :=
  { witnessDescentBody with }

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelDRUnbridgedAll` satisfies
`CanonicalDescentAndResurrectionBody`, zero-bridge `InBrief656`, and all four direct
Body cores (`636_core, 637_core, 657_core, 658_core`), while falsifying bridged
`InBrief636, InBrief637, InBrief657, InBrief658` and `DescentAndResurrectionInBriefPredicates`.
-/
theorem countermodel_descentAndResurrection_unbridged_inBrief_separation :
    CanonicalDescentAndResurrectionBody countermodelDRUnbridgedAll ∧
    InBrief656 countermodelDRUnbridgedAll ∧
    (countermodelDRUnbridgedAll.christology.humanSpec.composition.hasMaterialBody = true ∧
     countermodelDRUnbridgedAll.christology.humanSpec.composition.hasSpiritualSoul = true ∧
     countermodelDRUnbridgedAll.realDeathAndSoulSojournAmongDead ∧
     countermodelDRUnbridgedAll.deathAndDevilConqueredHeb2_14) ∧
    (countermodelDRUnbridgedAll.christology.humanSpec.composition.hasSpiritualSoul = true ∧
     countermodelDRUnbridgedAll.soulJoinedDeadYetDescendedAsSavior ∧
     countermodelDRUnbridgedAll.deliveredByChristDescent .sheolAbrahamBosomJust) ∧
    (countermodelDRUnbridgedAll.emptyTombEssentialSignNotSoleDirectProof ∧
     countermodelDRUnbridgedAll.linenClothsDisclosedNonHumanAbsence) ∧
    (countermodelDRUnbridgedAll.justificationReinstatesGraceAndFilialAdoption ∧
     countermodelDRUnbridgedAll.paschalNewLife.isActive = true ∧
     countermodelDRUnbridgedAll.firstfruitsPrincipleOfFutureResurrection ∧
     countermodelDRUnbridgedAll.eschatology.bodilyResurrectionAllDead = true ∧
     countermodelDRUnbridgedAll.eschatology.soulReunitedWithOwnBody = true) ∧
    ¬ InBrief636 countermodelDRUnbridgedAll ∧
    ¬ InBrief637 countermodelDRUnbridgedAll ∧
    ¬ InBrief657 countermodelDRUnbridgedAll ∧
    ¬ InBrief658 countermodelDRUnbridgedAll ∧
    ¬ DescentAndResurrectionInBriefPredicates countermodelDRUnbridgedAll := by
  have hb := countermodelDRUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief656 countermodelDRUnbridgedAll hb,
    body_directly_entails_inBrief636_core countermodelDRUnbridgedAll hb,
    body_directly_entails_inBrief637_core countermodelDRUnbridgedAll hb,
    body_directly_entails_inBrief657_core countermodelDRUnbridgedAll hb,
    body_directly_entails_inBrief658_core countermodelDRUnbridgedAll hb,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h636; exact h636.2.2.2.2
  · intro h637; exact h637.2.2.2.1
  · intro h657; exact h657.2.2.1
  · intro h658; exact h658.2.2.2.2.2
  · intro hbun; exact hbun.ib636.2.2.2.2

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Proves all six implicit bridge structures (`IP-1420 .. IP-1425`) are strictly
uninhabitable on `countermodelDRUnbridgedAll`.
-/
theorem countermodel_descentAndResurrection_bridges_uninhabitable :
    ¬ IP1420_ApostlesCreedDescentVictoryFormulaBridge
        countermodelDRUnbridgedAll.christology
        countermodelDRUnbridgedAll.pastoral635
        countermodelDRUnbridgedAll.paschalUnityOfDescentAndThirdDayRising
        countermodelDRUnbridgedAll.realDeathAndSoulSojournAmongDead
        countermodelDRUnbridgedAll.deathAndDevilConqueredHeb2_14
        countermodelDRUnbridgedAll.apostlesCreedDescentConfessesRealDeathAndConquestForUs ∧
    ¬ IP1421_SoulUnitedToDivinePersonInDescentBridge
        countermodelDRUnbridgedAll.christology
        countermodelDRUnbridgedAll.soulJoinedDeadYetDescendedAsSavior
        countermodelDRUnbridgedAll.divinePersonReunitesSeparatedSoulAndBody
        countermodelDRUnbridgedAll.humanSoulUnitedToDivinePersonInDescent ∧
    ¬ IP1422_SheolDeliveranceToHeavenGatesBridge
        countermodelDRUnbridgedAll.eschatology
        countermodelDRUnbridgedAll.sheolDeprivedOfVisionBeforeRedeemer
        (countermodelDRUnbridgedAll.deliveredByChristDescent .sheolAbrahamBosomJust)
        countermodelDRUnbridgedAll.openedHeavensGatesForPriorJust ∧
    ¬ IP1423_EmptyTombIncorruptionSignBridge
        countermodelDRUnbridgedAll.emptyTombEssentialSignNotSoleDirectProof
        countermodelDRUnbridgedAll.linenClothsDisclosedNonHumanAbsence
        countermodelDRUnbridgedAll.trinitarianActionFatherRaisesSonBySpirit
        countermodelDRUnbridgedAll.emptyTombSignifiesInItselfCorruptionEscape ∧
    ¬ IP1424_EmptyTombPreparesEncounterBridge
        countermodelDRUnbridgedAll.emptyTombEssentialSignNotSoleDirectProof
        countermodelDRUnbridgedAll.womenFirstMessengersAndPeterConfirmsBrethren
        countermodelDRUnbridgedAll.faithProducedByGraceFromDirectEncounter
        countermodelDRUnbridgedAll.emptyTombPreparedDisciplesEncounter ∧
    ¬ IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
        countermodelDRUnbridgedAll.paschalNewLife
        countermodelDRUnbridgedAll.eschatology
        countermodelDRUnbridgedAll.justificationReinstatesGraceAndFilialAdoption
        countermodelDRUnbridgedAll.firstfruitsPrincipleOfFutureResurrection
        countermodelDRUnbridgedAll.col118Rom811SoulNowBodyLaterPartition := by
  have hb := countermodelDRUnbridgedAll_satisfies_body
  have hc36 := body_directly_entails_inBrief636_core countermodelDRUnbridgedAll hb
  have hc37 := body_directly_entails_inBrief637_core countermodelDRUnbridgedAll hb
  have hc57 := body_directly_entails_inBrief657_core countermodelDRUnbridgedAll hb
  have hc58 := body_directly_entails_inBrief658_core countermodelDRUnbridgedAll hb
  have hcan := hb.trinitarianReunionAndPaschalEfficacy.1
  simp only [HypostaticUnion.isCanonical, Bool.and_eq_true] at hcan
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.creedAndPastoralVictoryToInBrief636
      hc36.1 hc36.2.1 hb.pastoralAnchor635Intact.1
      hb.descentArticleAndPaschalUnity.1 hc36.2.2.1 hc36.2.2.2
  · intro hip1
    exact hip1.tombHypostaticContinuityToDescent
      hb.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hcan.1.1.1.1.2 hcan.1.1.1.2
      hc37.2.1
      hb.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip2
    exact hip2.abrahamsBosomReleaseToHeavenGates
      hb.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.1
      hb.sheolLiberationAndHellNonAbolition.1
      hc37.2.2
  · intro hip3
    exact hip3.essentialSignToIncorruptionEscape
      hc57.1 hc57.2 hb.trinitarianReunionAndPaschalEfficacy.2.1
  · intro hip4
    exact hip4.tombDiscoveryToEncounterPreparation
      hc57.1
      hb.apostolicKerygmaAndEyewitnesses.2.2.2.2.2.1
      hb.antiSubjectivismAndGlorifiedState.2.2.2.2.1
  · intro hip5
    exact hip5.graceAndFirstfruitsToSoulBodyPartition
      hc58.2.1 hc58.2.2.2.1 hc58.2.2.2.2 hc58.1 hc58.2.2.1

end FormalCCC.Models.Pillar1.DescentAndResurrection
