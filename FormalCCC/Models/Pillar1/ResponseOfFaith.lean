import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ResponseOfFaith
import FormalCCC.BlindB.Pillar1.ResponseOfFaith
import FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith
import FormalCCC.Adjudicated.Pillar1.ResponseOfFaith

/-!
Constructive Model Witnesses and Unbridged Countermodels for Cluster
`P1_06_ResponseOfFaith` (`CCC 142..184`, `inBriefBlock_05`).

1. Instantiates all three structures declared in
   `FormalCCC.Adjudicated.Pillar1.ResponseOfFaith`:
   - `CanonicalResponseOfFaithModel` (`witnessResponseOfFaithModel`)
   - `CanonicalResponseOfFaithBody` (`witnessResponseOfFaithBody`)
   - `ResponseOfFaithInBriefPredicates` (`witnessResponseOfFaithInBrief`, derived
     via `body_entails_response_inBrief` from `witnessIP1120 .. witnessIP1127`).
2. Instantiates all eight uncovered implicit bridge premises `IP-1120 .. IP-1127`
   from `FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith`.
3. Proves constructive non-triviality and domain non-collapse across Creator vs.
   creature faith objects, Abraham vs. Mary witnesses, natural vs. revealed vs.
   contradicted truth claims, epistemic degrees, Trinitarian Persons, ecclesial
   communion, credal modes, motives of credibility, and the 3 `R4_PASTORAL` anchors.
4. Constructs explicit unbridged countermodels (`countermodelUnbridged180_184` and
   `countermodelUnbridgedAll`) proving that omitting `IP-1120 .. IP-1127` leaves
   `CanonicalResponseOfFaithBody` and direct `InBrief179` satisfiable while
   falsifying `InBrief176 .. InBrief178` and `InBrief180 .. InBrief184`.
-/

namespace FormalCCC.Models.Pillar1.ResponseOfFaith

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar1.ResponseOfFaith
  (FaithExemplar CredalSubjectMode)
open FormalCCC.BlindB.Pillar1.ResponseOfFaith
  (FaithObjectCategory CreedConfessionForm MotiveOfCredibilityKind FaithEpistemicDegree)
open FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith
open FormalCCC.Adjudicated.Pillar1.ResponseOfFaith

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Foundations (`CCC 142..175`)
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=159 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
-/

/-- Finite carrier distinguishing natural truths, revealed mysteries, and refuted claims (`CCC 159`). -/
inductive WitnessTruthClaim where
  | createdOrderIntelligibility
  | trinitarianIncarnationMystery
  | contradictedClaim
  deriving DecidableEq, Repr, BEq

/-- Natural-reason compatibility predicate for `WitnessTruthClaim`. -/
def witnessTrueInNaturalReason : WitnessTruthClaim → Prop
  | .createdOrderIntelligibility =>
      WitnessTruthClaim.createdOrderIntelligibility ≠ .contradictedClaim
  | .trinitarianIncarnationMystery =>
      WitnessTruthClaim.trinitarianIncarnationMystery ≠ .contradictedClaim
  | .contradictedClaim => False

/-- Revealed-faith truth predicate distinguishing revealed mysteries (`CCC 159`). -/
def witnessTrueInRevealedFaith : WitnessTruthClaim → Prop
  | .trinitarianIncarnationMystery =>
      WitnessTruthClaim.trinitarianIncarnationMystery ≠ .createdOrderIntelligibility
  | _ => False

/-- Finite carrier for external Trinitarian operations in revelation and faith. -/
inductive WitnessFaithAdExtraOp where
  | revelation
  | justification
  | illumination
  deriving DecidableEq, Repr, BEq

/-- Finite carrier distinguishing the Catholic Church from separated communities (`CCC 169..174`). -/
inductive WitnessChurchCommunity where
  | catholicCommunion
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Transcendent divine Creator profile (`CCC 150`). -/
def witnessCreatorDomain : CreatorDomain :=
  { label := "RevealerTriuneGod"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite human creature profile (`CCC 150, 154`). -/
def witnessCreatureDomain : CreatureDomain :=
  { label := "HumanBeliever"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Domain-separated analogical predication system blocking idolatrous creature-faith (`CCC 150`). -/
def witnessAnalogicalSystem : AnalogicalPredicationSystem where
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

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian carrier for `CCC 150..152`. -/
def witnessTrinityOntology : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessFaithAdExtraOp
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
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Gratuitous actual and sanctifying grace gift (`CCC 153`). -/
def witnessGraceGift : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

/-- Infused supernatural life of faith, hope, and charity (`CCC 153, 162`). -/
def witnessSupernaturalLife : SupernaturalLife :=
  { grace := witnessGraceGift
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/-- Authentic, uncoerced human freedom cooperating with grace (`CCC 154, 160`). -/
def witnessHumanFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

/-- Deliberate voluntary intention of the obedience of faith (`CCC 143, 155`). -/
def witnessFaithIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "obedienceOfFaith"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

/-- Grace-freedom synergy establishing authentic merit (`CCC 153..155`). -/
def witnessCooperation : GraceFreeWillCooperation :=
  { grace := witnessGraceGift
    freedom := witnessHumanFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

/-- Good-faith conscience judgment aligned with objective moral order (`CCC 160`). -/
def witnessConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

/-- Canonical ecclesial communion guarding the deposit of faith (`CCC 166..175`). -/
def witnessEcclesial : EcclesialCommunion where
  Community := WitnessChurchCommunity
  catholicChurch := .catholicCommunion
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
  hasFullnessOfMeans := fun c => c = .catholicCommunion
  hasRealSanctifyingElements := fun c =>
    c = .catholicCommunion ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicCommunion
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun c hc => Or.inl hc
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr rfl
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

/-- Proper Trinitarian baptismal sacramental form imparting faith and new life (`CCC 168`). -/
def witnessBaptismForm : SacramentalForm :=
  { kind := .baptism
    isProperForm := true
    trinitarianInvocation := true }

private theorem witnessCreator_ne_creature :
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain :=
  creator_ne_creature witnessCreatorDomain witnessCreatureDomain

private theorem witnessFaithObject_ne :
    FaithObjectCategory.triuneGodCreator ≠ FaithObjectCategory.finiteCreatureOrInstrument := by
  intro h; cases h

private theorem witnessExemplar_ne :
    FaithExemplar.abrahamFatherOfBelievers ≠ FaithExemplar.virginMaryPurestRealization := by
  intro h; cases h

private theorem witnessCredalMode_ne :
    CredalSubjectMode.personalBaptismalIBelieve ≠ CredalSubjectMode.conciliarLiturgicalWeBelieve := by
  intro h; cases h

private theorem witnessCreedForm_ne :
    CreedConfessionForm.personalApostlesCreed ≠ CreedConfessionForm.liturgicalNiceneCreed := by
  intro h; cases h

private theorem witnessTruthClaims_distinct :
    WitnessTruthClaim.createdOrderIntelligibility ≠ WitnessTruthClaim.trinitarianIncarnationMystery ∧
    WitnessTruthClaim.trinitarianIncarnationMystery ≠ WitnessTruthClaim.contradictedClaim ∧
    WitnessTruthClaim.createdOrderIntelligibility ≠ WitnessTruthClaim.contradictedClaim := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem witnessEpistemicDegrees_distinct :
    FaithEpistemicDegree.naturalHumanKnowledge ≠ FaithEpistemicDegree.pilgrimTheologicalFaith ∧
    FaithEpistemicDegree.pilgrimTheologicalFaith ≠ FaithEpistemicDegree.beatificVisionFaceToFace ∧
    FaithEpistemicDegree.naturalHumanKnowledge ≠ FaithEpistemicDegree.beatificVisionFaceToFace := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem witnessMotives_distinct :
    MotiveOfCredibilityKind.miraclesOfChristAndSaints ≠ MotiveOfCredibilityKind.fulfilledProphecies ∧
    MotiveOfCredibilityKind.churchGrowthAndHoliness ≠
      MotiveOfCredibilityKind.churchFruitfulnessAndStability := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

/-!
### 2. Constructive Instantiation of `CanonicalResponseOfFaithModel` and `CanonicalResponseOfFaithBody`
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=144 span=0..300 register=R3_DEONTIC
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=167 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalResponseOfFaithModel` combining Kernel grace,
freedom, cooperation, conscience, Trinitarian and ecclesial structures, baptismal
form, and verified `R4_PASTORAL` anchors (`CCC 147, 164, 165`).
-/
def witnessResponseOfFaithModel : CanonicalResponseOfFaithModel where
  analogical := witnessAnalogicalSystem
  trinity := witnessTrinityOntology
  grace := witnessGraceGift
  life := witnessSupernaturalLife
  freedom := witnessHumanFreedom
  faithIntention := witnessFaithIntention
  cooperation := witnessCooperation
  conscience := witnessConscience
  ecclesial := witnessEcclesial
  creator := witnessCreatorDomain
  creature := witnessCreatureDomain
  divineTarget := .divine witnessCreatorDomain
  creatureTarget := .creature witnessCreatureDomain
  baptismForm := witnessBaptismForm
  pastoral147 := adjLiturgicalAnchor_147
  pastoral164 := adjLiturgicalAnchor_164
  pastoral165 := adjLiturgicalAnchor_165
  FaithTargetKind := FaithObjectCategory
  godTarget := .triuneGodCreator
  creatureOnlyTarget := .finiteCreatureOrInstrument
  targetDomainOf := id
  WitnessRole := FaithExemplar
  abrahamWitness := .abrahamFatherOfBelievers
  maryWitness := .virginMaryPurestRealization
  TruthClaim := WitnessTruthClaim
  naturalTruth := .createdOrderIntelligibility
  revealedTruth := .trinitarianIncarnationMystery
  godEntity := .divine witnessCreatorDomain
  creatureEntity := .creature witnessCreatureDomain
  absoluteSelfEntrustmentValid := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature _ => False
  trueInNaturalReason := witnessTrueInNaturalReason
  trueInRevealedFaith := witnessTrueInRevealedFaith
  divineLoveInvitesIntoCompany :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  faithIsAdequateHumanResponse := witnessHumanFreedom.freeConsent = true
  fullSubmissionOfIntellectAndWill := witnessHumanFreedom.hasReasonAndWill = true
  wholeBeingAssentsToGodRevealer := witnessFaithIntention.isDeliberate = true
  obAudireFreelySubmitsToTruthItself :=
    witnessHumanFreedom.coercedOrCompelled = false ∧
    witnessCreatorDomain.isSimple = true
  abrahamDeparturePilgrimagePromiseSacrifice :=
    FaithExemplar.abrahamFatherOfBelievers ≠ FaithExemplar.virginMaryPurestRealization
  abrahamAssuranceOfHopedAndUnseen :=
    FaithEpistemicDegree.pilgrimTheologicalFaith ≠ FaithEpistemicDegree.naturalHumanKnowledge
  abrahamReckonedRighteousFatherOfAll := witnessSupernaturalLife.faith = true
  otAncestorsPointToGraceInChrist := adjLiturgicalAnchor_147.anchor.node.cccId = 147
  maryFiatPerfectEmbodiment :=
    FaithExemplar.virginMaryPurestRealization ≠ FaithExemplar.abrahamFatherOfBelievers
  maryFaithUnwaveringUntilCross := witnessGraceGift.gratuitouslyGiven = true
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent :=
    FaithObjectCategory.triuneGodCreator ≠ FaithObjectCategory.finiteCreatureOrInstrument
  justToEntrustWhollyToGod := witnessCreatorDomain.isInfinite = true
  futileAndFalseAbsoluteFaithInCreature :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  believingGodInseparableFromSonIncarnate :=
    witnessTrinityOntology.father ≠ witnessTrinityOntology.son
  sonAloneKnowsAndRevealsFather :=
    witnessTrinityOntology.generates witnessTrinityOntology.father witnessTrinityOntology.son
  believingSonRequiresSharingHolySpirit :=
    witnessTrinityOntology.son ≠ witnessTrinityOntology.holySpirit
  churchConfessesOneGodFatherSonSpirit :=
    witnessTrinityOntology.ousiaOf witnessTrinityOntology.father =
    witnessTrinityOntology.ousiaOf witnessTrinityOntology.holySpirit
  prevenientGraceAndInteriorSpiritHelpsRequired :=
    witnessCooperation.precedingDivineInitiative = true ∧
    witnessGraceGift.actualGrace = true
  authenticallyHumanActFittingDignity := witnessHumanFreedom.isAuthenticExercise = true
  interpersonalTrustAnalogySupportsDignity := witnessHumanFreedom.freeConsent = true
  intellectAssentsByWillMovedThroughGrace :=
    witnessCooperation.isAuthenticMerit = true ∧
    witnessHumanFreedom.cooperatingWithGrace = true
  motiveIsAuthorityOfNonDeceivingGod := witnessCreatorDomain.isSimple = true
  externalMotivesOfCredibilityJoined := fun k =>
    k = .miraclesOfChristAndSaints ∨
    k = .fulfilledProphecies ∨
    k = .churchGrowthAndHoliness ∨
    k = .churchFruitfulnessAndStability
  assentNotBlindImpulse :=
    MotiveOfCredibilityKind.miraclesOfChristAndSaints ≠ MotiveOfCredibilityKind.fulfilledProphecies
  certaintyExceedsHumanKnowledge :=
    FaithEpistemicDegree.pilgrimTheologicalFaith ≠ FaithEpistemicDegree.naturalHumanKnowledge
  difficultiesDoNotEqualDoubt := witnessSupernaturalLife.hope = true
  faithSeeksUnderstandingPerfectedBySpirit :=
    witnessGraceGift.indwellingTrinity = true
  methodicalMoralScienceHarmonizesWithFaith :=
    WitnessTruthClaim.createdOrderIntelligibility ≠ WitnessTruthClaim.contradictedClaim
  actOfFaithIntrinsicallyFreeNoCoercion := witnessHumanFreedom.coercedOrCompelled = false
  faithNecessaryForJustificationAndEternalLife := witnessSupernaturalLife.adoptedFilialStatus = true
  giftCanBeLostViaRejectedConscience := witnessConscience.followsJudgmentInGoodFaith = true
  perseveresByWordPrayerCharityAndHope :=
    witnessSupernaturalLife.charity = true ∧ witnessSupernaturalLife.hope = true
  foretasteOfBeatificVisionFaceToFace :=
    FaithEpistemicDegree.pilgrimTheologicalFaith ≠ FaithEpistemicDegree.beatificVisionFaceToFace
  pilgrimDarkTrialOfEvilAndSuffering := adjLiturgicalAnchor_164.anchor.node.cccId = 164
  cloudOfWitnessesSustainsPerseverance := adjLiturgicalAnchor_165.anchor.node.cccId = 165
  personalYetNonIsolatedChainOfBelievers :=
    CredalSubjectMode.personalBaptismalIBelieve ≠ CredalSubjectMode.conciliarLiturgicalWeBelieve
  creedConfessionsTaughtByMotherChurch := fun f =>
    f = .personalApostlesCreed ∨ f = .liturgicalNiceneCreed
  churchBelievesFirstAndSustainsViaBaptism :=
    witnessBaptismForm.kind = .baptism ∧ witnessEcclesial.isCanonical = true
  baptismImpartsFaithAndNewLife :=
    witnessBaptismForm.trinitarianInvocation = true ∧ witnessSupernaturalLife.faith = true
  salvationFromGodAloneChurchIsMotherAndTeacher :=
    witnessEcclesial.catholicChurch ≠ witnessEcclesial.separatedCommunity
  believeChurchAsMotherNotAuthorOfSalvation :=
    FaithObjectCategory.triuneGodCreator ≠ FaithObjectCategory.finiteCreatureOrInstrument
  faithTerminatesInRealitiesNotBareFormulas :=
    WitnessTruthClaim.trinitarianIncarnationMystery ≠ WitnessTruthClaim.contradictedClaim
  formulasExpressTransmitCelebrateFaith :=
    CreedConfessionForm.personalApostlesCreed ≠ CreedConfessionForm.liturgicalNiceneCreed
  churchGuardsDepositAndTeachesFaithLanguage :=
    witnessEcclesial.foundation.preservesApostolicDepositOfFaith = true
  oneFaithOneLordOneBaptismAcrossNations := witnessEcclesial.marks.isOne = true
  irenaeusSingleHouseOneSoulOneMouth := witnessEcclesial.marks.isCatholic = true
  traditionContentIdenticalAcrossLanguages := witnessEcclesial.marks.isApostolic = true
  spiritConstantlyRenewsDepositAndVessel :=
    witnessEcclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  revelationMadeThroughDeedsAndWords :=
    witnessTrinityOntology.father ≠ witnessTrinityOntology.son
  twofoldReferenceToWitnessingPersonAndTruth :=
    FaithObjectCategory.triuneGodCreator ≠ FaithObjectCategory.finiteCreatureOrInstrument
  deonticProhibitionBelieveOnlyTriuneGod :=
    witnessTrinityOntology.ousiaOf witnessTrinityOntology.son = witnessTrinityOntology.godOusia
  consciousHumanActMatchingDignity := witnessHumanFreedom.isAuthenticExercise = true
  cyprianGodAsFatherRequiresChurchAsMother :=
    witnessEcclesial.catholicChurch ≠ witnessEcclesial.separatedCommunity
  believeAllWrittenOrHandedDownProposedByChurch :=
    witnessEcclesial.foundation.preservesApostolicDepositOfFaith = true
  mk16_16BelieveAndBaptizedSavedOrCondemned :=
    witnessBaptismForm.kind = .baptism ∧ witnessSupernaturalLife.faith = true
  aquinasForetasteOfBlessedKnowledge :=
    FaithEpistemicDegree.pilgrimTheologicalFaith ≠ FaithEpistemicDegree.beatificVisionFaceToFace

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
Constructive witness proving `CanonicalResponseOfFaithBody witnessResponseOfFaithModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessResponseOfFaithBody :
    CanonicalResponseOfFaithBody witnessResponseOfFaithModel where
  divineFriendshipInvitation := ⟨witnessCreator_ne_creature, rfl⟩
  obedienceOfFaithSubmission := ⟨rfl, rfl⟩
  obAudireTruthGuarantee := ⟨rfl, rfl⟩
  abrahamWitness := ⟨witnessExemplar_ne, witnessEpistemicDegrees_distinct.1.symm, rfl⟩
  maryWitness := ⟨witnessExemplar_ne.symm, rfl⟩
  exemplarsDistinct := ⟨witnessExemplar_ne, witnessExemplar_ne⟩
  otAncestorsPointToChrist := rfl
  godIsCreator := ⟨witnessCreatorDomain, rfl⟩
  creatureIsCreature := ⟨witnessCreatureDomain, rfl⟩
  targetsDistinct := witnessFaithObject_ne
  personalAdherenceAndTruthAssent :=
    ⟨witnessFaithObject_ne, rfl, witnessCreator_ne_creature, rfl, rfl, rfl, rfl⟩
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
    ⟨rfl, witnessMotives_distinct.1, fun k => by
      cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))⟩
  certaintySurpassesNaturalKnowledge := ⟨witnessEpistemicDegrees_distinct.1.symm, rfl⟩
  fidesQuaerensIntellectum := rfl
  faithScienceHarmony :=
    ⟨fun c =>
      ⟨fun ⟨ht, hnt⟩ => hnt ht,
       fun hrev hnotnat => by
         cases c with
         | trinitarianIncarnationMystery =>
             exact hnotnat witnessTruthClaims_distinct.2.1
         | createdOrderIntelligibility => cases hrev
         | contradictedClaim => cases hrev⟩,
     witnessTruthClaims_distinct.2.2⟩
  salvationNecessity := rfl
  beatificForetaste := witnessEpistemicDegrees_distinct.2.1
  pilgrimTrialAndCloudOfWitnesses := ⟨rfl, rfl⟩
  nonSolitaryChainOfBelievers := witnessCredalMode_ne
  personalAndEcclesialCreeds :=
    ⟨witnessCredalMode_ne, fun f => by
      cases f
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
  churchBelievesFirstAndBaptizes := ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  godAloneSalvationAuthor :=
    ⟨(subsistitIn_preserves_fullness_and_outside_elements witnessEcclesial).2.2.2,
     witnessFaithObject_ne⟩
  realistSemanticsThroughFormulas := ⟨witnessTruthClaims_distinct.2.1, witnessCreedForm_ne⟩
  pillarAndBulwarkOfTruth := ⟨rfl, rfl⟩
  unityAcrossCultures := ⟨rfl, rfl, rfl, rfl⟩
  pastoralAnchorsExact :=
    ⟨rfl, rfl, rfl, rfl, adjLiturgicalAnchor_147.anchor.span_bounded.2, rfl,
     rfl, rfl, rfl, rfl, adjLiturgicalAnchor_164.anchor.span_bounded.2, rfl,
     rfl, rfl, rfl, rfl, adjLiturgicalAnchor_165.anchor.span_bounded.2, rfl⟩

/-!
### 3. Concrete Witnesses for `IP-1120 .. IP-1127` & `ResponseOfFaithInBriefPredicates` (`CCC 176..184`)
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=177 span=0..137 register=R1_ONTOLOGY
@provenance ccc_id=178 span=0..75 register=R3_DEONTIC
@provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=181 span=0..258 register=R2_SACRAMENTAL
@provenance ccc_id=182 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=183 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1120` (`IP1120_DeedsAndWordsDisclosureBridge`). -/
theorem witnessIP1120 : IP1120_DeedsAndWordsDisclosureBridge
    witnessResponseOfFaithModel.divineLoveInvitesIntoCompany
    witnessResponseOfFaithModel.wholeBeingAssentsToGodRevealer
    witnessResponseOfFaithModel.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
    witnessResponseOfFaithModel.intellectAssentsByWillMovedThroughGrace
    witnessResponseOfFaithModel.revelationMadeThroughDeedsAndWords where
  selfDisclosureEnactedThroughDeedsAndWords := fun _ _ _ _ => canonicalHypostasis_distinct.1

/-- Concrete witness for `IP-1121` (`IP1121_WitnessTrustReferenceBridge`). -/
theorem witnessIP1121 : IP1121_WitnessTrustReferenceBridge
    witnessResponseOfFaithModel.obAudireFreelySubmitsToTruthItself
    witnessResponseOfFaithModel.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
    witnessResponseOfFaithModel.motiveIsAuthorityOfNonDeceivingGod
    witnessResponseOfFaithModel.twofoldReferenceToWitnessingPersonAndTruth where
  testimonialTrustMediatesTruthAssent := fun _ _ _ => witnessFaithObject_ne

/-- Concrete witness for `IP-1122` (`IP1122_ExclusivelyTriuneBeliefDutyBridge`). -/
theorem witnessIP1122 : IP1122_ExclusivelyTriuneBeliefDutyBridge
    witnessResponseOfFaithModel.justToEntrustWhollyToGod
    witnessResponseOfFaithModel.futileAndFalseAbsoluteFaithInCreature
    witnessResponseOfFaithModel.believingGodInseparableFromSonIncarnate
    witnessResponseOfFaithModel.believingSonRequiresSharingHolySpirit
    witnessResponseOfFaithModel.churchConfessesOneGodFatherSonSpirit
    witnessResponseOfFaithModel.salvationFromGodAloneChurchIsMotherAndTeacher
    witnessResponseOfFaithModel.deonticProhibitionBelieveOnlyTriuneGod where
  triuneConfessionAndCreatureProhibitionYieldDuty := fun _ _ _ _ _ _ => rfl

/-- Concrete witness for `IP-1123` (`IP1123_ConsciousDignityActBridge`). -/
theorem witnessIP1123 : IP1123_ConsciousDignityActBridge
    witnessResponseOfFaithModel.freedom
    witnessResponseOfFaithModel.faithIntention
    witnessResponseOfFaithModel.authenticallyHumanActFittingDignity
    witnessResponseOfFaithModel.actOfFaithIntrinsicallyFreeNoCoercion
    witnessResponseOfFaithModel.consciousHumanActMatchingDignity where
  deliberateUncoercedActIsConsciousDignity := fun _ _ _ _ _ => rfl

/-- Concrete witness for `IP-1124` (`IP1124_CyprianEcclesialMaternityBridge`). -/
theorem witnessIP1124 : IP1124_CyprianEcclesialMaternityBridge
    witnessResponseOfFaithModel.personalYetNonIsolatedChainOfBelievers
    witnessResponseOfFaithModel.churchBelievesFirstAndSustainsViaBaptism
    witnessResponseOfFaithModel.salvationFromGodAloneChurchIsMotherAndTeacher
    witnessResponseOfFaithModel.cyprianGodAsFatherRequiresChurchAsMother where
  ecclesialMaternityConditionForDivinePaternity := fun _ _ h => h

/-- Concrete witness for `IP-1125` (`IP1125_DepositProposalCrossClusterBridge`). -/
theorem witnessIP1125 : IP1125_DepositProposalCrossClusterBridge
    witnessResponseOfFaithModel.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
    witnessResponseOfFaithModel.churchGuardsDepositAndTeachesFaithLanguage
    witnessResponseOfFaithModel.traditionContentIdenticalAcrossLanguages
    witnessResponseOfFaithModel.believeAllWrittenOrHandedDownProposedByChurch where
  guardedDepositCoversWrittenHandedDownProposed := fun _ h _ => h

/-- Concrete witness for `IP-1126` (`IP1126_Mk16BaptismalSalvationBridge`). -/
theorem witnessIP1126 : IP1126_Mk16BaptismalSalvationBridge
    witnessResponseOfFaithModel.faithNecessaryForJustificationAndEternalLife
    witnessResponseOfFaithModel.baptismForm
    witnessResponseOfFaithModel.baptismImpartsFaithAndNewLife
    witnessResponseOfFaithModel.mk16_16BelieveAndBaptizedSavedOrCondemned where
  faithNecessityWithBaptismYieldsMk16Clause := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- Concrete witness for `IP-1127` (`IP1127_AquinasBeatificKnowledgeBridge`). -/
theorem witnessIP1127 : IP1127_AquinasBeatificKnowledgeBridge
    witnessResponseOfFaithModel.foretasteOfBeatificVisionFaceToFace
    witnessResponseOfFaithModel.aquinasForetasteOfBlessedKnowledge where
  beatificVisionForetasteYieldsBlessedKnowledge := fun h => h

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Constructive instantiation of `ResponseOfFaithInBriefPredicates witnessResponseOfFaithModel`
via `body_entails_response_inBrief` using `witnessResponseOfFaithBody` and
`witnessIP1120 .. witnessIP1127`.
-/
theorem witnessResponseOfFaithInBrief :
    ResponseOfFaithInBriefPredicates witnessResponseOfFaithModel :=
  body_entails_response_inBrief
    witnessResponseOfFaithModel
    witnessResponseOfFaithBody
    witnessIP1120
    witnessIP1121
    witnessIP1122
    witnessIP1123
    witnessIP1124
    witnessIP1125
    witnessIP1126
    witnessIP1127

/--
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
Instantiation of all adjudicated anti-Pelagian, anti-coercion, anti-fideism,
anti-idolatry, and sacramental/Trinitarian guardrails on `witnessResponseOfFaithModel`.
-/
theorem witness_response_guardrails_hold :
    (witnessResponseOfFaithModel.grace.gratuitouslyGiven = true ∧
     witnessResponseOfFaithModel.freedom.freeConsent = true ∧
     witnessResponseOfFaithModel.freedom.coercedOrCompelled = false ∧
     witnessResponseOfFaithModel.methodicalMoralScienceHarmonizesWithFaith) ∧
    (witnessResponseOfFaithModel.godEntity ≠ witnessResponseOfFaithModel.creatureEntity ∧
     ¬ witnessResponseOfFaithModel.absoluteSelfEntrustmentValid
       witnessResponseOfFaithModel.creatureEntity ∧
     witnessResponseOfFaithModel.ecclesial.catholicChurch ≠
       witnessResponseOfFaithModel.ecclesial.separatedCommunity) ∧
    (witnessResponseOfFaithModel.trinity.father ≠ witnessResponseOfFaithModel.trinity.son ∧
     witnessResponseOfFaithModel.baptismForm.kind = .baptism ∧
     witnessResponseOfFaithModel.creedConfessionsTaughtByMotherChurch .personalApostlesCreed) := by
  have h1 := adjudicated_antiPelagian_antiCoercion_antiFideism
    witnessResponseOfFaithModel witnessResponseOfFaithBody
  have h2 := adjudicated_blocks_creature_faith_and_ecclesiolatry
    witnessResponseOfFaithModel witnessResponseOfFaithBody
  have h3 := adjudicated_ecclesial_sacramental_and_trinitarian_coherence
    witnessResponseOfFaithModel witnessResponseOfFaithBody
  exact ⟨⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1⟩,
    ⟨h2.1, h2.2.2.2.1, h2.2.2.2.2.2⟩,
    ⟨h3.1, h3.2.2.2.1, h3.2.2.2.2.2.2.1⟩⟩

/-!
### 4. Non-Triviality Witness Theorems (`WIT-1120 .. WIT-1122`)
-/

/--
Constructive non-triviality witness proving distinctness across God vs. creature
faith objects, divine vs. creaturely subjects, Abraham vs. Mary witnesses, natural
vs. revealed truth claims, Trinitarian Hypostases, ecclesial communion, and
personal vs. conciliar creedal modes.
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@non_trivial_witness id=WIT-1120 ccc_id=150 span=0..426 register=R3_DEONTIC
-/
theorem witnessResponseOfFaith_distinct_targets_exemplars_and_domains :
    witnessResponseOfFaithModel.godEntity ≠ witnessResponseOfFaithModel.creatureEntity ∧
    witnessResponseOfFaithModel.divineTarget ≠ witnessResponseOfFaithModel.creatureTarget ∧
    witnessResponseOfFaithModel.godTarget ≠ witnessResponseOfFaithModel.creatureOnlyTarget ∧
    witnessResponseOfFaithModel.abrahamWitness ≠ witnessResponseOfFaithModel.maryWitness ∧
    witnessResponseOfFaithModel.naturalTruth ≠ witnessResponseOfFaithModel.revealedTruth ∧
    witnessResponseOfFaithModel.trinity.father ≠ witnessResponseOfFaithModel.trinity.son ∧
    witnessResponseOfFaithModel.trinity.son ≠ witnessResponseOfFaithModel.trinity.holySpirit ∧
    witnessResponseOfFaithModel.ecclesial.catholicChurch ≠
      witnessResponseOfFaithModel.ecclesial.separatedCommunity ∧
    CredalSubjectMode.personalBaptismalIBelieve ≠
      CredalSubjectMode.conciliarLiturgicalWeBelieve := by
  refine ⟨witnessCreator_ne_creature, witnessCreator_ne_creature, witnessFaithObject_ne,
    witnessExemplar_ne, witnessTruthClaims_distinct.1,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    (subsistitIn_preserves_fullness_and_outside_elements witnessEcclesial).2.2.2,
    witnessCredalMode_ne⟩

/--
Joint satisfiability and non-degenerate epistemic witness proving distinct
faith target kinds, distinct truth claims separating natural reason, revealed
mysteries, and contradicted claims, three distinct epistemic degrees,
`CanonicalResponseOfFaithBody`, and `ResponseOfFaithInBriefPredicates`.
@provenance ccc_id=159 span=0..766 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-1121 ccc_id=159 span=0..766 register=R1_ONTOLOGY
-/
theorem witnessResponseOfFaith_joint_satisfiability_nontrivial :
    ∃ (tGod tCreat : witnessResponseOfFaithModel.FaithTargetKind)
      (cNat cRev cAbs : witnessResponseOfFaithModel.TruthClaim)
      (dNat dFaith dVis : FaithEpistemicDegree),
      tGod ≠ tCreat ∧
      cNat ≠ cRev ∧ cRev ≠ cAbs ∧ cNat ≠ cAbs ∧
      dNat ≠ dFaith ∧ dFaith ≠ dVis ∧ dNat ≠ dVis ∧
      witnessResponseOfFaithModel.trueInNaturalReason cNat ∧
      ¬ witnessResponseOfFaithModel.trueInRevealedFaith cNat ∧
      witnessResponseOfFaithModel.trueInRevealedFaith cRev ∧
      ¬ witnessResponseOfFaithModel.trueInNaturalReason cAbs ∧
      CanonicalResponseOfFaithBody witnessResponseOfFaithModel ∧
      ResponseOfFaithInBriefPredicates witnessResponseOfFaithModel := by
  refine ⟨.triuneGodCreator, .finiteCreatureOrInstrument,
    .createdOrderIntelligibility, .trinitarianIncarnationMystery, .contradictedClaim,
    .naturalHumanKnowledge, .pilgrimTheologicalFaith, .beatificVisionFaceToFace,
    witnessFaithObject_ne,
    witnessTruthClaims_distinct.1, witnessTruthClaims_distinct.2.1, witnessTruthClaims_distinct.2.2,
    witnessEpistemicDegrees_distinct.1, witnessEpistemicDegrees_distinct.2.1,
    witnessEpistemicDegrees_distinct.2.2,
    witnessTruthClaims_distinct.2.2, id, witnessTruthClaims_distinct.1.symm, id,
    witnessResponseOfFaithBody, witnessResponseOfFaithInBrief⟩

/--
Non-trivial distinctness witness over the three `R4_PASTORAL` anchor identifiers
(`147`, `164`, `165`), distinct motives of credibility, and distinct creedal confession
forms.
@provenance ccc_id=164 span=0..452 register=R4_PASTORAL
@non_trivial_witness id=WIT-1122 ccc_id=164 span=0..452 register=R4_PASTORAL
-/
theorem witnessResponseOfFaith_pastoral_creedal_and_motive_distinct :
    witnessResponseOfFaithModel.pastoral147.anchor.node.cccId ≠
      witnessResponseOfFaithModel.pastoral164.anchor.node.cccId ∧
    witnessResponseOfFaithModel.pastoral164.anchor.node.cccId ≠
      witnessResponseOfFaithModel.pastoral165.anchor.node.cccId ∧
    CreedConfessionForm.personalApostlesCreed ≠ CreedConfessionForm.liturgicalNiceneCreed ∧
    MotiveOfCredibilityKind.miraclesOfChristAndSaints ≠
      MotiveOfCredibilityKind.fulfilledProphecies ∧
    MotiveOfCredibilityKind.churchGrowthAndHoliness ≠
      MotiveOfCredibilityKind.churchFruitfulnessAndStability := by
  refine ⟨by decide, by decide, witnessCreedForm_ne,
    witnessMotives_distinct.1, witnessMotives_distinct.2⟩

/-!
### 5. Unbridged *In Brief* Countermodels (`CCC 176..184`)
Prove that `CanonicalResponseOfFaithBody` and direct `InBrief179` remain satisfiable
when uncovered bridge premises `IP-1120 .. IP-1127` are withheld, while
`InBrief176 .. InBrief178` and `InBrief180 .. InBrief184` genuinely fail.
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
-/

/-- Countermodel withholding specifically `IP-1123` (`InBrief180`) and `IP-1127` (`InBrief184`). -/
def countermodelUnbridged180_184 : CanonicalResponseOfFaithModel :=
  { witnessResponseOfFaithModel with
    consciousHumanActMatchingDignity := False
    aquinasForetasteOfBlessedKnowledge := False }

/-- `countermodelUnbridged180_184` satisfies `CanonicalResponseOfFaithBody` while falsifying `InBrief180` and `InBrief184`. -/
theorem countermodel_unbridged_180_and_184_fail :
    CanonicalResponseOfFaithBody countermodelUnbridged180_184 ∧
    ¬ InBrief180 countermodelUnbridged180_184 ∧
    ¬ InBrief184 countermodelUnbridged180_184 := by
  refine ⟨{ witnessResponseOfFaithBody with }, ?_, ?_⟩
  · intro h180
    exact h180.2.2.2.2.2
  · intro h184
    exact h184.2

/-- Master unbridged countermodel setting all eight bridge targets (`IP-1120 .. IP-1127`) to `False`. -/
def countermodelUnbridgedAll : CanonicalResponseOfFaithModel :=
  { witnessResponseOfFaithModel with
    revelationMadeThroughDeedsAndWords := False
    twofoldReferenceToWitnessingPersonAndTruth := False
    deonticProhibitionBelieveOnlyTriuneGod := False
    consciousHumanActMatchingDignity := False
    cyprianGodAsFatherRequiresChurchAsMother := False
    believeAllWrittenOrHandedDownProposedByChurch := False
    mk16_16BelieveAndBaptizedSavedOrCondemned := False
    aquinasForetasteOfBlessedKnowledge := False }

/-- `countermodelUnbridgedAll` still satisfies every Body constraint of `CanonicalResponseOfFaithBody`. -/
theorem countermodelUnbridgedAll_satisfies_body :
    CanonicalResponseOfFaithBody countermodelUnbridgedAll :=
  { witnessResponseOfFaithBody with }

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelUnbridgedAll` satisfies
`CanonicalResponseOfFaithBody` and direct `InBrief179` while falsifying all eight
bridged *In Brief* propositions (`InBrief176 .. InBrief178`, `InBrief180 .. InBrief184`)
and `ResponseOfFaithInBriefPredicates`.
-/
theorem countermodel_unbridged_all_inBrief_separation :
    CanonicalResponseOfFaithBody countermodelUnbridgedAll ∧
    InBrief179 countermodelUnbridgedAll ∧
    ¬ InBrief176 countermodelUnbridgedAll ∧
    ¬ InBrief177 countermodelUnbridgedAll ∧
    ¬ InBrief178 countermodelUnbridgedAll ∧
    ¬ InBrief180 countermodelUnbridgedAll ∧
    ¬ InBrief181 countermodelUnbridgedAll ∧
    ¬ InBrief182 countermodelUnbridgedAll ∧
    ¬ InBrief183 countermodelUnbridgedAll ∧
    ¬ InBrief184 countermodelUnbridgedAll ∧
    ¬ ResponseOfFaithInBriefPredicates countermodelUnbridgedAll := by
  refine ⟨countermodelUnbridgedAll_satisfies_body,
    body_directly_entails_inBrief179 countermodelUnbridgedAll countermodelUnbridgedAll_satisfies_body,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.2
  · intro h; exact h.2.2
  · intro h; exact h.2.2.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2
  · intro h; exact h.2.2
  · intro h; exact h.2
  · intro h; exact h.2
  · intro h; exact h.ib180.2.2.2.2.2

/--
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Proves `IP-1123` (`InBrief180`) and `IP-1127` (`InBrief184`) are uninhabitable on
`countermodelUnbridgedAll`.
-/
theorem countermodel_bridges_uninhabitable :
    ¬ IP1123_ConsciousDignityActBridge
        countermodelUnbridgedAll.freedom
        countermodelUnbridgedAll.faithIntention
        countermodelUnbridgedAll.authenticallyHumanActFittingDignity
        countermodelUnbridgedAll.actOfFaithIntrinsicallyFreeNoCoercion
        countermodelUnbridgedAll.consciousHumanActMatchingDignity ∧
    ¬ IP1127_AquinasBeatificKnowledgeBridge
        countermodelUnbridgedAll.foretasteOfBeatificVisionFaceToFace
        countermodelUnbridgedAll.aquinasForetasteOfBlessedKnowledge := by
  have hb := countermodelUnbridgedAll_satisfies_body
  constructor
  · intro hip3
    exact hip3.deliberateUncoercedActIsConsciousDignity
      hb.authenticallyHumanFreeAndReasonableAct.1
      hb.nobodyForcedBoundInConscienceNotCoerced.1
      hb.intellectWillGraceCooperation.1
      hb.authenticallyHumanFreeAndReasonableAct.2.2.2.1
      hb.nobodyForcedBoundInConscienceNotCoerced.2.2
  · intro hip7
    exact hip7.beatificVisionForetasteYieldsBlessedKnowledge hb.beatificForetaste

end FormalCCC.Models.Pillar1.ResponseOfFaith
