import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
import FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
import FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial
import FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1400 .. IP-1405`),
and Unbridged *In Brief* Countermodels for `P1_20_CrucifixionAndBurial`
(`CCC 595..630`, Tier 1, `inBriefBlock_18` / `B18` & `inBriefBlock_19` / `B19`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial`:
   - `CanonicalCrucifixionAndBurialModel` (`witnessCrucifixionModel`)
   - `CanonicalCrucifixionAndBurialBody` (`witnessCrucifixionBody`)
   - `CrucifixionAndBurialInBriefPredicates` (`witnessCrucifixionInBrief`, derived via
     `body_entails_crucifixionAndBurial_inBrief` consuming `witnessIP1400 .. witnessIP1405`)
2. Instantiates all six uncovered implicit bridges `IP-1400 .. IP-1405` from
   `FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial`.
3. Exports positive non-triviality witness theorems (`WIT-1400 .. WIT-1402`) proving
   multi-element separation across human recipients, redemptive agents, moral imputability
   cases, Christological natures and wills, Trinitarian hypostases, deontic evaluations and
   subjective culpability, sacramental modes and indelible character, `R4_PASTORAL` anchor
   IDs, and `adjCrucifixionNodes.length ≥ 2`.
4. Constructs explicit unbridged and boundary countermodels
   (`countermodelCrucifixionTrackABoundary`, `countermodelCrucifixionTrackBBoundary`,
   `countermodelCrucifixionUnbridgedAll`) proving `CanonicalCrucifixionAndBurialBody`,
   zero-bridge `InBrief619`, and all six direct Body cores
   (`620_core..623_core, 629_core, 630_core`) hold while bridged *In Brief* items fail
   when `IP-1400 .. IP-1405` are withheld.
-/

namespace FormalCCC.Models.Pillar1.CrucifixionAndBurial

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial
open FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
  (PassionAgentCategory)
open FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
  (JerusalemStanceKind RedemptiveSacrificeFacet PaschalSacramentalMode ChristBodySoulState)
open FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 595..618, 624..628`)
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
-/

/-- External Trinitarian operations across Christ's Passion and burial (`CCC 599, 614, 626`). -/
inductive WitnessCrucifixionOp where
  | calvaryOblation
  | tombCustodyAndPeace
  | paschalSacramentalEffusion
  deriving DecidableEq, Repr, BEq

/-- Created host carrier for *privatio boni* separating intact nature from moral blindness (`CCC 600`). -/
inductive WitnessCrucifixionPrivatioHost where
  | intactGraceHolder
  | blindedHistoricalActor
  deriving DecidableEq, Repr, BEq

/-- Multi-element human recipient carrier witnessing universal atonement (`CCC 605, 629`). -/
inductive WitnessCrucifixionHumanPerson where
  | ancientPatriarch
  | contemporaryBeliever
  | futureDescendant
  deriving DecidableEq, Repr, BEq

/-- Two-element redemptive-agent carrier separating the Incarnate Son from any creature (`CCC 605, 616`). -/
inductive WitnessRedemptiveAgent where
  | incarnateDivineSon
  | mereSinlessCreature
  deriving DecidableEq, Repr, BEq

/-- Two-element moral-imputability carrier separating personal fault from collective blame (`CCC 597`). -/
inductive WitnessImputabilityCase where
  | individualActorCase
  | laterCollectiveCase
  deriving DecidableEq, Repr, BEq

private def cruxOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem cruxOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ cruxOriginOpposed h h := by
  cases h <;>
    simp [cruxOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem cruxOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : cruxOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [cruxOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal, infinite, simple Creator domain (`CCC 599..600, 614`). -/
def witnessCruxCreator : CreatorDomain :=
  { label := "EternalLogosFatherGift"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Sinless assumed human nature domain of the Crucified Son (`CCC 602, 612, 624..627`). -/
def witnessCruxHumanCreature : CreatureDomain :=
  { label := "CrucifiedSinlessHumanity"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := false }

/-- Fallen Adamic historical agent domain (`CCC 598, 600, 602`). -/
def witnessCruxFallenCreature : CreatureDomain :=
  { label := "FallenHistoricalAgents"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 614, 626`). -/
def witnessCruxTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessCrucifixionOp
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
  opposedByOrigin := cruxOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (cruxOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (cruxOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Chalcedonian and Dyothelite Hypostatic Union across Passion and burial (`CCC 606, 612, 626`). -/
def witnessCruxUnion : HypostaticUnion where
  trinity := witnessCruxTrinity
  divineSpec :=
    { creator := witnessCruxCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessCruxHumanCreature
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

/-- Primary divine causality preserving created freedom (`CCC 599..600`). -/
def witnessCruxPrimaryCausality : PrimaryCausality where
  creator := witnessCruxCreator
  exNihilo := true
  sustainsInBeing := true
  movesWithoutViolatingFreedom := true

/-- Secondary created agency sustained by Primary Causality (`CCC 599`). -/
def witnessCruxSecondaryCausality : SecondaryCausality where
  createdAgent := witnessCruxFallenCreature
  sustainedByPrimary := true
  genuineCreatedEfficacy := true
  autonomousWithinCreatedOrder := true

/-- Anti-Manichaean *privatio boni* carrier (`CCC 600, 602`). -/
def witnessCruxPrivatio : PrivatioBoni where
  Being := WitnessCrucifixionPrivatioHost
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .intactGraceHolder
  suffersPrivation := fun b => b = .blindedHistoricalActor
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = .blindedHistoricalActor
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb => ⟨trivial, fun hf => by rw [hb] at hf; cases hf⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

/-- Original sin propagation baseline (`CCC 602`). -/
def witnessCruxOriginalSin : OriginalSinTransmission where
  humanNature :=
    { creatureProfile := witnessCruxFallenCreature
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

/-- Antecedent gratuitous saving grace (`CCC 604, 617, 628`). -/
def witnessCruxSavingGrace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

/-- Supernatural life bestowed in justification and immersion Baptism (`CCC 617, 628`). -/
def witnessCruxSupernaturalLife : SupernaturalLife where
  grace := witnessCruxSavingGrace
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Authentic human freedom of Christ laying down his life (`CCC 609, 612`). -/
def witnessCruxFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Graced merit cooperation (`CCC 615, 617`). -/
def witnessCruxMeritCooperation : GraceFreeWillCooperation where
  grace := witnessCruxSavingGrace
  freedom := witnessCruxFreedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

/-- Ordered voluntary intention of Christ's redemptive oblation (`CCC 606, 609, 612`). -/
def witnessCruxOfferingIntention : VoluntaryIntention where
  isDeliberate := true
  primaryEnd :=
    { targetLabel := "filialSelfOfferingToFather"
      conformsToTrueGood := true
      orderedToUltimateEnd := true
      isIntrinsicallyEvil := false }
  secondaryEnds := []
  directedToEcclesialAct := true

/-- Intrinsically disordered object of unjust trial condemnation (`CCC 597`). -/
def witnessUnjustTrialObj : MoralObject where
  objectLabel := "unjustCondemnationOfInnocent"
  conformsToTrueGood := false
  intrinsicallyEvil := true
  intrinsicallyDisordered := true

/-- Intrinsically disordered object of indiscriminate collective deicide libel (`CCC 597`). -/
def witnessCollectiveBlameObj : MoralObject where
  objectLabel := "indiscriminateCollectiveDeicideBlame"
  conformsToTrueGood := false
  intrinsicallyEvil := true
  intrinsicallyDisordered := true

/-- Integrally good object of truthful personal-liability judgment (`CCC 597`). -/
def witnessJustTruthObj : MoralObject where
  objectLabel := "truthfulNonCollectiveAccountability"
  conformsToTrueGood := true
  intrinsicallyEvil := false
  intrinsicallyDisordered := false

/-- Objectively evil `MoralAct` of collective deicide imputation (`CCC 597`). -/
def witnessCollectiveGuiltAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object := witnessCollectiveBlameObj
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "falseCollectiveScapegoating"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/-- Fully culpable `MoralAct` of knowing Christian relapse into sin (`CCC 598`). -/
def witnessChristianSinRelapseAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := "knowingBelieverMoralRelapse"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "willfulSinAgainstLight"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/-- Objectively evil yet subjectively `.nonImputable` ignorant trial act (`CCC 597`). -/
def witnessIgnorantTrialAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := true
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object := witnessUnjustTrialObj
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
  circumstances := []

/-- Integrally good `MoralAct` rejecting collective blame (`CCC 597`). -/
def witnessJustNonCollectiveAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object := witnessJustTruthObj
  intention := { voluntary := witnessCruxOfferingIntention }
  circumstances := []

private def mkCruxSacramentCfg (k : SacramentKind) (sign : String)
    (role : MinisterialRole) (triune : Bool) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := sign }
  form := { kind := k, isProperForm := true, trinitarianInvocation := triune }
  minister := { role := role, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
  intention := { voluntary := witnessCruxOfferingIntention, toDoWhatChurchDoes := true }
  recipient :=
    { isLivingHuman := true
      eligibleRecipient := true
      hasFaithOrEcclesialProxy := true
      freeOfMoralObstacle := true
      openToGrace := true }
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/-!
### 2. Constructive Instantiation of `CanonicalCrucifixionAndBurialModel` & `CanonicalCrucifixionAndBurialBody`
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
-/

/--
Constructive inhabited `CanonicalCrucifixionAndBurialModel` instantiating
`HypostaticUnion`, `PrimaryCausality`, `SecondaryCausality`, `PrivatioBoni`,
`OriginalSinTransmission`, `GraceFreeWillCooperation`, deontic `MoralAct`s (`597..598`),
Eucharist/Holy Orders/Baptism configurations (`610, 611, 628`), multi-element carriers,
all `3` verified `R4_PASTORAL` anchors (`595, 596, 618`), and the six bridged *In Brief*
propositions (`IP-1400 .. IP-1405`).
-/
def witnessCrucifixionModel : CanonicalCrucifixionAndBurialModel where
  christology := witnessCruxUnion
  creatorProfile := witnessCruxCreator
  creatureProfile := witnessCruxHumanCreature
  primaryCausality := witnessCruxPrimaryCausality
  secondaryAgency := witnessCruxSecondaryCausality
  privatio := witnessCruxPrivatio
  originalSin := witnessCruxOriginalSin
  savingGrace := witnessCruxSavingGrace
  justifiedLife := witnessCruxSupernaturalLife
  meritCooperation := witnessCruxMeritCooperation
  freeHumanResponse := witnessCruxFreedom
  christObedientFreedom := witnessCruxFreedom
  christOfferingIntention := witnessCruxOfferingIntention
  passionOp := .calvaryOblation
  unjustTrialObject := witnessUnjustTrialObj
  collectiveBlameObject := witnessCollectiveBlameObj
  justTruthObject := witnessJustTruthObj
  collectiveGuiltAntiDeicideAct := witnessCollectiveGuiltAct
  christianSinRelapseAct := witnessChristianSinRelapseAct
  ignorantTrialActorAct := witnessIgnorantTrialAct
  justNonCollectiveJudgmentAct := witnessJustNonCollectiveAct
  personalLiability := fun
    | .directTrialActor | .relapsingChristianBeliever =>
        PassionAgentCategory.directTrialActor ≠ .laterGenerationJewishPerson
    | _ => False
  lastSupperEucharistCfg := mkCruxSacramentCfg .eucharist "breadAndWine" .priest false
  apostolicPriesthoodCfg := mkCruxSacramentCfg .holyOrders "layingOnOfHands" .bishop false
  immersionBaptismCfg := mkCruxSacramentCfg .baptism "immersionWater" .priest true
  baptismalNewLife := witnessCruxSupernaturalLife
  HumanPerson := WitnessCrucifixionHumanPerson
  diedForPerson := fun p =>
    p = .ancientPatriarch ∨ p = .contemporaryBeliever ∨ p = .futureDescendant
  RedemptiveAgent := WitnessRedemptiveAgent
  uniqueDivineHumanRedeemer := .incarnateDivineSon
  mereSinlessCreature := .mereSinlessCreature
  MoralImputabilityCase := WitnessImputabilityCase
  individualActorCase := .individualActorCase
  laterCollectiveCase := .laterCollectiveCase
  r4Anchors := adjCrucifixionPastoralAnchors
  lpa595 := adjLpa595
  lpa596 := adjLpa596
  lpa618 := adjLpa618
  jerusalemStancesPresent := fun k =>
    match k with
    | .secretImperfectDisciple => JerusalemStanceKind.secretImperfectDisciple ≠ .politicallyMotivatedAccuser
    | .politicallyMotivatedAccuser => JerusalemStanceKind.politicallyMotivatedAccuser ≠ .ignorantManipulatedPopulace
    | .ignorantManipulatedPopulace => JerusalemStanceKind.ignorantManipulatedPopulace ≠ .secretImperfectDisciple
  secretDisciplesAndPostPentecostPriestsBelieved := adjLpa595.disposesToOpenReception = true
  caiaphasExpedientProphecyAndRomanPoliticalPressure := adjLpa596.disposesToOpenReception = true
  directParticipantJudgmentKnownToGodAlone := witnessJustNonCollectiveAct.evaluateObjective = .morallyGood
  noCollectiveGuiltOnJerusalemOrPosterity :=
    witnessCollectiveGuiltAct.object.isIntrinsicallyDisordered = true
  ignoranceMitigatesHistoricalTrialImputability :=
    witnessIgnorantTrialAct.evaluateSubjectiveCulpability = .nonImputable
  jewsNeverRejectedOrAccursedByScripture := witnessJustNonCollectiveAct.isIntegralGood = true
  sinnersMoralAuthorsOfPassion := witnessChristianSinRelapseAct.evaluateObjective = .morallyEvil
  knowingChristianRelapseMoreCulpable :=
    witnessChristianSinRelapseAct.evaluateSubjectiveCulpability ≠
    witnessIgnorantTrialAct.evaluateSubjectiveCulpability
  deathNotBlindChanceOrPassiveScript := witnessCruxPrimaryCausality.movesWithoutViolatingFreedom = true
  foreknownInSavingPlanPreservingFreedom := witnessCruxSecondaryCausality.genuineCreatedEfficacy = true
  eternalImmediacyPermitsBlindnessWithoutAuthorship := witnessCruxPrivatio.godIsAuthorOfMoralEvil = false
  scripturalSufferingServantRansomConfessedAndTaught :=
    RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .paschalDeliveranceLamb
  emmausAndApostlesTaughtServantMeaning :=
    RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .filialReparationGift
  preciousLambRansomInFallenFleshLikeness := witnessCruxOriginalSin.isCanonical = true
  solidarityWithSinnersWithoutPersonalReprobation := witnessCruxUnion.humanSpec.likeUsExceptSin = true
  fatherHandedOverSonToReconcileSinners := witnessCruxTrinity.father ≠ witnessCruxTrinity.son
  priorUnmeritedFatherlyLoveSendsExpiation := witnessCruxSavingGrace.gratuitouslyGiven = true
  sonSentAsExpiationWhileStillSinners := witnessCruxSupernaturalLife.isActive = true
  universalSalvificWillExcludesNoHuman :=
    WitnessCrucifixionHumanPerson.ancientPatriarch ≠ WitnessCrucifixionHumanPerson.futureDescendant
  manyContrastsUniqueRedeemerWithAllHumanity :=
    WitnessRedemptiveAgent.incarnateDivineSon ≠ WitnessRedemptiveAgent.mereSinlessCreature
  incarnateFilialMissionEmbracesFathersWill := witnessCruxUnion.humanWillCooperatingWithDivine = true
  onceForAllBodilyOfferingInLovingCommunion := witnessCruxUnion.humanWillNotOpposed = true
  wholeLifeDirectedToRedemptiveHourAndCup := witnessCruxOfferingIntention.isDeliberate = true
  baptistSignifiesServantAndPaschalLambRansom :=
    RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .sufferingServantExpiation
  humanHeartFreeInstrumentOfSovereignLove := witnessCruxFreedom.isAuthenticExercise = true
  sovereignFreedomInLayingDownLife := witnessCruxUnion.actsAttributedToSonPerson = true
  lastSupperFreeVoluntaryMemorialAnticipation :=
    (mkCruxSacramentCfg .eucharist "breadAndWine" .priest false).isValid = true
  sacramentalModesActive := fun m =>
    match m with
    | .lastSupperMemorialSacrifice => PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .baptismalImmersionBurial
    | .apostolicNewCovenantPriesthood => PaschalSacramentalMode.apostolicNewCovenantPriesthood ≠ .baptismalImmersionBurial
    | .baptismalImmersionBurial => PaschalSacramentalMode.baptismalImmersionBurial ≠ .lastSupperMemorialSacrifice
  eucharistMemorialAndApostolicPriesthoodInstituted :=
    (mkCruxSacramentCfg .holyOrders "layingOnOfHands" .bishop false).isValid = true
  gethsemaneCupAcceptedByHumanWillSubmission :=
    witnessCruxUnion.divineWill ≠ witnessCruxUnion.humanWill
  sinlessHumanNatureShrinksFromDeath :=
    ChristBodySoulState.earthlyPassibleUnion ≠ ChristBodySoulState.separatedInDeathYetHypostatic
  definitivePaschalAndNewCovenantReconciliationBlood :=
    RedemptiveSacrificeFacet.newCovenantCommunionBlood ≠ .paschalDeliveranceLamb
  uniqueTrinitarianFatherGiftAndSpiritSelfOffering :=
    witnessCruxTrinity.son ≠ witnessCruxTrinity.holySpirit
  servantSubstitutionAndAdamObedienceReversal :=
    witnessCruxMeritCooperation.isAuthenticMerit = true
  vicariousServantSatisfactionToFather :=
    RedemptiveSacrificeFacet.filialReparationGift ≠ .sufferingServantExpiation
  loveToEndAndHeadshipOfDivinePersonAvailForAll :=
    witnessCruxUnion.natureOwner witnessCruxUnion.humanNature = witnessCruxTrinity.son
  facetsActive := fun f =>
    match f with
    | .paschalDeliveranceLamb => RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .filialReparationGift
    | .sufferingServantExpiation => RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .filialReparationGift
    | .newCovenantCommunionBlood => RedemptiveSacrificeFacet.newCovenantCommunionBlood ≠ .filialReparationGift
    | .filialReparationGift => RedemptiveSacrificeFacet.filialReparationGift ≠ .paschalDeliveranceLamb
  trentUniqueSalvationSourceMeritedJustification := witnessCruxMeritCooperation.meritOrderEstablished = true
  liturgicalVenerationCrossAsSoleHope := adjLpa618.disposesToOpenReception = true
  disciplesAndMaryAssociatedWithUniqueCrossMediator := adjLpa618.anchor.node.cccId = 618
  crossOnlyLadderToHeaven :=
    WitnessRedemptiveAgent.incarnateDivineSon ≠ WitnessRedemptiveAgent.mereSinlessCreature
  tastedDeathSoulBodySeparatedOnHolySaturday :=
    ChristBodySoulState.earthlyPassibleUnion ≠ ChristBodySoulState.separatedInDeathYetHypostatic
  tastedDeathByGraceForEveryone := witnessCruxUnion.humanSpec.composition.hasMaterialBody = true
  holySaturdayGreatSabbathCosmicPeace :=
    ChristBodySoulState.separatedInDeathYetHypostatic ≠ ChristBodySoulState.reunitedGloriousIncorruption
  tombLinksPassibleAndRisenStatesInOnePerson :=
    witnessCruxUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  sonArrestedCorruptionAndSourceOfReunion :=
    witnessCruxUnion.natureOwner witnessCruxUnion.humanNature = witnessCruxTrinity.son
  bodyStatesOrdered := fun st =>
    match st with
    | .earthlyPassibleUnion => ChristBodySoulState.earthlyPassibleUnion ≠ .reunitedGloriousIncorruption
    | .separatedInDeathYetHypostatic => ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
    | .reunitedGloriousIncorruption => ChristBodySoulState.reunitedGloriousIncorruption ≠ .earthlyPassibleUnion
  onePersonRemainsUnitedToBothSeparatedSoulAndBody :=
    witnessCruxUnion.withoutDivision = true ∧ witnessCruxUnion.withoutSeparation = true
  noNestorianSplitAtDeath := witnessCruxUnion.withoutDivision = true
  realDeathYetCorpsePreservedFromCorruptionUntilThirdDay :=
    witnessCruxUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  thirdDayResurrectionSignifiedIncorruption :=
    ChristBodySoulState.separatedInDeathYetHypostatic ≠ ChristBodySoulState.reunitedGloriousIncorruption
  immersionBaptismSignifiesBurialIntoNewLife :=
    (mkCruxSacramentCfg .baptism "immersionWater" .priest true).isValid = true
  godInChristReconcilingWorldFormula2Cor5 :=
    witnessCruxSavingGrace.gratuitouslyGiven = true ∧
    witnessCruxTrinity.father ≠ witnessCruxTrinity.son
  lastSupperBothSymbolizedAndMadeReallyPresent :=
    (mkCruxSacramentCfg .eucharist "breadAndWine" .priest false).isValid = true ∧
    witnessCruxFreedom.isAuthenticExercise = true
  redemptionConsistsInLoveToEndRansom :=
    witnessCruxUnion.actsAttributedToSonPerson = true ∧
    WitnessRedemptiveAgent.incarnateDivineSon ≠ WitnessRedemptiveAgent.mereSinlessCreature
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis :=
    witnessCruxUnion.humanWillCooperatingWithDivine = true ∧
    witnessCruxMeritCooperation.isAuthenticMerit = true
  trulyIncarnateSonDiedAndWasBuried :=
    witnessCruxUnion.natureOwner witnessCruxUnion.humanNature = witnessCruxTrinity.son ∧
    witnessCruxUnion.humanSpec.composition.bodyReunitedAtResurrection = true
  personAssumedSeparatedPartsSoBodySawNoDecay :=
    witnessCruxUnion.withoutDivision = true ∧
    witnessCruxUnion.withoutSeparation = true

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Constructive witness proving `CanonicalCrucifixionAndBurialBody witnessCrucifixionModel`
is inhabited with zero gaps and zero custom axioms.
-/
theorem witnessCrucifixionBody : CanonicalCrucifixionAndBurialBody witnessCrucifixionModel where
  trialAndDeonticResponsibility :=
    ⟨(by intro h; cases h), (by intro h; cases h),
     adjudicated_crucifixion_pastoral_anchors_verified.1,
     adjudicated_crucifixion_pastoral_anchors_verified.2.1,
     adjudicated_crucifixion_pastoral_anchors_verified.2.2.1,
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

/-!
### 3. Concrete Instantiation of `IP-1400 .. IP-1405` & `CrucifixionAndBurialInBriefPredicates` (`B18` & `B19`)
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1400` (`IP1400_PaulineCosmicReconciliation2Cor5Bridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1400 : IP1400_PaulineCosmicReconciliation2Cor5Bridge
    witnessCrucifixionModel.savingGrace
    witnessCrucifixionModel.fatherHandedOverSonToReconcileSinners
    (witnessCrucifixionModel.priorUnmeritedFatherlyLoveSendsExpiation ∧
     witnessCrucifixionModel.sonSentAsExpiationWhileStillSinners)
    witnessCrucifixionModel.definitivePaschalAndNewCovenantReconciliationBlood
    witnessCrucifixionModel.godInChristReconcilingWorldFormula2Cor5 where
  expiationAndGiftTo2Cor5Reconciliation := fun hGrat hFath _ _ => ⟨hGrat, hFath⟩

/-- Concrete witness for `IP-1401` (`IP1401_LastSupperSymbolAndRealPresenceBridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1401 : IP1401_LastSupperSymbolAndRealPresenceBridge
    witnessCrucifixionModel.lastSupperEucharistCfg
    witnessCrucifixionModel.christObedientFreedom
    witnessCrucifixionModel.lastSupperFreeVoluntaryMemorialAnticipation
    witnessCrucifixionModel.eucharistMemorialAndApostolicPriesthoodInstituted
    witnessCrucifixionModel.lastSupperBothSymbolizedAndMadeReallyPresent where
  memorialInstitutionToSymbolAndRealPresence := fun _ hVal hFree _ _ => ⟨hVal, hFree⟩

/-- Concrete witness for `IP-1402` (`IP1402_RedemptionRansomLoveIdentityBridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1402 : IP1402_RedemptionRansomLoveIdentityBridge
    witnessCrucifixionModel.christology
    witnessCrucifixionModel.preciousLambRansomInFallenFleshLikeness
    witnessCrucifixionModel.manyContrastsUniqueRedeemerWithAllHumanity
    witnessCrucifixionModel.loveToEndAndHeadshipOfDivinePersonAvailForAll
    witnessCrucifixionModel.redemptionConsistsInLoveToEndRansom where
  ransomAndLoveToRedemptionIdentity := fun hActs _ hMany _ => ⟨hActs, hMany⟩

/-- Concrete witness for `IP-1403` (`IP1403_Phil2CrossObedienceServantBridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1403 : IP1403_Phil2CrossObedienceServantBridge
    witnessCrucifixionModel.christology
    (witnessCrucifixionModel.servantSubstitutionAndAdamObedienceReversal ∧
     witnessCrucifixionModel.vicariousServantSatisfactionToFather)
    witnessCrucifixionModel.trentUniqueSalvationSourceMeritedJustification
    witnessCrucifixionModel.phil2CrossObedienceFulfillsIs53AndRom5Synthesis where
  obedienceAndServantToPhil2CrossFormula := fun hCoop _ _ => ⟨hCoop, rfl⟩

/-- Concrete witness for `IP-1404` (`IP1404_IncarnateSonDeathBurialIdentityBridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1404 : IP1404_IncarnateSonDeathBurialIdentityBridge
    witnessCrucifixionModel.christology
    witnessCrucifixionModel.tastedDeathByGraceForEveryone
    witnessCrucifixionModel.tombLinksPassibleAndRisenStatesInOnePerson
    witnessCrucifixionModel.trulyIncarnateSonDiedAndWasBuried where
  tombUnionToIncarnateCreedalSubject := fun hOwn _ hLink => ⟨hOwn, hLink⟩

/-- Concrete witness for `IP-1405` (`IP1405_TombHypostaticIncorruptionActs13Bridge`) on `witnessCrucifixionModel`. -/
theorem witnessIP1405 : IP1405_TombHypostaticIncorruptionActs13Bridge
    witnessCrucifixionModel.christology
    witnessCrucifixionModel.onePersonRemainsUnitedToBothSeparatedSoulAndBody
    witnessCrucifixionModel.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
    witnessCrucifixionModel.personAssumedSeparatedPartsSoBodySawNoDecay where
  hypostaticTombStayToActs13Incorruption := fun hDiv hSep _ _ => ⟨hDiv, hSep⟩

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Constructive instantiation of `CrucifixionAndBurialInBriefPredicates witnessCrucifixionModel`
across `B18` (`619..623`) and `B19` (`629..630`) via `body_entails_crucifixionAndBurial_inBrief`
consuming `witnessCrucifixionBody` and `witnessIP1400 .. witnessIP1405`.
-/
theorem witnessCrucifixionInBrief :
    CrucifixionAndBurialInBriefPredicates witnessCrucifixionModel :=
  body_entails_crucifixionAndBurial_inBrief
    witnessCrucifixionModel
    witnessCrucifixionBody
    witnessIP1400
    witnessIP1401
    witnessIP1402
    witnessIP1403
    witnessIP1404
    witnessIP1405

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Verified application of anti-deicide and culpability separation, Dyothelite obedience,
Trinitarian and tomb hypostatic unity, Paschal sacramental invariance (`Eucharist`,
`Holy Orders`, `Baptism`), providence clearing God from moral evil, zero-bridge
`InBrief619`, round-trip Track A/B lifting, and transitive `BlindA ↔ BlindB` equivalence.
-/
theorem witness_crucifixion_guardrails_and_dual_blind_hold (g : Bool) :
    (witnessCrucifixionModel.collectiveGuiltAntiDeicideAct.evaluateObjective = .morallyEvil ∧
     ¬ witnessCrucifixionModel.personalLiability .jerusalemNonParticipant ∧
     ¬ witnessCrucifixionModel.personalLiability .laterGenerationJewishPerson ∧
     witnessCrucifixionModel.ignorantTrialActorAct.evaluateSubjectiveCulpability = .nonImputable ∧
     witnessCrucifixionModel.justNonCollectiveJudgmentAct.evaluateObjective = .morallyGood ∧
     witnessCrucifixionModel.christianSinRelapseAct.evaluateSubjectiveCulpability = .fullCulpability) ∧
    (witnessCrucifixionModel.christology.divineWill ≠ witnessCrucifixionModel.christology.humanWill ∧
     witnessCrucifixionModel.christology.divineNature ≠ witnessCrucifixionModel.christology.humanNature ∧
     witnessCrucifixionModel.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     witnessCrucifixionModel.privatio.godIsAuthorOfMoralEvil = false) ∧
    (({ witnessCrucifixionModel.lastSupperEucharistCfg with
          minister := { witnessCrucifixionModel.lastSupperEucharistCfg.minister with
                        isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament witnessCrucifixionModel.apostolicPriesthoodCfg).character.indelible = true ∧
     (evaluateSacrament witnessCrucifixionModel.immersionBaptismCfg).character.indelible = true ∧
     (evaluateSacrament witnessCrucifixionModel.lastSupperEucharistCfg).character.imprintsCharacter = false) ∧
    InBrief619 witnessCrucifixionModel ∧
    CanonicalCrucifixionAndBurialBody
      (blindAToCanonical (toBlindADoctrine witnessCrucifixionModel witnessCrucifixionBody)
        witnessCrucifixionModel.savingGrace
        witnessCrucifixionModel.justifiedLife
        witnessCrucifixionModel.baptismalNewLife
        witnessCrucifixionModel.meritCooperation
        witnessCrucifixionModel.christOfferingIntention
        witnessCrucifixionModel.justNonCollectiveJudgmentAct) ∧
    CanonicalCrucifixionAndBurialBody
      (blindBToCanonical (toBlindBSystem witnessCrucifixionModel witnessCrucifixionBody)
        witnessCrucifixionModel.passionOp) ∧
    ((FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief622
        (toBlindADoctrine witnessCrucifixionModel witnessCrucifixionBody) ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief622
        (toBlindBSystem witnessCrucifixionModel witnessCrucifixionBody)) ∧
     (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief623
        (toBlindADoctrine witnessCrucifixionModel witnessCrucifixionBody) ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief623
        (toBlindBSystem witnessCrucifixionModel witnessCrucifixionBody)) ∧
     (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief629
        (toBlindADoctrine witnessCrucifixionModel witnessCrucifixionBody) ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief629
        (toBlindBSystem witnessCrucifixionModel witnessCrucifixionBody))) := by
  have hdeo := adjudicated_crucifixion_deontic_antiDeicide_and_culpability
    witnessCrucifixionModel witnessCrucifixionBody
  have hdyo := adjudicated_crucifixion_dyothelite_trinitarian_and_burial_unity
    witnessCrucifixionModel witnessCrucifixionBody
  have hsac := adjudicated_crucifixion_sacramental_eucharist_orders_baptism
    witnessCrucifixionModel witnessCrucifixionBody g
  have hpro := adjudicated_crucifixion_providence_not_author_of_evil
    witnessCrucifixionModel witnessCrucifixionBody
  have hba := blindA_withKernelEnrichment_implies_canonicalBody
    (toBlindADoctrine witnessCrucifixionModel witnessCrucifixionBody)
    witnessCrucifixionModel.savingGrace
    witnessCrucifixionModel.justifiedLife
    witnessCrucifixionModel.baptismalNewLife
    witnessCrucifixionModel.meritCooperation
    witnessCrucifixionModel.christOfferingIntention
    witnessCrucifixionModel.justNonCollectiveJudgmentAct
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  have hbb := canonicalBody_implies_blindB witnessCrucifixionModel witnessCrucifixionBody
  have hbbLift := blindB_withKernelEnrichment_implies_canonicalBody
    (toBlindBSystem witnessCrucifixionModel witnessCrucifixionBody)
    hbb
    witnessCrucifixionModel.passionOp
    ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hib := blinda_inBrief_iff_blindb_via_canonical
    witnessCrucifixionModel witnessCrucifixionBody
    witnessIP1402 witnessIP1403 witnessIP1404 witnessIP1405
  exact
    ⟨⟨hdeo.1, hdeo.2.2.1, hdeo.2.2.2.1, hdeo.2.2.2.2.2.1, hdeo.2.2.2.2.2.2.1,
      hdeo.2.2.2.2.2.2.2.2.1⟩,
     ⟨hdyo.1.1, hdyo.2.2.1, hpro.1, hpro.2.1⟩,
     ⟨hsac.2.2.2.1, hsac.2.2.2.2.2.2.1, hsac.2.2.2.2.2.2.2.1, hsac.2.2.2.2.2.2.2.2⟩,
     body_directly_entails_inBrief619 witnessCrucifixionModel witnessCrucifixionBody,
     hba, hbbLift,
     ⟨hib.2.2.2.1, hib.2.2.2.2.1, hib.2.2.2.2.2.1⟩⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1400 .. WIT-1402`)
-/

/--
Constructive non-triviality witness proving pairwise distinctness across
`RedemptiveAgent`, `MoralImputabilityCase`, `HumanPerson`, Christological natures and
wills, Trinitarian hypostases, and Cluster `P1_20` Track A & Track B enum taxonomies
(`CCC 597, 605, 606, 610, 626`).
@non_trivial_witness id=WIT-1400 ccc_id=605 span=0..597 register=R1_ONTOLOGY
-/
theorem witnessCrucifixion_distinct_carriers_and_taxonomies :
    witnessCrucifixionModel.uniqueDivineHumanRedeemer ≠ witnessCrucifixionModel.mereSinlessCreature ∧
    witnessCrucifixionModel.individualActorCase ≠ witnessCrucifixionModel.laterCollectiveCase ∧
    WitnessCrucifixionHumanPerson.ancientPatriarch ≠ WitnessCrucifixionHumanPerson.futureDescendant ∧
    witnessCrucifixionModel.christology.divineNature ≠ witnessCrucifixionModel.christology.humanNature ∧
    witnessCrucifixionModel.christology.divineWill ≠ witnessCrucifixionModel.christology.humanWill ∧
    witnessCrucifixionModel.christology.trinity.father ≠ witnessCrucifixionModel.christology.trinity.son ∧
    witnessCrucifixionModel.christology.trinity.son ≠ witnessCrucifixionModel.christology.trinity.holySpirit ∧
    PassionAgentCategory.directTrialActor ≠ PassionAgentCategory.laterGenerationJewishPerson ∧
    JerusalemStanceKind.secretImperfectDisciple ≠ JerusalemStanceKind.politicallyMotivatedAccuser ∧
    RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ RedemptiveSacrificeFacet.sufferingServantExpiation ∧
    PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ PaschalSacramentalMode.baptismalImmersionBurial ∧
    ChristBodySoulState.earthlyPassibleUnion ≠ ChristBodySoulState.separatedInDeathYetHypostatic ∧
    ChristBodySoulState.separatedInDeathYetHypostatic ≠ ChristBodySoulState.reunitedGloriousIncorruption := by
  refine ⟨?_, ?_, ?_, witnessCruxUnion.twoDistinctNatures,
    hypostaticUnion_two_distinct_wills witnessCruxUnion,
    canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|HumanPerson| >= 2`,
`|RedemptiveAgent| >= 2`, `|MoralImputabilityCase| >= 2`, `|Will| >= 2`,
`adjCrucifixionNodes.length >= 2`) proving `CanonicalCrucifixionAndBurialBody` and
`CrucifixionAndBurialInBriefPredicates` hold simultaneously without domain collapse (`CCC 606`).
@non_trivial_witness id=WIT-1401 ccc_id=606 span=0..751 register=R1_ONTOLOGY
-/
theorem witnessCrucifixion_joint_satisfiability_nontrivial :
    ∃ (p1 p2 : witnessCrucifixionModel.HumanPerson)
      (r1 r2 : witnessCrucifixionModel.RedemptiveAgent)
      (c1 c2 : witnessCrucifixionModel.MoralImputabilityCase)
      (w1 w2 : witnessCrucifixionModel.christology.Will),
      p1 ≠ p2 ∧ r1 ≠ r2 ∧ c1 ≠ c2 ∧ w1 ≠ w2 ∧
      witnessCrucifixionModel.diedForPerson p1 ∧
      witnessCrucifixionModel.diedForPerson p2 ∧
      witnessCrucifixionModel.r4Anchors.length ≥ 2 ∧
      adjCrucifixionNodes.length ≥ 2 ∧
      CanonicalCrucifixionAndBurialBody witnessCrucifixionModel ∧
      CrucifixionAndBurialInBriefPredicates witnessCrucifixionModel := by
  refine ⟨.ancientPatriarch, .futureDescendant,
    .incarnateDivineSon, .mereSinlessCreature,
    .individualActorCase, .laterCollectiveCase,
    .divineWill, .humanWill,
    ?_, ?_, ?_, ?_,
    Or.inl rfl, Or.inr (Or.inr rfl),
    ?_, ?_,
    witnessCrucifixionBody, witnessCrucifixionInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · change adjCrucifixionPastoralAnchors.length ≥ 2
    rw [adjudicated_crucifixion_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_inBriefBlocks_B18_B19_aligned.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Deontic, sacramental, and pastoral non-collapse witness proving distinctness between
`justNonCollectiveJudgmentAct` and `collectiveGuiltAntiDeicideAct` (`morallyGood ≠ morallyEvil`),
knowing Christian relapse vs. ignorant trial actor culpability (`fullCulpability ≠ nonImputable`),
three distinct sacraments (`eucharist`, `holyOrders`, `baptism`) with character asymmetry,
distinct `R4_PASTORAL` anchor IDs (`595, 596, 618`), and `adjCrucifixionPastoralAnchors.length ≥ 2`.
@non_trivial_witness id=WIT-1402 ccc_id=597 span=0..1035 register=R3_DEONTIC
-/
theorem witnessCrucifixion_deontic_sacramental_and_pastoral_distinct :
    witnessCrucifixionModel.justNonCollectiveJudgmentAct ≠
      witnessCrucifixionModel.collectiveGuiltAntiDeicideAct ∧
    witnessCrucifixionModel.justNonCollectiveJudgmentAct.evaluateObjective ≠
      witnessCrucifixionModel.collectiveGuiltAntiDeicideAct.evaluateObjective ∧
    witnessCrucifixionModel.christianSinRelapseAct.evaluateSubjectiveCulpability ≠
      witnessCrucifixionModel.ignorantTrialActorAct.evaluateSubjectiveCulpability ∧
    witnessCrucifixionModel.lastSupperEucharistCfg.sacrament ≠
      witnessCrucifixionModel.apostolicPriesthoodCfg.sacrament ∧
    witnessCrucifixionModel.apostolicPriesthoodCfg.sacrament ≠
      witnessCrucifixionModel.immersionBaptismCfg.sacrament ∧
    (evaluateSacrament witnessCrucifixionModel.apostolicPriesthoodCfg).character.imprintsCharacter ≠
      (evaluateSacrament witnessCrucifixionModel.lastSupperEucharistCfg).character.imprintsCharacter ∧
    witnessCrucifixionModel.lpa595.anchor.node.cccId ≠ witnessCrucifixionModel.lpa596.anchor.node.cccId ∧
    witnessCrucifixionModel.lpa596.anchor.node.cccId ≠ witnessCrucifixionModel.lpa618.anchor.node.cccId ∧
    adjCrucifixionPastoralAnchors.length ≥ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hev : witnessCrucifixionModel.justNonCollectiveJudgmentAct.evaluateObjective =
        witnessCrucifixionModel.collectiveGuiltAntiDeicideAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [adjudicated_crucifixion_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/-!
### 5. Unbridged & Boundary *In Brief* Countermodels (`IP-1400 .. IP-1405` Withheld)
Prove `CanonicalCrucifixionAndBurialBody`, pure zero-bridge `InBrief619`, and all six direct
Body cores (`620_core..623_core, 629_core, 630_core`) hold while bridged *In Brief* conclusions
(`620..623, 629..630`) fail when `IP-1400 .. IP-1405` are omitted.
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
-/

/-- Track A vs. Track B boundary countermodel withholding `IP-1402, IP-1404, IP-1405` (`CCC 622, 629, 630`). -/
def countermodelCrucifixionTrackABoundary : CanonicalCrucifixionAndBurialModel :=
  { witnessCrucifixionModel with
    redemptionConsistsInLoveToEndRansom := False
    trulyIncarnateSonDiedAndWasBuried := False
    personAssumedSeparatedPartsSoBodySawNoDecay := False }

/--
`countermodelCrucifixionTrackABoundary` satisfies Body, Track A's direct `InBrief622, 629, 630`,
and Canonical `619..621, 623`, while falsifying Canonical/Track B `InBrief622, 629, 630`.
-/
theorem countermodel_crucifixion_622_629_630_trackB_boundary :
    CanonicalCrucifixionAndBurialBody countermodelCrucifixionTrackABoundary ∧
    InBrief619 countermodelCrucifixionTrackABoundary ∧
    InBrief620 countermodelCrucifixionTrackABoundary ∧
    InBrief621 countermodelCrucifixionTrackABoundary ∧
    InBrief623 countermodelCrucifixionTrackABoundary ∧
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief622
      (toBlindADoctrine countermodelCrucifixionTrackABoundary { witnessCrucifixionBody with }) ∧
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief629
      (toBlindADoctrine countermodelCrucifixionTrackABoundary { witnessCrucifixionBody with }) ∧
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief630
      (toBlindADoctrine countermodelCrucifixionTrackABoundary { witnessCrucifixionBody with }) ∧
    ¬ InBrief622 countermodelCrucifixionTrackABoundary ∧
    ¬ InBrief629 countermodelCrucifixionTrackABoundary ∧
    ¬ InBrief630 countermodelCrucifixionTrackABoundary := by
  have hb : CanonicalCrucifixionAndBurialBody countermodelCrucifixionTrackABoundary :=
    { witnessCrucifixionBody with }
  refine ⟨hb,
    body_directly_entails_inBrief619 countermodelCrucifixionTrackABoundary hb,
    body_entails_inBrief620 countermodelCrucifixionTrackABoundary hb witnessIP1400,
    body_entails_inBrief621 countermodelCrucifixionTrackABoundary hb witnessIP1401,
    body_entails_inBrief623 countermodelCrucifixionTrackABoundary hb witnessIP1403,
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief622
      (toBlindADoctrine countermodelCrucifixionTrackABoundary hb),
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief629
      (toBlindADoctrine countermodelCrucifixionTrackABoundary hb),
    FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief630
      (toBlindADoctrine countermodelCrucifixionTrackABoundary hb),
    ?_, ?_, ?_⟩
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2

/-- Track A vs. Track B boundary countermodel withholding solely `IP-1403` (`CCC 623`). -/
def countermodelCrucifixionTrackBBoundary : CanonicalCrucifixionAndBurialModel :=
  { witnessCrucifixionModel with
    phil2CrossObedienceFulfillsIs53AndRom5Synthesis := False }

/--
`countermodelCrucifixionTrackBBoundary` satisfies Body and Track B's direct `InBrief623`
while falsifying Canonical/Track A `InBrief623`.
-/
theorem countermodel_crucifixion_623_trackA_boundary :
    CanonicalCrucifixionAndBurialBody countermodelCrucifixionTrackBBoundary ∧
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief623
      (toBlindBSystem countermodelCrucifixionTrackBBoundary { witnessCrucifixionBody with }) ∧
    ¬ InBrief623 countermodelCrucifixionTrackBBoundary := by
  have hb : CanonicalCrucifixionAndBurialBody countermodelCrucifixionTrackBBoundary :=
    { witnessCrucifixionBody with }
  have hbb := canonicalBody_implies_blindB countermodelCrucifixionTrackBBoundary hb
  refine ⟨hb,
    FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.body_entails_inBrief_623
      (toBlindBSystem countermodelCrucifixionTrackBBoundary hb) hbb,
    ?_⟩
  intro h; exact h.2.2.2.2.2

/-- Master unbridged countermodel withholding all six bridge targets (`IP-1400 .. IP-1405`). -/
def countermodelCrucifixionUnbridgedAll : CanonicalCrucifixionAndBurialModel :=
  { witnessCrucifixionModel with
    godInChristReconcilingWorldFormula2Cor5 := False
    lastSupperBothSymbolizedAndMadeReallyPresent := False
    redemptionConsistsInLoveToEndRansom := False
    phil2CrossObedienceFulfillsIs53AndRom5Synthesis := False
    trulyIncarnateSonDiedAndWasBuried := False
    personAssumedSeparatedPartsSoBodySawNoDecay := False }

/-- `countermodelCrucifixionUnbridgedAll` still satisfies every Body law in `CanonicalCrucifixionAndBurialBody`. -/
theorem countermodelCrucifixionUnbridgedAll_satisfies_body :
    CanonicalCrucifixionAndBurialBody countermodelCrucifixionUnbridgedAll :=
  { witnessCrucifixionBody with }

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCrucifixionUnbridgedAll` satisfies
`CanonicalCrucifixionAndBurialBody`, direct zero-bridge `InBrief619`, and all six direct
Body cores (`620_core..623_core, 629_core, 630_core`), while falsifying bridged
`InBrief620..InBrief623`, `InBrief629`, `InBrief630`, and `CrucifixionAndBurialInBriefPredicates`.
-/
theorem countermodel_crucifixion_unbridged_inBrief_separation :
    CanonicalCrucifixionAndBurialBody countermodelCrucifixionUnbridgedAll ∧
    InBrief619 countermodelCrucifixionUnbridgedAll ∧
    (countermodelCrucifixionUnbridgedAll.priorUnmeritedFatherlyLoveSendsExpiation ∧
     countermodelCrucifixionUnbridgedAll.sonSentAsExpiationWhileStillSinners ∧
     countermodelCrucifixionUnbridgedAll.definitivePaschalAndNewCovenantReconciliationBlood) ∧
    (countermodelCrucifixionUnbridgedAll.christObedientFreedom.isAuthenticExercise = true ∧
     countermodelCrucifixionUnbridgedAll.sovereignFreedomInLayingDownLife ∧
     countermodelCrucifixionUnbridgedAll.lastSupperEucharistCfg.sacrament = .eucharist ∧
     countermodelCrucifixionUnbridgedAll.lastSupperEucharistCfg.isValid = true ∧
     countermodelCrucifixionUnbridgedAll.lastSupperFreeVoluntaryMemorialAnticipation) ∧
    (countermodelCrucifixionUnbridgedAll.preciousLambRansomInFallenFleshLikeness ∧
     countermodelCrucifixionUnbridgedAll.originalSin.isCanonical = true ∧
     countermodelCrucifixionUnbridgedAll.christology.actsAttributedToSonPerson = true ∧
     (∀ p : countermodelCrucifixionUnbridgedAll.HumanPerson,
       countermodelCrucifixionUnbridgedAll.diedForPerson p) ∧
     countermodelCrucifixionUnbridgedAll.manyContrastsUniqueRedeemerWithAllHumanity ∧
     countermodelCrucifixionUnbridgedAll.loveToEndAndHeadshipOfDivinePersonAvailForAll) ∧
    (countermodelCrucifixionUnbridgedAll.christology.humanWillCooperatingWithDivine = true ∧
     countermodelCrucifixionUnbridgedAll.gethsemaneCupAcceptedByHumanWillSubmission ∧
     countermodelCrucifixionUnbridgedAll.servantSubstitutionAndAdamObedienceReversal ∧
     countermodelCrucifixionUnbridgedAll.vicariousServantSatisfactionToFather ∧
     countermodelCrucifixionUnbridgedAll.trentUniqueSalvationSourceMeritedJustification) ∧
    (countermodelCrucifixionUnbridgedAll.christology.humanSpec.composition.hasMaterialBody = true ∧
     countermodelCrucifixionUnbridgedAll.christology.humanSpec.composition.hasSpiritualSoul = true ∧
     countermodelCrucifixionUnbridgedAll.christology.natureOwner
       countermodelCrucifixionUnbridgedAll.christology.divineNature =
       countermodelCrucifixionUnbridgedAll.christology.trinity.son ∧
     countermodelCrucifixionUnbridgedAll.christology.natureOwner
       countermodelCrucifixionUnbridgedAll.christology.humanNature =
       countermodelCrucifixionUnbridgedAll.christology.trinity.son ∧
     (∀ p : countermodelCrucifixionUnbridgedAll.HumanPerson,
       countermodelCrucifixionUnbridgedAll.diedForPerson p) ∧
     countermodelCrucifixionUnbridgedAll.tastedDeathByGraceForEveryone ∧
     countermodelCrucifixionUnbridgedAll.tastedDeathSoulBodySeparatedOnHolySaturday) ∧
    (countermodelCrucifixionUnbridgedAll.christology.natureOwner
       countermodelCrucifixionUnbridgedAll.christology.humanNature =
       countermodelCrucifixionUnbridgedAll.christology.trinity.son ∧
     countermodelCrucifixionUnbridgedAll.christology.withoutDivision = true ∧
     countermodelCrucifixionUnbridgedAll.christology.withoutSeparation = true ∧
     countermodelCrucifixionUnbridgedAll.onePersonRemainsUnitedToBothSeparatedSoulAndBody ∧
     countermodelCrucifixionUnbridgedAll.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay) ∧
    ¬ InBrief620 countermodelCrucifixionUnbridgedAll ∧
    ¬ InBrief621 countermodelCrucifixionUnbridgedAll ∧
    ¬ InBrief622 countermodelCrucifixionUnbridgedAll ∧
    ¬ InBrief623 countermodelCrucifixionUnbridgedAll ∧
    ¬ InBrief629 countermodelCrucifixionUnbridgedAll ∧
    ¬ InBrief630 countermodelCrucifixionUnbridgedAll ∧
    ¬ CrucifixionAndBurialInBriefPredicates countermodelCrucifixionUnbridgedAll := by
  have hb := countermodelCrucifixionUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief619 countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief620_core countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief621_core countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief622_core countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief623_core countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief629_core countermodelCrucifixionUnbridgedAll hb,
    body_directly_entails_inBrief630_core countermodelCrucifixionUnbridgedAll hb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.2.2
  · intro h; exact h.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2
  · intro h; exact h.ib620.2.2.2

/--
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Proves all six implicit bridge structures (`IP-1400 .. IP-1405`) are strictly
uninhabitable on `countermodelCrucifixionUnbridgedAll`.
-/
theorem countermodel_crucifixion_bridges_uninhabitable :
    ¬ IP1400_PaulineCosmicReconciliation2Cor5Bridge
        countermodelCrucifixionUnbridgedAll.savingGrace
        countermodelCrucifixionUnbridgedAll.fatherHandedOverSonToReconcileSinners
        (countermodelCrucifixionUnbridgedAll.priorUnmeritedFatherlyLoveSendsExpiation ∧
         countermodelCrucifixionUnbridgedAll.sonSentAsExpiationWhileStillSinners)
        countermodelCrucifixionUnbridgedAll.definitivePaschalAndNewCovenantReconciliationBlood
        countermodelCrucifixionUnbridgedAll.godInChristReconcilingWorldFormula2Cor5 ∧
    ¬ IP1401_LastSupperSymbolAndRealPresenceBridge
        countermodelCrucifixionUnbridgedAll.lastSupperEucharistCfg
        countermodelCrucifixionUnbridgedAll.christObedientFreedom
        countermodelCrucifixionUnbridgedAll.lastSupperFreeVoluntaryMemorialAnticipation
        countermodelCrucifixionUnbridgedAll.eucharistMemorialAndApostolicPriesthoodInstituted
        countermodelCrucifixionUnbridgedAll.lastSupperBothSymbolizedAndMadeReallyPresent ∧
    ¬ IP1402_RedemptionRansomLoveIdentityBridge
        countermodelCrucifixionUnbridgedAll.christology
        countermodelCrucifixionUnbridgedAll.preciousLambRansomInFallenFleshLikeness
        countermodelCrucifixionUnbridgedAll.manyContrastsUniqueRedeemerWithAllHumanity
        countermodelCrucifixionUnbridgedAll.loveToEndAndHeadshipOfDivinePersonAvailForAll
        countermodelCrucifixionUnbridgedAll.redemptionConsistsInLoveToEndRansom ∧
    ¬ IP1403_Phil2CrossObedienceServantBridge
        countermodelCrucifixionUnbridgedAll.christology
        (countermodelCrucifixionUnbridgedAll.servantSubstitutionAndAdamObedienceReversal ∧
         countermodelCrucifixionUnbridgedAll.vicariousServantSatisfactionToFather)
        countermodelCrucifixionUnbridgedAll.trentUniqueSalvationSourceMeritedJustification
        countermodelCrucifixionUnbridgedAll.phil2CrossObedienceFulfillsIs53AndRom5Synthesis ∧
    ¬ IP1404_IncarnateSonDeathBurialIdentityBridge
        countermodelCrucifixionUnbridgedAll.christology
        countermodelCrucifixionUnbridgedAll.tastedDeathByGraceForEveryone
        countermodelCrucifixionUnbridgedAll.tombLinksPassibleAndRisenStatesInOnePerson
        countermodelCrucifixionUnbridgedAll.trulyIncarnateSonDiedAndWasBuried ∧
    ¬ IP1405_TombHypostaticIncorruptionActs13Bridge
        countermodelCrucifixionUnbridgedAll.christology
        countermodelCrucifixionUnbridgedAll.onePersonRemainsUnitedToBothSeparatedSoulAndBody
        countermodelCrucifixionUnbridgedAll.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
        countermodelCrucifixionUnbridgedAll.personAssumedSeparatedPartsSoBodySawNoDecay := by
  have hb := countermodelCrucifixionUnbridgedAll_satisfies_body
  have hc20 := body_directly_entails_inBrief620_core countermodelCrucifixionUnbridgedAll hb
  have hc21 := body_directly_entails_inBrief621_core countermodelCrucifixionUnbridgedAll hb
  have hc22 := body_directly_entails_inBrief622_core countermodelCrucifixionUnbridgedAll hb
  have hc23 := body_directly_entails_inBrief623_core countermodelCrucifixionUnbridgedAll hb
  have hc29 := body_directly_entails_inBrief629_core countermodelCrucifixionUnbridgedAll hb
  have hc30 := body_directly_entails_inBrief630_core countermodelCrucifixionUnbridgedAll hb
  have hsp := hb.salvificPlanAndUniversalRedemption
  have hsc := hb.sacramentalEconomy
  have hbu := hb.burialAndIncorruption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.expiationAndGiftTo2Cor5Reconciliation
      hsp.2.2.2.2.2.2.2.2.2.2.2.1
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨hc20.1, hc20.2.1⟩ hc20.2.2
  · intro hip1
    exact hip1.memorialInstitutionToSymbolAndRealPresence
      hc21.2.2.1 hc21.2.2.2.1 hc21.1 hc21.2.2.2.2
      hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip2
    exact hip2.ransomAndLoveToRedemptionIdentity
      hc22.2.2.1 hc22.1 hc22.2.2.2.2.1 hc22.2.2.2.2.2
  · intro hip3
    exact hip3.obedienceAndServantToPhil2CrossFormula
      hc23.1 ⟨hc23.2.2.1, hc23.2.2.2.1⟩ hc23.2.2.2.2
  · intro hip4
    exact hip4.tombUnionToIncarnateCreedalSubject
      hc29.2.2.2.1 hc29.2.2.2.2.2.1 hbu.2.2.2.2.2.2.2.2.2.2.1
  · intro hip5
    exact hip5.hypostaticTombStayToActs13Incorruption
      hc30.2.1 hc30.2.2.1 hc30.2.2.2.1 hc30.2.2.2.2

end FormalCCC.Models.Pillar1.CrucifixionAndBurial
