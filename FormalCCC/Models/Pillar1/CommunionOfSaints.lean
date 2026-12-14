import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.CommunionOfSaints
import FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints
import FormalCCC.Adjudicated.Pillar1.CommunionOfSaints

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1560 .. IP-1563`),
and Unbridged *In Brief* Countermodels for `P1_28_CommunionOfSaints`
(`CCC 946..962`, Tier 2, `inBriefBlock_29` / `B29`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.CommunionOfSaints`:
   - `CanonicalCommunionOfSaintsModel` (`witnessCommunionOfSaintsModel`)
   - `CanonicalCommunionOfSaintsBody` (`witnessCommunionOfSaintsBody`)
   - `CommunionOfSaintsInBriefPredicates` (`witnessCommunionOfSaintsInBrief`, derived via
     `body_entails_communionOfSaints_inBrief` consuming `witnessIP1560 .. witnessIP1563`)
2. Instantiates all four uncovered implicit bridges `IP-1560 .. IP-1563` from
   `FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints`.
3. Exports positive non-triviality witness theorems (`WIT-1560 .. WIT-1562`, within
   reserved `WIT-1560..1579`) proving multi-element distinctness across Trinitarian
   hypostases, ecclesial communities, Creator/martyr/pilgrim entities, five sharing
   domains, three Church states, honor modes, sacraments, deontic acts, consciences,
   and all three `R4_PASTORAL` anchors (`956, 957, 959`, `adjCommunionNodes.length ≥ 2`).
4. Constructs explicit unbridged countermodels (`countermodelCS_Unbridged960`,
   `countermodelCS_Unbridged961`, `countermodelCS_Unbridged961_FruitOnly`,
   `countermodelCS_Unbridged962`, `countermodelCS_UnbridgedAll`) proving
   `CanonicalCommunionOfSaintsBody` and direct Body cores (`960_core .. 962_core`) hold
   while bridged *In Brief* conclusions fail when `IP-1560 .. IP-1563` are omitted.
-/

namespace FormalCCC.Models.Pillar1.CommunionOfSaints

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints
open FormalCCC.BlindA.Pillar1.CommunionOfSaints
  (SaintsCommunionPastoralGenre SaintsPastoralAnchor SpiritualGoodsSharingDomain
   ChurchEschatologicalState SaintsHonorMode)
open FormalCCC.Adjudicated.Pillar1.CommunionOfSaints

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 946..959`)
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
-/

/-- External Trinitarian operations across ecclesial communion (`CCC 947..959`). -/
inductive WitnessCS_Operation where
  | ecclesialGraceCommunication
  | eucharisticSanctification
  | eschatologicalConsummation
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier preserving *subsistit in* distinction (`CCC 946..947`). -/
inductive WitnessCS_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical entity carrier separating Christ from martyrs and earthly pilgrims (`CCC 954, 957`). -/
inductive WitnessCS_Entity where
  | christRedeemerCreator
  | martyrWitnessCreature
  | earthlyPilgrimCreature
  deriving DecidableEq, Repr, BEq

private def csOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem csOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ csOriginOpposed h h := by
  cases h <;>
    simp [csOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem csOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : csOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [csOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 947, 951, 959`). -/
def witnessCS_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessCS_Operation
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
  opposedByOrigin := csOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (csOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (csOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Ecclesial Communion profile (`CCC 946..949`). -/
def witnessCS_Ecclesial : EcclesialCommunion where
  Community := WitnessCS_Community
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

/-- Canonical Eschatological Judgment profile preserving three Church states (`CCC 954, 958`). -/
def witnessCS_Eschatology : EschatologicalJudgment where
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

/-- Analogical predication system keeping Christ's Creator worship distinct from creature devotion (`CCC 957`). -/
def witnessCS_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessCS_Entity
  isCreator := fun e => e = .christRedeemerCreator
  isCreature := fun e => e = .martyrWitnessCreature ∨ e = .earthlyPilgrimCreature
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

/-- Constructive sacramental config factory for all seven sacraments (`CCC 948, 950, 958`). -/
def mkCS_SacramentCfg (k : SacramentKind) (endLbl : String) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .holyOrders => .bishop
    | _ => .priest
  let signLbl : String :=
    match k with
    | .baptism => "baptismalWater"
    | .eucharist => "eucharisticSpecies"
    | _ => "sacramentalSign"
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := signLbl }
    form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
    minister :=
      { role := role
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := endLbl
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
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

/-- Active supernatural life enriched in apostolic faith, hope, and charity (`CCC 949, 953`). -/
def witnessCS_ApostolicLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Active supernatural life sustaining charitable solidarity (`CCC 953`). -/
def witnessCS_CharityLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Authentic human freedom cooperating with grace (`CCC 952..953`). -/
def witnessCS_StewardFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Attuned conscience judgment (`CCC 952..953`). -/
def witnessCS_GoodConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

/-- Culpably negligent conscience judgment (`CCC 952..953`). -/
def witnessCS_CulpableConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

private def mkCS_GoodAct (objLbl endLbl ctxLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessCS_GoodConscience
  object :=
    { objectLabel := objLbl
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [{ kind := .context
       circumstanceLabel := ctxLbl
       isFitting := true
       hasGoodConsequence := true
       responsibilityModifier := .none }]

private def mkCS_EvilAct (objLbl endLbl ctxLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessCS_CulpableConscience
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
  circumstances :=
    [{ kind := .consequence
       circumstanceLabel := ctxLbl
       isFitting := false
       hasGoodConsequence := false
       responsibilityModifier := .none }]

/-- Integrally good temporal stewardship act (`CCC 952`). -/
def witnessStewardshipHelpAct : MoralAct :=
  mkCS_GoodAct "stewardshipMaterialAid" "relieveNeighborNeed" "ecclesialStewardship"

/-- Intrinsically disordered selfish hoarding act (`CCC 952`). -/
def witnessSelfishHoardingAct : MoralAct :=
  mkCS_EvilAct "hoardCommonGoods" "excludeNeedyMember" "greedBreach"

/-- Integrally good charitable solidarity act (`CCC 953`). -/
def witnessCharitableSolidarityAct : MoralAct :=
  mkCS_GoodAct "selflessCharityAct" "buildUpEcclesialBody" "communionCharity"

/-- Intrinsically disordered sinful breach act (`CCC 953`). -/
def witnessCommittingSinAct : MoralAct :=
  mkCS_EvilAct "willfulMortalOffense" "injureBodyUnity" "sinfulFracture"

/-!
### 2. Constructive Instantiation of `CanonicalCommunionOfSaintsModel` & `CanonicalCommunionOfSaintsBody`
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalCommunionOfSaintsModel` uniting ecclesial communion,
Trinitarian ontology, eschatology, analogical creator/creature separation, all seven
sacramental configs + `958` suffrages, deontic acts (`952..953`), and all `3`
`R4_PASTORAL` anchors (`956, 957, 959`).
-/
def witnessCommunionOfSaintsModel : CanonicalCommunionOfSaintsModel where
  ecclesial := witnessCS_Ecclesial
  trinity := witnessCS_Trinity
  eschatology := witnessCS_Eschatology
  analogical := witnessCS_Analogical
  christCreatorEntity := .christRedeemerCreator
  martyrCreatureEntity := .martyrWitnessCreature
  pilgrimCreatureEntity := .earthlyPilgrimCreature
  baptismCfg := mkCS_SacramentCfg .baptism "ecclesialInitiation"
  eucharistCfg := mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity"
  suffrageEucharistCfg := mkCS_SacramentCfg .eucharist "eucharisticSuffrageForDeceased"
  sacramentalLinkCfg := fun k => mkCS_SacramentCfg k "sacramentalBodyBond"
  apostolicLife := witnessCS_ApostolicLife
  charityLife := witnessCS_CharityLife
  stewardFreedom := witnessCS_StewardFreedom
  stewardshipHelpAct := witnessStewardshipHelpAct
  selfishHoardingAct := witnessSelfishHoardingAct
  charitableSolidarityAct := witnessCharitableSolidarityAct
  committingSinAct := witnessCommittingSinAct
  goodsDomainHeld := fun d =>
    match d with
    | .apostolicFaithDeposit =>
        SpiritualGoodsSharingDomain.apostolicFaithDeposit ≠ .charitySolidarity
    | .sacramentalBonds =>
        SpiritualGoodsSharingDomain.sacramentalBonds ≠ .charitySolidarity
    | .spiritualCharisms =>
        SpiritualGoodsSharingDomain.spiritualCharisms ≠ .charitySolidarity
    | .temporalStewardship =>
        SpiritualGoodsSharingDomain.temporalStewardship ≠ .charitySolidarity
    | .charitySolidarity =>
        SpiritualGoodsSharingDomain.charitySolidarity ≠ .apostolicFaithDeposit
  goodsDomainWitness := fun
    | .apostolicFaithDeposit => 0
    | .sacramentalBonds => 1
    | .spiritualCharisms => 2
    | .temporalStewardship => 3
    | .charitySolidarity => 4
  churchStateActive := fun s =>
    match s with
    | .earthlyPilgrims =>
        ChurchEschatologicalState.earthlyPilgrims ≠ .blessedInHeavenlyGlory
    | .deceasedBeingPurified =>
        ChurchEschatologicalState.deceasedBeingPurified ≠ .blessedInHeavenlyGlory
    | .blessedInHeavenlyGlory =>
        ChurchEschatologicalState.blessedInHeavenlyGlory ≠ .earthlyPilgrims
  churchStateWitness := fun
    | .earthlyPilgrims => 0
    | .deceasedBeingPurified => 1
    | .blessedInHeavenlyGlory => 2
  honorModeDistinguished := fun m e =>
    match m with
    | .divineWorshipOfChristSon => e = .christRedeemerCreator
    | .fraternalDevotionToMartyrs => e = .martyrWitnessCreature
  pa956 := adjPastoralAnchor_956
  pa957 := adjPastoralAnchor_957
  pa959 := adjPastoralAnchor_959
  heavenlySaintsCloselyUnitedToChristFixChurchHoliness :=
    adjPastoralAnchor_956.node.cccId = 956 ∧ witnessCS_Ecclesial.marks.isHoly = true
  heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator :=
    adjPastoralAnchor_956.node.cccId = 956 ∧
    witnessCS_Analogical.isCreator .christRedeemerCreator
  heavenlyFraternalConcernHelpsEarthlyWeakness := adjPastoralAnchor_956.node.cccId = 956
  memoryCherishedBeyondExampleToStrengthenSpiritUnion :=
    adjPastoralAnchor_957.node.cccId = 957 ∧
    witnessCS_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  devotionJoinsFaithfulToFountainChrist := adjPastoralAnchor_957.node.cccId = 957
  adorationOfGodSonSeparatedFromFraternalImitationOfMartyrs :=
    SaintsHonorMode.divineWorshipOfChristSon ≠ .fraternalDevotionToMartyrs
  filialLoveAndTrinitarianPraiseFulfillDeepestVocation :=
    adjPastoralAnchor_959.node.cccId = 959 ∧
    witnessCS_Trinity.father ≠ witnessCS_Trinity.son
  creedalExplanationOfHolyCatholicChurchAsAssemblyOfSaints :=
    witnessCS_Ecclesial.isCanonical = true
  faithfulFormOneBodyUnderChristHead :=
    witnessCS_Ecclesial.isCanonical = true ∧
    witnessCS_Trinity.ousiaOf witnessCS_Trinity.son = witnessCS_Trinity.godOusia
  christRichesCommunicatedViaSacraments :=
    (mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity").isValid = true
  oneSpiritGovernsCommonTreasury :=
    witnessCS_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  easternSanctaSanctisProclaimedBeforeCommunion :=
    (mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity").isLicit = true
  sanctiFedByEucharistGrowAndShareKoinoniaInWorld :=
    (mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity").isFruitful = true
  jerusalemApostolicTeachingFellowshipBreadPrayers :=
    witnessCS_ApostolicLife.isActive = true ∧ witnessCS_ApostolicLife.faith = true
  faithTreasureEnrichedBySharing := witnessCS_ApostolicLife.hope = true
  spiritDistributesCharismsForCommonGood := witnessCS_Trinity.son ≠ witnessCS_Trinity.holySpirit
  fruitOfAllSacramentsBelongsToAllFaithful :=
    (mkCS_SacramentCfg .baptism "ecclesialInitiation").isFruitful = true ∧
    (mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity").isFruitful = true
  temporalGoodsHeldInCommonAsLordsSteward :=
    witnessStewardshipHelpAct.evaluateObjective = .morallyGood
  readyToAidNeedyAndNeighbors := witnessStewardshipHelpAct.isIntegralGood = true
  solidarityAcrossLivingAndDead :=
    witnessCS_Eschatology.purgatoryAssuredOfSalvation = true ∧
    witnessCharitableSolidarityAct.isIntegralGood = true
  leastCharitableActProfitsAllLivingAndDead :=
    witnessCharitableSolidarityAct.evaluateObjective = .morallyGood
  everySinHarmsCommunion := witnessCommittingSinAct.object.isIntrinsicallyDisordered = true
  varyingDegreesShareSameCharityAndPraise :=
    ChurchEschatologicalState.earthlyPilgrims ≠ .blessedInHeavenlyGlory
  allInChristFormOneChurch :=
    ChurchEschatologicalState.deceasedBeingPurified ≠ .blessedInHeavenlyGlory
  unbrokenUnionReinforcedByGoodsExchange :=
    witnessCS_Eschatology.generalRevealsCosmicMeaning = true
  ecclesialSuffragesForDeceasedFromEarliestDays :=
    (mkCS_SacramentCfg .eucharist "eucharisticSuffrageForDeceased").isValid = true
  suffragesHelpDeadAndMakeTheirIntercessionEffective :=
    (mkCS_SacramentCfg .eucharist "eucharisticSuffrageForDeceased").isLicit = true ∧
    witnessCS_Eschatology.purgatoryDistinctFromHell = true
  eucharistRepresentsAndEffectsUnityLG3 :=
    (mkCS_SacramentCfg .eucharist "ecclesialEucharisticUnity").sacrament = .eucharist ∧
    witnessCS_Ecclesial.isCanonical = true
  christDiedForAll2Cor5_15 :=
    witnessCharitableSolidarityAct.evaluateObjective = .morallyGood ∧
    witnessCS_Trinity.son ≠ witnessCS_Trinity.father
  doingAndSufferingInChristBearsFruitForAll :=
    witnessCS_Eschatology.purgatoryAssuredOfSalvation = true ∧
    witnessCharitableSolidarityAct.isIntegralGood = true
  mercifulLoveAndSaintsAttentiveCPG30 :=
    adjPastoralAnchor_956.node.cccId = 956 ∧
    witnessCS_Eschatology.purgatoryAssuredOfSalvation = true

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
Constructive witness proving `CanonicalCommunionOfSaintsBody witnessCommunionOfSaintsModel`
is inhabited with zero gaps and zero custom axioms.
-/
theorem witnessCommunionOfSaintsBody :
    CanonicalCommunionOfSaintsBody witnessCommunionOfSaintsModel where
  spiritualGoodsCommunion :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl,
     rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl, canonicalHypostasis_distinct.2.1,
     (fun d => by cases d <;> intro h <;> cases h),
     (fun d1 d2 hne => by cases d1 <;> cases d2 <;> simp [witnessCommunionOfSaintsModel] at hne ⊢)⟩
  sacramentalCommunionAndSuffrages :=
    ⟨⟨rfl, rfl⟩,
     (fun k => by cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩),
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩⟩
  deonticStewardshipAndSolidarity :=
    ⟨rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  threeStatesAndWorshipBoundary :=
    ⟨(fun s => by cases s <;> intro h <;> cases h),
     (fun s1 s2 hne => by cases s1 <;> cases s2 <;> simp [witnessCommunionOfSaintsModel] at hne ⊢),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, Or.inl rfl, Or.inr rfl, (by intro h; cases h),
     rfl,
     (fun e he hwor => by
       rcases he with h1 | h2
       · rw [h1] at hwor; cases hwor
       · rw [h2] at hwor; cases hwor),
     rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl,
     (by intro h; cases h),
     ⟨rfl, canonicalHypostasis_distinct.1⟩⟩

/-!
### 3. Concrete Instantiation of `IP-1560 .. IP-1563` & `CommunionOfSaintsInBriefPredicates` (`CCC 960..962`)
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1560` (`IP1560_LG3EucharistSignAndEffectBridge`). -/
theorem witnessIP1560 : IP1560_LG3EucharistSignAndEffectBridge
    witnessCommunionOfSaintsModel.eucharistCfg
    witnessCommunionOfSaintsModel.faithfulFormOneBodyUnderChristHead
    witnessCommunionOfSaintsModel.eucharistRepresentsAndEffectsUnityLG3 where
  sacramentalEfficacyToLG3DualFormula := fun he _ _ hbody => ⟨he, hbody.1⟩

/-- Concrete witness for `IP-1561` (`IP1561_ChristDiedForAllAtonementBridge`). -/
theorem witnessIP1561 : IP1561_ChristDiedForAllAtonementBridge
    witnessCommunionOfSaintsModel.sanctiFedByEucharistGrowAndShareKoinoniaInWorld
    witnessCommunionOfSaintsModel.solidarityAcrossLivingAndDead
    witnessCommunionOfSaintsModel.christDiedForAll2Cor5_15 where
  solidarityToUniversalAtonement := fun _ _ => ⟨rfl, canonicalHypostasis_distinct.1.symm⟩

/-- Concrete witness for `IP-1562` (`IP1562_RedemptiveSufferingFruitInChristBridge`). -/
theorem witnessIP1562 : IP1562_RedemptiveSufferingFruitInChristBridge
    witnessCommunionOfSaintsModel.leastCharitableActProfitsAllLivingAndDead
    witnessCommunionOfSaintsModel.christDiedForAll2Cor5_15
    witnessCommunionOfSaintsModel.doingAndSufferingInChristBearsFruitForAll where
  charityAndAtonementToSufferingFruit := fun _ _ => ⟨rfl, rfl⟩

/-- Concrete witness for `IP-1563` (`IP1563_CPG30MercifulLoveAttentionToPrayerBridge`). -/
theorem witnessIP1563 : IP1563_CPG30MercifulLoveAttentionToPrayerBridge
    witnessCommunionOfSaintsModel.eschatology
    (witnessCommunionOfSaintsModel.churchStateActive .earthlyPilgrims)
    (witnessCommunionOfSaintsModel.churchStateActive .deceasedBeingPurified)
    (witnessCommunionOfSaintsModel.churchStateActive .blessedInHeavenlyGlory)
    witnessCommunionOfSaintsModel.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator
    witnessCommunionOfSaintsModel.suffragesHelpDeadAndMakeTheirIntercessionEffective
    witnessCommunionOfSaintsModel.mercifulLoveAndSaintsAttentiveCPG30 where
  threeStatesAndSuffragesToCPG30 := fun hpur _ _ _ hinter _ => ⟨hinter.1, hpur⟩

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Constructive instantiation of `CommunionOfSaintsInBriefPredicates witnessCommunionOfSaintsModel`
via `body_entails_communionOfSaints_inBrief` consuming `witnessCommunionOfSaintsBody`
and `witnessIP1560 .. witnessIP1563`.
-/
theorem witnessCommunionOfSaintsInBrief :
    CommunionOfSaintsInBriefPredicates witnessCommunionOfSaintsModel :=
  body_entails_communionOfSaints_inBrief
    witnessCommunionOfSaintsModel
    witnessCommunionOfSaintsBody
    witnessIP1560
    witnessIP1561
    witnessIP1562
    witnessIP1563

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Verified application of adjudicated ecclesial, *ex opere operato* sacramental,
eschatological, analogical worship-separation, `R3_DEONTIC` non-redeemability,
`3`-anchor `R4_PASTORAL` alignment, and `BlindA ↔ Canonical` equivalence on
`witnessCommunionOfSaintsModel`.
-/
theorem witness_communionOfSaints_guardrails_and_blindA_hold :
    (witnessCommunionOfSaintsModel.ecclesial.catholicChurch ≠
       witnessCommunionOfSaintsModel.ecclesial.separatedCommunity ∧
     ({ witnessCommunionOfSaintsModel.suffrageEucharistCfg with
        minister :=
          { witnessCommunionOfSaintsModel.suffrageEucharistCfg.minister with
            isInStateOfGrace := false } }).isValid = true ∧
     (evaluateSacrament witnessCommunionOfSaintsModel.baptismCfg).character.indelible = true) ∧
    (witnessCommunionOfSaintsModel.stewardshipHelpAct.evaluateObjective = .morallyGood ∧
     witnessCommunionOfSaintsModel.committingSinAct.evaluateObjective = .morallyEvil ∧
     ¬ witnessCommunionOfSaintsModel.honorModeDistinguished
         .divineWorshipOfChristSon witnessCommunionOfSaintsModel.martyrCreatureEntity) ∧
    adjCommunionPastoralAnchors.map (fun pa => pa.node.cccId) = [956, 957, 959] ∧
    (InBrief960 witnessCommunionOfSaintsModel ↔
      FormalCCC.BlindA.Pillar1.CommunionOfSaints.InBrief960
        (toBlindADoctrine witnessCommunionOfSaintsModel witnessCommunionOfSaintsBody)) := by
  have hsac := adjudicated_communion_sacramental_and_ecclesial_coherence
    witnessCommunionOfSaintsModel witnessCommunionOfSaintsBody false
  have hst := adjudicated_communion_states_worship_and_deontic_coherence
    witnessCommunionOfSaintsModel witnessCommunionOfSaintsBody
  have hpa := adjudicated_communion_pastoral_anchors_verified
  have hiff := canonical_inBrief_iff_blindA
    witnessCommunionOfSaintsModel witnessCommunionOfSaintsBody
  exact
    ⟨⟨hsac.1.1, hsac.2.1.2.2.1, hsac.2.1.2.2.2.1⟩,
     ⟨hst.2.2.1, hst.2.2.2.2.2.2.1, hst.2.1.2.2.2⟩,
     hpa.2.1,
     hiff.1⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1560 .. WIT-1562`)
-/

/--
Constructive non-triviality witness proving pairwise distinctness across Trinitarian
hypostases, ecclesial communities, analogical Creator/martyr/pilgrim entities,
five sharing domains, three Church states, honor modes, sacrament kinds, and
objective moral evaluations (`CCC 946..958`).
@non_trivial_witness id=WIT-1560 ccc_id=947 span=0..453 register=R1_ONTOLOGY
-/
theorem witnessCommunionOfSaints_distinct_carriers_and_domains :
    witnessCommunionOfSaintsModel.trinity.father ≠ witnessCommunionOfSaintsModel.trinity.son ∧
    witnessCommunionOfSaintsModel.trinity.son ≠ witnessCommunionOfSaintsModel.trinity.holySpirit ∧
    witnessCommunionOfSaintsModel.ecclesial.catholicChurch ≠
      witnessCommunionOfSaintsModel.ecclesial.separatedCommunity ∧
    witnessCommunionOfSaintsModel.christCreatorEntity ≠
      witnessCommunionOfSaintsModel.martyrCreatureEntity ∧
    witnessCommunionOfSaintsModel.martyrCreatureEntity ≠
      witnessCommunionOfSaintsModel.pilgrimCreatureEntity ∧
    witnessCommunionOfSaintsModel.goodsDomainWitness .apostolicFaithDeposit ≠
      witnessCommunionOfSaintsModel.goodsDomainWitness .charitySolidarity ∧
    witnessCommunionOfSaintsModel.churchStateWitness .earthlyPilgrims ≠
      witnessCommunionOfSaintsModel.churchStateWitness .deceasedBeingPurified ∧
    SaintsHonorMode.divineWorshipOfChristSon ≠ .fraternalDevotionToMartyrs ∧
    witnessCommunionOfSaintsModel.baptismCfg.sacrament ≠
      witnessCommunionOfSaintsModel.eucharistCfg.sacrament ∧
    witnessCommunionOfSaintsModel.stewardshipHelpAct.evaluateObjective ≠
      witnessCommunionOfSaintsModel.selfishHoardingAct.evaluateObjective ∧
    witnessCommunionOfSaintsModel.charitableSolidarityAct.conscience ≠
      witnessCommunionOfSaintsModel.committingSinAct.conscience := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hatt : witnessCharitableSolidarityAct.conscience.attunedToObjectiveOrder =
        witnessCommittingSinAct.conscience.attunedToObjectiveOrder :=
      congrArg ConscienceJudgment.attunedToObjectiveOrder h
    cases hatt

/--
Joint satisfiability and domain cardinality witness (`|Entity| >= 2`, `|Community| >= 2`,
distinct `MoralAct` species, `adjCommunionNodes.length ≥ 2`) proving
`CanonicalCommunionOfSaintsBody` and `CommunionOfSaintsInBriefPredicates` hold together.
@non_trivial_witness id=WIT-1561 ccc_id=946 span=0..270 register=R1_ONTOLOGY
-/
theorem witnessCommunionOfSaints_joint_satisfiability_nontrivial :
    ∃ (e1 e2 : witnessCommunionOfSaintsModel.analogical.Entity)
      (c1 c2 : witnessCommunionOfSaintsModel.ecclesial.Community)
      (a1 a2 : MoralAct),
      e1 ≠ e2 ∧ c1 ≠ c2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjCommunionNodes.length ≥ 2 ∧
      CanonicalCommunionOfSaintsBody witnessCommunionOfSaintsModel ∧
      CommunionOfSaintsInBriefPredicates witnessCommunionOfSaintsModel := by
  refine ⟨.christRedeemerCreator, .martyrWitnessCreature,
    .catholicChurch, .separatedCommunity,
    witnessCharitableSolidarityAct, witnessCommittingSinAct,
    ?_, ?_, ?_, rfl, rfl, ?_,
    witnessCommunionOfSaintsBody, witnessCommunionOfSaintsInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessCharitableSolidarityAct.evaluateObjective =
        witnessCommittingSinAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B29_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor, sacramental character, and eschatological non-collapse witness proving
pairwise distinct IDs across all `3` `R4_PASTORAL` anchors (`956, 957, 959`), strict list
length (`adjCommunionPastoralAnchors.length ≥ 2`), and distinct character flags (`baptism ≠ eucharist`).
@non_trivial_witness id=WIT-1562 ccc_id=956 span=0..561 register=R4_PASTORAL
-/
theorem witnessCommunionOfSaints_pastoral_sacramental_distinct :
    witnessCommunionOfSaintsModel.pa956.node.cccId ≠
      witnessCommunionOfSaintsModel.pa957.node.cccId ∧
    witnessCommunionOfSaintsModel.pa957.node.cccId ≠
      witnessCommunionOfSaintsModel.pa959.node.cccId ∧
    adjCommunionPastoralAnchors.length ≥ 2 ∧
    SacramentKind.baptism.hasCharacter ≠ SacramentKind.eucharist.hasCharacter ∧
    witnessCommunionOfSaintsModel.baptismCfg ≠ witnessCommunionOfSaintsModel.eucharistCfg ∧
    SaintsCommunionPastoralGenre.heavenlyIntercessionWitness ≠
      .trinitarianFamilyDoxologyExhortation := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [adjudicated_communion_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h
    have hsac : witnessCommunionOfSaintsModel.baptismCfg.sacrament =
        witnessCommunionOfSaintsModel.eucharistCfg.sacrament :=
      congrArg SacramentalConfig.sacrament h
    cases hsac
  · intro h; cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1560 .. IP-1563` Withheld)
Prove `CanonicalCommunionOfSaintsBody` and all three direct Body cores
(`960_core, 961_core, 962_core`) hold while bridged `InBrief960`, `InBrief961`, and
`InBrief962` fail when `IP-1560 .. IP-1563` are withheld.
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1560` (`CCC 960`). -/
def countermodelCS_Unbridged960 : CanonicalCommunionOfSaintsModel :=
  { witnessCommunionOfSaintsModel with
    eucharistRepresentsAndEffectsUnityLG3 := False }

/-- `countermodelCS_Unbridged960` satisfies Body, `961`, and `962` while falsifying `InBrief960`. -/
theorem countermodel_communionOfSaints_960_isolated :
    CanonicalCommunionOfSaintsBody countermodelCS_Unbridged960 ∧
    InBrief961 countermodelCS_Unbridged960 ∧
    InBrief962 countermodelCS_Unbridged960 ∧
    ¬ InBrief960 countermodelCS_Unbridged960 := by
  have hb : CanonicalCommunionOfSaintsBody countermodelCS_Unbridged960 :=
    { witnessCommunionOfSaintsBody with }
  refine ⟨hb,
    body_entails_inBrief961 countermodelCS_Unbridged960 hb witnessIP1561 witnessIP1562,
    body_entails_inBrief962 countermodelCS_Unbridged960 hb witnessIP1563,
    ?_⟩
  intro h960
  exact h960.2.2.2.2

/-- Partial unbridged countermodel withholding solely `IP-1561` and `IP-1562` (`CCC 961`). -/
def countermodelCS_Unbridged961 : CanonicalCommunionOfSaintsModel :=
  { witnessCommunionOfSaintsModel with
    christDiedForAll2Cor5_15 := False
    doingAndSufferingInChristBearsFruitForAll := False }

/-- `countermodelCS_Unbridged961` satisfies Body, `960`, and `962` while falsifying `InBrief961`. -/
theorem countermodel_communionOfSaints_961_isolated :
    CanonicalCommunionOfSaintsBody countermodelCS_Unbridged961 ∧
    InBrief960 countermodelCS_Unbridged961 ∧
    InBrief962 countermodelCS_Unbridged961 ∧
    ¬ InBrief961 countermodelCS_Unbridged961 := by
  have hb : CanonicalCommunionOfSaintsBody countermodelCS_Unbridged961 :=
    { witnessCommunionOfSaintsBody with }
  refine ⟨hb,
    body_entails_inBrief960 countermodelCS_Unbridged961 hb witnessIP1560,
    body_entails_inBrief962 countermodelCS_Unbridged961 hb witnessIP1563,
    ?_⟩
  intro h961
  exact h961.2.2.1

/-- Partial countermodel keeping `IP-1561` true while withholding `IP-1562`'s conclusion. -/
def countermodelCS_Unbridged961_FruitOnly : CanonicalCommunionOfSaintsModel :=
  { witnessCommunionOfSaintsModel with
    doingAndSufferingInChristBearsFruitForAll := False }

/-- Proves `IP-1562` is strictly uninhabitable on `countermodelCS_Unbridged961_FruitOnly`. -/
theorem countermodel_communionOfSaints_ip1562_uninhabitable :
    CanonicalCommunionOfSaintsBody countermodelCS_Unbridged961_FruitOnly ∧
    ¬ InBrief961 countermodelCS_Unbridged961_FruitOnly ∧
    ¬ IP1562_RedemptiveSufferingFruitInChristBridge
        countermodelCS_Unbridged961_FruitOnly.leastCharitableActProfitsAllLivingAndDead
        countermodelCS_Unbridged961_FruitOnly.christDiedForAll2Cor5_15
        countermodelCS_Unbridged961_FruitOnly.doingAndSufferingInChristBearsFruitForAll := by
  have hb : CanonicalCommunionOfSaintsBody countermodelCS_Unbridged961_FruitOnly :=
    { witnessCommunionOfSaintsBody with }
  have hc61 := body_directly_entails_inBrief961_core countermodelCS_Unbridged961_FruitOnly hb
  refine ⟨hb, (fun h961 => h961.2.2.2), fun hip2 => ?_⟩
  exact hip2.charityAndAtonementToSufferingFruit hc61.2 ⟨rfl, canonicalHypostasis_distinct.1.symm⟩

/-- Partial unbridged countermodel withholding solely `IP-1563` (`CCC 962`). -/
def countermodelCS_Unbridged962 : CanonicalCommunionOfSaintsModel :=
  { witnessCommunionOfSaintsModel with
    mercifulLoveAndSaintsAttentiveCPG30 := False }

/-- `countermodelCS_Unbridged962` satisfies Body, `960`, and `961` while falsifying `InBrief962`. -/
theorem countermodel_communionOfSaints_962_isolated :
    CanonicalCommunionOfSaintsBody countermodelCS_Unbridged962 ∧
    InBrief960 countermodelCS_Unbridged962 ∧
    InBrief961 countermodelCS_Unbridged962 ∧
    ¬ InBrief962 countermodelCS_Unbridged962 := by
  have hb : CanonicalCommunionOfSaintsBody countermodelCS_Unbridged962 :=
    { witnessCommunionOfSaintsBody with }
  refine ⟨hb,
    body_entails_inBrief960 countermodelCS_Unbridged962 hb witnessIP1560,
    body_entails_inBrief961 countermodelCS_Unbridged962 hb witnessIP1561 witnessIP1562,
    ?_⟩
  intro h962
  exact h962.2.2.2.2

/-- Master unbridged countermodel withholding all four bridge targets (`960..962`). -/
def countermodelCS_UnbridgedAll : CanonicalCommunionOfSaintsModel :=
  { witnessCommunionOfSaintsModel with
    eucharistRepresentsAndEffectsUnityLG3 := False
    christDiedForAll2Cor5_15 := False
    doingAndSufferingInChristBearsFruitForAll := False
    mercifulLoveAndSaintsAttentiveCPG30 := False }

/-- `countermodelCS_UnbridgedAll` still satisfies every Body law in `CanonicalCommunionOfSaintsBody`. -/
theorem countermodelCS_UnbridgedAll_satisfies_body :
    CanonicalCommunionOfSaintsBody countermodelCS_UnbridgedAll :=
  { witnessCommunionOfSaintsBody with }

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCS_UnbridgedAll` satisfies
`CanonicalCommunionOfSaintsBody` and all three direct cores (`960_core, 961_core,
962_core`), while falsifying `InBrief960`, `InBrief961`, `InBrief962`, and
`CommunionOfSaintsInBriefPredicates`.
-/
theorem countermodel_communionOfSaints_unbridged_inBrief_separation :
    CanonicalCommunionOfSaintsBody countermodelCS_UnbridgedAll ∧
    (countermodelCS_UnbridgedAll.ecclesial.isCanonical = true ∧
     countermodelCS_UnbridgedAll.faithfulFormOneBodyUnderChristHead ∧
     countermodelCS_UnbridgedAll.eucharistCfg.sacrament = .eucharist ∧
     countermodelCS_UnbridgedAll.eucharistCfg.isValid = true) ∧
    (countermodelCS_UnbridgedAll.sanctiFedByEucharistGrowAndShareKoinoniaInWorld ∧
     countermodelCS_UnbridgedAll.leastCharitableActProfitsAllLivingAndDead) ∧
    (countermodelCS_UnbridgedAll.churchStateActive .earthlyPilgrims ∧
     countermodelCS_UnbridgedAll.churchStateActive .deceasedBeingPurified ∧
     countermodelCS_UnbridgedAll.churchStateActive .blessedInHeavenlyGlory ∧
     countermodelCS_UnbridgedAll.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator) ∧
    ¬ InBrief960 countermodelCS_UnbridgedAll ∧
    ¬ InBrief961 countermodelCS_UnbridgedAll ∧
    ¬ InBrief962 countermodelCS_UnbridgedAll ∧
    ¬ CommunionOfSaintsInBriefPredicates countermodelCS_UnbridgedAll := by
  have hb := countermodelCS_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief960_core countermodelCS_UnbridgedAll hb,
    body_directly_entails_inBrief961_core countermodelCS_UnbridgedAll hb,
    body_directly_entails_inBrief962_core countermodelCS_UnbridgedAll hb,
    ?_, ?_, ?_, ?_⟩
  · intro h60; exact h60.2.2.2.2
  · intro h61; exact h61.2.2.1
  · intro h62; exact h62.2.2.2.2
  · intro hbun; exact hbun.ib960.2.2.2.2

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Proves all four implicit bridge structures (`IP-1560 .. IP-1563`) are strictly
uninhabitable across the unbridged countermodels (`IP-1560, IP-1561, IP-1563` on
`countermodelCS_UnbridgedAll`, and `IP-1562` on `countermodelCS_Unbridged961_FruitOnly`).
-/
theorem countermodel_communionOfSaints_bridges_uninhabitable :
    ¬ IP1560_LG3EucharistSignAndEffectBridge
        countermodelCS_UnbridgedAll.eucharistCfg
        countermodelCS_UnbridgedAll.faithfulFormOneBodyUnderChristHead
        countermodelCS_UnbridgedAll.eucharistRepresentsAndEffectsUnityLG3 ∧
    ¬ IP1561_ChristDiedForAllAtonementBridge
        countermodelCS_UnbridgedAll.sanctiFedByEucharistGrowAndShareKoinoniaInWorld
        countermodelCS_UnbridgedAll.solidarityAcrossLivingAndDead
        countermodelCS_UnbridgedAll.christDiedForAll2Cor5_15 ∧
    ¬ IP1562_RedemptiveSufferingFruitInChristBridge
        countermodelCS_Unbridged961_FruitOnly.leastCharitableActProfitsAllLivingAndDead
        countermodelCS_Unbridged961_FruitOnly.christDiedForAll2Cor5_15
        countermodelCS_Unbridged961_FruitOnly.doingAndSufferingInChristBearsFruitForAll ∧
    ¬ IP1563_CPG30MercifulLoveAttentionToPrayerBridge
        countermodelCS_UnbridgedAll.eschatology
        (countermodelCS_UnbridgedAll.churchStateActive .earthlyPilgrims)
        (countermodelCS_UnbridgedAll.churchStateActive .deceasedBeingPurified)
        (countermodelCS_UnbridgedAll.churchStateActive .blessedInHeavenlyGlory)
        countermodelCS_UnbridgedAll.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator
        countermodelCS_UnbridgedAll.suffragesHelpDeadAndMakeTheirIntercessionEffective
        countermodelCS_UnbridgedAll.mercifulLoveAndSaintsAttentiveCPG30 := by
  have hb := countermodelCS_UnbridgedAll_satisfies_body
  have hc60 := body_directly_entails_inBrief960_core countermodelCS_UnbridgedAll hb
  have hc61 := body_directly_entails_inBrief961_core countermodelCS_UnbridgedAll hb
  have hc62 := body_directly_entails_inBrief962_core countermodelCS_UnbridgedAll hb
  have hsac := hb.sacramentalCommunionAndSuffrages
  have hdeo := hb.deonticStewardshipAndSolidarity
  have hesch := hb.threeStatesAndWorshipBoundary
  refine ⟨?_, ?_, countermodel_communionOfSaints_ip1562_uninhabitable.2.2, ?_⟩
  · intro hip0
    exact hip0.sacramentalEfficacyToLG3DualFormula
      hc60.2.2.1 hc60.2.2.2 hsac.2.2.2.2.2.2.2.2.2.1 hc60.2.1
  · intro hip1
    exact hip1.solidarityToUniversalAtonement
      hc61.1 hdeo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hip3
    exact hip3.threeStatesAndSuffragesToCPG30
      hesch.2.2.2.2.2.2.2.1 hc62.1 hc62.2.1 hc62.2.2.1 hc62.2.2.2
      hsac.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end FormalCCC.Models.Pillar1.CommunionOfSaints
