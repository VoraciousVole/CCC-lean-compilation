import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ChurchInGodsPlan
import FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
import FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1480 .. IP-1483`),
and Unbridged *In Brief* Countermodels for `P1_24_ChurchInGodsPlan`
(`CCC 748..780`, Tier 2, `inBriefBlock_25` / `B25`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan`:
   - `CanonicalChurchInGodsPlanModel` (`witnessChurchPlanModel`)
   - `CanonicalChurchInGodsPlanBody` (`witnessChurchPlanBody`)
   - `ChurchInGodsPlanInBriefPredicates` (`witnessChurchPlanInBrief`, derived via
     `body_entails_churchInGodsPlan_inBrief` consuming `witnessIP1480, witnessIP1481`)
2. Instantiates ALL four uncovered implicit bridges `IP-1480 .. IP-1483` from
   `FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan`, and verifies
   `body_entails_downstream_ecclesial_and_eschatological_canon`.
3. Verifies adjudicated credal, analogical, creation, *privatio boni*, sacramental,
   deontic, and ecclesial guardrails, all `6` `R4_PASTORAL` anchors (`753..758`),
   `33` `B25`-aligned structural nodes, and bidirectional `BlindA ↔ Canonical`
   equivalence (`toBlindADoctrine`, `blindAToCanonical`,
   `blindA_withAuditStrengthening_implies_canonicalBody_and_crossBridges`,
   `canonical_inBrief_iff_blindA`).
4. Exports positive non-triviality witness theorems (`WIT-1480 .. WIT-1482`, within
   reserved `WIT-1480..1499`) proving multi-element separation across Creator/Church/member
   entities, Trinitarian hypostases, Chalcedonian natures and wills, ecclesial communities,
   intact vs. angelic/human deprived `PrivatioBoni` hosts, eschatological judgment modes,
   all seven sacraments, moral act evaluations, and `R4_PASTORAL` / cluster cardinalities
   (`≥ 2`).
5. Constructs explicit unbridged and downstream-decoupling countermodels
   (`countermodelCIGP_Unbridged777`, `countermodelCIGP_UnbridgedAll`,
   `countermodelCIGP_DownstreamDecoupled`) proving `CanonicalChurchInGodsPlanBody`,
   zero-bridge `InBrief779, 780`, and direct Body cores (`777_core, 778_core`) hold
   while bridged *In Brief* summaries and downstream targets fail when `IP-1480 .. IP-1483`
   are withheld, and proving `748..776` remains satisfiable even when downstream `CCC 811..870`
   / `CCC 1021..1060` canonical flags are decoupled.
-/

namespace FormalCCC.Models.Pillar1.ChurchInGodsPlan

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
open FormalCCC.BlindA.Pillar1.ChurchInGodsPlan
  (BiblicalEcclesialImageKind EcclesialImageryPastoralAnchor
   ChurchMeaningMode EcclesialHistoryStage EcclesialPolarityPair)
open FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 748..776`)
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=752 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=759 span=0..793 register=R1_ONTOLOGY
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=766 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
-/

/-- External Trinitarian operations establishing, sanctifying, and manifesting the Church (`CCC 748..767`). -/
inductive WitnessCIGP_Op where
  | ecclesialIllumination
  | paschalFounding
  | pentecostalManifestation
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical carrier separating the Triune Creator from Church and members (`CCC 750, 774`). -/
inductive WitnessCIGP_Entity where
  | creatorTriuneEntity
  | churchCreatedEntity
  | memberCreatureEntity
  deriving DecidableEq, Repr, BEq

/-- Two-element ecclesial carrier distinguishing Catholic fullness from separated bodies (`CCC 750, 761`). -/
inductive WitnessCIGP_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Three-element `PrivatioBoni` carrier separating intact perfection from angelic and human defections (`CCC 760`). -/
inductive WitnessCIGP_Being where
  | intactHost
  | fallenAngelHost
  | fallenHumanHost
  deriving DecidableEq, Repr, BEq

private def cigpOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem cigpOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ cigpOriginOpposed h h := by
  cases h <;>
    simp [cigpOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem cigpOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : cigpOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [cigpOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Infinite, simple, eternal Creator domain (`CCC 748, 750, 759`). -/
def witnessCIGP_Creator : CreatorDomain where
  label := "TriuneEcclesialCreator"
  isInfinite := true
  isSimple := true
  isEternal := true

/-- Finite created profile of the Church as human-historical society (`CCC 750, 771, 774`). -/
def witnessCIGP_ChurchCreature : CreatureDomain where
  label := "PilgrimChurchSociety"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := true

/-- Sinless assumed human nature domain of Christ the Head (`CCC 748, 766, 772`). -/
def witnessCIGP_ChristHuman : CreatureDomain where
  label := "ChristHeadHumanity"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := false

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology grounding ecclesial communion (`CCC 748..750`). -/
def witnessCIGP_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessCIGP_Op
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
  opposedByOrigin := cigpOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (cigpOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (cigpOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Chalcedonian and Dyothelite union grounding Christocentric ecclesiology (`CCC 748, 771`). -/
def witnessCIGP_Christology : HypostaticUnion where
  trinity := witnessCIGP_Trinity
  divineSpec :=
    { creator := witnessCIGP_Creator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessCIGP_ChristHuman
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

/-- Analogical predication system keeping Triune Creator separate from Church and members (`CCC 750`). -/
def witnessCIGP_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessCIGP_Entity
  isCreator := fun e => e = .creatorTriuneEntity
  isCreature := fun e => e = .churchCreatedEntity ∨ e = .memberCreatureEntity
  analogicallyGood := fun e =>
    e = .creatorTriuneEntity ∨ e = .churchCreatedEntity ∨ e = .memberCreatureEntity
  finiteSpatiotemporal := fun e => e = .churchCreatedEntity ∨ e = .memberCreatureEntity
  creatorCreatureDisjoint := fun e h => by
    rcases h with ⟨hc, hcr⟩
    cases e <;> simp at hc hcr
  creatorNotFinite := fun e hc hfin => by
    cases e <;> simp at hc hfin
  creatureFiniteWhenGood := fun _ hcr _ => hcr
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

/-- Analogical bridge purifying *sacramentum* attribution of the Church (`CCC 774`). -/
def witnessCIGP_ChurchSacramentBridge : AnalogicalBridge where
  predicate :=
    { res :=
        { perfectionName := "SacramentOfSalvificCommunion"
          compatibleWithSimplicity := true
          viaAffirmationisGround := true
          viaNegationisPurified := true }
      creatureModus :=
        { conceptualMode := "visibleEcclesialSign"
          boundedByFinitude := true
          carriesComposition := true
          carriesCreaturelyDefect := false }
      viaAffirmationis := true
      viaNegationis := true
      viaEminentiae := true
      maiorDissimilitudo := true }
  creator := witnessCIGP_Creator
  creature := witnessCIGP_ChurchCreature
  divineAttributionValid := true
  purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩

/-- Canonical creation goodness ordered to the Church (`CCC 759..760`). -/
def witnessCIGP_CreationGoodness : CreationGoodness where
  primaryCause :=
    { creator := witnessCIGP_Creator
      exNihilo := true
      sustainsInBeing := true
      movesWithoutViolatingFreedom := true }
  creatureNature := witnessCIGP_ChurchCreature
  orderedByDivineWisdom := true
  everyCreatedNatureGood := true
  inStateOfJourneying := true
  permitsFreeConsentAndTrial := true

/-- Canonical `EcclesialCommunion` modeling *subsistit in* and the four marks (`CCC 750, 761, 765, 770`). -/
def witnessCIGP_Ecclesial : EcclesialCommunion where
  Community := WitnessCIGP_Community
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

/-- Canonical eschatological framework for pilgrim trials and Parousia consummation (`CCC 769`). -/
def witnessCIGP_Eschatology : EschatologicalJudgment where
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

def witnessCIGP_GraceGift : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

def witnessCIGP_DivineLife : SupernaturalLife where
  grace := witnessCIGP_GraceGift
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Anti-Manichaean `PrivatioBoni` distinguishing intact hosts from fallen angels and humans (`CCC 760`). -/
def witnessCIGP_Privatio : PrivatioBoni where
  Being := WitnessCIGP_Being
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = .intactHost
  suffersPrivation := fun b => b = .fallenAngelHost ∨ b = .fallenHumanHost
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = .fallenAngelHost ∨ b = .fallenHumanHost
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun b hb => by
    cases b
    · simp at hb
    · exact ⟨trivial, by intro h; cases h⟩
    · exact ⟨trivial, by intro h; cases h⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hd => ⟨trivial, hd⟩
  godNeverAuthorsMoralEvil := rfl

private def mkCIGP_SacramentCfg (k : SacramentKind) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .baptism | .confirmation | .eucharist | .penance | .anointingOfSick | .holyOrders => .bishop
    | .matrimony => .layOrUnbaptized
  let signLbl : String :=
    match k with
    | .baptism => "baptismalWater"
    | .confirmation => "sacredChrism"
    | .eucharist => "wheatBreadGrapeWine"
    | .penance => "contritionAndAbsolution"
    | .anointingOfSick => "oilOfTheSick"
    | .holyOrders => "layingOnOfHands"
    | .matrimony => "conjugalConsent"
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
              { targetLabel := "ecclesialSacramentalGrace"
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

def witnessCIGP_LiturgicalEucharistCfg : SacramentalConfig :=
  mkCIGP_SacramentCfg .eucharist

def witnessCIGP_CrossEucharistCfg : SacramentalConfig :=
  { mkCIGP_SacramentCfg .eucharist with
    matter := { kind := .eucharist, isProperMatter := true, physicalSign := "cenacleCrossOblation" } }

def witnessCIGP_PreceptCooperation : GraceFreeWillCooperation where
  grace := witnessCIGP_GraceGift
  freedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  precedingDivineInitiative := true
  meritOrderEstablished := true

private def witnessCIGP_GoodConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

private def witnessCIGP_BadConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

def witnessCIGP_EvangelicalCharityAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessCIGP_GoodConscience
  object :=
    { objectLabel := "charityHumilitySelfDenial"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "buildEcclesialReignInLove"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := "pilgrimCharityWitness"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

def witnessCIGP_SelfishRejectionAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessCIGP_BadConscience
  object :=
    { objectLabel := "pridefulRejectionOfCharity"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "fractureCommunionByPride"
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := "scandalAgainstUnity"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/-!
### 2. Constructive Instantiation of `CanonicalChurchInGodsPlanModel` & `CanonicalChurchInGodsPlanBody`
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=751 span=0..756 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=765 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=771 span=0..1375 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=776 span=0..470 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalChurchInGodsPlanModel` uniting all Kernel
foundations, `7`-sacrament channels, angelic/human `PrivatioBoni` hosts,
all `6` `R4_PASTORAL` anchors (`753..758`), secondary `R4_PASTORAL` checks on
`771, 773`, and the four bridge target slots (`IP-1480 .. IP-1483`).
-/
def witnessChurchPlanModel : CanonicalChurchInGodsPlanModel where
  christology := witnessCIGP_Christology
  analogical := witnessCIGP_Analogical
  creatorProfile := witnessCIGP_Creator
  churchCreatureProfile := witnessCIGP_ChurchCreature
  creatorTriuneEntity := .creatorTriuneEntity
  churchCreatedEntity := .churchCreatedEntity
  memberCreatureEntity := .memberCreatureEntity
  churchSacramentBridge := witnessCIGP_ChurchSacramentBridge
  creationGoodness := witnessCIGP_CreationGoodness
  ecclesial := witnessCIGP_Ecclesial
  eschatology := witnessCIGP_Eschatology
  spiritHolinessGift := witnessCIGP_GraceGift
  divineLifeShare := witnessCIGP_DivineLife
  privatio := witnessCIGP_Privatio
  intactHost := .intactHost
  fallenAngelHost := .fallenAngelHost
  fallenHumanHost := .fallenHumanHost
  liturgicalEucharistCfg := witnessCIGP_LiturgicalEucharistCfg
  crossEucharistCfg := witnessCIGP_CrossEucharistCfg
  sevenSacramentsGraceChannel := mkCIGP_SacramentCfg
  preceptCooperation := witnessCIGP_PreceptCooperation
  evangelicalCharityAct := witnessCIGP_EvangelicalCharityAct
  selfishRejectionAct := witnessCIGP_SelfishRejectionAct
  clusterNodes := adjChurchPlanNodes
  imageryAnchors := adjChurchPlanImageryAnchors
  meaningModeActive := fun
    | .liturgicalEucharisticAssembly =>
        ChurchMeaningMode.liturgicalEucharisticAssembly ≠ .universalWorldwideCommunity
    | .localBelievingCommunity =>
        ChurchMeaningMode.localBelievingCommunity ≠ .universalWorldwideCommunity
    | .universalWorldwideCommunity =>
        ChurchMeaningMode.universalWorldwideCommunity ≠ .liturgicalEucharisticAssembly
  stageRealized := fun
    | .prefiguredFromCreation =>
        EcclesialHistoryStage.prefiguredFromCreation ≠ .perfectedInHeavenlyGlory
    | .preparedInIsraelOldCovenant =>
        EcclesialHistoryStage.preparedInIsraelOldCovenant ≠ .perfectedInHeavenlyGlory
    | .institutedInLastAgeBySon =>
        EcclesialHistoryStage.institutedInLastAgeBySon ≠ .perfectedInHeavenlyGlory
    | .manifestedAtPentecostOutpouring =>
        EcclesialHistoryStage.manifestedAtPentecostOutpouring ≠ .perfectedInHeavenlyGlory
    | .perfectedInHeavenlyGlory =>
        EcclesialHistoryStage.perfectedInHeavenlyGlory ≠ .prefiguredFromCreation
  polarityPresent := fun
    | .hierarchicalSocietyAndMysticalBody =>
        EcclesialPolarityPair.hierarchicalSocietyAndMysticalBody ≠ .earthlyPilgrimAndHeavenlyRiches
    | .visibleSocietyAndSpiritualCommunity =>
        EcclesialPolarityPair.visibleSocietyAndSpiritualCommunity ≠ .earthlyPilgrimAndHeavenlyRiches
    | .earthlyPilgrimAndHeavenlyRiches =>
        EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches ≠ .hierarchicalSocietyAndMysticalBody
  councilGatheredInHolySpirit := witnessCIGP_Christology.isCanonical = true
  lightOfChristShinesVisiblyFromChurch :=
    witnessCIGP_Christology.divineSpec.consubstantialWithFather = true
  ecclesiologyDependsWhollyOnChristology := witnessCIGP_Christology.actsAttributedToSonPerson = true
  moonReflectsSunAnalogy :=
    WitnessCIGP_Entity.creatorTriuneEntity ≠ WitnessCIGP_Entity.churchCreatedEntity
  ecclesiologyDependsWhollyOnPneumatology :=
    witnessCIGP_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  spiritSourceAndGiverOfHoliness := witnessCIGP_GraceGift.indwellingTrinity = true
  churchPlaceWhereSpiritFlourishes := witnessCIGP_GraceGift.gratuitouslyGiven = true
  fourMarksInseparableFromTriuneFaith := witnessCIGP_Ecclesial.marks.allFourHold = true
  avoidsConfusingCreatorWithWork :=
    witnessCIGP_Analogical.isCreator .creatorTriuneEntity ∧
    witnessCIGP_Analogical.isCreature .churchCreatedEntity
  attributesAllEcclesialGiftsToDivineGoodness :=
    witnessCIGP_Analogical.analogicallyGood .creatorTriuneEntity
  ekklesiaMeansConvocation := witnessCIGP_Ecclesial.marks.isOne = true
  ekklesiaSinaiAssemblyHeir := witnessCIGP_Ecclesial.marks.isCatholic = true
  callsTogetherPeopleFromEarthsEnds := witnessCIGP_Ecclesial.marks.isCatholic = true
  kyriakeMeansBelongingToLord := witnessCIGP_Ecclesial.marks.isApostolic = true
  drawsLifeFromWordAndChristBody := witnessCIGP_LiturgicalEucharistCfg.isFruitful = true
  soHerselfBecomesChristsBody := witnessCIGP_LiturgicalEucharistCfg.isValid = true
  otPeopleImagesCenteredOnChristAsHeadOfBody := adjPa753.node.cccId = 753
  sheepfoldSoleGatewayGoodShepherd := adjPa754.node.cccId = 754
  cultivatedOliveTreeReconciliationAndTrueVine := adjPa755.node.cccId = 755
  buildingCornerstoneTempleAndNewJerusalem := adjPa756.node.cccId = 756
  heavenlyMotherAndSpotlessSpouseNourished := adjPa757.node.cccId = 757
  trinitarianOriginAndHistoricalMeditation := adjPa758.node.cccId = 758
  callsAllInSonIntoHolyChurch := witnessCIGP_DivineLife.isActive = true
  worldCreatedForSakeOfChurch := witnessCIGP_CreationGoodness.isCanonical = true
  churchIsGoalOfAllThings := witnessCIGP_CreationGoodness.everyCreatedNatureGood = true
  angelsFallAndHumanSinPermittedForLoveAndPower :=
    witnessCIGP_Privatio.providenceDrawsGoodFromEvil = true
  godWillCreationWorldAndIntentionSalvationChurch :=
    witnessCIGP_CreationGoodness.orderedByDivineWisdom = true
  gatheringCountersSinProvokedChaos :=
    witnessCIGP_Privatio.godIsAuthorOfMoralEvil = false
  hiddenReunificationAcrossAllNations :=
    witnessCIGP_Ecclesial.invincibleIgnoranceSalvationNotForeclosed = true
  righteousFearingGodAcceptableInEveryNation :=
    witnessCIGP_Ecclesial.invincibleIgnoranceSalvationNotForeclosed = true
  remotePreparationInAbrahamCall :=
    EcclesialHistoryStage.preparedInIsraelOldCovenant ≠ .prefiguredFromCreation
  immediatePreparationInIsraelElection :=
    EcclesialHistoryStage.preparedInIsraelOldCovenant ≠ .institutedInLastAgeBySon
  israelSignOfAllNationsGathering :=
    EcclesialHistoryStage.preparedInIsraelOldCovenant ≠ .manifestedAtPentecostOutpouring
  prophetsDenounceInfidelityAndAnnounceNewCovenant :=
    EcclesialHistoryStage.preparedInIsraelOldCovenant ≠ .perfectedInHeavenlyGlory
  christInstitutedNewEternalCovenant :=
    EcclesialHistoryStage.institutedInLastAgeBySon ≠ .prefiguredFromCreation
  sonAccomplishesFathersPlanByPreachingReign :=
    witnessCIGP_Christology.actsAttributedToSonPerson = true
  churchIsReignOfChristAlreadyInMystery :=
    witnessCIGP_Christology.isCanonical = true
  kingdomShinesInWordWorksAndPresence :=
    witnessCIGP_Christology.humanSpec.trueCorporealFlesh = true
  littleFlockGivenNewActingWayAndPrayer :=
    witnessCIGP_EvangelicalCharityAct.evaluateObjective = .morallyGood
  twelveRepresentIsraelAndFoundationStones :=
    witnessCIGP_Ecclesial.foundation.builtOnTwelveApostles = true
  twelveShareMissionPowerAndLot :=
    witnessCIGP_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  bornFromCrossSelfGivingAndPiercedSide :=
    witnessCIGP_CrossEucharistCfg.isValid = true
  bloodAndWaterAndNewEveSideTypology :=
    witnessCIGP_CrossEucharistCfg.isFruitful = true
  pentecostSpiritSanctifiesAndDisplaysChurch :=
    witnessCIGP_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  intrinsicallyMissionaryConvocationToNations :=
    witnessCIGP_Ecclesial.marks.isCatholic = true
  spiritDirectsViaHierarchicAndCharismaticGifts :=
    witnessCIGP_Ecclesial.marks.isApostolic = true
  seedAndBeginningOfKingdomOnEarth :=
    witnessCIGP_Eschatology.generalTiming = .generalFinalAtParousia
  faithfulObservanceOfCharityHumilitySelfDenial :=
    witnessCIGP_PreceptCooperation.isAuthenticMerit = true
  perfectedInHeavenAtGloriousReturnAfterGreatTrials :=
    witnessCIGP_Eschatology.newHeavensAndNewEarth = true
  pilgrimExileAmidstPersecutionsAndConsolations :=
    witnessCIGP_Eschatology.particularTiming = .particularAtDeath
  allJustFromAbelToLastElectGathered :=
    witnessCIGP_Eschatology.generalTiming = .generalFinalAtParousia
  inHistoryYetTranscendsHistorySeenByFaith :=
    EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches ≠ .visibleSocietyAndSpiritualCommunity
  fourfoldSubordinationHumanVisibleActionPresent :=
    witnessCIGP_Christology.isCanonical = true
  humilitySublimityDoxologyPraise :=
    adjNode771.secondaryRegisters = [.R4_PASTORAL]
  fulfillsChristMysteryAndNuptialUnion :=
    witnessCIGP_Christology.withoutDivision = true
  loveNeverEndsGovernsSacramentalMeans :=
    witnessCIGP_EvangelicalCharityAct.isIntegralGood = true
  structureOrderedToHolinessMarianPrecedesPetrine :=
    adjNode773.secondaryRegisters = [.R4_PASTORAL]
  mysteriumAndSacramentumRootedInChrist :=
    witnessCIGP_ChurchSacramentBridge.divineAttributionValid = true
  churchAnalogicallyCalledSacramentContainingGrace :=
    witnessCIGP_ChurchSacramentBridge.predicate.isProperlyPurified = true
  signAndInstrumentOfDivineUnionAndHumanUnity :=
    witnessCIGP_Ecclesial.marks.isOne = true
  universalSacramentManifestingGodsLovePlan :=
    witnessCIGP_Ecclesial.marks.isCatholic = true
  humanRaceDestinedAsOnePeopleBodyAndTemple :=
    witnessCIGP_CreationGoodness.everyCreatedNatureGood = true
  wordConvokesPeopleAndNourishedByChristsBody :=
    witnessCIGP_LiturgicalEucharistCfg.sacrament = .eucharist ∧
    witnessCIGP_LiturgicalEucharistCfg.isValid = true
  resurrectionFulfillmentAndRev14_4Assembly :=
    witnessCIGP_Eschatology.generalTiming = .generalFinalAtParousia ∧
    witnessCIGP_Eschatology.newHeavensAndNewEarth = true
  fullEschatologicalCanonProp := witnessCIGP_Eschatology.isCanonical = true
  fullEcclesialCanonProp := witnessCIGP_Ecclesial.isCanonical = true

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Constructive proof inhabiting `CanonicalChurchInGodsPlanBody witnessChurchPlanModel`
with zero `sorry`s and zero custom axioms.
-/
theorem witnessChurchPlanBody : CanonicalChurchInGodsPlanBody witnessChurchPlanModel where
  nodesMatchStructure := rfl
  article9CredalFrame748_750 :=
    ⟨rfl, rfl, rfl, canonicalHypostasis_distinct.2.2.symm, canonicalHypostasis_distinct.2.1.symm,
     rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, (by intro h; cases h), ⟨rfl, Or.inl rfl⟩, Or.inl rfl⟩
  etymologyAndModes751_752 :=
    ⟨rfl, rfl, rfl, rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact753_758 :=
    ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  eternalPlanAndCovenant759_762 :=
    ⟨rfl, rfl, rfl, rfl,
     (fun s => by cases s <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl,
     trivial, rfl,
     trivial, trivial, Or.inl rfl,
     trivial, trivial, Or.inr rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  institutionAndPilgrimage763_769 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mysteryAndSacrament770_776 :=
    ⟨(by intro h; cases h),
     (fun p => by cases p <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     (fun k => by cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩),
     rfl, rfl, rfl⟩

/-!
### 3. Constructive Instantiation of `IP-1480 .. IP-1483` & `ChurchInGodsPlanInBriefPredicates` (`CCC 777..780`)
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1480` (`IP1480_WordConvocationAndEucharisticNourishmentBridge`). -/
theorem witnessIP1480 : IP1480_WordConvocationAndEucharisticNourishmentBridge
    witnessChurchPlanModel.liturgicalEucharistCfg
    (witnessChurchPlanModel.ekklesiaMeansConvocation ∧
     witnessChurchPlanModel.callsTogetherPeopleFromEarthsEnds)
    (witnessChurchPlanModel.drawsLifeFromWordAndChristBody ∧
     witnessChurchPlanModel.soHerselfBecomesChristsBody)
    witnessChurchPlanModel.wordConvokesPeopleAndNourishedByChristsBody where
  convocationAndEucharistToWordInstrument := fun hSac hVal _ _ => ⟨hSac, hVal⟩

/-- Concrete witness for `IP-1481` (`IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge`). -/
theorem witnessIP1481 : IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge
    witnessChurchPlanModel.eschatology
    witnessChurchPlanModel.bornFromCrossSelfGivingAndPiercedSide
    (witnessChurchPlanModel.pentecostSpiritSanctifiesAndDisplaysChurch ∧
     witnessChurchPlanModel.allJustFromAbelToLastElectGathered)
    witnessChurchPlanModel.resurrectionFulfillmentAndRev14_4Assembly where
  crossAndJustToResurrectionAndRev14_4 := fun hTim hNew _ _ => ⟨hTim, hNew⟩

/-- Concrete witness for `IP-1482` (`IP1482_PilgrimChurchToFullEschatologicalCanonBridge`). -/
theorem witnessIP1482 : IP1482_PilgrimChurchToFullEschatologicalCanonBridge
    witnessChurchPlanModel.eschatology
    witnessChurchPlanModel.perfectedInHeavenAtGloriousReturnAfterGreatTrials
    witnessChurchPlanModel.fullEschatologicalCanonProp where
  pilgrimConsummationToFullEschatologicalCanon := fun _ _ _ => rfl

/-- Concrete witness for `IP-1483` (`IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge`). -/
theorem witnessIP1483 : IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge
    witnessChurchPlanModel.ecclesial
    witnessChurchPlanModel.fourMarksInseparableFromTriuneFaith
    (witnessChurchPlanModel.twelveRepresentIsraelAndFoundationStones ∧
     witnessChurchPlanModel.righteousFearingGodAcceptableInEveryNation)
    witnessChurchPlanModel.fullEcclesialCanonProp where
  marksAndPeterToFullEcclesialCanon := fun _ _ _ _ _ => rfl

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Constructive instantiation of `ChurchInGodsPlanInBriefPredicates witnessChurchPlanModel`
via `body_entails_churchInGodsPlan_inBrief` consuming `witnessChurchPlanBody`,
`witnessIP1480`, and `witnessIP1481`.
-/
theorem witnessChurchPlanInBrief : ChurchInGodsPlanInBriefPredicates witnessChurchPlanModel :=
  body_entails_churchInGodsPlan_inBrief
    witnessChurchPlanModel
    witnessChurchPlanBody
    witnessIP1480
    witnessIP1481

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=760 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Verified application of all adjudicated guardrails, all `6` `R4_PASTORAL` anchors,
`33` `B25`-aligned nodes, downstream `IP-1482`/`IP-1483` bridge entailment,
zero-bridge `InBrief779, 780`, and full `BlindA ↔ Canonical` equivalence on
`witnessChurchPlanModel`.
-/
theorem witness_churchPlan_guardrails_pastoral_and_blindA_hold (g : Bool) :
    (witnessChurchPlanModel.creatorTriuneEntity ≠ witnessChurchPlanModel.churchCreatedEntity ∧
     ¬ (∀ x : witnessChurchPlanModel.analogical.Entity,
        witnessChurchPlanModel.analogical.analogicallyGood x →
        witnessChurchPlanModel.analogical.finiteSpatiotemporal x) ∧
     witnessChurchPlanModel.churchSacramentBridge.predicate.isProperlyPurified = true ∧
     witnessChurchPlanModel.christology.divineNature ≠ witnessChurchPlanModel.christology.humanNature ∧
     witnessChurchPlanModel.ecclesial.catholicChurch ≠ witnessChurchPlanModel.ecclesial.separatedCommunity ∧
     ¬ (∀ c : witnessChurchPlanModel.ecclesial.Community,
        witnessChurchPlanModel.ecclesial.hasRealSanctifyingElements c →
        witnessChurchPlanModel.ecclesial.hasFullnessOfMeans c)) ∧
    (witnessChurchPlanModel.creationGoodness.primaryCause.exNihilo = true ∧
     witnessChurchPlanModel.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
     witnessChurchPlanModel.intactHost ≠ witnessChurchPlanModel.fallenAngelHost ∧
     witnessChurchPlanModel.intactHost ≠ witnessChurchPlanModel.fallenHumanHost ∧
     (∀ k : SacramentKind,
       ({ witnessChurchPlanModel.sevenSacramentsGraceChannel k with
          minister := { (witnessChurchPlanModel.sevenSacramentsGraceChannel k).minister with
                        isInStateOfGrace := g } }).isValid = true) ∧
     witnessChurchPlanModel.evangelicalCharityAct.evaluateObjective = .morallyGood ∧
     witnessChurchPlanModel.selfishRejectionAct.evaluateObjective = .morallyEvil) ∧
    (adjChurchPlanPastoralAnchors.length = 6 ∧
     adjChurchPlanPastoralAnchors.map (·.node.cccId) = [753, 754, 755, 756, 757, 758] ∧
     adjPa758.node.footnotes = [] ∧
     adjChurchPlanNodes.length = 33) ∧
    (witnessChurchPlanModel.fullEschatologicalCanonProp ∧
     witnessChurchPlanModel.fullEcclesialCanonProp ∧
     InBrief779 witnessChurchPlanModel ∧
     InBrief780 witnessChurchPlanModel) ∧
    ((InBrief777 witnessChurchPlanModel ↔
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief777
          (toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl)) ∧
     (InBrief778 witnessChurchPlanModel ↔
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief778
          (toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl)) ∧
     (InBrief779 witnessChurchPlanModel ↔
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief779
          (toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl)) ∧
     (InBrief780 witnessChurchPlanModel ↔
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.InBrief780
          (toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl))) := by
  have hcr := adjudicated_churchPlan_credal_analogical_and_marks_coherence
    witnessChurchPlanModel witnessChurchPlanBody
  have hpl := adjudicated_churchPlan_creation_privatio_sacramental_deontic
    witnessChurchPlanModel witnessChurchPlanBody g
  have hpast := adjudicated_churchPlan_pastoral_anchors_verified
  have hb25 := adjudicated_inBriefBlock_B25_aligned
  have hdn := body_entails_downstream_ecclesial_and_eschatological_canon
    witnessChurchPlanModel witnessChurchPlanBody witnessIP1482 witnessIP1483
  have hiff := canonical_inBrief_iff_blindA
    witnessChurchPlanModel witnessChurchPlanBody rfl rfl
  exact
    ⟨⟨hcr.1.1, hcr.1.2.2.1, hcr.1.2.2.2.1, hcr.2.1.1, hcr.2.2.1,
      hcr.2.2.2.2.2.2.2.2.2⟩,
     ⟨hpl.1.1, hpl.1.2.2.1, hpl.1.2.2.2.2.1, hpl.1.2.2.2.2.2,
      hpl.2.1.2.2, hpl.2.2.1, hpl.2.2.2.1⟩,
     ⟨hpast.1, hpast.2.1, hpast.2.2.2.2.2.1, hb25.2.2.2.2.2.2.2.1⟩,
     ⟨hdn.1, hdn.2,
      body_directly_entails_inBrief779 witnessChurchPlanModel witnessChurchPlanBody,
      body_directly_entails_inBrief780 witnessChurchPlanModel witnessChurchPlanBody⟩,
     hiff⟩

/--
@provenance ccc_id=748 span=0..693 register=R1_ONTOLOGY
@provenance ccc_id=753 span=0..540 register=R4_PASTORAL
@provenance ccc_id=768 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=774 span=0..859 register=R1_ONTOLOGY
Roundtrip verification of `blindA_withAuditStrengthening_implies_canonicalBody_and_crossBridges`:
lifting `toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl` back through
`blindAToCanonical` yields an inhabited `CanonicalChurchInGodsPlanBody` together with
`IP-1482` and `IP-1483`.
-/
theorem witness_churchPlan_blindA_roundtrip_lifts_to_canonicalBody :
    let B := toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl
    let M := blindAToCanonical B
      witnessChurchPlanModel.churchSacramentBridge
      witnessChurchPlanModel.creationGoodness
      witnessChurchPlanModel.spiritHolinessGift
      witnessChurchPlanModel.fallenAngelHost
      witnessChurchPlanModel.preceptCooperation
      witnessChurchPlanModel.imageryAnchors
    CanonicalChurchInGodsPlanBody M ∧
    IP1482_PilgrimChurchToFullEschatologicalCanonBridge M.eschatology
      M.perfectedInHeavenAtGloriousReturnAfterGreatTrials
      M.fullEschatologicalCanonProp ∧
    IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge M.ecclesial
      M.fourMarksInseparableFromTriuneFaith
      (M.twelveRepresentIsraelAndFoundationStones ∧
       M.righteousFearingGodAcceptableInEveryNation)
      M.fullEcclesialCanonProp :=
  blindA_withAuditStrengthening_implies_canonicalBody_and_crossBridges
    (toBlindADoctrine witnessChurchPlanModel witnessChurchPlanBody rfl rfl)
    witnessChurchPlanModel.churchSacramentBridge
    witnessChurchPlanModel.creationGoodness
    witnessChurchPlanModel.spiritHolinessGift
    witnessChurchPlanModel.fallenAngelHost
    witnessChurchPlanModel.preceptCooperation
    witnessChurchPlanModel.imageryAnchors
    ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, trivial, trivial, Or.inl rfl, rfl, rfl, rfl,
     (fun k => by cases k <;> rfl)⟩
    ⟨rfl, rfl, by decide, rfl⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1480 .. WIT-1482`, reserved `WIT-1480..1499`)
-/

/--
Constructive non-triviality witness proving multi-element separation across Creator/Church/member
entities, Trinitarian hypostases, Chalcedonian natures and wills, ecclesial communities,
intact vs. angelic/human deprived `PrivatioBoni` hosts, eschatological judgment timings,
distinct sacraments, and objective moral evaluations (`CCC 748..774`).
@non_trivial_witness id=WIT-1480 ccc_id=750 span=0..432 register=R1_ONTOLOGY
-/
theorem witnessChurchPlan_distinct_carriers_and_sacraments :
    witnessChurchPlanModel.creatorTriuneEntity ≠ witnessChurchPlanModel.churchCreatedEntity ∧
    witnessChurchPlanModel.churchCreatedEntity ≠ witnessChurchPlanModel.memberCreatureEntity ∧
    witnessChurchPlanModel.christology.trinity.father ≠ witnessChurchPlanModel.christology.trinity.son ∧
    witnessChurchPlanModel.christology.trinity.son ≠
      witnessChurchPlanModel.christology.trinity.holySpirit ∧
    witnessChurchPlanModel.christology.divineNature ≠ witnessChurchPlanModel.christology.humanNature ∧
    witnessChurchPlanModel.christology.divineWill ≠ witnessChurchPlanModel.christology.humanWill ∧
    witnessChurchPlanModel.ecclesial.catholicChurch ≠
      witnessChurchPlanModel.ecclesial.separatedCommunity ∧
    witnessChurchPlanModel.intactHost ≠ witnessChurchPlanModel.fallenAngelHost ∧
    witnessChurchPlanModel.fallenAngelHost ≠ witnessChurchPlanModel.fallenHumanHost ∧
    witnessChurchPlanModel.eschatology.particularTiming ≠
      witnessChurchPlanModel.eschatology.generalTiming ∧
    witnessChurchPlanModel.evangelicalCharityAct.evaluateObjective ≠
      witnessChurchPlanModel.selfishRejectionAct.evaluateObjective ∧
    (witnessChurchPlanModel.sevenSacramentsGraceChannel .baptism).sacrament ≠
      (witnessChurchPlanModel.sevenSacramentsGraceChannel .eucharist).sacrament := by
  refine ⟨?_, ?_, canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|Entity| ≥ 2`,
`|DivineHypostasis| ≥ 2`, `|Community| ≥ 2`, `|Being| ≥ 2`, distinct `MoralAct`
species, `adjChurchPlanNodes.length ≥ 2`, `adjChurchPlanPastoralAnchors.length ≥ 2`)
proving `CanonicalChurchInGodsPlanBody` and `ChurchInGodsPlanInBriefPredicates` hold
simultaneously (`CCC 748, 780`).
@non_trivial_witness id=WIT-1481 ccc_id=748 span=0..693 register=R1_ONTOLOGY
-/
theorem witnessChurchPlan_joint_satisfiability_nontrivial :
    ∃ (e1 e2 : witnessChurchPlanModel.analogical.Entity)
      (h1 h2 : witnessChurchPlanModel.christology.trinity.DivineHypostasis)
      (c1 c2 : witnessChurchPlanModel.ecclesial.Community)
      (b1 b2 : witnessChurchPlanModel.privatio.Being)
      (a1 a2 : MoralAct),
      e1 ≠ e2 ∧ h1 ≠ h2 ∧ c1 ≠ c2 ∧ b1 ≠ b2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjChurchPlanNodes.length ≥ 2 ∧
      adjChurchPlanPastoralAnchors.length ≥ 2 ∧
      CanonicalChurchInGodsPlanBody witnessChurchPlanModel ∧
      ChurchInGodsPlanInBriefPredicates witnessChurchPlanModel := by
  refine ⟨.creatorTriuneEntity, .churchCreatedEntity,
    .father, .holySpirit,
    .catholicChurch, .separatedCommunity,
    .intactHost, .fallenAngelHost,
    witnessCIGP_EvangelicalCharityAct, witnessCIGP_SelfishRejectionAct,
    ?_, canonicalHypostasis_distinct.2.2, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
    witnessChurchPlanBody, witnessChurchPlanInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessCIGP_EvangelicalCharityAct.evaluateObjective =
        witnessCIGP_SelfishRejectionAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B25_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_churchPlan_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and ecclesial taxonomy non-collapse witness verifying strict
cardinalities (`adjChurchPlanPastoralAnchors.length ≥ 2`,
`adjChurchPlanImageryAnchors.length ≥ 2`), pairwise distinct `R4_PASTORAL` anchor
IDs (`753..758`), and distinct `BiblicalEcclesialImageKind`, `ChurchMeaningMode`,
`EcclesialHistoryStage`, and `EcclesialPolarityPair` discriminators (`CCC 752..758, 771`).
@non_trivial_witness id=WIT-1482 ccc_id=753 span=0..540 register=R4_PASTORAL
-/
theorem witnessChurchPlan_pastoral_anchors_and_modes_distinct :
    adjChurchPlanPastoralAnchors.length ≥ 2 ∧
    adjChurchPlanImageryAnchors.length ≥ 2 ∧
    adjPa753.node.cccId ≠ adjPa754.node.cccId ∧
    adjPa754.node.cccId ≠ adjPa755.node.cccId ∧
    adjPa755.node.cccId ≠ adjPa756.node.cccId ∧
    adjPa756.node.cccId ≠ adjPa757.node.cccId ∧
    adjPa757.node.cccId ≠ adjPa758.node.cccId ∧
    BiblicalEcclesialImageKind.sheepfoldAndGoodShepherd ≠
      BiblicalEcclesialImageKind.heavenlyMotherAndSpotlessSpouse ∧
    ChurchMeaningMode.liturgicalEucharisticAssembly ≠
      ChurchMeaningMode.universalWorldwideCommunity ∧
    EcclesialHistoryStage.prefiguredFromCreation ≠
      EcclesialHistoryStage.perfectedInHeavenlyGlory ∧
    EcclesialPolarityPair.hierarchicalSocietyAndMysticalBody ≠
      EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adjudicated_churchPlan_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · change adjChurchPlanPastoralAnchors.length ≥ 2
    rw [adjudicated_churchPlan_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged & Downstream Countermodels (`IP-1480 .. IP-1483` Withheld)
Prove `CanonicalChurchInGodsPlanBody`, pure zero-bridge `InBrief779, 780`, and
direct Body cores (`777_core, 778_core`) hold while bridged conclusions (`777, 778`)
and downstream targets (`IP-1482, IP-1483`) fail when targets are `False`, and
prove `748..776` remains decoupled from downstream `CCC 811..870` / `1021..1060`
canonical flags.
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1480` (`CCC 777`). -/
def countermodelCIGP_Unbridged777 : CanonicalChurchInGodsPlanModel :=
  { witnessChurchPlanModel with
    wordConvokesPeopleAndNourishedByChristsBody := False }

/--
`countermodelCIGP_Unbridged777` satisfies `CanonicalChurchInGodsPlanBody`,
`InBrief778`, `InBrief779`, and `InBrief780`, while falsifying `InBrief777` and
`ChurchInGodsPlanInBriefPredicates`.
-/
theorem countermodel_churchPlan_777_isolated :
    CanonicalChurchInGodsPlanBody countermodelCIGP_Unbridged777 ∧
    InBrief778 countermodelCIGP_Unbridged777 ∧
    InBrief779 countermodelCIGP_Unbridged777 ∧
    InBrief780 countermodelCIGP_Unbridged777 ∧
    ¬ InBrief777 countermodelCIGP_Unbridged777 ∧
    ¬ ChurchInGodsPlanInBriefPredicates countermodelCIGP_Unbridged777 := by
  have hb : CanonicalChurchInGodsPlanBody countermodelCIGP_Unbridged777 :=
    { witnessChurchPlanBody with }
  refine ⟨hb,
    body_entails_inBrief778 countermodelCIGP_Unbridged777 hb witnessIP1481,
    body_directly_entails_inBrief779 countermodelCIGP_Unbridged777 hb,
    body_directly_entails_inBrief780 countermodelCIGP_Unbridged777 hb,
    ?_, ?_⟩
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.ib777.2.2.2.2.2.2

/-- Master unbridged countermodel setting all `4` bridge targets (`IP-1480 .. IP-1483`) to `False`. -/
def countermodelCIGP_UnbridgedAll : CanonicalChurchInGodsPlanModel :=
  { witnessChurchPlanModel with
    wordConvokesPeopleAndNourishedByChristsBody := False
    resurrectionFulfillmentAndRev14_4Assembly := False
    fullEschatologicalCanonProp := False
    fullEcclesialCanonProp := False }

/-- `countermodelCIGP_UnbridgedAll` still satisfies every Body law in `CanonicalChurchInGodsPlanBody`. -/
theorem countermodelCIGP_UnbridgedAll_satisfies_body :
    CanonicalChurchInGodsPlanBody countermodelCIGP_UnbridgedAll :=
  { witnessChurchPlanBody with }

/--
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=779 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=780 span=0..116 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCIGP_UnbridgedAll` satisfies
`CanonicalChurchInGodsPlanBody`, direct zero-bridge `InBrief779, 780`, and direct
Body cores (`777_core, 778_core`), while falsifying `InBrief777, 778`,
`ChurchInGodsPlanInBriefPredicates`, and downstream `IP-1482, IP-1483` targets.
-/
theorem countermodel_churchPlan_unbridged_inBrief_separation :
    CanonicalChurchInGodsPlanBody countermodelCIGP_UnbridgedAll ∧
    InBrief779 countermodelCIGP_UnbridgedAll ∧
    InBrief780 countermodelCIGP_UnbridgedAll ∧
    (countermodelCIGP_UnbridgedAll.ekklesiaMeansConvocation ∧
     countermodelCIGP_UnbridgedAll.callsTogetherPeopleFromEarthsEnds ∧
     countermodelCIGP_UnbridgedAll.liturgicalEucharistCfg.sacrament = .eucharist ∧
     countermodelCIGP_UnbridgedAll.liturgicalEucharistCfg.isValid = true ∧
     countermodelCIGP_UnbridgedAll.drawsLifeFromWordAndChristBody ∧
     countermodelCIGP_UnbridgedAll.soHerselfBecomesChristsBody) ∧
    (countermodelCIGP_UnbridgedAll.churchIsGoalOfAllThings ∧
     countermodelCIGP_UnbridgedAll.universalSacramentManifestingGodsLovePlan ∧
     (∀ s : EcclesialHistoryStage, countermodelCIGP_UnbridgedAll.stageRealized s) ∧
     countermodelCIGP_UnbridgedAll.kingdomShinesInWordWorksAndPresence ∧
     countermodelCIGP_UnbridgedAll.bornFromCrossSelfGivingAndPiercedSide ∧
     countermodelCIGP_UnbridgedAll.pentecostSpiritSanctifiesAndDisplaysChurch ∧
     countermodelCIGP_UnbridgedAll.allJustFromAbelToLastElectGathered) ∧
    ¬ InBrief777 countermodelCIGP_UnbridgedAll ∧
    ¬ InBrief778 countermodelCIGP_UnbridgedAll ∧
    ¬ ChurchInGodsPlanInBriefPredicates countermodelCIGP_UnbridgedAll ∧
    ¬ countermodelCIGP_UnbridgedAll.fullEschatologicalCanonProp ∧
    ¬ countermodelCIGP_UnbridgedAll.fullEcclesialCanonProp := by
  have hb := countermodelCIGP_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief779 countermodelCIGP_UnbridgedAll hb,
    body_directly_entails_inBrief780 countermodelCIGP_UnbridgedAll hb,
    body_directly_entails_inBrief777_core countermodelCIGP_UnbridgedAll hb,
    body_directly_entails_inBrief778_core countermodelCIGP_UnbridgedAll hb,
    ?_, ?_, ?_, id, id⟩
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2.2
  · intro h; exact h.ib777.2.2.2.2.2.2

/--
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=777 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=778 span=0..426 register=R1_ONTOLOGY
Proves all four implicit bridge structures (`IP-1480 .. IP-1483`) are strictly
uninhabitable on `countermodelCIGP_UnbridgedAll`.
-/
theorem countermodel_churchPlan_bridges_uninhabitable :
    ¬ IP1480_WordConvocationAndEucharisticNourishmentBridge
        countermodelCIGP_UnbridgedAll.liturgicalEucharistCfg
        (countermodelCIGP_UnbridgedAll.ekklesiaMeansConvocation ∧
         countermodelCIGP_UnbridgedAll.callsTogetherPeopleFromEarthsEnds)
        (countermodelCIGP_UnbridgedAll.drawsLifeFromWordAndChristBody ∧
         countermodelCIGP_UnbridgedAll.soHerselfBecomesChristsBody)
        countermodelCIGP_UnbridgedAll.wordConvokesPeopleAndNourishedByChristsBody ∧
    ¬ IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge
        countermodelCIGP_UnbridgedAll.eschatology
        countermodelCIGP_UnbridgedAll.bornFromCrossSelfGivingAndPiercedSide
        (countermodelCIGP_UnbridgedAll.pentecostSpiritSanctifiesAndDisplaysChurch ∧
         countermodelCIGP_UnbridgedAll.allJustFromAbelToLastElectGathered)
        countermodelCIGP_UnbridgedAll.resurrectionFulfillmentAndRev14_4Assembly ∧
    ¬ IP1482_PilgrimChurchToFullEschatologicalCanonBridge
        countermodelCIGP_UnbridgedAll.eschatology
        countermodelCIGP_UnbridgedAll.perfectedInHeavenAtGloriousReturnAfterGreatTrials
        countermodelCIGP_UnbridgedAll.fullEschatologicalCanonProp ∧
    ¬ IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge
        countermodelCIGP_UnbridgedAll.ecclesial
        countermodelCIGP_UnbridgedAll.fourMarksInseparableFromTriuneFaith
        (countermodelCIGP_UnbridgedAll.twelveRepresentIsraelAndFoundationStones ∧
         countermodelCIGP_UnbridgedAll.righteousFearingGodAcceptableInEveryNation)
        countermodelCIGP_UnbridgedAll.fullEcclesialCanonProp := by
  have hb := countermodelCIGP_UnbridgedAll_satisfies_body
  have hc77 := body_directly_entails_inBrief777_core countermodelCIGP_UnbridgedAll hb
  have hc78 := body_directly_entails_inBrief778_core countermodelCIGP_UnbridgedAll hb
  have hfr := hb.article9CredalFrame748_750
  have hpl := hb.eternalPlanAndCovenant759_762
  have hinst := hb.institutionAndPilgrimage763_769
  have hesch := hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.convocationAndEucharistToWordInstrument
      hc77.2.2.1 hc77.2.2.2.1 ⟨hc77.1, hc77.2.1⟩ ⟨hc77.2.2.2.2.1, hc77.2.2.2.2.2⟩
  · intro hip1
    exact hip1.crossAndJustToResurrectionAndRev14_4
      hesch.1 hesch.2 hc78.2.2.2.2.1 ⟨hc78.2.2.2.2.2.1, hc78.2.2.2.2.2.2⟩
  · intro hip2
    exact hip2.pilgrimConsummationToFullEschatologicalCanon
      hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hesch.1 hesch.2
  · intro hip3
    exact hip3.marksAndPeterToFullEcclesialCanon
      hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨hinst.2.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hinst.2.2.2.2.2.1
      hinst.2.2.2.2.1

/--
Downstream decoupling countermodel (`IP-1482, IP-1483`): withholds downstream
Article 9.3 / Article 12 canonical flags (`ecclesial.isCanonical = false`,
`eschatology.isCanonical = false`), demonstrating that `CanonicalChurchInGodsPlanBody`
and all four `B25` *In Brief* propositions (`777..780`) hold without silently bundling
downstream `CCC 811..870` or `CCC 1021..1060` canons.
-/
def countermodelCIGP_DownstreamDecoupled : CanonicalChurchInGodsPlanModel :=
  { witnessChurchPlanModel with
    ecclesial := { witnessCIGP_Ecclesial with includesSinnersWhileRemainingHoly := false }
    eschatology := { witnessCIGP_Eschatology with purgatoryAssuredOfSalvation := false }
    fullEschatologicalCanonProp := False
    fullEcclesialCanonProp := False }

/--
@provenance ccc_id=750 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=769 span=0..659 register=R1_ONTOLOGY
Proves `CanonicalChurchInGodsPlanBody` and `ChurchInGodsPlanInBriefPredicates` hold
on `countermodelCIGP_DownstreamDecoupled` even while `ecclesial.isCanonical = false`
and `eschatology.isCanonical = false`.
-/
theorem countermodel_churchPlan_downstream_canon_decoupled :
    CanonicalChurchInGodsPlanBody countermodelCIGP_DownstreamDecoupled ∧
    ChurchInGodsPlanInBriefPredicates countermodelCIGP_DownstreamDecoupled ∧
    countermodelCIGP_DownstreamDecoupled.ecclesial.isCanonical = false ∧
    countermodelCIGP_DownstreamDecoupled.eschatology.isCanonical = false := by
  have hb : CanonicalChurchInGodsPlanBody countermodelCIGP_DownstreamDecoupled :=
    { nodesMatchStructure := witnessChurchPlanBody.nodesMatchStructure
      article9CredalFrame748_750 := witnessChurchPlanBody.article9CredalFrame748_750
      etymologyAndModes751_752 := witnessChurchPlanBody.etymologyAndModes751_752
      pastoralAnchorsIntact753_758 := witnessChurchPlanBody.pastoralAnchorsIntact753_758
      eternalPlanAndCovenant759_762 := witnessChurchPlanBody.eternalPlanAndCovenant759_762
      institutionAndPilgrimage763_769 := witnessChurchPlanBody.institutionAndPilgrimage763_769
      mysteryAndSacrament770_776 := witnessChurchPlanBody.mysteryAndSacrament770_776 }
  have hip0 : IP1480_WordConvocationAndEucharisticNourishmentBridge
      countermodelCIGP_DownstreamDecoupled.liturgicalEucharistCfg
      (countermodelCIGP_DownstreamDecoupled.ekklesiaMeansConvocation ∧
       countermodelCIGP_DownstreamDecoupled.callsTogetherPeopleFromEarthsEnds)
      (countermodelCIGP_DownstreamDecoupled.drawsLifeFromWordAndChristBody ∧
       countermodelCIGP_DownstreamDecoupled.soHerselfBecomesChristsBody)
      countermodelCIGP_DownstreamDecoupled.wordConvokesPeopleAndNourishedByChristsBody :=
    witnessIP1480
  have hip1 : IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge
      countermodelCIGP_DownstreamDecoupled.eschatology
      countermodelCIGP_DownstreamDecoupled.bornFromCrossSelfGivingAndPiercedSide
      (countermodelCIGP_DownstreamDecoupled.pentecostSpiritSanctifiesAndDisplaysChurch ∧
       countermodelCIGP_DownstreamDecoupled.allJustFromAbelToLastElectGathered)
      countermodelCIGP_DownstreamDecoupled.resurrectionFulfillmentAndRev14_4Assembly :=
    { crossAndJustToResurrectionAndRev14_4 := fun hTim hNew _ _ => ⟨hTim, hNew⟩ }
  refine ⟨hb,
    body_entails_churchInGodsPlan_inBrief countermodelCIGP_DownstreamDecoupled hb hip0 hip1,
    rfl, rfl⟩

end FormalCCC.Models.Pillar1.ChurchInGodsPlan
