import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple
import FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple
import FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple
import FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1500 .. IP-1507`),
and Unbridged *In Brief* Countermodels for `P1_25_ChurchBodyAndTemple`
(`CCC 781..810`, Tier 1, `inBriefBlock_26` / `B26`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple`:
   - `CanonicalChurchBodyAndTempleModel` (`witnessCBT_Model`)
   - `CanonicalChurchBodyAndTempleBody` (`witnessCBT_Body`)
   - `ChurchBodyAndTempleInBriefPredicates` (`witnessCBT_InBrief`, derived via
     `body_entails_churchBodyAndTemple_inBrief` consuming `witnessIP1500 .. witnessIP1507`)
2. Instantiates ALL eight uncovered implicit bridges `IP-1500 .. IP-1507` from
   `FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple`.
3. Verifies adjudicated guardrails, zero primary `R4_PASTORAL` anchors (`30` nodes in
   `B26`), and bidirectional `BlindA ↔ Canonical ↔ BlindB` roundtrip equivalence
   (`toBlindADoctrine`, `toBlindBSystem`,
   `blindA_withKernelEnrichment_implies_canonicalBody`,
   `blindB_withBodyEnrichment_implies_canonicalBody`,
   `blinda_inBrief_iff_blindb_via_canonical`).
4. Exports positive non-triviality witness theorems (`WIT-1500 .. WIT-1502`, within
   reserved `WIT-1500..1519`) proving multi-element separation across Trinitarian
   hypostases, analogical Bridegroom/Bride/member entities, ecclesial communities,
   Christological natures and wills, typed Covenant/Collective/Munus/Bridal/Charism
   carriers, charism claims, sacramental configurations, deontic moral acts, enum
   discriminators, and structural node count (`adjChurchBodyAndTempleNodes.length ≥ 2`).
5. Constructs explicit atomic-split and master unbridged countermodels
   (`countermodelCBT_Unbridged808BloodOnly`, `countermodelCBT_Unbridged808MotherOnly`,
   `countermodelCBT_UnbridgedAll`) proving `CanonicalChurchBodyAndTempleBody`, pure
   zero-bridge `InBrief803, 809`, and all seven direct Body cores (`802_core, 804_core,
   805_core, 806_core, 807_core, 808_core, 810_core`) hold while bridged *In Brief*
   summaries fail when `IP-1500 .. IP-1507` are withheld, and proving every bridge
   structure is strictly uninhabitable on `countermodelCBT_UnbridgedAll`.
-/

namespace FormalCCC.Models.Pillar1.ChurchBodyAndTemple

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple
open FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple
  (PeopleOfGodMark MessianicOffice BodyOfChristAspect SpiritOperationKind)
open FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple
  (CovenantEconomyStage PeopleCollectiveKind ChristParticipatedMunus
   BodyMysticalAspect BridalPersonalRole CharismDiscernmentOutcome)
open FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 781..801`)
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
-/

/-- External Trinitarian operations across covenantal calling, eucharistic incorporation, and Spirit indwelling. -/
inductive WitnessCBT_Operation where
  | covenantalGathering
  | eucharisticBodyBuilding
  | charismDistribution
  deriving DecidableEq, Repr, BEq

/-- Two-element ecclesial carrier separating Catholic fullness from separated communities (`CCC 791`). -/
inductive WitnessCBT_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical carrier separating Christ the Bridegroom from Church Bride and members (`CCC 796`). -/
inductive WitnessCBT_Entity where
  | christBridegroom
  | churchBride
  | faithfulMember
  deriving DecidableEq, Repr, BEq

/-- Two-element covenant carrier separating Israel's preparatory figure from the New Covenant in blood (`CCC 781`). -/
inductive WitnessCBT_CovenantCarrier where
  | israelOld
  | christNew
  deriving DecidableEq, Repr, BEq

/-- Two-element collective carrier separating mundane political groups from the messianic People of God (`CCC 782`). -/
inductive WitnessCBT_CollectiveCarrier where
  | worldlyPolitical
  | ecclesialMessianic
  deriving DecidableEq, Repr, BEq

/-- Three-element messianic office carrier separating priestly, prophetic, and kingly participation (`CCC 783`). -/
inductive WitnessCBT_MunusCarrier where
  | priest
  | prophet
  | king
  deriving DecidableEq, Repr, BEq

/-- Two-element personal carrier separating Head Bridegroom and ecclesial Bride (`CCC 796`). -/
inductive WitnessCBT_BridalCarrier where
  | bridegroom
  | bride
  deriving DecidableEq, Repr, BEq

/-- Two-element charism carrier separating extraordinary gifts from humble service charisms (`CCC 798..799`). -/
inductive WitnessCBT_CharismCarrier where
  | extraordinary
  | humble
  deriving DecidableEq, Repr, BEq

/-- Two-element charism claim carrier separating ordered service claims from autonomous claims (`CCC 800..801`). -/
inductive WitnessCBT_CharismClaim where
  | orderedHealingClaim
  | autonomousSelfSeekingClaim
  deriving DecidableEq, Repr, BEq

private def cbtOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem cbtOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ cbtOriginOpposed h h := by
  cases h <;>
    simp [cbtOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem cbtOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : cbtOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [cbtOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal Creator domain profile (`CCC 783, 792, 796`). -/
def witnessCBT_Creator : CreatorDomain where
  label := "EcclesialHeadCreator"
  isInfinite := true
  isSimple := true
  isEternal := true

/-- Finite created human nature profile (`CCC 782, 796..797`). -/
def witnessCBT_Creature : CreatureDomain where
  label := "CreatedHumanMember"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := true

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 781..797`). -/
def witnessCBT_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessCBT_Operation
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
  opposedByOrigin := cbtOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hopp => absurd hopp (by subst heq; exact cbtOriginOpposed_refl_false h1)⟩
    · exact ⟨Or.inr (cbtOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical composite human nature template (`CCC 797`). -/
def witnessCBT_CompositeHuman : CompositeHumanNature where
  creatureProfile := witnessCBT_Creature
  hasMaterialBody := true
  hasSpiritualSoul := true
  soulIsFormOfBody := true
  formsSingleHumanNature := true
  soulOrigin := .immediateCreationByGod
  soulIsImmortal := true
  bodyReunitedAtResurrection := true
  spiritOrderedToSupernaturalEnd := true
  noDualityInSoul := true
  bodyIsGood := true

/-- Canonical Chalcedonian and Dyothelite union grounding Christ's Headship (`CCC 792`). -/
def witnessCBT_Christology : HypostaticUnion where
  trinity := witnessCBT_Trinity
  divineSpec :=
    { creator := witnessCBT_Creator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := witnessCBT_CompositeHuman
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

/-- Canonical `EcclesialCommunion` modeling *subsistit in* and apostolic Petrine structure (`CCC 785, 791, 801`). -/
def witnessCBT_Ecclesial : EcclesialCommunion where
  Community := WitnessCBT_Community
  catholicChurch := .catholicChurch
  separatedCommunity := .separatedCommunity
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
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

/-- Analogical predication system keeping Bridegroom Creator distinct from Bride and members (`CCC 796`). -/
def witnessCBT_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessCBT_Entity
  isCreator := fun e => e = .christBridegroom
  isCreature := fun e => e = .churchBride ∨ e = .faithfulMember
  analogicallyGood := fun e =>
    e = .christBridegroom ∨ e = .churchBride ∨ e = .faithfulMember
  finiteSpatiotemporal := fun e => e = .churchBride ∨ e = .faithfulMember
  creatorCreatureDisjoint := fun e h => by
    rcases h with ⟨hc, hcr⟩
    cases e <;> simp at hc hcr
  creatorNotFinite := fun e hc hfin => by
    cases e <;> simp at hc hfin
  creatureFiniteWhenGood := fun _ hcr _ => hcr
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

/-- Canonical eschatological framework grounding Kingdom perfection (`CCC 782`). -/
def witnessCBT_Eschatology : EschatologicalJudgment where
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

def witnessCBT_Grace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

def witnessCBT_SupernaturalLife : SupernaturalLife where
  grace := witnessCBT_Grace
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

def witnessCBT_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

def witnessCBT_GraceCooperation : GraceFreeWillCooperation where
  grace := witnessCBT_Grace
  freedom := witnessCBT_Freedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

def witnessCBT_ChurchIntention : MinisterialIntention where
  voluntary :=
    { isDeliberate := true
      primaryEnd :=
        { targetLabel := "ecclesialSacrament"
          conformsToTrueGood := true
          orderedToUltimateEnd := true
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := true }
  toDoWhatChurchDoes := true

def witnessCBT_ShepherdMinister : SacramentalMinister where
  role := .bishop
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

private def mkCBT_SacramentCfg (k : SacramentKind) (signLabel endLabel : String)
    (role : MinisterialRole) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := role
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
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

def witnessCBT_BaptismCfg : SacramentalConfig :=
  mkCBT_SacramentCfg .baptism "water" "baptismalRebirth" .priest

def witnessCBT_EucharistCfg : SacramentalConfig :=
  mkCBT_SacramentCfg .eucharist "breadAndWine" "eucharisticUnion" .priest

def witnessCBT_ConfirmationCfg : SacramentalConfig :=
  mkCBT_SacramentCfg .confirmation "chrism" "spiritAnointing" .bishop

private def mkCBT_GoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkCBT_EvilAct (objLabel endLabel ctxLabel : String)
    (invIgn culNeg : Bool) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := invIgn
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := invIgn
      culpableNegligence := culNeg
      followsJudgmentInGoodFaith := invIgn }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

def witnessCharityNewLawAct : MoralAct :=
  mkCBT_GoodAct "christlikeCharityNewLaw" "buildPeopleOfGod" "newCovenantLaw"

def witnessRoyalServiceAct : MoralAct :=
  mkCBT_GoodAct "royalServiceToPoorAndSuffering" "serveChristInPoor" "kinglyPriesthood"

def witnessPureConscienceDevotionAct : MoralAct :=
  mkCBT_GoodAct "selfMasteryPureConscience" "heartAltarOffering" "interiorFreedom"

def witnessSelfIndulgentNeglectAct : MoralAct :=
  mkCBT_EvilAct "selfIndulgentNeglectOfWeak" "selfishDomination" "abdicatedService" false true

def witnessFraternalSolidarityAct : MoralAct :=
  mkCBT_GoodAct "mutualBodySolidarity" "shareJoyAndSuffering" "mysticalBody"

def witnessCharitableSubmittedCharismAct : MoralAct :=
  mkCBT_GoodAct "charitableSubmittedCharism" "edifyChurchInLove" "pastoralOrder"

def witnessNonCharitableCharismAct : MoralAct :=
  mkCBT_EvilAct "nonCharitableCharismDisplay" "vainglory" "unmeasuredZeal" true false

def witnessUnsubmittedCharismAct : MoralAct :=
  mkCBT_EvilAct "unsubmittedAutonomousCharism" "defyShepherds" "factionalAutonomy" false true

def witnessExtinguishingSpiritAct : MoralAct :=
  mkCBT_EvilAct "extinguishingAuthenticSpirit" "suppressGenuineGift" "abusedOversight" false true

/-!
### 2. Constructive Instantiation of `CanonicalChurchBodyAndTempleModel` & `CanonicalChurchBodyAndTempleBody`
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
-/

/--
Constructive inhabited `CanonicalChurchBodyAndTempleModel` uniting all Kernel
carriers, multi-element typed domains (`|D| > 1`), `9` `R3_DEONTIC` `MoralAct`
profiles, `3` `R2_SACRAMENTAL` configs, `30` `B26` nodes, and the `8` *In Brief*
bridge target propositions (`IP-1500 .. IP-1507`).
-/
def witnessCBT_Model : CanonicalChurchBodyAndTempleModel where
  clusterNodes := adjChurchBodyAndTempleNodes
  trinity := witnessCBT_Trinity
  christology := witnessCBT_Christology
  ecclesial := witnessCBT_Ecclesial
  analogical := witnessCBT_Analogical
  creatorProfile := witnessCBT_Creator
  creatureProfile := witnessCBT_Creature
  eschatology := witnessCBT_Eschatology
  humanBodySoulTemplate := witnessCBT_CompositeHuman
  filialIndwellingGrace := witnessCBT_Grace
  filialSupernaturalLife := witnessCBT_SupernaturalLife
  filialDignityFreedom := witnessCBT_Freedom
  graceCooperation := witnessCBT_GraceCooperation
  christBridegroomEntity := .christBridegroom
  churchBrideEntity := .churchBride
  faithfulMemberEntity := .faithfulMember
  CovenantCarrier := WitnessCBT_CovenantCarrier
  israelOldCovenant := .israelOld
  christNewCovenant := .christNew
  covenantsDistinct := by intro h; cases h
  covenantStageOf := fun
    | .israelOld => .preparatoryIsraelFigure
    | .christNew => .ratifiedNewCovenantInBlood
  CollectiveCarrier := WitnessCBT_CollectiveCarrier
  worldlyPoliticalGroup := .worldlyPolitical
  ecclesialMessianicPeople := .ecclesialMessianic
  collectivesDistinct := by intro h; cases h
  collectiveKindOf := fun
    | .worldlyPolitical => .mundaneHistoricalGroup
    | .ecclesialMessianic => .messianicPeopleOfGod
  MunusCarrier := WitnessCBT_MunusCarrier
  priestlyCarrier := .priest
  propheticCarrier := .prophet
  kinglyCarrier := .king
  priestVsProphetDistinct := by intro h; cases h
  prophetVsKingDistinct := by intro h; cases h
  priestVsKingDistinct := by intro h; cases h
  munusKindOf := fun
    | .priest => .priestlyMunus
    | .prophet => .propheticMunus
    | .king => .kinglyMunus
  BridalPartnerCarrier := WitnessCBT_BridalCarrier
  bridegroomSubject := .bridegroom
  brideSubject := .bride
  bridalPartnersDistinct := by intro h; cases h
  bridalRoleOf := fun
    | .bridegroom => .christBridegroomHead
    | .bride => .churchSpotlessBrideBody
  CharismCarrier := WitnessCBT_CharismCarrier
  extraordinaryCharism := .extraordinary
  humbleCharism := .humble
  charismsDistinct := by intro h; cases h
  charismOrderedToCommonGood := fun _ => true
  CharismClaim := WitnessCBT_CharismClaim
  isGenuineSpiritGift := fun c => c = .orderedHealingClaim
  conformsToCharityMeasure := fun c => c = .orderedHealingClaim
  submittedToChurchShepherds := fun c => c = .orderedHealingClaim
  orderedToCommonGood := fun c => c = .orderedHealingClaim
  markHolds := fun mk => mk = mk
  officeParticipated := fun o => o = o
  bodyAspectActive := fun a => a = a
  spiritOperationActive := fun op => op = op
  discernmentRuleOutcome := fun o => o = .authenticCharityOrderedEdification
  baptismCfg := witnessCBT_BaptismCfg
  eucharistCfg := witnessCBT_EucharistCfg
  confirmationAnointingCfg := witnessCBT_ConfirmationCfg
  pastoralShepherdMinister := witnessCBT_ShepherdMinister
  sacramentalChurchIntention := witnessCBT_ChurchIntention
  charityNewLawAct := witnessCharityNewLawAct
  royalServiceAct := witnessRoyalServiceAct
  pureConscienceDevotionAct := witnessPureConscienceDevotionAct
  selfIndulgentNeglectAct := witnessSelfIndulgentNeglectAct
  fraternalSolidarityAct := witnessFraternalSolidarityAct
  charitableSubmittedCharismAct := witnessCharitableSubmittedCharismAct
  nonCharitableCharismAct := witnessNonCharitableCharismAct
  unsubmittedCharismAct := witnessUnsubmittedCharismAct
  extinguishingSpiritAct := witnessExtinguishingSpiritAct
  universalAcceptableFearAndRightAction :=
    WitnessCBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  savedAsOrderedPeopleNotIsolatedIndividuals :=
    WitnessCBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  israelCovenantPreparesSpiritNewCovenant :=
    WitnessCBT_CovenantCarrier.israelOld ≠ .christNew
  onePeopleFromJewAndGentileInSpiritNotFlesh :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  godPropertyOfNoSingleNation :=
    WitnessCBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  chosenRaceRoyalPriesthoodHolyNation :=
    WitnessCBT_MunusCarrier.priest ≠ .king
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth :=
    witnessCBT_BaptismCfg.isValid = true
  christAnointedHeadFlowsSpiritIntoMessianicBody :=
    CanonicalDivineHypostasis.son ≠ .holySpirit
  statusOfFilialDignityFreedomAndHeartTemple :=
    witnessCBT_SupernaturalLife.isActive = true
  newLawOfSpiritCommandsChristlikeCharity :=
    witnessCharityNewLawAct.evaluateObjective = .morallyGood
  missionAsSaltLightAndSureSeedForHumanity :=
    WitnessCBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  destinyBegunKingdomPerfectedAtEndOfTime :=
    witnessCBT_Eschatology.newHeavensAndNewEarth = true
  christAnointedPriestProphetAndKingByFather :=
    WitnessCBT_MunusCarrier.priest ≠ .prophet
  missionAndServiceResponsibilitiesFlow :=
    WitnessCBT_MunusCarrier.prophet ≠ .king
  baptismalFaithEntryConfersUniquePriestlyVocation :=
    (evaluateSacrament witnessCBT_BaptismCfg).character.indelible = true
  consecratedSpiritualHouseDistinctFromMinisterial :=
    MinisterialRole.priest ≠ .layOrUnbaptized
  propheticSensusFideiLayAndClergyAdhesion :=
    witnessCBT_Ecclesial.foundation.preservesApostolicDepositOfFaith = true
  witnessesAndDeepensFaithInWorld :=
    MessianicOffice.propheticOffice ≠ .royalOffice
  christExercisesKingshipByCrossResurrectionService :=
    MessianicOffice.royalOffice ≠ .priestlyOffice
  christianReigningMeansServingPoorAndSuffering :=
    witnessRoyalServiceAct.evaluateObjective = .morallyGood
  selfMasteryInObedienceAndPureConscienceHeartAltar :=
    witnessPureConscienceDevotionAct.evaluateObjective = .morallyGood
  associatesDisciplesWithMissionJoySuffering :=
    BodyOfChristAspect.unityAndDiversityOfMembers ≠ .christHeadOfBody
  vineBranchesAndEucharisticAbiding :=
    BodyMysticalAspect.memberMutualUnityInChrist ≠ .christHeadshipPreeminence
  realBodyAndBloodEucharisticCommunion :=
    witnessCBT_EucharistCfg.isValid = true
  ascensionPromiseAndSpiritIntensifyCommunion :=
    CanonicalDivineHypostasis.son ≠ .holySpirit
  mysticallyConstitutesNationsAsHisBody :=
    witnessCBT_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  bodyComparisonUnitesInChristNotMerelyAroundHim :=
    BodyOfChristAspect.unityAndDiversityOfMembers ≠ .churchBrideOfChrist
  sacramentsUniteReallyWithPassionAndGlory :=
    witnessCBT_BaptismCfg.isValid = true ∧ witnessCBT_EucharistCfg.isValid = true
  baptismUnitesDeathResurrectionEucharistBuildsCommunion :=
    SacramentKind.baptism ≠ .eucharist
  bodyUnityPreservesDiversityAndMinistries :=
    BodyOfChristAspect.unityAndDiversityOfMembers ≠ .christHeadOfBody
  mysticalUnityStimulatesMutualCharity :=
    witnessFraternalSolidarityAct.evaluateObjective = .morallyGood
  baptismalBodyTriumphsOverHumanDivisions :=
    WitnessCBT_Community.catholicChurch ≠ .separatedCommunity
  christPreeminentHeadOfCreationAndChurch :=
    WitnessCBT_Entity.christBridegroom ≠ .churchBride
  christExtendsReignOverAllThingsThroughChurch :=
    BodyOfChristAspect.christHeadOfBody ≠ .churchBrideOfChrist
  membersConformToChristSufferingAndGlory :=
    witnessCBT_GraceCooperation.isAuthenticMerit = true
  christProvidesGrowthGiftsWithinBody :=
    BodyOfChristAspect.christHeadOfBody ≠ .unityAndDiversityOfMembers
  christusTotusHeadAndMembersOneMysticalPerson :=
    WitnessCBT_BridalCarrier.bridegroom ≠ .bride
  unityImpliesPersonalDistinctionBridegroomAndBride :=
    WitnessCBT_Entity.christBridegroom ≠ .churchBride
  everlastingCovenantExPersonaCapitisEtCorporis :=
    WitnessCBT_BridalCarrier.bride ≠ .bridegroom
  spiritIsSoulOfMysticalBodyAndLivingTemple :=
    witnessCBT_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  whereChurchIsSpiritAndEveryGraceAre :=
    witnessCBT_Ecclesial.catholicChurch = .catholicChurch
  spiritPrincipleOfVitalSavingAction :=
    SpiritOperationKind.godsWordBuildingUp ≠ .specialGracesCharisms
  buildsBodyViaWordBaptismSacramentsGraceVirtues :=
    SpiritOperationKind.baptismFormingBody ≠ .virtuesForGoodAction
  specialGracesCharismsFitFaithfulForRenewal :=
    WitnessCBT_CharismCarrier.extraordinary ≠ .humble
  charismsOrderedToChurchBuildingAndWorldNeeds :=
    WitnessCBT_CharismClaim.orderedHealingClaim ≠ .autonomousSelfSeekingClaim
  charismsAcceptedWithGratitudeUnderCharityMeasure :=
    witnessCharitableSubmittedCharismAct.evaluateObjective = .morallyGood
  discernmentNecessaryNoneExemptFromShepherds :=
    witnessCBT_ShepherdMinister.role = .bishop
  shepherdsTestAllWithoutExtinguishingSpirit :=
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠ .extinguishingSpiritRejection
  titus2_14RedemptionFromAllIniquity :=
    WitnessCBT_CovenantCarrier.christNew ≠ .israelOld
  lg13AndAg1UniversalFamilyCall :=
    WitnessCBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  eucharisticPreeminenceAboveAllSacraments :=
    SacramentKind.eucharist ≠ .baptism
  solidarityWithPersecutedMembers :=
    witnessFraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    witnessRoyalServiceAct.evaluateObjective = .morallyGood
  prepositionalReciprocityForAndWithHer :=
    BodyOfChristAspect.christHeadOfBody ≠ .churchBrideOfChrist
  purifiedByHisBlood :=
    WitnessCBT_CovenantCarrier.christNew ≠ .israelOld
  fruitfulMotherOfGodsChildren :=
    WitnessCBT_BridalCarrier.bride ≠ .bridegroom
  cyprianLg4TrinitarianUnityGrounding :=
    CanonicalDivineHypostasis.father ≠ .son ∧
    CanonicalDivineHypostasis.son ≠ .holySpirit

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Constructive proof that `CanonicalChurchBodyAndTempleBody witnessCBT_Model` is inhabited
with zero gaps and zero custom axioms.
-/
theorem witnessCBT_Body : CanonicalChurchBodyAndTempleBody witnessCBT_Model where
  nodesExact := rfl
  kernelCoherence :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  peopleOfGodDoctrine :=
    ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     canonicalHypostasis_distinct.2.2.symm, rfl, rfl, (fun _ => rfl),
     (by intro h; cases h), (by intro h; cases h), rfl, canonicalHypostasis_distinct.2.1,
     rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, (by intro h; cases h), (fun _ => rfl), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyOfChristDoctrine :=
    ⟨(by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.2.1, rfl, rfl, (by intro h; cases h), (fun _ => rfl),
     ⟨rfl, rfl⟩, (by intro h; cases h), (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl,
     (by intro h; cases h), rfl, rfl⟩
  templeOfSpiritDoctrine :=
    ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (fun _ => rfl), rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     (fun _ hc => ⟨hc, hc, hc⟩), rfl, (by intro h; cases h), rfl,
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1500 .. IP-1507` & `ChurchBodyAndTempleInBriefPredicates` (`CCC 802..810`)
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1500` (`IP1500_Titus2_14RedemptionPurificationBridge`). -/
theorem witnessIP1500 : IP1500_Titus2_14RedemptionPurificationBridge
    witnessCBT_Model.israelCovenantPreparesSpiritNewCovenant
    (witnessCBT_Model.markHolds .godsOwnAcquiredPeople)
    witnessCBT_Model.christExercisesKingshipByCrossResurrectionService
    witnessCBT_Model.everlastingCovenantExPersonaCapitisEtCorporis
    witnessCBT_Model.titus2_14RedemptionFromAllIniquity where
  covenantRansomAndBridalGiftToTitus2_14 := fun _ _ _ _ => by intro h; cases h

/-- Concrete witness for `IP-1501` (`IP1501_LG13AG1UniversalFamilyCallBridge`). -/
theorem witnessIP1501 : IP1501_LG13AG1UniversalFamilyCallBridge
    witnessCBT_Model.baptismCfg
    (witnessCBT_Model.universalAcceptableFearAndRightAction ∧
     witnessCBT_Model.missionAsSaltLightAndSureSeedForHumanity)
    witnessCBT_Model.lg13AndAg1UniversalFamilyCall where
  baptismalUniversalSeedToOneFamilyCall := fun _ _ _ => by intro h; cases h

/-- Concrete witness for `IP-1502` (`IP1502_EucharisticPreeminenceAboveAllBridge`). -/
theorem witnessIP1502 : IP1502_EucharisticPreeminenceAboveAllBridge
    witnessCBT_Model.eucharistCfg
    witnessCBT_Model.mysticallyConstitutesNationsAsHisBody
    witnessCBT_Model.baptismUnitesDeathResurrectionEucharistBuildsCommunion
    witnessCBT_Model.eucharisticPreeminenceAboveAllSacraments where
  sacramentalBodyToEucharistPreeminence := fun _ _ _ _ => by intro h; cases h

/-- Concrete witness for `IP-1503` (`IP1503_SolidarityWithPersecutedMembersBridge`). -/
theorem witnessIP1503 : IP1503_SolidarityWithPersecutedMembersBridge
    witnessCBT_Model.royalServiceAct
    witnessCBT_Model.fraternalSolidarityAct
    (witnessCBT_Model.mysticalUnityStimulatesMutualCharity ∧
     witnessCBT_Model.christianReigningMeansServingPoorAndSuffering)
    witnessCBT_Model.solidarityWithPersecutedMembers where
  sufferingPoorSolidarityToPersecuted := fun hRoy hSol _ => ⟨hSol, hRoy⟩

/-- Concrete witness for `IP-1504` (`IP1504_PrepositionalReciprocityBridge`). -/
theorem witnessIP1504 : IP1504_PrepositionalReciprocityBridge
    (witnessCBT_Model.vineBranchesAndEucharisticAbiding ∧
     witnessCBT_Model.bodyComparisonUnitesInChristNotMerelyAroundHim)
    (witnessCBT_Model.christPreeminentHeadOfCreationAndChurch ∧
     witnessCBT_Model.christusTotusHeadAndMembersOneMysticalPerson)
    witnessCBT_Model.prepositionalReciprocityForAndWithHer where
  headshipAndAbidingToFivefoldReciprocity := fun _ _ => by intro h; cases h

/-- Concrete witness for `IP-1505` (`IP1505_PurifiedByBloodSoteriologicalBridge`). -/
theorem witnessIP1505 : IP1505_PurifiedByBloodSoteriologicalBridge
    witnessCBT_Model.israelCovenantPreparesSpiritNewCovenant
    witnessCBT_Model.everlastingCovenantExPersonaCapitisEtCorporis
    witnessCBT_Model.purifiedByHisBlood where
  covenantBloodAndBridalGiftToPurification := fun _ _ => by intro h; cases h

/-- Concrete witness for `IP-1506` (`IP1506_EcclesiaMaterFruitfulnessBridge`). -/
theorem witnessIP1506 : IP1506_EcclesiaMaterFruitfulnessBridge
    witnessCBT_Model.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
    witnessCBT_Model.everlastingCovenantExPersonaCapitisEtCorporis
    witnessCBT_Model.fruitfulMotherOfGodsChildren where
  bridalRebirthToEcclesiaMater := fun _ _ => by intro h; cases h

/-- Concrete witness for `IP-1507` (`IP1507_CyprianLG4TrinitarianUnityBridge`). -/
theorem witnessIP1507 : IP1507_CyprianLG4TrinitarianUnityBridge
    witnessCBT_Model.trinity
    witnessCBT_Model.ecclesial
    (witnessCBT_Model.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
     witnessCBT_Model.christAnointedHeadFlowsSpiritIntoMessianicBody)
    witnessCBT_Model.cyprianLg4TrinitarianUnityGrounding where
  trinitarianLifeToCyprianUnity := fun hFS hSH _ _ _ => ⟨hFS, hSH⟩

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Constructive instantiation of `ChurchBodyAndTempleInBriefPredicates witnessCBT_Model`
via `body_entails_churchBodyAndTemple_inBrief` consuming `witnessCBT_Body` and
`witnessIP1500 .. witnessIP1507`.
-/
theorem witnessCBT_InBrief : ChurchBodyAndTempleInBriefPredicates witnessCBT_Model :=
  body_entails_churchBodyAndTemple_inBrief
    witnessCBT_Model
    witnessCBT_Body
    witnessIP1500
    witnessIP1501
    witnessIP1502
    witnessIP1503
    witnessIP1504
    witnessIP1505
    witnessIP1506
    witnessIP1507

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
Verified application of all adjudicated sacramental, *subsistit in*, bridal,
deontic, and charism guardrails, zero primary `R4_PASTORAL` anchors across `30`
`B26` nodes, zero-bridge `InBrief803` / `InBrief809`, and full `BlindA ↔ Canonical ↔ BlindB`
equivalence (`CCC 802..810`) on `witnessCBT_Model`.
-/
theorem witness_churchBody_guardrails_zeroPastoral_and_roundtrips_hold (g : Bool) :
    ((({ witnessCBT_Model.baptismCfg with
         minister := { witnessCBT_Model.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
      ({ witnessCBT_Model.eucharistCfg with
         minister := { witnessCBT_Model.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
      (evaluateSacrament witnessCBT_Model.baptismCfg).character.indelible = true ∧
      witnessCBT_Model.ecclesial.catholicChurch ≠ witnessCBT_Model.ecclesial.separatedCommunity) ∧
     (witnessCBT_Model.christBridegroomEntity ≠ witnessCBT_Model.churchBrideEntity ∧
      witnessCBT_Model.churchBrideEntity ≠ witnessCBT_Model.faithfulMemberEntity ∧
      witnessCBT_Model.trinity.father ≠ witnessCBT_Model.trinity.son ∧
      witnessCBT_Model.christology.divineNature ≠ witnessCBT_Model.christology.humanNature) ∧
     (witnessCBT_Model.charityNewLawAct.evaluateObjective = .morallyGood ∧
      witnessCBT_Model.royalServiceAct.evaluateObjective = .morallyGood ∧
      witnessCBT_Model.selfIndulgentNeglectAct.evaluateObjective = .morallyEvil ∧
      witnessCBT_Model.nonCharitableCharismAct.evaluateObjective = .morallyEvil ∧
      witnessCBT_Model.nonCharitableCharismAct.evaluateSubjectiveCulpability = .nonImputable ∧
      witnessCBT_Model.unsubmittedCharismAct.evaluateObjective = .morallyEvil ∧
      witnessCBT_Model.extinguishingSpiritAct.evaluateObjective = .morallyEvil)) ∧
    (adjChurchBodyAndTempleNodes.length = 30 ∧
     adjChurchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
     (∀ pa : PastoralAnchor, pa.node ∈ witnessCBT_Model.clusterNodes → False)) ∧
    (InBrief803 witnessCBT_Model ∧ InBrief809 witnessCBT_Model) ∧
    ((FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief802
        (toBlindADoctrine witnessCBT_Model witnessCBT_Body) ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief802
        (toBlindBSystem witnessCBT_Model witnessCBT_Body)) ∧
     (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief808
        (toBlindADoctrine witnessCBT_Model witnessCBT_Body) ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief808
        (toBlindBSystem witnessCBT_Model witnessCBT_Body)) ∧
     (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief810
        (toBlindADoctrine witnessCBT_Model witnessCBT_Body) ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief810
        (toBlindBSystem witnessCBT_Model witnessCBT_Body))) := by
  have hsac := adjudicated_churchBody_sacramental_and_subsistit witnessCBT_Model witnessCBT_Body g
  have hant := adjudicated_churchBody_christus_totus_and_bridal_anti_collapse witnessCBT_Model witnessCBT_Body
  have hdeo := adjudicated_churchBody_deontic_and_charisms witnessCBT_Model witnessCBT_Body rfl rfl
  have hb26 := adjudicated_inBriefBlock_B26_aligned
  have hiff := blinda_inBrief_iff_blindb_via_canonical witnessCBT_Model witnessCBT_Body
  exact
    ⟨⟨⟨hsac.1.1, hsac.1.2.1, hsac.1.2.2.1, hsac.2.2.2.2.1⟩,
      ⟨hant.1.1, hant.1.2.1, hant.2.1.2.1, hant.2.1.2.2.2.1⟩,
      ⟨hdeo.1.1, hdeo.1.2.1, hdeo.2.1.1, hdeo.2.1.2.1, hdeo.2.1.2.2.1,
       hdeo.2.1.2.2.2.1, hdeo.2.1.2.2.2.2⟩⟩,
     ⟨hb26.2.2.2.2.2.2.2.1, hb26.2.2.2.2.2.2.2.2.2.2.2.2.1, hdeo.2.2.2.2.2⟩,
     ⟨body_directly_entails_inBrief803 witnessCBT_Model witnessCBT_Body,
      body_directly_entails_inBrief809 witnessCBT_Model witnessCBT_Body⟩,
     ⟨hiff.1, hiff.2.2.2.2.2.2.1, hiff.2.2.2.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Roundtrip lift verification: projecting `witnessCBT_Model` through `toBlindADoctrine`
and `toBlindBSystem` and lifting back via `blindA_withKernelEnrichment_implies_canonicalBody`
and `blindB_withBodyEnrichment_implies_canonicalBody` produces inhabited
`CanonicalChurchBodyAndTempleBody` instances.
-/
theorem witness_churchBody_roundtrips_lift_to_canonicalBody :
    CanonicalChurchBodyAndTempleBody
      (blindAToCanonical (toBlindADoctrine witnessCBT_Model witnessCBT_Body)
        witnessCBT_Model.creatorProfile
        witnessCBT_Model.creatureProfile
        witnessCBT_Model.humanBodySoulTemplate
        witnessCBT_Model.graceCooperation
        witnessCBT_Model.confirmationAnointingCfg
        witnessCBT_Model.pastoralShepherdMinister
        witnessCBT_Model.sacramentalChurchIntention
        witnessCBT_Model.pureConscienceDevotionAct
        witnessCBT_Model.extinguishingSpiritAct) ∧
    CanonicalChurchBodyAndTempleBody
      (blindBToCanonical (toBlindBSystem witnessCBT_Model witnessCBT_Body)
        witnessCBT_Model.faithfulMemberEntity
        witnessCBT_Model.selfIndulgentNeglectAct
        witnessCBT_Model.unsubmittedCharismAct) := by
  have hba := blindA_withKernelEnrichment_implies_canonicalBody
    (toBlindADoctrine witnessCBT_Model witnessCBT_Body)
    witnessCBT_Model.creatorProfile
    witnessCBT_Model.creatureProfile
    witnessCBT_Model.humanBodySoulTemplate
    witnessCBT_Model.graceCooperation
    witnessCBT_Model.confirmationAnointingCfg
    witnessCBT_Model.pastoralShepherdMinister
    witnessCBT_Model.sacramentalChurchIntention
    witnessCBT_Model.pureConscienceDevotionAct
    witnessCBT_Model.extinguishingSpiritAct
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbb := canonicalBody_implies_blindB witnessCBT_Model witnessCBT_Body
  have hbbLift := blindB_withBodyEnrichment_implies_canonicalBody
    (toBlindBSystem witnessCBT_Model witnessCBT_Body)
    hbb
    witnessCBT_Model.faithfulMemberEntity
    witnessCBT_Model.selfIndulgentNeglectAct
    witnessCBT_Model.unsubmittedCharismAct
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, Or.inr rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hba, hbbLift⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1500 .. WIT-1502`, reserved `WIT-1500..1519`)
-/

/--
Constructive non-triviality witness proving multi-element separation across Trinitarian
hypostases, analogical Bridegroom/Bride/member entities, ecclesial communities,
Christological natures and wills, Covenant/Collective/Munus/Bridal/Charism carriers,
charism claims, character vs. non-character sacraments, and deontic moral acts
(`CCC 781..801`).
@non_trivial_witness id=WIT-1500 ccc_id=796 span=0..1394 register=R1_ONTOLOGY
-/
theorem witnessChurchBody_distinct_carriers_and_sacraments :
    witnessCBT_Model.trinity.father ≠ witnessCBT_Model.trinity.son ∧
    witnessCBT_Model.trinity.son ≠ witnessCBT_Model.trinity.holySpirit ∧
    witnessCBT_Model.christBridegroomEntity ≠ witnessCBT_Model.churchBrideEntity ∧
    witnessCBT_Model.churchBrideEntity ≠ witnessCBT_Model.faithfulMemberEntity ∧
    witnessCBT_Model.ecclesial.catholicChurch ≠ witnessCBT_Model.ecclesial.separatedCommunity ∧
    witnessCBT_Model.christology.divineNature ≠ witnessCBT_Model.christology.humanNature ∧
    witnessCBT_Model.christology.divineWill ≠ witnessCBT_Model.christology.humanWill ∧
    witnessCBT_Model.israelOldCovenant ≠ witnessCBT_Model.christNewCovenant ∧
    witnessCBT_Model.worldlyPoliticalGroup ≠ witnessCBT_Model.ecclesialMessianicPeople ∧
    witnessCBT_Model.priestlyCarrier ≠ witnessCBT_Model.propheticCarrier ∧
    witnessCBT_Model.propheticCarrier ≠ witnessCBT_Model.kinglyCarrier ∧
    witnessCBT_Model.bridegroomSubject ≠ witnessCBT_Model.brideSubject ∧
    witnessCBT_Model.extraordinaryCharism ≠ witnessCBT_Model.humbleCharism ∧
    witnessCBT_Model.baptismCfg.sacrament ≠ witnessCBT_Model.eucharistCfg.sacrament ∧
    (evaluateSacrament witnessCBT_Model.baptismCfg).character.imprintsCharacter ≠
      (evaluateSacrament witnessCBT_Model.eucharistCfg).character.imprintsCharacter ∧
    witnessCBT_Model.royalServiceAct.evaluateObjective ≠
      witnessCBT_Model.selfIndulgentNeglectAct.evaluateObjective := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|DivineHypostasis| ≥ 2`,
`|Entity| ≥ 2`, `|Community| ≥ 2`, `|CovenantCarrier| ≥ 2`, `|CollectiveCarrier| ≥ 2`,
`|MunusCarrier| ≥ 2`, `|CharismClaim| ≥ 2`, distinct `MoralAct` species, and
`adjChurchBodyAndTempleNodes.length ≥ 2`) proving `CanonicalChurchBodyAndTempleBody`
and `ChurchBodyAndTempleInBriefPredicates` hold simultaneously (`CCC 781, 810`).
@non_trivial_witness id=WIT-1501 ccc_id=781 span=0..739 register=R1_ONTOLOGY
-/
theorem witnessChurchBody_joint_satisfiability_nontrivial :
    ∃ (h1 h2 : witnessCBT_Model.trinity.DivineHypostasis)
      (e1 e2 : witnessCBT_Model.analogical.Entity)
      (c1 c2 : witnessCBT_Model.ecclesial.Community)
      (cv1 cv2 : witnessCBT_Model.CovenantCarrier)
      (cl1 cl2 : witnessCBT_Model.CollectiveCarrier)
      (mu1 mu2 : witnessCBT_Model.MunusCarrier)
      (ch1 ch2 : witnessCBT_Model.CharismClaim)
      (a1 a2 : MoralAct),
      h1 ≠ h2 ∧ e1 ≠ e2 ∧ c1 ≠ c2 ∧ cv1 ≠ cv2 ∧ cl1 ≠ cl2 ∧ mu1 ≠ mu2 ∧
      ch1 ≠ ch2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjChurchBodyAndTempleNodes.length ≥ 2 ∧
      CanonicalChurchBodyAndTempleBody witnessCBT_Model ∧
      ChurchBodyAndTempleInBriefPredicates witnessCBT_Model := by
  refine ⟨.father, .son, .christBridegroom, .churchBride,
    .catholicChurch, .separatedCommunity,
    .israelOld, .christNew,
    .worldlyPolitical, .ecclesialMessianic,
    .priest, .king,
    .orderedHealingClaim, .autonomousSelfSeekingClaim,
    witnessCharityNewLawAct, witnessUnsubmittedCharismAct,
    canonicalHypostasis_distinct.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_,
    witnessCBT_Body, witnessCBT_InBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessCharityNewLawAct.evaluateObjective =
        witnessUnsubmittedCharismAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B26_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Deontic charism-discernment and taxonomy non-collapse witness separating all four
enumerated taxonomies (`PeopleOfGodMark`, `MessianicOffice`, `BodyOfChristAspect`,
`SpiritOperationKind`), discernment outcomes (`CharismDiscernmentOutcome`),
non-charitable vs. unsubmitted vs. Spirit-extinguishing evil acts, subjective
invincible-ignorance non-imputability vs. full culpability, and `B26` node count
(`adjChurchBodyAndTempleNodes.length ≥ 2`) (`CCC 782..801`).
@non_trivial_witness id=WIT-1502 ccc_id=800 span=0..433 register=R3_DEONTIC
-/
theorem witnessChurchBody_taxonomies_and_charisms_distinct :
    PeopleOfGodMark.godsOwnAcquiredPeople ≠ PeopleOfGodMark.kingdomOfGodDestinyToPerfection ∧
    MessianicOffice.priestlyOffice ≠ MessianicOffice.royalOffice ∧
    BodyOfChristAspect.unityAndDiversityOfMembers ≠ BodyOfChristAspect.churchBrideOfChrist ∧
    SpiritOperationKind.godsWordBuildingUp ≠ SpiritOperationKind.specialGracesCharisms ∧
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠
      CharismDiscernmentOutcome.extinguishingSpiritRejection ∧
    witnessCBT_Model.charitableSubmittedCharismAct ≠ witnessCBT_Model.nonCharitableCharismAct ∧
    witnessCBT_Model.nonCharitableCharismAct ≠ witnessCBT_Model.unsubmittedCharismAct ∧
    witnessCBT_Model.unsubmittedCharismAct ≠ witnessCBT_Model.extinguishingSpiritAct ∧
    witnessCBT_Model.nonCharitableCharismAct.evaluateSubjectiveCulpability ≠
      witnessCBT_Model.unsubmittedCharismAct.evaluateSubjectiveCulpability ∧
    adjChurchBodyAndTempleNodes.length ≥ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessCharitableSubmittedCharismAct.evaluateObjective =
        witnessNonCharitableCharismAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · intro h
    have hlbl : witnessNonCharitableCharismAct.object.objectLabel =
        witnessUnsubmittedCharismAct.object.objectLabel :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h
    have hlbl : witnessUnsubmittedCharismAct.object.objectLabel =
        witnessExtinguishingSpiritAct.object.objectLabel :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h; cases h
  · rw [adjudicated_inBriefBlock_B26_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/-!
### 5. Unbridged & Atomic-Split *In Brief* Countermodels (`IP-1500 .. IP-1507` Withheld)
Prove `CanonicalChurchBodyAndTempleBody`, zero-bridge `InBrief803, 809`, and all seven
direct Body cores (`802_core, 804_core, 805_core, 806_core, 807_core, 808_core, 810_core`)
hold while bridged *In Brief* summaries fail when `IP-1500 .. IP-1507` are withheld,
plus atomic `808` splitting (`IP-1505` vs `IP-1506`) and bridge uninhabitability.
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
-/

/-- Atomic split countermodel withholding solely `IP-1505` (`purifiedByHisBlood := False`) on `CCC 808`. -/
def countermodelCBT_Unbridged808BloodOnly : CanonicalChurchBodyAndTempleModel :=
  { witnessCBT_Model with
    purifiedByHisBlood := False }

/-- Atomic split countermodel withholding solely `IP-1506` (`fruitfulMotherOfGodsChildren := False`) on `CCC 808`. -/
def countermodelCBT_Unbridged808MotherOnly : CanonicalChurchBodyAndTempleModel :=
  { witnessCBT_Model with
    fruitfulMotherOfGodsChildren := False }

/--
Proves `IP-1505` and `IP-1506` cannot bypass each other on `InBrief808` (or `BlindA`/`BlindB`):
both `countermodelCBT_Unbridged808BloodOnly` and `countermodelCBT_Unbridged808MotherOnly`
satisfy `CanonicalChurchBodyAndTempleBody` and `InBrief802..807, 809, 810`, while
falsifying `InBrief808` and `ChurchBodyAndTempleInBriefPredicates`.
-/
theorem countermodel_churchBody_808_atomic_bridge_split :
    CanonicalChurchBodyAndTempleBody countermodelCBT_Unbridged808BloodOnly ∧
    CanonicalChurchBodyAndTempleBody countermodelCBT_Unbridged808MotherOnly ∧
    InBrief803 countermodelCBT_Unbridged808BloodOnly ∧
    InBrief809 countermodelCBT_Unbridged808BloodOnly ∧
    countermodelCBT_Unbridged808BloodOnly.fruitfulMotherOfGodsChildren ∧
    countermodelCBT_Unbridged808MotherOnly.purifiedByHisBlood ∧
    ¬ InBrief808 countermodelCBT_Unbridged808BloodOnly ∧
    ¬ InBrief808 countermodelCBT_Unbridged808MotherOnly ∧
    ¬ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief808
        (toBlindADoctrine countermodelCBT_Unbridged808BloodOnly { witnessCBT_Body with }) ∧
    ¬ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief808
        (toBlindBSystem countermodelCBT_Unbridged808MotherOnly { witnessCBT_Body with }) ∧
    ¬ ChurchBodyAndTempleInBriefPredicates countermodelCBT_Unbridged808BloodOnly ∧
    ¬ ChurchBodyAndTempleInBriefPredicates countermodelCBT_Unbridged808MotherOnly := by
  have hbBld : CanonicalChurchBodyAndTempleBody countermodelCBT_Unbridged808BloodOnly :=
    { witnessCBT_Body with }
  have hbMat : CanonicalChurchBodyAndTempleBody countermodelCBT_Unbridged808MotherOnly :=
    { witnessCBT_Body with }
  refine ⟨hbBld, hbMat,
    body_directly_entails_inBrief803 countermodelCBT_Unbridged808BloodOnly hbBld,
    body_directly_entails_inBrief809 countermodelCBT_Unbridged808BloodOnly hbBld,
    (by intro h; cases h), (by intro h; cases h),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.2.2.1
  · intro h; exact h.2.2.2.2
  · intro h; exact h.bridePurifiedByBloodAndFruitfulMother.2.2.2.1
  · intro h; exact h.2.2.2
  · intro h; exact h.ib808.2.2.2.1
  · intro h; exact h.ib808.2.2.2.2

/-- Master unbridged countermodel setting all `8` bridge targets (`IP-1500 .. IP-1507`) to `False`. -/
def countermodelCBT_UnbridgedAll : CanonicalChurchBodyAndTempleModel :=
  { witnessCBT_Model with
    titus2_14RedemptionFromAllIniquity := False
    lg13AndAg1UniversalFamilyCall := False
    eucharisticPreeminenceAboveAllSacraments := False
    solidarityWithPersecutedMembers := False
    prepositionalReciprocityForAndWithHer := False
    purifiedByHisBlood := False
    fruitfulMotherOfGodsChildren := False
    cyprianLg4TrinitarianUnityGrounding := False }

/-- `countermodelCBT_UnbridgedAll` still satisfies every Body law in `CanonicalChurchBodyAndTempleBody`. -/
theorem countermodelCBT_UnbridgedAll_satisfies_body :
    CanonicalChurchBodyAndTempleBody countermodelCBT_UnbridgedAll :=
  { witnessCBT_Body with }

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCBT_UnbridgedAll` satisfies
`CanonicalChurchBodyAndTempleBody`, direct zero-bridge `InBrief803, 809`, and all
seven direct Body cores (`802_core, 804_core, 805_core, 806_core, 807_core, 808_core,
810_core`), while falsifying bridged `InBrief802, 804, 805, 806, 807, 808, 810` and
`ChurchBodyAndTempleInBriefPredicates`.
-/
theorem countermodel_churchBody_unbridged_inBrief_separation :
    CanonicalChurchBodyAndTempleBody countermodelCBT_UnbridgedAll ∧
    (InBrief803 countermodelCBT_UnbridgedAll ∧
     InBrief809 countermodelCBT_UnbridgedAll) ∧
    ((countermodelCBT_UnbridgedAll.savedAsOrderedPeopleNotIsolatedIndividuals ∧
      countermodelCBT_UnbridgedAll.markHolds .godsOwnAcquiredPeople ∧
      countermodelCBT_UnbridgedAll.everlastingCovenantExPersonaCapitisEtCorporis ∧
      countermodelCBT_UnbridgedAll.christExercisesKingshipByCrossResurrectionService) ∧
     (countermodelCBT_UnbridgedAll.baptismCfg.sacrament = .baptism ∧
      countermodelCBT_UnbridgedAll.baptismCfg.isValid = true ∧
      countermodelCBT_UnbridgedAll.markHolds .entryByFaithAndBaptismRebirth ∧
      countermodelCBT_UnbridgedAll.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
      countermodelCBT_UnbridgedAll.baptismalFaithEntryConfersUniquePriestlyVocation ∧
      countermodelCBT_UnbridgedAll.universalAcceptableFearAndRightAction) ∧
     (countermodelCBT_UnbridgedAll.ascensionPromiseAndSpiritIntensifyCommunion ∧
      countermodelCBT_UnbridgedAll.mysticallyConstitutesNationsAsHisBody ∧
      countermodelCBT_UnbridgedAll.eucharistCfg.sacrament = .eucharist ∧
      countermodelCBT_UnbridgedAll.eucharistCfg.isValid = true ∧
      countermodelCBT_UnbridgedAll.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
      countermodelCBT_UnbridgedAll.christExercisesKingshipByCrossResurrectionService) ∧
     (countermodelCBT_UnbridgedAll.bodyAspectActive .unityAndDiversityOfMembers ∧
      countermodelCBT_UnbridgedAll.bodyUnityPreservesDiversityAndMinistries ∧
      countermodelCBT_UnbridgedAll.mysticalUnityStimulatesMutualCharity ∧
      countermodelCBT_UnbridgedAll.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
      countermodelCBT_UnbridgedAll.royalServiceAct.evaluateObjective = .morallyGood ∧
      countermodelCBT_UnbridgedAll.christianReigningMeansServingPoorAndSuffering) ∧
     (countermodelCBT_UnbridgedAll.bodyAspectActive .christHeadOfBody ∧
      countermodelCBT_UnbridgedAll.christPreeminentHeadOfCreationAndChurch ∧
      countermodelCBT_UnbridgedAll.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
      countermodelCBT_UnbridgedAll.vineBranchesAndEucharisticAbiding ∧
      countermodelCBT_UnbridgedAll.christProvidesGrowthGiftsWithinBody ∧
      countermodelCBT_UnbridgedAll.christusTotusHeadAndMembersOneMysticalPerson) ∧
     (countermodelCBT_UnbridgedAll.bodyAspectActive .churchBrideOfChrist ∧
      countermodelCBT_UnbridgedAll.everlastingCovenantExPersonaCapitisEtCorporis ∧
      countermodelCBT_UnbridgedAll.christBridegroomEntity ≠ countermodelCBT_UnbridgedAll.churchBrideEntity) ∧
     (countermodelCBT_UnbridgedAll.trinity.father ≠ countermodelCBT_UnbridgedAll.trinity.son ∧
      countermodelCBT_UnbridgedAll.trinity.son ≠ countermodelCBT_UnbridgedAll.trinity.holySpirit ∧
      countermodelCBT_UnbridgedAll.ecclesial.marks.isOne = true ∧
      countermodelCBT_UnbridgedAll.onePeopleFromJewAndGentileInSpiritNotFlesh)) ∧
    (¬ InBrief802 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief804 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief805 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief806 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief807 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief808 countermodelCBT_UnbridgedAll ∧
     ¬ InBrief810 countermodelCBT_UnbridgedAll ∧
     ¬ ChurchBodyAndTempleInBriefPredicates countermodelCBT_UnbridgedAll) := by
  have hb := countermodelCBT_UnbridgedAll_satisfies_body
  refine ⟨hb,
    ⟨body_directly_entails_inBrief803 countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief809 countermodelCBT_UnbridgedAll hb⟩,
    ⟨body_directly_entails_inBrief802_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief804_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief805_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief806_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief807_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief808_core countermodelCBT_UnbridgedAll hb,
     body_directly_entails_inBrief810_core countermodelCBT_UnbridgedAll hb⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; exact h.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2
  · intro h; exact h.2.2.2.1
  · intro h; exact h.2.2.2.2
  · intro h; exact h.ib802.2.2.2.2

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Proves all `8` implicit bridge structures (`IP-1500 .. IP-1507`) are strictly uninhabitable
on `countermodelCBT_UnbridgedAll`.
-/
theorem countermodel_churchBody_bridges_uninhabitable :
    ¬ IP1500_Titus2_14RedemptionPurificationBridge
        countermodelCBT_UnbridgedAll.israelCovenantPreparesSpiritNewCovenant
        (countermodelCBT_UnbridgedAll.markHolds .godsOwnAcquiredPeople)
        countermodelCBT_UnbridgedAll.christExercisesKingshipByCrossResurrectionService
        countermodelCBT_UnbridgedAll.everlastingCovenantExPersonaCapitisEtCorporis
        countermodelCBT_UnbridgedAll.titus2_14RedemptionFromAllIniquity ∧
    ¬ IP1501_LG13AG1UniversalFamilyCallBridge
        countermodelCBT_UnbridgedAll.baptismCfg
        (countermodelCBT_UnbridgedAll.universalAcceptableFearAndRightAction ∧
         countermodelCBT_UnbridgedAll.missionAsSaltLightAndSureSeedForHumanity)
        countermodelCBT_UnbridgedAll.lg13AndAg1UniversalFamilyCall ∧
    ¬ IP1502_EucharisticPreeminenceAboveAllBridge
        countermodelCBT_UnbridgedAll.eucharistCfg
        countermodelCBT_UnbridgedAll.mysticallyConstitutesNationsAsHisBody
        countermodelCBT_UnbridgedAll.baptismUnitesDeathResurrectionEucharistBuildsCommunion
        countermodelCBT_UnbridgedAll.eucharisticPreeminenceAboveAllSacraments ∧
    ¬ IP1503_SolidarityWithPersecutedMembersBridge
        countermodelCBT_UnbridgedAll.royalServiceAct
        countermodelCBT_UnbridgedAll.fraternalSolidarityAct
        (countermodelCBT_UnbridgedAll.mysticalUnityStimulatesMutualCharity ∧
         countermodelCBT_UnbridgedAll.christianReigningMeansServingPoorAndSuffering)
        countermodelCBT_UnbridgedAll.solidarityWithPersecutedMembers ∧
    ¬ IP1504_PrepositionalReciprocityBridge
        (countermodelCBT_UnbridgedAll.vineBranchesAndEucharisticAbiding ∧
         countermodelCBT_UnbridgedAll.bodyComparisonUnitesInChristNotMerelyAroundHim)
        (countermodelCBT_UnbridgedAll.christPreeminentHeadOfCreationAndChurch ∧
         countermodelCBT_UnbridgedAll.christusTotusHeadAndMembersOneMysticalPerson)
        countermodelCBT_UnbridgedAll.prepositionalReciprocityForAndWithHer ∧
    ¬ IP1505_PurifiedByBloodSoteriologicalBridge
        countermodelCBT_UnbridgedAll.israelCovenantPreparesSpiritNewCovenant
        countermodelCBT_UnbridgedAll.everlastingCovenantExPersonaCapitisEtCorporis
        countermodelCBT_UnbridgedAll.purifiedByHisBlood ∧
    ¬ IP1506_EcclesiaMaterFruitfulnessBridge
        countermodelCBT_UnbridgedAll.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
        countermodelCBT_UnbridgedAll.everlastingCovenantExPersonaCapitisEtCorporis
        countermodelCBT_UnbridgedAll.fruitfulMotherOfGodsChildren ∧
    ¬ IP1507_CyprianLG4TrinitarianUnityBridge
        countermodelCBT_UnbridgedAll.trinity
        countermodelCBT_UnbridgedAll.ecclesial
        (countermodelCBT_UnbridgedAll.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
         countermodelCBT_UnbridgedAll.christAnointedHeadFlowsSpiritIntoMessianicBody)
        countermodelCBT_UnbridgedAll.cyprianLg4TrinitarianUnityGrounding := by
  have hb := countermodelCBT_UnbridgedAll_satisfies_body
  have hp := hb.peopleOfGodDoctrine
  have hbo := hb.bodyOfChristDoctrine
  have hc02 := body_directly_entails_inBrief802_core countermodelCBT_UnbridgedAll hb
  have hc04 := body_directly_entails_inBrief804_core countermodelCBT_UnbridgedAll hb
  have hc05 := body_directly_entails_inBrief805_core countermodelCBT_UnbridgedAll hb
  have hc06 := body_directly_entails_inBrief806_core countermodelCBT_UnbridgedAll hb
  have hc07 := body_directly_entails_inBrief807_core countermodelCBT_UnbridgedAll hb
  have hc08 := body_directly_entails_inBrief808_core countermodelCBT_UnbridgedAll hb
  have hc10 := body_directly_entails_inBrief810_core countermodelCBT_UnbridgedAll hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.covenantRansomAndBridalGiftToTitus2_14 hp.2.2.1 hc02.2.1 hc02.2.2.2 hc02.2.2.1
  · intro hip1
    exact hip1.baptismalUniversalSeedToOneFamilyCall
      hc04.1 hc04.2.1 ⟨hc04.2.2.2.2.2, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro hip2
    exact hip2.sacramentalBodyToEucharistPreeminence
      hc05.2.2.1 hc05.2.2.2.1 hc05.2.1 hc05.2.2.2.2.1
  · intro hip3
    exact hip3.sufferingPoorSolidarityToPersecuted
      hc06.2.2.2.2.1 hc06.2.2.2.1 ⟨hc06.2.2.1, hc06.2.2.2.2.2⟩
  · intro hip4
    exact hip4.headshipAndAbidingToFivefoldReciprocity
      ⟨hc07.2.2.2.1, hc07.2.2.1⟩ ⟨hc07.2.1, hc07.2.2.2.2.2⟩
  · intro hip5
    exact hip5.covenantBloodAndBridalGiftToPurification hp.2.2.1 hc08.2.1
  · intro hip6
    exact hip6.bridalRebirthToEcclesiaMater hp.2.2.2.2.2.2.2.2.2.1 hc08.2.1
  · intro hip7
    exact hip7.trinitarianLifeToCyprianUnity
      hc10.1 hc10.2.1 hc10.2.2.1 hbo.2.2.2.2.2.2.2.2.2.1
      ⟨hc10.2.2.2, hp.2.2.2.2.2.2.2.2.2.2.1⟩

end FormalCCC.Models.Pillar1.ChurchBodyAndTemple
