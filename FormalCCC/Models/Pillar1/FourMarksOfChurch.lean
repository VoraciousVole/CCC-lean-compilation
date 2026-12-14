import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.FourMarksOfChurch
import FormalCCC.BlindB.Pillar1.FourMarksOfChurch
import FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch
import FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1520 .. IP-1523`),
and Unbridged *In Brief* Countermodels for `P1_26_FourMarksOfChurch`
(`CCC 811..870`, Tier 1, `inBriefBlock_27` / `B27`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch`:
   - `CanonicalFourMarksOfChurchModel` (`witnessFM_Model`)
   - `CanonicalFourMarksOfChurchBody` (`witnessFM_Body`)
   - `FourMarksOfChurchInBriefPredicates` (`witnessFM_InBrief`, derived via
     `body_entails_fourMarks_inBrief` consuming `witnessIP1520 .. witnessIP1523`)
2. Instantiates ALL four uncovered implicit bridges `IP-1520 .. IP-1523` from
   `FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch`.
3. Verifies adjudicated guardrails, all `9` `R4_PASTORAL` anchors (`822..864`),
   all `60` `B27` nodes, and bidirectional `BlindA ↔ Canonical ↔ BlindB` roundtrip
   equivalence (`toBlindADoctrine`, `toBlindBSystem`,
   `blindA_withKernelEnrichment_implies_canonicalBody`,
   `blindB_withBodyEnrichment_implies_canonicalBody`,
   `blinda_inBrief_iff_blindb_via_canonical`).
4. Exports positive non-triviality witness theorems (`WIT-1520 .. WIT-1522`, within
   reserved `WIT-1520..1539`) proving multi-element separation across Trinitarian
   hypostases, analogical Creator/pilgrim entities, ecclesial communities, typed
   `Mark`/`Tier`/`See`/`Apostolic`/`SalvationCase` carriers, sacramental character
   asymmetry, `R3_DEONTIC` moral species and culpability separation, all `9`
   `R4_PASTORAL` anchors (`adjFourMarksPastoralAnchors.length ≥ 2`), and
   `adjFourMarksNodes.length ≥ 2`.
5. Constructs explicit Track A/B boundary and master unbridged countermodels
   (`countermodelFM_TrackBBoundary867Author`, `countermodelFM_Unbridged867Paradox`,
   `countermodelFM_UnbridgedAll`) proving `CanonicalFourMarksOfChurchBody`, pure
   zero-bridge `InBrief868, 870`, and direct Body cores (`866_core, 867_core, 869_core`)
   hold while bridged *In Brief* summaries fail when `IP-1520 .. IP-1523` are
   withheld, and proving every bridge structure is strictly uninhabitable on
   `countermodelFM_UnbridgedAll`.
-/

namespace FormalCCC.Models.Pillar1.FourMarksOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch
open FormalCCC.BlindA.Pillar1.FourMarksOfChurch
  (EcclesialNote UnityRuptureKind EcumenicalRequirement CatholicitySense
   ConcentricBelongingCircle EensInterpretation ApostolicDimension ApostolicOfficeAspect)
open FormalCCC.BlindB.Pillar1.FourMarksOfChurch
  (EcclesialUnityBondKind UnityRuptureSpecies EcclesialSanctityMode
   CatholicityAspect EcclesialRelationTier SalvationNecessityCase
   ApostolicOfficeDimension)
open FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 811..865`)
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
-/

/-- External Trinitarian operations unifying ecclesial origin and missionary sending (`CCC 813, 850`). -/
inductive WitnessFM_Operation where
  | ecclesialUnityBonding
  | universalMissionSending
  | pastoralSanctification
  deriving DecidableEq, Repr, BEq

/-- Four-element ecclesial community carrier separating Catholic fullness from outside bodies (`CCC 816, 819, 838`). -/
inductive WitnessFM_Community where
  | catholicChurch
  | easternOrthodoxChurch
  | separatedCommunity
  | nonChristianAssembly
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical carrier separating uncreated Holiness from pilgrim and separated subjects (`CCC 823`). -/
inductive WitnessFM_Entity where
  | divineHolinessSource
  | pilgrimMemberSubject
  | separatedSubject
  deriving DecidableEq, Repr, BEq

/-- Four-element carrier for the four creedal notes (`CCC 811`). -/
inductive WitnessFM_MarkCarrier where
  | one
  | holy
  | catholic
  | apostolic
  deriving DecidableEq, Repr, BEq

/-- Five-element carrier for concentric ecclesial relation tiers (`CCC 836..843`). -/
inductive WitnessFM_TierCarrier where
  | catholicFull
  | baptizedImperfect
  | jewishCovenant
  | islamicAbrahamic
  | otherReligions
  deriving DecidableEq, Repr, BEq

/-- Two-element particular-Church carrier separating the Roman See from diocesan sees (`CCC 833..834`). -/
inductive WitnessFM_SeeCarrier where
  | romanSee
  | dioceseSee
  deriving DecidableEq, Repr, BEq

/-- Three-element carrier separating unique eyewitness stone, episcopal succession, and lay apostolate (`CCC 857..863`). -/
inductive WitnessFM_ApostolicCarrier where
  | eyewitnessStone
  | bishopSuccessor
  | laityApostle
  deriving DecidableEq, Repr, BEq

/-- Two-element carrier separating culpable refusal from inculpable sincere seeking (`CCC 846..847`). -/
inductive WitnessFM_SalvationCaseCarrier where
  | knowingRefusal
  | inculpableSeeking
  deriving DecidableEq, Repr, BEq

private def fmOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem fmOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ fmOriginOpposed h h := by
  cases h <;>
    simp [fmOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem fmOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : fmOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [fmOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Eternal Creator domain profile (`CCC 823, 850`). -/
def witnessFM_Creator : CreatorDomain where
  label := "MostHolyTriuneAuthor"
  isInfinite := true
  isSimple := true
  isEternal := true

/-- Finite created human nature profile (`CCC 823, 827, 847`). -/
def witnessFM_Creature : CreatureDomain where
  label := "PilgrimChurchMember"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := true

/-- Sinless human nature profile of the incarnate Word (`CCC 827`). -/
def witnessFM_SinlessHuman : CreatureDomain where
  label := "SinlessChristHumanity"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := false

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 813, 850`). -/
def witnessFM_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessFM_Operation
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
  opposedByOrigin := fmOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hopp => absurd hopp (by subst heq; exact fmOriginOpposed_refl_false h1)⟩
    · exact ⟨Or.inr (fmOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Analogical predication system keeping divine Holiness separate from pilgrim members (`CCC 823`). -/
def witnessFM_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessFM_Entity
  isCreator := fun e => e = .divineHolinessSource
  isCreature := fun e => e = .pilgrimMemberSubject ∨ e = .separatedSubject
  analogicallyGood := fun e =>
    e = .divineHolinessSource ∨ e = .pilgrimMemberSubject ∨ e = .separatedSubject
  finiteSpatiotemporal := fun e => e = .pilgrimMemberSubject ∨ e = .separatedSubject
  creatorCreatureDisjoint := fun e h => by
    rcases h with ⟨hc, hcr⟩
    cases e <;> simp at hc hcr
  creatorNotFinite := fun e hc hfin => by
    cases e <;> simp at hc hfin
  creatureFiniteWhenGood := fun _ hcr _ => hcr
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

/-- Canonical Chalcedonian and Dyothelite union grounding sinless Head vs. penitent Church (`CCC 827, 830`). -/
def witnessFM_Christology : HypostaticUnion where
  trinity := witnessFM_Trinity
  divineSpec :=
    { creator := witnessFM_Creator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessFM_SinlessHuman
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

/-- Canonical `EcclesialCommunion` modeling four marks and *subsistit in* (`CCC 811..870`). -/
def witnessFM_Ecclesial : EcclesialCommunion where
  Community := WitnessFM_Community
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
  hasRealSanctifyingElements := fun c =>
    c = .catholicChurch ∨ c = .easternOrthodoxChurch ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicChurch
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ hc => Or.inl hc
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr (Or.inr rfl)
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

/-- Canonical eschatological framework grounding Kingdom realization (`CCC 865`). -/
def witnessFM_Eschatology : EschatologicalJudgment where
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

def witnessFM_InvincibleConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := true
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

def witnessFM_Grace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

def witnessFM_SupernaturalLife : SupernaturalLife where
  grace := witnessFM_Grace
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

def witnessFM_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

def witnessFM_Cooperation : GraceFreeWillCooperation where
  grace := witnessFM_Grace
  freedom := witnessFM_Freedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

def witnessFM_ChurchIntention : MinisterialIntention where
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

private def mkFM_SacramentCfg (k : SacramentKind) (role : MinisterialRole)
    (signLabel endLabel : String) (tri : Bool) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := tri }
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

def witnessFM_UnityBaptismCfg : SacramentalConfig :=
  mkFM_SacramentCfg .baptism .priest "water" "unityIncorporation" true

def witnessFM_UnityEucharistCfg : SacramentalConfig :=
  mkFM_SacramentCfg .eucharist .priest "breadAndWine" "eucharisticUnity" false

def witnessFM_UnityOrdersCfg : SacramentalConfig :=
  mkFM_SacramentCfg .holyOrders .bishop "layingOnOfHands" "apostolicOrders" false

def witnessFM_SeparatedBaptismCfg : SacramentalConfig :=
  mkFM_SacramentCfg .baptism .deacon "water" "separatedBaptism" true

def witnessFM_SaintsHopeEucharistCfg : SacramentalConfig :=
  mkFM_SacramentCfg .eucharist .priest "breadAndWine" "saintsCommunion" false

def witnessFM_ApostolateEucharistCfg : SacramentalConfig :=
  mkFM_SacramentCfg .eucharist .priest "breadAndWine" "apostolicEucharist" false

def witnessFM_LocalEucharistCfg : SacramentalConfig :=
  mkFM_SacramentCfg .eucharist .bishop "breadAndWine" "localAssembly" false

def witnessFM_ParticularOrdersCfg : SacramentalConfig :=
  mkFM_SacramentCfg .holyOrders .bishop "layingOnOfHands" "diocesanEpiscopacy" false

def witnessFM_ApostolicOrdersCfg : SacramentalConfig :=
  mkFM_SacramentCfg .holyOrders .bishop "layingOnOfHands" "apostolicSuccession" false

def witnessFM_FullCommunionBaptismCfg : SacramentalConfig :=
  mkFM_SacramentCfg .baptism .priest "water" "fullIncorporation" true

def witnessFM_NonCatholicBaptismCfg : SacramentalConfig :=
  mkFM_SacramentCfg .baptism .deacon "water" "nonCatholicBaptism" true

def witnessFM_GreatCommissionBaptismCfg : SacramentalConfig :=
  mkFM_SacramentCfg .baptism .priest "water" "greatCommission" true

def witnessFM_ImplicitDesireGrace : ExtraordinaryGraceWitness where
  mode := .implicitDesire
  isSacrament := false
  confersFruitsOfBaptism := true
  imprintsCharacter := false
  divineFreedomNotBound := true

private def mkFM_GoodAct (objLabel endLabel ctxLabel : String)
    (c : ConscienceJudgment) (dirEcclesial : Bool) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := c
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
          directedToEcclesialAct := dirEcclesial } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkFM_GoodAlignedAct (objLabel endLabel ctxLabel : String) : MoralAct :=
  mkFM_GoodAct objLabel endLabel ctxLabel
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
    true

private def mkFM_EvilAct (objLabel endLabel ctxLabel : String)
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
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

def witnessSinfulDivisionAct : MoralAct :=
  mkFM_EvilAct "culpableEcclesialRupture" "breakCommunion" "historicalRift" false true

def witnessBornIntoSeparationAct : MoralAct :=
  mkFM_EvilAct "materialSeparationFromBirth" "inheritFamilyTradition" "postReformationBirth" true false

def witnessEcumenicalRenewalAct : MoralAct :=
  mkFM_GoodAlignedAct "ecumenicalConversionAndPrayer" "seekVisibleUnity" "spiritualEcumenism"

def witnessUniversalHolinessAct : MoralAct :=
  mkFM_GoodAlignedAct "charityPerfectionInVocation" "growInHoliness" "universalCall"

def witnessPenanceRenewalAct : MoralAct :=
  mkFM_GoodAlignedAct "ecclesialPenanceAndRenewal" "purifyPilgrimMembers" "ongoingConversion"

def witnessInBodyWithoutCharityAct : MoralAct :=
  mkFM_EvilAct "visibleIncorporationWithoutCharity" "withholdPerseveringLove" "nominalBelonging" false true

def witnessIdolatryErrorAct : MoralAct :=
  mkFM_EvilAct "creatureIdolatryError" "substituteCreatureForGod" "fallenReasoning" false true

def witnessKnowingRefusalAct : MoralAct :=
  mkFM_EvilAct "knowingRefusalToEnterChurch" "rejectKnownSalvation" "obstinateRefusal" false true

def witnessInculpableIgnoranceSeekerAct : MoralAct :=
  mkFM_GoodAct "sincereConscienceUnderGrace" "seekUnknownGod" "inculpableIgnorance"
    witnessFM_InvincibleConscience false

def witnessEvangelizeObligationAct : MoralAct :=
  mkFM_GoodAlignedAct "proclaimGospelToAllNations" "fulfillGreatCommission" "missionaryDuty"

def witnessMissionaryCharityUrgeAct : MoralAct :=
  mkFM_GoodAlignedAct "loveImpelsTruthWitness" "shareTrinitarianCommunion" "salvificWill"

def witnessPilgrimCrossPenanceAct : MoralAct :=
  mkFM_GoodAlignedAct "pilgrimCrossAndPenance" "overcomeHumanWeakness" "kenoticWay"

def witnessRespectfulDialogueAct : MoralAct :=
  mkFM_GoodAlignedAct "respectfulGospelDialogue" "discernPraeparatioAndPurifyError" "interreligiousWitness"

def witnessLayApostolateAct : MoralAct :=
  mkFM_GoodAlignedAct "baptizedBodyApostolate" "leavenWorldWithChrist" "universalSending"

/-!
### 2. Constructive Instantiation of `CanonicalFourMarksOfChurchModel` & `CanonicalFourMarksOfChurchBody`
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalFourMarksOfChurchModel` uniting all Kernel
foundations, all `9` verified `R4_PASTORAL` anchors (`822..864`), `60` `B27` nodes,
`5` multi-element typed carriers (`|D| > 1`), `12` `R2_SACRAMENTAL` configs, `14`
`R3_DEONTIC` `MoralAct` profiles, and the `4` *In Brief* bridge targets (`IP-1520 .. IP-1523`).
-/
def witnessFM_Model : CanonicalFourMarksOfChurchModel where
  clusterNodes := adjFourMarksNodes
  r4Anchors := adjFourMarksPastoralAnchors
  pa822 := adjPa822
  pa826 := adjPa826
  pa828 := adjPa828
  pa852 := adjPa852
  pa853 := adjPa853
  pa854 := adjPa854
  pa855 := adjPa855
  pa856 := adjPa856
  pa864 := adjPa864
  typo822 := adjTypo822
  typo826 := adjTypo826
  typo864 := adjTypo864
  trinity := witnessFM_Trinity
  analogical := witnessFM_Analogical
  creatorProfile := witnessFM_Creator
  creatureProfile := witnessFM_Creature
  divineHolinessSource := .divineHolinessSource
  pilgrimMemberSubject := .pilgrimMemberSubject
  christology := witnessFM_Christology
  ecclesial := witnessFM_Ecclesial
  eschatology := witnessFM_Eschatology
  humanConscience := witnessFM_InvincibleConscience
  invincibleIgnoranceGrace := witnessFM_Grace
  baptizedGraceLife := witnessFM_SupernaturalLife
  ecumenicalHopeLife := witnessFM_SupernaturalLife
  charityHeartLife := witnessFM_SupernaturalLife
  missionFreedom := witnessFM_Freedom
  apostolicCooperation := witnessFM_Cooperation
  MarkCarrier := WitnessFM_MarkCarrier
  oneCarrier := .one
  holyCarrier := .holy
  catholicCarrier := .catholic
  apostolicCarrier := .apostolic
  marksDistinct := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  CommunionTierCarrier := WitnessFM_TierCarrier
  catholicFullTier := .catholicFull
  baptizedImperfectTier := .baptizedImperfect
  jewishCovenantTier := .jewishCovenant
  islamicAbrahamicTier := .islamicAbrahamic
  otherReligionsTier := .otherReligions
  tiersPairwiseDistinct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  tierKindOf := fun
    | .catholicFull => .catholicFullIncorporation
    | .baptizedImperfect => .baptizedImperfectCommunion
    | .jewishCovenant => .jewishIrrevocableCovenant
    | .islamicAbrahamic => .islamicAbrahamicAdoration
    | .otherReligions => .otherReligionsSeekingUnknownGod
  ParticularChurchCarrier := WitnessFM_SeeCarrier
  romanSee := .romanSee
  dioceseSee := .dioceseSee
  seesDistinct := by intro h; cases h
  ApostolicAspectCarrier := WitnessFM_ApostolicCarrier
  uniqueEyewitnessFoundation := .eyewitnessStone
  transmissibleBishopOffice := .bishopSuccessor
  universalLaityApostolate := .laityApostle
  apostolicAspectsDistinct := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  apostolicKindOf := fun
    | .eyewitnessStone => .nonTransmissibleWitnessFoundation
    | .bishopSuccessor => .transmissiblePastoralSuccession
    | .laityApostle => .universalBaptismalApostolate
  SalvationCaseCarrier := WitnessFM_SalvationCaseCarrier
  knowingRefusalCase := .knowingRefusal
  inculpableSeekingCase := .inculpableSeeking
  salvationCasesDistinct := by intro h; cases h
  salvationCaseKindOf := fun
    | .knowingRefusal => .explicitRefusalWhileKnowing
    | .inculpableSeeking => .inculpableIgnoranceSincereSeeking
  noteActive := fun n => n = n
  unityBondActive := fun b => b = b
  ruptureDistinguished := fun r => r = r
  ecumenicalDuty := fun q => q = q
  sanctityModeActive := fun m => m = m
  catholicitySenseHolds := fun s => s = s
  circleRelated := fun c => c = c
  eensReadingHeld := fun r => r = .positiveChristBodyMediation
  apostolicDimensionActive := fun d => d = d
  apostolicAspectActive := fun a => a = a
  unityBaptismCfg := witnessFM_UnityBaptismCfg
  unityEucharistCfg := witnessFM_UnityEucharistCfg
  unityOrdersCfg := witnessFM_UnityOrdersCfg
  separatedBaptismCfg := witnessFM_SeparatedBaptismCfg
  saintsHopeEucharistCfg := witnessFM_SaintsHopeEucharistCfg
  apostolateEucharistCfg := witnessFM_ApostolateEucharistCfg
  localEucharistCfg := witnessFM_LocalEucharistCfg
  particularBishopOrdersCfg := witnessFM_ParticularOrdersCfg
  apostolicOrdersCfg := witnessFM_ApostolicOrdersCfg
  fullCommunionBaptismCfg := witnessFM_FullCommunionBaptismCfg
  nonCatholicBaptismCfg := witnessFM_NonCatholicBaptismCfg
  greatCommissionBaptismCfg := witnessFM_GreatCommissionBaptismCfg
  sacramentalChurchIntention := witnessFM_ChurchIntention
  implicitDesireGrace := witnessFM_ImplicitDesireGrace
  sinfulDivisionAct := witnessSinfulDivisionAct
  bornIntoSeparationAct := witnessBornIntoSeparationAct
  ecumenicalRenewalAct := witnessEcumenicalRenewalAct
  universalHolinessAct := witnessUniversalHolinessAct
  penanceRenewalAct := witnessPenanceRenewalAct
  inBodyWithoutCharityAct := witnessInBodyWithoutCharityAct
  idolatryErrorAct := witnessIdolatryErrorAct
  knowingRefusalAct := witnessKnowingRefusalAct
  inculpableIgnoranceSeekerAct := witnessInculpableIgnoranceSeekerAct
  evangelizeObligationAct := witnessEvangelizeObligationAct
  missionaryCharityUrgeAct := witnessMissionaryCharityUrgeAct
  pilgrimCrossPenanceAct := witnessPilgrimCrossPenanceAct
  respectfulDialogueAct := witnessRespectfulDialogueAct
  layApostolateAct := witnessLayApostolateAct
  fourMarksInseparableAndChristGivenThroughSpirit := WitnessFM_MarkCarrier.one ≠ .apostolic
  marksNotSelfDerivedCalledToRealize := WitnessFM_MarkCarrier.holy ≠ .catholic
  faithDiscernsOriginReasonSeesCredibilitySign := WitnessFM_MarkCarrier.catholic ≠ .apostolic
  kingdomAlreadyPresentAndGrowingTowardParousia := witnessFM_Eschatology.isCanonical = true
  ultimateIdentityOfFourMarksInEschatologicalKingdom := witnessFM_Eschatology.newHeavensAndNewEarth = true
  unityRootedInTrinityCrossAndSpiritSoul := CanonicalDivineHypostasis.father ≠ .son
  unityEssentialToChurch := EcclesialUnityBondKind.charitySupremeBond ≠ .apostolicSuccessionOrders
  richDiversityCompatibleWithUnity := WitnessFM_SeeCarrier.romanSee ≠ .dioceseSee
  sinConstantlyThreatensUnity := UnityRuptureKind.schism ≠ .heresy
  soleChurchEntrustedToPeterSubsistsInCatholicChurch := WitnessFM_Community.catholicChurch ≠ .separatedCommunity
  fullnessOfMeansObtainedSolelyThroughCatholicChurch := WitnessFM_TierCarrier.catholicFull ≠ .otherReligions
  historicalRiftsInvolvedMutualBlameAndSin := witnessSinfulDivisionAct.evaluateObjective = .morallyEvil
  descendantsNotChargedWithSeparationSin := witnessBornIntoSeparationAct.evaluateSubjectiveCulpability = .nonImputable
  justifiedByFaithAndBaptismRecognizedAsBrothers := witnessFM_SeparatedBaptismCfg.isValid = true
  genuineSanctifyingElementsOutsideVisibleConfines := WitnessFM_Community.separatedCommunity ≠ .catholicChurch
  outsideElementsDerivePowerFromCatholicFullness := witnessFM_Ecclesial.elementsDerivePowerFromFullness = true
  indefectibleUnitySubsistsYetCallsForIncrease := JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia
  christHighPriestlyPrayerUrgesUnityRecovery := CanonicalDivineHypostasis.son ≠ .father
  spiritualEcumenismConversionAndCommonPrayerSoul := witnessEcumenicalRenewalAct.evaluateObjective = .morallyGood
  unfailingHolinessFromChristBridegroomAndSpirit := WitnessFM_Entity.divineHolinessSource ≠ .pilgrimMemberSubject
  sanctifiedAndSanctifyingFullnessOfMeans := witnessFM_SupernaturalLife.isActive = true
  realYetImperfectEarthlySanctityUniversalCall := witnessUniversalHolinessAct.evaluateObjective = .morallyGood
  christSinlessWhileChurchClaspsSinnersInPenance := EcclesialSanctityMode.unfailingChristologicalSource ≠ .pilgrimImperfectPenitent
  wheatAndTaresMixedInMembersUntilEndOfTime := witnessFM_Eschatology.particularPrecedesGeneral = true
  evenMinistersAcknowledgeSinfulness := witnessPenanceRenewalAct.evaluateObjective = .morallyGood
  inBlessedVirginAlreadyAllHolyPerfection := EcclesialSanctityMode.immaculateMarianPerfection ≠ .pilgrimImperfectPenitent
  fullnessOfFaithSacramentsAndApostolicMinistryPresent := CatholicitySense.internalFullnessOfMeans ≠ .universalHumanMission
  sentToAllHumanityAcrossAllPlacesAndAges := CatholicitySense.universalHumanMission ≠ .internalFullnessOfMeans
  presentInLegitimateLocalEucharisticAssemblies := witnessFM_LocalEucharistCfg.isValid = true
  particularChurchInApostolicBishopCommunion := WitnessFM_SeeCarrier.dioceseSee ≠ .romanSee
  communionWithRomePresidingInCharityNecessary := WitnessFM_SeeCarrier.romanSee ≠ .dioceseSee
  notFederationOfLocalsRichRiteDiversity := witnessFM_Ecclesial.universalNotMereFederationOfLocals = true
  fullIncorporationBondsAndCharityPerseverance := witnessFM_FullCommunionBaptismCfg.isValid = true
  inBodyNotInHeartFailsSalvation := witnessInBodyWithoutCharityAct.evaluateObjective = .morallyEvil
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity := WitnessFM_Community.easternOrthodoxChurch ≠ .catholicChurch
  jewishPeopleIrrevocableCovenantAndGifts := WitnessFM_TierCarrier.jewishCovenant ≠ .otherReligions
  jewishResponseToOldCovenantDistinctFromOtherReligions := WitnessFM_TierCarrier.jewishCovenant ≠ .islamicAbrahamic
  christiansAwaitReturnedLordVsHiddenMessiahWait := WitnessFM_TierCarrier.jewishCovenant ≠ .catholicFull
  muslimsAcknowledgeCreatorHoldAbrahamicFaith := WitnessFM_TierCarrier.islamicAbrahamic ≠ .otherReligions
  commonHumanOriginAndDestinyAcrossAllNations := WitnessFM_TierCarrier.otherReligions ≠ .catholicFull
  truthAndGoodnessAsPraeparatioEvangelica := ConcentricBelongingCircle.otherTraditions ≠ .catholicFull
  humanReligiousErrorsDisfigureImagoAndRiskDespair := witnessIdolatryErrorAct.evaluateObjective = .morallyEvil
  noahArkPrefiguresChurchReconciledWorld := TypologicalFigureKind.floodArk ≠ .creationWaters
  salvationThroughChristHeadAndChurchBodyViaBaptism := EensInterpretation.positiveChristBodyMediation ≠ .rigoristExclusiveDamnation
  knowingRefusalPrecludesSalvation := witnessKnowingRefusalAct.evaluateObjective = .morallyEvil
  inculpableIgnoranceSeekerMayAchieveSalvation := witnessInculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood
  hiddenDivineWaysPreserveEvangelizationDutyAndRight := witnessEvangelizeObligationAct.evaluateObjective = .morallyGood
  greatCommissionUniversalSacramentAndTriuneBaptism := witnessFM_GreatCommissionBaptismCfg.form.trinitarianInvocation = true
  missionOriginatesInEternalTrinitarianLove := CanonicalDivineHypostasis.father ≠ .son
  missionAimShareCommunionOfFatherSonSpirit := CanonicalDivineHypostasis.son ≠ .holySpirit
  universalSalvificWillUrgesTruthProclamation := witnessMissionaryCharityUrgeAct.evaluateObjective = .morallyGood
  threefoldApostolicFoundationDepositAndSuccession := WitnessFM_ApostolicCarrier.eyewitnessStone ≠ .bishopSuccessor
  twelveApostlesContinueMissionFromFather := ApostolicDimension.eyewitnessFoundation ≠ .episcopalSuccessionGovernance
  mandateAndPowerDerivedSolelyFromChrist := ApostolicDimension.faithDepositPreservation ≠ .eyewitnessFoundation
  uniqueEyewitnessFoundationCannotBeTransmitted := ApostolicOfficeAspect.intransmissibleWitness ≠ .permanentPastoralOffice
  ongoingPastoralMissionAppointedWithProvenSuccessors := ApostolicOfficeAspect.permanentPastoralOffice ≠ .intransmissibleWitness
  permanentPetrineAndEpiscopalDivineInstitution := WitnessFM_SeeCarrier.romanSee ≠ .dioceseSee
  hearingOrDespisingBishopsReachesChristAndFather := WitnessFM_ApostolicCarrier.bishopSuccessor ≠ .laityApostle
  wholeChurchApostolicViaOriginCommunionAndUniversalSending := WitnessFM_ApostolicCarrier.laityApostle ≠ .eyewitnessStone
  everyChristianVocationEntailsBodyApostolate := witnessLayApostolateAct.evaluateObjective = .morallyGood
  unityInvolvesClergyAndLaityAlike := adjPa822.node.cccId = 822
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower := witnessFM_SupernaturalLife.hope = true
  charityHeartAndMotiveForceOfAllVocations := adjPa826.node.cccId = 826
  canonizedSaintsSourceOfRenewalAndApostolicMeasure := adjPa828.node.cccId = 828
  spiritPrincipalAgentLeadsKenoticMartyrWay := adjPa852.node.cccId = 852
  missionRequiresPatienceInculturationAndDegrees := adjPa854.node.cccId = 854
  christianDivisionsHinderFullCatholicExpression := adjPa855.node.cccId = 855
  eph4OneHopeOvercomesAllDivisions :=
    CanonicalDivineHypostasis.son ≠ .holySpirit ∧
    witnessFM_UnityBaptismCfg.isValid = true
  mostHolyGodIsHerAuthor := WitnessFM_Entity.divineHolinessSource ≠ .pilgrimMemberSubject
  sinlessOneMadeUpOfSinnersParadox := EcclesialSanctityMode.unfailingChristologicalSource ≠ .pilgrimImperfectPenitent
  upheldInfalliblyInTruth := witnessFM_Ecclesial.foundation.preservesApostolicDepositOfFaith = true

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Constructive proof that `CanonicalFourMarksOfChurchBody witnessFM_Model` is inhabited
with zero gaps and zero custom axioms.
-/
theorem witnessFM_Body : CanonicalFourMarksOfChurchBody witnessFM_Model where
  nodesAndAnchorsMatch :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kernelCoherence :=
    ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
  notesAndEschatologyLaws :=
    ⟨(by intro h; cases h), rfl, (fun _ => rfl), (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl⟩
  unityAndEcumenismLaws :=
    ⟨canonicalHypostasis_distinct.1, (fun o => by cases o; rfl), rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, canonicalHypostasis_distinct.2.2,
     rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (fun _ => rfl),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, (fun _ => rfl), rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl,
     (by intro h; cases h), canonicalHypostasis_distinct.1.symm, (fun _ => rfl), rfl, rfl, rfl, rfl⟩
  holinessLaws :=
    ⟨(by intro h; cases h), rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h)⟩
  catholicityAndMissionLaws :=
    ⟨rfl, rfl, (by intro h; cases h), rfl,
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, (fun _ => rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h), rfl, rfl,
     rfl, (fun r hbad heq => by
       cases r <;>
         simp [witnessFM_Model, FormalCCC.BlindA.Pillar1.FourMarksOfChurch.isOrthodoxEensReading] at hbad heq),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  apostolicityAndPastoralLaws :=
    ⟨(by intro h; cases h), rfl, rfl, (fun _ => rfl), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (fun _ => rfl),
     rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1520 .. IP-1523` & `FourMarksOfChurchInBriefPredicates` (`CCC 866..870`)
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1520` (`IP1520_Eph4OneHopeOvercomesDivisionsBridge`). -/
theorem witnessIP1520 : IP1520_Eph4OneHopeOvercomesDivisionsBridge
    witnessFM_Model.trinity
    witnessFM_Model.ecclesial
    witnessFM_Model.unityBaptismCfg
    (witnessFM_Model.indefectibleUnitySubsistsYetCallsForIncrease ∧
     witnessFM_Model.ecumenicalHopeInChristPrayerFatherLoveSpiritPower)
    witnessFM_Model.eph4OneHopeOvercomesAllDivisions where
  ecclesialUnityHopeToOvercomingAllDivisions := fun hSH _ _ _ hVal _ => ⟨hSH, hVal⟩

/-- Concrete witness for `IP-1521` (`IP1521_MostHolyGodAuthorBridge`). -/
theorem witnessIP1521 : IP1521_MostHolyGodAuthorBridge
    witnessFM_Model.ecclesial
    (witnessFM_Model.unfailingHolinessFromChristBridegroomAndSpirit ∧
     witnessFM_Model.sanctifiedAndSanctifyingFullnessOfMeans)
    witnessFM_Model.mostHolyGodIsHerAuthor where
  triuneSanctificationToMostHolyAuthor := fun _ hUnf => hUnf.1

/-- Concrete witness for `IP-1522` (`IP1522_SinlessFromSinnersParadoxBridge`). -/
theorem witnessIP1522 : IP1522_SinlessFromSinnersParadoxBridge
    witnessFM_Model.ecclesial
    witnessFM_Model.christSinlessWhileChurchClaspsSinnersInPenance
    witnessFM_Model.sinlessOneMadeUpOfSinnersParadox where
  penitentHolyChurchToAmbrosianParadox := fun _ _ hPen => hPen

/-- Concrete witness for `IP-1523` (`IP1523_InfalliblyUpheldInTruthBridge`). -/
theorem witnessIP1523 : IP1523_InfalliblyUpheldInTruthBridge
    witnessFM_Model.ecclesial
    (witnessFM_Model.communionWithRomePresidingInCharityNecessary ∧
     witnessFM_Model.permanentPetrineAndEpiscopalDivineInstitution)
    witnessFM_Model.upheldInfalliblyInTruth where
  apostolicDepositToInfallibleTruth := fun _ _ _ _ hDep _ => hDep

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Constructive instantiation of `FourMarksOfChurchInBriefPredicates witnessFM_Model`
via `body_entails_fourMarks_inBrief` consuming `witnessFM_Body` and
`witnessIP1520 .. witnessIP1523`.
-/
theorem witnessFM_InBrief : FourMarksOfChurchInBriefPredicates witnessFM_Model :=
  body_entails_fourMarks_inBrief
    witnessFM_Model
    witnessFM_Body
    witnessIP1520
    witnessIP1521
    witnessIP1522
    witnessIP1523

/--
@provenance ccc_id=811 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Verified application of all adjudicated Trinitarian, analogical, *subsistit in*,
sacramental, *extra ecclesiam*, deontic, and eschatological guardrails, all `9`
`R4_PASTORAL` anchors (`822..864`), zero-bridge `InBrief868, 870`, and full
`BlindA ↔ Canonical ↔ BlindB` equivalence (`CCC 866..870`) on `witnessFM_Model`.
-/
theorem witness_fourMarks_guardrails_pastoral_and_roundtrips_hold (g : Bool) :
    ((witnessFM_Model.trinity.father ≠ witnessFM_Model.trinity.son ∧
      witnessFM_Model.divineHolinessSource ≠ witnessFM_Model.pilgrimMemberSubject ∧
      witnessFM_Model.ecclesial.catholicChurch ≠ witnessFM_Model.ecclesial.separatedCommunity) ∧
     ((evaluateSacrament witnessFM_Model.unityBaptismCfg).character.indelible = true ∧
      (evaluateSacrament witnessFM_Model.unityOrdersCfg).character.indelible = true ∧
      (evaluateSacrament witnessFM_Model.unityEucharistCfg).character.imprintsCharacter = false ∧
      ({ witnessFM_Model.unityBaptismCfg with
         minister := { witnessFM_Model.unityBaptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
      witnessFM_Model.implicitDesireGrace.isSacrament = false ∧
      witnessFM_Model.implicitDesireGrace.confersFruitsOfBaptism = true) ∧
     (¬ witnessFM_Model.eensReadingHeld .rigoristExclusiveDamnation ∧
      ¬ witnessFM_Model.eensReadingHeld .relativistIndifferentism ∧
      witnessFM_Model.knowingRefusalAct.evaluateObjective = .morallyEvil ∧
      witnessFM_Model.knowingRefusalAct.evaluateSubjectiveCulpability = .fullCulpability ∧
      witnessFM_Model.bornIntoSeparationAct.evaluateObjective = .morallyEvil ∧
      witnessFM_Model.bornIntoSeparationAct.evaluateSubjectiveCulpability = .nonImputable ∧
      witnessFM_Model.inculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood)) ∧
    (adjFourMarksPastoralAnchors.length = 9 ∧
     adjFourMarksPastoralAnchors.map (·.node.cccId) =
       [822, 826, 828, 852, 853, 854, 855, 856, 864] ∧
     adjFourMarksNodes.length = 60 ∧
     (∀ lpa : LiturgicalPrayerAnchor, lpa.anchor.node ∈ witnessFM_Model.clusterNodes → False)) ∧
    (InBrief868 witnessFM_Model ∧ InBrief870 witnessFM_Model) ∧
    ((FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief866
        (toBlindADoctrine witnessFM_Model witnessFM_Body) ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief866
        (toBlindBSystem witnessFM_Model witnessFM_Body)) ∧
     (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867
        (toBlindADoctrine witnessFM_Model witnessFM_Body) ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief867
        (toBlindBSystem witnessFM_Model witnessFM_Body)) ∧
     (FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief869
        (toBlindADoctrine witnessFM_Model witnessFM_Body) ↔
      FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief869
        (toBlindBSystem witnessFM_Model witnessFM_Body))) := by
  have htri := adjudicated_fourMarks_trinitarian_analogical_and_subsistit witnessFM_Model witnessFM_Body
  have hsac := adjudicated_fourMarks_sacramental_and_relation_tiers witnessFM_Model witnessFM_Body g
  have hdeo := adjudicated_fourMarks_deontic_eens_and_eschatology witnessFM_Model witnessFM_Body
  have hpast := adjudicated_fourMarks_pastoral_anchors_verified
  have hb27 := adjudicated_inBriefBlock_B27_aligned
  have hiff := blinda_inBrief_iff_blindb_via_canonical witnessFM_Model witnessFM_Body witnessIP1521
  exact
    ⟨⟨⟨htri.1.2.1, htri.2.1.1, htri.2.2.2.2.2.1⟩,
      ⟨hsac.1.1, hsac.1.2.1, hsac.1.2.2.1, hsac.1.2.2.2.1, hsac.2.1, hsac.2.2.1⟩,
      ⟨hdeo.1.1, hdeo.1.2.1, hdeo.1.2.2.1, hdeo.1.2.2.2,
       hdeo.2.1.1, hdeo.2.1.2.1, hdeo.2.2.1.2.1⟩⟩,
     ⟨hpast.1, hpast.2.1, hb27.2.2.2.2.2.2.2.1, hpast.2.2.2.2.2.2.2.1⟩,
     ⟨body_directly_entails_inBrief868 witnessFM_Model witnessFM_Body,
      body_directly_entails_inBrief870 witnessFM_Model witnessFM_Body⟩,
     ⟨hiff.1, hiff.2.1, hiff.2.2.2.1⟩⟩

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Roundtrip lift verification: projecting `witnessFM_Model` through `toBlindADoctrine`
and `toBlindBSystem` and lifting back via `blindA_withKernelEnrichment_implies_canonicalBody`
and `blindB_withBodyEnrichment_implies_canonicalBody` produces inhabited
`CanonicalFourMarksOfChurchBody` instances.
-/
theorem witness_fourMarks_roundtrips_lift_to_canonicalBody :
    CanonicalFourMarksOfChurchBody
      (blindAToCanonical (toBlindADoctrine witnessFM_Model witnessFM_Body)
        witnessFM_Model.analogical
        witnessFM_Model.creatorProfile
        witnessFM_Model.creatureProfile
        witnessFM_Model.divineHolinessSource
        witnessFM_Model.pilgrimMemberSubject
        witnessFM_Model.humanConscience
        witnessFM_Model.invincibleIgnoranceGrace
        witnessFM_Model.apostolicCooperation
        witnessFM_Model.sacramentalChurchIntention) ∧
    CanonicalFourMarksOfChurchBody
      (blindBToCanonical (toBlindBSystem witnessFM_Model witnessFM_Body)
        witnessFM_Model.saintsHopeEucharistCfg
        witnessFM_Model.apostolateEucharistCfg
        witnessFM_Model.inBodyWithoutCharityAct
        witnessFM_Model.idolatryErrorAct
        witnessFM_Model.pilgrimCrossPenanceAct
        witnessFM_Model.respectfulDialogueAct
        witnessFM_Model.layApostolateAct) := by
  have hba := blindA_withKernelEnrichment_implies_canonicalBody
    (toBlindADoctrine witnessFM_Model witnessFM_Body)
    witnessFM_Model.analogical
    witnessFM_Model.creatorProfile
    witnessFM_Model.creatureProfile
    witnessFM_Model.divineHolinessSource
    witnessFM_Model.pilgrimMemberSubject
    witnessFM_Model.humanConscience
    witnessFM_Model.invincibleIgnoranceGrace
    witnessFM_Model.apostolicCooperation
    witnessFM_Model.sacramentalChurchIntention
    ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbb := canonicalBody_implies_blindB witnessFM_Model witnessFM_Body
  have hbbLift := blindB_withBodyEnrichment_implies_canonicalBody
    (toBlindBSystem witnessFM_Model witnessFM_Body)
    hbb
    witnessFM_Model.saintsHopeEucharistCfg
    witnessFM_Model.apostolateEucharistCfg
    witnessFM_Model.inBodyWithoutCharityAct
    witnessFM_Model.idolatryErrorAct
    witnessFM_Model.pilgrimCrossPenanceAct
    witnessFM_Model.respectfulDialogueAct
    witnessFM_Model.layApostolateAct
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hba, hbbLift⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1520 .. WIT-1522`, reserved `WIT-1520..1539`)
-/

/--
Constructive non-triviality witness proving multi-element separation across Trinitarian
hypostases, analogical divine/pilgrim entities, ecclesial communities, typed
`Mark`/`Tier`/`See`/`Apostolic`/`SalvationCase` carriers, character vs. non-character
sacraments, and culpability separation (`CCC 813..862`).
@non_trivial_witness id=WIT-1520 ccc_id=816 span=0..903 register=R1_ONTOLOGY
-/
theorem witnessFourMarks_distinct_carriers_and_sacraments :
    witnessFM_Model.trinity.father ≠ witnessFM_Model.trinity.son ∧
    witnessFM_Model.trinity.son ≠ witnessFM_Model.trinity.holySpirit ∧
    witnessFM_Model.divineHolinessSource ≠ witnessFM_Model.pilgrimMemberSubject ∧
    witnessFM_Model.ecclesial.catholicChurch ≠ witnessFM_Model.ecclesial.separatedCommunity ∧
    witnessFM_Model.oneCarrier ≠ witnessFM_Model.holyCarrier ∧
    witnessFM_Model.catholicFullTier ≠ witnessFM_Model.baptizedImperfectTier ∧
    witnessFM_Model.jewishCovenantTier ≠ witnessFM_Model.islamicAbrahamicTier ∧
    witnessFM_Model.romanSee ≠ witnessFM_Model.dioceseSee ∧
    witnessFM_Model.uniqueEyewitnessFoundation ≠ witnessFM_Model.transmissibleBishopOffice ∧
    witnessFM_Model.knowingRefusalCase ≠ witnessFM_Model.inculpableSeekingCase ∧
    (evaluateSacrament witnessFM_Model.unityBaptismCfg).character.imprintsCharacter ≠
      (evaluateSacrament witnessFM_Model.unityEucharistCfg).character.imprintsCharacter ∧
    (evaluateSacrament witnessFM_Model.unityOrdersCfg).character.imprintsCharacter ≠
      (evaluateSacrament witnessFM_Model.unityEucharistCfg).character.imprintsCharacter ∧
    witnessFM_Model.bornIntoSeparationAct.evaluateSubjectiveCulpability ≠
      witnessFM_Model.knowingRefusalAct.evaluateSubjectiveCulpability ∧
    witnessFM_Model.inculpableIgnoranceSeekerAct.evaluateObjective ≠
      witnessFM_Model.knowingRefusalAct.evaluateObjective := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/--
Joint satisfiability and domain cardinality witness (`|DivineHypostasis| ≥ 2`,
`|Entity| ≥ 2`, `|Community| ≥ 2`, `|CommunionTierCarrier| ≥ 2`,
`|ApostolicAspectCarrier| ≥ 2`, `|SalvationCaseCarrier| ≥ 2`, distinct `MoralAct`
species, `adjFourMarksNodes.length ≥ 2`, `adjFourMarksPastoralAnchors.length ≥ 2`)
proving `CanonicalFourMarksOfChurchBody` and `FourMarksOfChurchInBriefPredicates`
hold simultaneously (`CCC 811, 870`).
@non_trivial_witness id=WIT-1521 ccc_id=811 span=0..434 register=R1_ONTOLOGY
-/
theorem witnessFourMarks_joint_satisfiability_nontrivial :
    ∃ (h1 h2 : witnessFM_Model.trinity.DivineHypostasis)
      (e1 e2 : witnessFM_Model.analogical.Entity)
      (c1 c2 : witnessFM_Model.ecclesial.Community)
      (t1 t2 : witnessFM_Model.CommunionTierCarrier)
      (ap1 ap2 : witnessFM_Model.ApostolicAspectCarrier)
      (sc1 sc2 : witnessFM_Model.SalvationCaseCarrier)
      (a1 a2 : MoralAct),
      h1 ≠ h2 ∧ e1 ≠ e2 ∧ c1 ≠ c2 ∧ t1 ≠ t2 ∧ ap1 ≠ ap2 ∧ sc1 ≠ sc2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjFourMarksNodes.length ≥ 2 ∧
      adjFourMarksPastoralAnchors.length ≥ 2 ∧
      CanonicalFourMarksOfChurchBody witnessFM_Model ∧
      FourMarksOfChurchInBriefPredicates witnessFM_Model := by
  refine ⟨.father, .holySpirit, .divineHolinessSource, .pilgrimMemberSubject,
    .catholicChurch, .separatedCommunity,
    .catholicFull, .jewishCovenant,
    .eyewitnessStone, .bishopSuccessor,
    .knowingRefusal, .inculpableSeeking,
    witnessInculpableIgnoranceSeekerAct, witnessKnowingRefusalAct,
    canonicalHypostasis_distinct.2.2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
    witnessFM_Body, witnessFM_InBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessInculpableIgnoranceSeekerAct.evaluateObjective =
        witnessKnowingRefusalAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B27_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_fourMarks_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and ecclesiological taxonomy non-collapse witness verifying pairwise
distinct IDs across all `9` `R4_PASTORAL` anchors (`822..864`), strict list length
(`adjFourMarksPastoralAnchors.length ≥ 2`), distinct `EcclesialNote`s,
`UnityRuptureKind`s, `CatholicitySense`s, `ConcentricBelongingCircle`s,
`EensInterpretation`s, and `ApostolicOfficeAspect`s (`CCC 822..864`).
@non_trivial_witness id=WIT-1522 ccc_id=822 span=0..403 register=R4_PASTORAL
-/
theorem witnessFourMarks_pastoral_anchors_and_taxonomies_distinct :
    witnessFM_Model.pa822.node.cccId ≠ witnessFM_Model.pa826.node.cccId ∧
    witnessFM_Model.pa826.node.cccId ≠ witnessFM_Model.pa828.node.cccId ∧
    witnessFM_Model.pa828.node.cccId ≠ witnessFM_Model.pa852.node.cccId ∧
    witnessFM_Model.pa852.node.cccId ≠ witnessFM_Model.pa853.node.cccId ∧
    witnessFM_Model.pa853.node.cccId ≠ witnessFM_Model.pa854.node.cccId ∧
    witnessFM_Model.pa854.node.cccId ≠ witnessFM_Model.pa855.node.cccId ∧
    witnessFM_Model.pa855.node.cccId ≠ witnessFM_Model.pa856.node.cccId ∧
    witnessFM_Model.pa856.node.cccId ≠ witnessFM_Model.pa864.node.cccId ∧
    adjFourMarksPastoralAnchors.length ≥ 2 ∧
    EcclesialNote.one ≠ EcclesialNote.apostolic ∧
    UnityRuptureKind.heresy ≠ UnityRuptureKind.schism ∧
    CatholicitySense.internalFullnessOfMeans ≠ CatholicitySense.universalHumanMission ∧
    ConcentricBelongingCircle.catholicFull ≠ ConcentricBelongingCircle.jewishCovenant ∧
    EensInterpretation.positiveChristBodyMediation ≠ EensInterpretation.rigoristExclusiveDamnation ∧
    ApostolicOfficeAspect.intransmissibleWitness ≠ ApostolicOfficeAspect.permanentPastoralOffice := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adjudicated_fourMarks_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged & Track A/B Boundary *In Brief* Countermodels (`IP-1520 .. IP-1523` Withheld)
Prove `CanonicalFourMarksOfChurchBody`, pure zero-bridge `InBrief868, 870`, and all three
direct Body cores (`866_core, 867_core, 869_core`) hold while bridged *In Brief* summaries
fail when `IP-1520 .. IP-1523` targets are `False`, plus Track A vs. Track B `IP-1521`
boundary separation on `CCC 867` and bridge uninhabitability.
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
-/

/-- Track B boundary countermodel withholding solely `IP-1521` (`mostHolyGodIsHerAuthor := False`) on `CCC 867`. -/
def countermodelFM_TrackBBoundary867Author : CanonicalFourMarksOfChurchModel :=
  { witnessFM_Model with
    mostHolyGodIsHerAuthor := False }

/-- Partial unbridged countermodel withholding solely `IP-1522` (`sinlessOneMadeUpOfSinnersParadox := False`) on `CCC 867`. -/
def countermodelFM_Unbridged867Paradox : CanonicalFourMarksOfChurchModel :=
  { witnessFM_Model with
    sinlessOneMadeUpOfSinnersParadox := False }

/--
Boundary theorem isolating Track B's stricter non-smoothing threshold on `CCC 867` (`IP-1521`)
and separating `IP-1521` from `IP-1522`:
on `countermodelFM_TrackBBoundary867Author`, `CanonicalFourMarksOfChurchBody`, `InBrief866`,
`InBrief868`, `InBrief869`, `InBrief870`, and Track A's `BlindA.InBrief867` all hold, whereas
Canonical `InBrief867`, `BlindB.InBrief867`, and `FourMarksOfChurchInBriefPredicates` strictly fail;
meanwhile `countermodelFM_Unbridged867Paradox` falsifies `InBrief867` even with `mostHolyGodIsHerAuthor`.
-/
theorem countermodel_fourMarks_867_trackB_boundary_and_paradox_split :
    CanonicalFourMarksOfChurchBody countermodelFM_TrackBBoundary867Author ∧
    CanonicalFourMarksOfChurchBody countermodelFM_Unbridged867Paradox ∧
    InBrief866 countermodelFM_TrackBBoundary867Author ∧
    InBrief868 countermodelFM_TrackBBoundary867Author ∧
    InBrief869 countermodelFM_TrackBBoundary867Author ∧
    InBrief870 countermodelFM_TrackBBoundary867Author ∧
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867
      (toBlindADoctrine countermodelFM_TrackBBoundary867Author { witnessFM_Body with }) ∧
    ¬ InBrief867 countermodelFM_TrackBBoundary867Author ∧
    ¬ FormalCCC.BlindB.Pillar1.FourMarksOfChurch.InBrief867
        (toBlindBSystem countermodelFM_TrackBBoundary867Author { witnessFM_Body with }) ∧
    ¬ FourMarksOfChurchInBriefPredicates countermodelFM_TrackBBoundary867Author ∧
    ¬ InBrief867 countermodelFM_Unbridged867Paradox := by
  have hbAuth : CanonicalFourMarksOfChurchBody countermodelFM_TrackBBoundary867Author :=
    { witnessFM_Body with }
  have hbPara : CanonicalFourMarksOfChurchBody countermodelFM_Unbridged867Paradox :=
    { witnessFM_Body with }
  have hA867 : FormalCCC.BlindA.Pillar1.FourMarksOfChurch.InBrief867
      (toBlindADoctrine countermodelFM_TrackBBoundary867Author hbAuth) :=
    (canonical_inBrief867_core_iff_blindA countermodelFM_TrackBBoundary867Author hbAuth).1
      (by
        have hc := body_directly_entails_inBrief867_core countermodelFM_TrackBBoundary867Author hbAuth
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
          hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
          (by intro h; cases h)⟩)
  refine ⟨hbAuth, hbPara,
    body_entails_inBrief866 countermodelFM_TrackBBoundary867Author hbAuth witnessIP1520,
    body_directly_entails_inBrief868 countermodelFM_TrackBBoundary867Author hbAuth,
    body_entails_inBrief869 countermodelFM_TrackBBoundary867Author hbAuth witnessIP1523,
    body_directly_entails_inBrief870 countermodelFM_TrackBBoundary867Author hbAuth,
    hA867, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2.2.2.2.2.2.2.2.1
  · intro h; exact h.2.2.2.2.1
  · intro h; exact h.ib867.2.2.2.2.2.2.2.2.1
  · intro h; exact h.2.2.2.2.2.2.2.2.2

/-- Master unbridged countermodel setting all `4` bridge targets (`IP-1520 .. IP-1523`) to `False`. -/
def countermodelFM_UnbridgedAll : CanonicalFourMarksOfChurchModel :=
  { witnessFM_Model with
    eph4OneHopeOvercomesAllDivisions := False
    mostHolyGodIsHerAuthor := False
    sinlessOneMadeUpOfSinnersParadox := False
    upheldInfalliblyInTruth := False }

/-- `countermodelFM_UnbridgedAll` still satisfies every Body law in `CanonicalFourMarksOfChurchBody`. -/
theorem countermodelFM_UnbridgedAll_satisfies_body :
    CanonicalFourMarksOfChurchBody countermodelFM_UnbridgedAll :=
  { witnessFM_Body with }

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=868 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
@provenance ccc_id=870 span=0..327 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelFM_UnbridgedAll` satisfies
`CanonicalFourMarksOfChurchBody`, direct zero-bridge `InBrief868, 870`, and all
three direct Body cores (`866_core, 867_core, 869_core`), while falsifying bridged
`InBrief866, 867, 869` and `FourMarksOfChurchInBriefPredicates`.
-/
theorem countermodel_fourMarks_unbridged_inBrief_separation :
    CanonicalFourMarksOfChurchBody countermodelFM_UnbridgedAll ∧
    (InBrief868 countermodelFM_UnbridgedAll ∧
     InBrief870 countermodelFM_UnbridgedAll) ∧
    ((countermodelFM_UnbridgedAll.ecclesial.marks.isOne = true ∧
      countermodelFM_UnbridgedAll.trinity.son ≠ countermodelFM_UnbridgedAll.trinity.holySpirit ∧
      countermodelFM_UnbridgedAll.unityBaptismCfg.sacrament = .baptism ∧
      countermodelFM_UnbridgedAll.unityBaptismCfg.isValid = true ∧
      countermodelFM_UnbridgedAll.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
      countermodelFM_UnbridgedAll.unityRootedInTrinityCrossAndSpiritSoul ∧
      countermodelFM_UnbridgedAll.unityBondActive .apostolicFaithProfession ∧
      countermodelFM_UnbridgedAll.justifiedByFaithAndBaptismRecognizedAsBrothers ∧
      countermodelFM_UnbridgedAll.indefectibleUnitySubsistsYetCallsForIncrease) ∧
     (countermodelFM_UnbridgedAll.ecclesial.marks.isHoly = true ∧
      countermodelFM_UnbridgedAll.ecclesial.includesSinnersWhileRemainingHoly = true ∧
      countermodelFM_UnbridgedAll.baptizedGraceLife.isActive = true ∧
      countermodelFM_UnbridgedAll.unfailingHolinessFromChristBridegroomAndSpirit ∧
      countermodelFM_UnbridgedAll.christSinlessWhileChurchClaspsSinnersInPenance ∧
      countermodelFM_UnbridgedAll.canonizedSaintsSourceOfRenewalAndApostolicMeasure ∧
      countermodelFM_UnbridgedAll.inBlessedVirginAlreadyAllHolyPerfection ∧
      countermodelFM_UnbridgedAll.saintsHopeEucharistCfg.sacrament = .eucharist) ∧
     (countermodelFM_UnbridgedAll.ecclesial.marks.isApostolic = true ∧
      countermodelFM_UnbridgedAll.ecclesial.foundation.builtOnTwelveApostles = true ∧
      countermodelFM_UnbridgedAll.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
      countermodelFM_UnbridgedAll.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
      countermodelFM_UnbridgedAll.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
      countermodelFM_UnbridgedAll.threefoldApostolicFoundationDepositAndSuccession ∧
      countermodelFM_UnbridgedAll.communionWithRomePresidingInCharityNecessary ∧
      countermodelFM_UnbridgedAll.permanentPetrineAndEpiscopalDivineInstitution)) ∧
    (¬ InBrief866 countermodelFM_UnbridgedAll ∧
     ¬ InBrief867 countermodelFM_UnbridgedAll ∧
     ¬ InBrief869 countermodelFM_UnbridgedAll ∧
     ¬ FourMarksOfChurchInBriefPredicates countermodelFM_UnbridgedAll) := by
  have hb := countermodelFM_UnbridgedAll_satisfies_body
  refine ⟨hb,
    ⟨body_directly_entails_inBrief868 countermodelFM_UnbridgedAll hb,
     body_directly_entails_inBrief870 countermodelFM_UnbridgedAll hb⟩,
    ⟨body_directly_entails_inBrief866_core countermodelFM_UnbridgedAll hb,
     body_directly_entails_inBrief867_core countermodelFM_UnbridgedAll hb,
     body_directly_entails_inBrief869_core countermodelFM_UnbridgedAll hb⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; exact h.2.2.2.2.2.2.2.2.2
  · intro h; exact h.2.2.2.2.2.2.2.2.1
  · intro h; exact h.2.2.2.2.2.2.2.2
  · intro h; exact h.ib866.2.2.2.2.2.2.2.2.2

/--
@provenance ccc_id=866 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=867 span=0..296 register=R1_ONTOLOGY
@provenance ccc_id=869 span=0..317 register=R1_ONTOLOGY
Proves all `4` implicit bridge structures (`IP-1520 .. IP-1523`) are strictly uninhabitable
on `countermodelFM_UnbridgedAll`.
-/
theorem countermodel_fourMarks_bridges_uninhabitable :
    ¬ IP1520_Eph4OneHopeOvercomesDivisionsBridge
        countermodelFM_UnbridgedAll.trinity
        countermodelFM_UnbridgedAll.ecclesial
        countermodelFM_UnbridgedAll.unityBaptismCfg
        (countermodelFM_UnbridgedAll.indefectibleUnitySubsistsYetCallsForIncrease ∧
         countermodelFM_UnbridgedAll.ecumenicalHopeInChristPrayerFatherLoveSpiritPower)
        countermodelFM_UnbridgedAll.eph4OneHopeOvercomesAllDivisions ∧
    ¬ IP1521_MostHolyGodAuthorBridge
        countermodelFM_UnbridgedAll.ecclesial
        (countermodelFM_UnbridgedAll.unfailingHolinessFromChristBridegroomAndSpirit ∧
         countermodelFM_UnbridgedAll.sanctifiedAndSanctifyingFullnessOfMeans)
        countermodelFM_UnbridgedAll.mostHolyGodIsHerAuthor ∧
    ¬ IP1522_SinlessFromSinnersParadoxBridge
        countermodelFM_UnbridgedAll.ecclesial
        countermodelFM_UnbridgedAll.christSinlessWhileChurchClaspsSinnersInPenance
        countermodelFM_UnbridgedAll.sinlessOneMadeUpOfSinnersParadox ∧
    ¬ IP1523_InfalliblyUpheldInTruthBridge
        countermodelFM_UnbridgedAll.ecclesial
        (countermodelFM_UnbridgedAll.communionWithRomePresidingInCharityNecessary ∧
         countermodelFM_UnbridgedAll.permanentPetrineAndEpiscopalDivineInstitution)
        countermodelFM_UnbridgedAll.upheldInfalliblyInTruth := by
  have hb := countermodelFM_UnbridgedAll_satisfies_body
  have hh := hb.holinessLaws
  have ha := hb.apostolicityAndPastoralLaws
  have hc66 := body_directly_entails_inBrief866_core countermodelFM_UnbridgedAll hb
  have hc67 := body_directly_entails_inBrief867_core countermodelFM_UnbridgedAll hb
  have hc69 := body_directly_entails_inBrief869_core countermodelFM_UnbridgedAll hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.ecclesialUnityHopeToOvercomingAllDivisions
      hc66.2.1 hc66.1 hc66.2.2.2.2.1 hc66.2.2.1 hc66.2.2.2.1
      ⟨hc66.2.2.2.2.2.2.2.2,
       ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro hip1
    exact hip1.triuneSanctificationToMostHolyAuthor hc67.1 ⟨hc67.2.2.2.1, hh.2.2.2.2.1⟩
  · intro hip2
    exact hip2.penitentHolyChurchToAmbrosianParadox hc67.1 hc67.2.1 hc67.2.2.2.2.1
  · intro hip3
    exact hip3.apostolicDepositToInfallibleTruth
      hc69.1 hc69.2.1 hc69.2.2.1 hc69.2.2.2.1 hc69.2.2.2.2.1
      ⟨hc69.2.2.2.2.2.2.1, hc69.2.2.2.2.2.2.2⟩

end FormalCCC.Models.Pillar1.FourMarksOfChurch
