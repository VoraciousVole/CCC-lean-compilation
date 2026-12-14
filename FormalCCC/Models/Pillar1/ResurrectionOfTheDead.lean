import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead
import FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead
import FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead

/-!
Constructive Consistency Model Witnesses, Implicit-Premise Instantiations (`IP-1620 .. IP-1624`),
and Unbridged *In Brief* Countermodels for Cluster `P1_31_ResurrectionOfTheDead`
(`CCC 988..1019`, Tier 2, `inBriefBlock_32` / `B32`).

1. Instantiates all three structures declared in
   `FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead`:
   - `CanonicalResurrectionOfTheDeadModel` (`witnessResurrectionModel`)
   - `CanonicalResurrectionOfTheDeadBody` (`witnessResurrectionBody`)
   - `ResurrectionOfTheDeadInBriefPredicates` (`witnessResurrectionInBrief`, derived via
     `body_entails_resurrection_inBrief` consuming `witnessIP1620 .. witnessIP1624`)
2. Instantiates all five implicit-premise bridges `IP-1620 .. IP-1624` from
   `FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead`.
3. Verifies adjudicated Trinitarian, analogical, hypostatic, ecclesial, sacramental,
   eschatological, and deontic guardrails, all `4` `R4_PASTORAL` anchors (`1007, 1011, 1012, 1014`),
   `32` `B32`-aligned nodes, zero-bridge `InBrief1016`, and bidirectional `BlindA ↔ Canonical`
   equivalence (`toBlindADoctrine`, `blindAToCanonical`,
   `blindA_withAuditCoherence_implies_canonicalBody`, `canonical_inBrief_iff_blindA`).
4. Exports non-triviality witness theorems (`WIT-1620 .. WIT-1622`, within reserved
   `WIT-1620..1639`) proving multi-element separation across Trinitarian hypostases,
   Creator/creature entities, ecclesial communities, judgment kinds, progressive stages,
   post-mortem accounts, death facets, sacramental configurations, moral acts, and
   pastoral anchor counts (`≥ 2`).
5. Constructs explicit unbridged and boundary countermodels (`countermodelRes_Unbridged1015`,
   `countermodelRes_Unbridged1015_HingeOnly`, `countermodelRes_UnbridgedAll`) proving
   `CanonicalResurrectionOfTheDeadBody`, zero-bridge `InBrief1016`, and direct Body cores
   (`1015_core, 1017_core, 1018_core, 1019_core`) hold while bridged summaries
   (`1015, 1017, 1018, 1019`) fail and `IP-1620 .. IP-1624` are uninhabitable when their
   conclusions are withheld.
-/

namespace FormalCCC.Models.Pillar1.ResurrectionOfTheDead

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead
open FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead
  (ChristianDeathPastoralGenre ResurrectionRevelationStage BodyRaisingMode
   PostMortemExpectancyAccount isOrthodoxPostMortemAccount DeathSignificanceFacet)
open FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 988..1014`)
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
-/

/-- External Trinitarian operations across resurrection vivification and glorification (`CCC 988..989`). -/
inductive WitnessRes_Operation where
  | trinitarianVivification
  | spiritIndwellingPledge
  | incorruptibleTransformation
  deriving DecidableEq, Repr, BEq

/-- Two-element analogical entity carrier separating Creator God from finite mortal body (`CCC 992, 1000`). -/
inductive WitnessRes_Entity where
  | creatorGod
  | mortalBody
  deriving DecidableEq, Repr, BEq

/-- Two-element ecclesial carrier separating Catholic fullness from separated communities (`CCC 1003`). -/
inductive WitnessRes_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

private def resOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem resOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ resOriginOpposed h h := by
  cases h <;>
    simp [resOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem resOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : resOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [resOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian carrier for resurrection agency (`CCC 988..989`). -/
def witnessRes_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessRes_Operation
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
  opposedByOrigin := resOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (resOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (resOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Analogical predication carrier separating infinite Creator from finite mortal body (`CCC 1000`). -/
def witnessRes_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessRes_Entity
  isCreator := fun e => e = .creatorGod
  isCreature := fun e => e = .mortalBody
  analogicallyGood := fun e => e = .creatorGod ∨ e = .mortalBody
  finiteSpatiotemporal := fun e => e = .mortalBody
  creatorCreatureDisjoint := fun e h => by cases e <;> cases h.1 <;> cases h.2
  creatorNotFinite := fun e hc hf => by cases e <;> cases hc <;> cases hf
  creatureFiniteWhenGood := fun _ hcr _ => hcr
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> cases c <;> simp at hg hc <;> intro h <;> cases h

/-- Creator domain profile (`CCC 992, 1000`). -/
def witnessRes_CreatorProfile : CreatorDomain where
  label := "LivingGodCreator"
  isInfinite := true
  isSimple := true
  isEternal := true

/-- Hylomorphic composite human nature (`CCC 990, 997, 1008`). -/
def witnessRes_HumanNature : CompositeHumanNature where
  creatureProfile :=
    { label := "MortalBodyAndImmortalSoul"
      isFinite := true
      isComposite := true
      isTemporal := true
      isSexDifferentiated := true
      isFallible := true }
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

/-- Chalcedonian hypostatic union grounding Incarnational redemption of flesh (`IP-1620`). -/
def witnessRes_Union : HypostaticUnion where
  trinity := witnessRes_Trinity
  divineSpec :=
    { creator := witnessRes_CreatorProfile
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { witnessRes_HumanNature with
          creatureProfile :=
            { label := "SinlessLogosHumanity"
              isFinite := true
              isComposite := true
              isTemporal := true
              isSexDifferentiated := true
              isFallible := false } }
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

/-- Canonical ecclesial communion grounding Eucharistic incorporation into Christ's Body (`CCC 1003`). -/
def witnessRes_Ecclesial : EcclesialCommunion where
  Community := WitnessRes_Community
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

/-- Contracted original sin leaving created bodily goodness intact (`CCC 1008`). -/
def witnessRes_OriginalSin : OriginalSinTransmission where
  humanNature := witnessRes_HumanNature
  adamReceivedHolinessForAllNature := true
  transmittedByPropagation := true
  deprivedOfOriginalHolinessAndJustice := true
  sinMode := .contractedOriginalState
  analogicalSenseOfSin := true
  createdNatureRemainsGood := true
  freedomWoundedNotAnnihilated := true

/-- Canonical eschatological framework distinguishing death-judgment from general Parousia rising (`CCC 997..1013`). -/
def witnessRes_Eschatology : EschatologicalJudgment where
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

/-- Active supernatural life rooted in grace and indwelling Trinity (`CCC 989, 1006`). -/
def witnessRes_SupernaturalLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

private def mkResSacramentCfg (k : SacramentKind) (signLabel endLabel : String) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := .priest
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

/-- Valid, licit, and fruitful Baptism configuration (`CCC 1002, 1010`). -/
def witnessRes_BaptismCfg : SacramentalConfig :=
  mkResSacramentCfg .baptism "water" "baptismalRisingInChrist"

/-- Valid, licit, and fruitful Eucharist configuration (`CCC 994, 1000, 1003`). -/
def witnessRes_EucharistCfg : SacramentalConfig :=
  mkResSacramentCfg .eucharist "breadAndWine" "incorruptibleEucharistPledge"

/-- Authentic human freedom cooperating with grace (`CCC 1004, 1009`). -/
def witnessRes_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Well-formed upright conscience (`CCC 1014`). -/
def witnessRes_GoodConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

/-- Disordered negligent conscience (`CCC 998, 1004, 1014`). -/
def witnessRes_EvilConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

private def mkResGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessRes_GoodConscience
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

private def mkResEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessRes_EvilConscience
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

def witnessRes_GoodDeedsLifeAct : MoralAct :=
  mkResGoodAct "persevereInGoodDeeds" "riseToLife" "jn5_29"

def witnessRes_EvilDeedsJudgmentAct : MoralAct :=
  mkResEvilAct "obstinateEvilWorks" "faceCondemnation" "jn5_29"

def witnessRes_RespectOwnBodyAct : MoralAct :=
  mkResGoodAct "honorOwnLivingBody" "glorifyGodInTemple" "ownBody1Cor6"

def witnessRes_RespectNeighborBodyAct : MoralAct :=
  mkResGoodAct "careForSufferingNeighborBody" "serveChristInSick" "neighborCorporalMercy"

def witnessRes_DesecrateBodyAct : MoralAct :=
  mkResEvilAct "desecrateHumanBody" "violateTempleDignity" "bodilyHarm"

def witnessRes_ChristObedientDeathAct : MoralAct :=
  mkResGoodAct "filialObedientDeathSubmission" "transformCurseToBlessing" "paschalObedience"

def witnessRes_VigilantConscienceAct : MoralAct :=
  mkResGoodAct "vigilantConsciencePreparation" "avoidSecondDeath" "litanySupplication"

def witnessRes_UnrepentedMortalSinAct : MoralAct :=
  mkResEvilAct "persistInUnrepentedSin" "refuseGraceConversion" "secondDeathDanger"

/-!
### 2. Constructive Instantiation of `CanonicalResurrectionOfTheDeadModel` & `CanonicalResurrectionOfTheDeadBody`
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalResurrectionOfTheDeadModel` uniting all shared kernel
carriers, `8` deontic `MoralAct` profiles, `4` `R4_PASTORAL` anchors (`1007, 1011, 1012, 1014`),
injective stage/account/facet witnesses, and the `5` unassumed *In Brief* bridge targets (`1015, 1017..1019`).
-/
def witnessResurrectionModel : CanonicalResurrectionOfTheDeadModel where
  trinity := witnessRes_Trinity
  analogy := witnessRes_Analogical
  creatorProfile := witnessRes_CreatorProfile
  godEntity := .creatorGod
  mortalBodyEntity := .mortalBody
  union := witnessRes_Union
  ecclesial := witnessRes_Ecclesial
  humanNature := witnessRes_HumanNature
  originalSin := witnessRes_OriginalSin
  eschatology := witnessRes_Eschatology
  creedalFaithLife := witnessRes_SupernaturalLife
  graceLife := witnessRes_SupernaturalLife
  baptismCfg := witnessRes_BaptismCfg
  eucharistCfg := witnessRes_EucharistCfg
  believerFreedom := witnessRes_Freedom
  christObedientFreedom := witnessRes_Freedom
  goodDeedsLifeAct := witnessRes_GoodDeedsLifeAct
  evilDeedsJudgmentAct := witnessRes_EvilDeedsJudgmentAct
  respectOwnBodyAct := witnessRes_RespectOwnBodyAct
  respectSufferingNeighborBodyAct := witnessRes_RespectNeighborBodyAct
  desecrateBodyAct := witnessRes_DesecrateBodyAct
  christObedientDeathAct := witnessRes_ChristObedientDeathAct
  vigilantConscienceAct := witnessRes_VigilantConscienceAct
  unrepentedMortalSinAct := witnessRes_UnrepentedMortalSinAct
  raisingOp := .trinitarianVivification
  pa1007 := adjPastoralAnchor_1007
  pa1011 := adjPastoralAnchor_1011
  pa1012 := adjPastoralAnchor_1012
  pa1014 := adjPastoralAnchor_1014
  lpa1007 := adjLiturgicalAnchor_1007
  lpa1011 := adjLiturgicalAnchor_1011
  lpa1012 := adjLiturgicalAnchor_1012
  lpa1014 := adjLiturgicalAnchor_1014
  stageAttested := fun
    | .creatorAndCovenantFidelityOT =>
        ResurrectionRevelationStage.creatorAndCovenantFidelityOT ≠ .apostolicEyewitnessKerygma
    | .christLivingGodAndPersonNT =>
        ResurrectionRevelationStage.christLivingGodAndPersonNT ≠ .apostolicEyewitnessKerygma
    | .apostolicEyewitnessKerygma =>
        ResurrectionRevelationStage.apostolicEyewitnessKerygma ≠ .creatorAndCovenantFidelityOT
  stageWitness := fun
    | .creatorAndCovenantFidelityOT => 0
    | .christLivingGodAndPersonNT => 1
    | .apostolicEyewitnessKerygma => 2
  raisingModeHeld := fun
    | .temporalReturnToMortalLife =>
        BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody
    | .glorifiedImperishableSpiritualBody =>
        BodyRaisingMode.glorifiedImperishableSpiritualBody ≠ .temporalReturnToMortalLife
  expectancyHeld := fun a => a = .catholicOnceForAllBodilyResurrection
  accountWitness := fun
    | .catholicOnceForAllBodilyResurrection => 0
    | .disembodiedSpiritualSurvivalOnly => 1
    | .reincarnationCycleAfterDeath => 2
  deathFacetHeld := fun
    | .naturalTemporalTerminus =>
        DeathSignificanceFacet.naturalTemporalTerminus ≠ .christObedientPaschalGain
    | .sinEnteredEnemyCurse =>
        DeathSignificanceFacet.sinEnteredEnemyCurse ≠ .christObedientPaschalGain
    | .christObedientPaschalGain =>
        DeathSignificanceFacet.christObedientPaschalGain ≠ .naturalTemporalTerminus
  deathFacetWitness := fun
    | .naturalTemporalTerminus => 0
    | .sinEnteredEnemyCurse => 1
    | .christObedientPaschalGain => 2
  creedConfessesTriuneActionAndCulminatesInLastDayResurrectionAndLife :=
    witnessRes_Eschatology.generalTiming = .generalFinalAtParousia
  christRisenLivesForever := witnessRes_Trinity.son ≠ witnessRes_Trinity.father
  righteousLiveForeverWithRisenChristAfterDeath := witnessRes_SupernaturalLife.isActive = true
  indwellingSpiritVivifiesMortalBodiesRom8_11 :=
    witnessRes_SupernaturalLife.grace.indwellingTrinity = true
  fleshDenotesWeakMortalHumanNature := witnessRes_HumanNature.bodyIsGood = true
  apostlesCreedLiteralResurrectionOfFlesh := witnessRes_HumanNature.bodyReunitedAtResurrection = true
  resurrectionEssentialFromBeginningsTertullian := witnessRes_HumanNature.isCanonical = true
  firstCorinthians15KerygmaAndFirstfruits := witnessRes_Trinity.son ≠ witnessRes_Trinity.holySpirit
  creatorOfWholeManSoulAndBody := witnessRes_CreatorProfile.isInfinite = true
  covenantFidelityToAbrahamAndMaccabeanMartyrs := witnessRes_CreatorProfile.isEternal = true
  jesusRefutesSadduceesAsGodOfLiving := witnessRes_HumanNature.soulIsImmortal = true
  jesusIsResurrectionAndLifeJn11_25 := witnessRes_EucharistCfg.isValid = true
  believersWhoEatFleshAndDrinkBloodRaisedOnLastDay := witnessRes_EucharistCfg.isFruitful = true
  preEasterDeadRestorationsArePledgeOfDifferentOrder :=
    BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody
  foretellsOwnThirdDaySignOfJonahAndTemple := witnessRes_Union.isCanonical = true
  apostolicWitnessMealsGroundRisingLikeAndThroughChrist := witnessRes_EucharistCfg.isLicit = true
  spiritualSurvivalAcceptedWhileBodilyResurrectionOpposed :=
    PostMortemExpectancyAccount.disembodiedSpiritualSurvivalOnly ≠
      .catholicOnceForAllBodilyResurrection
  soulSeparatedFromBodyAtDeath := witnessRes_HumanNature.soulIsFormOfBody = true
  bodyDecaysWhileSoulMeetsGodAwaitingReunion := witnessRes_Eschatology.soulReunitedWithOwnBody = true
  almightyGrantsIncorruptibleLifeViaJesusResurrectionPower :=
    witnessRes_Eschatology.bodilyResurrectionAllDead = true
  allDeadRiseToLifeOrJudgmentJn5_29 := witnessRes_Eschatology.bodilyResurrectionAllDead = true
  christRaisedWithOwnBodyLk24_39NotMortalReturn := witnessRes_Union.humanSpec.trueCorporealFlesh = true
  ownBorneBodyChangedIntoSpiritualBody := witnessRes_HumanNature.bodyReunitedAtResurrection = true
  lateranIVDS801And1Cor15SeedImperishableAnalogy := witnessRes_HumanNature.formsSingleHumanNature = true
  modeExceedsImaginationAccessibleOnlyToFaith :=
    witnessRes_Analogical.isCreator .creatorGod ∧ witnessRes_Analogical.isCreature .mortalBody
  irenaeusEucharistForetasteTwoRealitiesEarthlyHeavenly := witnessRes_EucharistCfg.isFruitful = true
  associatedWithParousia1Thes4_16LastDay :=
    witnessRes_Eschatology.generalTiming = .generalFinalAtParousia
  baptismalCoRisingInSpiritThroughFaithCol2_12 := witnessRes_BaptismCfg.isValid = true
  heavenlyLifeHiddenInChristCol3_3 := witnessRes_Ecclesial.isCanonical = true
  nourishedByEucharistBelongingToBodyOfChrist := witnessRes_EucharistCfg.isValid = true
  bodyAndSoulParticipateInChristDignity1Cor6 := witnessRes_Freedom.isAuthenticExercise = true
  respectOwnAndSufferingNeighborBody :=
    witnessRes_RespectOwnBodyAct.evaluateObjective = .morallyGood ∧
    witnessRes_RespectNeighborBodyAct.evaluateObjective = .morallyGood
  dyingWithChristAwayFromBodyAtHomeWithLord2Cor5_8 := witnessRes_HumanNature.soulIsImmortal = true
  deathNaturalYetWagesOfSinAndPaschalShareInGrace := witnessRes_SupernaturalLife.isActive = true
  temporalMortalityUrgencyRememberCreatorEccl12 := adjPastoralAnchor_1007.node.cccId = 1007
  godDestinedManImmunityPriorToSin := witnessRes_OriginalSin.createdNatureRemainsGood = true
  deathEnteredContraryToPlanAsLastEnemy := witnessRes_OriginalSin.isCanonical = true
  christFreeObedientSubmissionTurnsCurseToBlessing :=
    witnessRes_ChristObedientDeathAct.evaluateObjective = .morallyGood
  toDieIsGainPhil1_21AndBaptismCompletedInGrace := witnessRes_BaptismCfg.isFruitful = true
  physicalDeathCompletesIncorporationIntoRedeemingAct := witnessRes_BaptismCfg.isValid = true
  godCallsBelieverToLovingObedienceAndSeeGod := adjPastoralAnchor_1011.node.cccId = 1011
  liturgyPrefaceLifeChangedNotEnded := adjPastoralAnchor_1012.node.cccId = 1012
  singleEarthlyCourseOnceToDieNoReincarnation :=
    witnessRes_Eschatology.particularAppliesToImmortalSoulAtDeath = true
  litanyHailMaryJosephAndQuietConscienceAgainstSecondDeath :=
    adjPastoralAnchor_1014.node.cccId = 1014 ∧
    witnessRes_VigilantConscienceAct.evaluateObjective = .morallyGood
  wordMadeFleshToRedeemFlesh :=
    witnessRes_Union.humanSpec.trueCorporealFlesh = true ∧
    witnessRes_CreatorProfile.isInfinite = true
  tertullianCaroSalutisCardoFulfillment :=
    witnessRes_HumanNature.bodyIsGood = true ∧
    witnessRes_HumanNature.bodyReunitedAtResurrection = true ∧
    witnessRes_Union.humanSpec.trueCorporealFlesh = true
  lyonsIIDS854ThisFleshAndTombCorruptible :=
    witnessRes_HumanNature.bodyReunitedAtResurrection = true ∧
    witnessRes_HumanNature.formsSingleHumanNature = true
  bodilyDeathAttributedToOriginalSin :=
    witnessRes_OriginalSin.sinMode = .contractedOriginalState ∧
    witnessRes_OriginalSin.createdNatureRemainsGood = true
  deathConqueredAndSalvationOpenedForAll :=
    witnessRes_Freedom.cooperatingWithGrace = true ∧
    witnessRes_ChristObedientDeathAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Constructive witness proving `CanonicalResurrectionOfTheDeadBody witnessResurrectionModel`
is inhabited with zero gaps and zero custom axioms.
-/
theorem witnessResurrectionBody :
    CanonicalResurrectionOfTheDeadBody witnessResurrectionModel where
  carrierCoherence :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
  creedalAndProgressiveRevelation := by
    refine ⟨rfl, canonicalHypostasis_distinct.1.symm, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, canonicalHypostasis_distinct.2.1,
      rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro s; cases s <;> intro h <;> cases h
    · intro s1 s2 hne; cases s1 <;> cases s2 <;> simp [witnessResurrectionModel] at hne ⊢
    · intro m; cases m <;> intro h <;> cases h
    · intro h; cases h
  bodilyRisingSacramentsAndDeontic := by
    refine ⟨?_, rfl, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl,
      rfl, rfl, rfl, rfl,
      rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases h
    · intro a hbad ha
      cases a <;> cases hbad <;> cases ha
    · intro a1 a2 hne
      cases a1 <;> cases a2 <;> simp [witnessResurrectionModel] at hne ⊢
  dyingInChristDoctrine := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro f; cases f <;> intro h <;> cases h
    · intro f1 f2 hne; cases f1 <;> cases f2 <;> simp [witnessResurrectionModel] at hne ⊢
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1620 .. IP-1624` & `ResurrectionOfTheDeadInBriefPredicates` (`CCC 1015..1019`)
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1620` (`IP1620_WordMadeFleshRedemptionOfFleshBridge`). -/
theorem witnessIP1620 : IP1620_WordMadeFleshRedemptionOfFleshBridge
    witnessResurrectionModel.union
    witnessResurrectionModel.creatorOfWholeManSoulAndBody
    witnessResurrectionModel.wordMadeFleshToRedeemFlesh where
  incarnationalFleshAssumptionToRedemption := fun _ hFl _ hCr => ⟨hFl, hCr⟩

/-- Concrete witness for `IP-1621` (`IP1621_TertullianCaroSalutisCardoBridge`). -/
theorem witnessIP1621 : IP1621_TertullianCaroSalutisCardoBridge
    witnessResurrectionModel.humanNature
    witnessResurrectionModel.wordMadeFleshToRedeemFlesh
    witnessResurrectionModel.tertullianCaroSalutisCardoFulfillment where
  creationAndRedemptionToTertullianHinge := fun hGd hRe hW => ⟨hGd, hRe, hW.1⟩

/-- Concrete witness for `IP-1622` (`IP1622_LyonsIIDS854NumericalFleshAndTombBridge`). -/
theorem witnessIP1622 : IP1622_LyonsIIDS854NumericalFleshAndTombBridge
    witnessResurrectionModel.humanNature
    witnessResurrectionModel.ownBorneBodyChangedIntoSpiritualBody
    witnessResurrectionModel.lyonsIIDS854ThisFleshAndTombCorruptible where
  lateranIdentityToLyonsIIDS854AndTomb := fun hRe _ => ⟨hRe, rfl⟩

/-- Concrete witness for `IP-1623` (`IP1623_AdamicOriginalSinDeathAttributionBridge`). -/
theorem witnessIP1623 : IP1623_AdamicOriginalSinDeathAttributionBridge
    witnessResurrectionModel.originalSin
    witnessResurrectionModel.godDestinedManImmunityPriorToSin
    witnessResurrectionModel.bodilyDeathAttributedToOriginalSin where
  primalSinImmunityLossToOriginalSin := fun _ hMode hImm => ⟨hMode, hImm⟩

/-- Concrete witness for `IP-1624` (`IP1624_PaschalDeathConquestAndUniversalSalvationBridge`). -/
theorem witnessIP1624 : IP1624_PaschalDeathConquestAndUniversalSalvationBridge
    witnessResurrectionModel.christObedientFreedom
    witnessResurrectionModel.christFreeObedientSubmissionTurnsCurseToBlessing
    witnessResurrectionModel.deathConqueredAndSalvationOpenedForAll where
  obedientSubmissionToUniversalVictory := fun _ hCoop hTr => ⟨hCoop, hTr⟩

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Constructive instantiation of `ResurrectionOfTheDeadInBriefPredicates witnessResurrectionModel`
via `body_entails_resurrection_inBrief` consuming `witnessResurrectionBody` and
`witnessIP1620 .. witnessIP1624`.
-/
theorem witnessResurrectionInBrief :
    ResurrectionOfTheDeadInBriefPredicates witnessResurrectionModel :=
  body_entails_resurrection_inBrief
    witnessResurrectionModel
    witnessResurrectionBody
    witnessIP1620
    witnessIP1621
    witnessIP1622
    witnessIP1623
    witnessIP1624

/--
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
Verified application of all adjudicated guardrails, all `4` `R4_PASTORAL` anchors (`1007..1014`),
`32` `B32`-aligned structural nodes, zero-bridge `InBrief1016`, and full `BlindA ↔ Canonical`
equivalence on `witnessResurrectionModel`.
-/
theorem witness_resurrection_guardrails_pastoral_and_blindA_hold (g : Bool) :
    (witnessResurrectionModel.trinity.father ≠ witnessResurrectionModel.trinity.son ∧
     witnessResurrectionModel.godEntity ≠ witnessResurrectionModel.mortalBodyEntity ∧
     witnessResurrectionModel.ecclesial.catholicChurch ≠
       witnessResurrectionModel.ecclesial.separatedCommunity ∧
     ¬ witnessResurrectionModel.expectancyHeld .disembodiedSpiritualSurvivalOnly ∧
     ¬ witnessResurrectionModel.expectancyHeld .reincarnationCycleAfterDeath ∧
     witnessResurrectionModel.eschatology.particularTiming ≠
       witnessResurrectionModel.eschatology.generalTiming ∧
     ({ witnessResurrectionModel.baptismCfg with
        minister := { witnessResurrectionModel.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ witnessResurrectionModel.eucharistCfg with
        minister := { witnessResurrectionModel.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament witnessResurrectionModel.baptismCfg).character.indelible = true ∧
     witnessResurrectionModel.respectOwnBodyAct.evaluateObjective = .morallyGood ∧
     witnessResurrectionModel.respectSufferingNeighborBodyAct.evaluateObjective = .morallyGood ∧
     witnessResurrectionModel.desecrateBodyAct.evaluateObjective = .morallyEvil) ∧
    (adjResurrectionPastoralAnchors.length = 4 ∧
     adjResurrectionPastoralAnchors.map (fun pa => pa.node.cccId) = [1007, 1011, 1012, 1014] ∧
     adjResurrectionNodes.length = 32) ∧
    InBrief1016 witnessResurrectionModel ∧
    ((InBrief1015 witnessResurrectionModel ↔
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1015
          (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody)) ∧
     (InBrief1016 witnessResurrectionModel ↔
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1016
          (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody)) ∧
     (InBrief1017 witnessResurrectionModel ↔
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1017
          (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody)) ∧
     (InBrief1018 witnessResurrectionModel ↔
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1018
          (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody)) ∧
     (InBrief1019 witnessResurrectionModel ↔
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1019
          (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody))) := by
  have hcoh := adjudicated_resurrection_doctrinal_sacramental_and_deontic_coherence
    witnessResurrectionModel witnessResurrectionBody g
  have hpast := adjudicated_resurrection_pastoral_anchors_verified
  have hb32 := adjudicated_inBriefBlock_B32_aligned
  have hiff := canonical_inBrief_iff_blindA witnessResurrectionModel witnessResurrectionBody
  exact
    ⟨⟨hcoh.1.1, hcoh.1.2.2.2.2.2.1, hcoh.1.2.2.2.2.2.2,
      hcoh.2.1.1, hcoh.2.1.2.1, hcoh.2.1.2.2.1,
      hcoh.2.2.1.1, hcoh.2.2.1.2.1, hcoh.2.2.1.2.2,
      hcoh.2.2.2.2.1, hcoh.2.2.2.2.2.1, hcoh.2.2.2.2.2.2.2.2.1⟩,
     ⟨hpast.1, hpast.2.1, hb32.2.2.2.2.2.2.2.1⟩,
     body_directly_entails_inBrief1016 witnessResurrectionModel witnessResurrectionBody,
     hiff⟩

private def allResListProp {α : Type _} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ allResListProp P xs

private theorem allResListProp_mem {α : Type _} {P : α → Prop} :
    ∀ {xs : List α}, allResListProp P xs → ∀ a ∈ xs, P a
  | [], _, _, h => nomatch h
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, a, .tail _ hmem => allResListProp_mem h.2 a hmem

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Roundtrip verification of `blindA_withAuditCoherence_implies_canonicalBody`: lifting
`toBlindADoctrine witnessResurrectionModel witnessResurrectionBody` back through
`blindAToCanonical` yields an inhabited `CanonicalResurrectionOfTheDeadBody`.
-/
theorem witness_resurrection_blindA_roundtrip_lifts_to_canonicalBody :
    CanonicalResurrectionOfTheDeadBody
      (blindAToCanonical (toBlindADoctrine witnessResurrectionModel witnessResurrectionBody)) := by
  apply blindA_withAuditCoherence_implies_canonicalBody
  refine allResListProp_mem ?_
  exact
    ⟨⟨rfl, (fun _ => rfl), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
     ⟨rfl, (fun h => by cases h), (fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩,
     ⟨rfl, (fun h => by cases h), (fun h => by cases h), (fun _ => rfl), (fun h => by cases h)⟩,
     ⟨rfl, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun _ => rfl)⟩,
     trivial⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1620 .. WIT-1622`, reserved `WIT-1620..1639`)
-/

/--
Constructive non-triviality witness proving pairwise distinctness across Trinitarian
hypostases, analogical Creator/body entities, ecclesial communities, judgment kinds,
progressive revelation witnesses, post-mortem account witnesses, death facets,
raising modes, sacramental configurations, deontic body-respect acts, and agent consciences.
@non_trivial_witness id=WIT-1620 ccc_id=989 span=0..482 register=R1_ONTOLOGY
-/
theorem witnessResurrection_distinct_carriers_and_modes :
    witnessResurrectionModel.trinity.father ≠ witnessResurrectionModel.trinity.son ∧
    witnessResurrectionModel.trinity.son ≠ witnessResurrectionModel.trinity.holySpirit ∧
    witnessResurrectionModel.godEntity ≠ witnessResurrectionModel.mortalBodyEntity ∧
    witnessResurrectionModel.ecclesial.catholicChurch ≠
      witnessResurrectionModel.ecclesial.separatedCommunity ∧
    witnessResurrectionModel.eschatology.particularTiming ≠
      witnessResurrectionModel.eschatology.generalTiming ∧
    witnessResurrectionModel.stageWitness .creatorAndCovenantFidelityOT ≠
      witnessResurrectionModel.stageWitness .apostolicEyewitnessKerygma ∧
    witnessResurrectionModel.accountWitness .catholicOnceForAllBodilyResurrection ≠
      witnessResurrectionModel.accountWitness .reincarnationCycleAfterDeath ∧
    witnessResurrectionModel.deathFacetWitness .naturalTemporalTerminus ≠
      witnessResurrectionModel.deathFacetWitness .christObedientPaschalGain ∧
    BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody ∧
    witnessResurrectionModel.baptismCfg ≠ witnessResurrectionModel.eucharistCfg ∧
    witnessResurrectionModel.respectOwnBodyAct ≠
      witnessResurrectionModel.respectSufferingNeighborBodyAct ∧
    witnessResurrectionModel.respectOwnBodyAct.evaluateObjective ≠
      witnessResurrectionModel.desecrateBodyAct.evaluateObjective ∧
    witnessResurrectionModel.vigilantConscienceAct.conscience ≠
      witnessResurrectionModel.unrepentedMortalSinAct.conscience := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hsac : SacramentKind.baptism = SacramentKind.eucharist :=
      congrArg SacramentalConfig.sacrament h
    cases hsac
  · intro h
    have hlbl : witnessRes_RespectOwnBodyAct.object.objectLabel =
        witnessRes_RespectNeighborBodyAct.object.objectLabel :=
      congrArg (fun a => a.object.objectLabel) h
    have hne : witnessRes_RespectOwnBodyAct.object.objectLabel ≠
        witnessRes_RespectNeighborBodyAct.object.objectLabel := by
      decide
    exact hne hlbl
  · intro h; cases h
  · intro h
    have hatt : witnessRes_GoodConscience.attunedToObjectiveOrder =
        witnessRes_EvilConscience.attunedToObjectiveOrder :=
      congrArg ConscienceJudgment.attunedToObjectiveOrder h
    cases hatt

/--
Joint satisfiability and domain cardinality witness (`|DivineHypostasis| ≥ 2`,
`|Entity| ≥ 2`, `|Community| ≥ 2`, distinct `MoralAct` species,
`adjResurrectionNodes.length ≥ 2`, `adjResurrectionPastoralAnchors.length ≥ 2`)
proving `CanonicalResurrectionOfTheDeadBody` and `ResurrectionOfTheDeadInBriefPredicates`
hold simultaneously (`CCC 988..1019`).
@non_trivial_witness id=WIT-1621 ccc_id=988 span=0..259 register=R1_ONTOLOGY
-/
theorem witnessResurrection_joint_satisfiability_nontrivial :
    ∃ (h1 h2 : witnessResurrectionModel.trinity.DivineHypostasis)
      (e1 e2 : witnessResurrectionModel.analogy.Entity)
      (c1 c2 : witnessResurrectionModel.ecclesial.Community)
      (a1 a2 : MoralAct),
      h1 ≠ h2 ∧ e1 ≠ e2 ∧ c1 ≠ c2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjResurrectionNodes.length ≥ 2 ∧
      adjResurrectionPastoralAnchors.length ≥ 2 ∧
      CanonicalResurrectionOfTheDeadBody witnessResurrectionModel ∧
      ResurrectionOfTheDeadInBriefPredicates witnessResurrectionModel := by
  refine ⟨.father, .son, .creatorGod, .mortalBody,
    .catholicChurch, .separatedCommunity,
    witnessRes_RespectOwnBodyAct, witnessRes_DesecrateBodyAct,
    canonicalHypostasis_distinct.1, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
    witnessResurrectionBody, witnessResurrectionInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessRes_RespectOwnBodyAct.evaluateObjective =
        witnessRes_DesecrateBodyAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B32_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_resurrection_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and taxonomy non-collapse witness verifying pairwise distinct IDs
across all `4` `R4_PASTORAL` anchors (`1007, 1011, 1012, 1014`), strict list length
(`adjResurrectionPastoralAnchors.length ≥ 2`), distinct `ChristianDeathPastoralGenre`,
`ResurrectionRevelationStage`, `PostMortemExpectancyAccount`, `DeathSignificanceFacet`,
and distinct sacramental character flags (`baptism ≠ eucharist`).
@non_trivial_witness id=WIT-1622 ccc_id=1007 span=0..508 register=R4_PASTORAL
-/
theorem witnessResurrection_pastoral_anchors_and_taxonomy_distinct :
    witnessResurrectionModel.pa1007.node.cccId ≠ witnessResurrectionModel.pa1011.node.cccId ∧
    witnessResurrectionModel.pa1011.node.cccId ≠ witnessResurrectionModel.pa1012.node.cccId ∧
    witnessResurrectionModel.pa1012.node.cccId ≠ witnessResurrectionModel.pa1014.node.cccId ∧
    adjResurrectionPastoralAnchors.length ≥ 2 ∧
    ChristianDeathPastoralGenre.mortalityUrgencyAndCreatorRemembrance ≠
      ChristianDeathPastoralGenre.prayerfulVigilanceAgainstMortalSin ∧
    ResurrectionRevelationStage.creatorAndCovenantFidelityOT ≠
      ResurrectionRevelationStage.christLivingGodAndPersonNT ∧
    PostMortemExpectancyAccount.catholicOnceForAllBodilyResurrection ≠
      PostMortemExpectancyAccount.disembodiedSpiritualSurvivalOnly ∧
    DeathSignificanceFacet.sinEnteredEnemyCurse ≠
      DeathSignificanceFacet.christObedientPaschalGain ∧
    SacramentKind.baptism.hasCharacter ≠ SacramentKind.eucharist.hasCharacter := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rw [adjudicated_resurrection_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged & Boundary *In Brief* Countermodels (`IP-1620 .. IP-1624` Withheld)
Prove `CanonicalResurrectionOfTheDeadBody`, pure zero-bridge `InBrief1016`, and all four
direct Body cores (`1015_core, 1017_core, 1018_core, 1019_core`) hold while bridged
`InBrief1015, 1017, 1018, 1019` and `ResurrectionOfTheDeadInBriefPredicates` fail when
`IP-1620 .. IP-1624` targets are `False`, plus bridge uninhabitability and Track A
boundary separation.
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1620` (`CCC 1015` Word-made-flesh target). -/
def countermodelRes_Unbridged1015 : CanonicalResurrectionOfTheDeadModel :=
  { witnessResurrectionModel with
    wordMadeFleshToRedeemFlesh := False }

/--
Partial countermodel keeping `wordMadeFleshToRedeemFlesh` true while withholding
`IP-1621` (`tertullianCaroSalutisCardoFulfillment := False`), proving `IP-1621` cannot
be bypassed even once `IP-1620` holds.
-/
def countermodelRes_Unbridged1015_HingeOnly : CanonicalResurrectionOfTheDeadModel :=
  { witnessResurrectionModel with
    tertullianCaroSalutisCardoFulfillment := False }

/--
`countermodelRes_Unbridged1015` satisfies `CanonicalResurrectionOfTheDeadBody`,
zero-bridge `InBrief1016`, and bridged `InBrief1017, 1018, 1019`, while falsifying
`InBrief1015` and `ResurrectionOfTheDeadInBriefPredicates`.
-/
theorem countermodel_resurrection_1015_isolated :
    CanonicalResurrectionOfTheDeadBody countermodelRes_Unbridged1015 ∧
    InBrief1016 countermodelRes_Unbridged1015 ∧
    InBrief1017 countermodelRes_Unbridged1015 ∧
    InBrief1018 countermodelRes_Unbridged1015 ∧
    InBrief1019 countermodelRes_Unbridged1015 ∧
    ¬ InBrief1015 countermodelRes_Unbridged1015 ∧
    ¬ ResurrectionOfTheDeadInBriefPredicates countermodelRes_Unbridged1015 := by
  have hb : CanonicalResurrectionOfTheDeadBody countermodelRes_Unbridged1015 :=
    { witnessResurrectionBody with }
  refine ⟨hb,
    body_directly_entails_inBrief1016 countermodelRes_Unbridged1015 hb,
    body_entails_inBrief1017 countermodelRes_Unbridged1015 hb witnessIP1622,
    body_entails_inBrief1018 countermodelRes_Unbridged1015 hb witnessIP1623,
    body_entails_inBrief1019 countermodelRes_Unbridged1015 hb witnessIP1624,
    ?_, ?_⟩
  · intro h15; exact h15.2.2.2.1
  · intro hbun; exact hbun.ib1015.2.2.2.1

/-- Proves `IP-1621` is strictly uninhabitable on `countermodelRes_Unbridged1015_HingeOnly`. -/
theorem countermodel_resurrection_ip1621_uninhabitable :
    CanonicalResurrectionOfTheDeadBody countermodelRes_Unbridged1015_HingeOnly ∧
    ¬ InBrief1015 countermodelRes_Unbridged1015_HingeOnly ∧
    ¬ IP1621_TertullianCaroSalutisCardoBridge
        countermodelRes_Unbridged1015_HingeOnly.humanNature
        countermodelRes_Unbridged1015_HingeOnly.wordMadeFleshToRedeemFlesh
        countermodelRes_Unbridged1015_HingeOnly.tertullianCaroSalutisCardoFulfillment := by
  have hb : CanonicalResurrectionOfTheDeadBody countermodelRes_Unbridged1015_HingeOnly :=
    { witnessResurrectionBody with }
  have hc15 := body_directly_entails_inBrief1015_core countermodelRes_Unbridged1015_HingeOnly hb
  refine ⟨hb, (fun h15 => h15.2.2.2.2), fun hip21 => ?_⟩
  exact hip21.creationAndRedemptionToTertullianHinge hc15.2.1 hc15.2.2 ⟨rfl, rfl⟩

/--
Boundary theorem: lifting `toBlindADoctrine witnessResurrectionModel witnessResurrectionBody`
back via `blindAToCanonical` yields an inhabited `CanonicalResurrectionOfTheDeadBody` where
zero-bridge `InBrief1016` holds yet `InBrief1015` fails unless `IP-1620`/`IP-1621` are supplied.
-/
theorem boundary_blindA_lift_preserves_1016_without_1015 :
    let A := toBlindADoctrine witnessResurrectionModel witnessResurrectionBody
    let L := blindAToCanonical { A with tertullianHingeAndWordMadeFleshRedemption := False }
    CanonicalResurrectionOfTheDeadBody L ∧
    InBrief1016 L ∧
    ¬ InBrief1015 L := by
  intro A L
  have hb : CanonicalResurrectionOfTheDeadBody L := by
    apply blindA_withAuditCoherence_implies_canonicalBody
    refine allResListProp_mem ?_
    exact
      ⟨⟨rfl, (fun _ => rfl), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
       ⟨rfl, (fun h => by cases h), (fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩,
       ⟨rfl, (fun h => by cases h), (fun h => by cases h), (fun _ => rfl), (fun h => by cases h)⟩,
       ⟨rfl, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun _ => rfl)⟩,
       trivial⟩
  refine ⟨hb, body_directly_entails_inBrief1016 L hb, ?_⟩
  intro h15
  exact h15.2.2.2.1

/-- Master unbridged countermodel setting all `5` bridge target slots (`IP-1620 .. IP-1624`) to `False`. -/
def countermodelRes_UnbridgedAll : CanonicalResurrectionOfTheDeadModel :=
  { witnessResurrectionModel with
    wordMadeFleshToRedeemFlesh := False
    tertullianCaroSalutisCardoFulfillment := False
    lyonsIIDS854ThisFleshAndTombCorruptible := False
    bodilyDeathAttributedToOriginalSin := False
    deathConqueredAndSalvationOpenedForAll := False }

/-- `countermodelRes_UnbridgedAll` still satisfies every Body law in `CanonicalResurrectionOfTheDeadBody`. -/
theorem countermodelRes_UnbridgedAll_satisfies_body :
    CanonicalResurrectionOfTheDeadBody countermodelRes_UnbridgedAll :=
  { witnessResurrectionBody with }

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelRes_UnbridgedAll` satisfies
`CanonicalResurrectionOfTheDeadBody`, zero-bridge `InBrief1016`, and all `4` direct
Body cores (`1015_core, 1017_core, 1018_core, 1019_core`), while falsifying bridged
`InBrief1015, 1017, 1018, 1019` and `ResurrectionOfTheDeadInBriefPredicates`.
-/
theorem countermodel_resurrection_unbridged_inBrief_separation :
    CanonicalResurrectionOfTheDeadBody countermodelRes_UnbridgedAll ∧
    InBrief1016 countermodelRes_UnbridgedAll ∧
    ((countermodelRes_UnbridgedAll.creatorOfWholeManSoulAndBody ∧
      countermodelRes_UnbridgedAll.humanNature.bodyIsGood = true ∧
      countermodelRes_UnbridgedAll.humanNature.bodyReunitedAtResurrection = true) ∧
     (countermodelRes_UnbridgedAll.humanNature.bodyReunitedAtResurrection = true ∧
      countermodelRes_UnbridgedAll.ownBorneBodyChangedIntoSpiritualBody) ∧
     (countermodelRes_UnbridgedAll.originalSin.isCanonical = true ∧
      countermodelRes_UnbridgedAll.godDestinedManImmunityPriorToSin) ∧
     (countermodelRes_UnbridgedAll.christObedientFreedom.isAuthenticExercise = true ∧
      countermodelRes_UnbridgedAll.christObedientFreedom.cooperatingWithGrace = true ∧
      countermodelRes_UnbridgedAll.deathEnteredContraryToPlanAsLastEnemy)) ∧
    (¬ InBrief1015 countermodelRes_UnbridgedAll ∧
     ¬ InBrief1017 countermodelRes_UnbridgedAll ∧
     ¬ InBrief1018 countermodelRes_UnbridgedAll ∧
     ¬ InBrief1019 countermodelRes_UnbridgedAll ∧
     ¬ ResurrectionOfTheDeadInBriefPredicates countermodelRes_UnbridgedAll) := by
  have hb := countermodelRes_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief1016 countermodelRes_UnbridgedAll hb,
    ⟨body_directly_entails_inBrief1015_core countermodelRes_UnbridgedAll hb,
     body_directly_entails_inBrief1017_core countermodelRes_UnbridgedAll hb,
     body_directly_entails_inBrief1018_core countermodelRes_UnbridgedAll hb,
     body_directly_entails_inBrief1019_core countermodelRes_UnbridgedAll hb⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h15; exact h15.2.2.2.1
  · intro h17; exact h17.2.2
  · intro h18; exact h18.2.2
  · intro h19; exact h19.2.2.2
  · intro hbun; exact hbun.ib1015.2.2.2.1

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Proves all `5` implicit bridge structures (`IP-1620 .. IP-1624`) are strictly
uninhabitable across the unbridged countermodels (`IP-1620, 1622..1624` on
`countermodelRes_UnbridgedAll`, and `IP-1621` on `countermodelRes_Unbridged1015_HingeOnly`).
-/
theorem countermodel_resurrection_bridges_uninhabitable :
    ¬ IP1620_WordMadeFleshRedemptionOfFleshBridge
        countermodelRes_UnbridgedAll.union
        countermodelRes_UnbridgedAll.creatorOfWholeManSoulAndBody
        countermodelRes_UnbridgedAll.wordMadeFleshToRedeemFlesh ∧
    ¬ IP1621_TertullianCaroSalutisCardoBridge
        countermodelRes_Unbridged1015_HingeOnly.humanNature
        countermodelRes_Unbridged1015_HingeOnly.wordMadeFleshToRedeemFlesh
        countermodelRes_Unbridged1015_HingeOnly.tertullianCaroSalutisCardoFulfillment ∧
    ¬ IP1622_LyonsIIDS854NumericalFleshAndTombBridge
        countermodelRes_UnbridgedAll.humanNature
        countermodelRes_UnbridgedAll.ownBorneBodyChangedIntoSpiritualBody
        countermodelRes_UnbridgedAll.lyonsIIDS854ThisFleshAndTombCorruptible ∧
    ¬ IP1623_AdamicOriginalSinDeathAttributionBridge
        countermodelRes_UnbridgedAll.originalSin
        countermodelRes_UnbridgedAll.godDestinedManImmunityPriorToSin
        countermodelRes_UnbridgedAll.bodilyDeathAttributedToOriginalSin ∧
    ¬ IP1624_PaschalDeathConquestAndUniversalSalvationBridge
        countermodelRes_UnbridgedAll.christObedientFreedom
        countermodelRes_UnbridgedAll.christFreeObedientSubmissionTurnsCurseToBlessing
        countermodelRes_UnbridgedAll.deathConqueredAndSalvationOpenedForAll := by
  have hb := countermodelRes_UnbridgedAll_satisfies_body
  have hc15 := body_directly_entails_inBrief1015_core countermodelRes_UnbridgedAll hb
  have hc17 := body_directly_entails_inBrief1017_core countermodelRes_UnbridgedAll hb
  have hc18 := body_directly_entails_inBrief1018_core countermodelRes_UnbridgedAll hb
  have hc19 := body_directly_entails_inBrief1019_core countermodelRes_UnbridgedAll hb
  refine ⟨?_, countermodel_resurrection_ip1621_uninhabitable.2.2, ?_, ?_, ?_⟩
  · intro hip20
    exact hip20.incarnationalFleshAssumptionToRedemption rfl rfl rfl hc15.1
  · intro hip22
    exact hip22.lateranIdentityToLyonsIIDS854AndTomb hc17.1 hc17.2
  · intro hip23
    exact hip23.primalSinImmunityLossToOriginalSin hc18.1 rfl hc18.2
  · intro hip24
    exact hip24.obedientSubmissionToUniversalVictory
      hc19.1 hc19.2.1 hb.dyingInChristDoctrine.2.2.2.2.2.2.2.1

end FormalCCC.Models.Pillar1.ResurrectionOfTheDead
