import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ForgivenessOfSins
import FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins
import FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1600 .. IP-1603`),
and Unbridged *In Brief* Countermodels for `P1_30_ForgivenessOfSins`
(`CCC 976..987`, Tier 2, `inBriefBlock_31` / `B31`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins`:
   - `CanonicalForgivenessOfSinsModel` (`witnessForgivenessOfSinsModel`)
   - `CanonicalForgivenessOfSinsBody` (`witnessForgivenessOfSinsBody`)
   - `ForgivenessOfSinsInBriefPredicates` (`witnessForgivenessOfSinsInBrief`, derived via
     `body_entails_forgivenessOfSins_inBrief` consuming `witnessIP1600 .. witnessIP1603`,
     while preserving zero-bridge `InBrief984`)
2. Instantiates all four uncovered implicit bridges `IP-1600 .. IP-1603` from
   `FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins`.
3. Exports positive non-triviality witness theorems (`WIT-1600 .. WIT-1602`, within
   reserved `WIT-1600..1619`) proving multi-element separation across Trinitarian
   hypostases, ecclesial communities, ministerial orders, sacraments (`baptism` vs.
   `penance`), valid vs. invalid Penance configurations (`priest`/`bishop` vs.
   `deacon`/`layOrUnbaptized`), `ForgivenessSacramentMode`, `ApostolicReconciliationAct`,
   objective moral species, zero `R4_PASTORAL` anchors, and `adjForgivenessOfSinsNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelFS_Unbridged985`,
   `countermodelFS_Unbridged986`, `countermodelFS_Unbridged986_NormalOnly`,
   `countermodelFS_Unbridged987`, `countermodelFS_UnbridgedAll`) proving
   `CanonicalForgivenessOfSinsBody`, direct zero-bridge `InBrief984`, and direct Body
   cores (`985_core .. 987_core`) hold while bridged *In Brief* summaries fail when
   `IP-1600 .. IP-1603` are withheld.
-/

namespace FormalCCC.Models.Pillar1.ForgivenessOfSins

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins
open FormalCCC.BlindA.Pillar1.ForgivenessOfSins
  (ForgivenessSacramentMode ApostolicReconciliationAct ForgivenessOfSinsBodyDoctrine)
open FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 976..983`)
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
-/

/-- External Trinitarian operations in baptismal regeneration and sacramental pardon (`CCC 976..983`). -/
inductive WitnessFS_Operation where
  | baptismalRegeneration
  | penanceAbsolution
  | spiritEffusion
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier preserving *subsistit in* distinction (`CCC 976, 980..981`). -/
inductive WitnessFS_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Distinctness carrier separating divine absolver source from human penitent (`CCC 983`). -/
inductive WitnessFS_OrderCarrier where
  | divineForgiver
  | humanPenitent
  deriving DecidableEq, Repr, BEq

private def fsOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem fsOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ fsOriginOpposed h h := by
  cases h <;>
    simp [fsOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem fsOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : fsOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [fsOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 976, 981`). -/
def witnessFS_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessFS_Operation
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
  opposedByOrigin := fsOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (fsOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (fsOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical Ecclesial Communion profile (`CCC 976, 980..983`). -/
def witnessFS_Ecclesial : EcclesialCommunion where
  Community := WitnessFS_Community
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

/-- Canonical Eschatological Judgment profile rejecting mechanical universalism (`CCC 982`). -/
def witnessFS_Eschatology : EschatologicalJudgment where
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

/-- Finite human creature profile for baptized combatants (`CCC 978`). -/
def witnessFS_HumanCreature : CreatureDomain where
  label := "BaptizedCombatantHuman"
  isFinite := true
  isComposite := true
  isTemporal := true
  isSexDifferentiated := true
  isFallible := true

/-- Composite hylomorphic human nature (`CCC 978`). -/
def witnessFS_CompositeHuman : CompositeHumanNature where
  creatureProfile := witnessFS_HumanCreature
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

/-- Contracted original-sin transmission leaving created nature good and freedom wounded (`CCC 978`). -/
def witnessFS_OriginalSin : OriginalSinTransmission where
  humanNature := witnessFS_CompositeHuman
  adamReceivedHolinessForAllNature := true
  transmittedByPropagation := true
  deprivedOfOriginalHolinessAndJustice := true
  sinMode := .contractedOriginalState
  analogicalSenseOfSin := true
  createdNatureRemainsGood := true
  freedomWoundedNotAnnihilated := true

/-- Primary divine causality of Christ as sole author of salvation (`CCC 983`). -/
def witnessFS_PrimaryAuthor : PrimaryCausality where
  creator :=
    { label := "ChristSoleSavior"
      isInfinite := true
      isSimple := true
      isEternal := true }
  exNihilo := true
  sustainsInBeing := true
  movesWithoutViolatingFreedom := true

/-- Ordained secondary instrumental causality sustained by Christ (`CCC 983`). -/
def witnessFS_MinisterInstrument : SecondaryCausality where
  createdAgent := witnessFS_HumanCreature
  sustainedByPrimary := true
  genuineCreatedEfficacy := true
  autonomousWithinCreatedOrder := true

/-- Canonical presbyteral minister (`CCC 980, 983`). -/
def witnessFS_PriestMinister : SacramentalMinister where
  role := .priest
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

/-- Canonical episcopal minister (`CCC 981, 983`). -/
def witnessFS_BishopMinister : SacramentalMinister where
  role := .bishop
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

/-- Canonical diaconal minister (`CCC 983`). -/
def witnessFS_DeaconMinister : SacramentalMinister where
  role := .deacon
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

/-- Constructive sacramental config factory across Baptism and Penance roles (`CCC 977..980, 983`). -/
def mkFS_SacramentCfg (k : SacramentKind) (r : MinisterialRole) (signLbl endLbl : String) :
    SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLbl }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := r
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
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/-- Active baptismal supernatural life in faith, hope, and charity (`CCC 977..978`). -/
def witnessFS_BaptizedLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

/-- Authentic human freedom cooperating with grace (`CCC 978, 982`). -/
def witnessFS_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

/-- Attuned conscience judgment (`CCC 978, 982`). -/
def witnessFS_GoodConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

/-- Culpably negligent conscience judgment (`CCC 978, 982`). -/
def witnessFS_CulpableConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

private def mkFS_GoodAct (objLbl endLbl ctxLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessFS_GoodConscience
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

private def mkFS_EvilAct (objLbl endLbl ctxLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessFS_CulpableConscience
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

/-- Integrally good act of resisting concupiscence (`CCC 978`). -/
def witnessResistingConcupiscenceAct : MoralAct :=
  mkFS_GoodAct "resistEvilInclination" "persevereInBaptismalGrace" "postBaptismalCombat"

/-- Intrinsically disordered act of consenting to sin (`CCC 978`). -/
def witnessConsentingToSinAct : MoralAct :=
  mkFS_EvilAct "willfulConsentToSin" "forsakeGraceOrder" "postBaptismalFailure"

/-- Integrally good act of sincere contrition and conversion (`CCC 982`). -/
def witnessHonestRepentanceAct : MoralAct :=
  mkFS_GoodAct "sincereContritionAct" "seekEcclesialReconciliation" "penitentialReturn"

/-- Intrinsically disordered act of hardened impenitence (`CCC 982`). -/
def witnessObstinateImpenitenceAct : MoralAct :=
  mkFS_EvilAct "hardenedRefusalOfMercy" "persistAgainstGrace" "finalImpenitence"

/-!
### 2. Constructive Instantiation of `CanonicalForgivenessOfSinsModel` & `CanonicalForgivenessOfSinsBody`
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
-/

/--
Constructive inhabited `CanonicalForgivenessOfSinsModel` uniting Trinitarian Spirit/Son
separation, *subsistit in* ecclesiology, `PrimaryCausality`/`SecondaryCausality`, valid
Baptism and episcopal/presbyteral Penance alongside invalid diaconal/lay attempts,
deontic moral combat and repentance (`978, 982`), and eschatological boundaries.
-/
def witnessForgivenessOfSinsModel : CanonicalForgivenessOfSinsModel where
  trinity := witnessFS_Trinity
  ecclesial := witnessFS_Ecclesial
  eschatology := witnessFS_Eschatology
  originalSin := witnessFS_OriginalSin
  christPrimaryAuthor := witnessFS_PrimaryAuthor
  ministerInstrument := witnessFS_MinisterInstrument
  priestMinister := witnessFS_PriestMinister
  bishopMinister := witnessFS_BishopMinister
  deaconMinister := witnessFS_DeaconMinister
  baptismCfg := mkFS_SacramentCfg .baptism .priest "baptismalWater" "baptismalRegeneration"
  priestPenanceCfg := mkFS_SacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution"
  bishopPenanceCfg := mkFS_SacramentCfg .penance .bishop "absolutionSign" "episcopalAbsolution"
  deaconAttemptCfg := mkFS_SacramentCfg .penance .deacon "nonPresbyteralSign" "invalidDiaconalAttempt"
  layAttemptCfg := mkFS_SacramentCfg .penance .layOrUnbaptized "nonOrdainedSign" "invalidLayAttempt"
  baptizedLife := witnessFS_BaptizedLife
  believerFreedom := witnessFS_Freedom
  penitentFreedom := witnessFS_Freedom
  resistingConcupiscenceAct := witnessResistingConcupiscenceAct
  consentingToSinAct := witnessConsentingToSinAct
  honestRepentanceAct := witnessHonestRepentanceAct
  obstinateImpenitenceAct := witnessObstinateImpenitenceAct
  modeActive := fun m =>
    match m with
    | .baptismFirstAndChief =>
        ForgivenessSacramentMode.baptismFirstAndChief ≠ .penancePostBaptismalKeys
    | .penancePostBaptismalKeys =>
        ForgivenessSacramentMode.penancePostBaptismalKeys ≠ .eucharistAndOtherSacraments
    | .eucharistAndOtherSacraments =>
        ForgivenessSacramentMode.eucharistAndOtherSacraments ≠ .baptismFirstAndChief
  modeWitness := fun
    | .baptismFirstAndChief => 0
    | .penancePostBaptismalKeys => 1
    | .eucharistAndOtherSacraments => 2
  reconciliationActPerformed := fun a =>
    match a with
    | .proclaimConversionAndForgiveness =>
        ApostolicReconciliationAct.proclaimConversionAndForgiveness ≠ .impartBaptismalRemission
    | .impartBaptismalRemission =>
        ApostolicReconciliationAct.impartBaptismalRemission ≠ .reconcileViaKeysPower
    | .reconcileViaKeysPower =>
        ApostolicReconciliationAct.reconcileViaKeysPower ≠ .proclaimConversionAndForgiveness
  reconciliationActWitness := fun
    | .proclaimConversionAndForgiveness => 0
    | .impartBaptismalRemission => 1
    | .reconcileViaKeysPower => 2
  ForgivenessOrderCarrier := WitnessFS_OrderCarrier
  divineForgiverSource := .divineForgiver
  humanPenitentSubject := .humanPenitent
  creedAssociatesForgivenessWithSpiritChurchAndSaints :=
    witnessFS_Ecclesial.isCanonical = true ∧ witnessFS_Trinity.son ≠ witnessFS_Trinity.holySpirit
  risenChristConferredPowerToForgiveAndRetainSins :=
    witnessFS_Trinity.son ≠ witnessFS_Trinity.holySpirit
  partTwoTreatsBaptismPenanceAndEucharist :=
    SacramentKind.baptism ≠ SacramentKind.penance
  tiedToFaithAndBaptismMk16_15_16 := witnessFS_BaptizedLife.faith = true
  unitesToChristDeathAndResurrectionJustification :=
    (mkFS_SacramentCfg .baptism .priest "baptismalWater" "baptismalRegeneration").isValid = true
  walkingInNewnessOfLifeRom6_4 := witnessFS_BaptizedLife.isActive = true
  completeEffacementOfOriginalSinPersonalOffensesAndPenalty :=
    witnessFS_OriginalSin.isCanonical = true
  natureWeaknessAndConcupiscenceRemainForCombat :=
    witnessResistingConcupiscenceAct.isIntegralGood = true
  baptismNotSoleUseOfKeys :=
    (mkFS_SacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution").isValid = true
  penitentsForgivenUntilEndOfEarthlyLife := witnessHonestRepentanceAct.isIntegralGood = true
  penanceReconcilesWithGodAndChurchAsLaboriousBaptism := witnessFS_Ecclesial.isCanonical = true
  salvationNecessitySymmetryAfterPostBaptismalFall :=
    (mkFS_SacramentCfg .baptism .priest "baptismalWater" "baptismalRegeneration").isValid = true ∧
    (mkFS_SacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution").isValid = true
  deadSoulRevivedByChristBloodAndSpiritAction := witnessFS_BaptizedLife.grace.indwellingTrinity = true
  savedByChristGraceEph2 := witnessFS_BaptizedLife.grace.gratuitouslyGiven = true
  noOffenseUnforgivableWhenRepentanceHonest :=
    witnessHonestRepentanceAct.evaluateObjective = .morallyGood
  gatesOfForgivenessAlwaysOpenToRepentant := witnessFS_Eschatology.godPredestinesNoneToHell = true
  powerSurpassesAngelsAndArchangels := witnessFS_MinisterInstrument.genuineCreatedEfficacy = true
  godConfirmsFromAboveWhatPriestsDoBelow :=
    witnessFS_PrimaryAuthor.sustainsInBeing = true ∧
    witnessFS_MinisterInstrument.sustainedByPrimary = true
  withoutChurchForgivenessNoHopeOfEternalLife := witnessFS_Ecclesial.isCanonical = true
  baptismBestowsHolySpirit :=
    (mkFS_SacramentCfg .baptism .priest "baptismalWater" "baptismalRegeneration").isValid = true ∧
    witnessFS_BaptizedLife.isActive = true
  absolutionExercisedByBishopsAndPriests :=
    witnessFS_BishopMinister.role = .bishop ∧ witnessFS_PriestMinister.role = .priest
  exercisedNormallyInPenance :=
    (mkFS_SacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution").sacrament = .penance ∧
    (mkFS_SacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution").isValid = true
  romanCatechismInstrumentsAndJustification :=
    witnessFS_PrimaryAuthor.sustainsInBeing = true ∧
    witnessFS_MinisterInstrument.genuineCreatedEfficacy = true

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
Constructive witness proving `CanonicalForgivenessOfSinsBody witnessForgivenessOfSinsModel`
is inhabited with zero gaps and zero custom axioms.
-/
theorem witnessForgivenessOfSinsBody :
    CanonicalForgivenessOfSinsBody witnessForgivenessOfSinsModel where
  creedalApostolicAndMinisterialOrder :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl,
     rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, canonicalHypostasis_distinct.2.1⟩,
     canonicalHypostasis_distinct.2.1,
     (by intro h; cases h),
     (fun m => by cases m <;> intro h <;> cases h),
     (fun m1 m2 hne => by
       cases m1 <;> cases m2 <;> simp [witnessForgivenessOfSinsModel] at hne ⊢),
     (fun a => by cases a <;> intro h <;> cases h),
     (fun a1 a2 hne => by
       cases a1 <;> cases a2 <;> simp [witnessForgivenessOfSinsModel] at hne ⊢),
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  baptismalRegenerationAndConcupiscenceCombat :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl⟩
  penanceKeysAndUniversalMercy :=
    ⟨rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, ⟨rfl, rfl⟩,
     rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl⟩
  forgivenessDomainSeparation := by intro h; cases h

/-!
### 3. Concrete Instantiation of `IP-1600 .. IP-1603` & `ForgivenessOfSinsInBriefPredicates` (`CCC 984..987`)
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
-/

/-- Concrete witness for `IP-1600` (`IP1600_BaptismImpartsHolySpiritBridge`). -/
theorem witnessIP1600 : IP1600_BaptismImpartsHolySpiritBridge
    witnessForgivenessOfSinsModel.baptismCfg
    witnessForgivenessOfSinsModel.baptizedLife
    witnessForgivenessOfSinsModel.baptismBestowsHolySpirit where
  paschalBaptismToSpiritBestowal := fun _ hbVal hbAct => ⟨hbVal, hbAct⟩

/-- Concrete witness for `IP-1601` (`IP1601_BishopsAndPriestsCollegialOrderBridge`). -/
theorem witnessIP1601 : IP1601_BishopsAndPriestsCollegialOrderBridge
    witnessForgivenessOfSinsModel.bishopMinister
    witnessForgivenessOfSinsModel.priestMinister
    witnessForgivenessOfSinsModel.ecclesial.foundation.builtOnTwelveApostles
    witnessForgivenessOfSinsModel.absolutionExercisedByBishopsAndPriests where
  apostolicOrderToBishopPriestPairing := fun hBish hPri _ => ⟨hBish, hPri⟩

/-- Concrete witness for `IP-1602` (`IP1602_NormalPenanceChannelBridge`). -/
theorem witnessIP1602 : IP1602_NormalPenanceChannelBridge
    witnessForgivenessOfSinsModel.priestPenanceCfg
    witnessForgivenessOfSinsModel.baptismNotSoleUseOfKeys
    witnessForgivenessOfSinsModel.exercisedNormallyInPenance where
  postBaptismalKeysToNormalPenanceChannel := fun hpKind hpVal _ => ⟨hpKind, hpVal⟩

/-- Concrete witness for `IP-1603` (`IP1603_RomanCatechismInstrumentalCausalityBridge`). -/
theorem witnessIP1603 : IP1603_RomanCatechismInstrumentalCausalityBridge
    witnessForgivenessOfSinsModel.christPrimaryAuthor
    witnessForgivenessOfSinsModel.ministerInstrument
    witnessForgivenessOfSinsModel.baptismCfg
    witnessForgivenessOfSinsModel.priestPenanceCfg
    witnessForgivenessOfSinsModel.godConfirmsFromAboveWhatPriestsDoBelow
    witnessForgivenessOfSinsModel.romanCatechismInstrumentsAndJustification where
  divineConfirmationToInstrumentalCausality := fun hPrim _ hEff _ _ _ => ⟨hPrim, hEff⟩

/--
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Constructive instantiation of `ForgivenessOfSinsInBriefPredicates witnessForgivenessOfSinsModel`
via `body_entails_forgivenessOfSins_inBrief` consuming `witnessForgivenessOfSinsBody` and
`witnessIP1600 .. witnessIP1603` (keeping `InBrief984` strictly bridge-free).
-/
theorem witnessForgivenessOfSinsInBrief :
    ForgivenessOfSinsInBriefPredicates witnessForgivenessOfSinsModel :=
  body_entails_forgivenessOfSins_inBrief
    witnessForgivenessOfSinsModel
    witnessForgivenessOfSinsBody
    witnessIP1600
    witnessIP1601
    witnessIP1602
    witnessIP1603

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
Verified application of all adjudicated sacramental character, *ex opere operato*,
episcopal/presbyteral vs. diaconal/lay validity, deontic, Trinitarian, ecclesial,
zero-pastoral (`B31` aligned), zero-bridge `InBrief984`, and `BlindA ↔ Canonical`
equivalence theorems on `witnessForgivenessOfSinsModel`.
-/
theorem witness_forgivenessOfSins_guardrails_and_blindA_hold (g : Bool) :
    ((evaluateSacrament witnessForgivenessOfSinsModel.baptismCfg).character.indelible = true ∧
     ({ witnessForgivenessOfSinsModel.baptismCfg with
        minister := { witnessForgivenessOfSinsModel.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ witnessForgivenessOfSinsModel.priestPenanceCfg with
        minister := { witnessForgivenessOfSinsModel.priestPenanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ witnessForgivenessOfSinsModel.bishopPenanceCfg with
        minister := { witnessForgivenessOfSinsModel.bishopPenanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     witnessForgivenessOfSinsModel.deaconAttemptCfg.isValid = false ∧
     witnessForgivenessOfSinsModel.layAttemptCfg.isValid = false) ∧
    (witnessForgivenessOfSinsModel.trinity.son ≠ witnessForgivenessOfSinsModel.trinity.holySpirit ∧
     witnessForgivenessOfSinsModel.ecclesial.catholicChurch ≠
       witnessForgivenessOfSinsModel.ecclesial.separatedCommunity ∧
     witnessForgivenessOfSinsModel.resistingConcupiscenceAct.evaluateObjective = .morallyGood ∧
     witnessForgivenessOfSinsModel.consentingToSinAct.evaluateObjective = .morallyEvil) ∧
    (adjForgivenessOfSinsNodes.length = 12 ∧
     (∀ pa : PastoralAnchor, pa.node ∈ adjForgivenessOfSinsNodes → False)) ∧
    InBrief984 witnessForgivenessOfSinsModel ∧
    (InBrief985 witnessForgivenessOfSinsModel ↔
      FormalCCC.BlindA.Pillar1.ForgivenessOfSins.InBrief985
        (toBlindADoctrine witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody)) := by
  have hsac := adjudicated_forgiveness_sacramental_and_ministerial_coherence
    witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody g
  have hdeg := adjudicated_forgiveness_deontic_trinitarian_and_ecclesial_integrity
    witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody
  have hb31 := adjudicated_inBriefBlock_B31_aligned
  have hzp := adjudicated_forgivenessOfSins_zero_pastoral_anchors
  have hiff := canonical_inBrief_iff_blindA
    witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody
  exact
    ⟨⟨hsac.1.2.1, hsac.2.1.1, hsac.2.1.2.1, hsac.2.1.2.2, hsac.2.2.2.2.1, hsac.2.2.2.2.2⟩,
     ⟨hdeg.1.1, hdeg.1.2.2, hdeg.2.2.1.1, hdeg.2.2.1.2.2.1⟩,
     ⟨hb31.2.2.2.2.2.2.2.1, hzp.1⟩,
     body_directly_entails_inBrief984 witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody,
     hiff.2.1⟩

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
Roundtrip verification of `blindA_withAuditEnrichment_implies_canonicalBody`: lifting
`toBlindADoctrine witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody` through
`blindAToCanonical` constructs an inhabited `CanonicalForgivenessOfSinsBody`.
-/
theorem witness_blindA_roundtrip_lifts_to_canonicalBody :
    CanonicalForgivenessOfSinsBody
      (blindAToCanonical
        (toBlindADoctrine witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody)) :=
  blindA_withAuditEnrichment_implies_canonicalBody
    (toBlindADoctrine witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody)
    ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩
    rfl
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1600 .. WIT-1602`, reserved `WIT-1600..1619`)
-/

/--
Constructive non-triviality witness proving multi-element separation across Trinitarian
hypostases, ecclesial communities, ministerial orders, sacrament kinds, valid vs.
invalid Penance configurations (`priest`/`bishop` vs. `deacon`/`layOrUnbaptized`),
forgiveness modes, apostolic reconciliation acts, and objective moral evaluations (`CCC 976..983`).
@non_trivial_witness id=WIT-1600 ccc_id=976 span=0..658 register=R2_SACRAMENTAL
-/
theorem witnessForgivenessOfSins_distinct_carriers_orders_and_configs :
    witnessForgivenessOfSinsModel.trinity.father ≠
      witnessForgivenessOfSinsModel.trinity.son ∧
    witnessForgivenessOfSinsModel.trinity.son ≠
      witnessForgivenessOfSinsModel.trinity.holySpirit ∧
    witnessForgivenessOfSinsModel.ecclesial.catholicChurch ≠
      witnessForgivenessOfSinsModel.ecclesial.separatedCommunity ∧
    witnessForgivenessOfSinsModel.priestMinister.role ≠
      witnessForgivenessOfSinsModel.bishopMinister.role ∧
    witnessForgivenessOfSinsModel.bishopMinister.role ≠
      witnessForgivenessOfSinsModel.deaconMinister.role ∧
    witnessForgivenessOfSinsModel.baptismCfg.sacrament ≠
      witnessForgivenessOfSinsModel.priestPenanceCfg.sacrament ∧
    witnessForgivenessOfSinsModel.priestPenanceCfg ≠
      witnessForgivenessOfSinsModel.deaconAttemptCfg ∧
    witnessForgivenessOfSinsModel.deaconAttemptCfg ≠
      witnessForgivenessOfSinsModel.layAttemptCfg ∧
    witnessForgivenessOfSinsModel.modeWitness .baptismFirstAndChief ≠
      witnessForgivenessOfSinsModel.modeWitness .penancePostBaptismalKeys ∧
    witnessForgivenessOfSinsModel.reconciliationActWitness .proclaimConversionAndForgiveness ≠
      witnessForgivenessOfSinsModel.reconciliationActWitness .reconcileViaKeysPower ∧
    witnessForgivenessOfSinsModel.resistingConcupiscenceAct.evaluateObjective ≠
      witnessForgivenessOfSinsModel.consentingToSinAct.evaluateObjective := by
  have hsac := adjudicated_forgiveness_sacramental_and_ministerial_coherence
    witnessForgivenessOfSinsModel witnessForgivenessOfSinsBody false
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro heq
    have hv := congrArg SacramentalConfig.isValid heq
    rw [hsac.2.2.1, hsac.2.2.2.2.1] at hv
    cases hv
  · intro heq
    have hr := congrArg (fun cfg : SacramentalConfig => cfg.minister.role) heq
    cases hr
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
Joint satisfiability and domain cardinality witness (`|DivineHypostasis| >= 2`,
`|Community| >= 2`, `|ForgivenessSacramentMode| >= 2`, distinct `MoralAct` species,
`adjForgivenessOfSinsNodes.length ≥ 2`) proving `CanonicalForgivenessOfSinsBody` and
`ForgivenessOfSinsInBriefPredicates` hold simultaneously.
@non_trivial_witness id=WIT-1601 ccc_id=981 span=0..776 register=R2_SACRAMENTAL
-/
theorem witnessForgivenessOfSins_joint_satisfiability_nontrivial :
    ∃ (h1 h2 : witnessForgivenessOfSinsModel.trinity.DivineHypostasis)
      (c1 c2 : witnessForgivenessOfSinsModel.ecclesial.Community)
      (m1 m2 : ForgivenessSacramentMode)
      (a1 a2 : MoralAct),
      h1 ≠ h2 ∧ c1 ≠ c2 ∧ m1 ≠ m2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjForgivenessOfSinsNodes.length ≥ 2 ∧
      CanonicalForgivenessOfSinsBody witnessForgivenessOfSinsModel ∧
      ForgivenessOfSinsInBriefPredicates witnessForgivenessOfSinsModel := by
  refine ⟨.son, .holySpirit, .catholicChurch, .separatedCommunity,
    .baptismFirstAndChief, .penancePostBaptismalKeys,
    witnessHonestRepentanceAct, witnessObstinateImpenitenceAct,
    canonicalHypostasis_distinct.2.1, ?_, ?_, ?_, rfl, rfl, ?_,
    witnessForgivenessOfSinsBody, witnessForgivenessOfSinsInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessHonestRepentanceAct.evaluateObjective =
        witnessObstinateImpenitenceAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B31_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Sacramental character asymmetry, valid vs. invalid Penance ministerial separation, and
zero-pastoral structural witness (`adjForgivenessOfSinsNodes.length ≥ 2`, distinct
sacrament kinds and character flags, distinct Penance ministerial configs, and empty
`PastoralAnchor` inhabitation across `976..987`).
@non_trivial_witness id=WIT-1602 ccc_id=977 span=0..375 register=R2_SACRAMENTAL
-/
theorem witnessForgivenessOfSins_sacramental_asymmetry_and_zero_pastoral :
    adjForgivenessOfSinsNodes.length ≥ 2 ∧
    witnessForgivenessOfSinsModel.baptismCfg ≠ witnessForgivenessOfSinsModel.priestPenanceCfg ∧
    witnessForgivenessOfSinsModel.priestPenanceCfg ≠
      witnessForgivenessOfSinsModel.bishopPenanceCfg ∧
    witnessForgivenessOfSinsModel.bishopPenanceCfg ≠
      witnessForgivenessOfSinsModel.deaconAttemptCfg ∧
    witnessForgivenessOfSinsModel.deaconAttemptCfg ≠
      witnessForgivenessOfSinsModel.layAttemptCfg ∧
    SacramentKind.baptism.hasCharacter ≠ SacramentKind.penance.hasCharacter ∧
    ForgivenessSacramentMode.penancePostBaptismalKeys ≠ .eucharistAndOtherSacraments ∧
    ApostolicReconciliationAct.impartBaptismalRemission ≠ .reconcileViaKeysPower ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjForgivenessOfSinsNodes → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, adjudicated_forgivenessOfSins_zero_pastoral_anchors.1⟩
  · rw [adjudicated_inBriefBlock_B31_aligned.2.2.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro heq
    have hs := congrArg SacramentalConfig.sacrament heq
    cases hs
  · intro heq
    have hr := congrArg (fun cfg : SacramentalConfig => cfg.minister.role) heq
    cases hr
  · intro heq
    have hr := congrArg (fun cfg : SacramentalConfig => cfg.minister.role) heq
    cases hr
  · intro heq
    have hr := congrArg (fun cfg : SacramentalConfig => cfg.minister.role) heq
    cases hr
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged & Boundary *In Brief* Countermodels (`IP-1600 .. IP-1603` Withheld)
Prove `CanonicalForgivenessOfSinsBody`, direct zero-bridge `InBrief984`, and all three
direct Body cores (`985_core, 986_core, 987_core`) hold while bridged `InBrief985`,
`InBrief986`, and `InBrief987` fail when `IP-1600 .. IP-1603` are withheld.
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
-/

/-- Partial unbridged countermodel withholding solely `IP-1600` (`CCC 985`). -/
def countermodelFS_Unbridged985 : CanonicalForgivenessOfSinsModel :=
  { witnessForgivenessOfSinsModel with
    baptismBestowsHolySpirit := False }

/-- `countermodelFS_Unbridged985` satisfies Body, `984`, `986`, and `987` while falsifying `InBrief985`. -/
theorem countermodel_forgivenessOfSins_985_isolated :
    CanonicalForgivenessOfSinsBody countermodelFS_Unbridged985 ∧
    InBrief984 countermodelFS_Unbridged985 ∧
    InBrief986 countermodelFS_Unbridged985 ∧
    InBrief987 countermodelFS_Unbridged985 ∧
    ¬ InBrief985 countermodelFS_Unbridged985 := by
  have hb : CanonicalForgivenessOfSinsBody countermodelFS_Unbridged985 :=
    { witnessForgivenessOfSinsBody with }
  refine ⟨hb,
    body_directly_entails_inBrief984 countermodelFS_Unbridged985 hb,
    body_entails_inBrief986 countermodelFS_Unbridged985 hb witnessIP1601 witnessIP1602,
    body_entails_inBrief987 countermodelFS_Unbridged985 hb witnessIP1603,
    ?_⟩
  intro h85
  exact h85.2.2.2.2.2

/-- Partial unbridged countermodel withholding `IP-1601` and `IP-1602` (`CCC 986`). -/
def countermodelFS_Unbridged986 : CanonicalForgivenessOfSinsModel :=
  { witnessForgivenessOfSinsModel with
    absolutionExercisedByBishopsAndPriests := False
    exercisedNormallyInPenance := False }

/-- `countermodelFS_Unbridged986` satisfies Body, `984`, `985`, and `987` while falsifying `InBrief986`. -/
theorem countermodel_forgivenessOfSins_986_isolated :
    CanonicalForgivenessOfSinsBody countermodelFS_Unbridged986 ∧
    InBrief984 countermodelFS_Unbridged986 ∧
    InBrief985 countermodelFS_Unbridged986 ∧
    InBrief987 countermodelFS_Unbridged986 ∧
    ¬ InBrief986 countermodelFS_Unbridged986 := by
  have hb : CanonicalForgivenessOfSinsBody countermodelFS_Unbridged986 :=
    { witnessForgivenessOfSinsBody with }
  refine ⟨hb,
    body_directly_entails_inBrief984 countermodelFS_Unbridged986 hb,
    body_entails_inBrief985 countermodelFS_Unbridged986 hb witnessIP1600,
    body_entails_inBrief987 countermodelFS_Unbridged986 hb witnessIP1603,
    ?_⟩
  intro h86
  exact h86.2.2.2.2.2.1

/-- Partial countermodel keeping `IP-1601` true while withholding `IP-1602`'s normal-channel clause. -/
def countermodelFS_Unbridged986_NormalOnly : CanonicalForgivenessOfSinsModel :=
  { witnessForgivenessOfSinsModel with
    exercisedNormallyInPenance := False }

/-- Proves `IP-1602` is independently uninhabitable on `countermodelFS_Unbridged986_NormalOnly`. -/
theorem countermodel_forgivenessOfSins_ip1602_uninhabitable :
    CanonicalForgivenessOfSinsBody countermodelFS_Unbridged986_NormalOnly ∧
    ¬ InBrief986 countermodelFS_Unbridged986_NormalOnly ∧
    ¬ IP1602_NormalPenanceChannelBridge
        countermodelFS_Unbridged986_NormalOnly.priestPenanceCfg
        countermodelFS_Unbridged986_NormalOnly.baptismNotSoleUseOfKeys
        countermodelFS_Unbridged986_NormalOnly.exercisedNormallyInPenance := by
  have hb : CanonicalForgivenessOfSinsBody countermodelFS_Unbridged986_NormalOnly :=
    { witnessForgivenessOfSinsBody with }
  have hc86 := body_directly_entails_inBrief986_core countermodelFS_Unbridged986_NormalOnly hb
  refine ⟨hb, (fun h86 => h86.2.2.2.2.2.2), fun hip2 => ?_⟩
  exact hip2.postBaptismalKeysToNormalPenanceChannel hc86.1 hc86.2.1 hc86.2.2.1

/-- Partial unbridged countermodel withholding solely `IP-1603` (`CCC 987`). -/
def countermodelFS_Unbridged987 : CanonicalForgivenessOfSinsModel :=
  { witnessForgivenessOfSinsModel with
    romanCatechismInstrumentsAndJustification := False }

/-- `countermodelFS_Unbridged987` satisfies Body, `984`, `985`, and `986` while falsifying `InBrief987`. -/
theorem countermodel_forgivenessOfSins_987_isolated :
    CanonicalForgivenessOfSinsBody countermodelFS_Unbridged987 ∧
    InBrief984 countermodelFS_Unbridged987 ∧
    InBrief985 countermodelFS_Unbridged987 ∧
    InBrief986 countermodelFS_Unbridged987 ∧
    ¬ InBrief987 countermodelFS_Unbridged987 := by
  have hb : CanonicalForgivenessOfSinsBody countermodelFS_Unbridged987 :=
    { witnessForgivenessOfSinsBody with }
  refine ⟨hb,
    body_directly_entails_inBrief984 countermodelFS_Unbridged987 hb,
    body_entails_inBrief985 countermodelFS_Unbridged987 hb witnessIP1600,
    body_entails_inBrief986 countermodelFS_Unbridged987 hb witnessIP1601 witnessIP1602,
    ?_⟩
  intro h87
  exact h87.2.2.2.2

/--
Boundary theorem: lifting `BlindA.Pillar1.ForgivenessOfSins.canonicalForgivenessOfSinsWitness`
via `blindAToCanonical` produces a valid `CanonicalForgivenessOfSinsBody` where zero-bridge
`InBrief984` holds yet `InBrief985`, `InBrief986`, and `InBrief987` remain falsified.
-/
theorem boundary_blindA_canonicalWitness_lifts_without_bridges :
    let L := blindAToCanonical
      FormalCCC.BlindA.Pillar1.ForgivenessOfSins.canonicalForgivenessOfSinsWitness
    CanonicalForgivenessOfSinsBody L ∧
    InBrief984 L ∧
    ¬ InBrief985 L ∧
    ¬ InBrief986 L ∧
    ¬ InBrief987 L := by
  intro L
  have hb : CanonicalForgivenessOfSinsBody L :=
    blindA_withAuditEnrichment_implies_canonicalBody
      FormalCCC.BlindA.Pillar1.ForgivenessOfSins.canonicalForgivenessOfSinsWitness
      ⟨rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩
      rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩
  refine ⟨hb, body_directly_entails_inBrief984 L hb, ?_, ?_, ?_⟩
  · intro h85; exact h85.2.2.2.2.2
  · intro h86; exact h86.2.2.2.2.2.1
  · intro h87; exact h87.2.2.2.2

/-- Master unbridged countermodel withholding all four bridge targets (`IP-1600 .. IP-1603`). -/
def countermodelFS_UnbridgedAll : CanonicalForgivenessOfSinsModel :=
  { witnessForgivenessOfSinsModel with
    baptismBestowsHolySpirit := False
    absolutionExercisedByBishopsAndPriests := False
    exercisedNormallyInPenance := False
    romanCatechismInstrumentsAndJustification := False }

/-- `countermodelFS_UnbridgedAll` still satisfies every Body law in `CanonicalForgivenessOfSinsBody`. -/
theorem countermodelFS_UnbridgedAll_satisfies_body :
    CanonicalForgivenessOfSinsBody countermodelFS_UnbridgedAll :=
  { witnessForgivenessOfSinsBody with }

/--
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Complete anti-smoothing separation: `countermodelFS_UnbridgedAll` satisfies
`CanonicalForgivenessOfSinsBody`, direct zero-bridge `InBrief984`, and all three
direct Body cores (`985_core, 986_core, 987_core`), while falsifying `InBrief985`,
`InBrief986`, `InBrief987`, and `ForgivenessOfSinsInBriefPredicates`.
-/
theorem countermodel_forgivenessOfSins_unbridged_inBrief_separation :
    CanonicalForgivenessOfSinsBody countermodelFS_UnbridgedAll ∧
    InBrief984 countermodelFS_UnbridgedAll ∧
    (countermodelFS_UnbridgedAll.baptismCfg.sacrament = .baptism ∧
     countermodelFS_UnbridgedAll.baptismCfg.isValid = true ∧
     countermodelFS_UnbridgedAll.baptismCfg.isFruitful = true ∧
     countermodelFS_UnbridgedAll.baptizedLife.isActive = true ∧
     countermodelFS_UnbridgedAll.baptizedLife.adoptedFilialStatus = true) ∧
    (countermodelFS_UnbridgedAll.priestPenanceCfg.sacrament = .penance ∧
     countermodelFS_UnbridgedAll.priestPenanceCfg.isValid = true ∧
     countermodelFS_UnbridgedAll.baptismNotSoleUseOfKeys ∧
     countermodelFS_UnbridgedAll.priestMinister.role = .priest ∧
     countermodelFS_UnbridgedAll.bishopMinister.role = .bishop) ∧
    (countermodelFS_UnbridgedAll.priestMinister.role = .priest ∧
     countermodelFS_UnbridgedAll.baptismCfg.isValid = true ∧
     countermodelFS_UnbridgedAll.priestPenanceCfg.isValid = true ∧
     countermodelFS_UnbridgedAll.godConfirmsFromAboveWhatPriestsDoBelow) ∧
    ¬ InBrief985 countermodelFS_UnbridgedAll ∧
    ¬ InBrief986 countermodelFS_UnbridgedAll ∧
    ¬ InBrief987 countermodelFS_UnbridgedAll ∧
    ¬ ForgivenessOfSinsInBriefPredicates countermodelFS_UnbridgedAll := by
  have hb := countermodelFS_UnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief984 countermodelFS_UnbridgedAll hb,
    body_directly_entails_inBrief985_core countermodelFS_UnbridgedAll hb,
    body_directly_entails_inBrief986_core countermodelFS_UnbridgedAll hb,
    body_directly_entails_inBrief987_core countermodelFS_UnbridgedAll hb,
    ?_, ?_, ?_, ?_⟩
  · intro h85; exact h85.2.2.2.2.2
  · intro h86; exact h86.2.2.2.2.2.1
  · intro h87; exact h87.2.2.2.2
  · intro hbun; exact hbun.ib985.2.2.2.2.2

/--
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Proves all four implicit bridge structures (`IP-1600 .. IP-1603`) are strictly
uninhabitable across the unbridged countermodels (`IP-1600, IP-1601, IP-1603` on
`countermodelFS_UnbridgedAll`, and `IP-1602` on `countermodelFS_Unbridged986_NormalOnly`).
-/
theorem countermodel_forgivenessOfSins_bridges_uninhabitable :
    ¬ IP1600_BaptismImpartsHolySpiritBridge
        countermodelFS_UnbridgedAll.baptismCfg
        countermodelFS_UnbridgedAll.baptizedLife
        countermodelFS_UnbridgedAll.baptismBestowsHolySpirit ∧
    ¬ IP1601_BishopsAndPriestsCollegialOrderBridge
        countermodelFS_UnbridgedAll.bishopMinister
        countermodelFS_UnbridgedAll.priestMinister
        countermodelFS_UnbridgedAll.ecclesial.foundation.builtOnTwelveApostles
        countermodelFS_UnbridgedAll.absolutionExercisedByBishopsAndPriests ∧
    ¬ IP1602_NormalPenanceChannelBridge
        countermodelFS_Unbridged986_NormalOnly.priestPenanceCfg
        countermodelFS_Unbridged986_NormalOnly.baptismNotSoleUseOfKeys
        countermodelFS_Unbridged986_NormalOnly.exercisedNormallyInPenance ∧
    ¬ IP1603_RomanCatechismInstrumentalCausalityBridge
        countermodelFS_UnbridgedAll.christPrimaryAuthor
        countermodelFS_UnbridgedAll.ministerInstrument
        countermodelFS_UnbridgedAll.baptismCfg
        countermodelFS_UnbridgedAll.priestPenanceCfg
        countermodelFS_UnbridgedAll.godConfirmsFromAboveWhatPriestsDoBelow
        countermodelFS_UnbridgedAll.romanCatechismInstrumentsAndJustification := by
  have hb := countermodelFS_UnbridgedAll_satisfies_body
  have hc85 := body_directly_entails_inBrief985_core countermodelFS_UnbridgedAll hb
  have hc86 := body_directly_entails_inBrief986_core countermodelFS_UnbridgedAll hb
  have hc87 := body_directly_entails_inBrief987_core countermodelFS_UnbridgedAll hb
  rcases hb.creedalApostolicAndMinisterialOrder with
    ⟨_, _, _, _, _, _, hap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprim, _, hsust, heff, _, _, _⟩
  refine ⟨?_, ?_, countermodel_forgivenessOfSins_ip1602_uninhabitable.2.2, ?_⟩
  · intro hip0
    exact hip0.paschalBaptismToSpiritBestowal hc85.1 hc85.2.1 hc85.2.2.2.1
  · intro hip1
    exact hip1.apostolicOrderToBishopPriestPairing hc86.2.2.2.2 hc86.2.2.2.1 hap
  · intro hip3
    exact hip3.divineConfirmationToInstrumentalCausality
      hprim hsust heff hc87.2.1 hc87.2.2.1 hc87.2.2.2

end FormalCCC.Models.Pillar1.ForgivenessOfSins
