import FormalCCC.Kernel

/-!
# Shared Canonical Catholic Universe (`Ω₀`)

Single concrete shared universe unifying Pillars 1–4 under Tightened Option B:

1. **Ontological Singletons** (`trinity`, `creator`, `creature`, `analogical`,
   `primaryCausality`, `secondaryCausality`, `creationGoodness`, `privatio`,
   `humanNature`, `originalSin`, `hypostaticUnion`, `ecclesial`, `eschatology`,
   `grace`, `life`, `freedom`, `postFallFreedom`, `cooperation`, `conscience`)
   with exact `rfl` cross-singleton coherence equalities.
2. **Unified `PrivatioBoni` Carrier (`CanonicalCreatedBeing`, 8 constructors)**
   reconciling angelic, immaculate, unfallen, contracted-fallen (`fallenAdamNature`),
   personally-defected (`fallenHumanAgent`), and non-free physical creatures on a
   single anti-Manichaean ontology (CCC 299, 309–314, 385, 391, 404, 411, 760).
3. **Identity vs. Lifecycle Separation (`CanonicalPerson`)** pairing immutable
   `CanonicalPersonId` (11 constructors) with mutable `CanonicalSoulStage`
   (12 constructors), equipped with `personLedger` and identity-preserving
   transitions `stepSacrament` and `stepAct` (proving `(step* p x).id = p.id`
   by `rfl`) so static pre-sacramental and post-sacramental predicates never collide
   (CCC 1128, 1246–1261, 1272).
4. **Unified Moral Action Carrier (`CanonicalAct`, 22 constructors)** with
   `toKernelAct` and synchronized `actLedger` covering all nine
   `MoralityOfHumanActs` exemplars plus Pillar 1 action exemplars from
   `BelieveInOneGod`, `HeavenAndEarth`, `CreationOfMan`, and
   `TheFall_OriginalSin` (CCC 1749–1756, 1793, 2263).
5. **Unified Sacramental Event Carrier (`CanonicalSacramentEvent`, 8 constructors)**
   with `toSacramentalConfig` covering all six `Baptism` configurations,
   `infantBaptismInGrace`, and `baptismWithVaingloryEvent` linked directly to
   `(toKernelAct .baptismWithVainglory).intention.voluntary` (CCC 1239–1256, 1272).
6. **Non-Triviality Witnesses** proving multi-element separation across persons,
   lifecycle stages, created beings, acts, sacrament events, and divine hypostases.
-/

namespace FormalCCC.Models.CanonicalUniverse

open FormalCCC.Kernel

/-! ## Section 1: Unified Ontological Carriers & Singletons -/

/-- The three external Trinitarian operations in salvation history (CCC 258). -/
inductive CanonicalOperationAdExtra where
  | creation
  | redemption
  | sanctification
  deriving DecidableEq, Repr, BEq

/-- Origin opposition (`relatio oppositionis`) between distinct divine Hypostases (CCC 255). -/
def canonicalOpposedByOrigin (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem canonicalOpposedByOrigin_refl_false (h : CanonicalDivineHypostasis) :
    ¬ canonicalOpposedByOrigin h h := by
  cases h <;>
    simp [canonicalOpposedByOrigin, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem canonicalOpposedByOrigin_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : canonicalOpposedByOrigin h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [canonicalOpposedByOrigin, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Unified 1-Ousia / 3-Hypostasis Trinitarian ontology (CCC 252–258). -/
def canonicalTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := CanonicalOperationAdExtra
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
  opposedByOrigin := canonicalOpposedByOrigin
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (canonicalOpposedByOrigin_refl_false h1)
    · exact ⟨Or.inr (canonicalOpposedByOrigin_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Infinite, simple, eternal Creator domain profile (CCC 41–43, 290, 300). -/
def canonicalCreator : CreatorDomain :=
  { label := "TriuneCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite, composite, temporal, sex-differentiated, fallible human creature profile (CCC 41–43, 362–367). -/
def canonicalCreature : CreatureDomain :=
  { label := "HumanCreature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Secondary finite creature profile providing a distinct second creature entity (CCC 328, 330). -/
def canonicalSecondCreature : CreatureDomain :=
  { label := "CreatedAngel"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := false
    isFallible := true }

/-- Creator entity witness inside `canonicalAnalogical.Entity`. -/
def canonicalCreatorSubject : DomainSubject := .divine canonicalCreator

/-- Primary created human entity witness inside `canonicalAnalogical.Entity`. -/
def canonicalCreatureSubject : DomainSubject := .creature canonicalCreature

/-- Distinct secondary created entity witness inside `canonicalAnalogical.Entity`. -/
def canonicalSecondCreatureSubject : DomainSubject := .creature canonicalSecondCreature

/--
Domain-separated analogical predication system over `DomainSubject` (CCC 41–43).
Sets `analogicallyGood` to hold universally and `finiteSpatiotemporal` to hold
precisely on non-creator entities.
-/
def canonicalAnalogical : AnalogicalPredicationSystem where
  Entity := DomainSubject
  isCreator := fun x => ∃ c, x = .divine c
  isCreature := fun x => ∃ cr, x = .creature cr
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun x => ¬ (∃ c, x = .divine c)
  creatorCreatureDisjoint := fun _ h => by
    rcases h with ⟨⟨_, hc⟩, ⟨_, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun _ hx hfin => hfin hx
  creatureFiniteWhenGood := fun _ hx _ => by
    rcases hx with ⟨_, rfl⟩
    rintro ⟨_, h⟩
    cases h
  maiorDissimilitudoHolds := fun _ _ hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

/-- Transcendent primary divine causality sustained *ex nihilo* (CCC 290, 301–308). -/
def canonicalPrimaryCausality : PrimaryCausality :=
  { creator := canonicalCreator
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

/-- Genuine created secondary causality sustained by Primary Causality (CCC 306–308). -/
def canonicalSecondaryCausality : SecondaryCausality :=
  { createdAgent := canonicalCreature
    sustainedByPrimary := true
    genuineCreatedEfficacy := true
    autonomousWithinCreatedOrder := true }

/-- Canonical goodness of the created order ordered by divine wisdom (CCC 299, 310). -/
def canonicalCreationGoodness : CreationGoodness :=
  { primaryCause := canonicalPrimaryCausality
    creatureNature := canonicalCreature
    orderedByDivineWisdom := true
    everyCreatedNatureGood := true
    inStateOfJourneying := true
    permitsFreeConsentAndTrial := true }

/--
Unified 8-constructor carrier for `privatio : PrivatioBoni`, reconciling angelic,
immaculate, unfallen, contracted-fallen (`fallenAdamNature`), personally-defected
(`fallenHumanAgent`), and non-free physical creatures (CCC 299, 309–314, 385, 391, 404, 760).
-/
inductive CanonicalCreatedBeing where
  | faithfulAngel
  | fallenSatan
  | immaculateMary
  | unfallenHumanNature
  | fallenAdamNature
  | fallenHumanAgent
  | nonFreePhysicalIntact
  | physicallyImpairedCreature
  deriving DecidableEq, Repr, BEq

/-- Unified anti-Manichaean `PrivatioBoni` ontology (CCC 299, 309–314, 385, 404, 760). -/
def canonicalPrivatioBoni : PrivatioBoni where
  Being := CanonicalCreatedBeing
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b =>
    b = .faithfulAngel ∨ b = .immaculateMary ∨
    b = .unfallenHumanNature ∨ b = .nonFreePhysicalIntact
  suffersPrivation := fun b =>
    b = .fallenSatan ∨ b = .fallenAdamNature ∨
    b = .fallenHumanAgent ∨ b = .physicallyImpairedCreature
  isFreeCreature := fun b =>
    match b with
    | .nonFreePhysicalIntact | .physicallyImpairedCreature => False
    | _ => True
  defectedFreedom := fun b => b = .fallenSatan ∨ b = .fallenHumanAgent
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hpriv =>
    ⟨trivial, fun hperf => by
      rcases hpriv with h | h | h | h <;> subst h <;>
        rcases hperf with p | p | p | p <;> cases p⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => by
    rcases hdef with h | h
    · exact ⟨trivial, Or.inl h⟩
    · exact ⟨trivial, Or.inr (Or.inr (Or.inl h))⟩
  godNeverAuthorsMoralEvil := rfl

/-- Canonical composite hylomorphic human nature (CCC 362–367). -/
def canonicalHumanNature : CompositeHumanNature :=
  { creatureProfile := canonicalCreature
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

/-- Analogical transmission record for contracted original sin (CCC 404–405). -/
def canonicalOriginalSin : OriginalSinTransmission :=
  { humanNature := canonicalHumanNature
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

/-- Canonical divine nature specification of the eternal Son (CCC 465, 469, 479). -/
def canonicalDivineNatureSpec : DivineNature :=
  { creator := canonicalCreator
    consubstantialWithFather := true
    uncreatedAndImpassible := true }

/-- Canonical human nature specification assumed by the Logos (CCC 463, 467, 470–471). -/
def canonicalHumanNatureSpec : HumanNature :=
  { composition := canonicalHumanNature
    assumedRationalSoul := true
    trueCorporealFlesh := true
    likeUsExceptSin := true }

/-- Canonical Chalcedonian and Dyothelite hypostatic union (CCC 464–483). -/
def canonicalHypostaticUnion : HypostaticUnion where
  trinity := canonicalTrinity
  divineSpec := canonicalDivineNatureSpec
  humanSpec := canonicalHumanNatureSpec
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

/-- Two-element community carrier for `EcclesialCommunion` (CCC 816, 819, 870). -/
inductive CanonicalCommunity where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Canonical ecclesial communion profile encoding *subsistit in* (CCC 811–870). -/
def canonicalEcclesial : EcclesialCommunion where
  Community := CanonicalCommunity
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

/-- Canonical eschatological judgment profile (CCC 1021–1060). -/
def canonicalEschatology : EschatologicalJudgment where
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

/-- Gratuitous sanctifying and actual grace gift (CCC 1996). -/
def canonicalGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

/-- Active organism of Christian supernatural life (CCC 1266, 1996). -/
def canonicalLife : SupernaturalLife :=
  { grace := canonicalGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/-- Authentic rational freedom cooperating with grace (CCC 396, 1731). -/
def canonicalFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

/-- Authentic wounded post-fall freedom not cooperating with grace (CCC 387, 397, 407). -/
def canonicalPostFallFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := false
    coercedOrCompelled := false }

/-- Cross-pillar cooperation between gratuitous grace and free consent (CCC 1996, 2001–2002). -/
def canonicalCooperation : GraceFreeWillCooperation :=
  { grace := canonicalGrace
    freedom := canonicalFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

/-- Attuned conscience judgment recognizing objective moral order (CCC 1776). -/
def canonicalConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

/-! ## Section 2: Unified Moral Action Carrier (`CanonicalAct`, 22 Constructors) -/

/--
Unified 22-constructor human-action carrier covering all 9 `MoralityOfHumanActs`
acts plus Pillar 1 exemplars from `BelieveInOneGod` (2), `HeavenAndEarth` (2),
`CreationOfMan` (6), and `TheFall_OriginalSin` (3) (CCC 1749–1756, 1793, 2263).
-/
inductive CanonicalAct where
  -- MoralityOfHumanActs (9)
  | goodAlmsgiving
  | disorderedObjectGoodEnd
  | goodObjectBadSecondaryEnd
  | theftUnderDuress
  | theftUnderInvincibleIgnorance
  | baptismWithVainglory
  | legitimateDefense
  | calumnyAct
  | nonDeliberateReflex
  -- BelieveInOneGod (2)
  | monotheisticOrderAct
  | idolatrousSubstitutionAct
  -- HeavenAndEarth (2)
  | respectfulStewardshipAct
  | disorderedExploitationAct
  -- CreationOfMan (6)
  | solidarityAct
  | exclusionaryDiscriminationAct
  | bodyHonorAct
  | bodyDespisingAct
  | stewardshipAct
  | arbitraryDominationAct
  -- TheFall_OriginalSin (3)
  | primalDisobedienceAct
  | subsequentPersonalSinAct
  | spiritualCombatCharityAct
  deriving DecidableEq, Repr, BEq

private def mkGoodEnd (lbl : String) : IntentionEnd :=
  { targetLabel := lbl
    conformsToTrueGood := true
    orderedToUltimateEnd := true
    isIntrinsicallyEvil := false }

private def mkDisorderedEnd (lbl : String) (intrinsic : Bool) : IntentionEnd :=
  { targetLabel := lbl
    conformsToTrueGood := false
    orderedToUltimateEnd := false
    isIntrinsicallyEvil := intrinsic }

private def mkGoodObject (lbl : String) : MoralObject :=
  { objectLabel := lbl
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def mkDisorderedObject (lbl : String) (intrinsic : Bool) : MoralObject :=
  { objectLabel := lbl
    conformsToTrueGood := false
    intrinsicallyEvil := intrinsic
    intrinsicallyDisordered := true }

private def circFittingContext : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "ordinaryNeed"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def circGoodConsequence : MoralCircumstance :=
  { kind := .consequence
    circumstanceLabel := "beneficialOutcome"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def circGraveDuress : MoralCircumstance :=
  { kind := .pressureOrDuress
    circumstanceLabel := "graveFearOrDuress"
    isFitting := false
    hasGoodConsequence := false
    responsibilityModifier := .diminished }

private def circPrimordialProbation : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "primordialProbation"
    isFitting := false
    hasGoodConsequence := false
    responsibilityModifier := .none }

private def circPersonalMoralTrial : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "personalMoralTrial"
    isFitting := false
    hasGoodConsequence := false
    responsibilityModifier := .none }

private def circCostlyGraceStruggle : MoralCircumstance :=
  { kind := .context
    circumstanceLabel := "costlyGraceStruggle"
    isFitting := true
    hasGoodConsequence := true
    responsibilityModifier := .none }

private def conscienceAttuned : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def conscienceInvincibleIgnorance : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := true
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def conscienceCulpablyUnattuned : ConscienceJudgment :=
  { attunedToObjectiveOrder := false
    invincibleIgnorance := false
    culpableNegligence := true
    followsJudgmentInGoodFaith := false }

/--
Canonical embedding from `CanonicalAct` into `Kernel.MoralAct` (CCC 1749–1756).
Every cluster model over `Ω₀` factors its `MoralAct` fields through `toKernelAct`
by `rfl`.
-/
def toKernelAct : CanonicalAct → MoralAct
  | .goodAlmsgiving =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "almsgiving"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .disorderedObjectGoodEnd =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkDisorderedObject "theft" false
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .goodObjectBadSecondaryEnd =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkGoodObject "almsgiving"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := [mkDisorderedEnd "vainglory" false]
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .theftUnderDuress =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkDisorderedObject "theft" false
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circGraveDuress] }
  | .theftUnderInvincibleIgnorance =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceInvincibleIgnorance
        object := mkDisorderedObject "theft" false
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .baptismWithVainglory =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkGoodObject "baptismalMinistry"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "ecclesialSacrament"
                secondaryEnds := [mkDisorderedEnd "vainglory" false]
                directedToEcclesialAct := true } }
        circumstances := [circFittingContext] }
  | .legitimateDefense =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "legitimateDefense"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .calumnyAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkDisorderedObject "calumny" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "malice" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .nonDeliberateReflex =>
      { isDeliberate := false
        followedConscienceJudgment := false
        conscience := conscienceAttuned
        object := mkGoodObject "almsgiving"
        intention :=
          { voluntary :=
              { isDeliberate := false
                primaryEnd := mkGoodEnd "helpNeighbor"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
  | .monotheisticOrderAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "monotheisticWorshipAndOrder"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "worshipOneGod"
                secondaryEnds := []
                directedToEcclesialAct := true } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .idolatrousSubstitutionAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "idolatrousSubstitution" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "creatureIdolatry" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .respectfulStewardshipAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "respectfulStewardship"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "honorCreatorOrder"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .disorderedExploitationAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "disorderedExploitation" false
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "selfishExtraction" false
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .solidarityAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "humanSolidarity"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "promoteCommonGood"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .exclusionaryDiscriminationAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "exclusionaryDiscrimination" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "denyEqualDignity" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .bodyHonorAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "honorHumanBody"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "respectBodilyTemple"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .bodyDespisingAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "despiseHumanBody" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "contemnMaterialBody" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .stewardshipAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "createdWorldStewardship"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "careForCreation"
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext, circGoodConsequence] }
  | .arbitraryDominationAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "arbitraryDomination" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "unjustDominion" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circFittingContext] }
  | .primalDisobedienceAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "primalDisobedienceAndDistrust" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "likenessApartFromGod" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circPrimordialProbation] }
  | .subsequentPersonalSinAct =>
      { isDeliberate := true
        followedConscienceJudgment := false
        conscience := conscienceCulpablyUnattuned
        object := mkDisorderedObject "subsequentDisobedientAct" true
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkDisorderedEnd "createdSelfWillOverGod" true
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [circPersonalMoralTrial] }
  | .spiritualCombatCharityAct =>
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience := conscienceAttuned
        object := mkGoodObject "gracedSpiritualCombat"
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd := mkGoodEnd "innerIntegrityInChrist"
                secondaryEnds := []
                directedToEcclesialAct := true } }
        circumstances := [circCostlyGraceStruggle] }

/-- Derived double-effect boundary for a `CanonicalAct` (CCC 1753, 2263). -/
def canonicalDoubleEffectBoundary (a : CanonicalAct) : DoubleEffectBoundary :=
  let ka := toKernelAct a
  { chosenObjectGoodOrNeutral := ka.object.isGood
    evilEffectUnintendedSideEffect := ka.allCircumstancesFitting
    goodEffectNotViaEvilMeans := !ka.object.isIntrinsicallyDisordered
    proportionatelyGraveReason := ka.intention.isGood }

/-- Synchronized moral-action ledger derived strictly from `toKernelAct`. -/
structure CanonicalActLedger where
  isDeliberate : Bool
  objectiveMorality : ObjectiveMorality
  subjectiveCulpability : SubjectiveCulpability
  isIntegralGood : Bool
  satisfiesChurchIntention : Bool
  doubleEffect : DoubleEffectBoundary
  deriving DecidableEq, Repr, BEq

/-- Compute the synchronized `CanonicalActLedger` for any `CanonicalAct`. -/
def actLedger (a : CanonicalAct) : CanonicalActLedger :=
  let ka := toKernelAct a
  { isDeliberate := ka.isDeliberate
    objectiveMorality := ka.evaluateObjective
    subjectiveCulpability := ka.evaluateSubjectiveCulpability
    isIntegralGood := ka.isIntegralGood
    satisfiesChurchIntention := ka.intention.voluntary.satisfiesChurchIntention
    doubleEffect := canonicalDoubleEffectBoundary a }

/-- Minister's vainglorious baptism is personally objectively evil (CCC 1753, 1755). -/
theorem baptismWithVainglory_is_morallyEvil :
    (toKernelAct .baptismWithVainglory).evaluateObjective = .morallyEvil := rfl

/-- Minister's vainglorious baptism still satisfies ecclesial ministerial intention (CCC 1256, 1752). -/
theorem baptismWithVainglory_satisfies_churchIntention :
    (toKernelAct .baptismWithVainglory).intention.voluntary.satisfiesChurchIntention = true := rfl

/-- Primal disobedience is objectively morally evil (CCC 397–398, 1755). -/
theorem primalDisobedienceAct_is_morallyEvil :
    (toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil := rfl

/-! ## Section 3: Unified Sacramental Event Carrier (`CanonicalSacramentEvent`, 8 Constructors) -/

/--
Unified 8-constructor sacramental-event carrier covering all 6 `Baptism`
configurations plus `infantBaptismInGrace` and `baptismWithVaingloryEvent`
(CCC 1239–1256, 1272).
-/
inductive CanonicalSacramentEvent where
  | validLicitFruitfulAdultBaptism
  | validIllicitUnfruitfulBaptism
  | validLicitUnfruitfulBaptism
  | invalidRepeatBaptism
  | emergencyLayValidBaptism
  | invalidNonTrinitarianBaptism
  | infantBaptismInGrace
  | baptismWithVaingloryEvent
  deriving DecidableEq, Repr, BEq

private def standardBaptismIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd := mkGoodEnd "baptismalRegeneration"
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def mkBaptismConfig
    (physicalSign : String)
    (trinitarianInvocation : Bool)
    (minister : SacramentalMinister)
    (intention : MinisterialIntention)
    (eligibleRecipient hasProxy freeOfObstacle openToGrace : Bool)
    (context : EcclesialContext) : SacramentalConfig :=
  { sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := physicalSign }
    form :=
      { kind := .baptism
        isProperForm := trinitarianInvocation
        trinitarianInvocation := trinitarianInvocation }
    minister := minister
    intention := intention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := eligibleRecipient
        hasFaithOrEcclesialProxy := hasProxy
        freeOfMoralObstacle := freeOfObstacle
        openToGrace := openToGrace }
    context := context }

/--
Canonical embedding from `CanonicalSacramentEvent` into `Kernel.SacramentalConfig`.
In `baptismWithVaingloryEvent`, `intention.voluntary` equals
`(toKernelAct .baptismWithVainglory).intention.voluntary` definitionally.
-/
def toSacramentalConfig : CanonicalSacramentEvent → SacramentalConfig
  | .validLicitFruitfulAdultBaptism =>
      mkBaptismConfig "water" true
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        standardBaptismIntention true true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  | .validIllicitUnfruitfulBaptism =>
      mkBaptismConfig "water" true
        { role := .deacon, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := false }
        standardBaptismIntention true true false false
        { isEmergencyNecessity := false, followsLiturgicalNorms := false }
  | .validLicitUnfruitfulBaptism =>
      mkBaptismConfig "water" true
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        standardBaptismIntention true true false false
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  | .invalidRepeatBaptism =>
      mkBaptismConfig "water" true
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        standardBaptismIntention false true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  | .emergencyLayValidBaptism =>
      mkBaptismConfig "water" true
        { role := .layOrUnbaptized, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        standardBaptismIntention true true true true
        { isEmergencyNecessity := true, followsLiturgicalNorms := true }
  | .invalidNonTrinitarianBaptism =>
      mkBaptismConfig "water" false
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        standardBaptismIntention true true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  | .infantBaptismInGrace =>
      mkBaptismConfig "water" true
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        { voluntary :=
            { isDeliberate := true
              primaryEnd := mkGoodEnd "baptismalRemissionOfOriginalSin"
              secondaryEnds := []
              directedToEcclesialAct := true }
          toDoWhatChurchDoes := true }
        true true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  | .baptismWithVaingloryEvent =>
      mkBaptismConfig "water" true
        { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        { voluntary := (toKernelAct .baptismWithVainglory).intention.voluntary
          toDoWhatChurchDoes := true }
        true true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }

/--
*Ex opere operato* verification for `baptismWithVaingloryEvent` (CCC 1128, 1256, 1272):
valid, licit, and fruitful with indelible non-repeatable character despite the
minister's vainglorious secondary end and lack of personal state of grace.
-/
theorem baptismWithVaingloryEvent_outcome :
    let out := evaluateSacrament (toSacramentalConfig .baptismWithVaingloryEvent)
    out.isValid = true ∧
    out.isLicit = true ∧
    out.isFruitful = true ∧
    out.character.imprintsCharacter = true ∧
    out.character.indelible = true ∧
    out.character.nonRepeatable = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Identity-vs-Lifecycle `CanonicalPerson`, `personLedger`, & Transitions -/

/-- Persistent personal identity separated cleanly from mutable lifecycle state. -/
inductive CanonicalPersonId where
  | infantCandidate
  | adultConvert
  | lapsedAdult
  | separatedChristian
  | catechumen
  | deceasedCatechumenId
  | martyrWitness
  | sincereSeeker
  | unbaptizedInfant
  | parishPriest
  | unworthyPriest
  deriving DecidableEq, Repr, BEq

/-- Mutable pre/post-sacramental, moral, and eschatological soul stage (12 stages). -/
inductive CanonicalSoulStage where
  | preBaptismOriginalSin
  | baptizedInGrace
  | baptizedMortalSinCharacterIntact
  | reconciledPostPenance
  | catechumenDesire
  | martyrdomOfBlood
  | invincibleIgnoranceGoodFaith
  | deceasedUnbaptizedInfantMercy
  | ordainedMinisterInGrace
  | unworthyOrdainedMinister
  | beatificVision
  | deceasedCatechumenDesire
  deriving DecidableEq, Repr, BEq

/-- Product type cleanly decoupling persistent `id` from mutable `stage`. -/
structure CanonicalPerson where
  id : CanonicalPersonId
  stage : CanonicalSoulStage
  deriving DecidableEq, Repr, BEq

/--
Role/stage coherence predicate distinguishing doctrinally admissible
`CanonicalPersonId × CanonicalSoulStage` pairings from unconstrained Cartesian
outliers (e.g., `⟨.infantCandidate, .ordainedMinisterInGrace⟩` or non-child IDs
paired with `.deceasedUnbaptizedInfantMercy`).
-/
def CanonicalPerson.isWellFormed (p : CanonicalPerson) : Bool :=
  match p.id, p.stage with
  | .infantCandidate, .preBaptismOriginalSin
  | .infantCandidate, .baptizedInGrace
  | .infantCandidate, .baptizedMortalSinCharacterIntact
  | .infantCandidate, .reconciledPostPenance
  | .infantCandidate, .deceasedUnbaptizedInfantMercy
  | .infantCandidate, .beatificVision => true
  | .unbaptizedInfant, .preBaptismOriginalSin
  | .unbaptizedInfant, .baptizedInGrace
  | .unbaptizedInfant, .deceasedUnbaptizedInfantMercy
  | .unbaptizedInfant, .beatificVision => true
  | .adultConvert, .preBaptismOriginalSin
  | .adultConvert, .catechumenDesire
  | .adultConvert, .baptizedInGrace
  | .adultConvert, .baptizedMortalSinCharacterIntact
  | .adultConvert, .reconciledPostPenance
  | .adultConvert, .beatificVision => true
  | .lapsedAdult, .preBaptismOriginalSin
  | .lapsedAdult, .catechumenDesire
  | .lapsedAdult, .baptizedInGrace
  | .lapsedAdult, .baptizedMortalSinCharacterIntact
  | .lapsedAdult, .reconciledPostPenance
  | .lapsedAdult, .beatificVision => true
  | .separatedChristian, .preBaptismOriginalSin
  | .separatedChristian, .catechumenDesire
  | .separatedChristian, .baptizedInGrace
  | .separatedChristian, .baptizedMortalSinCharacterIntact
  | .separatedChristian, .reconciledPostPenance
  | .separatedChristian, .beatificVision => true
  | .catechumen, .preBaptismOriginalSin
  | .catechumen, .catechumenDesire
  | .catechumen, .baptizedInGrace
  | .catechumen, .baptizedMortalSinCharacterIntact
  | .catechumen, .reconciledPostPenance
  | .catechumen, .deceasedCatechumenDesire
  | .catechumen, .beatificVision => true
  | .deceasedCatechumenId, .deceasedCatechumenDesire => true
  | .martyrWitness, .preBaptismOriginalSin
  | .martyrWitness, .catechumenDesire
  | .martyrWitness, .baptizedInGrace
  | .martyrWitness, .martyrdomOfBlood
  | .martyrWitness, .beatificVision => true
  | .sincereSeeker, .preBaptismOriginalSin
  | .sincereSeeker, .catechumenDesire
  | .sincereSeeker, .invincibleIgnoranceGoodFaith
  | .sincereSeeker, .baptizedInGrace
  | .sincereSeeker, .baptizedMortalSinCharacterIntact
  | .sincereSeeker, .reconciledPostPenance
  | .sincereSeeker, .beatificVision => true
  | .parishPriest, .ordainedMinisterInGrace
  | .parishPriest, .unworthyOrdainedMinister
  | .parishPriest, .beatificVision => true
  | .unworthyPriest, .ordainedMinisterInGrace
  | .unworthyPriest, .unworthyOrdainedMinister
  | .unworthyPriest, .beatificVision => true
  | _, _ => false

/-- Visible and sacramental ecclesial communion classification (CCC 1249, 1271). -/
inductive CanonicalCommunionStatus where
  | fullCatholicCommunion
  | imperfectBaptismalCommunion
  | catechumenHouseholdUnion
  | outsideVisibleCommunion
  deriving DecidableEq, Repr, BEq

/-- Ledger separating immutable identity attributes from mutable stage attributes. -/
structure CanonicalPersonLedger where
  -- Immutable identity-derived properties (from `p.id`)
  isChild : Bool
  isSeparatedOrigin : Bool
  gospelProclaimedAndCouldAsk : Bool
  -- Mutable lifecycle properties (from `p.stage`)
  isLiving : Bool
  isBaptized : Bool
  hasSanctifyingGrace : Bool
  hasIndelibleBaptismalCharacter : Bool
  isCatechumen : Bool
  catechumenDiedBeforeBaptism : Bool
  sufferedDeathForFaithUnbaptized : Bool
  ignorantOfGospelSeeksTruth : Bool
  childDiedWithoutBaptism : Bool
  canBeSaved : Bool
  -- Derived relational/status projections
  communionStatus : CanonicalCommunionStatus
  bornWithFallenNatureAndOriginalSin : Bool
  deriving DecidableEq, Repr, BEq

private def idIsChild : CanonicalPersonId → Bool
  | .infantCandidate | .unbaptizedInfant => true
  | _ => false

private def idIsSeparatedOrigin : CanonicalPersonId → Bool
  | .separatedChristian => true
  | _ => false

private def idGospelProclaimedAndCouldAsk : CanonicalPersonId → Bool
  | .adultConvert | .lapsedAdult | .separatedChristian | .catechumen | .deceasedCatechumenId => true
  | _ => false

private def stageIsLiving : CanonicalSoulStage → Bool
  | .martyrdomOfBlood | .deceasedCatechumenDesire | .deceasedUnbaptizedInfantMercy | .beatificVision => false
  | _ => true

private def stageIsBaptized : CanonicalSoulStage → Bool
  | .baptizedInGrace | .baptizedMortalSinCharacterIntact | .reconciledPostPenance
  | .ordainedMinisterInGrace | .unworthyOrdainedMinister | .beatificVision => true
  | _ => false

private def stageHasSanctifyingGrace : CanonicalSoulStage → Bool
  | .baptizedInGrace | .reconciledPostPenance | .ordainedMinisterInGrace | .beatificVision => true
  | _ => false

private def stageIsCatechumen : CanonicalSoulStage → Bool
  | .catechumenDesire | .deceasedCatechumenDesire => true
  | _ => false

private def stageCanBeSaved : CanonicalSoulStage → Bool
  | .baptizedInGrace | .reconciledPostPenance | .ordainedMinisterInGrace | .beatificVision
  | .martyrdomOfBlood | .catechumenDesire | .deceasedCatechumenDesire
  | .invincibleIgnoranceGoodFaith => true
  | _ => false

/--
Canonical ledger mapping every `CanonicalPerson` to immutable identity fields
(read strictly from `p.id`) and mutable lifecycle fields (read strictly from
`p.stage`), preventing static/dynamic collisions across sacramental transitions.
-/
def personLedger (p : CanonicalPerson) : CanonicalPersonLedger :=
  let child := idIsChild p.id
  let sep := idIsSeparatedOrigin p.id
  let bap := stageIsBaptized p.stage
  let cat := stageIsCatechumen p.stage
  let comm : CanonicalCommunionStatus :=
    if bap then
      if sep then .imperfectBaptismalCommunion else .fullCatholicCommunion
    else if cat then
      .catechumenHouseholdUnion
    else
      .outsideVisibleCommunion
  { isChild := child
    isSeparatedOrigin := sep
    gospelProclaimedAndCouldAsk := idGospelProclaimedAndCouldAsk p.id
    isLiving := stageIsLiving p.stage
    isBaptized := bap
    hasSanctifyingGrace := stageHasSanctifyingGrace p.stage
    hasIndelibleBaptismalCharacter := bap
    isCatechumen := cat
    catechumenDiedBeforeBaptism := p.stage == .deceasedCatechumenDesire
    sufferedDeathForFaithUnbaptized := p.stage == .martyrdomOfBlood
    ignorantOfGospelSeeksTruth := p.stage == .invincibleIgnoranceGoodFaith
    childDiedWithoutBaptism := p.stage == .deceasedUnbaptizedInfantMercy
    canBeSaved := stageCanBeSaved p.stage
    communionStatus := comm
    bornWithFallenNatureAndOriginalSin := p.stage == .preBaptismOriginalSin }

/--
Identity-preserving sacramental transition operator (`stepSacrament`).
Under valid fruitful Baptism (including `.baptismWithVaingloryEvent`), an
eligible candidate transitions to `.baptizedInGrace` *ex opere operato*.
-/
def stepSacrament (p : CanonicalPerson) (ev : CanonicalSacramentEvent) : CanonicalPerson :=
  { id := p.id
    stage :=
      match ev, p.stage with
      | .baptismWithVaingloryEvent, .preBaptismOriginalSin => .baptizedInGrace
      | .baptismWithVaingloryEvent, .catechumenDesire => .baptizedInGrace
      | .baptismWithVaingloryEvent, .invincibleIgnoranceGoodFaith => .baptizedInGrace
      | .infantBaptismInGrace, .preBaptismOriginalSin => .baptizedInGrace
      | .validLicitFruitfulAdultBaptism, .preBaptismOriginalSin => .baptizedInGrace
      | .validLicitFruitfulAdultBaptism, .catechumenDesire => .baptizedInGrace
      | .validLicitFruitfulAdultBaptism, .invincibleIgnoranceGoodFaith => .baptizedInGrace
      | .emergencyLayValidBaptism, .preBaptismOriginalSin => .baptizedInGrace
      | .emergencyLayValidBaptism, .catechumenDesire => .baptizedInGrace
      | .emergencyLayValidBaptism, .invincibleIgnoranceGoodFaith => .baptizedInGrace
      | .validIllicitUnfruitfulBaptism, .preBaptismOriginalSin => .baptizedMortalSinCharacterIntact
      | .validIllicitUnfruitfulBaptism, .catechumenDesire => .baptizedMortalSinCharacterIntact
      | .validIllicitUnfruitfulBaptism, .invincibleIgnoranceGoodFaith => .baptizedMortalSinCharacterIntact
      | .validLicitUnfruitfulBaptism, .preBaptismOriginalSin => .baptizedMortalSinCharacterIntact
      | .validLicitUnfruitfulBaptism, .catechumenDesire => .baptizedMortalSinCharacterIntact
      | .validLicitUnfruitfulBaptism, .invincibleIgnoranceGoodFaith => .baptizedMortalSinCharacterIntact
      | .invalidRepeatBaptism, s => s
      | .invalidNonTrinitarianBaptism, s => s
      | _, s => s }

/--
Identity-preserving penance reconciliation transition helper restoring sanctifying
grace for a baptized person in mortal sin while preserving indelible character.
-/
def reconcileByPenance (p : CanonicalPerson) : CanonicalPerson :=
  { id := p.id
    stage :=
      match p.stage with
      | .baptizedMortalSinCharacterIntact => .reconciledPostPenance
      | .unworthyOrdainedMinister => .ordainedMinisterInGrace
      | s => s }

/--
Identity-preserving moral-action transition operator (`stepAct`).
Deliberate grave personal sin removes sanctifying grace while keeping indelible
baptismal character intact. A minister's vainglorious Baptism never destroys the
recipient's grace (`ex opere operato`), marking only an ordained minister unworthy.
`.goodObjectBadSecondaryEnd` (almsgiving mixed with a vainglorious secondary end)
is modeled as venial (no loss of sanctifying grace, CCC 1855–1863).
Non-imputable invincible ignorance and diminished-imputability duress likewise
leave sanctifying grace intact.
-/
def stepAct (p : CanonicalPerson) (a : CanonicalAct) : CanonicalPerson :=
  { id := p.id
    stage :=
      match a, p.stage with
      | .baptismWithVainglory, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .disorderedObjectGoodEnd, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .disorderedObjectGoodEnd, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .disorderedObjectGoodEnd, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .calumnyAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .calumnyAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .calumnyAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .idolatrousSubstitutionAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .idolatrousSubstitutionAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .idolatrousSubstitutionAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .disorderedExploitationAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .disorderedExploitationAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .disorderedExploitationAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .exclusionaryDiscriminationAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .exclusionaryDiscriminationAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .exclusionaryDiscriminationAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .bodyDespisingAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .bodyDespisingAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .bodyDespisingAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .arbitraryDominationAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .arbitraryDominationAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .arbitraryDominationAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .primalDisobedienceAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .primalDisobedienceAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .primalDisobedienceAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | .subsequentPersonalSinAct, .baptizedInGrace => .baptizedMortalSinCharacterIntact
      | .subsequentPersonalSinAct, .reconciledPostPenance => .baptizedMortalSinCharacterIntact
      | .subsequentPersonalSinAct, .ordainedMinisterInGrace => .unworthyOrdainedMinister
      | _, s => s }

/-- `stepSacrament` preserves persistent `CanonicalPersonId` definitionally. -/
theorem stepSacrament_preserves_id (p : CanonicalPerson) (ev : CanonicalSacramentEvent) :
    (stepSacrament p ev).id = p.id := rfl

/-- `reconcileByPenance` preserves persistent `CanonicalPersonId` definitionally. -/
theorem reconcileByPenance_preserves_id (p : CanonicalPerson) :
    (reconcileByPenance p).id = p.id := rfl

/-- `stepAct` preserves persistent `CanonicalPersonId` definitionally. -/
theorem stepAct_preserves_id (p : CanonicalPerson) (a : CanonicalAct) :
    (stepAct p a).id = p.id := rfl

/-- Mortal personal sin strips sanctifying grace while keeping indelible character intact. -/
theorem stepAct_mortalSin_preserves_character (p : CanonicalPerson) :
    p.stage = .baptizedInGrace →
    let p' := stepAct p .calumnyAct
    p'.id = p.id ∧
    (personLedger p').hasSanctifyingGrace = false ∧
    (personLedger p').hasIndelibleBaptismalCharacter = true := by
  intro hs
  cases p with
  | mk pid pst =>
    subst hs
    exact ⟨rfl, rfl, rfl⟩

/-- Penance reconciliation restores sanctifying grace without changing identity or character. -/
theorem reconcileByPenance_restores_grace (p : CanonicalPerson) :
    p.stage = .baptizedMortalSinCharacterIntact →
    let p' := reconcileByPenance p
    p'.id = p.id ∧
    p'.stage = .reconciledPostPenance ∧
    (personLedger p').hasSanctifyingGrace = true ∧
    (personLedger p').hasIndelibleBaptismalCharacter = true := by
  intro hs
  cases p with
  | mk pid pst =>
    subst hs
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 5: `CanonicalCatholicUniverse` & Shared Singleton `Ω₀` -/

/--
Shared concrete universe bundling all ontological singletons, identity/lifecycle
persons, moral acts, sacramental events, transition operators, and exact `rfl`
cross-singleton equalities across Pillars 1–4.
-/
structure CanonicalCatholicUniverse where
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  analogical : AnalogicalPredicationSystem
  primaryCausality : PrimaryCausality
  secondaryCausality : SecondaryCausality
  creationGoodness : CreationGoodness
  privatio : PrivatioBoni
  humanNature : CompositeHumanNature
  originalSin : OriginalSinTransmission
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  grace : GraceGift
  life : SupernaturalLife
  freedom : HumanFreedom
  postFallFreedom : HumanFreedom
  cooperation : GraceFreeWillCooperation
  conscience : ConscienceJudgment
  Person : Type
  personLedger : Person → CanonicalPersonLedger
  Act : Type
  actLedger : Act → CanonicalActLedger
  toKernelAct : Act → MoralAct
  SacramentEvent : Type
  toSacramentalConfig : SacramentEvent → SacramentalConfig
  stepSacrament : Person → SacramentEvent → Person
  stepAct : Person → Act → Person
  -- Seven exact cross-singleton coherence equalities
  primaryCausality_creator_eq : primaryCausality.creator = creator
  creationGoodness_primaryCause_eq : creationGoodness.primaryCause = primaryCausality
  originalSin_humanNature_eq : originalSin.humanNature = humanNature
  hypostaticUnion_trinity_eq : hypostaticUnion.trinity = trinity
  hypostaticUnion_divineCreator_eq : hypostaticUnion.divineSpec.creator = creator
  hypostaticUnion_humanComposition_eq : hypostaticUnion.humanSpec.composition = humanNature
  humanNature_creatureProfile_eq : humanNature.creatureProfile = creature

/-- Concrete shared Catholic universe witness backing all spine shards and Pillars 1–4. -/
def canonicalCatholicUniverse : CanonicalCatholicUniverse where
  trinity := canonicalTrinity
  creator := canonicalCreator
  creature := canonicalCreature
  analogical := canonicalAnalogical
  primaryCausality := canonicalPrimaryCausality
  secondaryCausality := canonicalSecondaryCausality
  creationGoodness := canonicalCreationGoodness
  privatio := canonicalPrivatioBoni
  humanNature := canonicalHumanNature
  originalSin := canonicalOriginalSin
  hypostaticUnion := canonicalHypostaticUnion
  ecclesial := canonicalEcclesial
  eschatology := canonicalEschatology
  grace := canonicalGrace
  life := canonicalLife
  freedom := canonicalFreedom
  postFallFreedom := canonicalPostFallFreedom
  cooperation := canonicalCooperation
  conscience := canonicalConscience
  Person := CanonicalPerson
  personLedger := personLedger
  Act := CanonicalAct
  actLedger := actLedger
  toKernelAct := toKernelAct
  SacramentEvent := CanonicalSacramentEvent
  toSacramentalConfig := toSacramentalConfig
  stepSacrament := stepSacrament
  stepAct := stepAct
  primaryCausality_creator_eq := rfl
  creationGoodness_primaryCause_eq := rfl
  originalSin_humanNature_eq := rfl
  hypostaticUnion_trinity_eq := rfl
  hypostaticUnion_divineCreator_eq := rfl
  hypostaticUnion_humanComposition_eq := rfl
  humanNature_creatureProfile_eq := rfl

/-- Canonical alias `Ω₀` for `canonicalCatholicUniverse`. -/
abbrev Ω₀ : CanonicalCatholicUniverse := canonicalCatholicUniverse

/-! ## Section 6: Exact `rfl` Coherence Theorems on `Ω₀` -/

theorem Ω₀_primaryCausality_creator :
    Ω₀.primaryCausality.creator = Ω₀.creator := rfl

theorem Ω₀_creationGoodness_primaryCause :
    Ω₀.creationGoodness.primaryCause = Ω₀.primaryCausality := rfl

theorem Ω₀_originalSin_humanNature :
    Ω₀.originalSin.humanNature = Ω₀.humanNature := rfl

theorem Ω₀_hypostaticUnion_trinity :
    Ω₀.hypostaticUnion.trinity = Ω₀.trinity := rfl

theorem Ω₀_hypostaticUnion_divineCreator :
    Ω₀.hypostaticUnion.divineSpec.creator = Ω₀.creator := rfl

theorem Ω₀_hypostaticUnion_humanComposition :
    Ω₀.hypostaticUnion.humanSpec.composition = Ω₀.humanNature := rfl

theorem Ω₀_humanNature_creatureProfile :
    Ω₀.humanNature.creatureProfile = Ω₀.creature := rfl

theorem Ω₀_stepSacrament_preserves_id (p : Ω₀.Person) (ev : Ω₀.SacramentEvent) :
    (Ω₀.stepSacrament p ev).id = p.id := rfl

theorem Ω₀_stepAct_preserves_id (p : Ω₀.Person) (a : Ω₀.Act) :
    (Ω₀.stepAct p a).id = p.id := rfl

theorem Ω₀_vainglory_event_shares_act_intention :
    (Ω₀.toSacramentalConfig .baptismWithVaingloryEvent).intention.voluntary =
    (Ω₀.toKernelAct .baptismWithVainglory).intention.voluntary := rfl

theorem Ω₀_analogical_creator_and_two_creatures_distinct :
    canonicalCreatorSubject ≠ canonicalCreatureSubject ∧
    canonicalCreatorSubject ≠ canonicalSecondCreatureSubject ∧
    canonicalCreatureSubject ≠ canonicalSecondCreatureSubject := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    injection h with hcr
    have hs := congrArg CreatureDomain.isSexDifferentiated hcr
    cases hs

/-! ## Section 7: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-001 register=R2_SACRAMENTAL
Proves that `Ω₀.stepSacrament` transitions `.infantCandidate` from
`.preBaptismOriginalSin` to `.baptizedInGrace` under `.baptismWithVaingloryEvent`
with `p_pre ≠ p_post` while preserving the same persistent `.infantCandidate`
identity and clearing `bornWithFallenNatureAndOriginalSin` cleanly.
-/
theorem witness_infant_pre_post_vainglory_baptism_noncollision :
    let p_pre : CanonicalPerson := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let p_post : CanonicalPerson := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    p_pre.id = .infantCandidate ∧
    (Ω₀.personLedger p_pre).isBaptized = false ∧
    (Ω₀.personLedger p_pre).bornWithFallenNatureAndOriginalSin = true ∧
    (Ω₀.personLedger p_post).isBaptized = true ∧
    (Ω₀.personLedger p_post).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger p_post).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger p_post).bornWithFallenNatureAndOriginalSin = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-SPINE-002 register=R1_ONTOLOGY
Proves multi-element separation inside the unified `CanonicalCreatedBeing` carrier
across contracted fallen human nature, personally defected human agent, faithful
angel, fallen angel, intact non-free physical creature, and impaired physical creature.
-/
theorem witness_canonical_created_beings_distinct :
    CanonicalCreatedBeing.fallenAdamNature ≠ CanonicalCreatedBeing.fallenHumanAgent ∧
    CanonicalCreatedBeing.fallenSatan ≠ CanonicalCreatedBeing.faithfulAngel ∧
    CanonicalCreatedBeing.nonFreePhysicalIntact ≠ CanonicalCreatedBeing.physicallyImpairedCreature ∧
    CanonicalCreatedBeing.immaculateMary ≠ CanonicalCreatedBeing.unfallenHumanNature := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-003 register=R3_DEONTIC
Proves non-collapse across distinct `CanonicalAct` values, distinct
`CanonicalSacramentEvent` values, and opposite `ObjectiveMorality` evaluations
under `Ω₀.toKernelAct`.
-/
theorem witness_canonical_acts_and_sacrament_events_distinct :
    CanonicalAct.baptismWithVainglory ≠ CanonicalAct.goodAlmsgiving ∧
    CanonicalAct.primalDisobedienceAct ≠ CanonicalAct.spiritualCombatCharityAct ∧
    CanonicalSacramentEvent.baptismWithVaingloryEvent ≠
      CanonicalSacramentEvent.infantBaptismInGrace ∧
    CanonicalSacramentEvent.validLicitFruitfulAdultBaptism ≠
      CanonicalSacramentEvent.invalidNonTrinitarianBaptism ∧
    (Ω₀.toKernelAct .baptismWithVainglory).evaluateObjective ≠
      (Ω₀.toKernelAct .goodAlmsgiving).evaluateObjective := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-004 register=R1_ONTOLOGY
Proves that the three divine Hypostases in `Ω₀.trinity` are pairwise distinct
while sharing the identical indivisible `DivineOusia`.
-/
theorem witness_omega0_trinity_hypostases_distinct :
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.ousiaOf Ω₀.trinity.son := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.CanonicalUniverse
