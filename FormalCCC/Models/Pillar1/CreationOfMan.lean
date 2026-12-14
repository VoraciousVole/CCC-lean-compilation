import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.CreationOfMan
import FormalCCC.BlindB.Pillar1.CreationOfMan
import FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
import FormalCCC.Adjudicated.Pillar1.CreationOfMan

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1260 .. IP-1264`),
and Unbridged *In Brief* Countermodels for `P1_13_CreationOfMan`
(`CCC 355..384`, Tier 1, `inBriefBlock_11` / `B11`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.CreationOfMan`:
   - `CanonicalCreationOfManModel` (`witnessCreationOfManModel`)
   - `CanonicalCreationOfManBody` (`witnessCreationOfManBody`)
   - `CreationOfManInBriefPredicates` (`witnessCreationOfManInBrief`, derived
     via `body_entails_creation_inBrief` consuming `witnessIP1260 .. witnessIP1264`)
2. Instantiates all five uncovered implicit bridge structures `IP-1260 .. IP-1264`
   from `FormalCCC.ImplicitPremises.Pillar1.CreationOfMan`.
3. Exports positive non-triviality witness theorems (`WIT-1260 .. WIT-1262`,
   reserved block `1260..1279`) proving multi-element domain separation across
   `Entity` (`|Entity| = 3`), `PartnerCandidate` (`|PartnerCandidate| = 3`,
   excluding non-human animals from spousal partnership), `SexBearer` (`|SexBearer| = 2`),
   canonical male/female `CompositeHumanNature` profiles, deontic good vs. intrinsically
   disordered `MoralAct` pairs, `SoulOriginKind`, `SoulTermSense`, `StewardshipPractice`,
   and `adjCreationOfManNodes.length ≥ 2`.
4. Constructs explicit unbridged countermodels (`countermodelCreationUnbridged381`,
   `countermodelCreationUnbridgedAll`) proving `CanonicalCreationOfManBody`, direct
   zero-bridge `InBrief382`, and all direct Body cores (`380_core, 381_core, 383_core,
   384_core`) remain satisfied while bridged `InBrief380, InBrief381, InBrief383,
   InBrief384` fail when `IP-1260 .. IP-1264` are withheld.
-/

namespace FormalCCC.Models.Pillar1.CreationOfMan

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
open FormalCCC.BlindA.Pillar1.CreationOfMan
  (HumanUniquePlaceFacet HumanUnityDimension BiologicalSexKind TripleConcupiscenceKind)
open FormalCCC.BlindB.Pillar1.CreationOfMan
  (HumanCreationFeature SoulTermSense HumanSexMode StewardshipPractice
   ConcupiscenceDisorder OriginalHarmonyAxis)
open FormalCCC.Adjudicated.Pillar1.CreationOfMan

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 355..379`)
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
-/

/--
Three-element ontological carrier distinguishing pure uncreated Creator Spirit from
distinct male and female finite creatures (`CCC 369..371`).
-/
inductive WitnessCreationEntity where
  | creatorSpirit
  | maleCreatureEntity
  | femaleCreatureEntity
  deriving DecidableEq, Repr, BEq

/--
Three-element partnership carrier distinguishing male and female human persons from
non-human animal creatures excluded from spousal partnership (`CCC 371`).
-/
inductive WitnessPartnerCandidate where
  | manPerson
  | womanPerson
  | nonHumanAnimal
  deriving DecidableEq, Repr, BEq

/-- Two-element typed sex-bearer carrier (`CCC 369, 371..372`). -/
inductive WitnessSexBearer where
  | maleBearer
  | femaleBearer
  deriving DecidableEq, Repr, BEq

/-- Infinite, simple, eternal Creator domain profile (`CCC 355, 370`). -/
def witnessCreationCreator : CreatorDomain :=
  { label := "PureSpiritCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Sex-differentiated composite creature domain profile (`CCC 362, 369`). -/
def witnessCreationCreature : CreatureDomain :=
  { label := "CompositeSexedHumanNature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Distinct male human creature domain profile (`CCC 369`). -/
def witnessMaleCreatureDomain : CreatureDomain :=
  { witnessCreationCreature with label := "MaleHumanCreature" }

/-- Distinct female human creature domain profile (`CCC 369`). -/
def witnessFemaleCreatureDomain : CreatureDomain :=
  { witnessCreationCreature with label := "FemaleHumanCreature" }

/-- Domain-separated analogical system keeping divine spirit distinct from sexed creatures (`CCC 370`). -/
def witnessCreationAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessCreationEntity
  isCreator := fun e => e = .creatorSpirit
  isCreature := fun e => e = .maleCreatureEntity ∨ e = .femaleCreatureEntity
  analogicallyGood := fun e =>
    match e with
    | .creatorSpirit => witnessCreationCreator.isSimple = true
    | .maleCreatureEntity => witnessMaleCreatureDomain.isFinite = true
    | .femaleCreatureEntity => witnessFemaleCreatureDomain.isFinite = true
  finiteSpatiotemporal := fun e => e ≠ .creatorSpirit
  creatorCreatureDisjoint := fun e h => by
    rcases h with ⟨hcr, hcre⟩
    rw [hcr] at hcre
    rcases hcre with h1 | h2
    · cases h1
    · cases h2
  creatorNotFinite := fun e hcr hfin => hfin hcr
  creatureFiniteWhenGood := fun e hcre _ => by
    intro hsp
    rw [hsp] at hcre
    rcases hcre with h1 | h2
    · cases h1
    · cases h2
  maiorDissimilitudoHolds := fun g c hg hc hgc => by
    rw [← hgc, hg] at hc
    rcases hc with h1 | h2
    · cases h1
    · cases h2

/-- Apophatically purified analogical predicate blocking gender projection onto God (`CCC 370`). -/
def witnessCreationPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "PaternalAndMaternalPerfection"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "sexedCreaturelyMode"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

/-- Purified analogical bridge linking creaturely perfections to infinite simplicity (`CCC 370`). -/
def witnessCreationBridge : AnalogicalBridge :=
  { predicate := witnessCreationPredicate
    creator := witnessCreationCreator
    creature := witnessCreationCreature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Primary divine causality creating *ex nihilo* and sustaining human freedom (`CCC 355, 378`). -/
def witnessCreationPrimaryCause : PrimaryCausality :=
  { creator := witnessCreationCreator
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

/-- Created human steward sustained by Primary Causality with genuine created efficacy (`CCC 373`). -/
def witnessCreationSecondarySteward : SecondaryCausality :=
  { createdAgent := witnessCreationCreature
    sustainedByPrimary := true
    genuineCreatedEfficacy := true
    autonomousWithinCreatedOrder := true }

private def mkCanonicalAnthropology (dom : CreatureDomain) : CompositeHumanNature :=
  { creatureProfile := dom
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

/-- Shared canonical hylomorphic human nature (`CCC 362..367`). -/
def witnessCreationHumanNature : CompositeHumanNature :=
  mkCanonicalAnthropology witnessCreationCreature

/-- Male canonical *anima forma corporis* profile (`CCC 365, 369`). -/
def witnessMaleAnthropology : CompositeHumanNature :=
  mkCanonicalAnthropology witnessMaleCreatureDomain

/-- Female canonical *anima forma corporis* profile (`CCC 365, 369`). -/
def witnessFemaleAnthropology : CompositeHumanNature :=
  mkCanonicalAnthropology witnessFemaleCreatureDomain

/-- Authentic prelapsarian freedom cooperating with grace (`CCC 357, 375`). -/
def witnessCreationFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

/-- Original sanctifying grace gift (`CCC 375`). -/
def witnessCreationGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

/-- Active original supernatural life of adopted filial communion (`CCC 356, 375`). -/
def witnessCreationSupernaturalLife : SupernaturalLife :=
  { grace := witnessCreationGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def mkGoodCreationAct (objLabel endLabel ctxLabel : String) : MoralAct :=
  { isDeliberate := true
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
            directedToEcclesialAct := false } }
    circumstances :=
      [{ kind := .context
         circumstanceLabel := ctxLabel
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

private def mkEvilCreationAct (objLabel endLabel ctxLabel : String) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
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
      [{ kind := .consequence
         circumstanceLabel := ctxLabel
         isFitting := false
         hasGoodConsequence := false
         responsibilityModifier := .none }] }

/-- Good deontic act of fraternal solidarity (`CCC 361`). -/
def witnessSolidarityAct : MoralAct :=
  mkGoodCreationAct "fraternalSolidarity" "charityInDiversity" "humanUnity"

/-- Intrinsically disordered act of exclusionary discrimination (`CCC 361`). -/
def witnessExclusionAct : MoralAct :=
  mkEvilCreationAct "exclusionaryDiscrimination" "factionalPride" "socialRupture"

/-- Good deontic act honoring the body as Spirit's temple (`CCC 364`). -/
def witnessBodyHonorAct : MoralAct :=
  mkGoodCreationAct "honorHumanBody" "glorifyGodBodily" "resurrectionDignity"

/-- Intrinsically disordered act despising corporeal existence (`CCC 364`). -/
def witnessBodyDespisingAct : MoralAct :=
  mkEvilCreationAct "despiseBodilyLife" "dualistContempt" "corporealDenial"

/-- Good deontic act of provident creation stewardship (`CCC 373`). -/
def witnessStewardshipAct : MoralAct :=
  mkGoodCreationAct "providentStewardship" "mirrorDivineProvidence" "entrustedEarth"

/-- Intrinsically disordered act of arbitrary destructive domination (`CCC 373`). -/
def witnessArbitraryDominationAct : MoralAct :=
  mkEvilCreationAct "arbitraryDomination" "destructiveExploitation" "ecologicalRuin"

/-!
### 2. Constructive Instantiation of `CanonicalCreationOfManModel` and `CanonicalCreationOfManBody`
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalCreationOfManModel` unifying non-trivial
anthropological carriers, `Kernel` hylomorphic/deontic/analogical foundations,
all Body laws (`CCC 355..379`), and all *In Brief* bridge targets (`CCC 380..384`).
-/
def witnessCreationOfManModel : CanonicalCreationOfManModel where
  analogical := witnessCreationAnalogical
  creatorProfile := witnessCreationCreator
  creatureProfile := witnessCreationCreature
  divineSubject := .creatorSpirit
  maleEntity := .maleCreatureEntity
  femaleEntity := .femaleCreatureEntity
  namedPredicate := witnessCreationPredicate
  purifiedBridge := witnessCreationBridge
  primaryCause := witnessCreationPrimaryCause
  secondarySteward := witnessCreationSecondarySteward
  humanNature := witnessCreationHumanNature
  maleAnthropology := witnessMaleAnthropology
  femaleAnthropology := witnessFemaleAnthropology
  freedom := witnessCreationFreedom
  originalGrace := witnessCreationGrace
  originalSupernaturalLife := witnessCreationSupernaturalLife
  solidarityAct := witnessSolidarityAct
  exclusionaryDiscriminationAct := witnessExclusionAct
  bodyHonorAct := witnessBodyHonorAct
  bodyDespisingAct := witnessBodyDespisingAct
  stewardshipAct := witnessStewardshipAct
  arbitraryDominationAct := witnessArbitraryDominationAct
  PartnerCandidate := WitnessPartnerCandidate
  isHumanPerson := fun p => p = .manPerson ∨ p = .womanPerson
  isAnimalCreature := fun p => p = .nonHumanAnimal
  eligibleHumanPartner := fun p => p = .manPerson ∨ p = .womanPerson
  SexBearer := WitnessSexBearer
  malePerson := .maleBearer
  femalePerson := .femaleBearer
  sexOf := fun
    | .maleBearer => .male
    | .femaleBearer => .female
  facetAffirmed := fun f =>
    f = .imagoDei ∨ f = .spiritualMaterialSynthesis ∨
    f = .maleAndFemale ∨ f = .divineFriendship
  unityAffirmed := fun u =>
    u = .commonOriginInGod ∨ u = .sharedBodySoulNature ∨
    u = .sharedMissionAndEarthRight ∨ u = .sharedSupernaturalEndAndMeans ∨
    u = .universalRedemptionInChrist
  capableOfKnowingAndLovingCreator := witnessCreationSupernaturalLife.isActive = true
  willedForOwnSakeAmongVisible := witnessCreationHumanNature.isCanonical = true
  calledToShareDivineLifeByKnowledgeLove :=
    witnessCreationSupernaturalLife.adoptedFilialStatus = true
  loveGroundsHumanDignity := witnessCreationGrace.gratuitouslyGiven = true
  personalSubjectNotMereThing := witnessCreationFreedom.isAuthenticExercise = true
  selfKnowledgeSelfPossessionFreeSelfGift := witnessCreationFreedom.hasReasonAndWill = true
  covenantCallToFaithAndLove := witnessCreationFreedom.cooperatingWithGrace = true
  cosmosOrderedForManAndManOffersCosmosToGod := witnessCreationPrimaryCause.exNihilo = true
  divineSalvationCareRaisesToGlory := witnessCreationPrimaryCause.sustainsInBeing = true
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology :=
    witnessCreationHumanNature.spiritOrderedToSupernaturalEnd = true
  firstAdamPatternedOnLastAdam := witnessCreationHumanNature.formsSingleHumanNature = true
  secondAdamAssumesRoleToSaveImage := witnessCreationHumanNature.bodyReunitedAtResurrection = true
  solidarityAndCharityRespectingCulturalVariety :=
    witnessSolidarityAct.evaluateObjective = .morallyGood
  allHumanPersonsTrulyKindred :=
    WitnessPartnerCandidate.manPerson ≠ WitnessPartnerCandidate.nonHumanAnimal
  corporealAndSpiritualUnityWilledWhole := witnessCreationHumanNature.isCanonical = true
  soulPolysemySenses := fun s =>
    s = .wholeLivingPerson ∨ s = .innermostSpiritualPrinciple
  innermostPrincipleBearsImagoPrimacy :=
    SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple
  templeOfSpiritSumsMaterialWorld := witnessCreationHumanNature.bodyIsGood = true
  dutyToHonorBodyForResurrection := witnessBodyHonorAct.evaluateObjective = .morallyGood
  heartIsExistentialCenterOfDecisionForOrAgainstGod :=
    witnessCreationFreedom.freeConsent = true
  personalDignityEqual := fun s => s = .maleSex ∨ s = .femaleSex
  reflectsDivinePerfections := fun s => s = .maleSex ∨ s = .femaleSex
  godTranscendsSexualDifferentiation :=
    WitnessCreationEntity.creatorSpirit ≠ WitnessCreationEntity.maleCreatureEntity ∧
    WitnessCreationEntity.creatorSpirit ≠ WitnessCreationEntity.femaleCreatureEntity
  paternalAndMaternalTraitsMirrorGod := witnessCreationPredicate.isProperlyPurified = true
  createdTogetherEachForOther := WitnessPartnerCandidate.manPerson ≠ .womanPerson
  mutualLoveRecognitionAsOtherSelf := WitnessSexBearer.maleBearer ≠ .femaleBearer
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation :=
    HumanSexMode.male ≠ HumanSexMode.female
  stewardshipPractices := fun p => p = .providentCultivationAndCare
  stewardshipVocationSharesDivineProvidence :=
    witnessCreationSecondarySteward.sustainedByPrimary = true
  arbitraryDestructiveDominationForbidden :=
    witnessArbitraryDominationAct.object.isIntrinsicallyDisordered = true
  moralResponsibilityForEntrustedEarth := witnessStewardshipAct.isIntegralGood = true
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation :=
    witnessCreationSupernaturalLife.charity = true
  firstParentsConstitutedInOriginalHolinessAndJustice :=
    witnessCreationSupernaturalLife.isActive = true
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate :=
    witnessCreationHumanNature.soulIsImmortal = true
  originalHarmonyAxes := fun ax =>
    ax = .creatorFriendship ∨ ax = .interiorSelfMastery ∨
    ax = .manWomanHarmony ∨ ax = .cosmicCreationHarmony
  interiorSelfMasteryGroundsExternalDominion := witnessCreationFreedom.isAuthenticExercise = true
  immuneFromConcupiscence := fun k =>
    k = .sensualPleasureSubjugation ∨ k = .earthlyGoodsCovetousness ∨
    k = .antiRationalSelfAssertion
  gardenWorkAsJoyfulCollaborationWithCreator :=
    witnessCreationSecondarySteward.genuineCreatedEfficacy = true
  originalHarmonyForeseenYetLostByFirstParentsSin :=
    OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.cosmicCreationHarmony
  epFourFatherFormedLikenessAndRuleOverCreatures :=
    witnessStewardshipAct.evaluateObjective = .morallyGood ∧
    witnessCreationPrimaryCause.sustainsInBeing = true
  predestinedToReproduceImageOfIncarnateSon :=
    witnessCreationSupernaturalLife.adoptedFilialStatus = true ∧
    witnessCreationHumanNature.formsSingleHumanNature = true
  christFirstbornAmongManySiblings :=
    WitnessPartnerCandidate.manPerson ≠ WitnessPartnerCandidate.womanPerson ∧
    witnessSolidarityAct.evaluateObjective = .morallyGood
  partnershipConstitutesFirstFormOfCommunionGS12 :=
    WitnessSexBearer.maleBearer ≠ WitnessSexBearer.femaleBearer ∧
    HumanSexMode.male ≠ HumanSexMode.female
  fromFriendshipFlowedHappinessInParadiseForManAndWoman :=
    witnessCreationSupernaturalLife.isActive = true ∧
    witnessCreationSecondarySteward.genuineCreatedEfficacy = true

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Constructive witness proving `CanonicalCreationOfManBody witnessCreationOfManModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessCreationOfManBody :
    CanonicalCreationOfManBody witnessCreationOfManModel where
  fourfoldGenesisPlaceAffirmed := fun f => by
    cases f
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  capaxDeiAndCreativeLove := ⟨rfl, rfl, rfl, rfl, rfl⟩
  personalCovenantAndFreedom := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cosmicOfferingAndGlory := ⟨rfl, rfl⟩
  christologicalArchetype := ⟨rfl, rfl, rfl⟩
  fivefoldHumanUnity := fun u => by
    cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  solidarityDeonticLaw := ⟨rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl⟩
  corporealSpiritualWhole := ⟨rfl, rfl, rfl, rfl⟩
  soulSemanticRange :=
    ⟨(fun s => by
        cases s
        · exact Or.inl rfl
        · exact Or.inr rfl),
     (by intro h; cases h)⟩
  bodilyDignityAndHonorDuty := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  animaFormaCorporisSingleNature := ⟨rfl, rfl⟩
  immediateDivineSoulCreationAndResurrection := ⟨rfl, rfl, rfl⟩
  spiritNonDualityAndSupernaturalEnd := ⟨rfl, rfl⟩
  heartExistentialCenter := rfl
  equalDignityAndGoodDifferentiation :=
    ⟨rfl, rfl, rfl, (by intro h; cases h), rfl, rfl,
     (fun s => by
       cases s
       · exact ⟨Or.inl rfl, Or.inl rfl⟩
       · exact ⟨Or.inr rfl, Or.inr rfl⟩)⟩
  divineTranscendenceOverSexAndAnalogy :=
    ⟨rfl, Or.inl rfl, Or.inr rfl, rfl, (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨(by intro h; cases h), (by intro h; cases h)⟩, rfl⟩
  willedForEachOtherAndAnimalExclusion :=
    ⟨(by intro h; cases h),
     (by intro h; cases h),
     (fun p han hel => by
       subst han
       rcases hel with h1 | h2
       · cases h1
       · cases h2),
     ⟨.manPerson, .womanPerson, Or.inl rfl, Or.inr rfl,
      (by intro h; cases h), Or.inl rfl, Or.inr rfl⟩⟩
  spousalComplementarity := by intro h; cases h
  providentStewardshipDuty :=
    ⟨rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  originalFriendshipHarmony := rfl
  originalHolinessAndJustice := ⟨rfl, rfl, rfl, rfl, rfl⟩
  tripartiteHarmonyAndImmortality :=
    ⟨rfl,
     (fun ax => by
       cases ax
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl)))⟩
  selfMasteryImmuneConcupiscence :=
    ⟨rfl,
     (fun k => by
       cases k
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr rfl))⟩
  gardenCollaborationAndSustenance := ⟨rfl, rfl, rfl⟩
  forfeitedByFirstParentsSin := by intro h; cases h

/-!
### 3. Concrete Instantiation of `IP-1260 .. IP-1264` & `CreationOfManInBriefPredicates`
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-1260` (`IP1260_EPIVLiturgicalFatherStewardshipBridge`). -/
theorem witnessIP1260 : IP1260_EPIVLiturgicalFatherStewardshipBridge
    (witnessCreationOfManModel.facetAffirmed .imagoDei)
    witnessCreationOfManModel.cosmosOrderedForManAndManOffersCosmosToGod
    witnessCreationOfManModel.stewardshipAct
    witnessCreationOfManModel.stewardshipVocationSharesDivineProvidence
    witnessCreationOfManModel.epFourFatherFormedLikenessAndRuleOverCreatures where
  imagoServiceStewardshipToEPIVDoxology := fun _ _ hstew _ => ⟨hstew, rfl⟩

/-- Concrete witness for `IP-1261` (`IP1261_PaulinePredestinationImageBridge`). -/
theorem witnessIP1261 : IP1261_PaulinePredestinationImageBridge
    witnessCreationOfManModel.calledToShareDivineLifeByKnowledgeLove
    witnessCreationOfManModel.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology
    witnessCreationOfManModel.firstAdamPatternedOnLastAdam
    witnessCreationOfManModel.predestinedToReproduceImageOfIncarnateSon where
  adamTypologyToFilialPredestination := fun hlife _ hadam => ⟨hlife, hadam⟩

/-- Concrete witness for `IP-1262` (`IP1262_Rom8FirstbornFraternityBridge`). -/
theorem witnessIP1262 : IP1262_Rom8FirstbornFraternityBridge
    witnessCreationOfManModel.secondAdamAssumesRoleToSaveImage
    witnessCreationOfManModel.allHumanPersonsTrulyKindred
    witnessCreationOfManModel.christFirstbornAmongManySiblings where
  kinshipAndRedemptiveExemplarToFirstborn := fun _ _ => ⟨(by intro h; cases h), rfl⟩

/-- Concrete witness for `IP-1263` (`IP1263_GS12FirstCommunionPriorityBridge`). -/
theorem witnessIP1263 : IP1263_GS12FirstCommunionPriorityBridge
    (∀ s : BiologicalSexKind, witnessCreationOfManModel.personalDignityEqual s)
    witnessCreationOfManModel.createdTogetherEachForOther
    witnessCreationOfManModel.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
    witnessCreationOfManModel.partnershipConstitutesFirstFormOfCommunionGS12 where
  complementarityToPrimordialCommunionPriority := fun _ _ hcomp =>
    ⟨(by intro h; cases h), hcomp⟩

/-- Concrete witness for `IP-1264` (`IP1264_ParadiseHappinessFromFriendshipBridge`). -/
theorem witnessIP1264 : IP1264_ParadiseHappinessFromFriendshipBridge
    witnessCreationOfManModel.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
    witnessCreationOfManModel.originalSupernaturalLife
    witnessCreationOfManModel.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
    witnessCreationOfManModel.gardenWorkAsJoyfulCollaborationWithCreator
    witnessCreationOfManModel.originalHarmonyForeseenYetLostByFirstParentsSin
    witnessCreationOfManModel.fromFriendshipFlowedHappinessInParadiseForManAndWoman where
  originalJusticeToCausalEdenicBeatitude := fun _ hact _ hwork _ => ⟨hact, hwork⟩

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Constructive instantiation of `CreationOfManInBriefPredicates witnessCreationOfManModel`
via `body_entails_creation_inBrief` consuming `witnessCreationOfManBody` and `witnessIP1260 .. witnessIP1264`.
-/
theorem witnessCreationOfManInBrief :
    CreationOfManInBriefPredicates witnessCreationOfManModel :=
  body_entails_creation_inBrief
    witnessCreationOfManModel
    witnessCreationOfManBody
    witnessIP1260
    witnessIP1261
    witnessIP1262
    witnessIP1263
    witnessIP1264

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Verified application of adjudicated `B11` structural alignment, anti-dualism,
anti-traducianism, anti-univocity, deontic stewardship, and bidirectional `BlindA ↔ BlindB`
correspondence on `witnessCreationOfManModel`.
-/
theorem witness_creation_guardrails_and_equivalences_hold :
    (inBriefBlock_11.blockId = "B11" ∧
     adjCreationOfManNodes.length = 30 ∧
     (∀ pa : PastoralAnchor, pa.node ∈ adjCreationOfManNodes → False)) ∧
    (witnessCreationOfManModel.humanNature.formsSingleHumanNature = true ∧
     witnessCreationOfManModel.humanNature.soulOrigin = .immediateCreationByGod ∧
     witnessCreationOfManModel.humanNature.soulOrigin ≠ .parentalGeneration ∧
     witnessCreationOfManModel.humanNature.soulOrigin ≠ .preexistentEmanation) ∧
    (witnessCreationOfManModel.divineSubject ≠ witnessCreationOfManModel.maleEntity ∧
     witnessCreationOfManModel.divineSubject ≠ witnessCreationOfManModel.femaleEntity ∧
     witnessCreationOfManModel.maleEntity ≠ witnessCreationOfManModel.femaleEntity ∧
     witnessCreationOfManModel.namedPredicate.isProperlyPurified = true) ∧
    (witnessCreationOfManModel.solidarityAct.evaluateObjective = .morallyGood ∧
     witnessCreationOfManModel.exclusionaryDiscriminationAct.evaluateObjective = .morallyEvil ∧
     witnessCreationOfManModel.stewardshipAct.evaluateObjective = .morallyGood ∧
     witnessCreationOfManModel.arbitraryDominationAct.evaluateObjective = .morallyEvil) ∧
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief382
       (toBlindADoctrine witnessCreationOfManModel witnessCreationOfManBody) ↔
     FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief382
       (toBlindBSystem witnessCreationOfManModel witnessCreationOfManBody)) ∧
    witnessCreationOfManModel.isHumanPerson .manPerson ∧
    ¬ witnessCreationOfManModel.eligibleHumanPartner .nonHumanAnimal := by
  have hb11 := adjudicated_inBriefBlock_B11_aligned
  have hdual := adjudicated_creation_anti_dualism_and_anti_traducianism
    witnessCreationOfManModel witnessCreationOfManBody
  have huniv := adjudicated_creation_anti_univocity_and_anti_gender_projection
    witnessCreationOfManModel witnessCreationOfManBody
  have hstew := adjudicated_creation_solidarity_and_stewardship
    witnessCreationOfManModel witnessCreationOfManBody
  have hbb := canonicalBody_implies_blindB witnessCreationOfManModel witnessCreationOfManBody
  have hiff := blinda_inBrief_iff_blindb_via_canonical
    witnessCreationOfManModel witnessCreationOfManBody
  refine ⟨⟨hb11.2.1, hb11.2.2.2.2.2.1, hb11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hdual.1, hdual.2.2.2.2.2.2.1, hdual.2.2.2.2.2.2.2.1, hdual.2.2.2.2.2.2.2.2.1⟩,
    ⟨huniv.1, huniv.2.1, huniv.2.2.1, huniv.2.2.2.2.1⟩,
    ⟨hstew.1, hstew.2.1, hstew.2.2.1, hstew.2.2.2.1⟩,
    hiff.2.2.1, Or.inl rfl, ?_⟩
  intro hbad
  rcases hbad with h1 | h2
  · cases h1
  · cases h2

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1260 .. WIT-1262`)
-/

/--
Constructive non-triviality witness proving real domain distinctness across
`WitnessCreationEntity` (`creatorSpirit ≠ maleCreatureEntity ≠ femaleCreatureEntity`),
`PartnerCandidate` (`manPerson`, `womanPerson`, `nonHumanAnimal`), `SexBearer`,
canonical male/female `CompositeHumanNature`, `MoralAct` pairs, `SoulOriginKind`,
`SoulTermSense`, and `StewardshipPractice`.
@non_trivial_witness id=WIT-1260 ccc_id=370 span=0..301 register=R1_ONTOLOGY
-/
theorem witnessCreation_distinct_entities_partners_and_acts :
    witnessCreationOfManModel.divineSubject ≠ witnessCreationOfManModel.maleEntity ∧
    witnessCreationOfManModel.divineSubject ≠ witnessCreationOfManModel.femaleEntity ∧
    witnessCreationOfManModel.maleEntity ≠ witnessCreationOfManModel.femaleEntity ∧
    WitnessPartnerCandidate.manPerson ≠ WitnessPartnerCandidate.womanPerson ∧
    WitnessPartnerCandidate.manPerson ≠ WitnessPartnerCandidate.nonHumanAnimal ∧
    witnessCreationOfManModel.malePerson ≠ witnessCreationOfManModel.femalePerson ∧
    witnessCreationOfManModel.maleAnthropology ≠ witnessCreationOfManModel.femaleAnthropology ∧
    witnessCreationOfManModel.solidarityAct ≠
      witnessCreationOfManModel.exclusionaryDiscriminationAct ∧
    witnessCreationOfManModel.bodyHonorAct ≠ witnessCreationOfManModel.bodyDespisingAct ∧
    witnessCreationOfManModel.stewardshipAct ≠ witnessCreationOfManModel.arbitraryDominationAct ∧
    SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration ∧
    SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple ∧
    StewardshipPractice.providentCultivationAndCare ≠
      StewardshipPractice.arbitraryDestructiveDomination := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hlab : ("MaleHumanCreature" : String) = "FemaleHumanCreature" :=
      congrArg (fun c : CompositeHumanNature => c.creatureProfile.label) h
    exact absurd hlab (by decide)
  · intro h
    have hlab : ("fraternalSolidarity" : String) = "exclusionaryDiscrimination" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlab (by decide)
  · intro h
    have hlab : ("honorHumanBody" : String) = "despiseBodilyLife" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlab (by decide)
  · intro h
    have hlab : ("providentStewardship" : String) = "arbitraryDomination" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlab (by decide)
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
Joint satisfiability and domain cardinality witness (`|Entity| >= 3`, `|PartnerCandidate| >= 3`,
`|SexBearer| >= 2`, `adjCreationOfManNodes.length >= 2`) proving `CanonicalCreationOfManBody`
and `CreationOfManInBriefPredicates` hold simultaneously on `witnessCreationOfManModel`.
@non_trivial_witness id=WIT-1261 ccc_id=355 span=0..329 register=R1_ONTOLOGY
-/
theorem witnessCreation_joint_satisfiability_nontrivial :
    ∃ (e1 e2 e3 : witnessCreationOfManModel.analogical.Entity)
      (p1 p2 p3 : witnessCreationOfManModel.PartnerCandidate)
      (s1 s2 : witnessCreationOfManModel.SexBearer),
      e1 ≠ e2 ∧ e2 ≠ e3 ∧ e1 ≠ e3 ∧
      p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 ∧
      s1 ≠ s2 ∧
      witnessCreationOfManModel.isHumanPerson p1 ∧
      witnessCreationOfManModel.isHumanPerson p2 ∧
      witnessCreationOfManModel.isAnimalCreature p3 ∧
      ¬ witnessCreationOfManModel.eligibleHumanPartner p3 ∧
      adjCreationOfManNodes.length ≥ 2 ∧
      CanonicalCreationOfManBody witnessCreationOfManModel ∧
      CreationOfManInBriefPredicates witnessCreationOfManModel := by
  refine ⟨.creatorSpirit, .maleCreatureEntity, .femaleCreatureEntity,
    .manPerson, .womanPerson, .nonHumanAnimal,
    .maleBearer, .femaleBearer,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl rfl, Or.inr rfl, rfl, ?_, ?_,
    witnessCreationOfManBody, witnessCreationOfManInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    rcases h with h1 | h2
    · cases h1
    · cases h2
  · rw [adjudicated_inBriefBlock_B11_aligned.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Deontic and hylomorphic anti-collapse witness proving moral evaluations distinguish
good vs. disordered acts (`morallyGood ≠ morallyEvil`) and immediate soul creation differs
from both traducianism and pre-existence (`CCC 361, 364, 366, 373`).
@non_trivial_witness id=WIT-1262 ccc_id=366 span=0..270 register=R1_ONTOLOGY
-/
theorem witnessCreation_deontic_and_soul_origin_distinct :
    witnessCreationOfManModel.stewardshipAct.evaluateObjective ≠
      witnessCreationOfManModel.arbitraryDominationAct.evaluateObjective ∧
    witnessCreationOfManModel.solidarityAct.evaluateObjective ≠
      witnessCreationOfManModel.exclusionaryDiscriminationAct.evaluateObjective ∧
    witnessCreationOfManModel.humanNature.soulOrigin ≠ .parentalGeneration ∧
    witnessCreationOfManModel.humanNature.soulOrigin ≠ .preexistentEmanation ∧
    witnessCreationOfManModel.sexOf witnessCreationOfManModel.malePerson ≠
      witnessCreationOfManModel.sexOf witnessCreationOfManModel.femalePerson := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-!
### 5. Unbridged *In Brief* Countermodels (`IP-1260 .. IP-1264` Withheld)
Prove `CanonicalCreationOfManBody`, direct zero-bridge `InBrief382`, and direct Body cores
(`380_core, 381_core, 383_core, 384_core`) hold while bridged `InBrief380, InBrief381,
InBrief383, InBrief384` fail when `IP-1260 .. IP-1264` are withheld.
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
-/

/-- Partial unbridged countermodel withholding solely `IP-1261` and `IP-1262` (`CCC 381`). -/
def countermodelCreationUnbridged381 : CanonicalCreationOfManModel :=
  { witnessCreationOfManModel with
    predestinedToReproduceImageOfIncarnateSon := False
    christFirstbornAmongManySiblings := False }

/-- `countermodelCreationUnbridged381` satisfies Body, `380, 382, 383, 384` while falsifying `InBrief381`. -/
theorem countermodel_creation_381_isolated :
    CanonicalCreationOfManBody countermodelCreationUnbridged381 ∧
    InBrief380 countermodelCreationUnbridged381 ∧
    InBrief382 countermodelCreationUnbridged381 ∧
    InBrief383 countermodelCreationUnbridged381 ∧
    InBrief384 countermodelCreationUnbridged381 ∧
    ¬ InBrief381 countermodelCreationUnbridged381 := by
  have hb : CanonicalCreationOfManBody countermodelCreationUnbridged381 :=
    { witnessCreationOfManBody with }
  refine ⟨hb,
    body_entails_inBrief380 countermodelCreationUnbridged381 hb witnessIP1260,
    body_directly_entails_inBrief382 countermodelCreationUnbridged381 hb,
    body_entails_inBrief383 countermodelCreationUnbridged381 hb witnessIP1263,
    body_entails_inBrief384 countermodelCreationUnbridged381 hb witnessIP1264,
    ?_⟩
  intro h381
  exact h381.2.2.1

/-- Master unbridged countermodel withholding all five bridge targets (`IP-1260 .. IP-1264`). -/
def countermodelCreationUnbridgedAll : CanonicalCreationOfManModel :=
  { witnessCreationOfManModel with
    epFourFatherFormedLikenessAndRuleOverCreatures := False
    predestinedToReproduceImageOfIncarnateSon := False
    christFirstbornAmongManySiblings := False
    partnershipConstitutesFirstFormOfCommunionGS12 := False
    fromFriendshipFlowedHappinessInParadiseForManAndWoman := False }

/-- `countermodelCreationUnbridgedAll` still satisfies every Body constraint in `CanonicalCreationOfManBody`. -/
theorem countermodelCreationUnbridgedAll_satisfies_body :
    CanonicalCreationOfManBody countermodelCreationUnbridgedAll :=
  { witnessCreationOfManBody with }

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Complete anti-smoothing separation: `countermodelCreationUnbridgedAll` satisfies
`CanonicalCreationOfManBody`, direct `InBrief382`, and all four direct Body cores
(`380_core, 381_core, 383_core, 384_core`), while falsifying `InBrief380, InBrief381,
InBrief383, InBrief384`, and `CreationOfManInBriefPredicates`.
-/
theorem countermodel_creation_unbridged_inBrief_separation :
    CanonicalCreationOfManBody countermodelCreationUnbridgedAll ∧
    InBrief382 countermodelCreationUnbridgedAll ∧
    (countermodelCreationUnbridgedAll.facetAffirmed .imagoDei ∧
     countermodelCreationUnbridgedAll.cosmosOrderedForManAndManOffersCosmosToGod ∧
     countermodelCreationUnbridgedAll.stewardshipAct.evaluateObjective = .morallyGood) ∧
    (countermodelCreationUnbridgedAll.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology ∧
     countermodelCreationUnbridgedAll.firstAdamPatternedOnLastAdam) ∧
    (countermodelCreationUnbridgedAll.facetAffirmed .maleAndFemale ∧
     countermodelCreationUnbridgedAll.createdTogetherEachForOther ∧
     (∃ m f : countermodelCreationUnbridgedAll.PartnerCandidate,
       countermodelCreationUnbridgedAll.isHumanPerson m ∧
       countermodelCreationUnbridgedAll.isHumanPerson f ∧
       m ≠ f ∧
       countermodelCreationUnbridgedAll.eligibleHumanPartner m ∧
       countermodelCreationUnbridgedAll.eligibleHumanPartner f)) ∧
    (countermodelCreationUnbridgedAll.originalSupernaturalLife.isActive = true ∧
     countermodelCreationUnbridgedAll.firstParentsConstitutedInOriginalHolinessAndJustice ∧
     countermodelCreationUnbridgedAll.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation ∧
     countermodelCreationUnbridgedAll.gardenWorkAsJoyfulCollaborationWithCreator ∧
     countermodelCreationUnbridgedAll.originalHarmonyForeseenYetLostByFirstParentsSin) ∧
    ¬ InBrief380 countermodelCreationUnbridgedAll ∧
    ¬ InBrief381 countermodelCreationUnbridgedAll ∧
    ¬ InBrief383 countermodelCreationUnbridgedAll ∧
    ¬ InBrief384 countermodelCreationUnbridgedAll ∧
    ¬ CreationOfManInBriefPredicates countermodelCreationUnbridgedAll := by
  have hb := countermodelCreationUnbridgedAll_satisfies_body
  refine ⟨hb,
    body_directly_entails_inBrief382 countermodelCreationUnbridgedAll hb,
    body_directly_entails_inBrief380_core countermodelCreationUnbridgedAll hb,
    body_directly_entails_inBrief381_core countermodelCreationUnbridgedAll hb,
    body_directly_entails_inBrief383_core countermodelCreationUnbridgedAll hb,
    body_directly_entails_inBrief384_core countermodelCreationUnbridgedAll hb,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h380; exact h380.2.2.2
  · intro h381; exact h381.2.2.1
  · intro h383; exact h383.2.2.2
  · intro h384; exact h384.2.2.2.2.2
  · intro hbun; exact hbun.ib380.2.2.2

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Proves all five implicit bridge structures (`IP-1260 .. IP-1264`) are strictly
uninhabitable on `countermodelCreationUnbridgedAll`.
-/
theorem countermodel_creation_bridges_uninhabitable :
    ¬ IP1260_EPIVLiturgicalFatherStewardshipBridge
        (countermodelCreationUnbridgedAll.facetAffirmed .imagoDei)
        countermodelCreationUnbridgedAll.cosmosOrderedForManAndManOffersCosmosToGod
        countermodelCreationUnbridgedAll.stewardshipAct
        countermodelCreationUnbridgedAll.stewardshipVocationSharesDivineProvidence
        countermodelCreationUnbridgedAll.epFourFatherFormedLikenessAndRuleOverCreatures ∧
    ¬ IP1261_PaulinePredestinationImageBridge
        countermodelCreationUnbridgedAll.calledToShareDivineLifeByKnowledgeLove
        countermodelCreationUnbridgedAll.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology
        countermodelCreationUnbridgedAll.firstAdamPatternedOnLastAdam
        countermodelCreationUnbridgedAll.predestinedToReproduceImageOfIncarnateSon ∧
    ¬ IP1262_Rom8FirstbornFraternityBridge
        countermodelCreationUnbridgedAll.secondAdamAssumesRoleToSaveImage
        countermodelCreationUnbridgedAll.allHumanPersonsTrulyKindred
        countermodelCreationUnbridgedAll.christFirstbornAmongManySiblings ∧
    ¬ IP1263_GS12FirstCommunionPriorityBridge
        (∀ s : BiologicalSexKind, countermodelCreationUnbridgedAll.personalDignityEqual s)
        countermodelCreationUnbridgedAll.createdTogetherEachForOther
        countermodelCreationUnbridgedAll.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
        countermodelCreationUnbridgedAll.partnershipConstitutesFirstFormOfCommunionGS12 ∧
    ¬ IP1264_ParadiseHappinessFromFriendshipBridge
        countermodelCreationUnbridgedAll.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
        countermodelCreationUnbridgedAll.originalSupernaturalLife
        countermodelCreationUnbridgedAll.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
        countermodelCreationUnbridgedAll.gardenWorkAsJoyfulCollaborationWithCreator
        countermodelCreationUnbridgedAll.originalHarmonyForeseenYetLostByFirstParentsSin
        countermodelCreationUnbridgedAll.fromFriendshipFlowedHappinessInParadiseForManAndWoman := by
  have hb := countermodelCreationUnbridgedAll_satisfies_body
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.imagoServiceStewardshipToEPIVDoxology
      (hb.fourfoldGenesisPlaceAffirmed .imagoDei)
      hb.cosmicOfferingAndGlory.1
      hb.providentStewardshipDuty.2.2.2.2.2.2.2.1
      hb.providentStewardshipDuty.2.2.1
  · intro hip1
    exact hip1.adamTypologyToFilialPredestination
      hb.capaxDeiAndCreativeLove.2.2.1
      hb.christologicalArchetype.1
      hb.christologicalArchetype.2.1
  · intro hip2
    exact hip2.kinshipAndRedemptiveExemplarToFirstborn
      hb.christologicalArchetype.2.2
      hb.solidarityDeonticLaw.2.1
  · intro hip3
    exact hip3.complementarityToPrimordialCommunionPriority
      (fun s => (hb.equalDignityAndGoodDifferentiation.2.2.2.2.2.2 s).1)
      hb.willedForEachOtherAndAnimalExclusion.1
      hb.spousalComplementarity
  · intro hip4
    exact hip4.originalJusticeToCausalEdenicBeatitude
      hb.originalFriendshipHarmony
      hb.originalHolinessAndJustice.2.2.1
      hb.tripartiteHarmonyAndImmortality.1
      hb.gardenCollaborationAndSustenance.1
      hb.forfeitedByFirstParentsSin

end FormalCCC.Models.Pillar1.CreationOfMan
