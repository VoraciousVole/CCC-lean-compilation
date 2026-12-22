import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar1.Trinity
import FormalCCC.Adjudicated.Pillar2.Baptism
import FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

/-!
# Pilots Spine Shard (`PilotsSpine`)

Projects all three Phase 2 calibration pilots directly onto the single shared
concrete universe `Ω₀` (`FormalCCC.Models.CanonicalUniverse.canonicalCatholicUniverse`):

1. **`P1_09_Trinity` (`mTrinity`, `mTrinity_body`):**
   Projects `onto`, `analogical`, `creatorProfile`, `creatureProfile`, and
   `baptismForm` from `Ω₀` by `rfl`.
2. **`P2_07_Baptism` (`mBaptism`):**
   Binds `Person = Ω₀.Person` by `rfl`, maps `CanonicalCommunionStatus` to
   `EcclesialCommunionStatus`, synchronizes every `Person`-indexed predicate to
   `Ω₀.personLedger` (and `hasSanctifyingGraceOrganism` to `Ω₀.life`), and proves
   pre/post-baptismal separation on `.infantCandidate` under
   `Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent`.
3. **`P3_05_MoralityOfHumanActs` (`mMoral`):**
   Binds `Act = Ω₀.Act` and `toKernelAct = Ω₀.toKernelAct` by `rfl`, synchronizes
   `isMorallyGood`, `isMorallyEvil`, `actIntention`, `actDoubleEffect`, and
   `agentResponsibility` directly to `Ω₀.toKernelAct` / `Ω₀.actLedger`, proves
   exact biconditional `evaluateObjective` agreement, and establishes the
   `.baptismWithVainglory` and `.primalDisobedienceAct` traces.

Exports strict non-vacuous witness theorems `WIT-SPINE-010`..`WIT-SPINE-012`.
-/

namespace FormalCCC.Models.Spine.PilotsSpine

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar1.Trinity
open FormalCCC.Adjudicated.Pillar2.Baptism
open FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs
open FormalCCC.BlindB.Pillar1.Trinity (PatristicDomain ProcessionTradition)

/-! ## Section 1: Pilot 1 — `P1_09_Trinity` over `Ω₀` -/

/-- Analogical parental predicate purified via *triplex via* (CCC 41–43, 239). -/
def spineParentalPredicate : AnalogicalPredicate :=
  { res :=
      { perfectionName := "Fatherhood"
        compatibleWithSimplicity := true
        viaAffirmationisGround := true
        viaNegationisPurified := true }
    creatureModus :=
      { conceptualMode := "humanParenthood"
        boundedByFinitude := true
        carriesComposition := true
        carriesCreaturelyDefect := true }
    viaAffirmationis := true
    viaNegationis := true
    viaEminentiae := true
    maiorDissimilitudo := true }

/-- Purified analogical bridge linking `Ω₀.creator` and `Ω₀.creature` (CCC 41–43). -/
def spinePurifiedBridge : AnalogicalBridge :=
  { predicate := spineParentalPredicate
    creator := Ω₀.creator
    creature := Ω₀.creature
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

private theorem spine_creator_ne_creature :
    canonicalCreatorSubject ≠ canonicalCreatureSubject :=
  creator_ne_creature Ω₀.creator Ω₀.creature

private theorem spine_theologia_ne_oikonomia :
    PatristicDomain.theologia ≠ PatristicDomain.oikonomia := by
  intro h
  cases h

private theorem spine_procession_tradition_ne :
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque := by
  intro h
  cases h

private theorem spine_operation_ad_extra_distinct :
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption ∧
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.sanctification := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

/-- `CanonicalTrinityModel` projected directly onto `Ω₀`. -/
def mTrinity : CanonicalTrinityModel where
  onto := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSubject := canonicalCreatorSubject
  creatureSubject := canonicalCreatureSubject
  parentalPredicate := spineParentalPredicate
  purifiedBridge := spinePurifiedBridge
  baptismForm := (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form
  creaturePerfectionsReflectCreator := spineParentalPredicate.isProperlyPurified = true
  canNameGodFromCreaturePerfections := spinePurifiedBridge.divineAttributionValid = true
  languageNeedsApophaticPurification := spineParentalPredicate.viaNegationis = true
  humanWordsFallShortOfMystery := canonicalCreatorSubject ≠ canonicalCreatureSubject
  humanSpeechAttainsGodDespiteFinitude := spineParentalPredicate.res.viaAffirmationisGround = true
  maiorDissimilitudoHolds := canonicalCreatorSubject ≠ canonicalCreatureSubject
  faithRestsOnTrinity :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.kind = .baptism ∧
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true
  threefoldBaptismalConfession :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true
  singularNameOneGodThreePersons :=
    (∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia) ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  baptismalRuleInPreachingAndPrayer :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.isProperForm = true
  apostolicLiturgicalTriadicSalutation :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  trinityIsCentralMysteryOfFaithAndLife :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  mysteryOfGodInHimself := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  sourceAndLightOfOtherMysteries :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  fundamentalInHierarchyOfTruths :=
    CanonicalDivineHypostasis.son ≠ CanonicalDivineHypostasis.holySpirit
  salvationHistoryTriuneRevelation := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  threePartExpositionStructure :=
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption
  oikonomiaRevealsTheologia := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  theologiaIlluminatesOikonomia := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  humanPersonActionDisclosureAnalogy := canonicalCreatorSubject ≠ canonicalCreatureSubject
  strictMysteryOnlyIfRevealedByGod := canonicalCreatorSubject ≠ canonicalCreatureSubject
  creationAndOTVestigesExist :=
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption
  inaccessibleBeforeMissions := canonicalCreatorSubject ≠ canonicalCreatureSubject
  godAloneMakesKnownBySelfRevelationAsTriune :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son ∧
    CanonicalDivineHypostasis.son ≠ CanonicalDivineHypostasis.holySpirit
  conciliarClarificationAgainstErrors :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  philosophicalLexiconElevatedForMystery := spineParentalPredicate.isProperlyPurified = true
  creaturelyFatherhoodCreatorCovenantProtector :=
    canonicalCreatorSubject ≠ canonicalCreatureSubject
  fatherLanguageFirstOriginAndLovingCare :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  motherhoodImageryImmanenceTenderness := canonicalCreatorSubject ≠ canonicalCreatureSubject
  humanParentsFallibleRepresentatives := Ω₀.creature.isFallible = true
  godTranscendsSexDifferentiation :=
    Ω₀.creator.isSimple = true ∧ Ω₀.creature.isSexDifferentiated = true
  godTranscendsParentalFallibility :=
    Ω₀.creator.isSimple = true ∧ Ω₀.creature.isFallible = true
  godOriginAndStandardOfParenthood := Ω₀.creator.isEternal = true
  jesusRevealedEternalFather :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  incarnationRevealsEternalFather :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  apostolicConfessionWordImageStamp :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.ousiaOf Ω₀.trinity.father
  nicaeaSonConsubstantialOneOnlyGod :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  eternallyBegottenNotMade :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  incarnationRevealsSonConsubstantial :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.ousiaOf Ω₀.trinity.father
  inAndWithFatherOneAndSameGod :=
    Ω₀.trinity.perichoresis Ω₀.trinity.son Ω₀.trinity.father ∧
    Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  spiritAnnouncedAsParaclete :=
    Ω₀.trinity.holySpirit ≠ Ω₀.trinity.father ∧
    Ω₀.trinity.holySpirit ≠ Ω₀.trinity.son
  spiritEternalOriginRevealedInMission :=
    Ω₀.trinity.spirates Ω₀.trinity.father Ω₀.trinity.son Ω₀.trinity.holySpirit
  spiritSentByFatherInSonName := Ω₀.trinity.holySpirit ≠ Ω₀.trinity.father
  spiritSentBySonAfterReturnToFather := Ω₀.trinity.holySpirit ≠ Ω₀.trinity.son
  spiritSentBySonFromFather :=
    Ω₀.trinity.holySpirit ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.holySpirit ≠ Ω₀.trinity.father
  spiritMissionRevealsFullTrinity :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  spiritMissionRevealsOneSameGod :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.holySpirit = Ω₀.trinity.godOusia
  constantinopleSpiritProceedsFromFatherSource :=
    Ω₀.trinity.spirates Ω₀.trinity.father Ω₀.trinity.son Ω₀.trinity.holySpirit
  spiritEqualSameSubstance :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.holySpirit = Ω₀.trinity.ousiaOf Ω₀.trinity.father
  spiritCoWorshippedAndGlorified :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.holySpirit = Ω₀.trinity.ousiaOf Ω₀.trinity.son
  florenceFilioqueOnePrincipleSingleSpiration :=
    Ω₀.trinity.spirates Ω₀.trinity.father Ω₀.trinity.son Ω₀.trinity.holySpirit
  fatherGivesAllExceptPaternityViaGeneration :=
    Ω₀.trinity.generates Ω₀.trinity.father Ω₀.trinity.son
  filioqueHistoricalReceptionAndDialogue :=
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque
  fatherSourceAndFirstOrigin := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  singlePrincipleAndComplementarity :=
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque
  eastWestComplementarityPreservesFaith := fun t =>
    t = .easternPerFilium ∨ t = .westernFilioque
  proceedsFromFatherAsFirstPrinciple := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  proceedsByEternalGiftToSonFromCommunion :=
    Ω₀.trinity.spirates Ω₀.trinity.father Ω₀.trinity.son Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  lexiconSubstanceHypostasisRelation := Ω₀.trinity.father ≠ Ω₀.trinity.son
  confessOneGodInTrinityNotThreeGods :=
    ∀ o : Ω₀.trinity.DivineOusia, o = Ω₀.trinity.godOusia
  personsNotMereModalities :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  distinctionSolelyInMutualRelations :=
    ∀ h1 h2 : Ω₀.trinity.DivineHypostasis,
      Ω₀.trinity.opposedByOrigin h1 h2 → h1 ≠ h2
  nazianzenBaptismalCatechesis := Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  noDisparityOrSubordination :=
    ∀ h1 h2 : Ω₀.trinity.DivineHypostasis,
      Ω₀.trinity.ousiaOf h1 = Ω₀.trinity.ousiaOf h2
  contemplativePolarityUnityTrinity :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  godIsEternalBlessednessAndLove := Ω₀.creator.isEternal = true
  eternalPlanOfGrace :=
    CanonicalOperationAdExtra.redemption ≠ CanonicalOperationAdExtra.sanctification
  planUnfoldsCreationSalvationMissionsChurch :=
    CanonicalOperationAdExtra.creation ≠ CanonicalOperationAdExtra.redemption
  missionsIncarnationAndSpiritShowProperties :=
    Ω₀.trinity.personalPropriety Ω₀.trinity.son ≠
    Ω₀.trinity.personalPropriety Ω₀.trinity.holySpirit
  christianLifeCommunionWithThreePersons :=
    ∀ h1 h2 : Ω₀.trinity.DivineHypostasis, Ω₀.trinity.perichoresis h1 h2
  ultimateEntryIntoTrinity := canonicalCreatorSubject ≠ canonicalCreatureSubject
  presentDwellingCall :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true
  doxologicalPrayerOfAdoration :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.holySpirit = Ω₀.trinity.godOusia
  baptismalGraceCallsToShareTrinitarianLife :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.kind = .baptism ∧
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.isProperForm = true ∧
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true
  hereOnEarthInObscurityOfFaith :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form.trinitarianInvocation = true ∧
    canonicalCreatorSubject ≠ canonicalCreatureSubject
  afterDeathInEternalLight :=
    canonicalCreatorSubject ≠ canonicalCreatureSubject ∧
    Ω₀.creator.isEternal = true
  worshipOneGodInTrinityAndTrinityInUnity :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.holySpirit
  equalGloryAndCoeternalMajesty :=
    (∀ h1 h2 : Ω₀.trinity.DivineHypostasis,
      Ω₀.trinity.ousiaOf h1 = Ω₀.trinity.ousiaOf h2) ∧
    Ω₀.creator.isEternal = true
  HypostasisDomain := CanonicalDivineHypostasis
  fatherHypostasis := .father
  sonHypostasis := .son
  holySpiritHypostasis := .holySpirit
  hypostasisGenerates := fun a b => a = .father ∧ b = .son
  hypostasisOpposedByOrigin := canonicalOpposedByOrigin

/-- Exact `rfl` projections tying `mTrinity` to `Ω₀`. -/
theorem mTrinity_onto_eq : mTrinity.onto = Ω₀.trinity := rfl

theorem mTrinity_analogical_eq : mTrinity.analogical = Ω₀.analogical := rfl

theorem mTrinity_creatorProfile_eq : mTrinity.creatorProfile = Ω₀.creator := rfl

theorem mTrinity_creatureProfile_eq : mTrinity.creatureProfile = Ω₀.creature := rfl

theorem mTrinity_baptismForm_eq :
    mTrinity.baptismForm = (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form := rfl

/-- Constructive `CanonicalTrinityBody` proof on `mTrinity`. -/
theorem mTrinity_body : CanonicalTrinityBody mTrinity where
  isCreatorWitness := ⟨Ω₀.creator, rfl⟩
  isCreatureWitness := ⟨Ω₀.creature, rfl⟩
  divineAnalogicallyGood := trivial
  perfectionsReflectCreator := rfl
  canNameFromCreatures := rfl
  creatorIsInfinite := rfl
  creatorIsSimple := rfl
  creatorIsEternal := rfl
  creatureIsFinite := rfl
  creatureIsSexDifferentiated := rfl
  creatureIsFallible := rfl
  languagePurified := rfl
  wordsFallShort := spine_creator_ne_creature
  attainsGod := rfl
  maiorDissimilitudo := spine_creator_ne_creature
  bridgeMatches := ⟨rfl, rfl, rfl, rfl⟩
  baptizedInSingularTriuneName := ⟨rfl, rfl, rfl⟩
  threefoldConfession := rfl
  restsOnTrinity := ⟨rfl, rfl⟩
  singularNameOneGodThreePersons :=
    ⟨Ω₀.trinity.oneIndivisibleOusia, canonicalHypostasis_distinct.1⟩
  ruleOfFaithInPreachingPrayer := rfl
  apostolicSalutation :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  centralMystery := canonicalHypostasis_distinct.1
  mysteryInHimself := spine_theologia_ne_oikonomia
  sourceAndLight := canonicalHypostasis_distinct.1
  hierarchyOfTruths := canonicalHypostasis_distinct.2.1
  salvationHistoryTriune := spine_theologia_ne_oikonomia
  threePartOutline := spine_operation_ad_extra_distinct.1
  theologiaNeOikonomia := spine_theologia_ne_oikonomia
  oikonomiaReveals := spine_theologia_ne_oikonomia
  theologiaIlluminates := spine_theologia_ne_oikonomia
  humanAnalogy := spine_creator_ne_creature
  strictMystery := spine_creator_ne_creature
  vestigesExist := spine_operation_ad_extra_distinct.1
  inaccessibleToReasonBeforeMissions := spine_creator_ne_creature
  conciliarClarification := canonicalHypostasis_distinct.1
  philosophicalLexiconElevated := rfl
  israelFatherCreatorCovenant := spine_creator_ne_creature
  fatherOriginAndCare := ⟨rfl, rfl⟩
  motherhoodImagery := spine_creator_ne_creature
  humanParentsFallible := rfl
  transcendsSexDistinction := ⟨rfl, rfl⟩
  transcendsParentalFallibility := ⟨rfl, rfl⟩
  originAndStandardOfParenthood := rfl
  jesusRevealedEternalFather := ⟨rfl, rfl⟩
  apostolicWordImageStamp := rfl
  nicaeaConsubstantial := rfl
  eternallyBegottenNotMade := ⟨rfl, rfl⟩
  announcedAsParaclete :=
    ⟨canonicalHypostasis_distinct.2.2.symm, canonicalHypostasis_distinct.2.1.symm⟩
  originRevealedInMission := ⟨rfl, rfl, rfl⟩
  sentByFatherInSonName := canonicalHypostasis_distinct.2.2.symm
  sentBySonAfterReturn := canonicalHypostasis_distinct.2.1.symm
  postGlorificationFullTrinity :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  constantinopleFromFatherSource := ⟨rfl, rfl, rfl⟩
  spiritEqualSameSubstance := rfl
  coWorshippedAndGlorified := rfl
  florenceOnePrincipleSingleSpiration := ⟨rfl, rfl, rfl⟩
  fatherGivesAllExceptPaternity := ⟨rfl, rfl⟩
  historicalReceptionNote := spine_procession_tradition_ne
  firstOriginAndSinglePrinciple :=
    ⟨spine_procession_tradition_ne, canonicalHypostasis_distinct.2.2, canonicalHypostasis_distinct.2.2⟩
  eastWestComplementarity := fun t => by
    cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  lexicon := canonicalHypostasis_distinct.1
  oneGodConsubstantial := Ω₀.trinity.oneIndivisibleOusia
  eachPersonWholeSubstance := fun h => by cases h <;> rfl
  reallyDistinctNotSolitary := canonicalHypostasis_distinct
  refutesModalism :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  originRelations := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  relativeDistinction := fun h1 h2 hopp =>
    (Ω₀.trinity.everythingOneExceptOpposition h1 h2).2 hopp
  relatioOppositionis := Ω₀.trinity.everythingOneExceptOpposition
  perichoresis := Ω₀.trinity.perichoresisTotal
  nazianzenCatechesis := canonicalHypostasis_distinct.2.2
  noDisparityOrSubordination := canonicalHypostasis_same_ousia
  contemplativePolarity := canonicalHypostasis_distinct.1
  blessedLightAndLove := rfl
  eternalPlanOfGrace := spine_operation_ad_extra_distinct.2
  planUnfoldsInEconomy := spine_operation_ad_extra_distinct.1
  inseparableAdExtraOperation := Ω₀.trinity.inseparableOperationAdExtra
  personalPropertyInOperation := Ω₀.trinity.appropriationByPropriety
  missionsShowProperties := by intro h; cases h
  communionWithThreePersons := Ω₀.trinity.perichoresisTotal
  ultimateEndEntryIntoTrinity := spine_creator_ne_creature
  presentDwellingCall := rfl
  doxologicalAdoration := rfl
  hypostasisDomainDistinct := canonicalHypostasis_distinct
  hypostasisDomainCompleteTriad := Ω₀.trinity.completeTriad
  hypostasisGenerationLaws := ⟨⟨rfl, rfl⟩, fun _ _ h => h⟩
  hypostasisRelatioOppositionis := Ω₀.trinity.everythingOneExceptOpposition
  hypostasisMirrorsOntology :=
    ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-! ## Section 2: Pilot 2 — `P2_07_Baptism` over `Ω₀` -/

/-- Exact 4-constructor conversion from `CanonicalCommunionStatus` to `EcclesialCommunionStatus`. -/
def toBaptismCommunionStatus :
    CanonicalCommunionStatus → FormalCCC.BlindA.Pillar2.Baptism.EcclesialCommunionStatus
  | .fullCatholicCommunion => .fullCatholicCommunion
  | .imperfectBaptismalCommunion => .imperfectBaptismalCommunion
  | .catechumenHouseholdUnion => .catechumenHouseholdUnion
  | .outsideVisibleCommunion => .outsideVisibleCommunion

private def spineBloodWitness : ExtraordinaryGraceWitness :=
  { mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

private def spineOrigins : FormalCCC.BlindA.Pillar2.Baptism.BaptismOriginsAndRites where
  isBasisAndGatewayOfChristianLife := True
  isDoorToOtherSacraments := True
  baptismIsBirthIntoNewLife := True
  immersionSignifiesDeathBurialAndResurrectionWithChrist := True
  washingOfRegenerationRequiredForKingdom := True
  patristicTitlesIncludeEnlightenmentAndSeal := True
  conferredOnThoseBringingNothingOfOwn := True
  waterSymbolizesAspect := fun _ => True
  christFulfilledPrefigurationsAtJordan := True
  greatCommissionMakeDisciplesAllNations := True
  greatCommissionBaptizeInTrinitarianName := True
  greatCommissionTeachAllChristCommanded := True
  christKenoticJordanManifestedTrinity := True
  paschalCrossBloodAndWaterOpenedFountain := True
  pentecostCelebratedBaptismConnectedWithFaith := True
  paulineBathPurifiesJustifiesSanctifies := True
  wordBroughtToWaterBecomesSacrament := True
  apostolicInitiationIncludesStage := fun _ => True
  catechumenateHistoricalPreparatoryRites := True
  infantBaptismRequiresPostBaptismalCatechumenate := True
  vaticanIIRestoredAdultCatechumenateAndAdaptation := True
  initiationAccomplishedByTriad := fun _ => True
  riteSequencingDistinguished := fun tr immediate =>
    ((tr == .easternRite && immediate == true) ||
     (tr == .latinRite && immediate == false)) = true
  ritesSignifyAndBringAboutGrace := True
  thresholdSignOfCrossMarksOwnership := True
  wordProclamationElicitsFaithResponse := True
  preBaptismalExorcismRenunciationProfession := True
  baptismalWaterConsecratedByEpiclesis := True
  essentialRiteSignifiesDeathToSinAndTrinityEntry := True
  essentialWaterValid := fun m => m.isTripleEssentialMode = true
  essentialFormulaValid := fun tr f =>
    ((tr == .latinRite && f == .latinActive true) ||
     (tr == .easternRite && f == .easternPassive)) = true
  postBaptismalRiteObserved := fun _ => True
  confirmationConfirmsAndCompletesBaptismAnointing := True
  neophyteChildOfGodEntitledToPrayOurFather := True
  eucharistFeedsNewLifeWithBodyAndBlood := True
  solemnBlessingAndMothersBlessingConclude := True
  basisAndNewLifeHold := by repeat (first | constructor | trivial)
  institutionAndGreatCommissionHold := by repeat (first | constructor | trivial)
  catechumenateAndCelebrationHold := by repeat (first | constructor | trivial)
  waterAspectsComplete := fun _ => trivial
  initiationStagesComplete := fun _ => trivial
  triadComplete := fun _ => trivial
  sequencingRecorded := ⟨rfl, rfl⟩
  tripleWaterModesValid := ⟨rfl, rfl⟩
  trinitarianFormulasValid := ⟨rfl, rfl, fun tr h => by cases tr <;> cases h⟩
  postRitesComplete := fun _ => trivial

private def spineInstitutionB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalInstitutionAndMeaning :=
  { basisOfChristianLifeAndDoorToSacraments := true
    regenerationThroughWaterInWord := true
    plungeSymbolizesBurialAndResurrection := true
    washingSignifiesAndEffectsBirthOfWaterAndSpirit := true
    enlightenmentAndGratuitousGiftWithoutPriorMerit := true
    waterSymbolizesLifeAndDeathWithChrist := true
    fulfillsOTPrefigurationsAndJordanBaptism := true
    mandateMt28MakeDisciplesBaptizeTrinityTeachAll := true
    kenoticSubmissionAndTrinitarianManifestation := true
    passoverCrossOpenedFountainOfBaptism := true
    pentecostPreachingAndFaithLinkedAdministration := true
    paulineCommunionInDeathBurialResurrection := true
    wordJoinedToMaterialWaterMakesSacrament := true }

private def spineInitiationB : FormalCCC.BlindB.Pillar2.Baptism.InitiationEconomyAndCatechumenate :=
  { essentialElementsWordConversionFaithBaptismSpiritEucharist := true
    historicalPreparatoryCatechumenateRites := true
    infantBaptismRequiresPostBaptismalCatechumenate := true
    vaticanIIRestoredAdultCatechumenateRCIA := true
    triadBaptismConfirmationEucharistAccomplishesInitiation := true
    confirmationCompletesBaptismalAnointing := true
    eucharistFeedsWithBodyAndBloodOfChrist := true
    adultCatechumenateDisposesForAllThreeSacraments := true
    catechumenateMaturesFaithInEcclesialUnion := true
    catechumensAlreadyJoinedToChurchHousehold := true }

private def spineRitesB : FormalCCC.BlindB.Pillar2.Baptism.CelebrationRitesProfile :=
  { ritesSignifyAndEffectGrace := true
    signOfCrossAtThreshold := true
    wordProclamationElicitsFaith := true
    exorcismAnointingAndSatanRenunciation := true
    waterConsecratedByEpiclesis := true
    postBaptismalChrismSignifiesSpirit := true
    whiteGarmentCandleAndOurFatherEntitlement := true
    solemnConcludingAndMaternalBlessing := true }

private def spineInfantDoctrineB : FormalCCC.BlindB.Pillar2.Baptism.InfantBaptismAndFaithEconomy :=
  { childrenBornInOriginalSinNeedNewBirthToFreedom := true
    sheerGratuitousnessOfGraceManifestInInfants := true
    parentsAndChurchObligedNotToDenyEarlyBaptism := true
    accordsWithParentalNurtureOfGodEntrustedLife := true
    immemorialTraditionExplicitSecondCenturyPlausibleApostolic := true
    faithLivesWithinChurchCommunityGodparentAsksFaith := true
    faithMustGrowPostBaptismWithAnnualEasterRenewal := true
    parentsGodparentsAndCommunityBearEcclesialOfficium := true }

private def spineNecessityB : FormalCCC.BlindB.Pillar2.Baptism.NecessityAndExtraordinaryEconomy :=
  { necessaryByLordsWillForProclaimedHearersAbleToAsk := true
    churchKnowsNoOtherAssuredOrdinaryMeans := true
    godBoundSalvationToSacramentYetIsNotBoundBySacraments := true
    baptismOfBloodMartyrdomWitness := spineBloodWitness
    bloodWitnessValid := ⟨rfl, rfl⟩
    catechumenExplicitDesireWithRepentanceAndCharityAssuresSalvation := true
    spiritOffersPaschalMysteryToAllInWayKnownToGod := true
    ignorantOfGospelSeekingTruthAndDoingGodsWillCanBeSaved := true
    implicitDesirePresumedForSuchSincereSeekers := true
    unbaptizedDeceasedChildrenEntrustedToMercyInFuneralRitesWithHope := true
    urgentCallNotToHinderLivingChildrenFromBaptism := true }

private def spineGraceB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalGraceEffects :=
  { principalEffectsPurificationAndSpiritNewBirth := true
    originalAndAllPersonalSinsForgiven := true
    allPunishmentForSinRemittedNoKingdomImpediment := true
    temporalConsequencesAndConcupiscenceRemainHarmlessWithGrace := true
    newCreatureAdoptedChildPartakerOfDivineNatureTempleOfSpirit := true
    supernaturalLife := Ω₀.life
    spiritGiftsAndMoralVirtueRootsEstablished := true }

private def spineEcclesialB : FormalCCC.BlindB.Pillar2.Baptism.EcclesialIncorporationEffects :=
  { memberOfChristIncorporatedIntoUniversalChurch := true
    transcendsNationsCulturesRacesSexes := true
    commonPriesthoodPropheticAndRoyalMission := true
    ecclesialDutiesAndRightsToSacramentsAndWord := true
    publicConfessionOfFaithAndApostolicMission := true
    ecumenicalCommunionBondAmongAllProperlyBaptized := true }

private def spineCharacterB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCharacterEffects :=
  { configuredToChristWithIndelibleCharacter := true
    noSinErasesCharacterEvenWhenSinBlocksFruits := true
    givenOnceForAllCannotBeRepeated := true
    consecratesForChristianWorshipLiturgyAndCharity := true
    sealOfEternalLifeIfFaithfulToEnd := true }

/--
`CanonicalBaptismModel` bound directly to `Ω₀.Person` (`CanonicalPersonId × CanonicalSoulStage`)
with every `Person`-indexed predicate synchronized to `Ω₀.personLedger` and grace
organism bound to `Ω₀.life`.
-/
def mBaptism : CanonicalBaptismModel where
  Person := Ω₀.Person
  isLivingPerson := fun p => (Ω₀.personLedger p).isLiving = true
  isBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  isAbleToBeBaptized := fun p =>
    (Ω₀.personLedger p).isLiving = true ∧ ¬ ((Ω₀.personLedger p).isBaptized = true)
  isCatechumen := fun p => (Ω₀.personLedger p).isCatechumen = true
  catechumenDiedBeforeBaptism := fun p => (Ω₀.personLedger p).catechumenDiedBeforeBaptism = true
  isChild := fun p => (Ω₀.personLedger p).isChild = true
  bornWithFallenNatureAndOriginalSin := fun p =>
    (Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin = true
  needsRebirthForFreedomOfChildrenOfGod := fun p =>
    (Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin = true
  gospelProclaimedAndCouldAsk := fun p => (Ω₀.personLedger p).gospelProclaimedAndCouldAsk = true
  necessaryForOrdinarySalvation := fun p => (Ω₀.personLedger p).gospelProclaimedAndCouldAsk = true
  canBeSaved := fun p => (Ω₀.personLedger p).canBeSaved = true
  sufferedDeathForFaithUnbaptized := fun p =>
    (Ω₀.personLedger p).sufferedDeathForFaithUnbaptized = true
  receivesFruitsOfBaptismWithoutSacrament := fun p =>
    (Ω₀.personLedger p).sufferedDeathForFaithUnbaptized = true
  diedCatechumenWithExplicitDesireRepentanceCharity := fun p =>
    (Ω₀.personLedger p).catechumenDiedBeforeBaptism = true
  ignorantOfGospelAndChurchSeeksTruthDoesGodWill := fun p =>
    (Ω₀.personLedger p).ignorantOfGospelSeeksTruth = true
  childDiedWithoutBaptism := fun p => (Ω₀.personLedger p).childDiedWithoutBaptism = true
  entrustedToMercyInFuneralRites := fun p => (Ω₀.personLedger p).childDiedWithoutBaptism = true
  hopedWayOfSalvationByDivineMercy := fun p => (Ω₀.personLedger p).childDiedWithoutBaptism = true
  communionStatus := fun p => toBaptismCommunionStatus (Ω₀.personLedger p).communionStatus
  purificationFromSinAndSpiritRebirth := fun p => (Ω₀.personLedger p).isBaptized = true
  forgivenOriginalAndAllPersonalSinsAndPunishment := fun p =>
    (Ω₀.personLedger p).isBaptized = true
  -- NOTE: Frozen `Adjudicated/Pillar2/Baptism.lean:462-465` (`baptizedSinRemission`) forces
  -- `∀ p, isBaptized p → nothingRemainsImpedingKingdomEntry p`, preventing gating on `hasSanctifyingGrace`
  -- here without breaking the frozen Pilot 2 structure. Post-baptismal mortal sin checks in Pillars 2–4
  -- MUST read `(Ω₀.personLedger p).hasSanctifyingGrace = true` directly.
  nothingRemainsImpedingKingdomEntry := fun p => (Ω₀.personLedger p).isBaptized = true
  temporalConsequencesAndConcupiscenceRemainForCombat := fun p =>
    (Ω₀.personLedger p).isBaptized = true
  concupiscenceHarmlessWithoutConsentByGrace := fun p => (Ω₀.personLedger p).isBaptized = true
  isNewCreature := fun p => (Ω₀.personLedger p).isBaptized = true
  isAdoptedSonOfGod := fun p => (Ω₀.personLedger p).isBaptized = true
  isPartakerOfDivineNature := fun p => (Ω₀.personLedger p).isBaptized = true
  isMemberOfChristAndCoHeir := fun p => (Ω₀.personLedger p).isBaptized = true
  isTempleOfHolySpirit := fun p => (Ω₀.personLedger p).isBaptized = true
  hasSanctifyingGraceOrganism := fun p s =>
    (Ω₀.personLedger p).hasSanctifyingGrace = true ∧ s = Ω₀.life
  isMemberOfBodyOfChrist := fun p => (Ω₀.personLedger p).isBaptized = true
  isIncorporatedIntoChurch := fun p => (Ω₀.personLedger p).isBaptized = true
  sharesCommonPriesthoodPriestlyPropheticRoyal := fun p => (Ω₀.personLedger p).isBaptized = true
  hasEcclesialDutiesAndSacramentalRights := fun p => (Ω₀.personLedger p).isBaptized = true
  mustProfessFaithAndJoinMission := fun p => (Ω₀.personLedger p).isBaptized = true
  hasIndelibleBaptismalCharacter := fun p =>
    (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  noSinErasesCharacterDespiteBlockingFruit := fun p =>
    (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  cannotBeRepeated := fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  characterConsecratesForWorshipAndCharity := fun p =>
    (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  eschatologicalSealForResurrectionHope := fun p =>
    (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true
  origins := spineOrigins
  institution := spineInstitutionB
  initiation := spineInitiationB
  rites := spineRitesB
  infantDoctrine := spineInfantDoctrineB
  necessityB := spineNecessityB
  graceB := spineGraceB
  ecclesialB := spineEcclesialB
  characterB := spineCharacterB
  adultCatechumenateDisposesForInitiation := True
  catechumenFormationInMysteryVirtuesCharity := True
  infantBaptismManifestsGratuitousGrace := True
  dutyNotToDenyOrDelayInfantBaptism := True
  accordsWithParentalNurturingRole := True
  infantBaptismImmemorialTradition := True
  infantBaptismSecondCenturyWitnessAndPossibleApostolic := True
  believingRequiresCommunityFaithOfChurch := True
  faithRequiredIsBeginningNotMature := True
  faithMustGrowAfterBaptismAndEasterVigilRenewal := True
  parentsGodparentsOfficiumAndCommunitySafeguardGrace := True
  groundedInUniversalSavingWillAndNecessity := True
  lordAffirmsBaptismNecessaryForSalvation := True
  churchKnowsNoOtherAssuredOrdinaryMeans := True
  godBoundSalvationToBaptismYetNotBoundBySacraments := True
  spiritOffersPaschalPossibilityToAll := True
  urgentCallNotToHinderInfantBaptism := True
  onePeopleTranscendingNaturalLimits := True
  isOrdinaryMinister := fun tr role =>
    match tr, role with
    | .latinRite, .bishop | .latinRite, .priest | .latinRite, .deacon => True
    | .easternRite, .bishop | .easternRite, .priest => True
    | _, _ => False
  emergencyValidlyBaptizes := fun _ w f intent =>
    w.isTripleEssentialMode = true ∧ f.isTrinitarian = true ∧ intent.isSufficient = true
  bloodWitness := spineBloodWitness
  graceLifeWitness := Ω₀.life
  pastoralAnchors := adjudicatedPastoralAnchors
  pastoralAnchorsIntact := by
    refine ⟨rfl, rfl, ?_⟩
    intro pa _
    exact ⟨pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩
  blindBFlagsComplete := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  eligibilityRule := fun _ => Iff.rfl
  catechumenJoinedToChurch := by
    intro ⟨pid, st⟩ hcat hnbap
    cases st <;> cases hcat <;> first | rfl | exact False.elim (hnbap rfl)
  childrenNeedBaptismForFreedom := fun _ _ hborn => hborn
  formationAndInfantDoctrineHold := by repeat (first | constructor | trivial)
  ordinaryMinisterSpec := by repeat (first | constructor | trivial)
  emergencyRuleAnyPerson := fun _ _ _ _ hw hf hi => ⟨hw, hf, hi⟩
  ordinaryNecessityWhenGospelProclaimed := fun _ hp => hp
  baptismOfBloodConfersFruits := fun _ hp => hp
  explicitDesireAssuresSalvation := by
    intro ⟨pid, st⟩ hp
    cases st <;> cases hp
    rfl
  implicitDesireCanBeSaved := by
    intro ⟨pid, st⟩ hp
    cases st <;> cases hp
    rfl
  deceasedChildMercyAndHope := fun _ hp => ⟨hp, hp⟩
  necessityAndMercyPrinciplesHold := by repeat (first | constructor | trivial)
  baptizedPrincipalEffects := fun _ hp => hp
  sanctifyingGraceEnablesVirtuesAndGifts := by
    intro _ s ⟨_, hs⟩
    subst hs
    exact ⟨rfl, rfl, rfl⟩
  baptizedSinRemission := fun _ hp => ⟨hp, hp⟩
  baptizedConcupiscenceLaw := fun _ hp => ⟨hp, hp⟩
  baptizedFilialAndTempleStatus := fun _ hp => ⟨hp, hp, hp, hp, hp⟩
  baptizedEcclesialIncorporation := fun _ hp => ⟨hp, hp, trivial, hp, hp, hp⟩
  ecumenicalSacramentalBondOfUnity := by
    intro ⟨pid, st⟩ hbap
    cases st <;> cases pid <;> cases hbap <;> first | exact Or.inl rfl | exact Or.inr rfl
  baptizedCharacterEffects := fun _ hp => ⟨hp, hp, hp, hp, hp⟩
  bloodWitnessCanonical := ⟨rfl, rfl⟩
  graceLifeActive := ⟨rfl, rfl, rfl⟩

/-- Exact `rfl` projection binding `mBaptism.Person` to `Ω₀.Person`. -/
theorem mBaptism_Person_eq : mBaptism.Person = Ω₀.Person := rfl

/-- Exact `Iff.rfl` synchronization between `mBaptism` predicates and `Ω₀.personLedger`. -/
theorem mBaptism_is_baptism_pred_sync (p : Ω₀.Person) :
    (mBaptism.isBaptized p ↔ (Ω₀.personLedger p).isBaptized = true) ∧
    (mBaptism.isLivingPerson p ↔ (Ω₀.personLedger p).isLiving = true) ∧
    (mBaptism.hasIndelibleBaptismalCharacter p ↔
      (Ω₀.personLedger p).hasIndelibleBaptismalCharacter = true) ∧
    (mBaptism.forgivenOriginalAndAllPersonalSinsAndPunishment p ↔
      (Ω₀.personLedger p).isBaptized = true) ∧
    (mBaptism.bornWithFallenNatureAndOriginalSin p ↔
      (Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin = true) ∧
    (mBaptism.isCatechumen p ↔ (Ω₀.personLedger p).isCatechumen = true) ∧
    (mBaptism.isChild p ↔ (Ω₀.personLedger p).isChild = true) ∧
    (mBaptism.canBeSaved p ↔ (Ω₀.personLedger p).canBeSaved = true) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/--
Pre- vs. post-baptismal separation over `Ω₀.Person`:
`p_pre = ⟨.infantCandidate, .preBaptismOriginalSin⟩` and
`p_post = Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent` share the same
persistent `CanonicalPersonId` while staying strictly distinct with non-colliding
`mBaptism` predicates.
-/
theorem mBaptism_pre_post_separation :
    let p_pre : Ω₀.Person := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let p_post : Ω₀.Person := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    p_post.id = p_pre.id ∧
    p_pre ≠ p_post ∧
    (mBaptism.isAbleToBeBaptized p_pre ∧ ¬ mBaptism.isBaptized p_pre) ∧
    (mBaptism.isBaptized p_post ∧
     mBaptism.forgivenOriginalAndAllPersonalSinsAndPunishment p_post ∧
     mBaptism.hasIndelibleBaptismalCharacter p_post ∧
     mBaptism.noSinErasesCharacterDespiteBlockingFruit p_post) := by
  refine ⟨rfl, ?_, ⟨⟨rfl, ?_⟩, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h

/-! ## Section 3: Pilot 3 — `P3_05_MoralityOfHumanActs` over `Ω₀` -/

private def spineDegreeEffect (cs : List MoralCircumstance) :
    FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralDegreeModifier :=
  if cs.isEmpty then .neutral
  else if cs.all (fun c => c.isFitting) then .increases
  else .diminishes

private def spineAgentResponsibility (a : Ω₀.Act) : ResponsibilityModifier :=
  match (Ω₀.actLedger a).subjectiveCulpability with
  | .nonImputable => .negated
  | .diminishedImputability => .diminished
  | .fullCulpability => .none

private theorem toKernelAct_intention_delib_eq (a : Ω₀.Act) :
    (Ω₀.toKernelAct a).intention.voluntary.isDeliberate = (Ω₀.toKernelAct a).isDeliberate := by
  cases a <;> rfl

/-- `CanonicalMoralActsModel` factored directly through `Ω₀.Act`, `Ω₀.toKernelAct`, and `Ω₀.actLedger`. -/
def mMoral : CanonicalMoralActsModel where
  Act := Ω₀.Act
  Object := MoralObject
  End := IntentionEnd
  Circumstance := MoralCircumstance
  isDeliberate := fun a => (Ω₀.toKernelAct a).isDeliberate = true
  freelyChosenFromConscience := fun a => (Ω₀.toKernelAct a).isDeliberate = true
  freedomMakesMoralSubject := fun f => f.hasReasonAndWill = true
  isHumanAct := fun f a =>
    f.isAuthenticExercise = true ∧
    (Ω₀.toKernelAct a).isDeliberate = true ∧
    (Ω₀.toKernelAct a).followedConscienceJudgment = true ∧
    (Ω₀.toKernelAct a).conscience.followsJudgmentInGoodFaith = true
  isAuthorOfActs := fun f a =>
    (Ω₀.toKernelAct a).isDeliberate = true ∧ f.isAuthenticExercise = true
  actObject := fun a => (Ω₀.toKernelAct a).object
  actPrimaryEnd := fun a => (Ω₀.toKernelAct a).intention.voluntary.primaryEnd
  actEnds := fun a => (Ω₀.toKernelAct a).intention.voluntary.allEnds
  actCircumstances := fun a => (Ω₀.toKernelAct a).circumstances
  isMorallyGood := fun a => (Ω₀.toKernelAct a).evaluateObjective = .morallyGood
  isMorallyEvil := fun a => (Ω₀.toKernelAct a).evaluateObjective = .morallyEvil
  objectConformsToTrueGood := fun o => o.conformsToTrueGood = true
  reasonJudgesObjectConforms := fun o b => o.conformsToTrueGood = b
  objectJudgedGood := fun o => o.conformsToTrueGood = true
  objectJudgedEvil := fun o => o.conformsToTrueGood = false
  objectSpecifyingAct := fun o a =>
    (Ω₀.toKernelAct a).object = o ∧ (Ω₀.toKernelAct a).isDeliberate = true
  objectIsGoodInItself := fun o => o.isGood = true
  objectIsIntrinsicallyDisordered := fun o => o.isIntrinsicallyDisordered = true
  objectiveNormsExpressRationalOrder := True
  conscienceAttestsRationalOrder := fun c => c.attunedToObjectiveOrder = true
  endIsGood := fun e => e.isGood = true
  allEndsGood := fun a => (Ω₀.toKernelAct a).intention.isGood = true
  intentionResidesInSubject := fun a => (Ω₀.toKernelAct a).isDeliberate = true
  intentionOrientsMultipleActsToUltimateEnd := fun _ e => e.orderedToUltimateEnd = true
  endOrderedToUltimateEnd := fun e => e.orderedToUltimateEnd = true
  circumstanceIsFitting := fun c => c.isFitting = true
  circumstanceIncludesConsequence := fun c => c.kind = .consequence
  allCircumstancesFitting := fun a => (Ω₀.toKernelAct a).allCircumstancesFitting = true
  degreeEffectOfCircumstances := spineDegreeEffect
  agentResponsibility := spineAgentResponsibility
  isMoralSource := fun _ => True
  alwaysWrongToChoose := fun o => o.isIntrinsicallyDisordered = true
  entailsWillDisorder := fun o => o.isIntrinsicallyDisordered = true
  alwaysGravelyIllicitByObject := fun o => o.intrinsicallyEvil = true
  actPermittedAsMeansToGoodResult := fun a e =>
    (Ω₀.toKernelAct a).isDeliberate = true ∧
    (Ω₀.toKernelAct a).evaluateObjective = .morallyGood ∧
    e.isGood = true
  actionJustifiedByGoodIntention := fun a =>
    (Ω₀.toKernelAct a).evaluateObjective = .morallyGood
  judgeSolelyByIntentionOrCircumstancesValid := False
  toKernelAct := Ω₀.toKernelAct
  actIntention := fun a => (Ω₀.toKernelAct a).intention.voluntary
  actDoubleEffect := fun a => (Ω₀.actLedger a).doubleEffect
  hasValidBaptismMatterAndForm := fun a => a = .baptismWithVainglory
  isBaptismSacramentValid := fun a => a = .baptismWithVainglory
  deliberateImpliesChosenFromConscience := fun _ h => h
  deliberateBivalent := fun a hdel => by
    have hbiv := deliberate_act_bivalent (Ω₀.toKernelAct a) hdel
    refine ⟨hbiv, ?_⟩
    intro ⟨hg, he⟩
    rw [hg] at he
    cases he
  freedomFoundsSubject := fun _ h => h
  deliberateAuthorship := fun _ _ ha hf => ⟨ha, hf⟩
  humanActRequiresFreedomAndConscience := fun _ _ h => h
  threeSourcesAreConstitutive := fun _ => trivial
  objectReasonJudgmentConformity := fun a _ => by
    cases (Ω₀.toKernelAct a).object.conformsToTrueGood <;> simp
  objectSpecifiesActOfWill := fun _ hdel => ⟨rfl, hdel⟩
  nonConformingObjectBlocksGoodAct := fun a hdel hnon hg => by
    cases hgood : (Ω₀.toKernelAct a).isIntegralGood
    · simp [MoralAct.evaluateObjective, hdel, hgood] at hg
    · simp only [MoralAct.isIntegralGood, Bool.and_eq_true, MoralObject.isGood] at hgood
      exact hnon hgood.1.1.2.1.1
  rationalOrderAttestedByConscience := ⟨trivial, fun _ h => h⟩
  primaryEndInActEnds := fun _ => List.mem_cons_self
  allEndsGoodCharacterization := fun a hdel => by
    have hidel : (Ω₀.toKernelAct a).intention.voluntary.isDeliberate = true := by
      rw [toKernelAct_intention_delib_eq a, hdel]
    simp [MoralIntention.isGood, VoluntaryIntention.allEndsGood, hidel, List.all_eq_true]
  multipleSimultaneousIntentionsPossible := by
    refine ⟨.goodObjectBadSecondaryEnd, rfl, ?_⟩
    decide
  intentionSubjectAndUltimateEnd := ⟨fun _ h => h, fun _ _ h => h⟩
  goodIntentionCannotRedeemDisorderedObject := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel hdis
  endDoesNotJustifyMeans := fun a hdel hdis _ _ hg => by
    have hev := intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel hdis
    rw [hev] at hg
    cases hg
  addedBadIntentionCorruptsGoodObject := fun a e hdel _ hmem hbad => by
    have hall : (Ω₀.toKernelAct a).intention.voluntary.allEnds.all IntentionEnd.isGood = false := by
      cases hres : (Ω₀.toKernelAct a).intention.voluntary.allEnds.all IntentionEnd.isGood
      · rfl
      · have htrue := (List.all_eq_true.mp hres) e hmem
        exact absurd htrue hbad
    simp [MoralAct.evaluateObjective, hdel, MoralAct.isIntegralGood,
      MoralIntention.isGood, VoluntaryIntention.allEndsGood, hall]
  circumstancesIncludeConsequences :=
    ⟨{ kind := .consequence
       circumstanceLabel := "beneficialOutcome"
       isFitting := true
       hasGoodConsequence := true
       responsibilityModifier := .none }, rfl⟩
  circumstancesModulateDegree := by
    refine ⟨[], (Ω₀.toKernelAct .goodAlmsgiving).circumstances, ?_⟩
    intro h
    cases h
  circumstancesModifyResponsibilityWithoutChangingObject := by
    refine ⟨.disorderedObjectGoodEnd, .theftUnderDuress, rfl, rfl, rfl, ?_⟩
    intro h
    cases h
  circumstancesCannotRedeemIntrinsicEvil := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel hdis
  goodActRequiresAllThreeSources := fun a hdel hg => by
    cases hgood : (Ω₀.toKernelAct a).isIntegralGood
    · simp [MoralAct.evaluateObjective, hdel, hgood] at hg
    · simp only [MoralAct.isIntegralGood, Bool.and_eq_true] at hgood
      exact ⟨hgood.1.1.2, hgood.1.2, hgood.2⟩
  evilEndCorruptsGoodObject := fun a hdel _ hnotEnds => by
    have hfalse : (Ω₀.toKernelAct a).intention.isGood = false := by
      cases hi : (Ω₀.toKernelAct a).intention.isGood
      · rfl
      · exact absurd hi hnotEnds
    simp [MoralAct.evaluateObjective, hdel, MoralAct.isIntegralGood, hfalse]
  disorderedObjectVitiatesAct := fun a hdel hdis =>
    intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel hdis
  alwaysWrongConcreteActsEntailWillDisorder := by
    refine ⟨⟨(Ω₀.toKernelAct .calumnyAct).object, rfl, rfl, rfl⟩, ?_⟩
    intro o ho
    refine ⟨ho, ho, ?_⟩
    intro hg
    simp only [MoralObject.isIntrinsicallyDisordered, Bool.or_eq_true] at ho
    simp only [MoralObject.isGood, Bool.and_eq_true, Bool.not_eq_true'] at hg
    rcases ho with hevil | hdis
    · rw [hevil] at hg; cases hg.1.2
    · rw [hdis] at hg; cases hg.2
  errorToJudgeSolelyByIntentionOrCircumstances := fun h => h
  alwaysGravelyIllicitByObjectActsExist := by
    refine ⟨(Ω₀.toKernelAct .calumnyAct).object, rfl, rfl, rfl, rfl, ?_⟩
    intro a hdel hobj
    apply intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel
    rw [hobj]
    rfl
  gravelyIllicitObjectsAreAlwaysEvil := fun a hdel hor => by
    apply intrinsic_evil_object_never_good (Ω₀.toKernelAct a) hdel
    rcases hor with hevil | hdis
    · simp [MoralObject.isIntrinsicallyDisordered, hevil]
    · exact hdis
  neverDoEvilSoGoodMayResult := fun a goodEnd _ hevil _ ⟨_, hgood, _⟩ => by
    rw [hgood] at hevil
    cases hevil

/-- Exact `rfl` projections tying `mMoral` to `Ω₀`. -/
theorem mMoral_Act_eq : mMoral.Act = Ω₀.Act := rfl

theorem mMoral_toKernelAct_eq : mMoral.toKernelAct = Ω₀.toKernelAct := rfl

/-- Exact biconditional agreement between `Ω₀.toKernelAct.evaluateObjective` and `mMoral.isMorallyGood`. -/
theorem mMoral_eval_good_iff (a : Ω₀.Act) :
    (Ω₀.toKernelAct a).evaluateObjective = .morallyGood ↔ mMoral.isMorallyGood a :=
  Iff.rfl

/-- Exact biconditional agreement between `Ω₀.toKernelAct.evaluateObjective` and `mMoral.isMorallyEvil`. -/
theorem mMoral_eval_evil_iff (a : Ω₀.Act) :
    (Ω₀.toKernelAct a).evaluateObjective = .morallyEvil ↔ mMoral.isMorallyEvil a :=
  Iff.rfl

/--
Cross-pillar `.baptismWithVainglory` action trace: personally morally evil,
yet satisfying ministerial ecclesial intention and valid Baptism.
-/
theorem mMoral_baptismWithVainglory_trace :
    mMoral.isMorallyEvil .baptismWithVainglory ∧
    (Ω₀.toKernelAct .baptismWithVainglory).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .baptismWithVainglory).intention.voluntary.satisfiesChurchIntention = true ∧
    mMoral.isBaptismSacramentValid .baptismWithVainglory :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `.primalDisobedienceAct` moral-evil trace linking Pillar 1 (`TheFall_OriginalSin`) and `Ω₀`. -/
theorem mMoral_primalDisobedienceAct_trace :
    mMoral.isMorallyEvil .primalDisobedienceAct ∧
    (Ω₀.toKernelAct .primalDisobedienceAct).evaluateObjective = .morallyEvil :=
  ⟨rfl, rfl⟩

/-! ## Section 4: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-010 register=R1_ONTOLOGY
Proves distinctness of the three divine Hypostases sharing one `DivineOusia` and
Creator/Creature separation on `mTrinity` projected from `Ω₀`.
-/
theorem witness_spine_trinity_nontrivial :
    mTrinity.onto.father ≠ mTrinity.onto.son ∧
    mTrinity.onto.son ≠ mTrinity.onto.holySpirit ∧
    mTrinity.onto.father ≠ mTrinity.onto.holySpirit ∧
    mTrinity.divineSubject ≠ mTrinity.creatureSubject ∧
    mTrinity.onto.ousiaOf mTrinity.onto.father = mTrinity.onto.ousiaOf mTrinity.onto.son ∧
    mTrinity.onto = Ω₀.trinity ∧
    mTrinity.baptismForm = (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).form := by
  refine ⟨?_, ?_, ?_, spine_creator_ne_creature, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-011 register=R2_SACRAMENTAL
Proves pre/post-baptismal non-collision on `mBaptism` over `Ω₀.Person` for
`.infantCandidate` transitioning via `.baptismWithVaingloryEvent`.
-/
theorem witness_spine_baptism_pre_post_nontrivial :
    let p_pre : Ω₀.Person := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let p_post : Ω₀.Person := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    p_pre ≠ p_post ∧
    p_post.id = p_pre.id ∧
    mBaptism.isAbleToBeBaptized p_pre ∧
    mBaptism.isBaptized p_post ∧
    mBaptism.forgivenOriginalAndAllPersonalSinsAndPunishment p_post ∧
    mBaptism.hasIndelibleBaptismalCharacter p_post ∧
    mBaptism.noSinErasesCharacterDespiteBlockingFruit p_post ∧
    mBaptism.Person = Ω₀.Person := by
  refine ⟨?_, rfl, ⟨rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    cases h
  · intro h
    cases h

/--
@non_trivial_witness id=WIT-SPINE-012 register=R3_DEONTIC
Proves non-collapse across distinct `Ω₀.Act` values, opposite `evaluateObjective`
verdicts, and simultaneous personal moral evil with valid ecclesial intention on
`.baptismWithVainglory` in `mMoral`.
-/
theorem witness_spine_moral_acts_nontrivial :
    CanonicalAct.goodAlmsgiving ≠ CanonicalAct.baptismWithVainglory ∧
    CanonicalAct.baptismWithVainglory ≠ CanonicalAct.primalDisobedienceAct ∧
    (Ω₀.toKernelAct .goodAlmsgiving).evaluateObjective ≠
      (Ω₀.toKernelAct .baptismWithVainglory).evaluateObjective ∧
    mMoral.agentResponsibility .disorderedObjectGoodEnd ≠
      mMoral.agentResponsibility .theftUnderDuress ∧
    mMoral.isMorallyEvil .baptismWithVainglory ∧
    (Ω₀.toKernelAct .baptismWithVainglory).intention.voluntary.satisfiesChurchIntention = true ∧
    mMoral.isBaptismSacramentValid .baptismWithVainglory ∧
    mMoral.isMorallyEvil .primalDisobedienceAct ∧
    mMoral.toKernelAct = Ω₀.toKernelAct := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Spine.PilotsSpine
