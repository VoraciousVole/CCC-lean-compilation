import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.ImplicitPremises.Trinity
import FormalCCC.Adjudicated.Pillar1.Trinity

/-!
Constructive Model Witnesses and Unbridged Countermodels for Pilot 1
(`P1_09_Trinity_TheFather`: `CCC 41..43`, `232..267`).

1. Instantiates ALL three structures from `FormalCCC.Adjudicated.Pillar1.Trinity`:
   - `CanonicalTrinityModel` (`witnessTrinityModel`)
   - `CanonicalTrinityBody` (`witnessTrinityBody`)
   - `TrinityInBriefPredicates` (`witnessTrinityInBrief`, derived via
     `body_entails_trinity_inBrief` from `witnessIP001 .. witnessIP009`)
   together with `witnessIP010` and `analogical_triplex_via_purifies_fatherhood`.
2. Proves non-triviality and anti-collapse (`|DivineHypostasis| = 3`,
   `|Entity| >= 2`, Creator ≠ Creature, opposed origin relations, distinct
   procession traditions and Patristic domains) via non-trivial witness
   theorems.
3. Constructs unbridged countermodels (`countermodelUnbridged265`,
   `countermodelMissingIP007`, `countermodelMissingIP008`, and
   `countermodelUnbridgedAll`) proving that omitting `IP-001 .. IP-009` leaves
   `CanonicalTrinityBody` and direct `InBrief267` satisfiable while falsifying
   `InBrief261 .. InBrief266`.
-/

namespace FormalCCC.Models.Pillar1.Trinity

open FormalCCC.Kernel
open FormalCCC.ImplicitPremises.Trinity
open FormalCCC.Adjudicated.Pillar1.Trinity
open FormalCCC.BlindB.Pillar1.Trinity (PatristicDomain ProcessionTradition)

/-!
### 1. Concrete Non-Trivial Kernel Carriers (`CCC 41..43, 232..260`)
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
@provenance ccc_id=252 span=0..377 register=R1_ONTOLOGY
@provenance ccc_id=253 span=0..513 register=R1_ONTOLOGY
@provenance ccc_id=254 span=0..548 register=R1_ONTOLOGY
@provenance ccc_id=255 span=0..741 register=R1_ONTOLOGY
-/

/-- Distinct external operations of the Triune God in salvation history (`CCC 258`). -/
inductive WitnessOperationAdExtra where
  | creation
  | redemption
  | sanctification
  deriving DecidableEq, Repr, BEq

/-- Origin opposition between distinct divine Hypostases (`relatio oppositionis`, `CCC 255`). -/
def witnessOpposedByOrigin (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem witnessOpposedByOrigin_refl_false (h : CanonicalDivineHypostasis) :
    ¬ witnessOpposedByOrigin h h := by
  cases h <;>
    simp [witnessOpposedByOrigin, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem witnessOpposedByOrigin_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : witnessOpposedByOrigin h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [witnessOpposedByOrigin, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology (`CCC 252..258`). -/
def witnessOntology : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessOperationAdExtra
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
  opposedByOrigin := witnessOpposedByOrigin
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (witnessOpposedByOrigin_refl_false h1)
    · exact ⟨Or.inr (witnessOpposedByOrigin_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Infinite, simple, eternal Creator domain profile (`CCC 41..43`). -/
def witnessCreatorDomain : CreatorDomain :=
  { label := "TriuneCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

/-- Finite, composite, temporal, sex-differentiated, fallible creature profile (`CCC 41..43, 239`). -/
def witnessCreatureDomain : CreatureDomain :=
  { label := "HumanParent"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

/-- Domain-separated analogical predication system blocking univocal finitude leaks (`CCC 41..43`). -/
def witnessAnalogicalSystem : AnalogicalPredicationSystem where
  Entity := DomainSubject
  isCreator := fun x => ∃ c, x = .divine c
  isCreature := fun x => ∃ cr, x = .creature cr
  analogicallyGood := fun x =>
    match x with
    | .divine c => c.isSimple = true
    | .creature cr => cr.isFinite = true
  finiteSpatiotemporal := fun x =>
    match x with
    | .divine _ => False
    | .creature cr => cr.isFinite = true
  creatorCreatureDisjoint := fun _ h => by
    rcases h with ⟨⟨_, hc⟩, ⟨_, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun _ hx hfin => by
    rcases hx with ⟨_, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun _ hx hgood => by
    rcases hx with ⟨_, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun _ _ hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

/-- Analogical parental predicate purified via *triplex via* (`CCC 41..43, 239`). -/
def witnessParentalPredicate : AnalogicalPredicate :=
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

/-- Purified analogical bridge separating Creator perfection from creaturely limits (`CCC 41..43`). -/
def witnessPurifiedBridge : AnalogicalBridge :=
  { predicate := witnessParentalPredicate
    creator := witnessCreatorDomain
    creature := witnessCreatureDomain
    divineAttributionValid := true
    purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }

/-- Proper Trinitarian baptismal sacramental form linking Pillar 1 and Pillar 2 (`CCC 232, 249, 1240`). -/
def witnessBaptismForm : SacramentalForm :=
  { kind := .baptism
    isProperForm := true
    trinitarianInvocation := true }

private theorem creator_ne_creature_witness :
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain :=
  creator_ne_creature witnessCreatorDomain witnessCreatureDomain

private theorem patristic_theologia_ne_oikonomia :
    PatristicDomain.theologia ≠ PatristicDomain.oikonomia := by
  intro h
  cases h

private theorem procession_tradition_ne :
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque := by
  intro h
  cases h

private theorem operation_ad_extra_distinct :
    WitnessOperationAdExtra.creation ≠ WitnessOperationAdExtra.redemption ∧
    WitnessOperationAdExtra.redemption ≠ WitnessOperationAdExtra.sanctification := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

/-!
### 2. Concrete Instantiation of `CanonicalTrinityModel`, `CanonicalTrinityBody`, `IP-001..IP-010`, and `TrinityInBriefPredicates`
@provenance ccc_id=232 span=0..278 register=R1_ONTOLOGY
@provenance ccc_id=233 span=0..213 register=R1_ONTOLOGY
@provenance ccc_id=234 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=235 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=236 span=0..655 register=R1_ONTOLOGY
@provenance ccc_id=237 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=238 span=0..452 register=R1_ONTOLOGY
@provenance ccc_id=239 span=0..886 register=R1_ONTOLOGY
@provenance ccc_id=240 span=0..338 register=R1_ONTOLOGY
@provenance ccc_id=241 span=0..249 register=R1_ONTOLOGY
@provenance ccc_id=242 span=0..481 register=R1_ONTOLOGY
@provenance ccc_id=243 span=0..359 register=R1_ONTOLOGY
@provenance ccc_id=244 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=245 span=0..778 register=R1_ONTOLOGY
@provenance ccc_id=246 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=247 span=0..628 register=R1_ONTOLOGY
@provenance ccc_id=248 span=0..885 register=R1_ONTOLOGY
@provenance ccc_id=249 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=250 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=251 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=256 span=0..1085 register=R1_ONTOLOGY
@provenance ccc_id=257 span=0..758 register=R1_ONTOLOGY
@provenance ccc_id=258 span=0..722 register=R1_ONTOLOGY
@provenance ccc_id=259 span=0..434 register=R1_ONTOLOGY
@provenance ccc_id=260 span=0..895 register=R1_ONTOLOGY
-/

/--
Constructive inhabited `CanonicalTrinityModel` grounded in non-trivial ontology,
analogical domain separation, and sacramental baptismal form (`CCC 41..43, 232..267`).
-/
def witnessTrinityModel : CanonicalTrinityModel where
  onto := witnessOntology
  analogical := witnessAnalogicalSystem
  creatorProfile := witnessCreatorDomain
  creatureProfile := witnessCreatureDomain
  divineSubject := .divine witnessCreatorDomain
  creatureSubject := .creature witnessCreatureDomain
  parentalPredicate := witnessParentalPredicate
  purifiedBridge := witnessPurifiedBridge
  baptismForm := witnessBaptismForm
  creaturePerfectionsReflectCreator := witnessParentalPredicate.isProperlyPurified = true
  canNameGodFromCreaturePerfections := witnessPurifiedBridge.divineAttributionValid = true
  languageNeedsApophaticPurification := witnessParentalPredicate.viaNegationis = true
  humanWordsFallShortOfMystery :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  humanSpeechAttainsGodDespiteFinitude := witnessParentalPredicate.res.viaAffirmationisGround = true
  maiorDissimilitudoHolds :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  faithRestsOnTrinity :=
    witnessBaptismForm.kind = .baptism ∧ witnessBaptismForm.trinitarianInvocation = true
  threefoldBaptismalConfession := witnessBaptismForm.trinitarianInvocation = true
  singularNameOneGodThreePersons :=
    (∀ o : witnessOntology.DivineOusia, o = witnessOntology.godOusia) ∧
    witnessOntology.father ≠ witnessOntology.son
  baptismalRuleInPreachingAndPrayer := witnessBaptismForm.isProperForm = true
  apostolicLiturgicalTriadicSalutation :=
    witnessOntology.father ≠ witnessOntology.son ∧
    witnessOntology.son ≠ witnessOntology.holySpirit
  trinityIsCentralMysteryOfFaithAndLife :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  mysteryOfGodInHimself := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  sourceAndLightOfOtherMysteries :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  fundamentalInHierarchyOfTruths :=
    CanonicalDivineHypostasis.son ≠ CanonicalDivineHypostasis.holySpirit
  salvationHistoryTriuneRevelation :=
    PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  threePartExpositionStructure :=
    WitnessOperationAdExtra.creation ≠ WitnessOperationAdExtra.redemption
  oikonomiaRevealsTheologia := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  theologiaIlluminatesOikonomia := PatristicDomain.theologia ≠ PatristicDomain.oikonomia
  humanPersonActionDisclosureAnalogy :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  strictMysteryOnlyIfRevealedByGod :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  creationAndOTVestigesExist :=
    WitnessOperationAdExtra.creation ≠ WitnessOperationAdExtra.redemption
  inaccessibleBeforeMissions :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  godAloneMakesKnownBySelfRevelationAsTriune :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son ∧
    CanonicalDivineHypostasis.son ≠ CanonicalDivineHypostasis.holySpirit
  conciliarClarificationAgainstErrors :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  philosophicalLexiconElevatedForMystery :=
    witnessParentalPredicate.isProperlyPurified = true
  creaturelyFatherhoodCreatorCovenantProtector :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  fatherLanguageFirstOriginAndLovingCare :=
    witnessOntology.generates witnessOntology.father witnessOntology.son
  motherhoodImageryImmanenceTenderness :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  humanParentsFallibleRepresentatives := witnessCreatureDomain.isFallible = true
  godTranscendsSexDifferentiation :=
    witnessCreatorDomain.isSimple = true ∧ witnessCreatureDomain.isSexDifferentiated = true
  godTranscendsParentalFallibility :=
    witnessCreatorDomain.isSimple = true ∧ witnessCreatureDomain.isFallible = true
  godOriginAndStandardOfParenthood := witnessCreatorDomain.isEternal = true
  jesusRevealedEternalFather :=
    witnessOntology.generates witnessOntology.father witnessOntology.son
  incarnationRevealsEternalFather :=
    witnessOntology.generates witnessOntology.father witnessOntology.son ∧
    witnessOntology.father ≠ witnessOntology.son
  apostolicConfessionWordImageStamp :=
    witnessOntology.ousiaOf witnessOntology.son = witnessOntology.ousiaOf witnessOntology.father
  nicaeaSonConsubstantialOneOnlyGod :=
    witnessOntology.ousiaOf witnessOntology.son = witnessOntology.godOusia
  eternallyBegottenNotMade :=
    witnessOntology.generates witnessOntology.father witnessOntology.son
  incarnationRevealsSonConsubstantial :=
    witnessOntology.ousiaOf witnessOntology.son = witnessOntology.ousiaOf witnessOntology.father
  inAndWithFatherOneAndSameGod :=
    witnessOntology.perichoresis witnessOntology.son witnessOntology.father ∧
    witnessOntology.ousiaOf witnessOntology.son = witnessOntology.godOusia
  spiritAnnouncedAsParaclete :=
    witnessOntology.holySpirit ≠ witnessOntology.father ∧
    witnessOntology.holySpirit ≠ witnessOntology.son
  spiritEternalOriginRevealedInMission :=
    witnessOntology.spirates witnessOntology.father witnessOntology.son witnessOntology.holySpirit
  spiritSentByFatherInSonName :=
    witnessOntology.holySpirit ≠ witnessOntology.father
  spiritSentBySonAfterReturnToFather :=
    witnessOntology.holySpirit ≠ witnessOntology.son
  spiritSentBySonFromFather :=
    witnessOntology.holySpirit ≠ witnessOntology.son ∧
    witnessOntology.holySpirit ≠ witnessOntology.father
  spiritMissionRevealsFullTrinity :=
    witnessOntology.father ≠ witnessOntology.son ∧
    witnessOntology.son ≠ witnessOntology.holySpirit
  spiritMissionRevealsOneSameGod :=
    witnessOntology.ousiaOf witnessOntology.holySpirit = witnessOntology.godOusia
  constantinopleSpiritProceedsFromFatherSource :=
    witnessOntology.spirates witnessOntology.father witnessOntology.son witnessOntology.holySpirit
  spiritEqualSameSubstance :=
    witnessOntology.ousiaOf witnessOntology.holySpirit = witnessOntology.ousiaOf witnessOntology.father
  spiritCoWorshippedAndGlorified :=
    witnessOntology.ousiaOf witnessOntology.holySpirit = witnessOntology.ousiaOf witnessOntology.son
  florenceFilioqueOnePrincipleSingleSpiration :=
    witnessOntology.spirates witnessOntology.father witnessOntology.son witnessOntology.holySpirit
  fatherGivesAllExceptPaternityViaGeneration :=
    witnessOntology.generates witnessOntology.father witnessOntology.son
  filioqueHistoricalReceptionAndDialogue :=
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque
  fatherSourceAndFirstOrigin :=
    witnessOntology.father ≠ witnessOntology.holySpirit
  singlePrincipleAndComplementarity :=
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque
  eastWestComplementarityPreservesFaith := fun t =>
    t = .easternPerFilium ∨ t = .westernFilioque
  proceedsFromFatherAsFirstPrinciple :=
    witnessOntology.father ≠ witnessOntology.holySpirit
  proceedsByEternalGiftToSonFromCommunion :=
    witnessOntology.spirates witnessOntology.father witnessOntology.son witnessOntology.holySpirit ∧
    witnessOntology.father ≠ witnessOntology.son
  lexiconSubstanceHypostasisRelation :=
    witnessOntology.father ≠ witnessOntology.son
  confessOneGodInTrinityNotThreeGods :=
    ∀ o : witnessOntology.DivineOusia, o = witnessOntology.godOusia
  personsNotMereModalities :=
    witnessOntology.father ≠ witnessOntology.son ∧
    witnessOntology.son ≠ witnessOntology.holySpirit
  distinctionSolelyInMutualRelations :=
    ∀ h1 h2 : witnessOntology.DivineHypostasis,
      witnessOntology.opposedByOrigin h1 h2 → h1 ≠ h2
  nazianzenBaptismalCatechesis :=
    witnessOntology.father ≠ witnessOntology.holySpirit
  noDisparityOrSubordination :=
    ∀ h1 h2 : witnessOntology.DivineHypostasis,
      witnessOntology.ousiaOf h1 = witnessOntology.ousiaOf h2
  contemplativePolarityUnityTrinity :=
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son
  godIsEternalBlessednessAndLove := witnessCreatorDomain.isEternal = true
  eternalPlanOfGrace :=
    WitnessOperationAdExtra.redemption ≠ WitnessOperationAdExtra.sanctification
  planUnfoldsCreationSalvationMissionsChurch :=
    WitnessOperationAdExtra.creation ≠ WitnessOperationAdExtra.redemption
  missionsIncarnationAndSpiritShowProperties :=
    witnessOntology.personalPropriety witnessOntology.son ≠
    witnessOntology.personalPropriety witnessOntology.holySpirit
  christianLifeCommunionWithThreePersons :=
    ∀ h1 h2 : witnessOntology.DivineHypostasis, witnessOntology.perichoresis h1 h2
  ultimateEntryIntoTrinity :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  presentDwellingCall := witnessBaptismForm.trinitarianInvocation = true
  doxologicalPrayerOfAdoration :=
    witnessOntology.ousiaOf witnessOntology.holySpirit = witnessOntology.godOusia
  baptismalGraceCallsToShareTrinitarianLife :=
    witnessBaptismForm.kind = .baptism ∧
    witnessBaptismForm.isProperForm = true ∧
    witnessBaptismForm.trinitarianInvocation = true
  hereOnEarthInObscurityOfFaith :=
    witnessBaptismForm.trinitarianInvocation = true ∧
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain
  afterDeathInEternalLight :=
    DomainSubject.divine witnessCreatorDomain ≠ DomainSubject.creature witnessCreatureDomain ∧
    witnessCreatorDomain.isEternal = true
  worshipOneGodInTrinityAndTrinityInUnity :=
    witnessOntology.father ≠ witnessOntology.son ∧
    witnessOntology.son ≠ witnessOntology.holySpirit ∧
    witnessOntology.father ≠ witnessOntology.holySpirit
  equalGloryAndCoeternalMajesty :=
    (∀ h1 h2 : witnessOntology.DivineHypostasis,
      witnessOntology.ousiaOf h1 = witnessOntology.ousiaOf h2) ∧
    witnessCreatorDomain.isEternal = true
  HypostasisDomain := CanonicalDivineHypostasis
  fatherHypostasis := .father
  sonHypostasis := .son
  holySpiritHypostasis := .holySpirit
  hypostasisGenerates := fun a b => a = .father ∧ b = .son
  hypostasisOpposedByOrigin := witnessOpposedByOrigin

/--
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=232 span=0..278 register=R1_ONTOLOGY
@provenance ccc_id=260 span=0..895 register=R1_ONTOLOGY
Constructive witness proving `CanonicalTrinityBody witnessTrinityModel` is inhabited
without `sorry`, custom `axiom`, or degenerate 1-element collapse.
-/
theorem witnessTrinityBody : CanonicalTrinityBody witnessTrinityModel where
  isCreatorWitness := ⟨witnessCreatorDomain, rfl⟩
  isCreatureWitness := ⟨witnessCreatureDomain, rfl⟩
  divineAnalogicallyGood := rfl
  perfectionsReflectCreator := rfl
  canNameFromCreatures := rfl
  creatorIsInfinite := rfl
  creatorIsSimple := rfl
  creatorIsEternal := rfl
  creatureIsFinite := rfl
  creatureIsSexDifferentiated := rfl
  creatureIsFallible := rfl
  languagePurified := rfl
  wordsFallShort := creator_ne_creature_witness
  attainsGod := rfl
  maiorDissimilitudo := creator_ne_creature_witness
  bridgeMatches := ⟨rfl, rfl, rfl, rfl⟩
  baptizedInSingularTriuneName := ⟨rfl, rfl, rfl⟩
  threefoldConfession := rfl
  restsOnTrinity := ⟨rfl, rfl⟩
  singularNameOneGodThreePersons :=
    ⟨witnessOntology.oneIndivisibleOusia, canonicalHypostasis_distinct.1⟩
  ruleOfFaithInPreachingPrayer := rfl
  apostolicSalutation :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  centralMystery := canonicalHypostasis_distinct.1
  mysteryInHimself := patristic_theologia_ne_oikonomia
  sourceAndLight := canonicalHypostasis_distinct.1
  hierarchyOfTruths := canonicalHypostasis_distinct.2.1
  salvationHistoryTriune := patristic_theologia_ne_oikonomia
  threePartOutline := operation_ad_extra_distinct.1
  theologiaNeOikonomia := patristic_theologia_ne_oikonomia
  oikonomiaReveals := patristic_theologia_ne_oikonomia
  theologiaIlluminates := patristic_theologia_ne_oikonomia
  humanAnalogy := creator_ne_creature_witness
  strictMystery := creator_ne_creature_witness
  vestigesExist := operation_ad_extra_distinct.1
  inaccessibleToReasonBeforeMissions := creator_ne_creature_witness
  conciliarClarification := canonicalHypostasis_distinct.1
  philosophicalLexiconElevated := rfl
  israelFatherCreatorCovenant := creator_ne_creature_witness
  fatherOriginAndCare := ⟨rfl, rfl⟩
  motherhoodImagery := creator_ne_creature_witness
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
  historicalReceptionNote := procession_tradition_ne
  firstOriginAndSinglePrinciple :=
    ⟨procession_tradition_ne, canonicalHypostasis_distinct.2.2, canonicalHypostasis_distinct.2.2⟩
  eastWestComplementarity := fun t => by
    cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  lexicon := canonicalHypostasis_distinct.1
  oneGodConsubstantial := witnessOntology.oneIndivisibleOusia
  eachPersonWholeSubstance := fun h => by cases h <;> rfl
  reallyDistinctNotSolitary := canonicalHypostasis_distinct
  refutesModalism :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩
  originRelations := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  relativeDistinction := fun h1 h2 hopp =>
    (witnessOntology.everythingOneExceptOpposition h1 h2).2 hopp
  relatioOppositionis := witnessOntology.everythingOneExceptOpposition
  perichoresis := witnessOntology.perichoresisTotal
  nazianzenCatechesis := canonicalHypostasis_distinct.2.2
  noDisparityOrSubordination := canonicalHypostasis_same_ousia
  contemplativePolarity := canonicalHypostasis_distinct.1
  blessedLightAndLove := rfl
  eternalPlanOfGrace := operation_ad_extra_distinct.2
  planUnfoldsInEconomy := operation_ad_extra_distinct.1
  inseparableAdExtraOperation := witnessOntology.inseparableOperationAdExtra
  personalPropertyInOperation := witnessOntology.appropriationByPropriety
  missionsShowProperties := by intro h; cases h
  communionWithThreePersons := witnessOntology.perichoresisTotal
  ultimateEndEntryIntoTrinity := creator_ne_creature_witness
  presentDwellingCall := rfl
  doxologicalAdoration := rfl
  hypostasisDomainDistinct := canonicalHypostasis_distinct
  hypostasisDomainCompleteTriad := witnessOntology.completeTriad
  hypostasisGenerationLaws := ⟨⟨rfl, rfl⟩, fun _ _ h => h⟩
  hypostasisRelatioOppositionis := witnessOntology.everythingOneExceptOpposition
  hypostasisMirrorsOntology :=
    ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-!
### 3. Concrete Witnesses for `IP-001 .. IP-010` & `TrinityInBriefPredicates` (`CCC 261..267`)
@provenance ccc_id=261 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=262 span=0..204 register=R1_ONTOLOGY
@provenance ccc_id=263 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=264 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=266 span=0..379 register=R1_ONTOLOGY
@provenance ccc_id=267 span=0..272 register=R1_ONTOLOGY
-/

/-- Concrete witness for `IP-001` (`StrictMysteryTriuneSelfDisclosureBridge`) on `witnessTrinityModel`. -/
theorem witnessIP001 : StrictMysteryTriuneSelfDisclosureBridge
    witnessTrinityModel.strictMysteryOnlyIfRevealedByGod
    witnessTrinityModel.inaccessibleBeforeMissions
    witnessTrinityModel.salvationHistoryTriuneRevelation
    witnessTrinityModel.jesusRevealedEternalFather
    witnessTrinityModel.spiritAnnouncedAsParaclete
    witnessTrinityModel.godAloneMakesKnownBySelfRevelationAsTriune where
  deriveExclusiveTriuneSelfDisclosure := fun _ _ _ _ _ =>
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩

/-- Concrete witness for `IP-002` (`ChristologicalIncarnationIdentityBridge`) on `witnessTrinityModel`. -/
theorem witnessIP002 : ChristologicalIncarnationIdentityBridge
    witnessTrinityModel.onto
    witnessTrinityModel.jesusRevealedEternalFather
    witnessTrinityModel.missionsIncarnationAndSpiritShowProperties
    witnessTrinityModel.incarnationRevealsEternalFather
    witnessTrinityModel.incarnationRevealsSonConsubstantial where
  incarnationManifestsEternalFatherhood := fun hgen _ =>
    ⟨hgen, canonicalHypostasis_distinct.1⟩
  incarnationManifestsConsubstantiality := fun heq _ => heq

/-- Concrete witness for `IP-003` (`HomoousiosPerichoresisEquivalenceBridge`) on `witnessTrinityModel`. -/
theorem witnessIP003 : HomoousiosPerichoresisEquivalenceBridge
    witnessTrinityModel.onto
    witnessTrinityModel.inAndWithFatherOneAndSameGod where
  consubstantialAndPerichoreticMeansInAndWith := fun _ hson _ hper => ⟨hper, hson⟩

/-- Concrete witness for `IP-004` (`ScripturalMissionJn15Bridge`) on `witnessTrinityModel`. -/
theorem witnessIP004 : ScripturalMissionJn15Bridge
    witnessTrinityModel.spiritSentBySonAfterReturnToFather
    witnessTrinityModel.spiritSentBySonFromFather where
  postReturnSendingEqualsFromFather := fun h =>
    ⟨h, canonicalHypostasis_distinct.2.2.symm⟩

/-- Concrete witness for `IP-005` (`OikonomiaToSpiritDeityBridge`) on `witnessTrinityModel`. -/
theorem witnessIP005 : OikonomiaToSpiritDeityBridge
    witnessTrinityModel.onto
    witnessTrinityModel.oikonomiaRevealsTheologia
    witnessTrinityModel.spiritMissionRevealsFullTrinity
    witnessTrinityModel.spiritCoWorshippedAndGlorified
    witnessTrinityModel.spiritMissionRevealsOneSameGod where
  temporalMissionDisclosesSpiritDeity := fun _ _ _ _ _ => rfl

/-- Concrete witness for `IP-006` (`FlorentineAugustinianSpirationBridge`) on `witnessTrinityModel`. -/
theorem witnessIP006 : FlorentineAugustinianSpirationBridge
    witnessTrinityModel.onto
    witnessTrinityModel.fatherSourceAndFirstOrigin
    witnessTrinityModel.fatherGivesAllExceptPaternityViaGeneration
    witnessTrinityModel.singlePrincipleAndComplementarity
    witnessTrinityModel.proceedsFromFatherAsFirstPrinciple
    witnessTrinityModel.proceedsByEternalGiftToSonFromCommunion where
  firstOriginEqualsFirstPrinciple := fun h => h
  generationImpartsSpirationAsEternalGiftFromCommunion := fun hspir _ _ =>
    ⟨hspir, canonicalHypostasis_distinct.1⟩

/-- Concrete witness for `IP-007` (`BaptismalGraceInstrumentalityBridge`) on `witnessTrinityModel`. -/
theorem witnessIP007 : BaptismalGraceInstrumentalityBridge
    witnessTrinityModel.baptismForm
    witnessTrinityModel.eternalPlanOfGrace
    witnessTrinityModel.presentDwellingCall
    witnessTrinityModel.baptismalGraceCallsToShareTrinitarianLife where
  baptismalInvocationConfersCallToTrinitarianGrace := fun hk hp ht _ _ => ⟨hk, hp, ht⟩

/-- Concrete witness for `IP-008` (`FaithObscurityVsBeatificLightBridge`) on `witnessTrinityModel`. -/
theorem witnessIP008 : FaithObscurityVsBeatificLightBridge
    witnessTrinityModel.presentDwellingCall
    witnessTrinityModel.ultimateEntryIntoTrinity
    witnessTrinityModel.hereOnEarthInObscurityOfFaith
    witnessTrinityModel.afterDeathInEternalLight where
  presentIndwellingIsInObscurityOfFaith := fun h => ⟨h, creator_ne_creature_witness⟩
  ultimateUnityIsInEternalLight := fun h => ⟨h, rfl⟩

/-- Concrete witness for `IP-009` (`AthanasianWorshipAndCoeternalMajestyBridge`) on `witnessTrinityModel`. -/
theorem witnessIP009 : AthanasianWorshipAndCoeternalMajestyBridge
    witnessTrinityModel.onto
    witnessTrinityModel.confessOneGodInTrinityNotThreeGods
    witnessTrinityModel.spiritCoWorshippedAndGlorified
    witnessTrinityModel.noDisparityOrSubordination
    witnessTrinityModel.godIsEternalBlessednessAndLove
    witnessTrinityModel.eternallyBegottenNotMade
    witnessTrinityModel.worshipOneGodInTrinityAndTrinityInUnity
    witnessTrinityModel.equalGloryAndCoeternalMajesty where
  doxologicalTrinityInUnitySynthesis := fun _ _ hdist => hdist
  coEqualityAndCoEternitySynthesis := fun hno _ _ _ => ⟨hno, rfl⟩

/-- Concrete witness for `IP-010` (`AnalogicalTriplexViaPaternityBridge`) on `witnessTrinityModel`. -/
theorem witnessIP010 : AnalogicalTriplexViaPaternityBridge
    witnessTrinityModel.analogical
    witnessTrinityModel.creatorProfile
    witnessTrinityModel.creatureProfile
    witnessTrinityModel.godTranscendsSexDifferentiation
    witnessTrinityModel.godTranscendsParentalFallibility where
  triplexViaPurifiesParentalAnalogy := fun _ _ hsimple hsex hfall =>
    ⟨⟨hsimple, hsex⟩, ⟨hsimple, hfall⟩⟩

/--
@provenance ccc_id=261 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=267 span=0..272 register=R1_ONTOLOGY
Constructive instantiation of `TrinityInBriefPredicates witnessTrinityModel` via
`body_entails_trinity_inBrief` using `witnessTrinityBody` and `witnessIP001..witnessIP009`.
-/
theorem witnessTrinityInBrief : TrinityInBriefPredicates witnessTrinityModel :=
  body_entails_trinity_inBrief
    witnessTrinityModel
    witnessTrinityBody
    witnessIP001
    witnessIP002
    witnessIP003
    witnessIP004
    witnessIP005
    witnessIP006
    witnessIP007
    witnessIP008
    witnessIP009

/--
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
@provenance ccc_id=239 span=505..886 register=R1_ONTOLOGY
Verified application of `analogical_triplex_via_purifies_fatherhood` (`IP-010`)
on `witnessTrinityModel`.
-/
theorem witness_analogical_purifies_fatherhood :
    witnessTrinityModel.godTranscendsSexDifferentiation ∧
    witnessTrinityModel.godTranscendsParentalFallibility :=
  analogical_triplex_via_purifies_fatherhood
    witnessTrinityModel
    witnessTrinityBody
    witnessIP010

/--
@provenance ccc_id=242 span=0..481 register=R1_ONTOLOGY
@provenance ccc_id=253 span=0..513 register=R1_ONTOLOGY
@provenance ccc_id=254 span=0..548 register=R1_ONTOLOGY
@provenance ccc_id=255 span=0..741 register=R1_ONTOLOGY
@provenance ccc_id=258 span=0..722 register=R1_ONTOLOGY
Adjudicated guardrail theorems (anti-Modalism, anti-Tritheism, anti-Arianism,
univocal-leak rejection, asymmetric generation, and sacramental coherence)
instantiated concretely on `witnessTrinityModel`.
-/
theorem witness_canonical_guardrails_hold :
    (witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.father =
       witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.son ∧
     witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.son =
       witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.holySpirit ∧
     witnessTrinityModel.onto.father ≠ witnessTrinityModel.onto.son ∧
     witnessTrinityModel.onto.son ≠ witnessTrinityModel.onto.holySpirit ∧
     witnessTrinityModel.onto.father ≠ witnessTrinityModel.onto.holySpirit ∧
     ¬ (∀ x y : witnessTrinityModel.onto.DivineHypostasis, x = y)) ∧
    ((∀ o : witnessTrinityModel.onto.DivineOusia, o = witnessTrinityModel.onto.godOusia) ∧
     (∀ h1 h2 : witnessTrinityModel.onto.DivineHypostasis,
       witnessTrinityModel.onto.ousiaOf h1 = witnessTrinityModel.onto.ousiaOf h2)) ∧
    (witnessTrinityModel.eternallyBegottenNotMade ∧
     witnessTrinityModel.spiritEqualSameSubstance ∧
     witnessTrinityModel.noDisparityOrSubordination ∧
     witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.son =
       witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.father ∧
     witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.holySpirit =
       witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.father) ∧
    witnessTrinityModel.divineSubject ≠ witnessTrinityModel.creatureSubject ∧
    ((∀ x : witnessTrinityModel.onto.DivineHypostasis, ¬ witnessTrinityModel.onto.generates x x) ∧
     (∀ x y : witnessTrinityModel.onto.DivineHypostasis,
       witnessTrinityModel.onto.generates x y → ¬ witnessTrinityModel.onto.generates y x)) ∧
    (witnessTrinityModel.baptismForm.kind = .baptism ∧
     witnessTrinityModel.baptismForm.isProperForm = true ∧
     witnessTrinityModel.baptismForm.trinitarianInvocation = true) := by
  have hm := canonical_blocks_modalist_collapse witnessTrinityModel witnessTrinityBody
  have ht := canonical_blocks_tritheism witnessTrinityModel witnessTrinityBody
  have ha := canonical_blocks_arianism witnessTrinityModel witnessTrinityBody
  have hu := canonical_blocks_univocal_transfer witnessTrinityModel witnessTrinityBody
  have hg := canonical_generation_asymmetric witnessTrinityModel witnessTrinityBody
  have hb := canonical_baptismal_sacramental_coherence witnessTrinityModel witnessTrinityBody
  exact ⟨hm, ht, ha, hu.2, hg, hb⟩

/-!
### 4. AST-Compliant Non-Triviality Witness Theorems (`T1-F08-05`, `T5-ADV-02`)
-/

/--
Constructive non-triviality witness proving real distinction of the three divine
Persons (`father ≠ son`, `son ≠ holySpirit`, `father ≠ holySpirit`) sharing one
indivisible `DivineOusia`, together with Creator/Creature domain distinctness.
@provenance ccc_id=254 span=0..548 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-001 ccc_id=254 span=0..548 register=R1_ONTOLOGY
-/
theorem witnessTrinity_distinct_hypostases_and_domains :
    witnessTrinityModel.onto.father ≠ witnessTrinityModel.onto.son ∧
    witnessTrinityModel.onto.son ≠ witnessTrinityModel.onto.holySpirit ∧
    witnessTrinityModel.onto.father ≠ witnessTrinityModel.onto.holySpirit ∧
    witnessTrinityModel.divineSubject ≠ witnessTrinityModel.creatureSubject ∧
    witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.father =
      witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.son ∧
    witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.son =
      witnessTrinityModel.onto.ousiaOf witnessTrinityModel.onto.holySpirit := by
  refine ⟨canonicalHypostasis_distinct.1,
    canonicalHypostasis_distinct.2.1,
    canonicalHypostasis_distinct.2.2,
    creator_ne_creature_witness,
    rfl, rfl⟩

/--
Joint satisfiability and non-degenerate domain cardinality witness
(`|DivineHypostasis| = 3`, `|Entity| >= 2`) showing `CanonicalTrinityModel`,
`CanonicalTrinityBody`, and `TrinityInBriefPredicates` are jointly inhabited.
@provenance ccc_id=253 span=0..513 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-002 ccc_id=253 span=0..513 register=R1_ONTOLOGY
-/
theorem witnessTrinity_joint_satisfiability_nontrivial :
    ∃ (h1 h2 h3 : witnessTrinityModel.onto.DivineHypostasis)
      (g c : witnessTrinityModel.analogical.Entity),
      h1 ≠ h2 ∧ h2 ≠ h3 ∧ h1 ≠ h3 ∧ g ≠ c ∧
      (∀ h : witnessTrinityModel.onto.DivineHypostasis,
        h = h1 ∨ h = h2 ∨ h = h3) ∧
      witnessTrinityModel.onto.ousiaOf h1 = witnessTrinityModel.onto.ousiaOf h2 ∧
      witnessTrinityModel.onto.ousiaOf h2 = witnessTrinityModel.onto.ousiaOf h3 ∧
      CanonicalTrinityBody witnessTrinityModel ∧
      TrinityInBriefPredicates witnessTrinityModel := by
  refine ⟨.father, .son, .holySpirit,
    .divine witnessCreatorDomain, .creature witnessCreatureDomain,
    canonicalHypostasis_distinct.1,
    canonicalHypostasis_distinct.2.1,
    canonicalHypostasis_distinct.2.2,
    creator_ne_creature_witness,
    witnessOntology.completeTriad,
    rfl, rfl,
    witnessTrinityBody,
    witnessTrinityInBrief⟩

/--
Non-trivial distinctness witness across analogical Creator/Creature domains,
opposed origin relations (`relatio oppositionis`), Patristic *theologia* vs.
*oikonomia* domains, ad-extra operations, and East/West procession traditions.
@provenance ccc_id=43 span=202..468 register=R1_ONTOLOGY
@non_trivial_witness id=WIT-003 ccc_id=43 span=202..468 register=R1_ONTOLOGY
-/
theorem witnessTrinity_analogical_and_tradition_distinctness :
    witnessTrinityModel.divineSubject ≠ witnessTrinityModel.creatureSubject ∧
    witnessTrinityModel.onto.opposedByOrigin
      witnessTrinityModel.onto.father witnessTrinityModel.onto.son ∧
    witnessTrinityModel.onto.opposedByOrigin
      witnessTrinityModel.onto.father witnessTrinityModel.onto.holySpirit ∧
    witnessTrinityModel.onto.opposedByOrigin
      witnessTrinityModel.onto.son witnessTrinityModel.onto.holySpirit ∧
    ProcessionTradition.easternPerFilium ≠ ProcessionTradition.westernFilioque ∧
    PatristicDomain.theologia ≠ PatristicDomain.oikonomia ∧
    WitnessOperationAdExtra.creation ≠ WitnessOperationAdExtra.redemption := by
  refine ⟨creator_ne_creature_witness, ?_, ?_, ?_,
    procession_tradition_ne, patristic_theologia_ne_oikonomia, operation_ad_extra_distinct.1⟩
  · exact witnessOpposedByOrigin_of_ne canonicalHypostasis_distinct.1
  · exact witnessOpposedByOrigin_of_ne canonicalHypostasis_distinct.2.2
  · exact witnessOpposedByOrigin_of_ne canonicalHypostasis_distinct.2.1

/--
@provenance ccc_id=240 span=98..202 register=R1_ONTOLOGY
@provenance ccc_id=254 span=0..548 register=R1_ONTOLOGY
@provenance ccc_id=255 span=0..528 register=R1_ONTOLOGY
Witness confirming `witnessTrinityModel.HypostasisDomain` realizes three distinct
hypostases, asymmetric eternal generation, and *relatio oppositionis*.
-/
theorem witnessTrinity_hypostasisDomain_nontrivial :
    witnessTrinityModel.fatherHypostasis ≠ witnessTrinityModel.sonHypostasis ∧
    witnessTrinityModel.sonHypostasis ≠ witnessTrinityModel.holySpiritHypostasis ∧
    witnessTrinityModel.fatherHypostasis ≠ witnessTrinityModel.holySpiritHypostasis ∧
    (∀ x : witnessTrinityModel.HypostasisDomain,
      ¬ witnessTrinityModel.hypostasisGenerates x x) ∧
    (∀ x y : witnessTrinityModel.HypostasisDomain,
      witnessTrinityModel.hypostasisGenerates x y →
      ¬ witnessTrinityModel.hypostasisGenerates y x) ∧
    witnessTrinityModel.hypostasisOpposedByOrigin
      witnessTrinityModel.fatherHypostasis witnessTrinityModel.sonHypostasis := by
  have hblk := canonical_blocks_hypostasis_domain_collapse witnessTrinityModel witnessTrinityBody
  have hasym := canonical_hypostasis_generation_asymmetric witnessTrinityModel witnessTrinityBody
  refine ⟨hblk.1, hblk.2.1, hblk.2.2.1, hasym.1, hasym.2, ?_⟩
  exact witnessOpposedByOrigin_of_ne canonicalHypostasis_distinct.1

/-!
### 5. Unbridged *In Brief* Countermodels (`DIV-P1-18`)
Prove that `CanonicalTrinityBody` (and direct `InBrief267`) remain satisfiable
when uncovered bridge premises `IP-001 .. IP-009` are withheld, while
`InBrief261 .. InBrief266` genuinely fail.
@provenance ccc_id=261 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=262 span=0..204 register=R1_ONTOLOGY
@provenance ccc_id=263 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=264 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=266 span=0..379 register=R1_ONTOLOGY
@provenance ccc_id=267 span=0..272 register=R1_ONTOLOGY
-/

/--
Countermodel matching `witnessTrinityModel` on all Body constraints (`41..43, 232..260`)
while withholding the cross-pillar/eschatological `InBrief265` bridge conclusions
(`IP-007` and `IP-008`).
-/
def countermodelUnbridged265 : CanonicalTrinityModel :=
  { witnessTrinityModel with
    baptismalGraceCallsToShareTrinitarianLife := False
    hereOnEarthInObscurityOfFaith := False
    afterDeathInEternalLight := False }

/-- `countermodelUnbridged265` still satisfies every Body constraint of `CanonicalTrinityBody`. -/
theorem countermodelUnbridged265_satisfies_body :
    CanonicalTrinityBody countermodelUnbridged265 where
  isCreatorWitness := witnessTrinityBody.isCreatorWitness
  isCreatureWitness := witnessTrinityBody.isCreatureWitness
  divineAnalogicallyGood := witnessTrinityBody.divineAnalogicallyGood
  perfectionsReflectCreator := witnessTrinityBody.perfectionsReflectCreator
  canNameFromCreatures := witnessTrinityBody.canNameFromCreatures
  creatorIsInfinite := witnessTrinityBody.creatorIsInfinite
  creatorIsSimple := witnessTrinityBody.creatorIsSimple
  creatorIsEternal := witnessTrinityBody.creatorIsEternal
  creatureIsFinite := witnessTrinityBody.creatureIsFinite
  creatureIsSexDifferentiated := witnessTrinityBody.creatureIsSexDifferentiated
  creatureIsFallible := witnessTrinityBody.creatureIsFallible
  languagePurified := witnessTrinityBody.languagePurified
  wordsFallShort := witnessTrinityBody.wordsFallShort
  attainsGod := witnessTrinityBody.attainsGod
  maiorDissimilitudo := witnessTrinityBody.maiorDissimilitudo
  bridgeMatches := witnessTrinityBody.bridgeMatches
  baptizedInSingularTriuneName := witnessTrinityBody.baptizedInSingularTriuneName
  threefoldConfession := witnessTrinityBody.threefoldConfession
  restsOnTrinity := witnessTrinityBody.restsOnTrinity
  singularNameOneGodThreePersons := witnessTrinityBody.singularNameOneGodThreePersons
  ruleOfFaithInPreachingPrayer := witnessTrinityBody.ruleOfFaithInPreachingPrayer
  apostolicSalutation := witnessTrinityBody.apostolicSalutation
  centralMystery := witnessTrinityBody.centralMystery
  mysteryInHimself := witnessTrinityBody.mysteryInHimself
  sourceAndLight := witnessTrinityBody.sourceAndLight
  hierarchyOfTruths := witnessTrinityBody.hierarchyOfTruths
  salvationHistoryTriune := witnessTrinityBody.salvationHistoryTriune
  threePartOutline := witnessTrinityBody.threePartOutline
  theologiaNeOikonomia := witnessTrinityBody.theologiaNeOikonomia
  oikonomiaReveals := witnessTrinityBody.oikonomiaReveals
  theologiaIlluminates := witnessTrinityBody.theologiaIlluminates
  humanAnalogy := witnessTrinityBody.humanAnalogy
  strictMystery := witnessTrinityBody.strictMystery
  vestigesExist := witnessTrinityBody.vestigesExist
  inaccessibleToReasonBeforeMissions := witnessTrinityBody.inaccessibleToReasonBeforeMissions
  conciliarClarification := witnessTrinityBody.conciliarClarification
  philosophicalLexiconElevated := witnessTrinityBody.philosophicalLexiconElevated
  israelFatherCreatorCovenant := witnessTrinityBody.israelFatherCreatorCovenant
  fatherOriginAndCare := witnessTrinityBody.fatherOriginAndCare
  motherhoodImagery := witnessTrinityBody.motherhoodImagery
  humanParentsFallible := witnessTrinityBody.humanParentsFallible
  transcendsSexDistinction := witnessTrinityBody.transcendsSexDistinction
  transcendsParentalFallibility := witnessTrinityBody.transcendsParentalFallibility
  originAndStandardOfParenthood := witnessTrinityBody.originAndStandardOfParenthood
  jesusRevealedEternalFather := witnessTrinityBody.jesusRevealedEternalFather
  apostolicWordImageStamp := witnessTrinityBody.apostolicWordImageStamp
  nicaeaConsubstantial := witnessTrinityBody.nicaeaConsubstantial
  eternallyBegottenNotMade := witnessTrinityBody.eternallyBegottenNotMade
  announcedAsParaclete := witnessTrinityBody.announcedAsParaclete
  originRevealedInMission := witnessTrinityBody.originRevealedInMission
  sentByFatherInSonName := witnessTrinityBody.sentByFatherInSonName
  sentBySonAfterReturn := witnessTrinityBody.sentBySonAfterReturn
  postGlorificationFullTrinity := witnessTrinityBody.postGlorificationFullTrinity
  constantinopleFromFatherSource := witnessTrinityBody.constantinopleFromFatherSource
  spiritEqualSameSubstance := witnessTrinityBody.spiritEqualSameSubstance
  coWorshippedAndGlorified := witnessTrinityBody.coWorshippedAndGlorified
  florenceOnePrincipleSingleSpiration := witnessTrinityBody.florenceOnePrincipleSingleSpiration
  fatherGivesAllExceptPaternity := witnessTrinityBody.fatherGivesAllExceptPaternity
  historicalReceptionNote := witnessTrinityBody.historicalReceptionNote
  firstOriginAndSinglePrinciple := witnessTrinityBody.firstOriginAndSinglePrinciple
  eastWestComplementarity := witnessTrinityBody.eastWestComplementarity
  lexicon := witnessTrinityBody.lexicon
  oneGodConsubstantial := witnessTrinityBody.oneGodConsubstantial
  eachPersonWholeSubstance := witnessTrinityBody.eachPersonWholeSubstance
  reallyDistinctNotSolitary := witnessTrinityBody.reallyDistinctNotSolitary
  refutesModalism := witnessTrinityBody.refutesModalism
  originRelations := witnessTrinityBody.originRelations
  relativeDistinction := witnessTrinityBody.relativeDistinction
  relatioOppositionis := witnessTrinityBody.relatioOppositionis
  perichoresis := witnessTrinityBody.perichoresis
  nazianzenCatechesis := witnessTrinityBody.nazianzenCatechesis
  noDisparityOrSubordination := witnessTrinityBody.noDisparityOrSubordination
  contemplativePolarity := witnessTrinityBody.contemplativePolarity
  blessedLightAndLove := witnessTrinityBody.blessedLightAndLove
  eternalPlanOfGrace := witnessTrinityBody.eternalPlanOfGrace
  planUnfoldsInEconomy := witnessTrinityBody.planUnfoldsInEconomy
  inseparableAdExtraOperation := witnessTrinityBody.inseparableAdExtraOperation
  personalPropertyInOperation := witnessTrinityBody.personalPropertyInOperation
  missionsShowProperties := witnessTrinityBody.missionsShowProperties
  communionWithThreePersons := witnessTrinityBody.communionWithThreePersons
  ultimateEndEntryIntoTrinity := witnessTrinityBody.ultimateEndEntryIntoTrinity
  presentDwellingCall := witnessTrinityBody.presentDwellingCall
  doxologicalAdoration := witnessTrinityBody.doxologicalAdoration
  hypostasisDomainDistinct := witnessTrinityBody.hypostasisDomainDistinct
  hypostasisDomainCompleteTriad := witnessTrinityBody.hypostasisDomainCompleteTriad
  hypostasisGenerationLaws := witnessTrinityBody.hypostasisGenerationLaws
  hypostasisRelatioOppositionis := witnessTrinityBody.hypostasisRelatioOppositionis
  hypostasisMirrorsOntology := witnessTrinityBody.hypostasisMirrorsOntology

/--
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
Unbridged `InBrief265` countermodel (`DIV-P1-18`): `countermodelUnbridged265`
satisfies all Body constraints (`CanonicalTrinityBody`), yet `InBrief265` fails
without `IP-007` and `IP-008`.
-/
theorem countermodel_unbridged_inBrief265_fails :
    CanonicalTrinityBody countermodelUnbridged265 ∧
    ¬ InBrief265 countermodelUnbridged265 := by
  refine ⟨countermodelUnbridged265_satisfies_body, fun h265 => ?_⟩
  exact h265.2.2.1

/-- Countermodel withholding solely `IP-007` while keeping `IP-008` targets inhabited. -/
def countermodelMissingIP007 : CanonicalTrinityModel :=
  { witnessTrinityModel with
    baptismalGraceCallsToShareTrinitarianLife := False }

/-- Countermodel withholding solely `IP-008` while keeping `IP-007` target inhabited. -/
def countermodelMissingIP008 : CanonicalTrinityModel :=
  { witnessTrinityModel with
    hereOnEarthInObscurityOfFaith := False
    afterDeathInEternalLight := False }

/--
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
Independent non-redundancy of both `IP-007` and `IP-008` for `InBrief265`.
-/
theorem countermodel_ip007_and_ip008_separately_required :
    ¬ InBrief265 countermodelMissingIP007 ∧
    ¬ InBrief265 countermodelMissingIP008 := by
  refine ⟨fun h => h.2.2.1, fun h => h.2.2.2.1⟩

/--
Master unbridged countermodel satisfying `CanonicalTrinityBody` while setting all
twelve uncovered *In Brief* bridge targets (`IP-001 .. IP-009`) to `False`.
-/
def countermodelUnbridgedAll : CanonicalTrinityModel :=
  { witnessTrinityModel with
    godAloneMakesKnownBySelfRevelationAsTriune := False
    incarnationRevealsEternalFather := False
    incarnationRevealsSonConsubstantial := False
    inAndWithFatherOneAndSameGod := False
    spiritSentBySonFromFather := False
    spiritMissionRevealsOneSameGod := False
    proceedsByEternalGiftToSonFromCommunion := False
    baptismalGraceCallsToShareTrinitarianLife := False
    hereOnEarthInObscurityOfFaith := False
    afterDeathInEternalLight := False
    worshipOneGodInTrinityAndTrinityInUnity := False
    equalGloryAndCoeternalMajesty := False }

/-- `countermodelUnbridgedAll` satisfies every constraint in `CanonicalTrinityBody`. -/
theorem countermodelUnbridgedAll_satisfies_body :
    CanonicalTrinityBody countermodelUnbridgedAll :=
  { countermodelUnbridged265_satisfies_body with }

/--
@provenance ccc_id=261 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=262 span=0..204 register=R1_ONTOLOGY
@provenance ccc_id=263 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=264 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=266 span=0..379 register=R1_ONTOLOGY
@provenance ccc_id=267 span=0..272 register=R1_ONTOLOGY
Complete anti-smoothing separation (`DIV-P1-18`): `countermodelUnbridgedAll`
satisfies `CanonicalTrinityBody` and direct `InBrief267`, while falsifying every
bridged *In Brief* proposition (`InBrief261 .. InBrief266`) and hence
`TrinityInBriefPredicates`.
-/
theorem countermodel_unbridged_all_inBrief_separation :
    CanonicalTrinityBody countermodelUnbridgedAll ∧
    InBrief267 countermodelUnbridgedAll ∧
    ¬ InBrief261 countermodelUnbridgedAll ∧
    ¬ InBrief262 countermodelUnbridgedAll ∧
    ¬ InBrief263 countermodelUnbridgedAll ∧
    ¬ InBrief264 countermodelUnbridgedAll ∧
    ¬ InBrief265 countermodelUnbridgedAll ∧
    ¬ InBrief266 countermodelUnbridgedAll ∧
    ¬ TrinityInBriefPredicates countermodelUnbridgedAll := by
  refine ⟨countermodelUnbridgedAll_satisfies_body,
    body_directly_entails_inBrief267 countermodelUnbridgedAll countermodelUnbridgedAll_satisfies_body,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h.2
  · intro h; exact h.1
  · intro h; exact h.2.1
  · intro h; exact h.2.1
  · intro h; exact h.2.2.1
  · intro h; exact h.2.2.2.2.2.2.2.1
  · intro h; exact h.ib265.2.2.1

/--
@provenance ccc_id=261 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=265 span=0..247 register=R1_ONTOLOGY
Proves that implicit bridge premises `IP-001` and `IP-007` are strictly
uninhabitable on `countermodelUnbridgedAll`.
-/
theorem countermodel_bridges_uninhabitable :
    ¬ StrictMysteryTriuneSelfDisclosureBridge
        countermodelUnbridgedAll.strictMysteryOnlyIfRevealedByGod
        countermodelUnbridgedAll.inaccessibleBeforeMissions
        countermodelUnbridgedAll.salvationHistoryTriuneRevelation
        countermodelUnbridgedAll.jesusRevealedEternalFather
        countermodelUnbridgedAll.spiritAnnouncedAsParaclete
        countermodelUnbridgedAll.godAloneMakesKnownBySelfRevelationAsTriune ∧
    ¬ BaptismalGraceInstrumentalityBridge
        countermodelUnbridgedAll.baptismForm
        countermodelUnbridgedAll.eternalPlanOfGrace
        countermodelUnbridgedAll.presentDwellingCall
        countermodelUnbridgedAll.baptismalGraceCallsToShareTrinitarianLife := by
  have hb := countermodelUnbridgedAll_satisfies_body
  constructor
  · intro hip1
    exact hip1.deriveExclusiveTriuneSelfDisclosure
      hb.strictMystery
      hb.inaccessibleToReasonBeforeMissions
      hb.salvationHistoryTriune
      hb.jesusRevealedEternalFather
      hb.announcedAsParaclete
  · intro hip7
    exact hip7.baptismalInvocationConfersCallToTrinitarianGrace
      hb.baptizedInSingularTriuneName.1
      hb.baptizedInSingularTriuneName.2.1
      hb.baptizedInSingularTriuneName.2.2
      hb.eternalPlanOfGrace
      hb.presentDwellingCall

end FormalCCC.Models.Pillar1.Trinity
