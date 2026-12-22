import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.SecondCommandment
import FormalCCC.BlindA.Pillar3.SecondCommandment
import FormalCCC.Adjudicated.Pillar3.SecondCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_18_SecondCommandment` (`CCC 2142..2167`, `B62: 2160..2167`).

Tightened Option B invariants:
1. Projects all ten shared ontological, ecclesial, eschatological, grace, and
   moral-law singletons directly from `FormalCCC.Models.CanonicalUniverse.Ω₀`
   by `rfl` (`trinity`, `creator`, `creature`, `ecclesial`, `eschatology`,
   `life`, `virtueHabit`, `sinGravity`, `lawHierarchy`, `moralPreceptPolarity`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, `toKernelAct := Ω₀.toKernelAct`,
   `SacramentEvent := Ω₀.SacramentEvent`, and
   `toSacramentalConfig := Ω₀.toSacramentalConfig` by `rfl`, synchronizing every
   `personIs*` / `personHas*` predicate directly to `(Ω₀.personLedger p).*`
   by `rfl`.
3. Proves `CanonicalSecondCommandmentBody` inhabitation, instantiates
   `IP-2300 .. IP-2305` and all `B62` *In Brief* structures (`2160..2167`), and
   projects losslessly into `BlindA.Pillar3.SecondCommandment`.
4. Exports strict non-vacuous witnesses (`WIT-2300 .. WIT-2302`).
-/

namespace FormalCCC.Models.Pillar3.SecondCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SecondCommandment
open FormalCCC.Adjudicated.Pillar3.SecondCommandment
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete `Ω₀` Exemplars & Model Instantiation -/

/-- First distinct human exemplar on `Ω₀`: baptized adult convert in sanctifying grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: infant candidate prior to Baptism. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.infantCandidate, .preBaptismOriginalSin⟩

/-- Post-baptismal stage for `.infantCandidate` produced by `Ω₀.stepSacrament`. -/
def canonicalSecondPersonPostBaptism : Ω₀.Person :=
  Ω₀.stepSacrament canonicalSecondPerson .baptismWithVaingloryEvent

/-- Distinct baptismal personal names indexed strictly by persistent `CanonicalPersonId`. -/
def canonicalNameOf (p : Ω₀.Person) : String :=
  match p.id with
  | .infantCandidate => "Maria"
  | .adultConvert => "Augustine"
  | .lapsedAdult => "Peter"
  | .separatedChristian => "Thomas"
  | .catechumen => "Clement"
  | .deceasedCatechumenId => "Joseph"
  | .martyrWitness => "Stephen"
  | .sincereSeeker => "Justin"
  | .unbaptizedInfant => "Innocent"
  | .parishPriest => "John"
  | .unworthyPriest => "Judas"

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Concrete `Ω₀`-anchored witness instantiating `CanonicalSecondCommandmentModel`.
-/
def canonicalSecondCommandmentModel : CanonicalSecondCommandmentModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  life := Ω₀.life
  virtueHabit := Ω₀.virtueHabit
  sinGravity := Ω₀.sinGravity
  lawHierarchy := Ω₀.lawHierarchy
  moralPreceptPolarity := Ω₀.moralPreceptPolarity
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  personIsChild := fun p => (Ω₀.personLedger p).isChild
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personHasIndelibleBaptismalCharacter :=
    fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  blasphemyAct := .idolatrousSubstitutionAct
  SacramentEvent := Ω₀.SacramentEvent
  toSacramentalConfig := Ω₀.toSacramentalConfig
  baptismEvent := .infantBaptismInGrace
  belongsToVirtueOfReligion := true
  governsSacredSpeech := true
  enjoinsRespectForDivineName := true
  forbidsImproperUseOfHolyNames := true
  protectedTargets :=
    [.divineName, .jesusChristName, .virginMaryName, .saintName, .churchAndSacredThings]
  samplePromise :=
    { engagesDivineHonorAndFidelity := true
      engagesDivineTruthAndAuthority := true
      owedInJustice := true
      promiseKept := true }
  blasphemyForm := .hatredOrDefianceSpeech
  blasphemyTarget := .divineName
  blasphemyInwardOrOutward := true
  blasphemyIsGraveMatter := true
  blasphemyProvokesRepudiation := true
  nonBlasphemousUse :=
    { hasBlasphemousIntent := false
      showsLackOfRespect := true
      isMagicalUse := false
      forbidsMagicalUse := true
      greatnessRequiresMajestyRespect := true
      holinessRequiresVenerationAndFear := true }
  forbidsFalseOaths := true
  godIsNormOfAllTruth := true
  falseOathCallsGodToWitnessLie := true
  perjuryIsGraveOffense := true
  lordIsAlwaysFaithfulToPromises := true
  evilDeedOathContraryToHoliness := true
  sermonOnMountTeachesDiscretion := true
  everySpeechWitnessesOrMocksPresence := true
  traditionPermitsGraveCourtOath := true
  requiresTruthJudgmentJustice := true
  forbidsTrivialUse := true
  allowsRefusalOfIllegitimateAuthority := true
  mandatesRefusalAgainstDignityOrCommunion := true
  baptismalNameKind := .patronSaintName
  sanctifiesRecipientByLordsName := true
  receivedInChurch := true
  patronModelOfCharity := true
  patronIntercessionAssured := true
  parentsSponsorsPastorPreventForeignName := true
  nameOf := canonicalNameOf
  calledByGod := fun p => (canonicalNameOf p).length > 0
  nameIsSacred := true
  nameIsIconOfPerson := true
  demandsRespectAsDignitySign := true
  nameDuration := .eternalInKingdom
  markedWithGodsNameInKingdom := true
  uniqueNewNameKnownToRecipient := true
  lordNameIsHolySummary := true
  blasphemyUnifiedFourNamesSummary := true
  perjuryGraveAgainstFaithfulLordSummary := true
  creatorOrCreatureOathUniformSummary := true
  ensuresPositiveChristianNameSummary := true
  signOfCrossSummaryFraming := true

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
Proves all ten shared singletons, `Person`, `Act`, `toKernelAct`, `SacramentEvent`,
`toSacramentalConfig`, all five `personLedger` predicates, and identity-preserving
`Ω₀.stepSacrament` project directly from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_secondCommandment :
    canonicalSecondCommandmentModel.trinity = Ω₀.trinity ∧
    canonicalSecondCommandmentModel.creator = Ω₀.creator ∧
    canonicalSecondCommandmentModel.creature = Ω₀.creature ∧
    canonicalSecondCommandmentModel.ecclesial = Ω₀.ecclesial ∧
    canonicalSecondCommandmentModel.eschatology = Ω₀.eschatology ∧
    canonicalSecondCommandmentModel.life = Ω₀.life ∧
    canonicalSecondCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalSecondCommandmentModel.sinGravity = Ω₀.sinGravity ∧
    canonicalSecondCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalSecondCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity ∧
    canonicalSecondCommandmentModel.Person = Ω₀.Person ∧
    canonicalSecondCommandmentModel.Act = Ω₀.Act ∧
    canonicalSecondCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalSecondCommandmentModel.SacramentEvent = Ω₀.SacramentEvent ∧
    canonicalSecondCommandmentModel.toSacramentalConfig = Ω₀.toSacramentalConfig ∧
    canonicalSecondCommandmentModel.personIsChild = (fun p => (Ω₀.personLedger p).isChild) ∧
    canonicalSecondCommandmentModel.personIsLiving = (fun p => (Ω₀.personLedger p).isLiving) ∧
    canonicalSecondCommandmentModel.personIsBaptized = (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalSecondCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalSecondCommandmentModel.personHasIndelibleBaptismalCharacter =
      (fun p => (Ω₀.personLedger p).hasIndelibleBaptismalCharacter) ∧
    canonicalSecondPersonPostBaptism =
      Ω₀.stepSacrament canonicalSecondCommandmentModel.secondPerson .baptismWithVaingloryEvent ∧
    canonicalSecondPersonPostBaptism.id = canonicalSecondCommandmentModel.secondPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl⟩

/-! ## Section 3: Body, `IP-2300..2305`, `B62` Entailments & `BlindA` Projection -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Proves `canonicalSecondCommandmentModel` satisfies `CanonicalSecondCommandmentBody`.
-/
theorem canonicalSecondCommandmentBody :
    CanonicalSecondCommandmentBody canonicalSecondCommandmentModel where
  virtueHabitCanonical := rfl
  virtueHabitMatchesLife := rfl
  sinGravityCanonical := rfl
  lawHierarchyCanonical := rfl
  preceptPolarityCanonical := rfl
  distinctPersons := by intro h; cases h
  distinctNames := by decide
  h2142_duty := ⟨rfl, rfl, rfl⟩
  h2146_protectedTargets := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2147_promise := ⟨rfl, rfl⟩
  h2148_blasphemy := ⟨rfl, rfl, rfl, rfl, rfl⟩
  h2149_nonBlasphemous := rfl
  h2150_h2151_oathTruth := ⟨rfl, rfl, rfl⟩
  h2152_perjury := ⟨rfl, rfl, rfl⟩
  h2153_h2154_discretionAndTradition := ⟨rfl, rfl, rfl, rfl⟩
  h2155_trivialAndRefusal := ⟨rfl, rfl, rfl⟩
  h2156_baptismalNaming := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h2158_personalName :=
    ⟨fun p => by
        cases hid : p.id <;>
          simp [canonicalSecondCommandmentModel, canonicalNameOf, hid] <;> decide,
     rfl, rfl, rfl⟩
  h2159_eternalName := ⟨rfl, rfl, rfl⟩
  baptismalCharacterImpliesBaptized := fun _ h => h

/-- @provenance ccc_id=2160 span=0..72 register=R4_PASTORAL -/
theorem canonicalInBrief2160 : InBrief2160 canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2160 canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2161 span=0..89 register=R3_DEONTIC -/
theorem canonicalInBrief2161_Core : InBrief2161_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2161_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2161 span=0..89 register=R3_DEONTIC -/
theorem canonicalInBrief2161_Full : InBrief2161_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2161
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2162 span=0..181 register=R3_DEONTIC -/
theorem canonicalInBrief2162_Core : InBrief2162_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2162_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2162 span=0..181 register=R3_DEONTIC -/
theorem canonicalInBrief2162_Full : InBrief2162_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2162
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2163 span=0..131 register=R3_DEONTIC -/
theorem canonicalInBrief2163_Core : InBrief2163_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2163_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2163 span=0..131 register=R3_DEONTIC -/
theorem canonicalInBrief2163_Full : InBrief2163_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2163
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2164 span=0..158 register=R3_DEONTIC -/
theorem canonicalInBrief2164_Core : InBrief2164_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2164_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2164 span=0..158 register=R3_DEONTIC -/
theorem canonicalInBrief2164_Full : InBrief2164_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2164
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ => rfl⟩

/-- @provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2165_Core : InBrief2165_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2165_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL -/
theorem canonicalInBrief2165_Full : InBrief2165_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2165
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ => rfl⟩

/-- @provenance ccc_id=2166 span=0..148 register=R4_PASTORAL -/
theorem canonicalInBrief2166_Core : InBrief2166_Core canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2166_core canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/-- @provenance ccc_id=2166 span=0..148 register=R4_PASTORAL -/
theorem canonicalInBrief2166_Full : InBrief2166_Full canonicalSecondCommandmentModel :=
  body_entails_inBrief2166
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ _ => rfl⟩

/-- @provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY -/
theorem canonicalInBrief2167 : InBrief2167 canonicalSecondCommandmentModel :=
  body_directly_entails_inBrief2167 canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Master *In Brief* `B62` entailment invoked on `canonicalSecondCommandmentModel`
with explicit concrete witnesses for `IP-2300 .. IP-2305`.
-/
theorem canonicalSecondCommandmentInBrief :
    SecondCommandmentInBriefPredicates canonicalSecondCommandmentModel :=
  body_entails_secondCommandment_inBrief
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩
    ⟨fun _ => rfl⟩
    ⟨fun _ => rfl⟩
    ⟨fun _ _ => rfl⟩

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Lossless projection into `BlindA.Pillar3.SecondCommandment.SecondCommandmentArticle`.
-/
def canonicalBlindASecondCommandmentArticle :
    FormalCCC.BlindA.Pillar3.SecondCommandment.SecondCommandmentArticle :=
  canonical_to_blindA_article canonicalSecondCommandmentModel canonicalSecondCommandmentBody

/--
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
Confirms the projected `BlindA` article satisfies `isCanonical = true`.
-/
theorem canonicalBlindASecondCommandment_isCanonical :
    canonicalBlindASecondCommandmentArticle.isCanonical = true :=
  canonical_to_blindA_isCanonical
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    canonicalSecondCommandmentInBrief

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Concrete instantiation of `adjudicated_blasphemy_evil_and_mortal` on `Ω₀`.
-/
theorem canonical_blasphemy_evil_and_mortal (destroysCharity : Bool) :
    (canonicalSecondCommandmentModel.toKernelAct
      canonicalSecondCommandmentModel.blasphemyAct).evaluateObjective = .morallyEvil ∧
    classifySinGravity
      { graveMatter := canonicalSecondCommandmentModel.blasphemyIsGraveMatter
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := destroysCharity } = .mortal :=
  adjudicated_blasphemy_evil_and_mortal
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    destroysCharity

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Concrete instantiation of `adjudicated_baptismal_naming_character_and_ex_opere_operato` on `Ω₀`.
-/
theorem canonical_baptismal_naming_ex_opere_operato (g : Bool) :
    (evaluateSacrament
      (canonicalSecondCommandmentModel.toSacramentalConfig
        canonicalSecondCommandmentModel.baptismEvent)).character.imprintsCharacter = true ∧
    (evaluateSacrament
      (canonicalSecondCommandmentModel.toSacramentalConfig
        canonicalSecondCommandmentModel.baptismEvent)).character.indelible = true ∧
    (evaluateSacrament
      (canonicalSecondCommandmentModel.toSacramentalConfig
        canonicalSecondCommandmentModel.baptismEvent)).character.nonRepeatable = true ∧
    ({ canonicalSecondCommandmentModel.toSacramentalConfig
         canonicalSecondCommandmentModel.baptismEvent with
         minister :=
           { (canonicalSecondCommandmentModel.toSacramentalConfig
               canonicalSecondCommandmentModel.baptismEvent).minister with
             isInStateOfGrace := g } }).isValid = true ∧
    canonicalSecondCommandmentModel.baptismalNameKind ≠ .foreignToChristianSentiment :=
  adjudicated_baptismal_naming_character_and_ex_opere_operato
    canonicalSecondCommandmentModel
    canonicalSecondCommandmentBody
    g

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2300 .. WIT-2302`) -/

/--
@non_trivial_witness id=WIT-2300 register=R1_ONTOLOGY
Proves distinct human exemplars (`firstPerson ≠ secondPerson`), distinct personal
names (`nameOf firstPerson ≠ nameOf secondPerson`), pairwise distinct Trinitarian
Hypostases sharing one indivisible `Ousia`, eternal vs. temporal name permanence,
and identity-preserving Baptism transition on `.infantCandidate`.
-/
theorem witness_secondCommandment_persons_names_and_trinity :
    let p_pre := canonicalSecondCommandmentModel.secondPerson
    let p_post := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    canonicalSecondCommandmentModel.firstPerson ≠ canonicalSecondCommandmentModel.secondPerson ∧
    canonicalSecondCommandmentModel.nameOf canonicalSecondCommandmentModel.firstPerson ≠
      canonicalSecondCommandmentModel.nameOf canonicalSecondCommandmentModel.secondPerson ∧
    canonicalSecondCommandmentModel.trinity.father ≠
      canonicalSecondCommandmentModel.trinity.son ∧
    canonicalSecondCommandmentModel.trinity.son ≠
      canonicalSecondCommandmentModel.trinity.holySpirit ∧
    canonicalSecondCommandmentModel.trinity.father ≠
      canonicalSecondCommandmentModel.trinity.holySpirit ∧
    canonicalSecondCommandmentModel.trinity.ousiaOf
        canonicalSecondCommandmentModel.trinity.father =
      canonicalSecondCommandmentModel.trinity.ousiaOf
        canonicalSecondCommandmentModel.trinity.son ∧
    canonicalSecondCommandmentModel.nameDuration ≠ .temporalOnly ∧
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    canonicalSecondCommandmentModel.personIsBaptized p_pre = false ∧
    canonicalSecondCommandmentModel.personIsBaptized p_post = true ∧
    canonicalSecondCommandmentModel.personHasIndelibleBaptismalCharacter p_post = true := by
  have hpers := adjudicated_personal_names_distinct_and_eternal
    canonicalSecondCommandmentModel canonicalSecondCommandmentBody
  refine ⟨hpers.1, hpers.2.1, ?_, ?_, ?_, rfl, hpers.2.2.2.2, ?_, rfl, rfl, rfl, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2301 register=R3_DEONTIC
Proves opposite objective moral evaluations on `Ω₀.Act` (`blasphemyAct` vs.
`.virtuousPrudenceAct`), mortal sin classification of deliberate blasphemy,
indelible *ex opere operato* baptismal character independent of minister grace,
and exclusion of foreign names.
-/
theorem witness_secondCommandment_blasphemy_oath_and_baptism :
    CanonicalAct.idolatrousSubstitutionAct ≠ CanonicalAct.virtuousPrudenceAct ∧
    (canonicalSecondCommandmentModel.toKernelAct
      canonicalSecondCommandmentModel.blasphemyAct).evaluateObjective = .morallyEvil ∧
    (canonicalSecondCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective =
      .morallyGood ∧
    (canonicalSecondCommandmentModel.toKernelAct
      canonicalSecondCommandmentModel.blasphemyAct).evaluateObjective ≠
      (canonicalSecondCommandmentModel.toKernelAct .virtuousPrudenceAct).evaluateObjective ∧
    classifySinGravity
      { graveMatter := canonicalSecondCommandmentModel.blasphemyIsGraveMatter
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := true } = .mortal ∧
    (evaluateSacrament
      (canonicalSecondCommandmentModel.toSacramentalConfig
        canonicalSecondCommandmentModel.baptismEvent)).character.indelible = true ∧
    ({ canonicalSecondCommandmentModel.toSacramentalConfig
         canonicalSecondCommandmentModel.baptismEvent with
         minister :=
           { (canonicalSecondCommandmentModel.toSacramentalConfig
               canonicalSecondCommandmentModel.baptismEvent).minister with
             isInStateOfGrace := false } }).isValid = true ∧
    canonicalSecondCommandmentModel.baptismalNameKind ≠ .foreignToChristianSentiment := by
  have hb := canonical_blasphemy_evil_and_mortal true
  have hbp := canonical_baptismal_naming_ex_opere_operato false
  refine ⟨?_, hb.1, rfl, ?_, hb.2, hbp.2.1, hbp.2.2.2.1, hbp.2.2.2.2⟩
  · intro h; cases h
  · rw [hb.1]; intro h; cases h

/--
@non_trivial_witness id=WIT-2302 register=R3_DEONTIC
Proves non-collapse across `SecondCommandment` taxonomies (`SacredSpeechTarget`,
`BlasphemyForm`, `ChristianNameKind`, `NameDurationKind`) and Kernel separations
(`VirtueHabit`, `MoralPreceptPolarity`, `SinGravity`, `LawHierarchy`).
-/
theorem witness_secondCommandment_taxonomies_and_kernel_separation :
    FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechTarget.divineName ≠
      FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechTarget.virginMaryName ∧
    FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechTarget.jesusChristName ≠
      FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechTarget.saintName ∧
    FormalCCC.BlindA.Pillar3.SecondCommandment.BlasphemyForm.hatredOrDefianceSpeech ≠
      FormalCCC.BlindA.Pillar3.SecondCommandment.BlasphemyForm.criminalCoverUpInGodsName ∧
    FormalCCC.BlindA.Pillar3.SecondCommandment.ChristianNameKind.patronSaintName ≠
      FormalCCC.BlindA.Pillar3.SecondCommandment.ChristianNameKind.foreignToChristianSentiment ∧
    FormalCCC.BlindA.Pillar3.SecondCommandment.NameDurationKind.eternalInKingdom ≠
      FormalCCC.BlindA.Pillar3.SecondCommandment.NameDurationKind.temporalOnly ∧
    canonicalSecondCommandmentModel.virtueHabit.cardinalExemplar ≠
      canonicalSecondCommandmentModel.virtueHabit.theologicalExemplar ∧
    canonicalSecondCommandmentModel.moralPreceptPolarity.negativeSample.polarity ≠
      canonicalSecondCommandmentModel.moralPreceptPolarity.positiveSample.polarity ∧
    canonicalSecondCommandmentModel.sinGravity.mortalSample ≠
      canonicalSecondCommandmentModel.sinGravity.venialSample ∧
    canonicalSecondCommandmentModel.lawHierarchy.eternalLaw ≠
      canonicalSecondCommandmentModel.lawHierarchy.naturalLaw := by
  have hk := adjudicated_virtue_and_polarity_separation
    canonicalSecondCommandmentModel canonicalSecondCommandmentBody
  refine ⟨?_, ?_, ?_, ?_, ?_, hk.1, hk.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.SecondCommandment
