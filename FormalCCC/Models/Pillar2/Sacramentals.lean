import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.Sacramentals
import FormalCCC.ImplicitPremises.Pillar2.Sacramentals
import FormalCCC.Adjudicated.Pillar2.Sacramentals

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B45` bridge instantiation,
unbridged non-redundancy witness, and exact `= rfl` projection theorems for Cluster
`P2_14_Sacramentals` (`CCC 1667..1679`, Tier 2).

Verifies:
1. All 3 structures declared in `FormalCCC.Adjudicated.Pillar2.Sacramentals`
   (`CanonicalSacramentalsModel`, `CanonicalSacramentalsBody`,
   `SacramentalsInBriefPredicates`) are instantiated over the shared concrete universe
   `Ω₀` (`T2-F12-05`).
2. Shared singletons (`trinity`, `ecclesial`, `sacramentalSign`), `Person`,
   `personHasSanctifyingGrace`, `Act`, `toKernelAct`, and `primarySacramental.kernelSign`
   project directly from `Ω₀` by `= rfl`, witnessed in top-level theorem
   `sacramentals_projects_omega0_rfl`.
3. `personHasSanctifyingGrace` reads `(Ω₀.personLedger p).hasSanctifyingGrace = true`
   (never `isBaptized`), distinguishing `layPersonInGraceSample`
   (`⟨.adultConvert, .baptizedInGrace⟩`) from `layPersonWithoutGraceSample`
   (`Ω₀.stepAct layPersonInGraceSample .calumnyAct`) on the identical persistent
   `CanonicalPersonId`.
4. Three strict non-triviality witness theorems (`WIT-1920..WIT-1922`) prove
   non-collapse across sacramental vs. *ex opere operato* efficacy, domestic vs.
   ecclesial blessing scopes, consecratory person vs. dedicated object blessings,
   major exorcism discernment conditions, popular piety ordering, and `Ω₀.Person`/`Act`.
-/

namespace FormalCCC.Models.Pillar2.Sacramentals

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar2.Sacramentals
  (PopularDevotionKind PopularPietyFramework SacredSignEfficacyMode
   SacramentalDomain AccompanyingRitualSign SubjectProfile
   BlessingEcclesialScope SacramentalSpecification
   BlessingTargetKind BlessingRite ConsecratedPersonBlessingKind
   DedicatedObjectOrPlaceKind ConsecratoryBlessing ExorcismForm
   AfflictionAssessment ExorcismProtocol)
open FormalCCC.ImplicitPremises.Pillar2.Sacramentals
open FormalCCC.Adjudicated.Pillar2.Sacramentals

/-! ## Section 1: `Ω₀`-Synchronized Person Samples & Canonical Components -/

/-- Disposed lay person in `Ω₀.Person`: baptized adult in sanctifying grace. -/
def layPersonInGraceSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/--
Undisposed lay person derived via `Ω₀.stepAct`: identical `.adultConvert` identity,
still baptized with indelible character, yet deprived of sanctifying grace.
-/
def layPersonWithoutGraceSample : Ω₀.Person :=
  Ω₀.stepAct layPersonInGraceSample .calumnyAct

/-- Lay minister example profile (`CCC 1669`) decoupling baptism from grace. -/
def canonicalLayMinister : SubjectProfile :=
  { label := "baptizedLayParent"
    isBaptized := true
    hasSanctifyingGrace := false
    isWellDisposed := false
    role := .layOrUnbaptized }

/-- Ordained priest minister example profile (`CCC 1669, 1673`). -/
def canonicalOrdainedPriest : SubjectProfile :=
  { label := "ordainedParishPriest"
    isBaptized := true
    hasSanctifyingGrace := true
    isWellDisposed := true
    role := .priest }

/-- Concrete canonical sacramental specification reusing `Ω₀.sacramentalSign` by `rfl`. -/
def canonicalPrimarySacramental : SacramentalSpecification :=
  { kernelSign := Ω₀.sacramentalSign
    efficacyMode := .sacramentalEcclesialIntercession
    resemblesSacraments := true
    signifiesSpiritualEffects := true
    disposesToChiefSacramentalEffect := true
    sanctifiesLifeOccasions := true
    coveredDomains := [.churchMinistry, .stateOfLife, .lifeCircumstance, .useOfCreatedThings]
    includesPrayer := true
    accompanyingSign := .holyWaterSprinkling
    regionalAdaptationByBishop := true
    respondsToCultureAndHistory := true
    drawsPowerFromPaschalMystery := true
    disposesToCooperateWithGrace := true
    directsMaterialUseToPraise := true }

/-- Concrete canonical blessing rite (`CCC 1671`). -/
def canonicalBlessingRite : BlessingRite :=
  { target := .persons
    scope := .ecclesialOrSacramental
    occupiesFirstPlace := true
    praisesGod := true
    petitionsDivineGifts := true
    rootedInChristBlessing := true
    invokesNameOfJesus := true
    usesSignOfCross := true }

/-- Concrete consecratory blessing of a person (`CCC 1672`). -/
def canonicalConsecratoryPerson : ConsecratoryBlessing :=
  { personKind := some .virginConsecration
    objectKind := none
    hasLastingImportance := true
    reservesForGodOrLiturgy := true
    isSacramentalOrdination := false
    imprintsOrdinationCharacter := false }

/-- Concrete dedication of a sacred object or place (`CCC 1672`). -/
def canonicalDedicatedObject : ConsecratoryBlessing :=
  { personKind := none
    objectKind := some .churchOrAltar
    hasLastingImportance := true
    reservesForGodOrLiturgy := true
    isSacramentalOrdination := false
    imprintsOrdinationCharacter := false }

/-- Concrete authorized major exorcism discernment protocol (`CCC 1673`). -/
def canonicalMajorExorcism : ExorcismProtocol :=
  { form := .majorSolemn
    minister := canonicalOrdainedPriest
    derivedFromChristOffice := true
    hasEpiscopalPermission := true
    proceedsWithPrudence := true
    strictlyObservesChurchRules := true
    assessment := .ascertainedDemonicPresence
    treatedAsMedicalScienceIfIllness := true }

/-- Concrete ordered popular piety framework bound to verified anchors (`CCC 1674..1676`). -/
def canonicalPopularPiety : PopularPietyFramework :=
  { anchor1674 := adjPastoralAnchor_1674
    anchor1675 := adjPastoralAnchor_1675
    anchor1676 := adjPastoralAnchor_1676
    anchor1674Id := rfl
    anchor1675Id := rfl
    anchor1676Id := rfl
    exemplarForms := [.pilgrimage, .procession, .rosary, .wayOfTheCross]
    extendsLiturgicalLife := true
    replacesSacramentalLiturgy := false
    harmonizesWithLiturgicalSeasons := true
    liturgySuperiorByNature := true
    subjectToEpiscopalDiscernment := true
    subjectToGeneralChurchNorms := true
    purifiedWhenNeeded := true
    sustainsChristianHumanism := true }

/-! ## Section 2: Concrete `Ω₀` Model, Body, & *In Brief* `B45` Instances -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Concrete `CanonicalSacramentalsModel` projecting `trinity`, `ecclesial`,
`sacramentalSign`, `Person`, `personHasSanctifyingGrace`, `Act`, and `toKernelAct`
directly from `Ω₀`.
-/
def canonicalSacramentalsModel : CanonicalSacramentalsModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  sacramentalSign := Ω₀.sacramentalSign
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  layPersonInGrace := layPersonInGraceSample
  layPersonWithoutGrace := layPersonWithoutGraceSample
  primarySacramental := canonicalPrimarySacramental
  derivedFromBaptismalPriesthood := true
  layMinisterExample := canonicalLayMinister
  ordainedMinisterExample := canonicalOrdainedPriest
  blessing := canonicalBlessingRite
  consecratoryPerson := canonicalConsecratoryPerson
  dedicatedObject := canonicalDedicatedObject
  majorExorcism := canonicalMajorExorcism
  popularPiety := canonicalPopularPiety
  anchor1679 := adjPastoralAnchor_1679

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Constructive proof that `canonicalSacramentalsModel` satisfies every doctrinal law
in `CanonicalSacramentalsBody`.
-/
theorem canonicalSacramentalsBody :
    CanonicalSacramentalsBody canonicalSacramentalsModel where
  sacramentalCoreLaws := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  ministryAndGraceDecouplingLaws :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      (fun h => by have hr := congrArg SubjectProfile.role h; cases hr),
      (fun h => by cases h),
      rfl,
      (fun h => by cases h)⟩
  blessingAndConsecrationLaws :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h)⟩
  exorcismLaws := ⟨rfl, rfl, rfl⟩
  popularPietyAndAnchorLaws := ⟨rfl, rfl, rfl, rfl, rfl⟩
  kernelAlignment := ⟨Ω₀.trinity.threeDistinctHypostases.1, rfl⟩

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Canonical *In Brief* `B45` target predicate bundle instantiated positively.
-/
def canonicalSacramentalsInBriefPredicates : SacramentalsInBriefPredicates where
  ib1677_churchInstitutedSacredSign :=
    canonicalSacramentalsModel.primarySacramental.kernelSign.institutedByChurch = true
  ib1677_preparesForFruitOfSacraments :=
    canonicalSacramentalsModel.primarySacramental.disposesToChiefSacramentalEffect = true ∧
    canonicalSacramentalsModel.primarySacramental.kernelSign.preparesForSacraments = true
  ib1677_sanctifiesLifeCircumstances :=
    canonicalSacramentalsModel.primarySacramental.sanctifiesLifeOccasions = true
  ib1678_blessingsHoldImportantPlace :=
    canonicalSacramentalsModel.blessing.occupiesFirstPlace = true
  ib1678_praisesGodForGifts :=
    canonicalSacramentalsModel.blessing.praisesGod = true
  ib1678_intercedesForGospelAlignedUse :=
    canonicalSacramentalsModel.primarySacramental.directsMaterialUseToPraise = true ∧
    canonicalSacramentalsModel.blessing.petitionsDivineGifts = true ∧
    canonicalSacramentalsModel.primarySacramental.kernelSign.reliesOnChurchIntercession = true
  ib1679_nourishedBeyondLiturgy :=
    canonicalSacramentalsModel.popularPiety.extendsLiturgicalLife = true
  ib1679_clarifiedInLightOfFaith :=
    canonicalSacramentalsModel.popularPiety.purifiedWhenNeeded = true ∧
    canonicalSacramentalsModel.popularPiety.subjectToEpiscopalDiscernment = true
  ib1679_fosteredAsCulturallyRootedWisdom :=
    canonicalSacramentalsModel.popularPiety.sustainsChristianHumanism = true ∧
    canonicalSacramentalsModel.popularPiety.anchor1676.node.cccId = 1676

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Closed *In Brief* `B45` (`CCC 1677..1679`) entailment instantiated on the concrete
`Ω₀` model and explicit `IP-1920..IP-1922` bridges.
-/
theorem canonical_sacramentals_entails_inBrief_B45 :
    canonicalSacramentalsInBriefPredicates.ib1677_churchInstitutedSacredSign ∧
    canonicalSacramentalsInBriefPredicates.ib1677_preparesForFruitOfSacraments ∧
    canonicalSacramentalsInBriefPredicates.ib1677_sanctifiesLifeCircumstances ∧
    canonicalSacramentalsInBriefPredicates.ib1678_blessingsHoldImportantPlace ∧
    canonicalSacramentalsInBriefPredicates.ib1678_praisesGodForGifts ∧
    canonicalSacramentalsInBriefPredicates.ib1678_intercedesForGospelAlignedUse ∧
    canonicalSacramentalsModel.anchor1679.node.cccId = 1679 ∧
    canonicalSacramentalsInBriefPredicates.ib1679_nourishedBeyondLiturgy ∧
    canonicalSacramentalsInBriefPredicates.ib1679_clarifiedInLightOfFaith ∧
    canonicalSacramentalsInBriefPredicates.ib1679_fosteredAsCulturallyRootedWisdom :=
  body_entails_sacramentals_inBrief
    canonicalSacramentalsBody
    canonicalSacramentalsInBriefPredicates
    id
    id
    { chiefEffectDispositionYieldsFruitReadiness := fun h1 h2 => ⟨h1, h2⟩ }
    id
    id
    { materialPraiseAndPetitionToGospelEthos := fun h1 h2 h3 => ⟨h1, h2, h3⟩ }
    id
    { discernmentAndHumanismToCulturalFostering := fun h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ }

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
Unbridged `B45` predicate instance setting bridge conclusions to `False` to witness
that `IP-1920` remains non-redundant over `canonicalSacramentalsBody`.
-/
def unbridgedSacramentalsInBriefPredicates : SacramentalsInBriefPredicates where
  ib1677_churchInstitutedSacredSign := True
  ib1677_preparesForFruitOfSacraments := False
  ib1677_sanctifiesLifeCircumstances := True
  ib1678_blessingsHoldImportantPlace := True
  ib1678_praisesGodForGifts := True
  ib1678_intercedesForGospelAlignedUse := False
  ib1679_nourishedBeyondLiturgy := True
  ib1679_clarifiedInLightOfFaith := False
  ib1679_fosteredAsCulturallyRootedWisdom := False

theorem unbridged_sacramentals_blocks_ip1920 :
    CanonicalSacramentalsBody canonicalSacramentalsModel ∧
    (IP1920_ChiefEffectToSacramentalFruitBridge
      canonicalSacramentalsModel.primarySacramental.disposesToChiefSacramentalEffect
      canonicalSacramentalsModel.primarySacramental.kernelSign.preparesForSacraments
      unbridgedSacramentalsInBriefPredicates.ib1677_preparesForFruitOfSacraments → False) := by
  refine ⟨canonicalSacramentalsBody, ?_⟩
  intro hbr
  exact hbr.chiefEffectDispositionYieldsFruitReadiness rfl rfl

/-! ## Section 3: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Verifies that all shared singletons, `Person`, `personHasSanctifyingGrace`, `Act`,
`toKernelAct`, and `primarySacramental.kernelSign` project directly from `Ω₀` by `rfl`.
-/
theorem sacramentals_projects_omega0_rfl :
    canonicalSacramentalsModel.trinity = Ω₀.trinity ∧
    canonicalSacramentalsModel.ecclesial = Ω₀.ecclesial ∧
    canonicalSacramentalsModel.sacramentalSign = Ω₀.sacramentalSign ∧
    canonicalSacramentalsModel.primarySacramental.kernelSign = Ω₀.sacramentalSign ∧
    canonicalSacramentalsModel.Person = Ω₀.Person ∧
    canonicalSacramentalsModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalSacramentalsModel.Act = Ω₀.Act ∧
    canonicalSacramentalsModel.toKernelAct = Ω₀.toKernelAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Strict Non-Triviality Witnesses (`WIT-1920..WIT-1922`) -/

/--
@non_trivial_witness id=WIT-1920 register=R2_SACRAMENTAL
Proves non-collapse across sacred-sign efficacy modes, domestic vs. ecclesial
blessing scopes, consecratory person vs. dedicated object blessings, and distinct
lay vs. ordained minister profiles (`CCC 1667, 1669, 1672`).
-/
theorem witness_sacramentals_efficacy_scopes_and_consecrations_distinct :
    (SacredSignEfficacyMode.sacramentalEcclesialIntercession : SacredSignEfficacyMode) ≠
      .sacramentExOpereOperato ∧
    (BlessingEcclesialScope.domesticOrPersonal : BlessingEcclesialScope) ≠
      .ecclesialOrSacramental ∧
    canonicalSacramentalsModel.consecratoryPerson ≠
      canonicalSacramentalsModel.dedicatedObject ∧
    canonicalSacramentalsModel.layMinisterExample ≠
      canonicalSacramentalsModel.ordainedMinisterExample ∧
    canonicalSacramentalsModel.sacramentalSign.confersGraceExOpereOperato = false ∧
    canonicalSacramentalsModel.sacramentalSign.imprintsCharacter = false ∧
    canonicalSacramentalsModel.consecratoryPerson.isSacramentalOrdination = false ∧
    canonicalSacramentalsModel.dedicatedObject.isSacramentalOrdination = false := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; have hr := congrArg SubjectProfile.role h; cases hr

/--
@non_trivial_witness id=WIT-1921 register=R2_SACRAMENTAL
Proves on `Ω₀.Person` that `layPersonInGraceSample` and `layPersonWithoutGraceSample`
(linked via `Ω₀.stepAct ... .calumnyAct`) share the identical `.adultConvert` identity,
are distinct lifecycle states, are both baptized with indelible character, yet diverge
on `hasSanctifyingGrace` (`true` vs. `false`), plus distinct `Ω₀.Act` witnesses (`CCC 1669`).
-/
theorem witness_sacramentals_omega0_grace_and_acts_distinct :
    layPersonInGraceSample ≠ layPersonWithoutGraceSample ∧
    layPersonInGraceSample.id = layPersonWithoutGraceSample.id ∧
    layPersonInGraceSample.id = .adultConvert ∧
    (Ω₀.personLedger layPersonInGraceSample).isBaptized = true ∧
    (Ω₀.personLedger layPersonWithoutGraceSample).isBaptized = true ∧
    (Ω₀.personLedger layPersonWithoutGraceSample).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger layPersonInGraceSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger layPersonWithoutGraceSample).hasSanctifyingGrace = false ∧
    (CanonicalAct.goodAlmsgiving : canonicalSacramentalsModel.Act) ≠ .calumnyAct := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1922 register=R4_PASTORAL
Proves non-collapse of exorcism forms and affliction assessments, distinct
Trinitarian hypostases, and strict cardinality separation of popular devotions
(`4 > 1`) and covered sacramental domains (`4 > 1`) (`CCC 1668, 1673, 1674`).
-/
theorem witness_sacramentals_exorcism_and_piety_distinct :
    (ExorcismForm.simpleBaptismal : ExorcismForm) ≠ .majorSolemn ∧
    (AfflictionAssessment.medicalOrPsychologicalIllness : AfflictionAssessment) ≠
      .ascertainedDemonicPresence ∧
    canonicalSacramentalsModel.trinity.father ≠ canonicalSacramentalsModel.trinity.son ∧
    1 < canonicalSacramentalsModel.popularPiety.exemplarForms.length ∧
    1 < canonicalSacramentalsModel.primarySacramental.coveredDomains.length ∧
    canonicalSacramentalsModel.popularPiety.anchor1674.node.cccId = 1674 ∧
    canonicalSacramentalsModel.anchor1679.node.cccId = 1679 := by
  refine ⟨?_, ?_, ?_,
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    Nat.succ_lt_succ (Nat.zero_lt_succ _),
    rfl, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar2.Sacramentals
