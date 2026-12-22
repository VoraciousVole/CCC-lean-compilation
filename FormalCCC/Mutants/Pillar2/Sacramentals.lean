import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.Sacramentals
import FormalCCC.Adjudicated.Pillar2.Sacramentals

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 Cluster `P2_14_Sacramentals`
(`CCC 1667..1679`, reserved IDs `MUT-1920..MUT-1939`).

Every mutant `Mutant_<Name> (M : CanonicalSacramentalsModel)` obeys the upfront
**counterfeit-satisfiability contract**:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalSacramentalsModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalSacramentalsBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalSacramentalsModel) (hB : CanonicalSacramentalsBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely excludes the heresy.

Mutants covered (`9` substantive mutants):
- `MUT-1920`: `ExOpereOperatoSacramentalCollapse` (`CCC 1667, 1670`)
- `MUT-1921`: `SacramentalImprintsCharacter` (`CCC 1667, 1670`)
- `MUT-1922`: `ConsecratoryBlessingAsOrdination` (`CCC 1672`)
- `MUT-1923`: `NonOrdainedMajorExorcism` (`CCC 1673`)
- `MUT-1924`: `IllnessTreatedAsMajorExorcism` (`CCC 1673`)
- `MUT-1925`: `MagicNoPrayerOrDisposition` (`CCC 1668, 1670`)
- `MUT-1926`: `LayEcclesialBlessingPresidency` (`CCC 1669`)
- `MUT-1927`: `PopularPietyReplacesLiturgy` (`CCC 1675`)
- `MUT-1928`: `OneElementCollapse` (`CCC 1669, 1672, 1673`)
-/

namespace FormalCCC.Mutants.Pillar2.Sacramentals

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar2.Sacramentals
  (PopularDevotionKind PopularPietyFramework SacredSignEfficacyMode
   SubjectProfile SacramentalSpecification BlessingRite
   ConsecratoryBlessing ExorcismProtocol)
open FormalCCC.Adjudicated.Pillar2.Sacramentals

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

private def counterfeitSign : SacramentalSign :=
  { kind := .blessing
    institutedByChurch := true
    confersGraceExOpereOperato := true
    preparesForSacraments := false
    reliesOnChurchIntercession := false
    imprintsCharacter := true }

private def counterfeitLaySubject : SubjectProfile :=
  { label := "counterfeitLay"
    isBaptized := true
    hasSanctifyingGrace := false
    isWellDisposed := false
    role := .layOrUnbaptized }

private def counterfeitSpec : SacramentalSpecification :=
  { kernelSign := counterfeitSign
    efficacyMode := .sacramentExOpereOperato
    resemblesSacraments := false
    signifiesSpiritualEffects := false
    disposesToChiefSacramentalEffect := false
    sanctifiesLifeOccasions := false
    coveredDomains := []
    includesPrayer := false
    accompanyingSign := .prayerOnly
    regionalAdaptationByBishop := false
    respondsToCultureAndHistory := false
    drawsPowerFromPaschalMystery := false
    disposesToCooperateWithGrace := false
    directsMaterialUseToPraise := false }

private def counterfeitBlessing : BlessingRite :=
  { target := .objects
    scope := .domesticOrPersonal
    occupiesFirstPlace := false
    praisesGod := false
    petitionsDivineGifts := false
    rootedInChristBlessing := false
    invokesNameOfJesus := false
    usesSignOfCross := false }

private def counterfeitConsecration : ConsecratoryBlessing :=
  { personKind := none
    objectKind := none
    hasLastingImportance := false
    reservesForGodOrLiturgy := false
    isSacramentalOrdination := true
    imprintsOrdinationCharacter := true }

private def counterfeitExorcism : ExorcismProtocol :=
  { form := .majorSolemn
    minister := counterfeitLaySubject
    derivedFromChristOffice := false
    hasEpiscopalPermission := false
    proceedsWithPrudence := false
    strictlyObservesChurchRules := false
    assessment := .medicalOrPsychologicalIllness
    treatedAsMedicalScienceIfIllness := false }

private def counterfeitPopularPiety : PopularPietyFramework :=
  { anchor1674 := adjPastoralAnchor_1674
    anchor1675 := adjPastoralAnchor_1675
    anchor1676 := adjPastoralAnchor_1676
    anchor1674Id := rfl
    anchor1675Id := rfl
    anchor1676Id := rfl
    exemplarForms := []
    extendsLiturgicalLife := false
    replacesSacramentalLiturgy := true
    harmonizesWithLiturgicalSeasons := false
    liturgySuperiorByNature := false
    subjectToEpiscopalDiscernment := false
    subjectToGeneralChurchNorms := false
    purifiedWhenNeeded := false
    sustainsChristianHumanism := false }

/-- Base unconstrained `CanonicalSacramentalsModel` on `PUnit` carriers. -/
private def baseCounterfeitModel : CanonicalSacramentalsModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  sacramentalSign := counterfeitSign
  Person := PUnit
  personHasSanctifyingGrace := fun _ => True
  Act := PUnit
  toKernelAct := fun _ => Ω₀.toKernelAct .goodAlmsgiving
  layPersonInGrace := ()
  layPersonWithoutGrace := ()
  primarySacramental := counterfeitSpec
  derivedFromBaptismalPriesthood := false
  layMinisterExample :=
    { counterfeitLaySubject with role := .priest }
  ordainedMinisterExample := counterfeitLaySubject
  blessing := counterfeitBlessing
  consecratoryPerson := counterfeitConsecration
  dedicatedObject := counterfeitConsecration
  majorExorcism := counterfeitExorcism
  popularPiety := counterfeitPopularPiety
  anchor1679 := adjPastoralAnchor_1679

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-1920..MUT-1928`) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Collapses a sacramental into a sacrament conferring grace *ex opere operato*.
-/
def Mutant_ExOpereOperatoSacramentalCollapse (M : CanonicalSacramentalsModel) : Prop :=
  M.sacramentalSign.confersGraceExOpereOperato = true

theorem exists_counterfeit_ex_opere_operato_sacramental_collapse :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_ExOpereOperatoSacramentalCollapse M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1920 target=ExOpereOperatoSacramentalCollapse target_ccc=[1667,1670] -/
theorem refutes_ex_opere_operato_sacramental_collapse
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_ExOpereOperatoSacramentalCollapse M := by
  intro htrue
  dsimp only [Mutant_ExOpereOperatoSacramentalCollapse] at htrue
  have hfalse := (canonical_sacramental_efficacy_contrast hB).2.1
  rw [hfalse] at htrue
  cases htrue

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Claims a sacramental imprints an indelible character like Baptism/Confirmation/Orders.
-/
def Mutant_SacramentalImprintsCharacter (M : CanonicalSacramentalsModel) : Prop :=
  M.sacramentalSign.imprintsCharacter = true

theorem exists_counterfeit_sacramental_imprints_character :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_SacramentalImprintsCharacter M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1921 target=SacramentalImprintsCharacter target_ccc=[1667,1670] -/
theorem refutes_sacramental_imprints_character
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_SacramentalImprintsCharacter M := by
  intro htrue
  dsimp only [Mutant_SacramentalImprintsCharacter] at htrue
  have hfalse := (canonical_sacramental_efficacy_contrast hB).2.2.1
  rw [hfalse] at htrue
  cases htrue

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Conflates a lasting consecratory blessing of a person with sacramental ordination.
-/
def Mutant_ConsecratoryBlessingAsOrdination (M : CanonicalSacramentalsModel) : Prop :=
  M.consecratoryPerson.isSacramentalOrdination = true

theorem exists_counterfeit_consecratory_blessing_as_ordination :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_ConsecratoryBlessingAsOrdination M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1922 target=ConsecratoryBlessingAsOrdination target_ccc=[1672] -/
theorem refutes_consecratory_blessing_as_ordination
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_ConsecratoryBlessingAsOrdination M := by
  intro hord
  dsimp only [Mutant_ConsecratoryBlessingAsOrdination] at hord
  have hfalse := (canonical_consecration_exorcism_and_piety hB).1
  rw [hfalse] at hord
  cases hord

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Authorizes a non-ordained layperson to perform a major (solemn) exorcism.
-/
def Mutant_NonOrdainedMajorExorcism (M : CanonicalSacramentalsModel) : Prop :=
  M.majorExorcism.form = .majorSolemn ∧
  M.majorExorcism.minister.role = .layOrUnbaptized

theorem exists_counterfeit_non_ordained_major_exorcism :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_NonOrdainedMajorExorcism M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1923 target=NonOrdainedMajorExorcism target_ccc=[1673] -/
theorem refutes_non_ordained_major_exorcism
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_NonOrdainedMajorExorcism M := by
  rintro ⟨_, hlay⟩
  have hpr := (canonical_consecration_exorcism_and_piety hB).2.2.2.1
  rw [hpr] at hlay
  cases hlay

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Treats medical or psychological illness as eligible for major exorcism rather than
medical science.
-/
def Mutant_IllnessTreatedAsMajorExorcism (M : CanonicalSacramentalsModel) : Prop :=
  M.majorExorcism.form = .majorSolemn ∧
  M.majorExorcism.assessment = .medicalOrPsychologicalIllness

theorem exists_counterfeit_illness_treated_as_major_exorcism :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_IllnessTreatedAsMajorExorcism M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1924 target=IllnessTreatedAsMajorExorcism target_ccc=[1673] -/
theorem refutes_illness_treated_as_major_exorcism
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_IllnessTreatedAsMajorExorcism M := by
  rintro ⟨_, hill⟩
  have hasc := (canonical_consecration_exorcism_and_piety hB).2.2.2.2.2.1
  rw [hasc] at hill
  cases hill

/--
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Magic/automatic efficacy mutant: omits prayer and cooperation with grace.
-/
def Mutant_MagicNoPrayerOrDisposition (M : CanonicalSacramentalsModel) : Prop :=
  M.primarySacramental.includesPrayer = false ∧
  M.primarySacramental.disposesToCooperateWithGrace = false

theorem exists_counterfeit_magic_no_prayer_or_disposition :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_MagicNoPrayerOrDisposition M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, rfl⟩⟩

/-- @mutant id=MUT-1925 target=MagicNoPrayerOrDisposition target_ccc=[1668,1670] -/
theorem refutes_magic_no_prayer_or_disposition
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_MagicNoPrayerOrDisposition M := by
  rintro ⟨hno, _⟩
  have hpr := (canonical_sacramental_efficacy_contrast hB).2.2.2.2.1
  rw [hpr] at hno
  cases hno

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Claims the lay minister example may preside over ecclesial or sacramental blessings.
-/
def Mutant_LayEcclesialBlessingPresidency (M : CanonicalSacramentalsModel) : Prop :=
  M.layMinisterExample.canPresideBlessing .ecclesialOrSacramental = true

theorem exists_counterfeit_lay_ecclesial_blessing_presidency :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_LayEcclesialBlessingPresidency M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1926 target=LayEcclesialBlessingPresidency target_ccc=[1669] -/
theorem refutes_lay_ecclesial_blessing_presidency
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_LayEcclesialBlessingPresidency M := by
  intro hpres
  dsimp only [Mutant_LayEcclesialBlessingPresidency] at hpres
  have hno := hB.ministryAndGraceDecouplingLaws.2.1
  rw [hno] at hpres
  cases hpres

/--
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
Subverts liturgical priority by claiming popular piety replaces sacramental liturgy.
-/
def Mutant_PopularPietyReplacesLiturgy (M : CanonicalSacramentalsModel) : Prop :=
  M.popularPiety.replacesSacramentalLiturgy = true

theorem exists_counterfeit_popular_piety_replaces_liturgy :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_PopularPietyReplacesLiturgy M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-1927 target=PopularPietyReplacesLiturgy target_ccc=[1675] -/
theorem refutes_popular_piety_replaces_liturgy
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_PopularPietyReplacesLiturgy M := by
  intro hrep
  dsimp only [Mutant_PopularPietyReplacesLiturgy] at hrep
  have hno := (canonical_consecration_exorcism_and_piety hB).2.2.2.2.2.2.2.1
  rw [hno] at hrep
  cases hrep

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
One-element collapse mutant collapsing the `Person` and `Act` carriers to a single point.
-/
def Mutant_OneElementCollapse (M : CanonicalSacramentalsModel) : Prop :=
  (∀ p₁ p₂ : M.Person, p₁ = p₂) ∧
  (∀ a₁ a₂ : M.Act, a₁ = a₂)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalSacramentalsModel,
      Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-1928 target=OneElementCollapse target_ccc=[1669,1672,1673] -/
theorem refutes_one_element_collapse
    (M : CanonicalSacramentalsModel)
    (hB : CanonicalSacramentalsBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hp, _⟩
  exact hB.ministryAndGraceDecouplingLaws.2.2.2.2.2.2.1
    (hp M.layPersonInGrace M.layPersonWithoutGrace)

end FormalCCC.Mutants.Pillar2.Sacramentals
