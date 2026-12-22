import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of cluster `P2_14_Sacramentals` (`CCC 1667..1679`):
- Body paragraphs: `CCC 1667..1676` (10 paragraphs: `7` `R2_SACRAMENTAL` [`1667..1673`]
  and `3` `R4_PASTORAL` [`1674..1676`]).
- *In Brief* block `B45`: `CCC 1677..1679` (3 paragraphs: `2` `R2_SACRAMENTAL` [`1677, 1678`]
  and `1` `R4_PASTORAL` [`1679`]).
- Total: `13` unique paragraphs (`R1=0, R2=9, R3=0, R4=4`).

Key formalization invariants:
1. Reuses `FormalCCC.Kernel.SacramentalSign` and `SacramentalSignKind` from `SacramentsExt.lean`,
   plus `SacramentalConfig` and `MinisterialRole` from `Sacramental.lean`.
2. Strictly separates `isBaptized` from `hasSanctifyingGrace` in `SubjectProfile`, proving
   independence of baptismal status from current state of grace.
3. Enforces the efficacy contrast between sacraments (*ex opere operato* grace and optional
   character) and sacramentals (ecclesial intercession preparing and disposing for grace).
4. Encodes graded blessing reservation (`1669`), non-ordination status of consecratory blessings
   (`1672`), and canonical/medical discernment gates for major exorcism (`1673`).
5. Anchors all `4` `R4_PASTORAL` paragraphs (`1674, 1675, 1676, 1679`) non-vacuously via
   `FormalCCC.Kernel.PastoralAnchor` bound to exact `p2Chunk12` nodes, with zero vacuous
   `True` propositions.
6. Formalizes *In Brief* block `B45` (`1677..1679`) entailments with explicit typed bridge
   structures isolating terminological and conceptual refinements relative to body paragraphs.
7. Provides a fully constructive non-`Unit` witness and `ProvenanceSpan.fitsNode` proofs
   against `FormalCCC.Structure.Pillar2.p2Chunk12` for all `13/13` paragraphs (`1667..1679`).
-/

namespace FormalCCC.BlindA.Pillar2.Sacramentals

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Block `B45` Validation (`CCC 1667..1679`) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
Cluster descriptor for `P2_14_Sacramentals` (`CCC 1667..1679`).
-/
def clusterRef_P2_14 : ClusterRef :=
  { clusterId := "P2_14_Sacramentals"
    pillar := 2
    startId := 1667
    endId := 1679
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
Confirms `clusterRef_P2_14` stays within Pillar 2 bounds.
-/
theorem clusterRef_P2_14_valid : clusterRef_P2_14.isValid = true := rfl

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Validates structural well-formedness of *In Brief* block `B45`.
-/
theorem inBriefBlock_B45_valid : blockValid inBriefBlock_45 = true := rfl

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Verifies the summary paragraph list for `B45`.
-/
theorem inBriefBlock_B45_ids : inBriefBlock_45.inBriefIds = [1677, 1678, 1679] := rfl

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Verifies the body paragraph list summarized by `B45`.
-/
theorem inBriefBlock_B45_body_ids :
    inBriefBlock_45.bodyIds = [1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676] := rfl

/-! ## Section 1: Structural `R4_PASTORAL` Anchors (`CCC 1674..1676, 1679`) -/

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1674` inside `p2Chunk12`.
-/
def node1674 : ParagraphNode := p2Chunk12[8]'(by decide)

/--
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1675` inside `p2Chunk12`.
-/
def node1675 : ParagraphNode := p2Chunk12[9]'(by decide)

/--
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1676` inside `p2Chunk12`.
-/
def node1676 : ParagraphNode := p2Chunk12[10]'(by decide)

/--
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1679` inside `p2Chunk12`.
-/
def node1679 : ParagraphNode := p2Chunk12[13]'(by decide)

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 1674` (catechetical attention to popular devotions).
-/
def pastoralAnchor_1674 : PastoralAnchor :=
  { node := node1674
    span := { cccId := 1674, spanStart := 0, spanEnd := 434, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 1675` (harmony and subordination of piety to liturgy).
-/
def pastoralAnchor_1675 : PastoralAnchor :=
  { node := node1675
    span := { cccId := 1675, spanStart := 0, spanEnd := 337, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 1676` (episcopal discernment and popular wisdom).
-/
def pastoralAnchor_1676 : PastoralAnchor :=
  { node := node1676
    span := { cccId := 1676, spanStart := 0, spanEnd := 1240, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 1679` (*In Brief* summary on culturally rooted popular piety).
-/
def pastoralAnchor_1679 : PastoralAnchor :=
  { node := node1679
    span := { cccId := 1679, spanStart := 0, spanEnd := 313, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
Representative catalog of devotional forms mentioned in `CCC 1674`.
-/
inductive PopularDevotionKind where
  | relicVeneration
  | sanctuaryVisit
  | pilgrimage
  | procession
  | wayOfTheCross
  | religiousDance
  | rosary
  | sacredMedal
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Non-vacuous pastoral ordering record linking the three body anchors (`1674..1676`)
to concrete devotional governance invariants.
-/
structure PopularPietyFramework where
  anchor1674 : PastoralAnchor
  anchor1675 : PastoralAnchor
  anchor1676 : PastoralAnchor
  anchor1674Id : anchor1674.node.cccId = 1674
  anchor1675Id : anchor1675.node.cccId = 1675
  anchor1676Id : anchor1676.node.cccId = 1676
  exemplarForms : List PopularDevotionKind
  extendsLiturgicalLife : Bool
  replacesSacramentalLiturgy : Bool
  harmonizesWithLiturgicalSeasons : Bool
  liturgySuperiorByNature : Bool
  subjectToEpiscopalDiscernment : Bool
  subjectToGeneralChurchNorms : Bool
  purifiedWhenNeeded : Bool
  sustainsChristianHumanism : Bool

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Governance check ensuring popular devotions remain subordinate to liturgy and
under episcopal oversight.
-/
def PopularPietyFramework.isOrdered (pf : PopularPietyFramework) : Bool :=
  !pf.exemplarForms.isEmpty &&
  pf.extendsLiturgicalLife &&
  !pf.replacesSacramentalLiturgy &&
  pf.harmonizesWithLiturgicalSeasons &&
  pf.liturgySuperiorByNature &&
  pf.subjectToEpiscopalDiscernment &&
  pf.subjectToGeneralChurchNorms &&
  pf.purifiedWhenNeeded &&
  pf.sustainsChristianHumanism

/--
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Any ordered popular piety framework forbids replacing liturgy and keeps episcopal oversight.
-/
theorem popular_piety_subordinate_to_liturgy {pf : PopularPietyFramework}
    (hord : pf.isOrdered = true) :
    pf.replacesSacramentalLiturgy = false ∧
    pf.liturgySuperiorByNature = true ∧
    pf.subjectToEpiscopalDiscernment = true := by
  simp only [PopularPietyFramework.isOrdered, Bool.and_eq_true, Bool.not_eq_true'] at hord
  exact ⟨hord.1.1.1.1.1.1.2, hord.1.1.1.1.2, hord.1.1.1.2⟩

/-! ## Section 2: Decoupled Subject State & Sacramental Definition (`CCC 1667..1670`) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Distinguishes institutional origin and grace-conferral mode of the seven sacraments
versus Church-instituted sacramentals.
-/
inductive SacredSignEfficacyMode where
  | sacramentExOpereOperato
  | sacramentalEcclesialIntercession
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
Domains of Christian life sanctified through sacramentals.
-/
inductive SacramentalDomain where
  | churchMinistry
  | stateOfLife
  | lifeCircumstance
  | useOfCreatedThings
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
Specific ritual signs frequently paired with sacramental prayer.
-/
inductive AccompanyingRitualSign where
  | prayerOnly
  | layingOnOfHands
  | signOfCross
  | holyWaterSprinkling
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
Indicates whether a ritual sign explicitly evokes Baptism (holy water sprinkling).
-/
def AccompanyingRitualSign.recallsBaptism : AccompanyingRitualSign → Bool
  | .holyWaterSprinkling => true
  | _ => false

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Profile of a Christian subject strictly decoupling `isBaptized` from `hasSanctifyingGrace`,
`isWellDisposed`, and ordained `role`.
-/
structure SubjectProfile where
  label : String
  isBaptized : Bool
  hasSanctifyingGrace : Bool
  isWellDisposed : Bool
  role : MinisterialRole
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Demonstrates independence: baptismal status does not collapse into current sanctifying grace.
-/
theorem isBaptized_decoupled_from_hasSanctifyingGrace :
    ∃ s1 s2 : SubjectProfile,
      s1.isBaptized = true ∧ s1.hasSanctifyingGrace = true ∧
      s2.isBaptized = true ∧ s2.hasSanctifyingGrace = false ∧
      s1 ≠ s2 := by
  refine ⟨
    { label := "baptizedInGrace", isBaptized := true, hasSanctifyingGrace := true,
      isWellDisposed := true, role := .layOrUnbaptized },
    { label := "baptizedWithoutGrace", isBaptized := true, hasSanctifyingGrace := false,
      isWellDisposed := false, role := .layOrUnbaptized },
    by decide⟩

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Gradation of blessing scope governing reservation to ordained ministry.
-/
inductive BlessingEcclesialScope where
  | domesticOrPersonal
  | communityNonLiturgical
  | ecclesialOrSacramental
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
True iff the ministerial role belongs to ordained orders (bishop, priest, deacon).
-/
def isOrdainedRole : MinisterialRole → Bool
  | .bishop => true
  | .priest => true
  | .deacon => true
  | .layOrUnbaptized => false

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Checks whether a subject may preside over a blessing of the given ecclesial scope.
Lay baptized faithful may preside over domestic/personal blessings, while ecclesial
and sacramental blessings are reserved to ordained clergy.
-/
def SubjectProfile.canPresideBlessing (s : SubjectProfile) (scope : BlessingEcclesialScope) : Bool :=
  match scope with
  | .domesticOrPersonal => s.isBaptized
  | .communityNonLiturgical => s.isBaptized && (isOrdainedRole s.role || s.isWellDisposed)
  | .ecclesialOrSacramental => s.isBaptized && isOrdainedRole s.role

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Ecclesial or sacramental blessings are never validly presided over by non-ordained persons.
-/
theorem ecclesial_blessing_requires_ordained {s : SubjectProfile}
    (hpres : s.canPresideBlessing .ecclesialOrSacramental = true) :
    s.isBaptized = true ∧ isOrdainedRole s.role = true := by
  simp only [SubjectProfile.canPresideBlessing, Bool.and_eq_true] at hpres
  exact hpres

/--
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
Every baptized person shares the call to bless within the domestic sphere regardless of
whether current sanctifying grace is present.
-/
theorem baptized_may_bless_domestically_independent_of_grace (s : SubjectProfile)
    (hbap : s.isBaptized = true) :
    s.canPresideBlessing .domesticOrPersonal = true ∧
    ({ s with hasSanctifyingGrace := !s.hasSanctifyingGrace }).canPresideBlessing .domesticOrPersonal = true := by
  simp [SubjectProfile.canPresideBlessing, hbap]

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Core specification of a sacramental wrapping `Kernel.SacramentalSign` with
definition, cultural adaptation, prayer-sign structure, and Paschal efficacy source.
-/
structure SacramentalSpecification where
  kernelSign : SacramentalSign
  efficacyMode : SacredSignEfficacyMode
  resemblesSacraments : Bool
  signifiesSpiritualEffects : Bool
  disposesToChiefSacramentalEffect : Bool
  sanctifiesLifeOccasions : Bool
  coveredDomains : List SacramentalDomain
  includesPrayer : Bool
  accompanyingSign : AccompanyingRitualSign
  regionalAdaptationByBishop : Bool
  respondsToCultureAndHistory : Bool
  drawsPowerFromPaschalMystery : Bool
  disposesToCooperateWithGrace : Bool
  directsMaterialUseToPraise : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Canonical soundness condition on a sacramental specification.
-/
def SacramentalSpecification.isCanonical (sp : SacramentalSpecification) : Bool :=
  sp.kernelSign.isCanonical &&
  (sp.efficacyMode == .sacramentalEcclesialIntercession) &&
  sp.resemblesSacraments &&
  sp.signifiesSpiritualEffects &&
  sp.disposesToChiefSacramentalEffect &&
  sp.sanctifiesLifeOccasions &&
  !sp.coveredDomains.isEmpty &&
  sp.includesPrayer &&
  sp.drawsPowerFromPaschalMystery &&
  sp.disposesToCooperateWithGrace &&
  sp.directsMaterialUseToPraise

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Canonical sacramentals never operate in the *ex opere operato* mode of the seven sacraments
and never imprint an indelible character, yet always prepare for and dispose toward grace.
-/
theorem sacramental_never_ex_opere_operato {sp : SacramentalSpecification}
    (hcan : sp.isCanonical = true) :
    sp.kernelSign.institutedByChurch = true ∧
    sp.kernelSign.confersGraceExOpereOperato = false ∧
    sp.kernelSign.imprintsCharacter = false ∧
    sp.kernelSign.reliesOnChurchIntercession = true ∧
    sp.disposesToCooperateWithGrace = true ∧
    sp.drawsPowerFromPaschalMystery = true := by
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hcan
  have hk := sacramental_distinct_from_seven_sacraments hcan.1.1.1.1.1.1.1.1.1.1
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hcan.1.2, hcan.1.1.2⟩

/--
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
Every canonical sacramental includes a prayer regardless of optional accompanying gesture.
-/
theorem sacramental_always_includes_prayer {sp : SacramentalSpecification}
    (hcan : sp.isCanonical = true) :
    sp.includesPrayer = true := by
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hcan
  exact hcan.1.1.1.2

/--
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Strict efficacy contrast between a valid character-imprinting sacrament (`Kernel.SacramentalConfig`)
and a canonical sacramental (`Kernel.SacramentalSign`): only the former yields *ex opere operato*
validity and character imprinting, while both differ in institution mode.
-/
theorem sacrament_vs_sacramental_contrast
    (cfg : SacramentalConfig) (sp : SacramentalSpecification)
    (hSacValid : cfg.isValid = true)
    (hHasChar : cfg.sacrament.hasCharacter = true)
    (hSgCan : sp.isCanonical = true) :
    (evaluateSacrament cfg).isValid = true ∧
    (evaluateSacrament cfg).character.imprintsCharacter = true ∧
    sp.kernelSign.confersGraceExOpereOperato = false ∧
    sp.kernelSign.imprintsCharacter = false ∧
    sp.efficacyMode ≠ .sacramentExOpereOperato := by
  have hk := sacramental_never_ex_opere_operato hSgCan
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hSgCan
  have hmode : sp.efficacyMode = .sacramentalEcclesialIntercession := by
    have hm := hSgCan.1.1.1.1.1.1.1.1.1.2
    cases h : sp.efficacyMode with
    | sacramentExOpereOperato =>
      rw [h] at hm
      contradiction
    | sacramentalEcclesialIntercession => rfl
  refine ⟨by simp [evaluateSacrament, hSacValid],
          by simp [evaluateSacrament, hSacValid, hHasChar],
          hk.2.1, hk.2.2.1, ?_⟩
  rw [hmode]
  intro hcontra
  cases hcontra

/--
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
Well-disposed reception of a sacramental requires subjective openness (`isWellDisposed`),
which is tracked independently of `isBaptized` and prior `hasSanctifyingGrace`.
-/
def receivesSanctifyingFruitOfSacramental (sp : SacramentalSpecification)
    (subj : SubjectProfile) : Bool :=
  sp.isCanonical && subj.isWellDisposed

/-! ## Section 3: Blessings, Consecrations, & Exorcisms (`CCC 1671..1673`) -/

/--
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
Primary targets of blessings highlighted in `CCC 1671`.
-/
inductive BlessingTargetKind where
  | persons
  | meals
  | objects
  | places
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
Structure of an ecclesial blessing combining praise of God, petition for divine gifts,
invocation of Jesus, and the customary sign of the cross.
-/
structure BlessingRite where
  target : BlessingTargetKind
  scope : BlessingEcclesialScope
  occupiesFirstPlace : Bool
  praisesGod : Bool
  petitionsDivineGifts : Bool
  rootedInChristBlessing : Bool
  invokesNameOfJesus : Bool
  usesSignOfCross : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
Canonical validity check for a blessing rite.
-/
def BlessingRite.isCanonical (b : BlessingRite) : Bool :=
  b.occupiesFirstPlace &&
  b.praisesGod &&
  b.petitionsDivineGifts &&
  b.rootedInChristBlessing &&
  b.invokesNameOfJesus

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Categories of lasting consecratory blessings of persons (never sacramental ordination).
-/
inductive ConsecratedPersonBlessingKind where
  | abbotOrAbbess
  | virginConsecration
  | widowConsecration
  | religiousProfession
  | readerAcolyteOrCatechistMinistry
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Categories of dedicated or blessed sacred places and liturgical objects.
-/
inductive DedicatedObjectOrPlaceKind where
  | churchOrAltar
  | holyOils
  | liturgicalVessels
  | vestments
  | bells
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Specification of a lasting consecratory blessing explicitly barred from collapsing into Holy Orders.
-/
structure ConsecratoryBlessing where
  personKind : Option ConsecratedPersonBlessingKind
  objectKind : Option DedicatedObjectOrPlaceKind
  hasLastingImportance : Bool
  reservesForGodOrLiturgy : Bool
  isSacramentalOrdination : Bool
  imprintsOrdinationCharacter : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Canonical integrity of a consecratory blessing or dedication.
-/
def ConsecratoryBlessing.isCanonical (cb : ConsecratoryBlessing) : Bool :=
  (cb.personKind.isSome || cb.objectKind.isSome) &&
  cb.hasLastingImportance &&
  cb.reservesForGodOrLiturgy &&
  !cb.isSacramentalOrdination &&
  !cb.imprintsOrdinationCharacter

/--
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
Lasting consecratory blessings of persons or objects are strictly distinct from Holy Orders.
-/
theorem consecratory_blessing_not_ordination {cb : ConsecratoryBlessing}
    (hcan : cb.isCanonical = true) :
    cb.isSacramentalOrdination = false ∧ cb.imprintsOrdinationCharacter = false := by
  simp only [ConsecratoryBlessing.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  exact ⟨hcan.1.2, hcan.2⟩

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Distinguishes simple baptismal exorcism from major (solemn) exorcism.
-/
inductive ExorcismForm where
  | simpleBaptismal
  | majorSolemn
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Discernment status distinguishing ordinary illness from ascertained demonic presence.
-/
inductive AfflictionAssessment where
  | unassessed
  | medicalOrPsychologicalIllness
  | ascertainedDemonicPresence
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Configuration for an exorcism rite enforcing Christ-given authority, episcopal permission
for major exorcism, prudence, Church rules, and medical/psychological discernment.
-/
structure ExorcismProtocol where
  form : ExorcismForm
  minister : SubjectProfile
  derivedFromChristOffice : Bool
  hasEpiscopalPermission : Bool
  proceedsWithPrudence : Bool
  strictlyObservesChurchRules : Bool
  assessment : AfflictionAssessment
  treatedAsMedicalScienceIfIllness : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Canonical authorization gate for performing an exorcism.
-/
def ExorcismProtocol.isAuthorized (ex : ExorcismProtocol) : Bool :=
  ex.derivedFromChristOffice &&
  ex.strictlyObservesChurchRules &&
  match ex.form with
  | .simpleBaptismal => ex.minister.isBaptized && isOrdainedRole ex.minister.role
  | .majorSolemn =>
    (ex.minister.role == .priest) &&
    ex.hasEpiscopalPermission &&
    ex.proceedsWithPrudence &&
    (ex.assessment == .ascertainedDemonicPresence)

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Major exorcism requires a priest, episcopal permission, prudence, and ascertained demonic presence.
-/
theorem major_exorcism_conditions {ex : ExorcismProtocol}
    (hmaj : ex.form = .majorSolemn)
    (hauth : ex.isAuthorized = true) :
    ex.minister.role = .priest ∧
    ex.hasEpiscopalPermission = true ∧
    ex.proceedsWithPrudence = true ∧
    ex.assessment = .ascertainedDemonicPresence := by
  simp only [ExorcismProtocol.isAuthorized, hmaj, Bool.and_eq_true] at hauth
  have hrole : ex.minister.role = .priest := by
    have hr := hauth.2.1.1.1
    cases h : ex.minister.role with
    | priest => rfl
    | bishop => rw [h] at hr; contradiction
    | deacon => rw [h] at hr; contradiction
    | layOrUnbaptized => rw [h] at hr; contradiction
  have hassess : ex.assessment = .ascertainedDemonicPresence := by
    have ha := hauth.2.2
    cases h : ex.assessment with
    | ascertainedDemonicPresence => rfl
    | unassessed => rw [h] at ha; contradiction
    | medicalOrPsychologicalIllness => rw [h] at ha; contradiction
  exact ⟨hrole, hauth.2.1.1.2, hauth.2.1.2, hassess⟩

/--
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
Medical or psychological illness blocks authorization of a major exorcism.
-/
theorem illness_blocks_major_exorcism (ex : ExorcismProtocol)
    (hmaj : ex.form = .majorSolemn)
    (hill : ex.assessment = .medicalOrPsychologicalIllness) :
    ex.isAuthorized = false := by
  simp only [ExorcismProtocol.isAuthorized, hmaj, hill]
  have hfalse : (AfflictionAssessment.medicalOrPsychologicalIllness ==
      AfflictionAssessment.ascertainedDemonicPresence) = false := by decide
  simp [hfalse]

/-! ## Section 4: Unified Cluster Doctrine Structure -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Complete formal package covering `CCC 1667..1676` (all 7 `R2_SACRAMENTAL` and 3 `R4_PASTORAL`
body paragraphs of `P2_14_Sacramentals`).
-/
structure SacramentalsDoctrine where
  primarySacramental : SacramentalSpecification
  derivedFromBaptismalPriesthood : Bool
  layMinisterExample : SubjectProfile
  ordainedMinisterExample : SubjectProfile
  blessing : BlessingRite
  consecratoryPerson : ConsecratoryBlessing
  dedicatedObject : ConsecratoryBlessing
  majorExorcism : ExorcismProtocol
  popularPiety : PopularPietyFramework

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
Global canonical predicate for `SacramentalsDoctrine`.
-/
def SacramentalsDoctrine.isCanonical (d : SacramentalsDoctrine) : Bool :=
  d.primarySacramental.isCanonical &&
  d.derivedFromBaptismalPriesthood &&
  d.layMinisterExample.canPresideBlessing .domesticOrPersonal &&
  !d.layMinisterExample.canPresideBlessing .ecclesialOrSacramental &&
  d.ordainedMinisterExample.canPresideBlessing .ecclesialOrSacramental &&
  d.blessing.isCanonical &&
  d.consecratoryPerson.isCanonical &&
  d.dedicatedObject.isCanonical &&
  d.majorExorcism.isAuthorized &&
  d.popularPiety.isOrdered

/-! ## Section 5: *In Brief* Block `B45` Entailments (`CCC 1677..1679`) -/

/--
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
Summary claim of `CCC 1677` (*In Brief* `B45`): sacramentals are Church-instituted sacred signs
preparing persons for sacramental fruit and sanctifying diverse circumstances of life.
-/
structure InBrief1677Claim where
  churchInstitutedSacredSign : Prop
  preparesForFruitOfSacraments : Prop
  sanctifiesLifeCircumstances : Prop

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
Typed bridge premise mapping body `1667` phrasing ("chief effect") to summary `1677` phrasing
("fruit of the sacraments").
-/
structure Bridge1677_FruitTerminology (d : SacramentalsDoctrine) (c : InBrief1677Claim) where
  chiefEffectImpliesFruit :
    d.primarySacramental.disposesToChiefSacramentalEffect = true →
    c.preparesForFruitOfSacraments

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
Entailment theorem for `CCC 1677` from body `SacramentalsDoctrine` plus explicit typed bridge.
-/
theorem entails_1677_sacramentals_definition (d : SacramentalsDoctrine)
    (hcan : d.isCanonical = true)
    (c1677 : InBrief1677Claim)
    (hInst : d.primarySacramental.kernelSign.institutedByChurch = true →
      c1677.churchInstitutedSacredSign)
    (hSanct : d.primarySacramental.sanctifiesLifeOccasions = true →
      c1677.sanctifiesLifeCircumstances)
    (bridge : Bridge1677_FruitTerminology d c1677) :
    c1677.churchInstitutedSacredSign ∧
    c1677.preparesForFruitOfSacraments ∧
    c1677.sanctifiesLifeCircumstances := by
  simp only [SacramentalsDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hsp := hcan.1.1.1.1.1.1.1.1.1
  have hk := sacramental_never_ex_opere_operato hsp
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hsp
  exact ⟨hInst hk.1,
         bridge.chiefEffectImpliesFruit hsp.1.1.1.1.1.1.2,
         hSanct hsp.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
Summary claim of `CCC 1678` (*In Brief* `B45`): blessings occupy an important place, combining
praise of God for gifts and ecclesial intercession for Gospel-aligned use of those gifts.
-/
structure InBrief1678Claim where
  blessingsHoldImportantPlace : Prop
  praisesGodForGifts : Prop
  intercedesForGospelUseOfGifts : Prop

/--
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
Typed bridge premise refining `1670` ("proper use directed toward sanctification and praise")
and `1671` ("asks for divine gifts") into `1678` ("use according to the spirit of the Gospel").
-/
structure Bridge1678_GospelUse (d : SacramentalsDoctrine) (c : InBrief1678Claim) where
  properUseAndPetitionYieldGospelUse :
    d.primarySacramental.directsMaterialUseToPraise = true →
    d.blessing.petitionsDivineGifts = true →
    d.primarySacramental.kernelSign.reliesOnChurchIntercession = true →
    c.intercedesForGospelUseOfGifts

/--
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
Entailment theorem for `CCC 1678` from body `SacramentalsDoctrine` plus explicit typed bridge.
-/
theorem entails_1678_blessings_gospel_use (d : SacramentalsDoctrine)
    (hcan : d.isCanonical = true)
    (c1678 : InBrief1678Claim)
    (hImp : d.blessing.occupiesFirstPlace = true → c1678.blessingsHoldImportantPlace)
    (hPraise : d.blessing.praisesGod = true → c1678.praisesGodForGifts)
    (bridge : Bridge1678_GospelUse d c1678) :
    c1678.blessingsHoldImportantPlace ∧
    c1678.praisesGodForGifts ∧
    c1678.intercedesForGospelUseOfGifts := by
  simp only [SacramentalsDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hsp := hcan.1.1.1.1.1.1.1.1.1
  have hbl := hcan.1.1.1.1.2
  have hk := sacramental_never_ex_opere_operato hsp
  simp only [SacramentalSpecification.isCanonical, Bool.and_eq_true] at hsp
  simp only [BlessingRite.isCanonical, Bool.and_eq_true] at hbl
  exact ⟨hImp hbl.1.1.1.1,
         hPraise hbl.1.1.1.2,
         bridge.properUseAndPetitionYieldGospelUse hsp.2 hbl.1.1.2 hk.2.2.2.1⟩

/--
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Summary claim of `CCC 1679` (*In Brief* `B45`): anchored pastoral summary noting popular piety
rooted across cultures, clarified in faith, and fostered where expressing evangelical instinct.
-/
structure InBrief1679Claim where
  anchor1679 : PastoralAnchor
  anchor1679Id : anchor1679.node.cccId = 1679
  nourishedBeyondLiturgy : Prop
  clarifiedInLightOfFaith : Prop
  fosteredWhenEvangelicalAndWise : Prop

/--
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Typed bridge premise isolating the link from `1676` pastoral discernment and wisdom to
`1679` cultural rootedness and fostering criteria.
-/
structure Bridge1679_CulturalRootedness (d : SacramentalsDoctrine) (c : InBrief1679Claim) where
  discernmentClarifiesInFaith :
    d.popularPiety.purifiedWhenNeeded = true →
    d.popularPiety.subjectToEpiscopalDiscernment = true →
    c.clarifiedInLightOfFaith
  humanismFostersCulturallyRootedPiety :
    d.popularPiety.sustainsChristianHumanism = true →
    d.popularPiety.anchor1676.node.cccId = 1676 →
    c.fosteredWhenEvangelicalAndWise

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Non-vacuous anchored entailment theorem for `CCC 1679` (`B45`).
-/
theorem entails_1679_popular_piety (d : SacramentalsDoctrine)
    (hcan : d.isCanonical = true)
    (c1679 : InBrief1679Claim)
    (hExt : d.popularPiety.extendsLiturgicalLife = true → c1679.nourishedBeyondLiturgy)
    (bridge : Bridge1679_CulturalRootedness d c1679) :
    c1679.anchor1679.node.cccId = 1679 ∧
    c1679.nourishedBeyondLiturgy ∧
    c1679.clarifiedInLightOfFaith ∧
    c1679.fosteredWhenEvangelicalAndWise := by
  simp only [SacramentalsDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hpi := hcan.2
  simp only [PopularPietyFramework.isOrdered, Bool.and_eq_true] at hpi
  exact ⟨c1679.anchor1679Id,
         hExt hpi.1.1.1.1.1.1.1.2,
         bridge.discernmentClarifiesInFaith hpi.1.2 hpi.1.1.1.2,
         bridge.humanismFostersCulturallyRootedPiety hpi.2 d.popularPiety.anchor1676Id⟩

/-! ## Section 6: Constructive Non-`Unit` Witness & `fitsNode` Coverage (`CCC 1667..1679`) -/

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
Constructive witness of `Kernel.SacramentalSign` for liturgical blessings.
-/
def witnessKernelSacramentalSign : SacramentalSign :=
  { kind := .blessing
    institutedByChurch := true
    confersGraceExOpereOperato := false
    preparesForSacraments := true
    reliesOnChurchIntercession := true
    imprintsCharacter := false }

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
Complete non-`Unit` constructive witness of `SacramentalsDoctrine`.
-/
def witnessSacramentalsDoctrine : SacramentalsDoctrine :=
  { primarySacramental :=
      { kernelSign := witnessKernelSacramentalSign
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
    derivedFromBaptismalPriesthood := true
    layMinisterExample :=
      { label := "baptizedLayParent"
        isBaptized := true
        hasSanctifyingGrace := false
        isWellDisposed := true
        role := .layOrUnbaptized }
    ordainedMinisterExample :=
      { label := "ordainedParishPriest"
        isBaptized := true
        hasSanctifyingGrace := true
        isWellDisposed := true
        role := .priest }
    blessing :=
      { target := .persons
        scope := .domesticOrPersonal
        occupiesFirstPlace := true
        praisesGod := true
        petitionsDivineGifts := true
        rootedInChristBlessing := true
        invokesNameOfJesus := true
        usesSignOfCross := true }
    consecratoryPerson :=
      { personKind := some .virginConsecration
        objectKind := none
        hasLastingImportance := true
        reservesForGodOrLiturgy := true
        isSacramentalOrdination := false
        imprintsOrdinationCharacter := false }
    dedicatedObject :=
      { personKind := none
        objectKind := some .churchOrAltar
        hasLastingImportance := true
        reservesForGodOrLiturgy := true
        isSacramentalOrdination := false
        imprintsOrdinationCharacter := false }
    majorExorcism :=
      { form := .majorSolemn
        minister :=
          { label := "authorizedExorcistPriest"
            isBaptized := true
            hasSanctifyingGrace := true
            isWellDisposed := true
            role := .priest }
        derivedFromChristOffice := true
        hasEpiscopalPermission := true
        proceedsWithPrudence := true
        strictlyObservesChurchRules := true
        assessment := .ascertainedDemonicPresence
        treatedAsMedicalScienceIfIllness := true }
    popularPiety :=
      { anchor1674 := pastoralAnchor_1674
        anchor1675 := pastoralAnchor_1675
        anchor1676 := pastoralAnchor_1676
        anchor1674Id := rfl
        anchor1675Id := rfl
        anchor1676Id := rfl
        exemplarForms := [.pilgrimage, .procession, .wayOfTheCross, .rosary, .relicVeneration]
        extendsLiturgicalLife := true
        replacesSacramentalLiturgy := false
        harmonizesWithLiturgicalSeasons := true
        liturgySuperiorByNature := true
        subjectToEpiscopalDiscernment := true
        subjectToGeneralChurchNorms := true
        purifiedWhenNeeded := true
        sustainsChristianHumanism := true } }

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@non_trivial_witness
Proves `witnessSacramentalsDoctrine` is canonically valid, non-degenerate across distinct
efficacy modes, roles, grace states, blessing targets, and pastoral anchors, and separates
`isBaptized` from `hasSanctifyingGrace`.
-/
theorem witnessSacramentalsDoctrine_non_trivial :
    witnessSacramentalsDoctrine.isCanonical = true ∧
    witnessSacramentalsDoctrine.primarySacramental.efficacyMode ≠ .sacramentExOpereOperato ∧
    witnessSacramentalsDoctrine.primarySacramental.accompanyingSign.recallsBaptism = true ∧
    witnessSacramentalsDoctrine.layMinisterExample ≠ witnessSacramentalsDoctrine.ordainedMinisterExample ∧
    witnessSacramentalsDoctrine.layMinisterExample.isBaptized = true ∧
    witnessSacramentalsDoctrine.layMinisterExample.hasSanctifyingGrace = false ∧
    witnessSacramentalsDoctrine.consecratoryPerson ≠ witnessSacramentalsDoctrine.dedicatedObject ∧
    witnessSacramentalsDoctrine.majorExorcism.form ≠ .simpleBaptismal ∧
    witnessSacramentalsDoctrine.popularPiety.anchor1674.node.cccId ≠
      witnessSacramentalsDoctrine.popularPiety.anchor1675.node.cccId ∧
    witnessSacramentalsDoctrine.popularPiety.anchor1675.node.cccId ≠
      witnessSacramentalsDoctrine.popularPiety.anchor1676.node.cccId := by
  decide

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1672 span=0..638 register=R2_SACRAMENTAL
@provenance ccc_id=1673 span=0..1020 register=R2_SACRAMENTAL
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Complete list of verified provenance spans for all `13/13` paragraphs in `P2_14_Sacramentals`.
-/
def clusterSpans_P2_14 : List ProvenanceSpan :=
  [ { cccId := 1667, spanStart := 0, spanEnd := 365, register := .R2_SACRAMENTAL }
  , { cccId := 1668, spanStart := 0, spanEnd := 555, register := .R2_SACRAMENTAL }
  , { cccId := 1669, spanStart := 0, spanEnd := 325, register := .R2_SACRAMENTAL }
  , { cccId := 1670, spanStart := 0, spanEnd := 640, register := .R2_SACRAMENTAL }
  , { cccId := 1671, spanStart := 0, spanEnd := 349, register := .R2_SACRAMENTAL }
  , { cccId := 1672, spanStart := 0, spanEnd := 638, register := .R2_SACRAMENTAL }
  , { cccId := 1673, spanStart := 0, spanEnd := 1020, register := .R2_SACRAMENTAL }
  , { cccId := 1674, spanStart := 0, spanEnd := 434, register := .R4_PASTORAL }
  , { cccId := 1675, spanStart := 0, spanEnd := 337, register := .R4_PASTORAL }
  , { cccId := 1676, spanStart := 0, spanEnd := 1240, register := .R4_PASTORAL }
  , { cccId := 1677, spanStart := 0, spanEnd := 157, register := .R2_SACRAMENTAL }
  , { cccId := 1678, spanStart := 0, spanEnd := 234, register := .R2_SACRAMENTAL }
  , { cccId := 1679, spanStart := 0, spanEnd := 313, register := .R4_PASTORAL } ]

/--
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Proves every provenance span in `clusterSpans_P2_14` satisfies `ProvenanceSpan.fitsNode`
against its exact corresponding `ParagraphNode` inside `FormalCCC.Structure.Pillar2.p2Chunk12`.
-/
theorem clusterSpans_P2_14_fit_p2Chunk12 :
    clusterSpans_P2_14.length = 13 ∧
    (clusterSpans_P2_14[0]'(by decide)).fitsNode (p2Chunk12[1]'(by decide)) = true ∧
    (clusterSpans_P2_14[1]'(by decide)).fitsNode (p2Chunk12[2]'(by decide)) = true ∧
    (clusterSpans_P2_14[2]'(by decide)).fitsNode (p2Chunk12[3]'(by decide)) = true ∧
    (clusterSpans_P2_14[3]'(by decide)).fitsNode (p2Chunk12[4]'(by decide)) = true ∧
    (clusterSpans_P2_14[4]'(by decide)).fitsNode (p2Chunk12[5]'(by decide)) = true ∧
    (clusterSpans_P2_14[5]'(by decide)).fitsNode (p2Chunk12[6]'(by decide)) = true ∧
    (clusterSpans_P2_14[6]'(by decide)).fitsNode (p2Chunk12[7]'(by decide)) = true ∧
    (clusterSpans_P2_14[7]'(by decide)).fitsNode (p2Chunk12[8]'(by decide)) = true ∧
    (clusterSpans_P2_14[8]'(by decide)).fitsNode (p2Chunk12[9]'(by decide)) = true ∧
    (clusterSpans_P2_14[9]'(by decide)).fitsNode (p2Chunk12[10]'(by decide)) = true ∧
    (clusterSpans_P2_14[10]'(by decide)).fitsNode (p2Chunk12[11]'(by decide)) = true ∧
    (clusterSpans_P2_14[11]'(by decide)).fitsNode (p2Chunk12[12]'(by decide)) = true ∧
    (clusterSpans_P2_14[12]'(by decide)).fitsNode (p2Chunk12[13]'(by decide)) = true := by
  decide

/--
@provenance ccc_id=1674 span=0..434 register=R4_PASTORAL
@provenance ccc_id=1675 span=0..337 register=R4_PASTORAL
@provenance ccc_id=1676 span=0..1240 register=R4_PASTORAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
Confirms `ProvenanceSpan.fitsNode` for all four `PastoralAnchor` records against `p2Chunk12`.
-/
theorem pastoralAnchors_P2_14_fit_p2Chunk12 :
    pastoralAnchor_1674.span.fitsNode (p2Chunk12[8]'(by decide)) = true ∧
    pastoralAnchor_1675.span.fitsNode (p2Chunk12[9]'(by decide)) = true ∧
    pastoralAnchor_1676.span.fitsNode (p2Chunk12[10]'(by decide)) = true ∧
    pastoralAnchor_1679.span.fitsNode (p2Chunk12[13]'(by decide)) = true := by
  exact ⟨pastoralAnchor_1674.validSpan,
         pastoralAnchor_1675.validSpan,
         pastoralAnchor_1676.validSpan,
         pastoralAnchor_1679.validSpan⟩

end FormalCCC.BlindA.Pillar2.Sacramentals
