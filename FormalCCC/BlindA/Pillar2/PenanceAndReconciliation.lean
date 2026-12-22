import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_10_PenanceAndReconciliation` (`CCC 1420..1498`):
- Body paragraphs: `CCC 1420..1484` (65 paragraphs)
- *In Brief* block `B41`: `CCC 1485..1498` (14 paragraphs)
- Total: 79 paragraphs (`R1=5, R2=45, R3=27, R4=2`).

Architectural invariants:
1. Built strictly on `FormalCCC.Kernel` (`Core`, `Ontology`, `Sacramental`, `SacramentsExt`,
   `Deontic`, `Pastoral`) and `FormalCCC.Structure` (`Pillar2`, `InBriefMap`).
2. Uses `PenanceActConfig` (`SacramentsExt`) rather than bare `SacramentalConfig.isValid`
   to enforce mandatory ordinary canonical faculty (`CCC 1461..1463`), danger-of-death
   extraordinary authority (`CCC 1463`), and absolute inviolability of the sacramental
   seal (`CCC 1467`). An explicit separation theorem demonstrates that
   `SacramentalConfig.ministerCapable` alone does not enforce faculty.
3. Separates `isBaptized` (and indelible baptismal character) from `hasSanctifyingGrace`
   across post-baptismal mortal sin and sacramental reconciliation (`CCC 1420, 1446, 1468`).
4. Encodes `R3_DEONTIC` acts (seal violation, deliberate withholding of mortal sin,
   Communion in conscious mortal sin, refusing possible restitution) using
   `Kernel.Deontic.MoralAct`, proving objective disorder and culpability separation.
5. Anchors both `R4_PASTORAL` paragraphs (`CCC 1437`, `CCC 1439`) non-vacuously via
   `Kernel.Pastoral.PastoralAnchor` (and `LiturgicalPrayerAnchor` for `1439`).
6. Formalizes `R1_ONTOLOGY` doctrines on sin's twofold consequence, communion of saints,
   and non-material infinite treasury of merits (`CCC 1472, 1474..1477`).
7. Proves 14 *In Brief* (`B41: 1485..1498`) entailment theorems with explicit bridge premises
   whenever a summary compresses narrative or framing context.
-/

namespace FormalCCC.BlindA.Pillar2.PenanceAndReconciliation

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Core Domain Enumerations -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
Cluster descriptor for `P2_10_PenanceAndReconciliation` (`CCC 1420..1498`).
-/
def clusterRef_P2_10 : ClusterRef :=
  { clusterId := "P2_10_PenanceAndReconciliation"
    pillar := 2
    startId := 1420
    endId := 1498
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
Structural validity check keeping the cluster inside Pillar 2 bounds.
-/
theorem clusterRef_P2_10_valid : clusterRef_P2_10.isValid = true := rfl

/--
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
The two sacraments classified under healing in the seven-sacrament economy.
-/
inductive HealingSacramentKind where
  | penance
  | anointingOfSick
  deriving DecidableEq, Repr, BEq

/-- Projection of healing sacraments onto `Kernel.SacramentKind`. -/
def HealingSacramentKind.toSacramentKind : HealingSacramentKind → SacramentKind
  | .penance => .penance
  | .anointingOfSick => .anointingOfSick

/--
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1424 span=0..662 register=R2_SACRAMENTAL
Five traditional titles illuminating complementary dimensions of this sacrament.
-/
inductive PenanceTitle where
  | conversion
  | penance
  | confession
  | forgiveness
  | reconciliation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL
@provenance ccc_id=1428 span=0..475 register=R3_DEONTIC
@provenance ccc_id=1429 span=0..489 register=R3_DEONTIC
Distinction between initial baptismal turning and ongoing post-baptismal renewal.
-/
inductive ConversionOrder where
  | firstBaptismal
  | secondPostBaptismal
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1434 span=0..579 register=R3_DEONTIC
@provenance ccc_id=1435 span=0..436 register=R3_DEONTIC
@provenance ccc_id=1436 span=0..361 register=R2_SACRAMENTAL
@provenance ccc_id=1438 span=0..418 register=R2_SACRAMENTAL
Concrete ascetic, devotional, and charitable expressions of interior repentance.
-/
inductive PenanceExpressionMode where
  | fasting
  | prayer
  | almsgiving
  | eucharisticRemedy
  | neighborReconciliation
  | fraternalCorrection
  | conscienceExamination
  | dailyCrossBearing
  | liturgicalPenitentialSeason
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL
Major historical disciplinary forms through which ecclesial reconciliation operated.
-/
inductive HistoricalPenanceDiscipline where
  | ancientPublicOrder
  | irishRepeatablePrivate
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL
@provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL
Recognized liturgical absolution formulas across Western and Eastern traditions.
-/
inductive AbsolutionFormulaKind where
  | latinIndicative
  | byzantinePrecative
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1473 span=0..514 register=R3_DEONTIC
Two distinct consequences flowing from sin's own disorder.
-/
inductive PunishmentKind where
  | eternalPunishment
  | temporalPunishment
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL
Scope of remission conferred by an ecclesially granted indulgence.
-/
inductive IndulgenceScope where
  | partialRemission
  | plenaryRemission
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
Three states of membership unified inside the single communion of saints.
-/
inductive ChurchState where
  | pilgrimEarth
  | purgatoryPurifying
  | heavenlyHomeland
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Three recognized liturgical settings for celebrating the sacrament.
-/
inductive CelebrationForm where
  | individualPrivate
  | communalWithIndividualAbsolution
  | communalGeneralAbsolution
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Narrative stages outlining the return depicted in the merciful-father parable.
-/
inductive ProdigalSonStage where
  | abandonedHome
  | squanderedMisery
  | awokeToTruth
  | resolvedReturn
  | journeyedBack
  | receivedByFather
  | restoredToBanquet
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1426 span=0..686 register=R2_SACRAMENTAL
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1473 span=0..514 register=R3_DEONTIC
Moral and sacramental state of a Christian subject.
`isBaptized` and `hasBaptismalCharacter` are strictly decoupled from `hasSanctifyingGrace`
so post-baptismal mortal sin blocks grace without erasing baptismal status.
-/
structure PenanceSubjectState where
  isBaptized : Bool
  hasBaptismalCharacter : Bool
  hasSanctifyingGrace : Bool
  concupiscenceRemains : Bool
  hasConsciousMortalSin : Bool
  hasVenialSin : Bool
  inEcclesialCommunion : Bool
  hasEternalPunishmentDue : Bool
  hasTemporalPunishmentDue : Bool
  isExcommunicated : Bool
  hasAgeOfDiscretion : Bool
  inDangerOfDeath : Bool
  deriving DecidableEq, Repr, BEq

/-- Baptized person who fell into mortal sin retains baptism while losing grace. -/
theorem baptized_and_grace_independent :
    ∃ s : PenanceSubjectState,
      s.isBaptized = true ∧ s.hasBaptismalCharacter = true ∧
      s.hasSanctifyingGrace = false ∧ s.hasConsciousMortalSin = true := by
  refine ⟨{
    isBaptized := true
    hasBaptismalCharacter := true
    hasSanctifyingGrace := false
    concupiscenceRemains := true
    hasConsciousMortalSin := true
    hasVenialSin := false
    inEcclesialCommunion := false
    hasEternalPunishmentDue := true
    hasTemporalPunishmentDue := true
    isExcommunicated := false
    hasAgeOfDiscretion := true
    inDangerOfDeath := false
  }, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Sacraments of Healing & Five Titles (`CCC 1420..1426`) -/

/--
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1422 span=0..284 register=R2_SACRAMENTAL
Post-initiation healing economy instituted by Christ for frail baptized members.
-/
structure HealingSacramentEconomy where
  initiationConfersNewLife : Bool
  humanFrailtyPersists : Bool
  christHealsSoulAndBody : Bool
  churchContinuesHealingBySpirit : Bool
  twoHealingSacraments : List HealingSacramentKind
  obtainsDivinePardon : Bool
  reconcilesWithChurch : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical criteria for the healing-sacrament economy. -/
def HealingSacramentEconomy.isCanonical (h : HealingSacramentEconomy) : Bool :=
  h.initiationConfersNewLife &&
  h.humanFrailtyPersists &&
  h.christHealsSoulAndBody &&
  h.churchContinuesHealingBySpirit &&
  h.twoHealingSacraments.contains .penance &&
  h.twoHealingSacraments.contains .anointingOfSick &&
  h.twoHealingSacraments.length == 2 &&
  h.obtainsDivinePardon &&
  h.reconcilesWithChurch

/-- Both healing sacraments map cleanly into `SacramentCategory.healing`. -/
theorem healing_sacraments_match_kernel_category (h : HealingSacramentKind) :
    h.toSacramentKind.category = .healing := by
  cases h <;> rfl

/--
@provenance ccc_id=1423 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1424 span=0..662 register=R2_SACRAMENTAL
Primary theological aspect emphasized by each traditional title.
-/
def PenanceTitle.accent : PenanceTitle → String
  | .conversion => "sacramentalCallToReturn"
  | .penance => "personalAndEcclesialRepentance"
  | .confession => "disclosureOfSinsAndPraiseOfMercy"
  | .forgiveness => "pardonAndPeaceByAbsolution"
  | .reconciliation => "restoredLoveWithGodAndNeighbor"

/-- All five titles represent distinct theological emphases. -/
theorem five_titles_distinct_accents :
    PenanceTitle.conversion.accent ≠ PenanceTitle.penance.accent ∧
    PenanceTitle.penance.accent ≠ PenanceTitle.confession.accent ∧
    PenanceTitle.confession.accent ≠ PenanceTitle.forgiveness.accent ∧
    PenanceTitle.forgiveness.accent ≠ PenanceTitle.reconciliation.accent := by
  decide

/--
@provenance ccc_id=1425 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1426 span=0..686 register=R2_SACRAMENTAL
Post-baptismal spiritual struggle where initiation does not abolish concupiscence.
-/
structure PostInitiationCondition where
  washedAndSanctifiedByInitiation : Bool
  sinExcludedByVocation : Bool
  subjectStillProneToSin : Bool
  concupiscenceRemains : Bool
  ongoingStruggleWithGrace : Bool
  reciprocalForgivenessLinked : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the post-baptismal condition respects both holiness and remaining frailty. -/
def PostInitiationCondition.isCanonical (p : PostInitiationCondition) : Bool :=
  p.washedAndSanctifiedByInitiation &&
  p.sinExcludedByVocation &&
  p.subjectStillProneToSin &&
  p.concupiscenceRemains &&
  p.ongoingStruggleWithGrace &&
  p.reciprocalForgivenessLinked

/-- Canonical healing economy entails simultaneous pardon from God and ecclesial peace. -/
theorem healing_grants_divine_and_ecclesial_reconciliation (h : HealingSacramentEconomy)
    (hcan : h.isCanonical = true) :
    h.obtainsDivinePardon = true ∧ h.reconcilesWithChurch = true := by
  simp only [HealingSacramentEconomy.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.2, hcan.2⟩

/-- Remaining concupiscence coexists with authentic baptismal sanctification. -/
theorem concupiscence_persists_after_initiation (p : PostInitiationCondition)
    (hcan : p.isCanonical = true) :
    p.washedAndSanctifiedByInitiation = true ∧ p.concupiscenceRemains = true := by
  simp only [PostInitiationCondition.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1, hcan.1.1.2⟩

/-! ## Section 2: Conversion, Interior Penance & Pastoral Anchors (`CCC 1427..1439`) -/

/--
@provenance ccc_id=1427 span=0..526 register=R2_SACRAMENTAL
@provenance ccc_id=1428 span=0..475 register=R3_DEONTIC
@provenance ccc_id=1429 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1430 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1431 span=0..532 register=R3_DEONTIC
@provenance ccc_id=1432 span=0..691 register=R3_DEONTIC
@provenance ccc_id=1433 span=0..276 register=R3_DEONTIC
Model of conversion and interior penance driven by preceding divine grace.
-/
structure ConversionProcess where
  order : ConversionOrder
  hasInteriorConversion : Bool
  hasOutwardPenitentialWorks : Bool
  precedingDivineGrace : Bool
  spiritConvictsAndConsoles : Bool
  sorrowForPastSin : Bool
  firmResolutionNotToSin : Bool
  hopeInDivineMercy : Bool
  communitarianDimension : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff conversion is authentically grounded in grace and interior change. -/
def ConversionProcess.isAuthentic (c : ConversionProcess) : Bool :=
  c.hasInteriorConversion &&
  c.precedingDivineGrace &&
  c.spiritConvictsAndConsoles &&
  c.sorrowForPastSin &&
  c.firmResolutionNotToSin &&
  c.hopeInDivineMercy

/-- Outward mortification without interior turning fails authenticity (`CCC 1430`). -/
theorem outward_works_without_interior_conversion_sterile (c : ConversionProcess)
    (hnoInt : c.hasInteriorConversion = false) :
    c.isAuthentic = false := by
  simp [ConversionProcess.isAuthentic, hnoInt]

/-- Conversion is never purely self-generated; preceding grace is necessary (`CCC 1428, 1432`). -/
theorem conversion_requires_preceding_grace (c : ConversionProcess)
    (hauth : c.isAuthentic = true) :
    c.precedingDivineGrace = true ∧ c.spiritConvictsAndConsoles = true := by
  simp only [ConversionProcess.isAuthentic, Bool.and_eq_true] at hauth
  exact ⟨hauth.1.1.1.1.2, hauth.1.1.1.2⟩

/-- Authentic conversion spans past sorrow, future amendment, and merciful hope (`CCC 1431`). -/
theorem conversion_spans_past_future_and_hope (c : ConversionProcess)
    (hauth : c.isAuthentic = true) :
    c.sorrowForPastSin = true ∧
    c.firmResolutionNotToSin = true ∧
    c.hopeInDivineMercy = true := by
  simp only [ConversionProcess.isAuthentic, Bool.and_eq_true] at hauth
  exact ⟨hauth.1.1.2, hauth.1.2, hauth.2⟩

/-- First and second conversion are distinct stages in Christian life (`CCC 1427..1429`). -/
theorem first_and_second_conversion_distinct :
    ConversionOrder.firstBaptismal ≠ ConversionOrder.secondPostBaptismal := by
  intro h; cases h

/--
@provenance ccc_id=1434 span=0..579 register=R3_DEONTIC
@provenance ccc_id=1435 span=0..436 register=R3_DEONTIC
Classical threefold ordering of interior penance relative to self, God, and neighbor.
-/
structure InteriorPenanceForms where
  includesFastingForSelf : Bool
  includesPrayerForGod : Bool
  includesAlmsgivingForOthers : Bool
  dailyExpressions : List PenanceExpressionMode
  deriving DecidableEq, Repr, BEq

/-- True iff the classic triad of fasting, prayer, and almsgiving is represented. -/
def InteriorPenanceForms.hasClassicTriad (f : InteriorPenanceForms) : Bool :=
  f.includesFastingForSelf &&
  f.includesPrayerForGod &&
  f.includesAlmsgivingForOthers

/--
@provenance ccc_id=1436 span=0..361 register=R2_SACRAMENTAL
@provenance ccc_id=1438 span=0..418 register=R2_SACRAMENTAL
Liturgical and Eucharistic nourishment of daily penitential life.
-/
structure PenitentialLiturgicalSupport where
  nourishedByEucharist : Bool
  remediesDailyFaults : Bool
  preservesFromMortalSin : Bool
  observedInLentAndFridays : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical criteria for liturgical and Eucharistic support of penance. -/
def PenitentialLiturgicalSupport.isCanonical (s : PenitentialLiturgicalSupport) : Bool :=
  s.nourishedByEucharist &&
  s.remediesDailyFaults &&
  s.preservesFromMortalSin &&
  s.observedInLentAndFridays

/-- The Eucharist serves as a daily remedy against venial faults and preservative from mortal sin. -/
theorem eucharist_nourishes_penance (s : PenitentialLiturgicalSupport)
    (hcan : s.isCanonical = true) :
    s.nourishedByEucharist = true ∧
    s.remediesDailyFaults = true ∧
    s.preservesFromMortalSin = true := by
  simp only [PenitentialLiturgicalSupport.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1, hcan.1.1.2, hcan.1.2⟩

/--
@provenance ccc_id=1437 span=0..226 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1437` in `p2Chunk07`.
-/
def node_1437 : ParagraphNode :=
  p2Chunk07.get ⟨21, by decide⟩

/-- Non-vacuous `Kernel.Pastoral.PastoralAnchor` for devotional renewal text `CCC 1437`. -/
def pastoralAnchor_1437 : PastoralAnchor :=
  { node := node_1437
    span :=
      { cccId := 1437
        spanStart := 0
        spanEnd := 226
        register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1437 span=0..226 register=R4_PASTORAL
Bounds and ID coherence proof for `pastoralAnchor_1437`.
-/
theorem pastoralAnchor_1437_coherent :
    pastoralAnchor_1437.span.cccId = 1437 ∧
    pastoralAnchor_1437.span.spanStart ≤ pastoralAnchor_1437.span.spanEnd ∧
    pastoralAnchor_1437.span.spanEnd ≤ pastoralAnchor_1437.node.charLength := by
  have hb := PastoralAnchor.span_bounded pastoralAnchor_1437
  have hm := PastoralAnchor.matches_node_id pastoralAnchor_1437
  exact ⟨hm.trans (by decide), hb.1, hb.2⟩

/--
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1439` in `p2Chunk07`.
-/
def node_1439 : ParagraphNode :=
  p2Chunk07.get ⟨23, by decide⟩

/-- Non-vacuous `Kernel.Pastoral.PastoralAnchor` for the merciful-father parable `CCC 1439`. -/
def pastoralAnchor_1439 : PastoralAnchor :=
  { node := node_1439
    span :=
      { cccId := 1439
        spanStart := 0
        spanEnd := 997
        register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Scripture-backed `Kernel.Pastoral.LiturgicalPrayerAnchor` for `CCC 1439`
(verified against its scriptural footnote entry in `p2Chunk07`).
-/
def liturgicalAnchor_1439 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1439
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1439 span=0..997 register=R4_PASTORAL
Bounds, scriptural source, and non-trivial stage separation for `CCC 1439`.
-/
theorem pastoralAnchor_1439_coherent :
    liturgicalAnchor_1439.anchor.span.cccId = 1439 ∧
    liturgicalAnchor_1439.disposesToOpenReception = true ∧
    ProdigalSonStage.abandonedHome ≠ ProdigalSonStage.restoredToBanquet := by
  refine ⟨?_, rfl, ?_⟩
  · exact (PastoralAnchor.matches_node_id pastoralAnchor_1439).trans (by decide)
  · intro h; cases h

/-! ## Section 3: Ecclesial Structure, Institution & Absolution Formula (`CCC 1440..1449`) -/

/--
@provenance ccc_id=1440 span=0..326 register=R2_SACRAMENTAL
Twofold rupture produced by sin: offense to God and injury to ecclesial communion.
-/
structure SinDoubleRupture where
  offendsGod : Bool
  damagesChurchCommunion : Bool
  requiresDivineForgiveness : Bool
  requiresEcclesialReconciliation : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff both vertical and ecclesial dimensions of sin and reconciliation are tracked. -/
def SinDoubleRupture.isComplete (r : SinDoubleRupture) : Bool :=
  r.offendsGod && r.damagesChurchCommunion &&
  r.requiresDivineForgiveness && r.requiresEcclesialReconciliation

/--
@provenance ccc_id=1441 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1442 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1443 span=0..428 register=R2_SACRAMENTAL
@provenance ccc_id=1444 span=0..540 register=R2_SACRAMENTAL
@provenance ccc_id=1445 span=0..269 register=R2_SACRAMENTAL
Delegated apostolic ministry of binding, loosing, and forgiving in Christ's name.
-/
structure ApostolicAbsolutionAuthority where
  onlyGodForgivesProperly : Bool
  christDelegatesToApostles : Bool
  powerOfBindingAndLoosing : Bool
  churchSignAndInstrument : Bool
  reintegratesIntoCommunity : Bool
  ecclesialInseparableFromDivine : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for apostolic forgiveness authority. -/
def ApostolicAbsolutionAuthority.isCanonical (a : ApostolicAbsolutionAuthority) : Bool :=
  a.onlyGodForgivesProperly &&
  a.christDelegatesToApostles &&
  a.powerOfBindingAndLoosing &&
  a.churchSignAndInstrument &&
  a.reintegratesIntoCommunity &&
  a.ecclesialInseparableFromDivine

/-- Reconciliation with the Church and with God are inseparably linked (`CCC 1445`). -/
theorem ecclesial_and_divine_reconciliation_inseparable (a : ApostolicAbsolutionAuthority)
    (hcan : a.isCanonical = true) :
    a.onlyGodForgivesProperly = true ∧
    a.powerOfBindingAndLoosing = true ∧
    a.ecclesialInseparableFromDivine = true := by
  simp only [ApostolicAbsolutionAuthority.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1, hcan.1.1.1.2, hcan.2⟩

/--
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
Christ's institution of Penance as a second plank after post-baptismal loss of grace.
-/
structure SecondPlankInstitution where
  institutedForSinfulMembers : Bool
  addressesPostBaptismalGraveSin : Bool
  offersRecoveryOfJustification : Bool
  distinctFromBaptism : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical specification for the second-plank institution. -/
def SecondPlankInstitution.isCanonical (s : SecondPlankInstitution) : Bool :=
  s.institutedForSinfulMembers &&
  s.addressesPostBaptismalGraveSin &&
  s.offersRecoveryOfJustification &&
  s.distinctFromBaptism

/--
@provenance ccc_id=1447 span=0..1290 register=R2_SACRAMENTAL
@provenance ccc_id=1448 span=0..675 register=R2_SACRAMENTAL
Invariant two-part sacramental structure preserved beneath historical disciplinary shifts.
-/
structure SacramentFundamentalStructure where
  discipline : HistoricalPenanceDiscipline
  penitentActsIncluded : Bool
  churchMediatingActionIncluded : Bool
  restoresEcclesialCommunion : Bool
  deriving DecidableEq, Repr, BEq

/-- Invariant check across both public ancient and private repeatable disciplines. -/
def SacramentFundamentalStructure.preservesEssence (s : SacramentFundamentalStructure) : Bool :=
  s.penitentActsIncluded && s.churchMediatingActionIncluded && s.restoresEcclesialCommunion

/-- Switching historical discipline leaves the invariant essential structure unchanged. -/
theorem historical_change_preserves_essence (s : SacramentFundamentalStructure)
    (d : HistoricalPenanceDiscipline) :
    ({ s with discipline := d }).preservesEssence = s.preservesEssence := by
  cases s; rfl

/--
@provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL
Essential theological elements expressed in the Latin indicative absolution formula.
-/
structure AbsolutionFormulaStructure where
  formulaKind : AbsolutionFormulaKind
  namesFatherAsMercySource : Bool
  citesPaschalReconciliation : Bool
  invokesHolySpirit : Bool
  mentionsChurchMinistry : Bool
  speaksAbsolutionInTrinity : Bool
  deriving DecidableEq, Repr, BEq

/-- Complete formula verification matching `CCC 1449`. -/
def AbsolutionFormulaStructure.isComplete (f : AbsolutionFormulaStructure) : Bool :=
  f.namesFatherAsMercySource &&
  f.citesPaschalReconciliation &&
  f.invokesHolySpirit &&
  f.mentionsChurchMinistry &&
  f.speaksAbsolutionInTrinity

/-- Complete absolution formula expresses Trinitarian invocation and ecclesial mediation. -/
theorem absolution_formula_trinitarian_and_ecclesial (f : AbsolutionFormulaStructure)
    (h : f.isComplete = true) :
    f.namesFatherAsMercySource = true ∧
    f.citesPaschalReconciliation = true ∧
    f.invokesHolySpirit = true ∧
    f.mentionsChurchMinistry = true ∧
    f.speaksAbsolutionInTrinity = true := by
  simp only [AbsolutionFormulaStructure.isComplete, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Section 4: The Penitent's Acts & Deontic Moral Acts (`CCC 1450..1460`) -/

/--
@provenance ccc_id=1450 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1451 span=0..179 register=R3_DEONTIC
@provenance ccc_id=1452 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1453 span=0..570 register=R3_DEONTIC
Evaluation of the penitent's contrition (`Kernel.ContritionKind`) with respect to
remission of venial and mortal sin with or without immediate sacramental absolution.
-/
structure ContritionEvaluation where
  kind : ContritionKind
  inspiredByFaithAndGrace : Bool
  firmVowToConfessSoon : Bool
  sacramentalAbsolutionReceived : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff venial sins are remitted by the contrition state. -/
def ContritionEvaluation.remitsVenialSin (c : ContritionEvaluation) : Bool :=
  match c.kind with
  | .perfectContrition => c.inspiredByFaithAndGrace
  | .imperfectAttrition => c.inspiredByFaithAndGrace && c.sacramentalAbsolutionReceived
  | .noContrition => false

/-- True iff mortal sins are remitted (`CCC 1452..1453`). -/
def ContritionEvaluation.remitsMortalSin (c : ContritionEvaluation) : Bool :=
  match c.kind with
  | .perfectContrition =>
    c.inspiredByFaithAndGrace && (c.firmVowToConfessSoon || c.sacramentalAbsolutionReceived)
  | .imperfectAttrition => c.inspiredByFaithAndGrace && c.sacramentalAbsolutionReceived
  | .noContrition => false

/-- Perfect contrition without sacramental absolution still requires vow to confess for mortal sin. -/
theorem perfect_contrition_mortal_requires_vow (c : ContritionEvaluation)
    (hk : c.kind = .perfectContrition)
    (hnoAbs : c.sacramentalAbsolutionReceived = false)
    (hnoVow : c.firmVowToConfessSoon = false) :
    c.remitsMortalSin = false := by
  simp [ContritionEvaluation.remitsMortalSin, hk, hnoAbs, hnoVow]

/-- Imperfect attrition by itself never remits grave sin (`CCC 1453`). -/
theorem attrition_alone_cannot_remit_mortal_sin (c : ContritionEvaluation)
    (hk : c.kind = .imperfectAttrition)
    (hnoAbs : c.sacramentalAbsolutionReceived = false) :
    c.remitsMortalSin = false := by
  simp [ContritionEvaluation.remitsMortalSin, hk, hnoAbs]

/-- Imperfect attrition prompted by grace suffices for mortal sin remission when absolved. -/
theorem attrition_with_absolution_remits_mortal_sin (c : ContritionEvaluation)
    (hk : c.kind = .imperfectAttrition)
    (hgr : c.inspiredByFaithAndGrace = true)
    (habs : c.sacramentalAbsolutionReceived = true) :
    c.remitsMortalSin = true := by
  simp [ContritionEvaluation.remitsMortalSin, hk, hgr, habs]

/-- No contrition never remits either venial or mortal sin. -/
theorem no_contrition_remits_nothing (c : ContritionEvaluation)
    (hk : c.kind = .noContrition) :
    c.remitsVenialSin = false ∧ c.remitsMortalSin = false := by
  simp [ContritionEvaluation.remitsVenialSin, ContritionEvaluation.remitsMortalSin, hk]

/--
@provenance ccc_id=1454 span=0..321 register=R3_DEONTIC
@provenance ccc_id=1455 span=0..355 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
Integral confession specification requiring disclosure of remembered mortal sins.
-/
structure ConfessionIntegritySpec where
  diligentExaminationMade : Bool
  guidedByWordAndDecalogue : Bool
  allRememberedMortalSinsDeclared : Bool
  knowinglyWithheldMortalSin : Bool
  acts : PenitentActs
  deriving DecidableEq, Repr, BEq

/-- True iff the penitent fulfills integral disclosure without willful concealment. -/
def ConfessionIntegritySpec.isIntegral (s : ConfessionIntegritySpec) : Bool :=
  s.diligentExaminationMade &&
  s.allRememberedMortalSinsDeclared &&
  !s.knowinglyWithheldMortalSin &&
  s.acts.integralConfession

/-- Willful omission of a remembered mortal sin blocks integral confession (`CCC 1456`). -/
theorem knowing_omission_destroys_integrity (s : ConfessionIntegritySpec)
    (hwith : s.knowinglyWithheldMortalSin = true) :
    s.isIntegral = false := by
  simp [ConfessionIntegritySpec.isIntegral, hwith]

/--
@provenance ccc_id=1457 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1458 span=0..1051 register=R3_DEONTIC
Annual grave-sin confession precept, Communion prerequisite, and venial sin practice.
-/
structure ConfessionPrecepts where
  subject : PenanceSubjectState
  confessedGraveSinsThisYear : Bool
  hasGraveReasonForCommunion : Bool
  noPossibilityToConfess : Bool
  venialConfessionStrictlyRequired : Bool
  venialConfessionStronglyRecommended : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the subject complies with the annual confession obligation (`CCC 1457`). -/
def ConfessionPrecepts.satisfiesAnnualPrecept (p : ConfessionPrecepts) : Bool :=
  if p.subject.hasAgeOfDiscretion && p.subject.hasConsciousMortalSin then
    p.confessedGraveSinsThisYear
  else true

/-- True iff the subject may licitly approach Holy Communion under `CCC 1457`. -/
def ConfessionPrecepts.mayApproachCommunion (p : ConfessionPrecepts) : Bool :=
  if p.subject.hasConsciousMortalSin then
    p.hasGraveReasonForCommunion && p.noPossibilityToConfess
  else true

/-- Conscious mortal sin bars Communion unless both grave reason and impossibility hold. -/
theorem mortal_sin_bars_communion_ordinarily (p : ConfessionPrecepts)
    (hms : p.subject.hasConsciousMortalSin = true)
    (hnoGrave : p.hasGraveReasonForCommunion = false) :
    p.mayApproachCommunion = false := by
  simp [ConfessionPrecepts.mayApproachCommunion, hms, hnoGrave]

/--
@provenance ccc_id=1459 span=0..640 register=R3_DEONTIC
@provenance ccc_id=1460 span=0..1096 register=R3_DEONTIC
Restitution of harm to neighbor and imposed sacramental satisfaction rooted in Christ.
-/
structure SatisfactionOrder where
  justiceRepairToNeighborPossible : Bool
  justiceRepairIntended : Bool
  penanceFitsPersonalCondition : Bool
  penanceProportionalToSinGravity : Bool
  efficacyRootedInChrist : Bool
  seeksSpiritualHealth : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical criteria for imposed satisfaction/penance (`CCC 1459..1460`). -/
def SatisfactionOrder.isCanonical (s : SatisfactionOrder) : Bool :=
  (!s.justiceRepairToNeighborPossible || s.justiceRepairIntended) &&
  s.penanceFitsPersonalCondition &&
  s.penanceProportionalToSinGravity &&
  s.efficacyRootedInChrist &&
  s.seeksSpiritualHealth

/-- If repairing harm to a neighbor is possible, justice requires intending repair. -/
theorem possible_restitution_required (s : SatisfactionOrder)
    (hpos : s.justiceRepairToNeighborPossible = true)
    (hnoInt : s.justiceRepairIntended = false) :
    s.isCanonical = false := by
  simp [SatisfactionOrder.isCanonical, hpos, hnoInt]

/-- Common good-conscience helper for `R3_DEONTIC` `Kernel.MoralAct` models. -/
private def formedConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

/--
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
Deontic `MoralAct` for deliberately withholding a remembered mortal sin in confession.
-/
def deliberateWithholdingMortalSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := formedConscience
    object :=
      { objectLabel := "withholdRememberedMortalSin"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "avoidEmbarrassment"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Deliberately withholding a remembered mortal sin is objectively morally evil. -/
theorem deliberate_withholding_is_morally_evil :
    deliberateWithholdingMortalSinAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good deliberateWithholdingMortalSinAct rfl rfl

/--
@provenance ccc_id=1457 span=0..567 register=R3_DEONTIC
Deontic `MoralAct` for receiving Communion knowingly in mortal sin without grave impossibility.
-/
def communionInMortalSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := formedConscience
    object :=
      { objectLabel := "receiveCommunionInMortalSin"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "appearDevout"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Receiving Communion in conscious mortal sin without excuse is objectively evil. -/
theorem communion_in_mortal_sin_is_morally_evil :
    communionInMortalSinAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good communionInMortalSinAct rfl rfl

/--
@provenance ccc_id=1459 span=0..640 register=R3_DEONTIC
Deontic `MoralAct` for willfully refusing achievable restitution to an injured neighbor.
-/
def refusePossibleRestitutionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := formedConscience
    object :=
      { objectLabel := "refuseAchievableRestitution"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "keepUnjustGain"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Refusing achievable restitution is objectively morally evil. -/
theorem refuse_restitution_is_morally_evil :
    refusePossibleRestitutionAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good refusePossibleRestitutionAct rfl rfl

/--
@provenance ccc_id=1455 span=0..355 register=R3_DEONTIC
Deontic `MoralAct` for a sincere, humble, integral confession of sins.
-/
def sincereIntegralConfessionAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := formedConscience
    object :=
      { objectLabel := "integralConfessionOfSins"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "reconciliationWithGodAndChurch"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true } }
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "sacramentalTribunal"
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

/-- Sincere integral confession is objectively morally good (*bonum ex integra causa*). -/
theorem sincere_confession_is_morally_good :
    sincereIntegralConfessionAct.evaluateObjective = .morallyGood := by
  decide

/-! ## Section 5: Minister, Canonical Faculty, Danger of Death & Seal (`CCC 1461..1467`) -/

/--
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1462 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
Wrapper extending `Kernel.PenanceActConfig` with reservation/excommunication authority
so reserved sins are lifted ordinarily only by Pope, local bishop, or delegated priest,
and extraordinarily by any priest in danger of death.
-/
structure AbsolutionCase where
  config : PenanceActConfig
  involvesReservedExcommunication : Bool
  grantedByPopeOrLocalBishopOrDelegate : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff absolution authority covers both ordinary faculty and any excommunication. -/
def AbsolutionCase.canAbsolveExcommunication (c : AbsolutionCase) : Bool :=
  if c.involvesReservedExcommunication then
    c.config.inDangerOfDeath || c.grantedByPopeOrLocalBishopOrDelegate
  else true

/-- Full validity check combining `Kernel.PenanceActConfig.isValidAbsolution` and reservations. -/
def AbsolutionCase.isValidCase (c : AbsolutionCase) : Bool :=
  c.config.isValidAbsolution && c.canAbsolveExcommunication

/-- Outside danger of death, ordinary canonical faculty is mandatory (`CCC 1461..1462`). -/
theorem ordinary_absolution_requires_faculty (p : PenanceActConfig)
    (hnoDanger : p.inDangerOfDeath = false)
    (hnoFaculty : p.hasCanonicalFaculty = false) :
    p.isValidAbsolution = false :=
  penance_ordinary_requires_canonical_faculty p hnoDanger hnoFaculty

/-- In danger of death, any priest may absolve every sin and excommunication (`CCC 1463`). -/
theorem danger_of_death_absolves_all (c : AbsolutionCase)
    (hdanger : c.config.inDangerOfDeath = true) :
    c.config.hasAbsolutionAuthority = true ∧ c.canAbsolveExcommunication = true := by
  refine ⟨penance_danger_of_death_exception c.config hdanger, ?_⟩
  simp [AbsolutionCase.canAbsolveExcommunication, hdanger]

/-- Outside danger of death, reserved excommunication requires papal/episcopal delegation. -/
theorem reserved_excommunication_blocked_without_delegation (c : AbsolutionCase)
    (hres : c.involvesReservedExcommunication = true)
    (hnoDanger : c.config.inDangerOfDeath = false)
    (hnoDel : c.grantedByPopeOrLocalBishopOrDelegate = false) :
    c.isValidCase = false := by
  simp [AbsolutionCase.isValidCase, AbsolutionCase.canAbsolveExcommunication,
    hres, hnoDanger, hnoDel]

/--
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
Key Kernel nuance theorem: `SacramentalConfig.ministerCapable` only verifies ordination
(`bishop` or `priest`) for `.penance`, whereas `PenanceActConfig.isValidAbsolution`
strictly enforces canonical faculty outside danger of death.
-/
theorem base_valid_does_not_suffice_without_canonical_faculty :
    ∃ p : PenanceActConfig,
      p.baseConfig.isValid = true ∧
      p.baseConfig.minister.role = .priest ∧
      p.inDangerOfDeath = false ∧
      p.hasCanonicalFaculty = false ∧
      p.isValidAbsolution = false := by
  let p : PenanceActConfig :=
    { baseConfig :=
        { sacrament := .penance
          matter := { kind := .penance, isProperMatter := true, physicalSign := "penitentActs" }
          form := { kind := .penance, isProperForm := true, trinitarianInvocation := true }
          minister :=
            { role := .priest
              isInStateOfGrace := true
              hasCanonicalJurisdictionOrNecessity := false }
          intention :=
            { voluntary :=
                { isDeliberate := true
                  primaryEnd :=
                    { targetLabel := "absolve"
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
          context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
      penitentActs :=
        { contrition := .imperfectAttrition
          integralConfession := true
          firmPurposeOfAmendment := true
          willingnessForSatisfaction := true }
      wordsOfAbsolutionSpoken := true
      hasCanonicalFaculty := false
      inDangerOfDeath := false
      sacramentalSeal := true
      sealDisclosurePermitted := false }
  exact ⟨p, by decide, rfl, rfl, rfl,
    penance_ordinary_requires_canonical_faculty p rfl rfl⟩

/--
@provenance ccc_id=1464 span=0..178 register=R2_SACRAMENTAL
@provenance ccc_id=1465 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=1466 span=0..525 register=R2_SACRAMENTAL
Pastoral and ministerial dispositions expected of every confessor.
-/
structure ConfessorDuties where
  makesSelfAvailable : Bool
  actsAsGoodShepherdAndSamaritan : Bool
  actsAsMercifulFatherAndJustJudge : Bool
  servantNotMasterOfForgiveness : Bool
  faithfulToMagisterium : Bool
  praysAndDoesPenanceForPenitent : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all pastoral obligations of the confessor are fulfilled. -/
def ConfessorDuties.isFulfilled (d : ConfessorDuties) : Bool :=
  d.makesSelfAvailable &&
  d.actsAsGoodShepherdAndSamaritan &&
  d.actsAsMercifulFatherAndJustJudge &&
  d.servantNotMasterOfForgiveness &&
  d.faithfulToMagisterium &&
  d.praysAndDoesPenanceForPenitent

/--
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Inviolability of the sacramental seal lifted from `Kernel.seal_inviolable`:
every valid celebration enforces absolute secrecy with zero disclosure exceptions.
-/
theorem sacramental_seal_never_breached {p : PenanceActConfig}
    (hval : p.isValidAbsolution = true) :
    p.sacramentalSeal = true ∧ p.sealDisclosurePermitted = false :=
  seal_inviolable hval

/-- Any permitted breach of the sacramental seal invalidates the absolution configuration. -/
theorem seal_disclosure_blocks_valid_absolution (p : PenanceActConfig)
    (hbreach : p.sealDisclosurePermitted = true) :
    p.isValidAbsolution = false := by
  simp [PenanceActConfig.isValidAbsolution, PenanceActConfig.sealPreserved, hbreach]

/--
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Deontic `MoralAct` modeling an attempted breach of the sacramental seal, even when
paired with an ostensibly beneficial secondary intention (e.g., preventing civic harm).
-/
def sacramentalSealBreachAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience := formedConscience
    object :=
      { objectLabel := "discloseConfessedSins"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "protectCivicOrder"
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances :=
      [{ kind := .consequence
         circumstanceLabel := "claimedSocialBenefit"
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

/-- Even a good intended end and consequence cannot redeem breaking the sacramental seal. -/
theorem seal_breach_intrinsically_evil_regardless_of_end :
    sacramentalSealBreachAct.evaluateObjective = .morallyEvil ∧
    sacramentalSealBreachAct.isIntegralGood = false ∧
    sacramentalSealBreachAct.evaluateObjective ≠ .morallyGood := by
  have h1 := intrinsic_evil_object_never_good sacramentalSealBreachAct rfl rfl
  have h2 := good_end_and_consequences_cannot_redeem_intrinsic_evil sacramentalSealBreachAct rfl
  exact ⟨h1, h2.1, h2.2⟩

/--
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
Separation of objective evil from subjective culpability under invincible ignorance
applied to seal violation (`Kernel.invincible_ignorance_separates_objective_from_subjective`).
-/
def sealBreachInvincibleIgnoranceAct : MoralAct :=
  { sacramentalSealBreachAct with
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := true
        culpableNegligence := false
        followsJudgmentInGoodFaith := true } }

/-- Invincible ignorance removes subjective imputability without redeeming the objective breach. -/
theorem seal_breach_objective_evil_distinct_from_culpability :
    sealBreachInvincibleIgnoranceAct.evaluateObjective = .morallyEvil ∧
    sealBreachInvincibleIgnoranceAct.evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    sealBreachInvincibleIgnoranceAct rfl rfl rfl rfl

/-! ## Section 6: Effects of the Sacrament of Penance (`CCC 1468..1470`) -/

/--
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
@provenance ccc_id=1470 span=0..507 register=R2_SACRAMENTAL
Spiritual effects bestowed by valid and fruitful sacramental absolution.
-/
structure PenanceEffects where
  reconciledWithGod : Bool
  graceRestored : Bool
  reconciledWithChurch : Bool
  eternalPunishmentRemitted : Bool
  temporalPunishmentPartiallyRemitted : Bool
  peaceOfConscience : Bool
  spiritualStrengthIncreased : Bool
  reconciledWithSelfAndBrethrenAndCreation : Bool
  anticipatesFinalJudgment : Bool
  deriving DecidableEq, Repr, BEq

/--
Transition of a `PenanceSubjectState` upon valid sacramental absolution:
restores grace and communion, remits eternal punishment and conscious mortal sin,
preserves `isBaptized` and `hasBaptismalCharacter`, and optionally retains
`hasTemporalPunishmentDue` unless complete purification occurs.
-/
def applyAbsolution (s : PenanceSubjectState) (temporalFullyRemitted : Bool := false) :
    PenanceSubjectState :=
  { s with
    hasSanctifyingGrace := true
    hasConsciousMortalSin := false
    inEcclesialCommunion := true
    hasEternalPunishmentDue := false
    hasTemporalPunishmentDue := if temporalFullyRemitted then false else s.hasTemporalPunishmentDue
    isExcommunicated := false }

/--
@provenance ccc_id=1468 span=0..634 register=R2_SACRAMENTAL
@provenance ccc_id=1469 span=0..981 register=R2_SACRAMENTAL
@provenance ccc_id=1470 span=0..507 register=R2_SACRAMENTAL
Absolution restores sanctifying grace, ecclesial communion, and remits eternal punishment
while leaving baptismal character invariant and optionally preserving temporal punishment debt.
-/
theorem absolution_effects_and_preservation (s : PenanceSubjectState) :
    let post := applyAbsolution s false
    post.hasSanctifyingGrace = true ∧
    post.hasConsciousMortalSin = false ∧
    post.inEcclesialCommunion = true ∧
    post.hasEternalPunishmentDue = false ∧
    post.isBaptized = s.isBaptized ∧
    post.hasBaptismalCharacter = s.hasBaptismalCharacter ∧
    post.hasTemporalPunishmentDue = s.hasTemporalPunishmentDue := by
  simp [applyAbsolution]

/--
Concrete effect bundle derived from a valid absolution event.
-/
def canonicalPenanceEffects : PenanceEffects :=
  { reconciledWithGod := true
    graceRestored := true
    reconciledWithChurch := true
    eternalPunishmentRemitted := true
    temporalPunishmentPartiallyRemitted := true
    peaceOfConscience := true
    spiritualStrengthIncreased := true
    reconciledWithSelfAndBrethrenAndCreation := true
    anticipatesFinalJudgment := true }

/-! ## Section 7: Indulgences, Twofold Consequence & Treasury (`CCC 1471..1479`) -/

/--
@provenance ccc_id=1472 span=0..837 register=R1_ONTOLOGY
@provenance ccc_id=1473 span=0..514 register=R3_DEONTIC
Ontology of sin's twofold consequence: eternal vs. temporal punishment.
Both arise from sin's inherent disorder rather than external divine vengeance.
-/
structure SinConsequenceOntology where
  graveSinDeprivesCommunion : Bool
  eternalPunishmentIsPrivation : Bool
  everySinCreatesDisorderedAttachment : Bool
  temporalPurificationEarthOrPurgatory : Bool
  notExternalVengeance : Bool
  ferventCharityCanPurifyCompletely : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for sin's double consequence (`CCC 1472`). -/
def SinConsequenceOntology.isCanonical (o : SinConsequenceOntology) : Bool :=
  o.graveSinDeprivesCommunion &&
  o.eternalPunishmentIsPrivation &&
  o.everySinCreatesDisorderedAttachment &&
  o.temporalPurificationEarthOrPurgatory &&
  o.notExternalVengeance &&
  o.ferventCharityCanPurifyCompletely

/-- Eternal and temporal punishments are distinct realities (`CCC 1472..1473`). -/
theorem eternal_ne_temporal_punishment :
    PunishmentKind.eternalPunishment ≠ PunishmentKind.temporalPunishment := by
  intro h; cases h

/--
@provenance ccc_id=1474 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1475 span=0..554 register=R1_ONTOLOGY
Mystical Body unity and exchange of spiritual goods across all three states of the Church.
-/
structure CommunionOfSaintsExchange where
  states : List ChurchState
  unitedInChristAsOneBody : Bool
  perennialLinkOfCharity : Bool
  holinessOfOneProfitsOthers : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check ensuring pilgrim, purifying, and heavenly members are all included. -/
def CommunionOfSaintsExchange.isCanonical (c : CommunionOfSaintsExchange) : Bool :=
  c.states.contains .pilgrimEarth &&
  c.states.contains .purgatoryPurifying &&
  c.states.contains .heavenlyHomeland &&
  c.unitedInChristAsOneBody &&
  c.perennialLinkOfCharity &&
  c.holinessOfOneProfitsOthers

/-- The three states of the communion of saints are pairwise distinct. -/
theorem church_states_distinct :
    ChurchState.pilgrimEarth ≠ ChurchState.purgatoryPurifying ∧
    ChurchState.purgatoryPurifying ≠ ChurchState.heavenlyHomeland ∧
    ChurchState.pilgrimEarth ≠ ChurchState.heavenlyHomeland := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@provenance ccc_id=1476 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=1477 span=0..546 register=R1_ONTOLOGY
Non-material, inexhaustible treasury of the Church grounded in Christ, Mary, and the saints.
-/
structure TreasuryOfTheChurch where
  isMaterialGoods : Bool
  christMeritsInfinite : Bool
  includesMarianMeritsAndPrayers : Bool
  includesSaintsGoodWorks : Bool
  exhaustible : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical criteria for the Church's spiritual treasury (`CCC 1476..1477`). -/
def TreasuryOfTheChurch.isCanonical (t : TreasuryOfTheChurch) : Bool :=
  !t.isMaterialGoods &&
  t.christMeritsInfinite &&
  t.includesMarianMeritsAndPrayers &&
  t.includesSaintsGoodWorks &&
  !t.exhaustible

/-- The Church's treasury is strictly non-material and inexhaustible (`CCC 1476`). -/
theorem treasury_non_material_and_infinite (t : TreasuryOfTheChurch)
    (hcan : t.isCanonical = true) :
    t.isMaterialGoods = false ∧ t.christMeritsInfinite = true ∧ t.exhaustible = false := by
  simp only [TreasuryOfTheChurch.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  exact ⟨hcan.1.1.1.1, hcan.1.1.1.2, hcan.2⟩

/--
@provenance ccc_id=1471 span=0..719 register=R2_SACRAMENTAL
@provenance ccc_id=1478 span=0..482 register=R2_SACRAMENTAL
@provenance ccc_id=1479 span=0..225 register=R2_SACRAMENTAL
Application of an indulgence mediated by the Church for living or purifying departed.
-/
structure IndulgenceApplication where
  scope : IndulgenceScope
  targetState : ChurchState
  guiltAlreadyForgiven : Bool
  recipientDulyDisposed : Bool
  prescribedConditionsFulfilled : Bool
  appliedByChurchPower : Bool
  treasury : TreasuryOfTheChurch
  deriving DecidableEq, Repr, BEq

/-- True iff the target state admits temporal-punishment remission (`pilgrim` or `purgatory`). -/
def ChurchState.admitsIndulgence : ChurchState → Bool
  | .pilgrimEarth => true
  | .purgatoryPurifying => true
  | .heavenlyHomeland => false

/-- Valid indulgence gain requiring prior forgiveness of guilt and canonical treasury. -/
def IndulgenceApplication.isValid (i : IndulgenceApplication) : Bool :=
  i.targetState.admitsIndulgence &&
  i.guiltAlreadyForgiven &&
  i.recipientDulyDisposed &&
  i.prescribedConditionsFulfilled &&
  i.appliedByChurchPower &&
  i.treasury.isCanonical

/-- Indulgences never remit unforgiven guilt (`CCC 1471`). -/
theorem indulgence_requires_forgiven_guilt (i : IndulgenceApplication)
    (hnoForgive : i.guiltAlreadyForgiven = false) :
    i.isValid = false := by
  simp [IndulgenceApplication.isValid, hnoForgive]

/-- Indulgences apply to the living or souls in Purgatory, never to the heavenly blessed. -/
theorem indulgence_not_applicable_to_heavenly (i : IndulgenceApplication)
    (hheaven : i.targetState = .heavenlyHomeland) :
    i.isValid = false := by
  simp [IndulgenceApplication.isValid, ChurchState.admitsIndulgence, hheaven]

/-- Partial and plenary indulgences differ in scope (`CCC 1471`). -/
theorem partial_ne_plenary_indulgence :
    IndulgenceScope.partialRemission ≠ IndulgenceScope.plenaryRemission := by
  intro h; cases h

/--
@provenance ccc_id=1473 span=0..514 register=R3_DEONTIC
Christian acceptance of remaining temporal punishment as purifying grace.
-/
structure TemporalPurificationPractice where
  eternalPunishmentAlreadyRemitted : Bool
  temporalPunishmentRemains : Bool
  patientAcceptanceOfTrials : Bool
  worksOfMercyAndCharity : Bool
  prayerAndPenance : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the penitent actively pursues post-absolution temporal purification. -/
def TemporalPurificationPractice.isWellOrdered (p : TemporalPurificationPractice) : Bool :=
  p.eternalPunishmentAlreadyRemitted &&
  p.patientAcceptanceOfTrials &&
  p.worksOfMercyAndCharity &&
  p.prayerAndPenance

/-! ## Section 8: Liturgical Celebration Forms & Grave Necessity (`CCC 1480..1484`) -/

/--
@provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL
Six ordinary liturgical elements of individual sacramental Penance.
-/
structure OrdinaryRiteElements where
  greetingAndBlessing : Bool
  wordOfGodReading : Bool
  confessionOfSins : Bool
  penanceImposedAndAccepted : Bool
  priestAbsolution : Bool
  thanksgivingAndDismissal : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all ordinary liturgical elements of the rite are present. -/
def OrdinaryRiteElements.isComplete (r : OrdinaryRiteElements) : Bool :=
  r.greetingAndBlessing && r.wordOfGodReading && r.confessionOfSins &&
  r.penanceImposedAndAccepted && r.priestAbsolution && r.thanksgivingAndDismissal

/--
@provenance ccc_id=1481 span=0..561 register=R2_SACRAMENTAL
Byzantine precative absolution formula emphasizing divine mercy across salvation history.
-/
structure ByzantineFormulaSpec where
  kind : AbsolutionFormulaKind
  isPrecativeInvocation : Bool
  invokesForgivenessInThisLifeAndNext : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1482 span=0..723 register=R2_SACRAMENTAL
Every valid form of Penance remains by nature an ecclesial liturgical action.
-/
structure CelebrationNature where
  form : CelebrationForm
  isLiturgicalAction : Bool
  isEcclesialAndPublic : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1483 span=0..971 register=R2_SACRAMENTAL
Strict canonical criteria governing communal general absolution in grave necessity.
-/
structure GeneralAbsolutionConditions where
  imminentDangerOfDeathNoTime : Bool
  insufficientConfessorsLongDeprivation : Bool
  largeFeastOrPilgrimageGatheringOnly : Bool
  bishopJudgedConditionsMet : Bool
  penitentIntendsLaterIndividualConfession : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff grave necessity permits valid general absolution (`CCC 1483`). -/
def GeneralAbsolutionConditions.isGraveNecessity (g : GeneralAbsolutionConditions) : Bool :=
  (g.imminentDangerOfDeathNoTime || g.insufficientConfessorsLongDeprivation) &&
  !g.largeFeastOrPilgrimageGatheringOnly &&
  g.bishopJudgedConditionsMet

/-- Validity of general absolution requires both grave necessity and vow of individual confession. -/
def GeneralAbsolutionConditions.isValid (g : GeneralAbsolutionConditions) : Bool :=
  g.isGraveNecessity && g.penitentIntendsLaterIndividualConfession

/-- A large feast or pilgrimage alone never constitutes grave necessity (`CCC 1483`). -/
theorem large_feast_not_grave_necessity (g : GeneralAbsolutionConditions)
    (hfeast : g.largeFeastOrPilgrimageGatheringOnly = true) :
    g.isGraveNecessity = false ∧ g.isValid = false := by
  simp [GeneralAbsolutionConditions.isGraveNecessity,
    GeneralAbsolutionConditions.isValid, hfeast]

/-- Without intent for subsequent individual confession of grave sins, general absolution fails. -/
theorem general_absolution_requires_individual_intent (g : GeneralAbsolutionConditions)
    (hnoInt : g.penitentIntendsLaterIndividualConfession = false) :
    g.isValid = false := by
  simp [GeneralAbsolutionConditions.isValid, hnoInt]

/--
@provenance ccc_id=1484 span=0..617 register=R2_SACRAMENTAL
Individual integral confession and absolution remain the unique ordinary way.
-/
structure OrdinaryWayRule where
  form : CelebrationForm
  physicalOrMoralImpossibility : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the chosen form respects the ordinary-way primacy of individual confession. -/
def OrdinaryWayRule.isLawful (r : OrdinaryWayRule) : Bool :=
  match r.form with
  | .individualPrivate => true
  | .communalWithIndividualAbsolution => true
  | .communalGeneralAbsolution => r.physicalOrMoralImpossibility

/-- General absolution is unlawful absent physical or moral impossibility. -/
theorem individual_confession_sole_ordinary_way (r : OrdinaryWayRule)
    (hgen : r.form = .communalGeneralAbsolution)
    (hpossible : r.physicalOrMoralImpossibility = false) :
    r.isLawful = false := by
  simp [OrdinaryWayRule.isLawful, hgen, hpossible]

/-! ## Section 9: *In Brief* Block `B41` (`CCC 1485..1498`) Entailment Theorems -/

/-- Verified block validity for `B41` (`CCC 1485..1498`) from `Structure.InBriefMap`. -/
theorem inBrief_B41_structure_valid :
    blockValid inBriefBlock_41 = true ∧
    inBriefBlock_41.inBriefIds = [1485, 1486, 1487, 1488, 1489, 1490, 1491,
      1492, 1493, 1494, 1495, 1496, 1497, 1498] :=
  ⟨inBriefBlock_41_valid, rfl⟩

/-- Explicit bridge isolating the Easter evening Jn 20 narrative summarized in `CCC 1485`. -/
structure Bridge_1485_JohannineMandate where
  risenChristBreathedSpirit : Bool
  forgiveOrRetainPowerGranted : Bool
  deriving DecidableEq, Repr, BEq

/-- Explicit bridge isolating the threefold wound formula summarized in `CCC 1487`. -/
structure Bridge_1487_ThreefoldWound where
  woundsGodHonorAndLove : Bool
  woundsHumanFilialDignity : Bool
  woundsChurchSpiritualWellBeing : Bool
  deriving DecidableEq, Repr, BEq

/-- Explicit bridge isolating the faith-judgment superlative summarized in `CCC 1488`. -/
structure Bridge_1488_SinGravitySuperlative where
  noEvilGraverThanSinInFaith : Bool
  worseConsequencesForSelfChurchWorld : Bool
  deriving DecidableEq, Repr, BEq

/-- Explicit bridge isolating the temporal conversion axes summarized in `CCC 1490`. -/
structure Bridge_1490_ConversionAxes where
  touchesPastSorrow : Bool
  touchesFutureAmendment : Bool
  nourishedByMercifulHope : Bool
  deriving DecidableEq, Repr, BEq

/-- Explicit bridge isolating the diligent-memory clause summarized in `CCC 1493`. -/
structure Bridge_1493_RememberedGraveSins where
  carefulSelfExamPerformed : Bool
  allRememberedUnconfessedGraveSinsNamed : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
*In Brief* `1485`: apostolic forgiveness mandate derived from body authority + bridge.
-/
theorem inBrief_1485_entailment (a : ApostolicAbsolutionAuthority)
    (b : Bridge_1485_JohannineMandate)
    (hcan : a.isCanonical = true)
    (hb : b.risenChristBreathedSpirit = true ∧ b.forgiveOrRetainPowerGranted = true) :
    a.christDelegatesToApostles = true ∧ b.forgiveOrRetainPowerGranted = true := by
  simp only [ApostolicAbsolutionAuthority.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.2, hb.2⟩

/--
@provenance ccc_id=1486 span=0..162 register=R2_SACRAMENTAL
*In Brief* `1486`: post-baptismal forgiveness conferred via the named sacrament.
-/
theorem inBrief_1486_entailment (s : SecondPlankInstitution)
    (hcan : s.isCanonical = true) :
    s.addressesPostBaptismalGraveSin = true ∧
    s.offersRecoveryOfJustification = true ∧
    PenanceTitle.conversion ≠ PenanceTitle.reconciliation := by
  simp only [SecondPlankInstitution.isCanonical, Bool.and_eq_true] at hcan
  refine ⟨hcan.1.1.2, hcan.1.2, ?_⟩
  intro h; cases h

/--
@provenance ccc_id=1487 span=0..193 register=R3_DEONTIC
*In Brief* `1487`: sin wounds God, human dignity, and the Church.
-/
theorem inBrief_1487_entailment (r : SinDoubleRupture) (b : Bridge_1487_ThreefoldWound)
    (hcomp : r.isComplete = true)
    (hb : b.woundsGodHonorAndLove = true ∧
          b.woundsHumanFilialDignity = true ∧
          b.woundsChurchSpiritualWellBeing = true) :
    r.offendsGod = true ∧ r.damagesChurchCommunion = true ∧ b.woundsHumanFilialDignity = true := by
  simp only [SinDoubleRupture.isComplete, Bool.and_eq_true] at hcomp
  exact ⟨hcomp.1.1.1, hcomp.1.1.2, hb.2.1⟩

/--
@provenance ccc_id=1488 span=0..147 register=R3_DEONTIC
*In Brief* `1488`: gravity of sin as the worst evil to the eyes of faith.
-/
theorem inBrief_1488_entailment (o : SinConsequenceOntology) (b : Bridge_1488_SinGravitySuperlative)
    (hcan : o.isCanonical = true)
    (hb : b.noEvilGraverThanSinInFaith = true ∧ b.worseConsequencesForSelfChurchWorld = true) :
    o.graveSinDeprivesCommunion = true ∧ b.noEvilGraverThanSinInFaith = true := by
  simp only [SinConsequenceOntology.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1, hb.1⟩

/--
@provenance ccc_id=1489 span=0..228 register=R3_DEONTIC
*In Brief* `1489`: returning to divine communion originates in God's merciful grace.
-/
theorem inBrief_1489_entailment (c : ConversionProcess) (hauth : c.isAuthentic = true) :
    c.precedingDivineGrace = true ∧ c.hopeInDivineMercy = true := by
  simp only [ConversionProcess.isAuthentic, Bool.and_eq_true] at hauth
  exact ⟨hauth.1.1.1.1.2, hauth.2⟩

/--
@provenance ccc_id=1490 span=0..256 register=R3_DEONTIC
*In Brief* `1490`: conversion spans past sorrow, future purpose, and hope.
-/
theorem inBrief_1490_entailment (c : ConversionProcess) (b : Bridge_1490_ConversionAxes)
    (hauth : c.isAuthentic = true)
    (hb : b.touchesPastSorrow = true ∧ b.touchesFutureAmendment = true ∧
          b.nourishedByMercifulHope = true) :
    c.sorrowForPastSin = true ∧ c.firmResolutionNotToSin = true ∧
    c.hopeInDivineMercy = true ∧ b.touchesPastSorrow = true ∧ b.touchesFutureAmendment = true := by
  have h := conversion_spans_past_future_and_hope c hauth
  exact ⟨h.1, h.2.1, h.2.2, hb.1, hb.2.1⟩

/--
@provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL
*In Brief* `1491`: whole sacrament comprises three penitent acts plus absolution.
-/
theorem inBrief_1491_entailment {p : PenanceActConfig} (hval : p.isValidAbsolution = true) :
    p.penitentActs.contrition ≠ .noContrition ∧
    p.penitentActs.integralConfession = true ∧
    p.penitentActs.willingnessForSatisfaction = true ∧
    p.wordsOfAbsolutionSpoken = true := by
  simp only [PenanceActConfig.isValidAbsolution, PenitentActs.quasiMatterSufficient,
    Bool.and_eq_true] at hval
  refine ⟨?_, hval.1.1.1.2.1.1.2, hval.1.1.1.2.2, hval.1.1.2⟩
  intro hnc
  have hne := hval.1.1.1.2.1.1.1
  rw [hnc] at hne
  contradiction

/--
@provenance ccc_id=1492 span=0..233 register=R3_DEONTIC
*In Brief* `1492`: faith-rooted contrition divides into perfect (charity) and imperfect.
-/
theorem inBrief_1492_entailment (c : ContritionEvaluation)
    (hrem : c.remitsMortalSin = true) :
    c.inspiredByFaithAndGrace = true ∧
    (c.kind = .perfectContrition ∨ c.kind = .imperfectAttrition) := by
  cases hk : c.kind with
  | noContrition =>
    have hno := (no_contrition_remits_nothing c hk).2
    rw [hno] at hrem
    contradiction
  | perfectContrition =>
    simp only [ContritionEvaluation.remitsMortalSin, hk, Bool.and_eq_true] at hrem
    exact ⟨hrem.1, Or.inl rfl⟩
  | imperfectAttrition =>
    simp only [ContritionEvaluation.remitsMortalSin, hk, Bool.and_eq_true] at hrem
    exact ⟨hrem.1, Or.inr rfl⟩

/--
@provenance ccc_id=1493 span=0..307 register=R3_DEONTIC
*In Brief* `1493`: grave sins require confession; venial faults are strongly recommended.
-/
theorem inBrief_1493_entailment (s : ConfessionIntegritySpec) (pr : ConfessionPrecepts)
    (b : Bridge_1493_RememberedGraveSins)
    (hint : s.isIntegral = true)
    (hven : pr.venialConfessionStrictlyRequired = false ∧
            pr.venialConfessionStronglyRecommended = true)
    (hb : b.carefulSelfExamPerformed = true ∧
          b.allRememberedUnconfessedGraveSinsNamed = true) :
    s.allRememberedMortalSinsDeclared = true ∧
    s.knowinglyWithheldMortalSin = false ∧
    pr.venialConfessionStrictlyRequired = false ∧
    pr.venialConfessionStronglyRecommended = true ∧
    b.allRememberedUnconfessedGraveSinsNamed = true := by
  simp only [ConfessionIntegritySpec.isIntegral, Bool.and_eq_true, Bool.not_eq_true'] at hint
  exact ⟨hint.1.1.2, hint.1.2, hven.1, hven.2, hb.2⟩

/--
@provenance ccc_id=1494 span=0..218 register=R3_DEONTIC
*In Brief* `1494`: confessor imposes satisfaction to repair harm and renew Christ-like habits.
-/
theorem inBrief_1494_entailment (s : SatisfactionOrder) (hcan : s.isCanonical = true) :
    s.penanceFitsPersonalCondition = true ∧
    s.penanceProportionalToSinGravity = true ∧
    s.seeksSpiritualHealth = true := by
  simp only [SatisfactionOrder.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.2, hcan.1.1.2, hcan.2⟩

/--
@provenance ccc_id=1495 span=0..128 register=R2_SACRAMENTAL
*In Brief* `1495`: outside danger of death, only priests holding ecclesial faculty absolve.
-/
theorem inBrief_1495_entailment (p : PenanceActConfig)
    (hnoDanger : p.inDangerOfDeath = false)
    (hval : p.isValidAbsolution = true) :
    (p.baseConfig.minister.role = .bishop ∨ p.baseConfig.minister.role = .priest) ∧
    p.hasCanonicalFaculty = true := by
  cases hf : p.hasCanonicalFaculty with
  | false =>
    have hbad := penance_ordinary_requires_canonical_faculty p hnoDanger hf
    rw [hbad] at hval
    contradiction
  | true =>
    refine ⟨?_, rfl⟩
    simp only [PenanceActConfig.isValidAbsolution, SacramentalConfig.isValid,
      SacramentalConfig.ministerCapable, Bool.and_eq_true] at hval
    have hsac : p.baseConfig.sacrament = .penance := by
      have hs := hval.1.1.1.1.1
      cases hsk : p.baseConfig.sacrament <;> rw [hsk] at hs <;> first | rfl | cases hs
    have hmin := hval.1.1.1.1.2.1.1.1.2
    rw [hsac] at hmin
    simp only [Bool.or_eq_true] at hmin
    cases hr : p.baseConfig.minister.role <;> rw [hr] at hmin
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rcases hmin with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · exfalso; rcases hmin with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)

/--
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
*In Brief* `1496`: complete bundle of spiritual effects from valid absolution.
-/
theorem inBrief_1496_entailment (s : PenanceSubjectState) :
    let post := applyAbsolution s false
    post.hasSanctifyingGrace = true ∧
    post.inEcclesialCommunion = true ∧
    post.hasEternalPunishmentDue = false ∧
    canonicalPenanceEffects.temporalPunishmentPartiallyRemitted = true ∧
    canonicalPenanceEffects.peaceOfConscience = true ∧
    canonicalPenanceEffects.spiritualStrengthIncreased = true := by
  have h := absolution_effects_and_preservation s
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1497 span=0..151 register=R2_SACRAMENTAL
*In Brief* `1497`: individual integral confession + absolution is the only ordinary way.
-/
theorem inBrief_1497_entailment (r : OrdinaryWayRule)
    (hlaw : r.isLawful = true)
    (hnoImp : r.physicalOrMoralImpossibility = false) :
    r.form = .individualPrivate ∨ r.form = .communalWithIndividualAbsolution := by
  cases hf : r.form with
  | individualPrivate => exact Or.inl rfl
  | communalWithIndividualAbsolution => exact Or.inr rfl
  | communalGeneralAbsolution =>
    have hbad := individual_confession_sole_ordinary_way r hf hnoImp
    rw [hbad] at hlaw
    contradiction

/--
@provenance ccc_id=1498 span=0..151 register=R2_SACRAMENTAL
*In Brief* `1498`: indulgences remit temporal punishment for the living and Purgatory souls.
-/
theorem inBrief_1498_entailment (i : IndulgenceApplication) (hval : i.isValid = true) :
    i.guiltAlreadyForgiven = true ∧
    (i.targetState = .pilgrimEarth ∨ i.targetState = .purgatoryPurifying) := by
  simp only [IndulgenceApplication.isValid, Bool.and_eq_true] at hval
  have hguilt := hval.1.1.1.1.2
  have hst := hval.1.1.1.1.1
  cases ht : i.targetState <;> simp [ht, ChurchState.admitsIndulgence] at hst
  · exact ⟨hguilt, Or.inl rfl⟩
  · exact ⟨hguilt, Or.inr rfl⟩

/-! ## Section 10: Constructive Witnesses & Verified 79/79 Provenance Table -/

/-- Sample ministerial intention shared across constructive witnesses. -/
private def witnessIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "sacramentalAbsolution"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/-- Sample base sacramental configuration for Penance. -/
private def witnessBasePenance (auth : Bool) (emergency : Bool := false) : SacramentalConfig :=
  { sacrament := .penance
    matter := { kind := .penance, isProperMatter := true, physicalSign := "penitentActs" }
    form := { kind := .penance, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := auth }
    intention := witnessIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := emergency, followsLiturgicalNorms := true } }

/-- Valid ordinary absolution witness (faculty present, seal preserved). -/
def witnessPenanceValidOrdinary : PenanceActConfig :=
  { baseConfig := witnessBasePenance true false
    penitentActs :=
      { contrition := .imperfectAttrition
        integralConfession := true
        firmPurposeOfAmendment := true
        willingnessForSatisfaction := true }
    wordsOfAbsolutionSpoken := true
    hasCanonicalFaculty := true
    inDangerOfDeath := false
    sacramentalSeal := true
    sealDisclosurePermitted := false }

/-- Valid extraordinary absolution witness in danger of death (no ordinary faculty). -/
def witnessPenanceDangerOfDeath : PenanceActConfig :=
  { witnessPenanceValidOrdinary with
    baseConfig := witnessBasePenance false true
    hasCanonicalFaculty := false
    inDangerOfDeath := true }

/-- Non-trivial separation between ordinary and danger-of-death valid absolution witnesses. -/
theorem witnessPenance_both_valid_and_distinct :
    witnessPenanceValidOrdinary.isValidAbsolution = true ∧
    witnessPenanceDangerOfDeath.isValidAbsolution = true ∧
    witnessPenanceValidOrdinary ≠ witnessPenanceDangerOfDeath := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have : witnessPenanceValidOrdinary.inDangerOfDeath = witnessPenanceDangerOfDeath.inDangerOfDeath :=
    congrArg PenanceActConfig.inDangerOfDeath h
  cases this

/-- Canonical spiritual treasury witness (`CCC 1476..1477`). -/
def witnessTreasury : TreasuryOfTheChurch :=
  { isMaterialGoods := false
    christMeritsInfinite := true
    includesMarianMeritsAndPrayers := true
    includesSaintsGoodWorks := true
    exhaustible := false }

/-- Valid indulgence witness applied to a purifying soul in Purgatory (`CCC 1479`). -/
def witnessIndulgenceDeparted : IndulgenceApplication :=
  { scope := .partialRemission
    targetState := .purgatoryPurifying
    guiltAlreadyForgiven := true
    recipientDulyDisposed := true
    prescribedConditionsFulfilled := true
    appliedByChurchPower := true
    treasury := witnessTreasury }

/-- Valid indulgence witness applied to a living pilgrim (`CCC 1471, 1478`). -/
def witnessIndulgenceLiving : IndulgenceApplication :=
  { witnessIndulgenceDeparted with
    scope := .plenaryRemission
    targetState := .pilgrimEarth }

theorem witnessIndulgences_valid_and_distinct :
    witnessIndulgenceLiving.isValid = true ∧
    witnessIndulgenceDeparted.isValid = true ∧
    witnessIndulgenceLiving ≠ witnessIndulgenceDeparted := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have : witnessIndulgenceLiving.scope = witnessIndulgenceDeparted.scope :=
    congrArg IndulgenceApplication.scope h
  cases this

/-- Complete provenance registry covering all 79 paragraphs (`CCC 1420..1498`). -/
def provenanceSpans_P2_10 : List ProvenanceSpan := [
  { cccId := 1420, spanStart := 0, spanEnd := 321, register := .R2_SACRAMENTAL },
  { cccId := 1421, spanStart := 0, spanEnd := 386, register := .R2_SACRAMENTAL },
  { cccId := 1422, spanStart := 0, spanEnd := 284, register := .R2_SACRAMENTAL },
  { cccId := 1423, spanStart := 0, spanEnd := 337, register := .R2_SACRAMENTAL },
  { cccId := 1424, spanStart := 0, spanEnd := 662, register := .R2_SACRAMENTAL },
  { cccId := 1425, spanStart := 0, spanEnd := 601, register := .R2_SACRAMENTAL },
  { cccId := 1426, spanStart := 0, spanEnd := 686, register := .R2_SACRAMENTAL },
  { cccId := 1427, spanStart := 0, spanEnd := 526, register := .R2_SACRAMENTAL },
  { cccId := 1428, spanStart := 0, spanEnd := 475, register := .R3_DEONTIC },
  { cccId := 1429, spanStart := 0, spanEnd := 489, register := .R3_DEONTIC },
  { cccId := 1430, spanStart := 0, spanEnd := 369, register := .R3_DEONTIC },
  { cccId := 1431, spanStart := 0, spanEnd := 532, register := .R3_DEONTIC },
  { cccId := 1432, spanStart := 0, spanEnd := 691, register := .R3_DEONTIC },
  { cccId := 1433, spanStart := 0, spanEnd := 276, register := .R3_DEONTIC },
  { cccId := 1434, spanStart := 0, spanEnd := 579, register := .R3_DEONTIC },
  { cccId := 1435, spanStart := 0, spanEnd := 436, register := .R3_DEONTIC },
  { cccId := 1436, spanStart := 0, spanEnd := 361, register := .R2_SACRAMENTAL },
  { cccId := 1437, spanStart := 0, spanEnd := 226, register := .R4_PASTORAL },
  { cccId := 1438, spanStart := 0, spanEnd := 418, register := .R2_SACRAMENTAL },
  { cccId := 1439, spanStart := 0, spanEnd := 997, register := .R4_PASTORAL },
  { cccId := 1440, spanStart := 0, spanEnd := 326, register := .R2_SACRAMENTAL },
  { cccId := 1441, spanStart := 0, spanEnd := 284, register := .R2_SACRAMENTAL },
  { cccId := 1442, spanStart := 0, spanEnd := 460, register := .R2_SACRAMENTAL },
  { cccId := 1443, spanStart := 0, spanEnd := 428, register := .R2_SACRAMENTAL },
  { cccId := 1444, spanStart := 0, spanEnd := 540, register := .R2_SACRAMENTAL },
  { cccId := 1445, spanStart := 0, spanEnd := 269, register := .R2_SACRAMENTAL },
  { cccId := 1446, spanStart := 0, spanEnd := 479, register := .R2_SACRAMENTAL },
  { cccId := 1447, spanStart := 0, spanEnd := 1290, register := .R2_SACRAMENTAL },
  { cccId := 1448, spanStart := 0, spanEnd := 675, register := .R2_SACRAMENTAL },
  { cccId := 1449, spanStart := 0, spanEnd := 652, register := .R2_SACRAMENTAL },
  { cccId := 1450, spanStart := 0, spanEnd := 168, register := .R3_DEONTIC },
  { cccId := 1451, spanStart := 0, spanEnd := 179, register := .R3_DEONTIC },
  { cccId := 1452, spanStart := 0, spanEnd := 298, register := .R3_DEONTIC },
  { cccId := 1453, spanStart := 0, spanEnd := 570, register := .R3_DEONTIC },
  { cccId := 1454, spanStart := 0, spanEnd := 321, register := .R3_DEONTIC },
  { cccId := 1455, spanStart := 0, spanEnd := 355, register := .R3_DEONTIC },
  { cccId := 1456, spanStart := 0, spanEnd := 836, register := .R3_DEONTIC },
  { cccId := 1457, spanStart := 0, spanEnd := 567, register := .R3_DEONTIC },
  { cccId := 1458, spanStart := 0, spanEnd := 1051, register := .R3_DEONTIC },
  { cccId := 1459, spanStart := 0, spanEnd := 640, register := .R3_DEONTIC },
  { cccId := 1460, spanStart := 0, spanEnd := 1096, register := .R3_DEONTIC },
  { cccId := 1461, spanStart := 0, spanEnd := 356, register := .R2_SACRAMENTAL },
  { cccId := 1462, spanStart := 0, spanEnd := 500, register := .R2_SACRAMENTAL },
  { cccId := 1463, spanStart := 0, spanEnd := 479, register := .R2_SACRAMENTAL },
  { cccId := 1464, spanStart := 0, spanEnd := 178, register := .R2_SACRAMENTAL },
  { cccId := 1465, spanStart := 0, spanEnd := 405, register := .R2_SACRAMENTAL },
  { cccId := 1466, spanStart := 0, spanEnd := 525, register := .R2_SACRAMENTAL },
  { cccId := 1467, spanStart := 0, spanEnd := 514, register := .R2_SACRAMENTAL },
  { cccId := 1468, spanStart := 0, spanEnd := 634, register := .R2_SACRAMENTAL },
  { cccId := 1469, spanStart := 0, spanEnd := 981, register := .R2_SACRAMENTAL },
  { cccId := 1470, spanStart := 0, spanEnd := 507, register := .R2_SACRAMENTAL },
  { cccId := 1471, spanStart := 0, spanEnd := 719, register := .R2_SACRAMENTAL },
  { cccId := 1472, spanStart := 0, spanEnd := 837, register := .R1_ONTOLOGY },
  { cccId := 1473, spanStart := 0, spanEnd := 514, register := .R3_DEONTIC },
  { cccId := 1474, spanStart := 0, spanEnd := 347, register := .R1_ONTOLOGY },
  { cccId := 1475, spanStart := 0, spanEnd := 554, register := .R1_ONTOLOGY },
  { cccId := 1476, spanStart := 0, spanEnd := 554, register := .R1_ONTOLOGY },
  { cccId := 1477, spanStart := 0, spanEnd := 546, register := .R1_ONTOLOGY },
  { cccId := 1478, spanStart := 0, spanEnd := 482, register := .R2_SACRAMENTAL },
  { cccId := 1479, spanStart := 0, spanEnd := 225, register := .R2_SACRAMENTAL },
  { cccId := 1480, spanStart := 0, spanEnd := 489, register := .R2_SACRAMENTAL },
  { cccId := 1481, spanStart := 0, spanEnd := 561, register := .R2_SACRAMENTAL },
  { cccId := 1482, spanStart := 0, spanEnd := 723, register := .R2_SACRAMENTAL },
  { cccId := 1483, spanStart := 0, spanEnd := 971, register := .R2_SACRAMENTAL },
  { cccId := 1484, spanStart := 0, spanEnd := 617, register := .R2_SACRAMENTAL },
  { cccId := 1485, spanStart := 0, spanEnd := 281, register := .R2_SACRAMENTAL },
  { cccId := 1486, spanStart := 0, spanEnd := 162, register := .R2_SACRAMENTAL },
  { cccId := 1487, spanStart := 0, spanEnd := 193, register := .R3_DEONTIC },
  { cccId := 1488, spanStart := 0, spanEnd := 147, register := .R3_DEONTIC },
  { cccId := 1489, spanStart := 0, spanEnd := 228, register := .R3_DEONTIC },
  { cccId := 1490, spanStart := 0, spanEnd := 256, register := .R3_DEONTIC },
  { cccId := 1491, spanStart := 0, spanEnd := 257, register := .R2_SACRAMENTAL },
  { cccId := 1492, spanStart := 0, spanEnd := 233, register := .R3_DEONTIC },
  { cccId := 1493, spanStart := 0, spanEnd := 307, register := .R3_DEONTIC },
  { cccId := 1494, spanStart := 0, spanEnd := 218, register := .R3_DEONTIC },
  { cccId := 1495, spanStart := 0, spanEnd := 128, register := .R2_SACRAMENTAL },
  { cccId := 1496, spanStart := 0, spanEnd := 420, register := .R2_SACRAMENTAL },
  { cccId := 1497, spanStart := 0, spanEnd := 151, register := .R2_SACRAMENTAL },
  { cccId := 1498, spanStart := 0, spanEnd := 151, register := .R2_SACRAMENTAL }
]

/-- Exactly 79 unique paragraphs are covered inside Pillar 2 (`1420..1498`). -/
theorem provenanceSpans_P2_10_count : provenanceSpans_P2_10.length = 79 := rfl

theorem provenanceSpans_P2_10_nodup : (provenanceSpans_P2_10.map (·.cccId)).Nodup := by
  decide

theorem provenanceSpans_P2_10_all_pillar2 :
    provenanceSpans_P2_10.all (fun s => inRangeForPillar 2 s.cccId) = true := by
  decide

/-- Every provenance span in `P2_10` matches its exact `ParagraphNode` bounds and register. -/
theorem provenanceSpans_P2_10_fit_nodes :
    provenanceSpans_P2_10.all (fun s =>
      (p2Chunk07 ++ p2Chunk08).any (fun n => s.fitsNode n)) = true := by
  decide

end FormalCCC.BlindA.Pillar2.PenanceAndReconciliation
