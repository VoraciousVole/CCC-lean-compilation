import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster
`P3_15_ChurchMotherAndTeacher` (`CCC 2030..2051`, 22 paragraphs: `2` `R1_ONTOLOGY`,
`4` `R2_SACRAMENTAL`, `12` `R3_DEONTIC`, `4` `R4_PASTORAL`; *In Brief* block `B59`:
`2047..2051`):
- Ecclesial vocation and moral life as spiritual worship: `CCC 2030..2031`
- Moral Magisterium, ordinary teaching, infallibility, natural law: `CCC 2032..2036`
- Rights and duties of the faithful, collaboration, conscience, filial life: `CCC 2037..2040`
- The five precepts of the Church and liturgical grounding: `CCC 2041..2043`
- Witness of the baptized, building up Christ's Body, earthly tasks: `CCC 2044..2046`
- *In Brief* block `B59` entailments (`CCC 2047..2051`) with explicit bridge premises

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`. All four `R4_PASTORAL` paragraphs (`2030`, `2033`, `2038`,
`2046`) are anchored structurally via `Kernel.Pastoral` without vacuous `True` theorems.
-/

namespace FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural, Pastoral, and Block `B59` Anchors (`CCC 2030, 2033, 2038, 2046`) -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2030` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2030 : ParagraphNode := p3Chunk06[39]'(by decide)

/--
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2033` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2033 : ParagraphNode := p3Chunk06[42]'(by decide)

/--
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2038` from `FormalCCC.Structure.p3Chunk06`.
-/
def node2038 : ParagraphNode := p3Chunk06[47]'(by decide)

/--
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2046` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2046 : ParagraphNode := p3Chunk07[5]'(by decide)

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2030` (Christian vocation realized inside
ecclesial communion) to corpus metadata.
-/
def pastoralAnchor2030 : PastoralAnchor :=
  { node := node2030
    span := { cccId := 2030, spanStart := 0, spanEnd := 626, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2030` confirming biblical footnote metadata
(footnote 72, `.SCRIPTURE`) and open ecclesial reception.
-/
def scriptureAnchor2030 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2030
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2033` (ordinary catechetical transmission of
Christian moral doctrine) to corpus metadata.
-/
def pastoralAnchor2033 : PastoralAnchor :=
  { node := node2033
    span := { cccId := 2033, spanStart := 0, spanEnd := 630, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2038` (shared ecclesial task of pastors,
scholars, and laity in teaching Christian morality) to corpus metadata.
-/
def pastoralAnchor2038 : PastoralAnchor :=
  { node := node2038
    span := { cccId := 2038, spanStart := 0, spanEnd := 504, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2038` confirming biblical footnote metadata
(footnote 80, `.SCRIPTURE`) and humble receptivity to the Spirit.
-/
def scriptureAnchor2038 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2038
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2046` (living in Christ's mind toward God's
reign while carrying out temporal duties) to corpus metadata.
-/
def pastoralAnchor2046 : PastoralAnchor :=
  { node := node2046
    span := { cccId := 2046, spanStart := 0, spanEnd := 263, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Liturgical-source anchor for `CCC 2046` confirming liturgical footnote metadata
(footnote 91, `.LITURGICAL`) and faithful openness to divine reign.
-/
def liturgicalAnchor2046 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2046
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
Non-vacuous pastoral record for the ecclesial locus of Christian vocation:
Scripture, sacramental grace, Marian exemplar, living witnesses, and sanctoral
liturgy (`CCC 2030`).
-/
structure EcclesialVocationAnchor where
  sourceAnchor : LiturgicalPrayerAnchor
  inCommunionWithAllBaptized : Bool
  receivesWordAndChristLaw : Bool
  sustainedBySacramentalGrace : Bool
  maryAsHolinessModelAndSource : Bool
  discernedInAuthenticWitness : Bool
  celebratedInSanctoralCycle : Bool

/-- Canonical check for `EcclesialVocationAnchor`. -/
def EcclesialVocationAnchor.isCanonical (a : EcclesialVocationAnchor) : Bool :=
  a.sourceAnchor.disposesToOpenReception &&
  a.inCommunionWithAllBaptized &&
  a.receivesWordAndChristLaw &&
  a.sustainedBySacramentalGrace &&
  a.maryAsHolinessModelAndSource &&
  a.discernedInAuthenticWitness &&
  a.celebratedInSanctoralCycle

/--
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
Non-vacuous pastoral anchor for ordinary catechetical transmission (`CCC 2033`):
preaching, catechesis, scholarly assistance, handed-on moral deposit, and Decalogue
alongside Creed and Lord's Prayer.
-/
structure CatecheticalTransmissionAnchor where
  anchor : PastoralAnchor
  exercisedInCatechesisAndPreaching : Bool
  aidedByTheologiansAndSpiritualAuthors : Bool
  handedOnUnderPastoralVigilance : Bool
  depositContainsRulesCommandmentsVirtues : Bool
  proceedsFromFaithAnimatedByCharity : Bool
  decalogueBasisAlongsideCreedAndPater : Bool
  decaloguePrinciplesValidForAllHumans : Bool

/-- Canonical check for `CatecheticalTransmissionAnchor`. -/
def CatecheticalTransmissionAnchor.isCanonical (a : CatecheticalTransmissionAnchor) : Bool :=
  a.exercisedInCatechesisAndPreaching &&
  a.aidedByTheologiansAndSpiritualAuthors &&
  a.handedOnUnderPastoralVigilance &&
  a.depositContainsRulesCommandmentsVirtues &&
  a.proceedsFromFaithAnimatedByCharity &&
  a.decalogueBasisAlongsideCreedAndPater &&
  a.decaloguePrinciplesValidForAllHumans

/--
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
Non-vacuous pastoral record for collaborative moral discernment (`CCC 2038`):
pastors, scholars, Christians, and all goodwill persons enlightened by the Spirit.
-/
structure CollaborativeMoralAnchor where
  sourceAnchor : LiturgicalPrayerAnchor
  needsPastoralDedication : Bool
  needsTheologicalKnowledge : Bool
  needsContributionOfAllGoodWillPersons : Bool
  gospelPracticeGivesInChristExperience : Bool
  spiritCanEnlightenLearnedViaHumblest : Bool

/-- Canonical check for `CollaborativeMoralAnchor`. -/
def CollaborativeMoralAnchor.isCanonical (a : CollaborativeMoralAnchor) : Bool :=
  a.sourceAnchor.disposesToOpenReception &&
  a.needsPastoralDedication &&
  a.needsTheologicalKnowledge &&
  a.needsContributionOfAllGoodWillPersons &&
  a.gospelPracticeGivesInChristExperience &&
  a.spiritCanEnlightenLearnedViaHumblest

/--
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Non-vacuous pastoral anchor for eschatological-temporal fidelity (`CCC 2046`):
living with Christ's mind advances God's kingdom without abandoning earthly vocations.
-/
structure KingdomTemporalAnchor where
  sourceAnchor : LiturgicalPrayerAnchor
  livingWithMindOfChrist : Bool
  hastensKingdomOfJusticeLovePeace : Bool
  doesNotAbandonEarthlyTasks : Bool
  fulfillsTasksWithUprightnessPatienceLove : Bool

/-- Canonical check for `KingdomTemporalAnchor`. -/
def KingdomTemporalAnchor.isCanonical (a : KingdomTemporalAnchor) : Bool :=
  a.sourceAnchor.disposesToOpenReception &&
  a.livingWithMindOfChrist &&
  a.hastensKingdomOfJusticeLovePeace &&
  a.doesNotAbandonEarthlyTasks &&
  a.fulfillsTasksWithUprightnessPatienceLove

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Structural verification that *In Brief* block `B59` maps `2047..2051` to `2030..2046`.
-/
theorem blockB59_inBrief_structural_link :
    blockValid inBriefBlock_59 = true ∧
    inBriefBlock_59.inBriefIds = [2047, 2048, 2049, 2050, 2051] ∧
    inBriefBlock_59.bodyIds = List.range' 2030 17 :=
  ⟨inBriefBlock_59_valid, rfl, rfl⟩

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
All four `R4_PASTORAL` anchor IDs lie strictly inside the cluster range `2030..2051`
with bounded provenance spans.
-/
theorem pastoral_anchors_valid_bounds :
    pastoralAnchor2030.node.cccId = 2030 ∧
    pastoralAnchor2033.node.cccId = 2033 ∧
    pastoralAnchor2038.node.cccId = 2038 ∧
    pastoralAnchor2046.node.cccId = 2046 ∧
    pastoralAnchor2030.span.spanEnd ≤ pastoralAnchor2030.node.charLength ∧
    pastoralAnchor2033.span.spanEnd ≤ pastoralAnchor2033.node.charLength ∧
    pastoralAnchor2038.span.spanEnd ≤ pastoralAnchor2038.node.charLength ∧
    pastoralAnchor2046.span.spanEnd ≤ pastoralAnchor2046.node.charLength := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (pastoralAnchor2030.span_bounded).2
  · exact (pastoralAnchor2033.span_bounded).2
  · exact (pastoralAnchor2038.span_bounded).2
  · exact (pastoralAnchor2046.span_bounded).2

/-! ### 2. Enumerations & Taxonomies (`CCC 2033..2043`) -/

/--
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
The five canonical precepts of the Church enumerated distinctly.
-/
inductive ChurchPreceptKind where
  | sundayAndHolyDayMass
  | annualConfession
  | easterEucharist
  | fastingAndAbstinence
  | materialSupportOfChurch
  deriving DecidableEq, Repr, BEq

/-- Complete duplicate-free list of the five precepts of the Church. -/
def allFivePrecepts : List ChurchPreceptKind :=
  [ .sundayAndHolyDayMass
  , .annualConfession
  , .easterEucharist
  , .fastingAndAbstinence
  , .materialSupportOfChurch ]

theorem allFivePrecepts_complete_and_card :
    allFivePrecepts.length = 5 ∧
    allFivePrecepts.Nodup ∧
    ∀ p : ChurchPreceptKind, p ∈ allFivePrecepts := by
  refine ⟨rfl, by decide, ?_⟩
  intro p
  cases p <;> simp [allFivePrecepts]

/-- Classification of each precept's primary sacramental or disciplinary orientation. -/
def ChurchPreceptKind.linksToSacrament : ChurchPreceptKind → Option SacramentKind
  | .sundayAndHolyDayMass => some .eucharist
  | .annualConfession => some .penance
  | .easterEucharist => some .eucharist
  | .fastingAndAbstinence => none
  | .materialSupportOfChurch => none

/--
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
Distinction between ordinary catechetical/universal teaching and infallible definition.
-/
inductive MagisterialExerciseMode where
  | ordinaryCatechesisAndPreaching
  | ordinaryUniversalMagisterium
  | infallibleCharismGuard
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
Distinguishing immutable divine/natural law from mutable ecclesial positive decrees.
-/
inductive NormOriginKind where
  | divineRevealedLaw
  | naturalMoralLaw
  | ecclesialPositiveLaw
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
Roles collaborating in teaching and applying Christian morality.
-/
inductive MoralCollaborationRole where
  | pastor
  | theologian
  | faithfulChristian
  | personOfGoodWill
  deriving DecidableEq, Repr, BEq

/-- Two-element community carrier for non-degenerate `Kernel.EcclesialCommunion` witnesses. -/
inductive EcclesialCommunityKind where
  | catholicFullCommunion
  | separatedEcclesialCommunity
  deriving DecidableEq, Repr, BEq

/-! ### 3. Spiritual Worship & Filial Sacramental Life (`CCC 2031, 2040`) -/

/--
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
Moral life as spiritual worship anchored in the Eucharistic sacrifice and liturgy.
-/
structure SpiritualWorshipProfile where
  liturgy : LiturgicalEconomy
  eucharist : EucharisticPresence
  moralLifeIsSpiritualWorship : Bool
  offersLivingSacrificeInChristBody : Bool
  communionWithEucharisticOffering : Bool
  liturgyUnitesPrayerTeachingGrace : Bool
  enlightensAndNourishesChristianActivity : Bool
  sourceAndSummitInEucharisticSacrifice : Bool

/-- Canonical validity predicate for `SpiritualWorshipProfile`. -/
def SpiritualWorshipProfile.isCanonical (w : SpiritualWorshipProfile) : Bool :=
  w.liturgy.isCanonical &&
  w.eucharist.isValidConsecration &&
  w.moralLifeIsSpiritualWorship &&
  w.offersLivingSacrificeInChristBody &&
  w.communionWithEucharisticOffering &&
  w.liturgyUnitesPrayerTeachingGrace &&
  w.enlightensAndNourishesChristianActivity &&
  w.sourceAndSummitInEucharisticSacrifice

/--
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
Filial spirit toward the Church flowering from baptismal grace, nourished daily by
Word, Eucharist, and reconciliation mercy.
-/
structure FilialEcclesialLife where
  penance : PenanceActConfig
  eucharist : EucharisticPresence
  baptismalGraceBegetsMembersInChrist : Bool
  filialSpiritFlowersNormallyFromBaptism : Bool
  motherlyMercyPrevailsOverSins : Bool
  mercyEspeciallyActiveInReconciliation : Bool
  dailyLiturgicalNourishmentWordAndEucharist : Bool

/-- Canonical validity predicate for `FilialEcclesialLife`. -/
def FilialEcclesialLife.isCanonical (f : FilialEcclesialLife) : Bool :=
  f.penance.isValidAbsolution &&
  f.eucharist.isValidConsecration &&
  f.baptismalGraceBegetsMembersInChrist &&
  f.filialSpiritFlowersNormallyFromBaptism &&
  f.motherlyMercyPrevailsOverSins &&
  f.mercyEspeciallyActiveInReconciliation &&
  f.dailyLiturgicalNourishmentWordAndEucharist

/-! ### 4. Moral Magisterium, Authority, & Infallibility (`CCC 2032, 2034, 2035, 2036`) -/

/--
@provenance ccc_id=2032 span=0..430 register=R3_DEONTIC
Church's apostolic mandate and universal right to announce moral and social principles
and judge human affairs when required by human rights or salvation of souls.
-/
structure MagisterialSocialMandate where
  pillarAndBulwarkOfTruth : Bool
  solemnApostolicCommandToAnnounceTruth : Bool
  rightAlwaysEverywhereToAnnounceMorals : Bool
  includesSocialOrderPrinciples : Bool
  rightToJudgeHumanAffairsWhenRequired : Bool
  triggerHumanPersonFundamentalRights : Bool
  triggerSalvationOfSouls : Bool

/-- Canonical check for `MagisterialSocialMandate`. -/
def MagisterialSocialMandate.isCanonical (m : MagisterialSocialMandate) : Bool :=
  m.pillarAndBulwarkOfTruth &&
  m.solemnApostolicCommandToAnnounceTruth &&
  m.rightAlwaysEverywhereToAnnounceMorals &&
  m.includesSocialOrderPrinciples &&
  m.rightToJudgeHumanAffairsWhenRequired &&
  m.triggerHumanPersonFundamentalRights &&
  m.triggerSalvationOfSouls

/--
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
Pope and bishops in communion as authentic teachers endowed with Christ's authority.
-/
structure AuthenticTeachersProfile where
  ecclesial : EcclesialCommunion
  popeAndBishopsEndowedWithChristAuthority : Bool
  preachFaithToBeBelievedAndPracticed : Bool
  ordinaryUniversalRequiresCommunionWithPope : Bool
  teachesTruthToBelieve : Bool
  teachesCharityToPractice : Bool
  teachesBeatitudeToHopeFor : Bool

/-- Canonical check for `AuthenticTeachersProfile`. -/
def AuthenticTeachersProfile.isCanonical (t : AuthenticTeachersProfile) : Bool :=
  t.ecclesial.isCanonical &&
  t.popeAndBishopsEndowedWithChristAuthority &&
  t.preachFaithToBeBelievedAndPracticed &&
  t.ordinaryUniversalRequiresCommunionWithPope &&
  t.teachesTruthToBelieve &&
  t.teachesCharityToPractice &&
  t.teachesBeatitudeToHopeFor

/--
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
Charism of infallibility extending to the deposit of Revelation and all doctrinal
elements (including morals) needed to preserve, expound, or observe saving truths.
-/
structure MagisterialInfallibility where
  DoctrinalElement : Type
  coreRevelationElement : DoctrinalElement
  necessaryMoralElement : DoctrinalElement
  mutableDisciplinaryElement : DoctrinalElement
  elementsDistinct :
    coreRevelationElement ≠ necessaryMoralElement ∧
    necessaryMoralElement ≠ mutableDisciplinaryElement ∧
    coreRevelationElement ≠ mutableDisciplinaryElement
  inDepositOfRevelation : DoctrinalElement → Prop
  requiredToPreserveExpoundOrObserveFaith : DoctrinalElement → Prop
  coveredByInfallibility : DoctrinalElement → Prop
  supremeParticipationInChristAuthority : Bool
  coreInDeposit : inDepositOfRevelation coreRevelationElement
  moralRequiredForFaith : requiredToPreserveExpoundOrObserveFaith necessaryMoralElement
  disciplineNotInDeposit : ¬ inDepositOfRevelation mutableDisciplinaryElement
  disciplineNotRequired : ¬ requiredToPreserveExpoundOrObserveFaith mutableDisciplinaryElement
  infallibilityMatchesDepositAndNecessity :
    ∀ d, coveredByInfallibility d ↔
      inDepositOfRevelation d ∨ requiredToPreserveExpoundOrObserveFaith d

/-- Canonical check for `MagisterialInfallibility`. -/
def MagisterialInfallibility.isCanonical (inf : MagisterialInfallibility) : Bool :=
  inf.supremeParticipationInChristAuthority

/-- Three-element doctrinal domain separating Revelation, necessary morals, and discipline. -/
inductive DoctrinalElementKind where
  | revealedDepositCore
  | necessaryMoralDoctrine
  | contingentDiscipline
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
Infallibility encompasses both revealed truths and indispensable moral doctrine while
excluding merely contingent disciplinary determinations.
-/
theorem infallibility_covers_moral_excludes_discipline (inf : MagisterialInfallibility) :
    inf.coveredByInfallibility inf.coreRevelationElement ∧
    inf.coveredByInfallibility inf.necessaryMoralElement ∧
    ¬ inf.coveredByInfallibility inf.mutableDisciplinaryElement := by
  refine ⟨?_, ?_, ?_⟩
  · exact (inf.infallibilityMatchesDepositAndNecessity _).mpr (Or.inl inf.coreInDeposit)
  · exact (inf.infallibilityMatchesDepositAndNecessity _).mpr (Or.inr inf.moralRequiredForFaith)
  · intro hcov
    rcases (inf.infallibilityMatchesDepositAndNecessity _).mp hcov with h1 | h2
    · exact inf.disciplineNotInDeposit h1
    · exact inf.disciplineNotRequired h2

/--
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
Magisterial authority over specific natural-law precepts required for salvation,
fulfilling the Church's prophetic office.
-/
structure NaturalLawMagisterium where
  lawHierarchy : LawHierarchy
  extendsToSpecificNaturalLawPrecepts : Bool
  observanceDemandedByCreator : Bool
  observanceNecessaryForSalvation : Bool
  exercisesPropheticOffice : Bool
  proclaimsHumanTruthAndVocationBeforeGod : Bool

/-- Canonical check for `NaturalLawMagisterium`. -/
def NaturalLawMagisterium.isCanonical (n : NaturalLawMagisterium) : Bool :=
  n.lawHierarchy.isCanonical &&
  n.extendsToSpecificNaturalLawPrecepts &&
  n.observanceDemandedByCreator &&
  n.observanceNecessaryForSalvation &&
  n.exercisesPropheticOffice &&
  n.proclaimsHumanTruthAndVocationBeforeGod

/-! ### 5. Faithful's Rights, Duties, & Conscience (`CCC 2037, 2039`) -/

/--
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
Correlation of instruction rights and obedience duties within the Church.
-/
structure FaithfulRightsAndDuties where
  godLawTaughtAsWayOfLifeAndTruth : Bool
  rightToInstructionInSavingPrecepts : Bool
  preceptsPurifyJudgmentAndWithGraceHealReason : Bool
  dutyToObserveLegitimateChurchDecrees : Bool
  disciplinaryNormsCallForDocilityInCharity : Bool
  normOriginRef : NormOriginKind → Bool
  distinguishesDivineFromDisciplinary : normOriginRef .divineRevealedLaw = true ∧
    normOriginRef .naturalMoralLaw = true ∧
    normOriginRef .ecclesialPositiveLaw = false

/-- Canonical check for `FaithfulRightsAndDuties`. -/
def FaithfulRightsAndDuties.isCanonical (fd : FaithfulRightsAndDuties) : Bool :=
  fd.godLawTaughtAsWayOfLifeAndTruth &&
  fd.rightToInstructionInSavingPrecepts &&
  fd.preceptsPurifyJudgmentAndWithGraceHealReason &&
  fd.dutyToObserveLegitimateChurchDecrees &&
  fd.disciplinaryNormsCallForDocilityInCharity

/--
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
Harmonious alignment of fraternal ministry, personal conscience, reason, moral law,
and Magisterial teaching.
-/
structure ConscienceAndMagisterium where
  preceptPolarity : MoralPreceptPolarity
  ministriesInFraternalServiceInLordsName : Bool
  conscienceAvoidsIndividualisticConfinement : Bool
  conscienceConsidersCommonGood : Bool
  accountsForNaturalAndRevealedMoralLaw : Bool
  accountsForChurchLawAndMagisterium : Bool
  conscienceNotOpposedToMoralLaw : Bool
  reasonNotOpposedToMagisterium : Bool

/-- Canonical check for `ConscienceAndMagisterium`. -/
def ConscienceAndMagisterium.isCanonical (cm : ConscienceAndMagisterium) : Bool :=
  cm.preceptPolarity.isCanonical &&
  cm.ministriesInFraternalServiceInLordsName &&
  cm.conscienceAvoidsIndividualisticConfinement &&
  cm.conscienceConsidersCommonGood &&
  cm.accountsForNaturalAndRevealedMoralLaw &&
  cm.accountsForChurchLawAndMagisterium &&
  cm.conscienceNotOpposedToMoralLaw &&
  cm.reasonNotOpposedToMagisterium

/-! ### 6. The Five Precepts of the Church (`CCC 2041, 2042, 2043`) -/

/--
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
General character of the Church's precepts as positive pastoral laws ensuring the
indispensable minimum bound to liturgical life.
-/
structure EcclesialPreceptsGeneral where
  normOrigin : NormOriginKind
  isPositivePastoralLaw : normOrigin = .ecclesialPositiveLaw
  setWithinMoralLifeNourishedByLiturgy : Bool
  decreedByPastoralAuthorities : Bool
  guaranteesNecessaryMinimumPrayerEffort : Bool
  supportsGrowthInLoveOfGodAndNeighbor : Bool

/-- Canonical check for `EcclesialPreceptsGeneral`. -/
def EcclesialPreceptsGeneral.isCanonical (pg : EcclesialPreceptsGeneral) : Bool :=
  pg.setWithinMoralLifeNourishedByLiturgy &&
  pg.decreedByPastoralAuthorities &&
  pg.guaranteesNecessaryMinimumPrayerEffort &&
  pg.supportsGrowthInLoveOfGodAndNeighbor

/--
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
First three precepts tied to Sunday/holy-day Eucharist, yearly Reconciliation, and
Easter Communion.
-/
structure SacramentalPreceptsTriad where
  sundayAndHolyDaysEucharist : Bool
  restFromWorksImpedingSanctification : Bool
  commemoratesResurrectionAndPrincipalFeasts : Bool
  confessSinsAtLeastYearly : Bool
  penancePreparesForEucharistAndContinuesBaptism : Bool
  receiveEucharistAtLeastInEasterSeason : Bool
  paschalFeastsAreOriginAndCenterOfLiturgy : Bool
  eucharistKind : SacramentKind
  penanceKind : SacramentKind
  eucharistIsCorrect : eucharistKind = .eucharist
  penanceIsCorrect : penanceKind = .penance

/-- Canonical check for `SacramentalPreceptsTriad`. -/
def SacramentalPreceptsTriad.isCanonical (st : SacramentalPreceptsTriad) : Bool :=
  st.sundayAndHolyDaysEucharist &&
  st.restFromWorksImpedingSanctification &&
  st.commemoratesResurrectionAndPrincipalFeasts &&
  st.confessSinsAtLeastYearly &&
  st.penancePreparesForEucharistAndContinuesBaptism &&
  st.receiveEucharistAtLeastInEasterSeason &&
  st.paschalFeastsAreOriginAndCenterOfLiturgy

/--
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
Both sacraments commanded in the first three precepts (`eucharist`, `penance`) are
repeatable and imprint no indelible character (`SacramentsExt`).
-/
theorem sacramental_precept_sacraments_repeatable (st : SacramentalPreceptsTriad) :
    st.eucharistKind.isRepeatable = true ∧
    st.penanceKind.isRepeatable = true ∧
    st.eucharistKind.hasCharacter = false ∧
    st.penanceKind.hasCharacter = false := by
  rw [st.eucharistIsCorrect, st.penanceIsCorrect]
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
Fourth and fifth precepts: fasting/abstinence ascesis and material support of the
Church according to one's capacity.
-/
structure AsceticAndSupportPrecepts where
  observeEstablishedFastingAndAbstinenceDays : Bool
  ascesisPreparesForLiturgicalFeasts : Bool
  fostersMasteryOfInstinctsAndFreedomOfHeart : Bool
  assistMaterialNeedsOfChurch : Bool
  proportionalToEachPersonsAbility : Bool

/-- Canonical check for `AsceticAndSupportPrecepts`. -/
def AsceticAndSupportPrecepts.isCanonical (ap : AsceticAndSupportPrecepts) : Bool :=
  ap.observeEstablishedFastingAndAbstinenceDays &&
  ap.ascesisPreparesForLiturgicalFeasts &&
  ap.fostersMasteryOfInstinctsAndFreedomOfHeart &&
  ap.assistMaterialNeedsOfChurch &&
  ap.proportionalToEachPersonsAbility

/--
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
Unified bundle of the five precepts of the Church with full cardinality witness.
-/
structure FiveChurchPrecepts where
  general : EcclesialPreceptsGeneral
  firstThree : SacramentalPreceptsTriad
  lastTwo : AsceticAndSupportPrecepts
  preceptList : List ChurchPreceptKind
  coversAllFive : preceptList = allFivePrecepts

/-- Canonical check for `FiveChurchPrecepts`. -/
def FiveChurchPrecepts.isCanonical (fp : FiveChurchPrecepts) : Bool :=
  fp.general.isCanonical &&
  fp.firstThree.isCanonical &&
  fp.lastTwo.isCanonical &&
  (fp.preceptList.length == 5)

/-! ### 7. Christian Witness & Ecclesial Edification (`CCC 2044, 2045`) -/

/--
@provenance ccc_id=2044 span=0..428 register=R3_DEONTIC
Fidelity of the baptized as essential witness authenticating Gospel proclamation.
-/
structure BaptizedWitnessMission where
  fidelityPrimordialForGospelProclamation : Bool
  messageAuthenticatedByLivedWitness : Bool
  goodWorksInSupernaturalSpiritDrawToFaith : Bool

/-- Canonical check for `BaptizedWitnessMission`. -/
def BaptizedWitnessMission.isCanonical (bw : BaptizedWitnessMission) : Bool :=
  bw.fidelityPrimordialForGospelProclamation &&
  bw.messageAuthenticatedByLivedWitness &&
  bw.goodWorksInSupernaturalSpiritDrawToFaith

/--
@provenance ccc_id=2045 span=0..411 register=R3_DEONTIC
Edification of the Body of Christ through steady moral lives and holiness of the faithful.
-/
structure BuildingUpBodyOfChrist where
  membersOfBodyWithChristAsHead : Bool
  steadyConvictionsAndMoralLivesBuildChurch : Bool
  churchGrowsThroughHolinessOfFaithful : Bool
  orderedToUnityOfFaithAndFullnessOfChrist : Bool

/-- Canonical check for `BuildingUpBodyOfChrist`. -/
def BuildingUpBodyOfChrist.isCanonical (bu : BuildingUpBodyOfChrist) : Bool :=
  bu.membersOfBodyWithChristAsHead &&
  bu.steadyConvictionsAndMoralLivesBuildChurch &&
  bu.churchGrowsThroughHolinessOfFaithful &&
  bu.orderedToUnityOfFaithAndFullnessOfChrist

/-! ### 8. Unified Cluster Record (`P3_15_ChurchMotherAndTeacher`, `CCC 2030..2046`) -/

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=2032 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2038 span=0..504 register=R4_PASTORAL
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2043 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2044 span=0..428 register=R3_DEONTIC
@provenance ccc_id=2045 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Complete Track A formalization of Article 3 body (`CCC 2030..2046`), connecting
`CreedExt`, `SacramentsExt`, `MoralLawExt`, and `Pastoral`.
-/
structure ChurchMotherAndTeacherArticle where
  vocationAnchor : EcclesialVocationAnchor
  vocationMatches2030 : vocationAnchor.sourceAnchor.anchor.node.cccId = 2030
  spiritualWorship : SpiritualWorshipProfile
  socialMandate : MagisterialSocialMandate
  catecheticalAnchor : CatecheticalTransmissionAnchor
  catechesisMatches2033 : catecheticalAnchor.anchor.node.cccId = 2033
  authenticTeachers : AuthenticTeachersProfile
  infallibility : MagisterialInfallibility
  naturalLawMagisterium : NaturalLawMagisterium
  rightsAndDuties : FaithfulRightsAndDuties
  collaborationAnchor : CollaborativeMoralAnchor
  collaborationMatches2038 : collaborationAnchor.sourceAnchor.anchor.node.cccId = 2038
  conscienceAndMagisterium : ConscienceAndMagisterium
  filialLife : FilialEcclesialLife
  fivePrecepts : FiveChurchPrecepts
  baptizedWitness : BaptizedWitnessMission
  buildingUpBody : BuildingUpBodyOfChrist
  kingdomAnchor : KingdomTemporalAnchor
  kingdomMatches2046 : kingdomAnchor.sourceAnchor.anchor.node.cccId = 2046
  beatitudeRef : BeatitudeTeleology
  virtueRef : VirtueHabit

/-- Canonical validity predicate for `ChurchMotherAndTeacherArticle`. -/
def ChurchMotherAndTeacherArticle.isCanonical (a : ChurchMotherAndTeacherArticle) : Bool :=
  a.vocationAnchor.isCanonical &&
  a.spiritualWorship.isCanonical &&
  a.socialMandate.isCanonical &&
  a.catecheticalAnchor.isCanonical &&
  a.authenticTeachers.isCanonical &&
  a.infallibility.isCanonical &&
  a.naturalLawMagisterium.isCanonical &&
  a.rightsAndDuties.isCanonical &&
  a.collaborationAnchor.isCanonical &&
  a.conscienceAndMagisterium.isCanonical &&
  a.filialLife.isCanonical &&
  a.fivePrecepts.isCanonical &&
  a.baptizedWitness.isCanonical &&
  a.buildingUpBody.isCanonical &&
  a.kingdomAnchor.isCanonical &&
  a.beatitudeRef.isCanonical &&
  a.virtueRef.isCanonical

/-! ### 9. Key Doctrinal Coherence Theorems -/

/--
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
Teaching authority combines Petrine/episcopal communion (`EcclesialCommunion`),
infallible guarding of indispensable moral doctrine, and distinct moral-law strata
(`LawHierarchy`).
-/
theorem magisterium_coherence_summary (a : ChurchMotherAndTeacherArticle)
    (hcan : a.isCanonical = true) :
    a.authenticTeachers.ecclesial.catholicChurch ≠
      a.authenticTeachers.ecclesial.separatedCommunity ∧
    a.infallibility.coveredByInfallibility a.infallibility.necessaryMoralElement ∧
    ¬ a.infallibility.coveredByInfallibility a.infallibility.mutableDisciplinaryElement ∧
    a.naturalLawMagisterium.lawHierarchy.naturalLaw ≠
      a.naturalLawMagisterium.lawHierarchy.newLaw := by
  have _ := hcan
  have hSub := subsistitIn_preserves_fullness_and_outside_elements a.authenticTeachers.ecclesial
  have hInf := infallibility_covers_moral_excludes_discipline a.infallibility
  exact ⟨hSub.2.2.2, hInf.2.1, hInf.2.2, a.naturalLawMagisterium.lawHierarchy.naturalNeNew⟩

/--
@provenance ccc_id=2037 span=0..452 register=R3_DEONTIC
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
Positive ecclesial precepts remain strictly distinct from divine and natural law,
while personal conscience avoids individualistic isolation and stays aligned with
moral law and Magisterial teaching.
-/
theorem precepts_and_conscience_coherence (a : ChurchMotherAndTeacherArticle)
    (hcan : a.isCanonical = true) :
    a.fivePrecepts.general.normOrigin ≠ .naturalMoralLaw ∧
    a.fivePrecepts.general.normOrigin ≠ .divineRevealedLaw ∧
    a.conscienceAndMagisterium.conscienceAvoidsIndividualisticConfinement = true ∧
    a.conscienceAndMagisterium.conscienceNotOpposedToMoralLaw = true ∧
    a.conscienceAndMagisterium.reasonNotOpposedToMagisterium = true := by
  simp only [ChurchMotherAndTeacherArticle.isCanonical, ConscienceAndMagisterium.isCanonical,
    Bool.and_eq_true] at hcan
  have horig := a.fivePrecepts.general.isPositivePastoralLaw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [horig]; intro h; cases h
  · rw [horig]; intro h; cases h
  · exact hcan.1.1.1.1.1.1.1.2.1.1.1.1.1.2
  · exact hcan.1.1.1.1.1.1.1.2.1.2
  · exact hcan.1.1.1.1.1.1.1.2.2

/--
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=2040 span=0..504 register=R2_SACRAMENTAL
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
Sacramental grounding of moral life: liturgy is Trinitarian, Eucharist is the source
and summit, and both Eucharist and Penance in the precepts are repeatable without
indelible character.
-/
theorem liturgical_sacramental_grounding (a : ChurchMotherAndTeacherArticle)
    (hcan : a.isCanonical = true) :
    a.spiritualWorship.moralLifeIsSpiritualWorship = true ∧
    a.spiritualWorship.sourceAndSummitInEucharisticSacrifice = true ∧
    a.filialLife.mercyEspeciallyActiveInReconciliation = true ∧
    a.fivePrecepts.firstThree.eucharistKind.isRepeatable = true ∧
    a.fivePrecepts.firstThree.penanceKind.isRepeatable = true := by
  simp only [ChurchMotherAndTeacherArticle.isCanonical, SpiritualWorshipProfile.isCanonical,
    FilialEcclesialLife.isCanonical, Bool.and_eq_true] at hcan
  have hrep := sacramental_precept_sacraments_repeatable a.fivePrecepts.firstThree
  exact ⟨hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.2,
         hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2,
         hcan.1.1.1.1.1.1.2.1.2,
         hrep.1, hrep.2.1⟩

/--
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
Moral precept polarity inherited in `ConscienceAndMagisterium` blocks proportionalist
excuses for any deliberate intrinsically disordered act.
-/
theorem conscience_magisterium_blocks_proportionalism (a : ChurchMotherAndTeacherArticle)
    (act : MoralAct) (hdelib : act.isDeliberate = true)
    (hdis : act.object.isIntrinsicallyDisordered = true) :
    a.conscienceAndMagisterium.preceptPolarity.negativeSample.bindsSemperEtProSemper = true ∧
    a.conscienceAndMagisterium.preceptPolarity.negativeSample.admitsNoProportionateException = true ∧
    act.evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism a.conscienceAndMagisterium.preceptPolarity act hdelib hdis

/-! ### 10. *In Brief* Block `B59` Entailments (`CCC 2047..2051`) -/

/--
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
*In Brief* summary `CCC 2047`: moral life as spiritual worship nourished by liturgy
and sacramental celebrations.
-/
structure InBrief2047Summary where
  moralLifeIsSpiritualWorship : Bool
  christianActivityNourishedByLiturgy : Bool
  christianActivityNourishedBySacraments : Bool

/--
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
@provenance ccc_id=2031 span=0..477 register=R2_SACRAMENTAL
Direct entailment of `CCC 2047` from body `CCC 2031` (zero extra bridge premises).
-/
theorem entail_ib2047_from_2031 (w : SpiritualWorshipProfile) (hcan : w.isCanonical = true) :
    ∃ s : InBrief2047Summary,
      s.moralLifeIsSpiritualWorship = true ∧
      s.christianActivityNourishedByLiturgy = true ∧
      s.christianActivityNourishedBySacraments = true := by
  simp only [SpiritualWorshipProfile.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨{ moralLifeIsSpiritualWorship := w.moralLifeIsSpiritualWorship
           christianActivityNourishedByLiturgy := w.liturgyUnitesPrayerTeachingGrace
           christianActivityNourishedBySacraments := w.enlightensAndNourishesChristianActivity },
         hcan.1.1.1.1.1.2, hcan.1.1.2, hcan.1.2⟩

/--
@provenance ccc_id=2048 span=0..108 register=R3_DEONTIC
*In Brief* summary `CCC 2048`: Church precepts govern moral and Christian life united
to and nourished by liturgy.
-/
structure InBrief2048Summary where
  preceptsConcernMoralAndChristianLife : Bool
  unitedWithAndNourishedByLiturgy : Bool

/--
@provenance ccc_id=2048 span=0..108 register=R3_DEONTIC
@provenance ccc_id=2041 span=0..342 register=R3_DEONTIC
Direct entailment of `CCC 2048` from body `CCC 2041`.
-/
theorem entail_ib2048_from_2041 (pg : EcclesialPreceptsGeneral) (hcan : pg.isCanonical = true) :
    ∃ s : InBrief2048Summary,
      s.preceptsConcernMoralAndChristianLife = true ∧
      s.unitedWithAndNourishedByLiturgy = true := by
  simp only [EcclesialPreceptsGeneral.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨{ preceptsConcernMoralAndChristianLife := pg.supportsGrowthInLoveOfGodAndNeighbor
           unitedWithAndNourishedByLiturgy := pg.setWithinMoralLifeNourishedByLiturgy },
         hcan.2, hcan.1.1.1⟩

/--
@provenance ccc_id=2049 span=0..207 register=R3_DEONTIC
*In Brief* summary `CCC 2049`: ordinary moral Magisterium of Pastors in catechesis
and preaching, grounded in the Decalogue valid for every person.
-/
structure InBrief2049Summary where
  ordinaryExerciseInCatechesisAndPreaching : Bool
  basedOnDecalogue : Bool
  decaloguePrinciplesValidForAllHumans : Bool

/--
@provenance ccc_id=2049 span=0..207 register=R3_DEONTIC
@provenance ccc_id=2033 span=0..630 register=R4_PASTORAL
Direct entailment of `CCC 2049` from body `CCC 2033`.
-/
theorem entail_ib2049_from_2033 (c : CatecheticalTransmissionAnchor)
    (hcan : c.isCanonical = true) :
    ∃ s : InBrief2049Summary,
      s.ordinaryExerciseInCatechesisAndPreaching = true ∧
      s.basedOnDecalogue = true ∧
      s.decaloguePrinciplesValidForAllHumans = true := by
  simp only [CatecheticalTransmissionAnchor.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨{ ordinaryExerciseInCatechesisAndPreaching := c.exercisedInCatechesisAndPreaching
           basedOnDecalogue := c.decalogueBasisAlongsideCreedAndPater
           decaloguePrinciplesValidForAllHumans := c.decaloguePrinciplesValidForAllHumans },
         hcan.1.1.1.1.1.1, hcan.1.2, hcan.2⟩

/--
@provenance ccc_id=2050 span=0..252 register=R3_DEONTIC
*In Brief* summary `CCC 2050`: Pope and bishops teach faith to be believed and lived
and pronounce on moral questions within natural law and reason.
-/
structure InBrief2050Summary where
  popeAndBishopsAreAuthenticTeachers : Bool
  preachFaithToBelieveAndApplyInMorals : Bool
  pronounceOnNaturalLawQuestions : Bool
  pronounceOnReasonMoralQuestions : Bool

/--
@provenance ccc_id=2050 span=0..252 register=R3_DEONTIC
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2036 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2039 span=0..630 register=R3_DEONTIC
Entailment of `CCC 2050` from `2034` and `2036`, surfacing an explicit bridge premise
(`hReasonBridge`) because `2050` adds the phrase "and reason" beyond `2036`'s focus
on specific natural-law precepts (linking to `2039`'s harmony of reason and law).
-/
theorem entail_ib2050_from_2034_2036
    (t : AuthenticTeachersProfile) (n : NaturalLawMagisterium)
    (ht : t.isCanonical = true) (hn : n.isCanonical = true)
    (naturalLawIncludesRationalMoralQuestions : Bool)
    (hReasonBridge : n.extendsToSpecificNaturalLawPrecepts = true →
      naturalLawIncludesRationalMoralQuestions = true) :
    ∃ s : InBrief2050Summary,
      s.popeAndBishopsAreAuthenticTeachers = true ∧
      s.preachFaithToBelieveAndApplyInMorals = true ∧
      s.pronounceOnNaturalLawQuestions = true ∧
      s.pronounceOnReasonMoralQuestions = true := by
  simp only [AuthenticTeachersProfile.isCanonical, Bool.and_eq_true] at ht
  simp only [NaturalLawMagisterium.isCanonical, Bool.and_eq_true] at hn
  have hnl : n.extendsToSpecificNaturalLawPrecepts = true := hn.1.1.1.1.2
  exact ⟨{ popeAndBishopsAreAuthenticTeachers := t.popeAndBishopsEndowedWithChristAuthority
           preachFaithToBelieveAndApplyInMorals := t.preachFaithToBeBelievedAndPracticed
           pronounceOnNaturalLawQuestions := n.extendsToSpecificNaturalLawPrecepts
           pronounceOnReasonMoralQuestions := naturalLawIncludesRationalMoralQuestions },
         ht.1.1.1.1.1.2, ht.1.1.1.1.2, hnl, hReasonBridge hnl⟩

/--
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
*In Brief* summary `CCC 2051`: infallibility of the Pastors' Magisterium covers all
doctrinal elements, including morals, required to preserve, expound, or observe
saving truths of faith.
-/
structure InBrief2051Summary (inf : MagisterialInfallibility) where
  appliesToPastoralMagisterium : Bool
  coversCoreRevelation : inf.coveredByInfallibility inf.coreRevelationElement
  coversNecessaryMorals : inf.coveredByInfallibility inf.necessaryMoralElement
  excludesContingentDiscipline : ¬ inf.coveredByInfallibility inf.mutableDisciplinaryElement

/--
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
Entailment of `CCC 2051` from `CCC 2035`, surfacing an explicit bridge premise
(`hPastorsBridge`) equating the unqualified Magisterium of `2035` with the Pastors'
Magisterium named in `2051`.
-/
theorem entail_ib2051_from_2035
    (inf : MagisterialInfallibility)
    (hcan : inf.isCanonical = true)
    (pastorsMagisteriumSharesInfallibility : Bool)
    (hPastorsBridge : inf.supremeParticipationInChristAuthority = true →
      pastorsMagisteriumSharesInfallibility = true) :
    ∃ s : InBrief2051Summary inf,
      s.appliesToPastoralMagisterium = true := by
  have hcov := infallibility_covers_moral_excludes_discipline inf
  have hsup : inf.supremeParticipationInChristAuthority = true := hcan
  exact ⟨{ appliesToPastoralMagisterium := pastorsMagisteriumSharesInfallibility
           coversCoreRevelation := hcov.1
           coversNecessaryMorals := hcov.2.1
           excludesContingentDiscipline := hcov.2.2 },
         hPastorsBridge hsup⟩

/--
@provenance ccc_id=2047 span=0..133 register=R2_SACRAMENTAL
@provenance ccc_id=2048 span=0..108 register=R3_DEONTIC
@provenance ccc_id=2049 span=0..207 register=R3_DEONTIC
@provenance ccc_id=2050 span=0..252 register=R3_DEONTIC
@provenance ccc_id=2051 span=0..208 register=R1_ONTOLOGY
Unified *In Brief* block `B59` derivation from a canonical `ChurchMotherAndTeacherArticle`
plus the two explicitly declared bridge hypotheses.
-/
theorem entail_all_blockB59 (a : ChurchMotherAndTeacherArticle)
    (hcan : a.isCanonical = true)
    (naturalLawIncludesRationalMoralQuestions : Bool)
    (hReasonBridge : a.naturalLawMagisterium.extendsToSpecificNaturalLawPrecepts = true →
      naturalLawIncludesRationalMoralQuestions = true)
    (pastorsMagisteriumSharesInfallibility : Bool)
    (hPastorsBridge : a.infallibility.supremeParticipationInChristAuthority = true →
      pastorsMagisteriumSharesInfallibility = true) :
    (∃ s : InBrief2047Summary, s.moralLifeIsSpiritualWorship = true) ∧
    (∃ s : InBrief2048Summary, s.unitedWithAndNourishedByLiturgy = true) ∧
    (∃ s : InBrief2049Summary, s.decaloguePrinciplesValidForAllHumans = true) ∧
    (∃ s : InBrief2050Summary, s.pronounceOnReasonMoralQuestions = true) ∧
    (∃ s : InBrief2051Summary a.infallibility, s.appliesToPastoralMagisterium = true) := by
  simp only [ChurchMotherAndTeacherArticle.isCanonical, Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hw⟩, _⟩, hcat⟩, ht⟩, hinf⟩, hn⟩, _⟩, _⟩, _⟩, _⟩, hfp⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simp only [FiveChurchPrecepts.isCanonical, Bool.and_eq_true] at hfp
  rcases entail_ib2047_from_2031 a.spiritualWorship hw with ⟨s47, hs47, _, _⟩
  rcases entail_ib2048_from_2041 a.fivePrecepts.general hfp.1.1.1 with ⟨s48, _, hs48⟩
  rcases entail_ib2049_from_2033 a.catecheticalAnchor hcat with ⟨s49, _, _, hs49⟩
  rcases entail_ib2050_from_2034_2036 a.authenticTeachers a.naturalLawMagisterium ht hn
    naturalLawIncludesRationalMoralQuestions hReasonBridge with ⟨s50, _, _, _, hs50⟩
  rcases entail_ib2051_from_2035 a.infallibility hinf
    pastorsMagisteriumSharesInfallibility hPastorsBridge with ⟨s51, hs51⟩
  exact ⟨⟨s47, hs47⟩, ⟨s48, hs48⟩, ⟨s49, hs49⟩, ⟨s50, hs50⟩, ⟨s51, hs51⟩⟩

/-! ### 11. Constructive Non-Degenerate Witness (`CCC 2030..2051`) -/

private def sampleCreator : CreatorDomain :=
  { label := "EternalCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def sampleEcclesial : EcclesialCommunion :=
  { Community := EcclesialCommunityKind
    catholicChurch := .catholicFullCommunion
    separatedCommunity := .separatedEcclesialCommunity
    marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
    foundation :=
      { builtOnTwelveApostles := true
        petrinePrimacyAndSuccession := true
        collegeOfBishopsInCommunionWithPeter := true
        preservesApostolicDepositOfFaith := true
        mysticalBodyAnimatedByHolySpirit := true }
    hasFullnessOfMeans := fun c => c = .catholicFullCommunion
    hasRealSanctifyingElements := fun _ => True
    inVisiblePetrineCommunion := fun c => c = .catholicFullCommunion
    catholicHasFullness := rfl
    catholicInPetrineCommunion := rfl
    fullnessImpliesElements := fun _ _ => trivial
    fullnessRequiresPetrineCommunion := fun _ h => h
    outsideElementsReal := trivial
    outsideLacksVisiblePetrineCommunion := by intro h; cases h
    elementsDerivePowerFromFullness := true
    includesSinnersWhileRemainingHoly := true
    universalNotMereFederationOfLocals := true
    invincibleIgnoranceSalvationNotForeclosed := true }

private inductive SampleAdExtraOp where
  | creation
  | sanctification
  deriving DecidableEq, Repr, BEq

private inductive SampleEucharisticSubstance where
  | breadAndWineSubstance
  | christBodyAndBloodSubstance
  deriving DecidableEq, Repr, BEq

private def sampleTrinityForChurch : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := SampleAdExtraOp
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
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def sampleLiturgicalEconomy : LiturgicalEconomy :=
  { trinitarian :=
      { trinity := sampleTrinityForChurch
        fatherSourceAndGoal := true
        christPriestlyAction := true
        paschalMysteryMadePresent := true
        opusOperatumEfficacy := true
        spiritAnamnesis := true
        spiritEpiclesis := true
        synergyWithChurchFaith := true }
    axes :=
      { celebratedByWholeChrist := true
        usesSensibleSignsAndSymbols := true
        integratesWordAndSacrament := true
        orderedToSundayAndLiturgicalYear := true
        anchoredInSacredPlaceOfAssembly := true }
    diversity :=
      { Rite := LiturgicalTraditionKind
        primaryRite := .romanLatin
        secondaryRite := .byzantine
        distinctRites := by intro h; cases h
        sharesOneApostolicFaith := fun _ => True
        preservesValidSacraments := fun _ => True
        recognizedByApostolicAuthority := fun _ => True
        primarySharesFaith := trivial
        secondarySharesFaith := trivial
        primaryValidSacraments := trivial
        secondaryValidSacraments := trivial
        adaptationSubordinateToTradition := true } }

private def sampleVoluntaryIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "ecclesialSacrament"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

private def sampleSacramentalBase (k : SacramentKind) (signLabel : String) : SacramentalConfig :=
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
    form := { kind := k, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention := { voluntary := sampleVoluntaryIntention, toDoWhatChurchDoes := true }
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

private def sampleEucharist : EucharisticPresence :=
  { baseConfig := sampleSacramentalBase .eucharist "wheatBreadAndGrapeWine"
    transubstantiation :=
      { Substance := SampleEucharisticSubstance
        Accidents := EucharisticSpecies
        priorSubstance := .breadAndWineSubstance
        consecratedSubstance := .christBodyAndBloodSubstance
        priorAccidents := .breadSpecies
        consecratedAccidents := .breadSpecies
        substanceChanged := by intro h; cases h
        accidentsPreserved := rfl
        presenceMode := .substantialTransubstantiation
        modeIsTransubstantiation := rfl
        bodyBloodSoulDivinityPresent := true
        wholeChristUnderEachSpecies := true
        persistsWhileSpeciesRemain := true }
    ministerInPersonaChristiCapitis := true
    wheatBreadUsed := true
    grapeWineUsed := true
    wordsOfInstitutionSpoken := true
    epiclesisInvoked := true
    sacramentalSacrificeRepresented := true
    recipientInStateOfGrace := true
    recipientConsciousOfGraveSin := false }

private def samplePenance : PenanceActConfig :=
  { baseConfig := sampleSacramentalBase .penance "penitentActs"
    penitentActs :=
      { contrition := .perfectContrition
        integralConfession := true
        firmPurposeOfAmendment := true
        willingnessForSatisfaction := true }
    wordsOfAbsolutionSpoken := true
    hasCanonicalFaculty := true
    inDangerOfDeath := false
    sacramentalSeal := true
    sealDisclosurePermitted := false }

private def sampleInfallibility : MagisterialInfallibility :=
  { DoctrinalElement := DoctrinalElementKind
    coreRevelationElement := .revealedDepositCore
    necessaryMoralElement := .necessaryMoralDoctrine
    mutableDisciplinaryElement := .contingentDiscipline
    elementsDistinct := ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    inDepositOfRevelation := fun d => d = .revealedDepositCore
    requiredToPreserveExpoundOrObserveFaith := fun d => d = .necessaryMoralDoctrine
    coveredByInfallibility := fun d =>
      d = .revealedDepositCore ∨ d = .necessaryMoralDoctrine
    supremeParticipationInChristAuthority := true
    coreInDeposit := rfl
    moralRequiredForFaith := rfl
    disciplineNotInDeposit := by intro h; cases h
    disciplineNotRequired := by intro h; cases h
    infallibilityMatchesDepositAndNecessity := fun _ => Iff.rfl }

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel
    eternalLaw := .eternalLaw
    naturalLaw := .naturalLaw
    oldLaw := .oldLaw
    newLaw := .newLaw
    eternalNeNatural := by intro h; cases h
    naturalNeOld := by intro h; cases h
    oldNeNew := by intro h; cases h
    eternalNeOld := by intro h; cases h
    eternalNeNew := by intro h; cases h
    naturalNeNew := by intro h; cases h
    naturalParticipatesInEternal := true
    naturalUniversalImmutable := true
    newLawFulfilsOldLaw := true
    newLawIsLawOfGraceAndCharity := true
    humanLawBindingIffConsistentWithNatural := true }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noFalseWitness"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "practiceMercy"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleBeatitude : BeatitudeTeleology :=
  { creator := sampleCreator
    ultimateEndKind := .beatificVisionGod
    End := BeatitudeEndKind
    godUltimateEnd := .beatificVisionGod
    createdGoodEnd := .finiteCreatedGood
    distinctEnds := by intro h; cases h
    satisfiesInfiniteDesire := fun e => e = .beatificVisionGod
    godAloneSatisfies := fun _ => Iff.rfl
    orderedToCharity := true
    transcendsEarthlyProsperity := true
    giftOfGraceNotSelfAchieved := true }

private def sampleVirtue : VirtueHabit :=
  { Virtue := SampleVirtueKind
    cardinalExemplar := .prudence
    theologicalExemplar := .charity
    distinctVirtueOrders := by intro h; cases h
    originOf := fun
      | .prudence => .acquiredByHumanEffort
      | .charity => .infusedByGod
    originCardinal := rfl
    originTheological := rfl
    isFirmHabitualDisposition := true
    prudenceGovernsOtherCardinals := true
    charityIsFormOfVirtues := true
    rootedInSupernaturalLife := sampleSupernaturalLife }

/--
@provenance ccc_id=2030 span=0..626 register=R4_PASTORAL
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
@provenance ccc_id=2046 span=0..263 register=R4_PASTORAL
Canonical inhabited model witness for `ChurchMotherAndTeacherArticle`.
-/
def canonicalChurchMotherAndTeacher : ChurchMotherAndTeacherArticle :=
  { vocationAnchor :=
      { sourceAnchor := scriptureAnchor2030
        inCommunionWithAllBaptized := true
        receivesWordAndChristLaw := true
        sustainedBySacramentalGrace := true
        maryAsHolinessModelAndSource := true
        discernedInAuthenticWitness := true
        celebratedInSanctoralCycle := true }
    vocationMatches2030 := rfl
    spiritualWorship :=
      { liturgy := sampleLiturgicalEconomy
        eucharist := sampleEucharist
        moralLifeIsSpiritualWorship := true
        offersLivingSacrificeInChristBody := true
        communionWithEucharisticOffering := true
        liturgyUnitesPrayerTeachingGrace := true
        enlightensAndNourishesChristianActivity := true
        sourceAndSummitInEucharisticSacrifice := true }
    socialMandate :=
      { pillarAndBulwarkOfTruth := true
        solemnApostolicCommandToAnnounceTruth := true
        rightAlwaysEverywhereToAnnounceMorals := true
        includesSocialOrderPrinciples := true
        rightToJudgeHumanAffairsWhenRequired := true
        triggerHumanPersonFundamentalRights := true
        triggerSalvationOfSouls := true }
    catecheticalAnchor :=
      { anchor := pastoralAnchor2033
        exercisedInCatechesisAndPreaching := true
        aidedByTheologiansAndSpiritualAuthors := true
        handedOnUnderPastoralVigilance := true
        depositContainsRulesCommandmentsVirtues := true
        proceedsFromFaithAnimatedByCharity := true
        decalogueBasisAlongsideCreedAndPater := true
        decaloguePrinciplesValidForAllHumans := true }
    catechesisMatches2033 := rfl
    authenticTeachers :=
      { ecclesial := sampleEcclesial
        popeAndBishopsEndowedWithChristAuthority := true
        preachFaithToBeBelievedAndPracticed := true
        ordinaryUniversalRequiresCommunionWithPope := true
        teachesTruthToBelieve := true
        teachesCharityToPractice := true
        teachesBeatitudeToHopeFor := true }
    infallibility := sampleInfallibility
    naturalLawMagisterium :=
      { lawHierarchy := sampleLawHierarchy
        extendsToSpecificNaturalLawPrecepts := true
        observanceDemandedByCreator := true
        observanceNecessaryForSalvation := true
        exercisesPropheticOffice := true
        proclaimsHumanTruthAndVocationBeforeGod := true }
    rightsAndDuties :=
      { godLawTaughtAsWayOfLifeAndTruth := true
        rightToInstructionInSavingPrecepts := true
        preceptsPurifyJudgmentAndWithGraceHealReason := true
        dutyToObserveLegitimateChurchDecrees := true
        disciplinaryNormsCallForDocilityInCharity := true
        normOriginRef := fun
          | .divineRevealedLaw => true
          | .naturalMoralLaw => true
          | .ecclesialPositiveLaw => false
        distinguishesDivineFromDisciplinary := ⟨rfl, rfl, rfl⟩ }
    collaborationAnchor :=
      { sourceAnchor := scriptureAnchor2038
        needsPastoralDedication := true
        needsTheologicalKnowledge := true
        needsContributionOfAllGoodWillPersons := true
        gospelPracticeGivesInChristExperience := true
        spiritCanEnlightenLearnedViaHumblest := true }
    collaborationMatches2038 := rfl
    conscienceAndMagisterium :=
      { preceptPolarity := samplePreceptPolarity
        ministriesInFraternalServiceInLordsName := true
        conscienceAvoidsIndividualisticConfinement := true
        conscienceConsidersCommonGood := true
        accountsForNaturalAndRevealedMoralLaw := true
        accountsForChurchLawAndMagisterium := true
        conscienceNotOpposedToMoralLaw := true
        reasonNotOpposedToMagisterium := true }
    filialLife :=
      { penance := samplePenance
        eucharist := sampleEucharist
        baptismalGraceBegetsMembersInChrist := true
        filialSpiritFlowersNormallyFromBaptism := true
        motherlyMercyPrevailsOverSins := true
        mercyEspeciallyActiveInReconciliation := true
        dailyLiturgicalNourishmentWordAndEucharist := true }
    fivePrecepts :=
      { general :=
          { normOrigin := .ecclesialPositiveLaw
            isPositivePastoralLaw := rfl
            setWithinMoralLifeNourishedByLiturgy := true
            decreedByPastoralAuthorities := true
            guaranteesNecessaryMinimumPrayerEffort := true
            supportsGrowthInLoveOfGodAndNeighbor := true }
        firstThree :=
          { sundayAndHolyDaysEucharist := true
            restFromWorksImpedingSanctification := true
            commemoratesResurrectionAndPrincipalFeasts := true
            confessSinsAtLeastYearly := true
            penancePreparesForEucharistAndContinuesBaptism := true
            receiveEucharistAtLeastInEasterSeason := true
            paschalFeastsAreOriginAndCenterOfLiturgy := true
            eucharistKind := .eucharist
            penanceKind := .penance
            eucharistIsCorrect := rfl
            penanceIsCorrect := rfl }
        lastTwo :=
          { observeEstablishedFastingAndAbstinenceDays := true
            ascesisPreparesForLiturgicalFeasts := true
            fostersMasteryOfInstinctsAndFreedomOfHeart := true
            assistMaterialNeedsOfChurch := true
            proportionalToEachPersonsAbility := true }
        preceptList := allFivePrecepts
        coversAllFive := rfl }
    baptizedWitness :=
      { fidelityPrimordialForGospelProclamation := true
        messageAuthenticatedByLivedWitness := true
        goodWorksInSupernaturalSpiritDrawToFaith := true }
    buildingUpBody :=
      { membersOfBodyWithChristAsHead := true
        steadyConvictionsAndMoralLivesBuildChurch := true
        churchGrowsThroughHolinessOfFaithful := true
        orderedToUnityOfFaithAndFullnessOfChrist := true }
    kingdomAnchor :=
      { sourceAnchor := liturgicalAnchor2046
        livingWithMindOfChrist := true
        hastensKingdomOfJusticeLovePeace := true
        doesNotAbandonEarthlyTasks := true
        fulfillsTasksWithUprightnessPatienceLove := true }
    kingdomMatches2046 := rfl
    beatitudeRef := sampleBeatitude
    virtueRef := sampleVirtue }

/--
@provenance ccc_id=2034 span=0..399 register=R3_DEONTIC
@provenance ccc_id=2035 span=0..341 register=R1_ONTOLOGY
@provenance ccc_id=2042 span=0..1019 register=R2_SACRAMENTAL
Non-degenerate satisfiability theorem witnessing distinct communities, distinct
doctrinal strata, distinct moral law levels, distinct precept polarities, and all
five precepts distinct.
-/
theorem churchMotherAndTeacher_satisfiable :
    ∃ a : ChurchMotherAndTeacherArticle,
      a.isCanonical = true ∧
      a.authenticTeachers.ecclesial.catholicChurch ≠
        a.authenticTeachers.ecclesial.separatedCommunity ∧
      a.infallibility.necessaryMoralElement ≠ a.infallibility.mutableDisciplinaryElement ∧
      a.naturalLawMagisterium.lawHierarchy.naturalLaw ≠
        a.naturalLawMagisterium.lawHierarchy.newLaw ∧
      a.conscienceAndMagisterium.preceptPolarity.negativeSample.polarity ≠
        a.conscienceAndMagisterium.preceptPolarity.positiveSample.polarity ∧
      a.fivePrecepts.preceptList.length = 5 :=
  ⟨canonicalChurchMotherAndTeacher, rfl,
   (subsistitIn_preserves_fullness_and_outside_elements sampleEcclesial).2.2.2,
   sampleInfallibility.elementsDistinct.2.1,
   sampleLawHierarchy.naturalNeNew,
   samplePreceptPolarity.distinctPolarities,
   rfl⟩

end FormalCCC.BlindA.Pillar3.ChurchMotherAndTeacher
