import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster `P3_13_MoralLaw`
(`CCC 1949..1986`, 38 paragraphs: `17` `R1_ONTOLOGY`, `0` `R2_SACRAMENTAL`,
`18` `R3_DEONTIC`, `3` `R4_PASTORAL`; *In Brief* block `B57`: `1975..1986`):
- Chapter 3 introduction on salvation via law and grace: `CCC 1949`
- Moral law foundations, eternal source, and Christic unity: `CCC 1950..1953`
- Natural moral law (participation, universality, immutability, civil basis): `CCC 1954..1960`
- Old Law (covenant revelation, Decalogue, Pauline disclosure, pedagogy): `CCC 1961..1964`
- New Law / Gospel Law (interior Spirit-grace, Beatitudes, Sermon, counsels): `CCC 1965..1974`
- *In Brief* block `B57` entailments (`CCC 1975..1986`) with explicit bridge hypotheses

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`. All `R4_PASTORAL` paragraphs (`1964`, `1967`, `1982`) are
anchored structurally through `Kernel.Pastoral` without vacuous `True` theorems.
-/

namespace FormalCCC.BlindA.Pillar3.MoralLaw

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural, Pastoral, and Block `B57` Anchors (`CCC 1964, 1967, 1982`) -/

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 1964` from `FormalCCC.Structure.p3Chunk05`.
-/
def node1964 : ParagraphNode := p3Chunk05[23]'(by decide)

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 1967` from `FormalCCC.Structure.p3Chunk05`.
-/
def node1967 : ParagraphNode := p3Chunk05[26]'(by decide)

/--
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 1982` from `FormalCCC.Structure.p3Chunk05`.
-/
def node1982 : ParagraphNode := p3Chunk05[41]'(by decide)

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 1964` (Old Law as preparatory pedagogy,
prophetic witness, and typology fulfilled in Christ) to corpus metadata.
-/
def pastoralAnchor1964 : PastoralAnchor :=
  { node := node1964
    span := { cccId := 1964, spanStart := 0, spanEnd := 1091, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 1967` (Beatitudinal horizon elevating divine
promises toward heaven for humble, receptive believers) to corpus metadata.
-/
def pastoralAnchor1967 : PastoralAnchor :=
  { node := node1967
    span := { cccId := 1967, spanStart := 0, spanEnd := 435, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
Scripture-linked anchor for `CCC 1967` verifying its biblical citation metadata
(footnote 21, `.SCRIPTURE`) and receptive posture of faith.
-/
def scriptureAnchor1967 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1967
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Verified `PastoralAnchor` binding *In Brief* summary `CCC 1982` (Old Law orienting
toward the Gospel) to corpus metadata.
-/
def pastoralAnchor1982 : PastoralAnchor :=
  { node := node1982
    span := { cccId := 1982, spanStart := 0, spanEnd := 44, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Non-vacuous pedagogical anchor capturing the prophetic and typological structure
of `CCC 1964` without forcing a mismatching water/liturgy figure constructor.
-/
structure OldLawPedagogyAnchor where
  anchor : PastoralAnchor
  fulfillmentCccIds : List Nat
  fulfillmentIdsValid : fulfillmentCccIds.all validParagraphId = true
  preparesGospelLiberation : Bool
  suppliesTypesAndSymbols : Bool
  completedByWisdomAndProphets : Bool
  oldRegimenHadCharityLongers : Bool
  newRegimenStillHasCarnalFear : Bool
  oldLawDidNotBestowHolySpirit : Bool

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
Canonical pedagogical anchor instance for `CCC 1964` pointing to its fulfillment
paragraphs `1965..1968`.
-/
def oldLawPedagogyAnchor1964 : OldLawPedagogyAnchor :=
  { anchor := pastoralAnchor1964
    fulfillmentCccIds := [1965, 1966, 1967, 1968]
    fulfillmentIdsValid := by decide
    preparesGospelLiberation := true
    suppliesTypesAndSymbols := true
    completedByWisdomAndProphets := true
    oldRegimenHadCharityLongers := true
    newRegimenStillHasCarnalFear := true
    oldLawDidNotBestowHolySpirit := true }

/-- Canonical check on `OldLawPedagogyAnchor`. -/
def OldLawPedagogyAnchor.isCanonical (a : OldLawPedagogyAnchor) : Bool :=
  a.fulfillmentCccIds.all validParagraphId &&
  a.preparesGospelLiberation &&
  a.suppliesTypesAndSymbols &&
  a.completedByWisdomAndProphets &&
  a.oldRegimenHadCharityLongers &&
  a.newRegimenStillHasCarnalFear &&
  a.oldLawDidNotBestowHolySpirit

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
All three `R4_PASTORAL` paragraphs carry distinct IDs, exact byte bounds, valid
cross-references, scriptural anchoring on `1967`, fulfillment links on `1964`,
and alignment with `inBriefBlock_57` (noting `1949` precedes `B57`'s body range).
-/
theorem pastoral_anchors_and_b57_verified :
    pastoralAnchor1964.node.cccId = 1964 ∧
    pastoralAnchor1967.node.cccId = 1967 ∧
    pastoralAnchor1982.node.cccId = 1982 ∧
    pastoralAnchor1964.node.cccId ≠ pastoralAnchor1967.node.cccId ∧
    pastoralAnchor1967.node.cccId ≠ pastoralAnchor1982.node.cccId ∧
    pastoralAnchor1964.node.cccId ≠ pastoralAnchor1982.node.cccId ∧
    pastoralAnchor1964.span.spanEnd = 1091 ∧
    pastoralAnchor1967.span.spanEnd = 435 ∧
    pastoralAnchor1982.span.spanEnd = 44 ∧
    pastoralAnchor1964.node.marginCrossRefs = [122, 1828] ∧
    pastoralAnchor1967.node.marginCrossRefs = [577] ∧
    pastoralAnchor1982.node.marginCrossRefs = [] ∧
    scriptureAnchor1967.hasLiturgicalOrScripturalSource = rfl ∧
    oldLawPedagogyAnchor1964.isCanonical = true ∧
    blockValid inBriefBlock_57 = true ∧
    inBriefBlock_57.inBriefIds.length = 12 ∧
    inBriefBlock_57.bodyIds.length = 25 ∧
    1949 ∉ inBriefBlock_57.bodyIds := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;> decide

/-- Slice of all 38 `ParagraphNode` records covering `CCC 1949..1986`. -/
def clusterNodes : List ParagraphNode :=
  (p3Chunk05.drop 8).take 38

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Verifies that `clusterNodes` spans exactly `CCC 1949..1986` (`38` nodes) with exact
register breakdown `17` `R1_ONTOLOGY`, `0` `R2_SACRAMENTAL`, `18` `R3_DEONTIC`,
and `3` `R4_PASTORAL`.
-/
theorem cluster_nodes_register_counts :
    clusterNodes.length = 38 ∧
    (clusterNodes.filter (fun n => n.primaryRegister == .R1_ONTOLOGY)).length = 17 ∧
    (clusterNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).length = 0 ∧
    (clusterNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).length = 18 ∧
    (clusterNodes.filter (fun n => n.primaryRegister == .R4_PASTORAL)).length = 3 := by
  decide

/-! ### 2. Taxonomies & `Kernel.MoralLawExt` Ordering Properties -/

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
Six interrelated expressions of moral law listed in `CCC 1952`: eternal, natural,
Old revealed, New Gospel, civil positive, and ecclesiastical positive law.
-/
inductive LawExpressionKind where
  | eternal
  | natural
  | oldRevealed
  | newGospel
  | civilPositive
  | ecclesiasticalPositive
  deriving DecidableEq, Repr, BEq

/-- Complete enumeration of the six moral law expressions. -/
def allLawExpressions : List LawExpressionKind :=
  [.eternal, .natural, .oldRevealed, .newGospel, .civilPositive, .ecclesiasticalPositive]

/-- Maps the four foundational law expressions into `Kernel.MoralLawLevel`. -/
def LawExpressionKind.toKernelLawLevel? : LawExpressionKind → Option MoralLawLevel
  | .eternal => some .eternalLaw
  | .natural => some .naturalLaw
  | .oldRevealed => some .oldLaw
  | .newGospel => some .newLaw
  | .civilPositive => none
  | .ecclesiasticalPositive => none

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
All six expressions of moral law are pairwise distinct and total six entries.
-/
theorem allLawExpressions_complete_and_nodup :
    allLawExpressions.length = 6 ∧ allLawExpressions.Nodup := by
  decide

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
Exactly four foundational expressions map into `Kernel.MoralLawLevel`, while civil
and ecclesiastical positive statutes stand outside the four foundational strata.
-/
theorem law_expression_kernel_partition :
    (allLawExpressions.filter (fun k => k.toKernelLawLevel?.isSome)).length = 4 ∧
    (allLawExpressions.filter (fun k => k.toKernelLawLevel?.isNone)).length = 2 ∧
    LawExpressionKind.civilPositive.toKernelLawLevel? = none ∧
    LawExpressionKind.ecclesiasticalPositive.toKernelLawLevel? = none := by
  decide

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
`MoralLawLevel.isHigherOrEqual` forms a total order: `oldLaw < naturalLaw < newLaw < eternalLaw`.
-/
theorem moralLawLevel_order_properties :
    (∀ a : MoralLawLevel, a.isHigherOrEqual a = true) ∧
    (∀ a b : MoralLawLevel, a.isHigherOrEqual b = true → b.isHigherOrEqual a = true → a = b) ∧
    (∀ a b c : MoralLawLevel,
      a.isHigherOrEqual b = true → b.isHigherOrEqual c = true → a.isHigherOrEqual c = true) ∧
    MoralLawLevel.eternalLaw.isHigherOrEqual .newLaw = true ∧
    MoralLawLevel.newLaw.isHigherOrEqual .naturalLaw = true ∧
    MoralLawLevel.naturalLaw.isHigherOrEqual .oldLaw = true ∧
    MoralLawLevel.oldLaw.isHigherOrEqual .naturalLaw = false ∧
    MoralLawLevel.naturalLaw.isHigherOrEqual .newLaw = false ∧
    MoralLawLevel.newLaw.isHigherOrEqual .eternalLaw = false := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a; cases a <;> rfl
  · intro a b hab hba; cases a <;> cases b <;> simp_all [MoralLawLevel.isHigherOrEqual]
  · intro a b c hab hbc; cases a <;> cases b <;> cases c <;> simp_all [MoralLawLevel.isHigherOrEqual]

/--
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
Two modes by which civil legislation derives from natural law.
-/
inductive CivilLawDerivationMode where
  | conclusionByReflection
  | positiveJuridicalAddition
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
Three classic acts of religion practiced under the New Law toward the hidden Father.
-/
inductive ReligiousActKind where
  | almsgiving
  | prayer
  | fasting
  deriving DecidableEq, Repr, BEq

/-- Complete enumeration of the three acts of religion in `CCC 1969`. -/
def allReligiousActs : List ReligiousActKind :=
  [.almsgiving, .prayer, .fasting]

/--
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
All three acts of religion are pairwise distinct.
-/
theorem three_religious_acts_nodup :
    allReligiousActs.length = 3 ∧ allReligiousActs.Nodup := by
  decide

/--
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1985 span=0..63 register=R1_ONTOLOGY
The triple designation of the New Law as law of love, law of grace, and law of freedom.
-/
inductive NewLawDesignation where
  | lawOfLove
  | lawOfGrace
  | lawOfFreedom
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
All three designations of the New Law remain pairwise distinct.
-/
theorem newLaw_designations_distinct :
    NewLawDesignation.lawOfLove ≠ .lawOfGrace ∧
    NewLawDesignation.lawOfGrace ≠ .lawOfFreedom ∧
    NewLawDesignation.lawOfLove ≠ .lawOfFreedom := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
Distinction between Gospel precepts and evangelical counsels measured relative to charity.
-/
inductive GospelNormKind where
  | precept
  | evangelicalCounsel
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
Role classification showing what each Gospel norm kind removes relative to charity.
-/
def GospelNormKind.obstacleRemoved : GospelNormKind → String
  | .precept => "incompatibleWithCharity"
  | .evangelicalCounsel => "hinderingGrowthOfCharity"

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
Precepts and evangelical counsels remain distinct in kind and operational aim.
-/
theorem precept_vs_counsel_distinct :
    GospelNormKind.precept ≠ .evangelicalCounsel ∧
    GospelNormKind.precept.obstacleRemoved ≠ GospelNormKind.evangelicalCounsel.obstacleRemoved := by
  constructor
  · intro h; cases h
  · decide

/-! ### 3. Paragraph-by-Paragraph Doctrinal Structures (`CCC 1949..1974`) -/

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
Foundations of moral law (`CCC 1949..1953`): beatitude call wounded by sin,
paternal pedagogy, rational ordinance rooted in eternal wisdom, interrelated law
strata, and fullness/unity realized in Christ.
-/
structure MoralLawFoundation where
  /-- `CCC 1949`: wounded humanity requires guiding law and sustaining grace in Christ. -/
  calledToBeatitudeWoundedBySin : Bool
  needsSalvationViaLawAndGraceInChrist : Bool
  /-- `CCC 1950`: divine Wisdom gives paternal instruction prescribing good and barring evil. -/
  isWorkOfDivineWisdom : Bool
  isPaternalPedagogy : Bool
  prescribesPathsToBeatitude : Bool
  proscribesWaysOfEvil : Bool
  firmPreceptsAndLovablePromises : Bool
  /-- `CCC 1951`: rule of conduct for common good from competent authority. -/
  ruleOfConductForCommonGood : Bool
  enactedByCompetentAuthority : Bool
  presupposesCreatedRationalOrder : Bool
  rootedInEternalLawTruth : Bool
  reasonParticipatesInProvidence : Bool
  uniqueRationalAnimalCapableOfLaw : Bool
  /-- `CCC 1952`: six interrelated expressions spanning eternal through ecclesial law. -/
  expressions : List LawExpressionKind
  expressionsCoverAllSix : expressions.length = 6 ∧ expressions.Nodup
  /-- `CCC 1953`: Jesus Christ embodies, fulfills, and bestows God's justice as law's end. -/
  christIsFullnessAndUnityOfLaw : Bool
  christIsWayOfPerfection : Bool
  christAloneTeachesAndBestowsJustice : Bool

/-- Canonical check for `MoralLawFoundation`. -/
def MoralLawFoundation.isCanonical (f : MoralLawFoundation) : Bool :=
  f.calledToBeatitudeWoundedBySin &&
  f.needsSalvationViaLawAndGraceInChrist &&
  f.isWorkOfDivineWisdom &&
  f.isPaternalPedagogy &&
  f.prescribesPathsToBeatitude &&
  f.proscribesWaysOfEvil &&
  f.firmPreceptsAndLovablePromises &&
  f.ruleOfConductForCommonGood &&
  f.enactedByCompetentAuthority &&
  f.presupposesCreatedRationalOrder &&
  f.rootedInEternalLawTruth &&
  f.reasonParticipatesInProvidence &&
  f.uniqueRationalAnimalCapableOfLaw &&
  f.christIsFullnessAndUnityOfLaw &&
  f.christIsWayOfPerfection &&
  f.christAloneTeachesAndBestowsJustice

/--
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
The natural moral law (`CCC 1954..1960`): participation in divine wisdom, rational
light inscribed in human nature, universal rights-grounding authority, contextual
application, historical permanence, threefold foundational role, and need for
grace/revelation under sin.
-/
structure NaturalMoralLawSystem where
  /-- `CCC 1954`: participation in Creator's wisdom enabling discernment of good and truth. -/
  participatesInCreatorWisdomGoodness : Bool
  grantsMasteryAndSelfGovernance : Bool
  discernsGoodEvilAndTruthLie : Bool
  humanReasonInterpretsHigherReason : Bool
  /-- `CCC 1955`: desire for God, equal dignity of others, Decalogue summary, rational nature. -/
  hingesOnDesireForGodAndEqualOther : Bool
  principalPreceptsInDecalogue : Bool
  belongsToHumanRationalNature : Bool
  lightOfUnderstandingGivenAtCreation : Bool
  /-- `CCC 1956`: universal authority grounding dignity, basic rights, and duties. -/
  universalAcrossAllPersons : Bool
  expressesDignityAndGroundsRightsDuties : Bool
  cannotBeReplacedOrAbrogated : Bool
  /-- `CCC 1957`: varied contextual application preserving shared binding principles. -/
  applicationVariesByContext : Bool
  retainsCommonBindingPrinciples : Bool
  /-- `CCC 1958`: immutable permanence surviving ideological flux and denial. -/
  immutableAcrossHistory : Bool
  rulesRemainSubstantiallyValid : Bool
  cannotBeEffacedFromHeart : Bool
  /-- `CCC 1959`: foundation for moral norms, human community, and civil legislation. -/
  groundsMoralRules : Bool
  groundsHumanCommunity : Bool
  groundsCivilLaw : Bool
  civilDerivationModes : List CivilLawDerivationMode
  civilModesCoverBoth :
    .conclusionByReflection ∈ civilDerivationModes ∧
    .positiveJuridicalAddition ∈ civilDerivationModes
  /-- `CCC 1960`: post-fall epistemic limits require grace and revelation for certainty. -/
  notAlwaysPerceivedClearly : Bool
  sinfulHumanNeedsGraceAndRevelation : Bool
  preparesGroundForRevealedLaw : Bool

/-- Canonical check for `NaturalMoralLawSystem`. -/
def NaturalMoralLawSystem.isCanonical (n : NaturalMoralLawSystem) : Bool :=
  n.participatesInCreatorWisdomGoodness &&
  n.grantsMasteryAndSelfGovernance &&
  n.discernsGoodEvilAndTruthLie &&
  n.humanReasonInterpretsHigherReason &&
  n.hingesOnDesireForGodAndEqualOther &&
  n.principalPreceptsInDecalogue &&
  n.belongsToHumanRationalNature &&
  n.lightOfUnderstandingGivenAtCreation &&
  n.universalAcrossAllPersons &&
  n.expressesDignityAndGroundsRightsDuties &&
  n.cannotBeReplacedOrAbrogated &&
  n.applicationVariesByContext &&
  n.retainsCommonBindingPrinciples &&
  n.immutableAcrossHistory &&
  n.rulesRemainSubstantiallyValid &&
  n.cannotBeEffacedFromHeart &&
  n.groundsMoralRules &&
  n.groundsHumanCommunity &&
  n.groundsCivilLaw &&
  n.notAlwaysPerceivedClearly &&
  n.sinfulHumanNeedsGraceAndRevelation &&
  n.preparesGroundForRevealedLaw

/--
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
The Old Law (`CCC 1961..1964`): election of Israel and covenant authentication of
rational truths, Decalogue summary, holiness/bondage tension disclosing sin without
bestowing Spirit-grace, and pastoral-pedagogical orientation toward Christ.
-/
structure OldLawSystem where
  /-- `CCC 1961`: covenantal revelation to Israel preparing Christ's advent. -/
  godChoseIsraelPreparingChrist : Bool
  containsNaturallyAccessibleTruths : Bool
  authenticatedWithinSalvationCovenant : Bool
  /-- `CCC 1962`: first stage of revealed law summarized by the Ten Commandments. -/
  isFirstStageOfRevealedLaw : Bool
  summedUpInDecalogue : Bool
  protectsLoveOfGodAndNeighbor : Bool
  inscribedWhatHeartsFailedToRead : Bool
  /-- `CCC 1963`: holy, spiritual, good, yet incomplete tutor exposing sin without Spirit-grace. -/
  isHolySpiritualGoodYetImperfect : Bool
  showsDutyWithoutGivingSpiritGrace : Bool
  cannotRemoveSinRemainsBondage : Bool
  disclosesConcupiscence : Bool
  disposesTowardConversionAndFaith : Bool
  enduringTeachingLikeGodsWord : Bool
  /-- `CCC 1964`: verified non-vacuous pastoral/pedagogical anchor. -/
  pedagogyAnchor : OldLawPedagogyAnchor
  anchorMatches1964 : pedagogyAnchor.anchor.node.cccId = 1964

/-- Canonical check for `OldLawSystem`. -/
def OldLawSystem.isCanonical (o : OldLawSystem) : Bool :=
  o.godChoseIsraelPreparingChrist &&
  o.containsNaturallyAccessibleTruths &&
  o.authenticatedWithinSalvationCovenant &&
  o.isFirstStageOfRevealedLaw &&
  o.summedUpInDecalogue &&
  o.protectsLoveOfGodAndNeighbor &&
  o.inscribedWhatHeartsFailedToRead &&
  o.isHolySpiritualGoodYetImperfect &&
  o.showsDutyWithoutGivingSpiritGrace &&
  o.cannotRemoveSinRemainsBondage &&
  o.disclosesConcupiscence &&
  o.disposesTowardConversionAndFaith &&
  o.enduringTeachingLikeGodsWord &&
  o.pedagogyAnchor.isCanonical

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
@provenance ccc_id=1971 span=0..745 register=R3_DEONTIC
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
The New Law or Law of the Gospel (`CCC 1965..1974`): interior law of Spirit-grace
working through charity, Sermon on the Mount and Beatitudes, heart reformation,
acts of religion, Golden Rule and new commandment, apostolic catechesis, triple
title (love, grace, freedom), and precepts alongside evangelical counsels.
-/
structure NewLawSystem where
  /-- `CCC 1965`: earthly perfection of natural and revealed divine law inside the heart. -/
  isPerfectionOfDivineLawOnEarth : Bool
  workOfChristAndHolySpirit : Bool
  expressedInSermonOnMount : Bool
  interiorLawWrittenOnHearts : Bool
  /-- `CCC 1966`: grace of the Holy Spirit received through faith and conveyed by sacraments. -/
  graceOfSpiritViaFaithInChrist : Bool
  operatesThroughCharity : Bool
  sermonTeachesConduct : Bool
  sacramentsCommunicateGrace : Bool
  /-- `CCC 1967`: scripture-linked pastoral anchor for Beatitudinal fulfillment. -/
  beatitudesAnchor : LiturgicalPrayerAnchor
  anchorMatches1967 : beatitudesAnchor.anchor.node.cccId = 1967
  fulfillsAndSurpassesOldLaw : Bool
  beatitudesOrientPromisesToKingdom : Bool
  /-- `CCC 1968`: Sermon unfolds latent Old Law truth by reforming the interior heart. -/
  doesNotAbolishOldMoralPrecepts : Bool
  reformsHeartRootOfHumanActs : Bool
  formsFaithHopeCharityAndVirtues : Bool
  callsToMercyAndEnemyForgiveness : Bool
  /-- `CCC 1969`: acts of religion aimed at hidden Father, rejecting public display. -/
  religiousActs : List ReligiousActKind
  religiousActsComplete : religiousActs.length = 3 ∧ religiousActs.Nodup
  directedToHiddenFatherNotDisplay : Bool
  modelPrayerIsOurFather : Bool
  /-- `CCC 1970`: decisive two-ways choice, Golden Rule, and Christ's new commandment. -/
  requiresDecisiveTwoWaysChoice : Bool
  summedInGoldenRule : Bool
  containedInNewCommandmentOfLove : Bool
  /-- `CCC 1971`: apostolic catechesis transmits virtues and aids conscience discernment. -/
  includesApostolicMoralCatechesis : Bool
  virtuesFlowFromFaithAnimatedByCharity : Bool
  guidesConscienceInChristAndChurch : Bool
  /-- `CCC 1972`: law of love, law of grace, and law of freedom from servitude. -/
  designations : List NewLawDesignation
  hasAllThreeDesignations :
    .lawOfLove ∈ designations ∧
    .lawOfGrace ∈ designations ∧
    .lawOfFreedom ∈ designations
  actsFromLoveNotServileFear : Bool
  freedFromOldRitualJuridicalObservances : Bool
  elevatesServantToFriendAndChild : Bool
  /-- `CCC 1973`: precepts remove incompatibility; counsels remove hindrances to growth. -/
  includesEvangelicalCounsels : Bool
  preceptRemovesIncompatibility : Bool
  counselRemovesGrowthHindrance : Bool
  /-- `CCC 1974`: counsels manifest overflowing charity adapted to each vocation. -/
  perfectionConsistsInCharityPrecepts : Bool
  counselsOfferDirecterVocationMeans : Bool
  adaptedToDiversePersonsAndStrengths : Bool
  charityOrdersAsQueenOfAllLaws : Bool

/-- Canonical check for `NewLawSystem`. -/
def NewLawSystem.isCanonical (nl : NewLawSystem) : Bool :=
  nl.isPerfectionOfDivineLawOnEarth &&
  nl.workOfChristAndHolySpirit &&
  nl.expressedInSermonOnMount &&
  nl.interiorLawWrittenOnHearts &&
  nl.graceOfSpiritViaFaithInChrist &&
  nl.operatesThroughCharity &&
  nl.sermonTeachesConduct &&
  nl.sacramentsCommunicateGrace &&
  nl.beatitudesAnchor.disposesToOpenReception &&
  nl.fulfillsAndSurpassesOldLaw &&
  nl.beatitudesOrientPromisesToKingdom &&
  nl.doesNotAbolishOldMoralPrecepts &&
  nl.reformsHeartRootOfHumanActs &&
  nl.formsFaithHopeCharityAndVirtues &&
  nl.callsToMercyAndEnemyForgiveness &&
  nl.directedToHiddenFatherNotDisplay &&
  nl.modelPrayerIsOurFather &&
  nl.requiresDecisiveTwoWaysChoice &&
  nl.summedInGoldenRule &&
  nl.containedInNewCommandmentOfLove &&
  nl.includesApostolicMoralCatechesis &&
  nl.virtuesFlowFromFaithAnimatedByCharity &&
  nl.guidesConscienceInChristAndChurch &&
  nl.actsFromLoveNotServileFear &&
  nl.freedFromOldRitualJuridicalObservances &&
  nl.elevatesServantToFriendAndChild &&
  nl.includesEvangelicalCounsels &&
  nl.preceptRemovesIncompatibility &&
  nl.counselRemovesGrowthHindrance &&
  nl.perfectionConsistsInCharityPrecepts &&
  nl.counselsOfferDirecterVocationMeans &&
  nl.adaptedToDiversePersonsAndStrengths &&
  nl.charityOrdersAsQueenOfAllLaws

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Integrated Article 1 model joining `Kernel.MoralLawExt` (`LawHierarchy`,
`BeatitudeTeleology`, `VirtueHabit`) with all four textual subsections (`1949..1974`).
-/
structure MoralLawArticle where
  kernelHierarchy : LawHierarchy
  beatitudeRef : BeatitudeTeleology
  virtueRef : VirtueHabit
  foundations : MoralLawFoundation
  naturalLaw : NaturalMoralLawSystem
  oldLaw : OldLawSystem
  newLaw : NewLawSystem

/-- Canonical consistency check over the entire `P3_13_MoralLaw` article. -/
def MoralLawArticle.isCanonical (m : MoralLawArticle) : Bool :=
  m.kernelHierarchy.isCanonical &&
  m.beatitudeRef.isCanonical &&
  m.virtueRef.isCanonical &&
  m.foundations.isCanonical &&
  m.naturalLaw.isCanonical &&
  m.oldLaw.isCanonical &&
  m.newLaw.isCanonical

/-! ### 4. Substantive Theological & Deontic Theorems -/

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
The four foundational strata in `Kernel.LawHierarchy` remain pairwise distinct while
all six expressions in `CCC 1952` remain non-duplicated.
-/
theorem moralLaw_four_strata_distinct (m : MoralLawArticle) :
    m.kernelHierarchy.eternalLaw ≠ m.kernelHierarchy.naturalLaw ∧
    m.kernelHierarchy.naturalLaw ≠ m.kernelHierarchy.oldLaw ∧
    m.kernelHierarchy.oldLaw ≠ m.kernelHierarchy.newLaw ∧
    m.kernelHierarchy.eternalLaw ≠ m.kernelHierarchy.oldLaw ∧
    m.kernelHierarchy.eternalLaw ≠ m.kernelHierarchy.newLaw ∧
    m.kernelHierarchy.naturalLaw ≠ m.kernelHierarchy.newLaw ∧
    m.foundations.expressions.length = 6 ∧
    m.foundations.expressions.Nodup := by
  have hd := lawHierarchy_distinct_levels m.kernelHierarchy
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
    m.foundations.expressionsCoverAllSix.1, m.foundations.expressionsCoverAllSix.2⟩

/--
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
A civil enactment violating natural law carries no binding moral obligation under a
canonical `MoralLawArticle`.
-/
theorem unjust_civil_statute_not_binding (m : MoralLawArticle)
    (hcanon : m.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      m.kernelHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    morallyBinding = false := by
  simp only [MoralLawArticle.isCanonical, Bool.and_eq_true] at hcanon
  exact unjust_human_law_not_morally_binding m.kernelHierarchy
    hcanon.1.1.1.1.1.1 consistentWithNatural morallyBinding hlink hunjust

/--
@provenance ccc_id=1957 span=0..352 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
Varied cultural and historical application never abolishes natural law's immutable
substance or deletes it from the human heart.
-/
theorem natural_law_immutable_despite_variation (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.naturalLaw.applicationVariesByContext = true ∧
    m.naturalLaw.retainsCommonBindingPrinciples = true ∧
    m.naturalLaw.immutableAcrossHistory = true ∧
    m.naturalLaw.rulesRemainSubstantiallyValid = true ∧
    m.naturalLaw.cannotBeEffacedFromHeart = true := by
  simp only [MoralLawArticle.isCanonical, NaturalMoralLawSystem.isCanonical,
    Bool.and_eq_true] at hcanon
  have hnat := hcanon.1.1.2
  exact ⟨hnat.1.1.1.1.1.1.1.1.1.1.2, hnat.1.1.1.1.1.1.1.1.1.2,
    hnat.1.1.1.1.1.1.1.1.2, hnat.1.1.1.1.1.1.1.2, hnat.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
Under post-fall conditions, natural law precepts are not always immediately clear,
establishing the need for grace and revelation while preparing revealed law's base.
-/
theorem sinful_reason_requires_revelation_for_certainty (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.naturalLaw.notAlwaysPerceivedClearly = true ∧
    m.naturalLaw.sinfulHumanNeedsGraceAndRevelation = true ∧
    m.naturalLaw.preparesGroundForRevealedLaw = true := by
  simp only [MoralLawArticle.isCanonical, NaturalMoralLawSystem.isCanonical,
    Bool.and_eq_true] at hcanon
  have hnat := hcanon.1.1.2
  exact ⟨hnat.1.1.2, hnat.1.2, hnat.2⟩

/--
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
The Old Law discloses sin and directs toward conversion, yet cannot remove sin or
bestow the Holy Spirit on its own.
-/
theorem old_law_discloses_sin_without_conferring_spirit (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.oldLaw.isHolySpiritualGoodYetImperfect = true ∧
    m.oldLaw.showsDutyWithoutGivingSpiritGrace = true ∧
    m.oldLaw.cannotRemoveSinRemainsBondage = true ∧
    m.oldLaw.pedagogyAnchor.oldLawDidNotBestowHolySpirit = true ∧
    m.oldLaw.pedagogyAnchor.preparesGospelLiberation = true := by
  simp only [MoralLawArticle.isCanonical, OldLawSystem.isCanonical,
    OldLawPedagogyAnchor.isCanonical, Bool.and_eq_true] at hcanon
  have hold := hcanon.1.2
  exact ⟨hold.1.1.1.1.1.1.2, hold.1.1.1.1.1.2, hold.1.1.1.1.2, hold.2.2,
    hold.2.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
The New Law contrasts with Old Law bondage by acting as interior Spirit-grace
working through charity, conferring freedom from ritual servitude, and establishing
filial friendship in Christ.
-/
theorem new_law_interior_grace_surpasses_old_bondage (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.oldLaw.cannotRemoveSinRemainsBondage = true ∧
    m.newLaw.interiorLawWrittenOnHearts = true ∧
    m.newLaw.graceOfSpiritViaFaithInChrist = true ∧
    m.newLaw.operatesThroughCharity = true ∧
    m.newLaw.sacramentsCommunicateGrace = true ∧
    m.newLaw.actsFromLoveNotServileFear = true ∧
    m.newLaw.freedFromOldRitualJuridicalObservances = true ∧
    m.newLaw.elevatesServantToFriendAndChild = true := by
  simp only [MoralLawArticle.isCanonical, OldLawSystem.isCanonical,
    NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have hold := hcanon.1.2
  have hnew := hcanon.2
  exact ⟨hold.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Precepts and evangelical counsels remain ordered by charity as queen, preserving
vocational diversity across persons and circumstances.
-/
theorem new_law_precepts_and_counsels_ordered_by_charity (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.newLaw.includesEvangelicalCounsels = true ∧
    m.newLaw.preceptRemovesIncompatibility = true ∧
    m.newLaw.counselRemovesGrowthHindrance = true ∧
    m.newLaw.perfectionConsistsInCharityPrecepts = true ∧
    m.newLaw.counselsOfferDirecterVocationMeans = true ∧
    m.newLaw.adaptedToDiversePersonsAndStrengths = true ∧
    m.newLaw.charityOrdersAsQueenOfAllLaws = true ∧
    GospelNormKind.precept ≠ .evangelicalCounsel := by
  simp only [MoralLawArticle.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have hnew := hcanon.2
  exact ⟨hnew.1.1.1.1.1.1.2, hnew.1.1.1.1.1.2, hnew.1.1.1.1.2, hnew.1.1.1.2,
    hnew.1.1.2, hnew.1.2, hnew.2, precept_vs_counsel_distinct.1⟩

/--
@provenance ccc_id=1969 span=0..205 register=R3_DEONTIC
The New Law retains almsgiving, prayer, and fasting oriented to the hidden Father
rather than outward applause, with the Our Father as exemplary prayer.
-/
theorem new_law_religious_acts_reject_ostentation (m : MoralLawArticle)
    (hcanon : m.isCanonical = true) :
    m.newLaw.religiousActs.length = 3 ∧
    m.newLaw.religiousActs.Nodup ∧
    m.newLaw.directedToHiddenFatherNotDisplay = true ∧
    m.newLaw.modelPrayerIsOurFather = true := by
  simp only [MoralLawArticle.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have hnew := hcanon.2
  exact ⟨m.newLaw.religiousActsComplete.1, m.newLaw.religiousActsComplete.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hnew.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Coherence bridge uniting `MoralLawArticle` with `Kernel.MoralLawExt`: finite goods
never satisfy infinite beatitude desire, and infused charity cannot be reduced to
purely self-acquired human effort.
-/
theorem moralLaw_beatitude_and_virtue_coherence (m : MoralLawArticle) :
    ¬ m.beatitudeRef.satisfiesInfiniteDesire m.beatitudeRef.createdGoodEnd ∧
    m.virtueRef.originOf m.virtueRef.theologicalExemplar ≠ .acquiredByHumanEffort :=
  ⟨beatitude_blocks_secular_reduction m.beatitudeRef,
   virtue_blocks_pelagian_infused_acquisition m.virtueRef⟩

/-! ### 5. *In Brief* Block `B57` Entailments (`CCC 1975..1986`) -/

/--
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
Summary claim of `CCC 1975`: Scripture frames law as paternal instruction marking
paths toward beatitude and barring evil ways.
-/
structure InBrief1975 (m : MoralLawArticle) where
  scripturalAttribution : Prop
  scripturalWitness : scripturalAttribution
  paternalPedagogy : m.foundations.isPaternalPedagogy = true
  prescribesBeatitude : m.foundations.prescribesPathsToBeatitude = true
  proscribesEvil : m.foundations.proscribesWaysOfEvil = true

/--
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
Derives `CCC 1975` from `CCC 1950`, surfacing the explicit scriptural-attribution
bridge phrase (`hBridge1975`).
-/
def entail_1975 (m : MoralLawArticle) (hcanon : m.isCanonical = true)
    (ScripturalFraming : Prop) (hBridge1975 : ScripturalFraming) :
    InBrief1975 m := by
  simp only [MoralLawArticle.isCanonical, MoralLawFoundation.isCanonical,
    Bool.and_eq_true] at hcanon
  have hf := hcanon.1.1.1.2
  exact { scripturalAttribution := ScripturalFraming
          scripturalWitness := hBridge1975
          paternalPedagogy := hf.1.1.1.1.1.1.1.1.1.1.1.1.2
          prescribesBeatitude := hf.1.1.1.1.1.1.1.1.1.1.1.2
          proscribesEvil := hf.1.1.1.1.1.1.1.1.1.1.2 }

/--
@provenance ccc_id=1976 span=0..148 register=R3_DEONTIC
Summary claim of `CCC 1976`: Thomistic four-part definition of law (ordinance of
reason, common good, promulgated, competent authority).
-/
structure InBrief1976 (m : MoralLawArticle) where
  ordinanceOfReason : m.foundations.reasonParticipatesInProvidence = true
  forCommonGood : m.foundations.ruleOfConductForCommonGood = true
  byCompetentAuthority : m.foundations.enactedByCompetentAuthority = true
  promulgationAndAquinasSource : Prop
  bridgeWitness : promulgationAndAquinasSource

/--
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1976 span=0..148 register=R3_DEONTIC
Derives `CCC 1976` from `CCC 1951`, explicitly isolating the added promulgation
clause and exact *Summa Theologiae* I-II, 90, 4 attribution (`hBridge1976`).
-/
def entail_1976 (m : MoralLawArticle) (hcanon : m.isCanonical = true)
    (PromulgatedAquinasRef : Prop) (hBridge1976 : PromulgatedAquinasRef) :
    InBrief1976 m := by
  simp only [MoralLawArticle.isCanonical, MoralLawFoundation.isCanonical,
    Bool.and_eq_true] at hcanon
  have hf := hcanon.1.1.1.2
  exact { ordinanceOfReason := hf.1.1.1.1.2
          forCommonGood := hf.1.1.1.1.1.1.1.1.2
          byCompetentAuthority := hf.1.1.1.1.1.1.1.2
          promulgationAndAquinasSource := PromulgatedAquinasRef
          bridgeWitness := hBridge1976 }

/--
@provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY
@provenance ccc_id=1977 span=0..92 register=R1_ONTOLOGY
Direct entailment of `CCC 1977` from `CCC 1953`: Christ is law's end and uniquely
teaches and confers divine justice.
-/
theorem entail_1977 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.foundations.christIsFullnessAndUnityOfLaw = true ∧
    m.foundations.christAloneTeachesAndBestowsJustice = true := by
  simp only [MoralLawArticle.isCanonical, MoralLawFoundation.isCanonical,
    Bool.and_eq_true] at hcanon
  have hf := hcanon.1.1.1.2
  exact ⟨hf.1.1.2, hf.2⟩

/--
@provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY
Summary claim of `CCC 1978`: natural law participates in divine wisdom/goodness in
the image of the Creator and grounds human dignity, rights, and duties.
-/
structure InBrief1978 (m : MoralLawArticle) where
  participatesInDivineWisdomGoodness : m.naturalLaw.participatesInCreatorWisdomGoodness = true
  groundsDignityAndRightsDuties : m.naturalLaw.expressesDignityAndGroundsRightsDuties = true
  imagoDeiAnthropologyBridge : Prop
  bridgeWitness : imagoDeiAnthropologyBridge

/--
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY
Derives `CCC 1978` from `CCC 1954` and `CCC 1956`, explicitly isolating the
`imago Dei` bridge (`hBridge1978`) imported from prior Pillar 3 anthropology.
-/
def entail_1978 (m : MoralLawArticle) (hcanon : m.isCanonical = true)
    (ImagoDeiBridge : Prop) (hBridge1978 : ImagoDeiBridge) :
    InBrief1978 m := by
  simp only [MoralLawArticle.isCanonical, NaturalMoralLawSystem.isCanonical,
    Bool.and_eq_true] at hcanon
  have hn := hcanon.1.1.2
  exact { participatesInDivineWisdomGoodness := hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          groundsDignityAndRightsDuties := hn.1.1.1.1.1.1.1.1.1.1.1.1.2
          imagoDeiAnthropologyBridge := ImagoDeiBridge
          bridgeWitness := hBridge1978 }

/--
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1979 span=0..189 register=R3_DEONTIC
Direct entailment of `CCC 1979` from `CCC 1958` and `CCC 1959`: permanence, valid
rules, and necessary grounding of moral norms and civil legislation.
-/
theorem entail_1979 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.naturalLaw.immutableAcrossHistory = true ∧
    m.naturalLaw.rulesRemainSubstantiallyValid = true ∧
    m.naturalLaw.groundsMoralRules = true ∧
    m.naturalLaw.groundsCivilLaw = true := by
  simp only [MoralLawArticle.isCanonical, NaturalMoralLawSystem.isCanonical,
    Bool.and_eq_true] at hcanon
  have hn := hcanon.1.1.2
  exact ⟨hn.1.1.1.1.1.1.1.1.2, hn.1.1.1.1.1.1.1.2, hn.1.1.1.1.1.2, hn.1.1.1.2⟩

/--
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1980 span=0..110 register=R3_DEONTIC
Direct entailment of `CCC 1980` from `CCC 1962`: Old Law is the first stage of
revealed law and its moral prescriptions are summarized in the Decalogue.
-/
theorem entail_1980 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.oldLaw.isFirstStageOfRevealedLaw = true ∧
    m.oldLaw.summedUpInDecalogue = true := by
  simp only [MoralLawArticle.isCanonical, OldLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have ho := hcanon.1.2
  exact ⟨ho.1.1.1.1.1.1.1.1.1.1.2, ho.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1981 span=0..138 register=R1_ONTOLOGY
Direct entailment of `CCC 1981` from `CCC 1961..1962`: Mosaic legislation states
naturally accessible rational truths revealed because hearts failed to read them.
-/
theorem entail_1981 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.oldLaw.containsNaturallyAccessibleTruths = true ∧
    m.oldLaw.inscribedWhatHeartsFailedToRead = true := by
  simp only [MoralLawArticle.isCanonical, OldLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have ho := hcanon.1.2
  exact ⟨ho.1.1.1.1.1.1.1.1.1.1.1.1.2, ho.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1982 span=0..44 register=R4_PASTORAL
Structural non-vacuous entailment of `R4_PASTORAL` summary `CCC 1982` from
`CCC 1964` (`oldLawPedagogyAnchor1964`), verifying block `B57` membership and
pedagogical orientation toward Gospel liberation.
-/
theorem entail_1982 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    pastoralAnchor1982.node.cccId = 1982 ∧
    1982 ∈ inBriefBlock_57.inBriefIds ∧
    m.oldLaw.pedagogyAnchor.anchor.node.cccId = 1964 ∧
    m.oldLaw.pedagogyAnchor.preparesGospelLiberation = true := by
  simp only [MoralLawArticle.isCanonical, OldLawSystem.isCanonical,
    OldLawPedagogyAnchor.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨rfl, by decide, m.oldLaw.anchorMatches1964, hcanon.1.2.2.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1983 span=0..215 register=R1_ONTOLOGY
Direct entailment of `CCC 1983` from `CCC 1965..1966`: Spirit-grace via faith in
Christ operating through charity, taught in the Sermon and imparted via sacraments.
-/
theorem entail_1983 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.newLaw.graceOfSpiritViaFaithInChrist = true ∧
    m.newLaw.operatesThroughCharity = true ∧
    m.newLaw.expressedInSermonOnMount = true ∧
    m.newLaw.sacramentsCommunicateGrace = true := by
  simp only [MoralLawArticle.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have hn := hcanon.2
  exact ⟨hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1967 span=0..435 register=R4_PASTORAL
@provenance ccc_id=1968 span=0..709 register=R3_DEONTIC
@provenance ccc_id=1984 span=0..214 register=R3_DEONTIC
Direct entailment of `CCC 1984` from `CCC 1967..1968`: Gospel Law fulfills and
surpasses the Old Law via Kingdom Beatitudes and interior heart reformation.
-/
theorem entail_1984 (m : MoralLawArticle) (hcanon : m.isCanonical = true) :
    m.newLaw.fulfillsAndSurpassesOldLaw = true ∧
    m.newLaw.beatitudesOrientPromisesToKingdom = true ∧
    m.newLaw.reformsHeartRootOfHumanActs = true := by
  simp only [MoralLawArticle.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  have hn := hcanon.2
  exact ⟨hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1985 span=0..63 register=R1_ONTOLOGY
Direct entailment of `CCC 1985` from `CCC 1972`: the New Law bears all three
distinct titles (law of love, law of grace, law of freedom).
-/
theorem entail_1985 (m : MoralLawArticle) :
    .lawOfLove ∈ m.newLaw.designations ∧
    .lawOfGrace ∈ m.newLaw.designations ∧
    .lawOfFreedom ∈ m.newLaw.designations :=
  m.newLaw.hasAllThreeDesignations

/--
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Summary claim of `CCC 1986`: New Law adds evangelical counsels alongside precepts,
fostering the Church's holiness per *Lumen Gentium* 42 § 2.
-/
structure InBrief1986 (m : MoralLawArticle) where
  includesCounsels : m.newLaw.includesEvangelicalCounsels = true
  counselsDistinctFromPrecepts : GospelNormKind.precept ≠ .evangelicalCounsel
  lumenGentiumHolinessBridge : Prop
  bridgeWitness : lumenGentiumHolinessBridge

/--
@provenance ccc_id=1973 span=0..420 register=R3_DEONTIC
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Derives `CCC 1986` from `CCC 1973..1974`, explicitly isolating the *Lumen Gentium*
42 § 2 ecclesial-holiness quotation (`hBridge1986`).
-/
def entail_1986 (m : MoralLawArticle) (hcanon : m.isCanonical = true)
    (LumenGentium42Bridge : Prop) (hBridge1986 : LumenGentium42Bridge) :
    InBrief1986 m := by
  simp only [MoralLawArticle.isCanonical, NewLawSystem.isCanonical, Bool.and_eq_true] at hcanon
  exact { includesCounsels := hcanon.2.1.1.1.1.1.1.2
          counselsDistinctFromPrecepts := precept_vs_counsel_distinct.1
          lumenGentiumHolinessBridge := LumenGentium42Bridge
          bridgeWitness := hBridge1986 }

/--
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
@provenance ccc_id=1986 span=0..213 register=R3_DEONTIC
Bundled entailment confirming all 12 *In Brief* summaries of Block `B57` follow from
a canonical `MoralLawArticle` plus the four explicitly declared bridge hypotheses.
-/
structure InBriefB57Summary (m : MoralLawArticle)
    (P1975 P1976 P1978 P1986 : Prop) where
  s1975 : InBrief1975 m
  s1976 : InBrief1976 m
  s1977 : m.foundations.christIsFullnessAndUnityOfLaw = true ∧
          m.foundations.christAloneTeachesAndBestowsJustice = true
  s1978 : InBrief1978 m
  s1979 : m.naturalLaw.immutableAcrossHistory = true ∧
          m.naturalLaw.rulesRemainSubstantiallyValid = true ∧
          m.naturalLaw.groundsMoralRules = true ∧
          m.naturalLaw.groundsCivilLaw = true
  s1980 : m.oldLaw.isFirstStageOfRevealedLaw = true ∧
          m.oldLaw.summedUpInDecalogue = true
  s1981 : m.oldLaw.containsNaturallyAccessibleTruths = true ∧
          m.oldLaw.inscribedWhatHeartsFailedToRead = true
  s1982 : pastoralAnchor1982.node.cccId = 1982 ∧
          1982 ∈ inBriefBlock_57.inBriefIds ∧
          m.oldLaw.pedagogyAnchor.anchor.node.cccId = 1964 ∧
          m.oldLaw.pedagogyAnchor.preparesGospelLiberation = true
  s1983 : m.newLaw.graceOfSpiritViaFaithInChrist = true ∧
          m.newLaw.operatesThroughCharity = true ∧
          m.newLaw.expressedInSermonOnMount = true ∧
          m.newLaw.sacramentsCommunicateGrace = true
  s1984 : m.newLaw.fulfillsAndSurpassesOldLaw = true ∧
          m.newLaw.beatitudesOrientPromisesToKingdom = true ∧
          m.newLaw.reformsHeartRootOfHumanActs = true
  s1985 : .lawOfLove ∈ m.newLaw.designations ∧
          .lawOfGrace ∈ m.newLaw.designations ∧
          .lawOfFreedom ∈ m.newLaw.designations
  s1986 : InBrief1986 m
  bridge1975Eq : s1975.scripturalAttribution = P1975
  bridge1976Eq : s1976.promulgationAndAquinasSource = P1976
  bridge1978Eq : s1978.imagoDeiAnthropologyBridge = P1978
  bridge1986Eq : s1986.lumenGentiumHolinessBridge = P1986

/-- Constructs the complete 12-item `B57` entailment package. -/
def inBrief_B57_all_entailed (m : MoralLawArticle) (hcanon : m.isCanonical = true)
    (P1975 P1976 P1978 P1986 : Prop)
    (h1975 : P1975) (h1976 : P1976) (h1978 : P1978) (h1986 : P1986) :
    InBriefB57Summary m P1975 P1976 P1978 P1986 :=
  { s1975 := entail_1975 m hcanon P1975 h1975
    s1976 := entail_1976 m hcanon P1976 h1976
    s1977 := entail_1977 m hcanon
    s1978 := entail_1978 m hcanon P1978 h1978
    s1979 := entail_1979 m hcanon
    s1980 := entail_1980 m hcanon
    s1981 := entail_1981 m hcanon
    s1982 := entail_1982 m hcanon
    s1983 := entail_1983 m hcanon
    s1984 := entail_1984 m hcanon
    s1985 := entail_1985 m
    s1986 := entail_1986 m hcanon P1986 h1986
    bridge1975Eq := rfl
    bridge1976Eq := rfl
    bridge1978Eq := rfl
    bridge1986Eq := rfl }

/-! ### 6. Track-A Constructive Non-Degenerate Satisfiability Witness -/

private def sampleCreator : CreatorDomain :=
  { label := "God", isInfinite := true, isSimple := true, isEternal := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
Constructive non-degenerate witness demonstrating that `MoralLawArticle` is
canonically inhabited with pairwise distinct law strata, distinct beatitude ends,
and distinct virtue orders.
-/
def canonicalMoralLawArticle : MoralLawArticle :=
  { kernelHierarchy :=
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
    beatitudeRef :=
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
    virtueRef :=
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
    foundations :=
      { calledToBeatitudeWoundedBySin := true
        needsSalvationViaLawAndGraceInChrist := true
        isWorkOfDivineWisdom := true
        isPaternalPedagogy := true
        prescribesPathsToBeatitude := true
        proscribesWaysOfEvil := true
        firmPreceptsAndLovablePromises := true
        ruleOfConductForCommonGood := true
        enactedByCompetentAuthority := true
        presupposesCreatedRationalOrder := true
        rootedInEternalLawTruth := true
        reasonParticipatesInProvidence := true
        uniqueRationalAnimalCapableOfLaw := true
        expressions := allLawExpressions
        expressionsCoverAllSix := allLawExpressions_complete_and_nodup
        christIsFullnessAndUnityOfLaw := true
        christIsWayOfPerfection := true
        christAloneTeachesAndBestowsJustice := true }
    naturalLaw :=
      { participatesInCreatorWisdomGoodness := true
        grantsMasteryAndSelfGovernance := true
        discernsGoodEvilAndTruthLie := true
        humanReasonInterpretsHigherReason := true
        hingesOnDesireForGodAndEqualOther := true
        principalPreceptsInDecalogue := true
        belongsToHumanRationalNature := true
        lightOfUnderstandingGivenAtCreation := true
        universalAcrossAllPersons := true
        expressesDignityAndGroundsRightsDuties := true
        cannotBeReplacedOrAbrogated := true
        applicationVariesByContext := true
        retainsCommonBindingPrinciples := true
        immutableAcrossHistory := true
        rulesRemainSubstantiallyValid := true
        cannotBeEffacedFromHeart := true
        groundsMoralRules := true
        groundsHumanCommunity := true
        groundsCivilLaw := true
        civilDerivationModes := [.conclusionByReflection, .positiveJuridicalAddition]
        civilModesCoverBoth := by simp
        notAlwaysPerceivedClearly := true
        sinfulHumanNeedsGraceAndRevelation := true
        preparesGroundForRevealedLaw := true }
    oldLaw :=
      { godChoseIsraelPreparingChrist := true
        containsNaturallyAccessibleTruths := true
        authenticatedWithinSalvationCovenant := true
        isFirstStageOfRevealedLaw := true
        summedUpInDecalogue := true
        protectsLoveOfGodAndNeighbor := true
        inscribedWhatHeartsFailedToRead := true
        isHolySpiritualGoodYetImperfect := true
        showsDutyWithoutGivingSpiritGrace := true
        cannotRemoveSinRemainsBondage := true
        disclosesConcupiscence := true
        disposesTowardConversionAndFaith := true
        enduringTeachingLikeGodsWord := true
        pedagogyAnchor := oldLawPedagogyAnchor1964
        anchorMatches1964 := rfl }
    newLaw :=
      { isPerfectionOfDivineLawOnEarth := true
        workOfChristAndHolySpirit := true
        expressedInSermonOnMount := true
        interiorLawWrittenOnHearts := true
        graceOfSpiritViaFaithInChrist := true
        operatesThroughCharity := true
        sermonTeachesConduct := true
        sacramentsCommunicateGrace := true
        beatitudesAnchor := scriptureAnchor1967
        anchorMatches1967 := rfl
        fulfillsAndSurpassesOldLaw := true
        beatitudesOrientPromisesToKingdom := true
        doesNotAbolishOldMoralPrecepts := true
        reformsHeartRootOfHumanActs := true
        formsFaithHopeCharityAndVirtues := true
        callsToMercyAndEnemyForgiveness := true
        religiousActs := allReligiousActs
        religiousActsComplete := three_religious_acts_nodup
        directedToHiddenFatherNotDisplay := true
        modelPrayerIsOurFather := true
        requiresDecisiveTwoWaysChoice := true
        summedInGoldenRule := true
        containedInNewCommandmentOfLove := true
        includesApostolicMoralCatechesis := true
        virtuesFlowFromFaithAnimatedByCharity := true
        guidesConscienceInChristAndChurch := true
        designations := [.lawOfLove, .lawOfGrace, .lawOfFreedom]
        hasAllThreeDesignations := by simp
        actsFromLoveNotServileFear := true
        freedFromOldRitualJuridicalObservances := true
        elevatesServantToFriendAndChild := true
        includesEvangelicalCounsels := true
        preceptRemovesIncompatibility := true
        counselRemovesGrowthHindrance := true
        perfectionConsistsInCharityPrecepts := true
        counselsOfferDirecterVocationMeans := true
        adaptedToDiversePersonsAndStrengths := true
        charityOrdersAsQueenOfAllLaws := true } }

/--
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1974 span=0..762 register=R3_DEONTIC
Non-degenerate satisfiability theorem for `MoralLawArticle`.
-/
theorem moralLawArticle_satisfiable :
    ∃ m : MoralLawArticle,
      m.isCanonical = true ∧
      m.kernelHierarchy.eternalLaw ≠ m.kernelHierarchy.naturalLaw ∧
      m.kernelHierarchy.naturalLaw ≠ m.kernelHierarchy.oldLaw ∧
      m.kernelHierarchy.oldLaw ≠ m.kernelHierarchy.newLaw ∧
      m.beatitudeRef.godUltimateEnd ≠ m.beatitudeRef.createdGoodEnd ∧
      m.virtueRef.cardinalExemplar ≠ m.virtueRef.theologicalExemplar :=
  ⟨canonicalMoralLawArticle, rfl,
   canonicalMoralLawArticle.kernelHierarchy.eternalNeNatural,
   canonicalMoralLawArticle.kernelHierarchy.naturalNeOld,
   canonicalMoralLawArticle.kernelHierarchy.oldNeNew,
   canonicalMoralLawArticle.beatitudeRef.distinctEnds,
   canonicalMoralLawArticle.virtueRef.distinctVirtueOrders⟩

end FormalCCC.BlindA.Pillar3.MoralLaw
