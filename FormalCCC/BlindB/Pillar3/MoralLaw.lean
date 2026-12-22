import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track B independent formalization of Pillar 3, Section 1, Chapter 3, Article 1:
The Moral Law (`CCC 1949..1986`; chapter opener `1949`, body `1950..1974`,
summary block `B57: 1975..1986`).

Models the four-level hierarchy of moral law (eternal, natural, Old, and New),
positive civil and ecclesiastical derivations, pedagogical limits of the Mosaic
code, interior charity and sacramental grace of the Gospel Law, precepts versus
evangelical counsels, non-vacuous structural anchors for the three pastoral entries
(`1964`, `1967`, `1982`), explicit bridge premises for summary block `B57`, and
a non-degenerate constructive witness over multi-element domains.
-/

namespace FormalCCC.BlindB.Pillar3.MoralLaw

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Enumerated Domains, Cardinality, and Polarity Classifications -/

/-! @provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY -/
/-- Six interrelated expressions of the moral law recognized in Catholic doctrine. -/
inductive LawExpressionKind where
  | eternal
  | natural
  | oldRevealed
  | newGospel
  | civilPositive
  | ecclesiasticalPositive
  deriving DecidableEq, Repr, BEq

/-- Canonical ordered list of all six expressions of moral law. -/
def allLawExpressions : List LawExpressionKind :=
  [.eternal, .natural, .oldRevealed, .newGospel, .civilPositive, .ecclesiasticalPositive]

theorem allLawExpressions_length : allLawExpressions.length = 6 := rfl

theorem allLawExpressions_nodup : allLawExpressions.Nodup := by
  decide

/-- Projects the four foundational strata to `Kernel.MoralLawLevel`. -/
def LawExpressionKind.toKernelLevel : LawExpressionKind → Option MoralLawLevel
  | .eternal => some .eternalLaw
  | .natural => some .naturalLaw
  | .oldRevealed => some .oldLaw
  | .newGospel => some .newLaw
  | .civilPositive => none
  | .ecclesiasticalPositive => none

/-- Distinguishes divine/foundational strata from derivative positive enactments. -/
def LawExpressionKind.isDerivativePositive : LawExpressionKind → Bool
  | .civilPositive => true
  | .ecclesiasticalPositive => true
  | _ => false

theorem eternal_law_is_foundational_not_positive :
    LawExpressionKind.eternal.toKernelLevel = some .eternalLaw ∧
    LawExpressionKind.eternal.isDerivativePositive = false :=
  ⟨rfl, rfl⟩

theorem positive_laws_distinct_from_revealed :
    LawExpressionKind.civilPositive ≠ .oldRevealed ∧
    LawExpressionKind.civilPositive ≠ .newGospel ∧
    LawExpressionKind.ecclesiasticalPositive ≠ .oldRevealed ∧
    LawExpressionKind.ecclesiasticalPositive ≠ .newGospel := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1959 span=0..443 register=R3_DEONTIC -/
/-- Two legitimate modes connecting civil positive legislation to natural law. -/
inductive CivilLawDerivationMode where
  | conclusionFromPrinciples
  | positiveJuridicalAddition
  deriving DecidableEq, Repr, BEq

theorem civilLawDerivationModes_distinct :
    CivilLawDerivationMode.conclusionFromPrinciples ≠ .positiveJuridicalAddition := by
  intro h; cases h

/-! @provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY -/
/-- Distinguishes rational human nature from irrational biological instinct. -/
inductive NatureReferenceKind where
  | rationalHumanNature
  | irrationalBiologicalNature
  deriving DecidableEq, Repr, BEq

theorem natureReferenceKinds_distinct :
    NatureReferenceKind.rationalHumanNature ≠ .irrationalBiologicalNature := by
  intro h; cases h

/-! @provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY -/
/-- Functional roles attributed to the Old Law in salvation history. -/
inductive OldLawRoleKind where
  | holySpiritualGood
  | tutorDisclosingDuty
  | disclosesConcupiscence
  | disposesToConversion
  | enduringWordTeaching
  deriving DecidableEq, Repr, BEq

/-- Canonical enumeration of Old Law roles. -/
def allOldLawRoles : List OldLawRoleKind :=
  [ .holySpiritualGood, .tutorDisclosingDuty, .disclosesConcupiscence
  , .disposesToConversion, .enduringWordTeaching ]

theorem allOldLawRoles_length : allOldLawRoles.length = 5 := rfl

theorem allOldLawRoles_nodup : allOldLawRoles.Nodup := by
  decide

/-! @provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL -/
/-- Typed descriptor of the pedagogical and typological features of the Old Covenant. -/
inductive OldLawTypologyFeature where
  | pedagogyAndProphecy
  | prefiguresSinLiberation
  | suppliesSymbolsForSpiritLife
  | completedByWisdomAndProphets
  | interimSpiritAssociatedRighteous
  | carnalFearPedagogyUnderNew
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1969 span=0..205 register=R3_DEONTIC -/
/-- Three classical practices of religion reshaped under the Gospel Law. -/
inductive ActOfReligionKind where
  | almsgiving
  | prayer
  | fasting
  deriving DecidableEq, Repr, BEq

/-- Canonical enumeration of the three acts of religion. -/
def allActsOfReligion : List ActOfReligionKind :=
  [.almsgiving, .prayer, .fasting]

theorem allActsOfReligion_length : allActsOfReligion.length = 3 := rfl

theorem allActsOfReligion_nodup : allActsOfReligion.Nodup := by
  decide

/-- Direction of religious acts: hidden filial devotion vs. public ostentation. -/
inductive ReligiousActAudience where
  | secretFatherInHeaven
  | humanPraiseDisplay
  deriving DecidableEq, Repr, BEq

theorem secret_audience_ne_ostentation :
    ReligiousActAudience.secretFatherInHeaven ≠ .humanPraiseDisplay := by
  intro h; cases h

/-! @provenance ccc_id=1970 span=0..381 register=R3_DEONTIC -/
/-- Decisive binary moral choice articulated by the Gospel Law. -/
inductive GospelTwoWays where
  | wayOfLifeAndCharity
  | wayOfEvilAndRefusal
  deriving DecidableEq, Repr, BEq

theorem gospelTwoWays_distinct :
    GospelTwoWays.wayOfLifeAndCharity ≠ .wayOfEvilAndRefusal := by
  intro h; cases h

/-! @provenance ccc_id=1971 span=0..745 register=R3_DEONTIC -/
/-- Core themes transmitted by apostolic moral catechesis. -/
inductive ApostolicCatechesisTheme where
  | virtuesFlowingFromFaith
  | charityAsPrincipalSpiritGift
  | brotherlyAffectionAndPeace
  | patienceHopeAndConstantPrayer
  | aidToSaintsAndHospitality
  | conscienceCasesInChristAndChurch
  deriving DecidableEq, Repr, BEq

/-- Canonical list of apostolic moral catechesis dimensions. -/
def allApostolicThemes : List ApostolicCatechesisTheme :=
  [ .virtuesFlowingFromFaith, .charityAsPrincipalSpiritGift, .brotherlyAffectionAndPeace
  , .patienceHopeAndConstantPrayer, .aidToSaintsAndHospitality
  , .conscienceCasesInChristAndChurch ]

theorem allApostolicThemes_length : allApostolicThemes.length = 6 := rfl

theorem allApostolicThemes_nodup : allApostolicThemes.Nodup := by
  decide

/-! @provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY -/
/-- Threefold traditional designation of the Gospel Law. -/
inductive NewLawTitleKind where
  | lawOfLove
  | lawOfGrace
  | lawOfFreedom
  deriving DecidableEq, Repr, BEq

/-- Canonical enumeration of the three titles of the New Law. -/
def allNewLawTitles : List NewLawTitleKind :=
  [.lawOfLove, .lawOfGrace, .lawOfFreedom]

theorem allNewLawTitles_length : allNewLawTitles.length = 3 := rfl

theorem allNewLawTitles_nodup : allNewLawTitles.Nodup := by
  decide

/-- Relational status elevated by the Gospel Law from servitude to friendship and sonship. -/
inductive BelieverLegalStatus where
  | unknowingServant
  | friendOfChrist
  | adoptedSonAndHeir
  deriving DecidableEq, Repr, BEq

theorem new_law_status_tiers_distinct :
    BelieverLegalStatus.unknowingServant ≠ .friendOfChrist ∧
    BelieverLegalStatus.friendOfChrist ≠ .adoptedSonAndHeir ∧
    BelieverLegalStatus.unknowingServant ≠ .adoptedSonAndHeir := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1973 span=0..420 register=R3_DEONTIC -/
/-- Distinguishes obligatory precepts from vocational evangelical counsels relative to charity. -/
inductive GospelNormAim where
  | removeIncompatibilityWithCharity
  | removeHindranceToCharityGrowth
  deriving DecidableEq, Repr, BEq

theorem precept_and_counsel_aims_distinct :
    GospelNormAim.removeIncompatibilityWithCharity ≠ .removeHindranceToCharityGrowth := by
  intro h; cases h

/-! ### 2. Chapter Opener, Law Concept, and Christological Unity (`1949..1953`) -/

/-! @provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY -/
/-- Introductory anthropology for the section on law and grace: called, wounded, aided. -/
structure ChapterOpeningNeed where
  calledToBeatitude : Bool
  woundedBySin : Bool
  requiresDivineSalvation : Bool
  helpedInChristByGuidingLaw : Bool
  sustainedByGrace : Bool
  cooperation : GraceFreeWillCooperation
  deriving DecidableEq, Repr, BEq

def ChapterOpeningNeed.isCanonical (c : ChapterOpeningNeed) : Bool :=
  c.calledToBeatitude &&
  c.woundedBySin &&
  c.requiresDivineSalvation &&
  c.helpedInChristByGuidingLaw &&
  c.sustainedByGrace &&
  c.cooperation.isAuthenticMerit

/-! @provenance ccc_id=1950 span=0..357 register=R3_DEONTIC -/
/-- Biblical characterization of moral law as wise paternal instruction. -/
structure DivinePedagogyLaw where
  workOfDivineWisdom : Bool
  isFatherlyInstruction : Bool
  prescribesPathsToBeatitude : Bool
  proscribesPathsOfEvil : Bool
  firmInPrecepts : Bool
  lovableInPromises : Bool
  deriving DecidableEq, Repr, BEq

def DivinePedagogyLaw.isCanonical (d : DivinePedagogyLaw) : Bool :=
  d.workOfDivineWisdom &&
  d.isFatherlyInstruction &&
  d.prescribesPathsToBeatitude &&
  d.proscribesPathsOfEvil &&
  d.firmInPrecepts &&
  d.lovableInPromises

/-! @provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY -/
/-- Metaphysical concept of law as rational ordinance participating in divine providence. -/
structure LawOrdinanceSpec where
  enactedByCompetentAuthority : Bool
  directedToCommonGood : Bool
  presupposesRationalOrderOfCreation : Bool
  ultimateTruthInEternalLaw : Bool
  declaredByReasonAsProvidenceParticipation : Bool
  distinguishesRationalSubjectsFromAnimals : Bool
  governsByReasonAndFreedomInObedience : Bool
  deriving DecidableEq, Repr, BEq

def LawOrdinanceSpec.isCanonical (l : LawOrdinanceSpec) : Bool :=
  l.enactedByCompetentAuthority &&
  l.directedToCommonGood &&
  l.presupposesRationalOrderOfCreation &&
  l.ultimateTruthInEternalLaw &&
  l.declaredByReasonAsProvidenceParticipation &&
  l.distinguishesRationalSubjectsFromAnimals &&
  l.governsByReasonAndFreedomInObedience

/-! @provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY -/
/-- Interrelated family of moral law expressions anchored in God's eternal law. -/
structure LawExpressionSystem where
  includesExpression : LawExpressionKind → Bool
  interrelatedUnity : Bool
  eternalLawIsUltimateSource : Bool
  revealedComprisesOldAndNew : Bool
  kernelHierarchy : LawHierarchy

def LawExpressionSystem.isCanonical (s : LawExpressionSystem) : Bool :=
  allLawExpressions.all s.includesExpression &&
  s.interrelatedUnity &&
  s.eternalLawIsUltimateSource &&
  s.revealedComprisesOldAndNew &&
  s.kernelHierarchy.isCanonical

/-! @provenance ccc_id=1953 span=0..267 register=R1_ONTOLOGY -/
/-- Christological unity and culmination of the entire moral law. -/
structure ChristologicalLawUnity where
  fullnessAndUnityInChrist : Bool
  christIsPersonalWayOfPerfection : Bool
  christIsEndOfLaw : Bool
  soleTeacherAndBestowerOfJustice : Bool
  justificationThroughFaithInChrist : Bool
  deriving DecidableEq, Repr, BEq

def ChristologicalLawUnity.isCanonical (c : ChristologicalLawUnity) : Bool :=
  c.fullnessAndUnityInChrist &&
  c.christIsPersonalWayOfPerfection &&
  c.christIsEndOfLaw &&
  c.soleTeacherAndBestowerOfJustice &&
  c.justificationThroughFaithInChrist

/-! ### 3. The Natural Moral Law (`1954..1960`) -/

/-! @provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY -/
/-- Rational participation in the Creator's wisdom grounding original moral discernment. -/
structure NaturalLawParticipation where
  participatesInCreatorWisdomAndGoodness : Bool
  grantsMasteryAndSelfGovernance : Bool
  discernsGoodFromEvilAndTruthFromLie : Bool
  inscribedInEveryHumanSoul : Bool
  hasBindingForceOfLaw : Bool
  interpretsHigherDivineReason : Bool
  forceRequiresHigherReason :
    hasBindingForceOfLaw = true → interpretsHigherDivineReason = true
  deriving Repr

def NaturalLawParticipation.isCanonical (n : NaturalLawParticipation) : Bool :=
  n.participatesInCreatorWisdomAndGoodness &&
  n.grantsMasteryAndSelfGovernance &&
  n.discernsGoodFromEvilAndTruthFromLie &&
  n.inscribedInEveryHumanSoul &&
  n.hasBindingForceOfLaw &&
  n.interpretsHigherDivineReason

/-! @provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY -/
/-- Primary precepts and properly human-rational meaning of the natural law. -/
structure NaturalLawFirstPrecepts where
  showsWayToGoodAndFinalEnd : Bool
  statesFirstEssentialPrecepts : Bool
  hingesOnDesireAndSubmissionToGod : Bool
  hingesOnEqualityOfNeighbor : Bool
  principalPreceptsInDecalogue : Bool
  natureReference : NatureReferenceKind
  natureIsRationalHuman : natureReference = .rationalHumanNature
  lightPlacedByGodAtCreation : Bool
  deriving Repr

def NaturalLawFirstPrecepts.isCanonical (n : NaturalLawFirstPrecepts) : Bool :=
  n.showsWayToGoodAndFinalEnd &&
  n.statesFirstEssentialPrecepts &&
  n.hingesOnDesireAndSubmissionToGod &&
  n.hingesOnEqualityOfNeighbor &&
  n.principalPreceptsInDecalogue &&
  (n.natureReference == .rationalHumanNature) &&
  n.lightPlacedByGodAtCreation

/-! @provenance ccc_id=1956 span=0..589 register=R3_DEONTIC -/
/-- Universality, rational establishment, dignity-grounding, and non-abrogability. -/
structure NaturalLawUniversality where
  presentInEveryHeart : Bool
  establishedByReason : Bool
  preceptsUniversalOverAllPersons : Bool
  expressesPersonDignity : Bool
  determinesFundamentalRightsAndDuties : Bool
  contraryStatuteForbidden : Bool
  cannotBeAbrogated : Bool
  deriving DecidableEq, Repr, BEq

def NaturalLawUniversality.isCanonical (n : NaturalLawUniversality) : Bool :=
  n.presentInEveryHeart &&
  n.establishedByReason &&
  n.preceptsUniversalOverAllPersons &&
  n.expressesPersonDignity &&
  n.determinesFundamentalRightsAndDuties &&
  n.contraryStatuteForbidden &&
  n.cannotBeAbrogated

/-! @provenance ccc_id=1957 span=0..352 register=R3_DEONTIC -/
/-- Differentiates contextual prudential application from underlying binding universality. -/
structure NaturalLawApplication where
  applicationVariesByContext : Bool
  considersPlaceTimeCircumstances : Bool
  remainsCommonBindingRuleAcrossCultures : Bool
  imposesCommonPrinciplesBeyondDifferences : Bool
  deriving DecidableEq, Repr, BEq

def NaturalLawApplication.isCanonical (n : NaturalLawApplication) : Bool :=
  n.applicationVariesByContext &&
  n.considersPlaceTimeCircumstances &&
  n.remainsCommonBindingRuleAcrossCultures &&
  n.imposesCommonPrinciplesBeyondDifferences

/-! @provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY -/
/-- Historical immutability and indelibility despite denial or iniquity. -/
structure NaturalLawImmutability where
  immutableAcrossHistory : Bool
  subsistsUnderCustomFlux : Bool
  rulesRemainSubstantiallyValid : Bool
  cannotBeDestroyedFromHeart : Bool
  reemergesEvenAfterRejection : Bool
  deriving DecidableEq, Repr, BEq

def NaturalLawImmutability.isCanonical (n : NaturalLawImmutability) : Bool :=
  n.immutableAcrossHistory &&
  n.subsistsUnderCustomFlux &&
  n.rulesRemainSubstantiallyValid &&
  n.cannotBeDestroyedFromHeart &&
  n.reemergesEvenAfterRejection

/-! @provenance ccc_id=1959 span=0..443 register=R3_DEONTIC -/
/-- Foundational role of natural law for ethics, society, and positive civil statutes. -/
structure NaturalLawSocialFoundation where
  Statute : Type
  justCivilSample : Statute
  unjustCivilSample : Statute
  distinctCivilSamples : justCivilSample ≠ unjustCivilSample
  derivationOf : Statute → CivilLawDerivationMode
  consistentWithNatural : Statute → Bool
  morallyBinding : Statute → Bool
  groundsPersonalMoralRules : Bool
  groundsHumanCommunity : Bool
  groundsCivilLaw : Bool
  supportsDerivationMode : CivilLawDerivationMode → Bool
  justSampleConsistent : consistentWithNatural justCivilSample = true
  justSampleBinding : morallyBinding justCivilSample = true
  unjustSampleViolatesNatural : consistentWithNatural unjustCivilSample = false
  bindingImpliesConsistent :
    ∀ s : Statute, morallyBinding s = true → consistentWithNatural s = true

def NaturalLawSocialFoundation.isCanonical (n : NaturalLawSocialFoundation) : Bool :=
  n.groundsPersonalMoralRules &&
  n.groundsHumanCommunity &&
  n.groundsCivilLaw &&
  n.supportsDerivationMode .conclusionFromPrinciples &&
  n.supportsDerivationMode .positiveJuridicalAddition &&
  n.consistentWithNatural n.justCivilSample &&
  n.morallyBinding n.justCivilSample &&
  !n.morallyBinding n.unjustCivilSample

/-! @provenance ccc_id=1960 span=0..398 register=R3_DEONTIC -/
/-- Post-lapsarian epistemic condition necessitating grace and divine revelation. -/
structure NaturalLawEpistemicCondition where
  perceivedClearlyByAllWithoutAid : Bool
  sinfulHumanityNeedsGraceAndRevelation : Bool
  enablesFacilityCertaintyNoError : Bool
  preparesFoundationForRevealedLawAndGrace : Bool
  deriving DecidableEq, Repr, BEq

def NaturalLawEpistemicCondition.isCanonical (n : NaturalLawEpistemicCondition) : Bool :=
  !n.perceivedClearlyByAllWithoutAid &&
  n.sinfulHumanityNeedsGraceAndRevelation &&
  n.enablesFacilityCertaintyNoError &&
  n.preparesFoundationForRevealedLawAndGrace

/-! ### 4. The Old Law (`1961..1963`; pastoral anchor `1964` in §7) -/

/-! @provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY -/
/-- Election of Israel and covenantal authentication of naturally accessible moral truths. -/
structure OldLawCovenantOrigin where
  israelChosenForLawRevelation : Bool
  preparesComingOfChrist : Bool
  containsNaturallyAccessibleTruths : Bool
  authenticatedWithinSalvationCovenant : Bool
  deriving DecidableEq, Repr, BEq

def OldLawCovenantOrigin.isCanonical (o : OldLawCovenantOrigin) : Bool :=
  o.israelChosenForLawRevelation &&
  o.preparesComingOfChrist &&
  o.containsNaturallyAccessibleTruths &&
  o.authenticatedWithinSalvationCovenant

/-! @provenance ccc_id=1962 span=0..529 register=R3_DEONTIC -/
/-- Role of the Decalogue as moral summary and light to conscience in the Old Law. -/
structure DecalogueOldLawSummary where
  isFirstStageOfRevealedLaw : Bool
  summedUpInTenCommandments : Bool
  groundsImagoDeiVocation : Bool
  prohibitsOppositionToGodNeighborLove : Bool
  prescribesEssentialsOfLove : Bool
  offersLightAndProtectionToConscience : Bool
  writtenBecauseUnheededInHeart : Bool
  deriving DecidableEq, Repr, BEq

def DecalogueOldLawSummary.isCanonical (d : DecalogueOldLawSummary) : Bool :=
  d.isFirstStageOfRevealedLaw &&
  d.summedUpInTenCommandments &&
  d.groundsImagoDeiVocation &&
  d.prohibitsOppositionToGodNeighborLove &&
  d.prescribesEssentialsOfLove &&
  d.offersLightAndProtectionToConscience &&
  d.writtenBecauseUnheededInHeart

/-! @provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY -/
/-- Holiness yet pedagogical insufficiency of the Old Law apart from Spirit-grace. -/
structure OldLawPedagogicalLimit where
  rolePresent : OldLawRoleKind → Bool
  holySpiritualAndGood : Bool
  remainsImperfect : Bool
  givesSpiritGraceToFulfill : Bool
  removesSinByItself : Bool
  disclosesConcupiscence : Bool
  preparesConversionAndFaith : Bool
  enduringTeaching : Bool

def OldLawPedagogicalLimit.isCanonical (o : OldLawPedagogicalLimit) : Bool :=
  allOldLawRoles.all o.rolePresent &&
  o.holySpiritualAndGood &&
  o.remainsImperfect &&
  !o.givesSpiritGraceToFulfill &&
  !o.removesSinByItself &&
  o.disclosesConcupiscence &&
  o.preparesConversionAndFaith &&
  o.enduringTeaching

/-! ### 5. The New Law or Law of the Gospel (`1965..1974`; pastoral anchor `1967` in §7) -/

/-! @provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY -/
/-- Interior Covenant character of the Gospel Law perfecting divine law on earth. -/
structure NewLawInteriorNature where
  perfectsNaturalAndRevealedLawOnEarth : Bool
  workOfChrist : Bool
  expressedInSermonOnMount : Bool
  workOfHolySpirit : Bool
  interiorLawOfCharityInHeart : Bool
  deriving DecidableEq, Repr, BEq

def NewLawInteriorNature.isCanonical (n : NewLawInteriorNature) : Bool :=
  n.perfectsNaturalAndRevealedLawOnEarth &&
  n.workOfChrist &&
  n.expressedInSermonOnMount &&
  n.workOfHolySpirit &&
  n.interiorLawOfCharityInHeart

/-! @provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY -/
/-- Definition of the New Law as Holy Spirit grace working through charity and sacraments. -/
structure NewLawGraceDefinition where
  isGraceOfHolySpirit : Bool
  receivedByFaithInChrist : Bool
  operatesThroughCharity : Bool
  teachesViaSermonOnMount : Bool
  communicatesGraceViaSacraments : Bool
  life : SupernaturalLife
  deriving DecidableEq, Repr, BEq

def NewLawGraceDefinition.isCanonical (n : NewLawGraceDefinition) : Bool :=
  n.isGraceOfHolySpirit &&
  n.receivedByFaithInChrist &&
  n.operatesThroughCharity &&
  n.teachesViaSermonOnMount &&
  n.communicatesGraceViaSacraments &&
  n.life.isActive

/-! @provenance ccc_id=1968 span=0..709 register=R3_DEONTIC -/
/-- Interior reformation of the heart by the Sermon on the Mount fulfilling the Old Law. -/
structure SermonFulfillmentSpec where
  abolishesOldMoralPrecepts : Bool
  fulfillsAndReleasesHiddenPotential : Bool
  revealsDivineAndHumanTruth : Bool
  reformsHeartRootOfHumanActs : Bool
  formsFaithHopeCharityAndVirtues : Bool
  imitatesHeavenlyFatherPerfection : Bool
  enjoinsEnemyForgivenessAndPrayer : Bool
  deriving DecidableEq, Repr, BEq

def SermonFulfillmentSpec.isCanonical (s : SermonFulfillmentSpec) : Bool :=
  !s.abolishesOldMoralPrecepts &&
  s.fulfillsAndReleasesHiddenPotential &&
  s.revealsDivineAndHumanTruth &&
  s.reformsHeartRootOfHumanActs &&
  s.formsFaithHopeCharityAndVirtues &&
  s.imitatesHeavenlyFatherPerfection &&
  s.enjoinsEnemyForgivenessAndPrayer

/-! @provenance ccc_id=1969 span=0..205 register=R3_DEONTIC -/
/-- Ordering of religious acts toward the Father in secret with the Our Father as prayer. -/
structure NewLawReligiousPractice where
  practicesAct : ActOfReligionKind → Bool
  intendedAudience : ReligiousActAudience
  directedToSecretFather : intendedAudience = .secretFatherInHeaven
  lordsPrayerIsItsPrayer : Bool

def NewLawReligiousPractice.isCanonical (r : NewLawReligiousPractice) : Bool :=
  allActsOfReligion.all r.practicesAct &&
  (r.intendedAudience == .secretFatherInHeaven) &&
  r.lordsPrayerIsItsPrayer

/-! @provenance ccc_id=1970 span=0..381 register=R3_DEONTIC -/
/-- Decisive binary choice, Golden Rule summary, and Christ's new commandment. -/
structure GospelChoiceAndRule where
  demandsChoiceBetweenTwoWays : Bool
  chosenWay : GospelTwoWays
  choosesLifeWay : chosenWay = .wayOfLifeAndCharity
  requiresPracticingLordsWords : Bool
  summedUpInGoldenRule : Bool
  containedInNewCommandmentOfLove : Bool
  deriving Repr

def GospelChoiceAndRule.isCanonical (g : GospelChoiceAndRule) : Bool :=
  g.demandsChoiceBetweenTwoWays &&
  (g.chosenWay == .wayOfLifeAndCharity) &&
  g.requiresPracticingLordsWords &&
  g.summedUpInGoldenRule &&
  g.containedInNewCommandmentOfLove

/-! @provenance ccc_id=1971 span=0..745 register=R3_DEONTIC -/
/-- Apostolic moral catechesis handing on Gospel doctrine with authority. -/
structure ApostolicCatechesisSpec where
  supplementsSermonWithApostolicAuthority : Bool
  themeIncluded : ApostolicCatechesisTheme → Bool
  anchorsConscienceCasesInChristAndChurch : Bool

def ApostolicCatechesisSpec.isCanonical (a : ApostolicCatechesisSpec) : Bool :=
  a.supplementsSermonWithApostolicAuthority &&
  allApostolicThemes.all a.themeIncluded &&
  a.anchorsConscienceCasesInChristAndChurch

/-! @provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY -/
/-- Threefold characterization of the Gospel Law as love, grace, and freedom. -/
structure NewLawThreefoldTitles where
  hasTitle : NewLawTitleKind → Bool
  actsFromInfusedLoveNotFear : Bool
  confersStrengthByFaithAndSacraments : Bool
  freesFromOldRitualObservances : Bool
  inclinesSpontaneouslyViaCharity : Bool
  priorStatus : BelieverLegalStatus
  elevatedStatus : BelieverLegalStatus
  distinctStatuses : priorStatus ≠ elevatedStatus
  elevatedIsSonAndHeir : elevatedStatus = .adoptedSonAndHeir

def NewLawThreefoldTitles.isCanonical (t : NewLawThreefoldTitles) : Bool :=
  allNewLawTitles.all t.hasTitle &&
  t.actsFromInfusedLoveNotFear &&
  t.confersStrengthByFaithAndSacraments &&
  t.freesFromOldRitualObservances &&
  t.inclinesSpontaneouslyViaCharity &&
  (t.elevatedStatus == .adoptedSonAndHeir)

/-! @provenance ccc_id=1973 span=0..420 register=R3_DEONTIC -/
/-- Structural distinction between precepts and evangelical counsels relative to charity. -/
structure PreceptCounselDistinction where
  includesEvangelicalCounsels : Bool
  preceptAim : GospelNormAim
  counselAim : GospelNormAim
  preceptAimCorrect : preceptAim = .removeIncompatibilityWithCharity
  counselAimCorrect : counselAim = .removeHindranceToCharityGrowth
  distinguishedByRelationToCharity : Bool
  deriving Repr

def PreceptCounselDistinction.isCanonical (p : PreceptCounselDistinction) : Bool :=
  p.includesEvangelicalCounsels &&
  (p.preceptAim == .removeIncompatibilityWithCharity) &&
  (p.counselAim == .removeHindranceToCharityGrowth) &&
  p.distinguishedByRelationToCharity

/-! @provenance ccc_id=1974 span=0..762 register=R3_DEONTIC -/
/-- Vocational ordering of evangelical counsels under charity as queen of virtues. -/
structure EvangelicalCounselsVocation where
  manifestsFullnessAndVitalityOfCharity : Bool
  perfectionConsistsInLovePrecepts : Bool
  counselsAreReadierMeans : Bool
  everyPersonRequiredToKeepAllCounsels : Bool
  adaptedToPersonalVocationAndStrength : Bool
  charityOrdersRankTimeAndValue : Bool
  deriving DecidableEq, Repr, BEq

def EvangelicalCounselsVocation.isCanonical (e : EvangelicalCounselsVocation) : Bool :=
  e.manifestsFullnessAndVitalityOfCharity &&
  e.perfectionConsistsInLovePrecepts &&
  e.counselsAreReadierMeans &&
  !e.everyPersonRequiredToKeepAllCounsels &&
  e.adaptedToPersonalVocationAndStrength &&
  e.charityOrdersRankTimeAndValue

/-! ### 6. Integrated Moral Law Doctrine & Substantive Coherence Theorems -/

/-- Master Track B doctrinal record integrating all body paragraphs (`1949..1974`) and Kernel APIs. -/
structure MoralLawDoctrine where
  kernelJustification : JustificationOrder
  kernelPrecepts : MoralPreceptPolarity
  opener : ChapterOpeningNeed
  pedagogy : DivinePedagogyLaw
  ordinance : LawOrdinanceSpec
  expressions : LawExpressionSystem
  christUnity : ChristologicalLawUnity
  natParticipation : NaturalLawParticipation
  natFirstPrecepts : NaturalLawFirstPrecepts
  natUniversality : NaturalLawUniversality
  natApplication : NaturalLawApplication
  natImmutability : NaturalLawImmutability
  natSocialFoundation : NaturalLawSocialFoundation
  natEpistemic : NaturalLawEpistemicCondition
  oldOrigin : OldLawCovenantOrigin
  decalogue : DecalogueOldLawSummary
  oldLimit : OldLawPedagogicalLimit
  newInterior : NewLawInteriorNature
  newGrace : NewLawGraceDefinition
  sermonFulfillment : SermonFulfillmentSpec
  religiousActs : NewLawReligiousPractice
  choiceAndRule : GospelChoiceAndRule
  apostolicCatechesis : ApostolicCatechesisSpec
  threeTitles : NewLawThreefoldTitles
  preceptCounsel : PreceptCounselDistinction
  counselsVocation : EvangelicalCounselsVocation

/-- Canonical admissibility predicate across all body sub-structures and Kernel invariants. -/
def MoralLawDoctrine.isCanonical (m : MoralLawDoctrine) : Bool :=
  m.kernelJustification.isCanonical &&
  m.kernelPrecepts.isCanonical &&
  m.opener.isCanonical &&
  m.pedagogy.isCanonical &&
  m.ordinance.isCanonical &&
  m.expressions.isCanonical &&
  m.christUnity.isCanonical &&
  m.natParticipation.isCanonical &&
  m.natFirstPrecepts.isCanonical &&
  m.natUniversality.isCanonical &&
  m.natApplication.isCanonical &&
  m.natImmutability.isCanonical &&
  m.natSocialFoundation.isCanonical &&
  m.natEpistemic.isCanonical &&
  m.oldOrigin.isCanonical &&
  m.decalogue.isCanonical &&
  m.oldLimit.isCanonical &&
  m.newInterior.isCanonical &&
  m.newGrace.isCanonical &&
  m.sermonFulfillment.isCanonical &&
  m.religiousActs.isCanonical &&
  m.choiceAndRule.isCanonical &&
  m.apostolicCatechesis.isCanonical &&
  m.threeTitles.isCanonical &&
  m.preceptCounsel.isCanonical &&
  m.counselsVocation.isCanonical

/-- Canonical projection check helper unpacking boolean conjuncts. -/
theorem MoralLawDoctrine.kernel_law_levels_pairwise_distinct (m : MoralLawDoctrine) :
    let lh := m.expressions.kernelHierarchy
    lh.eternalLaw ≠ lh.naturalLaw ∧
    lh.naturalLaw ≠ lh.oldLaw ∧
    lh.oldLaw ≠ lh.newLaw ∧
    lh.eternalLaw ≠ lh.oldLaw ∧
    lh.eternalLaw ≠ lh.newLaw ∧
    lh.naturalLaw ≠ lh.newLaw :=
  lawHierarchy_distinct_levels m.expressions.kernelHierarchy

/-- Eternal law stands strictly above natural, Old, and New Law in `Kernel.MoralLawLevel`. -/
theorem eternal_law_top_of_ordering :
    MoralLawLevel.eternalLaw.isHigherOrEqual .newLaw = true ∧
    MoralLawLevel.newLaw.isHigherOrEqual .naturalLaw = true ∧
    MoralLawLevel.naturalLaw.isHigherOrEqual .oldLaw = true ∧
    MoralLawLevel.oldLaw.isHigherOrEqual .newLaw = false ∧
    MoralLawLevel.naturalLaw.isHigherOrEqual .eternalLaw = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Natural law carries moral force only as an interpreter of higher divine reason (`1954`). -/
theorem natural_law_force_requires_divine_reason (m : MoralLawDoctrine)
    (hforce : m.natParticipation.hasBindingForceOfLaw = true) :
    m.natParticipation.interpretsHigherDivineReason = true :=
  m.natParticipation.forceRequiresHigherReason hforce

/-- Natural law refers strictly to rational human nature, never irrational biology (`1955`). -/
theorem natural_law_excludes_biologistic_reduction (m : MoralLawDoctrine) :
    m.natFirstPrecepts.natureReference ≠ .irrationalBiologicalNature := by
  rw [m.natFirstPrecepts.natureIsRationalHuman]
  intro h; cases h

/-- Rejects both historical relativism and legal abrogation of natural law (`1956..1958`). -/
theorem natural_law_blocks_relativism_and_abrogation (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.natUniversality.cannotBeAbrogated = true ∧
    m.natApplication.remainsCommonBindingRuleAcrossCultures = true ∧
    m.natImmutability.immutableAcrossHistory = true ∧
    m.natImmutability.cannotBeDestroyedFromHeart = true := by
  have hu : m.natUniversality.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have ha : m.natApplication.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hi : m.natImmutability.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [NaturalLawUniversality.isCanonical, NaturalLawApplication.isCanonical,
    NaturalLawImmutability.isCanonical, Bool.and_eq_true] at hu ha hi
  exact ⟨hu.2, ha.1.2, hi.1.1.1.1, hi.1.2⟩

/-- An unjust positive civil statute lacks binding moral authority (`1959` + Kernel). -/
theorem unjust_civil_statute_not_binding (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.natSocialFoundation.morallyBinding m.natSocialFoundation.unjustCivilSample = false ∧
    m.natSocialFoundation.consistentWithNatural m.natSocialFoundation.justCivilSample = true ∧
    m.natSocialFoundation.morallyBinding m.natSocialFoundation.justCivilSample = true := by
  have hlh : m.expressions.kernelHierarchy.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, LawExpressionSystem.isCanonical,
      Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  have hunjust :
      m.natSocialFoundation.morallyBinding m.natSocialFoundation.unjustCivilSample = false :=
    unjust_human_law_not_morally_binding m.expressions.kernelHierarchy hlh
      (m.natSocialFoundation.consistentWithNatural m.natSocialFoundation.unjustCivilSample)
      (m.natSocialFoundation.morallyBinding m.natSocialFoundation.unjustCivilSample)
      (fun hm _ => m.natSocialFoundation.bindingImpliesConsistent _ hm)
      m.natSocialFoundation.unjustSampleViolatesNatural
  exact ⟨hunjust, m.natSocialFoundation.justSampleConsistent,
    m.natSocialFoundation.justSampleBinding⟩

/-- Sinful humanity needs grace and revelation for certain natural-law knowledge (`1960`). -/
theorem post_sin_epistemic_need_for_revelation (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.natEpistemic.perceivedClearlyByAllWithoutAid = false ∧
    m.natEpistemic.sinfulHumanityNeedsGraceAndRevelation = true := by
  have he : m.natEpistemic.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [NaturalLawEpistemicCondition.isCanonical, Bool.and_eq_true,
    Bool.not_eq_true'] at he
  exact ⟨he.1.1.1, he.1.1.2⟩

/-- The Old Law is holy and enduring yet cannot confer internal Spirit-grace (`1963`). -/
theorem old_law_cannot_justify_by_itself (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.oldLimit.holySpiritualAndGood = true ∧
    m.oldLimit.givesSpiritGraceToFulfill = false ∧
    m.oldLimit.removesSinByItself = false := by
  have ho : m.oldLimit.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.2
  simp only [OldLawPedagogicalLimit.isCanonical, Bool.and_eq_true,
    Bool.not_eq_true'] at ho
  exact ⟨ho.1.1.1.1.1.1.2, ho.1.1.1.1.2, ho.1.1.1.2⟩

/-- The New Law fulfills rather than abolishes Old Law moral precepts (`1968, 1970`). -/
theorem new_law_fulfills_without_abolishing (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.sermonFulfillment.abolishesOldMoralPrecepts = false ∧
    m.sermonFulfillment.fulfillsAndReleasesHiddenPotential = true ∧
    m.sermonFulfillment.reformsHeartRootOfHumanActs = true ∧
    m.choiceAndRule.containedInNewCommandmentOfLove = true := by
  have hs : m.sermonFulfillment.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.2
  have hc : m.choiceAndRule.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.2
  simp only [SermonFulfillmentSpec.isCanonical, GospelChoiceAndRule.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hs hc
  exact ⟨hs.1.1.1.1.1.1, hs.1.1.1.1.1.2, hs.1.1.1.2, hc.2⟩

/-- Precepts and counsels remain distinct yet subordinate to charity (`1973..1974`). -/
theorem precepts_counsels_distinct_under_charity (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.preceptCounsel.preceptAim ≠ m.preceptCounsel.counselAim ∧
    m.counselsVocation.everyPersonRequiredToKeepAllCounsels = false ∧
    m.counselsVocation.charityOrdersRankTimeAndValue = true := by
  have hv : m.counselsVocation.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.2
  simp only [EvangelicalCounselsVocation.isCanonical, Bool.and_eq_true,
    Bool.not_eq_true'] at hv
  refine ⟨?_, hv.1.1.2, hv.2⟩
  rw [m.preceptCounsel.preceptAimCorrect, m.preceptCounsel.counselAimCorrect]
  exact precept_and_counsel_aims_distinct

/-- Blocks Pelagian and Semi-Pelagian self-justification via law alone (`1949, 1953, 1966`). -/
theorem moral_law_blocks_pelagian_self_salvation (m : MoralLawDoctrine)
    (hcanon : m.isCanonical = true) :
    m.kernelJustification.firstGraceStrictlyUnmerited = true ∧
    m.kernelJustification.precedingGraceInitiatesConversion = true ∧
    m.kernelJustification.noStrictClaimOverGod = true ∧
    m.kernelJustification.freedomCooperatesWithoutPelagianSelfSalvation = true := by
  have hj : m.kernelJustification.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact justification_blocks_pelagianism_and_semipelagianism m.kernelJustification hj

/-- Negative universal moral precepts resist proportionalist exception (`1956`, Kernel). -/
theorem moral_law_negative_precepts_exceptionless (m : MoralLawDoctrine)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    m.kernelPrecepts.negativeSample.bindsSemperEtProSemper = true ∧
    m.kernelPrecepts.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism m.kernelPrecepts a hdelib hdis

/-! ### 7. Non-Vacuous Pastoral & Typological Anchors (`1964`, `1967`, `1982`) -/

/-! @provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL -/
/-- Structural node for pastoral paragraph `1964` (Old Law pedagogy and typology). -/
def pastoralNode1964 : ParagraphNode := p3Chunk05[23]'(by decide)

theorem pastoralNode1964_id : pastoralNode1964.cccId = 1964 := rfl

def pastoralSpan1964 : ProvenanceSpan :=
  { cccId := 1964, spanStart := 0, spanEnd := 1091, register := .R4_PASTORAL }

/-- Non-vacuous `PastoralAnchor` for paragraph `1964`. -/
def pastoralAnchor1964 : PastoralAnchor :=
  { node := pastoralNode1964
    span := pastoralSpan1964
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Typed typological pedagogy record connecting Old Covenant types to New Law fulfillment. -/
structure OldLawPedagogyAnchor where
  anchor : PastoralAnchor
  fulfillmentCccIds : List Nat
  fulfillmentIdsValid : fulfillmentCccIds.all validParagraphId = true
  featureActive : OldLawTypologyFeature → Bool
  prescribesCharityWithoutGivingSpirit : Bool

/-- Concrete pedagogical anchor for paragraph `1964` pointing to `1965, 1966, 1968`. -/
def oldLawPedagogyAnchor1964 : OldLawPedagogyAnchor :=
  { anchor := pastoralAnchor1964
    fulfillmentCccIds := [1965, 1966, 1968]
    fulfillmentIdsValid := rfl
    featureActive := fun _ => true
    prescribesCharityWithoutGivingSpirit := true }

theorem oldLawPedagogyAnchor1964_bounded :
    pastoralAnchor1964.span.spanStart ≤ pastoralAnchor1964.span.spanEnd ∧
    pastoralAnchor1964.span.spanEnd ≤ pastoralAnchor1964.node.charLength ∧
    oldLawPedagogyAnchor1964.fulfillmentCccIds.length = 3 :=
  ⟨pastoralAnchor1964.span_bounded.1, pastoralAnchor1964.span_bounded.2, rfl⟩

/-! @provenance ccc_id=1967 span=0..435 register=R4_PASTORAL -/
/-- Structural node for pastoral paragraph `1967` (Beatitudes fulfilling divine promises). -/
def pastoralNode1967 : ParagraphNode := p3Chunk05[26]'(by decide)

theorem pastoralNode1967_id : pastoralNode1967.cccId = 1967 := rfl

def pastoralSpan1967 : ProvenanceSpan :=
  { cccId := 1967, spanStart := 0, spanEnd := 435, register := .R4_PASTORAL }

/-- Non-vacuous `PastoralAnchor` for paragraph `1967`. -/
def pastoralAnchor1967 : PastoralAnchor :=
  { node := pastoralNode1967
    span := pastoralSpan1967
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Scripturally sourced anchor confirming footnotes attached to paragraph `1967`. -/
def beatitudesScriptureAnchor1967 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1967
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- Structural linkage stating that Beatitudes orient promises to the heavenly kingdom. -/
structure BeatitudesFulfillmentAnchor where
  scripturalAnchor : LiturgicalPrayerAnchor
  fulfillsAndRefinesOldLaw : Bool
  orientsPromisesToHeavenlyKingdom : Bool
  addressedToFaithfulReceptiveHearts : Bool

def beatitudesFulfillment1967 : BeatitudesFulfillmentAnchor :=
  { scripturalAnchor := beatitudesScriptureAnchor1967
    fulfillsAndRefinesOldLaw := true
    orientsPromisesToHeavenlyKingdom := true
    addressedToFaithfulReceptiveHearts := true }

theorem beatitudesAnchor1967_verified :
    pastoralAnchor1967.node.cccId = 1967 ∧
    pastoralAnchor1967.span.spanEnd = 435 ∧
    beatitudesFulfillment1967.orientsPromisesToHeavenlyKingdom = true :=
  ⟨rfl, rfl, rfl⟩

/-! @provenance ccc_id=1982 span=0..44 register=R4_PASTORAL -/
/-- Structural node for pastoral *In Brief* paragraph `1982` (Old Law preparing Gospel). -/
def pastoralNode1982 : ParagraphNode := p3Chunk05[41]'(by decide)

theorem pastoralNode1982_id : pastoralNode1982.cccId = 1982 := rfl

def pastoralSpan1982 : ProvenanceSpan :=
  { cccId := 1982, spanStart := 0, spanEnd := 44, register := .R4_PASTORAL }

/-- Non-vacuous `PastoralAnchor` for summary paragraph `1982` (no footnote record attached). -/
def pastoralAnchor1982 : PastoralAnchor :=
  { node := pastoralNode1982
    span := pastoralSpan1982
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Structural pairing linking summary anchor `1982` to body pedagogy anchor `1964`. -/
structure OldLawPreparationLink where
  summaryAnchor : PastoralAnchor
  bodyPedagogy : OldLawPedagogyAnchor
  linksToBodyId : bodyPedagogy.anchor.node.cccId = 1964

def oldLawPreparation1982 : OldLawPreparationLink :=
  { summaryAnchor := pastoralAnchor1982
    bodyPedagogy := oldLawPedagogyAnchor1964
    linksToBodyId := rfl }

theorem oldLawPreparation1982_verified :
    oldLawPreparation1982.summaryAnchor.node.cccId = 1982 ∧
    oldLawPreparation1982.summaryAnchor.node.isInBrief = true ∧
    oldLawPreparation1982.bodyPedagogy.anchor.node.cccId = 1964 :=
  ⟨rfl, rfl, rfl⟩

/-! ### 8. *In Brief* Block `B57` (`1975..1986`) Entailments & Explicit Bridge Premises -/

theorem inBriefB57_structure_valid :
    blockValid inBriefBlock_57 = true ∧
    inBriefBlock_57.inBriefIds.length = 12 ∧
    inBriefBlock_57.bodyIds.length = 25 :=
  ⟨inBriefBlock_57_valid, rfl, rfl⟩

/-- Explicit bridge for `1976`: Aquinas `STh I-II, 90, 4` specifies promulgation by community head. -/
structure Bridge1976_Promulgation where
  promulgatedByCommunityHead : Bool
  matchesCompetentAuthorityRule :
    LawOrdinanceSpec → Bool
  holdsForCanonical : ∀ l, l.isCanonical = true → matchesCompetentAuthorityRule l = true

/-- Explicit bridge for `1978`: synthesizes `1954` Creator participation and `1956` human dignity. -/
structure Bridge1978_ImagoDignity where
  imageOfCreatorLinksParticipationToRights : Bool
  holdsForCanonical :
    ∀ (n : NaturalLawParticipation) (u : NaturalLawUniversality),
      n.isCanonical = true → u.isCanonical = true →
      imageOfCreatorLinksParticipationToRights = true

/-- Explicit bridge for `1981`: links `1961` rational truths with `1962` unheeded heart-inscription. -/
structure Bridge1981_RevealedBecauseUnheeded where
  mosaicRevelationAddressesHeartNeglect : Bool
  holdsForCanonical :
    ∀ (o : OldLawCovenantOrigin) (d : DecalogueOldLawSummary),
      o.isCanonical = true → d.isCanonical = true →
      mosaicRevelationAddressesHeartNeglect = true

/-- Explicit bridge for `1984`: combines `R4` Beatitudes fulfillment (`1967`) and `R3` heart reform (`1968`). -/
structure Bridge1984_BeatitudesAndHeart where
  promisesFulfilledByBeatitudes : BeatitudesFulfillmentAnchor → Bool
  holdsForBeatitudes :
    ∀ (b : BeatitudesFulfillmentAnchor),
      b.orientsPromisesToHeavenlyKingdom = true → promisesFulfilledByBeatitudes b = true

/-- Explicit bridge for `1986`: adds `LG 42 § 2` claim on counsels fostering ecclesial holiness. -/
structure Bridge1986_EcclesialHoliness where
  counselsFosterChurchHolinessSpecially : Bool
  holdsForCanonical :
    ∀ (p : PreceptCounselDistinction) (v : EvangelicalCounselsVocation),
      p.isCanonical = true → v.isCanonical = true →
      counselsFosterChurchHolinessSpecially = true

/-- Bundled explicit unstated/cross-source bridges for summary block `B57`. -/
structure B57BridgePack where
  b1976 : Bridge1976_Promulgation
  b1978 : Bridge1978_ImagoDignity
  b1981 : Bridge1981_RevealedBecauseUnheeded
  b1984 : Bridge1984_BeatitudesAndHeart
  b1986 : Bridge1986_EcclesialHoliness

/-! @provenance ccc_id=1975 span=0..167 register=R3_DEONTIC -/
/-- Summary proposition `1975`: biblical pedagogy prescribes beatitude path, proscribes evil. -/
def InBrief1975 (m : MoralLawDoctrine) : Prop :=
  m.pedagogy.isFatherlyInstruction = true ∧
  m.pedagogy.prescribesPathsToBeatitude = true ∧
  m.pedagogy.proscribesPathsOfEvil = true

theorem entail_inBrief_1975 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1975 m := by
  have hp : m.pedagogy.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [DivinePedagogyLaw.isCanonical, Bool.and_eq_true] at hp
  exact ⟨hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2⟩

/-! @provenance ccc_id=1976 span=0..148 register=R3_DEONTIC -/
/-- Summary proposition `1976`: rational ordinance for common good, promulgated by leader. -/
def InBrief1976 (m : MoralLawDoctrine) (br : Bridge1976_Promulgation) : Prop :=
  m.ordinance.directedToCommonGood = true ∧
  br.matchesCompetentAuthorityRule m.ordinance = true

theorem entail_inBrief_1976 (m : MoralLawDoctrine) (br : Bridge1976_Promulgation)
    (hcanon : m.isCanonical = true) :
    InBrief1976 m br := by
  have ho : m.ordinance.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hcg : m.ordinance.directedToCommonGood = true := by
    simp only [LawOrdinanceSpec.isCanonical, Bool.and_eq_true] at ho
    exact ho.1.1.1.1.1.2
  exact ⟨hcg, br.holdsForCanonical m.ordinance ho⟩

/-! @provenance ccc_id=1977 span=0..92 register=R1_ONTOLOGY -/
/-- Summary proposition `1977`: Christ as telos of law and sole bestower of divine justice. -/
def InBrief1977 (m : MoralLawDoctrine) : Prop :=
  m.christUnity.christIsEndOfLaw = true ∧
  m.christUnity.soleTeacherAndBestowerOfJustice = true

theorem entail_inBrief_1977 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1977 m := by
  have hc : m.christUnity.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [ChristologicalLawUnity.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.2, hc.1.2⟩

/-! @provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY -/
/-- Summary proposition `1978`: natural law participates in divine wisdom and grounds rights. -/
def InBrief1978 (m : MoralLawDoctrine) (br : Bridge1978_ImagoDignity) : Prop :=
  m.natParticipation.participatesInCreatorWisdomAndGoodness = true ∧
  m.natUniversality.expressesPersonDignity = true ∧
  m.natUniversality.determinesFundamentalRightsAndDuties = true ∧
  br.imageOfCreatorLinksParticipationToRights = true

theorem entail_inBrief_1978 (m : MoralLawDoctrine) (br : Bridge1978_ImagoDignity)
    (hcanon : m.isCanonical = true) :
    InBrief1978 m br := by
  have hp : m.natParticipation.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hu : m.natUniversality.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hbr := br.holdsForCanonical _ _ hp hu
  simp only [NaturalLawParticipation.isCanonical, NaturalLawUniversality.isCanonical,
    Bool.and_eq_true] at hp hu
  exact ⟨hp.1.1.1.1.1, hu.1.1.1.2, hu.1.1.2, hbr⟩

/-! @provenance ccc_id=1979 span=0..189 register=R3_DEONTIC -/
/-- Summary proposition `1979`: immutable, substantially valid, foundation for moral/civil rules. -/
def InBrief1979 (m : MoralLawDoctrine) : Prop :=
  m.natImmutability.immutableAcrossHistory = true ∧
  m.natImmutability.rulesRemainSubstantiallyValid = true ∧
  m.natSocialFoundation.groundsPersonalMoralRules = true ∧
  m.natSocialFoundation.groundsCivilLaw = true

theorem entail_inBrief_1979 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1979 m := by
  have hi : m.natImmutability.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hs : m.natSocialFoundation.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [NaturalLawImmutability.isCanonical, NaturalLawSocialFoundation.isCanonical,
    Bool.and_eq_true] at hi hs
  exact ⟨hi.1.1.1.1, hi.1.1.2, hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.2⟩

/-! @provenance ccc_id=1980 span=0..110 register=R3_DEONTIC -/
/-- Summary proposition `1980`: Old Law is first revealed stage, summed in Decalogue. -/
def InBrief1980 (m : MoralLawDoctrine) : Prop :=
  m.decalogue.isFirstStageOfRevealedLaw = true ∧
  m.decalogue.summedUpInTenCommandments = true

theorem entail_inBrief_1980 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1980 m := by
  have hd : m.decalogue.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.2
  simp only [DecalogueOldLawSummary.isCanonical, Bool.and_eq_true] at hd
  exact ⟨hd.1.1.1.1.1.1, hd.1.1.1.1.1.2⟩

/-! @provenance ccc_id=1981 span=0..138 register=R1_ONTOLOGY -/
/-- Summary proposition `1981`: Mosaic Law reveals rational truths neglected in the heart. -/
def InBrief1981 (m : MoralLawDoctrine) (br : Bridge1981_RevealedBecauseUnheeded) : Prop :=
  m.oldOrigin.containsNaturallyAccessibleTruths = true ∧
  m.decalogue.writtenBecauseUnheededInHeart = true ∧
  br.mosaicRevelationAddressesHeartNeglect = true

theorem entail_inBrief_1981 (m : MoralLawDoctrine) (br : Bridge1981_RevealedBecauseUnheeded)
    (hcanon : m.isCanonical = true) :
    InBrief1981 m br := by
  have ho : m.oldOrigin.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.2
  have hd : m.decalogue.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.2
  have hbr := br.holdsForCanonical _ _ ho hd
  simp only [OldLawCovenantOrigin.isCanonical, DecalogueOldLawSummary.isCanonical,
    Bool.and_eq_true] at ho hd
  exact ⟨ho.1.2, hd.2, hbr⟩

/-- Summary proposition `1982`: grounded directly in the verified pastoral linkage `1982 -> 1964`. -/
def InBrief1982 (link : OldLawPreparationLink) : Prop :=
  link.summaryAnchor.node.cccId = 1982 ∧
  link.bodyPedagogy.anchor.node.cccId = 1964 ∧
  link.bodyPedagogy.featureActive .pedagogyAndProphecy = true

theorem entail_inBrief_1982 :
    InBrief1982 oldLawPreparation1982 :=
  ⟨rfl, rfl, rfl⟩

/-! @provenance ccc_id=1983 span=0..215 register=R1_ONTOLOGY -/
/-- Summary proposition `1983`: New Law is Spirit grace via faith/charity, Sermon, sacraments. -/
def InBrief1983 (m : MoralLawDoctrine) : Prop :=
  m.newGrace.isGraceOfHolySpirit = true ∧
  m.newGrace.receivedByFaithInChrist = true ∧
  m.newGrace.operatesThroughCharity = true ∧
  m.newGrace.teachesViaSermonOnMount = true ∧
  m.newGrace.communicatesGraceViaSacraments = true

theorem entail_inBrief_1983 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1983 m := by
  have hg : m.newGrace.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.2
  simp only [NewLawGraceDefinition.isCanonical, Bool.and_eq_true] at hg
  exact ⟨hg.1.1.1.1.1, hg.1.1.1.1.2, hg.1.1.1.2, hg.1.1.2, hg.1.2⟩

/-! @provenance ccc_id=1984 span=0..214 register=R3_DEONTIC -/
/-- Summary proposition `1984`: fulfills/surpasses Old Law promises (Beatitudes) and precepts (heart). -/
def InBrief1984 (m : MoralLawDoctrine) (br : Bridge1984_BeatitudesAndHeart) : Prop :=
  m.sermonFulfillment.fulfillsAndReleasesHiddenPotential = true ∧
  m.sermonFulfillment.reformsHeartRootOfHumanActs = true ∧
  br.promisesFulfilledByBeatitudes beatitudesFulfillment1967 = true

theorem entail_inBrief_1984 (m : MoralLawDoctrine) (br : Bridge1984_BeatitudesAndHeart)
    (hcanon : m.isCanonical = true) :
    InBrief1984 m br := by
  have hs : m.sermonFulfillment.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.2
  simp only [SermonFulfillmentSpec.isCanonical, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1.1.1.2, hs.1.1.1.2, br.holdsForBeatitudes beatitudesFulfillment1967 rfl⟩

/-! @provenance ccc_id=1985 span=0..63 register=R1_ONTOLOGY -/
/-- Summary proposition `1985`: threefold title of love, grace, and freedom. -/
def InBrief1985 (m : MoralLawDoctrine) : Prop :=
  m.threeTitles.hasTitle .lawOfLove = true ∧
  m.threeTitles.hasTitle .lawOfGrace = true ∧
  m.threeTitles.hasTitle .lawOfFreedom = true

theorem entail_inBrief_1985 (m : MoralLawDoctrine) (hcanon : m.isCanonical = true) :
    InBrief1985 m := by
  have ht : m.threeTitles.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.2
  simp only [NewLawThreefoldTitles.isCanonical, allNewLawTitles, List.all_cons, List.all_nil,
    Bool.and_eq_true] at ht
  exact ⟨ht.1.1.1.1.1.1, ht.1.1.1.1.1.2.1, ht.1.1.1.1.1.2.2.1⟩

/-! @provenance ccc_id=1986 span=0..213 register=R3_DEONTIC -/
/-- Summary proposition `1986`: includes evangelical counsels fostering Church holiness. -/
def InBrief1986 (m : MoralLawDoctrine) (br : Bridge1986_EcclesialHoliness) : Prop :=
  m.preceptCounsel.includesEvangelicalCounsels = true ∧
  m.counselsVocation.counselsAreReadierMeans = true ∧
  br.counselsFosterChurchHolinessSpecially = true

theorem entail_inBrief_1986 (m : MoralLawDoctrine) (br : Bridge1986_EcclesialHoliness)
    (hcanon : m.isCanonical = true) :
    InBrief1986 m br := by
  have hp : m.preceptCounsel.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.2
  have hv : m.counselsVocation.isCanonical = true := by
    simp only [MoralLawDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.2
  have hbr := br.holdsForCanonical _ _ hp hv
  simp only [PreceptCounselDistinction.isCanonical, EvangelicalCounselsVocation.isCanonical,
    Bool.and_eq_true] at hp hv
  exact ⟨hp.1.1.1, hv.1.1.1.2, hbr⟩

/-- Joint entailment of all twelve `B57` summary entries (`1975..1986`) under explicit bridges. -/
theorem inBrief_B57_complete_entailment (m : MoralLawDoctrine) (bp : B57BridgePack)
    (hcanon : m.isCanonical = true) :
    InBrief1975 m ∧
    InBrief1976 m bp.b1976 ∧
    InBrief1977 m ∧
    InBrief1978 m bp.b1978 ∧
    InBrief1979 m ∧
    InBrief1980 m ∧
    InBrief1981 m bp.b1981 ∧
    InBrief1982 oldLawPreparation1982 ∧
    InBrief1983 m ∧
    InBrief1984 m bp.b1984 ∧
    InBrief1985 m ∧
    InBrief1986 m bp.b1986 :=
  ⟨ entail_inBrief_1975 m hcanon
  , entail_inBrief_1976 m bp.b1976 hcanon
  , entail_inBrief_1977 m hcanon
  , entail_inBrief_1978 m bp.b1978 hcanon
  , entail_inBrief_1979 m hcanon
  , entail_inBrief_1980 m hcanon
  , entail_inBrief_1981 m bp.b1981 hcanon
  , entail_inBrief_1982
  , entail_inBrief_1983 m hcanon
  , entail_inBrief_1984 m bp.b1984 hcanon
  , entail_inBrief_1985 m hcanon
  , entail_inBrief_1986 m bp.b1986 hcanon ⟩

/-! ### 9. Non-Degenerate Constructive Consistency Witness -/

private def witnessGraceGift : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def witnessSupernaturalLife : SupernaturalLife :=
  { grace := witnessGraceGift
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def witnessHumanFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def witnessCooperation : GraceFreeWillCooperation :=
  { grace := witnessGraceGift
    freedom := witnessHumanFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

private def witnessJustificationOrder : JustificationOrder :=
  { State := JustificationStateKind
    unjustifiedState := .unjustified
    justifiedState := .justified
    distinctStates := by intro h; cases h
    cooperation := witnessCooperation
    life := witnessSupernaturalLife
    firstGraceStrictlyUnmerited := true
    precedingGraceInitiatesConversion := true
    justificationRemitsSinAndSanctifies := true
    meritPossibleOnlyWithinGrace := true
    noStrictClaimOverGod := true
    freedomCooperatesWithoutPelagianSelfSalvation := true }

private def witnessLawHierarchy : LawHierarchy :=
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

private def witnessNegativePrecept : MoralPrecept :=
  { label := "prohibitDirectHarmToInnocent"
    polarity := .negativeUniversal
    bindsSemperEtProSemper := true
    admitsNoProportionateException := true
    permitsPrudentialApplication := false }

private def witnessPositivePrecept : MoralPrecept :=
  { label := "promoteCommonGoodByJustice"
    polarity := .positiveAffirmative
    bindsSemperEtProSemper := false
    admitsNoProportionateException := false
    permitsPrudentialApplication := true }

private def witnessPreceptPolarity : MoralPreceptPolarity :=
  { negativeSample := witnessNegativePrecept
    positiveSample := witnessPositivePrecept
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

/-- Concrete two-element statute domain separating just and unjust positive enactments. -/
inductive WitnessCivilStatute where
  | protectInnocentLife
  | licenseUnjustHarm
  deriving DecidableEq, Repr, BEq

/-- Concrete non-degenerate model witness instantiating `MoralLawDoctrine`. -/
def canonicalMoralLawWitness : MoralLawDoctrine :=
  { kernelJustification := witnessJustificationOrder
    kernelPrecepts := witnessPreceptPolarity
    opener :=
      { calledToBeatitude := true
        woundedBySin := true
        requiresDivineSalvation := true
        helpedInChristByGuidingLaw := true
        sustainedByGrace := true
        cooperation := witnessCooperation }
    pedagogy :=
      { workOfDivineWisdom := true
        isFatherlyInstruction := true
        prescribesPathsToBeatitude := true
        proscribesPathsOfEvil := true
        firmInPrecepts := true
        lovableInPromises := true }
    ordinance :=
      { enactedByCompetentAuthority := true
        directedToCommonGood := true
        presupposesRationalOrderOfCreation := true
        ultimateTruthInEternalLaw := true
        declaredByReasonAsProvidenceParticipation := true
        distinguishesRationalSubjectsFromAnimals := true
        governsByReasonAndFreedomInObedience := true }
    expressions :=
      { includesExpression := fun _ => true
        interrelatedUnity := true
        eternalLawIsUltimateSource := true
        revealedComprisesOldAndNew := true
        kernelHierarchy := witnessLawHierarchy }
    christUnity :=
      { fullnessAndUnityInChrist := true
        christIsPersonalWayOfPerfection := true
        christIsEndOfLaw := true
        soleTeacherAndBestowerOfJustice := true
        justificationThroughFaithInChrist := true }
    natParticipation :=
      { participatesInCreatorWisdomAndGoodness := true
        grantsMasteryAndSelfGovernance := true
        discernsGoodFromEvilAndTruthFromLie := true
        inscribedInEveryHumanSoul := true
        hasBindingForceOfLaw := true
        interpretsHigherDivineReason := true
        forceRequiresHigherReason := fun _ => rfl }
    natFirstPrecepts :=
      { showsWayToGoodAndFinalEnd := true
        statesFirstEssentialPrecepts := true
        hingesOnDesireAndSubmissionToGod := true
        hingesOnEqualityOfNeighbor := true
        principalPreceptsInDecalogue := true
        natureReference := .rationalHumanNature
        natureIsRationalHuman := rfl
        lightPlacedByGodAtCreation := true }
    natUniversality :=
      { presentInEveryHeart := true
        establishedByReason := true
        preceptsUniversalOverAllPersons := true
        expressesPersonDignity := true
        determinesFundamentalRightsAndDuties := true
        contraryStatuteForbidden := true
        cannotBeAbrogated := true }
    natApplication :=
      { applicationVariesByContext := true
        considersPlaceTimeCircumstances := true
        remainsCommonBindingRuleAcrossCultures := true
        imposesCommonPrinciplesBeyondDifferences := true }
    natImmutability :=
      { immutableAcrossHistory := true
        subsistsUnderCustomFlux := true
        rulesRemainSubstantiallyValid := true
        cannotBeDestroyedFromHeart := true
        reemergesEvenAfterRejection := true }
    natSocialFoundation :=
      { Statute := WitnessCivilStatute
        justCivilSample := .protectInnocentLife
        unjustCivilSample := .licenseUnjustHarm
        distinctCivilSamples := by intro h; cases h
        derivationOf := fun
          | .protectInnocentLife => .conclusionFromPrinciples
          | .licenseUnjustHarm => .positiveJuridicalAddition
        consistentWithNatural := fun
          | .protectInnocentLife => true
          | .licenseUnjustHarm => false
        morallyBinding := fun
          | .protectInnocentLife => true
          | .licenseUnjustHarm => false
        groundsPersonalMoralRules := true
        groundsHumanCommunity := true
        groundsCivilLaw := true
        supportsDerivationMode := fun _ => true
        justSampleConsistent := rfl
        justSampleBinding := rfl
        unjustSampleViolatesNatural := rfl
        bindingImpliesConsistent := by
          intro s hbind
          cases s
          · rfl
          · cases hbind }
    natEpistemic :=
      { perceivedClearlyByAllWithoutAid := false
        sinfulHumanityNeedsGraceAndRevelation := true
        enablesFacilityCertaintyNoError := true
        preparesFoundationForRevealedLawAndGrace := true }
    oldOrigin :=
      { israelChosenForLawRevelation := true
        preparesComingOfChrist := true
        containsNaturallyAccessibleTruths := true
        authenticatedWithinSalvationCovenant := true }
    decalogue :=
      { isFirstStageOfRevealedLaw := true
        summedUpInTenCommandments := true
        groundsImagoDeiVocation := true
        prohibitsOppositionToGodNeighborLove := true
        prescribesEssentialsOfLove := true
        offersLightAndProtectionToConscience := true
        writtenBecauseUnheededInHeart := true }
    oldLimit :=
      { rolePresent := fun _ => true
        holySpiritualAndGood := true
        remainsImperfect := true
        givesSpiritGraceToFulfill := false
        removesSinByItself := false
        disclosesConcupiscence := true
        preparesConversionAndFaith := true
        enduringTeaching := true }
    newInterior :=
      { perfectsNaturalAndRevealedLawOnEarth := true
        workOfChrist := true
        expressedInSermonOnMount := true
        workOfHolySpirit := true
        interiorLawOfCharityInHeart := true }
    newGrace :=
      { isGraceOfHolySpirit := true
        receivedByFaithInChrist := true
        operatesThroughCharity := true
        teachesViaSermonOnMount := true
        communicatesGraceViaSacraments := true
        life := witnessSupernaturalLife }
    sermonFulfillment :=
      { abolishesOldMoralPrecepts := false
        fulfillsAndReleasesHiddenPotential := true
        revealsDivineAndHumanTruth := true
        reformsHeartRootOfHumanActs := true
        formsFaithHopeCharityAndVirtues := true
        imitatesHeavenlyFatherPerfection := true
        enjoinsEnemyForgivenessAndPrayer := true }
    religiousActs :=
      { practicesAct := fun _ => true
        intendedAudience := .secretFatherInHeaven
        directedToSecretFather := rfl
        lordsPrayerIsItsPrayer := true }
    choiceAndRule :=
      { demandsChoiceBetweenTwoWays := true
        chosenWay := .wayOfLifeAndCharity
        choosesLifeWay := rfl
        requiresPracticingLordsWords := true
        summedUpInGoldenRule := true
        containedInNewCommandmentOfLove := true }
    apostolicCatechesis :=
      { supplementsSermonWithApostolicAuthority := true
        themeIncluded := fun _ => true
        anchorsConscienceCasesInChristAndChurch := true }
    threeTitles :=
      { hasTitle := fun _ => true
        actsFromInfusedLoveNotFear := true
        confersStrengthByFaithAndSacraments := true
        freesFromOldRitualObservances := true
        inclinesSpontaneouslyViaCharity := true
        priorStatus := .unknowingServant
        elevatedStatus := .adoptedSonAndHeir
        distinctStatuses := by intro h; cases h
        elevatedIsSonAndHeir := rfl }
    preceptCounsel :=
      { includesEvangelicalCounsels := true
        preceptAim := .removeIncompatibilityWithCharity
        counselAim := .removeHindranceToCharityGrowth
        preceptAimCorrect := rfl
        counselAimCorrect := rfl
        distinguishedByRelationToCharity := true }
    counselsVocation :=
      { manifestsFullnessAndVitalityOfCharity := true
        perfectionConsistsInLovePrecepts := true
        counselsAreReadierMeans := true
        everyPersonRequiredToKeepAllCounsels := false
        adaptedToPersonalVocationAndStrength := true
        charityOrdersRankTimeAndValue := true } }

/-- Constructive bridge pack witnessing all explicit `B57` bridges. -/
def canonicalB57BridgePack : B57BridgePack :=
  { b1976 :=
      { promulgatedByCommunityHead := true
        matchesCompetentAuthorityRule := fun l => l.enactedByCompetentAuthority
        holdsForCanonical := by
          intro l hl
          simp only [LawOrdinanceSpec.isCanonical, Bool.and_eq_true] at hl
          exact hl.1.1.1.1.1.1 }
    b1978 :=
      { imageOfCreatorLinksParticipationToRights := true
        holdsForCanonical := fun _ _ _ _ => rfl }
    b1981 :=
      { mosaicRevelationAddressesHeartNeglect := true
        holdsForCanonical := fun _ _ _ _ => rfl }
    b1984 :=
      { promisesFulfilledByBeatitudes := fun b => b.orientsPromisesToHeavenlyKingdom
        holdsForBeatitudes := fun _ hb => hb }
    b1986 :=
      { counselsFosterChurchHolinessSpecially := true
        holdsForCanonical := fun _ _ _ _ => rfl } }

/-- Master satisfiability and non-degeneracy witness theorem for Article 1 (`1949..1986`). -/
theorem moralLawDoctrine_satisfiable_and_nondegenerate :
    canonicalMoralLawWitness.isCanonical = true ∧
    canonicalMoralLawWitness.expressions.kernelHierarchy.eternalLaw ≠
      canonicalMoralLawWitness.expressions.kernelHierarchy.naturalLaw ∧
    canonicalMoralLawWitness.natSocialFoundation.justCivilSample ≠
      canonicalMoralLawWitness.natSocialFoundation.unjustCivilSample ∧
    canonicalMoralLawWitness.threeTitles.priorStatus ≠
      canonicalMoralLawWitness.threeTitles.elevatedStatus ∧
    canonicalMoralLawWitness.preceptCounsel.preceptAim ≠
      canonicalMoralLawWitness.preceptCounsel.counselAim ∧
    canonicalMoralLawWitness.kernelPrecepts.negativeSample.polarity ≠
      canonicalMoralLawWitness.kernelPrecepts.positiveSample.polarity := by
  refine ⟨by decide,
    canonicalMoralLawWitness.expressions.kernelHierarchy.eternalNeNatural,
    canonicalMoralLawWitness.natSocialFoundation.distinctCivilSamples,
    canonicalMoralLawWitness.threeTitles.distinctStatuses,
    precept_and_counsel_aims_distinct,
    canonicalMoralLawWitness.kernelPrecepts.distinctPolarities⟩

/-- Joint witness confirming `B57` summary entailment on `canonicalMoralLawWitness`. -/
theorem canonical_B57_entailment_witness :
    InBrief1975 canonicalMoralLawWitness ∧
    InBrief1976 canonicalMoralLawWitness canonicalB57BridgePack.b1976 ∧
    InBrief1977 canonicalMoralLawWitness ∧
    InBrief1978 canonicalMoralLawWitness canonicalB57BridgePack.b1978 ∧
    InBrief1979 canonicalMoralLawWitness ∧
    InBrief1980 canonicalMoralLawWitness ∧
    InBrief1981 canonicalMoralLawWitness canonicalB57BridgePack.b1981 ∧
    InBrief1982 oldLawPreparation1982 ∧
    InBrief1983 canonicalMoralLawWitness ∧
    InBrief1984 canonicalMoralLawWitness canonicalB57BridgePack.b1984 ∧
    InBrief1985 canonicalMoralLawWitness ∧
    InBrief1986 canonicalMoralLawWitness canonicalB57BridgePack.b1986 :=
  inBrief_B57_complete_entailment canonicalMoralLawWitness canonicalB57BridgePack (by decide)

end FormalCCC.BlindB.Pillar3.MoralLaw
