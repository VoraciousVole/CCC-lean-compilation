import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_13_CreationOfMan`
(`CCC 355..384`):
- Tier 1 cluster (`30/30` paragraphs: `28 R1_ONTOLOGY`, `2 R3_DEONTIC`,
  aligned with `inBriefBlock_11` / `B11`)
- Substantive anthropology of *imago Dei* (`355..359`), fivefold unity of
  humanity (`360`), and `R3_DEONTIC` human solidarity (`361`, via `Kernel.Deontic`)
- Hylomorphic body-soul unity (`362..368`) grounded directly in
  `FormalCCC.Kernel.CreedExt.CompositeHumanNature` (*anima forma corporis*,
  immediate divine creation of each immortal soul, non-duality of soul/spirit,
  and existential heart)
- Sexual differentiation, equal dignity, spousal complementarity, and
  anti-anthropomorphic analogical divine transcendence (`369..372`) grounded in
  `Kernel.Ontology.AnalogicalPredicationSystem`, `CreatorDomain`, and `CreatureDomain`
- `R3_DEONTIC` stewardship vs. arbitrary domination (`373` via `Kernel.Deontic`)
- Original holiness, original justice, freedom from triple concupiscence, and
  paradisal harmony prior to the fall (`374..379`, `Kernel.Core.GraceGift`,
  `SupernaturalLife`)
- Anti-dualism, anti-traducianism, anti-univocity, and anti-domination theorems
- *In Brief* entailments (`380..384`): direct entailment for `382` (zero external
  bridges) and direct Body cores (`380, 383, 384`) cleanly separated from
  explicit unassumed bridge hypotheses (`Bridge380, Bridge381, Bridge383, Bridge384`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.CreationOfMan

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata & All 30 Paragraph Nodes (`CCC 355..384`) -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
Cluster descriptor for `P1_13_CreationOfMan` (`CCC 355..384`, Tier 1).
-/
def clusterRef_P1_13 : ClusterRef :=
  { clusterId := "P1_13_CreationOfMan"
    pillar := 1
    startId := 355
    endId := 384
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen07 : p1Chunk07.length = 50 := p1Chunk07_len

/-- @provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY -/
def node355 : ParagraphNode := p1Chunk07[4]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY -/
def node356 : ParagraphNode := p1Chunk07[5]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY -/
def node357 : ParagraphNode := p1Chunk07[6]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY -/
def node358 : ParagraphNode := p1Chunk07[7]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY -/
def node359 : ParagraphNode := p1Chunk07[8]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY -/
def node360 : ParagraphNode := p1Chunk07[9]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=361 span=0..156 register=R3_DEONTIC -/
def node361 : ParagraphNode := p1Chunk07[10]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY -/
def node362 : ParagraphNode := p1Chunk07[11]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY -/
def node363 : ParagraphNode := p1Chunk07[12]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY -/
def node364 : ParagraphNode := p1Chunk07[13]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY -/
def node365 : ParagraphNode := p1Chunk07[14]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY -/
def node366 : ParagraphNode := p1Chunk07[15]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY -/
def node367 : ParagraphNode := p1Chunk07[16]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY -/
def node368 : ParagraphNode := p1Chunk07[17]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY -/
def node369 : ParagraphNode := p1Chunk07[18]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY -/
def node370 : ParagraphNode := p1Chunk07[19]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY -/
def node371 : ParagraphNode := p1Chunk07[20]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY -/
def node372 : ParagraphNode := p1Chunk07[21]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=373 span=0..373 register=R3_DEONTIC -/
def node373 : ParagraphNode := p1Chunk07[22]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY -/
def node374 : ParagraphNode := p1Chunk07[23]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY -/
def node375 : ParagraphNode := p1Chunk07[24]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY -/
def node376 : ParagraphNode := p1Chunk07[25]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY -/
def node377 : ParagraphNode := p1Chunk07[26]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY -/
def node378 : ParagraphNode := p1Chunk07[27]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY -/
def node379 : ParagraphNode := p1Chunk07[28]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY -/
def node380 : ParagraphNode := p1Chunk07[29]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
def node381 : ParagraphNode := p1Chunk07[30]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY -/
def node382 : ParagraphNode := p1Chunk07[31]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY -/
def node383 : ParagraphNode := p1Chunk07[32]'(by rw [hLen07]; omega)
/-- @provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY -/
def node384 : ParagraphNode := p1Chunk07[33]'(by rw [hLen07]; omega)

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Ordered sequence of all 30 structural nodes (`CCC 355..384`) in `P1_13_CreationOfMan`.
-/
def creationOfManNodes : List ParagraphNode :=
  [node355, node356, node357, node358, node359, node360, node361, node362, node363, node364,
   node365, node366, node367, node368, node369, node370, node371, node372, node373, node374,
   node375, node376, node377, node378, node379, node380, node381, node382, node383, node384]

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Verification that `clusterRef_P1_13`, `inBriefBlock_11` (`B11`), and all 30 nodes align
(`28 R1_ONTOLOGY`, `2 R3_DEONTIC`, `0 R2_SACRAMENTAL`, `0 R4_PASTORAL`; IDs `355..384`).
-/
theorem clusterAndBlock_B11_consistent :
    clusterRef_P1_13.isValid = true ∧
    blockValid inBriefBlock_11 = true ∧
    creationOfManNodes.length = 30 ∧
    creationOfManNodes.map (·.cccId) =
      inBriefBlock_11.bodyIds ++ inBriefBlock_11.inBriefIds ∧
    inBriefBlock_11.inBriefIds = [380, 381, 382, 383, 384] ∧
    creationOfManNodes.all nodeValid = true ∧
    creationOfManNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 28 ∧
    creationOfManNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 2 ∧
    creationOfManNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    creationOfManNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Anthropological Taxonomies (`CCC 355, 360, 369, 377`) -/

/--
@provenance ccc_id=355 span=114..329 register=R1_ONTOLOGY
Fourfold structural uniqueness of humanity from `Gen 1:27` (`CCC 355`):
divine image, cosmic synthesis of spirit and matter, sexual differentiation, and divine friendship.
-/
inductive HumanUniquePlaceFacet where
  | imagoDei
  | spiritualMaterialSynthesis
  | maleAndFemale
  | divineFriendship
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
Fivefold unity of the human family rooted in common origin (`CCC 360`, `Acts 17:26`):
origin, hylomorphic nature, earthly mission and sustenance right, supernatural goal, and redemption.
-/
inductive HumanUnityDimension where
  | commonOriginInGod
  | sharedBodySoulNature
  | sharedMissionAndEarthRight
  | sharedSupernaturalEndAndMeans
  | universalRedemptionInChrist
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
Binary sexual differentiation within the one human nature (`CCC 369..372`).
-/
inductive BiologicalSexKind where
  | maleSex
  | femaleSex
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=377 span=172..378 register=R1_ONTOLOGY
Threefold concupiscence (`1 Jn 2:16`) absent in prelapsarian integrity (`CCC 377`).
-/
inductive TripleConcupiscenceKind where
  | sensualPleasureSubjugation
  | earthlyGoodsCovetousness
  | antiRationalSelfAssertion
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: Substantive Body Doctrine (`CCC 355..379`) -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
*Imago Dei*, personhood (*someone* vs. *something*), Christological illumination,
fivefold human unity, and `R3_DEONTIC` solidarity law (`CCC 355..361`).
-/
structure ImagoDeiAndHumanSolidarity where
  freedom : HumanFreedom
  solidarityAct : MoralAct
  exclusionaryDiscriminationAct : MoralAct
  facetAffirmed : HumanUniquePlaceFacet → Prop
  unityAffirmed : HumanUnityDimension → Prop
  /-- @provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY -/
  fourfoldGenesisPlaceAffirmed : ∀ f : HumanUniquePlaceFacet, facetAffirmed f
  /-- @provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY -/
  soleVisibleCreatureWilledForSelfToKnowAndLoveGod : Bool
  /-- @provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY -/
  personalSubjectSelfGiftAndCovenantCall :
    freedom.isAuthenticExercise = true ∧
    freedom.hasReasonAndWill = true ∧
    freedom.freeConsent = true ∧
    freedom.cooperatingWithGrace = true
  /-- @provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY -/
  cosmosOrderedForManAndManOffersCosmosToGod : Bool
  /-- @provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY -/
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology : Bool
  /-- @provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY -/
  fivefoldHumanRaceUnityAndEarthlyRight : ∀ u : HumanUnityDimension, unityAffirmed u
  /-- @provenance ccc_id=361 span=0..156 register=R3_DEONTIC -/
  solidarityAndCharityRespectingCulturalVariety :
    solidarityAct.isDeliberate = true ∧
    solidarityAct.isIntegralGood = true ∧
    solidarityAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=361 span=0..156 register=R3_DEONTIC -/
  antiFraternalExclusionIntrinsicallyEvil :
    exclusionaryDiscriminationAct.isDeliberate = true ∧
    exclusionaryDiscriminationAct.object.isIntrinsicallyDisordered = true

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
Hylomorphic human anthropology (`CCC 362..368`) grounded directly in
`Kernel.CreedExt.CompositeHumanNature`: bodily-spiritual unity, bodily dignity and
prohibition of bodily contempt (`364`), Vienne *anima forma corporis* (`365`),
immediate divine creation and immortality of the soul (`366`), anti-soul-duality (`367`),
and biblical heart (`368`).
-/
structure HylomorphicBodySoulUnity where
  composite : CompositeHumanNature
  bodyHonorAct : MoralAct
  bodyDespisingAct : MoralAct
  /-- @provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY -/
  corporealAndSpiritualWholeWilledByGod :
    composite.hasMaterialBody = true ∧
    composite.hasSpiritualSoul = true ∧
    composite.isCanonical = true
  /-- @provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY -/
  soulDenotesLifeOrInnermostSpiritualPrinciple : Bool
  /-- @provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY -/
  bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty :
    composite.bodyIsGood = true ∧
    bodyHonorAct.isDeliberate = true ∧
    bodyHonorAct.isIntegralGood = true ∧
    bodyHonorAct.evaluateObjective = .morallyGood ∧
    bodyDespisingAct.isDeliberate = true ∧
    bodyDespisingAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY -/
  animaFormaCorporisFormsSingleNature :
    composite.soulIsFormOfBody = true ∧
    composite.formsSingleHumanNature = true
  /-- @provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY -/
  immediateDivineSoulCreationAndImmortalResurrection :
    composite.soulOrigin = .immediateCreationByGod ∧
    composite.soulIsImmortal = true ∧
    composite.bodyReunitedAtResurrection = true
  /-- @provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY -/
  spiritOrderingIntroducesNoSoulDuality :
    composite.noDualityInSoul = true ∧
    composite.spiritOrderedToSupernaturalEnd = true
  /-- @provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY -/
  heartIsExistentialCenterOfDecisionForOrAgainstGod : Bool

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Sexual equality and complementarity (`369, 371..372`), analogical divine transcendence
over sexual difference (`370` via `AnalogicalPredicationSystem`), and `R3_DEONTIC`
stewardship vs. destructive domination (`373` via `Kernel.Deontic`).
-/
structure MaleFemaleDignityAndStewardship where
  analogical : AnalogicalPredicationSystem
  creatorDomain : CreatorDomain
  humanCreatureDomain : CreatureDomain
  stewardshipAct : MoralAct
  arbitraryDominationAct : MoralAct
  godEntity : analogical.Entity
  maleEntity : analogical.Entity
  femaleEntity : analogical.Entity
  PartnerCandidate : Type
  isHumanPerson : PartnerCandidate → Prop
  isAnimalCreature : PartnerCandidate → Prop
  eligibleHumanPartner : PartnerCandidate → Prop
  personalDignityEqual : BiologicalSexKind → Prop
  reflectsDivinePerfections : BiologicalSexKind → Prop
  /-- @provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY -/
  equalDignityAndGoodDifferentiation :
    humanCreatureDomain.isSexDifferentiated = true ∧
    (∀ s : BiologicalSexKind, personalDignityEqual s ∧ reflectsDivinePerfections s)
  /-- @provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY -/
  godPureSpiritTranscendsSexYetPerfectionsReflect :
    analogical.isCreator godEntity ∧
    analogical.isCreature maleEntity ∧
    analogical.isCreature femaleEntity ∧
    creatorDomain.isInfinite = true ∧
    creatorDomain.isSimple = true ∧
    maleEntity ≠ femaleEntity
  /-- @provenance ccc_id=370 span=0..145 register=R1_ONTOLOGY -/
  godNeitherMaleNorFemale : Bool
  /-- @provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY -/
  willedForEachOtherAnimalsIncapableOfPartnership :
    (∀ p : PartnerCandidate, isAnimalCreature p → ¬ eligibleHumanPartner p) ∧
    (∃ m f : PartnerCandidate,
      isHumanPerson m ∧ isHumanPerson f ∧ m ≠ f ∧
      eligibleHumanPartner m ∧ eligibleHumanPartner f)
  /-- @provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY -/
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation : Bool
  /-- @provenance ccc_id=373 span=0..373 register=R3_DEONTIC -/
  providentStewardshipGoodVsDestructiveDomination :
    stewardshipAct.isDeliberate = true ∧
    stewardshipAct.isIntegralGood = true ∧
    stewardshipAct.evaluateObjective = .morallyGood ∧
    arbitraryDominationAct.isDeliberate = true ∧
    arbitraryDominationAct.object.isIntrinsicallyDisordered = true

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Prelapsarian integrity (`CCC 374..379`): original friendship and harmony surpassed only
by Christ's new creation (`374`), original holiness and justice (`375`, `GraceGift`,
`SupernaturalLife`), immunity from suffering and death (`376`), self-mastery immune
from triple concupiscence (`377`), garden work as collaboration (`378`), and prospective
forfeiture through first parents' sin (`379`).
-/
structure OriginalJusticeAndHarmony where
  originalGrace : GraceGift
  originalSupernaturalLife : SupernaturalLife
  immuneFromConcupiscence : TripleConcupiscenceKind → Prop
  /-- @provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY -/
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation : Bool
  /-- @provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY -/
  firstParentsConstitutedInOriginalHolinessAndJustice :
    originalSupernaturalLife.grace = originalGrace ∧
    originalSupernaturalLife.isActive = true ∧
    originalGrace.sanctifyingGrace = true ∧
    originalGrace.gratuitouslyGiven = true
  /-- @provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY -/
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate : Bool
  /-- @provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY -/
  selfMasteryFreeFromTripleConcupiscence :
    ∀ k : TripleConcupiscenceKind, immuneFromConcupiscence k
  /-- @provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY -/
  gardenWorkAsJoyfulCollaborationWithCreator : Bool
  /-- @provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY -/
  originalHarmonyForeseenYetLostByFirstParentsSin : Bool

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Complete Body doctrine for `inBriefBlock_11` (`CCC 355..379`), capturing strictly Body-attested
claims while isolating explicit unassumed `Prop` slots for *In Brief* bridges (`380..384`).
-/
structure CreationOfManBodyDoctrine where
  imagoDei : ImagoDeiAndHumanSolidarity
  hylomorphism : HylomorphicBodySoulUnity
  maleFemale : MaleFemaleDignityAndStewardship
  originalState : OriginalJusticeAndHarmony
  /-- Unassumed semantic slots for *In Brief* nuances (`CCC 380, 381, 383, 384`). -/
  epFourFatherFormedLikenessAndRuleOverCreatures : Prop
  predestinedToReproduceIncarnateSonFirstbornOfBrethren : Prop
  partnershipConstitutesFirstFormOfCommunionGS12 : Prop
  fromFriendshipFlowedHappinessInParadiseForManAndWoman : Prop
  /-- Body boolean invariants attested in `CCC 356, 358..359, 363, 368, 370, 372, 374, 376, 378..379`. -/
  bodyCoreFlagsHold :
    imagoDei.soleVisibleCreatureWilledForSelfToKnowAndLoveGod = true ∧
    imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true ∧
    imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true ∧
    hylomorphism.soulDenotesLifeOrInnermostSpiritualPrinciple = true ∧
    hylomorphism.heartIsExistentialCenterOfDecisionForOrAgainstGod = true ∧
    maleFemale.godNeitherMaleNorFemale = true ∧
    maleFemale.notHalfMadeButComplementaryCommunionAndProcreativeCooperation = true ∧
    originalState.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation = true ∧
    originalState.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate = true ∧
    originalState.gardenWorkAsJoyfulCollaborationWithCreator = true ∧
    originalState.originalHarmonyForeseenYetLostByFirstParentsSin = true

/-! ## Section 3: Anti-Dualism, Anti-Traducianism, Anti-Univocity & Anti-Domination -/

/--
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
Anti-dualism and anti-traducianism theorem (`CCC 364..367`) via
`Kernel.CreedExt.compositeHumanNature_blocks_substance_dualism_and_traducianism`:
1. Blocks Cartesian/Gnostic two-substance dualism (`formsSingleHumanNature = true`,
   `soulIsFormOfBody = true`, `bodyIsGood = true`, `bodyDespisingAct = .morallyEvil`);
2. Blocks traducianism (`soulOrigin ≠ .parentalGeneration`) and preexistent emanationism
   (`soulOrigin ≠ .preexistentEmanation`);
3. Preserves soul immortality, bodily resurrection reunion, and single non-divided soul.
-/
theorem creationOfMan_anti_dualism_and_anti_traducianism
    (B : CreationOfManBodyDoctrine) :
    B.hylomorphism.composite.formsSingleHumanNature = true ∧
    B.hylomorphism.composite.soulIsFormOfBody = true ∧
    B.hylomorphism.composite.bodyIsGood = true ∧
    B.hylomorphism.composite.noDualityInSoul = true ∧
    B.hylomorphism.composite.soulIsImmortal = true ∧
    B.hylomorphism.composite.bodyReunitedAtResurrection = true ∧
    B.hylomorphism.composite.soulOrigin = .immediateCreationByGod ∧
    B.hylomorphism.composite.soulOrigin ≠ .parentalGeneration ∧
    B.hylomorphism.composite.soulOrigin ≠ .preexistentEmanation ∧
    B.hylomorphism.bodyHonorAct.evaluateObjective = .morallyGood ∧
    B.hylomorphism.bodyDespisingAct.evaluateObjective = .morallyEvil := by
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism
    B.hylomorphism.composite B.hylomorphism.corporealAndSpiritualWholeWilledByGod.2.2
  have hdesp := intrinsic_evil_object_never_good
    B.hylomorphism.bodyDespisingAct
    B.hylomorphism.bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty.2.2.2.2.1
    B.hylomorphism.bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty.2.2.2.2.2
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.2.2.2.2.1, hcomp.2.2.2.2.2.1, hcomp.2.2.2.2.2.2.2,
    B.hylomorphism.immediateDivineSoulCreationAndImmortalResurrection.2.2,
    hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
    B.hylomorphism.bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty.2.2.2.1, hdesp⟩

/--
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Anti-univocity, sexual equality, and `Kernel.Deontic` stewardship theorem (`CCC 361, 369..373`):
1. `AnalogicalPredicationSystem` separates divine pure spirit from sexed humanity (`godEntity ≠ maleEntity`,
   `godEntity ≠ femaleEntity`), while blocking anthropomorphic gender projection onto God;
2. Preserves real sexual distinctness (`maleSex ≠ femaleSex`) alongside equal personal dignity;
3. Blocks arbitrary destructive domination (`arbitraryDominationAct = .morallyEvil`) and
   anti-fraternal discrimination (`exclusionaryDiscriminationAct = .morallyEvil`) via
   `intrinsic_evil_object_never_good`.
-/
theorem creationOfMan_anti_univocity_and_anti_domination
    (B : CreationOfManBodyDoctrine) :
    (B.maleFemale.godEntity ≠ B.maleFemale.maleEntity ∧
     B.maleFemale.godEntity ≠ B.maleFemale.femaleEntity ∧
     B.maleFemale.maleEntity ≠ B.maleFemale.femaleEntity ∧
     B.maleFemale.godNeitherMaleNorFemale = true ∧
     B.maleFemale.humanCreatureDomain.isSexDifferentiated = true ∧
     BiologicalSexKind.maleSex ≠ BiologicalSexKind.femaleSex) ∧
    (B.imagoDei.solidarityAct.evaluateObjective = .morallyGood ∧
     B.imagoDei.exclusionaryDiscriminationAct.evaluateObjective = .morallyEvil ∧
     B.maleFemale.stewardshipAct.evaluateObjective = .morallyGood ∧
     B.maleFemale.arbitraryDominationAct.evaluateObjective = .morallyEvil) := by
  have hgm := analogical_separates_creator_and_creature B.maleFemale.analogical
    B.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect.1
    B.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect.2.1
  have hgf := analogical_separates_creator_and_creature B.maleFemale.analogical
    B.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect.1
    B.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect.2.2.1
  have hexcl := intrinsic_evil_object_never_good
    B.imagoDei.exclusionaryDiscriminationAct
    B.imagoDei.antiFraternalExclusionIntrinsicallyEvil.1
    B.imagoDei.antiFraternalExclusionIntrinsicallyEvil.2
  have hdom := intrinsic_evil_object_never_good
    B.maleFemale.arbitraryDominationAct
    B.maleFemale.providentStewardshipGoodVsDestructiveDomination.2.2.2.1
    B.maleFemale.providentStewardshipGoodVsDestructiveDomination.2.2.2.2
  refine ⟨⟨hgm, hgf, B.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect.2.2.2.2.2,
    B.bodyCoreFlagsHold.2.2.2.2.2.1,
    B.maleFemale.equalDignityAndGoodDifferentiation.1, ?_⟩,
    ⟨B.imagoDei.solidarityAndCharityRespectingCulturalVariety.2.2, hexcl,
     B.maleFemale.providentStewardshipGoodVsDestructiveDomination.2.2.1, hdom⟩⟩
  intro h; cases h

/-! ## Section 4: *In Brief* Targets (`CCC 380..384`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
*In Brief* `CCC 380`: Eucharistic Prayer IV address to the Father forming humanity
in His likeness and appointing stewardship over all creatures in Creator service.
-/
structure InBrief380 (B : CreationOfManBodyDoctrine) : Prop where
  /-- @provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY -/
  fatherFormedLikenessServiceAndStewardship :
    B.imagoDei.facetAffirmed .imagoDei ∧
    B.imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true ∧
    B.maleFemale.stewardshipAct.evaluateObjective = .morallyGood ∧
    B.epFourFatherFormedLikenessAndRuleOverCreatures

/--
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
*In Brief* `CCC 381`: predestination to bear the image of the incarnate Son (`Col 1:15`),
firstborn among many brothers and sisters (`Eph 1:3-6`, `Rom 8:29`).
-/
structure InBrief381 (B : CreationOfManBodyDoctrine) : Prop where
  /-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
  predestinedToIncarnateSonImage :
    B.imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true ∧
    B.predestinedToReproduceIncarnateSonFirstbornOfBrethren

/--
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
*In Brief* `CCC 382`: substantial body-soul unity (*GS* 14 § 1) paired with faith's
teaching on immediate divine creation of each immortal spiritual soul.
-/
structure InBrief382 (B : CreationOfManBodyDoctrine) : Prop where
  /-- @provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY -/
  bodySoulUnityAndImmediateImmortalSoulCreation :
    B.hylomorphism.composite.hasMaterialBody = true ∧
    B.hylomorphism.composite.hasSpiritualSoul = true ∧
    B.hylomorphism.composite.soulIsFormOfBody = true ∧
    B.hylomorphism.composite.formsSingleHumanNature = true ∧
    B.hylomorphism.composite.soulOrigin = .immediateCreationByGod ∧
    B.hylomorphism.composite.soulIsImmortal = true

/--
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
*In Brief* `CCC 383`: non-solitary creation as male and female (`Gen 1:27`), where this
partnership constitutes the primordial form of interpersonal communion (*GS* 12 § 4).
-/
structure InBrief383 (B : CreationOfManBodyDoctrine) : Prop where
  /-- @provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY -/
  nonSolitaryMaleFemaleFirstCommunion :
    B.imagoDei.facetAffirmed .maleAndFemale ∧
    (∃ m f : B.maleFemale.PartnerCandidate,
      B.maleFemale.isHumanPerson m ∧ B.maleFemale.isHumanPerson f ∧ m ≠ f ∧
      B.maleFemale.eligibleHumanPartner m ∧ B.maleFemale.eligibleHumanPartner f) ∧
    B.partnershipConstitutesFirstFormOfCommunionGS12

/--
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
*In Brief* `CCC 384`: prelapsarian holiness and justice revealed for the first
couple, whose Edenic beatitude issued directly from divine amity.
-/
structure InBrief384 (B : CreationOfManBodyDoctrine) : Prop where
  /-- @provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY -/
  originalHolinessJusticeAndFriendshipHappiness :
    B.originalState.originalSupernaturalLife.isActive = true ∧
    B.originalState.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation = true ∧
    B.originalState.gardenWorkAsJoyfulCollaborationWithCreator = true ∧
    B.fromFriendshipFlowedHappinessInParadiseForManAndWoman

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_11` (`CCC 380..384`).
-/
structure CreationOfManInBrief (B : CreationOfManBodyDoctrine) : Prop where
  ib380 : InBrief380 B
  ib381 : InBrief381 B
  ib382 : InBrief382 B
  ib383 : InBrief383 B
  ib384 : InBrief384 B

/-! ### Explicit Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Bridge `380`: supplies the explicit Eucharistic Prayer IV liturgical address to the
Father (`Roman Missal, EP IV, 118`), connecting `355` (*imago Dei*), `358` (cosmic
service), and `373` (stewardly dominion) to the liturgical invocation in `380`.
-/
structure Bridge380_LiturgicalFatherAddressEPIV
    (B : CreationOfManBodyDoctrine) : Prop where
  imagoServiceStewardshipToEPIVDoxology :
    B.imagoDei.facetAffirmed .imagoDei →
    B.imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true →
    B.maleFemale.stewardshipAct.evaluateObjective = .morallyGood →
    B.epFourFatherFormedLikenessAndRuleOverCreatures

/--
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
Bridge `381`: surfaces the Pauline predestination-and-adoption theology (`Col 1:15`,
`Eph 1:3-6`, `Rom 8:29`: predestined to conform to the Son as firstborn among
brothers/sisters) absent from `359`'s Adam-Christ exemplar synthesis.
-/
structure Bridge381_PaulinePredestinationConformityToSon
    (B : CreationOfManBodyDoctrine) : Prop where
  adamChristTypologyToPredestinationFilialConformity :
    B.imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true →
    B.predestinedToReproduceIncarnateSonFirstbornOfBrethren

/--
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
Bridge `383`: surfaces *Gaudium et Spes* 12 § 4's ordinal claim that the man-woman
partnership constitutes the *first form* of interpersonal communion, beyond `371..372`'s
affirmation of non-solitariness and mutual complementarity.
-/
structure Bridge383_FirstFormOfInterpersonalCommunionGS12
    (B : CreationOfManBodyDoctrine) : Prop where
  complementarityToFirstFormOfCommunion :
    (∃ m f : B.maleFemale.PartnerCandidate,
      B.maleFemale.isHumanPerson m ∧ B.maleFemale.isHumanPerson f ∧ m ≠ f ∧
      B.maleFemale.eligibleHumanPartner m ∧ B.maleFemale.eligibleHumanPartner f) →
    B.maleFemale.notHalfMadeButComplementaryCommunionAndProcreativeCooperation = true →
    B.partnershipConstitutesFirstFormOfCommunionGS12

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Bridge `384`: bridges `374..378` (original holiness/justice, friendship of the first
human, and garden labor) to `384`'s unified causal statement attributing paradisal
happiness of both man and woman directly to friendship with God.
-/
structure Bridge384_FriendshipCausalHappinessInParadise
    (B : CreationOfManBodyDoctrine) : Prop where
  originalStateToFriendshipCausalHappiness :
    B.originalState.originalSupernaturalLife.isActive = true →
    B.originalState.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation = true →
    B.originalState.gardenWorkAsJoyfulCollaborationWithCreator = true →
    B.fromFriendshipFlowedHappinessInParadiseForManAndWoman

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Bundled explicit bridges for deriving `CreationOfManInBrief` (`CCC 380..384`) from `355..379`.
-/
structure CreationOfManInBriefBridges (B : CreationOfManBodyDoctrine) : Prop where
  b380 : Bridge380_LiturgicalFatherAddressEPIV B
  b381 : Bridge381_PaulinePredestinationConformityToSon B
  b383 : Bridge383_FirstFormOfInterpersonalCommunionGS12 B
  b384 : Bridge384_FriendshipCausalHappinessInParadise B

/-! ### Direct Entailment (`382`), Direct Cores & Bridge-Parameterized Entailments -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Direct Body core of `CCC 380` (zero external bridges): divine image (`355`),
service to Creator (`358`), and stewardly governance (`373`).
-/
theorem body_directly_entails_inBrief380_core (B : CreationOfManBodyDoctrine) :
    B.imagoDei.facetAffirmed .imagoDei ∧
    B.imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true ∧
    B.maleFemale.stewardshipAct.evaluateObjective = .morallyGood :=
  ⟨B.imagoDei.fourfoldGenesisPlaceAffirmed .imagoDei,
   B.bodyCoreFlagsHold.2.1,
   B.maleFemale.providentStewardshipGoodVsDestructiveDomination.2.2.1⟩

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Full entailment of `CCC 380` exposing `Bridge380_LiturgicalFatherAddressEPIV`.
-/
theorem body_entails_inBrief380 (B : CreationOfManBodyDoctrine)
    (hbr : Bridge380_LiturgicalFatherAddressEPIV B) :
    InBrief380 B :=
  have hc := body_directly_entails_inBrief380_core B
  { fatherFormedLikenessServiceAndStewardship :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.imagoServiceStewardshipToEPIVDoxology hc.1 hc.2.1 hc.2.2⟩ }

/--
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
Full entailment of `CCC 381` exposing `Bridge381_PaulinePredestinationConformityToSon`.
-/
theorem body_entails_inBrief381 (B : CreationOfManBodyDoctrine)
    (hbr : Bridge381_PaulinePredestinationConformityToSon B) :
    InBrief381 B :=
  { predestinedToIncarnateSonImage :=
      ⟨B.bodyCoreFlagsHold.2.2.1,
       hbr.adamChristTypologyToPredestinationFilialConformity B.bodyCoreFlagsHold.2.2.1⟩ }

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 362, 364..366` directly entail
`InBrief382` (body-soul unity and immediate creation of the immortal spiritual soul).
-/
theorem body_directly_entails_inBrief382 (B : CreationOfManBodyDoctrine) :
    InBrief382 B :=
  { bodySoulUnityAndImmediateImmortalSoulCreation :=
      ⟨B.hylomorphism.corporealAndSpiritualWholeWilledByGod.1,
       B.hylomorphism.corporealAndSpiritualWholeWilledByGod.2.1,
       B.hylomorphism.animaFormaCorporisFormsSingleNature.1,
       B.hylomorphism.animaFormaCorporisFormsSingleNature.2,
       B.hylomorphism.immediateDivineSoulCreationAndImmortalResurrection.1,
       B.hylomorphism.immediateDivineSoulCreationAndImmortalResurrection.2.1⟩ }

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
Direct Body core of `CCC 383` (zero external bridges): male-and-female creation
and mutual non-solitary partnership (`355, 371`).
-/
theorem body_directly_entails_inBrief383_core (B : CreationOfManBodyDoctrine) :
    B.imagoDei.facetAffirmed .maleAndFemale ∧
    (∃ m f : B.maleFemale.PartnerCandidate,
      B.maleFemale.isHumanPerson m ∧ B.maleFemale.isHumanPerson f ∧ m ≠ f ∧
      B.maleFemale.eligibleHumanPartner m ∧ B.maleFemale.eligibleHumanPartner f) :=
  ⟨B.imagoDei.fourfoldGenesisPlaceAffirmed .maleAndFemale,
   B.maleFemale.willedForEachOtherAnimalsIncapableOfPartnership.2⟩

/--
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
Full entailment of `CCC 383` exposing `Bridge383_FirstFormOfInterpersonalCommunionGS12`.
-/
theorem body_entails_inBrief383 (B : CreationOfManBodyDoctrine)
    (hbr : Bridge383_FirstFormOfInterpersonalCommunionGS12 B) :
    InBrief383 B :=
  have hc := body_directly_entails_inBrief383_core B
  { nonSolitaryMaleFemaleFirstCommunion :=
      ⟨hc.1, hc.2,
       hbr.complementarityToFirstFormOfCommunion hc.2
         B.bodyCoreFlagsHold.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Direct Body core of `CCC 384` (zero external bridges): active original holiness,
divine friendship harmony, and paradisal garden collaboration (`374..375, 378`).
-/
theorem body_directly_entails_inBrief384_core (B : CreationOfManBodyDoctrine) :
    B.originalState.originalSupernaturalLife.isActive = true ∧
    B.originalState.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation = true ∧
    B.originalState.gardenWorkAsJoyfulCollaborationWithCreator = true :=
  ⟨B.originalState.firstParentsConstitutedInOriginalHolinessAndJustice.2.1,
   B.bodyCoreFlagsHold.2.2.2.2.2.2.2.1,
   B.bodyCoreFlagsHold.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Full entailment of `CCC 384` exposing `Bridge384_FriendshipCausalHappinessInParadise`.
-/
theorem body_entails_inBrief384 (B : CreationOfManBodyDoctrine)
    (hbr : Bridge384_FriendshipCausalHappinessInParadise B) :
    InBrief384 B :=
  have hc := body_directly_entails_inBrief384_core B
  { originalHolinessJusticeAndFriendshipHappiness :=
      ⟨hc.1, hc.2.1, hc.2.2,
       hbr.originalStateToFriendshipCausalHappiness hc.1 hc.2.1 hc.2.2⟩ }

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Master entailment theorem deriving `CreationOfManInBrief B` (`CCC 380..384`) from
`CreationOfManBodyDoctrine` (`CCC 355..379`) plus explicit bridge premises.
-/
theorem body_entails_creationOfMan_inBrief (B : CreationOfManBodyDoctrine)
    (hbr : CreationOfManInBriefBridges B) :
    CreationOfManInBrief B :=
  { ib380 := body_entails_inBrief380 B hbr.b380
    ib381 := body_entails_inBrief381 B hbr.b381
    ib382 := body_directly_entails_inBrief382 B
    ib383 := body_entails_inBrief383 B hbr.b383
    ib384 := body_entails_inBrief384 B hbr.b384 }

/-! ## Section 5: Constructive Non-Trivial Model Witness & Anti-Smoothing -/

private inductive WitnessAnthropEntity where
  | pureSpiritCreator
  | maleHumanCreature
  | femaleHumanCreature
  deriving DecidableEq, Repr, BEq

private inductive WitnessPartnerCandidate where
  | manPerson
  | womanPerson
  | nonHumanAnimal
  deriving DecidableEq, Repr, BEq

private def witnessCreatorSpiritDomain : CreatorDomain :=
  { label := "PureSpiritCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessSexedHumanDomain : CreatureDomain :=
  { label := "SexedHumanCreature"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessAnthropAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessAnthropEntity
  isCreator := fun e => e = .pureSpiritCreator
  isCreature := fun e => e = .maleHumanCreature ∨ e = .femaleHumanCreature
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .pureSpiritCreator
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h1 | h2
      · cases h1
      · cases h2
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

private def witnessAnthropComposite : CompositeHumanNature where
  creatureProfile := witnessSexedHumanDomain
  hasMaterialBody := true
  hasSpiritualSoul := true
  soulIsFormOfBody := true
  formsSingleHumanNature := true
  soulOrigin := .immediateCreationByGod
  soulIsImmortal := true
  bodyReunitedAtResurrection := true
  spiritOrderedToSupernaturalEnd := true
  noDualityInSoul := true
  bodyIsGood := true

private def mkGoodDeonticAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkEvilDeonticAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := false
      intrinsicallyEvil := false
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

private def witnessOriginalGrace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Constructive inhabited model witness for `CreationOfManBodyDoctrine` with multi-element
domains (`|Entity| = 3`, `|PartnerCandidate| = 3`, `|BiologicalSexKind| = 2`),
satisfying all `CCC 355..379` Body assertions while setting uncovered *In Brief* bridge
slots (`380, 381, 383, 384`) strictly to `False`.
-/
def canonicalCreationOfManWitness : CreationOfManBodyDoctrine where
  imagoDei :=
    { freedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      solidarityAct := mkGoodDeonticAct "humanSolidarity" "fraternalCharity" "culturalVariety"
      exclusionaryDiscriminationAct :=
        mkEvilDeonticAct "antiFraternalExclusion" "groupPride" "socialDivision"
      facetAffirmed := fun _ => True
      unityAffirmed := fun _ => True
      fourfoldGenesisPlaceAffirmed := fun _ => trivial
      soleVisibleCreatureWilledForSelfToKnowAndLoveGod := true
      personalSubjectSelfGiftAndCovenantCall := ⟨rfl, rfl, rfl, rfl⟩
      cosmosOrderedForManAndManOffersCosmosToGod := true
      mysteryIlluminatedInWordMadeFleshAndAdamChristTypology := true
      fivefoldHumanRaceUnityAndEarthlyRight := fun _ => trivial
      solidarityAndCharityRespectingCulturalVariety := ⟨rfl, rfl, rfl⟩
      antiFraternalExclusionIntrinsicallyEvil := ⟨rfl, rfl⟩ }
  hylomorphism :=
    { composite := witnessAnthropComposite
      bodyHonorAct := mkGoodDeonticAct "honorBodilyLife" "glorifyGodInBody" "resurrectionHope"
      bodyDespisingAct := mkEvilDeonticAct "despiseBodilyLife" "falseSpirituality" "bodyContempt"
      corporealAndSpiritualWholeWilledByGod := ⟨rfl, rfl, rfl⟩
      soulDenotesLifeOrInnermostSpiritualPrinciple := true
      bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      animaFormaCorporisFormsSingleNature := ⟨rfl, rfl⟩
      immediateDivineSoulCreationAndImmortalResurrection := ⟨rfl, rfl, rfl⟩
      spiritOrderingIntroducesNoSoulDuality := ⟨rfl, rfl⟩
      heartIsExistentialCenterOfDecisionForOrAgainstGod := true }
  maleFemale :=
    { analogical := witnessAnthropAnalogical
      creatorDomain := witnessCreatorSpiritDomain
      humanCreatureDomain := witnessSexedHumanDomain
      stewardshipAct := mkGoodDeonticAct "providentStewardship" "careForCreation" "responsibility"
      arbitraryDominationAct :=
        mkEvilDeonticAct "arbitraryDomination" "selfWill" "ecologicalDestruction"
      godEntity := .pureSpiritCreator
      maleEntity := .maleHumanCreature
      femaleEntity := .femaleHumanCreature
      PartnerCandidate := WitnessPartnerCandidate
      isHumanPerson := fun p => p = .manPerson ∨ p = .womanPerson
      isAnimalCreature := fun p => p = .nonHumanAnimal
      eligibleHumanPartner := fun p => p = .manPerson ∨ p = .womanPerson
      personalDignityEqual := fun _ => True
      reflectsDivinePerfections := fun _ => True
      equalDignityAndGoodDifferentiation := ⟨rfl, fun _ => ⟨trivial, trivial⟩⟩
      godPureSpiritTranscendsSexYetPerfectionsReflect :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, rfl, rfl, by intro h; cases h⟩
      godNeitherMaleNorFemale := true
      willedForEachOtherAnimalsIncapableOfPartnership :=
        ⟨(fun p han hel => by
            subst han
            rcases hel with h1 | h2
            · cases h1
            · cases h2),
         ⟨.manPerson, .womanPerson, Or.inl rfl, Or.inr rfl,
          (by intro h; cases h), Or.inl rfl, Or.inr rfl⟩⟩
      notHalfMadeButComplementaryCommunionAndProcreativeCooperation := true
      providentStewardshipGoodVsDestructiveDomination := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
  originalState :=
    { originalGrace := witnessOriginalGrace
      originalSupernaturalLife :=
        { grace := witnessOriginalGrace
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      immuneFromConcupiscence := fun _ => True
      friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation := true
      firstParentsConstitutedInOriginalHolinessAndJustice := ⟨rfl, rfl, rfl, rfl⟩
      tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate := true
      selfMasteryFreeFromTripleConcupiscence := fun _ => trivial
      gardenWorkAsJoyfulCollaborationWithCreator := true
      originalHarmonyForeseenYetLostByFirstParentsSin := true }
  epFourFatherFormedLikenessAndRuleOverCreatures := False
  predestinedToReproduceIncarnateSonFirstbornOfBrethren := False
  partnershipConstitutesFirstFormOfCommunionGS12 := False
  fromFriendshipFlowedHappinessInParadiseForManAndWoman := False
  bodyCoreFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalCreationOfManWitness`:
multi-element domains hold (`|Entity| = 3`, `|PartnerCandidate| = 3`, `|BiologicalSexKind| = 2`),
direct entailment `InBrief382` holds constructively without bridges, anti-dualism/anti-traducianism
and anti-univocity/anti-domination hold, while uncovered *In Brief* conclusions (`InBrief380`,
`InBrief381`, `InBrief383`, `InBrief384`) fail without their explicit bridges!
-/
theorem canonicalCreationOfManWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalCreationOfManWitness.maleFemale.analogical.Entity, e1 ≠ e2) ∧
    (∃ p1 p2 : canonicalCreationOfManWitness.maleFemale.PartnerCandidate, p1 ≠ p2) ∧
    BiologicalSexKind.maleSex ≠ BiologicalSexKind.femaleSex ∧
    canonicalCreationOfManWitness.hylomorphism.composite.soulOrigin ≠ .parentalGeneration ∧
    InBrief382 canonicalCreationOfManWitness ∧
    ¬ InBrief380 canonicalCreationOfManWitness ∧
    ¬ InBrief381 canonicalCreationOfManWitness ∧
    ¬ InBrief383 canonicalCreationOfManWitness ∧
    ¬ InBrief384 canonicalCreationOfManWitness := by
  refine ⟨⟨.pureSpiritCreator, .maleHumanCreature, ?_⟩,
    ⟨.manPerson, .womanPerson, ?_⟩,
    ?_,
    (creationOfMan_anti_dualism_and_anti_traducianism canonicalCreationOfManWitness).2.2.2.2.2.2.2.1,
    body_directly_entails_inBrief382 canonicalCreationOfManWitness,
    ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h380; exact h380.fatherFormedLikenessServiceAndStewardship.2.2.2
  · intro h381; exact h381.predestinedToIncarnateSonImage.2
  · intro h383; exact h383.nonSolitaryMaleFemaleFirstCommunion.2.2
  · intro h384; exact h384.originalHolinessJusticeAndFriendshipHappiness.2.2.2

end FormalCCC.BlindA.Pillar1.CreationOfMan
