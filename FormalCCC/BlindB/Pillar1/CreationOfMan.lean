import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_13_CreationOfMan` (`CCC 355..384`,
Tier 1, `inBriefBlock_11` `B11: 380..384`):
- `R1_ONTOLOGY` doctrines on *imago Dei* anthropology and Christological exemplar
  (`CCC 355..360`), body-soul hylomorphic unity (*anima forma corporis*,
  immediate spiritual soul creation, immortality, and indivisible soul-spirit
  constitution via `Kernel.CreedExt.CompositeHumanNature`, `CCC 362..368`),
  sexually differentiated yet personally equal complementarity (`CCC 369..372`),
  and prelapsarian original holiness, justice, and cosmic harmony (`CCC 374..379`).
- `R3_DEONTIC` norms governing universal human solidarity (`CCC 361`) and provident
  creation stewardship vs. destructive exploitation (`CCC 373`) via `Kernel.Deontic`.
- Constructive non-triviality witness (`|D| > 1`), anti-dualism / anti-traducianism
  / anti-gender-projection theorems, and *In Brief* (`CCC 380..384`) entailments
  explicitly isolating unstated bridge hypotheses.
-/

namespace FormalCCC.BlindB.Pillar1.CreationOfMan

open FormalCCC.Kernel
open FormalCCC.Structure

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
Fourfold anthropological status distinguishing humanity within visible creation.
-/
inductive HumanCreationFeature where
  | divineImageLikeness
  | spiritMatterSynthesis
  | maleFemaleDifferentiation
  | creatorFriendship
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
Dual biblical semantic range of the term soul: whole living human person vs.
innermost spiritual principle grounding divine likeness.
-/
inductive SoulTermSense where
  | wholeLivingPerson
  | innermostSpiritualPrinciple
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
Complementary sexual modes of human personhood equally bearing divine image.
-/
inductive HumanSexMode where
  | male
  | female
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
Normative opposition between provident earthly stewardship and arbitrary
destructive exploitation of non-human creation.
-/
inductive StewardshipPractice where
  | providentCultivationAndCare
  | arbitraryDestructiveDomination
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
Threefold concupiscence from which prelapsarian self-mastery remained exempt.
-/
inductive ConcupiscenceDisorder where
  | sensoryPleasureSubjugation
  | earthlyGoodsCovetousness
  | unreasonableSelfAssertion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
Relational dimensions constituting prelapsarian original justice and friendship.
-/
inductive OriginalHarmonyAxis where
  | creatorFriendship
  | interiorSelfMastery
  | manWomanHarmony
  | cosmicCreationHarmony
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Verified correspondence between `inBriefBlock_11` (`B11`) and `CCC 355..384`.
-/
theorem creationCluster_matches_inBriefBlock_11 :
    blockValid inBriefBlock_11 = true ∧
    inBriefBlock_11.bodyIds.head? = some 355 ∧
    inBriefBlock_11.bodyIds.getLast? = some 379 ∧
    inBriefBlock_11.inBriefIds = [380, 381, 382, 383, 384] := by
  exact ⟨inBriefBlock_11_valid, rfl, rfl, rfl⟩

/-! ### Semantic Signature & Doctrinal Laws (`CCC 355..379`) -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
Semantic signature over which Body (`CCC 355..379`) and *In Brief* (`CCC 380..384`)
anthropological claims are evaluated using `Kernel.Ontology`, `Kernel.CreedExt`,
and `Kernel.Deontic`.
-/
structure CreationManSystem where
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSubject : analogical.Entity
  creatureSubject : analogical.Entity
  namedPredicate : AnalogicalPredicate
  purifiedBridge : AnalogicalBridge
  primaryCause : PrimaryCausality
  secondarySteward : SecondaryCausality
  humanNature : CompositeHumanNature
  maleAnthropology : CompositeHumanNature
  femaleAnthropology : CompositeHumanNature
  freedom : HumanFreedom
  graceGift : GraceGift
  supernaturalLife : SupernaturalLife
  solidarityLawObject : MoralObject
  stewardshipActObject : MoralObject
  dominationAbuseObject : MoralObject
  stewardshipIntention : VoluntaryIntention
  -- Non-singleton sex-differentiated personal carrier (|SexBearer| > 1)
  SexBearer : Type
  malePerson : SexBearer
  femalePerson : SexBearer
  sexOf : SexBearer → HumanSexMode
  sexBearersDistinct : malePerson ≠ femalePerson
  -- I. Imago Dei & Human Unity (CCC 355..361)
  fourfoldUniqueStatus : HumanCreationFeature → Prop
  capableOfKnowingAndLovingCreator : Prop
  willedForOwnSakeAmongVisible : Prop
  calledToShareDivineLifeByKnowledgeLove : Prop
  loveGroundsHumanDignity : Prop
  personalSubjectNotMereThing : Prop
  selfKnowledgeSelfPossessionFreeSelfGift : Prop
  covenantCallToFaithAndLove : Prop
  cosmosOrderedForHumanity : Prop
  humanityOrderedToServeLoveAndOfferBack : Prop
  divineSalvationCareRaisesToGlory : Prop
  mysteryIlluminatedOnlyInIncarnateWord : Prop
  firstAdamPatternedOnLastAdam : Prop
  secondAdamAssumesRoleToSaveImage : Prop
  unityOfHumanRaceFromSingleOrigin : Prop
  sharedBodySoulNatureAndEarthlyRight : Prop
  unifiedSupernaturalEndAndChristRedemption : Prop
  moralLawOfSolidarityAndCharity : Prop
  solidarityPreservesPersonalCulturalDiversity : Prop
  allHumanPersonsTrulyKindred : Prop
  -- II. Body-Soul Unity (CCC 362..368)
  corporealAndSpiritualUnityWilledWhole : Prop
  soulPolysemySenses : SoulTermSense → Prop
  innermostPrincipleBearsImagoPrimacy : Prop
  bodySharesInImagoDeiDignity : Prop
  templeOfSpiritSumsMaterialWorld : Prop
  dutyToHonorBodyForResurrection : Prop
  soulIsSubstantialFormOfBody : Prop
  spiritAndMatterFormSingleNature : Prop
  soulCreatedImmediatelyByGod : Prop
  soulImmortalAndReunitedAtResurrection : Prop
  spiritDistinctionPreservesSoulIndivisibility : Prop
  spiritSignifiesSupernaturalOrdination : Prop
  heartAsDepthsOfFreeDecisionForGod : Prop
  -- III. Male and Female Complementarity & Vocation (CCC 369..373)
  equalPersonalDignityInBothSexes : Prop
  malenessAndFemalenessGoodReflectWisdom : Prop
  godTranscendsSexualDifferentiation : Prop
  paternalAndMaternalTraitsMirrorGod : Prop
  createdTogetherEachForOther : Prop
  animalsUnsuitableAsPersonalPartner : Prop
  mutualLoveRecognitionAsOtherSelf : Prop
  complementaryNotIncompleteHalves : Prop
  nuptialOneFleshAndProcreativeCooperation : Prop
  stewardshipPractices : StewardshipPractice → Prop
  stewardshipVocationSharesDivineProvidence : Prop
  arbitraryDestructiveDominationForbidden : Prop
  moralResponsibilityForEntrustedEarth : Prop
  -- IV. Original Justice, Holiness, & Harmony (CCC 374..379)
  createdGoodInFriendshipAndHarmony : Prop
  surpassedOnlyByNewCreationGlory : Prop
  firstParentsInOriginalHolinessJustice : Prop
  originalHolinessSharesDivineLife : Prop
  graceConfirmsDimensionsAgainstSufferingDeath : Prop
  threefoldHarmonyComprisesOriginalJustice : Prop
  originalHarmonyAxes : OriginalHarmonyAxis → Prop
  interiorSelfMasteryGroundsExternalDominion : Prop
  exemptFromTripleConcupiscence : ConcupiscenceDisorder → Prop
  gardenWorkAsNonBurdensomeCooperation : Prop
  originalJusticeHarmonyLostByFirstSin : Prop
  -- In Brief gap targets (CCC 380..384)
  formedInLikenessToServeAndGovernCreation : Prop
  predestinedToReproduceImageOfIncarnateSon : Prop
  christFirstbornAmongManySiblings : Prop
  spousalPartnershipFirstInterpersonalCommunion : Prop
  paradiseHappinessFlowsFromGodFriendship : Prop

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
Humanity as *imago Dei*, personal covenantal dignity, Christological archetype,
common origin unity, and the moral law of solidarity (`CCC 355..361`).
-/
structure ImagoDeiAndSolidarityLaws (S : CreationManSystem) : Prop where
  /-- @provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY -/
  fourfoldAnthropologicalStatus :
    ∀ f : HumanCreationFeature, S.fourfoldUniqueStatus f
  /-- @provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY -/
  capaxDeiAndCreativeLove :
    S.capableOfKnowingAndLovingCreator ∧
    S.willedForOwnSakeAmongVisible ∧
    S.calledToShareDivineLifeByKnowledgeLove ∧
    S.loveGroundsHumanDignity ∧
    S.supernaturalLife.adoptedFilialStatus = true
  /-- @provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY -/
  personalCovenantDignity :
    S.personalSubjectNotMereThing ∧
    S.selfKnowledgeSelfPossessionFreeSelfGift ∧
    S.covenantCallToFaithAndLove ∧
    S.freedom.isAuthenticExercise = true
  /-- @provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY -/
  cosmicOfferAndSalvationHonor :
    S.cosmosOrderedForHumanity ∧
    S.humanityOrderedToServeLoveAndOfferBack ∧
    S.divineSalvationCareRaisesToGlory
  /-- @provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY -/
  christologicalArchetype :
    S.mysteryIlluminatedOnlyInIncarnateWord ∧
    S.firstAdamPatternedOnLastAdam ∧
    S.secondAdamAssumesRoleToSaveImage
  /-- @provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY -/
  unityOfHumanRace :
    S.unityOfHumanRaceFromSingleOrigin ∧
    S.sharedBodySoulNatureAndEarthlyRight ∧
    S.unifiedSupernaturalEndAndChristRedemption
  /-- @provenance ccc_id=361 span=0..156 register=R3_DEONTIC -/
  solidarityAndCharityObligation :
    S.moralLawOfSolidarityAndCharity ∧
    S.solidarityPreservesPersonalCulturalDiversity ∧
    S.allHumanPersonsTrulyKindred ∧
    S.solidarityLawObject.isGood = true

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
Substantial body-soul hylomorphism (*anima forma corporis*), immediate divine
creation and immortality of the spiritual soul, soul-spirit non-duality, and
heart-level freedom (`CCC 362..368`), backed by `Kernel.CreedExt.CompositeHumanNature`.
-/
structure BodySoulUnityLaws (S : CreationManSystem) : Prop where
  /-- @provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY -/
  corporealSpiritualWhole :
    S.corporealAndSpiritualUnityWilledWhole ∧
    S.humanNature.hasMaterialBody = true ∧
    S.humanNature.hasSpiritualSoul = true
  /-- @provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY -/
  soulSemanticRange :
    (∀ s : SoulTermSense, S.soulPolysemySenses s) ∧
    S.innermostPrincipleBearsImagoPrimacy
  /-- @provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY -/
  bodilyDignityAndResurrection :
    S.bodySharesInImagoDeiDignity ∧
    S.templeOfSpiritSumsMaterialWorld ∧
    S.dutyToHonorBodyForResurrection ∧
    S.humanNature.bodyIsGood = true
  /-- @provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY -/
  animaFormaCorporisSingleNature :
    S.soulIsSubstantialFormOfBody ∧
    S.spiritAndMatterFormSingleNature ∧
    S.humanNature.soulIsFormOfBody = true ∧
    S.humanNature.formsSingleHumanNature = true
  /-- @provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY -/
  immediateSoulCreationAndImmortality :
    S.soulCreatedImmediatelyByGod ∧
    S.soulImmortalAndReunitedAtResurrection ∧
    S.humanNature.isCanonical = true ∧
    S.humanNature.soulOrigin = .immediateCreationByGod ∧
    S.humanNature.soulIsImmortal = true ∧
    S.humanNature.bodyReunitedAtResurrection = true
  /-- @provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY -/
  spiritNonDualityAndSupernaturalEnd :
    S.spiritDistinctionPreservesSoulIndivisibility ∧
    S.spiritSignifiesSupernaturalOrdination ∧
    S.humanNature.noDualityInSoul = true ∧
    S.humanNature.spiritOrderedToSupernaturalEnd = true
  /-- @provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY -/
  heartDecisionDepths :
    S.heartAsDepthsOfFreeDecisionForGod ∧
    S.freedom.hasReasonAndWill = true

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Equal personal *imago Dei* dignity and sexual complementarity (`CCC 369..372`),
analogical protection against projecting sex onto God (`CCC 370`), and ethical
stewardship over entrusted creation (`CCC 373`).
-/
structure MaleFemaleAndStewardshipLaws (S : CreationManSystem) : Prop where
  /-- @provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY -/
  equalDignityAndSexedGoodness :
    S.equalPersonalDignityInBothSexes ∧
    S.malenessAndFemalenessGoodReflectWisdom ∧
    S.maleAnthropology.isCanonical = true ∧
    S.femaleAnthropology.isCanonical = true ∧
    S.sexOf S.malePerson = .male ∧
    S.sexOf S.femalePerson = .female
  /-- @provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY -/
  divineTranscendenceOverSexDiff :
    S.godTranscendsSexualDifferentiation ∧
    S.paternalAndMaternalTraitsMirrorGod ∧
    S.analogical.isCreator S.divineSubject ∧
    S.analogical.isCreature S.creatureSubject ∧
    S.analogical.analogicallyGood S.divineSubject ∧
    S.creatorProfile.isSimple = true ∧
    S.creatureProfile.isSexDifferentiated = true ∧
    S.purifiedBridge.predicate = S.namedPredicate ∧
    S.purifiedBridge.creator = S.creatorProfile ∧
    S.purifiedBridge.creature = S.creatureProfile ∧
    S.purifiedBridge.divineAttributionValid = true
  /-- @provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY -/
  mutualFitHelpmateCommunion :
    S.createdTogetherEachForOther ∧
    S.animalsUnsuitableAsPersonalPartner ∧
    S.mutualLoveRecognitionAsOtherSelf
  /-- @provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY -/
  spousalComplementarityAndTransmission :
    S.complementaryNotIncompleteHalves ∧
    S.nuptialOneFleshAndProcreativeCooperation
  /-- @provenance ccc_id=373 span=0..373 register=R3_DEONTIC -/
  providentStewardshipDuty :
    S.stewardshipPractices .providentCultivationAndCare ∧
    ¬ S.stewardshipPractices .arbitraryDestructiveDomination ∧
    S.stewardshipVocationSharesDivineProvidence ∧
    S.arbitraryDestructiveDominationForbidden ∧
    S.moralResponsibilityForEntrustedEarth ∧
    S.stewardshipActObject.isGood = true ∧
    S.dominationAbuseObject.isIntrinsicallyDisordered = true ∧
    S.stewardshipIntention.allEndsGood = true ∧
    S.secondarySteward.sustainedByPrimary = true ∧
    S.secondarySteward.genuineCreatedEfficacy = true

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Prelapsarian friendship with God, original holiness and justice, self-mastery
exempt from triple concupiscence, non-burdensome garden work, and loss upon
first parental sin (`CCC 374..379`).
-/
structure OriginalJusticeHarmonyLaws (S : CreationManSystem) : Prop where
  /-- @provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY -/
  originalFriendshipAndHarmony :
    S.createdGoodInFriendshipAndHarmony ∧
    S.surpassedOnlyByNewCreationGlory
  /-- @provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY -/
  originalHolinessGraceParticipation :
    S.firstParentsInOriginalHolinessJustice ∧
    S.originalHolinessSharesDivineLife ∧
    S.graceGift.gratuitouslyGiven = true ∧
    S.supernaturalLife.isActive = true
  /-- @provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY -/
  threefoldOriginalJustice :
    S.graceConfirmsDimensionsAgainstSufferingDeath ∧
    S.threefoldHarmonyComprisesOriginalJustice ∧
    (∀ ax : OriginalHarmonyAxis, S.originalHarmonyAxes ax)
  /-- @provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY -/
  interiorSelfMastery :
    S.interiorSelfMasteryGroundsExternalDominion ∧
    (∀ c : ConcupiscenceDisorder, S.exemptFromTripleConcupiscence c)
  /-- @provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY -/
  edenicCollaborativeWork :
    S.gardenWorkAsNonBurdensomeCooperation ∧
    S.primaryCause.sustainsInBeing = true
  /-- @provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY -/
  forfeitureByFirstSin :
    S.originalJusticeHarmonyLostByFirstSin

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Complete Body structure for `P1_13_CreationOfMan` (`CCC 355..379`).
-/
structure CreationManBody (S : CreationManSystem) : Prop where
  imagoDei : ImagoDeiAndSolidarityLaws S
  bodySoul : BodySoulUnityLaws S
  maleFemale : MaleFemaleAndStewardshipLaws S
  originalJustice : OriginalJusticeHarmonyLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
Anti-dualism and anti-traducianism theorem (`CCC 362..367` linked to `Kernel.CreedExt`):
body and soul constitute one single human nature (*anima forma corporis*), each
spiritual soul is immediately created by God (never generated by parents or
emanated from pre-existence), remains immortal, and bears no soul-spirit duality.
-/
theorem creationManBody_blocks_dualism_and_traducianism
    {S : CreationManSystem} (h : CreationManBody S) :
    S.humanNature.formsSingleHumanNature = true ∧
    S.humanNature.soulIsFormOfBody = true ∧
    S.humanNature.soulOrigin = .immediateCreationByGod ∧
    S.humanNature.soulOrigin ≠ .parentalGeneration ∧
    S.humanNature.soulOrigin ≠ .preexistentEmanation ∧
    S.humanNature.noDualityInSoul = true ∧
    S.humanNature.bodyIsGood = true ∧
    S.humanNature.soulIsImmortal = true :=
  compositeHumanNature_blocks_substance_dualism_and_traducianism
    S.humanNature h.bodySoul.immediateSoulCreationAndImmortality.2.2.1

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
Analogical anti-gender-projection and equality theorem (`CCC 369..372`):
God remains strictly distinct from creatures and free from sexual differentiation
without univocal transfer of creaturely finitude, while male and female persons
remain distinct yet possess identically canonical *imago Dei* human nature.
-/
theorem creationManBody_anti_gender_projection_on_god
    {S : CreationManSystem} (h : CreationManBody S) :
    S.divineSubject ≠ S.creatureSubject ∧
    ¬ (∀ x : S.analogical.Entity,
        S.analogical.analogicallyGood x → S.analogical.finiteSpatiotemporal x) ∧
    S.namedPredicate.isProperlyPurified = true ∧
    S.godTranscendsSexualDifferentiation ∧
    S.creatorProfile.isSimple = true ∧
    S.malePerson ≠ S.femalePerson ∧
    S.sexOf S.malePerson ≠ S.sexOf S.femalePerson ∧
    S.maleAnthropology.isCanonical = true ∧
    S.femaleAnthropology.isCanonical = true := by
  have hsep := analogical_separates_creator_and_creature S.analogical
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.1
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.2.1
  have hblk := analogical_blocks_univocal_leak S.analogical
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.1
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.1
  have hpur := S.purifiedBridge.purifiedFromFinitude
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.2.2
  rw [h.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.1] at hpur
  have hsex : S.sexOf S.malePerson ≠ S.sexOf S.femalePerson := by
    rw [h.maleFemale.equalDignityAndSexedGoodness.2.2.2.2.1,
      h.maleFemale.equalDignityAndSexedGoodness.2.2.2.2.2]
    intro heq
    cases heq
  exact ⟨hsep, hblk, hpur.1,
    h.maleFemale.divineTranscendenceOverSexDiff.1,
    h.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.1,
    S.sexBearersDistinct, hsex,
    h.maleFemale.equalDignityAndSexedGoodness.2.2.1,
    h.maleFemale.equalDignityAndSexedGoodness.2.2.2.1⟩

/--
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Deontic solidarity and environmental-stewardship theorem (`CCC 361, 373`):
human solidarity and provident earthly stewardship are morally good objects,
whereas arbitrary destructive domination is intrinsically disordered and excluded.
-/
theorem creationManBody_deontic_solidarity_and_stewardship
    {S : CreationManSystem} (h : CreationManBody S) :
    S.solidarityLawObject.isGood = true ∧
    S.stewardshipActObject.isGood = true ∧
    S.dominationAbuseObject.isGood = false ∧
    S.stewardshipPractices .providentCultivationAndCare ∧
    ¬ S.stewardshipPractices .arbitraryDestructiveDomination ∧
    StewardshipPractice.providentCultivationAndCare ≠ .arbitraryDestructiveDomination := by
  have hbad : S.dominationAbuseObject.isGood = false :=
    intrinsic_disorder_not_good_object h.maleFemale.providentStewardshipDuty.2.2.2.2.2.2.1
  refine ⟨h.imagoDei.solidarityAndCharityObligation.2.2.2,
    h.maleFemale.providentStewardshipDuty.2.2.2.2.2.1,
    hbad,
    h.maleFemale.providentStewardshipDuty.1,
    h.maleFemale.providentStewardshipDuty.2.1, ?_⟩
  intro heq
  cases heq

/-! ### *In Brief* Propositions (`CCC 380..384`) and Audited Entailments -/

/-- @provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY -/
def InBrief380 (S : CreationManSystem) : Prop :=
  S.fourfoldUniqueStatus .divineImageLikeness ∧
  S.humanityOrderedToServeLoveAndOfferBack ∧
  S.formedInLikenessToServeAndGovernCreation

/-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
def InBrief381 (S : CreationManSystem) : Prop :=
  S.firstAdamPatternedOnLastAdam ∧
  S.predestinedToReproduceImageOfIncarnateSon ∧
  S.christFirstbornAmongManySiblings

/-- @provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY -/
def InBrief382 (S : CreationManSystem) : Prop :=
  S.spiritAndMatterFormSingleNature ∧
  S.humanNature.formsSingleHumanNature = true ∧
  S.soulCreatedImmediatelyByGod ∧
  S.humanNature.soulOrigin = .immediateCreationByGod ∧
  S.soulImmortalAndReunitedAtResurrection ∧
  S.humanNature.soulIsImmortal = true

/-- @provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY -/
def InBrief383 (S : CreationManSystem) : Prop :=
  S.fourfoldUniqueStatus .maleFemaleDifferentiation ∧
  S.createdTogetherEachForOther ∧
  S.spousalPartnershipFirstInterpersonalCommunion

/-- @provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY -/
def InBrief384 (S : CreationManSystem) : Prop :=
  S.firstParentsInOriginalHolinessJustice ∧
  S.originalJusticeHarmonyLostByFirstSin ∧
  S.paradiseHappinessFlowsFromGodFriendship

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Entailment of `InBrief380` from `CreationManBody`:
divine likeness (`355`) and service/offering to God (`358`) hold directly;
`hEucharisticPrayerDominionBridge` isolates combining `355` (image), `358`
(service of God), and `373` (provident earthly rule) into Roman Missal EP IV's
unified doxological address to the Father.
-/
theorem body_entails_inBrief_380 (S : CreationManSystem) (hBody : CreationManBody S)
    (hEucharisticPrayerDominionBridge :
      S.fourfoldUniqueStatus .divineImageLikeness →
      S.humanityOrderedToServeLoveAndOfferBack →
      S.stewardshipVocationSharesDivineProvidence →
      S.formedInLikenessToServeAndGovernCreation) :
    InBrief380 S :=
  ⟨hBody.imagoDei.fourfoldAnthropologicalStatus .divineImageLikeness,
   hBody.imagoDei.cosmicOfferAndSalvationHonor.2.1,
   hEucharisticPrayerDominionBridge
     (hBody.imagoDei.fourfoldAnthropologicalStatus .divineImageLikeness)
     hBody.imagoDei.cosmicOfferAndSalvationHonor.2.1
     hBody.maleFemale.providentStewardshipDuty.2.2.1⟩

/--
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
Entailment of `InBrief381` from `CreationManBody`:
`359` links the first Adam to the Last Adam directly; `hPaulinePredestinationBridge`
explicitly surfaces the Pauline predestination-to-sonship premise (`Col 1:15`,
`Eph 1:3-6`, `Rom 8:29`) needed to deduce eternal filial conformity to the
incarnate Son as firstborn sibling from `356`, `359`, and `361`.
-/
theorem body_entails_inBrief_381 (S : CreationManSystem) (hBody : CreationManBody S)
    (hPaulinePredestinationBridge :
      S.calledToShareDivineLifeByKnowledgeLove →
      S.firstAdamPatternedOnLastAdam →
      S.secondAdamAssumesRoleToSaveImage →
      S.allHumanPersonsTrulyKindred →
      S.predestinedToReproduceImageOfIncarnateSon ∧
      S.christFirstbornAmongManySiblings) :
    InBrief381 S := by
  have hb := hPaulinePredestinationBridge
    hBody.imagoDei.capaxDeiAndCreativeLove.2.2.1
    hBody.imagoDei.christologicalArchetype.2.1
    hBody.imagoDei.christologicalArchetype.2.2
    hBody.imagoDei.solidarityAndCharityObligation.2.2.1
  exact ⟨hBody.imagoDei.christologicalArchetype.2.1, hb.1, hb.2⟩

/--
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief382` directly from `BodySoulUnityLaws`
(`CCC 364..366`): substantial body-soul unity (`365`), immediate divine soul
creation (`366`), and immortality (`366`) follow without extra hypotheses.
-/
theorem body_entails_inBrief_382 (S : CreationManSystem) (hBody : CreationManBody S) :
    InBrief382 S :=
  ⟨hBody.bodySoul.animaFormaCorporisSingleNature.2.1,
   hBody.bodySoul.animaFormaCorporisSingleNature.2.2.2,
   hBody.bodySoul.immediateSoulCreationAndImmortality.1,
   hBody.bodySoul.immediateSoulCreationAndImmortality.2.2.2.1,
   hBody.bodySoul.immediateSoulCreationAndImmortality.2.1,
   hBody.bodySoul.immediateSoulCreationAndImmortality.2.2.2.2.1⟩

/--
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
Entailment of `InBrief383` from `CreationManBody`:
male-female differentiation (`355`) and non-solitary mutual creation (`371`) follow
directly; `hFirstCommunionPriorityBridge` explicitly surfaces `GS 12 § 4`'s ordinal
claim that male-female partnership constitutes the *primordial / first* form of
interpersonal communion, going beyond `369..372`'s bare existence of communion.
-/
theorem body_entails_inBrief_383 (S : CreationManSystem) (hBody : CreationManBody S)
    (hFirstCommunionPriorityBridge :
      S.equalPersonalDignityInBothSexes →
      S.createdTogetherEachForOther →
      S.complementaryNotIncompleteHalves →
      S.spousalPartnershipFirstInterpersonalCommunion) :
    InBrief383 S :=
  ⟨hBody.imagoDei.fourfoldAnthropologicalStatus .maleFemaleDifferentiation,
   hBody.maleFemale.mutualFitHelpmateCommunion.1,
   hFirstCommunionPriorityBridge
     hBody.maleFemale.equalDignityAndSexedGoodness.1
     hBody.maleFemale.mutualFitHelpmateCommunion.1
     hBody.maleFemale.spousalComplementarityAndTransmission.1⟩

/--
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Entailment of `InBrief384` from `CreationManBody`:
prelapsarian original holiness/justice (`375`) and its pre-sin scope (`379`) hold
directly; `hParadiseHappinessFlowBridge` explicitly isolates deriving paradisiacal
happiness as flowing from divine friendship (`374, 375, 376, 378`).
-/
theorem body_entails_inBrief_384 (S : CreationManSystem) (hBody : CreationManBody S)
    (hParadiseHappinessFlowBridge :
      S.createdGoodInFriendshipAndHarmony →
      S.firstParentsInOriginalHolinessJustice →
      S.graceConfirmsDimensionsAgainstSufferingDeath →
      S.gardenWorkAsNonBurdensomeCooperation →
      S.paradiseHappinessFlowsFromGodFriendship) :
    InBrief384 S :=
  ⟨hBody.originalJustice.originalHolinessGraceParticipation.1,
   hBody.originalJustice.forfeitureByFirstSin,
   hParadiseHappinessFlowBridge
     hBody.originalJustice.originalFriendshipAndHarmony.1
     hBody.originalJustice.originalHolinessGraceParticipation.1
     hBody.originalJustice.threefoldOriginalJustice.1
     hBody.originalJustice.edenicCollaborativeWork.1⟩

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private def cmCreatorDomain : CreatorDomain :=
  { label := "InfiniteCreator", isInfinite := true, isSimple := true, isEternal := true }

private def cmCreatureDomain : CreatureDomain :=
  { label := "SexedHumanCreature", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def cmAnalogicalSystem : AnalogicalPredicationSystem where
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
  creatorCreatureDisjoint := fun x h => by
    rcases h with ⟨⟨c, hc⟩, ⟨cr, hcr⟩⟩
    rw [hc] at hcr
    cases hcr
  creatorNotFinite := fun x hx hfin => by
    rcases hx with ⟨c, rfl⟩
    exact hfin
  creatureFiniteWhenGood := fun x hx hgood => by
    rcases hx with ⟨cr, rfl⟩
    exact hgood
  maiorDissimilitudoHolds := fun g c hg hc => by
    rcases hg with ⟨cg, rfl⟩
    rcases hc with ⟨cc, rfl⟩
    exact creator_ne_creature cg cc

private def cmAnalogicalPredicate : AnalogicalPredicate :=
  { res := { perfectionName := "WisdomGoodness", compatibleWithSimplicity := true,
             viaAffirmationisGround := true, viaNegationisPurified := true }
    creatureModus := { conceptualMode := "paternalMaternalPerfection", boundedByFinitude := true,
                       carriesComposition := true, carriesCreaturelyDefect := true }
    viaAffirmationis := true, viaNegationis := true,
    viaEminentiae := true, maiorDissimilitudo := true }

private def cmHumanNature : CompositeHumanNature :=
  { creatureProfile := cmCreatureDomain
    hasMaterialBody := true
    hasSpiritualSoul := true
    soulIsFormOfBody := true
    formsSingleHumanNature := true
    soulOrigin := .immediateCreationByGod
    soulIsImmortal := true
    bodyReunitedAtResurrection := true
    spiritOrderedToSupernaturalEnd := true
    noDualityInSoul := true
    bodyIsGood := true }

private def cmWitnessSystem : CreationManSystem where
  analogical := cmAnalogicalSystem
  creatorProfile := cmCreatorDomain
  creatureProfile := cmCreatureDomain
  divineSubject := .divine cmCreatorDomain
  creatureSubject := .creature cmCreatureDomain
  namedPredicate := cmAnalogicalPredicate
  purifiedBridge :=
    { predicate := cmAnalogicalPredicate
      creator := cmCreatorDomain
      creature := cmCreatureDomain
      divineAttributionValid := true
      purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩ }
  primaryCause :=
    { creator := cmCreatorDomain
      exNihilo := true
      sustainsInBeing := true
      movesWithoutViolatingFreedom := true }
  secondarySteward :=
    { createdAgent := cmCreatureDomain
      sustainedByPrimary := true
      genuineCreatedEfficacy := true
      autonomousWithinCreatedOrder := true }
  humanNature := cmHumanNature
  maleAnthropology := cmHumanNature
  femaleAnthropology := cmHumanNature
  freedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  graceGift :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  supernaturalLife :=
    { grace :=
        { sanctifyingGrace := true
          actualGrace := true
          gratuitouslyGiven := true
          indwellingTrinity := true }
      faith := true
      hope := true
      charity := true
      adoptedFilialStatus := true }
  solidarityLawObject :=
    { objectLabel := "universalHumanSolidarityAndCharity"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  stewardshipActObject :=
    { objectLabel := "providentEarthlyStewardship"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  dominationAbuseObject :=
    { objectLabel := "arbitraryDestructiveDomination"
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  stewardshipIntention :=
    { isDeliberate := true
      primaryEnd :=
        { targetLabel := "shareCreatorProvidence"
          conformsToTrueGood := true
          orderedToUltimateEnd := true
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := true }
  SexBearer := HumanSexMode
  malePerson := .male
  femalePerson := .female
  sexOf := id
  sexBearersDistinct := by intro h; cases h
  fourfoldUniqueStatus := fun f =>
    f = .divineImageLikeness ∨ f = .spiritMatterSynthesis ∨
    f = .maleFemaleDifferentiation ∨ f = .creatorFriendship
  capableOfKnowingAndLovingCreator := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  willedForOwnSakeAmongVisible := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  calledToShareDivineLifeByKnowledgeLove := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  loveGroundsHumanDignity := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  personalSubjectNotMereThing := HumanSexMode.male ≠ HumanSexMode.female
  selfKnowledgeSelfPossessionFreeSelfGift := HumanSexMode.male ≠ HumanSexMode.female
  covenantCallToFaithAndLove := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  cosmosOrderedForHumanity := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  humanityOrderedToServeLoveAndOfferBack := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  divineSalvationCareRaisesToGlory := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  mysteryIlluminatedOnlyInIncarnateWord := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  firstAdamPatternedOnLastAdam := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  secondAdamAssumesRoleToSaveImage := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  unityOfHumanRaceFromSingleOrigin := HumanSexMode.male ≠ HumanSexMode.female
  sharedBodySoulNatureAndEarthlyRight := SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple
  unifiedSupernaturalEndAndChristRedemption := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  moralLawOfSolidarityAndCharity := StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination
  solidarityPreservesPersonalCulturalDiversity := StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination
  allHumanPersonsTrulyKindred := HumanSexMode.male ≠ HumanSexMode.female
  corporealAndSpiritualUnityWilledWhole := SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple
  soulPolysemySenses := fun s =>
    s = .wholeLivingPerson ∨ s = .innermostSpiritualPrinciple
  innermostPrincipleBearsImagoPrimacy := SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple
  bodySharesInImagoDeiDignity := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  templeOfSpiritSumsMaterialWorld := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  dutyToHonorBodyForResurrection := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  soulIsSubstantialFormOfBody := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  spiritAndMatterFormSingleNature := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  soulCreatedImmediatelyByGod := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration
  soulImmortalAndReunitedAtResurrection := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation
  spiritDistinctionPreservesSoulIndivisibility := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation
  spiritSignifiesSupernaturalOrdination := SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation
  heartAsDepthsOfFreeDecisionForGod := SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple
  equalPersonalDignityInBothSexes := HumanSexMode.male ≠ HumanSexMode.female
  malenessAndFemalenessGoodReflectWisdom := HumanSexMode.male ≠ HumanSexMode.female
  godTranscendsSexualDifferentiation := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  paternalAndMaternalTraitsMirrorGod := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  createdTogetherEachForOther := HumanSexMode.male ≠ HumanSexMode.female
  animalsUnsuitableAsPersonalPartner := HumanSexMode.male ≠ HumanSexMode.female
  mutualLoveRecognitionAsOtherSelf := HumanSexMode.male ≠ HumanSexMode.female
  complementaryNotIncompleteHalves := HumanSexMode.male ≠ HumanSexMode.female
  nuptialOneFleshAndProcreativeCooperation := HumanSexMode.male ≠ HumanSexMode.female
  stewardshipPractices := fun p => p = .providentCultivationAndCare
  stewardshipVocationSharesDivineProvidence := StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination
  arbitraryDestructiveDominationForbidden := StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination
  moralResponsibilityForEntrustedEarth := StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination
  createdGoodInFriendshipAndHarmony := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.interiorSelfMastery
  surpassedOnlyByNewCreationGlory := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.cosmicCreationHarmony
  firstParentsInOriginalHolinessJustice := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.manWomanHarmony
  originalHolinessSharesDivineLife := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.interiorSelfMastery
  graceConfirmsDimensionsAgainstSufferingDeath := OriginalHarmonyAxis.interiorSelfMastery ≠ OriginalHarmonyAxis.cosmicCreationHarmony
  threefoldHarmonyComprisesOriginalJustice := OriginalHarmonyAxis.interiorSelfMastery ≠ OriginalHarmonyAxis.manWomanHarmony
  originalHarmonyAxes := fun ax =>
    ax = .creatorFriendship ∨ ax = .interiorSelfMastery ∨
    ax = .manWomanHarmony ∨ ax = .cosmicCreationHarmony
  interiorSelfMasteryGroundsExternalDominion := ConcupiscenceDisorder.sensoryPleasureSubjugation ≠ ConcupiscenceDisorder.earthlyGoodsCovetousness
  exemptFromTripleConcupiscence := fun c =>
    c = .sensoryPleasureSubjugation ∨ c = .earthlyGoodsCovetousness ∨ c = .unreasonableSelfAssertion
  gardenWorkAsNonBurdensomeCooperation := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.cosmicCreationHarmony
  originalJusticeHarmonyLostByFirstSin := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.cosmicCreationHarmony
  formedInLikenessToServeAndGovernCreation := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  predestinedToReproduceImageOfIncarnateSon := DomainSubject.divine cmCreatorDomain ≠ DomainSubject.creature cmCreatureDomain
  christFirstbornAmongManySiblings := HumanSexMode.male ≠ HumanSexMode.female
  spousalPartnershipFirstInterpersonalCommunion := HumanSexMode.male ≠ HumanSexMode.female
  paradiseHappinessFlowsFromGodFriendship := OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.interiorSelfMastery

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
Constructive non-triviality witness (`|Entity| > 1`, `|SexBearer| > 1`) proving
joint satisfiability of `CreationManBody` while enforcing Creator-creature
separation, distinct sexed personal bearers, immediate soul creation, and
deontic distinction between good stewardship and disordered domination.
-/
theorem creationManBody_consistent_nontrivial :
    ∃ S : CreationManSystem,
      CreationManBody S ∧
      S.divineSubject ≠ S.creatureSubject ∧
      S.malePerson ≠ S.femalePerson ∧
      S.humanNature.soulOrigin = .immediateCreationByGod ∧
      S.solidarityLawObject ≠ S.dominationAbuseObject := by
  have hcc := creator_ne_creature cmCreatorDomain cmCreatureDomain
  have hmf : HumanSexMode.male ≠ HumanSexMode.female := by intro h; cases h
  have hst : SoulTermSense.wholeLivingPerson ≠ SoulTermSense.innermostSpiritualPrinciple := by
    intro h; cases h
  have hsp : SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.parentalGeneration := by
    intro h; cases h
  have hse : SoulOriginKind.immediateCreationByGod ≠ SoulOriginKind.preexistentEmanation := by
    intro h; cases h
  have hsw : StewardshipPractice.providentCultivationAndCare ≠ StewardshipPractice.arbitraryDestructiveDomination := by
    intro h; cases h
  have ho1 : OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.interiorSelfMastery := by
    intro h; cases h
  have ho2 : OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.cosmicCreationHarmony := by
    intro h; cases h
  have ho3 : OriginalHarmonyAxis.creatorFriendship ≠ OriginalHarmonyAxis.manWomanHarmony := by
    intro h; cases h
  have ho4 : OriginalHarmonyAxis.interiorSelfMastery ≠ OriginalHarmonyAxis.cosmicCreationHarmony := by
    intro h; cases h
  have ho5 : OriginalHarmonyAxis.interiorSelfMastery ≠ OriginalHarmonyAxis.manWomanHarmony := by
    intro h; cases h
  have hco : ConcupiscenceDisorder.sensoryPleasureSubjugation ≠ ConcupiscenceDisorder.earthlyGoodsCovetousness := by
    intro h; cases h
  have hobj : cmWitnessSystem.solidarityLawObject ≠ cmWitnessSystem.dominationAbuseObject := by
    intro h
    have hlab : cmWitnessSystem.solidarityLawObject.objectLabel =
        cmWitnessSystem.dominationAbuseObject.objectLabel := congrArg MoralObject.objectLabel h
    simp [cmWitnessSystem] at hlab
  refine ⟨cmWitnessSystem, ?_, hcc, hmf, rfl, hobj⟩
  exact
    { imagoDei :=
        { fourfoldAnthropologicalStatus := fun f => by cases f <;> simp [cmWitnessSystem]
          capaxDeiAndCreativeLove := ⟨hcc, hcc, hcc, hcc, rfl⟩
          personalCovenantDignity := ⟨hmf, hmf, hcc, rfl⟩
          cosmicOfferAndSalvationHonor := ⟨hcc, hcc, hcc⟩
          christologicalArchetype := ⟨hcc, hcc, hcc⟩
          unityOfHumanRace := ⟨hmf, hst, hcc⟩
          solidarityAndCharityObligation := ⟨hsw, hsw, hmf, rfl⟩ }
      bodySoul :=
        { corporealSpiritualWhole := ⟨hst, rfl, rfl⟩
          soulSemanticRange := ⟨fun s => by cases s <;> simp [cmWitnessSystem], hst⟩
          bodilyDignityAndResurrection := ⟨hsp, hsp, hsp, rfl⟩
          animaFormaCorporisSingleNature := ⟨hsp, hsp, rfl, rfl⟩
          immediateSoulCreationAndImmortality := ⟨hsp, hse, rfl, rfl, rfl, rfl⟩
          spiritNonDualityAndSupernaturalEnd := ⟨hse, hse, rfl, rfl⟩
          heartDecisionDepths := ⟨hst, rfl⟩ }
      maleFemale :=
        { equalDignityAndSexedGoodness := ⟨hmf, hmf, rfl, rfl, rfl, rfl⟩
          divineTranscendenceOverSexDiff :=
            ⟨hcc, hcc, ⟨cmCreatorDomain, rfl⟩, ⟨cmCreatureDomain, rfl⟩, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl⟩
          mutualFitHelpmateCommunion := ⟨hmf, hmf, hmf⟩
          spousalComplementarityAndTransmission := ⟨hmf, hmf⟩
          providentStewardshipDuty := ⟨rfl, fun hf => hsw hf.symm, hsw, hsw, hsw, rfl, rfl, rfl, rfl, rfl⟩ }
      originalJustice :=
        { originalFriendshipAndHarmony := ⟨ho1, ho2⟩
          originalHolinessGraceParticipation := ⟨ho3, ho1, rfl, rfl⟩
          threefoldOriginalJustice :=
            ⟨ho4, ho5, fun ax => by cases ax <;> simp [cmWitnessSystem]⟩
          interiorSelfMastery :=
            ⟨hco, fun c => by cases c <;> simp [cmWitnessSystem]⟩
          edenicCollaborativeWork := ⟨ho2, rfl⟩
          forfeitureByFirstSin := ho2 } }

end FormalCCC.BlindB.Pillar1.CreationOfMan
