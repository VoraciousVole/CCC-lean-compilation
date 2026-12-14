import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
import FormalCCC.BlindA.Pillar1.CreationOfMan
import FormalCCC.BlindB.Pillar1.CreationOfMan

/-!
Adjudicated canonical formalization of Cluster `P1_13_CreationOfMan`
(`CCC 355..384`, Tier 1, `inBriefBlock_11` / `B11`):
- Locks `CanonicalCreationOfManModel`, `CanonicalCreationOfManBody` (`CCC 355..379`),
  and `CreationOfManInBriefPredicates` (`CCC 380..384`).
- Unifies Track A (`PartnerCandidate` excluding animal partnership, three `MoralAct`
  pairs for solidarity/body-honor/stewardship, fivefold `HumanUnityDimension`, and
  distinct sexed entities inside `AnalogicalPredicationSystem`) with Track B
  (`AnalogicalPredicate`/`AnalogicalBridge` apophatic purification, `PrimaryCausality`,
  `SecondaryCausality`, `adoptedFilialStatus`, sex-specific `CompositeHumanNature`
  profiles, `SexBearer`, `SoulTermSense`, `StewardshipPractice`, and `OriginalHarmonyAxis`).
- Verifies exact structural alignment with `inBriefBlock_11` (`28 R1_ONTOLOGY`,
  `2 R3_DEONTIC`, `0 R2_SACRAMENTAL`, `0 R4_PASTORAL` primary nodes) while preserving
  secondary `R4_PASTORAL` liturgical metadata on `CCC 380` (`Roman Missal EP IV`)
  and proving that no `Kernel.Pastoral.PastoralAnchor` inhabits `P1_13_CreationOfMan`.
- Proves `body_directly_entails_inBrief382` with zero external bridges alongside direct
  cores for `380, 381, 383, 384`, isolating `IP-1260 .. IP-1264` explicitly.
- Proves bidirectional correspondence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.CreationOfMan

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
open FormalCCC.BlindA.Pillar1.CreationOfMan
  (HumanUniquePlaceFacet HumanUnityDimension BiologicalSexKind TripleConcupiscenceKind
   CreationOfManBodyDoctrine)
open FormalCCC.BlindB.Pillar1.CreationOfMan
  (HumanCreationFeature SoulTermSense HumanSexMode StewardshipPractice
   ConcupiscenceDisorder OriginalHarmonyAxis CreationManSystem CreationManBody)

/-! ## Section 1: Block `B11` Alignment, Secondary `R4` Audit & Enum Isomorphisms -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_13_CreationOfMan` (`CCC 355..384`).
-/
def adjClusterRef_P1_13 : ClusterRef :=
  { clusterId := "P1_13_CreationOfMan"
    pillar := 1
    startId := 355
    endId := 384
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Ordered slice of all `30` structural `ParagraphNode`s (`CCC 355..384`) from `p1Chunk07`.
-/
def adjCreationOfManNodes : List ParagraphNode :=
  (p1Chunk07.drop 4).take 30

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Verification that `adjClusterRef_P1_13`, `inBriefBlock_11`, and all `30` nodes (`355..384`)
align strictly (`28 R1_ONTOLOGY`, `2 R3_DEONTIC`, `0 R2_SACRAMENTAL`, `0 R4_PASTORAL`),
preserving secondary register tags (`R4_PASTORAL` liturgical EP IV on `380`) and proving
that no `Kernel.Pastoral.PastoralAnchor` targets any paragraph in `P1_13_CreationOfMan`.
-/
theorem adjudicated_inBriefBlock_B11_aligned :
    adjClusterRef_P1_13.isValid = true ∧
    inBriefBlock_11.blockId = "B11" ∧
    inBriefBlock_11.pillar = 1 ∧
    blockValid inBriefBlock_11 = true ∧
    inBriefBlock_11.isCrossArticle = false ∧
    adjCreationOfManNodes.length = 30 ∧
    adjCreationOfManNodes.map (·.cccId) = inBriefBlock_11.bodyIds ++ inBriefBlock_11.inBriefIds ∧
    inBriefBlock_11.bodyIds = List.range' 355 25 ∧
    inBriefBlock_11.inBriefIds = [380, 381, 382, 383, 384] ∧
    adjCreationOfManNodes.all nodeValid = true ∧
    adjCreationOfManNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 28 ∧
    adjCreationOfManNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 2 ∧
    adjCreationOfManNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjCreationOfManNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (p1Chunk07[21]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    (p1Chunk07[29]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjCreationOfManNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hno : adjCreationOfManNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := by decide
  have hne := List.all_eq_true.mp hno pa.node hmem
  rw [pa.isPastoral] at hne
  cases hne

/-! ### Enum Bijections Between Track A and Track B -/

def uniqueFacetAToB : HumanUniquePlaceFacet → HumanCreationFeature
  | .imagoDei => .divineImageLikeness
  | .spiritualMaterialSynthesis => .spiritMatterSynthesis
  | .maleAndFemale => .maleFemaleDifferentiation
  | .divineFriendship => .creatorFriendship

def uniqueFacetBToA : HumanCreationFeature → HumanUniquePlaceFacet
  | .divineImageLikeness => .imagoDei
  | .spiritMatterSynthesis => .spiritualMaterialSynthesis
  | .maleFemaleDifferentiation => .maleAndFemale
  | .creatorFriendship => .divineFriendship

theorem uniqueFacet_iso_left (f : HumanUniquePlaceFacet) :
    uniqueFacetBToA (uniqueFacetAToB f) = f := by
  cases f <;> rfl

theorem uniqueFacet_iso_right (f : HumanCreationFeature) :
    uniqueFacetAToB (uniqueFacetBToA f) = f := by
  cases f <;> rfl

def sexAToB : BiologicalSexKind → HumanSexMode
  | .maleSex => .male
  | .femaleSex => .female

def sexBToA : HumanSexMode → BiologicalSexKind
  | .male => .maleSex
  | .female => .femaleSex

theorem sex_iso_left (s : BiologicalSexKind) : sexBToA (sexAToB s) = s := by
  cases s <;> rfl

theorem sex_iso_right (s : HumanSexMode) : sexAToB (sexBToA s) = s := by
  cases s <;> rfl

def concupAToB : TripleConcupiscenceKind → ConcupiscenceDisorder
  | .sensualPleasureSubjugation => .sensoryPleasureSubjugation
  | .earthlyGoodsCovetousness => .earthlyGoodsCovetousness
  | .antiRationalSelfAssertion => .unreasonableSelfAssertion

def concupBToA : ConcupiscenceDisorder → TripleConcupiscenceKind
  | .sensoryPleasureSubjugation => .sensualPleasureSubjugation
  | .earthlyGoodsCovetousness => .earthlyGoodsCovetousness
  | .unreasonableSelfAssertion => .antiRationalSelfAssertion

theorem concup_iso_left (k : TripleConcupiscenceKind) : concupBToA (concupAToB k) = k := by
  cases k <;> rfl

theorem concup_iso_right (c : ConcupiscenceDisorder) : concupAToB (concupBToA c) = c := by
  cases c <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalCreationOfManModel`, `CanonicalCreationOfManBody`, `CreationOfManInBriefPredicates`) -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Canonical adjudicated semantic model for `P1_13_CreationOfMan` (`CCC 355..384`),
uniting Track A and Track B carriers, `Kernel.Ontology`, `Kernel.CreedExt`, and
`Kernel.Deontic` structures while isolating unassumed *In Brief* bridge targets
(`IP-1260 .. IP-1264`) outside `CanonicalCreationOfManBody`.
-/
structure CanonicalCreationOfManModel where
  -- Kernel foundations
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSubject : analogical.Entity
  maleEntity : analogical.Entity
  femaleEntity : analogical.Entity
  namedPredicate : AnalogicalPredicate
  purifiedBridge : AnalogicalBridge
  primaryCause : PrimaryCausality
  secondarySteward : SecondaryCausality
  humanNature : CompositeHumanNature
  maleAnthropology : CompositeHumanNature
  femaleAnthropology : CompositeHumanNature
  freedom : HumanFreedom
  originalGrace : GraceGift
  originalSupernaturalLife : SupernaturalLife
  solidarityAct : MoralAct
  exclusionaryDiscriminationAct : MoralAct
  bodyHonorAct : MoralAct
  bodyDespisingAct : MoralAct
  stewardshipAct : MoralAct
  arbitraryDominationAct : MoralAct
  -- Typed personal carriers (`|PartnerCandidate| > 1`, `|SexBearer| > 1`)
  PartnerCandidate : Type
  isHumanPerson : PartnerCandidate → Prop
  isAnimalCreature : PartnerCandidate → Prop
  eligibleHumanPartner : PartnerCandidate → Prop
  SexBearer : Type
  malePerson : SexBearer
  femalePerson : SexBearer
  sexOf : SexBearer → HumanSexMode
  -- I. Imago Dei & human unity (`355..361`)
  facetAffirmed : HumanUniquePlaceFacet → Prop
  unityAffirmed : HumanUnityDimension → Prop
  /-- @provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY -/
  capableOfKnowingAndLovingCreator : Prop
  willedForOwnSakeAmongVisible : Prop
  calledToShareDivineLifeByKnowledgeLove : Prop
  loveGroundsHumanDignity : Prop
  /-- @provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY -/
  personalSubjectNotMereThing : Prop
  selfKnowledgeSelfPossessionFreeSelfGift : Prop
  covenantCallToFaithAndLove : Prop
  /-- @provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY -/
  cosmosOrderedForManAndManOffersCosmosToGod : Prop
  divineSalvationCareRaisesToGlory : Prop
  /-- @provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY -/
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology : Prop
  firstAdamPatternedOnLastAdam : Prop
  secondAdamAssumesRoleToSaveImage : Prop
  /-- @provenance ccc_id=361 span=0..156 register=R3_DEONTIC -/
  solidarityAndCharityRespectingCulturalVariety : Prop
  allHumanPersonsTrulyKindred : Prop
  -- II. Body-soul hylomorphic unity (`362..368`)
  /-- @provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY -/
  corporealAndSpiritualUnityWilledWhole : Prop
  /-- @provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY -/
  soulPolysemySenses : SoulTermSense → Prop
  innermostPrincipleBearsImagoPrimacy : Prop
  /-- @provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY -/
  templeOfSpiritSumsMaterialWorld : Prop
  dutyToHonorBodyForResurrection : Prop
  /-- @provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY -/
  heartIsExistentialCenterOfDecisionForOrAgainstGod : Prop
  -- III. Sexual differentiation, transcendence, and stewardship (`369..373`)
  /-- @provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY -/
  personalDignityEqual : BiologicalSexKind → Prop
  reflectsDivinePerfections : BiologicalSexKind → Prop
  /-- @provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY -/
  godTranscendsSexualDifferentiation : Prop
  paternalAndMaternalTraitsMirrorGod : Prop
  /-- @provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY -/
  createdTogetherEachForOther : Prop
  mutualLoveRecognitionAsOtherSelf : Prop
  /-- @provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY -/
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation : Prop
  /-- @provenance ccc_id=373 span=0..373 register=R3_DEONTIC -/
  stewardshipPractices : StewardshipPractice → Prop
  stewardshipVocationSharesDivineProvidence : Prop
  arbitraryDestructiveDominationForbidden : Prop
  moralResponsibilityForEntrustedEarth : Prop
  -- IV. Original justice, holiness, and harmony (`374..379`)
  /-- @provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY -/
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation : Prop
  /-- @provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY -/
  firstParentsConstitutedInOriginalHolinessAndJustice : Prop
  /-- @provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY -/
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate : Prop
  originalHarmonyAxes : OriginalHarmonyAxis → Prop
  /-- @provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY -/
  interiorSelfMasteryGroundsExternalDominion : Prop
  immuneFromConcupiscence : TripleConcupiscenceKind → Prop
  /-- @provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY -/
  gardenWorkAsJoyfulCollaborationWithCreator : Prop
  /-- @provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY -/
  originalHarmonyForeseenYetLostByFirstParentsSin : Prop
  -- Unassumed *In Brief* bridge targets (`380..384`)
  /-- @provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY -/
  epFourFatherFormedLikenessAndRuleOverCreatures : Prop
  /-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
  predestinedToReproduceImageOfIncarnateSon : Prop
  /-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
  christFirstbornAmongManySiblings : Prop
  /-- @provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY -/
  partnershipConstitutesFirstFormOfCommunionGS12 : Prop
  /-- @provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY -/
  fromFriendshipFlowedHappinessInParadiseForManAndWoman : Prop

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Canonical Body constraints scoped strictly to `CCC 355..379` (`inBriefBlock_11.bodyIds`)
without smuggling `IP-1260 .. IP-1264`.
-/
structure CanonicalCreationOfManBody (M : CanonicalCreationOfManModel) : Prop where
  -- I. Imago Dei & human solidarity (`355..361`)
  fourfoldGenesisPlaceAffirmed : ∀ f : HumanUniquePlaceFacet, M.facetAffirmed f
  capaxDeiAndCreativeLove :
    M.capableOfKnowingAndLovingCreator ∧
    M.willedForOwnSakeAmongVisible ∧
    M.calledToShareDivineLifeByKnowledgeLove ∧
    M.loveGroundsHumanDignity ∧
    M.originalSupernaturalLife.adoptedFilialStatus = true
  personalCovenantAndFreedom :
    M.personalSubjectNotMereThing ∧
    M.selfKnowledgeSelfPossessionFreeSelfGift ∧
    M.covenantCallToFaithAndLove ∧
    M.freedom.isAuthenticExercise = true ∧
    M.freedom.hasReasonAndWill = true ∧
    M.freedom.freeConsent = true ∧
    M.freedom.cooperatingWithGrace = true
  cosmicOfferingAndGlory :
    M.cosmosOrderedForManAndManOffersCosmosToGod ∧
    M.divineSalvationCareRaisesToGlory
  christologicalArchetype :
    M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology ∧
    M.firstAdamPatternedOnLastAdam ∧
    M.secondAdamAssumesRoleToSaveImage
  fivefoldHumanUnity : ∀ u : HumanUnityDimension, M.unityAffirmed u
  solidarityDeonticLaw :
    M.solidarityAndCharityRespectingCulturalVariety ∧
    M.allHumanPersonsTrulyKindred ∧
    M.solidarityAct.isDeliberate = true ∧
    M.solidarityAct.isIntegralGood = true ∧
    M.solidarityAct.evaluateObjective = .morallyGood ∧
    M.exclusionaryDiscriminationAct.isDeliberate = true ∧
    M.exclusionaryDiscriminationAct.object.isIntrinsicallyDisordered = true
  -- II. Body-soul unity (`362..368`)
  corporealSpiritualWhole :
    M.corporealAndSpiritualUnityWilledWhole ∧
    M.humanNature.hasMaterialBody = true ∧
    M.humanNature.hasSpiritualSoul = true ∧
    M.humanNature.isCanonical = true
  soulSemanticRange :
    (∀ s : SoulTermSense, M.soulPolysemySenses s) ∧
    M.innermostPrincipleBearsImagoPrimacy
  bodilyDignityAndHonorDuty :
    M.templeOfSpiritSumsMaterialWorld ∧
    M.dutyToHonorBodyForResurrection ∧
    M.humanNature.bodyIsGood = true ∧
    M.bodyHonorAct.isDeliberate = true ∧
    M.bodyHonorAct.isIntegralGood = true ∧
    M.bodyHonorAct.evaluateObjective = .morallyGood ∧
    M.bodyDespisingAct.isDeliberate = true ∧
    M.bodyDespisingAct.object.isIntrinsicallyDisordered = true
  animaFormaCorporisSingleNature :
    M.humanNature.soulIsFormOfBody = true ∧
    M.humanNature.formsSingleHumanNature = true
  immediateDivineSoulCreationAndResurrection :
    M.humanNature.soulOrigin = .immediateCreationByGod ∧
    M.humanNature.soulIsImmortal = true ∧
    M.humanNature.bodyReunitedAtResurrection = true
  spiritNonDualityAndSupernaturalEnd :
    M.humanNature.noDualityInSoul = true ∧
    M.humanNature.spiritOrderedToSupernaturalEnd = true
  heartExistentialCenter : M.heartIsExistentialCenterOfDecisionForOrAgainstGod
  -- III. Sexual complementarity, analogical transcendence, & stewardship (`369..373`)
  equalDignityAndGoodDifferentiation :
    M.creatureProfile.isSexDifferentiated = true ∧
    M.maleAnthropology.isCanonical = true ∧
    M.femaleAnthropology.isCanonical = true ∧
    M.malePerson ≠ M.femalePerson ∧
    M.sexOf M.malePerson = .male ∧
    M.sexOf M.femalePerson = .female ∧
    (∀ s : BiologicalSexKind, M.personalDignityEqual s ∧ M.reflectsDivinePerfections s)
  divineTranscendenceOverSexAndAnalogy :
    M.analogical.isCreator M.divineSubject ∧
    M.analogical.isCreature M.maleEntity ∧
    M.analogical.isCreature M.femaleEntity ∧
    M.analogical.analogicallyGood M.divineSubject ∧
    M.maleEntity ≠ M.femaleEntity ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true ∧
    M.purifiedBridge.predicate = M.namedPredicate ∧
    M.purifiedBridge.creator = M.creatorProfile ∧
    M.purifiedBridge.creature = M.creatureProfile ∧
    M.purifiedBridge.divineAttributionValid = true ∧
    M.godTranscendsSexualDifferentiation ∧
    M.paternalAndMaternalTraitsMirrorGod
  willedForEachOtherAndAnimalExclusion :
    M.createdTogetherEachForOther ∧
    M.mutualLoveRecognitionAsOtherSelf ∧
    (∀ p : M.PartnerCandidate, M.isAnimalCreature p → ¬ M.eligibleHumanPartner p) ∧
    (∃ m f : M.PartnerCandidate,
      M.isHumanPerson m ∧ M.isHumanPerson f ∧ m ≠ f ∧
      M.eligibleHumanPartner m ∧ M.eligibleHumanPartner f)
  spousalComplementarity : M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
  providentStewardshipDuty :
    M.stewardshipPractices .providentCultivationAndCare ∧
    ¬ M.stewardshipPractices .arbitraryDestructiveDomination ∧
    M.stewardshipVocationSharesDivineProvidence ∧
    M.arbitraryDestructiveDominationForbidden ∧
    M.moralResponsibilityForEntrustedEarth ∧
    M.stewardshipAct.isDeliberate = true ∧
    M.stewardshipAct.isIntegralGood = true ∧
    M.stewardshipAct.evaluateObjective = .morallyGood ∧
    M.arbitraryDominationAct.isDeliberate = true ∧
    M.arbitraryDominationAct.object.isIntrinsicallyDisordered = true ∧
    M.secondarySteward.sustainedByPrimary = true ∧
    M.secondarySteward.genuineCreatedEfficacy = true
  -- IV. Original justice, holiness, & harmony (`374..379`)
  originalFriendshipHarmony : M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
  originalHolinessAndJustice :
    M.firstParentsConstitutedInOriginalHolinessAndJustice ∧
    M.originalSupernaturalLife.grace = M.originalGrace ∧
    M.originalSupernaturalLife.isActive = true ∧
    M.originalGrace.sanctifyingGrace = true ∧
    M.originalGrace.gratuitouslyGiven = true
  tripartiteHarmonyAndImmortality :
    M.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate ∧
    (∀ ax : OriginalHarmonyAxis, M.originalHarmonyAxes ax)
  selfMasteryImmuneConcupiscence :
    M.interiorSelfMasteryGroundsExternalDominion ∧
    (∀ k : TripleConcupiscenceKind, M.immuneFromConcupiscence k)
  gardenCollaborationAndSustenance :
    M.gardenWorkAsJoyfulCollaborationWithCreator ∧
    M.primaryCause.exNihilo = true ∧
    M.primaryCause.sustainsInBeing = true
  forfeitedByFirstParentsSin : M.originalHarmonyForeseenYetLostByFirstParentsSin

/-! ### Locked *In Brief* Target Predicates (`CCC 380..384`) -/

/-- @provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY -/
def InBrief380 (M : CanonicalCreationOfManModel) : Prop :=
  M.facetAffirmed .imagoDei ∧
  M.cosmosOrderedForManAndManOffersCosmosToGod ∧
  M.stewardshipAct.evaluateObjective = .morallyGood ∧
  M.epFourFatherFormedLikenessAndRuleOverCreatures

/-- @provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY -/
def InBrief381 (M : CanonicalCreationOfManModel) : Prop :=
  M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology ∧
  M.firstAdamPatternedOnLastAdam ∧
  M.predestinedToReproduceImageOfIncarnateSon ∧
  M.christFirstbornAmongManySiblings

/-- @provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY -/
def InBrief382 (M : CanonicalCreationOfManModel) : Prop :=
  M.humanNature.hasMaterialBody = true ∧
  M.humanNature.hasSpiritualSoul = true ∧
  M.humanNature.soulIsFormOfBody = true ∧
  M.humanNature.formsSingleHumanNature = true ∧
  M.humanNature.soulOrigin = .immediateCreationByGod ∧
  M.humanNature.soulIsImmortal = true

/-- @provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY -/
def InBrief383 (M : CanonicalCreationOfManModel) : Prop :=
  M.facetAffirmed .maleAndFemale ∧
  M.createdTogetherEachForOther ∧
  (∃ m f : M.PartnerCandidate,
    M.isHumanPerson m ∧ M.isHumanPerson f ∧ m ≠ f ∧
    M.eligibleHumanPartner m ∧ M.eligibleHumanPartner f) ∧
  M.partnershipConstitutesFirstFormOfCommunionGS12

/-- @provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY -/
def InBrief384 (M : CanonicalCreationOfManModel) : Prop :=
  M.originalSupernaturalLife.isActive = true ∧
  M.firstParentsConstitutedInOriginalHolinessAndJustice ∧
  M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation ∧
  M.gardenWorkAsJoyfulCollaborationWithCreator ∧
  M.originalHarmonyForeseenYetLostByFirstParentsSin ∧
  M.fromFriendshipFlowedHappinessInParadiseForManAndWoman

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Master *In Brief* summary bundle for `P1_13_CreationOfMan` (`inBriefBlock_11`).
-/
structure CreationOfManInBriefPredicates (M : CanonicalCreationOfManModel) : Prop where
  ib380 : InBrief380 M
  ib381 : InBrief381 M
  ib382 : InBrief382 M
  ib383 : InBrief383 M
  ib384 : InBrief384 M

/-! ## Section 3: Guardrail Theorems (Anti-Dualism, Anti-Traducianism, Anti-Univocity, Anti-Domination) -/

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
Anti-dualism and anti-traducianism theorem (`CCC 362..367, 369` via `Kernel.CreedExt`):
blocks substance dualism, traducianism, and preexistent emanationism, verifies
immortality and resurrection reunion, enforces honor over bodily contempt, and confirms
male and female anthropologies share identically canonical *anima forma corporis* unity.
-/
theorem adjudicated_creation_anti_dualism_and_anti_traducianism
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.humanNature.formsSingleHumanNature = true ∧
    M.humanNature.soulIsFormOfBody = true ∧
    M.humanNature.bodyIsGood = true ∧
    M.humanNature.noDualityInSoul = true ∧
    M.humanNature.soulIsImmortal = true ∧
    M.humanNature.bodyReunitedAtResurrection = true ∧
    M.humanNature.soulOrigin = .immediateCreationByGod ∧
    M.humanNature.soulOrigin ≠ .parentalGeneration ∧
    M.humanNature.soulOrigin ≠ .preexistentEmanation ∧
    M.maleAnthropology.isCanonical = true ∧
    M.femaleAnthropology.isCanonical = true ∧
    M.bodyHonorAct.evaluateObjective = .morallyGood ∧
    M.bodyDespisingAct.evaluateObjective = .morallyEvil := by
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanNature hBody.corporealSpiritualWhole.2.2.2
  have hdesp := intrinsic_evil_object_never_good M.bodyDespisingAct
    hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.2.1
    hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.2.2
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.2.2.2.2.1, hcomp.2.2.2.2.2.1, hcomp.2.2.2.2.2.2.2,
    hBody.immediateDivineSoulCreationAndResurrection.2.2,
    hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
    hBody.equalDignityAndGoodDifferentiation.2.1,
    hBody.equalDignityAndGoodDifferentiation.2.2.1,
    hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.1, hdesp⟩

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
Anti-univocity and anti-gender-projection theorem (`CCC 369..371`):
Creator transcends creaturely sex differentiation (`godTranscendsSexualDifferentiation`,
`namedPredicate.isProperlyPurified = true`, `analogical_blocks_univocal_leak`), while
male and female persons remain distinct and animals are excluded from spousal partnership.
-/
theorem adjudicated_creation_anti_univocity_and_anti_gender_projection
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.divineSubject ≠ M.maleEntity ∧
    M.divineSubject ≠ M.femaleEntity ∧
    M.maleEntity ≠ M.femaleEntity ∧
    ¬ (∀ x : M.analogical.Entity,
        M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
    M.namedPredicate.isProperlyPurified = true ∧
    M.godTranscendsSexualDifferentiation ∧
    M.malePerson ≠ M.femalePerson ∧
    M.sexOf M.malePerson ≠ M.sexOf M.femalePerson ∧
    (∀ p : M.PartnerCandidate, M.isAnimalCreature p → ¬ M.eligibleHumanPartner p) := by
  have ht := hBody.divineTranscendenceOverSexAndAnalogy
  have hm := analogical_separates_creator_and_creature M.analogical ht.1 ht.2.1
  have hf := analogical_separates_creator_and_creature M.analogical ht.1 ht.2.2.1
  have hblk := analogical_blocks_univocal_leak M.analogical ht.1 ht.2.2.2.1
  have hpur := M.purifiedBridge.purifiedFromFinitude ht.2.2.2.2.2.2.2.2.2.2.1
  rw [ht.2.2.2.2.2.2.2.1] at hpur
  have hsex : M.sexOf M.malePerson ≠ M.sexOf M.femalePerson := by
    rw [hBody.equalDignityAndGoodDifferentiation.2.2.2.2.1,
      hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.1]
    intro heq
    cases heq
  exact ⟨hm, hf, ht.2.2.2.2.1, hblk, hpur.1,
    ht.2.2.2.2.2.2.2.2.2.2.2.1,
    hBody.equalDignityAndGoodDifferentiation.2.2.2.1, hsex,
    hBody.willedForEachOtherAndAnimalExclusion.2.2.1⟩

/--
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
Deontic solidarity and environmental stewardship theorem (`CCC 361, 373, 378`):
human solidarity and provident stewardship evaluate `.morallyGood` under sustained
created efficacy, whereas exclusionary discrimination and destructive domination
evaluate strictly `.morallyEvil`.
-/
theorem adjudicated_creation_solidarity_and_stewardship
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.solidarityAct.evaluateObjective = .morallyGood ∧
    M.exclusionaryDiscriminationAct.evaluateObjective = .morallyEvil ∧
    M.stewardshipAct.evaluateObjective = .morallyGood ∧
    M.arbitraryDominationAct.evaluateObjective = .morallyEvil ∧
    M.stewardshipPractices .providentCultivationAndCare ∧
    ¬ M.stewardshipPractices .arbitraryDestructiveDomination ∧
    M.secondarySteward.sustainedByPrimary = true ∧
    M.primaryCause.sustainsInBeing = true := by
  rcases hBody.providentStewardshipDuty with
    ⟨hpCare, hnotDom, _, _, _, _, _, hStewObj, hDomDel, hDomDis, hSust, _⟩
  have hexcl := intrinsic_evil_object_never_good M.exclusionaryDiscriminationAct
    hBody.solidarityDeonticLaw.2.2.2.2.2.1
    hBody.solidarityDeonticLaw.2.2.2.2.2.2
  have hdom := intrinsic_evil_object_never_good M.arbitraryDominationAct hDomDel hDomDis
  exact ⟨hBody.solidarityDeonticLaw.2.2.2.2.1, hexcl,
    hStewObj, hdom, hpCare, hnotDom, hSust, hBody.gardenCollaborationAndSustenance.2.2⟩

/-! ## Section 4: Direct & Audited *In Brief* Entailments (`IP-1260 .. IP-1264`) -/

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
Pure zero-bridge entailment of `InBrief382` directly from `CCC 362, 364..366`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief382
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    InBrief382 M :=
  ⟨hBody.corporealSpiritualWhole.2.1,
   hBody.corporealSpiritualWhole.2.2.1,
   hBody.animaFormaCorporisSingleNature.1,
   hBody.animaFormaCorporisSingleNature.2,
   hBody.immediateDivineSoulCreationAndResurrection.1,
   hBody.immediateDivineSoulCreationAndResurrection.2.1⟩

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Direct Body core of `InBrief380` (zero external bridges): *imago Dei*, service to God,
and provident stewardship (`355, 358, 373`).
-/
theorem body_directly_entails_inBrief380_core
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.facetAffirmed .imagoDei ∧
    M.cosmosOrderedForManAndManOffersCosmosToGod ∧
    M.stewardshipAct.evaluateObjective = .morallyGood :=
  ⟨hBody.fourfoldGenesisPlaceAffirmed .imagoDei,
   hBody.cosmicOfferingAndGlory.1,
   hBody.providentStewardshipDuty.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=358 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
Entailment of `InBrief380` explicitly isolating `IP-1260`
(`IP1260_EPIVLiturgicalFatherStewardshipBridge`).
-/
theorem body_entails_inBrief380
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M)
    (hip1260 : IP1260_EPIVLiturgicalFatherStewardshipBridge
      (M.facetAffirmed .imagoDei)
      M.cosmosOrderedForManAndManOffersCosmosToGod
      M.stewardshipAct
      M.stewardshipVocationSharesDivineProvidence
      M.epFourFatherFormedLikenessAndRuleOverCreatures) :
    InBrief380 M :=
  have hc := body_directly_entails_inBrief380_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1260.imagoServiceStewardshipToEPIVDoxology
     hc.1 hc.2.1 hc.2.2 hBody.providentStewardshipDuty.2.2.1⟩

/--
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
Direct Body core of `InBrief381` (zero external bridges): Word-made-flesh illumination
and first-Adam/Last-Adam exemplar pattern (`359`).
-/
theorem body_directly_entails_inBrief381_core
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology ∧
    M.firstAdamPatternedOnLastAdam :=
  ⟨hBody.christologicalArchetype.1, hBody.christologicalArchetype.2.1⟩

/--
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=359 span=0..760 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
Entailment of `InBrief381` explicitly isolating `IP-1261`
(`IP1261_PaulinePredestinationImageBridge`) and `IP-1262`
(`IP1262_Rom8FirstbornFraternityBridge`).
-/
theorem body_entails_inBrief381
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M)
    (hip1261 : IP1261_PaulinePredestinationImageBridge
      M.calledToShareDivineLifeByKnowledgeLove
      M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology
      M.firstAdamPatternedOnLastAdam
      M.predestinedToReproduceImageOfIncarnateSon)
    (hip1262 : IP1262_Rom8FirstbornFraternityBridge
      M.secondAdamAssumesRoleToSaveImage
      M.allHumanPersonsTrulyKindred
      M.christFirstbornAmongManySiblings) :
    InBrief381 M :=
  have hc := body_directly_entails_inBrief381_core M hBody
  ⟨hc.1, hc.2,
   hip1261.adamTypologyToFilialPredestination
     hBody.capaxDeiAndCreativeLove.2.2.1 hc.1 hc.2,
   hip1262.kinshipAndRedemptiveExemplarToFirstborn
     hBody.christologicalArchetype.2.2 hBody.solidarityDeonticLaw.2.1⟩

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
Direct Body core of `InBrief383` (zero external bridges): male-and-female creation
and non-solitary mutual partnership (`355, 371`).
-/
theorem body_directly_entails_inBrief383_core
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.facetAffirmed .maleAndFemale ∧
    M.createdTogetherEachForOther ∧
    (∃ m f : M.PartnerCandidate,
      M.isHumanPerson m ∧ M.isHumanPerson f ∧ m ≠ f ∧
      M.eligibleHumanPartner m ∧ M.eligibleHumanPartner f) :=
  ⟨hBody.fourfoldGenesisPlaceAffirmed .maleAndFemale,
   hBody.willedForEachOtherAndAnimalExclusion.1,
   hBody.willedForEachOtherAndAnimalExclusion.2.2.2⟩

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
Entailment of `InBrief383` explicitly isolating `IP-1263`
(`IP1263_GS12FirstCommunionPriorityBridge`).
-/
theorem body_entails_inBrief383
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M)
    (hip1263 : IP1263_GS12FirstCommunionPriorityBridge
      (∀ s : BiologicalSexKind, M.personalDignityEqual s)
      M.createdTogetherEachForOther
      M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
      M.partnershipConstitutesFirstFormOfCommunionGS12) :
    InBrief383 M :=
  have hc := body_directly_entails_inBrief383_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1263.complementarityToPrimordialCommunionPriority
     (fun s => (hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.2 s).1)
     hc.2.1 hBody.spousalComplementarity⟩

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Direct Body core of `InBrief384` (zero external bridges): prelapsarian original
holiness/justice, divine amity, garden collaboration, and pre-sin scope (`374..375, 378..379`).
-/
theorem body_directly_entails_inBrief384_core
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    M.originalSupernaturalLife.isActive = true ∧
    M.firstParentsConstitutedInOriginalHolinessAndJustice ∧
    M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation ∧
    M.gardenWorkAsJoyfulCollaborationWithCreator ∧
    M.originalHarmonyForeseenYetLostByFirstParentsSin :=
  ⟨hBody.originalHolinessAndJustice.2.2.1,
   hBody.originalHolinessAndJustice.1,
   hBody.originalFriendshipHarmony,
   hBody.gardenCollaborationAndSustenance.1,
   hBody.forfeitedByFirstParentsSin⟩

/--
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=376 span=0..346 register=R1_ONTOLOGY
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Entailment of `InBrief384` explicitly isolating `IP-1264`
(`IP1264_ParadiseHappinessFromFriendshipBridge`).
-/
theorem body_entails_inBrief384
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M)
    (hip1264 : IP1264_ParadiseHappinessFromFriendshipBridge
      M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
      M.originalSupernaturalLife
      M.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
      M.gardenWorkAsJoyfulCollaborationWithCreator
      M.originalHarmonyForeseenYetLostByFirstParentsSin
      M.fromFriendshipFlowedHappinessInParadiseForManAndWoman) :
    InBrief384 M :=
  have hc := body_directly_entails_inBrief384_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1264.originalJusticeToCausalEdenicBeatitude
     hc.2.2.1 hc.1 hBody.tripartiteHarmonyAndImmortality.1 hc.2.2.2.1 hc.2.2.2.2⟩

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Master *In Brief* entailment theorem proving `CreationOfManInBriefPredicates M` from
`CanonicalCreationOfManBody M` plus explicit implicit premises `IP-1260 .. IP-1264`.
-/
theorem body_entails_creation_inBrief
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M)
    (hip1260 : IP1260_EPIVLiturgicalFatherStewardshipBridge
      (M.facetAffirmed .imagoDei)
      M.cosmosOrderedForManAndManOffersCosmosToGod
      M.stewardshipAct
      M.stewardshipVocationSharesDivineProvidence
      M.epFourFatherFormedLikenessAndRuleOverCreatures)
    (hip1261 : IP1261_PaulinePredestinationImageBridge
      M.calledToShareDivineLifeByKnowledgeLove
      M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology
      M.firstAdamPatternedOnLastAdam
      M.predestinedToReproduceImageOfIncarnateSon)
    (hip1262 : IP1262_Rom8FirstbornFraternityBridge
      M.secondAdamAssumesRoleToSaveImage
      M.allHumanPersonsTrulyKindred
      M.christFirstbornAmongManySiblings)
    (hip1263 : IP1263_GS12FirstCommunionPriorityBridge
      (∀ s : BiologicalSexKind, M.personalDignityEqual s)
      M.createdTogetherEachForOther
      M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
      M.partnershipConstitutesFirstFormOfCommunionGS12)
    (hip1264 : IP1264_ParadiseHappinessFromFriendshipBridge
      M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
      M.originalSupernaturalLife
      M.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
      M.gardenWorkAsJoyfulCollaborationWithCreator
      M.originalHarmonyForeseenYetLostByFirstParentsSin
      M.fromFriendshipFlowedHappinessInParadiseForManAndWoman) :
    CreationOfManInBriefPredicates M :=
  { ib380 := body_entails_inBrief380 M hBody hip1260
    ib381 := body_entails_inBrief381 M hBody hip1261 hip1262
    ib382 := body_directly_entails_inBrief382 M hBody
    ib383 := body_entails_inBrief383 M hBody hip1263
    ib384 := body_entails_inBrief384 M hBody hip1264 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Project `(M, hBody)` directly into Blind Track A's `CreationOfManBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    CreationOfManBodyDoctrine where
  imagoDei :=
    { freedom := M.freedom
      solidarityAct := M.solidarityAct
      exclusionaryDiscriminationAct := M.exclusionaryDiscriminationAct
      facetAffirmed := M.facetAffirmed
      unityAffirmed := M.unityAffirmed
      fourfoldGenesisPlaceAffirmed := hBody.fourfoldGenesisPlaceAffirmed
      soleVisibleCreatureWilledForSelfToKnowAndLoveGod := true
      personalSubjectSelfGiftAndCovenantCall :=
        ⟨hBody.personalCovenantAndFreedom.2.2.2.1,
         hBody.personalCovenantAndFreedom.2.2.2.2.1,
         hBody.personalCovenantAndFreedom.2.2.2.2.2.1,
         hBody.personalCovenantAndFreedom.2.2.2.2.2.2⟩
      cosmosOrderedForManAndManOffersCosmosToGod := true
      mysteryIlluminatedInWordMadeFleshAndAdamChristTypology := true
      fivefoldHumanRaceUnityAndEarthlyRight := hBody.fivefoldHumanUnity
      solidarityAndCharityRespectingCulturalVariety :=
        ⟨hBody.solidarityDeonticLaw.2.2.1,
         hBody.solidarityDeonticLaw.2.2.2.1,
         hBody.solidarityDeonticLaw.2.2.2.2.1⟩
      antiFraternalExclusionIntrinsicallyEvil :=
        ⟨hBody.solidarityDeonticLaw.2.2.2.2.2.1,
         hBody.solidarityDeonticLaw.2.2.2.2.2.2⟩ }
  hylomorphism :=
    { composite := M.humanNature
      bodyHonorAct := M.bodyHonorAct
      bodyDespisingAct := M.bodyDespisingAct
      corporealAndSpiritualWholeWilledByGod :=
        ⟨hBody.corporealSpiritualWhole.2.1,
         hBody.corporealSpiritualWhole.2.2.1,
         hBody.corporealSpiritualWhole.2.2.2⟩
      soulDenotesLifeOrInnermostSpiritualPrinciple := true
      bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty :=
        ⟨hBody.bodilyDignityAndHonorDuty.2.2.1,
         hBody.bodilyDignityAndHonorDuty.2.2.2.1,
         hBody.bodilyDignityAndHonorDuty.2.2.2.2.1,
         hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.1,
         hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.2.1,
         hBody.bodilyDignityAndHonorDuty.2.2.2.2.2.2.2⟩
      animaFormaCorporisFormsSingleNature := hBody.animaFormaCorporisSingleNature
      immediateDivineSoulCreationAndImmortalResurrection :=
        hBody.immediateDivineSoulCreationAndResurrection
      spiritOrderingIntroducesNoSoulDuality := hBody.spiritNonDualityAndSupernaturalEnd
      heartIsExistentialCenterOfDecisionForOrAgainstGod := true }
  maleFemale :=
    { analogical := M.analogical
      creatorDomain := M.creatorProfile
      humanCreatureDomain := M.creatureProfile
      stewardshipAct := M.stewardshipAct
      arbitraryDominationAct := M.arbitraryDominationAct
      godEntity := M.divineSubject
      maleEntity := M.maleEntity
      femaleEntity := M.femaleEntity
      PartnerCandidate := M.PartnerCandidate
      isHumanPerson := M.isHumanPerson
      isAnimalCreature := M.isAnimalCreature
      eligibleHumanPartner := M.eligibleHumanPartner
      personalDignityEqual := M.personalDignityEqual
      reflectsDivinePerfections := M.reflectsDivinePerfections
      equalDignityAndGoodDifferentiation :=
        ⟨hBody.equalDignityAndGoodDifferentiation.1,
         hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.2⟩
      godPureSpiritTranscendsSexYetPerfectionsReflect :=
        ⟨hBody.divineTranscendenceOverSexAndAnalogy.1,
         hBody.divineTranscendenceOverSexAndAnalogy.2.1,
         hBody.divineTranscendenceOverSexAndAnalogy.2.2.1,
         hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.1,
         hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.1,
         hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.1⟩
      godNeitherMaleNorFemale := true
      willedForEachOtherAnimalsIncapableOfPartnership :=
        ⟨hBody.willedForEachOtherAndAnimalExclusion.2.2.1,
         hBody.willedForEachOtherAndAnimalExclusion.2.2.2⟩
      notHalfMadeButComplementaryCommunionAndProcreativeCooperation := true
      providentStewardshipGoodVsDestructiveDomination :=
        ⟨hBody.providentStewardshipDuty.2.2.2.2.2.1,
         hBody.providentStewardshipDuty.2.2.2.2.2.2.1,
         hBody.providentStewardshipDuty.2.2.2.2.2.2.2.1,
         hBody.providentStewardshipDuty.2.2.2.2.2.2.2.2.1,
         hBody.providentStewardshipDuty.2.2.2.2.2.2.2.2.2.1⟩ }
  originalState :=
    { originalGrace := M.originalGrace
      originalSupernaturalLife := M.originalSupernaturalLife
      immuneFromConcupiscence := M.immuneFromConcupiscence
      friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation := true
      firstParentsConstitutedInOriginalHolinessAndJustice :=
        hBody.originalHolinessAndJustice.2
      tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate := true
      selfMasteryFreeFromTripleConcupiscence := hBody.selfMasteryImmuneConcupiscence.2
      gardenWorkAsJoyfulCollaborationWithCreator := true
      originalHarmonyForeseenYetLostByFirstParentsSin := true }
  epFourFatherFormedLikenessAndRuleOverCreatures := M.epFourFatherFormedLikenessAndRuleOverCreatures
  predestinedToReproduceIncarnateSonFirstbornOfBrethren :=
    M.predestinedToReproduceImageOfIncarnateSon ∧ M.christFirstbornAmongManySiblings
  partnershipConstitutesFirstFormOfCommunionGS12 :=
    M.partnershipConstitutesFirstFormOfCommunionGS12
  fromFriendshipFlowedHappinessInParadiseForManAndWoman :=
    M.fromFriendshipFlowedHappinessInParadiseForManAndWoman
  bodyCoreFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Project `(M, hBody)` into Blind Track B's `CreationManSystem`.
-/
def toBlindBSystem
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    CreationManSystem where
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineSubject := M.divineSubject
  creatureSubject := M.maleEntity
  namedPredicate := M.namedPredicate
  purifiedBridge := M.purifiedBridge
  primaryCause := M.primaryCause
  secondarySteward := M.secondarySteward
  humanNature := M.humanNature
  maleAnthropology := M.maleAnthropology
  femaleAnthropology := M.femaleAnthropology
  freedom := M.freedom
  graceGift := M.originalGrace
  supernaturalLife := M.originalSupernaturalLife
  solidarityLawObject := M.solidarityAct.object
  stewardshipActObject := M.stewardshipAct.object
  dominationAbuseObject := M.arbitraryDominationAct.object
  stewardshipIntention := M.stewardshipAct.intention.voluntary
  SexBearer := M.SexBearer
  malePerson := M.malePerson
  femalePerson := M.femalePerson
  sexOf := M.sexOf
  sexBearersDistinct := hBody.equalDignityAndGoodDifferentiation.2.2.2.1
  fourfoldUniqueStatus := fun f => M.facetAffirmed (uniqueFacetBToA f)
  capableOfKnowingAndLovingCreator := M.capableOfKnowingAndLovingCreator
  willedForOwnSakeAmongVisible := M.willedForOwnSakeAmongVisible
  calledToShareDivineLifeByKnowledgeLove := M.calledToShareDivineLifeByKnowledgeLove
  loveGroundsHumanDignity := M.loveGroundsHumanDignity
  personalSubjectNotMereThing := M.personalSubjectNotMereThing
  selfKnowledgeSelfPossessionFreeSelfGift := M.selfKnowledgeSelfPossessionFreeSelfGift
  covenantCallToFaithAndLove := M.covenantCallToFaithAndLove
  cosmosOrderedForHumanity := M.cosmosOrderedForManAndManOffersCosmosToGod
  humanityOrderedToServeLoveAndOfferBack := M.cosmosOrderedForManAndManOffersCosmosToGod
  divineSalvationCareRaisesToGlory := M.divineSalvationCareRaisesToGlory
  mysteryIlluminatedOnlyInIncarnateWord := M.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology
  firstAdamPatternedOnLastAdam := M.firstAdamPatternedOnLastAdam
  secondAdamAssumesRoleToSaveImage := M.secondAdamAssumesRoleToSaveImage
  unityOfHumanRaceFromSingleOrigin := M.unityAffirmed .commonOriginInGod
  sharedBodySoulNatureAndEarthlyRight :=
    M.unityAffirmed .sharedBodySoulNature ∧ M.unityAffirmed .sharedMissionAndEarthRight
  unifiedSupernaturalEndAndChristRedemption :=
    M.unityAffirmed .sharedSupernaturalEndAndMeans ∧ M.unityAffirmed .universalRedemptionInChrist
  moralLawOfSolidarityAndCharity := M.solidarityAndCharityRespectingCulturalVariety
  solidarityPreservesPersonalCulturalDiversity := M.solidarityAndCharityRespectingCulturalVariety
  allHumanPersonsTrulyKindred := M.allHumanPersonsTrulyKindred
  corporealAndSpiritualUnityWilledWhole := M.corporealAndSpiritualUnityWilledWhole
  soulPolysemySenses := M.soulPolysemySenses
  innermostPrincipleBearsImagoPrimacy := M.innermostPrincipleBearsImagoPrimacy
  bodySharesInImagoDeiDignity := M.humanNature.bodyIsGood = true
  templeOfSpiritSumsMaterialWorld := M.templeOfSpiritSumsMaterialWorld
  dutyToHonorBodyForResurrection := M.dutyToHonorBodyForResurrection
  soulIsSubstantialFormOfBody := M.humanNature.soulIsFormOfBody = true
  spiritAndMatterFormSingleNature := M.humanNature.formsSingleHumanNature = true
  soulCreatedImmediatelyByGod := M.humanNature.soulOrigin = .immediateCreationByGod
  soulImmortalAndReunitedAtResurrection :=
    M.humanNature.soulIsImmortal = true ∧ M.humanNature.bodyReunitedAtResurrection = true
  spiritDistinctionPreservesSoulIndivisibility := M.humanNature.noDualityInSoul = true
  spiritSignifiesSupernaturalOrdination := M.humanNature.spiritOrderedToSupernaturalEnd = true
  heartAsDepthsOfFreeDecisionForGod := M.heartIsExistentialCenterOfDecisionForOrAgainstGod
  equalPersonalDignityInBothSexes := ∀ s : BiologicalSexKind, M.personalDignityEqual s
  malenessAndFemalenessGoodReflectWisdom := ∀ s : BiologicalSexKind, M.reflectsDivinePerfections s
  godTranscendsSexualDifferentiation := M.godTranscendsSexualDifferentiation
  paternalAndMaternalTraitsMirrorGod := M.paternalAndMaternalTraitsMirrorGod
  createdTogetherEachForOther := M.createdTogetherEachForOther
  animalsUnsuitableAsPersonalPartner :=
    ∀ p : M.PartnerCandidate, M.isAnimalCreature p → ¬ M.eligibleHumanPartner p
  mutualLoveRecognitionAsOtherSelf := M.mutualLoveRecognitionAsOtherSelf
  complementaryNotIncompleteHalves := M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
  nuptialOneFleshAndProcreativeCooperation :=
    M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation
  stewardshipPractices := M.stewardshipPractices
  stewardshipVocationSharesDivineProvidence := M.stewardshipVocationSharesDivineProvidence
  arbitraryDestructiveDominationForbidden := M.arbitraryDestructiveDominationForbidden
  moralResponsibilityForEntrustedEarth := M.moralResponsibilityForEntrustedEarth
  createdGoodInFriendshipAndHarmony := M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
  surpassedOnlyByNewCreationGlory := M.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation
  firstParentsInOriginalHolinessJustice := M.firstParentsConstitutedInOriginalHolinessAndJustice
  originalHolinessSharesDivineLife := M.originalSupernaturalLife.isActive = true
  graceConfirmsDimensionsAgainstSufferingDeath :=
    M.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
  threefoldHarmonyComprisesOriginalJustice :=
    M.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate
  originalHarmonyAxes := M.originalHarmonyAxes
  interiorSelfMasteryGroundsExternalDominion := M.interiorSelfMasteryGroundsExternalDominion
  exemptFromTripleConcupiscence := fun c => M.immuneFromConcupiscence (concupBToA c)
  gardenWorkAsNonBurdensomeCooperation := M.gardenWorkAsJoyfulCollaborationWithCreator
  originalJusticeHarmonyLostByFirstSin := M.originalHarmonyForeseenYetLostByFirstParentsSin
  formedInLikenessToServeAndGovernCreation := M.epFourFatherFormedLikenessAndRuleOverCreatures
  predestinedToReproduceImageOfIncarnateSon := M.predestinedToReproduceImageOfIncarnateSon
  christFirstbornAmongManySiblings := M.christFirstbornAmongManySiblings
  spousalPartnershipFirstInterpersonalCommunion := M.partnershipConstitutesFirstFormOfCommunionGS12
  paradiseHappinessFlowsFromGodFriendship := M.fromFriendshipFlowedHappinessInParadiseForManAndWoman

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
Every `(M, hBody)` directly satisfies Blind Track B's full `CreationManBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    CreationManBody (toBlindBSystem M hBody) := by
  have hSolObj : M.solidarityAct.object.isGood = true := by
    have h := hBody.solidarityDeonticLaw.2.2.2.1
    simp only [MoralAct.isIntegralGood, Bool.and_eq_true] at h
    exact h.1.1.2
  have hStew : M.stewardshipAct.object.isGood = true ∧
      M.stewardshipAct.intention.voluntary.allEndsGood = true := by
    have h := hBody.providentStewardshipDuty.2.2.2.2.2.2.1
    simp only [MoralAct.isIntegralGood, MoralIntention.isGood, Bool.and_eq_true] at h
    exact ⟨h.1.1.2, h.1.2⟩
  exact
    { imagoDei :=
        { fourfoldAnthropologicalStatus := fun f =>
            hBody.fourfoldGenesisPlaceAffirmed (uniqueFacetBToA f)
          capaxDeiAndCreativeLove := hBody.capaxDeiAndCreativeLove
          personalCovenantDignity :=
            ⟨hBody.personalCovenantAndFreedom.1,
             hBody.personalCovenantAndFreedom.2.1,
             hBody.personalCovenantAndFreedom.2.2.1,
             hBody.personalCovenantAndFreedom.2.2.2.1⟩
          cosmicOfferAndSalvationHonor :=
            ⟨hBody.cosmicOfferingAndGlory.1,
             hBody.cosmicOfferingAndGlory.1,
             hBody.cosmicOfferingAndGlory.2⟩
          christologicalArchetype := hBody.christologicalArchetype
          unityOfHumanRace :=
            ⟨hBody.fivefoldHumanUnity .commonOriginInGod,
             ⟨hBody.fivefoldHumanUnity .sharedBodySoulNature,
              hBody.fivefoldHumanUnity .sharedMissionAndEarthRight⟩,
             ⟨hBody.fivefoldHumanUnity .sharedSupernaturalEndAndMeans,
              hBody.fivefoldHumanUnity .universalRedemptionInChrist⟩⟩
          solidarityAndCharityObligation :=
            ⟨hBody.solidarityDeonticLaw.1,
             hBody.solidarityDeonticLaw.1,
             hBody.solidarityDeonticLaw.2.1,
             hSolObj⟩ }
      bodySoul :=
        { corporealSpiritualWhole :=
            ⟨hBody.corporealSpiritualWhole.1,
             hBody.corporealSpiritualWhole.2.1,
             hBody.corporealSpiritualWhole.2.2.1⟩
          soulSemanticRange := hBody.soulSemanticRange
          bodilyDignityAndResurrection :=
            ⟨hBody.bodilyDignityAndHonorDuty.2.2.1,
             hBody.bodilyDignityAndHonorDuty.1,
             hBody.bodilyDignityAndHonorDuty.2.1,
             hBody.bodilyDignityAndHonorDuty.2.2.1⟩
          animaFormaCorporisSingleNature :=
            ⟨hBody.animaFormaCorporisSingleNature.1,
             hBody.animaFormaCorporisSingleNature.2,
             hBody.animaFormaCorporisSingleNature.1,
             hBody.animaFormaCorporisSingleNature.2⟩
          immediateSoulCreationAndImmortality :=
            ⟨hBody.immediateDivineSoulCreationAndResurrection.1,
             ⟨hBody.immediateDivineSoulCreationAndResurrection.2.1,
              hBody.immediateDivineSoulCreationAndResurrection.2.2⟩,
             hBody.corporealSpiritualWhole.2.2.2,
             hBody.immediateDivineSoulCreationAndResurrection.1,
             hBody.immediateDivineSoulCreationAndResurrection.2.1,
             hBody.immediateDivineSoulCreationAndResurrection.2.2⟩
          spiritNonDualityAndSupernaturalEnd :=
            ⟨hBody.spiritNonDualityAndSupernaturalEnd.1,
             hBody.spiritNonDualityAndSupernaturalEnd.2,
             hBody.spiritNonDualityAndSupernaturalEnd.1,
             hBody.spiritNonDualityAndSupernaturalEnd.2⟩
          heartDecisionDepths :=
            ⟨hBody.heartExistentialCenter,
             hBody.personalCovenantAndFreedom.2.2.2.2.1⟩ }
      maleFemale :=
        { equalDignityAndSexedGoodness :=
            ⟨fun s => (hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.2 s).1,
             fun s => (hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.2 s).2,
             hBody.equalDignityAndGoodDifferentiation.2.1,
             hBody.equalDignityAndGoodDifferentiation.2.2.1,
             hBody.equalDignityAndGoodDifferentiation.2.2.2.2.1,
             hBody.equalDignityAndGoodDifferentiation.2.2.2.2.2.1⟩
          divineTranscendenceOverSexDiff :=
            ⟨hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.2.2.2.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.2.2.2.2.2,
             hBody.divineTranscendenceOverSexAndAnalogy.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.1,
             hBody.equalDignityAndGoodDifferentiation.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.2.2.1,
             hBody.divineTranscendenceOverSexAndAnalogy.2.2.2.2.2.2.2.2.2.2.1⟩
          mutualFitHelpmateCommunion :=
            ⟨hBody.willedForEachOtherAndAnimalExclusion.1,
             hBody.willedForEachOtherAndAnimalExclusion.2.2.1,
             hBody.willedForEachOtherAndAnimalExclusion.2.1⟩
          spousalComplementarityAndTransmission :=
            ⟨hBody.spousalComplementarity, hBody.spousalComplementarity⟩
          providentStewardshipDuty := by
            rcases hBody.providentStewardshipDuty with
              ⟨hp1, hp2, hp3, hp4, hp5, _, _, _, _, hpDis, hpSust, hpEff⟩
            exact ⟨hp1, hp2, hp3, hp4, hp5, hStew.1, hpDis, hStew.2, hpSust, hpEff⟩ }
      originalJustice :=
        { originalFriendshipAndHarmony :=
            ⟨hBody.originalFriendshipHarmony, hBody.originalFriendshipHarmony⟩
          originalHolinessGraceParticipation :=
            ⟨hBody.originalHolinessAndJustice.1,
             hBody.originalHolinessAndJustice.2.2.1,
             hBody.originalHolinessAndJustice.2.2.2.2,
             hBody.originalHolinessAndJustice.2.2.1⟩
          threefoldOriginalJustice :=
            ⟨hBody.tripartiteHarmonyAndImmortality.1,
             hBody.tripartiteHarmonyAndImmortality.1,
             hBody.tripartiteHarmonyAndImmortality.2⟩
          interiorSelfMastery :=
            ⟨hBody.selfMasteryImmuneConcupiscence.1,
             fun c => hBody.selfMasteryImmuneConcupiscence.2 (concupBToA c)⟩
          edenicCollaborativeWork :=
            ⟨hBody.gardenCollaborationAndSustenance.1,
             hBody.gardenCollaborationAndSustenance.2.2⟩
          forfeitureByFirstSin := hBody.forfeitedByFirstParentsSin } }

/-- Lift Blind Track A's `CreationOfManBodyDoctrine` into `CanonicalCreationOfManModel`. -/
def blindAToCanonical
    (A : CreationOfManBodyDoctrine)
    (namedPredicate : AnalogicalPredicate)
    (purifiedBridge : AnalogicalBridge)
    (primaryCause : PrimaryCausality)
    (secondarySteward : SecondaryCausality) :
    CanonicalCreationOfManModel where
  analogical := A.maleFemale.analogical
  creatorProfile := A.maleFemale.creatorDomain
  creatureProfile := A.maleFemale.humanCreatureDomain
  divineSubject := A.maleFemale.godEntity
  maleEntity := A.maleFemale.maleEntity
  femaleEntity := A.maleFemale.femaleEntity
  namedPredicate := namedPredicate
  purifiedBridge := purifiedBridge
  primaryCause := primaryCause
  secondarySteward := secondarySteward
  humanNature := A.hylomorphism.composite
  maleAnthropology := A.hylomorphism.composite
  femaleAnthropology := A.hylomorphism.composite
  freedom := A.imagoDei.freedom
  originalGrace := A.originalState.originalGrace
  originalSupernaturalLife := A.originalState.originalSupernaturalLife
  solidarityAct := A.imagoDei.solidarityAct
  exclusionaryDiscriminationAct := A.imagoDei.exclusionaryDiscriminationAct
  bodyHonorAct := A.hylomorphism.bodyHonorAct
  bodyDespisingAct := A.hylomorphism.bodyDespisingAct
  stewardshipAct := A.maleFemale.stewardshipAct
  arbitraryDominationAct := A.maleFemale.arbitraryDominationAct
  PartnerCandidate := A.maleFemale.PartnerCandidate
  isHumanPerson := A.maleFemale.isHumanPerson
  isAnimalCreature := A.maleFemale.isAnimalCreature
  eligibleHumanPartner := A.maleFemale.eligibleHumanPartner
  SexBearer := HumanSexMode
  malePerson := .male
  femalePerson := .female
  sexOf := id
  facetAffirmed := A.imagoDei.facetAffirmed
  unityAffirmed := A.imagoDei.unityAffirmed
  capableOfKnowingAndLovingCreator :=
    A.imagoDei.soleVisibleCreatureWilledForSelfToKnowAndLoveGod = true
  willedForOwnSakeAmongVisible :=
    A.imagoDei.soleVisibleCreatureWilledForSelfToKnowAndLoveGod = true
  calledToShareDivineLifeByKnowledgeLove :=
    A.imagoDei.soleVisibleCreatureWilledForSelfToKnowAndLoveGod = true
  loveGroundsHumanDignity :=
    A.imagoDei.soleVisibleCreatureWilledForSelfToKnowAndLoveGod = true
  personalSubjectNotMereThing := A.imagoDei.freedom.isAuthenticExercise = true
  selfKnowledgeSelfPossessionFreeSelfGift := A.imagoDei.freedom.hasReasonAndWill = true
  covenantCallToFaithAndLove := A.imagoDei.freedom.freeConsent = true
  cosmosOrderedForManAndManOffersCosmosToGod :=
    A.imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true
  divineSalvationCareRaisesToGlory :=
    A.imagoDei.cosmosOrderedForManAndManOffersCosmosToGod = true
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology :=
    A.imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true
  firstAdamPatternedOnLastAdam :=
    A.imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true
  secondAdamAssumesRoleToSaveImage :=
    A.imagoDei.mysteryIlluminatedInWordMadeFleshAndAdamChristTypology = true
  solidarityAndCharityRespectingCulturalVariety :=
    A.imagoDei.solidarityAct.evaluateObjective = .morallyGood
  allHumanPersonsTrulyKindred :=
    A.imagoDei.solidarityAct.evaluateObjective = .morallyGood
  corporealAndSpiritualUnityWilledWhole :=
    A.hylomorphism.composite.isCanonical = true
  soulPolysemySenses := fun _ =>
    A.hylomorphism.soulDenotesLifeOrInnermostSpiritualPrinciple = true
  innermostPrincipleBearsImagoPrimacy :=
    A.hylomorphism.soulDenotesLifeOrInnermostSpiritualPrinciple = true
  templeOfSpiritSumsMaterialWorld := A.hylomorphism.composite.bodyIsGood = true
  dutyToHonorBodyForResurrection := A.hylomorphism.bodyHonorAct.evaluateObjective = .morallyGood
  heartIsExistentialCenterOfDecisionForOrAgainstGod :=
    A.hylomorphism.heartIsExistentialCenterOfDecisionForOrAgainstGod = true
  personalDignityEqual := A.maleFemale.personalDignityEqual
  reflectsDivinePerfections := A.maleFemale.reflectsDivinePerfections
  godTranscendsSexualDifferentiation := A.maleFemale.godNeitherMaleNorFemale = true
  paternalAndMaternalTraitsMirrorGod := A.maleFemale.godNeitherMaleNorFemale = true
  createdTogetherEachForOther :=
    ∃ m f : A.maleFemale.PartnerCandidate,
      A.maleFemale.isHumanPerson m ∧ A.maleFemale.isHumanPerson f ∧ m ≠ f ∧
      A.maleFemale.eligibleHumanPartner m ∧ A.maleFemale.eligibleHumanPartner f
  mutualLoveRecognitionAsOtherSelf :=
    ∃ m f : A.maleFemale.PartnerCandidate,
      A.maleFemale.isHumanPerson m ∧ A.maleFemale.isHumanPerson f ∧ m ≠ f ∧
      A.maleFemale.eligibleHumanPartner m ∧ A.maleFemale.eligibleHumanPartner f
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation :=
    A.maleFemale.notHalfMadeButComplementaryCommunionAndProcreativeCooperation = true
  stewardshipPractices := fun p => p = .providentCultivationAndCare
  stewardshipVocationSharesDivineProvidence :=
    A.maleFemale.stewardshipAct.evaluateObjective = .morallyGood
  arbitraryDestructiveDominationForbidden :=
    A.maleFemale.arbitraryDominationAct.object.isIntrinsicallyDisordered = true
  moralResponsibilityForEntrustedEarth :=
    A.maleFemale.stewardshipAct.evaluateObjective = .morallyGood
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation :=
    A.originalState.friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation = true
  firstParentsConstitutedInOriginalHolinessAndJustice :=
    A.originalState.originalSupernaturalLife.isActive = true
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate :=
    A.originalState.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate = true
  originalHarmonyAxes := fun _ =>
    A.originalState.tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate = true
  interiorSelfMasteryGroundsExternalDominion :=
    ∀ k : TripleConcupiscenceKind, A.originalState.immuneFromConcupiscence k
  immuneFromConcupiscence := A.originalState.immuneFromConcupiscence
  gardenWorkAsJoyfulCollaborationWithCreator :=
    A.originalState.gardenWorkAsJoyfulCollaborationWithCreator = true
  originalHarmonyForeseenYetLostByFirstParentsSin :=
    A.originalState.originalHarmonyForeseenYetLostByFirstParentsSin = true
  epFourFatherFormedLikenessAndRuleOverCreatures :=
    A.epFourFatherFormedLikenessAndRuleOverCreatures
  predestinedToReproduceImageOfIncarnateSon :=
    A.predestinedToReproduceIncarnateSonFirstbornOfBrethren
  christFirstbornAmongManySiblings :=
    A.predestinedToReproduceIncarnateSonFirstbornOfBrethren
  partnershipConstitutesFirstFormOfCommunionGS12 :=
    A.partnershipConstitutesFirstFormOfCommunionGS12
  fromFriendshipFlowedHappinessInParadiseForManAndWoman :=
    A.fromFriendshipFlowedHappinessInParadiseForManAndWoman

/--
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
Blind Track A lifts cleanly into `CanonicalCreationOfManBody` when paired with
Track B's explicit Kernel enrichments (`AnalogBridge` purification, `analogicallyGood`,
`PrimaryCausality`, `SecondaryCausality`, and `adoptedFilialStatus`).
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (A : CreationOfManBodyDoctrine)
    (namedPredicate : AnalogicalPredicate)
    (purifiedBridge : AnalogicalBridge)
    (primaryCause : PrimaryCausality)
    (secondarySteward : SecondaryCausality)
    (hGood : A.maleFemale.analogical.analogicallyGood A.maleFemale.godEntity)
    (hBridge :
      purifiedBridge.predicate = namedPredicate ∧
      purifiedBridge.creator = A.maleFemale.creatorDomain ∧
      purifiedBridge.creature = A.maleFemale.humanCreatureDomain ∧
      purifiedBridge.divineAttributionValid = true)
    (hCauses :
      primaryCause.exNihilo = true ∧
      primaryCause.sustainsInBeing = true ∧
      secondarySteward.sustainedByPrimary = true ∧
      secondarySteward.genuineCreatedEfficacy = true)
    (hAdopted : A.originalState.originalSupernaturalLife.adoptedFilialStatus = true) :
    CanonicalCreationOfManBody
      (blindAToCanonical A namedPredicate purifiedBridge primaryCause secondarySteward) := by
  have hf := A.bodyCoreFlagsHold
  have hIm := A.imagoDei.personalSubjectSelfGiftAndCovenantCall
  have hSol := A.imagoDei.solidarityAndCharityRespectingCulturalVariety
  have hEx := A.imagoDei.antiFraternalExclusionIntrinsicallyEvil
  have hWhole := A.hylomorphism.corporealAndSpiritualWholeWilledByGod
  have hBody := A.hylomorphism.bodySharesImagoDeiAndMicrocosmicPraiseAndHonorDuty
  have hMF := A.maleFemale.godPureSpiritTranscendsSexYetPerfectionsReflect
  have hStew := A.maleFemale.providentStewardshipGoodVsDestructiveDomination
  have hOrig := A.originalState.firstParentsConstitutedInOriginalHolinessAndJustice
  exact
    { fourfoldGenesisPlaceAffirmed := A.imagoDei.fourfoldGenesisPlaceAffirmed
      capaxDeiAndCreativeLove := ⟨hf.1, hf.1, hf.1, hf.1, hAdopted⟩
      personalCovenantAndFreedom :=
        ⟨hIm.1, hIm.2.1, hIm.2.2.1, hIm.1, hIm.2.1, hIm.2.2.1, hIm.2.2.2⟩
      cosmicOfferingAndGlory := ⟨hf.2.1, hf.2.1⟩
      christologicalArchetype := ⟨hf.2.2.1, hf.2.2.1, hf.2.2.1⟩
      fivefoldHumanUnity := A.imagoDei.fivefoldHumanRaceUnityAndEarthlyRight
      solidarityDeonticLaw :=
        ⟨hSol.2.2, hSol.2.2, hSol.1, hSol.2.1, hSol.2.2, hEx.1, hEx.2⟩
      corporealSpiritualWhole := ⟨hWhole.2.2, hWhole.1, hWhole.2.1, hWhole.2.2⟩
      soulSemanticRange := ⟨fun _ => hf.2.2.2.1, hf.2.2.2.1⟩
      bodilyDignityAndHonorDuty :=
        ⟨hBody.1, hBody.2.2.2.1, hBody.1, hBody.2.1, hBody.2.2.1, hBody.2.2.2.1,
         hBody.2.2.2.2.1, hBody.2.2.2.2.2⟩
      animaFormaCorporisSingleNature := A.hylomorphism.animaFormaCorporisFormsSingleNature
      immediateDivineSoulCreationAndResurrection :=
        A.hylomorphism.immediateDivineSoulCreationAndImmortalResurrection
      spiritNonDualityAndSupernaturalEnd :=
        A.hylomorphism.spiritOrderingIntroducesNoSoulDuality
      heartExistentialCenter := hf.2.2.2.2.1
      equalDignityAndGoodDifferentiation :=
        ⟨A.maleFemale.equalDignityAndGoodDifferentiation.1, hWhole.2.2, hWhole.2.2,
         (by intro h; cases h), rfl, rfl,
         A.maleFemale.equalDignityAndGoodDifferentiation.2⟩
      divineTranscendenceOverSexAndAnalogy :=
        ⟨hMF.1, hMF.2.1, hMF.2.2.1, hGood, hMF.2.2.2.2.2,
         hMF.2.2.2.1, hMF.2.2.2.2.1,
         hBridge.1, hBridge.2.1, hBridge.2.2.1, hBridge.2.2.2,
         hf.2.2.2.2.2.1, hf.2.2.2.2.2.1⟩
      willedForEachOtherAndAnimalExclusion :=
        ⟨A.maleFemale.willedForEachOtherAnimalsIncapableOfPartnership.2,
         A.maleFemale.willedForEachOtherAnimalsIncapableOfPartnership.2,
         A.maleFemale.willedForEachOtherAnimalsIncapableOfPartnership.1,
         A.maleFemale.willedForEachOtherAnimalsIncapableOfPartnership.2⟩
      spousalComplementarity := hf.2.2.2.2.2.2.1
      providentStewardshipDuty :=
        ⟨rfl, (by intro h; cases h), hStew.2.2.1, hStew.2.2.2.2, hStew.2.2.1,
         hStew.1, hStew.2.1, hStew.2.2.1, hStew.2.2.2.1, hStew.2.2.2.2,
         hCauses.2.2.1, hCauses.2.2.2⟩
      originalFriendshipHarmony := hf.2.2.2.2.2.2.2.1
      originalHolinessAndJustice := ⟨hOrig.2.1, hOrig.1, hOrig.2.1, hOrig.2.2.1, hOrig.2.2.2⟩
      tripartiteHarmonyAndImmortality := ⟨hf.2.2.2.2.2.2.2.2.1, fun _ => hf.2.2.2.2.2.2.2.2.1⟩
      selfMasteryImmuneConcupiscence :=
        ⟨A.originalState.selfMasteryFreeFromTripleConcupiscence,
         A.originalState.selfMasteryFreeFromTripleConcupiscence⟩
      gardenCollaborationAndSustenance := ⟨hf.2.2.2.2.2.2.2.2.2.1, hCauses.1, hCauses.2.1⟩
      forfeitedByFirstParentsSin := hf.2.2.2.2.2.2.2.2.2.2 }

/-- Lift Blind Track B's `CreationManSystem` into `CanonicalCreationOfManModel`. -/
def blindBToCanonical
    (S : CreationManSystem)
    (femaleEntity : S.analogical.Entity)
    (solidarityAct exclusionaryDiscriminationAct bodyHonorAct bodyDespisingAct
      stewardshipAct arbitraryDominationAct : MoralAct)
    (PartnerCandidate : Type)
    (isHumanPerson isAnimalCreature eligibleHumanPartner : PartnerCandidate → Prop) :
    CanonicalCreationOfManModel where
  analogical := S.analogical
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  divineSubject := S.divineSubject
  maleEntity := S.creatureSubject
  femaleEntity := femaleEntity
  namedPredicate := S.namedPredicate
  purifiedBridge := S.purifiedBridge
  primaryCause := S.primaryCause
  secondarySteward := S.secondarySteward
  humanNature := S.humanNature
  maleAnthropology := S.maleAnthropology
  femaleAnthropology := S.femaleAnthropology
  freedom := S.freedom
  originalGrace := S.graceGift
  originalSupernaturalLife := S.supernaturalLife
  solidarityAct := solidarityAct
  exclusionaryDiscriminationAct := exclusionaryDiscriminationAct
  bodyHonorAct := bodyHonorAct
  bodyDespisingAct := bodyDespisingAct
  stewardshipAct := stewardshipAct
  arbitraryDominationAct := arbitraryDominationAct
  PartnerCandidate := PartnerCandidate
  isHumanPerson := isHumanPerson
  isAnimalCreature := isAnimalCreature
  eligibleHumanPartner := eligibleHumanPartner
  SexBearer := S.SexBearer
  malePerson := S.malePerson
  femalePerson := S.femalePerson
  sexOf := S.sexOf
  facetAffirmed := fun f => S.fourfoldUniqueStatus (uniqueFacetAToB f)
  unityAffirmed := fun u =>
    match u with
    | .commonOriginInGod => S.unityOfHumanRaceFromSingleOrigin
    | .sharedBodySoulNature => S.sharedBodySoulNatureAndEarthlyRight
    | .sharedMissionAndEarthRight => S.sharedBodySoulNatureAndEarthlyRight
    | .sharedSupernaturalEndAndMeans => S.unifiedSupernaturalEndAndChristRedemption
    | .universalRedemptionInChrist => S.unifiedSupernaturalEndAndChristRedemption
  capableOfKnowingAndLovingCreator := S.capableOfKnowingAndLovingCreator
  willedForOwnSakeAmongVisible := S.willedForOwnSakeAmongVisible
  calledToShareDivineLifeByKnowledgeLove := S.calledToShareDivineLifeByKnowledgeLove
  loveGroundsHumanDignity := S.loveGroundsHumanDignity
  personalSubjectNotMereThing := S.personalSubjectNotMereThing
  selfKnowledgeSelfPossessionFreeSelfGift := S.selfKnowledgeSelfPossessionFreeSelfGift
  covenantCallToFaithAndLove := S.covenantCallToFaithAndLove
  cosmosOrderedForManAndManOffersCosmosToGod :=
    S.cosmosOrderedForHumanity ∧ S.humanityOrderedToServeLoveAndOfferBack
  divineSalvationCareRaisesToGlory := S.divineSalvationCareRaisesToGlory
  mysteryIlluminatedInWordMadeFleshAndAdamChristTypology :=
    S.mysteryIlluminatedOnlyInIncarnateWord
  firstAdamPatternedOnLastAdam := S.firstAdamPatternedOnLastAdam
  secondAdamAssumesRoleToSaveImage := S.secondAdamAssumesRoleToSaveImage
  solidarityAndCharityRespectingCulturalVariety :=
    S.moralLawOfSolidarityAndCharity ∧ S.solidarityPreservesPersonalCulturalDiversity
  allHumanPersonsTrulyKindred := S.allHumanPersonsTrulyKindred
  corporealAndSpiritualUnityWilledWhole := S.corporealAndSpiritualUnityWilledWhole
  soulPolysemySenses := S.soulPolysemySenses
  innermostPrincipleBearsImagoPrimacy := S.innermostPrincipleBearsImagoPrimacy
  templeOfSpiritSumsMaterialWorld :=
    S.bodySharesInImagoDeiDignity ∧ S.templeOfSpiritSumsMaterialWorld
  dutyToHonorBodyForResurrection := S.dutyToHonorBodyForResurrection
  heartIsExistentialCenterOfDecisionForOrAgainstGod := S.heartAsDepthsOfFreeDecisionForGod
  personalDignityEqual := fun _ => S.equalPersonalDignityInBothSexes
  reflectsDivinePerfections := fun _ => S.malenessAndFemalenessGoodReflectWisdom
  godTranscendsSexualDifferentiation := S.godTranscendsSexualDifferentiation
  paternalAndMaternalTraitsMirrorGod := S.paternalAndMaternalTraitsMirrorGod
  createdTogetherEachForOther := S.createdTogetherEachForOther
  mutualLoveRecognitionAsOtherSelf := S.mutualLoveRecognitionAsOtherSelf
  notHalfMadeButComplementaryCommunionAndProcreativeCooperation :=
    S.complementaryNotIncompleteHalves ∧ S.nuptialOneFleshAndProcreativeCooperation
  stewardshipPractices := S.stewardshipPractices
  stewardshipVocationSharesDivineProvidence := S.stewardshipVocationSharesDivineProvidence
  arbitraryDestructiveDominationForbidden := S.arbitraryDestructiveDominationForbidden
  moralResponsibilityForEntrustedEarth := S.moralResponsibilityForEntrustedEarth
  friendshipInnerAndCosmicHarmonySurpassedOnlyByNewCreation :=
    S.createdGoodInFriendshipAndHarmony ∧ S.surpassedOnlyByNewCreationGlory
  firstParentsConstitutedInOriginalHolinessAndJustice := S.firstParentsInOriginalHolinessJustice
  tripartiteHarmonyAndPreternaturalImmortalityWhileIntimate :=
    S.graceConfirmsDimensionsAgainstSufferingDeath ∧ S.threefoldHarmonyComprisesOriginalJustice
  originalHarmonyAxes := S.originalHarmonyAxes
  interiorSelfMasteryGroundsExternalDominion := S.interiorSelfMasteryGroundsExternalDominion
  immuneFromConcupiscence := fun k => S.exemptFromTripleConcupiscence (concupAToB k)
  gardenWorkAsJoyfulCollaborationWithCreator := S.gardenWorkAsNonBurdensomeCooperation
  originalHarmonyForeseenYetLostByFirstParentsSin := S.originalJusticeHarmonyLostByFirstSin
  epFourFatherFormedLikenessAndRuleOverCreatures := S.formedInLikenessToServeAndGovernCreation
  predestinedToReproduceImageOfIncarnateSon := S.predestinedToReproduceImageOfIncarnateSon
  christFirstbornAmongManySiblings := S.christFirstbornAmongManySiblings
  partnershipConstitutesFirstFormOfCommunionGS12 := S.spousalPartnershipFirstInterpersonalCommunion
  fromFriendshipFlowedHappinessInParadiseForManAndWoman := S.paradiseHappinessFlowsFromGodFriendship

/--
@provenance ccc_id=357 span=0..396 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
Blind Track B (`CreationManBody S`) lifts to `CanonicalCreationOfManBody` when
paired with Track A's explicit `MoralAct` witnesses, `PartnerCandidate` animal exclusion,
distinct `femaleEntity`, `freedom.cooperatingWithGrace = true`, and `supernaturalLife.grace` match.
-/
theorem blindB_withActsAndPartners_implies_canonicalBody
    (S : CreationManSystem) (hB : CreationManBody S)
    (femaleEntity : S.analogical.Entity)
    (hFemale : S.analogical.isCreature femaleEntity ∧ S.creatureSubject ≠ femaleEntity)
    (solidarityAct exclusionaryDiscriminationAct bodyHonorAct bodyDespisingAct
      stewardshipAct arbitraryDominationAct : MoralAct)
    (hActs :
      solidarityAct.isDeliberate = true ∧ solidarityAct.isIntegralGood = true ∧
      solidarityAct.evaluateObjective = .morallyGood ∧
      exclusionaryDiscriminationAct.isDeliberate = true ∧
      exclusionaryDiscriminationAct.object.isIntrinsicallyDisordered = true ∧
      bodyHonorAct.isDeliberate = true ∧ bodyHonorAct.isIntegralGood = true ∧
      bodyHonorAct.evaluateObjective = .morallyGood ∧
      bodyDespisingAct.isDeliberate = true ∧
      bodyDespisingAct.object.isIntrinsicallyDisordered = true ∧
      stewardshipAct.isDeliberate = true ∧ stewardshipAct.isIntegralGood = true ∧
      stewardshipAct.evaluateObjective = .morallyGood ∧
      arbitraryDominationAct.isDeliberate = true ∧
      arbitraryDominationAct.object.isIntrinsicallyDisordered = true)
    (PartnerCandidate : Type)
    (isHumanPerson isAnimalCreature eligibleHumanPartner : PartnerCandidate → Prop)
    (hPart :
      (∀ p : PartnerCandidate, isAnimalCreature p → ¬ eligibleHumanPartner p) ∧
      (∃ m f : PartnerCandidate,
        isHumanPerson m ∧ isHumanPerson f ∧ m ≠ f ∧
        eligibleHumanPartner m ∧ eligibleHumanPartner f))
    (hCoop : S.freedom.cooperatingWithGrace = true)
    (hGrace : S.supernaturalLife.grace = S.graceGift ∧ S.graceGift.sanctifyingGrace = true)
    (hExNihilo : S.primaryCause.exNihilo = true) :
    CanonicalCreationOfManBody
      (blindBToCanonical S femaleEntity solidarityAct exclusionaryDiscriminationAct
        bodyHonorAct bodyDespisingAct stewardshipAct arbitraryDominationAct
        PartnerCandidate isHumanPerson isAnimalCreature eligibleHumanPartner) := by
  have hFreeAuth := hB.imagoDei.personalCovenantDignity.2.2.2
  have hFreeBits : S.freedom.hasReasonAndWill = true ∧ S.freedom.freeConsent = true := by
    simp only [HumanFreedom.isAuthenticExercise, Bool.and_eq_true] at hFreeAuth
    exact hFreeAuth.1
  exact
    { fourfoldGenesisPlaceAffirmed := fun f =>
        hB.imagoDei.fourfoldAnthropologicalStatus (uniqueFacetAToB f)
      capaxDeiAndCreativeLove := hB.imagoDei.capaxDeiAndCreativeLove
      personalCovenantAndFreedom :=
        ⟨hB.imagoDei.personalCovenantDignity.1,
         hB.imagoDei.personalCovenantDignity.2.1,
         hB.imagoDei.personalCovenantDignity.2.2.1,
         hFreeAuth, hFreeBits.1, hFreeBits.2, hCoop⟩
      cosmicOfferingAndGlory :=
        ⟨⟨hB.imagoDei.cosmicOfferAndSalvationHonor.1,
          hB.imagoDei.cosmicOfferAndSalvationHonor.2.1⟩,
         hB.imagoDei.cosmicOfferAndSalvationHonor.2.2⟩
      christologicalArchetype := hB.imagoDei.christologicalArchetype
      fivefoldHumanUnity := fun u => by
        cases u
        · exact hB.imagoDei.unityOfHumanRace.1
        · exact hB.imagoDei.unityOfHumanRace.2.1
        · exact hB.imagoDei.unityOfHumanRace.2.1
        · exact hB.imagoDei.unityOfHumanRace.2.2
        · exact hB.imagoDei.unityOfHumanRace.2.2
      solidarityDeonticLaw :=
        ⟨⟨hB.imagoDei.solidarityAndCharityObligation.1,
          hB.imagoDei.solidarityAndCharityObligation.2.1⟩,
         hB.imagoDei.solidarityAndCharityObligation.2.2.1,
         hActs.1, hActs.2.1, hActs.2.2.1, hActs.2.2.2.1, hActs.2.2.2.2.1⟩
      corporealSpiritualWhole :=
        ⟨hB.bodySoul.corporealSpiritualWhole.1,
         hB.bodySoul.corporealSpiritualWhole.2.1,
         hB.bodySoul.corporealSpiritualWhole.2.2,
         hB.bodySoul.immediateSoulCreationAndImmortality.2.2.1⟩
      soulSemanticRange := hB.bodySoul.soulSemanticRange
      bodilyDignityAndHonorDuty :=
        ⟨⟨hB.bodySoul.bodilyDignityAndResurrection.1,
          hB.bodySoul.bodilyDignityAndResurrection.2.1⟩,
         hB.bodySoul.bodilyDignityAndResurrection.2.2.1,
         hB.bodySoul.bodilyDignityAndResurrection.2.2.2,
         hActs.2.2.2.2.2.1, hActs.2.2.2.2.2.2.1, hActs.2.2.2.2.2.2.2.1,
         hActs.2.2.2.2.2.2.2.2.1, hActs.2.2.2.2.2.2.2.2.2.1⟩
      animaFormaCorporisSingleNature :=
        ⟨hB.bodySoul.animaFormaCorporisSingleNature.2.2.1,
         hB.bodySoul.animaFormaCorporisSingleNature.2.2.2⟩
      immediateDivineSoulCreationAndResurrection :=
        ⟨hB.bodySoul.immediateSoulCreationAndImmortality.2.2.2.1,
         hB.bodySoul.immediateSoulCreationAndImmortality.2.2.2.2.1,
         hB.bodySoul.immediateSoulCreationAndImmortality.2.2.2.2.2⟩
      spiritNonDualityAndSupernaturalEnd :=
        ⟨hB.bodySoul.spiritNonDualityAndSupernaturalEnd.2.2.1,
         hB.bodySoul.spiritNonDualityAndSupernaturalEnd.2.2.2⟩
      heartExistentialCenter := hB.bodySoul.heartDecisionDepths.1
      equalDignityAndGoodDifferentiation :=
        ⟨hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.1,
         hB.maleFemale.equalDignityAndSexedGoodness.2.2.1,
         hB.maleFemale.equalDignityAndSexedGoodness.2.2.2.1,
         S.sexBearersDistinct,
         hB.maleFemale.equalDignityAndSexedGoodness.2.2.2.2.1,
         hB.maleFemale.equalDignityAndSexedGoodness.2.2.2.2.2,
         fun _ => ⟨hB.maleFemale.equalDignityAndSexedGoodness.1,
                   hB.maleFemale.equalDignityAndSexedGoodness.2.1⟩⟩
      divineTranscendenceOverSexAndAnalogy :=
        ⟨hB.maleFemale.divineTranscendenceOverSexDiff.2.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.1,
         hFemale.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.1,
         hFemale.2,
         by
           have hpur := S.purifiedBridge.purifiedFromFinitude
             hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.2.2
           rw [hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.1] at hpur
           exact hpur.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.2.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.2.2.2.2.2.2.2.2.2,
         hB.maleFemale.divineTranscendenceOverSexDiff.1,
         hB.maleFemale.divineTranscendenceOverSexDiff.2.1⟩
      willedForEachOtherAndAnimalExclusion :=
        ⟨hB.maleFemale.mutualFitHelpmateCommunion.1,
         hB.maleFemale.mutualFitHelpmateCommunion.2.2,
         hPart.1, hPart.2⟩
      spousalComplementarity := hB.maleFemale.spousalComplementarityAndTransmission
      providentStewardshipDuty := by
        rcases hB.maleFemale.providentStewardshipDuty with
          ⟨hp1, hp2, hp3, hp4, hp5, _, _, _, hpSust, hpEff⟩
        rcases hActs with
          ⟨_, _, _, _, _, _, _, _, _, _, hsDel, hsInt, hsObj, hdDel, hdDis⟩
        exact ⟨hp1, hp2, hp3, hp4, hp5, hsDel, hsInt, hsObj, hdDel, hdDis, hpSust, hpEff⟩
      originalFriendshipHarmony := hB.originalJustice.originalFriendshipAndHarmony
      originalHolinessAndJustice :=
        ⟨hB.originalJustice.originalHolinessGraceParticipation.1,
         hGrace.1,
         hB.originalJustice.originalHolinessGraceParticipation.2.2.2,
         hGrace.2,
         hB.originalJustice.originalHolinessGraceParticipation.2.2.1⟩
      tripartiteHarmonyAndImmortality :=
        ⟨⟨hB.originalJustice.threefoldOriginalJustice.1,
          hB.originalJustice.threefoldOriginalJustice.2.1⟩,
         hB.originalJustice.threefoldOriginalJustice.2.2⟩
      selfMasteryImmuneConcupiscence :=
        ⟨hB.originalJustice.interiorSelfMastery.1,
         fun k => hB.originalJustice.interiorSelfMastery.2 (concupAToB k)⟩
      gardenCollaborationAndSustenance :=
        ⟨hB.originalJustice.edenicCollaborativeWork.1,
         hExNihilo,
         hB.originalJustice.edenicCollaborativeWork.2⟩
      forfeitedByFirstParentsSin := hB.originalJustice.forfeitureByFirstSin }

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all five *In Brief* propositions (`CCC 380..384`)
between `CanonicalCreationOfManModel` and Blind Track A under `toBlindADoctrine`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief380 M ↔ FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief380 A) ∧
    (InBrief381 M ↔ FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief381 A) ∧
    (InBrief382 M ↔ FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief382 A) ∧
    (InBrief383 M ↔ FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief383 A) ∧
    (InBrief384 M ↔ FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief384 A) := by
  intro A
  have hc80 := body_directly_entails_inBrief380_core M hBody
  have hc81 := body_directly_entails_inBrief381_core M hBody
  have hc82 := body_directly_entails_inBrief382 M hBody
  have hc83 := body_directly_entails_inBrief383_core M hBody
  have hc84 := body_directly_entails_inBrief384_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨h.1, rfl, h.2.2.1, h.2.2.2⟩⟩
    · intro h; exact ⟨hc80.1, hc80.2.1, hc80.2.2, h.fatherFormedLikenessServiceAndStewardship.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, ⟨h.2.2.1, h.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hc81.1, hc81.2, h.predestinedToIncarnateSonImage.2.1,
        h.predestinedToIncarnateSonImage.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.CreationOfMan.body_directly_entails_inBrief382 A
    · intro _
      exact hc82
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.2.1, h.2.2.2⟩⟩
    · intro h; exact ⟨hc83.1, hc83.2.1, hc83.2.2, h.nonSolitaryMaleFemaleFirstCommunion.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, rfl, rfl, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc84.1, hc84.2.1, hc84.2.2.1, hc84.2.2.2.1, hc84.2.2.2.2,
        h.originalHolinessJusticeAndFriendshipHappiness.2.2.2⟩

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=381 span=0..214 register=R1_ONTOLOGY
@provenance ccc_id=382 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=383 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all five *In Brief* propositions (`CCC 380..384`)
between `CanonicalCreationOfManModel` and Blind Track B under `toBlindBSystem`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    let S := toBlindBSystem M hBody
    (InBrief380 M ↔ FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief380 S) ∧
    (InBrief381 M ↔ FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief381 S) ∧
    (InBrief382 M ↔ FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief382 S) ∧
    (InBrief383 M ↔ FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief383 S) ∧
    (InBrief384 M ↔ FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief384 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc80 := body_directly_entails_inBrief380_core M hBody
  have hc81 := body_directly_entails_inBrief381_core M hBody
  have hc82 := body_directly_entails_inBrief382 M hBody
  have hc83 := body_directly_entails_inBrief383_core M hBody
  have hc84 := body_directly_entails_inBrief384_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨hBody.fourfoldGenesisPlaceAffirmed .imagoDei,
        hc80.2.1, h.2.2.2⟩
    · intro h
      exact ⟨hc80.1, hc80.2.1, hc80.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · intro h; exact ⟨hc81.1, h.1, h.2.1, h.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.CreationOfMan.body_entails_inBrief_382 S hBB
    · intro _
      exact hc82
  · constructor
    · intro h
      exact ⟨hBody.fourfoldGenesisPlaceAffirmed .maleAndFemale, h.2.1, h.2.2.2⟩
    · intro h
      exact ⟨hc83.1, h.2.1, hc83.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    · intro h; exact ⟨hc84.1, hc84.2.1, hc84.2.2.1, hc84.2.2.2.1, hc84.2.2.2.2, h.2.2⟩

/--
@provenance ccc_id=380 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=384 span=0..184 register=R1_ONTOLOGY
Direct transitive `BlindA ↔ BlindB` equivalence across all five *In Brief*
propositions (`CCC 380..384`) mediated by `CanonicalCreationOfManModel`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief380 A ↔
      FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief380 S) ∧
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief381 A ↔
      FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief381 S) ∧
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief382 A ↔
      FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief382 S) ∧
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief383 A ↔
      FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief383 S) ∧
    (FormalCCC.BlindA.Pillar1.CreationOfMan.InBrief384 A ↔
      FormalCCC.BlindB.Pillar1.CreationOfMan.InBrief384 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.symm.trans hB.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.CreationOfMan
