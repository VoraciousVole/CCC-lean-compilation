import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple
import FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple
import FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple

/-!
Adjudicated canonical formalization of Cluster `P1_25_ChurchBodyAndTemple`
(`CCC 781..810`, Tier 1, `inBriefBlock_26` / `B26`):
- Locks strictly three structures (`CanonicalChurchBodyAndTempleModel`,
  `CanonicalChurchBodyAndTempleBody` over `CCC 781..801`, and
  `ChurchBodyAndTempleInBriefPredicates` over `CCC 802..810`).
- Verifies all `30` nodes (`26 R1_ONTOLOGY`, `1 R2_SACRAMENTAL` [`784`],
  `3 R3_DEONTIC` [`786, 800, 801`], `0 R4_PASTORAL`), all secondary registers
  (`3 R1`, `7 R2`, `3 R3`, `3 R4`), and proves `0` primary `R4_PASTORAL`
  anchors both structurally and directly from `CanonicalChurchBodyAndTempleBody`.
- Unifies Track A (`faithfulMemberEntity` distinctness on `796`, `selfIndulgentNeglectAct`
  on `786`, universal `CharismClaim` discernment on `799..801`, enumerated
  `SpiritOperationKind` & `PeopleOfGodMark` coverages, `eschatology.isCanonical`,
  and `InBrief802` / `810` cores) and Track B (`CompositeHumanNature` on `797`,
  `GraceGift` on `782`, `GraceFreeWillCooperation` on `793`, `confirmationAnointingCfg`
  on `798`, `pastoralShepherdMinister` + `extinguishingSpiritAct` on `801`,
  `charityNewLawAct` on `782`, `pureConscienceDevotionAct` on `786`, multi-element
  `CovenantCarrier` / `CollectiveCarrier` / `MunusCarrier` / `BridalPartnerCarrier` /
  `CharismCarrier`, and `786` paschal ransom inside `802`), plus `preservesApostolicDepositOfFaith`
  on `785`.
- Preserves zero-bridge direct entailments (`InBrief803`, `InBrief809`), exports direct
  Body cores (`802, 804..808, 810`), atomically splits `808`'s blood-cleansing (`IP-1505`)
  from *Ecclesia Mater* maternal fecundity (`IP-1506`), catalogs `IP-1500 .. IP-1507`,
  and proves full dual-blind equivalence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple
open FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple
  (PeopleOfGodMark MessianicOffice BodyOfChristAspect SpiritOperationKind
   ChurchBodyAndTempleBodyDoctrine)
open FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple
  (CovenantEconomyStage PeopleCollectiveKind ChristParticipatedMunus
   BodyMysticalAspect BridalPersonalRole CharismDiscernmentOutcome
   ChurchBodyTempleSystem ChurchBodyTempleBody)

/-! ## Section 1: Block `B26` Alignment, Zero `R4_PASTORAL` Proof, & Enum Isomorphisms -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_25_ChurchBodyAndTemple` (`CCC 781..810`).
-/
def adjClusterRef_P1_25 : ClusterRef :=
  { clusterId := "P1_25_ChurchBodyAndTemple"
    pillar := 1
    startId := 781
    endId := 810
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Ordered slice of all `30` structural nodes (`CCC 781..810`) from `p1Chunk15` and `p1Chunk16`.
-/
def adjChurchBodyAndTempleNodes : List ParagraphNode :=
  p1Chunk15.drop 30 ++ p1Chunk16.take 10

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Structural alignment verifying `inBriefBlock_26` (`B26`), `21` body IDs (`781..801`),
`9` *In Brief* IDs (`802..810`), exact primary register counts (`26 R1`, `1 R2`,
`3 R3`, `0 R4`), all secondary register ID distributions (`3 R1`, `7 R2`, `3 R3`, `3 R4`),
and universal `nodeValid = true`.
-/
theorem adjudicated_inBriefBlock_B26_aligned :
    adjClusterRef_P1_25.isValid = true ∧
    inBriefBlock_26.blockId = "B26" ∧
    inBriefBlock_26.pillar = 1 ∧
    blockValid inBriefBlock_26 = true ∧
    inBriefBlock_26.isCrossArticle = false ∧
    inBriefBlock_26.bodyIds = List.range' 781 21 ∧
    inBriefBlock_26.inBriefIds = List.range' 802 9 ∧
    adjChurchBodyAndTempleNodes.length = 30 ∧
    adjChurchBodyAndTempleNodes.map (·.cccId) = List.range' 781 30 ∧
    adjChurchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 26 ∧
    adjChurchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    adjChurchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    adjChurchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map
      (·.cccId) = [784] ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map
      (·.cccId) = [786, 800, 801] ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map
      (·.cccId) = [784, 786, 800] ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map
      (·.cccId) = [782, 787, 790, 798, 801, 804, 805] ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map
      (·.cccId) = [782, 783, 791] ∧
    (adjChurchBodyAndTempleNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map
      (·.cccId) = [793, 794, 795] ∧
    adjChurchBodyAndTempleNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, inBriefBlock_26_valid, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Formal proof that `P1_25_ChurchBodyAndTemple` (`CCC 781..810`) contains zero primary
`R4_PASTORAL` anchors: any `PastoralAnchor` pointing into `adjChurchBodyAndTempleNodes`
derives `False`.
-/
theorem no_pastoral_anchors_in_adjChurchBodyAndTemple :
    ∀ pa : PastoralAnchor, pa.node ∈ adjChurchBodyAndTempleNodes → False := by
  intro pa hmem
  have hall :
      adjChurchBodyAndTempleNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := rfl
  have hchk := List.all_eq_true.mp hall pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/-! ### Bijective Enum Maps Between Blind Track A and Blind Track B -/

def officeAToB : MessianicOffice → ChristParticipatedMunus
  | .priestlyOffice => .priestlyMunus
  | .propheticOffice => .propheticMunus
  | .royalOffice => .kinglyMunus

def officeBToA : ChristParticipatedMunus → MessianicOffice
  | .priestlyMunus => .priestlyOffice
  | .propheticMunus => .propheticOffice
  | .kinglyMunus => .royalOffice

theorem office_iso_left (o : MessianicOffice) : officeBToA (officeAToB o) = o := by
  cases o <;> rfl

theorem office_iso_right (m : ChristParticipatedMunus) : officeAToB (officeBToA m) = m := by
  cases m <;> rfl

def aspectAToB : BodyOfChristAspect → BodyMysticalAspect
  | .unityAndDiversityOfMembers => .memberMutualUnityInChrist
  | .christHeadOfBody => .christHeadshipPreeminence
  | .churchBrideOfChrist => .bridalCovenantalPartner

def aspectBToA : BodyMysticalAspect → BodyOfChristAspect
  | .memberMutualUnityInChrist => .unityAndDiversityOfMembers
  | .christHeadshipPreeminence => .christHeadOfBody
  | .bridalCovenantalPartner => .churchBrideOfChrist

theorem aspect_iso_left (a : BodyOfChristAspect) : aspectBToA (aspectAToB a) = a := by
  cases a <;> rfl

theorem aspect_iso_right (m : BodyMysticalAspect) : aspectAToB (aspectBToA m) = m := by
  cases m <;> rfl

/-! ## Section 2: Frozen Canonical Structures (`CanonicalChurchBodyAndTempleModel`, `CanonicalChurchBodyAndTempleBody`, `ChurchBodyAndTempleInBriefPredicates`) -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Canonical adjudicated model for `P1_25_ChurchBodyAndTemple` (`CCC 781..810`),
unifying all Track A and Track B carriers, `Kernel.Core`, `Kernel.Ontology`,
`Kernel.CreedExt`, `Kernel.Sacramental`, and `Kernel.Deontic` anchors while keeping
uncovered *In Brief* bridge targets (`IP-1500 .. IP-1507`) strictly unassumed.
-/
structure CanonicalChurchBodyAndTempleModel where
  -- Verified cluster node sequence
  clusterNodes : List ParagraphNode
  -- Unified Kernel carriers & ontological foundations
  trinity : TrinitarianOntology
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  eschatology : EschatologicalJudgment
  humanBodySoulTemplate : CompositeHumanNature
  filialIndwellingGrace : GraceGift
  filialSupernaturalLife : SupernaturalLife
  filialDignityFreedom : HumanFreedom
  graceCooperation : GraceFreeWillCooperation
  christBridegroomEntity : analogical.Entity
  churchBrideEntity : analogical.Entity
  faithfulMemberEntity : analogical.Entity
  -- Multi-element typed domain carriers (`|D| > 1`)
  CovenantCarrier : Type
  israelOldCovenant : CovenantCarrier
  christNewCovenant : CovenantCarrier
  covenantsDistinct : israelOldCovenant ≠ christNewCovenant
  covenantStageOf : CovenantCarrier → CovenantEconomyStage
  CollectiveCarrier : Type
  worldlyPoliticalGroup : CollectiveCarrier
  ecclesialMessianicPeople : CollectiveCarrier
  collectivesDistinct : worldlyPoliticalGroup ≠ ecclesialMessianicPeople
  collectiveKindOf : CollectiveCarrier → PeopleCollectiveKind
  MunusCarrier : Type
  priestlyCarrier : MunusCarrier
  propheticCarrier : MunusCarrier
  kinglyCarrier : MunusCarrier
  priestVsProphetDistinct : priestlyCarrier ≠ propheticCarrier
  prophetVsKingDistinct : propheticCarrier ≠ kinglyCarrier
  priestVsKingDistinct : priestlyCarrier ≠ kinglyCarrier
  munusKindOf : MunusCarrier → ChristParticipatedMunus
  BridalPartnerCarrier : Type
  bridegroomSubject : BridalPartnerCarrier
  brideSubject : BridalPartnerCarrier
  bridalPartnersDistinct : bridegroomSubject ≠ brideSubject
  bridalRoleOf : BridalPartnerCarrier → BridalPersonalRole
  CharismCarrier : Type
  extraordinaryCharism : CharismCarrier
  humbleCharism : CharismCarrier
  charismsDistinct : extraordinaryCharism ≠ humbleCharism
  charismOrderedToCommonGood : CharismCarrier → Bool
  CharismClaim : Type
  isGenuineSpiritGift : CharismClaim → Prop
  conformsToCharityMeasure : CharismClaim → Prop
  submittedToChurchShepherds : CharismClaim → Prop
  orderedToCommonGood : CharismClaim → Prop
  -- Taxonomy predicate maps
  markHolds : PeopleOfGodMark → Prop
  officeParticipated : MessianicOffice → Prop
  bodyAspectActive : BodyOfChristAspect → Prop
  spiritOperationActive : SpiritOperationKind → Prop
  discernmentRuleOutcome : CharismDiscernmentOutcome → Prop
  -- `R2_SACRAMENTAL` configs (`782, 784, 787, 790, 798, 801, 804, 805`)
  baptismCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  confirmationAnointingCfg : SacramentalConfig
  pastoralShepherdMinister : SacramentalMinister
  sacramentalChurchIntention : MinisterialIntention
  -- `R3_DEONTIC` acts (`782, 783, 786, 791, 800, 801`)
  charityNewLawAct : MoralAct
  royalServiceAct : MoralAct
  pureConscienceDevotionAct : MoralAct
  selfIndulgentNeglectAct : MoralAct
  fraternalSolidarityAct : MoralAct
  charitableSubmittedCharismAct : MoralAct
  nonCharitableCharismAct : MoralAct
  unsubmittedCharismAct : MoralAct
  extinguishingSpiritAct : MoralAct
  -- I. People of God (`781..786`)
  /-- @provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY -/
  universalAcceptableFearAndRightAction : Prop
  savedAsOrderedPeopleNotIsolatedIndividuals : Prop
  israelCovenantPreparesSpiritNewCovenant : Prop
  onePeopleFromJewAndGentileInSpiritNotFlesh : Prop
  /-- @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY -/
  godPropertyOfNoSingleNation : Prop
  chosenRaceRoyalPriesthoodHolyNation : Prop
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth : Prop
  christAnointedHeadFlowsSpiritIntoMessianicBody : Prop
  statusOfFilialDignityFreedomAndHeartTemple : Prop
  newLawOfSpiritCommandsChristlikeCharity : Prop
  missionAsSaltLightAndSureSeedForHumanity : Prop
  destinyBegunKingdomPerfectedAtEndOfTime : Prop
  /-- @provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY -/
  christAnointedPriestProphetAndKingByFather : Prop
  missionAndServiceResponsibilitiesFlow : Prop
  /-- @provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL -/
  baptismalFaithEntryConfersUniquePriestlyVocation : Prop
  consecratedSpiritualHouseDistinctFromMinisterial : Prop
  /-- @provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY -/
  propheticSensusFideiLayAndClergyAdhesion : Prop
  witnessesAndDeepensFaithInWorld : Prop
  /-- @provenance ccc_id=786 span=0..1138 register=R3_DEONTIC -/
  christExercisesKingshipByCrossResurrectionService : Prop
  christianReigningMeansServingPoorAndSuffering : Prop
  selfMasteryInObedienceAndPureConscienceHeartAltar : Prop
  -- II. Body of Christ (`787..796`)
  /-- @provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY -/
  associatesDisciplesWithMissionJoySuffering : Prop
  vineBranchesAndEucharisticAbiding : Prop
  realBodyAndBloodEucharisticCommunion : Prop
  /-- @provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY -/
  ascensionPromiseAndSpiritIntensifyCommunion : Prop
  mysticallyConstitutesNationsAsHisBody : Prop
  /-- @provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY -/
  bodyComparisonUnitesInChristNotMerelyAroundHim : Prop
  /-- @provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY -/
  sacramentsUniteReallyWithPassionAndGlory : Prop
  baptismUnitesDeathResurrectionEucharistBuildsCommunion : Prop
  /-- @provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY -/
  bodyUnityPreservesDiversityAndMinistries : Prop
  mysticalUnityStimulatesMutualCharity : Prop
  baptismalBodyTriumphsOverHumanDivisions : Prop
  /-- @provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY -/
  christPreeminentHeadOfCreationAndChurch : Prop
  christExtendsReignOverAllThingsThroughChurch : Prop
  /-- @provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY -/
  membersConformToChristSufferingAndGlory : Prop
  /-- @provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY -/
  christProvidesGrowthGiftsWithinBody : Prop
  /-- @provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY -/
  christusTotusHeadAndMembersOneMysticalPerson : Prop
  /-- @provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY -/
  unityImpliesPersonalDistinctionBridegroomAndBride : Prop
  everlastingCovenantExPersonaCapitisEtCorporis : Prop
  -- III. Temple of the Holy Spirit (`797..801`)
  /-- @provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY -/
  spiritIsSoulOfMysticalBodyAndLivingTemple : Prop
  whereChurchIsSpiritAndEveryGraceAre : Prop
  /-- @provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY -/
  spiritPrincipleOfVitalSavingAction : Prop
  buildsBodyViaWordBaptismSacramentsGraceVirtues : Prop
  specialGracesCharismsFitFaithfulForRenewal : Prop
  /-- @provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY -/
  charismsOrderedToChurchBuildingAndWorldNeeds : Prop
  /-- @provenance ccc_id=800 span=0..433 register=R3_DEONTIC -/
  charismsAcceptedWithGratitudeUnderCharityMeasure : Prop
  /-- @provenance ccc_id=801 span=0..350 register=R3_DEONTIC -/
  discernmentNecessaryNoneExemptFromShepherds : Prop
  shepherdsTestAllWithoutExtinguishingSpirit : Prop
  -- IV. Unassumed *In Brief* Bridge Targets (`IP-1500 .. IP-1507`)
  /-- @provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY -/
  titus2_14RedemptionFromAllIniquity : Prop
  /-- @provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY -/
  lg13AndAg1UniversalFamilyCall : Prop
  /-- @provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY -/
  eucharisticPreeminenceAboveAllSacraments : Prop
  /-- @provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY -/
  solidarityWithPersecutedMembers : Prop
  /-- @provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY -/
  prepositionalReciprocityForAndWithHer : Prop
  /-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
  purifiedByHisBlood : Prop
  /-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
  fruitfulMotherOfGodsChildren : Prop
  /-- @provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY -/
  cyprianLg4TrinitarianUnityGrounding : Prop

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Canonical Body specification strictly scoped to `CCC 781..801` (`inBriefBlock_26.bodyIds`),
enforcing Kernel coherence, all Track A & Track B invariants, exact structural binding,
and zero smuggling of uncovered *In Brief* bridge premises (`IP-1500 .. IP-1507`).
-/
structure CanonicalChurchBodyAndTempleBody
    (M : CanonicalChurchBodyAndTempleModel) : Prop where
  nodesExact : M.clusterNodes = adjChurchBodyAndTempleNodes
  /-- @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY -/
  kernelCoherence :
    M.christology.trinity = M.trinity ∧
    M.christology.isCanonical = true ∧
    M.ecclesial.isCanonical = true ∧
    M.eschatology.isCanonical = true ∧
    M.humanBodySoulTemplate.isCanonical = true ∧
    M.filialSupernaturalLife.grace = M.filialIndwellingGrace ∧
    M.graceCooperation.grace = M.filialIndwellingGrace ∧
    M.graceCooperation.freedom = M.filialDignityFreedom ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true ∧
    M.creatorProfile.isEternal = true ∧
    M.creatureProfile.isFinite = true ∧
    M.creatureProfile.isComposite = true ∧
    M.creatureProfile.isTemporal = true ∧
    M.sacramentalChurchIntention.isSufficient = true
  /--
  @provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
  @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
  @provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
  @provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
  @provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
  @provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
  -/
  peopleOfGodDoctrine :
    M.universalAcceptableFearAndRightAction ∧
    M.savedAsOrderedPeopleNotIsolatedIndividuals ∧
    M.israelCovenantPreparesSpiritNewCovenant ∧
    M.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
    M.covenantStageOf M.israelOldCovenant = .preparatoryIsraelFigure ∧
    M.covenantStageOf M.christNewCovenant = .ratifiedNewCovenantInBlood ∧
    (∀ mk : PeopleOfGodMark, M.markHolds mk) ∧
    M.godPropertyOfNoSingleNation ∧
    M.chosenRaceRoyalPriesthoodHolyNation ∧
    M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
    M.christAnointedHeadFlowsSpiritIntoMessianicBody ∧
    M.statusOfFilialDignityFreedomAndHeartTemple ∧
    M.newLawOfSpiritCommandsChristlikeCharity ∧
    M.missionAsSaltLightAndSureSeedForHumanity ∧
    M.destinyBegunKingdomPerfectedAtEndOfTime ∧
    M.collectiveKindOf M.worldlyPoliticalGroup = .mundaneHistoricalGroup ∧
    M.collectiveKindOf M.ecclesialMessianicPeople = .messianicPeopleOfGod ∧
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.baptismCfg.isLicit = true ∧
    M.baptismCfg.isFruitful = true ∧
    (evaluateSacrament M.baptismCfg).character.imprintsCharacter = true ∧
    (evaluateSacrament M.baptismCfg).character.indelible = true ∧
    (evaluateSacrament M.baptismCfg).character.nonRepeatable = true ∧
    M.filialIndwellingGrace.indwellingTrinity = true ∧
    M.filialDignityFreedom.isAuthenticExercise = true ∧
    M.filialDignityFreedom.freeConsent = true ∧
    M.filialSupernaturalLife.isActive = true ∧
    M.filialSupernaturalLife.adoptedFilialStatus = true ∧
    M.eschatology.newHeavensAndNewEarth = true ∧
    M.charityNewLawAct.isDeliberate = true ∧
    M.charityNewLawAct.isIntegralGood = true ∧
    M.charityNewLawAct.evaluateObjective = .morallyGood ∧
    M.christAnointedPriestProphetAndKingByFather ∧
    (∀ o : MessianicOffice, M.officeParticipated o) ∧
    M.munusKindOf M.priestlyCarrier = .priestlyMunus ∧
    M.munusKindOf M.propheticCarrier = .propheticMunus ∧
    M.munusKindOf M.kinglyCarrier = .kinglyMunus ∧
    M.missionAndServiceResponsibilitiesFlow ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.godOusia ∧
    M.baptismalFaithEntryConfersUniquePriestlyVocation ∧
    M.consecratedSpiritualHouseDistinctFromMinisterial ∧
    M.propheticSensusFideiLayAndClergyAdhesion ∧
    M.witnessesAndDeepensFaithInWorld ∧
    M.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
    M.christExercisesKingshipByCrossResurrectionService ∧
    M.christianReigningMeansServingPoorAndSuffering ∧
    M.selfMasteryInObedienceAndPureConscienceHeartAltar ∧
    M.royalServiceAct.isDeliberate = true ∧
    M.royalServiceAct.isIntegralGood = true ∧
    M.royalServiceAct.evaluateObjective = .morallyGood ∧
    M.royalServiceAct.conscience.followsJudgmentInGoodFaith = true ∧
    M.pureConscienceDevotionAct.isDeliberate = true ∧
    M.pureConscienceDevotionAct.isIntegralGood = true ∧
    M.pureConscienceDevotionAct.evaluateObjective = .morallyGood ∧
    M.pureConscienceDevotionAct.conscience.attunedToObjectiveOrder = true ∧
    M.selfIndulgentNeglectAct.isDeliberate = true ∧
    M.selfIndulgentNeglectAct.object.isIntrinsicallyDisordered = true
  /--
  @provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
  @provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
  @provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
  @provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
  @provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
  @provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
  @provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
  @provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
  @provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
  @provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
  -/
  bodyOfChristDoctrine :
    M.associatesDisciplesWithMissionJoySuffering ∧
    M.vineBranchesAndEucharisticAbiding ∧
    M.realBodyAndBloodEucharisticCommunion ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true ∧
    M.eucharistCfg.isLicit = true ∧
    M.eucharistCfg.isFruitful = true ∧
    M.ascensionPromiseAndSpiritIntensifyCommunion ∧
    M.mysticallyConstitutesNationsAsHisBody ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
    (∀ asp : BodyOfChristAspect, M.bodyAspectActive asp) ∧
    M.sacramentsUniteReallyWithPassionAndGlory ∧
    M.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
    M.bodyUnityPreservesDiversityAndMinistries ∧
    M.mysticalUnityStimulatesMutualCharity ∧
    M.baptismalBodyTriumphsOverHumanDivisions ∧
    M.fraternalSolidarityAct.isDeliberate = true ∧
    M.fraternalSolidarityAct.isIntegralGood = true ∧
    M.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    M.christPreeminentHeadOfCreationAndChurch ∧
    M.christExtendsReignOverAllThingsThroughChurch ∧
    M.christology.actsAttributedToSonPerson = true ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.membersConformToChristSufferingAndGlory ∧
    M.graceCooperation.isAuthenticMerit = true ∧
    M.christProvidesGrowthGiftsWithinBody ∧
    M.christusTotusHeadAndMembersOneMysticalPerson ∧
    M.unityImpliesPersonalDistinctionBridegroomAndBride ∧
    M.everlastingCovenantExPersonaCapitisEtCorporis ∧
    M.analogical.isCreator M.christBridegroomEntity ∧
    M.analogical.isCreature M.churchBrideEntity ∧
    M.analogical.isCreature M.faithfulMemberEntity ∧
    M.analogical.analogicallyGood M.christBridegroomEntity ∧
    M.churchBrideEntity ≠ M.faithfulMemberEntity ∧
    M.bridalRoleOf M.bridegroomSubject = .christBridegroomHead ∧
    M.bridalRoleOf M.brideSubject = .churchSpotlessBrideBody
  /--
  @provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
  @provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
  @provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
  @provenance ccc_id=800 span=0..433 register=R3_DEONTIC
  @provenance ccc_id=801 span=0..350 register=R3_DEONTIC
  -/
  templeOfSpiritDoctrine :
    M.spiritIsSoulOfMysticalBodyAndLivingTemple ∧
    M.whereChurchIsSpiritAndEveryGraceAre ∧
    M.spiritPrincipleOfVitalSavingAction ∧
    M.buildsBodyViaWordBaptismSacramentsGraceVirtues ∧
    M.specialGracesCharismsFitFaithfulForRenewal ∧
    (∀ op : SpiritOperationKind, M.spiritOperationActive op) ∧
    M.confirmationAnointingCfg.sacrament = .confirmation ∧
    M.confirmationAnointingCfg.isValid = true ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.charismsOrderedToChurchBuildingAndWorldNeeds ∧
    M.charismOrderedToCommonGood M.extraordinaryCharism = true ∧
    M.charismOrderedToCommonGood M.humbleCharism = true ∧
    M.charismsAcceptedWithGratitudeUnderCharityMeasure ∧
    (∀ c : M.CharismClaim, M.orderedToCommonGood c →
      M.isGenuineSpiritGift c ∧ M.conformsToCharityMeasure c ∧ M.submittedToChurchShepherds c) ∧
    M.discernmentNecessaryNoneExemptFromShepherds ∧
    M.shepherdsTestAllWithoutExtinguishingSpirit ∧
    M.discernmentRuleOutcome .authenticCharityOrderedEdification ∧
    ¬ M.discernmentRuleOutcome .extinguishingSpiritRejection ∧
    ¬ M.discernmentRuleOutcome .untestedAutonomousOrUncharitableUse ∧
    M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.pastoralShepherdMinister.role = .bishop ∧
    M.pastoralShepherdMinister.hasCanonicalJurisdictionOrNecessity = true ∧
    M.charitableSubmittedCharismAct.isDeliberate = true ∧
    M.charitableSubmittedCharismAct.isIntegralGood = true ∧
    M.charitableSubmittedCharismAct.evaluateObjective = .morallyGood ∧
    M.nonCharitableCharismAct.isDeliberate = true ∧
    M.nonCharitableCharismAct.object.isIntrinsicallyDisordered = true ∧
    M.unsubmittedCharismAct.isDeliberate = true ∧
    M.unsubmittedCharismAct.object.isIntrinsicallyDisordered = true ∧
    M.extinguishingSpiritAct.isDeliberate = true ∧
    M.extinguishingSpiritAct.object.isIntrinsicallyDisordered = true

/-! ### Locked *In Brief* Target Predicates (`B26: CCC 802..810`) -/

/-- @provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY -/
def InBrief802 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.savedAsOrderedPeopleNotIsolatedIndividuals ∧
  M.markHolds .godsOwnAcquiredPeople ∧
  M.everlastingCovenantExPersonaCapitisEtCorporis ∧
  M.christExercisesKingshipByCrossResurrectionService ∧
  M.titus2_14RedemptionFromAllIniquity

/-- @provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY -/
def InBrief803 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.markHolds .godsOwnAcquiredPeople ∧
  M.chosenRaceRoyalPriesthoodHolyNation ∧
  M.godPropertyOfNoSingleNation ∧
  M.officeParticipated .priestlyOffice ∧
  M.consecratedSpiritualHouseDistinctFromMinisterial

/-- @provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY -/
def InBrief804 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.baptismCfg.sacrament = .baptism ∧
  M.baptismCfg.isValid = true ∧
  M.markHolds .entryByFaithAndBaptismRebirth ∧
  M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
  M.baptismalFaithEntryConfersUniquePriestlyVocation ∧
  M.universalAcceptableFearAndRightAction ∧
  M.lg13AndAg1UniversalFamilyCall

/-- @provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY -/
def InBrief805 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.ascensionPromiseAndSpiritIntensifyCommunion ∧
  M.mysticallyConstitutesNationsAsHisBody ∧
  M.eucharistCfg.sacrament = .eucharist ∧
  M.eucharistCfg.isValid = true ∧
  M.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
  M.christExercisesKingshipByCrossResurrectionService ∧
  M.eucharisticPreeminenceAboveAllSacraments

/-- @provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY -/
def InBrief806 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.bodyAspectActive .unityAndDiversityOfMembers ∧
  M.bodyUnityPreservesDiversityAndMinistries ∧
  M.mysticalUnityStimulatesMutualCharity ∧
  M.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
  M.royalServiceAct.evaluateObjective = .morallyGood ∧
  M.christianReigningMeansServingPoorAndSuffering ∧
  M.solidarityWithPersecutedMembers

/-- @provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY -/
def InBrief807 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.bodyAspectActive .christHeadOfBody ∧
  M.christPreeminentHeadOfCreationAndChurch ∧
  M.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
  M.vineBranchesAndEucharisticAbiding ∧
  M.christProvidesGrowthGiftsWithinBody ∧
  M.christusTotusHeadAndMembersOneMysticalPerson ∧
  M.prepositionalReciprocityForAndWithHer

/-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
def InBrief808 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.bodyAspectActive .churchBrideOfChrist ∧
  M.everlastingCovenantExPersonaCapitisEtCorporis ∧
  M.christBridegroomEntity ≠ M.churchBrideEntity ∧
  M.purifiedByHisBlood ∧
  M.fruitfulMotherOfGodsChildren

/-- @provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY -/
def InBrief809 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
  M.spiritIsSoulOfMysticalBodyAndLivingTemple ∧
  M.whereChurchIsSpiritAndEveryGraceAre ∧
  M.spiritPrincipleOfVitalSavingAction ∧
  (∀ op : SpiritOperationKind, M.spiritOperationActive op) ∧
  M.specialGracesCharismsFitFaithfulForRenewal ∧
  M.charismsOrderedToChurchBuildingAndWorldNeeds ∧
  M.bodyUnityPreservesDiversityAndMinistries ∧
  M.bodyAspectActive .unityAndDiversityOfMembers

/-- @provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY -/
def InBrief810 (M : CanonicalChurchBodyAndTempleModel) : Prop :=
  M.trinity.father ≠ M.trinity.son ∧
  M.trinity.son ≠ M.trinity.holySpirit ∧
  M.ecclesial.marks.isOne = true ∧
  M.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
  M.cyprianLg4TrinitarianUnityGrounding

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_26` / `B26`: `CCC 802..810`).
-/
structure ChurchBodyAndTempleInBriefPredicates
    (M : CanonicalChurchBodyAndTempleModel) : Prop where
  ib802 : InBrief802 M
  ib803 : InBrief803 M
  ib804 : InBrief804 M
  ib805 : InBrief805 M
  ib806 : InBrief806 M
  ib807 : InBrief807 M
  ib808 : InBrief808 M
  ib809 : InBrief809 M
  ib810 : InBrief810 M

/-! ## Section 3: Anti-Collapse, Sacramental, Deontic, & Structural Theorems -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
Sacramental *ex opere operato* validity invariance across Baptism (`784`) and Eucharist
(`790`), indelible Baptismal character, Confirmation anointing (`798`), *subsistit in*
non-collapse, and `Kernel.Sacramental` separation (`valid_not_implies_licit` /
`valid_not_implies_fruitful`).
-/
theorem adjudicated_churchBody_sacramental_and_subsistit
    (M : CanonicalChurchBodyAndTempleModel)
    (hBody : CanonicalChurchBodyAndTempleBody M) (g : Bool) :
    (({ M.baptismCfg with minister := { M.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.eucharistCfg with minister := { M.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament M.baptismCfg).character.indelible = true ∧
     (evaluateSacrament M.baptismCfg).character.nonRepeatable = true ∧
     M.confirmationAnointingCfg.sacrament = .confirmation ∧
     M.confirmationAnointingCfg.isValid = true) ∧
    ((∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isLicit = false) ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isFruitful = false)) ∧
    (M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
     ¬ M.ecclesial.hasFullnessOfMeans M.ecclesial.separatedCommunity ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     ¬ (∀ c : M.ecclesial.Community,
         M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c)) := by
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  have ht := hBody.templeOfSpiritDoctrine
  have hvb := valid_independent_of_minister_holiness M.baptismCfg g
  have hve := valid_independent_of_minister_holiness M.eucharistCfg g
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  refine ⟨⟨?_, ?_, hch.2.1, hch.2.2, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩,
    ⟨valid_not_implies_licit, valid_not_implies_fruitful⟩,
    ⟨hsub.1, hsub.2.2.1, hsub.2.2.2, hrel.1⟩⟩
  · rw [hvb, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hve, hb.2.2.2.2.1]

/--
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
Trinitarian, Christological, hylomorphic, and bridal anti-collapse theorem (`783, 792, 795..797`):
- `AnalogicalPredicationSystem` separates `christBridegroomEntity` (`isCreator`) from both
  `churchBrideEntity` and `faithfulMemberEntity` (`isCreature`), with `churchBrideEntity ≠ faithfulMemberEntity`;
- `BridalPartnerCarrier` separates Bridegroom and Bride; `CovenantCarrier`, `CollectiveCarrier`,
  and `MunusCarrier` preserve domain distinctness;
- `TrinitarianOntology`, `HypostaticUnion`, and `CompositeHumanNature` block collapse.
-/
theorem adjudicated_churchBody_christus_totus_and_bridal_anti_collapse
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    (M.christBridegroomEntity ≠ M.churchBrideEntity ∧
     M.churchBrideEntity ≠ M.faithfulMemberEntity ∧
     ¬ (∀ x y : M.analogical.Entity, x = y) ∧
     ¬ (∀ x : M.analogical.Entity,
         M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x)) ∧
    (M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
     M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit ∧
     M.christology.divineNature ≠ M.christology.humanNature ∧
     ¬ (∀ n1 n2 : M.christology.Nature, n1 = n2)) ∧
    (M.covenantStageOf M.israelOldCovenant ≠ M.covenantStageOf M.christNewCovenant ∧
     M.collectiveKindOf M.worldlyPoliticalGroup ≠ M.collectiveKindOf M.ecclesialMessianicPeople ∧
     M.munusKindOf M.priestlyCarrier ≠ M.munusKindOf M.propheticCarrier ∧
     M.munusKindOf M.propheticCarrier ≠ M.munusKindOf M.kinglyCarrier ∧
     M.bridalRoleOf M.bridegroomSubject ≠ M.bridalRoleOf M.brideSubject ∧
     M.humanBodySoulTemplate.soulIsFormOfBody = true) := by
  have hk := hBody.kernelCoherence
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  have hAn := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsep := analogical_separates_creator_and_creature M.analogical hAn.1 hAn.2.1
  have hblk := analogical_blocks_univocal_leak M.analogical hAn.1 hAn.2.2.2.1
  have htr := ousia_identity_does_not_collapse_hypostases M.trinity
  have hher := hypostaticUnion_blocks_five_christological_heresies M.christology hk.2.1
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism
    M.humanBodySoulTemplate hk.2.2.2.2.1
  have hcov : M.covenantStageOf M.israelOldCovenant ≠ M.covenantStageOf M.christNewCovenant := by
    rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]; intro h; cases h
  have hcol : M.collectiveKindOf M.worldlyPoliticalGroup ≠
      M.collectiveKindOf M.ecclesialMessianicPeople := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    intro h; cases h
  have hmun1 : M.munusKindOf M.priestlyCarrier ≠ M.munusKindOf M.propheticCarrier := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    intro h; cases h
  have hmun2 : M.munusKindOf M.propheticCarrier ≠ M.munusKindOf M.kinglyCarrier := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    intro h; cases h
  have hbr : M.bridalRoleOf M.bridegroomSubject ≠ M.bridalRoleOf M.brideSubject := by
    rw [hAn.2.2.2.2.2.1, hAn.2.2.2.2.2.2]; intro h; cases h
  refine ⟨⟨hsep, hAn.2.2.2.2.1, ?_, hblk⟩,
    ⟨htr.1, htr.2.2.1, htr.2.2.2.1, M.christology.twoDistinctNatures, hher.2.1⟩,
    ⟨hcov, hcol, hmun1, hmun2, hbr, hhum.2.1⟩⟩
  intro hcoll
  exact hsep (hcoll M.christBridegroomEntity M.churchBrideEntity)

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Unified `R3_DEONTIC` and charism discernment theorem (`782, 786, 791, 793, 800, 801`):
charity new law, royal service to the poor, pure-conscience heart offering, Body solidarity,
and charitable submitted charisms evaluate `.morallyGood`; self-indulgent neglect,
non-charitable charisms, unsubmitted autonomous charisms, and pastorally extinguishing the
Spirit evaluate `.morallyEvil`; non-culpable invincible ignorance separates objective
disorder from subjective culpability; and universal charism submission and `GraceFreeWillCooperation` hold.
-/
theorem adjudicated_churchBody_deontic_and_charisms
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hign : M.nonCharitableCharismAct.conscience.invincibleIgnorance = true)
    (hnonneg : M.nonCharitableCharismAct.conscience.culpableNegligence = false) :
    (M.charityNewLawAct.evaluateObjective = .morallyGood ∧
     M.royalServiceAct.evaluateObjective = .morallyGood ∧
     M.pureConscienceDevotionAct.evaluateObjective = .morallyGood ∧
     M.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
     M.charitableSubmittedCharismAct.evaluateObjective = .morallyGood) ∧
    (M.selfIndulgentNeglectAct.evaluateObjective = .morallyEvil ∧
     M.nonCharitableCharismAct.evaluateObjective = .morallyEvil ∧
     M.nonCharitableCharismAct.evaluateSubjectiveCulpability = .nonImputable ∧
     M.unsubmittedCharismAct.evaluateObjective = .morallyEvil ∧
     M.extinguishingSpiritAct.evaluateObjective = .morallyEvil) ∧
    (∀ c : M.CharismClaim, M.orderedToCommonGood c →
      M.isGenuineSpiritGift c ∧ M.conformsToCharityMeasure c ∧ M.submittedToChurchShepherds c) ∧
    (M.graceCooperation.grace.gratuitouslyGiven = true ∧
     M.graceCooperation.freedom.freeConsent = true ∧
     (∀ pa : PastoralAnchor, pa.node ∈ M.clusterNodes → False)) := by
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  have ht := hBody.templeOfSpiritDoctrine
  have hCharityGood := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRoyalGood := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPureGood := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNeglectTail := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNegEv := intrinsic_evil_object_never_good M.selfIndulgentNeglectAct
    hNeglectTail.1 hNeglectTail.2
  have hSolGood := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoop := authentic_merit_requires_grace_and_freedom M.graceCooperation
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases ht with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hClaimUniv, _, _, _, _, _, _, _, _, _,
     _, _, hCharGood, hNonDelib, hNonObj, hUnsDelib, hUnsObj, hExtDelib, hExtObj⟩
  have hIgn := invincible_ignorance_separates_objective_from_subjective
    M.nonCharitableCharismAct hNonDelib hNonObj hign hnonneg
  have hUnsub := intrinsic_evil_object_never_good M.unsubmittedCharismAct hUnsDelib hUnsObj
  have hExt := intrinsic_evil_object_never_good M.extinguishingSpiritAct hExtDelib hExtObj
  have hNoPa : ∀ pa : PastoralAnchor, pa.node ∈ M.clusterNodes → False := by
    rw [hBody.nodesExact]
    exact no_pastoral_anchors_in_adjChurchBodyAndTemple
  exact ⟨⟨hCharityGood, hRoyalGood, hPureGood, hSolGood, hCharGood⟩,
    ⟨hNegEv, hIgn.1, hIgn.2, hUnsub, hExt⟩,
    hClaimUniv,
    ⟨hCoop.1, hCoop.2, hNoPa⟩⟩

/-! ## Section 4: Direct Entailments (`803, 809`), Direct Cores, & Audited Bridge Entailments -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 802`: covenanted ordered people (`781`), God's own
acquired people (`782`), paschal self-giving kingship (`786`), and everlasting bridal
covenant (`796`).
-/
theorem body_directly_entails_inBrief802_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.savedAsOrderedPeopleNotIsolatedIndividuals ∧
    M.markHolds .godsOwnAcquiredPeople ∧
    M.everlastingCovenantExPersonaCapitisEtCorporis ∧
    M.christExercisesKingshipByCrossResurrectionService := by
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  exact ⟨hp.2.1, hp.2.2.2.2.2.2.1 .godsOwnAcquiredPeople,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
Entailment of `InBrief802` isolating `IP-1500` (`IP1500_Titus2_14RedemptionPurificationBridge`).
-/
theorem body_entails_inBrief802
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1500 : IP1500_Titus2_14RedemptionPurificationBridge
      M.israelCovenantPreparesSpiritNewCovenant
      (M.markHolds .godsOwnAcquiredPeople)
      M.christExercisesKingshipByCrossResurrectionService
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.titus2_14RedemptionFromAllIniquity) :
    InBrief802 M :=
  have hc := body_directly_entails_inBrief802_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1500.covenantRansomAndBridalGiftToTitus2_14
     hBody.peopleOfGodDoctrine.2.2.1 hc.2.1 hc.2.2.2 hc.2.2.1⟩

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
Pure zero-bridge direct entailment of `InBrief803` (`100%` aligned across Track A and Track B)
from `CCC 782..784`.
-/
theorem body_directly_entails_inBrief803
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    InBrief803 M :=
  have hp := hBody.peopleOfGodDoctrine
  ⟨hp.2.2.2.2.2.2.1 .godsOwnAcquiredPeople,
   hp.2.2.2.2.2.2.2.2.1,
   hp.2.2.2.2.2.2.2.1,
   hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .priestlyOffice,
   hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 804`: faith-and-Baptism rebirth, priestly consecration,
and universal divine acceptability (`781..782, 784`).
-/
theorem body_directly_entails_inBrief804_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.markHolds .entryByFaithAndBaptismRebirth ∧
    M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
    M.baptismalFaithEntryConfersUniquePriestlyVocation ∧
    M.universalAcceptableFearAndRightAction := by
  have hp := hBody.peopleOfGodDoctrine
  exact ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1 .entryByFaithAndBaptismRebirth,
    hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.1⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
Entailment of `InBrief804` isolating `IP-1501` (`IP1501_LG13AG1UniversalFamilyCallBridge`).
-/
theorem body_entails_inBrief804
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1501 : IP1501_LG13AG1UniversalFamilyCallBridge M.baptismCfg
      (M.universalAcceptableFearAndRightAction ∧ M.missionAsSaltLightAndSureSeedForHumanity)
      M.lg13AndAg1UniversalFamilyCall) :
    InBrief804 M :=
  have hc := body_directly_entails_inBrief804_core M hBody
  have hp := hBody.peopleOfGodDoctrine
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1501.baptismalUniversalSeedToOneFamilyCall hc.1 hc.2.1
     ⟨hc.2.2.2.2.2, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 805`: Spirit-constituted Mystical Body, Baptismal/Eucharistic
union with Christ's Passion and glory, and risen Christ's kingship (`786, 788, 790`).
-/
theorem body_directly_entails_inBrief805_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.ascensionPromiseAndSpiritIntensifyCommunion ∧
    M.mysticallyConstitutesNationsAsHisBody ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true ∧
    M.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
    M.christExercisesKingshipByCrossResurrectionService := by
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  exact ⟨hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.1,
    hb.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
Entailment of `InBrief805` isolating `IP-1502` (`IP1502_EucharisticPreeminenceAboveAllBridge`).
-/
theorem body_entails_inBrief805
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1502 : IP1502_EucharisticPreeminenceAboveAllBridge M.eucharistCfg
      M.mysticallyConstitutesNationsAsHisBody
      M.baptismUnitesDeathResurrectionEucharistBuildsCommunion
      M.eucharisticPreeminenceAboveAllSacraments) :
    InBrief805 M :=
  have hc := body_directly_entails_inBrief805_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1502.sacramentalBodyToEucharistPreeminence hc.2.2.1 hc.2.2.2.1 hc.2.1 hc.2.2.2.2.1⟩

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 806`: Body diversity in unity, mutual sympathy, and royal
deontic service to the poor and suffering (`786, 789, 791`).
-/
theorem body_directly_entails_inBrief806_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.bodyAspectActive .unityAndDiversityOfMembers ∧
    M.bodyUnityPreservesDiversityAndMinistries ∧
    M.mysticalUnityStimulatesMutualCharity ∧
    M.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    M.royalServiceAct.evaluateObjective = .morallyGood ∧
    M.christianReigningMeansServingPoorAndSuffering := by
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  exact ⟨hb.2.2.2.2.2.2.2.2.2.2.2.1 .unityAndDiversityOfMembers,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
Entailment of `InBrief806` isolating `IP-1503` (`IP1503_SolidarityWithPersecutedMembersBridge`).
-/
theorem body_entails_inBrief806
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1503 : IP1503_SolidarityWithPersecutedMembersBridge
      M.royalServiceAct
      M.fraternalSolidarityAct
      (M.mysticalUnityStimulatesMutualCharity ∧ M.christianReigningMeansServingPoorAndSuffering)
      M.solidarityWithPersecutedMembers) :
    InBrief806 M :=
  have hc := body_directly_entails_inBrief806_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1503.sufferingPoorSolidarityToPersecuted hc.2.2.2.2.1 hc.2.2.2.1
     ⟨hc.2.2.1, hc.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 807`: Christological Headship, vine abiding, Body growth,
and *Christus totus* unity (`787, 789, 792, 794, 795`).
-/
theorem body_directly_entails_inBrief807_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.bodyAspectActive .christHeadOfBody ∧
    M.christPreeminentHeadOfCreationAndChurch ∧
    M.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
    M.vineBranchesAndEucharisticAbiding ∧
    M.christProvidesGrowthGiftsWithinBody ∧
    M.christusTotusHeadAndMembersOneMysticalPerson := by
  have hb := hBody.bodyOfChristDoctrine
  exact ⟨hb.2.2.2.2.2.2.2.2.2.2.2.1 .christHeadOfBody,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
Entailment of `InBrief807` isolating `IP-1504` (`IP1504_PrepositionalReciprocityBridge`).
-/
theorem body_entails_inBrief807
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1504 : IP1504_PrepositionalReciprocityBridge
      (M.vineBranchesAndEucharisticAbiding ∧ M.bodyComparisonUnitesInChristNotMerelyAroundHim)
      (M.christPreeminentHeadOfCreationAndChurch ∧ M.christusTotusHeadAndMembersOneMysticalPerson)
      M.prepositionalReciprocityForAndWithHer) :
    InBrief807 M :=
  have hc := body_directly_entails_inBrief807_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1504.headshipAndAbidingToFivefoldReciprocity
     ⟨hc.2.2.2.1, hc.2.2.1⟩ ⟨hc.2.1, hc.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 808`: nuptial Bride identity, everlasting self-giving
covenant, and non-identical Bridegroom vs. Bride (`796`).
-/
theorem body_directly_entails_inBrief808_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.bodyAspectActive .churchBrideOfChrist ∧
    M.everlastingCovenantExPersonaCapitisEtCorporis ∧
    M.christBridegroomEntity ≠ M.churchBrideEntity := by
  have hb := hBody.bodyOfChristDoctrine
  have hant := adjudicated_churchBody_christus_totus_and_bridal_anti_collapse M hBody
  exact ⟨hb.2.2.2.2.2.2.2.2.2.2.2.1 .churchBrideOfChrist,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hant.1.1⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
Entailment of `InBrief808` isolating `IP-1505` (`IP1505_PurifiedByBloodSoteriologicalBridge`)
and `IP-1506` (`IP1506_EcclesiaMaterFruitfulnessBridge`) atomically.
-/
theorem body_entails_inBrief808
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1505 : IP1505_PurifiedByBloodSoteriologicalBridge
      M.israelCovenantPreparesSpiritNewCovenant
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.purifiedByHisBlood)
    (hip1506 : IP1506_EcclesiaMaterFruitfulnessBridge
      M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.fruitfulMotherOfGodsChildren) :
    InBrief808 M :=
  have hc := body_directly_entails_inBrief808_core M hBody
  have hp := hBody.peopleOfGodDoctrine
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1505.covenantBloodAndBridalGiftToPurification hp.2.2.1 hc.2.1,
   hip1506.bridalRebirthToEcclesiaMater hp.2.2.2.2.2.2.2.2.2.1 hc.2.1⟩

/--
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
Pure zero-bridge direct entailment of `InBrief809` (`100%` aligned across Track A and Track B)
from `CCC 789, 791, 797..799`.
-/
theorem body_directly_entails_inBrief809
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    InBrief809 M :=
  have hb := hBody.bodyOfChristDoctrine
  have ht := hBody.templeOfSpiritDoctrine
  ⟨hb.2.2.2.2.2.2.2.2.2.1,
   ht.1,
   ht.2.1,
   ht.2.2.1,
   ht.2.2.2.2.2.1,
   ht.2.2.2.2.1,
   ht.2.2.2.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.2.2.2.2.1 .unityAndDiversityOfMembers⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 810`: Trinitarian Hypostasis distinctness, ecclesial
unity note, and Jew-Gentile Spirit unity (`781, 791..792`).
-/
theorem body_directly_entails_inBrief810_core
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.ecclesial.marks.isOne = true ∧
    M.onePeopleFromJewAndGentileInSpiritNotFlesh := by
  have hp := hBody.peopleOfGodDoctrine
  have htr := M.trinity.threeDistinctHypostases
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hBody.kernelCoherence.2.2.1
  exact ⟨htr.1, htr.2.1, hmk.1, hp.2.2.2.1⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Entailment of `InBrief810` isolating `IP-1507` (`IP1507_CyprianLG4TrinitarianUnityBridge`).
-/
theorem body_entails_inBrief810
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1507 : IP1507_CyprianLG4TrinitarianUnityBridge M.trinity M.ecclesial
      (M.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
       M.christAnointedHeadFlowsSpiritIntoMessianicBody)
      M.cyprianLg4TrinitarianUnityGrounding) :
    InBrief810 M :=
  have hc := body_directly_entails_inBrief810_core M hBody
  have hp := hBody.peopleOfGodDoctrine
  have hb := hBody.bodyOfChristDoctrine
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1507.trinitarianLifeToCyprianUnity hc.1 hc.2.1 hc.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
     ⟨hc.2.2.2, hp.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `ChurchBodyAndTempleInBriefPredicates M`
(`B26: CCC 802..810`) from `CanonicalChurchBodyAndTempleBody M` plus `IP-1500 .. IP-1507`.
-/
theorem body_entails_churchBodyAndTemple_inBrief
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M)
    (hip1500 : IP1500_Titus2_14RedemptionPurificationBridge
      M.israelCovenantPreparesSpiritNewCovenant
      (M.markHolds .godsOwnAcquiredPeople)
      M.christExercisesKingshipByCrossResurrectionService
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.titus2_14RedemptionFromAllIniquity)
    (hip1501 : IP1501_LG13AG1UniversalFamilyCallBridge M.baptismCfg
      (M.universalAcceptableFearAndRightAction ∧ M.missionAsSaltLightAndSureSeedForHumanity)
      M.lg13AndAg1UniversalFamilyCall)
    (hip1502 : IP1502_EucharisticPreeminenceAboveAllBridge M.eucharistCfg
      M.mysticallyConstitutesNationsAsHisBody
      M.baptismUnitesDeathResurrectionEucharistBuildsCommunion
      M.eucharisticPreeminenceAboveAllSacraments)
    (hip1503 : IP1503_SolidarityWithPersecutedMembersBridge
      M.royalServiceAct
      M.fraternalSolidarityAct
      (M.mysticalUnityStimulatesMutualCharity ∧ M.christianReigningMeansServingPoorAndSuffering)
      M.solidarityWithPersecutedMembers)
    (hip1504 : IP1504_PrepositionalReciprocityBridge
      (M.vineBranchesAndEucharisticAbiding ∧ M.bodyComparisonUnitesInChristNotMerelyAroundHim)
      (M.christPreeminentHeadOfCreationAndChurch ∧ M.christusTotusHeadAndMembersOneMysticalPerson)
      M.prepositionalReciprocityForAndWithHer)
    (hip1505 : IP1505_PurifiedByBloodSoteriologicalBridge
      M.israelCovenantPreparesSpiritNewCovenant
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.purifiedByHisBlood)
    (hip1506 : IP1506_EcclesiaMaterFruitfulnessBridge
      M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
      M.everlastingCovenantExPersonaCapitisEtCorporis
      M.fruitfulMotherOfGodsChildren)
    (hip1507 : IP1507_CyprianLG4TrinitarianUnityBridge M.trinity M.ecclesial
      (M.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
       M.christAnointedHeadFlowsSpiritIntoMessianicBody)
      M.cyprianLg4TrinitarianUnityGrounding) :
    ChurchBodyAndTempleInBriefPredicates M :=
  { ib802 := body_entails_inBrief802 M hBody hip1500
    ib803 := body_directly_entails_inBrief803 M hBody
    ib804 := body_entails_inBrief804 M hBody hip1501
    ib805 := body_entails_inBrief805 M hBody hip1502
    ib806 := body_entails_inBrief806 M hBody hip1503
    ib807 := body_entails_inBrief807 M hBody hip1504
    ib808 := body_entails_inBrief808 M hBody hip1505 hip1506
    ib809 := body_directly_entails_inBrief809 M hBody
    ib810 := body_entails_inBrief810 M hBody hip1507 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Project `(M, hBody)` into `FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.ChurchBodyAndTempleBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    ChurchBodyAndTempleBodyDoctrine where
  peopleOfGod :=
    { baptismCfg := M.baptismCfg
      filialDignityFreedom := M.filialDignityFreedom
      filialSupernaturalLife := M.filialSupernaturalLife
      eschatology := M.eschatology
      royalServiceAct := M.royalServiceAct
      selfIndulgentNeglectAct := M.selfIndulgentNeglectAct
      markHolds := M.markHolds
      officeParticipated := M.officeParticipated
      universalAcceptableFearAndRightAction := true
      savedAsOrderedPeopleNotIsolatedIndividuals := true
      israelCovenantPreparesSpiritNewCovenant := true
      allSevenMarksHold := hBody.peopleOfGodDoctrine.2.2.2.2.2.2.1
      godPropertyOfNoSingleNation := true
      entryViaFaithAndValidBaptism :=
        ⟨hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      filialFreedomAndNewLawOfSpirit :=
        ⟨hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.kernelCoherence.2.2.2.1⟩
      allThreeOfficesParticipated :=
        hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      missionAndServiceResponsibilitiesFlow := true
      commonRoyalPriesthoodByBaptismalCharacter :=
        ⟨hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      consecratedSpiritualHouseDistinctFromMinisterial := true
      propheticSensusFideiLayAndClergyAdhesion := true
      witnessesAndDeepensFaithInWorld := true
      christKingshipExercisedByCrossResurrectionService := true
      toReignIsToServePoorAndGovernBody :=
        ⟨hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.peopleOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  bodyOfChrist :=
    { christology := M.christology
      ecclesial := M.ecclesial
      analogical := M.analogical
      eucharistCfg := M.eucharistCfg
      fraternalSolidarityAct := M.fraternalSolidarityAct
      christBridegroomEntity := M.christBridegroomEntity
      churchBrideEntity := M.churchBrideEntity
      faithfulMemberEntity := M.faithfulMemberEntity
      aspectActive := M.bodyAspectActive
      vineBranchesAndEucharisticAbiding := true
      associatesDisciplesWithMissionJoySuffering := true
      ascensionPromiseAndSpiritIntensifyCommunion := true
      mysticallyConstitutesNationsAsHisBody := true
      allThreeBodyAspectsActive := hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.1
      sacramentsUniteReallyWithPassionAndGlory :=
        ⟨hBody.bodyOfChristDoctrine.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.1⟩
      unityPreservesDiversityAndTriumphsOverDivisions :=
        ⟨hBody.kernelCoherence.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      christPreeminentHeadOfCreationAndChurch :=
        ⟨hBody.kernelCoherence.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      membersConformToChristSufferingAndGlory := true
      christProvidesGrowthGiftsWithinBody := true
      christusTotusHeadAndMembersOneMysticalPerson := true
      unityImpliesPersonalDistinctionBridegroomAndBride :=
        ⟨hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      everlastingCovenantExPersonaCapitisEtCorporis := true }
  templeOfSpirit :=
    { ecclesial := M.ecclesial
      charitableSubmittedCharismAct := M.charitableSubmittedCharismAct
      nonCharitableCharismAct := M.nonCharitableCharismAct
      unsubmittedCharismAct := M.unsubmittedCharismAct
      CharismClaim := M.CharismClaim
      isGenuineSpiritGift := M.isGenuineSpiritGift
      conformsToCharityMeasure := M.conformsToCharityMeasure
      submittedToChurchShepherds := M.submittedToChurchShepherds
      orderedToCommonGood := M.orderedToCommonGood
      spiritOperationActive := M.spiritOperationActive
      spiritIsSoulOfMysticalBodyAndLivingTemple :=
        hBody.bodyOfChristDoctrine.2.2.2.2.2.2.2.2.2.1
      whereChurchIsSpiritAndEveryGraceAre := true
      allSixSpiritOperationsActive := hBody.templeOfSpiritDoctrine.2.2.2.2.2.1
      charismsOrderedToChurchBuildingAndWorldNeeds := true
      charismsAcceptedWithGratitudeUnderCharityMeasure :=
        ⟨hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      unauthenticOrUncharitableFailsTrueMeasure := fun c hc =>
        ⟨(hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).1,
         (hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).2.1⟩
      discernmentNecessaryNoneExemptFromShepherds :=
        ⟨fun c hc => (hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).2.2,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      unsubmittedCharismViolatesEcclesialOrder :=
        ⟨hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeOfSpiritDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      shepherdsTestAllWithoutExtinguishingSpirit := true }
  titus2_14RedemptionFromAllIniquity := M.titus2_14RedemptionFromAllIniquity
  lg13AndAg1UniversalFamilyCall := M.lg13AndAg1UniversalFamilyCall
  eucharisticPreeminenceAboveAllSacraments := M.eucharisticPreeminenceAboveAllSacraments
  solidarityWithPersecutedMembers := M.solidarityWithPersecutedMembers
  prepositionalReciprocityForAndWithHer := M.prepositionalReciprocityForAndWithHer
  purifiedByBloodAndFruitfulMotherhood :=
    M.purifiedByHisBlood ∧ M.fruitfulMotherOfGodsChildren
  cyprianLg4TrinitarianUnityGrounding := M.cyprianLg4TrinitarianUnityGrounding
  peopleFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  templeFlagsHold := ⟨rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.ChurchBodyAndTemple.ChurchBodyAndTempleBodyDoctrine` into
`CanonicalChurchBodyAndTempleModel`. -/
def blindAToCanonical
    (B : ChurchBodyAndTempleBodyDoctrine)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (humanBodySoulTemplate : CompositeHumanNature)
    (graceCooperation : GraceFreeWillCooperation)
    (confirmationAnointingCfg : SacramentalConfig)
    (pastoralShepherdMinister : SacramentalMinister)
    (sacramentalChurchIntention : MinisterialIntention)
    (pureConscienceDevotionAct : MoralAct)
    (extinguishingSpiritAct : MoralAct) :
    CanonicalChurchBodyAndTempleModel where
  clusterNodes := adjChurchBodyAndTempleNodes
  trinity := B.bodyOfChrist.christology.trinity
  christology := B.bodyOfChrist.christology
  ecclesial := B.bodyOfChrist.ecclesial
  analogical := B.bodyOfChrist.analogical
  creatorProfile := creatorProfile
  creatureProfile := creatureProfile
  eschatology := B.peopleOfGod.eschatology
  humanBodySoulTemplate := humanBodySoulTemplate
  filialIndwellingGrace := B.peopleOfGod.filialSupernaturalLife.grace
  filialSupernaturalLife := B.peopleOfGod.filialSupernaturalLife
  filialDignityFreedom := B.peopleOfGod.filialDignityFreedom
  graceCooperation := graceCooperation
  christBridegroomEntity := B.bodyOfChrist.christBridegroomEntity
  churchBrideEntity := B.bodyOfChrist.churchBrideEntity
  faithfulMemberEntity := B.bodyOfChrist.faithfulMemberEntity
  CovenantCarrier := CovenantEconomyStage
  israelOldCovenant := .preparatoryIsraelFigure
  christNewCovenant := .ratifiedNewCovenantInBlood
  covenantsDistinct := by intro h; cases h
  covenantStageOf := id
  CollectiveCarrier := PeopleCollectiveKind
  worldlyPoliticalGroup := .mundaneHistoricalGroup
  ecclesialMessianicPeople := .messianicPeopleOfGod
  collectivesDistinct := by intro h; cases h
  collectiveKindOf := id
  MunusCarrier := ChristParticipatedMunus
  priestlyCarrier := .priestlyMunus
  propheticCarrier := .propheticMunus
  kinglyCarrier := .kinglyMunus
  priestVsProphetDistinct := by intro h; cases h
  prophetVsKingDistinct := by intro h; cases h
  priestVsKingDistinct := by intro h; cases h
  munusKindOf := id
  BridalPartnerCarrier := BridalPersonalRole
  bridegroomSubject := .christBridegroomHead
  brideSubject := .churchSpotlessBrideBody
  bridalPartnersDistinct := by intro h; cases h
  bridalRoleOf := id
  CharismCarrier := Bool
  extraordinaryCharism := true
  humbleCharism := false
  charismsDistinct := by intro h; cases h
  charismOrderedToCommonGood := fun _ => true
  CharismClaim := B.templeOfSpirit.CharismClaim
  isGenuineSpiritGift := B.templeOfSpirit.isGenuineSpiritGift
  conformsToCharityMeasure := B.templeOfSpirit.conformsToCharityMeasure
  submittedToChurchShepherds := B.templeOfSpirit.submittedToChurchShepherds
  orderedToCommonGood := B.templeOfSpirit.orderedToCommonGood
  markHolds := B.peopleOfGod.markHolds
  officeParticipated := B.peopleOfGod.officeParticipated
  bodyAspectActive := B.bodyOfChrist.aspectActive
  spiritOperationActive := B.templeOfSpirit.spiritOperationActive
  discernmentRuleOutcome := fun o => o = .authenticCharityOrderedEdification
  baptismCfg := B.peopleOfGod.baptismCfg
  eucharistCfg := B.bodyOfChrist.eucharistCfg
  confirmationAnointingCfg := confirmationAnointingCfg
  pastoralShepherdMinister := pastoralShepherdMinister
  sacramentalChurchIntention := sacramentalChurchIntention
  charityNewLawAct := B.peopleOfGod.royalServiceAct
  royalServiceAct := B.peopleOfGod.royalServiceAct
  pureConscienceDevotionAct := pureConscienceDevotionAct
  selfIndulgentNeglectAct := B.peopleOfGod.selfIndulgentNeglectAct
  fraternalSolidarityAct := B.bodyOfChrist.fraternalSolidarityAct
  charitableSubmittedCharismAct := B.templeOfSpirit.charitableSubmittedCharismAct
  nonCharitableCharismAct := B.templeOfSpirit.nonCharitableCharismAct
  unsubmittedCharismAct := B.templeOfSpirit.unsubmittedCharismAct
  extinguishingSpiritAct := extinguishingSpiritAct
  universalAcceptableFearAndRightAction :=
    B.peopleOfGod.universalAcceptableFearAndRightAction = true
  savedAsOrderedPeopleNotIsolatedIndividuals :=
    B.peopleOfGod.savedAsOrderedPeopleNotIsolatedIndividuals = true
  israelCovenantPreparesSpiritNewCovenant :=
    B.peopleOfGod.israelCovenantPreparesSpiritNewCovenant = true
  onePeopleFromJewAndGentileInSpiritNotFlesh :=
    B.peopleOfGod.israelCovenantPreparesSpiritNewCovenant = true
  godPropertyOfNoSingleNation := B.peopleOfGod.godPropertyOfNoSingleNation = true
  chosenRaceRoyalPriesthoodHolyNation := B.peopleOfGod.markHolds .godsOwnAcquiredPeople
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth :=
    B.peopleOfGod.markHolds .entryByFaithAndBaptismRebirth
  christAnointedHeadFlowsSpiritIntoMessianicBody :=
    B.peopleOfGod.markHolds .messianicHeadAndSpiritAnointing
  statusOfFilialDignityFreedomAndHeartTemple :=
    B.peopleOfGod.markHolds .dignityAndFreedomOfAdoptedSons
  newLawOfSpiritCommandsChristlikeCharity :=
    B.peopleOfGod.markHolds .newCommandmentLawOfSpiritLove
  missionAsSaltLightAndSureSeedForHumanity :=
    B.peopleOfGod.markHolds .saltLightMissionForUniversalUnity
  destinyBegunKingdomPerfectedAtEndOfTime :=
    B.peopleOfGod.markHolds .kingdomOfGodDestinyToPerfection
  christAnointedPriestProphetAndKingByFather :=
    ∀ o : MessianicOffice, B.peopleOfGod.officeParticipated o
  missionAndServiceResponsibilitiesFlow :=
    B.peopleOfGod.missionAndServiceResponsibilitiesFlow = true
  baptismalFaithEntryConfersUniquePriestlyVocation :=
    B.peopleOfGod.officeParticipated .priestlyOffice
  consecratedSpiritualHouseDistinctFromMinisterial :=
    B.peopleOfGod.consecratedSpiritualHouseDistinctFromMinisterial = true
  propheticSensusFideiLayAndClergyAdhesion :=
    B.peopleOfGod.propheticSensusFideiLayAndClergyAdhesion = true
  witnessesAndDeepensFaithInWorld := B.peopleOfGod.witnessesAndDeepensFaithInWorld = true
  christExercisesKingshipByCrossResurrectionService :=
    B.peopleOfGod.christKingshipExercisedByCrossResurrectionService = true
  christianReigningMeansServingPoorAndSuffering :=
    B.peopleOfGod.royalServiceAct.evaluateObjective = .morallyGood
  selfMasteryInObedienceAndPureConscienceHeartAltar :=
    pureConscienceDevotionAct.evaluateObjective = .morallyGood
  associatesDisciplesWithMissionJoySuffering :=
    B.bodyOfChrist.associatesDisciplesWithMissionJoySuffering = true
  vineBranchesAndEucharisticAbiding :=
    B.bodyOfChrist.vineBranchesAndEucharisticAbiding = true
  realBodyAndBloodEucharisticCommunion :=
    B.bodyOfChrist.eucharistCfg.sacrament = .eucharist ∧ B.bodyOfChrist.eucharistCfg.isValid = true
  ascensionPromiseAndSpiritIntensifyCommunion :=
    B.bodyOfChrist.ascensionPromiseAndSpiritIntensifyCommunion = true
  mysticallyConstitutesNationsAsHisBody :=
    B.bodyOfChrist.mysticallyConstitutesNationsAsHisBody = true
  bodyComparisonUnitesInChristNotMerelyAroundHim :=
    B.bodyOfChrist.aspectActive .unityAndDiversityOfMembers
  sacramentsUniteReallyWithPassionAndGlory :=
    B.bodyOfChrist.eucharistCfg.isValid = true
  baptismUnitesDeathResurrectionEucharistBuildsCommunion :=
    B.peopleOfGod.baptismCfg.isValid = true ∧ B.bodyOfChrist.eucharistCfg.isValid = true
  bodyUnityPreservesDiversityAndMinistries :=
    B.bodyOfChrist.aspectActive .unityAndDiversityOfMembers
  mysticalUnityStimulatesMutualCharity :=
    B.bodyOfChrist.fraternalSolidarityAct.evaluateObjective = .morallyGood
  baptismalBodyTriumphsOverHumanDivisions :=
    B.bodyOfChrist.fraternalSolidarityAct.evaluateObjective = .morallyGood
  christPreeminentHeadOfCreationAndChurch :=
    B.bodyOfChrist.christology.isCanonical = true
  christExtendsReignOverAllThingsThroughChurch :=
    B.bodyOfChrist.christology.actsAttributedToSonPerson = true
  membersConformToChristSufferingAndGlory :=
    B.bodyOfChrist.membersConformToChristSufferingAndGlory = true
  christProvidesGrowthGiftsWithinBody :=
    B.bodyOfChrist.christProvidesGrowthGiftsWithinBody = true
  christusTotusHeadAndMembersOneMysticalPerson :=
    B.bodyOfChrist.christusTotusHeadAndMembersOneMysticalPerson = true
  unityImpliesPersonalDistinctionBridegroomAndBride :=
    B.bodyOfChrist.christBridegroomEntity ≠ B.bodyOfChrist.churchBrideEntity
  everlastingCovenantExPersonaCapitisEtCorporis :=
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true
  spiritIsSoulOfMysticalBodyAndLivingTemple :=
    B.templeOfSpirit.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  whereChurchIsSpiritAndEveryGraceAre :=
    B.templeOfSpirit.whereChurchIsSpiritAndEveryGraceAre = true
  spiritPrincipleOfVitalSavingAction :=
    B.templeOfSpirit.whereChurchIsSpiritAndEveryGraceAre = true
  buildsBodyViaWordBaptismSacramentsGraceVirtues :=
    ∀ op : SpiritOperationKind, B.templeOfSpirit.spiritOperationActive op
  specialGracesCharismsFitFaithfulForRenewal :=
    B.templeOfSpirit.spiritOperationActive .specialGracesCharisms
  charismsOrderedToChurchBuildingAndWorldNeeds :=
    B.templeOfSpirit.charismsOrderedToChurchBuildingAndWorldNeeds = true
  charismsAcceptedWithGratitudeUnderCharityMeasure :=
    B.templeOfSpirit.charitableSubmittedCharismAct.evaluateObjective = .morallyGood
  discernmentNecessaryNoneExemptFromShepherds :=
    ∀ c : B.templeOfSpirit.CharismClaim, B.templeOfSpirit.orderedToCommonGood c →
      B.templeOfSpirit.submittedToChurchShepherds c
  shepherdsTestAllWithoutExtinguishingSpirit :=
    B.templeOfSpirit.shepherdsTestAllWithoutExtinguishingSpirit = true
  titus2_14RedemptionFromAllIniquity := B.titus2_14RedemptionFromAllIniquity
  lg13AndAg1UniversalFamilyCall := B.lg13AndAg1UniversalFamilyCall
  eucharisticPreeminenceAboveAllSacraments := B.eucharisticPreeminenceAboveAllSacraments
  solidarityWithPersecutedMembers := B.solidarityWithPersecutedMembers
  prepositionalReciprocityForAndWithHer := B.prepositionalReciprocityForAndWithHer
  purifiedByHisBlood := B.purifiedByBloodAndFruitfulMotherhood
  fruitfulMotherOfGodsChildren := B.purifiedByBloodAndFruitfulMotherhood
  cyprianLg4TrinitarianUnityGrounding := B.cyprianLg4TrinitarianUnityGrounding

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Blind Track A (`ChurchBodyAndTempleBodyDoctrine`) lifts cleanly into
`CanonicalChurchBodyAndTempleBody` when enriched with Track B's Kernel carriers
(`CompositeHumanNature`, `GraceFreeWillCooperation`, Confirmation `SacramentalConfig`,
`SacramentalMinister`, `MinisterialIntention`, `pureConscienceDevotionAct`,
`extinguishingSpiritAct`, and `indwellingTrinity`/`preservesApostolicDepositOfFaith`).
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (B : ChurchBodyAndTempleBodyDoctrine)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (humanBodySoulTemplate : CompositeHumanNature)
    (graceCooperation : GraceFreeWillCooperation)
    (confirmationAnointingCfg : SacramentalConfig)
    (pastoralShepherdMinister : SacramentalMinister)
    (sacramentalChurchIntention : MinisterialIntention)
    (pureConscienceDevotionAct : MoralAct)
    (extinguishingSpiritAct : MoralAct)
    (hKernelEnrich :
      humanBodySoulTemplate.isCanonical = true ∧
      graceCooperation.grace = B.peopleOfGod.filialSupernaturalLife.grace ∧
      graceCooperation.freedom = B.peopleOfGod.filialDignityFreedom ∧
      graceCooperation.isAuthenticMerit = true ∧
      creatorProfile.isInfinite = true ∧
      creatorProfile.isSimple = true ∧
      creatorProfile.isEternal = true ∧
      creatureProfile.isFinite = true ∧
      creatureProfile.isComposite = true ∧
      creatureProfile.isTemporal = true ∧
      sacramentalChurchIntention.isSufficient = true)
    (hGraceDeposit :
      B.peopleOfGod.filialSupernaturalLife.grace.indwellingTrinity = true ∧
      B.bodyOfChrist.ecclesial.foundation.preservesApostolicDepositOfFaith = true ∧
      B.bodyOfChrist.ecclesial.foundation.builtOnTwelveApostles = true ∧
      B.templeOfSpirit.ecclesial = B.bodyOfChrist.ecclesial)
    (hSacrDeonticEnrich :
      confirmationAnointingCfg.sacrament = .confirmation ∧
      confirmationAnointingCfg.isValid = true ∧
      pastoralShepherdMinister.role = .bishop ∧
      pastoralShepherdMinister.hasCanonicalJurisdictionOrNecessity = true ∧
      pureConscienceDevotionAct.isDeliberate = true ∧
      pureConscienceDevotionAct.isIntegralGood = true ∧
      pureConscienceDevotionAct.evaluateObjective = .morallyGood ∧
      pureConscienceDevotionAct.conscience.attunedToObjectiveOrder = true ∧
      extinguishingSpiritAct.isDeliberate = true ∧
      extinguishingSpiritAct.object.isIntrinsicallyDisordered = true) :
    CanonicalChurchBodyAndTempleBody
      (blindAToCanonical B creatorProfile creatureProfile humanBodySoulTemplate
        graceCooperation confirmationAnointingCfg pastoralShepherdMinister
        sacramentalChurchIntention pureConscienceDevotionAct extinguishingSpiritAct) := by
  have hpFl := B.peopleFlagsHold
  have hbFl := B.bodyFlagsHold
  have htFl := B.templeFlagsHold
  have hBap := B.peopleOfGod.entryViaFaithAndValidBaptism
  have hBapCh := B.peopleOfGod.commonRoyalPriesthoodByBaptismalCharacter
  have hFil := B.peopleOfGod.filialFreedomAndNewLawOfSpirit
  have hRoy := B.peopleOfGod.toReignIsToServePoorAndGovernBody
  have hEuc := B.bodyOfChrist.sacramentsUniteReallyWithPassionAndGlory
  have hUni := B.bodyOfChrist.unityPreservesDiversityAndTriumphsOverDivisions
  have hPre := B.bodyOfChrist.christPreeminentHeadOfCreationAndChurch
  have hBri := B.bodyOfChrist.unityImpliesPersonalDistinctionBridegroomAndBride
  have hCha := B.templeOfSpirit.charismsAcceptedWithGratitudeUnderCharityMeasure
  have hDis := B.templeOfSpirit.discernmentNecessaryNoneExemptFromShepherds
  have hUns := B.templeOfSpirit.unsubmittedCharismViolatesEcclesialOrder
  have hFreeCons : B.peopleOfGod.filialDignityFreedom.freeConsent = true := by
    have hax := hFil.1
    simp only [HumanFreedom.isAuthenticExercise, Bool.and_eq_true] at hax
    exact hax.1.2
  have hSpSoul : B.bodyOfChrist.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true := by
    rw [← hGraceDeposit.2.2.2]
    exact B.templeOfSpirit.spiritIsSoulOfMysticalBodyAndLivingTemple
  have hPet :
      B.bodyOfChrist.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
      B.bodyOfChrist.ecclesial.foundation.petrinePrimacyAndSuccession = true := by
    rw [← hGraceDeposit.2.2.2]
    exact ⟨hDis.2.1, hDis.2.2⟩
  have hSep : B.bodyOfChrist.christBridegroomEntity ≠ B.bodyOfChrist.churchBrideEntity :=
    analogical_separates_creator_and_creature B.bodyOfChrist.analogical hBri.1 hBri.2.1
  exact
    { nodesExact := rfl
      kernelCoherence :=
        ⟨rfl, hPre.1, hUni.1, hFil.2.2.2, hKernelEnrich.1, rfl,
         hKernelEnrich.2.1, hKernelEnrich.2.2.1, hKernelEnrich.2.2.2.2.1,
         hKernelEnrich.2.2.2.2.2.1, hKernelEnrich.2.2.2.2.2.2.1,
         hKernelEnrich.2.2.2.2.2.2.2.1, hKernelEnrich.2.2.2.2.2.2.2.2.1,
         hKernelEnrich.2.2.2.2.2.2.2.2.2.1, hKernelEnrich.2.2.2.2.2.2.2.2.2.2⟩
      peopleOfGodDoctrine :=
        ⟨hpFl.1, hpFl.2.1, hpFl.2.2.1, hpFl.2.2.1, rfl, rfl,
         B.peopleOfGod.allSevenMarksHold, hpFl.2.2.2.1,
         B.peopleOfGod.allSevenMarksHold .godsOwnAcquiredPeople,
         B.peopleOfGod.allSevenMarksHold .entryByFaithAndBaptismRebirth,
         B.peopleOfGod.allSevenMarksHold .messianicHeadAndSpiritAnointing,
         B.peopleOfGod.allSevenMarksHold .dignityAndFreedomOfAdoptedSons,
         B.peopleOfGod.allSevenMarksHold .newCommandmentLawOfSpiritLove,
         B.peopleOfGod.allSevenMarksHold .saltLightMissionForUniversalUnity,
         B.peopleOfGod.allSevenMarksHold .kingdomOfGodDestinyToPerfection,
         rfl, rfl, hBap.1, hBap.2.1, hBap.2.2.1, hBap.2.2.2,
         hBapCh.1, hBapCh.2.1, hBapCh.2.2,
         hGraceDeposit.1, hFil.1, hFreeCons, hFil.2.1, hFil.2.2.1,
         by have hesc := hFil.2.2.2
            simp only [EschatologicalJudgment.isCanonical, Bool.and_eq_true] at hesc
            exact hesc.1.1.1.1.1.1.2,
         hRoy.1, hRoy.2.1, hRoy.2.2.1,
         B.peopleOfGod.allThreeOfficesParticipated,
         B.peopleOfGod.allThreeOfficesParticipated, rfl, rfl, rfl,
         hpFl.2.2.2.2.1, B.bodyOfChrist.christology.trinity.fatherIsGod,
         B.peopleOfGod.allThreeOfficesParticipated .priestlyOffice,
         hpFl.2.2.2.2.2.1, hpFl.2.2.2.2.2.2.1, hpFl.2.2.2.2.2.2.2.1,
         hGraceDeposit.2.1, hpFl.2.2.2.2.2.2.2.2,
         hRoy.2.2.1, hSacrDeonticEnrich.2.2.2.2.2.2.1,
         hRoy.1, hRoy.2.1, hRoy.2.2.1, hRoy.2.2.2.1,
         hSacrDeonticEnrich.2.2.2.2.1, hSacrDeonticEnrich.2.2.2.2.2.1,
         hSacrDeonticEnrich.2.2.2.2.2.2.1, hSacrDeonticEnrich.2.2.2.2.2.2.2.1,
         hRoy.2.2.2.2.1, hRoy.2.2.2.2.2⟩
      bodyOfChristDoctrine :=
        ⟨hbFl.2.1, hbFl.1, ⟨hEuc.1, hEuc.2.1⟩, hEuc.1, hEuc.2.1, hEuc.2.2.1, hEuc.2.2.2,
         hbFl.2.2.1, hbFl.2.2.2.1, hSpSoul,
         B.bodyOfChrist.allThreeBodyAspectsActive .unityAndDiversityOfMembers,
         B.bodyOfChrist.allThreeBodyAspectsActive,
         hEuc.2.1, ⟨hBap.2.1, hEuc.2.1⟩,
         B.bodyOfChrist.allThreeBodyAspectsActive .unityAndDiversityOfMembers,
         hUni.2.2.2, hUni.2.2.2, hUni.2.1, hUni.2.2.1, hUni.2.2.2,
         hPre.1, hPre.2, hPre.2, B.bodyOfChrist.christology.humanNatureAssumedBySon,
         hbFl.2.2.2.2.1, hKernelEnrich.2.2.2.1, hbFl.2.2.2.2.2.1,
         hbFl.2.2.2.2.2.2.1, hSep, hbFl.2.2.2.2.2.2.2,
         hBri.1, hBri.2.1, hBri.2.2.1, hBri.2.2.2.1, hBri.2.2.2.2, rfl, rfl⟩
      templeOfSpiritDoctrine :=
        ⟨B.templeOfSpirit.spiritIsSoulOfMysticalBodyAndLivingTemple,
         htFl.1, htFl.1,
         B.templeOfSpirit.allSixSpiritOperationsActive,
         B.templeOfSpirit.allSixSpiritOperationsActive .specialGracesCharisms,
         B.templeOfSpirit.allSixSpiritOperationsActive,
         hSacrDeonticEnrich.1, hSacrDeonticEnrich.2.1,
         hGraceDeposit.2.2.1, htFl.2.1, rfl, rfl,
         hCha.2.2.1,
         fun c hc =>
           ⟨(B.templeOfSpirit.unauthenticOrUncharitableFailsTrueMeasure c hc).1,
            (B.templeOfSpirit.unauthenticOrUncharitableFailsTrueMeasure c hc).2,
            hDis.1 c hc⟩,
         hDis.1, htFl.2.2, rfl, (by intro h; cases h), (by intro h; cases h),
         hPet.1, hPet.2, hSacrDeonticEnrich.2.2.1, hSacrDeonticEnrich.2.2.2.1,
         hCha.1, hCha.2.1, hCha.2.2.1, hCha.2.2.2.1, hCha.2.2.2.2,
         hUns.1, hUns.2, hSacrDeonticEnrich.2.2.2.2.2.2.2.2.1,
         hSacrDeonticEnrich.2.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Project `(M, hBody)` into `FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.ChurchBodyTempleSystem`.
-/
def toBlindBSystem
    (M : CanonicalChurchBodyAndTempleModel) (_hBody : CanonicalChurchBodyAndTempleBody M) :
    ChurchBodyTempleSystem where
  trinity := M.trinity
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineHeadSubject := M.christBridegroomEntity
  createdMemberSubject := M.churchBrideEntity
  humanBodySoulTemplate := M.humanBodySoulTemplate
  hypostatic := M.christology
  ecclesial := M.ecclesial
  eschatological := M.eschatology
  filialIndwellingGrace := M.filialIndwellingGrace
  baptizedSupernaturalLife := M.filialSupernaturalLife
  filialFreedom := M.filialDignityFreedom
  graceCooperation := M.graceCooperation
  baptismInitiationConfig := M.baptismCfg
  eucharistBodyConfig := M.eucharistCfg
  confirmationAnointingConfig := M.confirmationAnointingCfg
  pastoralShepherdMinister := M.pastoralShepherdMinister
  sacramentalChurchIntention := M.sacramentalChurchIntention
  charityNewLawAct := M.charityNewLawAct
  royalServiceToPoorAct := M.royalServiceAct
  pureConscienceDevotionAct := M.pureConscienceDevotionAct
  bodySolidarityCharityAct := M.fraternalSolidarityAct
  gratefulCharismCharityAct := M.charitableSubmittedCharismAct
  discernedCharismSubmissionAct := M.charitableSubmittedCharismAct
  uncharitableAutonomousCharismObject := M.nonCharitableCharismAct.object
  uncharitableAutonomousCharismAct := M.nonCharitableCharismAct
  extinguishingSpiritObject := M.extinguishingSpiritAct.object
  extinguishingSpiritAct := M.extinguishingSpiritAct
  clusterNodes := M.clusterNodes
  CovenantCarrier := M.CovenantCarrier
  israelOldCovenant := M.israelOldCovenant
  christNewCovenant := M.christNewCovenant
  covenantsDistinct := M.covenantsDistinct
  covenantStageOf := M.covenantStageOf
  CollectiveCarrier := M.CollectiveCarrier
  worldlyPoliticalGroup := M.worldlyPoliticalGroup
  ecclesialMessianicPeople := M.ecclesialMessianicPeople
  collectivesDistinct := M.collectivesDistinct
  collectiveKindOf := M.collectiveKindOf
  MunusCarrier := M.MunusCarrier
  priestlyCarrier := M.priestlyCarrier
  propheticCarrier := M.propheticCarrier
  kinglyCarrier := M.kinglyCarrier
  priestVsProphetDistinct := M.priestVsProphetDistinct
  prophetVsKingDistinct := M.prophetVsKingDistinct
  priestVsKingDistinct := M.priestVsKingDistinct
  munusKindOf := M.munusKindOf
  BridalPartnerCarrier := M.BridalPartnerCarrier
  bridegroomSubject := M.bridegroomSubject
  brideSubject := M.brideSubject
  bridalPartnersDistinct := M.bridalPartnersDistinct
  bridalRoleOf := M.bridalRoleOf
  CharismCarrier := M.CharismCarrier
  extraordinaryCharism := M.extraordinaryCharism
  humbleCharism := M.humbleCharism
  charismsDistinct := M.charismsDistinct
  charismOrderedToCommonGood := M.charismOrderedToCommonGood
  godFearingRighteousAcceptableAllAges := M.universalAcceptableFearAndRightAction
  godWillsBondedHolyPeopleNotIsolatedIndividuals := M.savedAsOrderedPeopleNotIsolatedIndividuals
  israelCovenantPreparesNewCovenantInChristsBlood := M.israelCovenantPreparesSpiritNewCovenant
  onePeopleFromJewAndGentileInSpiritNotFlesh := M.onePeopleFromJewAndGentileInSpiritNotFlesh
  godNotPropertyOfOneNationAcquiresChosenPeople :=
    M.godPropertyOfNoSingleNation ∧ M.markHolds .godsOwnAcquiredPeople
  chosenRaceRoyalPriesthoodHolyNation := M.chosenRaceRoyalPriesthoodHolyNation
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth :=
    M.markHolds .entryByFaithAndBaptismRebirth ∧
    M.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
  christAnointedHeadFlowsSpiritIntoMessianicBody := M.christAnointedHeadFlowsSpiritIntoMessianicBody
  statusOfFilialDignityFreedomAndHeartTemple := M.statusOfFilialDignityFreedomAndHeartTemple
  newLawOfSpiritCommandsChristlikeCharity := M.newLawOfSpiritCommandsChristlikeCharity
  missionAsSaltLightAndSureSeedForHumanity := M.missionAsSaltLightAndSureSeedForHumanity
  destinyBegunKingdomPerfectedAtEndOfTime := M.destinyBegunKingdomPerfectedAtEndOfTime
  christAnointedPriestProphetAndKingByFather := M.christAnointedPriestProphetAndKingByFather
  wholePeopleParticipatesInTriaMuneraWithServiceDuty :=
    M.officeParticipated .priestlyOffice ∧
    M.officeParticipated .propheticOffice ∧
    M.officeParticipated .royalOffice ∧
    M.missionAndServiceResponsibilitiesFlow
  baptismalFaithEntryConfersUniquePriestlyVocation := M.baptismalFaithEntryConfersUniquePriestlyVocation
  baptizedConsecratedSpiritualHouseAndHolyPriesthood := M.consecratedSpiritualHouseDistinctFromMinisterial
  propheticShareViaSensusFideiOfWholePeople := M.propheticSensusFideiLayAndClergyAdhesion
  adheresUnfailinglyDeepensAndWitnessesFaithInWorld := M.witnessesAndDeepensFaithInWorld
  christExercisesKingshipByDrawingAllViaPaschAndService :=
    M.christExercisesKingshipByCrossResurrectionService
  christianReigningMeansServingPoorAndSufferingInChrist :=
    M.christianReigningMeansServingPoorAndSuffering ∧
    M.royalServiceAct.evaluateObjective = .morallyGood
  royalDignityDistinctFromParticularMinisterialService :=
    M.consecratedSpiritualHouseDistinctFromMinisterial
  selfMasteryInObedienceAndPureConscienceHeartAltar :=
    M.selfMasteryInObedienceAndPureConscienceHeartAltar
  disciplesAssociatedWithLifeKingdomMissionSufferings :=
    M.associatesDisciplesWithMissionJoySuffering
  vineAndBranchesMutualAbidingWithChrist := M.vineBranchesAndEucharisticAbiding
  realBodyAndBloodEucharisticCommunionWithChrist := M.realBodyAndBloodEucharisticCommunion
  ascensionNotOrphanhoodSpiritIntensifiesPresence := M.ascensionPromiseAndSpiritIntensifyCommunion
  spiritMysticallyConstitutesNationsIntoChristsBody := M.mysticallyConstitutesNationsAsHisBody
  bodyComparisonUnitesInChristNotMerelyAroundHim := M.bodyComparisonUnitesInChristNotMerelyAroundHim
  bodyAnalogyHighlightsAspect := fun asp => M.bodyAspectActive (aspectBToA asp)
  sacramentsUniteBelieversRealHiddenToPassionGlory := M.sacramentsUniteReallyWithPassionAndGlory
  baptismUnitesDeathResurrectionEucharistBuildsCommunion :=
    M.baptismUnitesDeathResurrectionEucharistBuildsCommunion
  bodyUnityPreservesDiversityOfMembersAndMinistries :=
    M.bodyAspectActive .unityAndDiversityOfMembers ∧ M.bodyUnityPreservesDiversityAndMinistries
  mysticalUnityStimulatesMutualCharitySufferingRejoicing :=
    M.mysticalUnityStimulatesMutualCharity ∧ M.fraternalSolidarityAct.evaluateObjective = .morallyGood
  baptismalBodyTriumphsOverEthnicSocialGenderDivisions := M.baptismalBodyTriumphsOverHumanDivisions
  christHeadPrincipleOfCreationRedemptionPreeminent :=
    M.bodyAspectActive .christHeadOfBody ∧ M.christPreeminentHeadOfCreationAndChurch
  christExtendsReignOverAllThingsThroughChurch := M.christExtendsReignOverAllThingsThroughChurch
  membersStriveToConformAndSharePassoverSufferingsGlory := M.membersConformToChristSufferingAndGlory
  headSuppliesGiftsAndMutualHelpForGrowthAlongWay := M.christProvidesGrowthGiftsWithinBody
  christusTotusHeadAndMembersOneMysticalPerson := M.christusTotusHeadAndMembersOneMysticalPerson
  unityImpliesPersonalDistinctionAsBridegroomAndBride :=
    M.unityImpliesPersonalDistinctionBridegroomAndBride ∧
    M.christBridegroomEntity ≠ M.churchBrideEntity
  christLovedSanctifiedSpotlessBrideInEverlastingCovenant :=
    M.bodyAspectActive .churchBrideOfChrist ∧
    M.everlastingCovenantExPersonaCapitisEtCorporis
  twoDistinctPersonsOneFleshHeadAndBodySpeakingTogether :=
    M.unityImpliesPersonalDistinctionBridegroomAndBride
  spiritIsQuasiSoulInHeadBodyAndEachMember := M.spiritIsSoulOfMysticalBodyAndLivingTemple
  spiritMakesChurchLivingGodTempleAndFaithLadder :=
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.spiritIsSoulOfMysticalBodyAndLivingTemple
  whereChurchThereSpiritWhereSpiritThereChurchAndGrace := M.whereChurchIsSpiritAndEveryGraceAre
  spiritPrincipleOfVitalSavingActionInEveryPart := M.spiritPrincipleOfVitalSavingAction
  buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues :=
    M.buildsBodyViaWordBaptismSacramentsGraceVirtues ∧
    (∀ op : SpiritOperationKind, M.spiritOperationActive op)
  specialGracesCharismsFitFaithfulForEcclesialRenewal := M.specialGracesCharismsFitFaithfulForRenewal
  extraordinaryAndHumbleCharismsOrderedToCommonGood := M.charismsOrderedToChurchBuildingAndWorldNeeds
  charismsReceivedWithGratitudeByRecipientAndAllMembers :=
    M.charismsAcceptedWithGratitudeUnderCharityMeasure
  authenticityRequiresConformityWithSpiritAndCharityMeasure :=
    M.charismsAcceptedWithGratitudeUnderCharityMeasure
  discernmentOfCharismsAlwaysNecessary := M.discernmentNecessaryNoneExemptFromShepherds
  noCharismExemptFromReferralAndSubmissionToShepherds :=
    M.discernmentNecessaryNoneExemptFromShepherds
  shepherdsMustNotExtinguishSpiritYetTestAndRetainGood := M.shepherdsTestAllWithoutExtinguishingSpirit
  discernmentRuleOutcome := M.discernmentRuleOutcome
  christRedeemedFromAllIniquityAndPurifiedOwnPeople :=
    M.savedAsOrderedPeopleNotIsolatedIndividuals ∧
    M.markHolds .godsOwnAcquiredPeople ∧
    M.everlastingCovenantExPersonaCapitisEtCorporis ∧
    M.titus2_14RedemptionFromAllIniquity
  allHumansCalledToBelongToOneNewFamilyPeopleOfGod :=
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.universalAcceptableFearAndRightAction ∧
    M.lg13AndAg1UniversalFamilyCall
  risenChristEstablishesBodyViaSpiritAboveAllEucharist :=
    M.ascensionPromiseAndSpiritIntensifyCommunion ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true ∧
    M.christExercisesKingshipByCrossResurrectionService ∧
    M.eucharisticPreeminenceAboveAllSacraments
  membersLinkedEspeciallyToSufferingPoorAndPersecuted :=
    M.solidarityWithPersecutedMembers
  churchLivesFromInForChristAndHeLivesWithInHer :=
    M.vineBranchesAndEucharisticAbiding ∧
    M.christProvidesGrowthGiftsWithinBody ∧
    M.christusTotusHeadAndMembersOneMysticalPerson ∧
    M.prepositionalReciprocityForAndWithHer
  purifiedByBloodAndMadeFruitfulMotherOfGodsChildren :=
    M.christBridegroomEntity ≠ M.churchBrideEntity ∧
    M.purifiedByHisBlood ∧
    M.fruitfulMotherOfGodsChildren
  universalChurchBroughtIntoUnityFromTriuneUnity :=
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.ecclesial.marks.isOne = true ∧
    M.cyprianLg4TrinitarianUnityGrounding

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Every `(M, hBody)` directly satisfies Blind Track B's `ChurchBodyTempleBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    ChurchBodyTempleBody (toBlindBSystem M hBody) := by
  rcases hBody.kernelCoherence with
    ⟨_, hChrCan, hEccCan, _, hHumCan, _, _, _, _, _, _, _, _, _, hIntSuf⟩
  rcases hBody.peopleOfGodDoctrine with
    ⟨h781_1, h781_2, h781_3, h781_4, hCovOld, hCovNew, hAllMk, hNoNat, hChosRace,
     hEntryReb, hHeadFlow, hFilStat, hNewLaw, hSeedMiss, hKingDest, hColWorld, hColMess,
     hBapSac, hBapVal, hBapLic, hBapFruit, _, _, _,
     hIndw, _, hFreeCons, hSupAct, hSupAd, hEscNew,
     hChActDel, _, hChActObj, hTriAn, hAllOff, hMunPr, hMunPh, hMunKg, hFlowResp,
     hFatGod, hPriVoc, hConSec, hSens, hWitFai, hDepFai, hKingCross, hServPoor,
     hSelfMast, hRoyDel, _, hRoyObj, _, hPurDel, _, hPurObj, hPurAtt, _, _⟩
  rcases hBody.bodyOfChristDoctrine with
    ⟨hDisc, hVine, hRealBld, hEucSac, hEucVal, hEucLic, hEucFruit,
     hAsc, hNations, hAnimSp, hCompUn, hAllAsp, hSacPas, hBapEuc, hDivMem,
     hMutChar, hTriDiv, hSolDel, _, hSolObj, hPreem, hExtReign, _,
     hHumOwn, hPasConf, hAuthMer, hGrowth, hChrTot, hBrDist, hEverCov,
     hAnCre, hAnBri, _, hAnGood, _, hBrGroom, hBrBride⟩
  rcases hBody.templeOfSpiritDoctrine with
    ⟨hSoul, hWhere, hVital, hBuilds, hCharFit, hAllOps, hConfSac, hConfVal,
     hTwelve, hCharOrd, hCharExOrd, hCharHuOrd, hGratAcc, _, hDiscNec, hShepTest,
     hOutAuth, hOutExt, hOutUnt, _, _, hShepRole, hShepJur,
     hChSubDel, _, hChSubObj, hNonChDel, hNonChDis, _, _, hExtSpDel, hExtSpDis⟩
  have hSep : M.christBridegroomEntity ≠ M.churchBrideEntity :=
    analogical_separates_creator_and_creature M.analogical hAnCre hAnBri
  exact
    { nodesMatchStructure := hBody.nodesExact
      peopleOfGod :=
        { covenantalPeoplePreparationAndNewSpiritUnity :=
            ⟨h781_1, h781_2, h781_3, h781_4, hCovOld, hCovNew, hEccCan⟩
          sevenDistinctiveMarksOfPeopleOfGod :=
            ⟨⟨hNoNat, hAllMk .godsOwnAcquiredPeople⟩,
             hChosRace,
             ⟨hAllMk .entryByFaithAndBaptismRebirth, hEntryReb⟩,
             hHeadFlow, hFilStat, hNewLaw, hSeedMiss, hKingDest,
             hColWorld, hColMess, hSupAct, hSupAd, hIndw, hFreeCons,
             hChActDel, hChActObj, hEscNew⟩
          participationInTriaMunera :=
            ⟨hTriAn,
             ⟨hAllOff .priestlyOffice, hAllOff .propheticOffice, hAllOff .royalOffice, hFlowResp⟩,
             hMunPr, hMunPh, hMunKg, hFatGod⟩
          baptismalPriestlyConsecration :=
            ⟨hPriVoc, hConSec, hBapSac, hBapVal, hBapLic, hBapFruit, hIntSuf⟩
          propheticOfficeAndSensusFidei := ⟨hSens, hWitFai, hDepFai⟩
          royalOfficeServiceAndConscienceAltar :=
            ⟨hKingCross, ⟨hServPoor, hRoyObj⟩, hConSec, hSelfMast,
             hRoyDel, hRoyObj, hPurDel, hPurObj, hPurAtt⟩ }
      bodyOfChrist :=
        { intimateCommunionVineAndEucharist :=
            ⟨hDisc, hVine, hRealBld, hEucSac, hEucVal, hEucLic, hEucFruit⟩
          spiritCommunicatedMysticalConstitution := ⟨hAsc, hNations, hAnimSp⟩
          tripartiteBodyComparison := ⟨hCompUn, fun asp => hAllAsp (aspectBToA asp)⟩
          sacramentalPaschalAndEucharisticUnion := ⟨hSacPas, hBapEuc, hBapVal, hEucVal⟩
          diversityCharitableSolidarityOvercomingDivisions :=
            ⟨⟨hAllAsp .unityAndDiversityOfMembers, hDivMem⟩,
             ⟨hMutChar, hSolObj⟩, hTriDiv, hSolDel, hSolObj⟩
          christPreeminentHeadAndPrinciple :=
            ⟨⟨hAllAsp .christHeadOfBody, hPreem⟩, hExtReign, hChrCan, hHumOwn⟩
          paschalConformationAndSufferingGlory := ⟨hPasConf, hAuthMer⟩
          headSuppliesGrowthGiftsAndMutualHelp := hGrowth
          christusTotusMysticalPersonWithoutPantheism :=
            ⟨hChrTot, hAnCre, hAnBri, hAnGood⟩
          bridegroomAndBridePersonalDistinctionInUnion :=
            ⟨⟨hBrDist, hSep⟩, ⟨hAllAsp .churchBrideOfChrist, hEverCov⟩,
             hBrDist, hBrGroom, hBrBride⟩ }
      templeOfSpirit :=
        { spiritQuasiSoulAndLivingTemple := ⟨hSoul, ⟨hAnimSp, hSoul⟩, hWhere, hHumCan⟩
          vitalSavingActionAndCharismsInBody :=
            ⟨hVital, ⟨hBuilds, hAllOps⟩, hCharFit, hConfSac, hConfVal, hTwelve⟩
          charismsOrderedToChurchAndWorldGood := ⟨hCharOrd, hCharExOrd, hCharHuOrd⟩
          gratefulReceptionAndCharityMeasure :=
            ⟨hGratAcc, hGratAcc, hChSubDel, hChSubObj, hNonChDis, hNonChDel, rfl⟩
          mandatoryDiscernmentAndShepherdSubmission :=
            ⟨hDiscNec, hDiscNec, hShepTest, hOutAuth, hOutExt, hOutUnt,
             hChSubDel, hChSubObj, hShepRole, hShepJur, hExtSpDis, hExtSpDel, rfl⟩ } }

/-- Lift `BlindB.Pillar1.ChurchBodyAndTemple.ChurchBodyTempleSystem` into
`CanonicalChurchBodyAndTempleModel`. -/
def blindBToCanonical
    (S : ChurchBodyTempleSystem)
    (faithfulMemberEntity : S.analogical.Entity)
    (selfIndulgentNeglectAct : MoralAct)
    (unsubmittedCharismAct : MoralAct) :
    CanonicalChurchBodyAndTempleModel where
  clusterNodes := S.clusterNodes
  trinity := S.trinity
  christology := S.hypostatic
  ecclesial := S.ecclesial
  analogical := S.analogical
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  eschatology := S.eschatological
  humanBodySoulTemplate := S.humanBodySoulTemplate
  filialIndwellingGrace := S.filialIndwellingGrace
  filialSupernaturalLife := S.baptizedSupernaturalLife
  filialDignityFreedom := S.filialFreedom
  graceCooperation := S.graceCooperation
  christBridegroomEntity := S.divineHeadSubject
  churchBrideEntity := S.createdMemberSubject
  faithfulMemberEntity := faithfulMemberEntity
  CovenantCarrier := S.CovenantCarrier
  israelOldCovenant := S.israelOldCovenant
  christNewCovenant := S.christNewCovenant
  covenantsDistinct := S.covenantsDistinct
  covenantStageOf := S.covenantStageOf
  CollectiveCarrier := S.CollectiveCarrier
  worldlyPoliticalGroup := S.worldlyPoliticalGroup
  ecclesialMessianicPeople := S.ecclesialMessianicPeople
  collectivesDistinct := S.collectivesDistinct
  collectiveKindOf := S.collectiveKindOf
  MunusCarrier := S.MunusCarrier
  priestlyCarrier := S.priestlyCarrier
  propheticCarrier := S.propheticCarrier
  kinglyCarrier := S.kinglyCarrier
  priestVsProphetDistinct := S.priestVsProphetDistinct
  prophetVsKingDistinct := S.prophetVsKingDistinct
  priestVsKingDistinct := S.priestVsKingDistinct
  munusKindOf := S.munusKindOf
  BridalPartnerCarrier := S.BridalPartnerCarrier
  bridegroomSubject := S.bridegroomSubject
  brideSubject := S.brideSubject
  bridalPartnersDistinct := S.bridalPartnersDistinct
  bridalRoleOf := S.bridalRoleOf
  CharismCarrier := S.CharismCarrier
  extraordinaryCharism := S.extraordinaryCharism
  humbleCharism := S.humbleCharism
  charismsDistinct := S.charismsDistinct
  charismOrderedToCommonGood := S.charismOrderedToCommonGood
  CharismClaim := S.CharismCarrier
  isGenuineSpiritGift := fun c => S.charismOrderedToCommonGood c = true
  conformsToCharityMeasure := fun _ => S.authenticityRequiresConformityWithSpiritAndCharityMeasure
  submittedToChurchShepherds := fun _ => S.noCharismExemptFromReferralAndSubmissionToShepherds
  orderedToCommonGood := fun c => S.charismOrderedToCommonGood c = true
  markHolds := fun
    | .godsOwnAcquiredPeople => S.chosenRaceRoyalPriesthoodHolyNation ∧ S.godNotPropertyOfOneNationAcquiresChosenPeople
    | .entryByFaithAndBaptismRebirth => S.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
    | .messianicHeadAndSpiritAnointing => S.christAnointedHeadFlowsSpiritIntoMessianicBody
    | .dignityAndFreedomOfAdoptedSons => S.statusOfFilialDignityFreedomAndHeartTemple
    | .newCommandmentLawOfSpiritLove => S.newLawOfSpiritCommandsChristlikeCharity
    | .saltLightMissionForUniversalUnity => S.missionAsSaltLightAndSureSeedForHumanity
    | .kingdomOfGodDestinyToPerfection => S.destinyBegunKingdomPerfectedAtEndOfTime
  officeParticipated := fun
    | .priestlyOffice => S.baptismalFaithEntryConfersUniquePriestlyVocation
    | .propheticOffice => S.propheticShareViaSensusFideiOfWholePeople
    | .royalOffice => S.christExercisesKingshipByDrawingAllViaPaschAndService
  bodyAspectActive := fun asp => S.bodyAnalogyHighlightsAspect (aspectAToB asp)
  spiritOperationActive := fun _ => S.buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues
  discernmentRuleOutcome := S.discernmentRuleOutcome
  baptismCfg := S.baptismInitiationConfig
  eucharistCfg := S.eucharistBodyConfig
  confirmationAnointingCfg := S.confirmationAnointingConfig
  pastoralShepherdMinister := S.pastoralShepherdMinister
  sacramentalChurchIntention := S.sacramentalChurchIntention
  charityNewLawAct := S.charityNewLawAct
  royalServiceAct := S.royalServiceToPoorAct
  pureConscienceDevotionAct := S.pureConscienceDevotionAct
  selfIndulgentNeglectAct := selfIndulgentNeglectAct
  fraternalSolidarityAct := S.bodySolidarityCharityAct
  charitableSubmittedCharismAct := S.gratefulCharismCharityAct
  nonCharitableCharismAct := S.uncharitableAutonomousCharismAct
  unsubmittedCharismAct := unsubmittedCharismAct
  extinguishingSpiritAct := S.extinguishingSpiritAct
  universalAcceptableFearAndRightAction := S.godFearingRighteousAcceptableAllAges
  savedAsOrderedPeopleNotIsolatedIndividuals := S.godWillsBondedHolyPeopleNotIsolatedIndividuals
  israelCovenantPreparesSpiritNewCovenant := S.israelCovenantPreparesNewCovenantInChristsBlood
  onePeopleFromJewAndGentileInSpiritNotFlesh := S.onePeopleFromJewAndGentileInSpiritNotFlesh
  godPropertyOfNoSingleNation := S.godNotPropertyOfOneNationAcquiresChosenPeople
  chosenRaceRoyalPriesthoodHolyNation := S.chosenRaceRoyalPriesthoodHolyNation
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth := S.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth
  christAnointedHeadFlowsSpiritIntoMessianicBody := S.christAnointedHeadFlowsSpiritIntoMessianicBody
  statusOfFilialDignityFreedomAndHeartTemple := S.statusOfFilialDignityFreedomAndHeartTemple
  newLawOfSpiritCommandsChristlikeCharity := S.newLawOfSpiritCommandsChristlikeCharity
  missionAsSaltLightAndSureSeedForHumanity := S.missionAsSaltLightAndSureSeedForHumanity
  destinyBegunKingdomPerfectedAtEndOfTime := S.destinyBegunKingdomPerfectedAtEndOfTime
  christAnointedPriestProphetAndKingByFather := S.christAnointedPriestProphetAndKingByFather
  missionAndServiceResponsibilitiesFlow := S.wholePeopleParticipatesInTriaMuneraWithServiceDuty
  baptismalFaithEntryConfersUniquePriestlyVocation := S.baptismalFaithEntryConfersUniquePriestlyVocation
  consecratedSpiritualHouseDistinctFromMinisterial :=
    S.baptizedConsecratedSpiritualHouseAndHolyPriesthood ∧
    S.royalDignityDistinctFromParticularMinisterialService
  propheticSensusFideiLayAndClergyAdhesion := S.propheticShareViaSensusFideiOfWholePeople
  witnessesAndDeepensFaithInWorld := S.adheresUnfailinglyDeepensAndWitnessesFaithInWorld
  christExercisesKingshipByCrossResurrectionService := S.christExercisesKingshipByDrawingAllViaPaschAndService
  christianReigningMeansServingPoorAndSuffering := S.christianReigningMeansServingPoorAndSufferingInChrist
  selfMasteryInObedienceAndPureConscienceHeartAltar := S.selfMasteryInObedienceAndPureConscienceHeartAltar
  associatesDisciplesWithMissionJoySuffering := S.disciplesAssociatedWithLifeKingdomMissionSufferings
  vineBranchesAndEucharisticAbiding := S.vineAndBranchesMutualAbidingWithChrist
  realBodyAndBloodEucharisticCommunion := S.realBodyAndBloodEucharisticCommunionWithChrist
  ascensionPromiseAndSpiritIntensifyCommunion := S.ascensionNotOrphanhoodSpiritIntensifiesPresence
  mysticallyConstitutesNationsAsHisBody := S.spiritMysticallyConstitutesNationsIntoChristsBody
  bodyComparisonUnitesInChristNotMerelyAroundHim := S.bodyComparisonUnitesInChristNotMerelyAroundHim
  sacramentsUniteReallyWithPassionAndGlory := S.sacramentsUniteBelieversRealHiddenToPassionGlory
  baptismUnitesDeathResurrectionEucharistBuildsCommunion := S.baptismUnitesDeathResurrectionEucharistBuildsCommunion
  bodyUnityPreservesDiversityAndMinistries := S.bodyUnityPreservesDiversityOfMembersAndMinistries
  mysticalUnityStimulatesMutualCharity := S.mysticalUnityStimulatesMutualCharitySufferingRejoicing
  baptismalBodyTriumphsOverHumanDivisions := S.baptismalBodyTriumphsOverEthnicSocialGenderDivisions
  christPreeminentHeadOfCreationAndChurch := S.christHeadPrincipleOfCreationRedemptionPreeminent
  christExtendsReignOverAllThingsThroughChurch := S.christExtendsReignOverAllThingsThroughChurch
  membersConformToChristSufferingAndGlory := S.membersStriveToConformAndSharePassoverSufferingsGlory
  christProvidesGrowthGiftsWithinBody := S.headSuppliesGiftsAndMutualHelpForGrowthAlongWay
  christusTotusHeadAndMembersOneMysticalPerson := S.christusTotusHeadAndMembersOneMysticalPerson
  unityImpliesPersonalDistinctionBridegroomAndBride := S.unityImpliesPersonalDistinctionAsBridegroomAndBride
  everlastingCovenantExPersonaCapitisEtCorporis := S.christLovedSanctifiedSpotlessBrideInEverlastingCovenant
  spiritIsSoulOfMysticalBodyAndLivingTemple := S.spiritIsQuasiSoulInHeadBodyAndEachMember
  whereChurchIsSpiritAndEveryGraceAre := S.whereChurchThereSpiritWhereSpiritThereChurchAndGrace
  spiritPrincipleOfVitalSavingAction := S.spiritPrincipleOfVitalSavingActionInEveryPart
  buildsBodyViaWordBaptismSacramentsGraceVirtues := S.buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues
  specialGracesCharismsFitFaithfulForRenewal := S.specialGracesCharismsFitFaithfulForEcclesialRenewal
  charismsOrderedToChurchBuildingAndWorldNeeds := S.extraordinaryAndHumbleCharismsOrderedToCommonGood
  charismsAcceptedWithGratitudeUnderCharityMeasure :=
    S.charismsReceivedWithGratitudeByRecipientAndAllMembers ∧
    S.authenticityRequiresConformityWithSpiritAndCharityMeasure
  discernmentNecessaryNoneExemptFromShepherds :=
    S.discernmentOfCharismsAlwaysNecessary ∧ S.noCharismExemptFromReferralAndSubmissionToShepherds
  shepherdsTestAllWithoutExtinguishingSpirit := S.shepherdsMustNotExtinguishSpiritYetTestAndRetainGood
  titus2_14RedemptionFromAllIniquity := S.christRedeemedFromAllIniquityAndPurifiedOwnPeople
  lg13AndAg1UniversalFamilyCall := S.allHumansCalledToBelongToOneNewFamilyPeopleOfGod
  eucharisticPreeminenceAboveAllSacraments := S.risenChristEstablishesBodyViaSpiritAboveAllEucharist
  solidarityWithPersecutedMembers := S.membersLinkedEspeciallyToSufferingPoorAndPersecuted
  prepositionalReciprocityForAndWithHer := S.churchLivesFromInForChristAndHeLivesWithInHer
  purifiedByHisBlood := S.purifiedByBloodAndMadeFruitfulMotherOfGodsChildren
  fruitfulMotherOfGodsChildren := S.purifiedByBloodAndMadeFruitfulMotherOfGodsChildren
  cyprianLg4TrinitarianUnityGrounding := S.universalChurchBroughtIntoUnityFromTriuneUnity

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Blind Track B (`ChurchBodyTempleBody S`) lifts cleanly into
`CanonicalChurchBodyAndTempleBody` when supplied Track A's `faithfulMemberEntity`
distinctness (`796`), `selfIndulgentNeglectAct` (`786`), `unsubmittedCharismAct` (`801`),
and Kernel `isCanonical` / `isIntegralGood` alignments (`782, 792`).
-/
theorem blindB_withBodyEnrichment_implies_canonicalBody
    (S : ChurchBodyTempleSystem) (hB : ChurchBodyTempleBody S)
    (faithfulMemberEntity : S.analogical.Entity)
    (selfIndulgentNeglectAct : MoralAct)
    (unsubmittedCharismAct : MoralAct)
    (hKernelAlign :
      S.hypostatic.trinity = S.trinity ∧
      S.eschatological.isCanonical = true ∧
      S.graceCooperation.grace = S.filialIndwellingGrace ∧
      S.graceCooperation.freedom = S.filialFreedom ∧
      S.baptizedSupernaturalLife.grace = S.filialIndwellingGrace ∧
      S.creatorProfile.isInfinite = true ∧
      S.creatorProfile.isSimple = true ∧
      S.creatorProfile.isEternal = true ∧
      S.creatureProfile.isFinite = true ∧
      S.creatureProfile.isComposite = true ∧
      S.creatureProfile.isTemporal = true)
    (hPeopleEnrich :
      S.filialFreedom.isAuthenticExercise = true ∧
      S.charityNewLawAct.isIntegralGood = true ∧
      S.royalServiceToPoorAct.isIntegralGood = true ∧
      S.royalServiceToPoorAct.conscience.followsJudgmentInGoodFaith = true ∧
      S.pureConscienceDevotionAct.isIntegralGood = true ∧
      selfIndulgentNeglectAct.isDeliberate = true ∧
      selfIndulgentNeglectAct.object.isIntrinsicallyDisordered = true)
    (hBodyTempleEnrich :
      S.bodySolidarityCharityAct.isIntegralGood = true ∧
      S.analogical.isCreature faithfulMemberEntity ∧
      S.createdMemberSubject ≠ faithfulMemberEntity ∧
      S.gratefulCharismCharityAct.isIntegralGood = true ∧
      unsubmittedCharismAct.isDeliberate = true ∧
      unsubmittedCharismAct.object.isIntrinsicallyDisordered = true ∧
      S.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
      S.ecclesial.foundation.petrinePrimacyAndSuccession = true) :
    CanonicalChurchBodyAndTempleBody
      (blindBToCanonical S faithfulMemberEntity selfIndulgentNeglectAct unsubmittedCharismAct) := by
  have hp := hB.peopleOfGod
  have hb := hB.bodyOfChrist
  have ht := hB.templeOfSpirit
  have hCov := hp.covenantalPeoplePreparationAndNewSpiritUnity
  have h782 := hp.sevenDistinctiveMarksOfPeopleOfGod
  have hMun := hp.participationInTriaMunera
  have hBap := hp.baptismalPriestlyConsecration
  have hPro := hp.propheticOfficeAndSensusFidei
  have hRoy := hp.royalOfficeServiceAndConscienceAltar
  have hInt := hb.intimateCommunionVineAndEucharist
  have hSpi := hb.spiritCommunicatedMysticalConstitution
  have hTri := hb.tripartiteBodyComparison
  have hSac := hb.sacramentalPaschalAndEucharisticUnion
  have hDiv := hb.diversityCharitableSolidarityOvercomingDivisions
  have hPre := hb.christPreeminentHeadAndPrinciple
  have hPas := hb.paschalConformationAndSufferingGlory
  have hChr := hb.christusTotusMysticalPersonWithoutPantheism
  have hBri := hb.bridegroomAndBridePersonalDistinctionInUnion
  have hSou := ht.spiritQuasiSoulAndLivingTemple
  have hVit := ht.vitalSavingActionAndCharismsInBody
  have hCha := ht.charismsOrderedToChurchAndWorldGood
  have hGra := ht.gratefulReceptionAndCharityMeasure
  have hDis := ht.mandatoryDiscernmentAndShepherdSubmission
  have hBapChar := valid_baptism_imprints_indelible_nonrepeatable_character
    hBap.2.2.1 hBap.2.2.2.1
  have hObjAuto : S.uncharitableAutonomousCharismAct.object.isIntrinsicallyDisordered = true := by
    rw [hGra.2.2.2.2.2.2]; exact hGra.2.2.2.2.1
  have hObjExt : S.extinguishingSpiritAct.object.isIntrinsicallyDisordered = true := by
    rw [hDis.2.2.2.2.2.2.2.2.2.2.2.2]; exact hDis.2.2.2.2.2.2.2.2.2.2.1
  have hNodesExact : S.clusterNodes = adjChurchBodyAndTempleNodes := hB.nodesMatchStructure
  exact
    { nodesExact := hNodesExact
      kernelCoherence :=
        ⟨hKernelAlign.1, hPre.2.2.1, hCov.2.2.2.2.2.2, hKernelAlign.2.1, hSou.2.2.2,
         hKernelAlign.2.2.2.2.1, hKernelAlign.2.2.1, hKernelAlign.2.2.2.1,
         hKernelAlign.2.2.2.2.2.1, hKernelAlign.2.2.2.2.2.2.1,
         hKernelAlign.2.2.2.2.2.2.2.1, hKernelAlign.2.2.2.2.2.2.2.2.1,
         hKernelAlign.2.2.2.2.2.2.2.2.2.1, hKernelAlign.2.2.2.2.2.2.2.2.2.2,
         hBap.2.2.2.2.2.2⟩
      peopleOfGodDoctrine :=
        ⟨hCov.1, hCov.2.1, hCov.2.2.1, hCov.2.2.2.1, hCov.2.2.2.2.1, hCov.2.2.2.2.2.1,
         (fun mk => by
           cases mk
           · exact ⟨h782.2.1, h782.1⟩
           · exact h782.2.2.1
           · exact h782.2.2.2.1
           · exact h782.2.2.2.2.1
           · exact h782.2.2.2.2.2.1
           · exact h782.2.2.2.2.2.2.1
           · exact h782.2.2.2.2.2.2.2.1),
         h782.1, h782.2.1, h782.2.2.1, h782.2.2.2.1, h782.2.2.2.2.1,
         h782.2.2.2.2.2.1, h782.2.2.2.2.2.2.1, h782.2.2.2.2.2.2.2.1,
         h782.2.2.2.2.2.2.2.2.1, h782.2.2.2.2.2.2.2.2.2.1,
         hBap.2.2.1, hBap.2.2.2.1, hBap.2.2.2.2.1, hBap.2.2.2.2.2.1,
         hBapChar.1, hBapChar.2.1, hBapChar.2.2,
         h782.2.2.2.2.2.2.2.2.2.2.2.2.1, hPeopleEnrich.1,
         h782.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h782.2.2.2.2.2.2.2.2.2.2.1, h782.2.2.2.2.2.2.2.2.2.2.2.1,
         h782.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         h782.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPeopleEnrich.2.1,
         h782.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hMun.1,
         (fun o => by
           cases o
           · exact hBap.1
           · exact hPro.1
           · exact hRoy.1),
         hMun.2.2.1, hMun.2.2.2.1, hMun.2.2.2.2.1, hMun.2.1, hMun.2.2.2.2.2,
         hBap.1, ⟨hBap.2.1, hRoy.2.2.1⟩,
         hPro.1, hPro.2.1, hPro.2.2,
         hRoy.1, hRoy.2.1, hRoy.2.2.2.1,
         hRoy.2.2.2.2.1, hPeopleEnrich.2.2.1, hRoy.2.2.2.2.2.1, hPeopleEnrich.2.2.2.1,
         hRoy.2.2.2.2.2.2.1, hPeopleEnrich.2.2.2.2.1, hRoy.2.2.2.2.2.2.2.1,
         hRoy.2.2.2.2.2.2.2.2,
         hPeopleEnrich.2.2.2.2.2.1, hPeopleEnrich.2.2.2.2.2.2⟩
      bodyOfChristDoctrine :=
        ⟨hInt.1, hInt.2.1, hInt.2.2.1, hInt.2.2.2.1, hInt.2.2.2.2.1,
         hInt.2.2.2.2.2.1, hInt.2.2.2.2.2.2,
         hSpi.1, hSpi.2.1, hSpi.2.2, hTri.1,
         (fun asp => hTri.2 (aspectAToB asp)),
         hSac.1, hSac.2.1, hDiv.1, hDiv.2.1, hDiv.2.2.1,
         hDiv.2.2.2.1, hBodyTempleEnrich.1, hDiv.2.2.2.2,
         hPre.1, hPre.2.1,
         by have hcan := hPre.2.2.1
            simp only [HypostaticUnion.isCanonical, Bool.and_eq_true] at hcan
            exact hcan.2,
         hPre.2.2.2, hPas.1, hPas.2, hb.headSuppliesGrowthGiftsAndMutualHelp,
         hChr.1, hBri.1, hBri.2.1, hChr.2.1, hChr.2.2.1, hBodyTempleEnrich.2.1,
         hChr.2.2.2, hBodyTempleEnrich.2.2.1, hBri.2.2.2.1, hBri.2.2.2.2⟩
      templeOfSpiritDoctrine :=
        ⟨hSou.1, hSou.2.2.1, hVit.1, hVit.2.1, hVit.2.2.1,
         fun _ => hVit.2.1,
         hVit.2.2.2.1, hVit.2.2.2.2.1, hVit.2.2.2.2.2,
         hCha.1, hCha.2.1, hCha.2.2,
         ⟨hGra.1, hGra.2.1⟩,
         fun c hc => ⟨hc, hGra.2.1, hDis.2.1⟩,
         ⟨hDis.1, hDis.2.1⟩, hDis.2.2.1,
         hDis.2.2.2.1, hDis.2.2.2.2.1, hDis.2.2.2.2.2.1,
         hBodyTempleEnrich.2.2.2.2.2.2.1, hBodyTempleEnrich.2.2.2.2.2.2.2,
         hDis.2.2.2.2.2.2.2.2.1, hDis.2.2.2.2.2.2.2.2.2.1,
         hGra.2.2.1, hBodyTempleEnrich.2.2.2.1, hGra.2.2.2.1,
         hGra.2.2.2.2.2.1, hObjAuto,
         hBodyTempleEnrich.2.2.2.2.1, hBodyTempleEnrich.2.2.2.2.2.1,
         hDis.2.2.2.2.2.2.2.2.2.2.2.1, hObjExt⟩ }

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `9` *In Brief* propositions (`CCC 802..810`)
between `CanonicalChurchBodyAndTempleModel` and `BlindA.Pillar1.ChurchBodyAndTemple`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief802 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief802 A) ∧
    (InBrief803 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief803 A) ∧
    (InBrief804 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief804 A) ∧
    (InBrief805 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief805 A) ∧
    (InBrief806 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief806 A) ∧
    (InBrief807 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief807 A) ∧
    (InBrief808 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief808 A) ∧
    (InBrief809 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief809 A) ∧
    (InBrief810 M ↔ FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief810 A) := by
  intro A
  have hc02 := body_directly_entails_inBrief802_core M hBody
  have hd03 := body_directly_entails_inBrief803 M hBody
  have hc04 := body_directly_entails_inBrief804_core M hBody
  have hc05 := body_directly_entails_inBrief805_core M hBody
  have hc06 := body_directly_entails_inBrief806_core M hBody
  have hc07 := body_directly_entails_inBrief807_core M hBody
  have hc08 := body_directly_entails_inBrief808_core M hBody
  have hd09 := body_directly_entails_inBrief809 M hBody
  have hc10 := body_directly_entails_inBrief810_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨rfl, h.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc02.1, hc02.2.1, hc02.2.2.1, hc02.2.2.2,
        h.christGaveHimselfToRedeemAndPurifyOwnPeople.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.body_directly_entails_inBrief803 A
    · intro _; exact hd03
  · constructor
    · intro h; exact ⟨⟨hc04.1, hc04.2.1, h.2.2.1, rfl, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc04.1, hc04.2.1, hc04.2.2.1, hc04.2.2.2.1, hc04.2.2.2.2.1, hc04.2.2.2.2.2,
        h.baptismalEntryAndUniversalOneFamilyCall.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, hc05.2.2.1, hc05.2.2.2.1, rfl, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc05.1, hc05.2.1, hc05.2.2.1, hc05.2.2.2.1, hc05.2.2.2.2.1, hc05.2.2.2.2.2,
        h.bodyEstablishedBySpiritSacramentsAboveAllEucharist.2.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, hc06.2.2.2.1, hc06.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc06.1, hc06.2.1, hc06.2.2.1, hc06.2.2.2.1, hc06.2.2.2.2.1, hc06.2.2.2.2.2,
        h.memberDiversityAndSolidarityWithSufferingPoorPersecuted.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, rfl, rfl, rfl, h.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc07.1, hc07.2.1, hc07.2.2.1, hc07.2.2.2.1, hc07.2.2.2.2.1, hc07.2.2.2.2.2,
        h.christHeadReciprocalIndwellingWithBody.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc08.1, hc08.2.1, hc08.2.2,
        h.bridePurifiedByBloodAndFruitfulMother.2.2.2.1,
        h.bridePurifiedByBloodAndFruitfulMother.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.body_directly_entails_inBrief809 A
    · intro _; exact hd09
  · constructor
    · intro ⟨h1, h2, h3, _, h5⟩
      have hTrEq : M.christology.trinity = M.trinity := hBody.kernelCoherence.1
      refine { universalChurchUnityFromTrinitarianUnity := ?_ }
      change (A.bodyOfChrist.christology.trinity.father ≠ A.bodyOfChrist.christology.trinity.son ∧
        A.bodyOfChrist.christology.trinity.son ≠ A.bodyOfChrist.christology.trinity.holySpirit ∧
        M.ecclesial.marks.isOne = true ∧
        M.cyprianLg4TrinitarianUnityGrounding)
      rw [show A.bodyOfChrist.christology.trinity = M.trinity from hTrEq]
      exact ⟨h1, h2, h3, h5⟩
    · intro h
      exact ⟨hc10.1, hc10.2.1, hc10.2.2.1, hc10.2.2.2,
        h.universalChurchUnityFromTrinitarianUnity.2.2.2⟩

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `9` *In Brief* propositions (`CCC 802..810`)
between `CanonicalChurchBodyAndTempleModel` and `BlindB.Pillar1.ChurchBodyAndTemple`.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    let S := toBlindBSystem M hBody
    (InBrief802 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief802 S) ∧
    (InBrief803 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief803 S) ∧
    (InBrief804 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief804 S) ∧
    (InBrief805 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief805 S) ∧
    (InBrief806 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief806 S) ∧
    (InBrief807 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief807 S) ∧
    (InBrief808 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief808 S) ∧
    (InBrief809 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief809 S) ∧
    (InBrief810 M ↔ FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief810 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc02 := body_directly_entails_inBrief802_core M hBody
  have hd03 := body_directly_entails_inBrief803 M hBody
  have hc04 := body_directly_entails_inBrief804_core M hBody
  have hc05 := body_directly_entails_inBrief805_core M hBody
  have hc06 := body_directly_entails_inBrief806_core M hBody
  have hc07 := body_directly_entails_inBrief807_core M hBody
  have hc08 := body_directly_entails_inBrief808_core M hBody
  have hd09 := body_directly_entails_inBrief809 M hBody
  have hc10 := body_directly_entails_inBrief810_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro ⟨hSav, hAcq, hCov, hKing, hTit⟩
      exact ⟨hKing, hSav, hAcq, hCov, hTit⟩
    · intro ⟨_, _, _, _, hTit⟩
      exact ⟨hc02.1, hc02.2.1, hc02.2.2.1, hc02.2.2.2, hTit⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.body_entails_inBrief_803 S hBB
    · intro _; exact hd03
  · constructor
    · intro ⟨hSac, hVal, hMk, hReb, hPri, hAcc, hFam⟩
      exact ⟨⟨hMk, hReb⟩, hPri, hSac, hVal, hAcc, hFam⟩
    · intro ⟨_, _, _, _, _, hFam⟩
      exact ⟨hc04.1, hc04.2.1, hc04.2.2.1, hc04.2.2.2.1, hc04.2.2.2.2.1, hc04.2.2.2.2.2, hFam⟩
  · constructor
    · intro ⟨hAsc, hNat, hSac, hVal, hBapEuc, hKing, hPreem⟩
      exact ⟨hNat, hBapEuc, hAsc, hSac, hVal, hKing, hPreem⟩
    · intro ⟨_, _, _, _, _, _, hPreem⟩
      exact ⟨hc05.1, hc05.2.1, hc05.2.2.1, hc05.2.2.2.1, hc05.2.2.2.2.1, hc05.2.2.2.2.2, hPreem⟩
  · constructor
    · intro ⟨hAsp, hDiv, hMut, hSol, hRoy, hServ, hPers⟩
      exact ⟨⟨hAsp, hDiv⟩, ⟨hMut, hSol⟩, ⟨hServ, hRoy⟩, hPers⟩
    · intro ⟨_, _, _, hPers⟩
      exact ⟨hc06.1, hc06.2.1, hc06.2.2.1, hc06.2.2.2.1, hc06.2.2.2.2.1, hc06.2.2.2.2.2, hPers⟩
  · constructor
    · intro ⟨hAsp, hHead, hComp, hVine, hGrow, hTot, hRecip⟩
      exact ⟨⟨hAsp, hHead⟩, hComp, hVine, hGrow, hTot, hRecip⟩
    · intro ⟨_, _, _, _, _, hRecip⟩
      exact ⟨hc07.1, hc07.2.1, hc07.2.2.1, hc07.2.2.2.1, hc07.2.2.2.2.1, hc07.2.2.2.2.2, hRecip⟩
  · constructor
    · intro ⟨hAsp, hCov, hNe, hBld, hMat⟩
      exact ⟨⟨hAsp, hCov⟩, hNe, hBld, hMat⟩
    · intro ⟨_, _, hBld, hMat⟩
      exact ⟨hc08.1, hc08.2.1, hc08.2.2, hBld, hMat⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.body_entails_inBrief_809 S hBB
    · intro _; exact hd09
  · constructor
    · intro ⟨hFS, hSH, hOne, hJG, hCyp⟩
      exact ⟨hJG, hFS, hSH, hOne, hCyp⟩
    · intro ⟨_, _, _, _, hCyp⟩
      exact ⟨hc10.1, hc10.2.1, hc10.2.2.1, hc10.2.2.2, hCyp⟩

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Unconditional transitive `BlindA ↔ BlindB` equivalence across all `9` *In Brief*
propositions (`CCC 802..810`) mediated by `CanonicalChurchBodyAndTempleModel`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalChurchBodyAndTempleModel) (hBody : CanonicalChurchBodyAndTempleBody M) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief802 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief802 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief803 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief803 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief804 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief804 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief805 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief805 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief806 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief806 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief807 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief807 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief808 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief808 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief809 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief809 S) ∧
    (FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.InBrief810 A ↔
      FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.InBrief810 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.2.2.symm.trans hB.2.2.2.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple
