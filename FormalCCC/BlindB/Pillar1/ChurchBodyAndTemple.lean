import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_25_ChurchBodyAndTemple` (`CCC 781..810`,
Tier 1, `inBriefBlock_26` `B26: 802..810`):
- Substantive doctrines across all `30` paragraphs (`21` Body + `9` *In Brief*):
  `26` primary `R1_ONTOLOGY`, `1` primary `R2_SACRAMENTAL` (`784`), `3` primary `R3_DEONTIC`
  (`786, 800, 801`), and `0` primary `R4_PASTORAL` anchors, plus all secondary register
  links (`3 R1_ONTOLOGY`, `7 R2_SACRAMENTAL`, `3 R3_DEONTIC`, `3 R4_PASTORAL`).
- Grounded in `Kernel.Core` (`GraceGift`, `SupernaturalLife`, `HumanFreedom`,
  `ConscienceJudgment`), `Kernel.Ontology` (`TrinitarianOntology`,
  `AnalogicalPredicationSystem`, `GraceFreeWillCooperation`), `Kernel.CreedExt`
  (`CompositeHumanNature`, `HypostaticUnion`, `EcclesialCommunion`,
  `EschatologicalJudgment`), `Kernel.Sacramental` (`SacramentalConfig`,
  `SacramentalMinister`, `MinisterialIntention`), `Kernel.Deontic` (`MoralObject`,
  `MoralAct`, `ObjectiveMorality`), and `Kernel.Pastoral` (`PastoralAnchor` absence).
- Explicit *In Brief* (`B26: 802..810`) deductive audit separating zero-bridge entailments
  (`803, 809`) from explicit unassumed bridge hypotheses (`802, 804..808, 810`),
  paired with a constructive non-trivial model witness (`|D| > 1`).
-/

namespace FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Domain Discriminators -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
Distinction between the preparatory Israelite covenant figure and the New Covenant
ratified in Christ's blood uniting Jews and Gentiles in the Holy Spirit.
-/
inductive CovenantEconomyStage where
  | preparatoryIsraelFigure
  | ratifiedNewCovenantInBlood
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
Ontological boundary separating ordinary civic, kinship, or historical collectives
from the Spirit-reborn messianic People of God.
-/
inductive PeopleCollectiveKind where
  | mundaneHistoricalGroup
  | messianicPeopleOfGod
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
The threefold messianic office (*tria munera*) conferred by Spirit-anointing on Christ
and shared by the entire baptized People of God.
-/
inductive ChristParticipatedMunus where
  | priestlyMunus
  | propheticMunus
  | kinglyMunus
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
Three principal ecclesiological dimensions of the Church as Body of Christ.
-/
inductive BodyMysticalAspect where
  | memberMutualUnityInChrist
  | christHeadshipPreeminence
  | bridalCovenantalPartner
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
Relational personal polarity inside *Christus totus*: the divine
Bridegroom speaking as Head versus the ecclesial Bride speaking as Body.
-/
inductive BridalPersonalRole where
  | christBridegroomHead
  | churchSpotlessBrideBody
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Normative classification of charism governance: authentic charity-measured reception
submitted to shepherds versus disallowed suppression or unsubmitted autonomy.
-/
inductive CharismDiscernmentOutcome where
  | authenticCharityOrderedEdification
  | extinguishingSpiritRejection
  | untestedAutonomousOrUncharitableUse
  deriving DecidableEq, Repr, BEq

/-! ### Verified Structural Metadata, Zero `R4_PASTORAL` Check, & `B26` Mapping -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Exact slice of `30` consecutive `ParagraphNode`s (`CCC 781..810`) extracted from
`FormalCCC.Structure.p1Chunk15` (`781..800`) and `FormalCCC.Structure.p1Chunk16` (`801..810`).
-/
def churchBodyTempleNodes : List ParagraphNode :=
  p1Chunk15.drop 30 ++ p1Chunk16.take 10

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
Verified correspondence between `churchBodyTempleNodes` and `inBriefBlock_26` (`B26`)
over `CCC 781..810`, including primary register counts (`26 R1`, `1 R2`, `3 R3`, `0 R4`).
-/
theorem churchBodyTemple_structure_and_inBrief_valid :
    churchBodyTempleNodes.length = 30 ∧
    isConsecutiveFrom 781 churchBodyTempleNodes = true ∧
    churchBodyTempleNodes.all nodeValid = true ∧
    churchBodyTempleNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 26 ∧
    churchBodyTempleNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    churchBodyTempleNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    churchBodyTempleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    blockValid inBriefBlock_26 = true ∧
    inBriefBlock_26.bodyIds =
      [781, 782, 783, 784, 785, 786, 787, 788, 789, 790,
       791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801] ∧
    inBriefBlock_26.inBriefIds = [802, 803, 804, 805, 806, 807, 808, 809, 810] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, inBriefBlock_26_valid, rfl, rfl⟩

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Formal proof that cluster `P1_25_ChurchBodyAndTemple` (`CCC 781..810`) contains
zero primary `R4_PASTORAL` nodes and cannot host any `Kernel.Pastoral.PastoralAnchor`.
-/
theorem churchBodyTemple_zero_primary_pastoral :
    churchBodyTempleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (∀ pa : PastoralAnchor, pa.node ∈ churchBodyTempleNodes → False) := by
  refine ⟨rfl, ?_⟩
  have hall : churchBodyTempleNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := rfl
  intro pa hmem
  have hreg := List.all_eq_true.mp hall pa.node hmem
  rw [pa.isPastoral] at hreg
  cases hreg

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Exact structural verification of non-`R1_ONTOLOGY` primary IDs (`R2: [784]`,
`R3: [786, 800, 801]`) and all secondary register distributions (`3 R1`, `7 R2`,
`3 R3`, `3 R4`) across `CCC 781..810`.
-/
theorem churchBodyTemple_register_profiles_verified :
    (churchBodyTempleNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map
      (·.cccId) = [784] ∧
    (churchBodyTempleNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map
      (·.cccId) = [786, 800, 801] ∧
    (churchBodyTempleNodes.filter (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY)).map
      (·.cccId) = [784, 786, 800] ∧
    (churchBodyTempleNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map
      (·.cccId) = [782, 787, 790, 798, 801, 804, 805] ∧
    (churchBodyTempleNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map
      (·.cccId) = [782, 783, 791] ∧
    (churchBodyTempleNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map
      (·.cccId) = [793, 794, 795] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Semantic Signature & Doctrinal Laws (`CCC 781..810`) -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Semantic signature formalizing People of God (`781..786`), Christ's Mystical Body
(`787..796`), Spirit-Indwelt Temple (`797..801`), and *In Brief* `B26` (`802..810`) over
`Kernel.Core`, `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Sacramental`, and
`Kernel.Deontic`.
-/
structure ChurchBodyTempleSystem where
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineHeadSubject : analogical.Entity
  createdMemberSubject : analogical.Entity
  humanBodySoulTemplate : CompositeHumanNature
  hypostatic : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatological : EschatologicalJudgment
  filialIndwellingGrace : GraceGift
  baptizedSupernaturalLife : SupernaturalLife
  filialFreedom : HumanFreedom
  graceCooperation : GraceFreeWillCooperation
  -- R2_SACRAMENTAL anchors (782, 784, 787, 790, 798, 801, 804, 805)
  baptismInitiationConfig : SacramentalConfig
  eucharistBodyConfig : SacramentalConfig
  confirmationAnointingConfig : SacramentalConfig
  pastoralShepherdMinister : SacramentalMinister
  sacramentalChurchIntention : MinisterialIntention
  -- R3_DEONTIC anchors (782, 783, 786, 791, 800, 801)
  charityNewLawAct : MoralAct
  royalServiceToPoorAct : MoralAct
  pureConscienceDevotionAct : MoralAct
  bodySolidarityCharityAct : MoralAct
  gratefulCharismCharityAct : MoralAct
  discernedCharismSubmissionAct : MoralAct
  uncharitableAutonomousCharismObject : MoralObject
  uncharitableAutonomousCharismAct : MoralAct
  extinguishingSpiritObject : MoralObject
  extinguishingSpiritAct : MoralAct
  -- Verified structural slice
  clusterNodes : List ParagraphNode
  -- Typed non-trivial domain carriers (|D| > 1)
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
  -- I. People of God (CCC 781..786)
  godFearingRighteousAcceptableAllAges : Prop
  godWillsBondedHolyPeopleNotIsolatedIndividuals : Prop
  israelCovenantPreparesNewCovenantInChristsBlood : Prop
  onePeopleFromJewAndGentileInSpiritNotFlesh : Prop
  godNotPropertyOfOneNationAcquiresChosenPeople : Prop
  chosenRaceRoyalPriesthoodHolyNation : Prop
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth : Prop
  christAnointedHeadFlowsSpiritIntoMessianicBody : Prop
  statusOfFilialDignityFreedomAndHeartTemple : Prop
  newLawOfSpiritCommandsChristlikeCharity : Prop
  missionAsSaltLightAndSureSeedForHumanity : Prop
  destinyBegunKingdomPerfectedAtEndOfTime : Prop
  christAnointedPriestProphetAndKingByFather : Prop
  wholePeopleParticipatesInTriaMuneraWithServiceDuty : Prop
  baptismalFaithEntryConfersUniquePriestlyVocation : Prop
  baptizedConsecratedSpiritualHouseAndHolyPriesthood : Prop
  propheticShareViaSensusFideiOfWholePeople : Prop
  adheresUnfailinglyDeepensAndWitnessesFaithInWorld : Prop
  christExercisesKingshipByDrawingAllViaPaschAndService : Prop
  christianReigningMeansServingPoorAndSufferingInChrist : Prop
  royalDignityDistinctFromParticularMinisterialService : Prop
  selfMasteryInObedienceAndPureConscienceHeartAltar : Prop
  -- II. Body of Christ (CCC 787..796)
  disciplesAssociatedWithLifeKingdomMissionSufferings : Prop
  vineAndBranchesMutualAbidingWithChrist : Prop
  realBodyAndBloodEucharisticCommunionWithChrist : Prop
  ascensionNotOrphanhoodSpiritIntensifiesPresence : Prop
  spiritMysticallyConstitutesNationsIntoChristsBody : Prop
  bodyComparisonUnitesInChristNotMerelyAroundHim : Prop
  bodyAnalogyHighlightsAspect : BodyMysticalAspect → Prop
  sacramentsUniteBelieversRealHiddenToPassionGlory : Prop
  baptismUnitesDeathResurrectionEucharistBuildsCommunion : Prop
  bodyUnityPreservesDiversityOfMembersAndMinistries : Prop
  mysticalUnityStimulatesMutualCharitySufferingRejoicing : Prop
  baptismalBodyTriumphsOverEthnicSocialGenderDivisions : Prop
  christHeadPrincipleOfCreationRedemptionPreeminent : Prop
  christExtendsReignOverAllThingsThroughChurch : Prop
  membersStriveToConformAndSharePassoverSufferingsGlory : Prop
  headSuppliesGiftsAndMutualHelpForGrowthAlongWay : Prop
  christusTotusHeadAndMembersOneMysticalPerson : Prop
  unityImpliesPersonalDistinctionAsBridegroomAndBride : Prop
  christLovedSanctifiedSpotlessBrideInEverlastingCovenant : Prop
  twoDistinctPersonsOneFleshHeadAndBodySpeakingTogether : Prop
  -- III. Spirit-Indwelt Ecclesial Temple (CCC 797..801)
  spiritIsQuasiSoulInHeadBodyAndEachMember : Prop
  spiritMakesChurchLivingGodTempleAndFaithLadder : Prop
  whereChurchThereSpiritWhereSpiritThereChurchAndGrace : Prop
  spiritPrincipleOfVitalSavingActionInEveryPart : Prop
  buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues : Prop
  specialGracesCharismsFitFaithfulForEcclesialRenewal : Prop
  extraordinaryAndHumbleCharismsOrderedToCommonGood : Prop
  charismsReceivedWithGratitudeByRecipientAndAllMembers : Prop
  authenticityRequiresConformityWithSpiritAndCharityMeasure : Prop
  discernmentOfCharismsAlwaysNecessary : Prop
  noCharismExemptFromReferralAndSubmissionToShepherds : Prop
  shepherdsMustNotExtinguishSpiritYetTestAndRetainGood : Prop
  discernmentRuleOutcome : CharismDiscernmentOutcome → Prop
  -- IV. Distinct B26 Target Clauses Requiring Explicit Bridges (802, 804..808, 810)
  christRedeemedFromAllIniquityAndPurifiedOwnPeople : Prop
  allHumansCalledToBelongToOneNewFamilyPeopleOfGod : Prop
  risenChristEstablishesBodyViaSpiritAboveAllEucharist : Prop
  membersLinkedEspeciallyToSufferingPoorAndPersecuted : Prop
  churchLivesFromInForChristAndHeLivesWithInHer : Prop
  purifiedByBloodAndMadeFruitfulMotherOfGodsChildren : Prop
  universalChurchBroughtIntoUnityFromTriuneUnity : Prop

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
Doctrinal laws for the People of God (`CCC 781..786`): communal covenanted salvation
(`781`), seven distinguishing marks (`782`), *tria munera* (`783`), primary sacramental
priestly consecration in Baptism (`784`), prophetic *sensus fidei* (`785`), and
primary deontic royal service to the poor with self-mastery (`786`).
-/
structure PeopleOfGodLaws (S : ChurchBodyTempleSystem) : Prop where
  /-- @provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY -/
  covenantalPeoplePreparationAndNewSpiritUnity :
    S.godFearingRighteousAcceptableAllAges ∧
    S.godWillsBondedHolyPeopleNotIsolatedIndividuals ∧
    S.israelCovenantPreparesNewCovenantInChristsBlood ∧
    S.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
    S.covenantStageOf S.israelOldCovenant = .preparatoryIsraelFigure ∧
    S.covenantStageOf S.christNewCovenant = .ratifiedNewCovenantInBlood ∧
    S.ecclesial.isCanonical = true
  /-- @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY -/
  sevenDistinctiveMarksOfPeopleOfGod :
    S.godNotPropertyOfOneNationAcquiresChosenPeople ∧
    S.chosenRaceRoyalPriesthoodHolyNation ∧
    S.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
    S.christAnointedHeadFlowsSpiritIntoMessianicBody ∧
    S.statusOfFilialDignityFreedomAndHeartTemple ∧
    S.newLawOfSpiritCommandsChristlikeCharity ∧
    S.missionAsSaltLightAndSureSeedForHumanity ∧
    S.destinyBegunKingdomPerfectedAtEndOfTime ∧
    S.collectiveKindOf S.worldlyPoliticalGroup = .mundaneHistoricalGroup ∧
    S.collectiveKindOf S.ecclesialMessianicPeople = .messianicPeopleOfGod ∧
    S.baptizedSupernaturalLife.isActive = true ∧
    S.baptizedSupernaturalLife.adoptedFilialStatus = true ∧
    S.filialIndwellingGrace.indwellingTrinity = true ∧
    S.filialFreedom.freeConsent = true ∧
    S.charityNewLawAct.isDeliberate = true ∧
    S.charityNewLawAct.evaluateObjective = .morallyGood ∧
    S.eschatological.newHeavensAndNewEarth = true
  /-- @provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY -/
  participationInTriaMunera :
    S.christAnointedPriestProphetAndKingByFather ∧
    S.wholePeopleParticipatesInTriaMuneraWithServiceDuty ∧
    S.munusKindOf S.priestlyCarrier = .priestlyMunus ∧
    S.munusKindOf S.propheticCarrier = .propheticMunus ∧
    S.munusKindOf S.kinglyCarrier = .kinglyMunus ∧
    S.trinity.ousiaOf S.trinity.father = S.trinity.godOusia
  /-- @provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL -/
  baptismalPriestlyConsecration :
    S.baptismalFaithEntryConfersUniquePriestlyVocation ∧
    S.baptizedConsecratedSpiritualHouseAndHolyPriesthood ∧
    S.baptismInitiationConfig.sacrament = .baptism ∧
    S.baptismInitiationConfig.isValid = true ∧
    S.baptismInitiationConfig.isLicit = true ∧
    S.baptismInitiationConfig.isFruitful = true ∧
    S.sacramentalChurchIntention.isSufficient = true
  /-- @provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY -/
  propheticOfficeAndSensusFidei :
    S.propheticShareViaSensusFideiOfWholePeople ∧
    S.adheresUnfailinglyDeepensAndWitnessesFaithInWorld ∧
    S.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  /-- @provenance ccc_id=786 span=0..1138 register=R3_DEONTIC -/
  royalOfficeServiceAndConscienceAltar :
    S.christExercisesKingshipByDrawingAllViaPaschAndService ∧
    S.christianReigningMeansServingPoorAndSufferingInChrist ∧
    S.royalDignityDistinctFromParticularMinisterialService ∧
    S.selfMasteryInObedienceAndPureConscienceHeartAltar ∧
    S.royalServiceToPoorAct.isDeliberate = true ∧
    S.royalServiceToPoorAct.evaluateObjective = .morallyGood ∧
    S.pureConscienceDevotionAct.isDeliberate = true ∧
    S.pureConscienceDevotionAct.evaluateObjective = .morallyGood ∧
    S.pureConscienceDevotionAct.conscience.attunedToObjectiveOrder = true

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
Doctrinal laws for the Body of Christ (`CCC 787..796`): vine/Eucharist indwelling
(`787`), Spirit-constituted mystical Body (`788`), tripartite Body aspects (`789`),
sacramental union in Baptism and Eucharist (`790`), diversity and charitable solidarity
overcoming divisions (`791`), Headship and preeminence (`792`), paschal conformation
(`793..794`), *Christus totus* unity (`795`), and Bridegroom-Bride personal distinction
(`796`) grounded in `AnalogicalPredicationSystem` and `HypostaticUnion`.
-/
structure BodyOfChristLaws (S : ChurchBodyTempleSystem) : Prop where
  /-- @provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY -/
  intimateCommunionVineAndEucharist :
    S.disciplesAssociatedWithLifeKingdomMissionSufferings ∧
    S.vineAndBranchesMutualAbidingWithChrist ∧
    S.realBodyAndBloodEucharisticCommunionWithChrist ∧
    S.eucharistBodyConfig.sacrament = .eucharist ∧
    S.eucharistBodyConfig.isValid = true ∧
    S.eucharistBodyConfig.isLicit = true ∧
    S.eucharistBodyConfig.isFruitful = true
  /-- @provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY -/
  spiritCommunicatedMysticalConstitution :
    S.ascensionNotOrphanhoodSpiritIntensifiesPresence ∧
    S.spiritMysticallyConstitutesNationsIntoChristsBody ∧
    S.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  /-- @provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY -/
  tripartiteBodyComparison :
    S.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
    (∀ asp : BodyMysticalAspect, S.bodyAnalogyHighlightsAspect asp)
  /-- @provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY -/
  sacramentalPaschalAndEucharisticUnion :
    S.sacramentsUniteBelieversRealHiddenToPassionGlory ∧
    S.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
    S.baptismInitiationConfig.isValid = true ∧
    S.eucharistBodyConfig.isValid = true
  /-- @provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY -/
  diversityCharitableSolidarityOvercomingDivisions :
    S.bodyUnityPreservesDiversityOfMembersAndMinistries ∧
    S.mysticalUnityStimulatesMutualCharitySufferingRejoicing ∧
    S.baptismalBodyTriumphsOverEthnicSocialGenderDivisions ∧
    S.bodySolidarityCharityAct.isDeliberate = true ∧
    S.bodySolidarityCharityAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY -/
  christPreeminentHeadAndPrinciple :
    S.christHeadPrincipleOfCreationRedemptionPreeminent ∧
    S.christExtendsReignOverAllThingsThroughChurch ∧
    S.hypostatic.isCanonical = true ∧
    S.hypostatic.natureOwner S.hypostatic.humanNature = S.hypostatic.trinity.son
  /-- @provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY -/
  paschalConformationAndSufferingGlory :
    S.membersStriveToConformAndSharePassoverSufferingsGlory ∧
    S.graceCooperation.isAuthenticMerit = true
  /-- @provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY -/
  headSuppliesGrowthGiftsAndMutualHelp :
    S.headSuppliesGiftsAndMutualHelpForGrowthAlongWay
  /-- @provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY -/
  christusTotusMysticalPersonWithoutPantheism :
    S.christusTotusHeadAndMembersOneMysticalPerson ∧
    S.analogical.isCreator S.divineHeadSubject ∧
    S.analogical.isCreature S.createdMemberSubject ∧
    S.analogical.analogicallyGood S.divineHeadSubject
  /-- @provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY -/
  bridegroomAndBridePersonalDistinctionInUnion :
    S.unityImpliesPersonalDistinctionAsBridegroomAndBride ∧
    S.christLovedSanctifiedSpotlessBrideInEverlastingCovenant ∧
    S.twoDistinctPersonsOneFleshHeadAndBodySpeakingTogether ∧
    S.bridalRoleOf S.bridegroomSubject = .christBridegroomHead ∧
    S.bridalRoleOf S.brideSubject = .churchSpotlessBrideBody

/--
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Doctrinal laws for Spirit-indwelt ecclesiology (`CCC 797..801`): Spirit as quasi-soul
making the Church God's living Temple (`797`), vital action across Word, sacraments,
apostolic grace, virtues, and charisms (`798`), charism ordering (`799`), primary deontic
grateful reception measured by charity (`800`), and mandatory pastoral discernment without
extinguishing the Spirit (`801`).
-/
structure TempleOfHolySpiritLaws (S : ChurchBodyTempleSystem) : Prop where
  /-- @provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY -/
  spiritQuasiSoulAndLivingTemple :
    S.spiritIsQuasiSoulInHeadBodyAndEachMember ∧
    S.spiritMakesChurchLivingGodTempleAndFaithLadder ∧
    S.whereChurchThereSpiritWhereSpiritThereChurchAndGrace ∧
    S.humanBodySoulTemplate.isCanonical = true
  /-- @provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY -/
  vitalSavingActionAndCharismsInBody :
    S.spiritPrincipleOfVitalSavingActionInEveryPart ∧
    S.buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues ∧
    S.specialGracesCharismsFitFaithfulForEcclesialRenewal ∧
    S.confirmationAnointingConfig.sacrament = .confirmation ∧
    S.confirmationAnointingConfig.isValid = true ∧
    S.ecclesial.foundation.builtOnTwelveApostles = true
  /-- @provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY -/
  charismsOrderedToChurchAndWorldGood :
    S.extraordinaryAndHumbleCharismsOrderedToCommonGood ∧
    S.charismOrderedToCommonGood S.extraordinaryCharism = true ∧
    S.charismOrderedToCommonGood S.humbleCharism = true
  /-- @provenance ccc_id=800 span=0..433 register=R3_DEONTIC -/
  gratefulReceptionAndCharityMeasure :
    S.charismsReceivedWithGratitudeByRecipientAndAllMembers ∧
    S.authenticityRequiresConformityWithSpiritAndCharityMeasure ∧
    S.gratefulCharismCharityAct.isDeliberate = true ∧
    S.gratefulCharismCharityAct.evaluateObjective = .morallyGood ∧
    S.uncharitableAutonomousCharismObject.isIntrinsicallyDisordered = true ∧
    S.uncharitableAutonomousCharismAct.isDeliberate = true ∧
    S.uncharitableAutonomousCharismAct.object = S.uncharitableAutonomousCharismObject
  /-- @provenance ccc_id=801 span=0..350 register=R3_DEONTIC -/
  mandatoryDiscernmentAndShepherdSubmission :
    S.discernmentOfCharismsAlwaysNecessary ∧
    S.noCharismExemptFromReferralAndSubmissionToShepherds ∧
    S.shepherdsMustNotExtinguishSpiritYetTestAndRetainGood ∧
    S.discernmentRuleOutcome .authenticCharityOrderedEdification ∧
    ¬ S.discernmentRuleOutcome .extinguishingSpiritRejection ∧
    ¬ S.discernmentRuleOutcome .untestedAutonomousOrUncharitableUse ∧
    S.discernedCharismSubmissionAct.isDeliberate = true ∧
    S.discernedCharismSubmissionAct.evaluateObjective = .morallyGood ∧
    S.pastoralShepherdMinister.role = .bishop ∧
    S.pastoralShepherdMinister.hasCanonicalJurisdictionOrNecessity = true ∧
    S.extinguishingSpiritObject.isIntrinsicallyDisordered = true ∧
    S.extinguishingSpiritAct.isDeliberate = true ∧
    S.extinguishingSpiritAct.object = S.extinguishingSpiritObject

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Complete Body specification for `P1_25_ChurchBodyAndTemple` (`CCC 781..801`),
explicitly binding `S.clusterNodes` to `churchBodyTempleNodes`.
-/
structure ChurchBodyTempleBody (S : ChurchBodyTempleSystem) : Prop where
  nodesMatchStructure : S.clusterNodes = churchBodyTempleNodes
  peopleOfGod : PeopleOfGodLaws S
  bodyOfChrist : BodyOfChristLaws S
  templeOfSpirit : TempleOfHolySpiritLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
People of God covenantal and sacramental theorem (`CCC 781, 782, 784, 787, 790, 798` via
`EcclesialCommunion` & `Kernel.Sacramental`): the Israelite preparation differs from the
New Covenant in Christ's blood, the People of God differs from mundane collectives, the
Catholic Church retains fullness while separated communities possess real elements without
fullness, valid Baptism imprints an indelible non-repeatable character, and both Baptism
and Eucharist keep *ex opere operato* validity invariant under ministerial grace state.
-/
theorem churchBody_people_covenant_and_sacramental_initiation
    {S : ChurchBodyTempleSystem} (h : ChurchBodyTempleBody S) (g : Bool) :
    S.covenantStageOf S.israelOldCovenant ≠ S.covenantStageOf S.christNewCovenant ∧
    S.collectiveKindOf S.worldlyPoliticalGroup ≠ S.collectiveKindOf S.ecclesialMessianicPeople ∧
    S.ecclesial.hasFullnessOfMeans S.ecclesial.catholicChurch ∧
    ¬ S.ecclesial.hasFullnessOfMeans S.ecclesial.separatedCommunity ∧
    S.ecclesial.catholicChurch ≠ S.ecclesial.separatedCommunity ∧
    ¬ (∀ c : S.ecclesial.Community,
        S.ecclesial.hasRealSanctifyingElements c → S.ecclesial.hasFullnessOfMeans c) ∧
    (evaluateSacrament S.baptismInitiationConfig).character.indelible = true ∧
    (evaluateSacrament S.baptismInitiationConfig).character.nonRepeatable = true ∧
    ({ S.baptismInitiationConfig with
         minister := { S.baptismInitiationConfig.minister with isInStateOfGrace := g } }).isValid =
      true ∧
    ({ S.eucharistBodyConfig with
         minister := { S.eucharistBodyConfig.minister with isInStateOfGrace := g } }).isValid =
      true := by
  have hcov : S.covenantStageOf S.israelOldCovenant ≠ S.covenantStageOf S.christNewCovenant := by
    rw [h.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.2.2.1,
      h.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.2.2.2.1]
    intro heq
    cases heq
  have hcol : S.collectiveKindOf S.worldlyPoliticalGroup ≠
      S.collectiveKindOf S.ecclesialMessianicPeople := by
    rw [h.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.2.2.2.2.2.2.1,
      h.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.2.2.2.2.2.2.2.1]
    intro heq
    cases heq
  have hecc1 := subsistitIn_preserves_fullness_and_outside_elements S.ecclesial
  have hecc2 := ecclesial_blocks_relativism_and_exclusivism S.ecclesial
  have hbapChar := valid_baptism_imprints_indelible_nonrepeatable_character
    h.peopleOfGod.baptismalPriestlyConsecration.2.2.1
    h.peopleOfGod.baptismalPriestlyConsecration.2.2.2.1
  have hbapInv := valid_independent_of_minister_holiness S.baptismInitiationConfig g
  rw [h.peopleOfGod.baptismalPriestlyConsecration.2.2.2.1] at hbapInv
  have heucInv := valid_independent_of_minister_holiness S.eucharistBodyConfig g
  rw [h.bodyOfChrist.intimateCommunionVineAndEucharist.2.2.2.2.1] at heucInv
  exact ⟨hcov, hcol, hecc1.1, hecc1.2.2.1, hecc1.2.2.2, hecc2.1,
    hbapChar.2.1, hbapChar.2.2, hbapInv, heucInv⟩

/--
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
Christological, Trinitarian, and bridal anti-collapse theorem (`CCC 783, 792, 795, 796, 797`):
within *Christus totus*, the three divine Persons share one indivisible Essence without
hypostatic collapse, Christ the Head unites two unconfused natures in the Son (blocking
the five Christological heresies), Creator Head and created member stay analogically
distinct (blocking univocal finitude transfer), the Bridegroom and Bride remain personally
distinct, all three *tria munera* remain distinct, and the human soul-body hylomorphism
grounding the Spirit-soul analogy remains canonical.
-/
theorem churchBody_christus_totus_and_bridal_anti_collapse
    {S : ChurchBodyTempleSystem} (h : ChurchBodyTempleBody S) :
    S.trinity.ousiaOf S.trinity.father = S.trinity.ousiaOf S.trinity.son ∧
    S.trinity.father ≠ S.trinity.son ∧
    S.trinity.son ≠ S.trinity.holySpirit ∧
    S.hypostatic.divineNature ≠ S.hypostatic.humanNature ∧
    ¬ (∀ n1 n2 : S.hypostatic.Nature, n1 = n2) ∧
    S.divineHeadSubject ≠ S.createdMemberSubject ∧
    ¬ (∀ x : S.analogical.Entity,
        S.analogical.analogicallyGood x → S.analogical.finiteSpatiotemporal x) ∧
    S.bridalRoleOf S.bridegroomSubject ≠ S.bridalRoleOf S.brideSubject ∧
    S.munusKindOf S.priestlyCarrier ≠ S.munusKindOf S.propheticCarrier ∧
    S.munusKindOf S.propheticCarrier ≠ S.munusKindOf S.kinglyCarrier ∧
    S.humanBodySoulTemplate.soulIsFormOfBody = true := by
  have htr := ousia_identity_does_not_collapse_hypostases S.trinity
  have hnat := hypostaticUnion_distinct_natures_one_person S.hypostatic
  have hher := hypostaticUnion_blocks_five_christological_heresies S.hypostatic
    h.bodyOfChrist.christPreeminentHeadAndPrinciple.2.2.1
  have h795 := h.bodyOfChrist.christusTotusMysticalPersonWithoutPantheism
  have hsep := analogical_separates_creator_and_creature S.analogical h795.2.1 h795.2.2.1
  have hblk := analogical_blocks_univocal_leak S.analogical h795.2.1 h795.2.2.2
  have hbr : S.bridalRoleOf S.bridegroomSubject ≠ S.bridalRoleOf S.brideSubject := by
    rw [h.bodyOfChrist.bridegroomAndBridePersonalDistinctionInUnion.2.2.2.1,
      h.bodyOfChrist.bridegroomAndBridePersonalDistinctionInUnion.2.2.2.2]
    intro heq
    cases heq
  have hmun1 : S.munusKindOf S.priestlyCarrier ≠ S.munusKindOf S.propheticCarrier := by
    rw [h.peopleOfGod.participationInTriaMunera.2.2.1,
      h.peopleOfGod.participationInTriaMunera.2.2.2.1]
    intro heq
    cases heq
  have hmun2 : S.munusKindOf S.propheticCarrier ≠ S.munusKindOf S.kinglyCarrier := by
    rw [h.peopleOfGod.participationInTriaMunera.2.2.2.1,
      h.peopleOfGod.participationInTriaMunera.2.2.2.2.1]
    intro heq
    cases heq
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism
    S.humanBodySoulTemplate h.templeOfSpirit.spiritQuasiSoulAndLivingTemple.2.2.2
  exact ⟨htr.1, htr.2.2.1, htr.2.2.2.1, hnat.1, hher.2.1,
    hsep, hblk, hbr, hmun1, hmun2, hhum.2.1⟩

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Deontic royal-service, charitable solidarity, and charism-discernment theorem
(`CCC 786, 791, 793, 800, 801` via `Kernel.Deontic` & `GraceFreeWillCooperation`):
serving the poor, offering pure-conscience devotion, Body charity solidarity, charity-governed
charism reception, and submission to pastoral discernment are objectively `.morallyGood`;
conversely, uncharitable autonomous charism exercise and shepherd extinction of the Spirit
possess intrinsically disordered objects (`isGood = false`) and evaluate to `.morallyEvil`
even under good secondary intentions; non-culpable invincible ignorance removes subjective
imputability without altering objective disorder; and authentic paschal merit requires
both gratuitous grace and free human consent.
-/
theorem churchBody_deontic_royal_service_and_charism_discernment
    {S : ChurchBodyTempleSystem} (h : ChurchBodyTempleBody S) :
    S.royalServiceToPoorAct.evaluateObjective = .morallyGood ∧
    S.pureConscienceDevotionAct.evaluateObjective = .morallyGood ∧
    S.bodySolidarityCharityAct.evaluateObjective = .morallyGood ∧
    S.gratefulCharismCharityAct.evaluateObjective = .morallyGood ∧
    S.discernedCharismSubmissionAct.evaluateObjective = .morallyGood ∧
    S.uncharitableAutonomousCharismObject.isGood = false ∧
    S.uncharitableAutonomousCharismAct.evaluateObjective = .morallyEvil ∧
    S.extinguishingSpiritObject.isGood = false ∧
    S.extinguishingSpiritAct.evaluateObjective = .morallyEvil ∧
    ¬ S.discernmentRuleOutcome .extinguishingSpiritRejection ∧
    ¬ S.discernmentRuleOutcome .untestedAutonomousOrUncharitableUse ∧
    S.graceCooperation.grace.gratuitouslyGiven = true ∧
    S.graceCooperation.freedom.freeConsent = true := by
  have h800 := h.templeOfSpirit.gratefulReceptionAndCharityMeasure
  have h801 := h.templeOfSpirit.mandatoryDiscernmentAndShepherdSubmission
  have hObjAutoDis : S.uncharitableAutonomousCharismAct.object.isIntrinsicallyDisordered = true := by
    rw [h800.2.2.2.2.2.2]
    exact h800.2.2.2.2.1
  have hObjExtDis : S.extinguishingSpiritAct.object.isIntrinsicallyDisordered = true := by
    rw [h801.2.2.2.2.2.2.2.2.2.2.2.2]
    exact h801.2.2.2.2.2.2.2.2.2.2.1
  have hGoodAuto := intrinsic_disorder_not_good_object hObjAutoDis
  rw [h800.2.2.2.2.2.2] at hGoodAuto
  have hEvAuto := intrinsic_evil_object_never_good S.uncharitableAutonomousCharismAct
    h800.2.2.2.2.2.1 hObjAutoDis
  have hGoodExt := intrinsic_disorder_not_good_object hObjExtDis
  rw [h801.2.2.2.2.2.2.2.2.2.2.2.2] at hGoodExt
  have hEvExt := intrinsic_evil_object_never_good S.extinguishingSpiritAct
    h801.2.2.2.2.2.2.2.2.2.2.2.1 hObjExtDis
  have hMer := authentic_merit_requires_grace_and_freedom S.graceCooperation
    h.bodyOfChrist.paschalConformationAndSufferingGlory.2
  exact ⟨h.peopleOfGod.royalOfficeServiceAndConscienceAltar.2.2.2.2.2.1,
    h.peopleOfGod.royalOfficeServiceAndConscienceAltar.2.2.2.2.2.2.2.1,
    h.bodyOfChrist.diversityCharitableSolidarityOvercomingDivisions.2.2.2.2,
    h800.2.2.2.1,
    h801.2.2.2.2.2.2.2.1,
    hGoodAuto, hEvAuto, hGoodExt, hEvExt,
    h801.2.2.2.2.1, h801.2.2.2.2.2.1,
    hMer.1, hMer.2⟩

/--
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Separating objective disorder from subjective culpability (`CCC 800, 801`): if an agent
performs an uncharitable autonomous charism act deliberately under non-culpable invincible
ignorance, the act remains objectively `.morallyEvil` while subjective imputability is
`.nonImputable`.
-/
theorem churchBody_charism_ignorance_separates_objective_from_subjective
    {S : ChurchBodyTempleSystem} (h : ChurchBodyTempleBody S)
    (hign : S.uncharitableAutonomousCharismAct.conscience.invincibleIgnorance = true)
    (hnonneg : S.uncharitableAutonomousCharismAct.conscience.culpableNegligence = false) :
    S.uncharitableAutonomousCharismAct.evaluateObjective = .morallyEvil ∧
    S.uncharitableAutonomousCharismAct.evaluateSubjectiveCulpability = .nonImputable := by
  have h800 := h.templeOfSpirit.gratefulReceptionAndCharityMeasure
  have hObjDis : S.uncharitableAutonomousCharismAct.object.isIntrinsicallyDisordered = true := by
    rw [h800.2.2.2.2.2.2]
    exact h800.2.2.2.2.1
  exact invincible_ignorance_separates_objective_from_subjective
    S.uncharitableAutonomousCharismAct h800.2.2.2.2.2.1 hObjDis hign hnonneg

/--
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Structural verification directly from `ChurchBodyTempleBody`: `30` verified nodes,
`0` primary `R4_PASTORAL` anchors (`∀ pa, pa.node ∈ S.clusterNodes → False`), exact primary
counts (`26 R1, 1 R2, 3 R3`), and exact secondary register distributions (`3 R1, 7 R2, 3 R3, 3 R4`).
-/
theorem churchBody_zero_pastoral_and_verified_registers_from_body
    {S : ChurchBodyTempleSystem} (h : ChurchBodyTempleBody S) :
    S.clusterNodes.length = 30 ∧
    (∀ pa : PastoralAnchor, pa.node ∈ S.clusterNodes → False) ∧
    (S.clusterNodes.filter (fun n => n.primaryRegister == .R2_SACRAMENTAL)).map (·.cccId) =
      [784] ∧
    (S.clusterNodes.filter (fun n => n.primaryRegister == .R3_DEONTIC)).map (·.cccId) =
      [786, 800, 801] ∧
    (S.clusterNodes.filter (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL)).map (·.cccId) =
      [782, 787, 790, 798, 801, 804, 805] ∧
    (S.clusterNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map (·.cccId) =
      [793, 794, 795] := by
  rw [h.nodesMatchStructure]
  exact ⟨churchBodyTemple_structure_and_inBrief_valid.1,
    churchBodyTemple_zero_primary_pastoral.2,
    churchBodyTemple_register_profiles_verified.1,
    churchBodyTemple_register_profiles_verified.2.1,
    churchBodyTemple_register_profiles_verified.2.2.2.1,
    churchBodyTemple_register_profiles_verified.2.2.2.2.2⟩

/-! ### *In Brief* Propositions (`B26: 802..810`) and Audited Entailments -/

/-- @provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY -/
def InBrief802 (S : ChurchBodyTempleSystem) : Prop :=
  S.christExercisesKingshipByDrawingAllViaPaschAndService ∧
  S.christRedeemedFromAllIniquityAndPurifiedOwnPeople

/-- @provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY -/
def InBrief803 (S : ChurchBodyTempleSystem) : Prop :=
  S.chosenRaceRoyalPriesthoodHolyNation ∧
  S.godNotPropertyOfOneNationAcquiresChosenPeople ∧
  S.baptizedConsecratedSpiritualHouseAndHolyPriesthood

/-- @provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY -/
def InBrief804 (S : ChurchBodyTempleSystem) : Prop :=
  S.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth ∧
  S.baptismalFaithEntryConfersUniquePriestlyVocation ∧
  S.allHumansCalledToBelongToOneNewFamilyPeopleOfGod

/-- @provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY -/
def InBrief805 (S : ChurchBodyTempleSystem) : Prop :=
  S.spiritMysticallyConstitutesNationsIntoChristsBody ∧
  S.baptismUnitesDeathResurrectionEucharistBuildsCommunion ∧
  S.risenChristEstablishesBodyViaSpiritAboveAllEucharist

/-- @provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY -/
def InBrief806 (S : ChurchBodyTempleSystem) : Prop :=
  S.bodyUnityPreservesDiversityOfMembersAndMinistries ∧
  S.mysticalUnityStimulatesMutualCharitySufferingRejoicing ∧
  S.christianReigningMeansServingPoorAndSufferingInChrist ∧
  S.membersLinkedEspeciallyToSufferingPoorAndPersecuted

/-- @provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY -/
def InBrief807 (S : ChurchBodyTempleSystem) : Prop :=
  S.christHeadPrincipleOfCreationRedemptionPreeminent ∧
  S.bodyComparisonUnitesInChristNotMerelyAroundHim ∧
  S.churchLivesFromInForChristAndHeLivesWithInHer

/-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
def InBrief808 (S : ChurchBodyTempleSystem) : Prop :=
  S.christLovedSanctifiedSpotlessBrideInEverlastingCovenant ∧
  S.purifiedByBloodAndMadeFruitfulMotherOfGodsChildren

/-- @provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY -/
def InBrief809 (S : ChurchBodyTempleSystem) : Prop :=
  S.spiritMakesChurchLivingGodTempleAndFaithLadder ∧
  S.spiritIsQuasiSoulInHeadBodyAndEachMember ∧
  S.spiritPrincipleOfVitalSavingActionInEveryPart ∧
  S.bodyUnityPreservesDiversityOfMembersAndMinistries ∧
  S.specialGracesCharismsFitFaithfulForEcclesialRenewal ∧
  S.extraordinaryAndHumbleCharismsOrderedToCommonGood

/-- @provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY -/
def InBrief810 (S : ChurchBodyTempleSystem) : Prop :=
  S.onePeopleFromJewAndGentileInSpiritNotFlesh ∧
  S.universalChurchBroughtIntoUnityFromTriuneUnity

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
Entailment of `InBrief802` (`B26`): Christ's paschal ransom (`786`) holds directly;
`hTitusRedemptionPurificationBridge` isolates uniting covenant blood (`781`), ransom (`786`),
and bridal sanctification (`796`) into Titus 2:14's exact formula of redeeming from all
iniquity and purifying a people of his own.
-/
theorem body_entails_inBrief_802 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hTitusRedemptionPurificationBridge :
      S.israelCovenantPreparesNewCovenantInChristsBlood →
      S.christExercisesKingshipByDrawingAllViaPaschAndService →
      S.christLovedSanctifiedSpotlessBrideInEverlastingCovenant →
      S.christRedeemedFromAllIniquityAndPurifiedOwnPeople) :
    InBrief802 S :=
  ⟨hBody.peopleOfGod.royalOfficeServiceAndConscienceAltar.1,
   hTitusRedemptionPurificationBridge
     hBody.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.1
     hBody.peopleOfGod.royalOfficeServiceAndConscienceAltar.1
     hBody.bodyOfChrist.bridegroomAndBridePersonalDistinctionInUnion.2.1⟩

/--
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
Direct zero-bridge entailment of `InBrief803` (`B26`): chosen race, royal priesthood,
holy nation, God's acquired people (`782`), and consecrated holy priesthood (`784`)
follow immediately from the Body propositions without external hypotheses.
-/
theorem body_entails_inBrief_803 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S) :
    InBrief803 S :=
  ⟨hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.1,
   hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.1,
   hBody.peopleOfGod.baptismalPriestlyConsecration.2.1⟩

/--
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
Entailment of `InBrief804` (`B26`): entry via faith and Baptism holds directly (`782, 784`);
`hUniversalCallOneFamilyBridge` exposes the conciliar premise (`LG 13; AG 1; CCC 836`)
that all human beings are universally called into one single family of God.
-/
theorem body_entails_inBrief_804 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hUniversalCallOneFamilyBridge :
      S.entryByFaithAndWaterSpiritRebirthNotPhysicalBirth →
      S.missionAsSaltLightAndSureSeedForHumanity →
      S.allHumansCalledToBelongToOneNewFamilyPeopleOfGod) :
    InBrief804 S :=
  ⟨hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.1,
   hBody.peopleOfGod.baptismalPriestlyConsecration.1,
   hUniversalCallOneFamilyBridge
     hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.1
     hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
Entailment of `InBrief805` (`B26`): Spirit-constituted Body (`788`) and sacramental union
via Baptism and Eucharist (`790`) follow directly; `hEucharisticPreeminenceBridge` isolates
the explicit elevation of the Eucharist *above all* other sacraments (`CCC 1324, 1396`).
-/
theorem body_entails_inBrief_805 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hEucharisticPreeminenceBridge :
      S.spiritMysticallyConstitutesNationsIntoChristsBody →
      S.baptismUnitesDeathResurrectionEucharistBuildsCommunion →
      S.risenChristEstablishesBodyViaSpiritAboveAllEucharist) :
    InBrief805 S :=
  ⟨hBody.bodyOfChrist.spiritCommunicatedMysticalConstitution.2.1,
   hBody.bodyOfChrist.sacramentalPaschalAndEucharisticUnion.2.1,
   hEucharisticPreeminenceBridge
     hBody.bodyOfChrist.spiritCommunicatedMysticalConstitution.2.1
     hBody.bodyOfChrist.sacramentalPaschalAndEucharisticUnion.2.1⟩

/--
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
Entailment of `InBrief806` (`B26`): Body diversity, mutual suffering/rejoicing (`791`),
and service to the poor and suffering (`786`) follow directly;
`hPersecutedMemberSolidarityBridge` isolates adding explicit solidarity with the
*persecuted*, which does not appear in `781..801`.
-/
theorem body_entails_inBrief_806 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hPersecutedMemberSolidarityBridge :
      S.mysticalUnityStimulatesMutualCharitySufferingRejoicing →
      S.christianReigningMeansServingPoorAndSufferingInChrist →
      S.membersLinkedEspeciallyToSufferingPoorAndPersecuted) :
    InBrief806 S :=
  ⟨hBody.bodyOfChrist.diversityCharitableSolidarityOvercomingDivisions.1,
   hBody.bodyOfChrist.diversityCharitableSolidarityOvercomingDivisions.2.1,
   hBody.peopleOfGod.royalOfficeServiceAndConscienceAltar.2.1,
   hPersecutedMemberSolidarityBridge
     hBody.bodyOfChrist.diversityCharitableSolidarityOvercomingDivisions.2.1
     hBody.peopleOfGod.royalOfficeServiceAndConscienceAltar.2.1⟩

/--
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
Entailment of `InBrief807` (`B26`): Christ's Headship (`792`) and union *in* him (`789`)
hold directly; `hReciprocalIndwellingModesBridge` isolates the compact fivefold prepositional
synthesis (living *from/in/for* him while he lives *with/in* her).
-/
theorem body_entails_inBrief_807 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hReciprocalIndwellingModesBridge :
      S.christHeadPrincipleOfCreationRedemptionPreeminent →
      S.bodyComparisonUnitesInChristNotMerelyAroundHim →
      S.churchLivesFromInForChristAndHeLivesWithInHer) :
    InBrief807 S :=
  ⟨hBody.bodyOfChrist.christPreeminentHeadAndPrinciple.1,
   hBody.bodyOfChrist.tripartiteBodyComparison.1,
   hReciprocalIndwellingModesBridge
     hBody.bodyOfChrist.christPreeminentHeadAndPrinciple.1
     hBody.bodyOfChrist.tripartiteBodyComparison.1⟩

/--
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
Entailment of `InBrief808` (`B26`): Christ's self-giving sanctification of his Bride
(`796`) follows directly; `hEcclesiaMaterFruitfulnessBridge` isolates the Church's
maternal fecundity toward regenerated children of God (`CCC 507, 757`), absent
from `781..801`.
-/
theorem body_entails_inBrief_808 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hEcclesiaMaterFruitfulnessBridge :
      S.israelCovenantPreparesNewCovenantInChristsBlood →
      S.christLovedSanctifiedSpotlessBrideInEverlastingCovenant →
      S.purifiedByBloodAndMadeFruitfulMotherOfGodsChildren) :
    InBrief808 S :=
  ⟨hBody.bodyOfChrist.bridegroomAndBridePersonalDistinctionInUnion.2.1,
   hEcclesiaMaterFruitfulnessBridge
     hBody.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.1
     hBody.bodyOfChrist.bridegroomAndBridePersonalDistinctionInUnion.2.1⟩

/--
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief809` (`B26`): Temple of the Spirit (`797`),
Spirit as quasi-soul (`797`), principle of vital action (`798`), unity in diversity (`791`),
and rich gifts/charisms (`798, 799`) follow entirely from `791, 797..799`.
-/
theorem body_entails_inBrief_809 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S) :
    InBrief809 S :=
  ⟨hBody.templeOfSpirit.spiritQuasiSoulAndLivingTemple.2.1,
   hBody.templeOfSpirit.spiritQuasiSoulAndLivingTemple.1,
   hBody.templeOfSpirit.vitalSavingActionAndCharismsInBody.1,
   hBody.bodyOfChrist.diversityCharitableSolidarityOvercomingDivisions.1,
   hBody.templeOfSpirit.vitalSavingActionAndCharismsInBody.2.2.1,
   hBody.templeOfSpirit.charismsOrderedToChurchAndWorldGood.1⟩

/--
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
Entailment of `InBrief810` (`B26`): Spirit-grounded unity across Jew and Gentile (`781`)
holds directly; `hCyprianicTrinitarianUnityBridge` exposes the Cyprianic/conciliar
exemplar premise (`LG 4; CCC 260, 738, 813`) tracing ecclesial unity to the unity of
Father, Son, and Holy Spirit.
-/
theorem body_entails_inBrief_810 (S : ChurchBodyTempleSystem)
    (hBody : ChurchBodyTempleBody S)
    (hCyprianicTrinitarianUnityBridge :
      S.onePeopleFromJewAndGentileInSpiritNotFlesh →
      S.christAnointedHeadFlowsSpiritIntoMessianicBody →
      S.universalChurchBroughtIntoUnityFromTriuneUnity) :
    InBrief810 S :=
  ⟨hBody.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.2.1,
   hCyprianicTrinitarianUnityBridge
     hBody.peopleOfGod.covenantalPeoplePreparationAndNewSpiritUnity.2.2.2.1
     hBody.peopleOfGod.sevenDistinctiveMarksOfPeopleOfGod.2.2.2.1⟩

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private inductive CbtCovenantCarrier where
  | israelPrep
  | christNewCov
  deriving DecidableEq, Repr, BEq

private inductive CbtCollectiveCarrier where
  | earthlyGroup
  | messianicPeople
  deriving DecidableEq, Repr, BEq

private inductive CbtMunusCarrier where
  | priestCarrier
  | prophetCarrier
  | kingCarrier
  deriving DecidableEq, Repr, BEq

private inductive CbtBridalCarrier where
  | groomCaput
  | brideCorpus
  deriving DecidableEq, Repr, BEq

private inductive CbtCharismCarrier where
  | extraordinarySign
  | humbleService
  deriving DecidableEq, Repr, BEq

private def cbtCreatorDomain : CreatorDomain :=
  { label := "TriuneHeadLord", isInfinite := true, isSimple := true, isEternal := true }

private def cbtCreatureDomain : CreatureDomain :=
  { label := "BaptizedEcclesialMember", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def cbtTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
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
  everythingOneExceptOpposition := fun h1 h2 => ⟨Classical.em (h1 = h2), id⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ op => op = ()
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def cbtAnalogical : AnalogicalPredicationSystem where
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

private def cbtCompositeHuman : CompositeHumanNature :=
  { creatureProfile := cbtCreatureDomain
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

private def cbtHypostatic : HypostaticUnion where
  trinity := cbtTrinity
  divineSpec :=
    { creator := cbtCreatorDomain
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := cbtCompositeHuman
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := by intro h; cases h
  completeDualNatures := fun n => by
    cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

private def cbtEcclesial : EcclesialCommunion where
  Community := Bool
  catholicChurch := true
  separatedCommunity := false
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = true
  hasRealSanctifyingElements := fun _ => True
  inVisiblePetrineCommunion := fun c => c = true
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ _ => trivial
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := trivial
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def cbtEschatological : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def cbtGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def cbtFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def cbtConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

private def cbtGoodAct (objLabel endLabel : String) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := cbtConscience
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
            directedToEcclesialAct := true } }
    circumstances := [] }

private def cbtEvilAct (obj : MoralObject) (endLabel : String) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object := obj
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
    circumstances := [] }

private def cbtChurchIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "ecclesialSacrament"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def cbtShepherdMinister : SacramentalMinister :=
  { role := .bishop
    isInStateOfGrace := true
    hasCanonicalJurisdictionOrNecessity := true }

private def cbtRecipient : RecipientDisposition :=
  { isLivingHuman := true
    eligibleRecipient := true
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true }

private def cbtUncharitableObj : MoralObject :=
  { objectLabel := "uncharitableAutonomousCharism"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def cbtExtinguishObj : MoralObject :=
  { objectLabel := "extinguishingSpiritGift"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def cbtWitnessSystem : ChurchBodyTempleSystem where
  trinity := cbtTrinity
  analogical := cbtAnalogical
  creatorProfile := cbtCreatorDomain
  creatureProfile := cbtCreatureDomain
  divineHeadSubject := .divine cbtCreatorDomain
  createdMemberSubject := .creature cbtCreatureDomain
  humanBodySoulTemplate := cbtCompositeHuman
  hypostatic := cbtHypostatic
  ecclesial := cbtEcclesial
  eschatological := cbtEschatological
  filialIndwellingGrace := cbtGrace
  baptizedSupernaturalLife :=
    { grace := cbtGrace
      faith := true
      hope := true
      charity := true
      adoptedFilialStatus := true }
  filialFreedom := cbtFreedom
  graceCooperation :=
    { grace := cbtGrace
      freedom := cbtFreedom
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  baptismInitiationConfig :=
    { sacrament := .baptism
      matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
      form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := cbtChurchIntention
      recipient := cbtRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  eucharistBodyConfig :=
    { sacrament := .eucharist
      matter := { kind := .eucharist, isProperMatter := true, physicalSign := "breadWine" }
      form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := cbtChurchIntention
      recipient := cbtRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  confirmationAnointingConfig :=
    { sacrament := .confirmation
      matter := { kind := .confirmation, isProperMatter := true, physicalSign := "chrism" }
      form := { kind := .confirmation, isProperForm := true, trinitarianInvocation := false }
      minister := cbtShepherdMinister
      intention := cbtChurchIntention
      recipient := cbtRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  pastoralShepherdMinister := cbtShepherdMinister
  sacramentalChurchIntention := cbtChurchIntention
  charityNewLawAct := cbtGoodAct "loveNeighborAsChrist" "buildBodyInCharity"
  royalServiceToPoorAct := cbtGoodAct "servePoorAndSuffering" "reignViaChristlikeService"
  pureConscienceDevotionAct := cbtGoodAct "selfMasteryPureConscience" "spiritualAltarOffering"
  bodySolidarityCharityAct := cbtGoodAct "mutualCompassionAndJoy" "sustainBodyUnity"
  gratefulCharismCharityAct := cbtGoodAct "gratefulCharityOrderedCharism" "edifyChurchAndWorld"
  discernedCharismSubmissionAct := cbtGoodAct "submitCharismToShepherds" "serveCommonGood"
  uncharitableAutonomousCharismObject := cbtUncharitableObj
  uncharitableAutonomousCharismAct := cbtEvilAct cbtUncharitableObj "claimApostolicVitality"
  extinguishingSpiritObject := cbtExtinguishObj
  extinguishingSpiritAct := cbtEvilAct cbtExtinguishObj "maintainOrder"
  clusterNodes := churchBodyTempleNodes
  CovenantCarrier := CbtCovenantCarrier
  israelOldCovenant := .israelPrep
  christNewCovenant := .christNewCov
  covenantsDistinct := by intro h; cases h
  covenantStageOf := fun
    | .israelPrep => .preparatoryIsraelFigure
    | .christNewCov => .ratifiedNewCovenantInBlood
  CollectiveCarrier := CbtCollectiveCarrier
  worldlyPoliticalGroup := .earthlyGroup
  ecclesialMessianicPeople := .messianicPeople
  collectivesDistinct := by intro h; cases h
  collectiveKindOf := fun
    | .earthlyGroup => .mundaneHistoricalGroup
    | .messianicPeople => .messianicPeopleOfGod
  MunusCarrier := CbtMunusCarrier
  priestlyCarrier := .priestCarrier
  propheticCarrier := .prophetCarrier
  kinglyCarrier := .kingCarrier
  priestVsProphetDistinct := by intro h; cases h
  prophetVsKingDistinct := by intro h; cases h
  priestVsKingDistinct := by intro h; cases h
  munusKindOf := fun
    | .priestCarrier => .priestlyMunus
    | .prophetCarrier => .propheticMunus
    | .kingCarrier => .kinglyMunus
  BridalPartnerCarrier := CbtBridalCarrier
  bridegroomSubject := .groomCaput
  brideSubject := .brideCorpus
  bridalPartnersDistinct := by intro h; cases h
  bridalRoleOf := fun
    | .groomCaput => .christBridegroomHead
    | .brideCorpus => .churchSpotlessBrideBody
  CharismCarrier := CbtCharismCarrier
  extraordinaryCharism := .extraordinarySign
  humbleCharism := .humbleService
  charismsDistinct := by intro h; cases h
  charismOrderedToCommonGood := fun _ => true
  godFearingRighteousAcceptableAllAges := CanonicalDivineHypostasis.father ≠ .son
  godWillsBondedHolyPeopleNotIsolatedIndividuals :=
    PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup
  israelCovenantPreparesNewCovenantInChristsBlood :=
    CovenantEconomyStage.preparatoryIsraelFigure ≠ .ratifiedNewCovenantInBlood
  onePeopleFromJewAndGentileInSpiritNotFlesh :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  godNotPropertyOfOneNationAcquiresChosenPeople :=
    PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup
  chosenRaceRoyalPriesthoodHolyNation :=
    ChristParticipatedMunus.priestlyMunus ≠ .kinglyMunus
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth :=
    SacramentKind.baptism ≠ .eucharist
  christAnointedHeadFlowsSpiritIntoMessianicBody :=
    CanonicalDivineHypostasis.son ≠ .holySpirit
  statusOfFilialDignityFreedomAndHeartTemple :=
    CanonicalDivineHypostasis.holySpirit ≠ .son
  newLawOfSpiritCommandsChristlikeCharity :=
    ObjectiveMorality.morallyGood ≠ .morallyEvil
  missionAsSaltLightAndSureSeedForHumanity :=
    PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup
  destinyBegunKingdomPerfectedAtEndOfTime :=
    JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia
  christAnointedPriestProphetAndKingByFather :=
    ChristParticipatedMunus.priestlyMunus ≠ .propheticMunus
  wholePeopleParticipatesInTriaMuneraWithServiceDuty :=
    ChristParticipatedMunus.propheticMunus ≠ .kinglyMunus
  baptismalFaithEntryConfersUniquePriestlyVocation :=
    SacramentKind.baptism ≠ .confirmation
  baptizedConsecratedSpiritualHouseAndHolyPriesthood :=
    ChristParticipatedMunus.priestlyMunus ≠ .kinglyMunus
  propheticShareViaSensusFideiOfWholePeople :=
    ChristParticipatedMunus.propheticMunus ≠ .priestlyMunus
  adheresUnfailinglyDeepensAndWitnessesFaithInWorld :=
    ChristParticipatedMunus.propheticMunus ≠ .kinglyMunus
  christExercisesKingshipByDrawingAllViaPaschAndService :=
    ChristParticipatedMunus.kinglyMunus ≠ .priestlyMunus
  christianReigningMeansServingPoorAndSufferingInChrist :=
    ObjectiveMorality.morallyGood ≠ .morallyEvil
  royalDignityDistinctFromParticularMinisterialService :=
    MinisterialRole.bishop ≠ .layOrUnbaptized
  selfMasteryInObedienceAndPureConscienceHeartAltar :=
    ObjectiveMorality.morallyGood ≠ .nonDeliberate
  disciplesAssociatedWithLifeKingdomMissionSufferings :=
    BodyMysticalAspect.memberMutualUnityInChrist ≠ .bridalCovenantalPartner
  vineAndBranchesMutualAbidingWithChrist :=
    BodyMysticalAspect.memberMutualUnityInChrist ≠ .christHeadshipPreeminence
  realBodyAndBloodEucharisticCommunionWithChrist :=
    SacramentKind.eucharist ≠ .baptism
  ascensionNotOrphanhoodSpiritIntensifiesPresence :=
    CanonicalDivineHypostasis.son ≠ .holySpirit
  spiritMysticallyConstitutesNationsIntoChristsBody :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  bodyComparisonUnitesInChristNotMerelyAroundHim :=
    BodyMysticalAspect.memberMutualUnityInChrist ≠ .christHeadshipPreeminence
  bodyAnalogyHighlightsAspect := fun a =>
    a = .memberMutualUnityInChrist ∨
    a = .christHeadshipPreeminence ∨
    a = .bridalCovenantalPartner
  sacramentsUniteBelieversRealHiddenToPassionGlory :=
    SacramentKind.baptism ≠ .holyOrders
  baptismUnitesDeathResurrectionEucharistBuildsCommunion :=
    SacramentKind.baptism ≠ .eucharist
  bodyUnityPreservesDiversityOfMembersAndMinistries :=
    BodyMysticalAspect.memberMutualUnityInChrist ≠ .bridalCovenantalPartner
  mysticalUnityStimulatesMutualCharitySufferingRejoicing :=
    ObjectiveMorality.morallyGood ≠ .morallyEvil
  baptismalBodyTriumphsOverEthnicSocialGenderDivisions :=
    PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup
  christHeadPrincipleOfCreationRedemptionPreeminent :=
    DomainSubject.divine cbtCreatorDomain ≠ .creature cbtCreatureDomain
  christExtendsReignOverAllThingsThroughChurch :=
    BodyMysticalAspect.christHeadshipPreeminence ≠ .bridalCovenantalPartner
  membersStriveToConformAndSharePassoverSufferingsGlory :=
    ChristologicalNatureKind.divineNature ≠ .humanNature
  headSuppliesGiftsAndMutualHelpForGrowthAlongWay :=
    BodyMysticalAspect.christHeadshipPreeminence ≠ .memberMutualUnityInChrist
  christusTotusHeadAndMembersOneMysticalPerson :=
    BridalPersonalRole.christBridegroomHead ≠ .churchSpotlessBrideBody
  unityImpliesPersonalDistinctionAsBridegroomAndBride :=
    BridalPersonalRole.christBridegroomHead ≠ .churchSpotlessBrideBody
  christLovedSanctifiedSpotlessBrideInEverlastingCovenant :=
    BridalPersonalRole.churchSpotlessBrideBody ≠ .christBridegroomHead
  twoDistinctPersonsOneFleshHeadAndBodySpeakingTogether :=
    BridalPersonalRole.christBridegroomHead ≠ .churchSpotlessBrideBody
  spiritIsQuasiSoulInHeadBodyAndEachMember :=
    CanonicalDivineHypostasis.holySpirit ≠ .son
  spiritMakesChurchLivingGodTempleAndFaithLadder :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  whereChurchThereSpiritWhereSpiritThereChurchAndGrace :=
    CanonicalDivineHypostasis.holySpirit ≠ .son
  spiritPrincipleOfVitalSavingActionInEveryPart :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  buildsBodyViaWordBaptismSacramentsApostolicGraceVirtues :=
    SacramentKind.confirmation ≠ .baptism
  specialGracesCharismsFitFaithfulForEcclesialRenewal :=
    CbtCharismCarrier.extraordinarySign ≠ .humbleService
  extraordinaryAndHumbleCharismsOrderedToCommonGood :=
    CbtCharismCarrier.extraordinarySign ≠ .humbleService
  charismsReceivedWithGratitudeByRecipientAndAllMembers :=
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠ .extinguishingSpiritRejection
  authenticityRequiresConformityWithSpiritAndCharityMeasure :=
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠ .untestedAutonomousOrUncharitableUse
  discernmentOfCharismsAlwaysNecessary :=
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠ .untestedAutonomousOrUncharitableUse
  noCharismExemptFromReferralAndSubmissionToShepherds :=
    MinisterialRole.bishop ≠ .layOrUnbaptized
  shepherdsMustNotExtinguishSpiritYetTestAndRetainGood :=
    CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠ .extinguishingSpiritRejection
  discernmentRuleOutcome := fun o => o = .authenticCharityOrderedEdification
  christRedeemedFromAllIniquityAndPurifiedOwnPeople :=
    CovenantEconomyStage.ratifiedNewCovenantInBlood ≠ .preparatoryIsraelFigure
  allHumansCalledToBelongToOneNewFamilyPeopleOfGod :=
    PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup
  risenChristEstablishesBodyViaSpiritAboveAllEucharist :=
    SacramentKind.eucharist ≠ .baptism
  membersLinkedEspeciallyToSufferingPoorAndPersecuted :=
    ObjectiveMorality.morallyGood ≠ .morallyEvil
  churchLivesFromInForChristAndHeLivesWithInHer :=
    BridalPersonalRole.christBridegroomHead ≠ .churchSpotlessBrideBody
  purifiedByBloodAndMadeFruitfulMotherOfGodsChildren :=
    BridalPersonalRole.churchSpotlessBrideBody ≠ .christBridegroomHead
  universalChurchBroughtIntoUnityFromTriuneUnity :=
    CanonicalDivineHypostasis.father ≠ .son

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Constructive non-triviality witness (`|CovenantCarrier| > 1`, `|CollectiveCarrier| > 1`,
`|MunusCarrier| > 1`, `|BridalPartnerCarrier| > 1`, `|CharismCarrier| > 1`,
`|DivineHypostasis| = 3`, `|Community| > 1`) proving joint satisfiability of
`ChurchBodyTempleBody` without collapsing covenants, collectives, *tria munera*,
Bridegroom/Bride persons, charism classes, Trinitarian Persons, or ecclesial communities.
-/
theorem churchBodyTempleBody_consistent_nontrivial :
    ∃ S : ChurchBodyTempleSystem,
      ChurchBodyTempleBody S ∧
      S.israelOldCovenant ≠ S.christNewCovenant ∧
      S.worldlyPoliticalGroup ≠ S.ecclesialMessianicPeople ∧
      S.priestlyCarrier ≠ S.propheticCarrier ∧
      S.propheticCarrier ≠ S.kinglyCarrier ∧
      S.bridegroomSubject ≠ S.brideSubject ∧
      S.extraordinaryCharism ≠ S.humbleCharism ∧
      S.trinity.father ≠ S.trinity.son ∧
      S.ecclesial.catholicChurch ≠ S.ecclesial.separatedCommunity := by
  have htr := canonicalHypostasis_distinct
  have hcc := creator_ne_creature cbtCreatorDomain cbtCreatureDomain
  have hnat : ChristologicalNatureKind.divineNature ≠ .humanNature := by intro h; cases h
  have hcov : CovenantEconomyStage.preparatoryIsraelFigure ≠ .ratifiedNewCovenantInBlood := by
    intro h; cases h
  have hcol : PeopleCollectiveKind.messianicPeopleOfGod ≠ .mundaneHistoricalGroup := by
    intro h; cases h
  have hmun1 : ChristParticipatedMunus.priestlyMunus ≠ .propheticMunus := by intro h; cases h
  have hmun2 : ChristParticipatedMunus.propheticMunus ≠ .kinglyMunus := by intro h; cases h
  have hmun3 : ChristParticipatedMunus.priestlyMunus ≠ .kinglyMunus := by intro h; cases h
  have hsac1 : SacramentKind.baptism ≠ .eucharist := by intro h; cases h
  have hsac2 : SacramentKind.baptism ≠ .confirmation := by intro h; cases h
  have hsac3 : SacramentKind.baptism ≠ .holyOrders := by intro h; cases h
  have hmor1 : ObjectiveMorality.morallyGood ≠ .morallyEvil := by intro h; cases h
  have hmor2 : ObjectiveMorality.morallyGood ≠ .nonDeliberate := by intro h; cases h
  have hrole : MinisterialRole.bishop ≠ .layOrUnbaptized := by intro h; cases h
  have hjud : JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia := by intro h; cases h
  have hbasp1 : BodyMysticalAspect.memberMutualUnityInChrist ≠ .bridalCovenantalPartner := by
    intro h; cases h
  have hbasp2 : BodyMysticalAspect.memberMutualUnityInChrist ≠ .christHeadshipPreeminence := by
    intro h; cases h
  have hbasp3 : BodyMysticalAspect.christHeadshipPreeminence ≠ .bridalCovenantalPartner := by
    intro h; cases h
  have hbr : BridalPersonalRole.christBridegroomHead ≠ .churchSpotlessBrideBody := by
    intro h; cases h
  have hchc : CbtCharismCarrier.extraordinarySign ≠ .humbleService := by intro h; cases h
  have hcd1 :
      CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠
        .extinguishingSpiritRejection := by
    intro h; cases h
  have hcd2 :
      CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠
        .untestedAutonomousOrUncharitableUse := by
    intro h; cases h
  have hbody : ChurchBodyTempleBody cbtWitnessSystem :=
    { nodesMatchStructure := rfl
      peopleOfGod :=
        { covenantalPeoplePreparationAndNewSpiritUnity :=
            ⟨htr.1, hcol, hcov, htr.2.2.symm, rfl, rfl, rfl⟩
          sevenDistinctiveMarksOfPeopleOfGod :=
            ⟨hcol, hmun3, hsac1, htr.2.1, htr.2.1.symm, hmor1, hcol, hjud,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          participationInTriaMunera :=
            ⟨hmun1, hmun2, rfl, rfl, rfl, rfl⟩
          baptismalPriestlyConsecration :=
            ⟨hsac2, hmun3, rfl, rfl, rfl, rfl, rfl⟩
          propheticOfficeAndSensusFidei :=
            ⟨hmun1.symm, hmun2, rfl⟩
          royalOfficeServiceAndConscienceAltar :=
            ⟨hmun3.symm, hmor1, hrole, hmor2, rfl, rfl, rfl, rfl, rfl⟩ }
      bodyOfChrist :=
        { intimateCommunionVineAndEucharist :=
            ⟨hbasp1, hbasp2, hsac1.symm, rfl, rfl, rfl, rfl⟩
          spiritCommunicatedMysticalConstitution :=
            ⟨htr.2.1, htr.2.2.symm, rfl⟩
          tripartiteBodyComparison :=
            ⟨hbasp2, fun a => by
              cases a
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)⟩
          sacramentalPaschalAndEucharisticUnion :=
            ⟨hsac3, hsac1, rfl, rfl⟩
          diversityCharitableSolidarityOvercomingDivisions :=
            ⟨hbasp1, hmor1, hcol, rfl, rfl⟩
          christPreeminentHeadAndPrinciple :=
            ⟨hcc, hbasp3, rfl, rfl⟩
          paschalConformationAndSufferingGlory :=
            ⟨hnat, rfl⟩
          headSuppliesGrowthGiftsAndMutualHelp := hbasp2.symm
          christusTotusMysticalPersonWithoutPantheism :=
            ⟨hbr, ⟨cbtCreatorDomain, rfl⟩, ⟨cbtCreatureDomain, rfl⟩, rfl⟩
          bridegroomAndBridePersonalDistinctionInUnion :=
            ⟨hbr, hbr.symm, hbr, rfl, rfl⟩ }
      templeOfSpirit :=
        { spiritQuasiSoulAndLivingTemple :=
            ⟨htr.2.1.symm, htr.2.2.symm, htr.2.1.symm, rfl⟩
          vitalSavingActionAndCharismsInBody :=
            ⟨htr.2.2.symm, hsac2.symm, hchc, rfl, rfl, rfl⟩
          charismsOrderedToChurchAndWorldGood :=
            ⟨hchc, rfl, rfl⟩
          gratefulReceptionAndCharityMeasure :=
            ⟨hcd1, hcd2, rfl, rfl, rfl, rfl, rfl⟩
          mandatoryDiscernmentAndShepherdSubmission :=
            ⟨hcd2, hrole, hcd1, rfl,
             (by intro heq; dsimp [cbtWitnessSystem] at heq; cases heq),
             (by intro heq; dsimp [cbtWitnessSystem] at heq; cases heq),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ } }
  have h1 := churchBody_people_covenant_and_sacramental_initiation hbody false
  have h2 := churchBody_christus_totus_and_bridal_anti_collapse hbody
  exact ⟨cbtWitnessSystem, hbody,
    cbtWitnessSystem.covenantsDistinct,
    cbtWitnessSystem.collectivesDistinct,
    cbtWitnessSystem.priestVsProphetDistinct,
    cbtWitnessSystem.prophetVsKingDistinct,
    cbtWitnessSystem.bridalPartnersDistinct,
    cbtWitnessSystem.charismsDistinct,
    h2.2.1,
    h1.2.2.2.2.1⟩

end FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple
