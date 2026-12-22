import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.BlindA.Pillar3.FourthCommandment
import FormalCCC.BlindB.Pillar3.FourthCommandment
import FormalCCC.ImplicitPremises.Pillar3.FourthCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_20_FourthCommandment`
(`CCC 2196..2257`, Tier 1, `inBriefBlock_64` / `B64`):
- Reconciles independent dual-blind tracks `FormalCCC.BlindA.Pillar3.FourthCommandment`
  and `FormalCCC.BlindB.Pillar3.FourthCommandment` over literal `CCC 2196..2246` body text.
- Covers all `62 / 62` paragraphs (`4 R1, 0 R2, 58 R3, 0 R4`), verifying primary registers,
  secondary registers (`22` non-empty nodes), and margin cross-references (`38` non-empty nodes).
- Keeps `CanonicalFourthCommandmentModel` completely free of doctrinal proof fields so Stage 3
  counterfeit `M_heretic` mutants (including one-element collapse mutants and negated flags)
  remain freely inhabited without `CanonicalFourthCommandmentBody`.
- Exposes `Ω₀`-alignable singletons (`creator`, `trinity`, `ecclesial`, `matrimonialCovenant`,
  `virtueHabit`, `lawHierarchy`, `socialJusticePrinciples`, `moralPreceptPolarity`,
  `Person`, `Act`, `toKernelAct`, `refusalAct`, `justWageAct`, `disorderedMandateAct`)
  and decoupled `personLedger` boolean predicates.
- Isolates every unstated `B64` and cross-cluster bridge premise inside
  `FormalCCC.ImplicitPremises.Pillar3.FourthCommandment` (`IP-2340 .. IP-2347`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Adjudicated.Pillar3.FourthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.FourthCommandment
open FormalCCC.BlindA.Pillar3.FourthCommandment
  (AuthorityRelationKind FamilyMemberRole FamilyProtectionDuty SocialRelationSphere
   ChildLifecycleStage ChildOrder mustObeyChildOrder owesFilialRespect
   ParentalDutyDomain CivicDutyKind ArmedResistanceConditions)
open FormalCCC.BlindB.Pillar3.FourthCommandment
  (AuthoritySphere FamilyRole DirectiveAlignment SocietyWorldview
   MigrationParty FamilyPoliticalCharter ObedienceVerdict
   evaluateCivilDirective societalTotalitarianRisk)

/-! ## Section 1: Block `B64` Structural Alignment (`CCC 2196..2257`) -/

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2257 span=0..167 register=R3_DEONTIC
Verified cluster descriptor for `P3_20_FourthCommandment` (`CCC 2196..2257`).
-/
def adjClusterRef_P3_20 : ClusterRef :=
  { clusterId := "P3_20_FourthCommandment"
    pillar := 3
    startId := 2196
    endId := 2257
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2257 span=0..167 register=R3_DEONTIC
Ordered slice of all `62` structural nodes (`CCC 2196..2257`) from `p3Chunk10` and `p3Chunk11`.
-/
def adjFourthCommandmentNodes : List ParagraphNode :=
  p3Chunk10.drop 5 ++ p3Chunk11.take 17

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
@provenance ccc_id=2247 span=0..57 register=R3_DEONTIC
@provenance ccc_id=2257 span=0..167 register=R3_DEONTIC
Verifies `inBriefBlock_64` (`B64`), exact `62`-node IDs (`2196..2257`), primary registers
(`4 R1, 0 R2, 58 R3, 0 R4`), secondary register distributions (`22` non-empty nodes),
and non-empty margin cross-references (`38` total, `37` in `bodyIds`).
-/
theorem adjudicated_inBriefBlock_B64_aligned :
    adjClusterRef_P3_20.isValid = true ∧
    inBriefBlock_64.blockId = "B64" ∧
    inBriefBlock_64.pillar = 3 ∧
    blockValid inBriefBlock_64 = true ∧
    inBriefBlock_64.isCrossArticle = false ∧
    inBriefBlock_64.bodyIds = List.range' 2197 50 ∧
    inBriefBlock_64.inBriefIds = List.range' 2247 11 ∧
    adjFourthCommandmentNodes.length = 62 ∧
    adjFourthCommandmentNodes.map (·.cccId) = List.range' 2196 62 ∧
    adjFourthCommandmentNodes.all nodeValid = true ∧
    adjFourthCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 4 ∧
    adjFourthCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjFourthCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 58 ∧
    adjFourthCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    adjFourthCommandmentNodes.countP (fun n => !n.secondaryRegisters.isEmpty) = 22 ∧
    adjFourthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 10 ∧
    adjFourthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 4 ∧
    adjFourthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 2 ∧
    adjFourthCommandmentNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 8 ∧
    adjFourthCommandmentNodes.countP (fun n => !n.marginCrossRefs.isEmpty) = 38 ∧
    (adjFourthCommandmentNodes.filter (fun n => 2197 ≤ n.cccId && n.cccId ≤ 2246)).countP
      (fun n => !n.marginCrossRefs.isEmpty) = 37 := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`CanonicalFourthCommandmentModel`) -/

/-- Canonical two-table Decalogue partition reconciling Track A and Track B enums. -/
inductive CanonicalDecalogueTable where
  | firstTableLoveOfGod
  | secondTableLoveOfNeighbor
  deriving DecidableEq, Repr, BEq

/-- Projection of `CanonicalDecalogueTable` into Track A's table discriminant. -/
def CanonicalDecalogueTable.toBlindA :
    CanonicalDecalogueTable → FormalCCC.BlindA.Pillar3.FourthCommandment.DecalogueTable
  | .firstTableLoveOfGod => .firstTableLoveOfGod
  | .secondTableLoveOfNeighbor => .secondTableLoveOfNeighbor

/-- Projection of `CanonicalDecalogueTable` into Track B's table discriminant. -/
def CanonicalDecalogueTable.toBlindB :
    CanonicalDecalogueTable → FormalCCC.BlindB.Pillar3.FourthCommandment.DecalogueTable
  | .firstTableLoveOfGod => .firstTableLoveGod
  | .secondTableLoveOfNeighbor => .secondTableLoveNeighbor

/-- Unified civil-directive input reconciling Track A (`MoralAct`-linked) and Track B (`DirectiveAlignment`-linked). -/
structure CanonicalCivilDirective where
  label : String
  sphere : AuthoritySphere
  alignment : DirectiveAlignment
  consistentWithNaturalLaw : Bool
  respectsFundamentalRights : Bool
  consistentWithGospel : Bool
  objectivelyDemandedByCommonGood : Bool
  linkedAct : MoralAct
  deriving DecidableEq, Repr, BEq

/-- Canonical projection of a civil directive into Track A's `CivilDirective`. -/
def CanonicalCivilDirective.toBlindA (d : CanonicalCivilDirective) :
    FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective :=
  { label := d.label
    consistentWithNaturalLawAndMoralOrder := d.consistentWithNaturalLaw
    respectsFundamentalPersonRights := d.respectsFundamentalRights
    consistentWithGospel := d.consistentWithGospel
    objectivelyDemandedByCommonGood := d.objectivelyDemandedByCommonGood
    linkedAct := d.linkedAct }

/-- Canonical projection of a civil directive into Track B's `CivilDirective`. -/
def CanonicalCivilDirective.toBlindB (d : CanonicalCivilDirective) :
    FormalCCC.BlindB.Pillar3.FourthCommandment.CivilDirective :=
  { label := d.label
    sphere := d.sphere
    alignment := d.alignment
    advancesObjectiveCommonGood := d.objectivelyDemandedByCommonGood }

/-- Exact alignment between Track A's boolean flags and Track B's `DirectiveAlignment` discriminant. -/
def CanonicalCivilDirective.tracksAligned (d : CanonicalCivilDirective) : Prop :=
  d.alignment.isUnjust = !(d.consistentWithNaturalLaw && d.respectsFundamentalRights && d.consistentWithGospel)

/-- Track A refusal obligation and Track B refusal verdict agree identically on aligned directives. -/
theorem canonical_directive_refusal_agreement (d : CanonicalCivilDirective)
    (halign : d.tracksAligned) :
    evaluateCivilDirective d.toBlindB = .refuseInConscience ↔
    d.toBlindA.mustRefuseInConscience = true := by
  unfold evaluateCivilDirective CanonicalCivilDirective.toBlindB CanonicalCivilDirective.toBlindA
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.mustRefuseInConscience
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.isJustAndBinding
  rw [halign]
  cases h : (d.consistentWithNaturalLaw && d.respectsFundamentalRights && d.consistentWithGospel) <;>
    simp

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2197 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2198 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2199 span=0..685 register=R3_DEONTIC
@provenance ccc_id=2200 span=0..357 register=R3_DEONTIC
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2206 span=0..346 register=R3_DEONTIC
@provenance ccc_id=2207 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2208 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2209 span=0..365 register=R3_DEONTIC
@provenance ccc_id=2210 span=0..366 register=R3_DEONTIC
@provenance ccc_id=2211 span=0..910 register=R3_DEONTIC
@provenance ccc_id=2212 span=0..606 register=R3_DEONTIC
@provenance ccc_id=2213 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2214 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2215 span=0..425 register=R3_DEONTIC
@provenance ccc_id=2216 span=0..352 register=R3_DEONTIC
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
@provenance ccc_id=2219 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2220 span=0..413 register=R3_DEONTIC
@provenance ccc_id=2221 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2222 span=0..203 register=R3_DEONTIC
@provenance ccc_id=2223 span=0..940 register=R3_DEONTIC
@provenance ccc_id=2224 span=0..224 register=R3_DEONTIC
@provenance ccc_id=2225 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2226 span=0..594 register=R3_DEONTIC
@provenance ccc_id=2227 span=0..261 register=R3_DEONTIC
@provenance ccc_id=2228 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2229 span=0..436 register=R3_DEONTIC
@provenance ccc_id=2230 span=0..552 register=R3_DEONTIC
@provenance ccc_id=2231 span=0..226 register=R3_DEONTIC
@provenance ccc_id=2232 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2233 span=0..427 register=R3_DEONTIC
@provenance ccc_id=2234 span=0..209 register=R3_DEONTIC
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2236 span=0..475 register=R3_DEONTIC
@provenance ccc_id=2237 span=0..525 register=R3_DEONTIC
@provenance ccc_id=2238 span=0..481 register=R3_DEONTIC
@provenance ccc_id=2239 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2240 span=0..824 register=R3_DEONTIC
@provenance ccc_id=2241 span=0..771 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
@provenance ccc_id=2243 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2244 span=0..946 register=R3_DEONTIC
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
Unconstrained canonical semantic model for `P3_20_FourthCommandment` (`CCC 2196..2257`).
Contains zero doctrinal proof fields so Stage 3 counterfeit `M_heretic` mutants (including
one-element collapse mutants and negated flags) remain freely inhabited without
`CanonicalFourthCommandmentBody`.
-/
structure CanonicalFourthCommandmentModel where
  -- Shared `Ω₀`-alignable Kernel singletons
  creator : CreatorDomain
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  matrimonialCovenant : MatrimonialCovenant
  virtueHabit : VirtueHabit
  lawHierarchy : LawHierarchy
  socialJusticePrinciples : SocialJusticePrinciples
  moralPreceptPolarity : MoralPreceptPolarity
  -- Shared `Ω₀`-alignable Person carrier & decoupled `personLedger` predicates
  Person : Type
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personIsMarriedInCovenant : Person → Bool
  personCanBeSaved : Person → Bool
  minorPerson : Person
  adultChildPerson : Person
  citizenPerson : Person
  -- Shared `Ω₀`-alignable Act carrier & `toKernelAct` factorization
  Act : Type
  toKernelAct : Act → MoralAct
  refusalAct : Act
  justWageAct : Act
  disorderedMandateAct : Act
  -- Non-Kernel cluster carriers (unconstrained for collapse-mutant testing)
  AuthorityAgent : Type
  parentAuthority : AuthorityAgent
  civilAuthority : AuthorityAgent
  FamilyUnitMember : Type
  spouseMember : FamilyUnitMember
  childMember : FamilyUnitMember
  -- §1 Scope & Opening (`CCC 2196..2200`)
  openingTable : CanonicalDecalogueTable
  scopePolarityKind : PreceptPolarityKind
  groundsDoubleLoveCommand : Bool
  loveFulfillsLaw : Bool
  orderedAfterLoveOfGod : Bool
  parentsHonoredForLifeAndFaith : Bool
  legitimateAuthoritiesHonoredForOurGood : Bool
  positiveDutyFormulation : Bool
  introducesSubsequentNeighborPrecepts : Bool
  foundationOfSocialDoctrine : Bool
  addressedExpresslyToChildren : Bool
  extendsToKinshipAndElders : Bool
  extendsToSphere : AuthoritySphere → Bool
  relatesBothDirections : AuthorityRelationKind → Bool
  includesReciprocalDutyOfSuperiors : Bool
  yieldsSpiritualAndTemporalFruits : Bool
  neglectHarmsCommunitiesAndPersons : Bool
  -- §2 Family in God's Plan & Domestic Church (`CCC 2201..2206`)
  spousalConsentEstablishesUnion : Bool
  orderedToGoodOfSpouses : Bool
  orderedToProcreationAndEducation : Bool
  manAndWomanWithChildrenFormsFamily : Bool
  createsPrimordialFamilyResponsibilities : Bool
  priorToPublicAuthorityRecognition : Bool
  publicAuthorityObligedToRecognize : Bool
  referencePointForFamilyForms : Bool
  divinelyInstitutedFundamentalConstitution : Bool
  equalPersonalDignity : FamilyMemberRole → Bool
  holdsInherentRightsAndDutiesForCommonGood : Bool
  domesticChurchRealizesEcclesialCommunion : Bool
  communityOfFaithHopeCharity : Bool
  imageOfTrinitarianCommunion : Bool
  reflectsPaternalCreationInUpbringing : Bool
  sharesPrayerScriptureAndMission : Bool
  mutualAffectionRespectAndDeliberation : Bool
  -- §3 Family and Society (`CCC 2207..2213`)
  originalCellOfSocialLife : Bool
  fostersFreedomSecurityFraternity : Bool
  initiatesIntoMoralAndSocialLife : Bool
  caresForYoungOldSickPoor : Bool
  subsidiaryAidWhenFamilyUnable : Bool
  largerBodiesMustNotUsurpPrerogatives : Bool
  civilDutyToStrengthenMarriageAndMorality : Bool
  politicalDutyEnsured : FamilyProtectionDuty → Bool
  politicalCharter : FamilyPoliticalCharter
  relationIsPersonal : SocialRelationSphere → Bool
  neighborNotReducedToCollectiveUnit : Bool
  governanceNeedsGoodWillBeyondContracts : Bool
  -- §4 Duties of Children (`CCC 2214..2220`)
  honorGroundedInDivineFatherhood : Bool
  filialPietyFlowsFromGratitude : Bool
  docilityAndOpennessToInstruction : Bool
  minorObeysLawfulDirections : Bool
  obeysReasonableEntrustedTeachers : Bool
  mustRefuseMorallyWrongOrder : Bool
  emancipationEndsObedienceNotRespect : Bool
  respectRootedInFearOfGod : Bool
  adultMaterialAndMoralSupportInNeed : Bool
  promotesSiblingAndFamilyHarmony : Bool
  specialGratitudeForGiftOfFaith : Bool
  -- §5 Duties of Parents & Kingdom Horizon (`CCC 2221..2233`)
  educationPrimordialAndInalienable : Bool
  childrenRespectedAsPersonsAndGodsChildren : Bool
  homeOfTendernessForgivenessAndService : Bool
  subordinatesMaterialToSpiritualDimensions : Bool
  goodExampleAcknowledgesFailingsNoProvocation : Bool
  initiatesIntoSolidarityAndGuardsAgainstDegradation : Bool
  firstHeraldsByMarriageGrace : Bool
  earlyFamilyCatechesisAndParishLiturgy : Bool
  childrenSanctifyParentsAndMutualForgiveness : Bool
  physicalSpiritualCareAndEducationInFreedom : Bool
  fundamentalRightToChooseSchool : Bool
  publicAuthoritiesGuaranteeSchoolChoice : Bool
  adultChoiceOfProfessionAndSpouseWithoutPressure : Bool
  nonMarriedHonorableServiceValued : Bool
  familyTiesImportantNotAbsolute : Bool
  firstChristianVocationIsFollowJesus : Bool
  welcomeConsecratedAndPriestlyVocations : Bool
  parentalDomainFulfilled : ParentalDutyDomain → Bool
  -- §6 Civil Authorities, Resistance & Church-State (`CCC 2234..2246`)
  authorityReceivedFromGodForGood : Bool
  authorityExercisedAsService : Bool
  measuredByOriginReasonObject : Bool
  cannotCommandAgainstDignityOrNaturalLaw : Bool
  justHierarchyAndDistributiveJustice : Bool
  regulationsAvoidPersonalVsCommonConflict : Bool
  respectsFundamentalRightsAndDisadvantaged : Bool
  politicalRightsSuspendedOnlyProportionately : Bool
  loyalCollaborationIncludesJustCriticism : Bool
  citizenDutyTruthJusticeSolidarityFreedom : Bool
  patriotismBelongsToOrderOfCharity : Bool
  civicDutyObligatory : CivicDutyKind → Bool
  prosperousNationsWelcomeImmigrants : Bool
  hostProtectsGuestNaturalRights : Bool
  authoritiesMaySetCommonGoodConditions : Bool
  immigrantsRespectHeritageObeyShareBurdens : Bool
  conscientiousRefusalOfUnjustDirectives : Bool
  obeyGodRatherThanMen : Bool
  stillFulfillObjectiveCommonGoodUnderOppression : Bool
  defendRightsWithinNaturalLawAndGospel : Bool
  armedResistanceRequiresAllFiveConditions : Bool
  institutionsReflectVisionOfMan : Bool
  rejectingGodTendsTowardTotalitarianism : Bool
  churchDistinctFromPoliticalCommunity : Bool
  churchSignAndSafeguardOfTranscendence : Bool
  churchEncouragesPoliticalFreedom : Bool
  churchPassesMoralJudgmentOnPolitics : Bool
  churchUsesOnlyGospelMeans : Bool
  -- Sample directive & resistance assessments (toggleable for mutants)
  sampleJustDirective : CanonicalCivilDirective
  sampleUnjustDirective : CanonicalCivilDirective
  sampleResistanceFourOfFive : ArmedResistanceConditions
  sampleResistanceFiveOfFive : ArmedResistanceConditions
  -- Unconstrained external *In Brief* `B64` bridge targets (`IP-2340 .. IP-2345`)
  /-- @provenance ccc_id=2247 span=0..57 register=R3_DEONTIC -/
  inBrief2247_directCommandToHonorParents : Prop
  /-- @provenance ccc_id=2249 span=0..193 register=R3_DEONTIC -/
  inBrief2249_covenantEstablishesFamilyOrderedToEnds : Prop
  /-- @provenance ccc_id=2250 span=0..165 register=R3_DEONTIC -/
  inBrief2250_societyWellbeingDependsOnHealthyFamily : Prop
  /-- @provenance ccc_id=2253 span=0..155 register=R3_DEONTIC -/
  inBrief2253_parentalRespectWelcomesVocationsInChrist : Prop
  /-- @provenance ccc_id=2254 span=0..133 register=R3_DEONTIC -/
  inBrief2254_authoritySecuresFreedomConditions : Prop
  /-- @provenance ccc_id=2257 span=0..167 register=R3_DEONTIC -/
  inBrief2257_absentGospelLightRisksTotalitarianism : Prop

/-! ## Section 3: Frozen Canonical Body Constraints (`CanonicalFourthCommandmentBody`) -/

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2197 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2198 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2199 span=0..685 register=R3_DEONTIC
@provenance ccc_id=2200 span=0..357 register=R3_DEONTIC
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2206 span=0..346 register=R3_DEONTIC
@provenance ccc_id=2207 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2208 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2209 span=0..365 register=R3_DEONTIC
@provenance ccc_id=2210 span=0..366 register=R3_DEONTIC
@provenance ccc_id=2211 span=0..910 register=R3_DEONTIC
@provenance ccc_id=2212 span=0..606 register=R3_DEONTIC
@provenance ccc_id=2213 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2214 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2215 span=0..425 register=R3_DEONTIC
@provenance ccc_id=2216 span=0..352 register=R3_DEONTIC
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
@provenance ccc_id=2219 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2220 span=0..413 register=R3_DEONTIC
@provenance ccc_id=2221 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2222 span=0..203 register=R3_DEONTIC
@provenance ccc_id=2223 span=0..940 register=R3_DEONTIC
@provenance ccc_id=2224 span=0..224 register=R3_DEONTIC
@provenance ccc_id=2225 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2226 span=0..594 register=R3_DEONTIC
@provenance ccc_id=2227 span=0..261 register=R3_DEONTIC
@provenance ccc_id=2228 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2229 span=0..436 register=R3_DEONTIC
@provenance ccc_id=2230 span=0..552 register=R3_DEONTIC
@provenance ccc_id=2231 span=0..226 register=R3_DEONTIC
@provenance ccc_id=2232 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2233 span=0..427 register=R3_DEONTIC
@provenance ccc_id=2234 span=0..209 register=R3_DEONTIC
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2236 span=0..475 register=R3_DEONTIC
@provenance ccc_id=2237 span=0..525 register=R3_DEONTIC
@provenance ccc_id=2238 span=0..481 register=R3_DEONTIC
@provenance ccc_id=2239 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2240 span=0..824 register=R3_DEONTIC
@provenance ccc_id=2241 span=0..771 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
@provenance ccc_id=2243 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2244 span=0..946 register=R3_DEONTIC
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
Frozen canonical Body constraints scoped strictly to `CCC 2196..2246`.
Leaves all six external `B64` bridge targets (`inBrief2247_* .. inBrief2257_*`) unconstrained.
-/
structure CanonicalFourthCommandmentBody (M : CanonicalFourthCommandmentModel) : Prop where
  -- Kernel singleton canonicality
  creator_canonical : M.creator.isInfinite = true ∧ M.creator.isSimple = true ∧ M.creator.isEternal = true
  ecclesial_canonical : M.ecclesial.isCanonical = true
  matrimony_canonical : M.matrimonialCovenant.isValidMarriage = true
  virtue_canonical : M.virtueHabit.isCanonical = true
  lawHierarchy_canonical : M.lawHierarchy.isCanonical = true
  socialJustice_canonical : M.socialJusticePrinciples.isCanonical = true
  preceptPolarity_canonical : M.moralPreceptPolarity.isCanonical = true
  -- Non-degeneracy across person, act, authority, and family carriers
  persons_distinct : M.minorPerson ≠ M.adultChildPerson
  acts_distinct : M.refusalAct ≠ M.disorderedMandateAct ∧ M.refusalAct ≠ M.justWageAct
  authorities_distinct : M.parentAuthority ≠ M.civilAuthority
  familyMembers_distinct : M.spouseMember ≠ M.childMember
  -- Decoupled `personLedger` status consistency
  minor_living_and_baptized : M.personIsLiving M.minorPerson = true ∧ M.personIsBaptized M.minorPerson = true
  adult_living_and_married : M.personIsLiving M.adultChildPerson = true ∧ M.personIsMarriedInCovenant M.adultChildPerson = true
  citizen_in_grace_and_savable : M.personHasSanctifyingGrace M.citizenPerson = true ∧ M.personCanBeSaved M.citizenPerson = true
  -- Kernel act evaluations (decoupled from `personLedger` identity)
  refusalAct_good : (M.toKernelAct M.refusalAct).evaluateObjective = .morallyGood
  justWageAct_good : (M.toKernelAct M.justWageAct).evaluateObjective = .morallyGood
  disorderedAct_evil :
    (M.toKernelAct M.disorderedMandateAct).isDeliberate = true ∧
    (M.toKernelAct M.disorderedMandateAct).object.isIntrinsicallyDisordered = true
  -- §1 Scope (`CCC 2196..2200`)
  c2196_table : M.openingTable = .secondTableLoveOfNeighbor ∧ M.groundsDoubleLoveCommand = true ∧ M.loveFulfillsLaw = true
  c2197_order : M.orderedAfterLoveOfGod = true ∧ M.parentsHonoredForLifeAndFaith = true ∧ M.legitimateAuthoritiesHonoredForOurGood = true
  c2198_positive : M.scopePolarityKind = .positiveAffirmative ∧ M.positiveDutyFormulation = true ∧ M.introducesSubsequentNeighborPrecepts = true ∧ M.foundationOfSocialDoctrine = true
  c2199_scope : M.addressedExpresslyToChildren = true ∧ M.extendsToKinshipAndElders = true ∧ (∀ s, s ≠ .ecclesial → M.extendsToSphere s = true) ∧ (∀ r, M.relatesBothDirections r = true) ∧ M.includesReciprocalDutyOfSuperiors = true
  c2200_fruits : M.yieldsSpiritualAndTemporalFruits = true ∧ M.neglectHarmsCommunitiesAndPersons = true
  -- §2 Family in God's Plan (`CCC 2201..2206`)
  c2201_conjugal : M.spousalConsentEstablishesUnion = true ∧ M.orderedToGoodOfSpouses = true ∧ M.orderedToProcreationAndEducation = true ∧ M.manAndWomanWithChildrenFormsFamily = true ∧ M.createsPrimordialFamilyResponsibilities = true
  c2202_priority : M.priorToPublicAuthorityRecognition = true ∧ M.publicAuthorityObligedToRecognize = true ∧ M.referencePointForFamilyForms = true
  c2203_dignity : M.divinelyInstitutedFundamentalConstitution = true ∧ (∀ r, M.equalPersonalDignity r = true) ∧ M.holdsInherentRightsAndDutiesForCommonGood = true
  c2204_domesticChurch : M.domesticChurchRealizesEcclesialCommunion = true ∧ M.communityOfFaithHopeCharity = true
  c2205_trinityImage : M.imageOfTrinitarianCommunion = true ∧ M.reflectsPaternalCreationInUpbringing = true ∧ M.sharesPrayerScriptureAndMission = true
  c2206_deliberation : M.mutualAffectionRespectAndDeliberation = true
  -- §3 Family and Society (`CCC 2207..2213`)
  c2207_cell : M.originalCellOfSocialLife = true ∧ M.fostersFreedomSecurityFraternity = true ∧ M.initiatesIntoMoralAndSocialLife = true
  c2208_care : M.caresForYoungOldSickPoor = true
  c2209_subsidiarity : M.subsidiaryAidWhenFamilyUnable = true ∧ M.largerBodiesMustNotUsurpPrerogatives = true
  c2210_civilDuty : M.civilDutyToStrengthenMarriageAndMorality = true
  c2211_charter : (∀ d, M.politicalDutyEnsured d = true) ∧ M.politicalCharter.allGuaranteed = true
  c2212_personal : (∀ s, M.relationIsPersonal s = true) ∧ M.neighborNotReducedToCollectiveUnit = true
  c2213_goodWill : M.governanceNeedsGoodWillBeyondContracts = true
  -- §4 Duties of Children (`CCC 2214..2220`)
  c2214_fatherhood : M.honorGroundedInDivineFatherhood = true
  c2215_piety : M.filialPietyFlowsFromGratitude = true
  c2216_docility : M.docilityAndOpennessToInstruction = true
  c2217_obedience : M.minorObeysLawfulDirections = true ∧ M.obeysReasonableEntrustedTeachers = true ∧ M.mustRefuseMorallyWrongOrder = true ∧ M.emancipationEndsObedienceNotRespect = true
  c2218_support : M.respectRootedInFearOfGod = true ∧ M.adultMaterialAndMoralSupportInNeed = true
  c2219_harmony : M.promotesSiblingAndFamilyHarmony = true
  c2220_faithGratitude : M.specialGratitudeForGiftOfFaith = true
  -- §5 Duties of Parents (`CCC 2221..2233`)
  c2221_education : M.educationPrimordialAndInalienable = true
  c2222_persons : M.childrenRespectedAsPersonsAndGodsChildren = true
  c2223_home : M.homeOfTendernessForgivenessAndService = true ∧ M.subordinatesMaterialToSpiritualDimensions = true ∧ M.goodExampleAcknowledgesFailingsNoProvocation = true
  c2224_solidarity : M.initiatesIntoSolidarityAndGuardsAgainstDegradation = true
  c2225_heralds : M.firstHeraldsByMarriageGrace = true
  c2226_catechesis : M.earlyFamilyCatechesisAndParishLiturgy = true
  c2227_sanctify : M.childrenSanctifyParentsAndMutualForgiveness = true
  c2228_careFreedom : M.physicalSpiritualCareAndEducationInFreedom = true
  c2229_schoolChoice : M.fundamentalRightToChooseSchool = true ∧ M.publicAuthoritiesGuaranteeSchoolChoice = true
  c2230_vocation : M.adultChoiceOfProfessionAndSpouseWithoutPressure = true
  c2231_singleService : M.nonMarriedHonorableServiceValued = true
  c2232_followJesus : M.familyTiesImportantNotAbsolute = true ∧ M.firstChristianVocationIsFollowJesus = true
  c2233_consecrated : M.welcomeConsecratedAndPriestlyVocations = true
  parental_domains_all : ∀ d, M.parentalDomainFulfilled d = true
  -- §6 Civil Authority, Resistance & Church-State (`CCC 2234..2246`)
  c2234_fromGod : M.authorityReceivedFromGodForGood = true
  c2235_service : M.authorityExercisedAsService = true ∧ M.measuredByOriginReasonObject = true ∧ M.cannotCommandAgainstDignityOrNaturalLaw = true
  c2236_justice : M.justHierarchyAndDistributiveJustice = true ∧ M.regulationsAvoidPersonalVsCommonConflict = true
  c2237_rights : M.respectsFundamentalRightsAndDisadvantaged = true ∧ M.politicalRightsSuspendedOnlyProportionately = true
  c2238_collaboration : M.loyalCollaborationIncludesJustCriticism = true ∧ M.citizenDutyTruthJusticeSolidarityFreedom = true
  c2239_patriotism : M.patriotismBelongsToOrderOfCharity = true
  c2240_civicDuties : ∀ k, M.civicDutyObligatory k = true
  c2241_migration : M.prosperousNationsWelcomeImmigrants = true ∧ M.hostProtectsGuestNaturalRights = true ∧ M.authoritiesMaySetCommonGoodConditions = true ∧ M.immigrantsRespectHeritageObeyShareBurdens = true
  c2242_refusal : M.conscientiousRefusalOfUnjustDirectives = true ∧ M.obeyGodRatherThanMen = true ∧ M.stillFulfillObjectiveCommonGoodUnderOppression = true ∧ M.defendRightsWithinNaturalLawAndGospel = true
  c2243_resistance : M.armedResistanceRequiresAllFiveConditions = true
  c2244_totalitarianism : M.institutionsReflectVisionOfMan = true ∧ M.rejectingGodTendsTowardTotalitarianism = true
  c2245_churchState : M.churchDistinctFromPoliticalCommunity = true ∧ M.churchSignAndSafeguardOfTranscendence = true ∧ M.churchEncouragesPoliticalFreedom = true
  c2246_moralJudgment : M.churchPassesMoralJudgmentOnPolitics = true ∧ M.churchUsesOnlyGospelMeans = true
  -- Directives & resistance sample consistency
  directives_aligned : M.sampleJustDirective.tracksAligned ∧ M.sampleUnjustDirective.tracksAligned
  sampleJust_isJust : M.sampleJustDirective.consistentWithNaturalLaw = true ∧ M.sampleJustDirective.respectsFundamentalRights = true ∧ M.sampleJustDirective.consistentWithGospel = true
  sampleUnjust_violatesNaturalLaw : M.sampleUnjustDirective.consistentWithNaturalLaw = false
  sampleResistance_separation : M.sampleResistanceFourOfFive.allMet = false ∧ M.sampleResistanceFiveOfFive.allMet = true

/-! ## Section 4: Substantive Domain & Cross-Cluster Theorems -/

/-- Family priority over state recognition and universal equal personal dignity (`CCC 2202..2203`). -/
theorem canonical_family_prior_to_state_and_equal_dignity
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (r : FamilyMemberRole) :
    M.priorToPublicAuthorityRecognition = true ∧
    M.publicAuthorityObligedToRecognize = true ∧
    M.equalPersonalDignity r = true :=
  ⟨hB.c2202_priority.1, hB.c2202_priority.2.1, hB.c2203_dignity.2.1 r⟩

/-- Domestic church mirrors Trinitarian hypostatic distinctness and ecclesial fullness (`CCC 2204..2205`). -/
theorem canonical_family_trinitarian_and_ecclesial_image
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.ecclesial.hasFullnessOfMeans M.ecclesial.catholicChurch ∧
    M.imageOfTrinitarianCommunion = true := by
  have ht := ousia_identity_does_not_collapse_hypostases M.trinity
  exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, M.ecclesial.catholicHasFullness, hB.c2205_trinityImage.1⟩

/-- Minor obedience stops at morally wrong orders; emancipation ends obedience while keeping respect (`CCC 2217`). -/
theorem canonical_child_obedience_and_emancipation
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (oWrong oAdult : ChildOrder)
    (hwrong : oWrong.isMorallyWrong = true)
    (hadult : oAdult.targetStage = .emancipatedAdult) :
    mustObeyChildOrder oWrong = false ∧
    mustObeyChildOrder oAdult = false ∧
    owesFilialRespect .emancipatedAdult = true ∧
    M.emancipationEndsObedienceNotRespect = true := by
  refine ⟨?_, ?_, rfl, hB.c2217_obedience.2.2.2⟩
  · simp [mustObeyChildOrder, hwrong]
  · simp only [mustObeyChildOrder, hadult]
    rfl

/-- Parents retain school-choice rights and must respect Christ's call above family ties (`CCC 2229..2233`). -/
theorem canonical_parents_school_choice_and_kingdom_priority
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.educationPrimordialAndInalienable = true ∧
    M.fundamentalRightToChooseSchool = true ∧
    M.publicAuthoritiesGuaranteeSchoolChoice = true ∧
    M.firstChristianVocationIsFollowJesus = true ∧
    M.familyTiesImportantNotAbsolute = true ∧
    M.virtueHabit.cardinalExemplar ≠ M.virtueHabit.theologicalExemplar :=
  ⟨hB.c2221_education, hB.c2229_schoolChoice.1, hB.c2229_schoolChoice.2,
    hB.c2232_followJesus.2, hB.c2232_followJesus.1,
    (virtue_cardinal_vs_theological_distinct M.virtueHabit).1⟩

/-- Missing any one of the five cumulative conditions disqualifies armed resistance (`CCC 2243`). -/
theorem canonical_armed_resistance_requires_all_five_conditions
    (r : ArmedResistanceConditions)
    (hmiss :
      r.certainGraveProlongedViolation = false ∨
      r.otherMeansOfRedressExhausted = false ∨
      r.willNotProvokeWorseDisorders = false ∨
      r.wellFoundedHopeOfSuccess = false ∨
      r.noBetterSolutionForeseeable = false) :
    r.allMet = false := by
  rcases hmiss with h1 | h2 | h3 | h4 | h5 <;> simp [ArmedResistanceConditions.allMet, *]

/-- Mutual duties balance welcoming immigrants with common-good conditions and respect for law (`CCC 2241`). -/
theorem canonical_migration_mutual_duties
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.prosperousNationsWelcomeImmigrants = true ∧
    M.hostProtectsGuestNaturalRights = true ∧
    M.authoritiesMaySetCommonGoodConditions = true ∧
    M.immigrantsRespectHeritageObeyShareBurdens = true :=
  hB.c2241_migration

/-- Church and state remain distinct while moral judgment uses strictly Gospel means (`CCC 2245..2246`). -/
theorem canonical_church_distinct_uses_gospel_means
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.churchDistinctFromPoliticalCommunity = true ∧
    M.churchSignAndSafeguardOfTranscendence = true ∧
    M.churchPassesMoralJudgmentOnPolitics = true ∧
    M.churchUsesOnlyGospelMeans = true :=
  ⟨hB.c2245_churchState.1, hB.c2245_churchState.2.1, hB.c2246_moralJudgment.1, hB.c2246_moralJudgment.2⟩

/-- Decoupled `personLedger` status confirms living distinct persons without collapsing lifecycle flags. -/
theorem canonical_personLedger_decoupled_status
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.minorPerson ≠ M.adultChildPerson ∧
    M.personIsLiving M.minorPerson = true ∧
    M.personIsBaptized M.minorPerson = true ∧
    M.personIsMarriedInCovenant M.adultChildPerson = true ∧
    M.personHasSanctifyingGrace M.citizenPerson = true ∧
    M.personCanBeSaved M.citizenPerson = true :=
  ⟨hB.persons_distinct, hB.minor_living_and_baptized.1, hB.minor_living_and_baptized.2,
    hB.adult_living_and_married.2, hB.citizen_in_grace_and_savable.1,
    hB.citizen_in_grace_and_savable.2⟩

/--
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
Cross-cluster bridge connecting `CCC 2235, 2242` with `Kernel.LawHierarchy` and `Kernel.Deontic`
via explicit `IP-2346`: unjust civil directives lack moral binding force, demand conscientious
refusal, map compliance to an objectively evil `MoralAct`, and validate principled refusal as good.
-/
theorem cross_cluster_unjust_civil_law_kernel_bridge
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2346_UnjustCivilLawKernelActBridge M.Act M.toKernelAct M.refusalAct M.disorderedMandateAct)
    (morallyBinding : Bool)
    (hlink : morallyBinding = true →
      M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      M.sampleUnjustDirective.consistentWithNaturalLaw = true) :
    morallyBinding = false ∧
    M.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true ∧
    evaluateCivilDirective M.sampleUnjustDirective.toBlindB = .refuseInConscience ∧
    (M.toKernelAct M.refusalAct).evaluateObjective = .morallyGood ∧
    (M.toKernelAct M.disorderedMandateAct).evaluateObjective = .morallyEvil := by
  have hnobind := unjust_human_law_not_morally_binding M.lawHierarchy hB.lawHierarchy_canonical
    M.sampleUnjustDirective.consistentWithNaturalLaw morallyBinding hlink hB.sampleUnjust_violatesNaturalLaw
  have hrefA : M.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true := by
    simp [CanonicalCivilDirective.toBlindA,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.mustRefuseInConscience,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.isJustAndBinding,
      hB.sampleUnjust_violatesNaturalLaw]
  have hrefB : evaluateCivilDirective M.sampleUnjustDirective.toBlindB = .refuseInConscience :=
    (canonical_directive_refusal_agreement M.sampleUnjustDirective hB.directives_aligned.2).mpr hrefA
  have hevil : (M.toKernelAct M.disorderedMandateAct).evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good (M.toKernelAct M.disorderedMandateAct)
      hip.mandateActIsDeliberateAndDisordered.1 hip.mandateActIsDeliberateAndDisordered.2
  exact ⟨hnobind, hrefA, hrefB, hip.refusalActIsDeliberateAndGood, hevil⟩

/--
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
Cross-pillar bridge connecting `CCC 2201..2202` with Pillar 2 `Kernel.SacramentsExt.MatrimonialCovenant`
via explicit `IP-2347`.
-/
theorem cross_cluster_matrimonial_covenant_family_bridge
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2347_MatrimonialCovenantFamilyBridge M.matrimonialCovenant
      M.spousalConsentEstablishesUnion M.orderedToGoodOfSpouses M.orderedToProcreationAndEducation) :
    M.matrimonialCovenant.isValidMarriage = true ∧
    M.matrimonialCovenant.freeInformedConsent = true ∧
    M.orderedToGoodOfSpouses = true ∧
    M.orderedToProcreationAndEducation = true := by
  have h1 := hip.validCovenantMatchesFamilyConsent hB.c2201_conjugal.1
  have h2 := hip.familyEndsMatchCovenantEnds h1.1
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ## Section 5: *In Brief* `B64` Predicates & Entailments (`CCC 2247..2257`) -/

/-- Bundles all six explicit *In Brief* `B64` implicit-premise bridges (`IP-2340 .. IP-2345`). -/
structure FourthCommandmentInBriefPredicates (M : CanonicalFourthCommandmentModel) : Prop where
  ip2340 : IP2340_DecalogueHonorFormulaBridge
    M.orderedAfterLoveOfGod M.parentsHonoredForLifeAndFaith
    M.addressedExpresslyToChildren M.inBrief2247_directCommandToHonorParents
  ip2341 : IP2341_ConsentToConjugalCovenantBridge
    M.spousalConsentEstablishesUnion M.orderedToGoodOfSpouses
    M.orderedToProcreationAndEducation M.priorToPublicAuthorityRecognition
    M.inBrief2249_covenantEstablishesFamilyOrderedToEnds
  ip2342 : IP2342_FamilyHealthToSocietalWellbeingBridge
    M.originalCellOfSocialLife M.civilDutyToStrengthenMarriageAndMorality
    M.yieldsSpiritualAndTemporalFruits M.inBrief2250_societyWellbeingDependsOnHealthyFamily
  ip2343 : IP2343_DiscipleshipToVocationalRespectBridge
    M.adultChoiceOfProfessionAndSpouseWithoutPressure
    M.firstChristianVocationIsFollowJesus
    M.welcomeConsecratedAndPriestlyVocations
    M.inBrief2253_parentalRespectWelcomesVocationsInChrist
  ip2344 : IP2344_RightsRespectToFreedomConditionsBridge
    M.respectsFundamentalRightsAndDisadvantaged
    M.justHierarchyAndDistributiveJustice
    M.politicalRightsSuspendedOnlyProportionately
    M.inBrief2254_authoritySecuresFreedomConditions
  ip2345 : IP2345_GospelAnthropologyTotalitarianGuardBridge
    M.institutionsReflectVisionOfMan
    M.rejectingGodTendsTowardTotalitarianism
    M.churchSignAndSafeguardOfTranscendence
    M.inBrief2257_absentGospelLightRisksTotalitarianism

/-- @provenance ccc_id=2247 span=0..57 register=R3_DEONTIC -/
theorem body_entails_inBrief2247
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2340_DecalogueHonorFormulaBridge
      M.orderedAfterLoveOfGod M.parentsHonoredForLifeAndFaith
      M.addressedExpresslyToChildren M.inBrief2247_directCommandToHonorParents) :
    M.inBrief2247_directCommandToHonorParents :=
  hip.honorFormulaEntailsDirectCommand hB.c2197_order.1 hB.c2197_order.2.1 hB.c2199_scope.1

/-- @provenance ccc_id=2248 span=0..154 register=R3_DEONTIC -/
theorem body_entails_inBrief2248
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.orderedAfterLoveOfGod = true ∧
    M.parentsHonoredForLifeAndFaith = true ∧
    M.authorityReceivedFromGodForGood = true :=
  ⟨hB.c2197_order.1, hB.c2197_order.2.1, hB.c2234_fromGod⟩

/-- @provenance ccc_id=2249 span=0..193 register=R3_DEONTIC -/
theorem body_entails_inBrief2249
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2341_ConsentToConjugalCovenantBridge
      M.spousalConsentEstablishesUnion M.orderedToGoodOfSpouses
      M.orderedToProcreationAndEducation M.priorToPublicAuthorityRecognition
      M.inBrief2249_covenantEstablishesFamilyOrderedToEnds) :
    M.inBrief2249_covenantEstablishesFamilyOrderedToEnds :=
  hip.consentAndPriorityEstablishCovenantSummary
    hB.c2201_conjugal.1 hB.c2201_conjugal.2.1 hB.c2201_conjugal.2.2.1 hB.c2202_priority.1

/-- @provenance ccc_id=2250 span=0..165 register=R3_DEONTIC -/
theorem body_entails_inBrief2250
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2342_FamilyHealthToSocietalWellbeingBridge
      M.originalCellOfSocialLife M.civilDutyToStrengthenMarriageAndMorality
      M.yieldsSpiritualAndTemporalFruits M.inBrief2250_societyWellbeingDependsOnHealthyFamily) :
    M.inBrief2250_societyWellbeingDependsOnHealthyFamily :=
  hip.socialCellAndDutyEntailWellbeingDependence
    hB.c2207_cell.1 hB.c2210_civilDuty hB.c2200_fruits.1

/-- @provenance ccc_id=2251 span=0..132 register=R3_DEONTIC -/
theorem body_entails_inBrief2251
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.filialPietyFlowsFromGratitude = true ∧
    M.minorObeysLawfulDirections = true ∧
    M.adultMaterialAndMoralSupportInNeed = true ∧
    M.promotesSiblingAndFamilyHarmony = true :=
  ⟨hB.c2215_piety, hB.c2217_obedience.1, hB.c2218_support.2, hB.c2219_harmony⟩

/-- @provenance ccc_id=2252 span=0..221 register=R3_DEONTIC -/
theorem body_entails_inBrief2252
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.educationPrimordialAndInalienable = true ∧
    M.earlyFamilyCatechesisAndParishLiturgy = true ∧
    M.physicalSpiritualCareAndEducationInFreedom = true ∧
    M.virtueHabit.isCanonical = true :=
  ⟨hB.c2221_education, hB.c2226_catechesis, hB.c2228_careFreedom, hB.virtue_canonical⟩

/-- @provenance ccc_id=2253 span=0..155 register=R3_DEONTIC -/
theorem body_entails_inBrief2253
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2343_DiscipleshipToVocationalRespectBridge
      M.adultChoiceOfProfessionAndSpouseWithoutPressure
      M.firstChristianVocationIsFollowJesus
      M.welcomeConsecratedAndPriestlyVocations
      M.inBrief2253_parentalRespectWelcomesVocationsInChrist) :
    M.inBrief2253_parentalRespectWelcomesVocationsInChrist :=
  hip.discipleshipPrimacyUnifiesVocationalRespect
    hB.c2230_vocation hB.c2232_followJesus.2 hB.c2233_consecrated

/-- @provenance ccc_id=2254 span=0..133 register=R3_DEONTIC -/
theorem body_entails_inBrief2254
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2344_RightsRespectToFreedomConditionsBridge
      M.respectsFundamentalRightsAndDisadvantaged
      M.justHierarchyAndDistributiveJustice
      M.politicalRightsSuspendedOnlyProportionately
      M.inBrief2254_authoritySecuresFreedomConditions) :
    M.inBrief2254_authoritySecuresFreedomConditions :=
  hip.rightsAndJusticeEntailFreedomConditions
    hB.c2237_rights.1 hB.c2236_justice.1 hB.c2237_rights.2

/-- @provenance ccc_id=2255 span=0..135 register=R3_DEONTIC -/
theorem body_entails_inBrief2255
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.loyalCollaborationIncludesJustCriticism = true ∧
    M.citizenDutyTruthJusticeSolidarityFreedom = true ∧
    M.patriotismBelongsToOrderOfCharity = true ∧
    (∀ k : CivicDutyKind, M.civicDutyObligatory k = true) :=
  ⟨hB.c2238_collaboration.1, hB.c2238_collaboration.2, hB.c2239_patriotism, hB.c2240_civicDuties⟩

/-- @provenance ccc_id=2256 span=0..190 register=R3_DEONTIC -/
theorem body_entails_inBrief2256
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    M.conscientiousRefusalOfUnjustDirectives = true ∧
    M.obeyGodRatherThanMen = true ∧
    M.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true ∧
    evaluateCivilDirective M.sampleUnjustDirective.toBlindB = .refuseInConscience := by
  have hrefA : M.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true := by
    simp [CanonicalCivilDirective.toBlindA,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.mustRefuseInConscience,
      FormalCCC.BlindA.Pillar3.FourthCommandment.CivilDirective.isJustAndBinding,
      hB.sampleUnjust_violatesNaturalLaw]
  have hrefB := (canonical_directive_refusal_agreement M.sampleUnjustDirective hB.directives_aligned.2).mpr hrefA
  exact ⟨hB.c2242_refusal.1, hB.c2242_refusal.2.1, hrefA, hrefB⟩

/-- @provenance ccc_id=2257 span=0..167 register=R3_DEONTIC -/
theorem body_entails_inBrief2257
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M)
    (hip : IP2345_GospelAnthropologyTotalitarianGuardBridge
      M.institutionsReflectVisionOfMan
      M.rejectingGodTendsTowardTotalitarianism
      M.churchSignAndSafeguardOfTranscendence
      M.inBrief2257_absentGospelLightRisksTotalitarianism) :
    M.inBrief2257_absentGospelLightRisksTotalitarianism :=
  hip.missingTranscendentLightRisksTotalitarianism
    hB.c2244_totalitarianism.1 hB.c2244_totalitarianism.2 hB.c2245_churchState.2.1

/-- Master *In Brief* `B64` entailment theorem (`CCC 2247..2257`). -/
theorem body_entails_fourthCommandment_inBrief
    (M : CanonicalFourthCommandmentModel)
    (hB : CanonicalFourthCommandmentBody M)
    (hP : FourthCommandmentInBriefPredicates M) :
    M.inBrief2247_directCommandToHonorParents ∧
    (M.orderedAfterLoveOfGod = true ∧ M.authorityReceivedFromGodForGood = true) ∧
    M.inBrief2249_covenantEstablishesFamilyOrderedToEnds ∧
    M.inBrief2250_societyWellbeingDependsOnHealthyFamily ∧
    (M.filialPietyFlowsFromGratitude = true ∧ M.minorObeysLawfulDirections = true) ∧
    (M.educationPrimordialAndInalienable = true ∧ M.earlyFamilyCatechesisAndParishLiturgy = true) ∧
    M.inBrief2253_parentalRespectWelcomesVocationsInChrist ∧
    M.inBrief2254_authoritySecuresFreedomConditions ∧
    (M.citizenDutyTruthJusticeSolidarityFreedom = true ∧ M.patriotismBelongsToOrderOfCharity = true) ∧
    (M.conscientiousRefusalOfUnjustDirectives = true ∧ M.obeyGodRatherThanMen = true) ∧
    M.inBrief2257_absentGospelLightRisksTotalitarianism :=
  ⟨body_entails_inBrief2247 M hB hP.ip2340,
   ⟨(body_entails_inBrief2248 M hB).1, (body_entails_inBrief2248 M hB).2.2⟩,
   body_entails_inBrief2249 M hB hP.ip2341,
   body_entails_inBrief2250 M hB hP.ip2342,
   ⟨(body_entails_inBrief2251 M hB).1, (body_entails_inBrief2251 M hB).2.1⟩,
   ⟨(body_entails_inBrief2252 M hB).1, (body_entails_inBrief2252 M hB).2.1⟩,
   body_entails_inBrief2253 M hB hP.ip2343,
   body_entails_inBrief2254 M hB hP.ip2344,
   ⟨(body_entails_inBrief2255 M hB).2.1, (body_entails_inBrief2255 M hB).2.2.1⟩,
   ⟨(body_entails_inBrief2256 M hB).1, (body_entails_inBrief2256 M hB).2.1⟩,
   body_entails_inBrief2257 M hB hP.ip2345⟩

/-! ## Section 6: Lossless Dual-Blind Reconciliation Projections (`BlindA` & `BlindB`) -/

/-- Lossless projection from canonical adjudicated state into Track A's `FourthCommandmentSystem`. -/
def canonical_to_blindA_system
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.FourthCommandment.FourthCommandmentSystem :=
  { scope :=
      { preceptPolarity := M.moralPreceptPolarity
        openingTable := M.openingTable.toBlindA
        groundsDoubleLoveCommand := M.groundsDoubleLoveCommand
        orderedAfterLoveOfGod := M.orderedAfterLoveOfGod
        positiveDutyFormulation := M.positiveDutyFormulation
        introducesSubsequentNeighborPrecepts := M.introducesSubsequentNeighborPrecepts
        foundationOfSocialDoctrine := M.foundationOfSocialDoctrine
        relatesBothDirections := M.relatesBothDirections
        allRelationsReciprocal := hB.c2199_scope.2.2.2.1
        yieldsSpiritualAndTemporalFruits := M.yieldsSpiritualAndTemporalFruits
        neglectHarmsCommunitiesAndPersons := M.neglectHarmsCommunitiesAndPersons }
    family :=
      { creator := M.creator
        trinity := M.trinity
        ecclesial := M.ecclesial
        spousalConsentEstablishesUnion := M.spousalConsentEstablishesUnion
        orderedToGoodOfSpouses := M.orderedToGoodOfSpouses
        orderedToProcreationAndEducation := M.orderedToProcreationAndEducation
        manAndWomanWithChildrenFormsFamily := M.manAndWomanWithChildrenFormsFamily
        priorToPublicAuthorityRecognition := M.priorToPublicAuthorityRecognition
        publicAuthorityObligedToRecognize := M.publicAuthorityObligedToRecognize
        referencePointForFamilyForms := M.referencePointForFamilyForms
        divinelyInstitutedFundamentalConstitution := M.divinelyInstitutedFundamentalConstitution
        equalPersonalDignity := M.equalPersonalDignity
        allMembersEqualDignity := hB.c2203_dignity.2.1
        domesticChurchRealizesEcclesialCommunion := M.domesticChurchRealizesEcclesialCommunion
        communityOfFaithHopeCharity := M.communityOfFaithHopeCharity
        imageOfTrinitarianCommunion := M.imageOfTrinitarianCommunion
        reflectsPaternalCreationInUpbringing := M.reflectsPaternalCreationInUpbringing
        sharesPrayerScriptureAndMission := M.sharesPrayerScriptureAndMission
        mutualAffectionRespectAndDeliberation := M.mutualAffectionRespectAndDeliberation }
    society :=
      { socialJustice := M.socialJusticePrinciples
        originalCellOfSocialLife := M.originalCellOfSocialLife
        fostersFreedomSecurityFraternity := M.fostersFreedomSecurityFraternity
        initiatesIntoMoralAndSocialLife := M.initiatesIntoMoralAndSocialLife
        caresForYoungOldSickPoor := M.caresForYoungOldSickPoor
        subsidiaryAidWhenFamilyUnable := M.subsidiaryAidWhenFamilyUnable
        largerBodiesMustNotUsurpPrerogatives := M.largerBodiesMustNotUsurpPrerogatives
        civilDutyToStrengthenMarriageAndMorality := M.civilDutyToStrengthenMarriageAndMorality
        politicalDutyEnsured := M.politicalDutyEnsured
        allPoliticalDutiesEnsured := hB.c2211_charter.1
        relationIsPersonal := M.relationIsPersonal
        allRelationsPersonal := hB.c2212_personal.1
        neighborNotReducedToCollectiveUnit := M.neighborNotReducedToCollectiveUnit
        governanceNeedsGoodWillBeyondContracts := M.governanceNeedsGoodWillBeyondContracts }
    children :=
      { honorGroundedInDivineFatherhood := M.honorGroundedInDivineFatherhood
        filialPietyFlowsFromGratitude := M.filialPietyFlowsFromGratitude
        docilityAndOpennessToInstruction := M.docilityAndOpennessToInstruction
        minorObeysLawfulDirections := M.minorObeysLawfulDirections
        obeysReasonableEntrustedTeachers := M.obeysReasonableEntrustedTeachers
        mustRefuseMorallyWrongOrder := M.mustRefuseMorallyWrongOrder
        emancipationEndsObedienceNotRespect := M.emancipationEndsObedienceNotRespect
        respectRootedInFearOfGod := M.respectRootedInFearOfGod
        adultMaterialAndMoralSupportInNeed := M.adultMaterialAndMoralSupportInNeed
        promotesSiblingAndFamilyHarmony := M.promotesSiblingAndFamilyHarmony
        specialGratitudeForGiftOfFaith := M.specialGratitudeForGiftOfFaith }
    parents :=
      { virtues := M.virtueHabit
        educationPrimordialAndInalienable := M.educationPrimordialAndInalienable
        childrenRespectedAsPersonsAndGodsChildren := M.childrenRespectedAsPersonsAndGodsChildren
        homeOfTendernessForgivenessAndService := M.homeOfTendernessForgivenessAndService
        subordinatesMaterialToSpiritualDimensions := M.subordinatesMaterialToSpiritualDimensions
        goodExampleAcknowledgesFailingsNoProvocation := M.goodExampleAcknowledgesFailingsNoProvocation
        initiatesIntoSolidarityAndGuardsAgainstDegradation := M.initiatesIntoSolidarityAndGuardsAgainstDegradation
        firstHeraldsByMarriageGrace := M.firstHeraldsByMarriageGrace
        earlyFamilyCatechesisAndParishLiturgy := M.earlyFamilyCatechesisAndParishLiturgy
        childrenSanctifyParentsAndMutualForgiveness := M.childrenSanctifyParentsAndMutualForgiveness
        physicalSpiritualCareAndEducationInFreedom := M.physicalSpiritualCareAndEducationInFreedom
        fundamentalRightToChooseSchool := M.fundamentalRightToChooseSchool
        publicAuthoritiesGuaranteeSchoolChoice := M.publicAuthoritiesGuaranteeSchoolChoice
        adultChoiceOfProfessionAndSpouseWithoutPressure := M.adultChoiceOfProfessionAndSpouseWithoutPressure
        nonMarriedHonorableServiceValued := M.nonMarriedHonorableServiceValued
        familyTiesImportantNotAbsolute := M.familyTiesImportantNotAbsolute
        firstChristianVocationIsFollowJesus := M.firstChristianVocationIsFollowJesus
        welcomeConsecratedAndPriestlyVocations := M.welcomeConsecratedAndPriestlyVocations
        domainFulfilled := M.parentalDomainFulfilled
        allDomainsFulfilled := hB.parental_domains_all }
    civil :=
      { lawHierarchy := M.lawHierarchy
        socialJustice := M.socialJusticePrinciples
        ecclesial := M.ecclesial
        authorityReceivedFromGodForGood := M.authorityReceivedFromGodForGood
        authorityExercisedAsService := M.authorityExercisedAsService
        measuredByOriginReasonObject := M.measuredByOriginReasonObject
        cannotCommandAgainstDignityOrNaturalLaw := M.cannotCommandAgainstDignityOrNaturalLaw
        justHierarchyAndDistributiveJustice := M.justHierarchyAndDistributiveJustice
        regulationsAvoidPersonalVsCommonConflict := M.regulationsAvoidPersonalVsCommonConflict
        respectsFundamentalRightsAndDisadvantaged := M.respectsFundamentalRightsAndDisadvantaged
        politicalRightsSuspendedOnlyProportionately := M.politicalRightsSuspendedOnlyProportionately
        loyalCollaborationIncludesJustCriticism := M.loyalCollaborationIncludesJustCriticism
        patriotismBelongsToOrderOfCharity := M.patriotismBelongsToOrderOfCharity
        civicDutyObligatory := M.civicDutyObligatory
        allCivicDutiesObligatory := hB.c2240_civicDuties
        prosperousNationsWelcomeImmigrants := M.prosperousNationsWelcomeImmigrants
        authoritiesMaySetCommonGoodConditions := M.authoritiesMaySetCommonGoodConditions
        immigrantsRespectHeritageObeyShareBurdens := M.immigrantsRespectHeritageObeyShareBurdens
        conscientiousRefusalOfUnjustDirectives := M.conscientiousRefusalOfUnjustDirectives
        obeyGodRatherThanMen := M.obeyGodRatherThanMen
        stillFulfillObjectiveCommonGoodUnderOppression := M.stillFulfillObjectiveCommonGoodUnderOppression
        defendRightsWithinNaturalLawAndGospel := M.defendRightsWithinNaturalLawAndGospel
        armedResistanceRequiresAllFiveConditions := M.armedResistanceRequiresAllFiveConditions
        institutionsReflectVisionOfMan := M.institutionsReflectVisionOfMan
        rejectingGodTendsTowardTotalitarianism := M.rejectingGodTendsTowardTotalitarianism
        churchDistinctFromPoliticalCommunity := M.churchDistinctFromPoliticalCommunity
        churchSignAndSafeguardOfTranscendence := M.churchSignAndSafeguardOfTranscendence
        churchEncouragesPoliticalFreedom := M.churchEncouragesPoliticalFreedom
        churchPassesMoralJudgmentOnPolitics := M.churchPassesMoralJudgmentOnPolitics
        churchUsesOnlyGospelMeans := M.churchUsesOnlyGospelMeans } }

/-- The Track A projection satisfies `BlindA.FourthCommandmentSystem.isCanonical = true`. -/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    (canonical_to_blindA_system M hB).isCanonical = true := by
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.FourthCommandmentSystem.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.FourthCommandmentScope.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.FamilyInGodsPlan.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.FamilyAndSociety.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.DutiesOfChildren.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.DutiesOfParents.isCanonical
  unfold FormalCCC.BlindA.Pillar3.FourthCommandment.CivilAuthorityOrder.isCanonical
  simp only [canonical_to_blindA_system, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [hB.preceptPolarity_canonical, hB.c2196_table.1, CanonicalDecalogueTable.toBlindA,
      hB.c2196_table.2.1, hB.c2197_order.1, hB.c2198_positive.2.1, hB.c2198_positive.2.2.1,
      hB.c2198_positive.2.2.2, hB.c2200_fruits.1, hB.c2200_fruits.2]
    decide
  · simp [hB.creator_canonical.1, hB.creator_canonical.2.1, hB.creator_canonical.2.2,
      hB.ecclesial_canonical, hB.c2201_conjugal.1, hB.c2201_conjugal.2.1, hB.c2201_conjugal.2.2.1,
      hB.c2201_conjugal.2.2.2.1, hB.c2202_priority.1, hB.c2202_priority.2.1,
      hB.c2202_priority.2.2, hB.c2203_dignity.1, hB.c2204_domesticChurch.1,
      hB.c2204_domesticChurch.2, hB.c2205_trinityImage.1, hB.c2205_trinityImage.2.1,
      hB.c2205_trinityImage.2.2, hB.c2206_deliberation]
  · simp [hB.socialJustice_canonical, hB.c2207_cell.1, hB.c2207_cell.2.1, hB.c2207_cell.2.2,
      hB.c2208_care, hB.c2209_subsidiarity.1, hB.c2209_subsidiarity.2, hB.c2210_civilDuty,
      hB.c2212_personal.2, hB.c2213_goodWill]
  · simp [hB.c2214_fatherhood, hB.c2215_piety, hB.c2216_docility, hB.c2217_obedience.1,
      hB.c2217_obedience.2.1, hB.c2217_obedience.2.2.1, hB.c2217_obedience.2.2.2,
      hB.c2218_support.1, hB.c2218_support.2, hB.c2219_harmony, hB.c2220_faithGratitude]
  · simp [hB.virtue_canonical, hB.c2221_education, hB.c2222_persons, hB.c2223_home.1,
      hB.c2223_home.2.1, hB.c2223_home.2.2, hB.c2224_solidarity, hB.c2225_heralds,
      hB.c2226_catechesis, hB.c2227_sanctify, hB.c2228_careFreedom, hB.c2229_schoolChoice.1,
      hB.c2229_schoolChoice.2, hB.c2230_vocation, hB.c2231_singleService,
      hB.c2232_followJesus.1, hB.c2232_followJesus.2, hB.c2233_consecrated]
  · simp [hB.lawHierarchy_canonical, hB.socialJustice_canonical, hB.ecclesial_canonical,
      hB.c2234_fromGod, hB.c2235_service.1, hB.c2235_service.2.1, hB.c2235_service.2.2,
      hB.c2236_justice.1, hB.c2236_justice.2, hB.c2237_rights.1, hB.c2237_rights.2,
      hB.c2238_collaboration.1, hB.c2239_patriotism, hB.c2241_migration.1,
      hB.c2241_migration.2.2.1, hB.c2241_migration.2.2.2, hB.c2242_refusal.1,
      hB.c2242_refusal.2.1, hB.c2242_refusal.2.2.1, hB.c2242_refusal.2.2.2,
      hB.c2243_resistance, hB.c2244_totalitarianism.1, hB.c2244_totalitarianism.2,
      hB.c2245_churchState.1, hB.c2245_churchState.2.1, hB.c2245_churchState.2.2,
      hB.c2246_moralJudgment.1, hB.c2246_moralJudgment.2]

/-- Soundness of Track A's *In Brief* theorems on the projected canonical system. -/
theorem canonical_to_blindA_inBrief_sound
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    let sA := canonical_to_blindA_system M hB
    sA.isCanonical = true ∧
    sA.children.honorGroundedInDivineFatherhood = true ∧
    sA.scope.orderedAfterLoveOfGod = true ∧
    sA.family.spousalConsentEstablishesUnion = true ∧
    sA.society.originalCellOfSocialLife = true ∧
    sA.civil.conscientiousRefusalOfUnjustDirectives = true ∧
    sA.civil.rejectingGodTendsTowardTotalitarianism = true ∧
    FormalCCC.BlindA.Pillar3.FourthCommandment.bridge_2249_consent_frames_covenant sA ∧
    FormalCCC.BlindA.Pillar3.FourthCommandment.bridge_2250_conjugal_health_drives_society sA ∧
    FormalCCC.BlindA.Pillar3.FourthCommandment.bridge_2253_discipleship_frames_vocational_freedom sA ∧
    FormalCCC.BlindA.Pillar3.FourthCommandment.bridge_2257_gospel_anthropology_guards_against_totalitarianism sA := by
  intro sA
  have hcan := canonical_to_blindA_isCanonical M hB
  refine ⟨hcan, hB.c2214_fatherhood, hB.c2197_order.1, hB.c2201_conjugal.1, hB.c2207_cell.1,
    hB.c2242_refusal.1, hB.c2244_totalitarianism.2, ?_, ?_, ?_, ?_⟩
  · exact fun _ => hB.c2202_priority.1
  · exact fun _ => ⟨hB.c2201_conjugal.2.1, hB.c2201_conjugal.2.2.1⟩
  · exact fun _ => hB.c2230_vocation
  · exact fun _ => hB.c2245_churchState.2.1

/-- Lossless projection from canonical adjudicated state into Track B's `FourthCommandmentSystem`. -/
def canonical_to_blindB_system
    (M : CanonicalFourthCommandmentModel) :
    FormalCCC.BlindB.Pillar3.FourthCommandment.FourthCommandmentSystem :=
  { foundation :=
      { table := M.openingTable.toBlindB
        summedInLoveOfGodAndNeighbor := M.groundsDoubleLoveCommand
        loveFulfillsLaw := M.loveFulfillsLaw
        godHonoredAboveParents := M.orderedAfterLoveOfGod
        parentsHonoredForLifeAndFaith := M.parentsHonoredForLifeAndFaith
        legitimateAuthoritiesHonoredForOurGood := M.legitimateAuthoritiesHonoredForOurGood
        preceptPolarity := M.scopePolarityKind
        introducesLifeMarriageGoodsSpeech := M.introducesSubsequentNeighborPrecepts
        foundsChurchSocialDoctrine := M.foundationOfSocialDoctrine
        addressedExpresslyToChildren := M.addressedExpresslyToChildren
        extendsToKinshipAndElders := M.extendsToKinshipAndElders
        extendsToSphere := M.extendsToSphere
        includesReciprocalDutyOfSuperiors := M.includesReciprocalDutyOfSuperiors
        bringsSpiritualAndTemporalFruits := M.yieldsSpiritualAndTemporalFruits
        neglectCausesHarmToIndividualsAndSociety := M.neglectHarmsCommunitiesAndPersons }
    familyOntology :=
      { trinity := M.trinity
        ecclesial := M.ecclesial
        institutedByCreatorInManAndWoman := M.divinelyInstitutedFundamentalConstitution
        membersEqualInPersonalDignity := M.equalPersonalDignity .husband && M.equalPersonalDignity .wife && M.equalPersonalDignity .child
        holdsInherentRightsAndDutiesForCommonGood := M.holdsInherentRightsAndDutiesForCommonGood
        isDomesticChurchRealization := M.domesticChurchRealizesEcclesialCommunion
        communityOfFaithHopeCharity := M.communityOfFaithHopeCharity
        imagesTrinitarianCommunion := M.imageOfTrinitarianCommunion
        reflectsPaternalCreationInProcreationAndEducation := M.reflectsPaternalCreationInUpbringing
        sharesInPrayerAndSacrificeOfChrist := M.sharesPrayerScriptureAndMission
        carriesEvangelizingMission := M.sharesPrayerScriptureAndMission }
    conjugalOrder :=
      { covenant := M.matrimonialCovenant
        establishedBySpousalConsent := M.spousalConsentEstablishesUnion
        orderedToGoodOfSpouses := M.orderedToGoodOfSpouses
        orderedToProcreationAndEducation := M.orderedToProcreationAndEducation
        createsPrimordialFamilyResponsibilities := M.createsPrimordialFamilyResponsibilities
        priorToPublicAuthorityRecognition := M.priorToPublicAuthorityRecognition
        stateObligedToRecognizeFamily := M.publicAuthorityObligedToRecognize
        servesAsNormalReferencePoint := M.referencePointForFamilyForms
        mutualAffectionAndCommonDeliberation := M.mutualAffectionRespectAndDeliberation
        originalCellOfSocialLife := M.originalCellOfSocialLife
        initiatesMoralValuesAndSocialLife := M.initiatesIntoMoralAndSocialLife
        caresForVulnerableMembers := M.caresForYoungOldSickPoor
        subsidiaryAidWhenFamilyUnable := M.subsidiaryAidWhenFamilyUnable
        largerBodiesMustNotUsurpPrerogatives := M.largerBodiesMustNotUsurpPrerogatives
        civilDutyProtectMarriageAndMorality := M.civilDutyToStrengthenMarriageAndMorality
        politicalCharter := M.politicalCharter
        neighborRecognizedAsPersonNotUnit := M.neighborNotReducedToCollectiveUnit
        rightRelationsRequireGoodWillBeyondContracts := M.governanceNeedsGoodWillBeyondContracts }
    filialDuties :=
      { groundedInDivineFatherhood := M.honorGroundedInDivineFatherhood
        rootedInGratitudeForLifeAndCare := M.filialPietyFlowsFromGratitude
        expressedInDocilityAndObedience := M.docilityAndOpennessToInstruction
        minorObeysOrderedParentalDirections := M.minorObeysLawfulDirections
        minorObeysReasonableTeacherDirections := M.obeysReasonableEntrustedTeachers
        minorMustRefuseMorallyWrongOrder := M.mustRefuseMorallyWrongOrder
        emancipationEndsObedience := M.emancipationEndsObedienceNotRespect
        respectRemainsPerpetualAfterEmancipation := M.respectRootedInFearOfGod
        adultChildGivesMaterialAndMoralSupport := M.adultMaterialAndMoralSupportInNeed
        fostersSiblingAndFamilyHarmony := M.promotesSiblingAndFamilyHarmony
        gratitudeToTransmittersOfFaithAndBaptism := M.specialGratitudeForGiftOfFaith }
    parentalDuties :=
      { fecundityExtendsToMoralAndSpiritualFormation := M.educationPrimordialAndInalienable
        educationRightAndDutyInalienable := M.educationPrimordialAndInalienable
        regardChildrenAsChildrenOfGod := M.childrenRespectedAsPersonsAndGodsChildren
        firstResponsibilityForVirtueEducation := M.homeOfTendernessForgivenessAndService
        goodExampleAndBalancedCorrection := M.goodExampleAcknowledgesFailingsNoProvocation
        initiateIntoSolidarityAndGuardFromHarm := M.initiatesIntoSolidarityAndGuardsAgainstDegradation
        evangelizeAsFirstHeraldsByMarriageGrace := M.firstHeraldsByMarriageGrace
        earlyFaithCatechesisPrayerAndParishLink := M.earlyFamilyCatechesisAndParishLiturgy
        reciprocalHolinessAndMutualForgiveness := M.childrenSanctifyParentsAndMutualForgiveness
        providePhysicalAndSpiritualNeeds := M.physicalSpiritualCareAndEducationInFreedom
        educateInReasonAndFreedom := M.physicalSpiritualCareAndEducationInFreedom
        fundamentalRightToChooseSchool := M.fundamentalRightToChooseSchool
        stateGuaranteesSchoolChoiceConditions := M.publicAuthoritiesGuaranteeSchoolChoice
        noParentalPressureOnCareerOrSpouse := M.adultChoiceOfProfessionAndSpouseWithoutPressure
        respectSingleServiceToFamilyOrGood := M.nonMarriedHonorableServiceValued
        familyTiesImportantYetNotAbsolute := M.familyTiesImportantNotAbsolute
        firstChristianVocationIsFollowJesus := M.firstChristianVocationIsFollowJesus
        welcomeConsecratedOrPriestlyCall := M.welcomeConsecratedAndPriestlyVocations }
    civilOrder :=
      { authorityVestedForGoodFromGod := M.authorityReceivedFromGodForGood
        authorityExercisedAsService := M.authorityExercisedAsService
        boundedByDivineOriginReasonAndObject := M.measuredByOriginReasonObject
        cannotCommandAgainstDignityOrNaturalLaw := M.cannotCommandAgainstDignityOrNaturalLaw
        expressesJustHierarchyAndDistributiveJustice := M.justHierarchyAndDistributiveJustice
        regulationsAvoidSettingSelfAgainstCommonGood := M.regulationsAvoidPersonalVsCommonConflict
        respectsFundamentalHumanRights := M.respectsFundamentalRightsAndDisadvantaged
        citizenPoliticalRightsNotArbitrarilySuspended := M.politicalRightsSuspendedOnlyProportionately
        loyalCollaborationIncludesJustCriticism := M.loyalCollaborationIncludesJustCriticism
        citizenDutyTruthJusticeSolidarityFreedom := M.citizenDutyTruthJusticeSolidarityFreedom
        patriotismBelongsToOrderOfCharity := M.patriotismBelongsToOrderOfCharity
        payTaxesVoteDefendCountryAndPray :=
          M.civicDutyObligatory .payTaxes && M.civicDutyObligatory .exerciseRightToVote &&
          M.civicDutyObligatory .defendCountry && M.civicDutyObligatory .prayForAuthorities
        prosperousNationsWelcomeMigrantsWithinCapacity := M.prosperousNationsWelcomeImmigrants
        hostProtectsGuestNaturalRights := M.hostProtectsGuestNaturalRights
        stateMayRegulateImmigrationForCommonGood := M.authoritiesMaySetCommonGoodConditions
        immigrantsRespectLawsAndShareBurdens := M.immigrantsRespectHeritageObeyShareBurdens
        obligedInConscienceRefuseUnjustDirectives := M.conscientiousRefusalOfUnjustDirectives
        stillFulfillObjectiveCommonGoodUnderOppression := M.stillFulfillObjectiveCommonGoodUnderOppression
        defendRightsWithinNaturalAndGospelLaw := M.defendRightsWithinNaturalLawAndGospel
        armedResistanceRequiresAllFiveConditions := M.armedResistanceRequiresAllFiveConditions
        publicVisionShapesInstitutionJudgment := M.institutionsReflectVisionOfMan
        rejectingObjectiveDivineCriterionRisksTotalitarianism := M.rejectingGodTendsTowardTotalitarianism
        churchPassesMoralJudgmentWhenRightsOrSalvationRequire := M.churchPassesMoralJudgmentOnPolitics
        churchUsesOnlyGospelAlignedMeans := M.churchUsesOnlyGospelMeans }
    churchState :=
      { ecclesial := M.ecclesial
        churchNotConfusedWithPoliticalCommunity := M.churchDistinctFromPoliticalCommunity
        churchSignAndSafeguardOfTranscendence := M.churchSignAndSafeguardOfTranscendence
        respectsAndEncouragesCitizenFreedom := M.churchEncouragesPoliticalFreedom }
    lawHierarchy := M.lawHierarchy
    socialJustice := M.socialJusticePrinciples
    preceptPolarity := M.moralPreceptPolarity }

/-- The Track B projection satisfies `BlindB.FourthCommandmentSystem.isCanonical = true`. -/
theorem canonical_to_blindB_isCanonical
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    (canonical_to_blindB_system M).isCanonical = true := by
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.FourthCommandmentSystem.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.FourthCommandmentFoundation.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.FamilyOntology.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.ConjugalFamilyOrder.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.FilialDuties.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.ParentalDuties.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.CivilAuthorityAndDuties.isCanonical
  unfold FormalCCC.BlindB.Pillar3.FourthCommandment.ChurchStateDistinction.isCanonical
  simp only [canonical_to_blindB_system, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hB.lawHierarchy_canonical⟩,
    hB.socialJustice_canonical⟩, hB.preceptPolarity_canonical⟩
  · have hpar := hB.c2199_scope.2.2.1 .parental (by decide)
    have hedu := hB.c2199_scope.2.2.1 .educational (by decide)
    have hwrk := hB.c2199_scope.2.2.1 .workplace (by decide)
    have hciv := hB.c2199_scope.2.2.1 .civicPolitical (by decide)
    simp [hB.c2196_table.1, CanonicalDecalogueTable.toBlindB, hB.c2196_table.2.1,
      hB.c2196_table.2.2, hB.c2197_order.1, hB.c2197_order.2.1, hB.c2197_order.2.2,
      hB.c2198_positive.1, hB.c2198_positive.2.2.1, hB.c2198_positive.2.2.2,
      hB.c2199_scope.1, hB.c2199_scope.2.1, hpar, hedu, hwrk, hciv,
      hB.c2199_scope.2.2.2.2, hB.c2200_fruits.1, hB.c2200_fruits.2]
    exact ⟨by decide, by decide⟩
  · simp [hB.ecclesial_canonical, hB.c2203_dignity.1, hB.c2203_dignity.2.1 .husband,
      hB.c2203_dignity.2.1 .wife, hB.c2203_dignity.2.1 .child, hB.c2203_dignity.2.2,
      hB.c2204_domesticChurch.1, hB.c2204_domesticChurch.2, hB.c2205_trinityImage.1,
      hB.c2205_trinityImage.2.1, hB.c2205_trinityImage.2.2]
  · simp [hB.matrimony_canonical, hB.c2201_conjugal.1, hB.c2201_conjugal.2.1,
      hB.c2201_conjugal.2.2.1, hB.c2201_conjugal.2.2.2.2, hB.c2202_priority.1,
      hB.c2202_priority.2.1, hB.c2202_priority.2.2, hB.c2206_deliberation,
      hB.c2207_cell.1, hB.c2207_cell.2.2, hB.c2208_care, hB.c2209_subsidiarity.1,
      hB.c2209_subsidiarity.2, hB.c2210_civilDuty, hB.c2211_charter.2,
      hB.c2212_personal.2, hB.c2213_goodWill]
  · simp [hB.c2214_fatherhood, hB.c2215_piety, hB.c2216_docility, hB.c2217_obedience.1,
      hB.c2217_obedience.2.1, hB.c2217_obedience.2.2.1, hB.c2217_obedience.2.2.2,
      hB.c2218_support.1, hB.c2218_support.2, hB.c2219_harmony, hB.c2220_faithGratitude]
  · simp [hB.c2221_education, hB.c2222_persons, hB.c2223_home.1, hB.c2223_home.2.2,
      hB.c2224_solidarity, hB.c2225_heralds, hB.c2226_catechesis, hB.c2227_sanctify,
      hB.c2228_careFreedom, hB.c2229_schoolChoice.1, hB.c2229_schoolChoice.2,
      hB.c2230_vocation, hB.c2231_singleService, hB.c2232_followJesus.1,
      hB.c2232_followJesus.2, hB.c2233_consecrated]
  · simp [hB.c2234_fromGod, hB.c2235_service.1, hB.c2235_service.2.1, hB.c2235_service.2.2,
      hB.c2236_justice.1, hB.c2236_justice.2, hB.c2237_rights.1, hB.c2237_rights.2,
      hB.c2238_collaboration.1, hB.c2238_collaboration.2, hB.c2239_patriotism,
      hB.c2240_civicDuties .payTaxes, hB.c2240_civicDuties .exerciseRightToVote,
      hB.c2240_civicDuties .defendCountry, hB.c2240_civicDuties .prayForAuthorities,
      hB.c2241_migration.1, hB.c2241_migration.2.1, hB.c2241_migration.2.2.1,
      hB.c2241_migration.2.2.2, hB.c2242_refusal.1, hB.c2242_refusal.2.2.1,
      hB.c2242_refusal.2.2.2, hB.c2243_resistance, hB.c2244_totalitarianism.1,
      hB.c2244_totalitarianism.2, hB.c2246_moralJudgment.1, hB.c2246_moralJudgment.2]
  · simp [hB.ecclesial_canonical, hB.c2245_churchState.1, hB.c2245_churchState.2.1,
      hB.c2245_churchState.2.2]

/-- Soundness of Track B's *In Brief* bridges and totalitarian risk classification on the projected system. -/
theorem canonical_to_blindB_inBrief_sound
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    let sB := canonical_to_blindB_system M
    sB.isCanonical = true ∧
    sB.foundation.godHonoredAboveParents = true ∧
    sB.conjugalOrder.covenant.isValidMarriage = true ∧
    sB.civilOrder.obligedInConscienceRefuseUnjustDirectives = true ∧
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .explicitTotalitarian = true ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeHonorFormulaToPrecept sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeFamilyHealthToSocietalWellbeing sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeRightsRespectToFreedomConditions sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeWithoutGospelToTotalitarianism sB := by
  intro sB
  have hcan := canonical_to_blindB_isCanonical M hB
  refine ⟨hcan, hB.c2197_order.1, hB.matrimony_canonical, hB.c2242_refusal.1, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨hB.c2199_scope.1, hB.c2197_order.2.2⟩
  · exact fun _ => hB.c2210_civilDuty
  · exact fun _ => hB.c2237_rights.2
  · exact fun _ => ⟨rfl, rfl⟩

/-- Exact singleton agreement between Track A and Track B projections on `trinity`, `ecclesial`, `lawHierarchy`, `socialJustice`, and `preceptPolarity`. -/
theorem canonical_projections_share_kernel_singletons
    (M : CanonicalFourthCommandmentModel) (hB : CanonicalFourthCommandmentBody M) :
    let sA := canonical_to_blindA_system M hB
    let sB := canonical_to_blindB_system M
    sA.family.trinity = sB.familyOntology.trinity ∧
    sA.family.ecclesial = sB.familyOntology.ecclesial ∧
    sA.civil.ecclesial = sB.churchState.ecclesial ∧
    sA.civil.lawHierarchy = sB.lawHierarchy ∧
    sA.civil.socialJustice = sB.socialJustice ∧
    sA.scope.preceptPolarity = sB.preceptPolarity :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end FormalCCC.Adjudicated.Pillar3.FourthCommandment
