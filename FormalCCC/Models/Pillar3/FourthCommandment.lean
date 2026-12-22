import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3
import FormalCCC.ImplicitPremises.Pillar3.FourthCommandment
import FormalCCC.BlindA.Pillar3.FourthCommandment
import FormalCCC.BlindB.Pillar3.FourthCommandment
import FormalCCC.Adjudicated.Pillar3.FourthCommandment
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_20_FourthCommandment` (`CCC 2196..2257`, `inBriefBlock_64` / `B64`).

Tightened Option B invariants:
1. Projects all eight shared ontological, ecclesial, sacramental, virtue,
   natural-law, social-justice, and precept-polarity singletons directly from
   `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl`.
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, `toKernelAct := Ω₀.toKernelAct`,
   `refusalAct := .unjustLawRefusalAct`, `justWageAct := .justWagePaymentAct`,
   and `disorderedMandateAct := .mortalSinFullConsentAct` by `rfl`, synchronizing
   every `personIs*` predicate strictly to `Ω₀.personLedger`.
3. Instantiates `CanonicalFourthCommandmentBody`, all eight explicit implicit
   premises `IP-2340 .. IP-2347` (including cross-cluster `IP-2346` and
   `IP-2347`), all direct and bridge-parameterized `B64` *In Brief* theorems,
   and lossless projections into both `BlindA` and `BlindB`.
4. Exports strict non-vacuous witnesses (`WIT-2340 .. WIT-2342`).

All comments use original paraphrased prose.
-/

namespace FormalCCC.Models.Pillar3.FourthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.FourthCommandment
open FormalCCC.Adjudicated.Pillar3.FourthCommandment
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.BlindA.Pillar3.FourthCommandment
  (AuthorityRelationKind FamilyMemberRole FamilyProtectionDuty SocialRelationSphere
   ChildLifecycleStage ChildOrder mustObeyChildOrder owesFilialRespect
   ParentalDutyDomain CivicDutyKind ArmedResistanceConditions)
open FormalCCC.BlindB.Pillar3.FourthCommandment
  (AuthoritySphere FamilyRole DirectiveAlignment SocietyWorldview
   MigrationParty FamilyPoliticalCharter ObedienceVerdict
   evaluateCivilDirective societalTotalitarianRisk)

/-! ## Section 1: Concrete Non-Degenerate Carriers & `Ω₀` Exemplars -/

/-- Non-degenerate authority-agent carrier distinguishing parental and civil offices. -/
inductive CanonicalAuthorityAgent where
  | parentHead
  | civilMagistrate
  deriving DecidableEq, Repr, BEq

/-- Non-degenerate family-member carrier distinguishing spouse, child, and elder roles. -/
inductive CanonicalFamilyUnitMember where
  | spouseOne
  | youngChild
  | elderParent
  deriving DecidableEq, Repr, BEq

/-- Living baptized minor exemplar on `Ω₀` in sanctifying grace. -/
def canonicalMinorPerson : Ω₀.Person :=
  ⟨.infantCandidate, .baptizedInGrace⟩

/-- Living baptized adult-child exemplar on `Ω₀` married in sacramental covenant. -/
def canonicalAdultChildPerson : Ω₀.Person :=
  ⟨.adultConvert, .marriedCovenantInGrace⟩

/-- Living reconciled citizen exemplar on `Ω₀` restored through Penance. -/
def canonicalCitizenPerson : Ω₀.Person :=
  ⟨.lapsedAdult, .reconciledPostPenance⟩

/-- Post-mortal-sin state of `canonicalAdultChildPerson` preserving covenant bond. -/
def canonicalAdultPostMortalSin : Ω₀.Person :=
  Ω₀.stepAct canonicalAdultChildPerson .mortalSinFullConsentAct

/-- Post-mortal-sin state of `canonicalCitizenPerson` preserving baptismal character. -/
def canonicalCitizenPostMortalSin : Ω₀.Person :=
  Ω₀.stepAct canonicalCitizenPerson .mortalSinFullConsentAct

/-- Reconciled state of `canonicalCitizenPostMortalSin` after valid Penance. -/
def canonicalCitizenReconciled : Ω₀.Person :=
  Ω₀.stepSacrament canonicalCitizenPostMortalSin .validPenanceAbsolution

/-- Aligned just civil directive linked to `Ω₀.toKernelAct .justWagePaymentAct`. -/
def canonicalJustDirective : CanonicalCivilDirective :=
  { label := "justWageProtectionStatute"
    sphere := .civicPolitical
    alignment := .alignedWithMoralOrder
    consistentWithNaturalLaw := true
    respectsFundamentalRights := true
    consistentWithGospel := true
    objectivelyDemandedByCommonGood := true
    linkedAct := Ω₀.toKernelAct .justWagePaymentAct }

/-- Aligned unjust civil directive linked to `Ω₀.toKernelAct .mortalSinFullConsentAct`. -/
def canonicalUnjustDirective : CanonicalCivilDirective :=
  { label := "coercedGraveInjusticeDecree"
    sphere := .civicPolitical
    alignment := .contraryToMoralOrder
    consistentWithNaturalLaw := false
    respectsFundamentalRights := false
    consistentWithGospel := false
    objectivelyDemandedByCommonGood := false
    linkedAct := Ω₀.toKernelAct .mortalSinFullConsentAct }

/-- Armed-resistance profile missing the fifth cumulative condition (`CCC 2243`). -/
def canonicalResistanceFourOfFive : ArmedResistanceConditions :=
  { certainGraveProlongedViolation := true
    otherMeansOfRedressExhausted := true
    willNotProvokeWorseDisorders := true
    wellFoundedHopeOfSuccess := true
    noBetterSolutionForeseeable := false }

/-- Armed-resistance profile meeting all five cumulative conditions (`CCC 2243`). -/
def canonicalResistanceFiveOfFive : ArmedResistanceConditions :=
  { certainGraveProlongedViolation := true
    otherMeansOfRedressExhausted := true
    willNotProvokeWorseDisorders := true
    wellFoundedHopeOfSuccess := true
    noBetterSolutionForeseeable := true }

/-- Family political-charter record guaranteeing all seven protective provisions (`CCC 2211`). -/
def canonicalPoliticalCharter : FamilyPoliticalCharter :=
  { freedomToFoundAndRaiseByConvictions := true
    marriageBondStabilityProtected := true
    religiousFreedomAndTransmissionMeans := true
    propertyEnterpriseWorkHousingEmigration := true
    medicalCareAgedAidFamilyBenefits := true
    publicSafetyAndMoralHealthProtection := true
    freedomOfFamilyAssociationsAndVoice := true }

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
Concrete `Ω₀`-anchored model instantiating `CanonicalFourthCommandmentModel`.
-/
def canonicalFourthCommandmentModel : CanonicalFourthCommandmentModel where
  creator := Ω₀.creator
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  matrimonialCovenant := Ω₀.matrimonialCovenant
  virtueHabit := Ω₀.virtueHabit
  lawHierarchy := Ω₀.lawHierarchy
  socialJusticePrinciples := Ω₀.socialJusticePrinciples
  moralPreceptPolarity := Ω₀.moralPreceptPolarity
  Person := Ω₀.Person
  personIsLiving := fun p => (Ω₀.personLedger p).isLiving
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personIsMarriedInCovenant := fun p => (Ω₀.personLedger p).isMarriedInCovenant
  personCanBeSaved := fun p => (Ω₀.personLedger p).canBeSaved
  minorPerson := canonicalMinorPerson
  adultChildPerson := canonicalAdultChildPerson
  citizenPerson := canonicalCitizenPerson
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  refusalAct := .unjustLawRefusalAct
  justWageAct := .justWagePaymentAct
  disorderedMandateAct := .mortalSinFullConsentAct
  AuthorityAgent := CanonicalAuthorityAgent
  parentAuthority := .parentHead
  civilAuthority := .civilMagistrate
  FamilyUnitMember := CanonicalFamilyUnitMember
  spouseMember := .spouseOne
  childMember := .youngChild
  openingTable := .secondTableLoveOfNeighbor
  scopePolarityKind := .positiveAffirmative
  groundsDoubleLoveCommand := true
  loveFulfillsLaw := true
  orderedAfterLoveOfGod := true
  parentsHonoredForLifeAndFaith := true
  legitimateAuthoritiesHonoredForOurGood := true
  positiveDutyFormulation := true
  introducesSubsequentNeighborPrecepts := true
  foundationOfSocialDoctrine := true
  addressedExpresslyToChildren := true
  extendsToKinshipAndElders := true
  extendsToSphere := fun
    | .ecclesial => false
    | _ => true
  relatesBothDirections := fun _ => true
  includesReciprocalDutyOfSuperiors := true
  yieldsSpiritualAndTemporalFruits := true
  neglectHarmsCommunitiesAndPersons := true
  spousalConsentEstablishesUnion := true
  orderedToGoodOfSpouses := true
  orderedToProcreationAndEducation := true
  manAndWomanWithChildrenFormsFamily := true
  createsPrimordialFamilyResponsibilities := true
  priorToPublicAuthorityRecognition := true
  publicAuthorityObligedToRecognize := true
  referencePointForFamilyForms := true
  divinelyInstitutedFundamentalConstitution := true
  equalPersonalDignity := fun _ => true
  holdsInherentRightsAndDutiesForCommonGood := true
  domesticChurchRealizesEcclesialCommunion := true
  communityOfFaithHopeCharity := true
  imageOfTrinitarianCommunion := true
  reflectsPaternalCreationInUpbringing := true
  sharesPrayerScriptureAndMission := true
  mutualAffectionRespectAndDeliberation := true
  originalCellOfSocialLife := true
  fostersFreedomSecurityFraternity := true
  initiatesIntoMoralAndSocialLife := true
  caresForYoungOldSickPoor := true
  subsidiaryAidWhenFamilyUnable := true
  largerBodiesMustNotUsurpPrerogatives := true
  civilDutyToStrengthenMarriageAndMorality := true
  politicalDutyEnsured := fun _ => true
  politicalCharter := canonicalPoliticalCharter
  relationIsPersonal := fun _ => true
  neighborNotReducedToCollectiveUnit := true
  governanceNeedsGoodWillBeyondContracts := true
  honorGroundedInDivineFatherhood := true
  filialPietyFlowsFromGratitude := true
  docilityAndOpennessToInstruction := true
  minorObeysLawfulDirections := true
  obeysReasonableEntrustedTeachers := true
  mustRefuseMorallyWrongOrder := true
  emancipationEndsObedienceNotRespect := true
  respectRootedInFearOfGod := true
  adultMaterialAndMoralSupportInNeed := true
  promotesSiblingAndFamilyHarmony := true
  specialGratitudeForGiftOfFaith := true
  educationPrimordialAndInalienable := true
  childrenRespectedAsPersonsAndGodsChildren := true
  homeOfTendernessForgivenessAndService := true
  subordinatesMaterialToSpiritualDimensions := true
  goodExampleAcknowledgesFailingsNoProvocation := true
  initiatesIntoSolidarityAndGuardsAgainstDegradation := true
  firstHeraldsByMarriageGrace := true
  earlyFamilyCatechesisAndParishLiturgy := true
  childrenSanctifyParentsAndMutualForgiveness := true
  physicalSpiritualCareAndEducationInFreedom := true
  fundamentalRightToChooseSchool := true
  publicAuthoritiesGuaranteeSchoolChoice := true
  adultChoiceOfProfessionAndSpouseWithoutPressure := true
  nonMarriedHonorableServiceValued := true
  familyTiesImportantNotAbsolute := true
  firstChristianVocationIsFollowJesus := true
  welcomeConsecratedAndPriestlyVocations := true
  parentalDomainFulfilled := fun _ => true
  authorityReceivedFromGodForGood := true
  authorityExercisedAsService := true
  measuredByOriginReasonObject := true
  cannotCommandAgainstDignityOrNaturalLaw := true
  justHierarchyAndDistributiveJustice := true
  regulationsAvoidPersonalVsCommonConflict := true
  respectsFundamentalRightsAndDisadvantaged := true
  politicalRightsSuspendedOnlyProportionately := true
  loyalCollaborationIncludesJustCriticism := true
  citizenDutyTruthJusticeSolidarityFreedom := true
  patriotismBelongsToOrderOfCharity := true
  civicDutyObligatory := fun _ => true
  prosperousNationsWelcomeImmigrants := true
  hostProtectsGuestNaturalRights := true
  authoritiesMaySetCommonGoodConditions := true
  immigrantsRespectHeritageObeyShareBurdens := true
  conscientiousRefusalOfUnjustDirectives := true
  obeyGodRatherThanMen := true
  stillFulfillObjectiveCommonGoodUnderOppression := true
  defendRightsWithinNaturalLawAndGospel := true
  armedResistanceRequiresAllFiveConditions := true
  institutionsReflectVisionOfMan := true
  rejectingGodTendsTowardTotalitarianism := true
  churchDistinctFromPoliticalCommunity := true
  churchSignAndSafeguardOfTranscendence := true
  churchEncouragesPoliticalFreedom := true
  churchPassesMoralJudgmentOnPolitics := true
  churchUsesOnlyGospelMeans := true
  sampleJustDirective := canonicalJustDirective
  sampleUnjustDirective := canonicalUnjustDirective
  sampleResistanceFourOfFive := canonicalResistanceFourOfFive
  sampleResistanceFiveOfFive := canonicalResistanceFiveOfFive
  inBrief2247_directCommandToHonorParents :=
    Ω₀.moralPreceptPolarity.positiveSample.polarity = .positiveAffirmative
  inBrief2249_covenantEstablishesFamilyOrderedToEnds :=
    Ω₀.matrimonialCovenant.isValidMarriage = true ∧
    Ω₀.matrimonialCovenant.freeInformedConsent = true
  inBrief2250_societyWellbeingDependsOnHealthyFamily :=
    Ω₀.socialJusticePrinciples.commonGoodHasThreeElements = true ∧
    Ω₀.socialJusticePrinciples.subsidiarityProtectsLowerCommunities = true
  inBrief2253_parentalRespectWelcomesVocationsInChrist :=
    Ω₀.virtueHabit.cardinalExemplar ≠ Ω₀.virtueHabit.theologicalExemplar
  inBrief2254_authoritySecuresFreedomConditions :=
    Ω₀.lawHierarchy.humanLawBindingIffConsistentWithNatural = true ∧
    Ω₀.socialJusticePrinciples.authorityDerivesFromMoralOrder = true
  inBrief2257_absentGospelLightRisksTotalitarianism :=
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .explicitTotalitarian = true

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorems -/

theorem fourthCommandment_creator_eq :
    canonicalFourthCommandmentModel.creator = Ω₀.creator := rfl

theorem fourthCommandment_trinity_eq :
    canonicalFourthCommandmentModel.trinity = Ω₀.trinity := rfl

theorem fourthCommandment_ecclesial_eq :
    canonicalFourthCommandmentModel.ecclesial = Ω₀.ecclesial := rfl

theorem fourthCommandment_matrimonialCovenant_eq :
    canonicalFourthCommandmentModel.matrimonialCovenant = Ω₀.matrimonialCovenant := rfl

theorem fourthCommandment_virtueHabit_eq :
    canonicalFourthCommandmentModel.virtueHabit = Ω₀.virtueHabit := rfl

theorem fourthCommandment_lawHierarchy_eq :
    canonicalFourthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy := rfl

theorem fourthCommandment_socialJustice_eq :
    canonicalFourthCommandmentModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples := rfl

theorem fourthCommandment_moralPreceptPolarity_eq :
    canonicalFourthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity := rfl

theorem fourthCommandment_person_eq :
    canonicalFourthCommandmentModel.Person = Ω₀.Person := rfl

theorem fourthCommandment_act_eq :
    canonicalFourthCommandmentModel.Act = Ω₀.Act := rfl

theorem fourthCommandment_toKernelAct_eq :
    canonicalFourthCommandmentModel.toKernelAct = Ω₀.toKernelAct := rfl

/--
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
Master `= rfl` theorem binding every shared singleton, `Person`, `personLedger`
predicate, `Act`, `toKernelAct`, and exemplar act on `canonicalFourthCommandmentModel`
directly to `Ω₀`.
-/
theorem canonical_eq_omega0_fourthCommandment :
    canonicalFourthCommandmentModel.creator = Ω₀.creator ∧
    canonicalFourthCommandmentModel.trinity = Ω₀.trinity ∧
    canonicalFourthCommandmentModel.ecclesial = Ω₀.ecclesial ∧
    canonicalFourthCommandmentModel.matrimonialCovenant = Ω₀.matrimonialCovenant ∧
    canonicalFourthCommandmentModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalFourthCommandmentModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalFourthCommandmentModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples ∧
    canonicalFourthCommandmentModel.moralPreceptPolarity = Ω₀.moralPreceptPolarity ∧
    canonicalFourthCommandmentModel.Person = Ω₀.Person ∧
    canonicalFourthCommandmentModel.personIsLiving =
      (fun p => (Ω₀.personLedger p).isLiving) ∧
    canonicalFourthCommandmentModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalFourthCommandmentModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalFourthCommandmentModel.personIsMarriedInCovenant =
      (fun p => (Ω₀.personLedger p).isMarriedInCovenant) ∧
    canonicalFourthCommandmentModel.personCanBeSaved =
      (fun p => (Ω₀.personLedger p).canBeSaved) ∧
    canonicalFourthCommandmentModel.Act = Ω₀.Act ∧
    canonicalFourthCommandmentModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalFourthCommandmentModel.refusalAct = .unjustLawRefusalAct ∧
    canonicalFourthCommandmentModel.justWageAct = .justWagePaymentAct ∧
    canonicalFourthCommandmentModel.disorderedMandateAct = .mortalSinFullConsentAct ∧
    canonicalAdultPostMortalSin.id = canonicalAdultChildPerson.id ∧
    canonicalCitizenPostMortalSin.id = canonicalCitizenPerson.id ∧
    canonicalCitizenReconciled.id = canonicalCitizenPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: `CanonicalFourthCommandmentBody`, `IP-2340..2347`, & `B64` -/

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
Proves `canonicalFourthCommandmentModel` satisfies `CanonicalFourthCommandmentBody`.
-/
theorem canonicalFourthCommandmentBody :
    CanonicalFourthCommandmentBody canonicalFourthCommandmentModel where
  creator_canonical := ⟨rfl, rfl, rfl⟩
  ecclesial_canonical := rfl
  matrimony_canonical := rfl
  virtue_canonical := rfl
  lawHierarchy_canonical := rfl
  socialJustice_canonical := rfl
  preceptPolarity_canonical := rfl
  persons_distinct := by intro h; cases h
  acts_distinct := ⟨(by intro h; cases h), (by intro h; cases h)⟩
  authorities_distinct := by intro h; cases h
  familyMembers_distinct := by intro h; cases h
  minor_living_and_baptized := ⟨rfl, rfl⟩
  adult_living_and_married := ⟨rfl, rfl⟩
  citizen_in_grace_and_savable := ⟨rfl, rfl⟩
  refusalAct_good := rfl
  justWageAct_good := rfl
  disorderedAct_evil := ⟨rfl, rfl⟩
  c2196_table := ⟨rfl, rfl, rfl⟩
  c2197_order := ⟨rfl, rfl, rfl⟩
  c2198_positive := ⟨rfl, rfl, rfl, rfl⟩
  c2199_scope :=
    ⟨rfl, rfl,
     fun s hs => by
       cases s
       · rfl
       · rfl
       · rfl
       · rfl
       · exact absurd rfl hs,
     fun _ => rfl,
     rfl⟩
  c2200_fruits := ⟨rfl, rfl⟩
  c2201_conjugal := ⟨rfl, rfl, rfl, rfl, rfl⟩
  c2202_priority := ⟨rfl, rfl, rfl⟩
  c2203_dignity := ⟨rfl, fun _ => rfl, rfl⟩
  c2204_domesticChurch := ⟨rfl, rfl⟩
  c2205_trinityImage := ⟨rfl, rfl, rfl⟩
  c2206_deliberation := rfl
  c2207_cell := ⟨rfl, rfl, rfl⟩
  c2208_care := rfl
  c2209_subsidiarity := ⟨rfl, rfl⟩
  c2210_civilDuty := rfl
  c2211_charter := ⟨fun _ => rfl, rfl⟩
  c2212_personal := ⟨fun _ => rfl, rfl⟩
  c2213_goodWill := rfl
  c2214_fatherhood := rfl
  c2215_piety := rfl
  c2216_docility := rfl
  c2217_obedience := ⟨rfl, rfl, rfl, rfl⟩
  c2218_support := ⟨rfl, rfl⟩
  c2219_harmony := rfl
  c2220_faithGratitude := rfl
  c2221_education := rfl
  c2222_persons := rfl
  c2223_home := ⟨rfl, rfl, rfl⟩
  c2224_solidarity := rfl
  c2225_heralds := rfl
  c2226_catechesis := rfl
  c2227_sanctify := rfl
  c2228_careFreedom := rfl
  c2229_schoolChoice := ⟨rfl, rfl⟩
  c2230_vocation := rfl
  c2231_singleService := rfl
  c2232_followJesus := ⟨rfl, rfl⟩
  c2233_consecrated := rfl
  parental_domains_all := fun _ => rfl
  c2234_fromGod := rfl
  c2235_service := ⟨rfl, rfl, rfl⟩
  c2236_justice := ⟨rfl, rfl⟩
  c2237_rights := ⟨rfl, rfl⟩
  c2238_collaboration := ⟨rfl, rfl⟩
  c2239_patriotism := rfl
  c2240_civicDuties := fun _ => rfl
  c2241_migration := ⟨rfl, rfl, rfl, rfl⟩
  c2242_refusal := ⟨rfl, rfl, rfl, rfl⟩
  c2243_resistance := rfl
  c2244_totalitarianism := ⟨rfl, rfl⟩
  c2245_churchState := ⟨rfl, rfl, rfl⟩
  c2246_moralJudgment := ⟨rfl, rfl⟩
  directives_aligned := ⟨rfl, rfl⟩
  sampleJust_isJust := ⟨rfl, rfl, rfl⟩
  sampleUnjust_violatesNaturalLaw := rfl
  sampleResistance_separation := ⟨rfl, rfl⟩

/-- Concrete instance of `IP-2340` (`Decalogue-Hermeneutic`). -/
theorem canonicalIP2340 :
    IP2340_DecalogueHonorFormulaBridge
      canonicalFourthCommandmentModel.orderedAfterLoveOfGod
      canonicalFourthCommandmentModel.parentsHonoredForLifeAndFaith
      canonicalFourthCommandmentModel.addressedExpresslyToChildren
      canonicalFourthCommandmentModel.inBrief2247_directCommandToHonorParents :=
  ⟨fun _ _ _ => rfl⟩

/-- Concrete instance of `IP-2341` (`Sacramental-NaturalLaw`). -/
theorem canonicalIP2341 :
    IP2341_ConsentToConjugalCovenantBridge
      canonicalFourthCommandmentModel.spousalConsentEstablishesUnion
      canonicalFourthCommandmentModel.orderedToGoodOfSpouses
      canonicalFourthCommandmentModel.orderedToProcreationAndEducation
      canonicalFourthCommandmentModel.priorToPublicAuthorityRecognition
      canonicalFourthCommandmentModel.inBrief2249_covenantEstablishesFamilyOrderedToEnds :=
  ⟨fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2342` (`SocialDoctrine-NaturalLaw`). -/
theorem canonicalIP2342 :
    IP2342_FamilyHealthToSocietalWellbeingBridge
      canonicalFourthCommandmentModel.originalCellOfSocialLife
      canonicalFourthCommandmentModel.civilDutyToStrengthenMarriageAndMorality
      canonicalFourthCommandmentModel.yieldsSpiritualAndTemporalFruits
      canonicalFourthCommandmentModel.inBrief2250_societyWellbeingDependsOnHealthyFamily :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2343` (`Moral-Vocational`). -/
theorem canonicalIP2343 :
    IP2343_DiscipleshipToVocationalRespectBridge
      canonicalFourthCommandmentModel.adultChoiceOfProfessionAndSpouseWithoutPressure
      canonicalFourthCommandmentModel.firstChristianVocationIsFollowJesus
      canonicalFourthCommandmentModel.welcomeConsecratedAndPriestlyVocations
      canonicalFourthCommandmentModel.inBrief2253_parentalRespectWelcomesVocationsInChrist :=
  ⟨fun _ _ _ => Ω₀.virtueHabit.distinctVirtueOrders⟩

/-- Concrete instance of `IP-2344` (`NaturalLaw-Political`). -/
theorem canonicalIP2344 :
    IP2344_RightsRespectToFreedomConditionsBridge
      canonicalFourthCommandmentModel.respectsFundamentalRightsAndDisadvantaged
      canonicalFourthCommandmentModel.justHierarchyAndDistributiveJustice
      canonicalFourthCommandmentModel.politicalRightsSuspendedOnlyProportionately
      canonicalFourthCommandmentModel.inBrief2254_authoritySecuresFreedomConditions :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete instance of `IP-2345` (`Theological-Anthropology`). -/
theorem canonicalIP2345 :
    IP2345_GospelAnthropologyTotalitarianGuardBridge
      canonicalFourthCommandmentModel.institutionsReflectVisionOfMan
      canonicalFourthCommandmentModel.rejectingGodTendsTowardTotalitarianism
      canonicalFourthCommandmentModel.churchSignAndSafeguardOfTranscendence
      canonicalFourthCommandmentModel.inBrief2257_absentGospelLightRisksTotalitarianism :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Concrete cross-cluster instance of `IP-2346` (`Aristotelian-Thomistic`). -/
theorem canonicalIP2346 :
    IP2346_UnjustCivilLawKernelActBridge
      canonicalFourthCommandmentModel.Act
      canonicalFourthCommandmentModel.toKernelAct
      canonicalFourthCommandmentModel.refusalAct
      canonicalFourthCommandmentModel.disorderedMandateAct :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete cross-pillar instance of `IP-2347` (`Sacramental-Canonical`). -/
theorem canonicalIP2347 :
    IP2347_MatrimonialCovenantFamilyBridge
      canonicalFourthCommandmentModel.matrimonialCovenant
      canonicalFourthCommandmentModel.spousalConsentEstablishesUnion
      canonicalFourthCommandmentModel.orderedToGoodOfSpouses
      canonicalFourthCommandmentModel.orderedToProcreationAndEducation :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Bundled `FourthCommandmentInBriefPredicates` instance (`IP-2340 .. IP-2345`). -/
theorem canonicalFourthCommandmentInBriefPredicates :
    FourthCommandmentInBriefPredicates canonicalFourthCommandmentModel :=
  ⟨canonicalIP2340, canonicalIP2341, canonicalIP2342,
   canonicalIP2343, canonicalIP2344, canonicalIP2345⟩

/-- @provenance ccc_id=2247 span=0..57 register=R3_DEONTIC -/
theorem canonicalInBrief2247 :
    canonicalFourthCommandmentModel.inBrief2247_directCommandToHonorParents :=
  body_entails_inBrief2247 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2340

/-- @provenance ccc_id=2248 span=0..154 register=R3_DEONTIC -/
theorem canonicalInBrief2248 :
    canonicalFourthCommandmentModel.orderedAfterLoveOfGod = true ∧
    canonicalFourthCommandmentModel.parentsHonoredForLifeAndFaith = true ∧
    canonicalFourthCommandmentModel.authorityReceivedFromGodForGood = true :=
  body_entails_inBrief2248 canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- @provenance ccc_id=2249 span=0..193 register=R3_DEONTIC -/
theorem canonicalInBrief2249 :
    canonicalFourthCommandmentModel.inBrief2249_covenantEstablishesFamilyOrderedToEnds :=
  body_entails_inBrief2249 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2341

/-- @provenance ccc_id=2250 span=0..165 register=R3_DEONTIC -/
theorem canonicalInBrief2250 :
    canonicalFourthCommandmentModel.inBrief2250_societyWellbeingDependsOnHealthyFamily :=
  body_entails_inBrief2250 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2342

/-- @provenance ccc_id=2251 span=0..132 register=R3_DEONTIC -/
theorem canonicalInBrief2251 :
    canonicalFourthCommandmentModel.filialPietyFlowsFromGratitude = true ∧
    canonicalFourthCommandmentModel.minorObeysLawfulDirections = true ∧
    canonicalFourthCommandmentModel.adultMaterialAndMoralSupportInNeed = true ∧
    canonicalFourthCommandmentModel.promotesSiblingAndFamilyHarmony = true :=
  body_entails_inBrief2251 canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- @provenance ccc_id=2252 span=0..221 register=R3_DEONTIC -/
theorem canonicalInBrief2252 :
    canonicalFourthCommandmentModel.educationPrimordialAndInalienable = true ∧
    canonicalFourthCommandmentModel.earlyFamilyCatechesisAndParishLiturgy = true ∧
    canonicalFourthCommandmentModel.physicalSpiritualCareAndEducationInFreedom = true ∧
    canonicalFourthCommandmentModel.virtueHabit.isCanonical = true :=
  body_entails_inBrief2252 canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- @provenance ccc_id=2253 span=0..155 register=R3_DEONTIC -/
theorem canonicalInBrief2253 :
    canonicalFourthCommandmentModel.inBrief2253_parentalRespectWelcomesVocationsInChrist :=
  body_entails_inBrief2253 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2343

/-- @provenance ccc_id=2254 span=0..133 register=R3_DEONTIC -/
theorem canonicalInBrief2254 :
    canonicalFourthCommandmentModel.inBrief2254_authoritySecuresFreedomConditions :=
  body_entails_inBrief2254 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2344

/-- @provenance ccc_id=2255 span=0..135 register=R3_DEONTIC -/
theorem canonicalInBrief2255 :
    canonicalFourthCommandmentModel.loyalCollaborationIncludesJustCriticism = true ∧
    canonicalFourthCommandmentModel.citizenDutyTruthJusticeSolidarityFreedom = true ∧
    canonicalFourthCommandmentModel.patriotismBelongsToOrderOfCharity = true ∧
    (∀ k : CivicDutyKind, canonicalFourthCommandmentModel.civicDutyObligatory k = true) :=
  body_entails_inBrief2255 canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- @provenance ccc_id=2256 span=0..190 register=R3_DEONTIC -/
theorem canonicalInBrief2256 :
    canonicalFourthCommandmentModel.conscientiousRefusalOfUnjustDirectives = true ∧
    canonicalFourthCommandmentModel.obeyGodRatherThanMen = true ∧
    canonicalFourthCommandmentModel.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true ∧
    evaluateCivilDirective canonicalFourthCommandmentModel.sampleUnjustDirective.toBlindB =
      .refuseInConscience :=
  body_entails_inBrief2256 canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- @provenance ccc_id=2257 span=0..167 register=R3_DEONTIC -/
theorem canonicalInBrief2257 :
    canonicalFourthCommandmentModel.inBrief2257_absentGospelLightRisksTotalitarianism :=
  body_entails_inBrief2257 canonicalFourthCommandmentModel canonicalFourthCommandmentBody canonicalIP2345

/--
@provenance ccc_id=2247 span=0..57 register=R3_DEONTIC
@provenance ccc_id=2248 span=0..154 register=R3_DEONTIC
@provenance ccc_id=2249 span=0..193 register=R3_DEONTIC
@provenance ccc_id=2250 span=0..165 register=R3_DEONTIC
@provenance ccc_id=2251 span=0..132 register=R3_DEONTIC
@provenance ccc_id=2252 span=0..221 register=R3_DEONTIC
@provenance ccc_id=2253 span=0..155 register=R3_DEONTIC
@provenance ccc_id=2254 span=0..133 register=R3_DEONTIC
@provenance ccc_id=2255 span=0..135 register=R3_DEONTIC
@provenance ccc_id=2256 span=0..190 register=R3_DEONTIC
@provenance ccc_id=2257 span=0..167 register=R3_DEONTIC
Master *In Brief* `B64` entailment instantiated on `canonicalFourthCommandmentModel`.
-/
theorem canonicalFourthCommandmentInBrief :
    canonicalFourthCommandmentModel.inBrief2247_directCommandToHonorParents ∧
    (canonicalFourthCommandmentModel.orderedAfterLoveOfGod = true ∧
      canonicalFourthCommandmentModel.authorityReceivedFromGodForGood = true) ∧
    canonicalFourthCommandmentModel.inBrief2249_covenantEstablishesFamilyOrderedToEnds ∧
    canonicalFourthCommandmentModel.inBrief2250_societyWellbeingDependsOnHealthyFamily ∧
    (canonicalFourthCommandmentModel.filialPietyFlowsFromGratitude = true ∧
      canonicalFourthCommandmentModel.minorObeysLawfulDirections = true) ∧
    (canonicalFourthCommandmentModel.educationPrimordialAndInalienable = true ∧
      canonicalFourthCommandmentModel.earlyFamilyCatechesisAndParishLiturgy = true) ∧
    canonicalFourthCommandmentModel.inBrief2253_parentalRespectWelcomesVocationsInChrist ∧
    canonicalFourthCommandmentModel.inBrief2254_authoritySecuresFreedomConditions ∧
    (canonicalFourthCommandmentModel.citizenDutyTruthJusticeSolidarityFreedom = true ∧
      canonicalFourthCommandmentModel.patriotismBelongsToOrderOfCharity = true) ∧
    (canonicalFourthCommandmentModel.conscientiousRefusalOfUnjustDirectives = true ∧
      canonicalFourthCommandmentModel.obeyGodRatherThanMen = true) ∧
    canonicalFourthCommandmentModel.inBrief2257_absentGospelLightRisksTotalitarianism :=
  body_entails_fourthCommandment_inBrief
    canonicalFourthCommandmentModel
    canonicalFourthCommandmentBody
    canonicalFourthCommandmentInBriefPredicates

/--
@provenance ccc_id=2235 span=0..332 register=R3_DEONTIC
@provenance ccc_id=2242 span=0..942 register=R3_DEONTIC
Concrete instantiation of the cross-cluster `IP-2346` unjust-law bridge on `Ω₀`.
-/
theorem canonicalCrossClusterUnjustCivilLawBridge :
    false = false ∧
    canonicalFourthCommandmentModel.sampleUnjustDirective.toBlindA.mustRefuseInConscience = true ∧
    evaluateCivilDirective canonicalFourthCommandmentModel.sampleUnjustDirective.toBlindB =
      .refuseInConscience ∧
    (canonicalFourthCommandmentModel.toKernelAct canonicalFourthCommandmentModel.refusalAct).evaluateObjective =
      .morallyGood ∧
    (canonicalFourthCommandmentModel.toKernelAct canonicalFourthCommandmentModel.disorderedMandateAct).evaluateObjective =
      .morallyEvil :=
  cross_cluster_unjust_civil_law_kernel_bridge
    canonicalFourthCommandmentModel
    canonicalFourthCommandmentBody
    canonicalIP2346
    false
    (fun h _ => by cases h)

/--
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
Concrete instantiation of the cross-pillar `IP-2347` matrimonial-covenant bridge on `Ω₀`.
-/
theorem canonicalCrossClusterMatrimonialCovenantBridge :
    canonicalFourthCommandmentModel.matrimonialCovenant.isValidMarriage = true ∧
    canonicalFourthCommandmentModel.matrimonialCovenant.freeInformedConsent = true ∧
    canonicalFourthCommandmentModel.orderedToGoodOfSpouses = true ∧
    canonicalFourthCommandmentModel.orderedToProcreationAndEducation = true :=
  cross_cluster_matrimonial_covenant_family_bridge
    canonicalFourthCommandmentModel
    canonicalFourthCommandmentBody
    canonicalIP2347

/-! ## Section 4: Lossless Dual-Blind Projection Soundness -/

/-- Canonical `BlindA` system projected losslessly from `canonicalFourthCommandmentModel`. -/
def canonicalBlindAFourthCommandmentSystem :
    FormalCCC.BlindA.Pillar3.FourthCommandment.FourthCommandmentSystem :=
  canonical_to_blindA_system canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- Canonical `BlindB` system projected losslessly from `canonicalFourthCommandmentModel`. -/
def canonicalBlindBFourthCommandmentSystem :
    FormalCCC.BlindB.Pillar3.FourthCommandment.FourthCommandmentSystem :=
  canonical_to_blindB_system canonicalFourthCommandmentModel

/-- Verifies the projected `BlindA` system satisfies `isCanonical = true`. -/
theorem canonicalBlindAFourthCommandment_isCanonical :
    canonicalBlindAFourthCommandmentSystem.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- Verifies the projected `BlindB` system satisfies `isCanonical = true`. -/
theorem canonicalBlindBFourthCommandment_isCanonical :
    canonicalBlindBFourthCommandmentSystem.isCanonical = true :=
  canonical_to_blindB_isCanonical canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- Verifies `BlindA` *In Brief* soundness on the projected `Ω₀` system. -/
theorem canonicalBlindAFourthCommandment_inBrief_sound :
    let sA := canonicalBlindAFourthCommandmentSystem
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
    FormalCCC.BlindA.Pillar3.FourthCommandment.bridge_2257_gospel_anthropology_guards_against_totalitarianism sA :=
  canonical_to_blindA_inBrief_sound canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- Verifies `BlindB` *In Brief* soundness on the projected `Ω₀` system. -/
theorem canonicalBlindBFourthCommandment_inBrief_sound :
    let sB := canonicalBlindBFourthCommandmentSystem
    sB.isCanonical = true ∧
    sB.foundation.godHonoredAboveParents = true ∧
    sB.conjugalOrder.covenant.isValidMarriage = true ∧
    sB.civilOrder.obligedInConscienceRefuseUnjustDirectives = true ∧
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .explicitTotalitarian = true ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeHonorFormulaToPrecept sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeFamilyHealthToSocietalWellbeing sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeRightsRespectToFreedomConditions sB ∧
    FormalCCC.BlindB.Pillar3.FourthCommandment.BridgeWithoutGospelToTotalitarianism sB :=
  canonical_to_blindB_inBrief_sound canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-- Verifies both blind projections share identical `Ω₀` singletons by `rfl`. -/
theorem canonicalFourthCommandment_projections_share_kernel_singletons :
    let sA := canonicalBlindAFourthCommandmentSystem
    let sB := canonicalBlindBFourthCommandmentSystem
    sA.family.trinity = sB.familyOntology.trinity ∧
    sA.family.ecclesial = sB.familyOntology.ecclesial ∧
    sA.civil.ecclesial = sB.churchState.ecclesial ∧
    sA.civil.lawHierarchy = sB.lawHierarchy ∧
    sA.civil.socialJustice = sB.socialJustice ∧
    sA.scope.preceptPolarity = sB.preceptPolarity :=
  canonical_projections_share_kernel_singletons
    canonicalFourthCommandmentModel canonicalFourthCommandmentBody

/-! ## Section 5: Strict Non-Vacuous Witnesses (`WIT-2340 .. WIT-2342`) -/

/--
@non_trivial_witness id=WIT-2340 register=R1_ONTOLOGY
Proves pairwise separation of the three `Ω₀.Person` exemplars (`minor ≠ adultChild ≠ citizen`),
identity-preserving mortal-sin and Penance transitions keeping `isMarriedInCovenant` intact while
toggling `hasSanctifyingGrace`, and three distinct Trinitarian Hypostases sharing one `Ousia`.
-/
theorem witness_fourthCommandment_persons_transitions_and_trinity :
    canonicalFourthCommandmentModel.minorPerson ≠
      canonicalFourthCommandmentModel.adultChildPerson ∧
    canonicalFourthCommandmentModel.adultChildPerson ≠
      canonicalFourthCommandmentModel.citizenPerson ∧
    canonicalFourthCommandmentModel.minorPerson ≠
      canonicalFourthCommandmentModel.citizenPerson ∧
    canonicalAdultChildPerson ≠ canonicalAdultPostMortalSin ∧
    canonicalAdultPostMortalSin.id = canonicalAdultChildPerson.id ∧
    (Ω₀.personLedger canonicalAdultChildPerson).isMarriedInCovenant = true ∧
    (Ω₀.personLedger canonicalAdultPostMortalSin).isMarriedInCovenant = true ∧
    (Ω₀.personLedger canonicalAdultChildPerson).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger canonicalAdultPostMortalSin).hasSanctifyingGrace = false ∧
    canonicalCitizenPostMortalSin.id = canonicalCitizenPerson.id ∧
    canonicalCitizenReconciled.id = canonicalCitizenPerson.id ∧
    (Ω₀.personLedger canonicalCitizenPostMortalSin).hasSanctifyingGrace = false ∧
    (Ω₀.personLedger canonicalCitizenReconciled).hasSanctifyingGrace = true ∧
    canonicalFourthCommandmentModel.trinity.father ≠
      canonicalFourthCommandmentModel.trinity.son ∧
    canonicalFourthCommandmentModel.trinity.son ≠
      canonicalFourthCommandmentModel.trinity.holySpirit ∧
    canonicalFourthCommandmentModel.trinity.father ≠
      canonicalFourthCommandmentModel.trinity.holySpirit ∧
    canonicalFourthCommandmentModel.trinity.ousiaOf canonicalFourthCommandmentModel.trinity.father =
      canonicalFourthCommandmentModel.trinity.ousiaOf canonicalFourthCommandmentModel.trinity.son := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2341 register=R3_DEONTIC
Proves non-collapse across `CanonicalAuthorityAgent`, `CanonicalFamilyUnitMember`,
and `Ω₀.Act` (`unjustLawRefusalAct`, `justWagePaymentAct`, `mortalSinFullConsentAct`),
opposite objective moral evaluations, aligned `BlindA`/`BlindB` refusal verdicts,
and strict 4-of-5 vs 5-of-5 armed-resistance separation.
-/
theorem witness_fourthCommandment_carriers_acts_and_resistance :
    canonicalFourthCommandmentModel.parentAuthority ≠
      canonicalFourthCommandmentModel.civilAuthority ∧
    canonicalFourthCommandmentModel.spouseMember ≠
      canonicalFourthCommandmentModel.childMember ∧
    CanonicalFamilyUnitMember.youngChild ≠ CanonicalFamilyUnitMember.elderParent ∧
    canonicalFourthCommandmentModel.refusalAct ≠
      canonicalFourthCommandmentModel.disorderedMandateAct ∧
    canonicalFourthCommandmentModel.refusalAct ≠
      canonicalFourthCommandmentModel.justWageAct ∧
    canonicalFourthCommandmentModel.justWageAct ≠
      canonicalFourthCommandmentModel.disorderedMandateAct ∧
    (canonicalFourthCommandmentModel.toKernelAct .unjustLawRefusalAct).evaluateObjective =
      .morallyGood ∧
    (canonicalFourthCommandmentModel.toKernelAct .justWagePaymentAct).evaluateObjective =
      .morallyGood ∧
    (canonicalFourthCommandmentModel.toKernelAct .mortalSinFullConsentAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalFourthCommandmentModel.toKernelAct .unjustLawRefusalAct).evaluateObjective ≠
      (canonicalFourthCommandmentModel.toKernelAct .mortalSinFullConsentAct).evaluateObjective ∧
    evaluateCivilDirective canonicalFourthCommandmentModel.sampleJustDirective.toBlindB =
      .obeyInGoodFaith ∧
    evaluateCivilDirective canonicalFourthCommandmentModel.sampleUnjustDirective.toBlindB =
      .refuseInConscience ∧
    canonicalFourthCommandmentModel.sampleResistanceFourOfFive.allMet = false ∧
    canonicalFourthCommandmentModel.sampleResistanceFiveOfFive.allMet = true ∧
    canonicalFourthCommandmentModel.sampleResistanceFourOfFive ≠
      canonicalFourthCommandmentModel.sampleResistanceFiveOfFive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2342 register=R3_DEONTIC
Proves non-collapse of Fourth Commandment taxonomies, `ChildOrder` boundary between
morally wrong orders and adult emancipation while preserving filial respect, and
canonical validity across `MatrimonialCovenant`, `VirtueHabit`, and `LawHierarchy`.
-/
theorem witness_fourthCommandment_taxonomies_and_child_order :
    let wrongOrder : ChildOrder :=
      { targetStage := .minorInHousehold
        issuedByParentOrEntrustedEducator := true
        forGoodOfChildOrFamily := false
        isMorallyWrong := true
        conscience := Ω₀.conscience }
    let adultOrder : ChildOrder :=
      { targetStage := .emancipatedAdult
        issuedByParentOrEntrustedEducator := true
        forGoodOfChildOrFamily := true
        isMorallyWrong := false
        conscience := Ω₀.conscience }
    AuthorityRelationKind.childToParent ≠ AuthorityRelationKind.citizenToCivilAuthority ∧
    FamilyMemberRole.husband ≠ FamilyMemberRole.child ∧
    FamilyProtectionDuty.freedomToFormAndRaiseChildren ≠
      FamilyProtectionDuty.stabilityOfMarriageBond ∧
    SocialRelationSphere.fellowCitizens ≠ SocialRelationSphere.baptizedInChurch ∧
    ChildLifecycleStage.minorInHousehold ≠ ChildLifecycleStage.emancipatedAdult ∧
    AuthoritySphere.parental ≠ AuthoritySphere.civicPolitical ∧
    DirectiveAlignment.alignedWithMoralOrder ≠ DirectiveAlignment.contraryToMoralOrder ∧
    SocietyWorldview.openToCreatorAndRedeemer ≠ SocietyWorldview.explicitTotalitarian ∧
    ObedienceVerdict.obeyInGoodFaith ≠ ObedienceVerdict.refuseInConscience ∧
    mustObeyChildOrder wrongOrder = false ∧
    mustObeyChildOrder adultOrder = false ∧
    owesFilialRespect .emancipatedAdult = true ∧
    canonicalFourthCommandmentModel.matrimonialCovenant.isValidMarriage = true ∧
    canonicalFourthCommandmentModel.virtueHabit.cardinalExemplar ≠
      canonicalFourthCommandmentModel.virtueHabit.theologicalExemplar ∧
    canonicalFourthCommandmentModel.lawHierarchy.eternalLaw ≠
      canonicalFourthCommandmentModel.lawHierarchy.naturalLaw := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    Ω₀.virtueHabit.distinctVirtueOrders, Ω₀.lawHierarchy.eternalNeNatural⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.FourthCommandment
