import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_20_FourthCommandment`
(`CCC 2196..2257`, 62 paragraphs: `R1=4, R2=0, R3=58, R4=0`, *In Brief* `B64:2247..2257`).

Covers:
1. Charity synthesis, second-table opening, positive formulation, reciprocal duties, and promised fruits (`CCC 2196..2200`).
2. Family in God's plan, equality of personal dignity, domestic church, and Trinitarian image (`CCC 2201..2206`).
3. Family as social cell, solidarity, subsidiarity, seven political duties, and personal relations (`CCC 2207..2213`).
4. Duties of children: filial piety, obedience boundaries, emancipation, elder care, and faith gratitude (`CCC 2214..2220`).
5. Duties of parents and orientation toward the Kingdom: education, evangelization, school choice, and vocation (`CCC 2221..2233`).
6. Authorities in civil society, conscientious refusal of unjust statutes (`2242`), five-fold armed-resistance test (`2243`), and Church-state distinction (`CCC 2234..2246`).
7. *In Brief* (`B64:2247..2257`) entailments with unstated bridge hypotheses isolated as plain `Prop` defs.
8. Structural node anchors (`p3Chunk10[5..49]`, `p3Chunk11[0..16]`) and non-degenerate constructive witness.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All documentation comments are original paraphrases.
-/

namespace FormalCCC.BlindA.Pillar3.FourthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-!
### 1. Opening Charity Synthesis, Scope, and Promise (`CCC 2196..2200`)
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2197 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2198 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2199 span=0..685 register=R3_DEONTIC
@provenance ccc_id=2200 span=0..357 register=R3_DEONTIC
-/

/-- The two Decalogue tables separating duties toward God from duties toward neighbor. -/
inductive DecalogueTable where
  | firstTableLoveOfGod
  | secondTableLoveOfNeighbor
  deriving DecidableEq, Repr, BEq

/-- Reciprocal human authority relationships comprehended under the fourth commandment. -/
inductive AuthorityRelationKind where
  | childToParent
  | kinshipToElders
  | pupilToTeacher
  | employeeToEmployer
  | subordinateToLeader
  | citizenToCivilAuthority
  deriving DecidableEq, Repr, BEq

/-- Framing of the fourth precept as positive charity-ordered foundation of social teaching. -/
structure FourthCommandmentScope where
  preceptPolarity : MoralPreceptPolarity
  openingTable : DecalogueTable
  groundsDoubleLoveCommand : Bool
  orderedAfterLoveOfGod : Bool
  positiveDutyFormulation : Bool
  introducesSubsequentNeighborPrecepts : Bool
  foundationOfSocialDoctrine : Bool
  relatesBothDirections : AuthorityRelationKind → Bool
  allRelationsReciprocal : ∀ r : AuthorityRelationKind, relatesBothDirections r = true
  yieldsSpiritualAndTemporalFruits : Bool
  neglectHarmsCommunitiesAndPersons : Bool

/-- Canonical check for `FourthCommandmentScope`. -/
def FourthCommandmentScope.isCanonical (s : FourthCommandmentScope) : Bool :=
  s.preceptPolarity.isCanonical &&
  (s.openingTable == .secondTableLoveOfNeighbor) &&
  s.groundsDoubleLoveCommand &&
  s.orderedAfterLoveOfGod &&
  s.positiveDutyFormulation &&
  s.introducesSubsequentNeighborPrecepts &&
  s.foundationOfSocialDoctrine &&
  s.yieldsSpiritualAndTemporalFruits &&
  s.neglectHarmsCommunitiesAndPersons

/-- Negative universal and affirmative positive moral precept polarities remain distinct. -/
theorem scope_positive_polarity_distinct (s : FourthCommandmentScope) :
    s.preceptPolarity.negativeSample.polarity ≠ s.preceptPolarity.positiveSample.polarity :=
  precept_polarities_distinct s.preceptPolarity

/-- Every authority relation governed by the fourth precept carries reciprocal duties. -/
theorem scope_all_relations_reciprocal (s : FourthCommandmentScope) (r : AuthorityRelationKind) :
    s.relatesBothDirections r = true :=
  s.allRelationsReciprocal r

/-- Canonical scope opens the second table and grounds Church social teaching. -/
theorem scope_opens_second_table_and_social_doctrine (s : FourthCommandmentScope)
    (h : s.isCanonical = true) :
    s.openingTable = .secondTableLoveOfNeighbor ∧
    s.positiveDutyFormulation = true ∧
    s.foundationOfSocialDoctrine = true := by
  simp only [FourthCommandmentScope.isCanonical, Bool.and_eq_true] at h
  have htab : s.openingTable = .secondTableLoveOfNeighbor := by
    have ht := h.1.1.1.1.1.1.1.2
    cases hst : s.openingTable <;> simp [hst] at ht
    · cases ht
    · rfl
  exact ⟨htab, h.1.1.1.1.2, h.1.1.2⟩

/-!
### 2. The Family in God's Plan and the Domestic Church (`CCC 2201..2206`)
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=2206 span=0..346 register=R3_DEONTIC
-/

/-- Roles within the human family sharing equal personal dignity. -/
inductive FamilyMemberRole where
  | husband
  | wife
  | child
  | grandparent
  | sibling
  deriving DecidableEq, Repr, BEq

/-- Ontological and ecclesial constitution of the family in divine providence. -/
structure FamilyInGodsPlan where
  creator : CreatorDomain
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  spousalConsentEstablishesUnion : Bool
  orderedToGoodOfSpouses : Bool
  orderedToProcreationAndEducation : Bool
  manAndWomanWithChildrenFormsFamily : Bool
  priorToPublicAuthorityRecognition : Bool
  publicAuthorityObligedToRecognize : Bool
  referencePointForFamilyForms : Bool
  divinelyInstitutedFundamentalConstitution : Bool
  equalPersonalDignity : FamilyMemberRole → Bool
  allMembersEqualDignity : ∀ r : FamilyMemberRole, equalPersonalDignity r = true
  domesticChurchRealizesEcclesialCommunion : Bool
  communityOfFaithHopeCharity : Bool
  imageOfTrinitarianCommunion : Bool
  reflectsPaternalCreationInUpbringing : Bool
  sharesPrayerScriptureAndMission : Bool
  mutualAffectionRespectAndDeliberation : Bool

/-- Canonical check for `FamilyInGodsPlan`. -/
def FamilyInGodsPlan.isCanonical (f : FamilyInGodsPlan) : Bool :=
  f.creator.isInfinite &&
  f.creator.isSimple &&
  f.creator.isEternal &&
  f.ecclesial.isCanonical &&
  f.spousalConsentEstablishesUnion &&
  f.orderedToGoodOfSpouses &&
  f.orderedToProcreationAndEducation &&
  f.manAndWomanWithChildrenFormsFamily &&
  f.priorToPublicAuthorityRecognition &&
  f.publicAuthorityObligedToRecognize &&
  f.referencePointForFamilyForms &&
  f.divinelyInstitutedFundamentalConstitution &&
  f.domesticChurchRealizesEcclesialCommunion &&
  f.communityOfFaithHopeCharity &&
  f.imageOfTrinitarianCommunion &&
  f.reflectsPaternalCreationInUpbringing &&
  f.sharesPrayerScriptureAndMission &&
  f.mutualAffectionRespectAndDeliberation

/-- Marriage and the family precede state recognition, obliging public acknowledgment. -/
theorem family_prior_to_state (f : FamilyInGodsPlan) (h : f.isCanonical = true) :
    f.priorToPublicAuthorityRecognition = true ∧
    f.publicAuthorityObligedToRecognize = true ∧
    f.referencePointForFamilyForms = true := by
  simp only [FamilyInGodsPlan.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

/-- Equal dignity holds universally across every family role. -/
theorem family_all_members_equal_dignity (f : FamilyInGodsPlan) (r : FamilyMemberRole) :
    f.equalPersonalDignity r = true :=
  f.allMembersEqualDignity r

/-- The family images three genuinely distinct divine Persons sharing one indivisible essence. -/
theorem family_trinitarian_hypostases_distinct (f : FamilyInGodsPlan) :
    f.trinity.ousiaOf f.trinity.father = f.trinity.ousiaOf f.trinity.son ∧
    f.trinity.father ≠ f.trinity.son ∧
    f.trinity.son ≠ f.trinity.holySpirit ∧
    f.trinity.father ≠ f.trinity.holySpirit := by
  have ht := ousia_identity_does_not_collapse_hypostases f.trinity
  exact ⟨ht.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- As domestic church, the family mirrors ecclesial communion possessing fullness of means. -/
theorem family_domestic_church_links_ecclesial (f : FamilyInGodsPlan) :
    f.ecclesial.hasFullnessOfMeans f.ecclesial.catholicChurch ∧
    f.ecclesial.inVisiblePetrineCommunion f.ecclesial.catholicChurch :=
  ⟨f.ecclesial.catholicHasFullness, f.ecclesial.catholicInPetrineCommunion⟩

/-!
### 3. The Family and Society (`CCC 2207..2213`)
@provenance ccc_id=2207 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2208 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2209 span=0..365 register=R3_DEONTIC
@provenance ccc_id=2210 span=0..366 register=R3_DEONTIC
@provenance ccc_id=2211 span=0..910 register=R3_DEONTIC
@provenance ccc_id=2212 span=0..606 register=R3_DEONTIC
@provenance ccc_id=2213 span=0..351 register=R3_DEONTIC
-/

/-- Seven concrete civic duties protecting marriage and family life (`CCC 2211`). -/
inductive FamilyProtectionDuty where
  | freedomToFormAndRaiseChildren
  | stabilityOfMarriageBond
  | religiousFreedomAndFaithTransmission
  | propertyWorkHousingAndEmigration
  | medicalCareAgedAndFamilyBenefits
  | safeguardAgainstMoralDangers
  | familyAssociationAndRepresentation
  deriving DecidableEq, Repr, BEq

/-- Concentric social relationships personalized through the fourth precept (`CCC 2212`). -/
inductive SocialRelationSphere where
  | siblingsOfParents
  | descendantsOfAncestors
  | fellowCitizens
  | baptizedInChurch
  | everyHumanPerson
  deriving DecidableEq, Repr, BEq

/-- Social order connecting family cell, subsidiarity, state duties, and personal neighborliness. -/
structure FamilyAndSociety where
  socialJustice : SocialJusticePrinciples
  originalCellOfSocialLife : Bool
  fostersFreedomSecurityFraternity : Bool
  initiatesIntoMoralAndSocialLife : Bool
  caresForYoungOldSickPoor : Bool
  subsidiaryAidWhenFamilyUnable : Bool
  largerBodiesMustNotUsurpPrerogatives : Bool
  civilDutyToStrengthenMarriageAndMorality : Bool
  politicalDutyEnsured : FamilyProtectionDuty → Bool
  allPoliticalDutiesEnsured : ∀ d : FamilyProtectionDuty, politicalDutyEnsured d = true
  relationIsPersonal : SocialRelationSphere → Bool
  allRelationsPersonal : ∀ s : SocialRelationSphere, relationIsPersonal s = true
  neighborNotReducedToCollectiveUnit : Bool
  governanceNeedsGoodWillBeyondContracts : Bool

/-- Canonical check for `FamilyAndSociety`. -/
def FamilyAndSociety.isCanonical (fs : FamilyAndSociety) : Bool :=
  fs.socialJustice.isCanonical &&
  fs.originalCellOfSocialLife &&
  fs.fostersFreedomSecurityFraternity &&
  fs.initiatesIntoMoralAndSocialLife &&
  fs.caresForYoungOldSickPoor &&
  fs.subsidiaryAidWhenFamilyUnable &&
  fs.largerBodiesMustNotUsurpPrerogatives &&
  fs.civilDutyToStrengthenMarriageAndMorality &&
  fs.neighborNotReducedToCollectiveUnit &&
  fs.governanceNeedsGoodWillBeyondContracts

/-- Family subsidiarity integrates directly with `SocialJusticePrinciples`. -/
theorem family_subsidiarity_and_just_wage (fs : FamilyAndSociety) (h : fs.isCanonical = true) :
    fs.socialJustice.justWageOwedInJustice = true ∧
    fs.socialJustice.subsidiarityProtectsLowerCommunities = true ∧
    fs.largerBodiesMustNotUsurpPrerogatives = true := by
  simp only [FamilyAndSociety.isCanonical, Bool.and_eq_true] at h
  have hsj := socialJustice_justWage_and_subsidiarity fs.socialJustice h.1.1.1.1.1.1.1.1.1
  exact ⟨hsj.1, hsj.2.1, h.1.1.1.2⟩

/-- All seven family-protection obligations bind the political community. -/
theorem family_all_seven_protections_ensured (fs : FamilyAndSociety) (d : FamilyProtectionDuty) :
    fs.politicalDutyEnsured d = true :=
  fs.allPoliticalDutiesEnsured d

/-- Every concentric social sphere preserves personal dignity rather than collectivist anonymity. -/
theorem family_rejects_collectivist_unit_reduction (fs : FamilyAndSociety)
    (h : fs.isCanonical = true) (s : SocialRelationSphere) :
    fs.relationIsPersonal s = true ∧
    fs.neighborNotReducedToCollectiveUnit = true ∧
    fs.socialJustice.propertyMode ≠ .universalDestination := by
  simp only [FamilyAndSociety.isCanonical, Bool.and_eq_true] at h
  have hblk := socialJustice_blocks_absolute_property_and_collectivism fs.socialJustice
  exact ⟨fs.allRelationsPersonal s, h.1.2, hblk.2⟩

/-!
### 4. Duties of Children Toward Parents (`CCC 2214..2220`)
@provenance ccc_id=2214 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2215 span=0..425 register=R3_DEONTIC
@provenance ccc_id=2216 span=0..352 register=R3_DEONTIC
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
@provenance ccc_id=2219 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2220 span=0..413 register=R3_DEONTIC
-/

/-- Lifecycle boundary separating minor domestic obedience from adult filial respect. -/
inductive ChildLifecycleStage where
  | minorInHousehold
  | emancipatedAdult
  deriving DecidableEq, Repr, BEq

/-- Concrete directive issued to a child by parents or entrusted educators. -/
structure ChildOrder where
  targetStage : ChildLifecycleStage
  issuedByParentOrEntrustedEducator : Bool
  forGoodOfChildOrFamily : Bool
  isMorallyWrong : Bool
  conscience : ConscienceJudgment
  deriving DecidableEq, Repr, BEq

/-- Obedience binds minors to lawful, beneficial parental or entrusted-teacher orders. -/
def mustObeyChildOrder (o : ChildOrder) : Bool :=
  (o.targetStage == .minorInHousehold) &&
  o.issuedByParentOrEntrustedEducator &&
  o.forGoodOfChildOrFamily &&
  !o.isMorallyWrong

/-- Permanent filial respect holds across both childhood and adult emancipation. -/
def owesFilialRespect (_stage : ChildLifecycleStage) : Bool := true

/-- Specification of filial duties spanning childhood obedience through adult elder care. -/
structure DutiesOfChildren where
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

/-- Canonical check for `DutiesOfChildren`. -/
def DutiesOfChildren.isCanonical (dc : DutiesOfChildren) : Bool :=
  dc.honorGroundedInDivineFatherhood &&
  dc.filialPietyFlowsFromGratitude &&
  dc.docilityAndOpennessToInstruction &&
  dc.minorObeysLawfulDirections &&
  dc.obeysReasonableEntrustedTeachers &&
  dc.mustRefuseMorallyWrongOrder &&
  dc.emancipationEndsObedienceNotRespect &&
  dc.respectRootedInFearOfGod &&
  dc.adultMaterialAndMoralSupportInNeed &&
  dc.promotesSiblingAndFamilyHarmony &&
  dc.specialGratitudeForGiftOfFaith

/-- A child convinced an order is morally wrong must not obey it (`CCC 2217`). -/
theorem child_must_refuse_wrong_order (o : ChildOrder) (hwrong : o.isMorallyWrong = true) :
    mustObeyChildOrder o = false := by
  simp [mustObeyChildOrder, hwrong]

/-- Emancipation removes the binding obligation of strict parental obedience (`CCC 2217`). -/
theorem emancipated_child_not_bound_to_obey (o : ChildOrder)
    (hadult : o.targetStage = .emancipatedAdult) :
    mustObeyChildOrder o = false := by
  simp only [mustObeyChildOrder, hadult]
  rfl

/-- Filial respect remains permanently obligatory even after obedience ends at emancipation. -/
theorem child_respect_persists_after_emancipation (dc : DutiesOfChildren)
    (h : dc.isCanonical = true) :
    owesFilialRespect .emancipatedAdult = true ∧
    dc.emancipationEndsObedienceNotRespect = true ∧
    dc.adultMaterialAndMoralSupportInNeed = true := by
  simp only [DutiesOfChildren.isCanonical, Bool.and_eq_true] at h
  exact ⟨rfl, h.1.1.1.1.2, h.1.1.2⟩

/-- Minor living at home is bound to obey a beneficial, morally lawful parental order. -/
theorem child_minor_obeys_lawful_order (o : ChildOrder)
    (hstage : o.targetStage = .minorInHousehold)
    (hauth : o.issuedByParentOrEntrustedEducator = true)
    (hgood : o.forGoodOfChildOrFamily = true)
    (hlawful : o.isMorallyWrong = false) :
    mustObeyChildOrder o = true := by
  simp only [mustObeyChildOrder, hstage, hauth, hgood, hlawful]
  rfl

/-!
### 5. Duties of Parents and the Family-Kingdom Horizon (`CCC 2221..2233`)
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
-/

/-- Core parental responsibilities covering formation, virtues, faith, schooling, and vocation. -/
inductive ParentalDutyDomain where
  | moralAndSpiritualFormation
  | virtueAndSelfMasteryApprenticeship
  | goodExampleAndHumbleCorrection
  | solidarityAndDiscernmentAgainstEvil
  | faithEvangelizationAndPrayer
  | schoolChoiceRight
  | vocationalRespectWithoutCoercion
  deriving DecidableEq, Repr, BEq

/-- Specification of parental education duties and priority of Christ's vocational call. -/
structure DutiesOfParents where
  virtues : VirtueHabit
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
  domainFulfilled : ParentalDutyDomain → Bool
  allDomainsFulfilled : ∀ d : ParentalDutyDomain, domainFulfilled d = true

/-- Canonical check for `DutiesOfParents`. -/
def DutiesOfParents.isCanonical (dp : DutiesOfParents) : Bool :=
  dp.virtues.isCanonical &&
  dp.educationPrimordialAndInalienable &&
  dp.childrenRespectedAsPersonsAndGodsChildren &&
  dp.homeOfTendernessForgivenessAndService &&
  dp.subordinatesMaterialToSpiritualDimensions &&
  dp.goodExampleAcknowledgesFailingsNoProvocation &&
  dp.initiatesIntoSolidarityAndGuardsAgainstDegradation &&
  dp.firstHeraldsByMarriageGrace &&
  dp.earlyFamilyCatechesisAndParishLiturgy &&
  dp.childrenSanctifyParentsAndMutualForgiveness &&
  dp.physicalSpiritualCareAndEducationInFreedom &&
  dp.fundamentalRightToChooseSchool &&
  dp.publicAuthoritiesGuaranteeSchoolChoice &&
  dp.adultChoiceOfProfessionAndSpouseWithoutPressure &&
  dp.nonMarriedHonorableServiceValued &&
  dp.familyTiesImportantNotAbsolute &&
  dp.firstChristianVocationIsFollowJesus &&
  dp.welcomeConsecratedAndPriestlyVocations

/-- Primary parental education rights entail school-choice freedom backed by civil guarantees. -/
theorem parents_education_inalienable_and_school_choice (dp : DutiesOfParents)
    (h : dp.isCanonical = true) :
    dp.educationPrimordialAndInalienable = true ∧
    dp.fundamentalRightToChooseSchool = true ∧
    dp.publicAuthoritiesGuaranteeSchoolChoice = true := by
  simp only [DutiesOfParents.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-- Parents must avoid coercing adult children's state of life and honor Christ's prior call. -/
theorem parents_vocation_freedom_and_kingdom_priority (dp : DutiesOfParents)
    (h : dp.isCanonical = true) :
    dp.adultChoiceOfProfessionAndSpouseWithoutPressure = true ∧
    dp.familyTiesImportantNotAbsolute = true ∧
    dp.firstChristianVocationIsFollowJesus = true ∧
    dp.welcomeConsecratedAndPriestlyVocations = true := by
  simp only [DutiesOfParents.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Moral education in the home distinguishes acquired cardinal virtues from infused theological gifts. -/
theorem parents_virtue_orders_distinct (dp : DutiesOfParents) :
    dp.virtues.cardinalExemplar ≠ dp.virtues.theologicalExemplar ∧
    dp.virtues.originOf dp.virtues.cardinalExemplar ≠
      dp.virtues.originOf dp.virtues.theologicalExemplar :=
  virtue_cardinal_vs_theological_distinct dp.virtues

/-!
### 6. Civil Authorities, Conscientious Refusal, and Church-State Distinction (`CCC 2234..2246`)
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
-/

/-- Concrete civic obligations tied to authority and common-good co-responsibility (`CCC 2240`). -/
inductive CivicDutyKind where
  | payTaxes
  | exerciseRightToVote
  | defendCountry
  | obeyJustLaws
  | prayForAuthorities
  deriving DecidableEq, Repr, BEq

/-- All five cumulative conditions required before armed resistance may be legitimate (`CCC 2243`). -/
structure ArmedResistanceConditions where
  certainGraveProlongedViolation : Bool
  otherMeansOfRedressExhausted : Bool
  willNotProvokeWorseDisorders : Bool
  wellFoundedHopeOfSuccess : Bool
  noBetterSolutionForeseeable : Bool
  deriving DecidableEq, Repr, BEq

/-- Legitimacy gate requiring every one of the five cumulative conditions. -/
def ArmedResistanceConditions.allMet (c : ArmedResistanceConditions) : Bool :=
  c.certainGraveProlongedViolation &&
  c.otherMeansOfRedressExhausted &&
  c.willNotProvokeWorseDisorders &&
  c.wellFoundedHopeOfSuccess &&
  c.noBetterSolutionForeseeable

/-- Evaluation input for a concrete civil directive or statute (`CCC 2235, 2242`). -/
structure CivilDirective where
  label : String
  consistentWithNaturalLawAndMoralOrder : Bool
  respectsFundamentalPersonRights : Bool
  consistentWithGospel : Bool
  objectivelyDemandedByCommonGood : Bool
  linkedAct : MoralAct
  deriving DecidableEq, Repr, BEq

/-- A civil directive binds morally only when harmonious with natural law, rights, and Gospel. -/
def CivilDirective.isJustAndBinding (d : CivilDirective) : Bool :=
  d.consistentWithNaturalLawAndMoralOrder &&
  d.respectsFundamentalPersonRights &&
  d.consistentWithGospel

/-- Conscientious refusal is obligatory whenever a civil directive violates moral order or rights. -/
def CivilDirective.mustRefuseInConscience (d : CivilDirective) : Bool :=
  !d.isJustAndBinding

/-- Civil-authority order linked to `LawHierarchy`, `SocialJusticePrinciples`, and `EcclesialCommunion`. -/
structure CivilAuthorityOrder where
  lawHierarchy : LawHierarchy
  socialJustice : SocialJusticePrinciples
  ecclesial : EcclesialCommunion
  authorityReceivedFromGodForGood : Bool
  authorityExercisedAsService : Bool
  measuredByOriginReasonObject : Bool
  cannotCommandAgainstDignityOrNaturalLaw : Bool
  justHierarchyAndDistributiveJustice : Bool
  regulationsAvoidPersonalVsCommonConflict : Bool
  respectsFundamentalRightsAndDisadvantaged : Bool
  politicalRightsSuspendedOnlyProportionately : Bool
  loyalCollaborationIncludesJustCriticism : Bool
  patriotismBelongsToOrderOfCharity : Bool
  civicDutyObligatory : CivicDutyKind → Bool
  allCivicDutiesObligatory : ∀ k : CivicDutyKind, civicDutyObligatory k = true
  prosperousNationsWelcomeImmigrants : Bool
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

/-- Canonical check for `CivilAuthorityOrder`. -/
def CivilAuthorityOrder.isCanonical (c : CivilAuthorityOrder) : Bool :=
  c.lawHierarchy.isCanonical &&
  c.socialJustice.isCanonical &&
  c.ecclesial.isCanonical &&
  c.authorityReceivedFromGodForGood &&
  c.authorityExercisedAsService &&
  c.measuredByOriginReasonObject &&
  c.cannotCommandAgainstDignityOrNaturalLaw &&
  c.justHierarchyAndDistributiveJustice &&
  c.regulationsAvoidPersonalVsCommonConflict &&
  c.respectsFundamentalRightsAndDisadvantaged &&
  c.politicalRightsSuspendedOnlyProportionately &&
  c.loyalCollaborationIncludesJustCriticism &&
  c.patriotismBelongsToOrderOfCharity &&
  c.prosperousNationsWelcomeImmigrants &&
  c.authoritiesMaySetCommonGoodConditions &&
  c.immigrantsRespectHeritageObeyShareBurdens &&
  c.conscientiousRefusalOfUnjustDirectives &&
  c.obeyGodRatherThanMen &&
  c.stillFulfillObjectiveCommonGoodUnderOppression &&
  c.defendRightsWithinNaturalLawAndGospel &&
  c.armedResistanceRequiresAllFiveConditions &&
  c.institutionsReflectVisionOfMan &&
  c.rejectingGodTendsTowardTotalitarianism &&
  c.churchDistinctFromPoliticalCommunity &&
  c.churchSignAndSafeguardOfTranscendence &&
  c.churchEncouragesPoliticalFreedom &&
  c.churchPassesMoralJudgmentOnPolitics &&
  c.churchUsesOnlyGospelMeans

/--
Cross-kernel conscientious-refusal theorem (`CCC 2235, 2242`):
linking `LawHierarchy` (`unjust_human_law_not_morally_binding`), `SocialJusticePrinciples`,
and `Deontic` (`intrinsic_evil_object_never_good`). Any civil directive contravening
natural law lacks moral binding force, compels conscientious refusal, and if its chosen
act is deliberate and intrinsically disordered, evaluates as objectively evil.
-/
theorem conscientious_refusal_of_unjust_civil_law (c : CivilAuthorityOrder)
    (hcanon : c.isCanonical = true)
    (d : CivilDirective)
    (hunjust : d.consistentWithNaturalLawAndMoralOrder = false)
    (morallyBinding : Bool)
    (hlink : morallyBinding = true →
      c.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      d.consistentWithNaturalLawAndMoralOrder = true)
    (hdelib : d.linkedAct.isDeliberate = true)
    (hdis : d.linkedAct.object.isIntrinsicallyDisordered = true) :
    morallyBinding = false ∧
    d.mustRefuseInConscience = true ∧
    d.linkedAct.evaluateObjective = .morallyEvil ∧
    c.socialJustice.authorityDerivesFromMoralOrder = true := by
  have hlh : c.lawHierarchy.isCanonical = true := by
    unfold CivilAuthorityOrder.isCanonical at hcanon
    simp only [Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hsj : c.socialJustice.isCanonical = true := by
    unfold CivilAuthorityOrder.isCanonical at hcanon
    simp only [Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hauth : c.socialJustice.authorityDerivesFromMoralOrder = true := by
    simp only [SocialJusticePrinciples.isCanonical, Bool.and_eq_true] at hsj
    exact hsj.1.1.1.1.1.2
  have hnobind : morallyBinding = false :=
    unjust_human_law_not_morally_binding c.lawHierarchy hlh
      d.consistentWithNaturalLawAndMoralOrder morallyBinding hlink hunjust
  have hrefuse : d.mustRefuseInConscience = true := by
    simp [CivilDirective.mustRefuseInConscience, CivilDirective.isJustAndBinding, hunjust]
  have hevil : d.linkedAct.evaluateObjective = .morallyEvil :=
    intrinsic_evil_object_never_good d.linkedAct hdelib hdis
  exact ⟨hnobind, hrefuse, hevil, hauth⟩

/-- Even violating rights or Gospel alone triggers mandatory conscientious refusal (`CCC 2242`). -/
theorem conscientious_refusal_rights_or_gospel (d : CivilDirective)
    (hbad : d.respectsFundamentalPersonRights = false ∨ d.consistentWithGospel = false) :
    d.mustRefuseInConscience = true := by
  rcases hbad with h1 | h2
  · simp [CivilDirective.mustRefuseInConscience, CivilDirective.isJustAndBinding, h1]
  · simp [CivilDirective.mustRefuseInConscience, CivilDirective.isJustAndBinding, h2]

/-- Missing any one of the five cumulative conditions disqualifies armed resistance (`CCC 2243`). -/
theorem armed_resistance_blocked_if_any_condition_missing (r : ArmedResistanceConditions)
    (hmiss :
      r.certainGraveProlongedViolation = false ∨
      r.otherMeansOfRedressExhausted = false ∨
      r.willNotProvokeWorseDisorders = false ∨
      r.wellFoundedHopeOfSuccess = false ∨
      r.noBetterSolutionForeseeable = false) :
    r.allMet = false := by
  rcases hmiss with h1 | h2 | h3 | h4 | h5
  · simp [ArmedResistanceConditions.allMet, h1]
  · simp [ArmedResistanceConditions.allMet, h2]
  · simp [ArmedResistanceConditions.allMet, h3]
  · simp [ArmedResistanceConditions.allMet, h4]
  · simp [ArmedResistanceConditions.allMet, h5]

/-- Reciprocal duties of host nations and immigrants balance charity and common good (`CCC 2241`). -/
theorem immigrant_mutual_obligations (c : CivilAuthorityOrder) (h : c.isCanonical = true) :
    c.prosperousNationsWelcomeImmigrants = true ∧
    c.authoritiesMaySetCommonGoodConditions = true ∧
    c.immigrantsRespectHeritageObeyShareBurdens = true := by
  unfold CivilAuthorityOrder.isCanonical at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- The Church stays distinct from political power while judging moral matters via Gospel means. -/
theorem church_distinct_yet_morally_competent (c : CivilAuthorityOrder) (h : c.isCanonical = true) :
    c.churchDistinctFromPoliticalCommunity = true ∧
    c.churchSignAndSafeguardOfTranscendence = true ∧
    c.churchPassesMoralJudgmentOnPolitics = true ∧
    c.churchUsesOnlyGospelMeans = true := by
  unfold CivilAuthorityOrder.isCanonical at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.2, h.2⟩

/-- Under oppression citizens still render what the objective common good demands (`CCC 2242`). -/
theorem oppression_preserves_objective_common_good_duty (c : CivilAuthorityOrder)
    (h : c.isCanonical = true) :
    c.stillFulfillObjectiveCommonGoodUnderOppression = true ∧
    c.defendRightsWithinNaturalLawAndGospel = true := by
  unfold CivilAuthorityOrder.isCanonical at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩

/-!
### 7. Complete System, Bridge Hypotheses, and *In Brief* Entailments (`B64:2247..2257`)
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
-/

/-- Unified fourth-commandment system integrating family, society, household, and civil order. -/
structure FourthCommandmentSystem where
  scope : FourthCommandmentScope
  family : FamilyInGodsPlan
  society : FamilyAndSociety
  children : DutiesOfChildren
  parents : DutiesOfParents
  civil : CivilAuthorityOrder

/-- Canonical check across every component of the fourth commandment. -/
def FourthCommandmentSystem.isCanonical (sys : FourthCommandmentSystem) : Bool :=
  sys.scope.isCanonical &&
  sys.family.isCanonical &&
  sys.society.isCanonical &&
  sys.children.isCanonical &&
  sys.parents.isCanonical &&
  sys.civil.isCanonical

private theorem canonical_parts (sys : FourthCommandmentSystem) (h : sys.isCanonical = true) :
    sys.scope.isCanonical = true ∧
    sys.family.isCanonical = true ∧
    sys.society.isCanonical = true ∧
    sys.children.isCanonical = true ∧
    sys.parents.isCanonical = true ∧
    sys.civil.isCanonical = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Background bridge hypothesis connecting marital covenant terminology (`2249`) to spousal consent (`2201`). -/
def bridge_2249_consent_frames_covenant (sys : FourthCommandmentSystem) : Prop :=
  sys.family.spousalConsentEstablishesUnion = true ∧
  sys.family.manAndWomanWithChildrenFormsFamily = true →
  sys.family.priorToPublicAuthorityRecognition = true

/-- Background bridge hypothesis tying societal vitality (`2250`) to strengthened domestic life (`2207, 2210`). -/
def bridge_2250_conjugal_health_drives_society (sys : FourthCommandmentSystem) : Prop :=
  sys.society.originalCellOfSocialLife = true ∧
  sys.society.civilDutyToStrengthenMarriageAndMorality = true →
  sys.family.orderedToGoodOfSpouses = true ∧ sys.family.orderedToProcreationAndEducation = true

/-- Background bridge hypothesis linking primacy of following Christ (`2232`) to non-coerced vocations (`2230, 2253`). -/
def bridge_2253_discipleship_frames_vocational_freedom (sys : FourthCommandmentSystem) : Prop :=
  sys.parents.firstChristianVocationIsFollowJesus = true ∧
  sys.parents.welcomeConsecratedAndPriestlyVocations = true →
  sys.parents.adultChoiceOfProfessionAndSpouseWithoutPressure = true

/-- Background bridge hypothesis connecting absent transcendent anthropology (`2244, 2257`) to totalitarian risk. -/
def bridge_2257_gospel_anthropology_guards_against_totalitarianism (sys : FourthCommandmentSystem) : Prop :=
  sys.civil.institutionsReflectVisionOfMan = true ∧
  sys.civil.rejectingGodTendsTowardTotalitarianism = true →
  sys.civil.churchSignAndSafeguardOfTranscendence = true

/-- *In Brief* `CCC 2247`: core imperative to honor father and mother. -/
theorem inBrief_2247_honorParents (sys : FourthCommandmentSystem) (h : sys.isCanonical = true) :
    sys.children.honorGroundedInDivineFatherhood = true ∧
    sys.scope.openingTable = .secondTableLoveOfNeighbor := by
  have hp := canonical_parts sys h
  have hc := hp.2.2.2.1
  simp only [DutiesOfChildren.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1,
    (scope_opens_second_table_and_social_doctrine sys.scope hp.1).1⟩

/-- *In Brief* `CCC 2248`: after God, honor parents and legitimate authorities appointed for good. -/
theorem inBrief_2248_honorParentsAndAuthority (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.scope.orderedAfterLoveOfGod = true ∧
    sys.civil.authorityReceivedFromGodForGood = true ∧
    (∀ r : AuthorityRelationKind, sys.scope.relatesBothDirections r = true) := by
  have hp := canonical_parts sys h
  have hs := hp.1
  have hcv := hp.2.2.2.2.2
  simp only [FourthCommandmentScope.isCanonical, Bool.and_eq_true] at hs
  unfold CivilAuthorityOrder.isCanonical at hcv
  simp only [Bool.and_eq_true] at hcv
  exact ⟨hs.1.1.1.1.1.2,
    hcv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sys.scope.allRelationsReciprocal⟩

/-- *In Brief* `CCC 2249`: conjugal covenant establishes family ordered to spouses and children. -/
theorem inBrief_2249_conjugalCovenant (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true)
    (hbridge : bridge_2249_consent_frames_covenant sys) :
    sys.family.spousalConsentEstablishesUnion = true ∧
    sys.family.orderedToGoodOfSpouses = true ∧
    sys.family.orderedToProcreationAndEducation = true ∧
    sys.family.priorToPublicAuthorityRecognition = true := by
  have hp := canonical_parts sys h
  have hf := hp.2.1
  unfold FamilyInGodsPlan.isCanonical at hf
  simp only [Bool.and_eq_true] at hf
  have hcon := hf.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hmw := hf.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨hcon,
    hf.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hf.1.1.1.1.1.1.1.1.1.1.1.2,
    hbridge ⟨hcon, hmw⟩⟩

/-- *In Brief* `CCC 2250`: personal and societal health depends on healthy conjugal family life. -/
theorem inBrief_2250_societyDependsOnFamily (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true)
    (hbridge : bridge_2250_conjugal_health_drives_society sys) :
    sys.society.originalCellOfSocialLife = true ∧
    sys.society.civilDutyToStrengthenMarriageAndMorality = true ∧
    sys.family.orderedToGoodOfSpouses = true ∧
    sys.family.orderedToProcreationAndEducation = true := by
  have hp := canonical_parts sys h
  have hso := hp.2.2.1
  unfold FamilyAndSociety.isCanonical at hso
  simp only [Bool.and_eq_true] at hso
  have hcell := hso.1.1.1.1.1.1.1.1.2
  have hduty := hso.1.1.2
  have hpair := hbridge ⟨hcell, hduty⟩
  exact ⟨hcell, hduty, hpair.1, hpair.2⟩

/-- *In Brief* `CCC 2251`: respect, gratitude, just obedience, and support foster family harmony. -/
theorem inBrief_2251_childrenDuties (sys : FourthCommandmentSystem) (h : sys.isCanonical = true) :
    sys.children.filialPietyFlowsFromGratitude = true ∧
    sys.children.minorObeysLawfulDirections = true ∧
    sys.children.adultMaterialAndMoralSupportInNeed = true ∧
    sys.children.promotesSiblingAndFamilyHarmony = true := by
  have hp := canonical_parts sys h
  have hc := hp.2.2.2.1
  simp only [DutiesOfChildren.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2, hc.1.1.2, hc.1.2⟩

/-- *In Brief* `CCC 2252`: parents hold primary duty for faith, prayer, virtue, and material/spiritual care. -/
theorem inBrief_2252_parentsPrimaryEducation (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.parents.educationPrimordialAndInalienable = true ∧
    sys.parents.earlyFamilyCatechesisAndParishLiturgy = true ∧
    sys.parents.physicalSpiritualCareAndEducationInFreedom = true ∧
    sys.parents.virtues.isCanonical = true := by
  have hp := canonical_parts sys h
  have hpa := hp.2.2.2.2.1
  unfold DutiesOfParents.isCanonical at hpa
  simp only [Bool.and_eq_true] at hpa
  exact ⟨hpa.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hpa.1.1.1.1.1.1.1.1.1.2,
    hpa.1.1.1.1.1.1.1.2,
    hpa.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩

/-- *In Brief* `CCC 2253`: parents honor children's vocations and teach primacy of following Christ. -/
theorem inBrief_2253_respectVocations (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true)
    (hbridge : bridge_2253_discipleship_frames_vocational_freedom sys) :
    sys.parents.firstChristianVocationIsFollowJesus = true ∧
    sys.parents.welcomeConsecratedAndPriestlyVocations = true ∧
    sys.parents.adultChoiceOfProfessionAndSpouseWithoutPressure = true := by
  have hp := canonical_parts sys h
  have hvoc := parents_vocation_freedom_and_kingdom_priority sys.parents hp.2.2.2.2.1
  exact ⟨hvoc.2.2.1, hvoc.2.2.2, hbridge ⟨hvoc.2.2.1, hvoc.2.2.2⟩⟩

/-- *In Brief* `CCC 2254`: public authority protects fundamental rights and conditions for freedom. -/
theorem inBrief_2254_authorityRespectsRights (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.civil.respectsFundamentalRightsAndDisadvantaged = true ∧
    sys.civil.politicalRightsSuspendedOnlyProportionately = true := by
  have hp := canonical_parts sys h
  have hcv := hp.2.2.2.2.2
  unfold CivilAuthorityOrder.isCanonical at hcv
  simp only [Bool.and_eq_true] at hcv
  exact ⟨hcv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2255`: citizens cooperate with civil authority in truth, justice, solidarity, and freedom. -/
theorem inBrief_2255_citizensCooperate (sys : FourthCommandmentSystem) (h : sys.isCanonical = true) :
    sys.civil.loyalCollaborationIncludesJustCriticism = true ∧
    sys.civil.patriotismBelongsToOrderOfCharity = true ∧
    (∀ k : CivicDutyKind, sys.civil.civicDutyObligatory k = true) := by
  have hp := canonical_parts sys h
  have hcv := hp.2.2.2.2.2
  unfold CivilAuthorityOrder.isCanonical at hcv
  simp only [Bool.and_eq_true] at hcv
  exact ⟨hcv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sys.civil.allCivicDutiesObligatory⟩

/-- *In Brief* `CCC 2256`: citizens must refuse directives violating the moral order. -/
theorem inBrief_2256_conscientiousDisobedience (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true)
    (d : CivilDirective)
    (hunjust : d.consistentWithNaturalLawAndMoralOrder = false) :
    sys.civil.conscientiousRefusalOfUnjustDirectives = true ∧
    sys.civil.obeyGodRatherThanMen = true ∧
    d.mustRefuseInConscience = true := by
  have hp := canonical_parts sys h
  have hcv := hp.2.2.2.2.2
  unfold CivilAuthorityOrder.isCanonical at hcv
  simp only [Bool.and_eq_true] at hcv
  have href : d.mustRefuseInConscience = true := by
    simp [CivilDirective.mustRefuseInConscience, CivilDirective.isJustAndBinding, hunjust]
  exact ⟨hcv.1.1.1.1.1.1.1.1.1.1.1.2, hcv.1.1.1.1.1.1.1.1.1.1.2, href⟩

/-- *In Brief* `CCC 2257`: absent Gospel light on God and man, societies risk totalitarianism. -/
theorem inBrief_2257_visionOfManAndTotalitarianism (sys : FourthCommandmentSystem)
    (h : sys.isCanonical = true)
    (hbridge : bridge_2257_gospel_anthropology_guards_against_totalitarianism sys) :
    sys.civil.institutionsReflectVisionOfMan = true ∧
    sys.civil.rejectingGodTendsTowardTotalitarianism = true ∧
    sys.civil.churchSignAndSafeguardOfTranscendence = true := by
  have hp := canonical_parts sys h
  have hcv := hp.2.2.2.2.2
  unfold CivilAuthorityOrder.isCanonical at hcv
  simp only [Bool.and_eq_true] at hcv
  have hvis := hcv.1.1.1.1.1.1.2
  have htot := hcv.1.1.1.1.1.2
  exact ⟨hvis, htot, hbridge ⟨hvis, htot⟩⟩

/-! ### 8. Structural Node Anchors (`CCC 2196..2257`) -/

/-- The exact slice of 62 structural nodes in `FormalCCC.Structure.Pillar3` for `P3_20_FourthCommandment`. -/
def clusterNodes : List ParagraphNode :=
  p3Chunk10.drop 5 ++ p3Chunk11.take 17

/-- `clusterNodes` spans exactly 62 paragraphs starting at `2196` and ending at `2257`. -/
theorem clusterNodes_exact_span :
    clusterNodes.length = 62 ∧
    (clusterNodes.map (·.cccId)) = List.range' 2196 62 ∧
    (clusterNodes.filter (·.isInBrief)).map (·.cccId) = List.range' 2247 11 := by
  decide

/-! ### 9. Non-Degenerate Constructive Witness and Anti-Collapse Checks -/

private inductive SampleOpAdExtra where
  | createWorld
  | redeemHumanity
  deriving DecidableEq, Repr, BEq

private inductive SampleCommunity where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

private def sampleCreator : CreatorDomain :=
  { label := "GodCreator"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def sampleTrinity : TrinitarianOntology :=
  { DivineOusia := CanonicalDivineOusia
    DivineHypostasis := CanonicalDivineHypostasis
    OperationAdExtra := SampleOpAdExtra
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
    opposedByOrigin := fun a b =>
      match a, b with
      | .father, .son | .son, .father => hasOppositionOfRelation .paternity .filiation = true
      | .father, .holySpirit | .holySpirit, .father =>
          hasOppositionOfRelation .activeSpiration .passiveSpiration = true
      | .son, .holySpirit | .holySpirit, .son =>
          hasOppositionOfRelation .activeSpiration .passiveSpiration = true
      | _, _ => False
    everythingOneExceptOpposition := fun h1 h2 => by
      cases h1 <;> cases h2 <;> simp [hasOppositionOfRelation]
    perichoresis := fun _ _ => True
    perichoresisTotal := fun _ _ => trivial
    actsAdExtra := fun _ _ => True
    inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
    personalPropriety := CanonicalDivineHypostasis.propriety
    proprietiesMatch := ⟨rfl, rfl, rfl⟩
    personalAppropriation := fun h _ => h.propriety
    appropriationByPropriety := fun _ _ => rfl }

private def sampleEcclesial : EcclesialCommunion :=
  { Community := SampleCommunity
    catholicChurch := .catholicChurch
    separatedCommunity := .separatedCommunity
    marks :=
      { isOne := true
        isHoly := true
        isCatholic := true
        isApostolic := true }
    foundation :=
      { builtOnTwelveApostles := true
        petrinePrimacyAndSuccession := true
        collegeOfBishopsInCommunionWithPeter := true
        preservesApostolicDepositOfFaith := true
        mysticalBodyAnimatedByHolySpirit := true }
    hasFullnessOfMeans := fun c => c = .catholicChurch
    hasRealSanctifyingElements := fun _ => True
    inVisiblePetrineCommunion := fun c => c = .catholicChurch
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

private def sampleVirtueHabit : VirtueHabit :=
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

private def sampleSocialJustice : SocialJusticePrinciples :=
  { commonGoodHasThreeElements := true
    subsidiarityProtectsLowerCommunities := true
    solidarityUnitesHumanFamily := true
    authorityDerivesFromMoralOrder := true
    propertyMode := .privatePropertySubordinated
    propertySubordinatedToUniversalDestination := rfl
    privatePropertyLegitimateYetNotAbsolute := true
    deathPenaltyInadmissibleInModernContext := true
    justWageOwedInJustice := true
    legitimateDefenseBoundedByDoubleEffect :=
      { chosenObjectGoodOrNeutral := true
        evilEffectUnintendedSideEffect := true
        goodEffectNotViaEvilMeans := true
        proportionatelyGraveReason := true } }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noMurderOrFalsehood"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "honorParentsAndElders"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleMoralAct (isDisordered : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isDisordered
    conscience :=
      { attunedToObjectiveOrder := !isDisordered
        invincibleIgnorance := false
        culpableNegligence := isDisordered
        followsJudgmentInGoodFaith := !isDisordered }
    object :=
      { objectLabel := if isDisordered then "unjustDecree" else "justPublicMeasure"
        conformsToTrueGood := !isDisordered
        intrinsicallyEvil := isDisordered
        intrinsicallyDisordered := isDisordered }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := if isDisordered then "compelWrongdoing" else "serveCommonGood"
                conformsToTrueGood := !isDisordered
                orderedToUltimateEnd := !isDisordered
                isIntrinsicallyEvil := isDisordered }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Constructive canonical instance of `FourthCommandmentSystem`. -/
def sampleFourthCommandmentSystem : FourthCommandmentSystem :=
  { scope :=
      { preceptPolarity := samplePreceptPolarity
        openingTable := .secondTableLoveOfNeighbor
        groundsDoubleLoveCommand := true
        orderedAfterLoveOfGod := true
        positiveDutyFormulation := true
        introducesSubsequentNeighborPrecepts := true
        foundationOfSocialDoctrine := true
        relatesBothDirections := fun _ => true
        allRelationsReciprocal := fun _ => rfl
        yieldsSpiritualAndTemporalFruits := true
        neglectHarmsCommunitiesAndPersons := true }
    family :=
      { creator := sampleCreator
        trinity := sampleTrinity
        ecclesial := sampleEcclesial
        spousalConsentEstablishesUnion := true
        orderedToGoodOfSpouses := true
        orderedToProcreationAndEducation := true
        manAndWomanWithChildrenFormsFamily := true
        priorToPublicAuthorityRecognition := true
        publicAuthorityObligedToRecognize := true
        referencePointForFamilyForms := true
        divinelyInstitutedFundamentalConstitution := true
        equalPersonalDignity := fun _ => true
        allMembersEqualDignity := fun _ => rfl
        domesticChurchRealizesEcclesialCommunion := true
        communityOfFaithHopeCharity := true
        imageOfTrinitarianCommunion := true
        reflectsPaternalCreationInUpbringing := true
        sharesPrayerScriptureAndMission := true
        mutualAffectionRespectAndDeliberation := true }
    society :=
      { socialJustice := sampleSocialJustice
        originalCellOfSocialLife := true
        fostersFreedomSecurityFraternity := true
        initiatesIntoMoralAndSocialLife := true
        caresForYoungOldSickPoor := true
        subsidiaryAidWhenFamilyUnable := true
        largerBodiesMustNotUsurpPrerogatives := true
        civilDutyToStrengthenMarriageAndMorality := true
        politicalDutyEnsured := fun _ => true
        allPoliticalDutiesEnsured := fun _ => rfl
        relationIsPersonal := fun _ => true
        allRelationsPersonal := fun _ => rfl
        neighborNotReducedToCollectiveUnit := true
        governanceNeedsGoodWillBeyondContracts := true }
    children :=
      { honorGroundedInDivineFatherhood := true
        filialPietyFlowsFromGratitude := true
        docilityAndOpennessToInstruction := true
        minorObeysLawfulDirections := true
        obeysReasonableEntrustedTeachers := true
        mustRefuseMorallyWrongOrder := true
        emancipationEndsObedienceNotRespect := true
        respectRootedInFearOfGod := true
        adultMaterialAndMoralSupportInNeed := true
        promotesSiblingAndFamilyHarmony := true
        specialGratitudeForGiftOfFaith := true }
    parents :=
      { virtues := sampleVirtueHabit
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
        domainFulfilled := fun _ => true
        allDomainsFulfilled := fun _ => rfl }
    civil :=
      { lawHierarchy := sampleLawHierarchy
        socialJustice := sampleSocialJustice
        ecclesial := sampleEcclesial
        authorityReceivedFromGodForGood := true
        authorityExercisedAsService := true
        measuredByOriginReasonObject := true
        cannotCommandAgainstDignityOrNaturalLaw := true
        justHierarchyAndDistributiveJustice := true
        regulationsAvoidPersonalVsCommonConflict := true
        respectsFundamentalRightsAndDisadvantaged := true
        politicalRightsSuspendedOnlyProportionately := true
        loyalCollaborationIncludesJustCriticism := true
        patriotismBelongsToOrderOfCharity := true
        civicDutyObligatory := fun _ => true
        allCivicDutiesObligatory := fun _ => rfl
        prosperousNationsWelcomeImmigrants := true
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
        churchUsesOnlyGospelMeans := true } }

/-- Sample unjust civil directive demanding cooperation against natural law. -/
def sampleUnjustDirective : CivilDirective :=
  { label := "coerceMoralEvil"
    consistentWithNaturalLawAndMoralOrder := false
    respectsFundamentalPersonRights := false
    consistentWithGospel := false
    objectivelyDemandedByCommonGood := false
    linkedAct := sampleMoralAct true }

/-- Sample just civil directive ordering public goods consistently with natural law. -/
def sampleJustDirective : CivilDirective :=
  { label := "maintainPublicRoads"
    consistentWithNaturalLawAndMoralOrder := true
    respectsFundamentalPersonRights := true
    consistentWithGospel := true
    objectivelyDemandedByCommonGood := true
    linkedAct := sampleMoralAct false }

/-- Sample armed-resistance assessment failing one of the five cumulative conditions. -/
def sampleFourOfFiveResistance : ArmedResistanceConditions :=
  { certainGraveProlongedViolation := true
    otherMeansOfRedressExhausted := true
    willNotProvokeWorseDisorders := false
    wellFoundedHopeOfSuccess := true
    noBetterSolutionForeseeable := true }

/-- Sample armed-resistance assessment meeting all five cumulative conditions. -/
def sampleFiveOfFiveResistance : ArmedResistanceConditions :=
  { certainGraveProlongedViolation := true
    otherMeansOfRedressExhausted := true
    willNotProvokeWorseDisorders := true
    wellFoundedHopeOfSuccess := true
    noBetterSolutionForeseeable := true }

/-- Non-degenerate satisfiability and anti-collapse witness for `FourthCommandmentSystem`. -/
theorem fourthCommandmentSystem_satisfiable :
    sampleFourthCommandmentSystem.isCanonical = true ∧
    sampleUnjustDirective.mustRefuseInConscience = true ∧
    sampleJustDirective.isJustAndBinding = true ∧
    sampleFourOfFiveResistance.allMet = false ∧
    sampleFiveOfFiveResistance.allMet = true ∧
    sampleFourthCommandmentSystem.family.trinity.father ≠
      sampleFourthCommandmentSystem.family.trinity.son ∧
    sampleFourthCommandmentSystem.civil.ecclesial.catholicChurch ≠
      sampleFourthCommandmentSystem.civil.ecclesial.separatedCommunity := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact (family_trinitarian_hypostases_distinct sampleFourthCommandmentSystem.family).2.1
  · intro h
    cases h

end FormalCCC.BlindA.Pillar3.FourthCommandment
