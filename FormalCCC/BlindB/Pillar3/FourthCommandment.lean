import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types

/-!
Track-B Independent Blind Formalization of Cluster `P3_20_FourthCommandment`
(`CCC 2196..2257`, 62 paragraphs: `R1_ONTOLOGY=4`, `R3_DEONTIC=58`, *In Brief* `B64:2247..2257`).

Scope:
1. Second-table opening, charity ordering, and reciprocal duties (`2196..2200`).
2. Family ontology, domestic church, subsidiarity, and societal role (`2201..2213`).
3. Filial reverence, conscience-bounded obedience, and adult care (`2214..2220`).
4. Parental formation duties, school choice, and vocation priority (`2221..2233`).
5. Civil authority, citizenship, migration, conscientious refusal, armed resistance,
   ideological drift, and Church-state distinction (`2234..2246`).
6. Explicit *In Brief* entailment theorems (`2247..2257`) with unstated connectives
   isolated as plain hypothesis `Prop` definitions.

Written independently against `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
Contains zero incomplete proof stubs, zero custom postulates, and non-collapsed carriers.
-/

namespace FormalCCC.BlindB.Pillar3.FourthCommandment

open FormalCCC.Kernel

/-! ## 1. Domain Discriminants & Structural Carriers -/

/-- Two-table partition of the Decalogue ordering divine and neighborly precepts. -/
inductive DecalogueTable where
  | firstTableLoveGod
  | secondTableLoveNeighbor
  deriving DecidableEq, Repr, BEq

/-- Spheres across which legitimate human authority operates for the common good. -/
inductive AuthoritySphere where
  | parental
  | educational
  | workplace
  | civicPolitical
  | ecclesial
  deriving DecidableEq, Repr, BEq

/-- Distinct relational positions inside the family and kinship network. -/
inductive FamilyRole where
  | father
  | mother
  | minorChild
  | emancipatedChild
  | extendedKin
  | sibling
  deriving DecidableEq, Repr, BEq

/-- Moral evaluation of a directive issued by parental or civil authority. -/
inductive DirectiveAlignment where
  | alignedWithMoralOrder
  | neutralIndifferent
  | contraryToMoralOrder
  | violatesFundamentalRights
  | violatesGospelTeaching
  deriving DecidableEq, Repr, BEq

/-- Predicate flagging civil or parental commands forbidden to obey. -/
def DirectiveAlignment.isUnjust : DirectiveAlignment → Bool
  | .contraryToMoralOrder => true
  | .violatesFundamentalRights => true
  | .violatesGospelTeaching => true
  | .alignedWithMoralOrder => false
  | .neutralIndifferent => false

/-- Anthropological orientations shaping public institutions and civic judgment. -/
inductive SocietyWorldview where
  | openToCreatorAndRedeemer
  | selfReferentialIdeology
  | explicitTotalitarian
  deriving DecidableEq, Repr, BEq

/-- Distinct parties bearing reciprocal obligations in international migration. -/
inductive MigrationParty where
  | prosperousHostNation
  | migrantInNeed
  | lawfulBorderRegulator
  deriving DecidableEq, Repr, BEq

/-- The seven protected freedoms and institutional supports owed by political society to families. -/
structure FamilyPoliticalCharter where
  freedomToFoundAndRaiseByConvictions : Bool
  marriageBondStabilityProtected : Bool
  religiousFreedomAndTransmissionMeans : Bool
  propertyEnterpriseWorkHousingEmigration : Bool
  medicalCareAgedAidFamilyBenefits : Bool
  publicSafetyAndMoralHealthProtection : Bool
  freedomOfFamilyAssociationsAndVoice : Bool
  deriving DecidableEq, Repr, BEq

/-- Check whether all seven civic guarantees for family life are upheld. -/
def FamilyPoliticalCharter.allGuaranteed (c : FamilyPoliticalCharter) : Bool :=
  c.freedomToFoundAndRaiseByConvictions &&
  c.marriageBondStabilityProtected &&
  c.religiousFreedomAndTransmissionMeans &&
  c.propertyEnterpriseWorkHousingEmigration &&
  c.medicalCareAgedAidFamilyBenefits &&
  c.publicSafetyAndMoralHealthProtection &&
  c.freedomOfFamilyAssociationsAndVoice

/-- Five cumulative criteria governing legitimacy of armed resistance against oppression. -/
structure ArmedResistanceAssessment where
  certainGraveProlongedViolation : Bool
  allOtherRedressExhausted : Bool
  willNotProvokeWorseDisorders : Bool
  wellFoundedHopeOfSuccess : Bool
  noBetterSolutionForeseeable : Bool
  deriving DecidableEq, Repr, BEq

/-- Armed resistance is legitimate only when every single criterion holds concurrently. -/
def ArmedResistanceAssessment.isLegitimate (r : ArmedResistanceAssessment) : Bool :=
  r.certainGraveProlongedViolation &&
  r.allOtherRedressExhausted &&
  r.willNotProvokeWorseDisorders &&
  r.wellFoundedHopeOfSuccess &&
  r.noBetterSolutionForeseeable

/-- Evaluation of a concrete citizen directive pairing content with its moral alignment. -/
structure CivilDirective where
  label : String
  sphere : AuthoritySphere
  alignment : DirectiveAlignment
  advancesObjectiveCommonGood : Bool
  deriving DecidableEq, Repr, BEq

/-- Outcome type distinguishing duties toward unjust directives from legitimate civic duties. -/
inductive ObedienceVerdict where
  | obeyInGoodFaith
  | refuseInConscience
  deriving DecidableEq, Repr, BEq

/-- Determine the required citizen stance toward a specific civil directive. -/
def evaluateCivilDirective (d : CivilDirective) : ObedienceVerdict :=
  if d.alignment.isUnjust then .refuseInConscience else .obeyInGoodFaith

/-! ## 2. Opening of the Second Table & Scope of the Commandment (`CCC 2196..2200`) -/

/-!
@provenance ccc_id=2196 span=0..781 register=R3_DEONTIC
@provenance ccc_id=2197 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2198 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2199 span=0..685 register=R3_DEONTIC
@provenance ccc_id=2200 span=0..357 register=R3_DEONTIC
-/

/-- Foundational placement, ordering, scope, and fruits of the fourth precept. -/
structure FourthCommandmentFoundation where
  table : DecalogueTable
  summedInLoveOfGodAndNeighbor : Bool
  loveFulfillsLaw : Bool
  godHonoredAboveParents : Bool
  parentsHonoredForLifeAndFaith : Bool
  legitimateAuthoritiesHonoredForOurGood : Bool
  preceptPolarity : PreceptPolarityKind
  introducesLifeMarriageGoodsSpeech : Bool
  foundsChurchSocialDoctrine : Bool
  addressedExpresslyToChildren : Bool
  extendsToKinshipAndElders : Bool
  extendsToSphere : AuthoritySphere → Bool
  includesReciprocalDutyOfSuperiors : Bool
  bringsSpiritualAndTemporalFruits : Bool
  neglectCausesHarmToIndividualsAndSociety : Bool

/-- Canonical validation for the fourth commandment's foundational framing. -/
def FourthCommandmentFoundation.isCanonical (f : FourthCommandmentFoundation) : Bool :=
  (f.table == .secondTableLoveNeighbor) &&
  f.summedInLoveOfGodAndNeighbor &&
  f.loveFulfillsLaw &&
  f.godHonoredAboveParents &&
  f.parentsHonoredForLifeAndFaith &&
  f.legitimateAuthoritiesHonoredForOurGood &&
  (f.preceptPolarity == .positiveAffirmative) &&
  f.introducesLifeMarriageGoodsSpeech &&
  f.foundsChurchSocialDoctrine &&
  f.addressedExpresslyToChildren &&
  f.extendsToKinshipAndElders &&
  f.extendsToSphere .parental &&
  f.extendsToSphere .educational &&
  f.extendsToSphere .workplace &&
  f.extendsToSphere .civicPolitical &&
  f.includesReciprocalDutyOfSuperiors &&
  f.bringsSpiritualAndTemporalFruits &&
  f.neglectCausesHarmToIndividualsAndSociety

/-- Positive formulation places the fourth precept in the second table and grounds social teaching. -/
theorem fourth_opens_second_table_and_grounds_social_doctrine
    (f : FourthCommandmentFoundation) (hc : f.isCanonical = true) :
    f.table = .secondTableLoveNeighbor ∧
    f.preceptPolarity = .positiveAffirmative ∧
    f.foundsChurchSocialDoctrine = true ∧
    f.godHonoredAboveParents = true := by
  simp only [FourthCommandmentFoundation.isCanonical, Bool.and_eq_true] at hc
  refine ⟨?_, ?_, hc.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · have h := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    cases ht : f.table <;> simp [ht] at h ⊢
    all_goals cases h
  · have h := hc.1.1.1.1.1.1.1.1.1.1.1.2
    cases hp : f.preceptPolarity <;> simp [hp] at h ⊢
    all_goals cases h

/-- Scope of the fourth precept encompasses both subordinate honor and reciprocal authority duties. -/
theorem fourth_covers_reciprocal_spheres
    (f : FourthCommandmentFoundation) (hc : f.isCanonical = true) :
    f.extendsToSphere .parental = true ∧
    f.extendsToSphere .educational = true ∧
    f.extendsToSphere .workplace = true ∧
    f.extendsToSphere .civicPolitical = true ∧
    f.includesReciprocalDutyOfSuperiors = true := by
  simp only [FourthCommandmentFoundation.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2⟩

/-- Observing the precept yields spiritual and temporal peace, whereas neglect causes broad harm. -/
theorem fourth_observance_fruits_vs_neglect_harm
    (f : FourthCommandmentFoundation) (hc : f.isCanonical = true) :
    f.bringsSpiritualAndTemporalFruits = true ∧
    f.neglectCausesHarmToIndividualsAndSociety = true := by
  simp only [FourthCommandmentFoundation.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.2, hc.2⟩

/-! ## 3. Nature of the Family, Domestic Church & Society (`CCC 2201..2213`) -/

/-!
@provenance ccc_id=2203 span=0..275 register=R1_ONTOLOGY
@provenance ccc_id=2204 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=2205 span=0..414 register=R1_ONTOLOGY
-/

/-- Ontological constitution of the family as divine institution, domestic church, and Trinitarian icon. -/
structure FamilyOntology where
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  institutedByCreatorInManAndWoman : Bool
  membersEqualInPersonalDignity : Bool
  holdsInherentRightsAndDutiesForCommonGood : Bool
  isDomesticChurchRealization : Bool
  communityOfFaithHopeCharity : Bool
  imagesTrinitarianCommunion : Bool
  reflectsPaternalCreationInProcreationAndEducation : Bool
  sharesInPrayerAndSacrificeOfChrist : Bool
  carriesEvangelizingMission : Bool

/-- Canonical check for the ontological profile of the Christian family. -/
def FamilyOntology.isCanonical (fo : FamilyOntology) : Bool :=
  fo.ecclesial.isCanonical &&
  fo.institutedByCreatorInManAndWoman &&
  fo.membersEqualInPersonalDignity &&
  fo.holdsInherentRightsAndDutiesForCommonGood &&
  fo.isDomesticChurchRealization &&
  fo.communityOfFaithHopeCharity &&
  fo.imagesTrinitarianCommunion &&
  fo.reflectsPaternalCreationInProcreationAndEducation &&
  fo.sharesInPrayerAndSacrificeOfChrist &&
  fo.carriesEvangelizingMission

/-- The domestic church images distinct Divine Persons without collapsing hypostatic distinction. -/
theorem family_images_distinct_trinitarian_persons
    (fo : FamilyOntology) (hc : fo.isCanonical = true) :
    fo.isDomesticChurchRealization = true ∧
    fo.imagesTrinitarianCommunion = true ∧
    fo.trinity.father ≠ fo.trinity.son ∧
    fo.trinity.son ≠ fo.trinity.holySpirit ∧
    fo.trinity.father ≠ fo.trinity.holySpirit := by
  simp only [FamilyOntology.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.2, hc.1.1.1.2, fo.trinity.threeDistinctHypostases⟩

/-!
@provenance ccc_id=2201 span=0..333 register=R3_DEONTIC
@provenance ccc_id=2202 span=0..313 register=R3_DEONTIC
@provenance ccc_id=2206 span=0..346 register=R3_DEONTIC
@provenance ccc_id=2207 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2208 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2209 span=0..365 register=R3_DEONTIC
@provenance ccc_id=2210 span=0..366 register=R3_DEONTIC
@provenance ccc_id=2211 span=0..910 register=R3_DEONTIC
@provenance ccc_id=2212 span=0..606 register=R3_DEONTIC
@provenance ccc_id=2213 span=0..351 register=R3_DEONTIC
-/

/-- Deontic order governing conjugal establishment, family priority, subsidiarity, and neighborly relations. -/
structure ConjugalFamilyOrder where
  covenant : MatrimonialCovenant
  establishedBySpousalConsent : Bool
  orderedToGoodOfSpouses : Bool
  orderedToProcreationAndEducation : Bool
  createsPrimordialFamilyResponsibilities : Bool
  priorToPublicAuthorityRecognition : Bool
  stateObligedToRecognizeFamily : Bool
  servesAsNormalReferencePoint : Bool
  mutualAffectionAndCommonDeliberation : Bool
  originalCellOfSocialLife : Bool
  initiatesMoralValuesAndSocialLife : Bool
  caresForVulnerableMembers : Bool
  subsidiaryAidWhenFamilyUnable : Bool
  largerBodiesMustNotUsurpPrerogatives : Bool
  civilDutyProtectMarriageAndMorality : Bool
  politicalCharter : FamilyPoliticalCharter
  neighborRecognizedAsPersonNotUnit : Bool
  rightRelationsRequireGoodWillBeyondContracts : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical validation of conjugal and societal family norms. -/
def ConjugalFamilyOrder.isCanonical (cf : ConjugalFamilyOrder) : Bool :=
  cf.covenant.isValidMarriage &&
  cf.establishedBySpousalConsent &&
  cf.orderedToGoodOfSpouses &&
  cf.orderedToProcreationAndEducation &&
  cf.createsPrimordialFamilyResponsibilities &&
  cf.priorToPublicAuthorityRecognition &&
  cf.stateObligedToRecognizeFamily &&
  cf.servesAsNormalReferencePoint &&
  cf.mutualAffectionAndCommonDeliberation &&
  cf.originalCellOfSocialLife &&
  cf.initiatesMoralValuesAndSocialLife &&
  cf.caresForVulnerableMembers &&
  cf.subsidiaryAidWhenFamilyUnable &&
  cf.largerBodiesMustNotUsurpPrerogatives &&
  cf.civilDutyProtectMarriageAndMorality &&
  cf.politicalCharter.allGuaranteed &&
  cf.neighborRecognizedAsPersonNotUnit &&
  cf.rightRelationsRequireGoodWillBeyondContracts

/-- Marriage and family precede state recognition, bind public authority, and cannot be usurped. -/
theorem family_priority_and_subsidiarity
    (cf : ConjugalFamilyOrder) (hc : cf.isCanonical = true) :
    cf.priorToPublicAuthorityRecognition = true ∧
    cf.stateObligedToRecognizeFamily = true ∧
    cf.subsidiaryAidWhenFamilyUnable = true ∧
    cf.largerBodiesMustNotUsurpPrerogatives = true := by
  simp only [ConjugalFamilyOrder.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.2,
    hc.1.1.1.1.2⟩

/-- Valid conjugal consent grounds the family's two-fold teleology for spouses and children. -/
theorem conjugal_consent_and_ends
    (cf : ConjugalFamilyOrder) (hc : cf.isCanonical = true) :
    cf.covenant.freeInformedConsent = true ∧
    cf.establishedBySpousalConsent = true ∧
    cf.orderedToGoodOfSpouses = true ∧
    cf.orderedToProcreationAndEducation = true := by
  simp only [ConjugalFamilyOrder.isCanonical, Bool.and_eq_true] at hc
  have hval : cf.covenant.isValidMarriage = true :=
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hconsent : cf.covenant.freeInformedConsent = true := by
    cases hfc : cf.covenant.freeInformedConsent with
    | true => rfl
    | false =>
      have hbad := matrimony_consent_essential cf.covenant hfc
      rw [hbad] at hval
      contradiction
  exact ⟨hconsent,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- Political community must uphold all seven enumerated family rights and protect personhood beyond contracts. -/
theorem political_charter_and_personal_neighbor_relations
    (cf : ConjugalFamilyOrder) (hc : cf.isCanonical = true) :
    cf.politicalCharter.allGuaranteed = true ∧
    cf.neighborRecognizedAsPersonNotUnit = true ∧
    cf.rightRelationsRequireGoodWillBeyondContracts = true := by
  simp only [ConjugalFamilyOrder.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.2, hc.1.2, hc.2⟩

/-! ## 4. Filial Duties (`CCC 2214..2220`) -/

/-!
@provenance ccc_id=2214 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2215 span=0..425 register=R3_DEONTIC
@provenance ccc_id=2216 span=0..352 register=R3_DEONTIC
@provenance ccc_id=2217 span=0..843 register=R3_DEONTIC
@provenance ccc_id=2218 span=0..971 register=R3_DEONTIC
@provenance ccc_id=2219 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2220 span=0..413 register=R3_DEONTIC
-/

/-- Filial piety, conscience-bounded minor obedience, perpetual respect, and adult parental support. -/
structure FilialDuties where
  groundedInDivineFatherhood : Bool
  rootedInGratitudeForLifeAndCare : Bool
  expressedInDocilityAndObedience : Bool
  minorObeysOrderedParentalDirections : Bool
  minorObeysReasonableTeacherDirections : Bool
  minorMustRefuseMorallyWrongOrder : Bool
  emancipationEndsObedience : Bool
  respectRemainsPerpetualAfterEmancipation : Bool
  adultChildGivesMaterialAndMoralSupport : Bool
  fostersSiblingAndFamilyHarmony : Bool
  gratitudeToTransmittersOfFaithAndBaptism : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for filial duty norms. -/
def FilialDuties.isCanonical (fd : FilialDuties) : Bool :=
  fd.groundedInDivineFatherhood &&
  fd.rootedInGratitudeForLifeAndCare &&
  fd.expressedInDocilityAndObedience &&
  fd.minorObeysOrderedParentalDirections &&
  fd.minorObeysReasonableTeacherDirections &&
  fd.minorMustRefuseMorallyWrongOrder &&
  fd.emancipationEndsObedience &&
  fd.respectRemainsPerpetualAfterEmancipation &&
  fd.adultChildGivesMaterialAndMoralSupport &&
  fd.fostersSiblingAndFamilyHarmony &&
  fd.gratitudeToTransmittersOfFaithAndBaptism

/-- State-indexed parental obedience obligation for minor versus emancipated children. -/
def obedienceOwedToParents (fd : FilialDuties) (role : FamilyRole) (dir : DirectiveAlignment) : Bool :=
  match role with
  | .minorChild => if dir.isUnjust then !fd.minorMustRefuseMorallyWrongOrder else fd.minorObeysOrderedParentalDirections
  | .emancipatedChild => !fd.emancipationEndsObedience
  | _ => false

/-- Respect owed to parents persists for both minors and emancipated adult children. -/
def respectOwedToParents (fd : FilialDuties) (role : FamilyRole) : Bool :=
  match role with
  | .minorChild => fd.rootedInGratitudeForLifeAndCare
  | .emancipatedChild => fd.respectRemainsPerpetualAfterEmancipation
  | _ => false

/-- Even minors living at home must refuse orders judged morally wrong in conscience. -/
theorem minor_must_refuse_wrong_order
    (fd : FilialDuties) (hc : fd.isCanonical = true) :
    obedienceOwedToParents fd .minorChild .contraryToMoralOrder = false ∧
    obedienceOwedToParents fd .minorChild .alignedWithMoralOrder = true := by
  simp only [FilialDuties.isCanonical, Bool.and_eq_true] at hc
  simp [obedienceOwedToParents, DirectiveAlignment.isUnjust,
    hc.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2]

/-- Emancipation ends strict obedience to parents while preserving perpetual filial respect. -/
theorem emancipation_ends_obedience_keeps_respect
    (fd : FilialDuties) (hc : fd.isCanonical = true) :
    obedienceOwedToParents fd .emancipatedChild .alignedWithMoralOrder = false ∧
    respectOwedToParents fd .emancipatedChild = true ∧
    fd.adultChildGivesMaterialAndMoralSupport = true := by
  simp only [FilialDuties.isCanonical, Bool.and_eq_true] at hc
  simp [obedienceOwedToParents, respectOwedToParents,
    hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2]

/-! ## 5. Parental Duties & Priority of Vocation (`CCC 2221..2233`) -/

/-!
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

/-- Parental duties of education, faith initiation, care, school choice, and respect for adult vocation. -/
structure ParentalDuties where
  fecundityExtendsToMoralAndSpiritualFormation : Bool
  educationRightAndDutyInalienable : Bool
  regardChildrenAsChildrenOfGod : Bool
  firstResponsibilityForVirtueEducation : Bool
  goodExampleAndBalancedCorrection : Bool
  initiateIntoSolidarityAndGuardFromHarm : Bool
  evangelizeAsFirstHeraldsByMarriageGrace : Bool
  earlyFaithCatechesisPrayerAndParishLink : Bool
  reciprocalHolinessAndMutualForgiveness : Bool
  providePhysicalAndSpiritualNeeds : Bool
  educateInReasonAndFreedom : Bool
  fundamentalRightToChooseSchool : Bool
  stateGuaranteesSchoolChoiceConditions : Bool
  noParentalPressureOnCareerOrSpouse : Bool
  respectSingleServiceToFamilyOrGood : Bool
  familyTiesImportantYetNotAbsolute : Bool
  firstChristianVocationIsFollowJesus : Bool
  welcomeConsecratedOrPriestlyCall : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical validation of parental duties and vocational freedom. -/
def ParentalDuties.isCanonical (pd : ParentalDuties) : Bool :=
  pd.fecundityExtendsToMoralAndSpiritualFormation &&
  pd.educationRightAndDutyInalienable &&
  pd.regardChildrenAsChildrenOfGod &&
  pd.firstResponsibilityForVirtueEducation &&
  pd.goodExampleAndBalancedCorrection &&
  pd.initiateIntoSolidarityAndGuardFromHarm &&
  pd.evangelizeAsFirstHeraldsByMarriageGrace &&
  pd.earlyFaithCatechesisPrayerAndParishLink &&
  pd.reciprocalHolinessAndMutualForgiveness &&
  pd.providePhysicalAndSpiritualNeeds &&
  pd.educateInReasonAndFreedom &&
  pd.fundamentalRightToChooseSchool &&
  pd.stateGuaranteesSchoolChoiceConditions &&
  pd.noParentalPressureOnCareerOrSpouse &&
  pd.respectSingleServiceToFamilyOrGood &&
  pd.familyTiesImportantYetNotAbsolute &&
  pd.firstChristianVocationIsFollowJesus &&
  pd.welcomeConsecratedOrPriestlyCall

/-- Conjugal fecundity cannot stop at biological birth; parents retain primordial school-choice rights. -/
theorem parental_education_and_school_choice_secured
    (pd : ParentalDuties) (hc : pd.isCanonical = true) :
    pd.fecundityExtendsToMoralAndSpiritualFormation = true ∧
    pd.educationRightAndDutyInalienable = true ∧
    pd.fundamentalRightToChooseSchool = true ∧
    pd.stateGuaranteesSchoolChoiceConditions = true := by
  simp only [ParentalDuties.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.2⟩

/-- Calling to discipleship outranks non-absolute family ties and excludes coercion of adult vocations. -/
theorem vocation_priority_over_family_ties
    (pd : ParentalDuties) (hc : pd.isCanonical = true) :
    pd.noParentalPressureOnCareerOrSpouse = true ∧
    pd.familyTiesImportantYetNotAbsolute = true ∧
    pd.firstChristianVocationIsFollowJesus = true ∧
    pd.welcomeConsecratedOrPriestlyCall = true := by
  simp only [ParentalDuties.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-! ## 6. Civil Authority, Conscientious Refusal, Resistance & Church-State (`CCC 2234..2246`) -/

/-!
@provenance ccc_id=2245 span=0..300 register=R1_ONTOLOGY
-/

/-- Ontological non-confusion between the Church and the political community. -/
structure ChurchStateDistinction where
  ecclesial : EcclesialCommunion
  churchNotConfusedWithPoliticalCommunity : Bool
  churchSignAndSafeguardOfTranscendence : Bool
  respectsAndEncouragesCitizenFreedom : Bool

/-- Canonical check for Church-state distinction. -/
def ChurchStateDistinction.isCanonical (cs : ChurchStateDistinction) : Bool :=
  cs.ecclesial.isCanonical &&
  cs.churchNotConfusedWithPoliticalCommunity &&
  cs.churchSignAndSafeguardOfTranscendence &&
  cs.respectsAndEncouragesCitizenFreedom

/-- Church and state remain distinct while safeguarding transcendent human dignity. -/
theorem church_distinct_from_state_safeguards_transcendence
    (cs : ChurchStateDistinction) (hc : cs.isCanonical = true) :
    cs.churchNotConfusedWithPoliticalCommunity = true ∧
    cs.churchSignAndSafeguardOfTranscendence = true ∧
    cs.respectsAndEncouragesCitizenFreedom = true := by
  simp only [ChurchStateDistinction.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.2, hc.1.2, hc.2⟩

/-!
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
@provenance ccc_id=2246 span=0..344 register=R3_DEONTIC
-/

/-- Duties of political authority, citizens, migration parties, resistance limits, and Church moral voice. -/
structure CivilAuthorityAndDuties where
  authorityVestedForGoodFromGod : Bool
  authorityExercisedAsService : Bool
  boundedByDivineOriginReasonAndObject : Bool
  cannotCommandAgainstDignityOrNaturalLaw : Bool
  expressesJustHierarchyAndDistributiveJustice : Bool
  regulationsAvoidSettingSelfAgainstCommonGood : Bool
  respectsFundamentalHumanRights : Bool
  citizenPoliticalRightsNotArbitrarilySuspended : Bool
  loyalCollaborationIncludesJustCriticism : Bool
  citizenDutyTruthJusticeSolidarityFreedom : Bool
  patriotismBelongsToOrderOfCharity : Bool
  payTaxesVoteDefendCountryAndPray : Bool
  prosperousNationsWelcomeMigrantsWithinCapacity : Bool
  hostProtectsGuestNaturalRights : Bool
  stateMayRegulateImmigrationForCommonGood : Bool
  immigrantsRespectLawsAndShareBurdens : Bool
  obligedInConscienceRefuseUnjustDirectives : Bool
  stillFulfillObjectiveCommonGoodUnderOppression : Bool
  defendRightsWithinNaturalAndGospelLaw : Bool
  armedResistanceRequiresAllFiveConditions : Bool
  publicVisionShapesInstitutionJudgment : Bool
  rejectingObjectiveDivineCriterionRisksTotalitarianism : Bool
  churchPassesMoralJudgmentWhenRightsOrSalvationRequire : Bool
  churchUsesOnlyGospelAlignedMeans : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical validation for civil authority, citizenship, migration, and conscientious refusal. -/
def CivilAuthorityAndDuties.isCanonical (ca : CivilAuthorityAndDuties) : Bool :=
  ca.authorityVestedForGoodFromGod &&
  ca.authorityExercisedAsService &&
  ca.boundedByDivineOriginReasonAndObject &&
  ca.cannotCommandAgainstDignityOrNaturalLaw &&
  ca.expressesJustHierarchyAndDistributiveJustice &&
  ca.regulationsAvoidSettingSelfAgainstCommonGood &&
  ca.respectsFundamentalHumanRights &&
  ca.citizenPoliticalRightsNotArbitrarilySuspended &&
  ca.loyalCollaborationIncludesJustCriticism &&
  ca.citizenDutyTruthJusticeSolidarityFreedom &&
  ca.patriotismBelongsToOrderOfCharity &&
  ca.payTaxesVoteDefendCountryAndPray &&
  ca.prosperousNationsWelcomeMigrantsWithinCapacity &&
  ca.hostProtectsGuestNaturalRights &&
  ca.stateMayRegulateImmigrationForCommonGood &&
  ca.immigrantsRespectLawsAndShareBurdens &&
  ca.obligedInConscienceRefuseUnjustDirectives &&
  ca.stillFulfillObjectiveCommonGoodUnderOppression &&
  ca.defendRightsWithinNaturalAndGospelLaw &&
  ca.armedResistanceRequiresAllFiveConditions &&
  ca.publicVisionShapesInstitutionJudgment &&
  ca.rejectingObjectiveDivineCriterionRisksTotalitarianism &&
  ca.churchPassesMoralJudgmentWhenRightsOrSalvationRequire &&
  ca.churchUsesOnlyGospelAlignedMeans

/-- Any civil directive contrary to moral order, fundamental rights, or Gospel teaching must be refused. -/
theorem citizen_must_refuse_unjust_civil_directive
    (ca : CivilAuthorityAndDuties) (hc : ca.isCanonical = true)
    (d : CivilDirective) (hunjust : d.alignment.isUnjust = true) :
    evaluateCivilDirective d = .refuseInConscience ∧
    ca.obligedInConscienceRefuseUnjustDirectives = true ∧
    ca.stillFulfillObjectiveCommonGoodUnderOppression = true := by
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hc
  refine ⟨?_, hc.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.2⟩
  simp [evaluateCivilDirective, hunjust]

/-- Integration with `Kernel.LawHierarchy`: directives violating natural law lack moral binding force. -/
theorem unjust_directive_not_morally_binding_under_law_hierarchy
    (lh : LawHierarchy) (hcanon : lh.isCanonical = true)
    (d : CivilDirective) (morallyBinding : Bool)
    (hlink : morallyBinding = true →
      lh.humanLawBindingIffConsistentWithNatural = true → (!d.alignment.isUnjust) = true)
    (hunjust : d.alignment.isUnjust = true) :
    morallyBinding = false ∧ evaluateCivilDirective d = .refuseInConscience := by
  have hnot : morallyBinding = false :=
    unjust_human_law_not_morally_binding lh hcanon (!d.alignment.isUnjust) morallyBinding hlink
      (by simp [hunjust])
  exact ⟨hnot, by simp [evaluateCivilDirective, hunjust]⟩

/-- Failure of any single criterion renders armed resistance illegitimate. -/
theorem armed_resistance_invalid_if_any_criterion_missing
    (r : ArmedResistanceAssessment)
    (hmiss : r.certainGraveProlongedViolation = false ∨
      r.allOtherRedressExhausted = false ∨
      r.willNotProvokeWorseDisorders = false ∨
      r.wellFoundedHopeOfSuccess = false ∨
      r.noBetterSolutionForeseeable = false) :
    r.isLegitimate = false := by
  rcases hmiss with h1 | h2 | h3 | h4 | h5
  · simp [ArmedResistanceAssessment.isLegitimate, h1]
  · simp [ArmedResistanceAssessment.isLegitimate, h2]
  · simp [ArmedResistanceAssessment.isLegitimate, h3]
  · simp [ArmedResistanceAssessment.isLegitimate, h4]
  · simp [ArmedResistanceAssessment.isLegitimate, h5]

/-- Reciprocal migration duties distinguish host welcome, lawful regulation, and immigrant civic duties. -/
theorem migration_duties_balanced
    (ca : CivilAuthorityAndDuties) (hc : ca.isCanonical = true) :
    ca.prosperousNationsWelcomeMigrantsWithinCapacity = true ∧
    ca.hostProtectsGuestNaturalRights = true ∧
    ca.stateMayRegulateImmigrationForCommonGood = true ∧
    ca.immigrantsRespectLawsAndShareBurdens = true := by
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.2⟩

/-- Classifies totalitarian drift risk when a society rejects an objective criterion rooted in God. -/
def societalTotalitarianRisk (w : SocietyWorldview) : Bool :=
  match w with
  | .openToCreatorAndRedeemer => false
  | .selfReferentialIdeology => true
  | .explicitTotalitarian => true

/-- Rejecting divine truth about man opens the path to ideological or totalitarian power. -/
theorem ideology_rejection_creates_totalitarian_risk
    (ca : CivilAuthorityAndDuties) (hc : ca.isCanonical = true) :
    ca.publicVisionShapesInstitutionJudgment = true ∧
    ca.rejectingObjectiveDivineCriterionRisksTotalitarianism = true ∧
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .openToCreatorAndRedeemer = false := by
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.2, hc.1.1.2, rfl, rfl⟩

/-- Church passes moral judgment on politics for rights or salvation using strictly Gospel-aligned means. -/
theorem church_political_judgment_gospel_means
    (ca : CivilAuthorityAndDuties) (hc : ca.isCanonical = true) :
    ca.churchPassesMoralJudgmentWhenRightsOrSalvationRequire = true ∧
    ca.churchUsesOnlyGospelAlignedMeans = true := by
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.2, hc.2⟩

/-! ## 7. Unified System, Plain-`Prop` Bridges, & *In Brief* Entailments (`B64:2247..2257`) -/

/-- Complete integrated model of the Fourth Commandment cluster over shared `FormalCCC.Kernel` types. -/
structure FourthCommandmentSystem where
  foundation : FourthCommandmentFoundation
  familyOntology : FamilyOntology
  conjugalOrder : ConjugalFamilyOrder
  filialDuties : FilialDuties
  parentalDuties : ParentalDuties
  civilOrder : CivilAuthorityAndDuties
  churchState : ChurchStateDistinction
  lawHierarchy : LawHierarchy
  socialJustice : SocialJusticePrinciples
  preceptPolarity : MoralPreceptPolarity

/-- Joint canonical validity across every sub-component of the Fourth Commandment cluster. -/
def FourthCommandmentSystem.isCanonical (sys : FourthCommandmentSystem) : Bool :=
  sys.foundation.isCanonical &&
  sys.familyOntology.isCanonical &&
  sys.conjugalOrder.isCanonical &&
  sys.filialDuties.isCanonical &&
  sys.parentalDuties.isCanonical &&
  sys.civilOrder.isCanonical &&
  sys.churchState.isCanonical &&
  sys.lawHierarchy.isCanonical &&
  sys.socialJustice.isCanonical &&
  sys.preceptPolarity.isCanonical

/-- Unstated bridge connecting the Decalogue honor formula to explicit parent-and-authority precept scope. -/
def BridgeHonorFormulaToPrecept (sys : FourthCommandmentSystem) : Prop :=
  sys.foundation.parentsHonoredForLifeAndFaith = true →
    sys.foundation.addressedExpresslyToChildren = true ∧
    sys.foundation.legitimateAuthoritiesHonoredForOurGood = true

/-- Unstated bridge connecting healthy conjugal family order to individual and societal well-being. -/
def BridgeFamilyHealthToSocietalWellbeing (sys : FourthCommandmentSystem) : Prop :=
  sys.conjugalOrder.originalCellOfSocialLife = true ∧
  sys.foundation.bringsSpiritualAndTemporalFruits = true →
    sys.conjugalOrder.civilDutyProtectMarriageAndMorality = true

/-- Unstated bridge linking respect for fundamental rights to securing concrete conditions for freedom. -/
def BridgeRightsRespectToFreedomConditions (sys : FourthCommandmentSystem) : Prop :=
  sys.civilOrder.respectsFundamentalHumanRights = true ∧
  sys.civilOrder.expressesJustHierarchyAndDistributiveJustice = true →
    sys.civilOrder.citizenPoliticalRightsNotArbitrarilySuspended = true

/-- Unstated bridge mapping societal vision without Gospel light to ease of totalitarian capture. -/
def BridgeWithoutGospelToTotalitarianism (sys : FourthCommandmentSystem) : Prop :=
  sys.civilOrder.publicVisionShapesInstitutionJudgment = true ∧
  sys.civilOrder.rejectingObjectiveDivineCriterionRisksTotalitarianism = true →
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .explicitTotalitarian = true

/-!
@provenance ccc_id=2247 span=0..57 register=R3_DEONTIC
-/
/-- *In Brief* `2247`: the fourth commandment directly commands honoring father and mother. -/
theorem inBrief_2247_honor_parents_precept
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true)
    (hbridge : BridgeHonorFormulaToPrecept sys) :
    sys.foundation.parentsHonoredForLifeAndFaith = true ∧
    sys.foundation.addressedExpresslyToChildren = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hf : sys.foundation.isCanonical = true := hc.1.1.1.1.1.1.1.1.1
  simp only [FourthCommandmentFoundation.isCanonical, Bool.and_eq_true] at hf
  have hpar := hf.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨hpar, (hbridge hpar).1⟩

/-!
@provenance ccc_id=2248 span=0..154 register=R3_DEONTIC
-/
/-- *In Brief* `2248`: God wills honoring parents after him and all vested with legitimate authority. -/
theorem inBrief_2248_honor_parents_and_authority
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.foundation.godHonoredAboveParents = true ∧
    sys.foundation.parentsHonoredForLifeAndFaith = true ∧
    sys.foundation.legitimateAuthoritiesHonoredForOurGood = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hf : sys.foundation.isCanonical = true := hc.1.1.1.1.1.1.1.1.1
  simp only [FourthCommandmentFoundation.isCanonical, Bool.and_eq_true] at hf
  exact ⟨hf.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hf.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hf.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-!
@provenance ccc_id=2249 span=0..193 register=R3_DEONTIC
-/
/-- *In Brief* `2249`: conjugal covenant and consent ground marriage ordered to spouses and children. -/
theorem inBrief_2249_conjugal_covenant_and_ends
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.conjugalOrder.covenant.freeInformedConsent = true ∧
    sys.conjugalOrder.establishedBySpousalConsent = true ∧
    sys.conjugalOrder.orderedToGoodOfSpouses = true ∧
    sys.conjugalOrder.orderedToProcreationAndEducation = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  exact conjugal_consent_and_ends sys.conjugalOrder hc.1.1.1.1.1.1.1.2

/-!
@provenance ccc_id=2250 span=0..165 register=R3_DEONTIC
-/
/-- *In Brief* `2250`: personal and societal well-being depend closely on healthy conjugal/family life. -/
theorem inBrief_2250_wellbeing_linked_to_family_health
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true)
    (hbridge : BridgeFamilyHealthToSocietalWellbeing sys) :
    sys.conjugalOrder.originalCellOfSocialLife = true ∧
    sys.conjugalOrder.civilDutyProtectMarriageAndMorality = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hfound := fourth_observance_fruits_vs_neglect_harm sys.foundation hc.1.1.1.1.1.1.1.1.1
  have hcf : sys.conjugalOrder.isCanonical = true := hc.1.1.1.1.1.1.1.2
  simp only [ConjugalFamilyOrder.isCanonical, Bool.and_eq_true] at hcf
  have hcell := hcf.1.1.1.1.1.1.1.1.2
  exact ⟨hcell, hbridge ⟨hcell, hfound.1⟩⟩

/-!
@provenance ccc_id=2251 span=0..132 register=R3_DEONTIC
-/
/-- *In Brief* `2251`: children owe respect, gratitude, just obedience, and aid; respect builds harmony. -/
theorem inBrief_2251_filial_duties_and_harmony
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.filialDuties.rootedInGratitudeForLifeAndCare = true ∧
    obedienceOwedToParents sys.filialDuties .minorChild .alignedWithMoralOrder = true ∧
    sys.filialDuties.adultChildGivesMaterialAndMoralSupport = true ∧
    sys.filialDuties.fostersSiblingAndFamilyHarmony = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hfd : sys.filialDuties.isCanonical = true := hc.1.1.1.1.1.1.2
  have hob := (minor_must_refuse_wrong_order sys.filialDuties hfd).2
  simp only [FilialDuties.isCanonical, Bool.and_eq_true] at hfd
  exact ⟨hfd.1.1.1.1.1.1.1.1.1.2, hob, hfd.1.1.2, hfd.1.2⟩

/-!
@provenance ccc_id=2252 span=0..221 register=R3_DEONTIC
-/
/-- *In Brief* `2252`: parents hold first duty to educate in faith, prayer, virtues, and provide needs. -/
theorem inBrief_2252_parental_education_and_provision
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.parentalDuties.firstResponsibilityForVirtueEducation = true ∧
    sys.parentalDuties.earlyFaithCatechesisPrayerAndParishLink = true ∧
    sys.parentalDuties.providePhysicalAndSpiritualNeeds = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hpd : sys.parentalDuties.isCanonical = true := hc.1.1.1.1.1.2
  simp only [ParentalDuties.isCanonical, Bool.and_eq_true] at hpd
  exact ⟨hpd.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hpd.1.1.1.1.1.1.1.1.1.1.2,
    hpd.1.1.1.1.1.1.1.1.2⟩

/-!
@provenance ccc_id=2253 span=0..155 register=R3_DEONTIC
-/
/-- *In Brief* `2253`: parents must respect children's vocations and uphold discipleship of Jesus first. -/
theorem inBrief_2253_respect_vocations_follow_jesus
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.parentalDuties.noParentalPressureOnCareerOrSpouse = true ∧
    sys.parentalDuties.firstChristianVocationIsFollowJesus = true ∧
    sys.parentalDuties.welcomeConsecratedOrPriestlyCall = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hv := vocation_priority_over_family_ties sys.parentalDuties hc.1.1.1.1.1.2
  exact ⟨hv.1, hv.2.2.1, hv.2.2.2⟩

/-!
@provenance ccc_id=2254 span=0..133 register=R3_DEONTIC
-/
/-- *In Brief* `2254`: public authority must respect fundamental human rights and conditions for freedom. -/
theorem inBrief_2254_authority_rights_and_freedom
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true)
    (hbridge : BridgeRightsRespectToFreedomConditions sys) :
    sys.civilOrder.respectsFundamentalHumanRights = true ∧
    sys.civilOrder.citizenPoliticalRightsNotArbitrarilySuspended = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hca : sys.civilOrder.isCanonical = true := hc.1.1.1.1.2
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hca
  have hrights := hca.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hjust := hca.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨hrights, hbridge ⟨hrights, hjust⟩⟩

/-!
@provenance ccc_id=2255 span=0..135 register=R3_DEONTIC
-/
/-- *In Brief* `2255`: citizens must collaborate with authority in truth, justice, solidarity, and freedom. -/
theorem inBrief_2255_citizen_collaboration
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true) :
    sys.civilOrder.citizenDutyTruthJusticeSolidarityFreedom = true ∧
    sys.civilOrder.loyalCollaborationIncludesJustCriticism = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hca : sys.civilOrder.isCanonical = true := hc.1.1.1.1.2
  simp only [CivilAuthorityAndDuties.isCanonical, Bool.and_eq_true] at hca
  exact ⟨hca.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hca.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-!
@provenance ccc_id=2256 span=0..190 register=R3_DEONTIC
-/
/-- *In Brief* `2256`: citizens must refuse civil directives contrary to moral order (obey God first). -/
theorem inBrief_2256_refuse_unjust_directives
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true)
    (d : CivilDirective) (hunjust : d.alignment.isUnjust = true) :
    evaluateCivilDirective d = .refuseInConscience ∧
    sys.civilOrder.obligedInConscienceRefuseUnjustDirectives = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hr := citizen_must_refuse_unjust_civil_directive sys.civilOrder hc.1.1.1.1.2 d hunjust
  exact ⟨hr.1, hr.2.1⟩

/-!
@provenance ccc_id=2257 span=0..167 register=R3_DEONTIC
-/
/-- *In Brief* `2257`: societal conduct reflects a vision of man; lacking Gospel light invites totalitarianism. -/
theorem inBrief_2257_vision_and_totalitarian_risk
    (sys : FourthCommandmentSystem) (hc : sys.isCanonical = true)
    (hbridge : BridgeWithoutGospelToTotalitarianism sys) :
    sys.civilOrder.publicVisionShapesInstitutionJudgment = true ∧
    societalTotalitarianRisk .selfReferentialIdeology = true ∧
    societalTotalitarianRisk .explicitTotalitarian = true := by
  simp only [FourthCommandmentSystem.isCanonical, Bool.and_eq_true] at hc
  have hi := ideology_rejection_creates_totalitarian_risk sys.civilOrder hc.1.1.1.1.2
  have hrisk := hbridge ⟨hi.1, hi.2.1⟩
  exact ⟨hi.1, hrisk.1, hrisk.2⟩

/-! ## 8. Non-Degenerate Constructive Consistency Witness -/

/-- Non-degenerate separation across core Fourth Commandment enum carriers. -/
theorem fourthCommandment_carrier_separation :
    (AuthoritySphere.parental ≠ AuthoritySphere.civicPolitical) ∧
    (FamilyRole.minorChild ≠ FamilyRole.emancipatedChild) ∧
    (DirectiveAlignment.alignedWithMoralOrder ≠ DirectiveAlignment.contraryToMoralOrder) ∧
    (SocietyWorldview.openToCreatorAndRedeemer ≠ SocietyWorldview.explicitTotalitarian) ∧
    (MigrationParty.prosperousHostNation ≠ MigrationParty.migrantInNeed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

private inductive SampleHypostasis where
  | father
  | son
  | holySpirit
  deriving DecidableEq, Repr, BEq

private inductive SampleOusia where
  | oneGodhead
  deriving DecidableEq, Repr, BEq

private inductive SampleOpAdExtra where
  | creationOp
  | sanctificationOp
  deriving DecidableEq, Repr, BEq

private def sampleTrinity : TrinitarianOntology :=
  { DivineOusia := SampleOusia
    DivineHypostasis := SampleHypostasis
    OperationAdExtra := SampleOpAdExtra
    godOusia := .oneGodhead
    father := .father
    son := .son
    holySpirit := .holySpirit
    ousiaOf := fun _ => .oneGodhead
    oneIndivisibleOusia := fun o => by cases o; rfl
    fatherIsGod := rfl
    sonIsGod := rfl
    spiritIsGod := rfl
    threeDistinctHypostases :=
      ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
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
    opposedByOrigin := fun a b => a ≠ b
    everythingOneExceptOpposition := fun a b =>
      ⟨if h : a = b then Or.inl h else Or.inr h, fun h => h⟩
    perichoresis := fun _ _ => True
    perichoresisTotal := fun _ _ => trivial
    actsAdExtra := fun _ _ => True
    inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
    personalPropriety := fun
      | .father => .paternity
      | .son => .filiation
      | .holySpirit => .passiveSpiration
    proprietiesMatch := ⟨rfl, rfl, rfl⟩
    personalAppropriation := fun h _ =>
      match h with
      | .father => .paternity
      | .son => .filiation
      | .holySpirit => .passiveSpiration
    appropriationByPropriety := fun h _ => by cases h <;> rfl }

private inductive SampleCommunity where
  | catholicFull
  | separatedReal
  deriving DecidableEq, Repr, BEq

private def sampleEcclesial : EcclesialCommunion :=
  { Community := SampleCommunity
    catholicChurch := .catholicFull
    separatedCommunity := .separatedReal
    marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
    foundation :=
      { builtOnTwelveApostles := true
        petrinePrimacyAndSuccession := true
        collegeOfBishopsInCommunionWithPeter := true
        preservesApostolicDepositOfFaith := true
        mysticalBodyAnimatedByHolySpirit := true }
    hasFullnessOfMeans := fun c => c = .catholicFull
    hasRealSanctifyingElements := fun _ => True
    inVisiblePetrineCommunion := fun c => c = .catholicFull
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

private def sampleMarriage : MatrimonialCovenant :=
  { baseConfig :=
      { sacrament := .matrimony
        matter := { kind := .matrimony, isProperMatter := true, physicalSign := "spousalConsentAct" }
        form := { kind := .matrimony, isProperForm := true, trinitarianInvocation := false }
        minister :=
          { role := .layOrUnbaptized
            isInStateOfGrace := true
            hasCanonicalJurisdictionOrNecessity := true }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "conjugalCovenant"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := true }
            toDoWhatChurchDoes := true }
        recipient :=
          { isLivingHuman := true
            eligibleRecipient := true
            hasFaithOrEcclesialProxy := true
            freeOfMoralObstacle := true
            openToGrace := true }
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
    spousesAreMinisters := true
    freeInformedConsent := true
    bothSpousesBaptized := true
    unityMonogamous := true
    conjugalFidelity := true
    opennessToFecundity := true
    orderedToGoodOfSpouses := true
    ratified := true
    consummated := true }

/-- Constructive satisfiability proof of the entire Fourth Commandment system over non-collapsed carriers. -/
theorem fourthCommandment_system_inhabited :
    ∃ sys : FourthCommandmentSystem,
      sys.isCanonical = true ∧
      sys.lawHierarchy.eternalLaw ≠ sys.lawHierarchy.naturalLaw ∧
      sys.preceptPolarity.negativeSample.polarity ≠ sys.preceptPolarity.positiveSample.polarity ∧
      BridgeHonorFormulaToPrecept sys ∧
      BridgeFamilyHealthToSocietalWellbeing sys ∧
      BridgeRightsRespectToFreedomConditions sys ∧
      BridgeWithoutGospelToTotalitarianism sys := by
  let fo : FamilyOntology :=
    { trinity := sampleTrinity
      ecclesial := sampleEcclesial
      institutedByCreatorInManAndWoman := true
      membersEqualInPersonalDignity := true
      holdsInherentRightsAndDutiesForCommonGood := true
      isDomesticChurchRealization := true
      communityOfFaithHopeCharity := true
      imagesTrinitarianCommunion := true
      reflectsPaternalCreationInProcreationAndEducation := true
      sharesInPrayerAndSacrificeOfChrist := true
      carriesEvangelizingMission := true }
  let foundation : FourthCommandmentFoundation :=
    { table := .secondTableLoveNeighbor
      summedInLoveOfGodAndNeighbor := true
      loveFulfillsLaw := true
      godHonoredAboveParents := true
      parentsHonoredForLifeAndFaith := true
      legitimateAuthoritiesHonoredForOurGood := true
      preceptPolarity := .positiveAffirmative
      introducesLifeMarriageGoodsSpeech := true
      foundsChurchSocialDoctrine := true
      addressedExpresslyToChildren := true
      extendsToKinshipAndElders := true
      extendsToSphere := fun _ => true
      includesReciprocalDutyOfSuperiors := true
      bringsSpiritualAndTemporalFruits := true
      neglectCausesHarmToIndividualsAndSociety := true }
  let charter : FamilyPoliticalCharter :=
    { freedomToFoundAndRaiseByConvictions := true
      marriageBondStabilityProtected := true
      religiousFreedomAndTransmissionMeans := true
      propertyEnterpriseWorkHousingEmigration := true
      medicalCareAgedAidFamilyBenefits := true
      publicSafetyAndMoralHealthProtection := true
      freedomOfFamilyAssociationsAndVoice := true }
  let cf : ConjugalFamilyOrder :=
    { covenant := sampleMarriage
      establishedBySpousalConsent := true
      orderedToGoodOfSpouses := true
      orderedToProcreationAndEducation := true
      createsPrimordialFamilyResponsibilities := true
      priorToPublicAuthorityRecognition := true
      stateObligedToRecognizeFamily := true
      servesAsNormalReferencePoint := true
      mutualAffectionAndCommonDeliberation := true
      originalCellOfSocialLife := true
      initiatesMoralValuesAndSocialLife := true
      caresForVulnerableMembers := true
      subsidiaryAidWhenFamilyUnable := true
      largerBodiesMustNotUsurpPrerogatives := true
      civilDutyProtectMarriageAndMorality := true
      politicalCharter := charter
      neighborRecognizedAsPersonNotUnit := true
      rightRelationsRequireGoodWillBeyondContracts := true }
  let fd : FilialDuties :=
    { groundedInDivineFatherhood := true
      rootedInGratitudeForLifeAndCare := true
      expressedInDocilityAndObedience := true
      minorObeysOrderedParentalDirections := true
      minorObeysReasonableTeacherDirections := true
      minorMustRefuseMorallyWrongOrder := true
      emancipationEndsObedience := true
      respectRemainsPerpetualAfterEmancipation := true
      adultChildGivesMaterialAndMoralSupport := true
      fostersSiblingAndFamilyHarmony := true
      gratitudeToTransmittersOfFaithAndBaptism := true }
  let pd : ParentalDuties :=
    { fecundityExtendsToMoralAndSpiritualFormation := true
      educationRightAndDutyInalienable := true
      regardChildrenAsChildrenOfGod := true
      firstResponsibilityForVirtueEducation := true
      goodExampleAndBalancedCorrection := true
      initiateIntoSolidarityAndGuardFromHarm := true
      evangelizeAsFirstHeraldsByMarriageGrace := true
      earlyFaithCatechesisPrayerAndParishLink := true
      reciprocalHolinessAndMutualForgiveness := true
      providePhysicalAndSpiritualNeeds := true
      educateInReasonAndFreedom := true
      fundamentalRightToChooseSchool := true
      stateGuaranteesSchoolChoiceConditions := true
      noParentalPressureOnCareerOrSpouse := true
      respectSingleServiceToFamilyOrGood := true
      familyTiesImportantYetNotAbsolute := true
      firstChristianVocationIsFollowJesus := true
      welcomeConsecratedOrPriestlyCall := true }
  let ca : CivilAuthorityAndDuties :=
    { authorityVestedForGoodFromGod := true
      authorityExercisedAsService := true
      boundedByDivineOriginReasonAndObject := true
      cannotCommandAgainstDignityOrNaturalLaw := true
      expressesJustHierarchyAndDistributiveJustice := true
      regulationsAvoidSettingSelfAgainstCommonGood := true
      respectsFundamentalHumanRights := true
      citizenPoliticalRightsNotArbitrarilySuspended := true
      loyalCollaborationIncludesJustCriticism := true
      citizenDutyTruthJusticeSolidarityFreedom := true
      patriotismBelongsToOrderOfCharity := true
      payTaxesVoteDefendCountryAndPray := true
      prosperousNationsWelcomeMigrantsWithinCapacity := true
      hostProtectsGuestNaturalRights := true
      stateMayRegulateImmigrationForCommonGood := true
      immigrantsRespectLawsAndShareBurdens := true
      obligedInConscienceRefuseUnjustDirectives := true
      stillFulfillObjectiveCommonGoodUnderOppression := true
      defendRightsWithinNaturalAndGospelLaw := true
      armedResistanceRequiresAllFiveConditions := true
      publicVisionShapesInstitutionJudgment := true
      rejectingObjectiveDivineCriterionRisksTotalitarianism := true
      churchPassesMoralJudgmentWhenRightsOrSalvationRequire := true
      churchUsesOnlyGospelAlignedMeans := true }
  let cs : ChurchStateDistinction :=
    { ecclesial := sampleEcclesial
      churchNotConfusedWithPoliticalCommunity := true
      churchSignAndSafeguardOfTranscendence := true
      respectsAndEncouragesCitizenFreedom := true }
  let lh : LawHierarchy :=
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
  let sj : SocialJusticePrinciples :=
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
  let mp : MoralPreceptPolarity :=
    { negativeSample :=
        { label := "noMurderOrUnjustHarm"
          polarity := .negativeUniversal
          bindsSemperEtProSemper := true
          admitsNoProportionateException := true
          permitsPrudentialApplication := false }
      positiveSample :=
        { label := "honorParentsAndAuthority"
          polarity := .positiveAffirmative
          bindsSemperEtProSemper := false
          admitsNoProportionateException := false
          permitsPrudentialApplication := true }
      distinctPolarities := by intro h; cases h
      negativeAlwaysBinding := ⟨rfl, rfl⟩
      decalogueIsOrganicWhole := true
      conscienceAppliesLawWithoutInventingTruth := true }
  let sys : FourthCommandmentSystem :=
    { foundation := foundation
      familyOntology := fo
      conjugalOrder := cf
      filialDuties := fd
      parentalDuties := pd
      civilOrder := ca
      churchState := cs
      lawHierarchy := lh
      socialJustice := sj
      preceptPolarity := mp }
  exact ⟨sys, rfl, lh.eternalNeNatural, mp.distinctPolarities,
    fun _ => ⟨rfl, rfl⟩,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩

end FormalCCC.BlindB.Pillar3.FourthCommandment
