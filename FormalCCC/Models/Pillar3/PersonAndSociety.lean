import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar3.PersonAndSociety
import FormalCCC.BlindA.Pillar3.PersonAndSociety
import FormalCCC.BlindB.Pillar3.PersonAndSociety
import FormalCCC.Adjudicated.Pillar3.PersonAndSociety
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P3_10_PersonAndSociety` (`CCC 1877..1896`, `B54: 1890..1896`).

Tightened Option B invariants:
1. Projects all fourteen shared ontological, ecclesial, grace, and moral-law
   singletons directly from `FormalCCC.Models.CanonicalUniverse.Ω₀` by `rfl`
   (`trinity`, `creator`, `creature`, `analogical`, `primaryCausality`,
   `secondaryCausality`, `humanNature`, `ecclesial`, `grace`, `life`,
   `beatitudeTeleology`, `virtueHabit`, `lawHierarchy`,
   `socialJusticePrinciples`).
2. Binds `Person := Ω₀.Person`, `Act := Ω₀.Act`, and `toKernelAct := Ω₀.toKernelAct`
   by `rfl`, synchronizing `personIsBaptized` and `personHasSanctifyingGrace`
   strictly to `Ω₀.personLedger`.
3. Instantiates all `15` structures declared in
   `Adjudicated/Pillar3/PersonAndSociety.lean` (`CanonicalPersonAndSocietyModel`,
   `CanonicalPersonAndSocietyBody`, `InBrief1890`, `InBrief1891`,
   `InBrief1892_Core`, `InBrief1892_Full`, `InBrief1893_Core`, `InBrief1893_Full`,
   `InBrief1894_Core`, `InBrief1894_Full`, `InBrief1895_Core`, `InBrief1895_Full`,
   `InBrief1896_Core`, `InBrief1896_Full`, `PersonAndSocietyInBriefPredicates`)
   plus lossless projections into both `BlindA` and `BlindB`.
4. Exports strict non-vacuous witnesses (`WIT-2140 .. WIT-2142`).
-/

namespace FormalCCC.Models.Pillar3.PersonAndSociety

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.PersonAndSociety
open FormalCCC.Adjudicated.Pillar3.PersonAndSociety
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers & `Ω₀` Model -/

/-- Non-degenerate society carrier distinguishing natural and voluntary bodies. -/
inductive CanonicalSociety where
  | familyHousehold
  | civilCommonwealth
  | localGuild
  deriving DecidableEq, Repr, BEq

/-- Non-degenerate authority carrier distinguishing local and national offices. -/
inductive CanonicalAuthority where
  | municipalCouncil
  | nationalMagistracy
  deriving DecidableEq, Repr, BEq

/-- Non-degenerate social organization carrier projecting into `CanonicalSociety`. -/
inductive CanonicalOrganization where
  | civicAssociation
  | charitableFoundation
  deriving DecidableEq, Repr, BEq

/-- Embedding from social organizations into institutional societies. -/
def orgAsInstitution : CanonicalOrganization → CanonicalSociety
  | .civicAssociation => .localGuild
  | .charitableFoundation => .civilCommonwealth

/-- First distinct human exemplar on `Ω₀`: baptized adult convert in sanctifying grace. -/
def canonicalFirstPerson : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Second distinct human exemplar on `Ω₀`: infant candidate prior to Baptism. -/
def canonicalSecondPerson : Ω₀.Person :=
  ⟨.infantCandidate, .preBaptismOriginalSin⟩

/-- Post-baptismal stage for `.infantCandidate` produced by `Ω₀.stepSacrament`. -/
def canonicalSecondPersonPostBaptism : Ω₀.Person :=
  Ω₀.stepSacrament canonicalSecondPerson .baptismWithVaingloryEvent

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1878 span=0..251 register=R1_ONTOLOGY
@provenance ccc_id=1879 span=0..264 register=R1_ONTOLOGY
@provenance ccc_id=1880 span=0..536 register=R3_DEONTIC
@provenance ccc_id=1881 span=0..192 register=R3_DEONTIC
@provenance ccc_id=1882 span=0..772 register=R3_DEONTIC
@provenance ccc_id=1883 span=0..521 register=R3_DEONTIC
@provenance ccc_id=1884 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=1885 span=0..248 register=R3_DEONTIC
@provenance ccc_id=1886 span=0..1020 register=R3_DEONTIC
@provenance ccc_id=1887 span=0..322 register=R3_DEONTIC
@provenance ccc_id=1888 span=0..518 register=R3_DEONTIC
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Concrete `Ω₀`-anchored witness instantiating `CanonicalPersonAndSocietyModel`.
-/
def canonicalPersonAndSocietyModel : CanonicalPersonAndSocietyModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  analogical := Ω₀.analogical
  primaryCausality := Ω₀.primaryCausality
  secondaryCausality := Ω₀.secondaryCausality
  humanNature := Ω₀.humanNature
  ecclesial := Ω₀.ecclesial
  grace := Ω₀.grace
  life := Ω₀.life
  beatitudeTeleology := Ω₀.beatitudeTeleology
  virtueHabit := Ω₀.virtueHabit
  lawHierarchy := Ω₀.lawHierarchy
  socialJusticePrinciples := Ω₀.socialJusticePrinciples
  Person := Ω₀.Person
  firstPerson := canonicalFirstPerson
  secondPerson := canonicalSecondPerson
  Society := CanonicalSociety
  firstSociety := .familyHousehold
  Authority := CanonicalAuthority
  localAuthority := .municipalCouncil
  Organization := CanonicalOrganization
  asInstitution := orgAsInstitution
  godAnalogyEntity := canonicalCreatorSubject
  humanCommunityAnalogyEntity := canonicalCreatureSubject
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personCalledToGod := fun _ => True
  personFraternityInTruthAndLove := fun p q => p.id ≠ q.id
  personNeedsSocietyByNature := fun _ => True
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  manifestsImageOfGod := true
  conformedToOnlySon := true
  vocationDimensionActive := fun _ => true
  callsEachToDivineBeatitude := true
  resemblesTrinitarianUnity := True
  unityMode := .humanFraternalLikeness
  loveActive := fun _ => true
  loveOfNeighborInseparableFromLoveOfGod := true
  socialNecessityStatus := .intrinsicNatureRequirement
  societyIsExtraneousAddition := false
  exchangeModes := [.reciprocalExchange, .mutualService, .fraternalDialogue]
  realizesPotentialVia := fun _ => true
  developsPotentialAndAnswersVocation := true
  hasTransIndividualUnityPrinciple := fun _ => true
  isVisibleAndSpiritualAssembly := fun _ => true
  societyDimensionPresent := fun _ => true
  temporalPhases := [.gatheredPast, .presentAssembly, .preparedFuture]
  temporalHorizonPresent := fun _ => true
  establishesMemberAsHeir := fun _ => true
  grantsTalentsToDevelop := fun _ => true
  owesLoyaltyToCommunity := fun _ _ => True
  owesRespectToCommonGoodAuthority := fun _ _ => True
  authorityServesCommonGood := fun _ => True
  definedBySpecificPurpose := fun _ => true
  obeysSpecificRules := fun _ => true
  personIsPrincipleOf := fun _ _ => True
  personIsSubjectOf := fun _ _ => True
  personIsEndOf := fun _ _ => True
  personRoleActive := fun
    | .mereInstrument => false
    | _ => true
  prescriptiveOughtHolds := true
  communityNecessityOf := fun
    | .family => .directlyNaturalNecessary
    | .civilState => .directlyNaturalNecessary
    | .voluntaryAssociation => .freelyFormedVoluntary
    | .internationalBody => .freelyFormedVoluntary
  necessaryNaturalSociety := fun _ => true
  encouragesVoluntaryAssociations := true
  coversNationalAndInternational := true
  activeVoluntarySpheres :=
    [.economic, .social, .cultural, .recreational, .sporting, .professional, .political]
  voluntaryAssociationEncouraged := fun _ _ => true
  developsInitiativeAndResponsibility := true
  helpsGuaranteeRights := true
  achievesBeyondIndividualCapacity := true
  socializationDangerExcessiveState := true
  excessiveInterventionThreatensFreedom := true
  higherOrderMustNotUsurpLower := fun _ _ => True
  supportsInNeed := fun _ _ => True
  orderActionPermitted := fun _ _ act =>
    match act with
    | .usurpInternalFunctions => false
    | .excessiveStateIntervention => false
    | .supportInNeed => true
    | .coordinateForCommonGood => true
  coordinatesForCommonGood := true
  godReservesAllPower := false
  entrustsProportionateFunctions := true
  respectsCreatureCapacityAndNature := true
  witnessesRegardForHumanFreedom := true
  rulersServeAsMinistersOfProvidence := true
  civicRulersImitateProvidence := true
  canonicalModeInspiresGovernance := true
  macroStance := .subsidiarityOrdered
  opposesAllCollectivism := true
  setsLimitsForStateIntervention := true
  harmonizesIndividualsAndSocieties := true
  tendsToTrueInternationalOrder := true
  stateInterventionBounded := fun b => b = true
  collectivismPermitted := false
  essentialToHumanVocation := true
  subordinatesTier := fun a b => a.priorityRank < b.priorityRank
  subordinatesStratum := fun a b => decide (a.priority < b.priority)
  primarilySpiritualSociety := true
  sharedSpiritualGoods :=
    [.sharedKnowledge, .rightsAndObligations, .pursuitOfSpiritualValues,
     .appreciationOfBeauty, .culturalHeritageTransmission, .receptionOfOthersAchievements]
  spiritualBenefitRealized := fun _ => true
  guidesCulturalEconomicPoliticalLegalForms := true
  guidesStructuralArena := fun _ => true
  meansEndsOrdering := .properlyOrdered
  generatesUnjustStructures := fun
    | .properlyOrdered => false
    | .meansTreatedAsUltimateEnd => true
    | .personsTreatedAsMereMeans => true
  obstructsCommandmentsOfOrdering := fun
    | .properlyOrdered => false
    | .meansTreatedAsUltimateEnd => true
    | .personsTreatedAsMereMeans => true
  obstructsCommandmentObservance := true
  appealsToSpiritualMoralCapacities := true
  permanentNeedForInnerConversion := true
  priorityOfHeartConversion := true
  eliminatesDutyToReformInstitutions := false
  mandatesRemedyingSinInducingConditions := true
  conformsInstitutionsToJustice := true
  advancesGoodRatherThanHindering := true
  renewalVectorObligatory := fun _ => true
  withoutGraceCannotDiscernNarrowPath := true
  canDiscernNarrowPath := id
  narrowPathBetweenErrors := fun
    | .charitableSelfGiving => true
    | _ => false
  conflictResponseApproved := fun
    | .charityNarrowPath => true
    | _ => false
  isGreatestSocialCommandment := true
  respectsOthersAndTheirRights := true
  requiresPracticeOfJustice := true
  charityAloneEnablesJustice := true
  inspiresSelfGivingLife := true
  personIsObjectOfOrganization := fun _ _ => True
  widespreadParticipationEncouraged := True
  promotesExerciseOfVirtue := True
  obstructsExerciseOfVirtue := false
  charityUrgesJustReforms := True
  noSocialSolutionApartFromGospel := True
  resolvesSocialQuestion := id

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1878 span=0..251 register=R1_ONTOLOGY
@provenance ccc_id=1884 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Proves all fourteen shared singletons, `Person`, `Act`, `toKernelAct`,
`personLedger` predicates, and identity-preserving `Ω₀.stepSacrament`
project directly from `Ω₀` by `rfl`.
-/
theorem canonical_eq_omega0_personAndSociety :
    canonicalPersonAndSocietyModel.trinity = Ω₀.trinity ∧
    canonicalPersonAndSocietyModel.creator = Ω₀.creator ∧
    canonicalPersonAndSocietyModel.creature = Ω₀.creature ∧
    canonicalPersonAndSocietyModel.analogical = Ω₀.analogical ∧
    canonicalPersonAndSocietyModel.primaryCausality = Ω₀.primaryCausality ∧
    canonicalPersonAndSocietyModel.secondaryCausality = Ω₀.secondaryCausality ∧
    canonicalPersonAndSocietyModel.humanNature = Ω₀.humanNature ∧
    canonicalPersonAndSocietyModel.ecclesial = Ω₀.ecclesial ∧
    canonicalPersonAndSocietyModel.grace = Ω₀.grace ∧
    canonicalPersonAndSocietyModel.life = Ω₀.life ∧
    canonicalPersonAndSocietyModel.beatitudeTeleology = Ω₀.beatitudeTeleology ∧
    canonicalPersonAndSocietyModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalPersonAndSocietyModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalPersonAndSocietyModel.socialJusticePrinciples = Ω₀.socialJusticePrinciples ∧
    canonicalPersonAndSocietyModel.Person = Ω₀.Person ∧
    canonicalPersonAndSocietyModel.Act = Ω₀.Act ∧
    canonicalPersonAndSocietyModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalPersonAndSocietyModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalPersonAndSocietyModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalSecondPersonPostBaptism =
      Ω₀.stepSacrament canonicalPersonAndSocietyModel.secondPerson .baptismWithVaingloryEvent ∧
    canonicalSecondPersonPostBaptism.id = canonicalPersonAndSocietyModel.secondPerson.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Body, `IP-2140..2146`, All `B54` Structures, & Projections -/

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1878 span=0..251 register=R1_ONTOLOGY
@provenance ccc_id=1879 span=0..264 register=R1_ONTOLOGY
@provenance ccc_id=1880 span=0..536 register=R3_DEONTIC
@provenance ccc_id=1881 span=0..192 register=R3_DEONTIC
@provenance ccc_id=1882 span=0..772 register=R3_DEONTIC
@provenance ccc_id=1883 span=0..521 register=R3_DEONTIC
@provenance ccc_id=1884 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=1885 span=0..248 register=R3_DEONTIC
@provenance ccc_id=1886 span=0..1020 register=R3_DEONTIC
@provenance ccc_id=1887 span=0..322 register=R3_DEONTIC
@provenance ccc_id=1888 span=0..518 register=R3_DEONTIC
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Proves `canonicalPersonAndSocietyModel` satisfies `CanonicalPersonAndSocietyBody`.
-/
theorem canonicalPersonAndSocietyBody :
    CanonicalPersonAndSocietyBody canonicalPersonAndSocietyModel where
  primaryCreatorMatch := rfl
  secondaryCreatureMatch := rfl
  beatitudeCreatorMatch := rfl
  humanNatureCreatureMatch := rfl
  lifeGraceMatch := rfl
  virtueLifeMatch := rfl
  beatitudeCanonical := rfl
  virtueCanonical := rfl
  lawHierarchyCanonical := rfl
  socialJusticeCanonical := rfl
  lifeActive := rfl
  distinctPersons := by intro h; cases h
  h1877_vocation := ⟨rfl, rfl, rfl, rfl, rfl⟩
  h1878_fraternity :=
    ⟨⟨canonicalCreator, rfl⟩,
     ⟨canonicalCreature, rfl⟩,
     fun _ => trivial, rfl, trivial, Iff.rfl, rfl⟩
  h1879_sociality :=
    ⟨rfl, fun _ => trivial, rfl,
     List.Mem.head _,
     List.Mem.tail _ (List.Mem.head _),
     List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
     rfl, rfl, rfl, rfl⟩
  h1880_society :=
    ⟨rfl, rfl, rfl, rfl,
     List.Mem.head _,
     List.Mem.tail _ (List.Mem.head _),
     List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
     rfl, rfl, rfl,
     fun _ => ⟨rfl, rfl⟩,
     fun _ => ⟨trivial, trivial⟩,
     trivial⟩
  h1881_institution :=
    ⟨rfl, rfl, fun _ _ => ⟨trivial, trivial, trivial⟩,
     rfl, rfl, rfl, rfl, rfl⟩
  h1882_socialization :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun sp => by
       cases sp
       · exact List.Mem.head _
       · exact List.Mem.tail _ (List.Mem.head _)
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
     fun _ _ => rfl, rfl, rfl, rfl⟩
  h1883_subsidiarity := ⟨rfl, rfl, trivial, trivial, rfl, rfl, rfl, rfl, rfl⟩
  h1884_delegation := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h1885_effects := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  h1886_hierarchy :=
    ⟨rfl, by simp [canonicalPersonAndSocietyModel,
       FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialValueTier.priorityRank],
     rfl,
     fun a b hlt => by simpa [canonicalPersonAndSocietyModel] using hlt,
     rfl,
     fun g => by
       cases g
       · exact List.Mem.head _
       · exact List.Mem.tail _ (List.Mem.head _)
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
       · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
     fun _ => rfl, rfl, fun _ => rfl⟩
  h1887_inversion :=
    ⟨rfl, rfl, rfl, fun ord h => by cases ord <;> cases h <;> rfl, rfl⟩
  h1888_reform := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h1889_charity :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @provenance ccc_id=1890 span=0..135 register=R1_ONTOLOGY -/
theorem canonicalInBrief1890 : InBrief1890 canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1890 canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1891 span=0..189 register=R1_ONTOLOGY -/
theorem canonicalInBrief1891 : InBrief1891 canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1891 canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1892 span=0..126 register=R3_DEONTIC -/
theorem canonicalInBrief1892_Core : InBrief1892_Core canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1892_core canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1892 span=0..126 register=R3_DEONTIC -/
theorem canonicalInBrief1892_Full : InBrief1892_Full canonicalPersonAndSocietyModel :=
  body_entails_inBrief1892
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ _ => trivial⟩
    ⟨fun _ => rfl⟩

/-- @provenance ccc_id=1893 span=0..88 register=R3_DEONTIC -/
theorem canonicalInBrief1893_Core : InBrief1893_Core canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1893_core canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1893 span=0..88 register=R3_DEONTIC -/
theorem canonicalInBrief1893_Full : InBrief1893_Full canonicalPersonAndSocietyModel :=
  body_entails_inBrief1893
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ => trivial⟩

/-- @provenance ccc_id=1894 span=0..193 register=R3_DEONTIC -/
theorem canonicalInBrief1894_Core : InBrief1894_Core canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1894_core canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1894 span=0..193 register=R3_DEONTIC -/
theorem canonicalInBrief1894_Full : InBrief1894_Full canonicalPersonAndSocietyModel :=
  body_entails_inBrief1894
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ => ⟨trivial, trivial, trivial⟩⟩

/-- @provenance ccc_id=1895 span=0..118 register=R3_DEONTIC -/
theorem canonicalInBrief1895_Core : InBrief1895_Core canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1895_core canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1895 span=0..118 register=R3_DEONTIC -/
theorem canonicalInBrief1895_Full : InBrief1895_Full canonicalPersonAndSocietyModel :=
  body_entails_inBrief1895
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ => ⟨trivial, fun h => by cases h⟩⟩

/-- @provenance ccc_id=1896 span=0..237 register=R3_DEONTIC -/
theorem canonicalInBrief1896_Core : InBrief1896_Core canonicalPersonAndSocietyModel :=
  body_directly_entails_inBrief1896_core canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/-- @provenance ccc_id=1896 span=0..237 register=R3_DEONTIC -/
theorem canonicalInBrief1896_Full : InBrief1896_Full canonicalPersonAndSocietyModel :=
  body_entails_inBrief1896
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ _ => ⟨trivial, rfl⟩⟩
    ⟨fun _ _ => trivial⟩

/--
@provenance ccc_id=1890 span=0..135 register=R1_ONTOLOGY
@provenance ccc_id=1891 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1892 span=0..126 register=R3_DEONTIC
@provenance ccc_id=1893 span=0..88 register=R3_DEONTIC
@provenance ccc_id=1894 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1895 span=0..118 register=R3_DEONTIC
@provenance ccc_id=1896 span=0..237 register=R3_DEONTIC
Master *In Brief* `B54` entailment invoked on `canonicalPersonAndSocietyModel`
with explicit instances of `IP-2140 .. IP-2146`.
-/
theorem canonicalPersonAndSocietyInBrief :
    PersonAndSocietyInBriefPredicates canonicalPersonAndSocietyModel :=
  body_entails_personAndSociety_inBrief
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    ⟨fun _ _ _ => trivial⟩
    ⟨fun _ => rfl⟩
    ⟨fun _ _ => trivial⟩
    ⟨fun _ _ => ⟨trivial, trivial, trivial⟩⟩
    ⟨fun _ _ => ⟨trivial, fun h => by cases h⟩⟩
    ⟨fun _ _ _ => ⟨trivial, rfl⟩⟩
    ⟨fun _ _ => trivial⟩

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Canonical `BlindA` model projected losslessly from `canonicalPersonAndSocietyModel`.
-/
def canonicalBlindAPersonAndSocietyModel :
    FormalCCC.BlindA.Pillar3.PersonAndSociety.PersonAndSocietyModel :=
  canonical_to_blindA_model canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Verifies the projected `BlindA` model satisfies `isCanonical = true`.
-/
theorem canonicalBlindAPersonAndSociety_isCanonical :
    canonicalBlindAPersonAndSocietyModel.isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalPersonAndSocietyModel canonicalPersonAndSocietyBody

/--
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1889 span=0..571 register=R3_DEONTIC
Canonical `BlindB` body projected losslessly with explicit all-tier subsidiarity proofs.
-/
def canonicalBlindBPersonAndSocietyBody :
    FormalCCC.BlindB.Pillar3.PersonAndSociety.PersonAndSocietyBody :=
  canonical_to_blindB_body
    canonicalPersonAndSocietyModel
    canonicalPersonAndSocietyBody
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-2140 .. WIT-2142`) -/

/--
@non_trivial_witness id=WIT-2140 register=R1_ONTOLOGY
Proves distinct human exemplars (`firstPerson ≠ secondPerson`), pairwise distinct
Trinitarian Hypostases sharing one indivisible `Ousia`, Creator-creature separation
on `Ω₀.analogical`, and identity-preserving Baptism transition on `.infantCandidate`.
-/
theorem witness_personAndSociety_persons_trinity_and_analogy :
    let p_pre := canonicalPersonAndSocietyModel.secondPerson
    let p_post := Ω₀.stepSacrament p_pre .baptismWithVaingloryEvent
    canonicalPersonAndSocietyModel.firstPerson ≠ canonicalPersonAndSocietyModel.secondPerson ∧
    canonicalPersonAndSocietyModel.trinity.father ≠ canonicalPersonAndSocietyModel.trinity.son ∧
    canonicalPersonAndSocietyModel.trinity.son ≠ canonicalPersonAndSocietyModel.trinity.holySpirit ∧
    canonicalPersonAndSocietyModel.trinity.father ≠ canonicalPersonAndSocietyModel.trinity.holySpirit ∧
    canonicalPersonAndSocietyModel.trinity.ousiaOf canonicalPersonAndSocietyModel.trinity.father =
      canonicalPersonAndSocietyModel.trinity.ousiaOf canonicalPersonAndSocietyModel.trinity.son ∧
    canonicalPersonAndSocietyModel.godAnalogyEntity ≠
      canonicalPersonAndSocietyModel.humanCommunityAnalogyEntity ∧
    p_pre ≠ p_post ∧
    p_pre.id = p_post.id ∧
    (Ω₀.personLedger p_pre).isBaptized = false ∧
    (Ω₀.personLedger p_post).isBaptized = true ∧
    (Ω₀.personLedger p_post).hasSanctifyingGrace = true := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2141 register=R3_DEONTIC
Proves non-collapse of social carriers (`CanonicalSociety`, `CanonicalAuthority`,
`CanonicalOrganization`), subsidiarity and social-justice principles projected from `Ω₀`,
and opposite evaluations on `Ω₀.Act` (`justWagePaymentAct` vs. `arbitraryDominationAct`).
-/
theorem witness_personAndSociety_social_carriers_and_acts :
    CanonicalSociety.familyHousehold ≠ CanonicalSociety.civilCommonwealth ∧
    CanonicalSociety.civilCommonwealth ≠ CanonicalSociety.localGuild ∧
    CanonicalAuthority.municipalCouncil ≠ CanonicalAuthority.nationalMagistracy ∧
    CanonicalOrganization.civicAssociation ≠ CanonicalOrganization.charitableFoundation ∧
    canonicalPersonAndSocietyModel.socialJusticePrinciples.propertyMode ≠ .absolutePropertyUnbounded ∧
    canonicalPersonAndSocietyModel.socialJusticePrinciples.propertyMode ≠ .universalDestination ∧
    canonicalPersonAndSocietyModel.communityNecessityOf .family ≠
      canonicalPersonAndSocietyModel.communityNecessityOf .voluntaryAssociation ∧
    canonicalPersonAndSocietyModel.macroStance ≠ .stateCollectivism ∧
    CanonicalAct.justWagePaymentAct ≠ CanonicalAct.arbitraryDominationAct ∧
    (canonicalPersonAndSocietyModel.toKernelAct .justWagePaymentAct).evaluateObjective =
      .morallyGood ∧
    (canonicalPersonAndSocietyModel.toKernelAct .arbitraryDominationAct).evaluateObjective =
      .morallyEvil ∧
    (canonicalPersonAndSocietyModel.toKernelAct .justWagePaymentAct).evaluateObjective ≠
      (canonicalPersonAndSocietyModel.toKernelAct .arbitraryDominationAct).evaluateObjective := by
  have hprop := socialJustice_blocks_absolute_property_and_collectivism
    canonicalPersonAndSocietyModel.socialJusticePrinciples
  refine ⟨?_, ?_, ?_, ?_, hprop.1, hprop.2, ?_, ?_, ?_, rfl, rfl, ?_⟩
  all_goals intro h; cases h

/--
@non_trivial_witness id=WIT-2142 register=R3_DEONTIC
Proves pairwise separation across `PersonAndSociety` taxonomies (`PersonalistRole`,
`SocialAgencyLevel`, `SocialValueTier`, `ValueStratum`, `MeansEndsOrdering`,
`EvilResponseStance`, `SocialConflictResponse`, `RenewalVector`) and strict priority
ordering of interior-spiritual over physical-instinctual goods.
-/
theorem witness_personAndSociety_taxonomies_and_hierarchy :
    FormalCCC.BlindB.Pillar3.PersonAndSociety.PersonalistRole.principle ≠
      FormalCCC.BlindB.Pillar3.PersonAndSociety.PersonalistRole.subject ∧
    FormalCCC.BlindB.Pillar3.PersonAndSociety.PersonalistRole.endGoal ≠
      FormalCCC.BlindB.Pillar3.PersonAndSociety.PersonalistRole.mereInstrument ∧
    FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialAgencyLevel.individualPerson ≠
      FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialAgencyLevel.higherOrderState ∧
    FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialAgencyLevel.intermediaryBody ≠
      FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialAgencyLevel.internationalOrder ∧
    FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialValueTier.physicalAndInstinctual ≠
      FormalCCC.BlindA.Pillar3.PersonAndSociety.SocialValueTier.interiorAndSpiritual ∧
    FormalCCC.BlindB.Pillar3.PersonAndSociety.ValueStratum.physicalInstinctual.priority <
      FormalCCC.BlindB.Pillar3.PersonAndSociety.ValueStratum.interiorSpiritual.priority ∧
    FormalCCC.BlindA.Pillar3.PersonAndSociety.MeansEndsOrdering.properlyOrdered ≠
      FormalCCC.BlindA.Pillar3.PersonAndSociety.MeansEndsOrdering.personsTreatedAsMereMeans ∧
    FormalCCC.BlindA.Pillar3.PersonAndSociety.EvilResponseStance.cowardlyCapitulation ≠
      FormalCCC.BlindA.Pillar3.PersonAndSociety.EvilResponseStance.charitableSelfGiving ∧
    FormalCCC.BlindB.Pillar3.PersonAndSociety.SocialConflictResponse.violenceWorseningEvil ≠
      FormalCCC.BlindB.Pillar3.PersonAndSociety.SocialConflictResponse.charityNarrowPath ∧
    FormalCCC.BlindB.Pillar3.PersonAndSociety.RenewalVector.innerConversionOfHeart ≠
      FormalCCC.BlindB.Pillar3.PersonAndSociety.RenewalVector.institutionalAndLivingRemedy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_lt_succ 1, ?_, ?_, ?_, ?_⟩
  all_goals intro h; cases h

end FormalCCC.Models.Pillar3.PersonAndSociety
