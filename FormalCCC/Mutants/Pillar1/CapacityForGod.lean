import FormalCCC.Kernel
import FormalCCC.BlindA.Pillar1.CapacityForGod
import FormalCCC.BlindB.Pillar1.CapacityForGod
import FormalCCC.Adjudicated.Pillar1.CapacityForGod

/-!
Adversarial Red-Team Mutant Suite for `P1_02_CapacityForGod` (`CCC 26..49`):
- Pure Fideism / Anti-Rational Skepticism (`CCC 31, 34..38`)
- Ontological Univocity Leak (`CCC 40..43`)
- Materialist / Traducianist Soul Reduction (`CCC 33`)
- One-Element Domain & Freedom Collapse (`CCC 27..31, 37..39, 43`)
- Pelagian Autonomy / Denial of Desire & Alienation (`CCC 27, 29, 35`)

Each counter-position (`MUT-1040 .. MUT-1044`, within reserved `MUT-1040..1059`)
is encoded over `CanonicalCapacityForGodModel` and positively refuted under
`CanonicalCapacityForGodBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.CapacityForGod

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.CapacityForGod
  (BondRejectionCause NaturalKnowledgeDeparture ReasonObstacleKind)
open FormalCCC.BlindB.Pillar1.CapacityForGod
  (EpistemicOrder TriadicNamingStage)
open FormalCCC.Adjudicated.Pillar1.CapacityForGod

/--
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=34 span=0..366 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=36 span=0..336 register=R1_ONTOLOGY
@provenance ccc_id=37 span=94..412 register=R1_ONTOLOGY
@provenance ccc_id=38 span=0..392 register=R1_ONTOLOGY
Pure fideism and anti-rational skepticism mutant (`CCC 31, 34..38`): denies
Vatican I natural certainty of God as first principle and last end from creation,
denies strict rational capacity for a personal provident God and natural law,
denies converging arguments or natural attainment of God's existence, or denies the
distinctness and harmony of natural reason and supernatural faith.
-/
def Mutant_PureFideismReasonIncapable (M : CanonicalCapacityForGodModel) : Prop :=
  ¬ M.vaticanOneFirstPrincipleLastEndFromCreatedWorld ∨
  ¬ M.reasonStrictlyCapableOfPersonalProvidentGodAndNaturalLaw ∨
  ¬ M.naturalKnowledgeAttainsExistenceOfPersonalGod ∨
  ¬ M.convergingArgumentsYieldCertainty ∨
  ¬ M.certaintyOfFirstCauseAndFinalEndCalledGod ∨
  ¬ M.proofsPredisposeAndAgreeWithFaith ∨
  ¬ M.intimacyRequiresRevelationAndGraceOfFaith ∨
  ¬ M.revelationNeededForEaseCertaintyWithoutError ∨
  (∃ d : NaturalKnowledgeDeparture, ¬ M.attainsViaDeparture d) ∨
  (∃ ord : EpistemicOrder, ¬ M.epistemicOrdersDistinct ord)

/-- @mutant id=MUT-1040 target=PureFideismReasonIncapable target_ccc=[31,34,35,36,37,38] -/
theorem refutes_pure_fideism_reason_incapable
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    ¬ Mutant_PureFideismReasonIncapable M := by
  intro hMut
  have hEpi := adjudicated_capacity_separates_epistemic_orders M hBody
  rcases hMut with hv1 | hrea | hnat | hconv | hfirst | hpred | hint | hease | ⟨d, hnod⟩ | ⟨ord, hnoord⟩
  · exact hv1 hEpi.2.2.1
  · exact hrea hBody.historicalObstaclesAndReason.1
  · exact hnat hBody.reasonAndFaithBoundary.1
  · exact hconv hBody.twofoldDepartureAttained.1
  · exact hfirst hBody.participationAndFirstCause.2.2.1
  · exact hpred hBody.reasonAndFaithBoundary.2.2.1
  · exact hint hEpi.2.2.2.1
  · exact hease hEpi.2.2.2.2.1
  · exact hnod (hBody.twofoldDepartureAttained.2.2 d)
  · exact hnoord (hBody.moralNecessityOfRevelation.2 ord)

/--
@provenance ccc_id=40 span=0..211 register=R1_ONTOLOGY
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Ontological univocity leak mutant (`CCC 40..43`, Lateran IV *DS* 806): propagates
creaturely spatiotemporal finitude across all analogically good subjects, collapses
Creator and creature, strips apophatic purification from `namedPredicate`, denies
divine infinity or simplicity, or denies real yet non-exhaustive attainment of God.
-/
def Mutant_OntologicalUnivocityLeak (M : CanonicalCapacityForGodModel) : Prop :=
  (∀ x : M.analogical.Entity,
    M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∨
  M.divineSubject = M.creatureSubject ∨
  DomainSubject.divine M.creatorProfile = DomainSubject.creature M.creatureProfile ∨
  M.namedPredicate.isProperlyPurified = false ∨
  M.creatorProfile.isInfinite = false ∨
  M.creatorProfile.isSimple = false ∨
  ¬ M.continualApophaticPurificationNeeded ∨
  ¬ M.languageReallyAttainsGod ∨
  ¬ M.speechCannotExhaustInfiniteSimplicity ∨
  ¬ M.maiorDissimilitudoAndApophaticRelation

/-- @mutant id=MUT-1041 target=OntologicalUnivocityLeak target_ccc=[40,41,42,43] -/
theorem refutes_ontological_univocity_leak
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    ¬ Mutant_OntologicalUnivocityLeak M := by
  intro hMut
  have hAnti := adjudicated_capacity_blocks_univocal_leak M hBody
  rcases hMut with huniv | hsub | hdom | hpur | hinf | hsimp | hapoph | hatt | hexh | hmai
  · exact hAnti.2.1 huniv
  · exact hAnti.1 hsub
  · exact hAnti.2.2.1 hdom
  · rw [hAnti.2.2.2.1] at hpur; cases hpur
  · rw [hAnti.2.2.2.2.1] at hinf; cases hinf
  · rw [hAnti.2.2.2.2.2] at hsimp; cases hsimp
  · exact hapoph hBody.transcendenceAndPurification.2.1
  · exact hatt hBody.attainmentAndMaiorDissimilitudo.1
  · exact hexh hBody.attainmentAndMaiorDissimilitudo.2.1
  · exact hmai hBody.attainmentAndMaiorDissimilitudo.2.2.1

/--
@provenance ccc_id=33 span=0..406 register=R1_ONTOLOGY
Materialist, traducianist, and substance-dualist soul reduction mutant (`CCC 33`):
reduces the spiritual soul to matter, assigns parental or preexistent-emanation
origin to the soul, denies immortality, or denies body-soul unity in one human nature.
-/
def Mutant_MaterialistSoulReduction (M : CanonicalCapacityForGodModel) : Prop :=
  ¬ M.spiritualSoulIrreducibleToMatterOriginatesOnlyInGod ∨
  M.humanAnthropology.soulOrigin = .parentalGeneration ∨
  M.humanAnthropology.soulOrigin = .preexistentEmanation ∨
  M.humanAnthropology.soulIsImmortal = false ∨
  M.humanAnthropology.formsSingleHumanNature = false ∨
  M.humanAnthropology.isCanonical = false

/-- @mutant id=MUT-1042 target=MaterialistSoulReduction target_ccc=[33] -/
theorem refutes_materialist_soul_reduction
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    ¬ Mutant_MaterialistSoulReduction M := by
  intro hMut
  have hSoul := adjudicated_capacity_soul_irreducible_to_matter M hBody
  rcases hMut with hred | hpar | hpre | himm | hform | hcan
  · exact hred hBody.humanPersonAndSoulWay.2.1
  · exact hSoul.2.1 hpar
  · exact hSoul.2.2.1 hpre
  · rw [hSoul.2.2.2.1] at himm; cases himm
  · rw [hSoul.2.2.2.2] at hform; cases hform
  · rw [hBody.humanPersonAndSoulWay.2.2] at hcan; cases hcan

/--
@provenance ccc_id=27 span=518..629 register=R1_ONTOLOGY
@provenance ccc_id=28 span=0..709 register=R4_PASTORAL
@provenance ccc_id=30 span=0..848 register=R4_PASTORAL
@provenance ccc_id=31 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
One-element domain and structural-anchor collapse mutant (`CCC 27..31, 35, 43`):
collapses `analogical.Entity`, `EpistemicOrder`, `NaturalKnowledgeDeparture`,
`TriadicNamingStage`, `BondRejectionCause`, or `ReasonObstacleKind` into singletons,
suppresses authentic human freedom or primary sustenance, or removes any of the 3
`R4_PASTORAL` anchors (`CCC 28, 30, 39`).
-/
def Mutant_OneElementPersonCollapse (M : CanonicalCapacityForGodModel) : Prop :=
  (∀ x y : M.analogical.Entity, x = y) ∨
  (∀ o1 o2 : EpistemicOrder, o1 = o2) ∨
  (∀ d1 d2 : NaturalKnowledgeDeparture, d1 = d2) ∨
  (∀ s1 s2 : TriadicNamingStage, s1 = s2) ∨
  (∀ c1 c2 : BondRejectionCause, c1 = c2) ∨
  (∀ k1 k2 : ReasonObstacleKind, k1 = k2) ∨
  M.humanFreedom.isAuthenticExercise = false ∨
  M.primaryCause.sustainsInBeing = false ∨
  M.secondaryAgent.sustainedByPrimary = false ∨
  M.pastoralAnchors.length ≠ 3 ∨
  M.liturgicalAnchor28.disposesToOpenReception = false ∨
  M.liturgicalAnchor30.disposesToOpenReception = false

/-- @mutant id=MUT-1043 target=OneElementPersonCollapse target_ccc=[27,28,30,31,35,43] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    ¬ Mutant_OneElementPersonCollapse M := by
  intro hMut
  have hAnti := adjudicated_capacity_blocks_univocal_leak M hBody
  have hEpi := adjudicated_capacity_separates_epistemic_orders M hBody
  rcases hMut with hent | hepi | hdep | hst | hbond | hobs | hfree | hprim | hsec | hlen | h28 | h30
  · exact hAnti.1 (hent M.divineSubject M.creatureSubject)
  · exact hEpi.1 (hepi .naturalLightOfReason .supernaturalGraceOfFaith)
  · exact hEpi.2.1 (hdep .physicalWorld .humanPerson)
  · exact (fun h : TriadicNamingStage.creaturelyAffirmation = .apophaticPurification => by cases h)
      (hst .creaturelyAffirmation .apophaticPurification)
  · exact (fun h : BondRejectionCause.revoltAgainstWorldEvil = .sinfulFearHidingFromGodCall => by cases h)
      (hbond .revoltAgainstWorldEvil .sinfulFearHidingFromGodCall)
  · exact (fun h : ReasonObstacleKind.truthsTranscendVisibleOrderAndDemandAbnegation =
        .selfPersuasionTowardDoubtOrFalsehood => by cases h)
      (hobs .truthsTranscendVisibleOrderAndDemandAbnegation .selfPersuasionTowardDoubtOrFalsehood)
  · rw [hBody.humanFreedomAndPrimarySustenance.1] at hfree; cases hfree
  · rw [hBody.humanFreedomAndPrimarySustenance.2.2.1] at hprim; cases hprim
  · rw [hBody.humanFreedomAndPrimarySustenance.2.2.2] at hsec; cases hsec
  · exact hlen hBody.pastoralAnchorsIntact.1
  · rw [hBody.pastoralAnchorsIntact.2.2.2.2.1] at h28; cases h28
  · rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.2] at h30; cases h30

/--
@provenance ccc_id=27 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=29 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=35 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=37 span=413..1106 register=R1_ONTOLOGY
Pelagian autonomy and denial-of-alienation mutant (`CCC 27, 29, 35, 37`): denies
innate human desire, creation for God, or divine sustenance in love, severs truthful
living from free entrustment, denies the six causes whereby humans reject God or the
four historical obstacles impeding reason, or denies gratuitous grace.
-/
def Mutant_PelagianAutonomyOrDenialOfAlienation (M : CanonicalCapacityForGodModel) : Prop :=
  (∃ h : M.HumanPerson, M.isHuman h ∧
    (¬ M.desireWrittenInHeart h ∨
     ¬ M.createdByAndForGod h ∨
     ¬ M.sustainedInExistenceByLove h ∨
     ¬ M.findsTruthAndHappinessOnlyInGod h)) ∨
  (∃ h : M.HumanPerson, M.isHuman h ∧
    M.livesFullyAccordingToTruth h ∧ ¬ M.freelyAcknowledgesAndEntrusts h) ∨
  ¬ M.vitalBondForgettableOrRejectable ∨
  (∃ c : BondRejectionCause, ∀ h : M.HumanPerson, M.isHuman h → ¬ M.bondCanBeForgottenOrRejectedBy h c) ∨
  (∃ k : ReasonObstacleKind, ¬ M.historicalObstacleActive k) ∨
  M.graceGift.gratuitouslyGiven = false

/-- @mutant id=MUT-1044 target=PelagianAutonomyOrDenialOfAlienation target_ccc=[27,29,35,37] -/
theorem refutes_pelagian_autonomy_or_denial_of_alienation
    (M : CanonicalCapacityForGodModel) (hBody : CanonicalCapacityForGodBody M) :
    ¬ Mutant_PelagianAutonomyOrDenialOfAlienation M := by
  intro hMut
  rcases hMut with ⟨h, hh, hbad⟩ | ⟨h, hh, htr, hnoent⟩ | hnovit | ⟨c, hnoc⟩ | ⟨k, hnobs⟩ | hnograce
  · have hdes := hBody.desireAndCreationForGod h hh
    have hsust := hBody.dignityAndSustenanceInLove h hh
    rcases hbad with h1 | h2 | h3 | h4
    · exact h1 hdes.1
    · exact h2 hdes.2.1
    · exact h3 hsust.2
    · exact h4 hdes.2.2.2
  · exact hnoent (hBody.fullTruthLifeRequiresFreeEntrustment h hh htr)
  · exact hnovit hBody.sixCausesCanSeverVitalBond.1
  · rcases hBody.sixCausesCanSeverVitalBond.2 c with ⟨h, hh, hrej⟩
    exact hnoc h hh hrej
  · exact hnobs (hBody.historicalObstaclesAndReason.2 k)
  · rw [hBody.reasonAndFaithBoundary.2.2.2] at hnograce; cases hnograce

end FormalCCC.Mutants.Pillar1.CapacityForGod
