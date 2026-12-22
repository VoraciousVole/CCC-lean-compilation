import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar3.MansFreedom

/-!
Adversarial Red-Team Mutant Suite for Pillar 3 Cluster `P3_04_MansFreedom`
(`CCC 1730..1748`, reserved IDs `MUT-2020..MUT-2039`).

Every mutant `Mutant_<Name> (M : CanonicalMansFreedomModel)` satisfies the upfront
**counterfeit-satisfiability contract**:
1. An explicit counterfeit witness theorem
   `exists_counterfeit_<name> : ∃ M_heretic : CanonicalMansFreedomModel, Mutant_<Name> M_heretic`
   constructs a genuine inhabiting model *without* `CanonicalMansFreedomBody`.
2. A strict refutation theorem
   `refutes_<name> (M : CanonicalMansFreedomModel) (hB : CanonicalMansFreedomBody M) : ¬ Mutant_<Name> M`
   proves that the canonical doctrinal body genuinely rules out the counter-position.

Mutants covered (`10` substantive mutants):
- `MUT-2020`: `OneElementCollapse` (`CCC 1730, 1731, 1737`)
- `MUT-2021`: `LibertineLicense` (`CCC 1740`)
- `MUT-2022`: `HardDeterminism` (`CCC 1730, 1731`)
- `MUT-2023`: `GraceRivalsFreedom` (`CCC 1742`)
- `MUT-2024`: `PelagianAutonomy` (`CCC 1740`)
- `MUT-2025`: `EvilMeansRedeemable` (`CCC 1733, 1737`)
- `MUT-2026`: `AvoidableBadEffectNotImputable` (`CCC 1737`)
- `MUT-2027`: `DenialOfChristLiberation` (`CCC 1741, 1748`)
- `MUT-2028`: `IgnoranceNeverDiminishesImputability` (`CCC 1735`)
- `MUT-2029`: `UnforeseenToleratedAlwaysImputable` (`CCC 1737`)
-/

namespace FormalCCC.Mutants.Pillar3.MansFreedom

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.MansFreedom

/-! ## Section 1: Minimal Base Counterfeit Carrier (`PUnit`, Without `Body`) -/

/-- Counterfeit `ToleratedEffectRecord` marking an unforeseen effect as imputable. -/
private def counterfeitToleratedEffect : ToleratedEffectRecord :=
  { label := "counterfeitUnforeseen"
    isBadEffect := true
    willedAsEnd := true
    willedAsMeans := false
    wasForeseeable := false
    agentCouldAvoid := false
    doubleEffect := Ω₀.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect }

/-- Counterfeit `ToleratedEffectRecord` marking an avoidable bad effect as non-imputable. -/
private def counterfeitAvoidableEffect : ToleratedEffectRecord :=
  { label := "counterfeitAvoidable"
    isBadEffect := true
    willedAsEnd := false
    willedAsMeans := false
    wasForeseeable := true
    agentCouldAvoid := false
    doubleEffect := Ω₀.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect }

/-- Counterfeit `SocialFreedomContext` lacking order and common-good bounds. -/
private def counterfeitSocialContext : SocialFreedomContext :=
  { respectsMutualDignity := false
    commonGoodProtected := false
    publicOrderProtected := false
    justSocioEconomicConditions := false
    moralAndReligiousScope := false }

/-- Counterfeit `FreedomActRecord` used solely inside the base heretic model. -/
private def counterfeitActRecord : FreedomActRecord :=
  { freedom := Ω₀.freedom
    moralAct := Ω₀.toKernelAct .virtuousPrudenceAct
    voluntariness := .involuntary
    attenuators := []
    imputability := .full
    orientation := .orderedToGood
    culpableOmissionNegligence := false
    toleratedEffects := [] }

/-- Counterfeit `GraceDocilityProfile` opposing grace and freedom. -/
private def counterfeitGraceProfile : GraceDocilityProfile :=
  { cooperation := Ω₀.cooperation
    docileToPromptings := false
    innerFreedomScore := 0
    growsInTrialsAndPrayer := false
    spiritEducatesCollaborator := false }

/-- Base unconstrained `CanonicalMansFreedomModel` on `PUnit` carriers. -/
private def baseCounterfeitModel : CanonicalMansFreedomModel where
  creator := Ω₀.creator
  creature := Ω₀.creature
  privatio := Ω₀.privatio
  originalSin := Ω₀.originalSin
  grace := Ω₀.grace
  freedom := Ω₀.freedom
  postFallFreedom := Ω₀.postFallFreedom
  cooperation := Ω₀.cooperation
  beatitudeTeleology := Ω₀.beatitudeTeleology
  virtueHabit := Ω₀.virtueHabit
  lawHierarchy := Ω₀.lawHierarchy
  justificationOrder := Ω₀.justificationOrder
  Person := PUnit
  Act := PUnit
  toKernelAct := fun _ => Ω₀.toKernelAct .virtuousPrudenceAct
  Effect := PUnit
  GodEnd := PUnit
  CivilAuthority := PUnit
  GracePrompting := PUnit
  samplePersonA := ()
  samplePersonB := ()
  sampleGoodAct := ()
  sampleEvilAct := ()
  sampleEffectA := ()
  sampleEffectB := ()
  sampleCivilAuthority := ()
  sampleGracePrompting := ()
  godBeatitude := ()
  sovereignGood := ()
  ultimateGood := ()
  createdFiniteEnd := ()
  isRational := fun _ => True
  hasPersonDignity := fun _ => False
  madeInGodImage := fun _ => False
  leftInOwnCounsel := fun _ => False
  canInitiateAndControl := fun _ _ => False
  seeksCreatorOfOwnAccord := fun _ => False
  attainsBlessedPerfectionByCleaving := fun _ => False
  isLikeGodByReason := fun _ => False
  hasFreeWill := fun _ => False
  isMasterOverActs := fun _ => False
  freedomProfile := fun _ => Ω₀.freedom
  freedomRootedInReasonAndWill := fun _ => False
  canActOrNotAct := fun _ _ => False
  canChooseThisOrThat := fun _ _ _ => False
  isDeliberate := fun _ _ => False
  isVoluntary := fun _ _ => False
  isProperlyHumanAct := fun _ => False
  properlyBelongsTo := fun _ _ => False
  actsOnOwnResponsibility := fun _ _ => False
  isResponsibleFor := fun _ _ => False
  shapesOwnLife := fun _ => False
  growsInTruthAndGoodness := fun _ => False
  freedomDirectedToward := fun _ _ => False
  freedomAttainsPerfection := fun _ => False
  boundDefinitivelyTo := fun _ _ => True
  canChooseGoodOrEvil := fun _ => False
  meritsPraiseOrBlame := fun _ _ => False
  meritsRewardOrReproach := fun _ _ => False
  isGoodAct := fun _ => False
  isEvilAct := fun _ => True
  performedBy := fun _ _ => True
  isTrueFreedom := fun _ => False
  inServiceOfGoodAndJust := fun _ => False
  abusesFreedom := fun _ _ => False
  leadsToSlaveryOfSin := fun _ => False
  freedomDegree := fun _ => 0
  goodActsCount := fun _ => 0
  masteryOfWill := fun _ => 0
  exercisesMeans := fun _ _ => False
  actRecord := fun _ => counterfeitActRecord
  imputabilityOf := fun _ _ => .full
  attenuatorAffects := fun _ _ _ => True
  volitionModeOf := fun _ _ => .involuntary
  isImputable := fun _ _ => False
  isNegligentAboutDuty := fun _ _ => True
  effectWilledAsEndOrMeans := fun _ _ _ => False
  effectIsBad := fun _ => True
  effectIsTolerated := fun _ _ _ => True
  effectIsForeseeable := fun _ _ => True
  agentCanAvoidEffect := fun _ _ => True
  effectIsImputable := fun _ _ _ => False
  toleratedEffectSample := counterfeitToleratedEffect
  avoidableBadEffectSample := counterfeitAvoidableEffect
  exercisedInRelations := fun _ _ => False
  naturalRightToBeRecognizedFree := fun _ => False
  owesMutualRespect := fun _ _ => False
  inalienableRightInMatter := fun _ _ => False
  respectsCommonGoodAndPublicOrder := fun _ _ => False
  civilAuthorityProtectsRight := fun _ _ => False
  civilContextSample := counterfeitSocialContext
  rightToSayOrDoAnything := fun _ => True
  selfSufficientEarthlyIndividualismValid := True
  conditionsViolated := fun _ => True
  moralLifeInjured := False
  temptsStrongAndWeakAgainstCharity := False
  deviatesFromMoralLaw := fun _ => True
  suffersDeviationConsequence := fun _ _ => False
  freedomLimitedAndFallible := fun _ => False
  humanityFreelySinned := False
  firstAlienationEngendersOthers := False
  historyAttestsOppressionFromAbuse := False
  christWonSalvationByCross := False
  redeemedFromSinBondage := fun _ => False
  christSetFreeForFreedom := fun _ => False
  inCommunionWithFreeingTruth := fun _ => False
  hasHolySpirit := fun _ => False
  hasSpiritualFreedom := fun _ => False
  hasLibertyOfChildrenOfGod := fun _ => False
  liberationGroundActive := fun _ _ => False
  graceProfile := fun _ => counterfeitGraceProfile
  accordsWithTrueAndGoodSense := fun _ => True
  graceIsRivalOfFreedom := fun _ _ => True
  docilityToGrace := fun _ => 0
  innerFreedomDegree := fun _ => 0
  spiritEducatesFreeCollaborator := fun _ => False
  liturgicalPrayerGranted := fun _ => False
  unboundedLicenseAllowedFlag := true
  graceRivalsFreedomFlag := true
  evilMeansRedeemableFlag := true
  individualismValidFlag := true

/-! ## Section 2: Counterfeit-Satisfiable Heresy Mutants (`MUT-2020..MUT-2029`) -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
One-element collapse mutant: collapses `Person`, `Act`, and `Effect` to singletons.
-/
def Mutant_OneElementCollapse (M : CanonicalMansFreedomModel) : Prop :=
  (∀ p1 p2 : M.Person, p1 = p2) ∧
  (∀ a1 a2 : M.Act, a1 = a2) ∧
  (∀ e1 e2 : M.Effect, e1 = e2)

theorem exists_counterfeit_one_element_collapse :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_OneElementCollapse M_heretic :=
  ⟨baseCounterfeitModel, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- @mutant id=MUT-2020 target=OneElementCollapse target_ccc=[1730,1731,1737] -/
theorem refutes_one_element_collapse
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_OneElementCollapse M := by
  rintro ⟨hp, _, _⟩
  exact hB.distinctPersons (hp M.samplePersonA M.samplePersonB)

/--
@provenance ccc_id=1740 span=0..94 register=R3_DEONTIC
Libertine license mutant (`CCC 1740`): treats freedom as an unbounded license to
say or do anything regardless of truth, justice, and moral law.
-/
def Mutant_LibertineLicense (M : CanonicalMansFreedomModel) : Prop :=
  M.unboundedLicenseAllowedFlag = true ∧
  M.rightToSayOrDoAnything M.samplePersonA

theorem exists_counterfeit_libertine_license :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_LibertineLicense M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, trivial⟩⟩

/-- @mutant id=MUT-2021 target=LibertineLicense target_ccc=[1740] -/
theorem refutes_libertine_license
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_LibertineLicense M := by
  rintro ⟨hf, _⟩
  rw [hB.noUnboundedLicenseFlag] at hf
  cases hf

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
Hard-determinism mutant (`CCC 1730, 1731`): denies that a rational person has
free will and can initiate or control any act.
-/
def Mutant_HardDeterminism (M : CanonicalMansFreedomModel) : Prop :=
  M.isRational M.samplePersonA ∧
  ¬ M.hasFreeWill M.samplePersonA ∧
  (∀ a : M.Act, ¬ M.canInitiateAndControl M.samplePersonA a)

theorem exists_counterfeit_hard_determinism :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_HardDeterminism M_heretic :=
  ⟨baseCounterfeitModel, ⟨trivial, id, fun _ h => h⟩⟩

/-- @mutant id=MUT-2022 target=HardDeterminism target_ccc=[1730,1731] -/
theorem refutes_hard_determinism
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_HardDeterminism M := by
  rintro ⟨hrat, hno, _⟩
  exact hno (hB.rationalLikeGodFreeMaster M.samplePersonA hrat).2.1

/--
@provenance ccc_id=1742 span=0..167 register=R1_ONTOLOGY
Grace-rivalry mutant (`CCC 1742`): portrays divine grace as a rival competing
against authentic human freedom.
-/
def Mutant_GraceRivalsFreedom (M : CanonicalMansFreedomModel) : Prop :=
  M.graceRivalsFreedomFlag = true ∧
  M.graceIsRivalOfFreedom M.samplePersonA M.sampleGracePrompting

theorem exists_counterfeit_grace_rivals_freedom :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_GraceRivalsFreedom M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, trivial⟩⟩

/-- @mutant id=MUT-2023 target=GraceRivalsFreedom target_ccc=[1742] -/
theorem refutes_grace_rivals_freedom
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_GraceRivalsFreedom M := by
  rintro ⟨hf, _⟩
  rw [hB.noGraceRivalryFlag] at hf
  cases hf

/--
@provenance ccc_id=1740 span=94..274 register=R3_DEONTIC
Pelagian self-sufficient autonomy mutant (`CCC 1740`): affirms self-sufficient
earthly individualism independent of grace and moral order.
-/
def Mutant_PelagianAutonomy (M : CanonicalMansFreedomModel) : Prop :=
  M.individualismValidFlag = true ∧
  M.selfSufficientEarthlyIndividualismValid

theorem exists_counterfeit_pelagian_autonomy :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_PelagianAutonomy M_heretic :=
  ⟨baseCounterfeitModel, ⟨rfl, trivial⟩⟩

/-- @mutant id=MUT-2024 target=PelagianAutonomy target_ccc=[1740] -/
theorem refutes_pelagian_autonomy
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_PelagianAutonomy M := by
  rintro ⟨hf, _⟩
  rw [hB.noIndividualismFlag] at hf
  cases hf

/--
@provenance ccc_id=1733 span=115..219 register=R3_DEONTIC
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Redeemable-evil-means mutant (`CCC 1733, 1737`): asserts that morally evil means
can be redeemed by a desired good outcome.
-/
def Mutant_EvilMeansRedeemable (M : CanonicalMansFreedomModel) : Prop :=
  M.evilMeansRedeemableFlag = true

theorem exists_counterfeit_evil_means_redeemable :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_EvilMeansRedeemable M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2025 target=EvilMeansRedeemable target_ccc=[1733,1737] -/
theorem refutes_evil_means_redeemable
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_EvilMeansRedeemable M := by
  intro hf
  dsimp only [Mutant_EvilMeansRedeemable] at hf
  rw [hB.noEvilMeansRedeemableFlag] at hf
  cases hf

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Negligence-excuse mutant (`CCC 1737`): denies imputability for an unwilled bad
effect that was both foreseeable and avoidable.
-/
def Mutant_AvoidableBadEffectNotImputable (M : CanonicalMansFreedomModel) : Prop :=
  M.avoidableBadEffectSample.isImputable = false

theorem exists_counterfeit_avoidable_bad_effect_not_imputable :
    ∃ M_heretic : CanonicalMansFreedomModel,
      Mutant_AvoidableBadEffectNotImputable M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2026 target=AvoidableBadEffectNotImputable target_ccc=[1737] -/
theorem refutes_avoidable_bad_effect_not_imputable
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_AvoidableBadEffectNotImputable M := by
  intro hf
  dsimp only [Mutant_AvoidableBadEffectNotImputable] at hf
  rw [hB.toleratedAndAvoidableRecordSeparation.2] at hf
  cases hf

/--
@provenance ccc_id=1741 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Denial-of-liberation mutant (`CCC 1741, 1748`): denies that Christ has set the
human person free from slavery to sin.
-/
def Mutant_DenialOfChristLiberation (M : CanonicalMansFreedomModel) : Prop :=
  ¬ M.christSetFreeForFreedom M.samplePersonA

theorem exists_counterfeit_denial_of_christ_liberation :
    ∃ M_heretic : CanonicalMansFreedomModel, Mutant_DenialOfChristLiberation M_heretic :=
  ⟨baseCounterfeitModel, id⟩

/-- @mutant id=MUT-2027 target=DenialOfChristLiberation target_ccc=[1741,1748] -/
theorem refutes_denial_of_christ_liberation
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_DenialOfChristLiberation M := by
  intro hno
  exact hno (hB.christCrossWinsSalvationAndFreedom M.samplePersonA).2.2

/--
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Strict-rigorism mutant (`CCC 1735`): insists that ignorance never diminishes or
nullifies moral imputability.
-/
def Mutant_IgnoranceNeverDiminishesImputability (M : CanonicalMansFreedomModel) : Prop :=
  ∀ (p : M.Person) (a : M.Act),
    M.attenuatorAffects p a .ignorance → M.imputabilityOf p a = .full

theorem exists_counterfeit_ignorance_never_diminishes_imputability :
    ∃ M_heretic : CanonicalMansFreedomModel,
      Mutant_IgnoranceNeverDiminishesImputability M_heretic :=
  ⟨baseCounterfeitModel, fun _ _ _ => rfl⟩

/-- @mutant id=MUT-2028 target=IgnoranceNeverDiminishesImputability target_ccc=[1735] -/
theorem refutes_ignorance_never_diminishes_imputability
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_IgnoranceNeverDiminishesImputability M := by
  intro hall
  rcases hB.witnessDiminishableAndNullifiable.1 with ⟨p, a, haff, hdim⟩
  have hfull := hall p a haff
  rw [hdim] at hfull
  cases hfull

/--
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Over-imputation mutant (`CCC 1737`): declares even an unforeseen and unavoidable
tolerated side effect morally imputable.
-/
def Mutant_UnforeseenToleratedAlwaysImputable (M : CanonicalMansFreedomModel) : Prop :=
  M.toleratedEffectSample.isImputable = true

theorem exists_counterfeit_unforeseen_tolerated_always_imputable :
    ∃ M_heretic : CanonicalMansFreedomModel,
      Mutant_UnforeseenToleratedAlwaysImputable M_heretic :=
  ⟨baseCounterfeitModel, rfl⟩

/-- @mutant id=MUT-2029 target=UnforeseenToleratedAlwaysImputable target_ccc=[1737] -/
theorem refutes_unforeseen_tolerated_always_imputable
    (M : CanonicalMansFreedomModel)
    (hB : CanonicalMansFreedomBody M) :
    ¬ Mutant_UnforeseenToleratedAlwaysImputable M := by
  intro ht
  dsimp only [Mutant_UnforeseenToleratedAlwaysImputable] at ht
  rw [hB.toleratedAndAvoidableRecordSeparation.1] at ht
  cases ht

end FormalCCC.Mutants.Pillar3.MansFreedom
