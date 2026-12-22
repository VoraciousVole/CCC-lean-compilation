import FormalCCC.Kernel
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Pillar3
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar3.MansFreedom
import FormalCCC.Adjudicated.Pillar3.MansFreedom

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B48` entailment closure,
unbridged non-redundancy witness, and `= rfl` projection theorems for Pillar 3
Cluster `P3_04_MansFreedom` (`CCC 1730..1748`, Tier 1, `WIT-2020..2039`).

Verifies:
1. All 9 structures declared in `FormalCCC.Adjudicated.Pillar3.MansFreedom`
   (`CanonicalMansFreedomModel`, `CanonicalMansFreedomBody`, `InBrief1743`..`InBrief1748`,
   `MansFreedomInBriefPredicates`) are instantiated over `Ω₀` (`T2-F12-05`).
2. All 12 shared singletons (`creator`, `creature`, `privatio`, `originalSin`,
   `grace`, `freedom`, `postFallFreedom`, `cooperation`, `beatitudeTeleology`,
   `virtueHabit`, `lawHierarchy`, `justificationOrder`) plus `Person`, `Act`, and
   `toKernelAct` project directly from `Ω₀` by `= rfl`, witnessed in
   `mansFreedom_projects_omega0_rfl`.
3. Strict non-triviality witnesses (`WIT-2020..WIT-2022`) establish carrier
   distinctness (`|D| > 1`), `Ω₀.Person` grace-vs-slavery decoupling,
   `imputabilityOf` alignment with `Ω₀.toKernelAct` (diminished vs. nullified vs. full),
   reconciled `CCC 1737` foreseeable-and-avoidable tolerated-effect separation,
   strict monotonicity of moral freedom under good acts, growth means, and grace docility,
   and Trinitarian/beatitude distinction.
-/

namespace FormalCCC.Models.Pillar3.MansFreedom

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar3.MansFreedom
open FormalCCC.Adjudicated.Pillar3.MansFreedom

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers (`|D| > 1`) -/

/--
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
Two-element carrier separating an unforeseeable/unavoidable side effect from a
foreseeable and avoidable harmful outcome (`CCC 1737`).
-/
inductive MansFreedomEffect where
  | unforeseenHarmEffect
  | avoidableNegligentHarmEffect
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1738 span=361..489 register=R3_DEONTIC
Two-element carrier representing civil authorities obligated to protect moral
and religious freedom within common-good and public-order bounds.
-/
inductive MansFreedomAuthority where
  | localMagistrate
  | supremeAuthority
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1742 span=0..413 register=R1_ONTOLOGY
Two-element carrier representing divine grace promptings cooperating non-rivalrously
with human freedom.
-/
inductive MansFreedomGracePrompting where
  | actualGraceLight
  | interiorInspiration
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person Samples & Helper Records -/

/-- Baptized adult person acting in sanctifying grace. -/
def gracedAgentSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Baptized adult who committed mortal sin while retaining indelible baptismal character. -/
def lapsedAgentSample : Ω₀.Person :=
  ⟨.lapsedAdult, .baptizedMortalSinCharacterIntact⟩

/-- Concrete admissible double-effect boundary for tolerated side effects. -/
def canonicalAdmissibleDoubleEffect : DoubleEffectBoundary :=
  Ω₀.socialJusticePrinciples.legitimateDefenseBoundedByDoubleEffect

/-- Concrete inadmissible double-effect boundary choosing evil means. -/
def canonicalInadmissibleDoubleEffect : DoubleEffectBoundary :=
  { chosenObjectGoodOrNeutral := false
    evilEffectUnintendedSideEffect := false
    goodEffectNotViaEvilMeans := false
    proportionatelyGraveReason := true }

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Unwilled bad side effect that is neither foreseeable nor avoidable (`isImputable = false`).
-/
def canonicalToleratedEffectSample : ToleratedEffectRecord :=
  { label := "unforeseenCollateralHarm"
    isBadEffect := true
    willedAsEnd := false
    willedAsMeans := false
    wasForeseeable := false
    agentCouldAvoid := false
    doubleEffect := canonicalAdmissibleDoubleEffect }

/--
@provenance ccc_id=1737 span=112..452 register=R3_DEONTIC
Unwilled bad outcome that was both foreseeable and avoidable (`isImputable = true`).
-/
def canonicalAvoidableBadEffectSample : ToleratedEffectRecord :=
  { label := "avoidableNegligentHarm"
    isBadEffect := true
    willedAsEnd := false
    willedAsMeans := false
    wasForeseeable := true
    agentCouldAvoid := true
    doubleEffect := canonicalInadmissibleDoubleEffect }

/--
@provenance ccc_id=1738 span=361..489 register=R3_DEONTIC
@provenance ccc_id=1740 span=274..587 register=R3_DEONTIC
Concrete civic and socioeconomic context honoring dignity and public order.
-/
def canonicalCivilContextSample : SocialFreedomContext :=
  { respectsMutualDignity := true
    commonGoodProtected := true
    publicOrderProtected := true
    justSocioEconomicConditions := true
    moralAndReligiousScope := true }

/-- Helper mapping `CanonicalAct` to `ImputabilityDegree` synchronized with `Ω₀.toKernelAct`. -/
def canonicalImputabilityOf (_ : Ω₀.Person) : Ω₀.Act → ImputabilityDegree
  | .venialImperfectionAct => .diminished
  | .theftUnderDuress => .nullified
  | a =>
    match (Ω₀.toKernelAct a).evaluateSubjectiveCulpability with
    | .nonImputable => .nullified
    | .diminishedImputability => .diminished
    | .fullCulpability => .full

/-- Helper mapping `CanonicalAct` to `VoluntarinessMode`. -/
def canonicalVolitionModeOf (_ : Ω₀.Person) : Ω₀.Act → VoluntarinessMode
  | .culpableErroneousConscienceAct => .indirectlyVoluntaryNegligence
  | .nonDeliberateReflex => .involuntary
  | .theftUnderDuress => .involuntary
  | .defenseDoubleEffectAct => .toleratedUnwilled
  | _ => .directlyWilled

/-- Helper building a `FreedomActRecord` directly from `Ω₀.toKernelAct`. -/
def canonicalActRecord (a : Ω₀.Act) : FreedomActRecord :=
  { freedom := Ω₀.freedom
    moralAct := Ω₀.toKernelAct a
    voluntariness := canonicalVolitionModeOf gracedAgentSample a
    attenuators :=
      match a with
      | .venialImperfectionAct => [.ignorance]
      | .theftUnderInvincibleIgnorance => [.ignorance]
      | .theftUnderDuress => [.duress]
      | _ => []
    imputability := canonicalImputabilityOf gracedAgentSample a
    orientation :=
      match (Ω₀.toKernelAct a).evaluateObjective with
      | .morallyEvil => .abusedToEvil
      | _ => .orderedToGood
    culpableOmissionNegligence :=
      match a with
      | .culpableErroneousConscienceAct => true
      | _ => false
    toleratedEffects :=
      match a with
      | .defenseDoubleEffectAct => [canonicalToleratedEffectSample]
      | _ => [] }

/-- Helper grace docility profile tied directly to `Ω₀.cooperation` and `personLedger`. -/
def canonicalGraceProfile (p : Ω₀.Person) : GraceDocilityProfile :=
  let graced := (Ω₀.personLedger p).hasSanctifyingGrace
  { cooperation := Ω₀.cooperation
    docileToPromptings := graced
    innerFreedomScore := if graced then 2 else 0
    growsInTrialsAndPrayer := graced
    spiritEducatesCollaborator := true }

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B48`, & Bridge Instances -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1732 span=0..311 register=R3_DEONTIC
@provenance ccc_id=1733 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1734 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1736 span=0..486 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
@provenance ccc_id=1738 span=0..489 register=R3_DEONTIC
@provenance ccc_id=1739 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
@provenance ccc_id=1741 span=0..419 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Concrete `CanonicalMansFreedomModel` projecting all twelve shared singletons,
`Person`, `Act`, and `toKernelAct` directly from `Ω₀` by `rfl`.
-/
def canonicalMansFreedomModel : CanonicalMansFreedomModel where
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
  Person := Ω₀.Person
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  Effect := MansFreedomEffect
  GodEnd := BeatitudeEndKind
  CivilAuthority := MansFreedomAuthority
  GracePrompting := MansFreedomGracePrompting
  samplePersonA := gracedAgentSample
  samplePersonB := lapsedAgentSample
  sampleGoodAct := .virtuousPrudenceAct
  sampleEvilAct := .mortalSinFullConsentAct
  sampleEffectA := .unforeseenHarmEffect
  sampleEffectB := .avoidableNegligentHarmEffect
  sampleCivilAuthority := .localMagistrate
  sampleGracePrompting := .interiorInspiration
  godBeatitude := .beatificVisionGod
  sovereignGood := .beatificVisionGod
  ultimateGood := .beatificVisionGod
  createdFiniteEnd := .finiteCreatedGood
  isRational := fun _ => True
  hasPersonDignity := fun _ => True
  madeInGodImage := fun _ => True
  leftInOwnCounsel := fun _ => True
  canInitiateAndControl := fun _ a => a = .virtuousPrudenceAct ∨ a = .defenseDoubleEffectAct
  seeksCreatorOfOwnAccord := fun _ => True
  attainsBlessedPerfectionByCleaving := fun _ => True
  isLikeGodByReason := fun _ => True
  hasFreeWill := fun _ => True
  isMasterOverActs := fun _ => True
  freedomProfile := fun p =>
    if (Ω₀.personLedger p).bornWithFallenNatureAndOriginalSin then Ω₀.postFallFreedom
    else Ω₀.freedom
  freedomRootedInReasonAndWill := fun _ => True
  canActOrNotAct := fun _ a => a = .virtuousPrudenceAct ∨ a = .defenseDoubleEffectAct
  canChooseThisOrThat := fun _ a b => a ≠ b
  isDeliberate := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  isVoluntary := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true ∨ a = .theftUnderDuress
  isProperlyHumanAct := fun a => (Ω₀.toKernelAct a).isDeliberate = true
  properlyBelongsTo := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  actsOnOwnResponsibility := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  isResponsibleFor := fun _ a =>
    (Ω₀.toKernelAct a).isDeliberate = true ∨ a = .theftUnderDuress
  shapesOwnLife := fun _ => True
  growsInTruthAndGoodness := fun _ => True
  freedomDirectedToward := fun p e =>
    e = .beatificVisionGod ∧ (Ω₀.personLedger p).hasSanctifyingGrace = true
  freedomAttainsPerfection := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  boundDefinitivelyTo := fun _ _ => False
  canChooseGoodOrEvil := fun _ => True
  meritsPraiseOrBlame := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  meritsRewardOrReproach := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  isGoodAct := fun a => (Ω₀.toKernelAct a).evaluateObjective = .morallyGood
  isEvilAct := fun a => (Ω₀.toKernelAct a).evaluateObjective = .morallyEvil
  performedBy := fun p a =>
    (p = gracedAgentSample ∧ a = .virtuousPrudenceAct) ∨
    (p = lapsedAgentSample ∧ a = .mortalSinFullConsentAct) ∨
    (p = gracedAgentSample ∧ a = .defenseDoubleEffectAct)
  isTrueFreedom := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  inServiceOfGoodAndJust := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  abusesFreedom := fun _ a => (Ω₀.toKernelAct a).evaluateObjective = .morallyEvil
  leadsToSlaveryOfSin := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = false
  freedomDegree := fun p => if (Ω₀.personLedger p).hasSanctifyingGrace then 2 else 0
  goodActsCount := fun p => if (Ω₀.personLedger p).hasSanctifyingGrace then 2 else 0
  masteryOfWill := fun p => if (Ω₀.personLedger p).hasSanctifyingGrace then 2 else 0
  exercisesMeans := fun p _ => (Ω₀.personLedger p).hasSanctifyingGrace = true
  actRecord := canonicalActRecord
  imputabilityOf := canonicalImputabilityOf
  attenuatorAffects := fun _ a f =>
    (a = .venialImperfectionAct ∧ f = .ignorance) ∨
    (a = .theftUnderDuress ∧ f = .duress) ∨
    (a = .theftUnderInvincibleIgnorance ∧ f = .ignorance)
  volitionModeOf := canonicalVolitionModeOf
  isImputable := fun _ a => (Ω₀.toKernelAct a).isDeliberate = true
  isNegligentAboutDuty := fun _ a => a = .culpableErroneousConscienceAct
  effectWilledAsEndOrMeans := fun _ _ _ => False
  effectIsBad := fun _ => True
  effectIsTolerated := fun _ _ e => e = .unforeseenHarmEffect
  effectIsForeseeable := fun _ e => e = .avoidableNegligentHarmEffect
  agentCanAvoidEffect := fun _ e => e = .avoidableNegligentHarmEffect
  effectIsImputable := fun _ _ e => e = .avoidableNegligentHarmEffect
  toleratedEffectSample := canonicalToleratedEffectSample
  avoidableBadEffectSample := canonicalAvoidableBadEffectSample
  exercisedInRelations := fun p q => p ≠ q
  naturalRightToBeRecognizedFree := fun _ => True
  owesMutualRespect := fun _ _ => True
  inalienableRightInMatter := fun _ _ => True
  respectsCommonGoodAndPublicOrder := fun _ _ => True
  civilAuthorityProtectsRight := fun _ _ => True
  civilContextSample := canonicalCivilContextSample
  rightToSayOrDoAnything := fun _ => False
  selfSufficientEarthlyIndividualismValid := False
  conditionsViolated := fun _ => False
  moralLifeInjured := True
  temptsStrongAndWeakAgainstCharity := True
  deviatesFromMoralLaw := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = false
  suffersDeviationConsequence := fun p _ => (Ω₀.personLedger p).hasSanctifyingGrace = false
  freedomLimitedAndFallible := fun _ => True
  humanityFreelySinned := True
  firstAlienationEngendersOthers := True
  historyAttestsOppressionFromAbuse := True
  christWonSalvationByCross := True
  redeemedFromSinBondage := fun _ => True
  christSetFreeForFreedom := fun _ => True
  inCommunionWithFreeingTruth := fun _ => True
  hasHolySpirit := fun _ => True
  hasSpiritualFreedom := fun _ => True
  hasLibertyOfChildrenOfGod := fun _ => True
  liberationGroundActive := fun _ _ => True
  graceProfile := canonicalGraceProfile
  accordsWithTrueAndGoodSense := fun _ => True
  graceIsRivalOfFreedom := fun _ _ => False
  docilityToGrace := fun p => if (Ω₀.personLedger p).hasSanctifyingGrace then 2 else 0
  innerFreedomDegree := fun p => if (Ω₀.personLedger p).hasSanctifyingGrace then 2 else 0
  spiritEducatesFreeCollaborator := fun _ => True
  liturgicalPrayerGranted := fun _ => True
  unboundedLicenseAllowedFlag := false
  graceRivalsFreedomFlag := false
  evilMeansRedeemableFlag := false
  individualismValidFlag := false

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1731 span=0..335 register=R3_DEONTIC
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
@provenance ccc_id=1737 span=0..452 register=R3_DEONTIC
@provenance ccc_id=1740 span=0..764 register=R3_DEONTIC
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Constructive proof that `canonicalMansFreedomModel` satisfies every constraint
in `CanonicalMansFreedomBody`.
-/
theorem canonicalMansFreedomBody :
    CanonicalMansFreedomBody canonicalMansFreedomModel where
  distinctPersons := by intro h; cases h
  distinctActs := by intro h; cases h
  distinctEffects := by intro h; cases h
  distinctBeatitudeFromFinite := by intro h; cases h
  freedomHasReasonAndWill := rfl
  freedomAuthentic := rfl
  postFallRetainsReasonAndWill := rfl
  graceIsSanctifying := rfl
  beatitudeCanonical := rfl
  virtueCanonical := rfl
  lawHierarchyCanonical := rfl
  justificationCanonical := rfl
  noEvilAuthor := rfl
  noUnboundedLicenseFlag := rfl
  noGraceRivalryFlag := rfl
  noEvilMeansRedeemableFlag := rfl
  noIndividualismFlag := rfl
  rationalCreatedWithDignity := fun _ _ => ⟨trivial, .virtuousPrudenceAct, Or.inl rfl⟩
  godWilledOwnCounsel := fun _ _ => ⟨trivial, trivial, trivial⟩
  rationalLikeGodFreeMaster := fun _ _ => ⟨trivial, trivial, trivial⟩
  freedomPowerFromReasonAndWill := fun _ _ =>
    ⟨trivial,
     ⟨.virtuousPrudenceAct, .mortalSinFullConsentAct, Or.inl rfl,
       (by intro h; cases h), rfl, Or.inl rfl⟩,
     fun _ hd => hd⟩
  freedomShapesGrowsAndPerfectedInBeatitude := fun _ _ =>
    ⟨trivial, trivial, fun h => h.2⟩
  preDefinitiveBindingAllowsChoice := fun _ _ _ => trivial
  freedomMarksProperlyHumanActsAndEvaluation := fun _ _ _ hd => ⟨hd, hd, hd⟩
  moreGoodIncreasesFreedom := fun _ _ h => h
  trueFreedomRequiresGoodAndJust := fun _ h => h
  evilChoiceIsAbuseLeadingToSlavery := by
    intro p a hp hevil
    rcases hp with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · cases hevil
    · exact ⟨rfl, rfl⟩
    · cases hevil
  responsibleWhenVoluntary := fun _ _ _ hv => hv
  growthMeansIncreaseMastery := by
    intro p1 p2 _ h1 h2
    dsimp only [canonicalMansFreedomModel] at h1 h2 ⊢
    cases hg1 : (Ω₀.personLedger p1).hasSanctifyingGrace
    · rw [h2]; decide
    · exact absurd hg1 h1
  imputabilityFactorsDiminishOrNullify := by
    intro p a f haff
    rcases haff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl⟩
  witnessDiminishableAndNullifiable :=
    ⟨⟨gracedAgentSample, .venialImperfectionAct, Or.inl ⟨rfl, rfl⟩, rfl⟩,
     ⟨gracedAgentSample, .theftUnderDuress, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩⟩
  directlyWilledActIsImputable := by
    intro p a hvol
    cases a <;> cases hvol
    all_goals rfl
  negligenceMakesIndirectlyVoluntary := by
    intro _ _ hneg
    subst hneg
    exact ⟨rfl, Or.inl rfl, rfl⟩
  toleratedEffectWithoutWillingPossible :=
    ⟨gracedAgentSample, .defenseDoubleEffectAct, .unforeseenHarmEffect, rfl, id⟩
  unwilledBadEffectImputableIffForeseeableAndAvoidable := by
    intro _ _ e _ _
    cases e
    · constructor
      · intro h; cases h
      · rintro ⟨h, _⟩; cases h
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  toleratedAndAvoidableRecordSeparation := ⟨rfl, rfl⟩
  freedomExercisedRelationallyWithNaturalRight := fun _ _ hne _ _ => ⟨hne, trivial⟩
  mutualDutyOfRespectHolds := fun _ _ _ _ => trivial
  inalienableMoralAndReligiousFreedomRight := fun _ _ => ⟨trivial, trivial, trivial⟩
  civilAuthorityProtectsFreedomWithinOrder := fun _ _ _ _ => trivial
  freedomIsLimitedAndFallible := fun _ => trivial
  primalSinEngendersSlaveryAndAlienation := ⟨trivial, trivial, trivial⟩
  freedomNotRightToSayOrDoAll := fun _ h => h
  selfSufficientIndividualismFalse := id
  violatedConditionsInjureMoralLife := fun _ => ⟨trivial, trivial⟩
  deviationFromMoralLawFourfoldHarm := fun _ _ h => h
  christCrossWinsSalvationAndFreedom := fun _ => ⟨trivial, trivial, trivial⟩
  truthSpiritAndFilialLiberty := fun _ => ⟨trivial, trivial, trivial, trivial, fun _ => trivial⟩
  graceNotRivalWhenAccordant := fun _ _ _ h => h
  docilityToGraceGrowsInnerFreedom := fun _ _ h => h
  spiritEducatesFreeCollaborators := fun _ _ => ⟨trivial, trivial⟩

/-! ## Section 4: Explicit `IP-2020..IP-2022` & Individual *In Brief* `B48` Instantiations -/

/-- Instantiated `IP-2020` bridge identifying beatitude, sovereign good, and ultimate good. -/
theorem canonicalIP2020 :
    IP2020_BeatitudeIsSovereignGoodBridge
      canonicalMansFreedomModel.GodEnd
      canonicalMansFreedomModel.godBeatitude
      canonicalMansFreedomModel.sovereignGood
      canonicalMansFreedomModel.ultimateGood :=
  ⟨rfl, rfl⟩

/-- Instantiated `IP-2021` bridge connecting responsibility to agent-ownership. -/
theorem canonicalIP2021 :
    IP2021_ResponsibilityImpliesOwnershipBridge
      canonicalMansFreedomModel.Person
      canonicalMansFreedomModel.Act
      canonicalMansFreedomModel.actsOnOwnResponsibility
      canonicalMansFreedomModel.properlyBelongsTo :=
  ⟨fun _ _ h => h⟩

/-- Instantiated `IP-2022` bridge linking deliberate acts to voluntariness and ownership. -/
theorem canonicalIP2022 :
    IP2022_DeliberateActsVoluntaryBelongingBridge
      canonicalMansFreedomModel.Person
      canonicalMansFreedomModel.Act
      canonicalMansFreedomModel.hasFreeWill
      canonicalMansFreedomModel.isDeliberate
      canonicalMansFreedomModel.isVoluntary
      canonicalMansFreedomModel.properlyBelongsTo :=
  ⟨fun _ _ _ hd => Or.inl hd, fun _ _ _ hd => hd⟩

/-- Instantiated `InBrief1743` (`CCC 1743`). -/
theorem canonicalInBrief1743 : InBrief1743 canonicalMansFreedomModel :=
  body_entails_inBrief1743 canonicalMansFreedomBody

/-- Instantiated `InBrief1744` (`CCC 1744`). -/
theorem canonicalInBrief1744 : InBrief1744 canonicalMansFreedomModel :=
  body_entails_inBrief1744 canonicalMansFreedomBody canonicalIP2020 canonicalIP2021

/-- Instantiated `InBrief1745` (`CCC 1745`). -/
theorem canonicalInBrief1745 : InBrief1745 canonicalMansFreedomModel :=
  body_entails_inBrief1745 canonicalMansFreedomBody canonicalIP2022

/-- Instantiated `InBrief1746` (`CCC 1746`). -/
theorem canonicalInBrief1746 : InBrief1746 canonicalMansFreedomModel :=
  body_entails_inBrief1746 canonicalMansFreedomBody

/-- Instantiated `InBrief1747` (`CCC 1747`). -/
theorem canonicalInBrief1747 : InBrief1747 canonicalMansFreedomModel :=
  body_entails_inBrief1747 canonicalMansFreedomBody

/-- Instantiated `InBrief1748` (`CCC 1748`). -/
theorem canonicalInBrief1748 : InBrief1748 canonicalMansFreedomModel :=
  body_entails_inBrief1748 canonicalMansFreedomBody

/--
@provenance ccc_id=1743 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1744 span=0..175 register=R3_DEONTIC
@provenance ccc_id=1745 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1746 span=0..150 register=R3_DEONTIC
@provenance ccc_id=1747 span=0..219 register=R3_DEONTIC
@provenance ccc_id=1748 span=0..47 register=R1_ONTOLOGY
Closed *In Brief* `B48` bundle entailment instantiated on `Ω₀` with `IP-2020..IP-2022`.
-/
theorem canonicalMansFreedomInBrief :
    MansFreedomInBriefPredicates canonicalMansFreedomModel :=
  body_entails_mansFreedom_inBrief
    canonicalMansFreedomBody canonicalIP2020 canonicalIP2021 canonicalIP2022

/-- Cross-cluster `IP-2028` bridge linking `Ω₀.toKernelAct` non-imputability to nullification. -/
theorem canonicalIP2028 :
    IP2028_FreedomImputabilityKernelBridge
      canonicalMansFreedomModel.Person
      canonicalMansFreedomModel.Act
      canonicalMansFreedomModel.toKernelAct
      (fun p a => canonicalMansFreedomModel.imputabilityOf p a = .nullified) := by
  refine ⟨?_⟩
  intro p a hni
  dsimp only [canonicalMansFreedomModel, canonicalImputabilityOf] at hni ⊢
  cases a with
  | venialImperfectionAct => cases hni
  | theftUnderDuress => rfl
  | _ => simp [hni]

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1735 span=0..197 register=R3_DEONTIC
Non-redundancy witness confirming `IP-2020` cannot be omitted when distinct
end labels exist on `canonicalMansFreedomModel.GodEnd`.
-/
theorem unbridged_mansFreedom_blocks_distinct_ends :
    CanonicalMansFreedomBody canonicalMansFreedomModel ∧
    (IP2020_BeatitudeIsSovereignGoodBridge
      canonicalMansFreedomModel.GodEnd
      .beatificVisionGod .finiteCreatedGood .falseIdolWealthPower → False) := by
  refine ⟨canonicalMansFreedomBody, ?_⟩
  intro h
  cases h.beatitudeEqSovereignGood

/-! ## Section 5: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1730 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=1739 span=0..364 register=R1_ONTOLOGY
@provenance ccc_id=1742 span=0..771 register=R1_ONTOLOGY
Verifies that all twelve shared singletons, `Person`, `Act`, and `toKernelAct`
project directly from `Ω₀` by `= rfl`.
-/
theorem mansFreedom_projects_omega0_rfl :
    canonicalMansFreedomModel.creator = Ω₀.creator ∧
    canonicalMansFreedomModel.creature = Ω₀.creature ∧
    canonicalMansFreedomModel.privatio = Ω₀.privatio ∧
    canonicalMansFreedomModel.originalSin = Ω₀.originalSin ∧
    canonicalMansFreedomModel.grace = Ω₀.grace ∧
    canonicalMansFreedomModel.freedom = Ω₀.freedom ∧
    canonicalMansFreedomModel.postFallFreedom = Ω₀.postFallFreedom ∧
    canonicalMansFreedomModel.cooperation = Ω₀.cooperation ∧
    canonicalMansFreedomModel.beatitudeTeleology = Ω₀.beatitudeTeleology ∧
    canonicalMansFreedomModel.virtueHabit = Ω₀.virtueHabit ∧
    canonicalMansFreedomModel.lawHierarchy = Ω₀.lawHierarchy ∧
    canonicalMansFreedomModel.justificationOrder = Ω₀.justificationOrder ∧
    canonicalMansFreedomModel.Person = Ω₀.Person ∧
    canonicalMansFreedomModel.Act = Ω₀.Act ∧
    canonicalMansFreedomModel.toKernelAct = Ω₀.toKernelAct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 6: Strict Non-Triviality Witnesses (`WIT-2020..WIT-2022`) -/

/--
@non_trivial_witness id=WIT-2020 register=R1_ONTOLOGY
Proves multi-element separation across `Ω₀.Person` (`gracedAgentSample ≠ lapsedAgentSample`),
`Ω₀.Act` (`virtuousPrudenceAct ≠ mortalSinFullConsentAct`), `MansFreedomEffect`,
`MansFreedomAuthority`, `MansFreedomGracePrompting`, and `BeatitudeEndKind`, plus
grace-vs-slavery decoupling synchronized with `Ω₀.personLedger`.
-/
theorem witness_mansFreedom_carriers_and_grace_decoupling :
    canonicalMansFreedomModel.samplePersonA ≠ canonicalMansFreedomModel.samplePersonB ∧
    canonicalMansFreedomModel.sampleGoodAct ≠ canonicalMansFreedomModel.sampleEvilAct ∧
    canonicalMansFreedomModel.sampleEffectA ≠ canonicalMansFreedomModel.sampleEffectB ∧
    MansFreedomAuthority.localMagistrate ≠ MansFreedomAuthority.supremeAuthority ∧
    MansFreedomGracePrompting.actualGraceLight ≠ MansFreedomGracePrompting.interiorInspiration ∧
    canonicalMansFreedomModel.godBeatitude ≠ canonicalMansFreedomModel.createdFiniteEnd ∧
    (Ω₀.personLedger gracedAgentSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger lapsedAgentSample).hasSanctifyingGrace = false ∧
    canonicalMansFreedomModel.freedomDegree lapsedAgentSample <
      canonicalMansFreedomModel.freedomDegree gracedAgentSample ∧
    canonicalMansFreedomModel.masteryOfWill lapsedAgentSample <
      canonicalMansFreedomModel.masteryOfWill gracedAgentSample ∧
    canonicalMansFreedomModel.innerFreedomDegree lapsedAgentSample <
      canonicalMansFreedomModel.innerFreedomDegree gracedAgentSample := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, by decide, by decide, by decide⟩ <;>
    intro h <;> cases h

/--
@non_trivial_witness id=WIT-2021 register=R3_DEONTIC
Proves three-way imputability separation (`full` vs. `diminished` vs. `nullified`)
aligned with `Ω₀.toKernelAct`, `IP-2028` agreement on `.theftUnderInvincibleIgnorance`,
and reconciled `CCC 1737` separation between non-imputable unforeseen side effects and
imputable foreseeable avoidable harms.
-/
theorem witness_mansFreedom_imputability_and_double_effect :
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .mortalSinFullConsentAct = .full ∧
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .venialImperfectionAct = .diminished ∧
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .theftUnderDuress = .nullified ∧
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .theftUnderInvincibleIgnorance = .nullified ∧
    (Ω₀.toKernelAct .theftUnderInvincibleIgnorance).evaluateSubjectiveCulpability = .nonImputable ∧
    canonicalMansFreedomModel.toleratedEffectSample.isImputable = false ∧
    canonicalMansFreedomModel.avoidableBadEffectSample.isImputable = true ∧
    canonicalMansFreedomModel.effectIsImputable
      gracedAgentSample .defenseDoubleEffectAct .unforeseenHarmEffect = False ∧
    canonicalMansFreedomModel.effectIsImputable
      gracedAgentSample .defenseDoubleEffectAct .avoidableNegligentHarmEffect = True ∧
    canonicalMansFreedomModel.toleratedEffectSample.doubleEffect.isAdmissible = true ∧
    canonicalMansFreedomModel.avoidableBadEffectSample.doubleEffect.isAdmissible = false ∧
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .mortalSinFullConsentAct ≠
      canonicalMansFreedomModel.imputabilityOf gracedAgentSample .venialImperfectionAct ∧
    canonicalMansFreedomModel.imputabilityOf gracedAgentSample .venialImperfectionAct ≠
      canonicalMansFreedomModel.imputabilityOf gracedAgentSample .theftUnderDuress ∧
    canonicalMansFreedomModel.toleratedEffectSample.isImputable ≠
      canonicalMansFreedomModel.avoidableBadEffectSample.isImputable :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   propext (Iff.intro (fun h => nomatch h) False.elim),
   propext (Iff.intro (fun _ => trivial) (fun _ => rfl)),
   rfl, rfl,
   (by intro h; cases h),
   (by intro h; cases h),
   (by intro h; cases h)⟩

/--
@non_trivial_witness id=WIT-2022 register=R3_DEONTIC
Proves non-collapse of `CanonicalMansFreedomModel`'s moral-law, virtue, and
original-sin `Ω₀` projections alongside rejection of unbounded license, grace-freedom
rivalry, redeemable evil means, and self-sufficient individualism.
-/
theorem witness_mansFreedom_antih_flags_and_moral_singletons :
    canonicalMansFreedomModel.unboundedLicenseAllowedFlag = false ∧
    canonicalMansFreedomModel.graceRivalsFreedomFlag = false ∧
    canonicalMansFreedomModel.evilMeansRedeemableFlag = false ∧
    canonicalMansFreedomModel.individualismValidFlag = false ∧
    canonicalMansFreedomModel.lawHierarchy.eternalLaw ≠
      canonicalMansFreedomModel.lawHierarchy.newLaw ∧
    canonicalMansFreedomModel.virtueHabit.cardinalExemplar ≠
      canonicalMansFreedomModel.virtueHabit.theologicalExemplar ∧
    canonicalMansFreedomModel.justificationOrder.unjustifiedState ≠
      canonicalMansFreedomModel.justificationOrder.justifiedState ∧
    (Ω₀.toKernelAct .virtuousPrudenceAct).evaluateObjective = .morallyGood ∧
    (Ω₀.toKernelAct .mortalSinFullConsentAct).evaluateObjective = .morallyEvil ∧
    (Ω₀.toKernelAct .virtuousPrudenceAct).evaluateObjective ≠
      (Ω₀.toKernelAct .mortalSinFullConsentAct).evaluateObjective := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar3.MansFreedom
