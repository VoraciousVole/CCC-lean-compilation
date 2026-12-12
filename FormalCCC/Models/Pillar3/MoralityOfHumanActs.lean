import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.ImplicitPremises.MoralityOfHumanActs
import FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

/-!
Constructive finite non-trivial model witness (`|Act| = 9`, `|Object| = 5`,
`|End| = 4`, `|Circumstance| = 4`) and unbridged *In Brief* countermodel for
Pilot 3 (`P3_05_MoralityOfHumanActs`, `CCC 1749..1761` and bridges `1256`, `1793`,
`2263`).

Verifies:
1. Joint satisfiability of `CanonicalMoralActsModel` (`CCC 1749..1756`) with
   concrete finite carriers distinguishing:
   - a good almsgiving act (`goodAlmsgiving`),
   - an act with intrinsically disordered object and good end (`disorderedObjectGoodEnd`),
   - an act with a good object corrupted by a bad secondary end (`goodObjectBadSecondaryEnd`),
   - acts under duress (`theftUnderDuress`) and non-culpable invincible ignorance
     (`theftUnderInvincibleIgnorance`) sharing the same moral object as
     `disorderedObjectGoodEnd` while exhibiting distinct `ResponsibilityModifier`s,
   - an admissible double-effect act (`legitimateDefense`) vs. a gravely illicit
     act by object (`calumnyAct`),
   - a valid Baptism celebrated with a corrupt secondary end (`baptismWithVainglory`)
     witnessing the cross-pillar `1752 <-> 1256` ministerial intention bridge,
   - a non-deliberate act (`nonDeliberateReflex`) contrasting `.nonDeliberate`
     against `.morallyGood` and `.morallyEvil`.
2. Explicit witnesses for `IP-040 .. IP-048` and full instantiation of
   `MoralActsInBriefPredicates canonicalModel` (`CCC 1757..1761`).
3. AST-compliant non-triviality witness theorems proving explicit `≠` distinctness
   across acts, objects, culpability modifiers (`ResponsibilityModifier`), and
   `MoralDegreeModifier`s.
4. An unbridged countermodel (`unbridgedCountermodel`) satisfying every literal
   `CCC 1749..1756` body law of `CanonicalMoralActsModel` with
   `objectJudgedGood := fun _ => False` and `objectJudgedEvil := fun _ => False`,
   proving `¬ InBrief1758 unbridgedCountermodel` without `IP-040`.
-/

namespace FormalCCC.Models.Pillar3.MoralityOfHumanActs

open FormalCCC.Kernel
open FormalCCC.ImplicitPremises.MoralityOfHumanActs
open FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs

/-! ## Section 1: Concrete Finite Carriers and Kernel Embeddings -/

/--
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=220..417 register=R3_DEONTIC
Finite carrier of chosen moral objects (`almsgiving`, `baptismalMinistry`,
`legitimateDefense`, `theft`, `calumny`).
-/
inductive ModelObject where
  | almsgiving
  | baptismalMinistry
  | legitimateDefense
  | theft
  | calumny
  deriving DecidableEq, Repr, BEq

/-- Map concrete `ModelObject` values to `Kernel.MoralObject`. -/
def toKernelObject : ModelObject → MoralObject
  | .almsgiving =>
      { objectLabel := "almsgiving"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
  | .baptismalMinistry =>
      { objectLabel := "baptismalMinistry"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
  | .legitimateDefense =>
      { objectLabel := "legitimateDefense"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
  | .theft =>
      { objectLabel := "theft"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
  | .calumny =>
      { objectLabel := "calumny"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }

/--
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1256 span=248..327 register=R2_SACRAMENTAL
Finite carrier of intended ends (`helpNeighbor`, `ecclesialSacrament`, `vainglory`, `malice`).
-/
inductive ModelEnd where
  | helpNeighbor
  | ecclesialSacrament
  | vainglory
  | malice
  deriving DecidableEq, Repr, BEq

/-- Map concrete `ModelEnd` values to `Kernel.IntentionEnd`. -/
def toKernelEnd : ModelEnd → IntentionEnd
  | .helpNeighbor =>
      { targetLabel := "helpNeighbor"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
  | .ecclesialSacrament =>
      { targetLabel := "ecclesialSacrament"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
  | .vainglory =>
      { targetLabel := "vainglory"
        conformsToTrueGood := false
        orderedToUltimateEnd := false
        isIntrinsicallyEvil := false }
  | .malice =>
      { targetLabel := "malice"
        conformsToTrueGood := false
        orderedToUltimateEnd := false
        isIntrinsicallyEvil := true }

/--
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
Finite carrier of secondary moral circumstances (`fittingContext`, `goodConsequence`,
`graveDuress`, `aggravatingDegree`).
-/
inductive ModelCircumstance where
  | fittingContext
  | goodConsequence
  | graveDuress
  | aggravatingDegree
  deriving DecidableEq, Repr, BEq

/-- Map concrete `ModelCircumstance` values to `Kernel.MoralCircumstance`. -/
def toKernelCircumstance : ModelCircumstance → MoralCircumstance
  | .fittingContext =>
      { kind := .context
        circumstanceLabel := "ordinaryNeed"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none }
  | .goodConsequence =>
      { kind := .consequence
        circumstanceLabel := "beneficialOutcome"
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none }
  | .graveDuress =>
      { kind := .pressureOrDuress
        circumstanceLabel := "graveFearOrDuress"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .diminished }
  | .aggravatingDegree =>
      { kind := .degreeModifier
        circumstanceLabel := "aggravatedHarm"
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none }

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Finite carrier of concrete human and non-deliberate acts exercising every
branch of `CCC 1749..1761` and bridges `1256`, `1793`, `2263`.
-/
inductive ModelAct where
  | goodAlmsgiving
  | disorderedObjectGoodEnd
  | goodObjectBadSecondaryEnd
  | theftUnderDuress
  | theftUnderInvincibleIgnorance
  | baptismWithVainglory
  | legitimateDefense
  | calumnyAct
  | nonDeliberateReflex
  deriving DecidableEq, Repr, BEq

/-- Chosen object for each `ModelAct`. -/
def modelActObject : ModelAct → ModelObject
  | .goodAlmsgiving => .almsgiving
  | .disorderedObjectGoodEnd => .theft
  | .goodObjectBadSecondaryEnd => .almsgiving
  | .theftUnderDuress => .theft
  | .theftUnderInvincibleIgnorance => .theft
  | .baptismWithVainglory => .baptismalMinistry
  | .legitimateDefense => .legitimateDefense
  | .calumnyAct => .calumny
  | .nonDeliberateReflex => .almsgiving

/-- Primary intended end for each `ModelAct`. -/
def modelActPrimaryEnd : ModelAct → ModelEnd
  | .baptismWithVainglory => .ecclesialSacrament
  | .calumnyAct => .malice
  | _ => .helpNeighbor

/-- Secondary simultaneous ends for each `ModelAct`. -/
def modelActSecondaryEnds : ModelAct → List ModelEnd
  | .goodObjectBadSecondaryEnd => [.vainglory]
  | .baptismWithVainglory => [.vainglory]
  | _ => []

/-- Full end list (`primary :: secondary`) for each `ModelAct`. -/
def modelActEnds (a : ModelAct) : List ModelEnd :=
  modelActPrimaryEnd a :: modelActSecondaryEnds a

/-- Circumstances attached to each `ModelAct`. -/
def modelActCircumstances : ModelAct → List ModelCircumstance
  | .goodAlmsgiving => [.fittingContext, .goodConsequence]
  | .disorderedObjectGoodEnd => [.fittingContext, .goodConsequence]
  | .goodObjectBadSecondaryEnd => [.fittingContext]
  | .theftUnderDuress => [.graveDuress]
  | .theftUnderInvincibleIgnorance => [.fittingContext]
  | .baptismWithVainglory => [.fittingContext]
  | .legitimateDefense => [.fittingContext, .goodConsequence]
  | .calumnyAct => [.fittingContext]
  | .nonDeliberateReflex => []

/-- Deliberateness flag for each `ModelAct`. -/
def modelIsDeliberateBool : ModelAct → Bool
  | .nonDeliberateReflex => false
  | _ => true

/-- Conscience state for each `ModelAct`. -/
def modelConscience : ModelAct → ConscienceJudgment
  | .theftUnderInvincibleIgnorance =>
      { attunedToObjectiveOrder := false
        invincibleIgnorance := true
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
  | _ =>
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }

/-- Whether the act followed conscience judgment in good faith. -/
def modelFollowedConscienceBool : ModelAct → Bool
  | .goodAlmsgiving => true
  | .legitimateDefense => true
  | .theftUnderInvincibleIgnorance => true
  | _ => false

/-- Whether the voluntary intention is directed to doing what the Church does (`CCC 1256`). -/
def modelDirectedToEcclesialBool : ModelAct → Bool
  | .baptismWithVainglory => true
  | _ => false

/-- Kernel `VoluntaryIntention` projection for each `ModelAct`. -/
def modelToKernelIntention (a : ModelAct) : VoluntaryIntention :=
  { isDeliberate := modelIsDeliberateBool a
    primaryEnd := toKernelEnd (modelActPrimaryEnd a)
    secondaryEnds := (modelActSecondaryEnds a).map toKernelEnd
    directedToEcclesialAct := modelDirectedToEcclesialBool a }

/-- Kernel `MoralAct` projection for each `ModelAct`. -/
def modelToKernelAct (a : ModelAct) : MoralAct :=
  { isDeliberate := modelIsDeliberateBool a
    followedConscienceJudgment := modelFollowedConscienceBool a
    conscience := modelConscience a
    object := toKernelObject (modelActObject a)
    intention := { voluntary := modelToKernelIntention a }
    circumstances := (modelActCircumstances a).map toKernelCircumstance }

/-- Moral degree modulation induced by circumstance lists (`CCC 1754`). -/
def modelDegreeEffect (cs : List ModelCircumstance) :
    FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralDegreeModifier :=
  if cs.isEmpty then .neutral
  else if cs.all (fun c => (toKernelCircumstance c).isFitting) then .increases
  else .diminishes

/-- Subjective responsibility modifier mapped from `Kernel.MoralAct.evaluateSubjectiveCulpability`. -/
def modelAgentResponsibility (a : ModelAct) : ResponsibilityModifier :=
  match (modelToKernelAct a).evaluateSubjectiveCulpability with
  | .nonImputable => .negated
  | .diminishedImputability => .diminished
  | .fullCulpability => .none

/-! ## Section 2: Instantiation of `CanonicalMoralActsModel` -/

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1750 span=0..261 register=R3_DEONTIC
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1752 span=0..963 register=R3_DEONTIC
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1754 span=0..463 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Concrete inhabited instantiation of `CanonicalMoralActsModel` over finite carriers
`ModelAct`, `ModelObject`, `ModelEnd`, and `ModelCircumstance`.
-/
def canonicalModel : CanonicalMoralActsModel where
  Act := ModelAct
  Object := ModelObject
  End := ModelEnd
  Circumstance := ModelCircumstance
  isDeliberate := fun a => modelIsDeliberateBool a = true
  freelyChosenFromConscience := fun a => modelIsDeliberateBool a = true
  freedomMakesMoralSubject := fun f => f.hasReasonAndWill = true
  isHumanAct := fun f a =>
    f.isAuthenticExercise = true ∧
    (modelToKernelAct a).isDeliberate = true ∧
    (modelToKernelAct a).followedConscienceJudgment = true ∧
    (modelToKernelAct a).conscience.followsJudgmentInGoodFaith = true
  isAuthorOfActs := fun f a =>
    modelIsDeliberateBool a = true ∧ f.isAuthenticExercise = true
  actObject := modelActObject
  actPrimaryEnd := modelActPrimaryEnd
  actEnds := modelActEnds
  actCircumstances := modelActCircumstances
  isMorallyGood := fun a => (modelToKernelAct a).evaluateObjective = .morallyGood
  isMorallyEvil := fun a => (modelToKernelAct a).evaluateObjective = .morallyEvil
  objectConformsToTrueGood := fun o => (toKernelObject o).conformsToTrueGood = true
  reasonJudgesObjectConforms := fun o b => (toKernelObject o).conformsToTrueGood = b
  objectJudgedGood := fun o => (toKernelObject o).conformsToTrueGood = true
  objectJudgedEvil := fun o => (toKernelObject o).conformsToTrueGood = false
  objectSpecifyingAct := fun o a => modelActObject a = o ∧ modelIsDeliberateBool a = true
  objectIsGoodInItself := fun o => (toKernelObject o).isGood = true
  objectIsIntrinsicallyDisordered := fun o => (toKernelObject o).isIntrinsicallyDisordered = true
  objectiveNormsExpressRationalOrder := True
  conscienceAttestsRationalOrder := fun c => c.attunedToObjectiveOrder = true
  endIsGood := fun e => (toKernelEnd e).isGood = true
  allEndsGood := fun a => (modelToKernelAct a).intention.isGood = true
  intentionResidesInSubject := fun a => modelIsDeliberateBool a = true
  intentionOrientsMultipleActsToUltimateEnd := fun _ e =>
    (toKernelEnd e).orderedToUltimateEnd = true
  endOrderedToUltimateEnd := fun e => (toKernelEnd e).orderedToUltimateEnd = true
  circumstanceIsFitting := fun c => (toKernelCircumstance c).isFitting = true
  circumstanceIncludesConsequence := fun c => (toKernelCircumstance c).kind = .consequence
  allCircumstancesFitting := fun a => (modelToKernelAct a).allCircumstancesFitting = true
  degreeEffectOfCircumstances := modelDegreeEffect
  agentResponsibility := modelAgentResponsibility
  isMoralSource := fun _ => True
  alwaysWrongToChoose := fun o => (toKernelObject o).isIntrinsicallyDisordered = true
  entailsWillDisorder := fun o => (toKernelObject o).isIntrinsicallyDisordered = true
  alwaysGravelyIllicitByObject := fun o => (toKernelObject o).intrinsicallyEvil = true
  actPermittedAsMeansToGoodResult := fun a e =>
    modelIsDeliberateBool a = true ∧
    (modelToKernelAct a).evaluateObjective = .morallyGood ∧
    (toKernelEnd e).isGood = true
  actionJustifiedByGoodIntention := fun a =>
    (modelToKernelAct a).evaluateObjective = .morallyGood
  judgeSolelyByIntentionOrCircumstancesValid := False
  toKernelAct := modelToKernelAct
  actIntention := modelToKernelIntention
  actDoubleEffect := fun a =>
    let ka := modelToKernelAct a
    { chosenObjectGoodOrNeutral := ka.object.isGood
      evilEffectUnintendedSideEffect := ka.allCircumstancesFitting
      goodEffectNotViaEvilMeans := !ka.object.isIntrinsicallyDisordered
      proportionatelyGraveReason := ka.intention.isGood }
  hasValidBaptismMatterAndForm := fun a => a = .baptismWithVainglory
  isBaptismSacramentValid := fun a => a = .baptismWithVainglory
  deliberateImpliesChosenFromConscience := fun _ h => h
  deliberateBivalent := fun a hdel => by
    have hbiv := deliberate_act_bivalent (modelToKernelAct a) hdel
    refine ⟨hbiv, ?_⟩
    intro ⟨hg, he⟩
    rw [hg] at he
    cases he
  freedomFoundsSubject := fun _ h => h
  deliberateAuthorship := fun _ _ ha hf => ⟨ha, hf⟩
  humanActRequiresFreedomAndConscience := fun _ _ h => h
  threeSourcesAreConstitutive := fun _ => trivial
  objectReasonJudgmentConformity := fun a _ => by
    cases (toKernelObject (modelActObject a)).conformsToTrueGood <;> simp
  objectSpecifiesActOfWill := fun _ hdel => ⟨rfl, hdel⟩
  nonConformingObjectBlocksGoodAct := fun a hdel hnon hg => by
    cases a <;>
      simp [modelIsDeliberateBool, modelActObject, toKernelObject, modelToKernelAct,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood, MoralObject.isGood] at hdel hnon hg
  rationalOrderAttestedByConscience := ⟨trivial, fun _ h => h⟩
  primaryEndInActEnds := fun _ => List.mem_cons_self
  allEndsGoodCharacterization := fun a hdel => by
    cases a <;>
      simp [modelIsDeliberateBool, modelToKernelAct, modelToKernelIntention,
        MoralIntention.isGood, VoluntaryIntention.allEndsGood, VoluntaryIntention.allEnds,
        modelActEnds, modelActPrimaryEnd, modelActSecondaryEnds, toKernelEnd,
        IntentionEnd.isGood] at hdel ⊢
  multipleSimultaneousIntentionsPossible := by
    refine ⟨.goodObjectBadSecondaryEnd, rfl, ?_⟩
    decide
  intentionSubjectAndUltimateEnd := ⟨fun _ h => h, fun _ _ h => h⟩
  goodIntentionCannotRedeemDisorderedObject := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good (modelToKernelAct a) hdel hdis
  endDoesNotJustifyMeans := fun a hdel hdis _ _ hg => by
    have hev := intrinsic_evil_object_never_good (modelToKernelAct a) hdel hdis
    rw [hev] at hg
    cases hg
  addedBadIntentionCorruptsGoodObject := fun a e hdel _ hmem hbad => by
    cases a <;> cases e <;>
      simp [modelIsDeliberateBool, modelActEnds, modelActPrimaryEnd, modelActSecondaryEnds,
        toKernelEnd, IntentionEnd.isGood] at hdel hmem hbad <;>
      rfl
  circumstancesIncludeConsequences := ⟨.goodConsequence, rfl⟩
  circumstancesModulateDegree := by
    refine ⟨[], [.fittingContext], ?_⟩
    decide
  circumstancesModifyResponsibilityWithoutChangingObject := by
    refine ⟨.disorderedObjectGoodEnd, .theftUnderDuress, rfl, rfl, rfl, ?_⟩
    decide
  circumstancesCannotRedeemIntrinsicEvil := fun a hdel hdis _ =>
    intrinsic_evil_object_never_good (modelToKernelAct a) hdel hdis
  goodActRequiresAllThreeSources := fun a hdel hg => by
    cases a <;>
      simp [modelIsDeliberateBool, modelActObject, modelToKernelAct, modelToKernelIntention,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood, MoralObject.isGood,
        toKernelObject, MoralIntention.isGood, VoluntaryIntention.allEndsGood,
        VoluntaryIntention.allEnds, modelActPrimaryEnd, modelActSecondaryEnds,
        toKernelEnd, IntentionEnd.isGood, MoralAct.allCircumstancesFitting,
        modelActCircumstances, toKernelCircumstance] at hdel hg ⊢
  evilEndCorruptsGoodObject := fun a hdel _ hnotEnds => by
    cases a <;>
      simp [modelIsDeliberateBool, modelToKernelAct, modelToKernelIntention,
        MoralIntention.isGood, VoluntaryIntention.allEndsGood, VoluntaryIntention.allEnds,
        modelActPrimaryEnd, modelActSecondaryEnds, toKernelEnd, IntentionEnd.isGood,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood] at hdel hnotEnds ⊢
  disorderedObjectVitiatesAct := fun a hdel hdis =>
    intrinsic_evil_object_never_good (modelToKernelAct a) hdel hdis
  alwaysWrongConcreteActsEntailWillDisorder := by
    refine ⟨⟨.calumny, rfl, rfl, rfl⟩, ?_⟩
    intro o ho
    cases o <;>
      simp [toKernelObject, MoralObject.isIntrinsicallyDisordered, MoralObject.isGood] at ho ⊢
  errorToJudgeSolelyByIntentionOrCircumstances := fun h => h
  alwaysGravelyIllicitByObjectActsExist := by
    refine ⟨.calumny, rfl, rfl, rfl, rfl, ?_⟩
    intro a hdel hobj
    cases a <;> simp [modelActObject] at hobj
    rfl
  gravelyIllicitObjectsAreAlwaysEvil := fun a hdel hor => by
    cases a <;>
      simp [modelIsDeliberateBool, modelActObject, toKernelObject,
        MoralObject.isIntrinsicallyDisordered, MoralObject.isGood, modelToKernelAct,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood] at hdel hor ⊢
  neverDoEvilSoGoodMayResult := fun a goodEnd _ hevil _ ⟨_, hgood, _⟩ => by
    rw [hgood] at hevil
    cases hevil

/-! ## Section 3: Implicit-Premise Witnesses (`IP-040 .. IP-048`) & *In Brief* Instantiation -/

/--
@provenance ccc_id=1751 span=0..364 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Witness for `IP-040` (`ObjectConformityGoodEvilBridge`) on `canonicalModel`.
-/
theorem ip040_witness :
    ObjectConformityGoodEvilBridge
      canonicalModel.Object
      canonicalModel.objectConformsToTrueGood
      canonicalModel.objectJudgedGood
      canonicalModel.objectJudgedEvil where
  conformityJudgedGood := fun _ h => h
  nonConformityJudgedEvil := fun o hnc => by
    cases hc : (toKernelObject o).conformsToTrueGood
    · exact hc
    · exact False.elim (hnc hc)
  goodEvilExclusive := fun _ ⟨ht, hf⟩ => by
    change _ = true at ht
    change _ = false at hf
    rw [ht] at hf
    cases hf

/--
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Witness for `IP-041` (`EvilActionTaxonomyBridge`, *malum ex quocumque defectu*) on `canonicalModel`.
-/
theorem ip041_witness :
    EvilActionTaxonomyBridge
      canonicalModel.Act
      canonicalModel.Object
      canonicalModel.isDeliberate
      canonicalModel.actObject
      canonicalModel.objectIsGoodInItself
      canonicalModel.allEndsGood
      canonicalModel.allCircumstancesFitting
      canonicalModel.isMorallyEvil where
  defectInAnySourceYieldsEvil := fun a hdel hdef => by
    cases a <;>
      simp [canonicalModel, modelIsDeliberateBool, modelActObject, toKernelObject,
        MoralObject.isGood, modelToKernelAct, modelToKernelIntention,
        MoralIntention.isGood, VoluntaryIntention.allEndsGood, VoluntaryIntention.allEnds,
        modelActPrimaryEnd, modelActSecondaryEnds, toKernelEnd, IntentionEnd.isGood,
        MoralAct.allCircumstancesFitting, modelActCircumstances, toKernelCircumstance,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood] at hdel hdef ⊢

/--
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
Witness for `IP-042` (`ObjectiveJustificationCoherenceBridge`) on `canonicalModel`.
-/
theorem ip042_witness :
    ObjectiveJustificationCoherenceBridge
      canonicalModel.Act
      canonicalModel.isMorallyGood
      canonicalModel.actionJustifiedByGoodIntention where
  objectiveJustificationRequiresGoodAct := fun _ h => h

/--
@provenance ccc_id=1755 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
Witness for `IP-043` (`BonumExIntegraCausaSufficiencyBridge`) on `canonicalModel`.
-/
theorem ip043_witness :
    BonumExIntegraCausaSufficiencyBridge
      canonicalModel.Act
      canonicalModel.Object
      canonicalModel.isDeliberate
      canonicalModel.actObject
      canonicalModel.objectIsGoodInItself
      canonicalModel.allEndsGood
      canonicalModel.allCircumstancesFitting
      canonicalModel.isMorallyGood where
  allThreeSourcesSufficeForGoodAct := fun a hdel hobj hends hcirc => by
    cases a <;>
      simp [canonicalModel, modelIsDeliberateBool, modelActObject, toKernelObject,
        MoralObject.isGood, modelToKernelAct, modelToKernelIntention,
        MoralIntention.isGood, VoluntaryIntention.allEndsGood, VoluntaryIntention.allEnds,
        modelActPrimaryEnd, modelActSecondaryEnds, toKernelEnd, IntentionEnd.isGood,
        MoralAct.allCircumstancesFitting, modelActCircumstances, toKernelCircumstance,
        MoralAct.evaluateObjective, MoralAct.isIntegralGood] at hdel hobj hends hcirc ⊢

/--
@provenance ccc_id=1749 span=225..255 register=R3_DEONTIC
@provenance ccc_id=1751 span=111..364 register=R3_DEONTIC
Witness for `IP-044` (`ConcreteActIndividuationBridge`) on `canonicalModel`.
-/
theorem ip044_witness :
    ConcreteActIndividuationBridge
      canonicalModel.Object
      canonicalModel.objectConformsToTrueGood
      canonicalModel.objectIsGoodInItself
      canonicalModel.objectIsIntrinsicallyDisordered where
  goodObjectIffConformsToTrueGood := fun o => by
    cases o <;> simp [canonicalModel, toKernelObject, MoralObject.isGood]
  disorderedObjectNotConforming := fun o hdis => by
    cases o <;>
      simp [canonicalModel, toKernelObject, MoralObject.isIntrinsicallyDisordered] at hdis ⊢

/--
@provenance ccc_id=1756 span=417..470 register=R3_DEONTIC
@provenance ccc_id=1761 span=131..184 register=R3_DEONTIC
Witness for `IP-045` (`CircumstantialMeansEndProhibitionBridge`) on `canonicalModel`.
-/
theorem ip045_witness :
    CircumstantialMeansEndProhibitionBridge
      canonicalModel.Act
      canonicalModel.End
      canonicalModel.isDeliberate
      canonicalModel.isMorallyGood
      canonicalModel.endIsGood
      canonicalModel.actPermittedAsMeansToGoodResult where
  permittedAsMeansRequiresMorallyGood := fun _ _ _ _ hperm => hperm.2.1

/--
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
Witness for `IP-046` (`InvincibleIgnoranceImputabilityBridge`) on `canonicalModel`.
-/
theorem ip046_witness :
    InvincibleIgnoranceImputabilityBridge
      canonicalModel.Act
      canonicalModel.isDeliberate
      canonicalModel.isMorallyEvil
      canonicalModel.agentResponsibility
      canonicalModel.toKernelAct where
  inculpableIgnoranceNegatesImputability := fun a _ hevil hign hnonneg => by
    have hevilK : (modelToKernelAct a).evaluateObjective = .morallyEvil := hevil
    have hignK : (modelToKernelAct a).conscience.invincibleIgnorance = true := hign
    have hnonnegK : (modelToKernelAct a).conscience.culpableNegligence = false := hnonneg
    have hsubj : (modelToKernelAct a).evaluateSubjectiveCulpability = .nonImputable := by
      simp [MoralAct.evaluateSubjectiveCulpability, hevilK, hignK, hnonnegK]
    refine ⟨?_, hsubj⟩
    change modelAgentResponsibility a = .negated
    simp [modelAgentResponsibility, hsubj]

/--
@provenance ccc_id=1753 span=160..304 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
Witness for `IP-047` (`DoubleEffectCircumstanceBoundaryBridge`) on `canonicalModel`.
-/
theorem ip047_witness :
    DoubleEffectCircumstanceBoundaryBridge
      canonicalModel.Act
      canonicalModel.Object
      canonicalModel.isDeliberate
      canonicalModel.actObject
      canonicalModel.objectIsGoodInItself
      canonicalModel.allEndsGood
      canonicalModel.allCircumstancesFitting
      canonicalModel.isMorallyGood
      canonicalModel.actDoubleEffect where
  admissibleDoubleEffectImpliesFittingSources := fun a hadm _ => by
    simp only [canonicalModel, DoubleEffectBoundary.isAdmissible, Bool.and_eq_true] at hadm
    exact ⟨hadm.1.1.1, hadm.1.1.2⟩
  admissibleDoubleEffectPreservesGoodness := fun a hadm hdel hends => by
    simp only [canonicalModel, DoubleEffectBoundary.isAdmissible, Bool.and_eq_true] at hadm
    have hobj : (modelToKernelAct a).object.isGood = true := hadm.1.1.1
    have hcirc : (modelToKernelAct a).allCircumstancesFitting = true := hadm.1.1.2
    have hdelK : (modelToKernelAct a).isDeliberate = true := hdel
    have hendsK : (modelToKernelAct a).intention.isGood = true := hends
    change (modelToKernelAct a).evaluateObjective = .morallyGood
    simp [MoralAct.evaluateObjective, MoralAct.isIntegralGood, hdelK, hobj, hendsK, hcirc]

/--
@provenance ccc_id=1752 span=817..963 register=R3_DEONTIC
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Witness for `IP-048` (`MinisterialIntentionActionTheoryBridge`) on `canonicalModel`.
-/
theorem ip048_witness :
    MinisterialIntentionActionTheoryBridge
      canonicalModel.Act
      canonicalModel.isDeliberate
      canonicalModel.isMorallyEvil
      canonicalModel.actIntention
      canonicalModel.hasValidBaptismMatterAndForm
      canonicalModel.isBaptismSacramentValid where
  ecclesialIntentionSatisfiesPrimaryGoodOrder := fun a hchurch => by
    cases a <;>
      simp [canonicalModel, modelToKernelIntention, VoluntaryIntention.satisfiesChurchIntention,
        modelDirectedToEcclesialBool, modelIsDeliberateBool, modelActPrimaryEnd,
        toKernelEnd, IntentionEnd.isGood] at hchurch ⊢
  corruptSecondaryEndCorruptsPersonalAct := fun a e hchurch hmem _ => by
    cases a <;>
      simp [canonicalModel, modelToKernelIntention, VoluntaryIntention.satisfiesChurchIntention,
        modelDirectedToEcclesialBool, modelActSecondaryEnds] at hchurch hmem
    rcases hmem with rfl
    exact ⟨rfl, rfl⟩
  validSacramentIndependentOfSecondarySin := fun _ hmf _ => hmf

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
@provenance ccc_id=1759 span=0..146 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Instantiation of `MoralActsInBriefPredicates canonicalModel` closing `CCC 1757..1761`.
-/
theorem canonicalInBriefWitness :
    MoralActsInBriefPredicates canonicalModel :=
  adjudicated_entails_moralActsInBrief
    canonicalModel ip040_witness ip041_witness ip042_witness

/--
@provenance ccc_id=1752 span=817..963 register=R3_DEONTIC
@provenance ccc_id=1754 span=209..312 register=R3_DEONTIC
@provenance ccc_id=1760 span=0..102 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Concrete realization of the cross-cluster and implicit-premise theorems on
`canonicalModel` (`IP-043 .. IP-048`).
-/
theorem canonicalCrossClusterBridges :
    (canonicalModel.isMorallyGood .goodAlmsgiving ↔
      (canonicalModel.objectIsGoodInItself (canonicalModel.actObject .goodAlmsgiving) ∧
       canonicalModel.allEndsGood .goodAlmsgiving ∧
       canonicalModel.allCircumstancesFitting .goodAlmsgiving)) ∧
    canonicalModel.isMorallyEvil .theftUnderInvincibleIgnorance ∧
    canonicalModel.agentResponsibility .theftUnderInvincibleIgnorance = .negated ∧
    (canonicalModel.toKernelAct .theftUnderInvincibleIgnorance).evaluateSubjectiveCulpability =
      .nonImputable ∧
    canonicalModel.isMorallyGood .legitimateDefense ∧
    canonicalModel.isBaptismSacramentValid .baptismWithVainglory ∧
    canonicalModel.isMorallyEvil .baptismWithVainglory := by
  have h43 :=
    adjudicated_integral_goodness_biconditional canonicalModel ip043_witness .goodAlmsgiving rfl
  have h46 :=
    objective_evil_with_invincible_ignorance_non_imputable
      canonicalModel ip046_witness .theftUnderInvincibleIgnorance rfl rfl rfl rfl
  have h47 :=
    double_effect_boundary_reconciliation
      canonicalModel ip047_witness .legitimateDefense rfl rfl rfl
  have h48 :=
    ministerial_intention_coheres_with_1752_1256
      canonicalModel ip048_witness .baptismWithVainglory (toKernelEnd .vainglory)
      rfl rfl (List.mem_cons_self) (Or.inl rfl)
  exact ⟨h43, h46.1, h46.2.1, h46.2.2, h47.2.2, h48.1, h48.2⟩

/-- Alignment map lifting any `Kernel.MoralAct` onto `ModelAct` for Blind Track B lifting. -/
def modelOfKernelAct (k : MoralAct) : ModelAct :=
  if !k.isDeliberate then .nonDeliberateReflex
  else
    match k.evaluateObjective with
    | .morallyGood => .goodAlmsgiving
    | .morallyEvil => .disorderedObjectGoodEnd
    | .nonDeliberate => .nonDeliberateReflex

/--
@provenance ccc_id=1749 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
Lift `canonicalModel` back into Blind Track A and Blind Track B *In Brief* and
body-doctrine structures.
-/
theorem canonicalMatchesBlindTracks :
    (FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1757 (canonicalToBlindA canonicalModel) ∧
     FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1758 (canonicalToBlindA canonicalModel) ∧
     FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1759 (canonicalToBlindA canonicalModel) ∧
     FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1760 (canonicalToBlindA canonicalModel) ∧
     FormalCCC.BlindA.Pillar3.MoralityOfHumanActs.InBrief1761 (canonicalToBlindA canonicalModel)) ∧
    FormalCCC.BlindB.Pillar3.MoralityOfHumanActs.MoralityBody
      (canonicalToBlindBSystem canonicalModel modelOfKernelAct) := by
  have hA := canonical_entails_blindA canonicalModel
  have hA58 := canonical_entails_blindA_inBrief1758 canonicalModel ip040_witness
  have halign : ∀ k : MoralAct,
      (canonicalModel.isMorallyGood (modelOfKernelAct k) ↔ k.evaluateObjective = .morallyGood) ∧
      (canonicalModel.isMorallyEvil (modelOfKernelAct k) ↔ k.evaluateObjective = .morallyEvil) ∧
      (k.isDeliberate = true → canonicalModel.isDeliberate (modelOfKernelAct k)) := by
    intro k
    cases hdel : k.isDeliberate with
    | false =>
      have hk : k.evaluateObjective = .nonDeliberate := by
        simp [MoralAct.evaluateObjective, hdel]
      have hm : modelOfKernelAct k = .nonDeliberateReflex := by
        simp [modelOfKernelAct, hdel]
      rw [hm, hk]
      refine ⟨⟨fun h => ?_, fun h => by cases h⟩, ⟨fun h => ?_, fun h => by cases h⟩, ?_⟩
      · change (modelToKernelAct .nonDeliberateReflex).evaluateObjective = .morallyGood at h
        have hnd : (modelToKernelAct .nonDeliberateReflex).evaluateObjective = .nonDeliberate := rfl
        rw [hnd] at h
        cases h
      · change (modelToKernelAct .nonDeliberateReflex).evaluateObjective = .morallyEvil at h
        have hnd : (modelToKernelAct .nonDeliberateReflex).evaluateObjective = .nonDeliberate := rfl
        rw [hnd] at h
        cases h
      · intro h; cases h
    | true =>
      cases hobj : k.evaluateObjective with
      | nonDeliberate =>
        have hbiv := deliberate_act_bivalent k hdel
        rw [hobj] at hbiv
        rcases hbiv with h | h <;> cases h
      | morallyGood =>
        have hm : modelOfKernelAct k = .goodAlmsgiving := by
          simp [modelOfKernelAct, hdel, hobj]
        rw [hm]
        refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => ?_, fun h => by cases h⟩, fun _ => rfl⟩
        change (modelToKernelAct .goodAlmsgiving).evaluateObjective = .morallyEvil at h
        have hgood : (modelToKernelAct .goodAlmsgiving).evaluateObjective = .morallyGood := rfl
        rw [hgood] at h
        cases h
      | morallyEvil =>
        have hm : modelOfKernelAct k = .disorderedObjectGoodEnd := by
          simp [modelOfKernelAct, hdel, hobj]
        rw [hm]
        refine ⟨⟨fun h => ?_, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
        change (modelToKernelAct .disorderedObjectGoodEnd).evaluateObjective = .morallyGood at h
        have hevil : (modelToKernelAct .disorderedObjectGoodEnd).evaluateObjective = .morallyEvil := rfl
        rw [hevil] at h
        cases h
  have hB := canonical_kernel_entails_blindB canonicalModel modelOfKernelAct halign ip042_witness
  exact ⟨⟨hA.1, hA58, hA.2.1, hA.2.2.1, hA.2.2.2⟩, hB⟩

/-! ## Section 4: Non-Triviality Witnesses (`|D| > 1`) -/

/-- @non_trivial_witness id=WIT-040 ccc_id=1753 span=0..442 register=R3_DEONTIC -/
theorem witness_moral_acts_and_objects_distinct :
    ModelAct.goodAlmsgiving ≠ ModelAct.disorderedObjectGoodEnd ∧
    ModelAct.disorderedObjectGoodEnd ≠ ModelAct.goodObjectBadSecondaryEnd ∧
    ModelAct.goodAlmsgiving ≠ ModelAct.goodObjectBadSecondaryEnd ∧
    ModelAct.goodAlmsgiving ≠ ModelAct.nonDeliberateReflex ∧
    ModelAct.legitimateDefense ≠ ModelAct.calumnyAct ∧
    ModelObject.almsgiving ≠ ModelObject.theft ∧
    ModelObject.theft ≠ ModelObject.calumny ∧
    ModelObject.almsgiving ≠ ModelObject.calumny ∧
    canonicalModel.isMorallyGood .goodAlmsgiving ∧
    canonicalModel.isMorallyEvil .disorderedObjectGoodEnd ∧
    canonicalModel.endIsGood (canonicalModel.actPrimaryEnd .disorderedObjectGoodEnd) ∧
    canonicalModel.isMorallyEvil .goodObjectBadSecondaryEnd ∧
    canonicalModel.objectIsGoodInItself (canonicalModel.actObject .goodObjectBadSecondaryEnd) ∧
    (canonicalModel.toKernelAct .nonDeliberateReflex).evaluateObjective = .nonDeliberate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- @non_trivial_witness id=WIT-041 ccc_id=1754 span=86..312 register=R3_DEONTIC -/
theorem witness_culpability_and_degree_modifiers_distinct :
    ModelAct.disorderedObjectGoodEnd ≠ ModelAct.theftUnderDuress ∧
    ModelAct.theftUnderDuress ≠ ModelAct.theftUnderInvincibleIgnorance ∧
    ModelAct.disorderedObjectGoodEnd ≠ ModelAct.theftUnderInvincibleIgnorance ∧
    canonicalModel.actObject .disorderedObjectGoodEnd = canonicalModel.actObject .theftUnderDuress ∧
    canonicalModel.actObject .theftUnderDuress =
      canonicalModel.actObject .theftUnderInvincibleIgnorance ∧
    canonicalModel.agentResponsibility .disorderedObjectGoodEnd ≠
      canonicalModel.agentResponsibility .theftUnderDuress ∧
    canonicalModel.agentResponsibility .theftUnderDuress ≠
      canonicalModel.agentResponsibility .theftUnderInvincibleIgnorance ∧
    canonicalModel.agentResponsibility .disorderedObjectGoodEnd ≠
      canonicalModel.agentResponsibility .theftUnderInvincibleIgnorance ∧
    canonicalModel.degreeEffectOfCircumstances [] ≠
      canonicalModel.degreeEffectOfCircumstances [.fittingContext] ∧
    canonicalModel.degreeEffectOfCircumstances [.fittingContext] ≠
      canonicalModel.degreeEffectOfCircumstances [.graveDuress] ∧
    canonicalModel.degreeEffectOfCircumstances [] ≠
      canonicalModel.degreeEffectOfCircumstances [.graveDuress] ∧
    canonicalModel.isMorallyEvil .theftUnderDuress ∧
    canonicalModel.isMorallyEvil .theftUnderInvincibleIgnorance ∧
    (canonicalModel.toKernelAct .disorderedObjectGoodEnd).evaluateSubjectiveCulpability =
      .fullCulpability ∧
    (canonicalModel.toKernelAct .theftUnderDuress).evaluateSubjectiveCulpability =
      .diminishedImputability ∧
    (canonicalModel.toKernelAct .theftUnderInvincibleIgnorance).evaluateSubjectiveCulpability =
      .nonImputable := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- @non_trivial_witness id=WIT-042 ccc_id=1752 span=817..963 register=R3_DEONTIC -/
theorem witness_baptism_ministerial_intention_1752_1256 :
    ModelAct.goodAlmsgiving ≠ ModelAct.baptismWithVainglory ∧
    ModelObject.almsgiving ≠ ModelObject.baptismalMinistry ∧
    ModelEnd.helpNeighbor ≠ ModelEnd.ecclesialSacrament ∧
    ModelEnd.ecclesialSacrament ≠ ModelEnd.vainglory ∧
    canonicalModel.isBaptismSacramentValid .baptismWithVainglory ∧
    canonicalModel.isMorallyEvil .baptismWithVainglory ∧
    (canonicalModel.actIntention .baptismWithVainglory).satisfiesChurchIntention = true ∧
    (canonicalModel.actEnds .baptismWithVainglory).length > 1 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

/-- @non_trivial_witness id=WIT-043 ccc_id=1756 span=220..470 register=R3_DEONTIC -/
theorem witness_double_effect_and_in_brief_inhabited :
    ModelAct.legitimateDefense ≠ ModelAct.calumnyAct ∧
    ModelObject.legitimateDefense ≠ ModelObject.calumny ∧
    (canonicalModel.actDoubleEffect .legitimateDefense).isAdmissible = true ∧
    canonicalModel.isMorallyGood .legitimateDefense ∧
    canonicalModel.alwaysGravelyIllicitByObject .calumny ∧
    canonicalModel.isMorallyEvil .calumnyAct ∧
    (canonicalModel.actDoubleEffect .calumnyAct).isAdmissible = false ∧
    MoralActsInBriefPredicates canonicalModel :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, canonicalInBriefWitness⟩

/-! ## Section 5: Unbridged *In Brief* Countermodel (`¬ InBrief1758` without `IP-040`) -/

/--
@provenance ccc_id=1751 span=111..264 register=R3_DEONTIC
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Countermodel satisfying every literal `CCC 1749..1756` body law of
`CanonicalMoralActsModel` while setting `objectJudgedGood := fun _ => False` and
`objectJudgedEvil := fun _ => False`, demonstrating that `IP-040` is genuinely
non-redundant for closing `InBrief1758`.
-/
def unbridgedCountermodel : CanonicalMoralActsModel :=
  { canonicalModel with
    objectJudgedGood := fun _ => False
    objectJudgedEvil := fun _ => False }

/--
@provenance ccc_id=1758 span=0..115 register=R3_DEONTIC
Without `IP-040` (`ObjectConformityGoodEvilBridge`), literal `CCC 1749..1756` body
axioms alone do not entail `InBrief1758`.
-/
theorem unbridged_countermodel_refutes_inBrief1758 :
    ¬ InBrief1758 unbridgedCountermodel := by
  intro h1758
  have hpart := (h1758.2 .goodAlmsgiving rfl).2.2.1
  rcases hpart with hgood | hevil
  · exact hgood
  · exact hevil

/--
@provenance ccc_id=1757 span=0..107 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
Consequently, the full `MoralActsInBriefPredicates` bundle is not entailed by
the unbridged countermodel.
-/
theorem unbridged_countermodel_refutes_inBrief_bundle :
    ¬ MoralActsInBriefPredicates unbridgedCountermodel := by
  intro hbundle
  exact unbridged_countermodel_refutes_inBrief1758 hbundle.ib1758

end FormalCCC.Models.Pillar3.MoralityOfHumanActs
