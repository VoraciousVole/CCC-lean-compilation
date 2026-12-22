import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit moral-theological, deontic, pastoral, and cross-cluster bridge premises
(`IP-2080 .. IP-2086`, reserved block `2080..2099`) isolated during dual-blind adjudication
of Cluster `P3_07_MoralConscience` (`CCC 1776..1802`, `inBriefBlock_51` / `B51`).

Every premise is declared as a `Prop`-valued `structure` (never a global Lean postulate)
with a constructive non-redundancy countermodel theorem proving that omitting the bridge
leaves its target conclusion unprovable. All comments use original paraphrased prose.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.MoralConscience

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2080 tradition="Moral-Theological" bridges_ccc=[1781->1797] required_by=[MoralConscienceInBriefPredicates,body_entails_inBrief1797,body_entails_moralConscience_inBrief] rationale="Body paragraph 1781 characterizes conscience after evil as a pledge of hope and mercy calling the agent to seek forgiveness, pursue good, and cultivate virtue with grace, whereas In Brief 1797 compresses that witness into a pledge of conversion and hope. Closing 1781->1797 requires explicitly identifying the call to forgiveness and renewed virtue with conversion." -/
structure IP2080_HopeMercyToConversionBridge
    (Judgment : Type)
    (verdictIsPledgeOfHopeAndMercy : Judgment → Prop)
    (callsToForgivenessGoodAndGraceVirtue : Judgment → Prop)
    (verdictIsPledgeOfConversionAndHope : Judgment → Prop) : Prop where
  hopeMercyForgivenessToConversion :
    ∀ j : Judgment,
      verdictIsPledgeOfHopeAndMercy j →
      callsToForgivenessGoodAndGraceVirtue j →
      verdictIsPledgeOfConversionAndHope j

/-! @implicit_premise id=IP-2081 tradition="NaturalLaw-Pedagogical" bridges_ccc=[1783->1798] required_by=[MoralConscienceInBriefPredicates,body_entails_inBrief1798,body_entails_moralConscience_inBrief] rationale="Body paragraph 1783 stresses that conscience must be enlightened and marks education indispensable for human beings facing negative influences and temptation, whereas In Brief 1798 states a universal personal obligation to employ formation means. Closing 1783->1798 explicitly lifts indispensability under temptation into a universal duty binding every person." -/
structure IP2081_EducationIndispensableToUniversalDutyBridge
    (Person : Type)
    (subjectToNegativeInfluencesAndTemptation : Person → Prop)
    (educationIndispensable : Person → Prop)
    (mustAvailMeansToFormConscience : Person → Prop) : Prop where
  indispensableToUniversalDuty :
    ∀ p : Person,
      (subjectToNegativeInfluencesAndTemptation p → educationIndispensable p) →
      mustAvailMeansToFormConscience p

/-! @implicit_premise id=IP-2082 tradition="Deontic-Semantic" bridges_ccc=[1786->1799] required_by=[MoralConscienceInBriefPredicates,body_entails_inBrief1799,body_entails_moralConscience_inBrief] rationale="Body 1786 (isInBrief=false) and In Brief 1799 (isInBrief=true) share identical normalized text SHA-256 yet occupy distinct structural nodes and separate verdict carriers (BodyVerdict vs InBriefVerdict) to preserve provenance separation under T1-F11-06. Closing 1786->1799 explicitly links the two verdict domains bijectively." -/
structure IP2082_DuplicateShaVerdictAlignmentBridge
    (Judgment BodyVerdict InBriefVerdict : Type)
    (bodyRight : BodyVerdict)
    (bodyErroneous : BodyVerdict)
    (inBriefRight : InBriefVerdict)
    (inBriefErroneous : InBriefVerdict)
    (choiceVerdictBody : Judgment → BodyVerdict)
    (choiceVerdictInBrief : Judgment → InBriefVerdict) : Prop where
  rightAligned :
    ∀ j : Judgment, choiceVerdictInBrief j = inBriefRight ↔ choiceVerdictBody j = bodyRight
  erroneousAligned :
    ∀ j : Judgment, choiceVerdictInBrief j = inBriefErroneous ↔ choiceVerdictBody j = bodyErroneous

/-! @implicit_premise id=IP-2083 tradition="Aristotelian-Thomistic" bridges_ccc=[1790,1791->1801] required_by=[MoralConscienceInBriefPredicates,body_entails_inBrief1801,body_entails_moralConscience_inBrief] rationale="Body paragraph 1790 notes that conscience can stay ignorant and err, while 1791 imputes culpable negligence or habitual sin to personal responsibility; In Brief 1801 condenses this into the negative claim that ignorance and errors are not always free of guilt. Closing 1790,1791->1801 explicitly identifies personally imputable evil under culpable ignorance with a judgment that is not guilt-free." -/
structure IP2083_ImputableIgnoranceNotGuiltFreeBridge
    (Person Act Judgment IgnoranceKind : Type)
    (culpableTag : IgnoranceKind)
    (actJudgment : Act → Judgment)
    (ignoranceKind : Judgment → IgnoranceKind)
    (evilImputableToPerson : Person → Act → Prop)
    (notAlwaysFreeOfGuilt : Judgment → Prop) : Prop where
  imputableImpliesNotGuiltFree :
    ∀ (p : Person) (a : Act),
      evilImputableToPerson p a →
      ignoranceKind (actJudgment a) = culpableTag →
      notAlwaysFreeOfGuilt (actJudgment a)

/-! @implicit_premise id=IP-2084 tradition="Pastoral-Scriptural" bridges_ccc=[1785->1802] required_by=[MoralConscienceInBriefPredicates,body_entails_inBrief1802,body_entails_moralConscience_inBrief] rationale="Body pastoral paragraph 1785 enumerates Scripture assimilated in faith, prayer, and practice alongside examination before the Cross, Spirit gifts, counsel, and Church teaching; In Brief 1802 summarizes the Scriptural core as the way moral conscience is formed. Closing 1785->1802 explicitly isolates the sufficiency claim that completing those anchored aids achieves moral conscience formation." -/
structure IP2084_PastoralFormationSummaryBridge
    (wordOfGodAsLight : Bool)
    (assimilatedInFaithAndPrayer : Bool)
    (putIntoPractice : Bool)
    (completePastoralAids : Bool)
    (formsMoralConscience : Prop) : Prop where
  completeAidsFormConscience :
    wordOfGodAsLight = true →
    assimilatedInFaithAndPrayer = true →
    putIntoPractice = true →
    completePastoralAids = true →
    formsMoralConscience

/-! @implicit_premise id=IP-2085 tradition="Aristotelian-Thomistic" bridges_ccc=[1791,1793->1754] required_by=[cross_cluster_culpability_bridge] rationale="Article 6 distinguishes culpable imputability (1791) from invincible non-imputability (1793) on an act's governing judgment, whereas Kernel.Deontic models subjective culpability over MoralAct circumstances (cf. CCC 1754). Isolates the cross-cluster bridge connecting Article 6 imputability states to Kernel.SubjectiveCulpability evaluation." -/
structure IP2085_ConscienceIgnoranceKernelCulpabilityBridge
    (Person Act Judgment : Type)
    (actJudgment : Act → Judgment)
    (toKernelAct : Act → MoralAct)
    (evilImputableToPerson : Person → Act → Prop)
    (isCulpableJudgment : Judgment → Prop)
    (isInvincibleJudgment : Judgment → Prop) : Prop where
  invincibleMapsToNonImputable :
    ∀ (p : Person) (a : Act),
      isInvincibleJudgment (actJudgment a) →
      ¬ evilImputableToPerson p a →
      (toKernelAct a).evaluateObjective = .morallyEvil →
      (toKernelAct a).evaluateSubjectiveCulpability = .nonImputable
  culpableMapsToFullCulpability :
    ∀ (p : Person) (a : Act),
      isCulpableJudgment (actJudgment a) →
      evilImputableToPerson p a →
      (toKernelAct a).evaluateObjective = .morallyEvil →
      (toKernelAct a).circumstances.any (fun c => c.responsibilityModifier == .negated) = false →
      (toKernelAct a).circumstances.any (fun c => c.responsibilityModifier == .diminished) = false →
      (toKernelAct a).evaluateSubjectiveCulpability = .fullCulpability

/-! @implicit_premise id=IP-2086 tradition="NaturalLaw-Deontic" bridges_ccc=[1789->1753,1756] required_by=[cross_cluster_rule1789_bridge] rationale="CCC 1789 forbids doing evil to obtain a good result across all cases, connecting directly to Kernel.MoralPreceptPolarity (exceptionless negative universal precepts) and Kernel.DoubleEffectBoundary (CCC 1753, 1756, 2263). Isolates the cross-cluster bridge prohibiting proportionalist override whenever an act chooses an evil means." -/
structure IP2086_Rule1789DoubleEffectBoundaryBridge
    (Act : Type)
    (evilAsMeansForGood : Act → Prop)
    (toKernelAct : Act → MoralAct)
    (doubleEffectOf : Act → DoubleEffectBoundary) : Prop where
  evilMeansViolatesDoubleEffectAndObjectiveOrder :
    ∀ a : Act,
      evilAsMeansForGood a →
      (toKernelAct a).isDeliberate = true →
      (toKernelAct a).object.isIntrinsicallyDisordered = true ∧
      ((doubleEffectOf a).chosenObjectGoodOrNeutral = false ∨
       (doubleEffectOf a).goodEffectNotViaEvilMeans = false)

/-! ### Non-Redundancy Countermodels (`IP-2080 .. IP-2086`) -/

theorem ip2080_non_redundant :
    ∃ (tgt : Bool → Prop),
      ¬ tgt true ∧
      ¬ IP2080_HopeMercyToConversionBridge Bool (fun _ => True) (fun _ => True) tgt := by
  refine ⟨fun _ => False, id, fun hbr => ?_⟩
  exact hbr.hopeMercyForgivenessToConversion true trivial trivial

theorem ip2081_non_redundant :
    ∃ (tgt : Bool → Prop),
      ¬ tgt true ∧
      ¬ IP2081_EducationIndispensableToUniversalDutyBridge Bool (fun _ => True) (fun _ => True) tgt := by
  refine ⟨fun _ => False, id, fun hbr => ?_⟩
  exact hbr.indispensableToUniversalDuty true (fun _ => trivial)

theorem ip2082_non_redundant :
    ∃ (cBody cIB : Bool → Bool),
      cBody true = true ∧ cIB true = false ∧
      ¬ IP2082_DuplicateShaVerdictAlignmentBridge Bool Bool Bool true false true false cBody cIB := by
  refine ⟨fun b => b, fun _ => false, rfl, rfl, fun hbr => ?_⟩
  have h := (hbr.rightAligned true).mpr rfl
  cases h

theorem ip2083_non_redundant :
    ∃ (tgt : Bool → Prop),
      ¬ tgt true ∧
      ¬ IP2083_ImputableIgnoranceNotGuiltFreeBridge Bool Bool Bool Bool true id id
          (fun _ _ => True) tgt := by
  refine ⟨fun _ => False, id, fun hbr => ?_⟩
  exact hbr.imputableImpliesNotGuiltFree true true trivial rfl

theorem ip2084_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2084_PastoralFormationSummaryBridge true true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.completeAidsFormConscience rfl rfl rfl rfl

theorem ip2085_non_redundant :
    let goodAct : MoralAct :=
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience :=
          { attunedToObjectiveOrder := false
            invincibleIgnorance := false
            culpableNegligence := true
            followsJudgmentInGoodFaith := true }
        object :=
          { objectLabel := "disorderedSample"
            conformsToTrueGood := false
            intrinsicallyEvil := true
            intrinsicallyDisordered := true }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "sampleEnd"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
    ¬ IP2085_ConscienceIgnoranceKernelCulpabilityBridge Bool Bool Bool id (fun _ => goodAct)
        (fun _ _ => False) (fun _ => False) (fun _ => True) := by
  intro goodAct hbr
  have h := hbr.invincibleMapsToNonImputable true true trivial id rfl
  exact absurd h (by decide)

theorem ip2086_non_redundant :
    let goodObjAct : MoralAct :=
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience :=
          { attunedToObjectiveOrder := true
            invincibleIgnorance := false
            culpableNegligence := false
            followsJudgmentInGoodFaith := true }
        object :=
          { objectLabel := "neutralSample"
            conformsToTrueGood := true
            intrinsicallyEvil := false
            intrinsicallyDisordered := false }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "goodEnd"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
    let admDE : DoubleEffectBoundary :=
      { chosenObjectGoodOrNeutral := true
        goodEffectNotViaEvilMeans := true
        evilEffectUnintendedSideEffect := true
        proportionatelyGraveReason := true }
    ¬ IP2086_Rule1789DoubleEffectBoundaryBridge Bool (fun _ => True) (fun _ => goodObjAct)
        (fun _ => admDE) := by
  intro goodObjAct admDE hbr
  have h := hbr.evilMeansViolatesDoubleEffectAndObjectiveOrder true trivial rfl
  simp [goodObjAct, MoralObject.isIntrinsicallyDisordered] at h

end FormalCCC.ImplicitPremises.Pillar3.MoralConscience
