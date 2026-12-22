import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of unstated Aristotelian-Thomistic, Augustinian, and cross-cluster implicit
bridge premises (`IP-2060 .. IP-2066`, reserved block `2060..2079`) isolated during
adjudication of Tier 2 Pillar 3 Cluster `P3_06_MoralityOfPassions`
(`CCC 1762..1775`, `inBriefBlock_50` / `B50`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a global
Lean `axiom`), paired with a constructive non-redundancy countermodel theorem proving
that omitting the bridge leaves the target conclusion unprovable even when all literal
body hypotheses hold.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.MoralityOfPassions

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2060 tradition="Aristotelian-Thomistic" bridges_ccc=[1763->1771] required_by=[MoralityOfPassionsInBriefPredicates,body_entails_inBrief1771,body_entails_passions_inBrief] rationale="CCC 1763 defines passions as sensitive-appetite movements triggered by sensed or imagined good or evil, whereas In Brief CCC 1771 condenses this into an epistemic formula whereby persons intuit good and suspect evil. Upgrading felt or imagined apprehension to intuition/suspicion requires an explicit bridge premise." -/
structure IP2060_ApprehensionToIntuitionBridge
    (apprehensionHolds : Prop)
    (intuitsAndSuspectsEpistemic : Prop) : Prop where
  apprehensionYieldsIntuitionAndSuspicion :
    apprehensionHolds → intuitsAndSuspectsEpistemic

/-! @implicit_premise id=IP-2061 tradition="Aristotelian-Thomistic" bridges_ccc=[1765->1772] required_by=[MoralityOfPassionsInBriefPredicates,body_entails_inBrief1772,body_entails_passions_inBrief] rationale="CCC 1765 enumerates ten distinct passions while stressing love as most fundamental; In Brief CCC 1772 selects seven of those ten as the principal passions (omitting hope, pleasure, and aversion). Formalizing that classical seven-item selection from the ten-item taxonomy requires an explicit premise." -/
structure IP2061_PrincipalSevenSelectionBridge
    (allTenNamed : Prop)
    (loveIsMostFundamental : Prop)
    (identifiesPrincipalSeven : Prop) : Prop where
  selectSevenPrincipalFromTen :
    allTenNamed → loveIsMostFundamental → identifiesPrincipalSeven

/-! @implicit_premise id=IP-2062 tradition="Augustinian-Thomistic" bridges_ccc=[1764,1770->1775] required_by=[MoralityOfPassionsInBriefPredicates,body_entails_inBrief1775,body_entails_passions_inBrief] rationale="CCC 1770 states that moral perfection moves a person toward the good by will and sensitive appetite alike, while CCC 1764 identifies the heart as the source of passions. Combining those claims into In Brief CCC 1775's wording (moved by the will and by the heart) requires explicitly identifying sensitive-appetite involvement with heart-level affection." -/
structure IP2062_SensitiveAppetiteHeartBridge
    (perfectionMovedByWillAndSensitiveAppetite : Prop)
    (heartIsSourceOfPassions : Prop)
    (perfectionViaHeartLabel : Prop) : Prop where
  sensitiveAppetiteAndHeartYieldFormula :
    perfectionMovedByWillAndSensitiveAppetite →
    heartIsSourceOfPassions →
    perfectionViaHeartLabel

/-! @implicit_premise id=IP-2063 tradition="Anthropological-Thomistic" bridges_ccc=[1764->368] required_by=[passions_heart_anthropology_coherence] rationale="CCC 1764 cross-references Pillar 1 paragraph 368 on the biblical meaning of the heart as the spiritual center uniting body and soul. Linking CompositeHumanNature hylemorphic unity from Kernel.Ontology to the affective passageway role of the heart isolates this cross-pillar bridge explicitly." -/
structure IP2063_PassionHeartUnityBridge
    (passagewayBetweenSensesAndMind : Prop)
    (heartIsSourceOfPassions : Prop) : Prop where
  hylemorphicUnitySupportsHeartPassageway :
    ∀ (hn : CompositeHumanNature),
      hn.formsSingleHumanNature = true →
      passagewayBetweenSensesAndMind ∧ heartIsSourceOfPassions

/-! @implicit_premise id=IP-2064 tradition="Thomistic-Teleological" bridges_ccc=[1766->1704] required_by=[passions_beatitude_charity_coherence] rationale="CCC 1766 cross-references CCC 1704 on the beatitude-directed moral vocation and states that love wills good while grounding all downstream affections. Connecting Kernel.BeatitudeTeleology to the principle that all affections flow from love ordered toward true good isolates this cross-cluster premise." -/
structure IP2064_PassionLoveGoodnessBridge
    (loveWillsGoodOfAnother : Prop)
    (allAffectionsFlowFromLove : Prop) : Prop where
  canonicalBeatitudeOrdersRootLove :
    ∀ (bt : BeatitudeTeleology),
      bt.orderedToCharity = true →
      loveWillsGoodOfAnother ∧ allAffectionsFlowFromLove

/-! @implicit_premise id=IP-2065 tradition="Aristotelian-Thomistic" bridges_ccc=[1767->1860] required_by=[passions_sin_gravity_coherence] rationale="CCC 1767 cross-references CCC 1860 on conditions affecting sin gravity (unintentional ignorance, fear, and sensitive impulses). Linking Kernel.SinGravity non-mortal classification under missing full consent to passion neutrality isolates this cross-cluster premise outside the 1762..1770 body." -/
structure IP2065_PassionSinGravityBridge
    (neutralWhenUnengaged : Prop) : Prop where
  missingConsentPreventsMortalSin :
    ∀ (sg : SinGravity) (inp : SinEvaluationInput),
      sg.isCanonical = true →
      inp.deliberateConsent = false →
      classifySinGravity inp ≠ .mortal ∧ neutralWhenUnengaged

/-! @implicit_premise id=IP-2066 tradition="Aristotelian-Thomistic" bridges_ccc=[1768->1803,1865] required_by=[passions_virtue_habituation_coherence] rationale="CCC 1768 cross-references CCC 1803 (virtue as habitual good disposition) and CCC 1865 (vice as repeating sinful inclination). Connecting Kernel.VirtueHabit canonical status to the claim that passions may be integrated into virtue or perverted by vice isolates this cross-cluster assumption explicitly." -/
structure IP2066_PassionVirtueHabituationBridge
    (canBeTakenIntoVirtues : Prop)
    (canBePervertedByVices : Prop) : Prop where
  canonicalVirtueFramesPassionIntegration :
    ∀ (vh : VirtueHabit),
      vh.isCanonical = true →
      canBeTakenIntoVirtues ∧ canBePervertedByVices

/-! ### Non-Redundancy Countermodels (`IP-2060 .. IP-2066`) -/

/-- Countermodel proving `IP-2060` is non-redundant. -/
theorem ip2060_non_redundant :
    ∃ (a b : Prop), a ∧ ¬ b ∧ (IP2060_ApprehensionToIntuitionBridge a b → False) := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.apprehensionYieldsIntuitionAndSuspicion trivial

/-- Countermodel proving `IP-2061` is non-redundant. -/
theorem ip2061_non_redundant :
    ∃ (a b c : Prop), a ∧ b ∧ ¬ c ∧ (IP2061_PrincipalSevenSelectionBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.selectSevenPrincipalFromTen trivial trivial

/-- Countermodel proving `IP-2062` is non-redundant. -/
theorem ip2062_non_redundant :
    ∃ (a b c : Prop), a ∧ b ∧ ¬ c ∧ (IP2062_SensitiveAppetiteHeartBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.sensitiveAppetiteAndHeartYieldFormula trivial trivial

/-- Countermodel proving `IP-2063` is non-redundant for a hylemorphic human nature. -/
theorem ip2063_non_redundant (hn : CompositeHumanNature) (hu : hn.formsSingleHumanNature = true) :
    ∃ (a b : Prop), ¬ a ∧ ¬ b ∧ (IP2063_PassionHeartUnityBridge a b → False) := by
  refine ⟨False, False, id, id, ?_⟩
  intro h
  exact (h.hylemorphicUnitySupportsHeartPassageway hn hu).1

/-- Countermodel proving `IP-2064` is non-redundant for charity-ordered beatitude. -/
theorem ip2064_non_redundant (bt : BeatitudeTeleology) (hc : bt.orderedToCharity = true) :
    ∃ (a b : Prop), ¬ a ∧ ¬ b ∧ (IP2064_PassionLoveGoodnessBridge a b → False) := by
  refine ⟨False, False, id, id, ?_⟩
  intro h
  exact (h.canonicalBeatitudeOrdersRootLove bt hc).1

/-- Countermodel proving `IP-2065` is non-redundant for canonical sin-gravity classification. -/
theorem ip2065_non_redundant (sg : SinGravity) (hcanon : sg.isCanonical = true)
    (inp : SinEvaluationInput) (hnc : inp.deliberateConsent = false) :
    ∃ (n : Prop), ¬ n ∧ (IP2065_PassionSinGravityBridge n → False) := by
  refine ⟨False, id, ?_⟩
  intro h
  exact (h.missingConsentPreventsMortalSin sg inp hcanon hnc).2

/-- Countermodel proving `IP-2066` is non-redundant for a canonical virtue habit. -/
theorem ip2066_non_redundant (vh : VirtueHabit) (hcanon : vh.isCanonical = true) :
    ∃ (a b : Prop), ¬ a ∧ ¬ b ∧ (IP2066_PassionVirtueHabituationBridge a b → False) := by
  refine ⟨False, False, id, id, ?_⟩
  intro h
  exact (h.canonicalVirtueFramesPassionIntegration vh hcanon).1

end FormalCCC.ImplicitPremises.Pillar3.MoralityOfPassions
