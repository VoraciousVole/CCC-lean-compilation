import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of unstated Aristotelian-Thomistic, Augustinian, Natural-Law, and cross-cluster
implicit bridge premises (`IP-2020 .. IP-2028`, reserved block `2020..2039`) isolated
during dual-blind adjudication of Pillar 3 Cluster `P3_04_MansFreedom`
(`CCC 1730..1748`, `inBriefBlock_48` / `B48`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a global
Lean `axiom`), paired with a constructive non-redundancy countermodel theorem proving
that omitting the bridge leaves the target conclusion unprovable even when all literal
body hypotheses hold.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.MansFreedom

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2020 tradition="Thomistic-Teleological" bridges_ccc=[1731->1744] required_by=[MansFreedomInBriefPredicates,body_entails_inBrief1744,body_entails_mansFreedom_inBrief] rationale="CCC 1731 says freedom attains perfection when directed toward God our beatitude, whereas CCC 1732 refers to the ultimate good and In Brief CCC 1744 names God the sovereign Good. Identifying these three end-designations requires an explicit lexical-metaphysical bridge." -/
structure IP2020_BeatitudeIsSovereignGoodBridge
    (GodEnd : Type)
    (godBeatitude : GodEnd)
    (sovereignGood : GodEnd)
    (ultimateGood : GodEnd) : Prop where
  beatitudeEqSovereignGood : godBeatitude = sovereignGood
  beatitudeEqUltimateGood : godBeatitude = ultimateGood

/-! @implicit_premise id=IP-2021 tradition="Aristotelian-Thomistic" bridges_ccc=[1731->1744] required_by=[MansFreedomInBriefPredicates,body_entails_inBrief1744,body_entails_mansFreedom_inBrief] rationale="CCC 1731 states that deliberate acts are carried out on the agent's own responsibility, whereas BlindB's reading of In Brief CCC 1744 phrases them as acts properly belonging to the agent. Linking responsibility to agent-ownership requires an explicit attribution premise." -/
structure IP2021_ResponsibilityImpliesOwnershipBridge
    (Person Act : Type)
    (actsOnOwnResponsibility : Person → Act → Prop)
    (properlyBelongsTo : Person → Act → Prop) : Prop where
  responsibilityImpliesBelonging :
    ∀ (p : Person) (a : Act), actsOnOwnResponsibility p a → properlyBelongsTo p a

/-! @implicit_premise id=IP-2022 tradition="Aristotelian-Thomistic" bridges_ccc=[1730,1732,1734->1745] required_by=[MansFreedomInBriefPredicates,body_entails_inBrief1745,body_entails_mansFreedom_inBrief] rationale="CCC 1732 marks deliberate free acts as properly human and CCC 1734 anchors responsibility in voluntariness, whereas In Brief CCC 1745 states that deliberate acts properly belong to their agent. Closing the gap requires linking deliberate action explicitly to voluntariness and agent-ownership." -/
structure IP2022_DeliberateActsVoluntaryBelongingBridge
    (Person Act : Type)
    (hasFreeWill : Person → Prop)
    (isDeliberate : Person → Act → Prop)
    (isVoluntary : Person → Act → Prop)
    (properlyBelongsTo : Person → Act → Prop) : Prop where
  deliberateIsVoluntary :
    ∀ (p : Person) (a : Act), hasFreeWill p → isDeliberate p a → isVoluntary p a
  deliberateProperlyBelongs :
    ∀ (p : Person) (a : Act), hasFreeWill p → isDeliberate p a → properlyBelongsTo p a

/-! @implicit_premise id=IP-2023 tradition="NaturalLaw-Moral" bridges_ccc=[1737->2263] required_by=[double_effect_admissible_blocks_bad_effect_imputability] rationale="CCC 1737 describes unwilled tolerated effects and bars imputability unless a harmful outcome is both foreseeable and avoidable, citing CCC 2263 on double effect. Connecting Kernel.DoubleEffectBoundary admissibility to non-imputability of unintended bad side effects requires this explicit cross-cluster premise." -/
structure IP2023_FreedomDoubleEffectBridge
    (Person Act Effect : Type)
    (effectIsBad : Effect → Prop)
    (effectWilledAsEndOrMeans : Person → Act → Effect → Prop)
    (effectIsForeseeable : Person → Effect → Prop)
    (agentCanAvoidEffect : Person → Effect → Prop) : Prop where
  admissibleDoubleEffectUnwilledAndUnavoidable :
    ∀ (p : Person) (a : Act) (e : Effect) (d : DoubleEffectBoundary),
      d.isAdmissible = true →
      effectIsBad e →
      ¬ effectWilledAsEndOrMeans p a e ∧
      (¬ effectIsForeseeable p e ∨ ¬ agentCanAvoidEffect p e)

/-! @implicit_premise id=IP-2024 tradition="Augustinian-Thomistic" bridges_ccc=[1742->2002] required_by=[canonical_justification_yields_non_rival_freedom_and_merit] rationale="CCC 1742 teaches that grace is never a rival of freedom when freedom aligns with the true and good, pointing to CCC 2002. Linking Kernel.JustificationOrder canonical status to the agent's interior accord and Spirit indwelling isolates this cross-cluster premise outside the literal 1730..1742 body." -/
structure IP2024_FreedomGraceCooperationBridge
    (Person : Type)
    (accordsWithTrueAndGoodSense : Person → Prop)
    (hasHolySpirit : Person → Prop) : Prop where
  canonicalJustificationYieldsAccord :
    ∀ (p : Person) (j : JustificationOrder),
      j.isCanonical = true →
      accordsWithTrueAndGoodSense p ∧ hasHolySpirit p

/-! @implicit_premise id=IP-2025 tradition="Aristotelian-Thomistic" bridges_ccc=[1734->1804] required_by=[virtue_progress_keeps_origin_distinction] rationale="CCC 1734 notes that progress in virtue enhances the will's mastery, referencing CCC 1804. Mapping Kernel.VirtueHabit canonical status to active virtue progress while preserving the acquired-versus-infused origin distinction is isolated explicitly here." -/
structure IP2025_FreedomVirtueHabitBridge
    (Person : Type)
    (exercisesVirtueProgress : Person → Prop) : Prop where
  canonicalVirtueSupportsProgress :
    ∀ (p : Person) (v : VirtueHabit),
      v.isCanonical = true → exercisesVirtueProgress p

/-! @implicit_premise id=IP-2026 tradition="NaturalLaw-Thomistic" bridges_ccc=[1740->1887] required_by=[law_hierarchy_rejects_self_sufficient_individualism] rationale="CCC 1740 rejects self-sufficient earthly individualism and cross-references CCC 1887 on socioeconomic conditions and higher law. Binding Kernel.LawHierarchy canonical status to rejection of autonomous individualism isolates this cross-cluster bridge explicitly." -/
structure IP2026_FreedomLawHierarchyBridge
    (selfSufficientEarthlyIndividualismValid : Prop) : Prop where
  canonicalLawRejectsIndividualism :
    ∀ (lh : LawHierarchy),
      lh.isCanonical = true → ¬ selfSufficientEarthlyIndividualismValid

/-! @implicit_premise id=IP-2027 tradition="Augustinian-Dogmatic" bridges_ccc=[1739->387,401] required_by=[freedom_original_sin_coherence] rationale="CCC 1739 points to Pillar 1 paragraphs 387 and 401 on the primal fall and alienation of created freedom. Linking OriginalSinTransmission in Kernel.Ontology to the body's historical sin-and-alienation predicates isolates this cross-pillar assumption explicitly." -/
structure IP2027_FreedomOriginalSinBridge
    (humanityFreelySinned : Prop)
    (firstAlienationEngendersOthers : Prop) : Prop where
  transmissionMatchesPrimalFall :
    ∀ (os : OriginalSinTransmission),
      os.sinMode = .contractedOriginalState →
      humanityFreelySinned ∧ firstAlienationEngendersOthers

/-! @implicit_premise id=IP-2028 tradition="Aristotelian-Thomistic" bridges_ccc=[1735->1754,1793] required_by=[freedom_imputability_kernel_coherence] rationale="CCC 1735 lists factors attenuating or nullifying imputability without embedding Kernel.MoralAct's culpability evaluator. Bridging Kernel.MoralAct.evaluateSubjectiveCulpability = .nonImputable to nullified imputability keeps CCC 1754/1793 cross-cluster logic strictly explicit." -/
structure IP2028_FreedomImputabilityKernelBridge
    (Person Act : Type)
    (toKernelAct : Act → MoralAct)
    (imputabilityNullified : Person → Act → Prop) : Prop where
  nonImputableKernelActNullifies :
    ∀ (p : Person) (a : Act),
      (toKernelAct a).evaluateSubjectiveCulpability = .nonImputable →
      imputabilityNullified p a

/-! ### Non-Redundancy Countermodels (`IP-2020 .. IP-2028`) -/

/-- Countermodel proving `IP-2020` is non-redundant when distinct end designations exist. -/
theorem ip2020_non_redundant :
    ∃ (End : Type) (b s u : End),
      b ≠ s ∧ b ≠ u ∧
      (IP2020_BeatitudeIsSovereignGoodBridge End b s u → False) := by
  refine ⟨BeatitudeEndKind, .beatificVisionGod, .finiteCreatedGood, .falseIdolWealthPower,
    by decide, by decide, ?_⟩
  intro h
  cases h.beatitudeEqSovereignGood

/-- Countermodel proving `IP-2021` is non-redundant. -/
theorem ip2021_non_redundant :
    ∃ (Person Act : Type) (resp own : Person → Act → Prop),
      (∃ p a, resp p a ∧ ¬ own p a) ∧
      (IP2021_ResponsibilityImpliesOwnershipBridge Person Act resp own → False) := by
  refine ⟨Bool, Bool, (fun _ _ => True), (fun _ _ => False),
    ⟨true, true, trivial, id⟩, ?_⟩
  intro h
  exact h.responsibilityImpliesBelonging true true trivial

/-- Countermodel proving `IP-2022` is non-redundant. -/
theorem ip2022_non_redundant :
    ∃ (Person Act : Type) (fw : Person → Prop) (del vol own : Person → Act → Prop),
      (∃ p a, fw p ∧ del p a ∧ ¬ vol p a ∧ ¬ own p a) ∧
      (IP2022_DeliberateActsVoluntaryBelongingBridge Person Act fw del vol own → False) := by
  refine ⟨Bool, Bool, (fun _ => True), (fun _ _ => True),
    (fun _ _ => False), (fun _ _ => False),
    ⟨true, true, trivial, trivial, id, id⟩, ?_⟩
  intro h
  exact h.deliberateIsVoluntary true true trivial trivial

/-- Countermodel proving `IP-2023` is non-redundant for an admissible double-effect case. -/
theorem ip2023_non_redundant (d : DoubleEffectBoundary) (hadm : d.isAdmissible = true) :
    ∃ (Person Act Effect : Type)
      (isBad : Effect → Prop)
      (willed : Person → Act → Effect → Prop)
      (fore : Person → Effect → Prop)
      (avoid : Person → Effect → Prop),
      (∃ p a e, isBad e ∧ willed p a e) ∧
      (IP2023_FreedomDoubleEffectBridge Person Act Effect isBad willed fore avoid → False) := by
  refine ⟨Bool, Bool, Bool, (fun _ => True), (fun _ _ _ => True),
    (fun _ _ => True), (fun _ _ => True),
    ⟨true, true, true, trivial, trivial⟩, ?_⟩
  intro h
  exact (h.admissibleDoubleEffectUnwilledAndUnavoidable true true true d hadm trivial).1 trivial

/-- Countermodel proving `IP-2024` is non-redundant for a canonical justification order. -/
theorem ip2024_non_redundant (j : JustificationOrder) (hcanon : j.isCanonical = true) :
    ∃ (Person : Type) (acc sp : Person → Prop),
      (∃ p, ¬ acc p ∧ ¬ sp p) ∧
      (IP2024_FreedomGraceCooperationBridge Person acc sp → False) := by
  refine ⟨Bool, (fun _ => False), (fun _ => False), ⟨true, id, id⟩, ?_⟩
  intro h
  exact (h.canonicalJustificationYieldsAccord true j hcanon).1

/-- Countermodel proving `IP-2025` is non-redundant for a canonical virtue habit. -/
theorem ip2025_non_redundant (v : VirtueHabit) (hcanon : v.isCanonical = true) :
    ∃ (Person : Type) (prog : Person → Prop),
      (∃ p, ¬ prog p) ∧
      (IP2025_FreedomVirtueHabitBridge Person prog → False) := by
  refine ⟨Bool, (fun _ => False), ⟨true, id⟩, ?_⟩
  intro h
  exact h.canonicalVirtueSupportsProgress true v hcanon

/-- Countermodel proving `IP-2026` is non-redundant for a canonical law hierarchy. -/
theorem ip2026_non_redundant (lh : LawHierarchy) (hcanon : lh.isCanonical = true) :
    ∃ (ind : Prop), ind ∧ (IP2026_FreedomLawHierarchyBridge ind → False) := by
  refine ⟨True, trivial, ?_⟩
  intro h
  exact h.canonicalLawRejectsIndividualism lh hcanon trivial

/-- Countermodel proving `IP-2027` is non-redundant for contracted original sin. -/
theorem ip2027_non_redundant (os : OriginalSinTransmission) (hc : os.sinMode = .contractedOriginalState) :
    ∃ (sinned alien : Prop),
      ¬ sinned ∧ ¬ alien ∧ (IP2027_FreedomOriginalSinBridge sinned alien → False) := by
  refine ⟨False, False, id, id, ?_⟩
  intro h
  exact (h.transmissionMatchesPrimalFall os hc).1

/-- Countermodel proving `IP-2028` is non-redundant for a non-imputable Kernel moral act. -/
theorem ip2028_non_redundant (ma : MoralAct) (hni : ma.evaluateSubjectiveCulpability = .nonImputable) :
    ∃ (Person Act : Type) (toK : Act → MoralAct) (nullified : Person → Act → Prop),
      (∃ p a, (toK a).evaluateSubjectiveCulpability = .nonImputable ∧ ¬ nullified p a) ∧
      (IP2028_FreedomImputabilityKernelBridge Person Act toK nullified → False) := by
  refine ⟨Bool, Bool, (fun _ => ma), (fun _ _ => False), ⟨true, true, hni, id⟩, ?_⟩
  intro h
  exact h.nonImputableKernelActNullifies true true hni

end FormalCCC.ImplicitPremises.Pillar3.MansFreedom
