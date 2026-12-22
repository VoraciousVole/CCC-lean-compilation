import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral

/-!
Catalog of unstated biblical-deontic, liturgical-typological, canonical, and
social-teaching bridge premises (`IP-2320 .. IP-2324`, reserved block
`2320..2339`) isolated during independent Stage 2 adjudication of Cluster
`P3_19_ThirdCommandment` (`CCC 2168..2188 -> 2189..2195`,
`inBriefBlock_63` / `B63`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a
global `axiom` or `opaque` postulate), paired with a constructive non-redundancy
countermodel theorem proving that omitting the bridge leaves its *In Brief*
target unprovable even when every literal Body assertion holds.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2320 tradition="Biblical-Deontic" bridges_ccc=[2168->2189] required_by=[ThirdCommandmentInBriefPredicates,body_entails_inBrief2189,body_entails_thirdCommandment_inBrief] rationale="Body 2168 recalls Sabbath holiness and seventh-day solemn rest without quoting the Deuteronomic observance command; summary 2189 adds the explicit imperative to observe and keep the Sabbath holy (also echoed in pastoral anchor 2170)." -/
structure IP2320_HolinessRecallToObserveImperativeBridge
    (recallsSabbathHoliness : Prop)
    (seventhDaySolemnRest : Prop)
    (explicitObserveImperative : Prop) : Prop where
  holinessRecallEntailsObserveImperative :
    recallsSabbathHoliness →
    seventhDaySolemnRest →
    explicitObserveImperative

/-! @implicit_premise id=IP-2321 tradition="Liturgical-Typological" bridges_ccc=[2175,2176->2190] required_by=[ThirdCommandmentInBriefPredicates,body_entails_inBrief2190,body_entails_thirdCommandment_inBrief] rationale="Body 2175 states Sunday replaces the ceremonial observance of the Sabbath while 2176 affirms continuity of the moral worship command; summary 2190 compresses both into unqualified replacement phrasing without losing moral continuity." -/
structure IP2321_CeremonialReplacementSummaryBridge
    (ceremonialObservanceReplaced : Prop)
    (fulfillsMoralWorshipCommand : Prop)
    (unqualifiedReplacementSummary : Prop) : Prop where
  abbreviateReplacementWithoutAbrogatingMoral :
    ceremonialObservanceReplaced →
    fulfillsMoralWorshipCommand →
    unqualifiedReplacementSummary

/-! @implicit_premise id=IP-2322 tradition="Canonical" bridges_ccc=[2185->2193] required_by=[ThirdCommandmentInBriefPredicates,body_entails_inBrief2193,body_entails_thirdCommandment_inBrief] rationale="Body 2185 forbids work and activities impeding divine worship, joy, mercy, or relaxation; summary 2193 cites CIC can. 1247 explicitly naming commercial business concerns as excluded hindering affairs." -/
structure IP2322_BusinessConcernsAsHinderingWorkBridge
    (refrainFromHinderingWork : Prop)
    (refrainFromBusinessConcernsByName : Prop) : Prop where
  classifyBusinessConcernsAsHindering :
    refrainFromHinderingWork →
    refrainFromBusinessConcernsByName

/-! @implicit_premise id=IP-2323 tradition="SocialTeaching" bridges_ccc=[2184,2187->2194] required_by=[ThirdCommandmentInBriefPredicates,body_entails_inBrief2194,body_entails_thirdCommandment_inBrief] rationale="Body 2184 teaches Sunday helps everyone enjoy adequate rest and 2187 charges authorities and employers to protect rest; summary 2194 (GS 67 §3) expresses this as helping all be allowed sufficient rest and leisure." -/
structure IP2323_RestHelpingToAllowanceGuaranteeBridge
    (helpsEnjoyRestAllDimensions : Prop)
    (authoritiesEnsureRestAndWorship : Prop)
    (allowedSufficientRestSummary : Prop) : Prop where
  enablingHelpAndDutyYieldAllowance :
    helpsEnjoyRestAllDimensions →
    authoritiesEnsureRestAndWorship →
    allowedSufficientRestSummary

/-! @implicit_premise id=IP-2324 tradition="Symbolic-Ontological" bridges_ccc=[2169->2190] required_by=[ThirdCommandmentInBriefPredicates,body_entails_inBrief2190,body_entails_thirdCommandment_inBrief] rationale="Body 2169 recounts God's six-day creation and blessed seventh-day rest; summary 2190 explicitly interprets the Sabbath institution as symbolically representing the completion of the first creation." -/
structure IP2324_SeventhDayRestRepresentsCompletionBridge
    (sixDayCreationAndSeventhRest : Prop)
    (godBlessedSeventhDay : Prop)
    (sabbathRepresentsFirstCreationCompletion : Prop) : Prop where
  divineRestSignifiesCreationCompletion :
    sixDayCreationAndSeventhRest →
    godBlessedSeventhDay →
    sabbathRepresentsFirstCreationCompletion

/-! ### Non-Redundancy Countermodels (`IP-2320 .. IP-2324`) -/

/-- Countermodel proving `IP-2320` is non-redundant relative to Body `2168`. -/
theorem ip2320_non_redundant :
    ∃ (rec rest imp : Prop),
      rec ∧ rest ∧ ¬ imp ∧
      ¬ IP2320_HolinessRecallToObserveImperativeBridge rec rest imp := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.holinessRecallEntailsObserveImperative trivial trivial

/-- Countermodel proving `IP-2321` is non-redundant relative to Body `2175, 2176`. -/
theorem ip2321_non_redundant :
    ∃ (cer mor unq : Prop),
      cer ∧ mor ∧ ¬ unq ∧
      ¬ IP2321_CeremonialReplacementSummaryBridge cer mor unq := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.abbreviateReplacementWithoutAbrogatingMoral trivial trivial

/-- Countermodel proving `IP-2322` is non-redundant relative to Body `2185`. -/
theorem ip2322_non_redundant :
    ∃ (hind biz : Prop),
      hind ∧ ¬ biz ∧
      ¬ IP2322_BusinessConcernsAsHinderingWorkBridge hind biz := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.classifyBusinessConcernsAsHindering trivial

/-- Countermodel proving `IP-2323` is non-redundant relative to Body `2184, 2187`. -/
theorem ip2323_non_redundant :
    ∃ (hlp auth allow : Prop),
      hlp ∧ auth ∧ ¬ allow ∧
      ¬ IP2323_RestHelpingToAllowanceGuaranteeBridge hlp auth allow := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.enablingHelpAndDutyYieldAllowance trivial trivial

/-- Countermodel proving `IP-2324` is non-redundant relative to Body `2169`. -/
theorem ip2324_non_redundant :
    ∃ (six blessed rep : Prop),
      six ∧ blessed ∧ ¬ rep ∧
      ¬ IP2324_SeventhDayRestRepresentsCompletionBridge six blessed rep := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.divineRestSignifiesCreationCompletion trivial trivial

end FormalCCC.ImplicitPremises.Pillar3.ThirdCommandment
