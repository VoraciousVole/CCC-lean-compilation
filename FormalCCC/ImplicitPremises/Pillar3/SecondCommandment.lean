import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral

/-!
Catalog of unstated deontic, sacramental, natural-law, and cross-register bridge
premises (`IP-2300 .. IP-2305`, reserved block `2300..2319`) isolated during
independent Stage 2 adjudication of Cluster `P3_18_SecondCommandment`
(`CCC 2142..2159 -> 2160..2167`, `inBriefBlock_62` / `B62`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a
global `axiom` or `opaque` postulate), paired with a constructive non-redundancy
countermodel theorem showing that omitting the bridge leaves its *In Brief*
target unprovable even when every literal Body assertion holds.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.SecondCommandment

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2300 tradition="Moral-Ontological" bridges_ccc=[2142,2143,2149->2161] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2161,body_entails_secondCommandment_inBrief] rationale="Body 2142 prescribes respect for the Lord's name under the virtue of religion and 2149 invokes divine holiness in guarding against misuse; summary 2161 states as a standalone doctrinal predicate that the name of the Lord is holy." -/
structure IP2300_RespectImpliesHolinessBridge
    (enjoinsRespectForDivineName : Prop)
    (holinessRequiresVeneration : Prop)
    (lordNameIsHolySummary : Prop) : Prop where
  respectAndVenerationAffirmHoliness :
    enjoinsRespectForDivineName →
    holinessRequiresVeneration →
    lordNameIsHolySummary

/-! @implicit_premise id=IP-2301 tradition="Moral-Casuistic" bridges_ccc=[2146,2148->2162] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2162,body_entails_secondCommandment_inBrief] rationale="Body 2146 forbids improper use of God, Jesus Christ, the Virgin Mary, and the saints, while 2148 defines blasphemy against God, Jesus, Church, saints, and sacred things without naming Mary explicitly; summary 2162 unifies all four personal holy names under offensive-use blasphemy." -/
structure IP2301_BlasphemyUnifiedOffensiveUseBridge
    (improperUseProtectsFourNames : Prop)
    (blasphemyDefinesGraveOffense : Prop)
    (blasphemyUnifiedFourNamesSummary : Prop) : Prop where
  unifyImproperUseAndBlasphemyTargets :
    improperUseProtectsFourNames →
    blasphemyDefinesGraveOffense →
    blasphemyUnifiedFourNamesSummary

/-! @implicit_premise id=IP-2302 tradition="Covenantal-Moral" bridges_ccc=[2147,2152->2163] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2163,body_entails_secondCommandment_inBrief] rationale="Body 2152 characterizes perjury as gravely disrespecting the Lord of all speech and 2147 connects promises invoking God to divine fidelity; summary 2163 synthesizes both to portray perjury directly as a grave offense against the Lord who always keeps his promises." -/
structure IP2302_PerjuryAgainstFaithfulLordBridge
    (promiseEngagesDivineFidelity : Prop)
    (perjuryGraveDisrespectOfLordOfSpeech : Prop)
    (perjuryGraveAgainstFaithfulLordSummary : Prop) : Prop where
  perjuryOffendsDivineFidelity :
    promiseEngagesDivineFidelity →
    perjuryGraveDisrespectOfLordOfSpeech →
    perjuryGraveAgainstFaithfulLordSummary

/-! @implicit_premise id=IP-2303 tradition="Ignatian-NaturalLaw" bridges_ccc=[2150,2154->2164] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2164,body_entails_secondCommandment_inBrief] rationale="Body 2150..2154 govern oaths invoking God directly under truth, judgment, justice, grave reason, and reverence; summary 2164 extends the same three-part licitness rule uniformly to swearing by any creature." -/
structure IP2303_CreatorOrCreatureOathUniformityBridge
    (divineOathRequiresTruthNecessityReverence : Prop)
    (creatorOrCreatureOathUniformSummary : Prop) : Prop where
  extendOathConditionsToCreatures :
    divineOathRequiresTruthNecessityReverence →
    creatorOrCreatureOathUniformSummary

/-! @implicit_premise id=IP-2304 tradition="Canonical-Sacramental" bridges_ccc=[2156->2165] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2165,body_entails_secondCommandment_inBrief] rationale="Body 2156 states negatively that parents, sponsors, and the pastor prevent names alien to Christian sentiment, whereas summary 2165 states positively that parents, godparents, and the pastor ensure a Christian name is bestowed." -/
structure IP2304_NonForeignNameIsChristianNameBridge
    (preventsForeignToChristianName : Prop)
    (ensuresPositiveChristianNameSummary : Prop) : Prop where
  negativeExclusionYieldsPositiveChristianName :
    preventsForeignToChristianName →
    ensuresPositiveChristianNameSummary

/-! @implicit_premise id=IP-2305 tradition="CrossRegister-Pastoral" bridges_ccc=[2156,2157->2166] required_by=[SecondCommandmentInBriefPredicates,body_entails_inBrief2166,body_entails_secondCommandment_inBrief] rationale="Links the sacramental Trinitarian formula (R2_SACRAMENTAL 2156) and the pastoral Sign of the Cross practice (R4_PASTORAL 2157) to the B62 summary formula framing Christian prayer and activity (2166)." -/
structure IP2305_SignOfCrossFormulaCrossRegisterBridge
    (baptismUsesTrinitarianFormula : Prop)
    (dailySignOfCrossAnchored : Prop)
    (summarySignOfCrossFraming : Prop) : Prop where
  promoteSignOfCrossToSummary :
    baptismUsesTrinitarianFormula →
    dailySignOfCrossAnchored →
    summarySignOfCrossFraming

/-! ### Non-Redundancy Countermodels (`IP-2300 .. IP-2305`) -/

/-- Countermodel proving `IP-2300` is non-redundant relative to Body `2142, 2143, 2149`. -/
theorem ip2300_non_redundant :
    ∃ (resp ven holy : Prop),
      resp ∧ ven ∧ ¬ holy ∧
      ¬ IP2300_RespectImpliesHolinessBridge resp ven holy := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.respectAndVenerationAffirmHoliness trivial trivial

/-- Countermodel proving `IP-2301` is non-redundant relative to Body `2146, 2148`. -/
theorem ip2301_non_redundant :
    ∃ (four blas unified : Prop),
      four ∧ blas ∧ ¬ unified ∧
      ¬ IP2301_BlasphemyUnifiedOffensiveUseBridge four blas unified := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.unifyImproperUseAndBlasphemyTargets trivial trivial

/-- Countermodel proving `IP-2302` is non-redundant relative to Body `2147, 2152`. -/
theorem ip2302_non_redundant :
    ∃ (fid disp sum : Prop),
      fid ∧ disp ∧ ¬ sum ∧
      ¬ IP2302_PerjuryAgainstFaithfulLordBridge fid disp sum := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.perjuryOffendsDivineFidelity trivial trivial

/-- Countermodel proving `IP-2303` is non-redundant relative to Body `2150, 2154`. -/
theorem ip2303_non_redundant :
    ∃ (divOath unifOath : Prop),
      divOath ∧ ¬ unifOath ∧
      ¬ IP2303_CreatorOrCreatureOathUniformityBridge divOath unifOath := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.extendOathConditionsToCreatures trivial

/-- Countermodel proving `IP-2304` is non-redundant relative to Body `2156`. -/
theorem ip2304_non_redundant :
    ∃ (neg pos : Prop),
      neg ∧ ¬ pos ∧
      ¬ IP2304_NonForeignNameIsChristianNameBridge neg pos := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.negativeExclusionYieldsPositiveChristianName trivial

/-- Countermodel proving `IP-2305` is non-redundant relative to Body `2156, 2157`. -/
theorem ip2305_non_redundant :
    ∃ (trin sign sum : Prop),
      trin ∧ sign ∧ ¬ sum ∧
      ¬ IP2305_SignOfCrossFormulaCrossRegisterBridge trin sign sum := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.promoteSignOfCrossToSummary trivial trivial

end FormalCCC.ImplicitPremises.Pillar3.SecondCommandment
