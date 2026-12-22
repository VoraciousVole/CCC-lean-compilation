import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.Sin
import FormalCCC.BlindB.Pillar3.Sin
import FormalCCC.ImplicitPremises.Pillar3.Sin

/-!
Adjudicated canonical formalization of Pillar 3 Cluster `P3_09_Sin`
(`CCC 1846..1876`, Tier 1, `inBriefBlock_53` / `B53`):
- Reconciles `FormalCCC.BlindA.Pillar3.Sin` and `FormalCCC.BlindB.Pillar3.Sin`
  with explicit constructor bijections for expression modes (`4`), wronged-party
  tiers (`2`), capital sins (`7`), crying sins (`5`), and cooperation modes (`4`).
- Covers all `31 / 31` paragraphs (`1846..1869` body + `1870..1876` *In Brief*;
  `2 R1_ONTOLOGY, 0 R2_SACRAMENTAL, 27 R3_DEONTIC, 2 R4_PASTORAL`), anchoring
  `1846` and `1870` non-vacuously via `Kernel.PastoralAnchor`,
  `Kernel.LiturgicalPrayerAnchor`, and `MercyPastoralBridge`.
- Separates unconstrained `CanonicalSinModel` (exposing `sinGravity`, `Person`,
  `personHasSanctifyingGrace`, `Act`, `toKernelAct` for exact `= rfl` alignment
  with `Ω₀`) from `CanonicalSinBody : Prop` so every Stage 3 mutant is
  counterfeit-satisfiable without `Body`.
- Isolates all *In Brief* `B53` background bridges as explicit `IP-2120 .. IP-2123`
  from `FormalCCC.ImplicitPremises.Pillar3.Sin`.
-/

namespace FormalCCC.Adjudicated.Pillar3.Sin

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.Sin

abbrev BA_Mode := FormalCCC.BlindA.Pillar3.Sin.SinExpressionMode
abbrev BB_Mode := FormalCCC.BlindB.Pillar3.Sin.SinExpressionMode
abbrev BA_Wronged := FormalCCC.BlindA.Pillar3.Sin.WrongedPartyTier
abbrev BB_Wronged := FormalCCC.BlindB.Pillar3.Sin.WrongedPartyKind
abbrev BA_Capital := FormalCCC.BlindA.Pillar3.Sin.CapitalSin
abbrev BB_Capital := FormalCCC.BlindB.Pillar3.Sin.CapitalSin
abbrev BA_Crying := FormalCCC.BlindA.Pillar3.Sin.CryingSinKind
abbrev BB_Crying := FormalCCC.BlindB.Pillar3.Sin.SinCryingToHeaven
abbrev BA_Coop := FormalCCC.BlindA.Pillar3.Sin.CooperationMode
abbrev BB_Coop := FormalCCC.BlindB.Pillar3.Sin.CooperationInSinMode

open FormalCCC.BlindA.Pillar3.Sin
  (MercyPastoralBridge verifiedMercyPastoralBridge SinClassificationAxis
   SinRecipient MoralDispositionOrigin KnowledgePosture ImputabilityModifier
   SinActProfile isVenialByDefinition venial_iff_light_or_missing_condition
   augmentsVoluntariness mayMitigateImputability)
open FormalCCC.BlindB.Pillar3.Sin
  (MercyReceptionState MercyReceptionRules
   GraceConvictionProfile GraceConvictionInvariant
   SinDefinitionProfile isCanonicalSinDefinition
   SinTheologicalDimension isTheologicalOffense
   PassionSinManifestation PassionMercyParadox PassionMercyRules
   PaulineSinCategory PaulineVarietyProfile PaulineVarietyInvariant
   SinTargetRelation SinSpiritCarnalAxis SinTaxonomyEntry SinTaxonomyInvariant
   GravityDistinctionBasis GravityBasisEstablished
   CharityImpactEffect CharityImpactInvariant
   ObjectCharityCompatibility ObjectCharityRules
   GraveMatterSpec victimAggravationBonus effectiveGravityScore
   KnowledgeConsentProfile KnowledgeConsentRules
   ImputabilityFactors ImputabilityRules
   MortalConsequenceState MortalConsequenceRules
   VenialEffectsProfile VenialEffectsRules
   MercyVsImpenitenceState MercyVsImpenitenceRules
   ViceProliferationState ViceProliferationRules
   allCapitalSins seven_capital_sins_complete
   allSinsCryingToHeaven five_sins_crying_to_heaven_complete
   SinCooperationAssessment isCulpableCooperator
   SocialSinStructure SocialSinInvariant
   venial_iff_light_matter_or_incomplete_mortal_conditions)

/-! ## Section 1: Block `B53` Alignment & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Verified cluster descriptor for `P3_09_Sin` (`CCC 1846..1876`).
-/
def adjClusterRef_P3_09 : ClusterRef :=
  { clusterId := "P3_09_Sin"
    pillar := 3
    startId := 1846
    endId := 1876
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Ordered slice of all `31` structural nodes (`CCC 1846..1876`) inside `p3Chunk03`
(offsets `5..35`).
-/
def adjSinNodes : List ParagraphNode :=
  (p3Chunk03.drop 5).take 31

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1872 span=0..86 register=R3_DEONTIC
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
@provenance ccc_id=1875 span=0..103 register=R3_DEONTIC
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Verifies `inBriefBlock_53` (`B53`), exact `31`-node IDs (`1846..1876`), and primary
register totals (`2 R1_ONTOLOGY, 0 R2_SACRAMENTAL, 27 R3_DEONTIC, 2 R4_PASTORAL`).
-/
theorem adjudicated_inBriefBlock_B53_aligned :
    adjClusterRef_P3_09.isValid = true ∧
    inBriefBlock_53.blockId = "B53" ∧
    inBriefBlock_53.pillar = 3 ∧
    blockValid inBriefBlock_53 = true ∧
    inBriefBlock_53.isCrossArticle = false ∧
    inBriefBlock_53.bodyIds = List.range' 1846 24 ∧
    inBriefBlock_53.inBriefIds = List.range' 1870 7 ∧
    adjSinNodes.length = 31 ∧
    adjSinNodes.map (·.cccId) = List.range' 1846 31 ∧
    adjSinNodes.all nodeValid = true ∧
    adjSinNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjSinNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjSinNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 27 ∧
    adjSinNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 := by
  decide

/-- @provenance ccc_id=1846 span=0..338 register=R4_PASTORAL -/
def adjNode1846 : ParagraphNode := p3Chunk03[5]'(by decide)

/-- @provenance ccc_id=1870 span=0..89 register=R4_PASTORAL -/
def adjNode1870 : ParagraphNode := p3Chunk03[29]'(by decide)

/-- @provenance ccc_id=1846 span=0..338 register=R4_PASTORAL -/
def adjPastoralAnchor_1846 : PastoralAnchor :=
  { node := adjNode1846
    span := { cccId := 1846, spanStart := 0, spanEnd := 338, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1846 span=0..338 register=R4_PASTORAL -/
def adjPrayerAnchor_1846 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1846
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1870 span=0..89 register=R4_PASTORAL -/
def adjPastoralAnchor_1870 : PastoralAnchor :=
  { node := adjNode1870
    span := { cccId := 1870, spanStart := 0, spanEnd := 89, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=1870 span=0..89 register=R4_PASTORAL -/
def adjPrayerAnchor_1870 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1870
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- Verified list of both `R4_PASTORAL` anchors in `P3_09_Sin`. -/
def adjPastoralAnchors_P3_09 : List PastoralAnchor :=
  [adjPastoralAnchor_1846, adjPastoralAnchor_1870]

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Verifies exact IDs, span bounds, cross-references, and membership for both pastoral anchors.
-/
theorem adjPastoralAnchors_P3_09_verified :
    adjPastoralAnchors_P3_09.length = 2 ∧
    adjPastoralAnchors_P3_09.map (fun pa => pa.node.cccId) = [1846, 1870] ∧
    adjPastoralAnchor_1846.node.marginCrossRefs = [1365, 430] ∧
    verifiedMercyPastoralBridge.openingAnchor.node.cccId = 1846 ∧
    verifiedMercyPastoralBridge.epigraphAnchor.node.cccId = 1870 ∧
    (∀ pa ∈ adjPastoralAnchors_P3_09,
      pa.node ∈ adjSinNodes ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.span.cccId = pa.node.cccId) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hnod : pa.node ∈ adjSinNodes := by
    simp only [adjPastoralAnchors_P3_09, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact List.mem_of_getElem? (l := adjSinNodes) (i := 0) rfl
    · exact List.mem_of_getElem? (l := adjSinNodes) (i := 24) rfl
  exact ⟨hnod, pa.span_bounded.1, pa.span_bounded.2, pa.matches_node_id⟩

/-! ## Section 2: Dual-Blind Constructor Bijections (`BlindA ↔ BlindB`) -/

/-- @provenance ccc_id=1849 span=0..309 register=R3_DEONTIC -/
def modeAtoB : BA_Mode → BB_Mode
  | .thoughtOrDesire => .desire
  | .utterance => .utterance
  | .deed => .deed
  | .omission => .omission

/-- @provenance ccc_id=1849 span=0..309 register=R3_DEONTIC -/
def modeBtoA : BB_Mode → BA_Mode
  | .desire => .thoughtOrDesire
  | .utterance => .utterance
  | .deed => .deed
  | .omission => .omission

/-- Exact bijection reconciling sin expression modes across `BlindA` and `BlindB`. -/
theorem sinExpressionMode_equiv :
    (∀ m : BA_Mode, modeBtoA (modeAtoB m) = m) ∧
    (∀ m : BB_Mode, modeAtoB (modeBtoA m) = m) := by
  constructor <;> intro m <;> cases m <;> rfl

/-- @provenance ccc_id=1858 span=0..440 register=R3_DEONTIC -/
def wrongedAtoB : BA_Wronged → BB_Wronged
  | .stranger => .stranger
  | .parentOrFilial => .parentOrKin

/-- @provenance ccc_id=1858 span=0..440 register=R3_DEONTIC -/
def wrongedBtoA : BB_Wronged → BA_Wronged
  | .stranger => .stranger
  | .parentOrKin => .parentOrFilial

/-- Exact bijection reconciling wronged-party tiers across `BlindA` and `BlindB`. -/
theorem wrongedParty_equiv :
    (∀ w : BA_Wronged, wrongedBtoA (wrongedAtoB w) = w) ∧
    (∀ w : BB_Wronged, wrongedAtoB (wrongedBtoA w) = w) := by
  constructor <;> intro w <;> cases w <;> rfl

/-- @provenance ccc_id=1866 span=0..347 register=R3_DEONTIC -/
def capitalAtoB : BA_Capital → BB_Capital
  | .pride => .pride
  | .avarice => .avarice
  | .envy => .envy
  | .wrath => .wrath
  | .lust => .lust
  | .gluttony => .gluttony
  | .slothAcedia => .slothAcedia

/-- @provenance ccc_id=1866 span=0..347 register=R3_DEONTIC -/
def capitalBtoA : BB_Capital → BA_Capital
  | .pride => .pride
  | .avarice => .avarice
  | .envy => .envy
  | .wrath => .wrath
  | .lust => .lust
  | .gluttony => .gluttony
  | .slothAcedia => .slothAcedia

/-- Exact bijection reconciling the seven capital sins across `BlindA` and `BlindB`. -/
theorem capitalSin_equiv :
    (∀ c : BA_Capital, capitalBtoA (capitalAtoB c) = c) ∧
    (∀ c : BB_Capital, capitalAtoB (capitalBtoA c) = c) := by
  constructor <;> intro c <;> cases c <;> rfl

/-- @provenance ccc_id=1867 span=0..251 register=R3_DEONTIC -/
def cryingAtoB : BA_Crying → BB_Crying
  | .willfulMurder => .fratricideBloodOfAbel
  | .sodomy => .sodomiteSin
  | .oppressionOfPeople => .oppressionOfPeoples
  | .oppressionOfVulnerable => .wrongingForeignerWidowOrphan
  | .wageInjustice => .wageInjustice

/-- @provenance ccc_id=1867 span=0..251 register=R3_DEONTIC -/
def cryingBtoA : BB_Crying → BA_Crying
  | .fratricideBloodOfAbel => .willfulMurder
  | .sodomiteSin => .sodomy
  | .oppressionOfPeoples => .oppressionOfPeople
  | .wrongingForeignerWidowOrphan => .oppressionOfVulnerable
  | .wageInjustice => .wageInjustice

/-- Exact bijection reconciling the five crying sins across `BlindA` and `BlindB`. -/
theorem cryingSin_equiv :
    (∀ c : BA_Crying, cryingBtoA (cryingAtoB c) = c) ∧
    (∀ c : BB_Crying, cryingAtoB (cryingBtoA c) = c) := by
  constructor <;> intro c <;> cases c <;> rfl

/-- @provenance ccc_id=1868 span=0..334 register=R3_DEONTIC -/
def coopAtoB : BA_Coop → BB_Coop
  | .directVoluntaryParticipation => .directVoluntaryParticipation
  | .orderingAdvisingPraisingApproving => .orderingAdvisingPraisingOrApproving
  | .failureToDiscloseOrHinderWhenObligated => .omittingRequiredDisclosureOrPrevention
  | .protectingEvildoers => .protectingEvildoers

/-- @provenance ccc_id=1868 span=0..334 register=R3_DEONTIC -/
def coopBtoA : BB_Coop → BA_Coop
  | .directVoluntaryParticipation => .directVoluntaryParticipation
  | .orderingAdvisingPraisingOrApproving => .orderingAdvisingPraisingApproving
  | .omittingRequiredDisclosureOrPrevention => .failureToDiscloseOrHinderWhenObligated
  | .protectingEvildoers => .protectingEvildoers

/-- Exact bijection reconciling the four cooperation modes across `BlindA` and `BlindB`. -/
theorem cooperationMode_equiv :
    (∀ c : BA_Coop, coopBtoA (coopAtoB c) = c) ∧
    (∀ c : BB_Coop, coopAtoB (coopBtoA c) = c) := by
  constructor <;> intro c <;> cases c <;> rfl

/--
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Reconciles `BlindA`'s `isVenialByDefinition` equivalence with `BlindB`'s conditional
disjunction equivalence over `Kernel.classifySinGravity` (`DIV-P3-0902`).
-/
theorem venial_definitions_reconciled (s : SinEvaluationInput)
    (hdef : s.isMoralDefect = true) :
    isVenialByDefinition s = true ↔
      (s.graveMatter = false ∨ s.fullKnowledge = false ∨ s.deliberateConsent = false) := by
  rw [← venial_iff_light_or_missing_condition s]
  exact venial_iff_light_matter_or_incomplete_mortal_conditions s hdef

/-! ## Section 3: Frozen Canonical Model (`CanonicalSinModel`, `Body`) -/

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Unconstrained canonical model for `P3_09_Sin` (`CCC 1846..1876`).
Downstream `Models/Pillar3/Sin.lean` binds `sinGravity`, `Person`,
`personHasSanctifyingGrace`, `Act`, and `toKernelAct` directly to `Ω₀` by `rfl`.
All doctrinal profiles, gravity flags, imputability toggles, and *In Brief* bridge
flags remain unconstrained here and are enforced exclusively inside
`CanonicalSinBody`, guaranteeing 100% counterfeit-satisfiable Stage 3 mutants.
-/
structure CanonicalSinModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  sinGravity : SinGravity
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- Decoupled persons & exemplar acts
  /-- @provenance ccc_id=1855 span=0..269 register=R3_DEONTIC -/
  personInGrace : Person
  personInMortalSin : Person
  personVenialState : Person
  /-- @provenance ccc_id=1857 span=0..183 register=R3_DEONTIC -/
  mortalSinAct : Act
  venialSinAct : Act
  goodAct : Act
  -- CCC 1847..1848: Mercy, confession, & double gift of grace
  /-- @provenance ccc_id=1847 span=0..313 register=R3_DEONTIC -/
  mercyState : MercyReceptionState
  /-- @provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY -/
  convictionProfile : GraceConvictionProfile
  -- CCC 1849..1851: Definition, offense against God, & Passion paradox
  /-- @provenance ccc_id=1849 span=0..309 register=R3_DEONTIC -/
  sinDefinition : SinDefinitionProfile
  /-- @provenance ccc_id=1850 span=0..503 register=R3_DEONTIC -/
  theologicalOffense : SinTheologicalDimension
  /-- @provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY -/
  passionParadox : PassionMercyParadox
  -- CCC 1852..1853: Pauline variety & multi-axis taxonomy
  /-- @provenance ccc_id=1852 span=0..484 register=R3_DEONTIC -/
  paulineVariety : PaulineVarietyProfile
  /-- @provenance ccc_id=1853 span=0..705 register=R3_DEONTIC -/
  taxonomyEntry : SinTaxonomyEntry
  supportedAxes : List SinClassificationAxis
  -- CCC 1854..1864: Gravity basis, mortal/venial profiles, imputability, & impenitence
  /-- @provenance ccc_id=1854 span=0..215 register=R3_DEONTIC -/
  gravityBasis : GravityDistinctionBasis
  /-- @provenance ccc_id=1855 span=0..269 register=R3_DEONTIC -/
  mortalCharityImpact : CharityImpactEffect
  venialCharityImpact : CharityImpactEffect
  /-- @provenance ccc_id=1856 span=0..770 register=R3_DEONTIC -/
  objectCompatibility : ObjectCharityCompatibility
  /-- @provenance ccc_id=1857 span=0..183 register=R3_DEONTIC -/
  mortalProfile : SinActProfile
  venialProfile : SinActProfile
  /-- @provenance ccc_id=1858 span=0..440 register=R3_DEONTIC -/
  graveMatterSpec : GraveMatterSpec
  /-- @provenance ccc_id=1859 span=0..336 register=R3_DEONTIC -/
  knowledgeConsent : KnowledgeConsentProfile
  /-- @provenance ccc_id=1860 span=0..446 register=R3_DEONTIC -/
  imputability : ImputabilityFactors
  maliceMitigatesClaimed : Bool
  /-- @provenance ccc_id=1861 span=0..530 register=R3_DEONTIC -/
  mortalConsequence : MortalConsequenceState
  /-- @provenance ccc_id=1863 span=0..892 register=R3_DEONTIC -/
  venialEffects : VenialEffectsProfile
  /-- @provenance ccc_id=1864 span=0..392 register=R3_DEONTIC -/
  mercyVsImpenitence : MercyVsImpenitenceState
  repentedExcludedClaimed : Bool
  -- CCC 1865..1869: Vice proliferation, capital & crying sins, cooperation, social sin
  /-- @provenance ccc_id=1865 span=0..303 register=R3_DEONTIC -/
  viceProliferation : ViceProliferationState
  /-- @provenance ccc_id=1866 span=0..347 register=R3_DEONTIC -/
  capitalSinList : List BB_Capital
  /-- @provenance ccc_id=1867 span=0..251 register=R3_DEONTIC -/
  cryingSinList : List BB_Crying
  /-- @provenance ccc_id=1868 span=0..334 register=R3_DEONTIC -/
  cooperationSample : SinCooperationAssessment
  omissionAlwaysCulpableClaimed : Bool
  /-- @provenance ccc_id=1869 span=0..384 register=R3_DEONTIC -/
  socialSin : SocialSinStructure
  -- Toggleable B53 bridge flags (unconstrained without Body)
  /-- @provenance ccc_id=1871 span=0..215 register=R3_DEONTIC -/
  augustinianTriadFlag : Bool
  /-- @provenance ccc_id=1873 span=0..120 register=R3_DEONTIC -/
  objectPrimacyFlag : Bool
  /-- @provenance ccc_id=1874 span=0..285 register=R3_DEONTIC -/
  beatitudeRequiresCharityFlag : Bool
  /-- @provenance ccc_id=1876 span=0..94 register=R3_DEONTIC -/
  venialRepetitionEngendersViceFlag : Bool
  -- Non-vacuous R4_PASTORAL anchors (1846, 1870)
  /-- @provenance ccc_id=1846 span=0..338 register=R4_PASTORAL -/
  anchor1846 : LiturgicalPrayerAnchor
  /-- @provenance ccc_id=1870 span=0..89 register=R4_PASTORAL -/
  anchor1870 : LiturgicalPrayerAnchor
  pastoralBridge : MercyPastoralBridge

/--
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Canonical doctrinal body constraints for `P3_09_Sin` (`CCC 1846..1869`
plus pastoral anchors `1846, 1870` and `Ω₀` alignment laws).
-/
structure CanonicalSinBody (M : CanonicalSinModel) : Prop where
  /-- @provenance ccc_id=1855 span=0..269 register=R3_DEONTIC -/
  kernelAndOmegaLaws :
    M.sinGravity.isCanonical = true ∧
    M.personInGrace ≠ M.personInMortalSin ∧
    M.personInGrace ≠ M.personVenialState ∧
    M.personVenialState ≠ M.personInMortalSin ∧
    M.personHasSanctifyingGrace M.personInGrace ∧
    M.personHasSanctifyingGrace M.personVenialState ∧
    ¬ M.personHasSanctifyingGrace M.personInMortalSin ∧
    M.mortalSinAct ≠ M.venialSinAct ∧
    M.mortalSinAct ≠ M.goodAct ∧
    (M.toKernelAct M.mortalSinAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.venialSinAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.goodAct).evaluateObjective = .morallyGood
  /-- @provenance ccc_id=1847 span=0..313 register=R3_DEONTIC -/
  mercyAndConvictionLaws :
    MercyReceptionRules M.mercyState ∧
    M.mercyState.admitsAndConfessesFaults = true ∧
    GraceConvictionInvariant M.convictionProfile
  /-- @provenance ccc_id=1849 span=0..309 register=R3_DEONTIC -/
  natureAndPaschalLaws :
    isCanonicalSinDefinition M.sinDefinition ∧
    (M.sinDefinition.mode = .utterance ∨
     M.sinDefinition.mode = .deed ∨
     M.sinDefinition.mode = .desire) ∧
    isTheologicalOffense M.theologicalOffense ∧
    PassionMercyRules M.passionParadox
  /-- @provenance ccc_id=1852 span=0..484 register=R3_DEONTIC -/
  taxonomyLaws :
    PaulineVarietyInvariant M.paulineVariety ∧
    SinTaxonomyInvariant M.taxonomyEntry ∧
    (∀ ax : SinClassificationAxis, ax ∈ M.supportedAxes)
  /-- @provenance ccc_id=1854 span=0..215 register=R3_DEONTIC -/
  gravityAndImpactLaws :
    GravityBasisEstablished M.gravityBasis ∧
    M.mortalCharityImpact.gravity = .mortal ∧
    CharityImpactInvariant M.mortalCharityImpact ∧
    M.venialCharityImpact.gravity = .venial ∧
    CharityImpactInvariant M.venialCharityImpact ∧
    ObjectCharityRules M.objectCompatibility ∧
    M.objectCompatibility.objectIncompatibleWithCharity = true ∧
    M.mortalProfile.gravity = .mortal ∧
    M.mortalProfile.hasGraveObject = true ∧
    M.venialProfile.gravity = .venial ∧
    M.mortalProfile ≠ M.venialProfile
  /-- @provenance ccc_id=1858 span=0..440 register=R3_DEONTIC -/
  imputabilityAndConsequenceLaws :
    M.graveMatterSpec.isGraveByDecalogue = true ∧
    KnowledgeConsentRules M.knowledgeConsent ∧
    ImputabilityRules M.imputability ∧
    M.maliceMitigatesClaimed = false ∧
    MortalConsequenceRules M.mortalConsequence ∧
    M.mortalConsequence.isRepentedAndForgiven = false ∧
    VenialEffectsRules M.venialEffects ∧
    MercyVsImpenitenceRules M.mercyVsImpenitence ∧
    M.repentedExcludedClaimed = false
  /-- @provenance ccc_id=1865 span=0..303 register=R3_DEONTIC -/
  proliferationAndSocialLaws :
    ViceProliferationRules M.viceProliferation ∧
    M.viceProliferation.repeatedSinActs ≥ 2 ∧
    M.capitalSinList = allCapitalSins ∧
    M.cryingSinList = allSinsCryingToHeaven ∧
    M.omissionAlwaysCulpableClaimed = false ∧
    SocialSinInvariant M.socialSin
  /-- @provenance ccc_id=1871 span=0..215 register=R3_DEONTIC -/
  bridgeFlagLaws :
    M.augustinianTriadFlag = true ∧
    M.objectPrimacyFlag = true ∧
    M.beatitudeRequiresCharityFlag = true ∧
    M.venialRepetitionEngendersViceFlag = true
  /-- @provenance ccc_id=1846 span=0..338 register=R4_PASTORAL -/
  pastoralAnchorLaws :
    M.anchor1846.anchor.node.cccId = 1846 ∧
    M.anchor1870.anchor.node.cccId = 1870 ∧
    M.pastoralBridge.openingAnchor.node.cccId = 1846 ∧
    M.pastoralBridge.epigraphAnchor.node.cccId = 1870

/-! ## Section 4: Frozen Core Doctrinal & Anti-Reduction Theorems -/

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
Blocks laxism (collapsing mortal to venial) and rigorism (treating venial as grace-destroying)
while keeping mortal and venial profiles strictly distinct.
-/
theorem sin_blocks_laxism_and_rigorism
    (M : CanonicalSinModel) (hB : CanonicalSinBody M) :
    M.sinGravity.gravityOf M.sinGravity.mortalSample ≠ .venial ∧
    M.mortalCharityImpact.destroysCharity = true ∧
    M.venialCharityImpact.allowsCharityToSubsist = true ∧
    M.sinGravity.noSinBeyondGodsMercyIfRepented = true ∧
    M.mortalProfile ≠ M.venialProfile ∧
    M.repentedExcludedClaimed = false := by
  have hk := sinGravity_blocks_laxism_and_rigorism M.sinGravity hB.kernelAndOmegaLaws.1
  have hm := hB.gravityAndImpactLaws.2.2.1
  have hv := hB.gravityAndImpactLaws.2.2.2.2.1
  simp only [CharityImpactInvariant, hB.gravityAndImpactLaws.2.1] at hm
  simp only [CharityImpactInvariant, hB.gravityAndImpactLaws.2.2.2.1] at hv
  exact ⟨hk.1, hm.1, hv.2.1, hk.2.2.2,
    hB.gravityAndImpactLaws.2.2.2.2.2.2.2.2.2.2,
    hB.imputabilityAndConsequenceLaws.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
`mortalProfile` satisfies all three mortal-sin conditions, while `venialProfile`
fails at least one or has light matter.
-/
theorem mortal_and_venial_profiles_classified
    (M : CanonicalSinModel) (hB : CanonicalSinBody M) :
    (M.mortalProfile.evalInput.graveMatter = true ∧
     M.mortalProfile.evalInput.fullKnowledge = true ∧
     M.mortalProfile.evalInput.deliberateConsent = true) ∧
    (M.venialProfile.evalInput.isMoralDefect = true) ∧
    (M.venialProfile.evalInput.graveMatter = false ∨
     M.venialProfile.evalInput.fullKnowledge = false ∨
     M.venialProfile.evalInput.deliberateConsent = false) := by
  have hm := (mortal_iff_three_conditions M.mortalProfile.evalInput).mp
    hB.gravityAndImpactLaws.2.2.2.2.2.2.2.1
  have hvDef : M.venialProfile.evalInput.isMoralDefect = true := by
    have hv := (venial_iff_light_or_missing_condition M.venialProfile.evalInput).mp
      hB.gravityAndImpactLaws.2.2.2.2.2.2.2.2.2.1
    simp only [isVenialByDefinition, Bool.and_eq_true] at hv
    exact hv.1
  have hvMiss := (venial_iff_light_matter_or_incomplete_mortal_conditions
    M.venialProfile.evalInput hvDef).mp hB.gravityAndImpactLaws.2.2.2.2.2.2.2.2.2.1
  exact ⟨hm, hvDef, hvMiss⟩

/--
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
Feigned ignorance augments voluntariness, deliberate malice never mitigates culpability,
and basic moral principles remain known in conscience.
-/
theorem malice_and_feigned_ignorance_do_not_excuse
    (M : CanonicalSinModel) (hB : CanonicalSinBody M) :
    augmentsVoluntariness .feignedIgnorance = true ∧
    augmentsVoluntariness .hardnessOfHeart = true ∧
    mayMitigateImputability .deliberateMalice = false ∧
    M.maliceMitigatesClaimed = false ∧
    M.imputability.ignorantOfCoreMoralPrinciples = false :=
  ⟨rfl, rfl, rfl, hB.imputabilityAndConsequenceLaws.2.2.2.1,
    hB.imputabilityAndConsequenceLaws.2.2.1.1⟩

/--
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Repeated sin engenders vice without destroying the moral root, capital & crying lists
are complete, omission is culpable only when obligated, and social sin remains analogous
to personal sin.
-/
theorem proliferation_cooperation_and_social_sin
    (M : CanonicalSinModel) (hB : CanonicalSinBody M) :
    M.viceProliferation.createsProclivityAndVice = true ∧
    M.viceProliferation.destroysMoralSenseAtRoot = false ∧
    M.capitalSinList.length = 7 ∧
    M.cryingSinList.length = 5 ∧
    M.omissionAlwaysCulpableClaimed = false ∧
    M.socialSin.originatesFromPersonalSins = true ∧
    M.socialSin.socialSinIsAnalogousNotReplacingPersonal = true := by
  have hv := hB.proliferationAndSocialLaws.1.1 hB.proliferationAndSocialLaws.2.1
  have hclen : M.capitalSinList.length = 7 := by
    rw [hB.proliferationAndSocialLaws.2.2.1]; rfl
  have hcrlen : M.cryingSinList.length = 5 := by
    rw [hB.proliferationAndSocialLaws.2.2.2.1]; rfl
  have hss := hB.proliferationAndSocialLaws.2.2.2.2.2
  exact ⟨hv.1, hB.proliferationAndSocialLaws.1.2, hclen, hcrlen,
    hB.proliferationAndSocialLaws.2.2.2.2.1, hss.2.2.1, hss.2.2.2.2.2⟩

/-! ## Section 5: Frozen *In Brief* `B53` (`CCC 1870..1876`) Entailments & `IP-2120..2123` -/

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1872 span=0..86 register=R3_DEONTIC
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
@provenance ccc_id=1875 span=0..103 register=R3_DEONTIC
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Aggregate *In Brief* target predicates for block `B53` (`CCC 1870..1876`).
-/
structure SinInBriefPredicates (M : CanonicalSinModel) where
  ib1870 : Prop := M.anchor1870.anchor.node.cccId = 1870
  ib1871 : Prop :=
    M.sinDefinition.contraryToEternalLaw = true ∧
    M.theologicalOffense.offenseAgainstGod = true ∧
    M.theologicalOffense.opposedToChristsObedience = true ∧
    M.augustinianTriadFlag = true
  ib1872 : Prop :=
    M.sinDefinition.offendsReason = true ∧
    M.sinDefinition.woundsHumanNature = true ∧
    M.sinDefinition.injuresHumanSolidarity = true
  ib1873 : Prop :=
    M.taxonomyEntry.rootInHumanHeartAndFreeWill = true ∧
    SinClassificationAxis.byObject ∈ M.supportedAxes ∧
    M.mortalProfile.evalInput.graveMatter = true ∧
    M.objectPrimacyFlag = true
  ib1874 : Prop :=
    M.mortalProfile.gravity = .mortal ∧
    M.mortalCharityImpact.destroysCharity = true ∧
    M.mortalConsequence.eternalDeathRisk = true ∧
    M.beatitudeRequiresCharityFlag = true
  ib1875 : Prop :=
    M.venialCharityImpact.allowsCharityToSubsist = true ∧
    M.venialCharityImpact.destroysCharity = false ∧
    M.venialEffects.humanlyReparableWithGrace = true
  ib1876 : Prop :=
    M.viceProliferation.createsProclivityAndVice = true ∧
    M.viceProliferation.destroysMoralSenseAtRoot = false ∧
    M.venialRepetitionEngendersViceFlag = true

/-- @provenance ccc_id=1870 span=0..89 register=R4_PASTORAL -/
theorem body_entails_inBrief1870 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ({} : SinInBriefPredicates M).ib1870 :=
  hB.pastoralAnchorLaws.2.1

/-- @provenance ccc_id=1871 span=0..215 register=R3_DEONTIC -/
theorem body_entails_inBrief1871 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M)
    (hIP : IP2120_AugustinianTriadModeRestrictionBridge
      BB_Mode (fun m => m = .utterance ∨ m = .deed ∨ m = .desire)
      M.sinDefinition.mode
      (M.sinDefinition.contraryToEternalLaw = true)
      (M.augustinianTriadFlag = true)) :
    ({} : SinInBriefPredicates M).ib1871 :=
  ⟨hB.natureAndPaschalLaws.1.2.2.2.2.2.2.2,
   hB.natureAndPaschalLaws.2.2.1.1,
   hB.natureAndPaschalLaws.2.2.1.2.2.2.2.2.1,
   hIP.triadModesMatchEternalLawFormulation
     hB.natureAndPaschalLaws.2.1
     hB.natureAndPaschalLaws.1.2.2.2.2.2.2.2⟩

/-- @provenance ccc_id=1872 span=0..86 register=R3_DEONTIC -/
theorem body_entails_inBrief1872 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ({} : SinInBriefPredicates M).ib1872 :=
  ⟨hB.natureAndPaschalLaws.1.1,
   hB.natureAndPaschalLaws.1.2.2.2.2.2.1,
   hB.natureAndPaschalLaws.1.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=1873 span=0..120 register=R3_DEONTIC -/
theorem body_entails_inBrief1873 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M)
    (hIP : IP2121_ObjectDeterminesSpeciesAndGravityBridge
      M.mortalProfile.hasGraveObject
      (SinClassificationAxis.byObject ∈ M.supportedAxes)
      M.mortalProfile.evalInput.graveMatter
      (M.objectPrimacyFlag = true)) :
    ({} : SinInBriefPredicates M).ib1873 := by
  have hax := hB.taxonomyLaws.2.2 .byObject
  have hres := hIP.objectPrimacyForKindAndGravity
    hB.gravityAndImpactLaws.2.2.2.2.2.2.2.2.1 hax
  exact ⟨hB.taxonomyLaws.2.1.1, hax, hres.1, hres.2⟩

/-- @provenance ccc_id=1874 span=0..285 register=R3_DEONTIC -/
theorem body_entails_inBrief1874 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M)
    (hIP : IP2122_BeatitudeRequiresCharityBridge
      M.Person M.personHasSanctifyingGrace
      (fun p => ¬ M.personHasSanctifyingGrace p)
      (M.beatitudeRequiresCharityFlag = true)) :
    ({} : SinInBriefPredicates M).ib1874 := by
  have hm := hB.gravityAndImpactLaws.2.1
  have hci := hB.gravityAndImpactLaws.2.2.1
  simp only [CharityImpactInvariant, hm] at hci
  have hmc := hB.imputabilityAndConsequenceLaws.2.2.2.2.1.2.2.2.1
    hB.imputabilityAndConsequenceLaws.2.2.2.2.2.1
  exact ⟨hB.gravityAndImpactLaws.2.2.2.2.2.2.2.1,
   hci.1, hmc.2,
   hIP.noCharityExcludesFromBeatitude (fun _ h => h)⟩

/-- @provenance ccc_id=1875 span=0..103 register=R3_DEONTIC -/
theorem body_entails_inBrief1875 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M) :
    ({} : SinInBriefPredicates M).ib1875 := by
  have hv := hB.gravityAndImpactLaws.2.2.2.1
  have hci := hB.gravityAndImpactLaws.2.2.2.2.1
  simp only [CharityImpactInvariant, hv] at hci
  exact ⟨hci.2.1, hci.1, hB.imputabilityAndConsequenceLaws.2.2.2.2.2.2.1.2.2.2.2.2.2.1⟩

/-- @provenance ccc_id=1876 span=0..94 register=R3_DEONTIC -/
theorem body_entails_inBrief1876 (M : CanonicalSinModel)
    (hB : CanonicalSinBody M)
    (hIP : IP2123_VenialRepetitionEngendersViceBridge
      M.Person M.Act BB_Capital
      (fun a => a = M.venialSinAct)
      (fun p a => p = M.personVenialState ∧ a = M.venialSinAct)
      (fun _ c => c ∈ M.capitalSinList)
      (M.venialRepetitionEngendersViceFlag = true)) :
    ({} : SinInBriefPredicates M).ib1876 := by
  have hv := hB.proliferationAndSocialLaws.1.1 hB.proliferationAndSocialLaws.2.1
  have hcap := (hIP.repeatedVenialEngendersVice M.personVenialState M.venialSinAct rfl ⟨rfl, rfl⟩).2
  exact ⟨hv.1, hB.proliferationAndSocialLaws.1.2, hcap⟩

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Complete `B53` (`CCC 1870..1876`) entailment bundle closing all seven *In Brief*
paragraphs explicitly from `CanonicalSinBody M` and `IP-2120 .. IP-2123`.
-/
theorem body_entails_sin_inBrief (M : CanonicalSinModel)
    (hB : CanonicalSinBody M)
    (h2120 : IP2120_AugustinianTriadModeRestrictionBridge
      BB_Mode (fun m => m = .utterance ∨ m = .deed ∨ m = .desire)
      M.sinDefinition.mode
      (M.sinDefinition.contraryToEternalLaw = true)
      (M.augustinianTriadFlag = true))
    (h2121 : IP2121_ObjectDeterminesSpeciesAndGravityBridge
      M.mortalProfile.hasGraveObject
      (SinClassificationAxis.byObject ∈ M.supportedAxes)
      M.mortalProfile.evalInput.graveMatter
      (M.objectPrimacyFlag = true))
    (h2122 : IP2122_BeatitudeRequiresCharityBridge
      M.Person M.personHasSanctifyingGrace
      (fun p => ¬ M.personHasSanctifyingGrace p)
      (M.beatitudeRequiresCharityFlag = true))
    (h2123 : IP2123_VenialRepetitionEngendersViceBridge
      M.Person M.Act BB_Capital
      (fun a => a = M.venialSinAct)
      (fun p a => p = M.personVenialState ∧ a = M.venialSinAct)
      (fun _ c => c ∈ M.capitalSinList)
      (M.venialRepetitionEngendersViceFlag = true)) :
    let P : SinInBriefPredicates M := {}
    P.ib1870 ∧ P.ib1871 ∧ P.ib1872 ∧ P.ib1873 ∧ P.ib1874 ∧ P.ib1875 ∧ P.ib1876 :=
  ⟨body_entails_inBrief1870 M hB,
   body_entails_inBrief1871 M hB h2120,
   body_entails_inBrief1872 M hB,
   body_entails_inBrief1873 M hB h2121,
   body_entails_inBrief1874 M hB h2122,
   body_entails_inBrief1875 M hB,
   body_entails_inBrief1876 M hB h2123⟩

end FormalCCC.Adjudicated.Pillar3.Sin
