import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar2.LiturgicalDiversity
import FormalCCC.Adjudicated.Pillar2.LiturgicalDiversity
import FormalCCC.Models.CanonicalUniverse

/-!
Adversarial Red-Team Mutant Suite for Cluster `P2_05_LiturgicalDiversity`
(`CCC 1200..1209`, reserved `MUT-1740..MUT-1759`).

Every `Mutant_<Name>` satisfies **Upfront Counterfeit-Satisfiability** under
Tightened Option B:
1. `theorem counterfeit_<name>_sat : ∃ M_heretic : CanonicalLiturgicalDiversityModel, Mutant_<Name> M_heretic`
   (explicit witness constructed WITHOUT `CanonicalLiturgicalDiversityBody`).
2. `mutant id=MUT-<range> target=<Name> target_ccc=[...]`
   `theorem refutes_<name> (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) : ¬ Mutant_<Name> M`.
-/

namespace FormalCCC.Mutants.Pillar2.LiturgicalDiversity

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar2.LiturgicalDiversity
  (CulturalExpressionSphere LatinUsageKind EcclesialRiteStatus
   LiturgicalComponentSpec CulturalReceptionOutcome AncestralCustomSpec
   MissionaryInculturationProfile DiversityUnitySafeguards)
open FormalCCC.Adjudicated.Pillar2.LiturgicalDiversity
open FormalCCC.Models.CanonicalUniverse

private def baseInculturation : MissionaryInculturationProfile where
  anchor1202 := adjPastoralAnchor_1202
  anchor1204 := adjPastoralAnchor_1204
  anchor1202Id := rfl
  anchor1204Id := rfl
  coveredSpheres :=
    [ .faithDepositTradition
    , .liturgicalSymbolism
    , .fraternalCommunionStructure
    , .theologicalReflection
    , .holinessForms ]
  coversAllFiveSpheres := by intro s; cases s <;> simp
  abolishesLocalCulture := false
  redeemsAndFulfillsCulture := true
  transfiguredAccessToFatherInSpirit := true
  purifiesAuthenticCulturalRiches := true

private def mkRite (t : LiturgicalTraditionKind) (lu : Option LatinUsageKind)
    (hcons : lu.isSome = true → t = .romanLatin) : EcclesialRiteStatus where
  tradition := t
  latinUsage := lu
  lawfullyRecognized := true
  equalRightAndDignity := true
  preservedAndFostered := true
  celebratesSamePaschalMystery := true
  inFaithAndSacramentCommunion := true
  inHierarchicalCommunion := true
  latinUsageConsistent := hcons

private def baseModel : CanonicalLiturgicalDiversityModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  kernelDiversity := Ω₀.liturgicalEconomy.diversity
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  MysteryIdentity := Bool
  CelebrationForm := Bool
  celebratedAt := fun _ _ => true
  oneMystery := true
  otherMystery := false
  distinctForm1 := false
  distinctForm2 := true
  singleTraditionExhaustsMystery := false
  complementaryMutualEnrichment := true
  growsFidelityToTraditionAndMission := true
  inculturation := baseInculturation
  anchor1207 := adjPastoralAnchor_1207
  riteCatalog :=
    [ mkRite .romanLatin (some .romanPrincipal) (fun _ => rfl)
    , mkRite .romanLatin (some .ambrosianLocal) (fun _ => rfl)
    , mkRite .romanLatin (some .religiousOrderUsage) (fun _ => rfl)
    , mkRite .byzantine none (by intro h; cases h)
    , mkRite .alexandrian none (by intro h; cases h)
    , mkRite .syriac none (by intro h; cases h)
    , mkRite .armenian none (by intro h; cases h)
    , mkRite .maronite none (by intro h; cases h)
    , mkRite .chaldean none (by intro h; cases h) ]
  immutableCoreSample :=
    { label := "immutableCore"
      mutability := .divinelyInstitutedImmutable
      proposedAdaptation := false
      guardedByChurch := true
      faithfulToCommonSign := true }
  adaptableFormSample :=
    { label := "adaptableForm"
      mutability := .ecclesiallyAdaptable
      proposedAdaptation := true
      guardedByChurch := true
      faithfulToCommonSign := true }
  hasPowerAndOccasionDutyToAdapt := true
  safeguards :=
    { canEnrichChurch := true
      canProvokeTensionOrSchism := true
      diversityDamagesUnity := false
      fidelityToCommonFaith := true
      fidelityToChristGivenSigns := true
      fidelityToHierarchicalCommunion := true
      callsForConversionOfHeart := true
      rejectsIncompatibleCustoms := true }
  customsEvaluated :=
    [ { label := "purifiedCustom", compatibleWithFaith := true,
        purifiedByGospel := true, receptionOutcome := .assumedAndPurified }
    , { label := "rejectedCustom", compatibleWithFaith := false,
        purifiedByGospel := false, receptionOutcome := .rejectedWithConversionRequired } ]
  celebrantInGrace := ⟨.parishPriest, .ordainedMinisterInGrace⟩
  expressesInLocalCulture := baseInculturation.redeemsAndFulfillsCulture = true
  withoutSubservienceToCulture :=
    Ω₀.liturgicalEconomy.diversity.adaptationSubordinateToTradition = true
  liturgyGeneratesAndShapesCultures := baseInculturation.purifiesAuthenticCulturalRiches = true
  distinctRecognizedRitesExist :=
    Ω₀.liturgicalEconomy.diversity.primaryRite ≠ Ω₀.liturgicalEconomy.diversity.secondaryRite
  allCelebrateOneMystery :=
    Ω₀.liturgicalEconomy.diversity.primaryRite = .romanLatin
  signifiesAndCommunicatesChristMystery := true = true
  manifestsEcclesialCatholicity :=
    Ω₀.liturgicalEconomy.diversity.adaptationSubordinateToTradition = true
  unityCriterionIsFaithAndSacramentCommunion :=
    Ω₀.ecclesial.marks.isCatholic = true
  signifiedByApostolicSuccession := Ω₀.ecclesial.marks.isApostolic = true
  guaranteedByApostolicSuccession :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true

/-! ## MUT-1740: Single-Tradition Monopoly or Cultural Abolition (`CCC 1201, 1204`) -/

/--
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
Monopoly/abolition mutant: claims one rite exhausts Christ's mystery, denies
mutual enrichment across traditions, or abolishes instead of redeeming local culture.
-/
def Mutant_SingleTraditionMonopolyOrCulturalAbolition
    (M : CanonicalLiturgicalDiversityModel) : Prop :=
  M.singleTraditionExhaustsMystery = true ∨
  M.complementaryMutualEnrichment = false ∨
  M.inculturation.abolishesLocalCulture = true ∨
  M.inculturation.redeemsAndFulfillsCulture = false

theorem counterfeit_single_tradition_monopoly_or_cultural_abolition_sat :
    ∃ M_heretic : CanonicalLiturgicalDiversityModel,
      Mutant_SingleTraditionMonopolyOrCulturalAbolition M_heretic :=
  ⟨{ baseModel with singleTraditionExhaustsMystery := true }, Or.inl rfl⟩

/-- @mutant id=MUT-1740 target=SingleTraditionMonopolyOrCulturalAbolition target_ccc=[1201,1204] -/
theorem refutes_single_tradition_monopoly_or_cultural_abolition
    (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) :
    ¬ Mutant_SingleTraditionMonopolyOrCulturalAbolition M := by
  intro hMut
  rcases hB.paschalUnityLaws with ⟨_, _, _, hnoEx, hcomp, _, _⟩
  rcases hB.inculturationLaws with ⟨_, _, _, hnoAb, hred, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4
  · rw [hnoEx] at h1; cases h1
  · rw [hcomp] at h2; cases h2
  · rw [hnoAb] at h3; cases h3
  · rw [hred] at h4; cases h4

/-! ## MUT-1741: Omitted Tradition or Latin Usage (`CCC 1203`) -/

/--
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
Catalog-exclusion mutant: omits one of the seven major liturgical traditions,
drops a recognized Latin usage (e.g., religious-order usage), or lists an
unrecognized rite in the canonical catalog.
-/
def Mutant_OmittedTraditionOrLatinUsage (M : CanonicalLiturgicalDiversityModel) : Prop :=
  (∃ t : LiturgicalTraditionKind, ∀ r ∈ M.riteCatalog, r.tradition ≠ t) ∨
  (∃ u : LatinUsageKind, ∀ r ∈ M.riteCatalog,
    ¬ (r.tradition = .romanLatin ∧ r.latinUsage = some u)) ∨
  (∃ r ∈ M.riteCatalog, r.isCanonicallyRecognized = false)

theorem counterfeit_omitted_tradition_or_latin_usage_sat :
    ∃ M_heretic : CanonicalLiturgicalDiversityModel,
      Mutant_OmittedTraditionOrLatinUsage M_heretic :=
  ⟨{ baseModel with riteCatalog := [] },
   Or.inl ⟨.romanLatin, fun _ hr => by cases hr⟩⟩

/-- @mutant id=MUT-1741 target=OmittedTraditionOrLatinUsage target_ccc=[1203] -/
theorem refutes_omitted_tradition_or_latin_usage
    (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) :
    ¬ Mutant_OmittedTraditionOrLatinUsage M := by
  intro hMut
  rcases hB.riteCatalogLaws with ⟨h7, hlat, hrec⟩
  rcases hMut with ⟨t, hmiss⟩ | ⟨u, hmissU⟩ | ⟨r, hr, hbad⟩
  · rcases h7 t with ⟨r, hr, ht⟩
    exact hmiss r hr ht
  · rcases hlat u with ⟨r, hr, ht, hu⟩
    exact hmissU r hr ⟨ht, hu⟩
  · rw [hrec r hr] at hbad; cases hbad

/-! ## MUT-1742: Altered Immutable Core or Denied Adaptation Power (`CCC 1205`) -/

/--
@provenance ccc_id=1205 span=0..305 register=R2_SACRAMENTAL
Mutability mutant: proposes altering divinely instituted immutable elements,
collapses immutable and adaptable categories, or denies the Church's power and
occasional duty to adapt changeable liturgical forms.
-/
def Mutant_AlteredImmutableCoreOrDeniedAdaptationPower
    (M : CanonicalLiturgicalDiversityModel) : Prop :=
  M.immutableCoreSample.proposedAdaptation = true ∨
  M.immutableCoreSample.mutability = M.adaptableFormSample.mutability ∨
  M.hasPowerAndOccasionDutyToAdapt = false ∨
  M.adaptableFormSample.adaptationPermitted = false

theorem counterfeit_altered_immutable_core_or_denied_adaptation_power_sat :
    ∃ M_heretic : CanonicalLiturgicalDiversityModel,
      Mutant_AlteredImmutableCoreOrDeniedAdaptationPower M_heretic :=
  ⟨{ baseModel with hasPowerAndOccasionDutyToAdapt := false },
   Or.inr (Or.inr (Or.inl rfl))⟩

/-- @mutant id=MUT-1742 target=AlteredImmutableCoreOrDeniedAdaptationPower target_ccc=[1205] -/
theorem refutes_altered_immutable_core_or_denied_adaptation_power
    (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) :
    ¬ Mutant_AlteredImmutableCoreOrDeniedAdaptationPower M := by
  intro hMut
  have hcb := canonical_immutability_and_custom_boundary hB
  rcases hB.mutabilityLaws with ⟨_, _, _, hadP, _⟩
  rcases hMut with hprop | hsame | hnoDuty | hnoAdapt
  · rw [hcb.2.1] at hprop; cases hprop
  · exact hcb.1 hsame
  · rw [hcb.2.2.1] at hnoDuty; cases hnoDuty
  · rw [hadP] at hnoAdapt; cases hnoAdapt

/-! ## MUT-1743: Schismatic Diversity or Syncretistic Custom (`CCC 1206`) -/

/--
@provenance ccc_id=1206 span=0..500 register=R2_SACRAMENTAL
Safeguard mutant: permits liturgical diversity without hierarchical communion,
common faith, or Christ-given sacramental signs, or absorbs an incompatible
ancestral custom without conversion.
-/
def Mutant_SchismaticDiversityOrSyncretisticCustom
    (M : CanonicalLiturgicalDiversityModel) : Prop :=
  M.safeguards.fidelityToHierarchicalCommunion = false ∨
  M.safeguards.fidelityToCommonFaith = false ∨
  M.safeguards.fidelityToChristGivenSigns = false ∨
  M.safeguards.diversityDamagesUnity = true ∨
  (∃ c ∈ M.customsEvaluated,
    c.compatibleWithFaith = false ∧ c.receptionOutcome = .assumedAndPurified)

theorem counterfeit_schismatic_diversity_or_syncretistic_custom_sat :
    ∃ M_heretic : CanonicalLiturgicalDiversityModel,
      Mutant_SchismaticDiversityOrSyncretisticCustom M_heretic :=
  ⟨{ baseModel with
      customsEvaluated :=
        [{ label := "syncretisticCustom"
           compatibleWithFaith := false
           purifiedByGospel := false
           receptionOutcome := .assumedAndPurified }] },
   Or.inr (Or.inr (Or.inr (Or.inr
     ⟨{ label := "syncretisticCustom"
        compatibleWithFaith := false
        purifiedByGospel := false
        receptionOutcome := .assumedAndPurified },
      by simp, rfl, rfl⟩)))⟩

/-- @mutant id=MUT-1743 target=SchismaticDiversityOrSyncretisticCustom target_ccc=[1206] -/
theorem refutes_schismatic_diversity_or_syncretistic_custom
    (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) :
    ¬ Mutant_SchismaticDiversityOrSyncretisticCustom M := by
  intro hMut
  rcases hB.safeguardsAndCustomsLaws with ⟨hsafe, hcust, _⟩
  simp only [DiversityUnitySafeguards.isAdmissible, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨_, hndam⟩, hfaith⟩, hsign⟩, hhier⟩, _⟩, _⟩
  rcases hMut with h1 | h2 | h3 | h4 | ⟨c, hc, hincompat, hassumed⟩
  · rw [hhier] at h1; cases h1
  · rw [hfaith] at h2; cases h2
  · rw [hsign] at h3; cases h3
  · rw [hndam] at h4; cases h4
  · have hok := hcust c hc
    simp [AncestralCustomSpec.isCanonicallyHandled, hassumed, hincompat] at hok

/-! ## MUT-1744: One-Element `LiturgicalDiversity` Carrier Collapse (`CCC 1200, 1203`) -/

/--
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
One-element collapse mutant: degenerates `MysteryIdentity`, `CelebrationForm`,
`kernelDiversity` rites, or `DivineHypostasis` to a singleton carrier.
-/
def Mutant_OneElementLiturgicalDiversityCollapse
    (M : CanonicalLiturgicalDiversityModel) : Prop :=
  (∀ m1 m2 : M.MysteryIdentity, m1 = m2) ∨
  (∀ f1 f2 : M.CelebrationForm, f1 = f2) ∨
  M.kernelDiversity.primaryRite = M.kernelDiversity.secondaryRite ∨
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2)

theorem counterfeit_one_element_liturgical_diversity_collapse_sat :
    ∃ M_heretic : CanonicalLiturgicalDiversityModel,
      Mutant_OneElementLiturgicalDiversityCollapse M_heretic :=
  ⟨{ baseModel with
      MysteryIdentity := Unit
      celebratedAt := fun _ _ => ()
      oneMystery := ()
      otherMystery := () },
   Or.inl (fun _ _ => rfl)⟩

/-- @mutant id=MUT-1744 target=OneElementLiturgicalDiversityCollapse target_ccc=[1200,1203] -/
theorem refutes_one_element_liturgical_diversity_collapse
    (M : CanonicalLiturgicalDiversityModel) (hB : CanonicalLiturgicalDiversityBody M) :
    ¬ Mutant_OneElementLiturgicalDiversityCollapse M := by
  intro hMut
  rcases hB.paschalUnityLaws with ⟨_, hneM, hneF, _, _, _, _⟩
  rcases hMut with hm | hf | hr | hh
  · exact hneM (hm M.otherMystery M.oneMystery)
  · exact hneF (hf M.distinctForm1 M.distinctForm2)
  · exact M.kernelDiversity.distinctRites hr
  · exact hB.kernelAndGraceAlignment.1 (hh M.trinity.father M.trinity.son)

end FormalCCC.Mutants.Pillar2.LiturgicalDiversity
