import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.FirstCommandment
import FormalCCC.Adjudicated.Pillar3.FirstCommandment
import FormalCCC.Models.Pillar3.FirstCommandment

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_17_FirstCommandment`
(`CCC 2083..2141`, reserved `MUT-2280 .. MUT-2299`):
- `MUT-2280`: `OneElementPersonCollapse` (`CCC 2085, 2104`)
- `MUT-2281`: `PolytheismAndImageDenial` (`CCC 2085, 2086, 2112`)
- `MUT-2282`: `PelagianHopeOrAntinomianPresumption` (`CCC 2090, 2091, 2092`)
- `MUT-2283`: `CulticExternalismEmptySacrifice` (`CCC 2097, 2100`)
- `MUT-2284`: `ReligiousCoercionOrIndifferentistLicense` (`CCC 2106, 2108, 2109, 2137`)
- `MUT-2285`: `IdolatryPermitted` (`CCC 2112, 2113, 2138`)
- `MUT-2286`: `BeneficentMagicOrDivinationPermitted` (`CCC 2116, 2117, 2138`)
- `MUT-2287`: `SimonyOrExclusionOfPoorPermitted` (`CCC 2121, 2122, 2139`)
- `MUT-2288`: `IrreligionTemptingOrSacrilegePermitted` (`CCC 2118, 2119, 2120, 2139`)
- `MUT-2289`: `AtheismApprovedOrImputabilityDenied` (`CCC 2123, 2125, 2140`)
- `MUT-2290`: `IconoclasmOrIdolatrousLatriaOfImages` (`CCC 2131, 2132, 2141`)
- `MUT-2291`: `B61BridgeOmissionNicaeaIIPrototype` (`CCC 2141`, proves `IP-2288` non-redundant!)

Every mutant proves an explicit counterfeit witness `∃ M, Mutant_<Name> M` and
a genuine refutation theorem (`Body` for `MUT-2280..2290`, `InBrief2141_Full` for `MUT-2291`).
-/

namespace FormalCCC.Mutants.Pillar3.FirstCommandment

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.FirstCommandment
open FormalCCC.Models.Pillar3.FirstCommandment

/-! ## MUT-2280: One-Element Human Person Collapse -/

/--
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
Collapses the two distinct person exemplars addressed by the first commandment into one element.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalFirstCommandmentModel) : Prop :=
  M.firstPerson = M.secondPerson

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalFirstCommandmentModel with
       Person := Unit
       firstPerson := ()
       secondPerson := ()
       personIsBaptized := fun _ => False
       personHasSanctifyingGrace := fun _ => False
       personIsInvinciblyIgnorant := fun _ => False },
   rfl⟩

/-- @mutant id=MUT-2280 target=OneElementPersonCollapse target_ccc=[2085,2104] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2281: Polytheism and Denial of Divine Image -/

/--
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2086 span=0..590 register=R1_ONTOLOGY
@provenance ccc_id=2112 span=0..490 register=R3_DEONTIC
Denies strict monotheism or humanity's dignity as reflecting the divine image.
-/
def Mutant_PolytheismAndImageDenial (M : CanonicalFirstCommandmentModel) : Prop :=
  M.oneTrueGodOnly = false ∨
  M.polytheismRejected = false ∨
  M.manReflectsDivineImage = false

/-- Counterfeit `M_heretic` witness admitting polytheism. -/
theorem mutant_polytheism_and_image_denial_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_PolytheismAndImageDenial M :=
  ⟨{ canonicalFirstCommandmentModel with
       oneTrueGodOnly := false
       polytheismRejected := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2281 target=PolytheismAndImageDenial target_ccc=[2085,2086,2112] -/
theorem refutes_polytheism_and_image_denial
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_PolytheismAndImageDenial M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2083_2086.2.1] at h1; cases h1
  · rw [h.h2110_2122.2.2.2.1] at h2; cases h2
  · rw [h.h2083_2086.2.2.2.1] at h3; cases h3

/-! ## MUT-2282: Pelagian Hope or Antinomian Presumption -/

/--
@provenance ccc_id=2090 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2091 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2092 span=0..276 register=R3_DEONTIC
Claims humanity can attain salvation unaided or presumes mercy without conversion.
-/
def Mutant_PelagianHopeOrAntinomianPresumption (M : CanonicalFirstCommandmentModel) : Prop :=
  M.manCannotRespondByOwnPowersAlone = false ∨
  M.rejectsSelfSavingPresumption = false ∨
  M.rejectsMercyWithoutConversionPresumption = false

/-- Counterfeit `M_heretic` witness enabling Pelagian self-salvation. -/
theorem mutant_pelagian_hope_or_presumption_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_PelagianHopeOrAntinomianPresumption M :=
  ⟨{ canonicalFirstCommandmentModel with
       manCannotRespondByOwnPowersAlone := false
       rejectsSelfSavingPresumption := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2282 target=PelagianHopeOrAntinomianPresumption target_ccc=[2090,2091,2092] -/
theorem refutes_pelagian_hope_or_presumption
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_PelagianHopeOrAntinomianPresumption M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2087_2094.2.2.1] at h1; cases h1
  · rw [h.h2087_2094.2.2.2.2.2.2.1] at h2; cases h2
  · rw [h.h2087_2094.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2283: Empty Cultic Externalism Without Interior Sacrifice -/

/--
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
Detaches external sacrifice from interior conversion or denies Christ's cross as unique sacrifice.
-/
def Mutant_CulticExternalismEmptySacrifice (M : CanonicalFirstCommandmentModel) : Prop :=
  M.outwardSacrificeNeedsInteriorHeart = false ∨
  M.christsCrossIsOnlyPerfectSacrifice = false ∨
  M.adorationIsFirstAct = false

/-- Counterfeit `M_heretic` witness allowing hollow outward sacrifice. -/
theorem mutant_cultic_externalism_empty_sacrifice_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_CulticExternalismEmptySacrifice M :=
  ⟨{ canonicalFirstCommandmentModel with
       outwardSacrificeNeedsInteriorHeart := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2283 target=CulticExternalismEmptySacrifice target_ccc=[2097,2100] -/
theorem refutes_cultic_externalism_empty_sacrifice
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_CulticExternalismEmptySacrifice M := by
  intro hMut
  have hs := adjudicated_sacrifice_requires_interior_disposition M h
  rcases hMut with h1 | h2 | h3
  · rw [hs.1] at h1; cases h1
  · rw [hs.2] at h2; cases h2
  · rw [h.h2095_2103.2.1] at h3; cases h3

/-! ## MUT-2284: Religious Coercion or Moral License for Error -/

/--
@provenance ccc_id=2106 span=0..527 register=R3_DEONTIC
@provenance ccc_id=2108 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2109 span=0..440 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
Either permits coercing religious conscience or treats civil immunity as a moral right to error.
-/
def Mutant_ReligiousCoercionOrIndifferentistLicense (M : CanonicalFirstCommandmentModel) : Prop :=
  M.dutyAndLiberty.freeFromCoercionInPrivateAndPublic = false ∨
  M.dutyAndLiberty.isMoralLicenseForError = true ∨
  M.dutyAndLiberty.isNaturalCivilImmunity = false

/-- Counterfeit `M_heretic` witness turning religious liberty into a moral license for error. -/
theorem mutant_religious_coercion_or_license_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_ReligiousCoercionOrIndifferentistLicense M :=
  ⟨{ canonicalFirstCommandmentModel with
       dutyAndLiberty := { canonicalDutyAndLiberty with isMoralLicenseForError := true } },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-2284 target=ReligiousCoercionOrIndifferentistLicense target_ccc=[2106,2108,2109,2137] -/
theorem refutes_religious_coercion_or_license
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_ReligiousCoercionOrIndifferentistLicense M := by
  intro hMut
  have hl := adjudicated_religious_liberty_not_license_for_error M h
  have hd := h.h2104_2109
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.ReligiousDutyAndLiberty.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hd
  rcases hMut with h1 | h2 | h3
  · rw [hd.1.1.1.1.1.1.1.2] at h1; cases h1
  · rw [hl.2.1] at h2; cases h2
  · rw [hl.1] at h3; cases h3

/-! ## MUT-2285: Idolatry Permitted -/

/--
@provenance ccc_id=2112 span=0..490 register=R3_DEONTIC
@provenance ccc_id=2113 span=0..565 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
Treats idolatry (such as divinizing wealth or power) as compatible with communion with God.
-/
def Mutant_IdolatryPermitted (M : CanonicalFirstCommandmentModel) : Prop :=
  M.idolatryIncompatibleWithCommunion = false ∨
  M.idolatryTargetsForbidden .money = false ∨
  M.idolatryTargetsForbidden .power = false

/-- Counterfeit `M_heretic` witness permitting idolatry of money. -/
theorem mutant_idolatry_permitted_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_IdolatryPermitted M :=
  ⟨{ canonicalFirstCommandmentModel with
       idolatryIncompatibleWithCommunion := false
       idolatryTargetsForbidden := fun
         | .money => false
         | _ => true },
   Or.inl rfl⟩

/-- @mutant id=MUT-2285 target=IdolatryPermitted target_ccc=[2112,2113,2138] -/
theorem refutes_idolatry_permitted
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_IdolatryPermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2110_2122.2.2.2.2.1] at h1; cases h1
  · rw [h.h2110_2122.2.2.2.2.2.1 .money] at h2; cases h2
  · rw [h.h2110_2122.2.2.2.2.2.1 .power] at h3; cases h3

/-! ## MUT-2286: Beneficent Magic or Divination Permitted -/

/--
@provenance ccc_id=2116 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2117 span=0..713 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
Permits astrology, divination, or occult magic when aimed at a healing or benevolent end.
-/
def Mutant_BeneficentMagicOrDivinationPermitted (M : CanonicalFirstCommandmentModel) : Prop :=
  M.magicEvenForHealingEndIsEvil = false ∨
  M.allDivinationRejected .astrologyOrHoroscopes = false ∨
  M.allMagicGravelyContrary .traditionalCureExploitation = false

/-- Counterfeit `M_heretic` witness allowing magic for healing ends. -/
theorem mutant_beneficent_magic_or_divination_permitted_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_BeneficentMagicOrDivinationPermitted M :=
  ⟨{ canonicalFirstCommandmentModel with
       magicEvenForHealingEndIsEvil := false
       allDivinationRejected := fun _ => false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2286 target=BeneficentMagicOrDivinationPermitted target_ccc=[2116,2117,2138] -/
theorem refutes_beneficent_magic_or_divination_permitted
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_BeneficentMagicOrDivinationPermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [h.h2110_2122.2.2.2.2.2.2.2.1 .astrologyOrHoroscopes] at h2; cases h2
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.1 .traditionalCureExploitation] at h3; cases h3

/-! ## MUT-2287: Simony or Exclusion of the Poor Permitted -/

/--
@provenance ccc_id=2121 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
Permits buying/selling spiritual goods or denying sacraments to the needy for lack of offerings.
-/
def Mutant_SimonyOrExclusionOfPoorPermitted (M : CanonicalFirstCommandmentModel) : Prop :=
  M.spiritualGoodsNotPurchasable = false ∨
  M.offeringConfig.isPurchaseOrSaleOfSpiritualGood = true ∨
  M.offeringConfig.needyDeprivedByPoverty = true

/-- Counterfeit `M_heretic` witness allowing simoniacal sale of spiritual goods. -/
theorem mutant_simony_or_exclusion_of_poor_permitted_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_SimonyOrExclusionOfPoorPermitted M :=
  ⟨{ canonicalFirstCommandmentModel with
       spiritualGoodsNotPurchasable := false
       offeringConfig := { canonicalOfferingConfig with isPurchaseOrSaleOfSpiritualGood := true } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2287 target=SimonyOrExclusionOfPoorPermitted target_ccc=[2121,2122,2139] -/
theorem refutes_simony_or_exclusion_of_poor_permitted
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_SimonyOrExclusionOfPoorPermitted M := by
  intro hMut
  have hoff := h.h2110_2122.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [FormalCCC.BlindA.Pillar3.FirstCommandment.MinisterialOfferingConfig.isLegitimateOffering,
    Bool.and_eq_true, Bool.not_eq_true'] at hoff
  rcases hMut with h1 | h2 | h3
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; cases h1
  · rw [hoff.1.1] at h2; cases h2
  · rw [hoff.2] at h3; cases h3

/-! ## MUT-2288: Tempting God or Sacrilege Permitted -/

/--
@provenance ccc_id=2118 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2119 span=0..474 register=R3_DEONTIC
@provenance ccc_id=2120 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
Permits tempting God or sacrilege, or denies aggravated gravity of Eucharistic sacrilege.
-/
def Mutant_IrreligionTemptingOrSacrilegePermitted (M : CanonicalFirstCommandmentModel) : Prop :=
  M.irreligionForbidden .temptingGod = false ∨
  M.irreligionForbidden .sacrilege = false ∨
  M.sacrilegeAggravatedAgainstEucharist = false

/-- Counterfeit `M_heretic` witness permitting tempting God. -/
theorem mutant_irreligion_tempting_or_sacrilege_permitted_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_IrreligionTemptingOrSacrilegePermitted M :=
  ⟨{ canonicalFirstCommandmentModel with
       irreligionForbidden := fun _ => false
       sacrilegeAggravatedAgainstEucharist := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2288 target=IrreligionTemptingOrSacrilegePermitted target_ccc=[2118,2119,2120,2139] -/
theorem refutes_irreligion_tempting_or_sacrilege_permitted
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_IrreligionTemptingOrSacrilegePermitted M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.2.2.1 .temptingGod] at h1; cases h1
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.2.2.1 .sacrilege] at h2; cases h2
  · rw [h.h2110_2122.2.2.2.2.2.2.2.2.2.2.2.1] at h3; cases h3

/-! ## MUT-2289: Atheism Approved or Diminished Imputability Denied -/

/--
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
Either denies that atheism opposes religion or denies circumstances can diminish imputability.
-/
def Mutant_AtheismApprovedOrImputabilityDenied (M : CanonicalFirstCommandmentModel) : Prop :=
  M.atheismIsSinAgainstReligion = false ∨
  M.imputabilityCanBeDiminishedByCircumstances = false

/-- Counterfeit `M_heretic` witness denying that atheism is a sin against religion. -/
theorem mutant_atheism_approved_or_imputability_denied_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_AtheismApprovedOrImputabilityDenied M :=
  ⟨{ canonicalFirstCommandmentModel with
       atheismIsSinAgainstReligion := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2289 target=AtheismApprovedOrImputabilityDenied target_ccc=[2123,2125,2140] -/
theorem refutes_atheism_approved_or_imputability_denied
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_AtheismApprovedOrImputabilityDenied M := by
  intro hMut
  rcases hMut with h1 | h2
  · rw [h.h2123_2128.1] at h1; cases h1
  · rw [h.h2123_2128.2.1] at h2; cases h2

/-! ## MUT-2290: Iconoclasm or Idolatrous Adoration of Material Images -/

/--
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Rejects Nicaea II's veneration of sacred images or directs adoration (*latria*) to material images.
-/
def Mutant_IconoclasmOrIdolatrousLatriaOfImages (M : CanonicalFirstCommandmentModel) : Prop :=
  M.nicaea787JustifiedVeneration = false ∨
  M.honorPassesToPrototype = false ∨
  M.directedToPrototypeNotMaterialThing = false ∨
  M.adorationReservedToGodAlone = false

/-- Counterfeit `M_heretic` witness rejecting Nicaea II sacred image veneration. -/
theorem mutant_iconoclasm_or_idolatrous_latria_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel, Mutant_IconoclasmOrIdolatrousLatriaOfImages M :=
  ⟨{ canonicalFirstCommandmentModel with
       nicaea787JustifiedVeneration := false
       adorationReservedToGodAlone := false },
   Or.inl rfl⟩

/-- @mutant id=MUT-2290 target=IconoclasmOrIdolatrousLatriaOfImages target_ccc=[2131,2132,2141] -/
theorem refutes_iconoclasm_or_idolatrous_latria
    (M : CanonicalFirstCommandmentModel) (h : CanonicalFirstCommandmentBody M) :
    ¬ Mutant_IconoclasmOrIdolatrousLatriaOfImages M := by
  intro hMut
  have hi := adjudicated_incarnation_permits_veneration_not_adoration M h
  rcases hMut with h1 | h2 | h3 | h4
  · rw [h.h2129_2132.2.2.2.2.2.2.1] at h1; cases h1
  · rw [hi.2.2.2.1] at h2; cases h2
  · rw [h.h2129_2132.2.2.2.2.2.2.2.2.2.1] at h3; cases h3
  · rw [hi.2.2.2.2] at h4; cases h4

/-! ## MUT-2291: `B61` Bridge Omission (`IP-2288`, `CCC 2141`) -/

/--
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
Violates the `IP-2288` *In Brief* target assertion for `CCC 2141` while remaining
consistent with `CanonicalFirstCommandmentBody` alone (non-redundancy witness).
-/
def Mutant_B61BridgeOmissionNicaeaIIPrototype (M : CanonicalFirstCommandmentModel) : Prop :=
  ¬ M.incarnationJustifiesDuliaNotMaterialLatria

/-- Counterfeit `M_heretic` witness satisfying `Body` while falsifying the `IP-2288` target. -/
theorem mutant_b61_bridge_omission_nicaea_ii_prototype_counterfeit_sat :
    ∃ M : CanonicalFirstCommandmentModel,
      CanonicalFirstCommandmentBody M ∧
      Mutant_B61BridgeOmissionNicaeaIIPrototype M := by
  refine ⟨{ canonicalFirstCommandmentModel with
              incarnationJustifiesDuliaNotMaterialLatria :=
                Ω₀.hypostaticUnion.divineNature = Ω₀.hypostaticUnion.humanNature },
          ?_,
          Ω₀.hypostaticUnion.twoDistinctNatures⟩
  exact
    { creatorInfinite := canonicalFirstCommandmentBody.creatorInfinite
      creatorSimple := canonicalFirstCommandmentBody.creatorSimple
      creatorEternal := canonicalFirstCommandmentBody.creatorEternal
      creatureFinite := canonicalFirstCommandmentBody.creatureFinite
      hypostaticCanonical := canonicalFirstCommandmentBody.hypostaticCanonical
      hypostaticDivineMatchesCreator := canonicalFirstCommandmentBody.hypostaticDivineMatchesCreator
      cooperationGraceMatchesLife := canonicalFirstCommandmentBody.cooperationGraceMatchesLife
      supernaturalLifeActive := canonicalFirstCommandmentBody.supernaturalLifeActive
      distinctPersons := canonicalFirstCommandmentBody.distinctPersons
      h2083_2086 := canonicalFirstCommandmentBody.h2083_2086
      h2087_2094 := canonicalFirstCommandmentBody.h2087_2094
      h2095_2103 := canonicalFirstCommandmentBody.h2095_2103
      h2104_2109 := canonicalFirstCommandmentBody.h2104_2109
      h2110_2122 := canonicalFirstCommandmentBody.h2110_2122
      h2123_2128 := canonicalFirstCommandmentBody.h2123_2128
      h2129_2132 := canonicalFirstCommandmentBody.h2129_2132 }

/-- @mutant id=MUT-2291 target=B61BridgeOmissionNicaeaIIPrototype target_ccc=[2141] -/
theorem refutes_b61_bridge_omission_nicaea_ii_prototype
    (M : CanonicalFirstCommandmentModel) (hIB : InBrief2141_Full M) :
    ¬ Mutant_B61BridgeOmissionNicaeaIIPrototype M :=
  fun hnot => hnot hIB.duliaNotMaterialLatria

end FormalCCC.Mutants.Pillar3.FirstCommandment
