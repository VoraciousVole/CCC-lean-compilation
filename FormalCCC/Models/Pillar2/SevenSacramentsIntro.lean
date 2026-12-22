import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar2
import FormalCCC.BlindA.Pillar2.SevenSacramentsIntro
import FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial consistency model for Cluster `P2_06_SevenSacramentsIntro`
(`CCC 1210..1212`), built directly over the shared canonical universe `Ω₀`
(`FormalCCC.Models.CanonicalUniverse`).

Verifies:
1. All 2 structures declared in `FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro`
   (`CanonicalSevenSacramentsIntroModel` and `CanonicalSevenSacramentsIntroBody`)
   are constructively inhabited with zero `sorry` and zero custom axioms (`T2-F12-05`).
2. All shared singletons (`trinity`, `ecclesial`, `taxonomy`, `Person`,
   `personHasSanctifyingGrace`, `Act`, `toKernelAct`) project from `Ω₀` by `= rfl`,
   reading `hasSanctifyingGrace` (never `isBaptized`).
3. Exports strict `non_trivial_witness` theorems (`WIT-1760`, `WIT-1761`)
   proving distinct lifecycle rosters, injective natural/spiritual analogies,
   Eucharistic teleological primacy, category partition (`3 + 2 + 2 = 7`), and
   sanctifying grace separation across `Ω₀.personLedger`.
-/

namespace FormalCCC.Models.Pillar2.SevenSacramentsIntro

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar2.SevenSacramentsIntro
  (canonicalLifecycleRoster characterFirstAlternateRoster
   canonicalLifecycleRoster_length canonicalLifecycleRoster_nodup
   mem_canonicalLifecycleRoster alternate_roster_same_members_distinct_order
   NaturalLifeStage SpiritualLifeFunction
   naturalAnalogue_injective spiritualFunction_injective
   isSummitSacrament orderedToAsEnd
   InitiationProgression InitiationFoundationSpec SevenSacramentsIntroDoctrine)
open FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete `Ω₀`-Anchored Model Instantiation -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Concrete model instantiating `CanonicalSevenSacramentsIntroModel` directly over `Ω₀`.
-/
def canonicalSevenSacramentsIntroModel : CanonicalSevenSacramentsIntroModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  taxonomy := Ω₀.sevenSacramentsTaxonomy
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  activeRoster := canonicalLifecycleRoster
  chrismationAliasForConfirmation := true
  naturalAnalogueMap := FormalCCC.BlindA.Pillar2.SevenSacramentsIntro.SacramentKind.naturalAnalogue
  spiritualFunctionMap := FormalCCC.BlindA.Pillar2.SevenSacramentsIntro.SacramentKind.spiritualFunction
  alternateRoster := characterFirstAlternateRoster
  alternativeOrderingsPossible := true
  formsOrganicWhole := true
  eachHasVitalDistinctPlace := true
  eucharistSummit := .eucharist
  orderedToAsEnd := orderedToAsEnd
  allOthersOrderedToSummit := true
  initiationSpec :=
    { triad := [.baptism, .confirmation, .eucharist]
      laysFoundationOfChristianLife := true
      sharesDivineNatureThroughGrace := true
      advancesTowardPerfectionOfCharity := true }
  initiatedPerson := ⟨.infantCandidate, .eucharisticCommunicantInGrace⟩
  initiationAdvancesToCharity :=
    (Ω₀.personLedger ⟨.infantCandidate, .eucharisticCommunicantInGrace⟩).hasReceivedEucharist = true ∧
    (Ω₀.personLedger ⟨.infantCandidate, .eucharisticCommunicantInGrace⟩).hasSanctifyingGrace = true

/-! ## Section 2: Exact `Ω₀` Projections (`= rfl`) & `CanonicalSevenSacramentsIntroBody` Witness -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Exact definitional projections tying `canonicalSevenSacramentsIntroModel` to `Ω₀`.
-/
theorem canonicalSevenSacramentsIntroModel_omega0_projections :
    canonicalSevenSacramentsIntroModel.trinity = Ω₀.trinity ∧
    canonicalSevenSacramentsIntroModel.ecclesial = Ω₀.ecclesial ∧
    canonicalSevenSacramentsIntroModel.taxonomy = Ω₀.sevenSacramentsTaxonomy ∧
    canonicalSevenSacramentsIntroModel.Person = Ω₀.Person ∧
    canonicalSevenSacramentsIntroModel.Act = Ω₀.Act ∧
    canonicalSevenSacramentsIntroModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalSevenSacramentsIntroModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Constructive witness proving `CanonicalSevenSacramentsIntroBody` for `canonicalSevenSacramentsIntroModel`.
-/
theorem canonicalSevenSacramentsIntroBody_holds :
    CanonicalSevenSacramentsIntroBody canonicalSevenSacramentsIntroModel where
  rosterAndAnalogyLaws :=
    ⟨rfl, canonicalLifecycleRoster_length, canonicalLifecycleRoster_nodup,
     mem_canonicalLifecycleRoster, rfl, rfl, rfl, rfl, rfl, rfl,
     naturalAnalogue_injective, spiritualFunction_injective⟩
  organicWholeAndSummitLaws :=
    ⟨alternate_roster_same_members_distinct_order.1,
     alternate_roster_same_members_distinct_order.2.1,
     alternate_roster_same_members_distinct_order.2.2.1,
     alternate_roster_same_members_distinct_order.2.2.2,
     rfl, rfl, rfl, rfl, rfl, (fun _ _ => rfl), rfl⟩
  initiationTriadAndGraceLaws :=
    ⟨rfl, rfl, (fun st => by cases st <;> rfl), rfl, ⟨rfl, rfl⟩⟩
  kernelAlignment := ⟨(by intro h; cases h), rfl⟩

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Verified Track A projection of `canonicalSevenSacramentsIntroModel`.
-/
theorem canonicalSevenSacramentsIntro_blindA_canonical :
    (canonical_to_blindA canonicalSevenSacramentsIntroModel
      canonicalSevenSacramentsIntroBody_holds).isCanonical = true :=
  canonical_to_blindA_isCanonical canonicalSevenSacramentsIntroBody_holds

/-! ## Section 3: Strict Non-Triviality Witness Theorems (`WIT-1760`, `WIT-1761`) -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@non_trivial_witness id=WIT-1760 ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
Proves distinct lifecycle vs. alternate rosters, `3 + 2 + 2 = 7` category partition,
3 character-imprinting vs. 4 repeatable sacraments, distinct categories, and distinct
natural and spiritual analogies across distinct sacraments.
-/
theorem witness_sevenSacramentsIntro_rosters_and_analogies_distinct :
    canonicalSevenSacramentsIntroModel.alternateRoster ≠
      canonicalSevenSacramentsIntroModel.activeRoster ∧
    canonicalSevenSacramentsIntroModel.activeRoster.length = 7 ∧
    (canonicalSevenSacramentsIntroModel.activeRoster.filter (fun s => s.category == .initiation)).length = 3 ∧
    (canonicalSevenSacramentsIntroModel.activeRoster.filter (fun s => s.category == .healing)).length = 2 ∧
    (canonicalSevenSacramentsIntroModel.activeRoster.filter (fun s => s.category == .serviceOfCommunion)).length = 2 ∧
    (canonicalSevenSacramentsIntroModel.activeRoster.filter (fun s => s.hasCharacter)).length = 3 ∧
    (canonicalSevenSacramentsIntroModel.activeRoster.filter (fun s => s.isRepeatable)).length = 4 ∧
    SacramentKind.baptism.category ≠ SacramentKind.penance.category ∧
    SacramentKind.penance.category ≠ SacramentKind.holyOrders.category ∧
    canonicalSevenSacramentsIntroModel.naturalAnalogueMap .baptism ≠
      canonicalSevenSacramentsIntroModel.naturalAnalogueMap .penance ∧
    canonicalSevenSacramentsIntroModel.spiritualFunctionMap .penance ≠
      canonicalSevenSacramentsIntroModel.spiritualFunctionMap .holyOrders := by
  have hp := canonical_roster_partition_and_character_counts canonicalSevenSacramentsIntroBody_holds
  have ht := canonical_eucharist_summit_and_teleology canonicalSevenSacramentsIntroBody_holds
  have ha1 := (canonical_analogies_preserve_distinctness canonicalSevenSacramentsIntroBody_holds
    (s1 := .baptism) (s2 := .penance) (by intro h; cases h)).1
  have ha2 := (canonical_analogies_preserve_distinctness canonicalSevenSacramentsIntroBody_holds
    (s1 := .penance) (s2 := .holyOrders) (by intro h; cases h)).2
  exact ⟨ht.2.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    (by intro h; cases h), (by intro h; cases h), ha1, ha2⟩

/--
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
@non_trivial_witness id=WIT-1761 ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Proves unique Eucharistic summit primacy, exact initiation triad `[baptism, confirmation, eucharist]`,
and non-collision between pre-baptismal and Eucharistically initiated stages on `Ω₀.personLedger`.
-/
theorem witness_sevenSacramentsIntro_summit_and_grace_separation :
    let pPre : Ω₀.Person := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let pInit : Ω₀.Person := canonicalSevenSacramentsIntroModel.initiatedPerson
    pPre ≠ pInit ∧
    pPre.id = pInit.id ∧
    ¬ canonicalSevenSacramentsIntroModel.personHasSanctifyingGrace pPre ∧
    canonicalSevenSacramentsIntroModel.personHasSanctifyingGrace pInit ∧
    canonicalSevenSacramentsIntroModel.eucharistSummit = .eucharist ∧
    isSummitSacrament .baptism = false ∧
    canonicalSevenSacramentsIntroModel.orderedToAsEnd .penance = .eucharist ∧
    canonicalSevenSacramentsIntroModel.initiationSpec.triad =
      [.baptism, .confirmation, .eucharist] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjSevenSacramentsIntroNodes → False) := by
  have hs := canonical_eucharist_summit_and_teleology canonicalSevenSacramentsIntroBody_holds
  have hi := canonical_initiation_triad_and_grace canonicalSevenSacramentsIntroBody_holds
  refine ⟨?_, rfl, ?_, hi.2.2.2.1, hs.1, rfl,
    hs.2.1 .penance (by intro h; cases h), hi.1,
    adjudicated_sevenSacramentsIntro_nodes_aligned.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro h; cases h
  · intro h; cases h

end FormalCCC.Models.Pillar2.SevenSacramentsIntro
