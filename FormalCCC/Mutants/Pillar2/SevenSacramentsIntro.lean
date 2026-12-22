import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar2.SevenSacramentsIntro
import FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
import FormalCCC.Models.CanonicalUniverse

/-!
Adversarial Red-Team Mutant Suite for Cluster `P2_06_SevenSacramentsIntro`
(`CCC 1210..1212`, reserved `MUT-1760..MUT-1779`).

Every `Mutant_<Name>` satisfies **Upfront Counterfeit-Satisfiability** under
Tightened Option B:
1. `theorem counterfeit_<name>_sat : ∃ M_heretic : CanonicalSevenSacramentsIntroModel, Mutant_<Name> M_heretic`
   (explicit witness constructed WITHOUT `CanonicalSevenSacramentsIntroBody`).
2. `mutant id=MUT-<range> target=<Name> target_ccc=[...]`
   `theorem refutes_<name> (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) : ¬ Mutant_<Name> M`.
-/

namespace FormalCCC.Mutants.Pillar2.SevenSacramentsIntro

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar2.SevenSacramentsIntro
  (canonicalLifecycleRoster characterFirstAlternateRoster
   orderedToAsEnd)
open FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
open FormalCCC.Models.CanonicalUniverse

private def baseModel : CanonicalSevenSacramentsIntroModel where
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
    (Ω₀.personLedger ⟨.infantCandidate, .eucharisticCommunicantInGrace⟩).hasReceivedEucharist = true

/-! ## MUT-1760: Reduced Sacrament Count or Omitted Chrismation Alias (`CCC 1210`) -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
Roster mutant: drops sacraments below seven, omits a Christ-instituted sacrament,
distorts the 3 character / 4 repeatable counts, drops the Eastern Chrismation alias,
or denies dominical institution of all seven sacraments.
-/
def Mutant_ReducedSacramentCountOrOmittedChrismation
    (M : CanonicalSevenSacramentsIntroModel) : Prop :=
  M.activeRoster.length ≠ 7 ∨
  (∃ s : SacramentKind, s ∉ M.activeRoster) ∨
  (M.activeRoster.filter (fun s => s.hasCharacter)).length ≠ 3 ∨
  (M.activeRoster.filter (fun s => s.isRepeatable)).length ≠ 4 ∨
  M.chrismationAliasForConfirmation = false ∨
  M.taxonomy.allSevenInstitutedByChrist = false

theorem counterfeit_reduced_sacrament_count_or_omitted_chrismation_sat :
    ∃ M_heretic : CanonicalSevenSacramentsIntroModel,
      Mutant_ReducedSacramentCountOrOmittedChrismation M_heretic :=
  ⟨{ baseModel with activeRoster := [.baptism, .eucharist] }, Or.inl (by decide)⟩

/-- @mutant id=MUT-1760 target=ReducedSacramentCountOrOmittedChrismation target_ccc=[1210] -/
theorem refutes_reduced_sacrament_count_or_omitted_chrismation
    (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) :
    ¬ Mutant_ReducedSacramentCountOrOmittedChrismation M := by
  intro hMut
  rcases hB.rosterAndAnalogyLaws with
    ⟨htax, hlen, _, hmem, _, _, _, hch, hrep, hchr, _, _⟩
  simp only [SevenSacramentsTaxonomy.isCanonical, Bool.and_eq_true] at htax
  rcases hMut with h1 | ⟨s, hs⟩ | h3 | h4 | h5 | h6
  · exact h1 hlen
  · exact hs (hmem s)
  · exact h3 hch
  · exact h4 hrep
  · rw [hchr] at h5; cases h5
  · rw [htax.1.1.1] at h6; cases h6

/-! ## MUT-1761: Collapsed Sacramental Analogies (`CCC 1210`) -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
Analogy-collapse mutant: breaks injectivity of the natural lifecycle analogies or
the spiritual life functions across the seven sacraments.
-/
def Mutant_CollapsedSacramentalAnalogies (M : CanonicalSevenSacramentsIntroModel) : Prop :=
  ¬ Function.Injective M.naturalAnalogueMap ∨
  ¬ Function.Injective M.spiritualFunctionMap

theorem counterfeit_collapsed_sacramental_analogies_sat :
    ∃ M_heretic : CanonicalSevenSacramentsIntroModel,
      Mutant_CollapsedSacramentalAnalogies M_heretic :=
  ⟨{ baseModel with naturalAnalogueMap := fun _ => .birth },
   Or.inl (fun hinj => by
     have heq := @hinj .baptism .penance rfl
     cases heq)⟩

/-- @mutant id=MUT-1761 target=CollapsedSacramentalAnalogies target_ccc=[1210] -/
theorem refutes_collapsed_sacramental_analogies
    (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) :
    ¬ Mutant_CollapsedSacramentalAnalogies M := by
  intro hMut
  rcases hB.rosterAndAnalogyLaws with ⟨_, _, _, _, _, _, _, _, _, _, hinjN, hinjS⟩
  rcases hMut with hN | hS
  · exact hN hinjN
  · exact hS hinjS

/-! ## MUT-1762: Displaced Eucharistic Summit or Teleology (`CCC 1211`) -/

/--
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
Teleology mutant: removes the Eucharist as summit sacrament, directs another
sacrament toward a non-Eucharistic end, or denies the organic unity of the seven.
-/
def Mutant_DisplacedEucharisticSummitOrTeleology
    (M : CanonicalSevenSacramentsIntroModel) : Prop :=
  M.eucharistSummit ≠ .eucharist ∨
  (∃ s : SacramentKind, s ≠ .eucharist ∧ M.orderedToAsEnd s ≠ .eucharist) ∨
  M.allOthersOrderedToSummit = false ∨
  M.formsOrganicWhole = false

theorem counterfeit_displaced_eucharistic_summit_or_teleology_sat :
    ∃ M_heretic : CanonicalSevenSacramentsIntroModel,
      Mutant_DisplacedEucharisticSummitOrTeleology M_heretic :=
  ⟨{ baseModel with
      eucharistSummit := .baptism
      orderedToAsEnd := fun _ => .baptism },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-1762 target=DisplacedEucharisticSummitOrTeleology target_ccc=[1211] -/
theorem refutes_displaced_eucharistic_summit_or_teleology
    (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) :
    ¬ Mutant_DisplacedEucharisticSummitOrTeleology M := by
  intro hMut
  rcases hB.organicWholeAndSummitLaws with
    ⟨_, _, _, _, _, horg, _, hsum, _, hord, hallO⟩
  rcases hMut with h1 | ⟨s, hne, hbad⟩ | h3 | h4
  · exact h1 hsum
  · exact hbad (hord s hne)
  · rw [hallO] at h3; cases h3
  · rw [horg] at h4; cases h4

/-! ## MUT-1763: Corrupted Initiation Triad or Grace Denial (`CCC 1212`) -/

/--
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Initiation mutant: alters the `[baptism, confirmation, eucharist]` triad, denies
participation in divine nature through grace or advancement toward charity, strips
sanctifying grace from `initiatedPerson`, or forbids alternate pedagogical orderings.
-/
def Mutant_CorruptedInitiationTriadOrGraceDenial
    (M : CanonicalSevenSacramentsIntroModel) : Prop :=
  M.initiationSpec.triad ≠ [.baptism, .confirmation, .eucharist] ∨
  M.initiationSpec.sharesDivineNatureThroughGrace = false ∨
  M.initiationSpec.advancesTowardPerfectionOfCharity = false ∨
  ¬ M.personHasSanctifyingGrace M.initiatedPerson ∨
  M.alternativeOrderingsPossible = false

theorem counterfeit_corrupted_initiation_triad_or_grace_denial_sat :
    ∃ M_heretic : CanonicalSevenSacramentsIntroModel,
      Mutant_CorruptedInitiationTriadOrGraceDenial M_heretic :=
  ⟨{ baseModel with
      initiationSpec :=
        { triad := [.baptism, .penance]
          laysFoundationOfChristianLife := true
          sharesDivineNatureThroughGrace := false
          advancesTowardPerfectionOfCharity := false } },
   Or.inl (by intro h; cases h)⟩

/-- @mutant id=MUT-1763 target=CorruptedInitiationTriadOrGraceDenial target_ccc=[1212] -/
theorem refutes_corrupted_initiation_triad_or_grace_denial
    (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) :
    ¬ Mutant_CorruptedInitiationTriadOrGraceDenial M := by
  intro hMut
  have hi := canonical_initiation_triad_and_grace hB
  rcases hB.organicWholeAndSummitLaws with ⟨_, _, _, _, halt, _, _, _, _, _, _⟩
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · exact h1 hi.1
  · rw [hi.2.1] at h2; cases h2
  · rw [hi.2.2.1] at h3; cases h3
  · exact h4 hi.2.2.2.1
  · rw [halt] at h5; cases h5

/-! ## MUT-1764: One-Element `SevenSacramentsIntro` Collapse (`CCC 1210..1212`) -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
One-element collapse mutant: collapses `DivineHypostasis`, forces `alternateRoster`
to equal `activeRoster`, or flattens the natural or spiritual analogy maps to constants.
-/
def Mutant_OneElementSevenSacramentsCollapse
    (M : CanonicalSevenSacramentsIntroModel) : Prop :=
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  M.alternateRoster = M.activeRoster ∨
  (∀ s1 s2 : SacramentKind, M.naturalAnalogueMap s1 = M.naturalAnalogueMap s2) ∨
  (∀ s1 s2 : SacramentKind, M.spiritualFunctionMap s1 = M.spiritualFunctionMap s2)

theorem counterfeit_one_element_seven_sacraments_collapse_sat :
    ∃ M_heretic : CanonicalSevenSacramentsIntroModel,
      Mutant_OneElementSevenSacramentsCollapse M_heretic :=
  ⟨{ baseModel with
      alternateRoster := canonicalLifecycleRoster
      naturalAnalogueMap := fun _ => .birth },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-1764 target=OneElementSevenSacramentsCollapse target_ccc=[1210,1211] -/
theorem refutes_one_element_seven_sacraments_collapse
    (M : CanonicalSevenSacramentsIntroModel) (hB : CanonicalSevenSacramentsIntroBody M) :
    ¬ Mutant_OneElementSevenSacramentsCollapse M := by
  intro hMut
  rcases hB.rosterAndAnalogyLaws with ⟨_, _, _, _, _, _, _, _, _, _, hinjN, hinjS⟩
  rcases hB.organicWholeAndSummitLaws with ⟨halt, _, _, _, _, _, _, _, _, _, _⟩
  rcases hMut with hhyp | hros | hnat | hsp
  · exact hB.kernelAlignment.1 (hhyp M.trinity.father M.trinity.son)
  · exact halt hros
  · cases hinjN (hnat .baptism .eucharist)
  · cases hinjS (hsp .baptism .eucharist)

end FormalCCC.Mutants.Pillar2.SevenSacramentsIntro
