import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.BlindA.Pillar2.SevenSacramentsIntro

/-!
Adjudicated canonical formalization of Cluster `P2_06_SevenSacramentsIntro`
(`CCC 1210..1212`, Tier 2, no *In Brief* block):
- Independently audits `FormalCCC.BlindA.Pillar2.SevenSacramentsIntro` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`, and
  `FormalCCC.Kernel.SacramentsExt`.
- Covers all `3 / 3` paragraphs (`0 R1, 3 R2, 0 R3, 0 R4`) with exact `@provenance`
  bounds, verified `secondaryRegisters`, verified `marginCrossRefs` (`1113`, `1374`),
  and an explicit proof of zero `PastoralAnchor` inhabitants.
- Tightens Track A (`DIV-P2-0601..0605`):
  1. Makes `orderedToAsEnd`, `naturalAnalogueMap`, and `spiritualFunctionMap`
     toggleable fields on `CanonicalSevenSacramentsIntroModel` constrained solely
     inside `CanonicalSevenSacramentsIntroBody` (fixing `BlindA`'s hardcoded
     constant `orderedToAsEnd` and guaranteeing counterfeit-satisfiable mutants).
  2. Verifies the `3 + 2 + 2 = 7` category partition directly on `M.activeRoster`
     rather than only on a hardcoded list.
  3. Models `chrismationAliasForConfirmation` (`CCC 1210`) alongside all seven
     distinct lifecycle analogies and spiritual functions.
  4. Exposes `trinity`, `ecclesial`, `Person`, `personHasSanctifyingGrace`, `Act`,
     and `toKernelAct` for exact `= rfl` alignment with `Ω₀` (grace predicate reads
     `hasSanctifyingGrace`, never `isBaptized`).
  5. Proves formal projection to `BlindA.Pillar2.SevenSacramentsIntro.SevenSacramentsIntroDoctrine`.
- No *In Brief* block exists for `1210..1212`, so zero `ImplicitPremises` files are needed.
-/

namespace FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar2.SevenSacramentsIntro
  (NaturalLifeStage SpiritualLifeFunction InitiationProgression
   InitiationFoundationSpec isSummitSacrament SevenSacramentsIntroDoctrine
   sacramentsInCategory)

/-! ## Section 1: Structural Alignment, Cross-Refs, & Zero `R4_PASTORAL` Proof -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_06_SevenSacramentsIntro` (`CCC 1210..1212`).
-/
def adjClusterRef_P2_06 : ClusterRef :=
  { clusterId := "P2_06_SevenSacramentsIntro"
    pillar := 2
    startId := 1210
    endId := 1212
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Ordered slice of all `3` structural nodes (`CCC 1210..1212`) from `p2Chunk02`.
-/
def adjSevenSacramentsIntroNodes : List ParagraphNode :=
  (p2Chunk02.drop 44).take 3

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Verifies exact IDs (`1210..1212`), primary counts (`0 R1, 3 R2, 0 R3, 0 R4`),
zero *In Brief* nodes, `secondaryRegisters`, `marginCrossRefs` (`1113`, `1374`),
and impossibility of any `PastoralAnchor`.
-/
theorem adjudicated_sevenSacramentsIntro_nodes_aligned :
    adjClusterRef_P2_06.isValid = true ∧
    adjSevenSacramentsIntroNodes.length = 3 ∧
    adjSevenSacramentsIntroNodes.map (·.cccId) = [1210, 1211, 1212] ∧
    adjSevenSacramentsIntroNodes.all nodeValid = true ∧
    adjSevenSacramentsIntroNodes.all (fun n => !n.isInBrief) = true ∧
    adjSevenSacramentsIntroNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjSevenSacramentsIntroNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjSevenSacramentsIntroNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjSevenSacramentsIntroNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    (p2Chunk02[44]'(by decide)).secondaryRegisters = [] ∧
    (p2Chunk02[45]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk02[46]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p2Chunk02[44]'(by decide)).marginCrossRefs = [1113] ∧
    (p2Chunk02[45]'(by decide)).marginCrossRefs = [1374] ∧
    (p2Chunk02[46]'(by decide)).marginCrossRefs = [] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjSevenSacramentsIntroNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hsac :
      adjSevenSacramentsIntroNodes.all (fun n => n.primaryRegister == .R2_SACRAMENTAL) = true := rfl
  have hchk := List.all_eq_true.mp hsac pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/-! ## Section 2: Frozen Canonical Structures (`CanonicalSevenSacramentsIntroModel`, `CanonicalSevenSacramentsIntroBody`) -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Unconstrained canonical model for `P2_06_SevenSacramentsIntro` (`CCC 1210..1212`).
All doctrinal predicates and toggleable maps are constrained exclusively inside
`CanonicalSevenSacramentsIntroBody`, ensuring counterfeit-satisfiable mutants.
-/
structure CanonicalSevenSacramentsIntroModel where
  -- Shared `Ω₀`-alignable Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  taxonomy : SevenSacramentsTaxonomy
  Person : Type
  personHasSanctifyingGrace : Person → Prop
  Act : Type
  toKernelAct : Act → MoralAct
  -- CCC 1210: Roster, Eastern alias, & natural/spiritual analogies (toggleable!)
  /-- @provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL -/
  activeRoster : List SacramentKind
  chrismationAliasForConfirmation : Bool
  naturalAnalogueMap : SacramentKind → NaturalLifeStage
  spiritualFunctionMap : SacramentKind → SpiritualLifeFunction
  -- CCC 1211: Alternate ordering, organic whole, & Eucharistic teleological summit
  /-- @provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL -/
  alternateRoster : List SacramentKind
  alternativeOrderingsPossible : Bool
  formsOrganicWhole : Bool
  eachHasVitalDistinctPlace : Bool
  eucharistSummit : SacramentKind
  orderedToAsEnd : SacramentKind → SacramentKind
  allOthersOrderedToSummit : Bool
  -- CCC 1212: Initiation triad & divine-nature participation via grace
  /-- @provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL -/
  initiationSpec : InitiationFoundationSpec
  initiatedPerson : Person
  initiationAdvancesToCharity : Prop

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Canonical doctrinal constraints for `P2_06_SevenSacramentsIntro` (`CCC 1210..1212`).
-/
structure CanonicalSevenSacramentsIntroBody (M : CanonicalSevenSacramentsIntroModel) : Prop where
  /-- @provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL -/
  rosterAndAnalogyLaws :
    M.taxonomy.isCanonical = true ∧
    M.activeRoster.length = 7 ∧
    M.activeRoster.Nodup ∧
    (∀ s : SacramentKind, s ∈ M.activeRoster) ∧
    (M.activeRoster.filter (fun s => s.category == .initiation)).length = 3 ∧
    (M.activeRoster.filter (fun s => s.category == .healing)).length = 2 ∧
    (M.activeRoster.filter (fun s => s.category == .serviceOfCommunion)).length = 2 ∧
    (M.activeRoster.filter (fun s => s.hasCharacter)).length = 3 ∧
    (M.activeRoster.filter (fun s => s.isRepeatable)).length = 4 ∧
    M.chrismationAliasForConfirmation = true ∧
    Function.Injective M.naturalAnalogueMap ∧
    Function.Injective M.spiritualFunctionMap
  /-- @provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL -/
  organicWholeAndSummitLaws :
    M.alternateRoster ≠ M.activeRoster ∧
    M.alternateRoster.length = 7 ∧
    M.alternateRoster.Nodup ∧
    (∀ s : SacramentKind, s ∈ M.alternateRoster ↔ s ∈ M.activeRoster) ∧
    M.alternativeOrderingsPossible = true ∧
    M.formsOrganicWhole = true ∧
    M.eachHasVitalDistinctPlace = true ∧
    M.eucharistSummit = .eucharist ∧
    isSummitSacrament M.eucharistSummit = true ∧
    (∀ s : SacramentKind, s ≠ .eucharist → M.orderedToAsEnd s = .eucharist) ∧
    M.allOthersOrderedToSummit = true
  /-- @provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL -/
  initiationTriadAndGraceLaws :
    M.initiationSpec.isCanonical = true ∧
    M.initiationSpec.triad = [.baptism, .confirmation, .eucharist] ∧
    (∀ st : InitiationProgression, st.sacrament.category = .initiation) ∧
    M.personHasSanctifyingGrace M.initiatedPerson ∧
    M.initiationAdvancesToCharity
  /-- Shared Kernel alignment (`Ω₀`-compatible). -/
  kernelAlignment :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true

/-! ## Section 3: Core Canonical Theorems & Non-Collapse Guarantees -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
Every canonical model partitions its own `activeRoster` as `3 + 2 + 2 = 7` across
initiation, healing, and service of communion, with exactly `3` character-imprinting
and `4` repeatable sacraments.
-/
theorem canonical_roster_partition_and_character_counts {M : CanonicalSevenSacramentsIntroModel}
    (hB : CanonicalSevenSacramentsIntroBody M) :
    M.activeRoster.length = 7 ∧
    (M.activeRoster.filter (fun s => s.category == .initiation)).length = 3 ∧
    (M.activeRoster.filter (fun s => s.category == .healing)).length = 2 ∧
    (M.activeRoster.filter (fun s => s.category == .serviceOfCommunion)).length = 2 ∧
    (M.activeRoster.filter (fun s => s.hasCharacter)).length = 3 ∧
    (M.activeRoster.filter (fun s => s.isRepeatable)).length = 4 ∧
    (∀ s : SacramentKind, s.isRepeatable = true ↔ s.hasCharacter = false) := by
  rcases hB.rosterAndAnalogyLaws with ⟨_, hlen, _, _, hi, hh, hs, hch, hrep, _, _, _⟩
  exact ⟨hlen, hi, hh, hs, hch, hrep, repeatable_iff_no_character⟩

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
Injective natural and spiritual analogies preserve distinctness between any two
distinct sacraments (e.g., Baptism vs. Penance, Penance vs. Holy Orders).
-/
theorem canonical_analogies_preserve_distinctness {M : CanonicalSevenSacramentsIntroModel}
    (hB : CanonicalSevenSacramentsIntroBody M)
    {s1 s2 : SacramentKind} (hne : s1 ≠ s2) :
    M.naturalAnalogueMap s1 ≠ M.naturalAnalogueMap s2 ∧
    M.spiritualFunctionMap s1 ≠ M.spiritualFunctionMap s2 := by
  rcases hB.rosterAndAnalogyLaws with ⟨_, _, _, _, _, _, _, _, _, _, hinjN, hinjS⟩
  exact ⟨fun h => hne (hinjN h), fun h => hne (hinjS h)⟩

/--
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
Eucharistic teleological primacy: Eucharist is the unique summit sacrament and
every other sacrament is ordered toward it as its end.
-/
theorem canonical_eucharist_summit_and_teleology {M : CanonicalSevenSacramentsIntroModel}
    (hB : CanonicalSevenSacramentsIntroBody M) :
    M.eucharistSummit = .eucharist ∧
    (∀ s : SacramentKind, s ≠ .eucharist → M.orderedToAsEnd s = .eucharist) ∧
    M.alternateRoster ≠ M.activeRoster ∧
    M.formsOrganicWhole = true := by
  rcases hB.organicWholeAndSummitLaws with ⟨halt, _, _, _, _, horg, _, hsum, _, hord, _⟩
  exact ⟨hsum, hord, halt, horg⟩

/--
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
The initiation triad `[Baptism, Confirmation, Eucharist]` consists of three distinct
initiation sacraments culminating in sanctifying grace and perfection of charity.
-/
theorem canonical_initiation_triad_and_grace {M : CanonicalSevenSacramentsIntroModel}
    (hB : CanonicalSevenSacramentsIntroBody M) :
    M.initiationSpec.triad = [.baptism, .confirmation, .eucharist] ∧
    M.initiationSpec.sharesDivineNatureThroughGrace = true ∧
    M.initiationSpec.advancesTowardPerfectionOfCharity = true ∧
    M.personHasSanctifyingGrace M.initiatedPerson ∧
    M.initiationAdvancesToCharity := by
  rcases hB.initiationTriadAndGraceLaws with ⟨hcan, htri, _, hgrace, hchar⟩
  simp only [InitiationFoundationSpec.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨htri, hcan.1.2, hcan.2, hgrace, hchar⟩

/-! ## Section 4: Projection to `BlindA.Pillar2.SevenSacramentsIntro` -/

/--
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
Projects any canonical adjudicated `P2_06` model satisfying
`CanonicalSevenSacramentsIntroBody` into `BlindA`'s `SevenSacramentsIntroDoctrine`
and proves `isCanonical = true`.
-/
def canonical_to_blindA (M : CanonicalSevenSacramentsIntroModel)
    (hB : CanonicalSevenSacramentsIntroBody M) : SevenSacramentsIntroDoctrine :=
  let hr := hB.rosterAndAnalogyLaws
  { taxonomy := M.taxonomy
    activeRoster := M.activeRoster
    rosterLengthSeven := hr.2.1
    rosterNodup := hr.2.2.1
    rosterComplete := hr.2.2.2.1
    alternativeOrderingsPossible := M.alternativeOrderingsPossible
    formsOrganicWhole := M.formsOrganicWhole
    eachHasVitalDistinctPlace := M.eachHasVitalDistinctPlace
    eucharistSummit := M.eucharistSummit
    allOthersOrderedToSummit := M.allOthersOrderedToSummit
    initiationSpec := M.initiationSpec }

theorem canonical_to_blindA_isCanonical {M : CanonicalSevenSacramentsIntroModel}
    (hB : CanonicalSevenSacramentsIntroBody M) :
    (canonical_to_blindA M hB).isCanonical = true := by
  rcases hB.rosterAndAnalogyLaws with ⟨htax, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hB.organicWholeAndSummitLaws with ⟨_, _, _, _, halt, horg, heach, _, hsum, _, hallO⟩
  rcases hB.initiationTriadAndGraceLaws with ⟨hinit, _, _, _, _⟩
  simp only [SevenSacramentsIntroDoctrine.isCanonical, canonical_to_blindA, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨htax, halt⟩, horg⟩, heach⟩, hsum⟩, hallO⟩, hinit⟩

end FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
