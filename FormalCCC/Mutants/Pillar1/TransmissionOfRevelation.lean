import FormalCCC.Kernel.Core
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.BlindA.Pillar1.TransmissionOfRevelation
import FormalCCC.BlindB.Pillar1.TransmissionOfRevelation
import FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_04_TransmissionOfRevelation`
(`CCC 74..100`, `inBriefBlock_03` `B03`: `74..95 -> 96..100`).

Each counter-position (`MUT-1080 .. MUT-1084`) is encoded as a predicate
`Mutant_<Name>` over `CanonicalTransmissionModel` and positively refuted
under `CanonicalTransmissionBody M` with zero incomplete proofs and zero
disallowed axioms.
-/

namespace FormalCCC.Mutants.Pillar1.TransmissionOfRevelation

open FormalCCC.Kernel
open FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation
open FormalCCC.BlindA.Pillar1.TransmissionOfRevelation
  (ApostolicTransmissionMode TraditionKind)
open FormalCCC.BlindB.Pillar1.TransmissionOfRevelation
  (TransmissionComponent EcclesialTraditionScope DogmaticObjectKind DoctrinalGrowthVector)

/--
@provenance ccc_id=76 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=80 span=0..403 register=R1_ONTOLOGY
@provenance ccc_id=82 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=84 span=0..507 register=R1_ONTOLOGY
*Sola Scriptura* exclusion mutant (`CCC 76, 80, 82, 84`): claims all revealed
certainty derives from Scripture alone, denies oral apostolic handing-on,
collapses Tradition and Scripture carriers, or denies equal devotion and single
sacred deposit.
-/
def Mutant_SolaScripturaExclusion (M : CanonicalTransmissionModel) : Prop :=
  (∀ t : M.RevealedTruth, M.certaintyFromScriptureAlone t) ∨
  M.certaintyFromScriptureAlone M.traditionAttestedTruth ∨
  ¬ M.transmittedByMode .oralPreachingAndInstitutions ∨
  M.traditionCarrier = M.scriptureCarrier ∨
  ¬ M.honoredWithEqualDevotion ∨
  ¬ M.singleDepositInScriptureAndTradition

/-- @mutant id=MUT-1080 target=SolaScripturaExclusion target_ccc=[76,80,82,84] -/
theorem refutes_sola_scriptura_exclusion
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ Mutant_SolaScripturaExclusion M := by
  intro hMut
  have hGuard := transmission_blocks_sola_scriptura_and_magisterial_autonomy M hBody
  rcases hMut with hall | htrad | horal | hcol | heq | hdep
  · exact hGuard.1 hall
  · exact hGuard.2.1 htrad
  · exact horal hBody.transmittedOrally
  · exact hGuard.2.2.1 hcol
  · exact heq hBody.equalDevotionReverence
  · exact hdep hBody.singleDeposit

/--
@provenance ccc_id=85 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=86 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=88 span=0..354 register=R1_ONTOLOGY
Magisterial supremacy or deposit-bypass mutant (`CCC 85..88`): elevates the
Magisterium above God's Word, denies its servant office, permits revealed
proposals outside the single deposit, grants authentic interpretive office to
private interpreters, or denies irrevocable assent to defined dogma.
-/
def Mutant_MagisteriumSuperiorToWord (M : CanonicalTransmissionModel) : Prop :=
  M.magisteriumSuperiorToWordOfGod ∨
  ¬ M.servantOfWordOfGod ∨
  (∃ p : M.Proposition, M.proposedAsDivinelyRevealed p ∧ ¬ M.drawnFromSingleDeposit p) ∨
  M.authenticInterpretationEntrustedTo M.privateInterpreter ∨
  (∃ k : DogmaticObjectKind, ¬ M.dogmaObligesIrrevocableFaithAssent k)

/-- @mutant id=MUT-1081 target=MagisteriumSuperiorToWord target_ccc=[85,86,88] -/
theorem refutes_magisterium_superior_to_word
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ Mutant_MagisteriumSuperiorToWord M := by
  intro hMut
  rcases hMut with hsup | hserv | ⟨p, hprop, hndep⟩ | hpriv | ⟨k, hnassent⟩
  · exact hBody.magisteriumNotSuperiorToWord hsup
  · exact hserv hBody.magisteriumIsServant
  · exact hndep (hBody.proposalsDrawnFromDeposit.1 p hprop)
  · exact hBody.interpretersDistinct.symm (hBody.soleAuthenticInterpreter M.privateInterpreter hpriv)
  · exact hnassent (hBody.dogmaObligesAssent k)

/--
@provenance ccc_id=83 span=0..718 register=R2_SACRAMENTAL
Apostolic-tradition-as-local-custom mutant (`CCC 83`): collapses the apostolic
deposit item into mutable local custom, assigns capital-T deposit an adaptable
scope or local custom `.apostolicCapitalT`, merges immutable and modifiable
tradition kinds, or denies preexistence of Apostolic Tradition to the written NT.
-/
def Mutant_ApostolicTraditionEqLocalCustom (M : CanonicalTransmissionModel) : Prop :=
  M.apostolicDepositItem = M.localCustomItem ∨
  (M.itemScope M.apostolicDepositItem).isAdaptable = true ∨
  M.itemScope M.localCustomItem = .apostolicCapitalT ∨
  (∃ k : TraditionKind, M.immutableTradition k ∧ M.modifiableTradition k) ∨
  ¬ M.apostolicPreexistentToWrittenNT

/-- @mutant id=MUT-1082 target=ApostolicTraditionEqLocalCustom target_ccc=[83] -/
theorem refutes_apostolic_tradition_eq_local_custom
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ Mutant_ApostolicTraditionEqLocalCustom M := by
  intro hMut
  have hDist := transmission_distinguishes_apostolic_from_local_traditions M hBody
  rcases hMut with heq | had | hcap | ⟨k, himm, hmod⟩ | hpre
  · exact hBody.itemsDistinct heq
  · rw [hDist.1] at had
    cases had
  · exact hDist.2.2.1 hcap
  · exact hBody.immutableModifiableDisjoint k ⟨himm, hmod⟩
  · exact hpre hBody.apostolicPreexistentToNT

/--
@provenance ccc_id=95 span=0..361 register=R1_ONTOLOGY
Standalone triad-rejection mutant (`CCC 95`): asserts that Tradition, Scripture,
or Magisterium stands alone without the other two, denies tripartite
inseparability under one Spirit, or asserts one standing without the rest.
-/
def Mutant_StandaloneTriadRejection (M : CanonicalTransmissionModel) : Prop :=
  (∃ c : TransmissionComponent, M.anyComponentStandsAlone c) ∨
  ¬ M.threeComponentsInseparableUnderOneSpirit ∨
  (M.traditionStands ∧ ¬ M.scriptureStands) ∨
  (M.scriptureStands ∧ ¬ M.magisteriumStands) ∨
  (M.magisteriumStands ∧ ¬ M.traditionStands)

/-- @mutant id=MUT-1083 target=StandaloneTriadRejection target_ccc=[95] -/
theorem refutes_standalone_triad_rejection
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ Mutant_StandaloneTriadRejection M := by
  intro hMut
  rcases hMut with ⟨c, halone⟩ | hinsep | ⟨ht, hns⟩ | ⟨hs, hnm⟩ | ⟨hm, hnt⟩
  · exact hBody.noComponentStandsAlone c halone
  · exact hinsep hBody.threeComponentsInseparable
  · exact hns (hBody.noneStandsWithoutOthers.1 ht).1
  · exact hnm (hBody.noneStandsWithoutOthers.2.1 hs).2
  · exact hnt (hBody.noneStandsWithoutOthers.2.2 hm).1

/--
@provenance ccc_id=87 span=0..185 register=R3_DEONTIC
@provenance ccc_id=89 span=0..278 register=R4_PASTORAL
@provenance ccc_id=90 span=0..274 register=R1_ONTOLOGY
@provenance ccc_id=92 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=94 span=0..623 register=R1_ONTOLOGY
*Sensus fidei* error and hierarchy-inversion mutant (`CCC 87, 89, 90, 92, 94`):
posits corporate error of the whole faithful body in belief, denies docile
reception, inverts the rank of foundational vs. derivative truths, blocks
doctrinal growth vectors, or breaks the `CCC 89` pastoral anchor.
-/
def Mutant_SensusFideiErrorOrHierarchyInversion (M : CanonicalTransmissionModel) : Prop :=
  ¬ M.wholeBodyCannotErrInBelief ∨
  ¬ M.faithfulDocilityToPastoralDirectives ∨
  M.relationRankToFoundation M.derivativeTruth < M.relationRankToFoundation M.foundationTruth ∨
  (∃ v : DoctrinalGrowthVector, ¬ M.understandingGrowsVector v) ∨
  M.pastoral89.node.cccId ≠ 89

/-- @mutant id=MUT-1084 target=SensusFideiErrorOrHierarchyInversion target_ccc=[87,89,90,92,94] -/
theorem refutes_sensus_fidei_error_or_hierarchy_inversion
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ Mutant_SensusFideiErrorOrHierarchyInversion M := by
  intro hMut
  rcases hMut with herr | hdoc | hrank | ⟨v, hng⟩ | h89
  · exact herr hBody.wholeBodyCannotErr
  · exact hdoc hBody.faithfulDocility
  · exact Nat.not_lt_of_ge hBody.hierarchyOrdered hrank
  · exact hng (hBody.growthVectorsActive v)
  · exact h89 hBody.pastoral89Anchored.1

end FormalCCC.Mutants.Pillar1.TransmissionOfRevelation
