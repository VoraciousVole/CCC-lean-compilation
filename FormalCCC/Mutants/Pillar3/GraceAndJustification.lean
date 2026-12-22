import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar3.GraceAndJustification
import FormalCCC.BlindB.Pillar3.GraceAndJustification
import FormalCCC.Adjudicated.Pillar3.GraceAndJustification
import FormalCCC.Models.Pillar3.GraceAndJustification

/-!
Adversarial Red-Team Mutant Suite for Cluster `P3_14_GraceAndJustification`
(`CCC 1987..2029`, reserved `MUT-2220 .. MUT-2239`):
- `MUT-2220`: `OneElementPersonCollapse` (`CCC 1987, 1993`)
- `MUT-2221`: `PelagianSelfJustification` (`CCC 1993, 2001, 2008, 2010`)
- `MUT-2222`: `SemiPelagianSelfPreparation` (`CCC 1993, 2001`)
- `MUT-2223`: `ExtrinsicForensicOnlyJustification` (`CCC 1989, 1990`)
- `MUT-2224`: `StrictDebtMeritBeforeGod` (`CCC 2007, 2009`)
- `MUT-2225`: `DenialOfFreeWillCooperation` (`CCC 1993, 2002`)
- `MUT-2226`: `NaturalismVocationReduction` (`CCC 1998`)
- `MUT-2227`: `HabitualActualGraceCollapse` (`CCC 2000`)
- `MUT-2228`: `PresumptuousEpistemicCertainty` (`CCC 2005`)
- `MUT-2229`: `EliteHolinessOrCrossDenial` (`CCC 2013, 2014, 2015`)

Every mutant proves BOTH:
1. `mutant_<name>_counterfeit_sat : ∃ M : CanonicalGraceAndJustificationModel, Mutant_<Name> M`
   (explicit `M_heretic` without `CanonicalGraceAndJustificationBody`), AND
2. `refutes_<name> (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) : ¬ Mutant_<Name> M`
   (clean refutation genuinely requiring `CanonicalGraceAndJustificationBody`).
-/

namespace FormalCCC.Mutants.Pillar3.GraceAndJustification

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar3.GraceAndJustification
open FormalCCC.Models.Pillar3.GraceAndJustification

/-! ## MUT-2220: One-Element Human Person Collapse -/

/--
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
Collapses the justified and unjustified human exemplars into a single point.
-/
def Mutant_OneElementPersonCollapse (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.exemplarJustified = M.exemplarUnjustified

/-- Counterfeit `M_heretic` witness collapsing `Person` to `Unit`. -/
theorem mutant_one_element_person_collapse_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_OneElementPersonCollapse M :=
  ⟨{ canonicalGraceAndJustificationModel with
       Person := Unit
       exemplarJustified := ()
       exemplarUnjustified := ()
       personIsJustified := fun _ => False
       personIsBaptized := fun _ => False
       personHasSanctifyingGrace := fun _ => False
       personHasFaithInChrist := fun _ => False
       personIsAdoptedChild := fun _ => False
       personHasIndwellingCharity := fun _ => False
       personMovedBySpirit := fun _ => False
       personCanRejectGrace := fun _ => False
       personIsPassiveAutomaton := fun _ => True
       personConversionPolarity := fun _ => .unrepentantInSin
       personReceivesGrace := fun _ _ => False
       personAtPhase := fun _ _ => False
       personCalledToHoliness := fun _ => False
       personCalledToIntimateUnion := fun _ => False
       personGrantedExtraordinarySigns := fun _ => False
       personWalksWayOfCross := fun _ => False
       personHopesFinalPerseverance := fun _ => False
       personClaimBeforeGod := fun _ => .noStrictClaim
       personFruitsGiveEncouragingSign := fun _ => False },
   rfl⟩

/-- @mutant id=MUT-2220 target=OneElementPersonCollapse target_ccc=[1987,1993] -/
theorem refutes_one_element_person_collapse
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_OneElementPersonCollapse M :=
  h.distinctPersons

/-! ## MUT-2221: Pelagian Self-Justification -/

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
Claims initial grace is meritable or that human freedom saves itself without
unmerited preceding grace.
-/
def Mutant_PelagianSelfJustification (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.justificationOrder.firstGraceStrictlyUnmerited = false ∨
  M.justificationOrder.freedomCooperatesWithoutPelagianSelfSalvation = false ∨
  M.blindBAffirmsUnableSelfMove = false

/-- Counterfeit `M_heretic` witness allowing merited first grace. -/
theorem mutant_pelagian_self_justification_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_PelagianSelfJustification M :=
  ⟨{ canonicalGraceAndJustificationModel with
       justificationOrder := { Ω₀.justificationOrder with firstGraceStrictlyUnmerited := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-2221 target=PelagianSelfJustification target_ccc=[1993,2001,2008,2010] -/
theorem refutes_pelagian_self_justification
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_PelagianSelfJustification M := by
  intro hMut
  have hb := adjudicated_blocks_pelagianism_and_semipelagianism M h
  rcases hMut with h1 | h2 | h3
  · rw [hb.1] at h1; cases h1
  · rw [hb.2.2.2.1] at h2; cases h2
  · rw [h.blindBCoopFlagsTrue.2.2.2.2] at h3; cases h3

/-! ## MUT-2222: Semi-Pelagian Self-Preparation -/

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
Claims the sinner can initiate conversion or move toward justice before any
preceding impulse of the Holy Spirit.
-/
def Mutant_SemiPelagianSelfPreparation (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.justificationOrder.precedingGraceInitiatesConversion = false ∨
  M.blindBAffirmsSpiritPrecedes = false ∨
  M.cooperation.precedingDivineInitiative = false

/-- Counterfeit `M_heretic` witness denying preceding divine initiation. -/
theorem mutant_semi_pelagian_self_preparation_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_SemiPelagianSelfPreparation M :=
  ⟨{ canonicalGraceAndJustificationModel with blindBAffirmsSpiritPrecedes := false },
   Or.inr (Or.inl rfl)⟩

/-- @mutant id=MUT-2222 target=SemiPelagianSelfPreparation target_ccc=[1993,2001] -/
theorem refutes_semi_pelagian_self_preparation
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_SemiPelagianSelfPreparation M := by
  intro hMut
  have hb := adjudicated_blocks_pelagianism_and_semipelagianism M h
  rcases hMut with h1 | h2 | h3
  · rw [hb.2.1] at h1; cases h1
  · rw [h.blindBCoopFlagsTrue.2.2.1] at h2; cases h2
  · rw [h.cooperationInitiative] at h3; cases h3

/-! ## MUT-2223: Extrinsic Forensic-Only Justification -/

/--
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
Reduces justification to purely extrinsic imputation while denying interior
sanctification and renewal of the person.
-/
def Mutant_ExtrinsicForensicOnlyJustification (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.justificationScope = .forensicOnlyImputation ∨
  ¬ M.remissionIncludesSanctification ∨
  ¬ M.spiritBirthsInnerManWholeBeingSanctified

/-- Counterfeit `M_heretic` witness selecting `.forensicOnlyImputation`. -/
theorem mutant_extrinsic_forensic_only_justification_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_ExtrinsicForensicOnlyJustification M :=
  ⟨{ canonicalGraceAndJustificationModel with justificationScope := .forensicOnlyImputation },
   Or.inl rfl⟩

/-- @mutant id=MUT-2223 target=ExtrinsicForensicOnlyJustification target_ccc=[1989,1990] -/
theorem refutes_extrinsic_forensic_only_justification
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_ExtrinsicForensicOnlyJustification M := by
  intro hMut
  have h6 := adjudicated_blocks_six_doctrinal_errors M h
  rcases hMut with h1 | h2 | h3
  · exact h6.1 h1
  · exact h2 h.remissionIncludesSanctificationHolds
  · exact h3 h.spiritBirthsInnerManWholeBeingSanctifiedHolds

/-! ## MUT-2224: Strict-Debt Merit Before God -/

/--
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
Asserts that creatures hold a strict commutative debt claim against God.
-/
def Mutant_StrictDebtMeritBeforeGod (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.meritRightMode = .strictDebtClaim ∨
  M.justificationOrder.noStrictClaimOverGod = false ∨
  (∃ p, M.personClaimBeforeGod p = .strictCommutativeEquality)

/-- Counterfeit `M_heretic` witness asserting `.strictDebtClaim`. -/
theorem mutant_strict_debt_merit_before_god_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_StrictDebtMeritBeforeGod M :=
  ⟨{ canonicalGraceAndJustificationModel with meritRightMode := .strictDebtClaim },
   Or.inl rfl⟩

/-- @mutant id=MUT-2224 target=StrictDebtMeritBeforeGod target_ccc=[2007,2009] -/
theorem refutes_strict_debt_merit_before_god
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_StrictDebtMeritBeforeGod M := by
  intro hMut
  have h6 := adjudicated_blocks_six_doctrinal_errors M h
  have hb := adjudicated_blocks_pelagianism_and_semipelagianism M h
  rcases hMut with h1 | h2 | ⟨p, hp⟩
  · exact h6.2.2.2.2.1 h1
  · rw [hb.2.2.1] at h2; cases h2
  · exact h.noStrictHumanClaimOverGod p hp

/-! ## MUT-2225: Denial of Free-Will Cooperation -/

/--
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
Reduces the human subject moved by grace to a passive automaton unable to consent
freely or reject divine inspiration.
-/
def Mutant_DenialOfFreeWillCooperation (M : CanonicalGraceAndJustificationModel) : Prop :=
  (∃ p, M.personMovedBySpirit p ∧ (M.personIsPassiveAutomaton p ∨ ¬ M.personCanRejectGrace p)) ∨
  M.freedom.freeConsent = false

/-- Counterfeit `M_heretic` witness denying `personCanRejectGrace`. -/
theorem mutant_denial_of_free_will_cooperation_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_DenialOfFreeWillCooperation M :=
  ⟨{ canonicalGraceAndJustificationModel with personCanRejectGrace := fun _ => False },
   Or.inl ⟨canonicalJustifiedPerson, rfl, Or.inr id⟩⟩

/-- @mutant id=MUT-2225 target=DenialOfFreeWillCooperation target_ccc=[1993,2002] -/
theorem refutes_denial_of_free_will_cooperation
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_DenialOfFreeWillCooperation M := by
  intro hMut
  rcases hMut with ⟨p, hmove, hbad⟩ | hf
  · have hc := h.cooperationNotInactiveCanReject p hmove
    rcases hbad with hauto | hnoRej
    · exact hc.1 hauto
    · exact hnoRej hc.2
  · rw [h.freedomConsent] at hf; cases hf

/-! ## MUT-2226: Naturalistic Vocation Reduction -/

/--
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
Collapses the supernatural call to eternal life into a purely natural created capacity.
-/
def Mutant_NaturalismVocationReduction (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.vocationOrder = .purelyNaturalCapacity ∨
  ¬ M.supernaturalVocationSurpassesCreatedPower

/-- Counterfeit `M_heretic` witness setting `vocationOrder := .purelyNaturalCapacity`. -/
theorem mutant_naturalism_vocation_reduction_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_NaturalismVocationReduction M :=
  ⟨{ canonicalGraceAndJustificationModel with vocationOrder := .purelyNaturalCapacity },
   Or.inl rfl⟩

/-- @mutant id=MUT-2226 target=NaturalismVocationReduction target_ccc=[1998] -/
theorem refutes_naturalism_vocation_reduction
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_NaturalismVocationReduction M := by
  intro hMut
  have h6 := adjudicated_blocks_six_doctrinal_errors M h
  rcases hMut with h1 | h2
  · exact h6.2.1 h1
  · exact h2 h.supernaturalVocationSurpassesCreatedPowerHolds

/-! ## MUT-2227: Habitual vs. Actual Grace Collapse -/

/--
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
Erases the distinction between permanent habitual sanctifying grace and transient
actual divine interventions.
-/
def Mutant_HabitualActualGraceCollapse (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.habitualModality = M.actualModality

/-- Counterfeit `M_heretic` witness collapsing habitual grace into actual intervention. -/
theorem mutant_habitual_actual_grace_collapse_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_HabitualActualGraceCollapse M :=
  ⟨{ canonicalGraceAndJustificationModel with habitualModality := .actualIntervention },
   rfl⟩

/-- @mutant id=MUT-2227 target=HabitualActualGraceCollapse target_ccc=[2000] -/
theorem refutes_habitual_actual_grace_collapse
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_HabitualActualGraceCollapse M :=
  (adjudicated_blocks_six_doctrinal_errors M h).2.2.1

/-! ## MUT-2228: Presumptuous Epistemic Certainty -/

/--
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
Claims infallible assurance of being in sanctifying grace via subjective feelings
or accumulated works instead of faith.
-/
def Mutant_PresumptuousEpistemicCertainty (M : CanonicalGraceAndJustificationModel) : Prop :=
  M.epistemicKnowledgeMode = .infallibleFeelingCertainty ∨
  M.epistemicClaimCertain .bySubjectiveFeeling ∨
  M.epistemicClaimCertain .byAccumulatedWorks

/-- Counterfeit `M_heretic` witness selecting `.infallibleFeelingCertainty`. -/
theorem mutant_presumptuous_epistemic_certainty_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_PresumptuousEpistemicCertainty M :=
  ⟨{ canonicalGraceAndJustificationModel with
       epistemicKnowledgeMode := .infallibleFeelingCertainty },
   Or.inl rfl⟩

/-- @mutant id=MUT-2228 target=PresumptuousEpistemicCertainty target_ccc=[2005] -/
theorem refutes_presumptuous_epistemic_certainty
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_PresumptuousEpistemicCertainty M := by
  intro hMut
  have h6 := adjudicated_blocks_six_doctrinal_errors M h
  rcases hMut with h1 | h2 | h3
  · exact h6.2.2.2.1 h1
  · exact h.epistemicAccessOnlyByFaith.2.1 h2
  · exact h.epistemicAccessOnlyByFaith.2.2 h3

/-! ## MUT-2229: Elite Holiness Restriction or Cross Denial -/

/--
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
Restricts the call to holiness to an elite, denies that holiness passes through the
Cross, or treats extraordinary mystical signs as universal requirements.
-/
def Mutant_EliteHolinessOrCrossDenial (M : CanonicalGraceAndJustificationModel) : Prop :=
  ¬ (∀ p, M.personCalledToHoliness p) ∨
  ¬ (∀ p, M.personIsJustified p → M.personWalksWayOfCross p) ∨
  (∀ p, M.personCalledToIntimateUnion p → M.personGrantedExtraordinarySigns p)

/-- Counterfeit `M_heretic` witness denying universal call to holiness. -/
theorem mutant_elite_holiness_or_cross_denial_counterfeit_sat :
    ∃ M : CanonicalGraceAndJustificationModel, Mutant_EliteHolinessOrCrossDenial M :=
  ⟨{ canonicalGraceAndJustificationModel with personCalledToHoliness := fun _ => False },
   Or.inl (fun hall => hall canonicalJustifiedPerson)⟩

/-- @mutant id=MUT-2229 target=EliteHolinessOrCrossDenial target_ccc=[2013,2014,2015] -/
theorem refutes_elite_holiness_or_cross_denial
    (M : CanonicalGraceAndJustificationModel) (h : CanonicalGraceAndJustificationBody M) :
    ¬ Mutant_EliteHolinessOrCrossDenial M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact h1 h.universalCallToHoliness
  · exact h2 h.holinessPassesThroughCross
  · rcases h.universalCallToIntimateUnionNotExtraordinarySigns.2 with ⟨q, hqCall, hqNoSign⟩
    exact hqNoSign (h3 q hqCall)

end FormalCCC.Mutants.Pillar3.GraceAndJustification
