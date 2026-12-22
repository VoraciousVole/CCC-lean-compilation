import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_24_EighthCommandment`
(`CCC 2464..2513`, 50 paragraphs: `R1=2, R2=2, R3=39, R4=7`, *In Brief* `B68:2504..2513`).

Covers:
1. Living in truth, divine source of truth, truthfulness virtue (`CCC 2464..2470`).
2. Witness to faith, baptismal/confirmation mission, and martyrdom (`CCC 2471..2474`).
3. Offenses against truth: false witness, perjury, rash judgment, detraction, calumny,
   favorable interpretation, adulation, boasting, irony, and lying (`CCC 2475..2486`).
4. Moral and material reparation persisting after forgiveness (`CCC 2487`).
5. Bounded disclosure, discretion, absolute sacramental seal (linked to `SacramentsExt`),
   professional secrets, and privacy reserve (`CCC 2488..2492`).
6. Social communications media, journalism, civil authority, and totalitarianism (`CCC 2493..2499`).
7. Truth, beauty, artistic vocation, and sacred art stewardship (`CCC 2500..2503`).
8. *In Brief* block `B68` (`CCC 2504..2513`), explicit bridge premises, and structural invariants.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All comments and labels are original paraphrases with no copied source passages.
-/

namespace FormalCCC.BlindA.Pillar3.EighthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Helper Nodes and Structural Slices (`CCC 2464..2513`) -/

/-- Exact slice of the 50 `ParagraphNode` records for `P3_24_EighthCommandment`. -/
def eighthCmdNodes : List ParagraphNode :=
  (p3Chunk15.drop 23) ++ (p3Chunk16.take 23)

/-- Lookup helper for `CCC 2465` (`R1_ONTOLOGY`, xref `215`). -/
def node2465 : ParagraphNode := p3Chunk15[24]'(by decide)

/-- Lookup helper for `CCC 2466` (`R1_ONTOLOGY`, xref `2153`). -/
def node2466 : ParagraphNode := p3Chunk15[25]'(by decide)

/-- Lookup helper for `CCC 2467` (xref `2104`). -/
def node2467 : ParagraphNode := p3Chunk15[26]'(by decide)

/-- Lookup helper for `CCC 2468` (xref `1458`). -/
def node2468 : ParagraphNode := p3Chunk15[27]'(by decide)

/-- Lookup helper for `CCC 2469` (xref `1807`). -/
def node2469 : ParagraphNode := p3Chunk15[28]'(by decide)

/-- Lookup helper for `CCC 2470` (`sec=[R4_PASTORAL]`). -/
def node2470 : ParagraphNode := p3Chunk15[29]'(by decide)

/-- Lookup helper for `CCC 2471` (xref `1816`). -/
def node2471 : ParagraphNode := p3Chunk15[30]'(by decide)

/-- Lookup helper for `CCC 2472` (`sec=[R2_SACRAMENTAL]`, xrefs `1807, 863, 905`). -/
def node2472 : ParagraphNode := p3Chunk15[31]'(by decide)

/-- Lookup helper for `CCC 2473` (`sec=[R4_PASTORAL]`, xrefs `1258, 1808, 852`). -/
def node2473 : ParagraphNode := p3Chunk15[32]'(by decide)

/-- Lookup helper for `CCC 2474` (`R4_PASTORAL`, `sec=[R3_DEONTIC]`, xref `1011`). -/
def node2474 : ParagraphNode := p3Chunk15[33]'(by decide)

/-- Lookup helper for `CCC 2476` (xref `2152`). -/
def node2476 : ParagraphNode := p3Chunk15[35]'(by decide)

/-- Lookup helper for `CCC 2479` (xref `1753`). -/
def node2479 : ParagraphNode := p3Chunk15[38]'(by decide)

/-- Lookup helper for `CCC 2482` (xref `392`). -/
def node2482 : ParagraphNode := p3Chunk15[41]'(by decide)

/-- Lookup helper for `CCC 2484` (xref `1750`). -/
def node2484 : ParagraphNode := p3Chunk15[43]'(by decide)

/-- Lookup helper for `CCC 2485` (xref `1756`). -/
def node2485 : ParagraphNode := p3Chunk15[44]'(by decide)

/-- Lookup helper for `CCC 2486` (xref `1607`). -/
def node2486 : ParagraphNode := p3Chunk15[45]'(by decide)

/-- Lookup helper for `CCC 2487` (xrefs `1459, 2412`). -/
def node2487 : ParagraphNode := p3Chunk15[46]'(by decide)

/-- Lookup helper for `CCC 2488` (xref `1740`). -/
def node2488 : ParagraphNode := p3Chunk15[47]'(by decide)

/-- Lookup helper for `CCC 2489` (xref `2284`). -/
def node2489 : ParagraphNode := p3Chunk15[48]'(by decide)

/-- Lookup helper for `CCC 2490` (`R2_SACRAMENTAL`, `sec=[R3_DEONTIC]`, xref `1467`). -/
def node2490 : ParagraphNode := p3Chunk15[49]'(by decide)

/-- Lookup helper for `CCC 2492` (xref `2522`). -/
def node2492 : ParagraphNode := p3Chunk16[1]'(by decide)

/-- Lookup helper for `CCC 2493` (`R4_PASTORAL`, `sec=[R3_DEONTIC]`). -/
def node2493 : ParagraphNode := p3Chunk16[2]'(by decide)

/-- Lookup helper for `CCC 2494` (xref `1906`). -/
def node2494 : ParagraphNode := p3Chunk16[3]'(by decide)

/-- Lookup helper for `CCC 2495` (xref `906`). -/
def node2495 : ParagraphNode := p3Chunk16[4]'(by decide)

/-- Lookup helper for `CCC 2496` (xref `2525`). -/
def node2496 : ParagraphNode := p3Chunk16[5]'(by decide)

/-- Lookup helper for `CCC 2498` (xrefs `2237, 2286`). -/
def node2498 : ParagraphNode := p3Chunk16[7]'(by decide)

/-- Lookup helper for `CCC 2499` (xref `1903`). -/
def node2499 : ParagraphNode := p3Chunk16[8]'(by decide)

/-- Lookup helper for `CCC 2500` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY]`, xrefs `1804, 2129, 341`). -/
def node2500 : ParagraphNode := p3Chunk16[9]'(by decide)

/-- Lookup helper for `CCC 2501` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY]`, xref `339`). -/
def node2501 : ParagraphNode := p3Chunk16[10]'(by decide)

/-- Lookup helper for `CCC 2502` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY]`, Scripture footnote). -/
def node2502 : ParagraphNode := p3Chunk16[11]'(by decide)

/-- Lookup helper for `CCC 2503` (`R4_PASTORAL`, `sec=[R2_SACRAMENTAL, R3_DEONTIC]`). -/
def node2503 : ParagraphNode := p3Chunk16[12]'(by decide)

/-- Lookup helper for `CCC 2504` (`sec=[R1_ONTOLOGY]`, In Brief `B68`). -/
def node2504 : ParagraphNode := p3Chunk16[13]'(by decide)

/-- Lookup helper for `CCC 2511` (`R2_SACRAMENTAL`, `sec=[R3_DEONTIC]`, In Brief `B68`). -/
def node2511 : ParagraphNode := p3Chunk16[20]'(by decide)

/-- Lookup helper for `CCC 2513` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY, R2_SACRAMENTAL]`, In Brief `B68`). -/
def node2513 : ParagraphNode := p3Chunk16[22]'(by decide)

theorem eighthCmdNodes_length : eighthCmdNodes.length = 50 := rfl

theorem eighthCmdNodes_consecutive : isConsecutiveFrom 2464 eighthCmdNodes = true := by
  decide

theorem eighthCmdNodes_all_valid : eighthCmdNodes.all nodeValid = true := by
  decide

theorem eighthCmd_register_counts :
    eighthCmdNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    eighthCmdNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 2 ∧
    eighthCmdNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 39 ∧
    eighthCmdNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 7 := by
  decide

theorem eighthCmd_secondary_register_counts :
    eighthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 6 ∧
    eighthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 3 ∧
    eighthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 7 ∧
    eighthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 := by
  decide

theorem eighthCmd_secondary_registers_exact :
    node2465.secondaryRegisters = [.R3_DEONTIC] ∧
    node2466.secondaryRegisters = [.R3_DEONTIC] ∧
    node2467.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2470.secondaryRegisters = [.R4_PASTORAL] ∧
    node2472.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node2473.secondaryRegisters = [.R4_PASTORAL] ∧
    node2474.secondaryRegisters = [.R3_DEONTIC] ∧
    node2490.secondaryRegisters = [.R3_DEONTIC] ∧
    node2493.secondaryRegisters = [.R3_DEONTIC] ∧
    node2500.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2501.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2502.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2503.secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    node2504.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2511.secondaryRegisters = [.R3_DEONTIC] ∧
    node2513.secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] := by
  decide

theorem eighthCmd_marginCrossRefs_exact :
    node2465.marginCrossRefs = [215] ∧
    node2466.marginCrossRefs = [2153] ∧
    node2467.marginCrossRefs = [2104] ∧
    node2468.marginCrossRefs = [1458] ∧
    node2469.marginCrossRefs = [1807] ∧
    node2471.marginCrossRefs = [1816] ∧
    node2472.marginCrossRefs = [1807, 863, 905] ∧
    node2473.marginCrossRefs = [1258, 1808, 852] ∧
    node2474.marginCrossRefs = [1011] ∧
    node2476.marginCrossRefs = [2152] ∧
    node2479.marginCrossRefs = [1753] ∧
    node2482.marginCrossRefs = [392] ∧
    node2484.marginCrossRefs = [1750] ∧
    node2485.marginCrossRefs = [1756] ∧
    node2486.marginCrossRefs = [1607] ∧
    node2487.marginCrossRefs = [1459, 2412] ∧
    node2488.marginCrossRefs = [1740] ∧
    node2489.marginCrossRefs = [2284] ∧
    node2490.marginCrossRefs = [1467] ∧
    node2492.marginCrossRefs = [2522] ∧
    node2494.marginCrossRefs = [1906] ∧
    node2495.marginCrossRefs = [906] ∧
    node2496.marginCrossRefs = [2525] ∧
    node2498.marginCrossRefs = [2237, 2286] ∧
    node2499.marginCrossRefs = [1903] ∧
    node2500.marginCrossRefs = [1804, 2129, 341] ∧
    node2501.marginCrossRefs = [339] := by
  decide

theorem eighthCmd_marginCrossRefs_count :
    (eighthCmdNodes.map (fun n => n.marginCrossRefs.length)).sum = 35 := by
  decide

theorem eighthCmd_inBriefBlock_68_spec :
    inBriefBlock_68.blockId = "B68" ∧
    inBriefBlock_68.pillar = 3 ∧
    inBriefBlock_68.inBriefIds.length = 10 ∧
    inBriefBlock_68.bodyIds.length = 40 ∧
    inBriefBlock_68.isCrossArticle = false ∧
    blockValid inBriefBlock_68 = true := by
  decide

/-!
### 1. Living in Truth (`CCC 2464..2470`)
@provenance ccc_id=2464 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2465 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=2466 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=2467 span=0..420 register=R3_DEONTIC
@provenance ccc_id=2468 span=0..265 register=R3_DEONTIC
@provenance ccc_id=2469 span=0..393 register=R3_DEONTIC
@provenance ccc_id=2470 span=0..267 register=R3_DEONTIC
-/

/-- Modes contrasting authentic truthfulness with speech-and-deed counterfeits. -/
inductive TruthfulnessKind where
  | sincereTruthfulness
  | duplicity
  | dissimulation
  | hypocrisy
  deriving DecidableEq, Repr, BEq

/-- Foundational theology and moral virtue of truthfulness. -/
structure TruthFoundation where
  creator : CreatorDomain
  creature : CreatureDomain
  preceptPolarity : MoralPreceptPolarity
  virtueHabit : VirtueHabit
  forbidsMisrepresentingTruth : Bool
  offensesHarmCovenantFidelity : Bool
  godIsSourceOfAllTruth : Bool
  christManifestsFullDivineTruth : Bool
  spiritLeadsIntoAllTruth : Bool
  unconditionalSimpleYesNoNorm : Bool
  humanNatureInclinedToSeekTruth : Bool
  moralDutyToSeekAndAdhereToTruth : Bool
  exemplarConduct : TruthfulnessKind
  sincereInDeedsAndWords : Bool
  guardsAgainstDuplicityDissimulationHypocrisy : Bool
  mutualConfidenceSustainsSociety : Bool
  keepsJustMeanCandorAndDiscretion : Bool
  discipleshipAbidesInTruthSimplicity : Bool
  linkedCrossRef215 : Nat
  linkedCrossRef2153 : Nat
  linkedCrossRef2104 : Nat
  linkedCrossRef1458 : Nat
  linkedCrossRef1807 : Nat

/-- Canonical check for `TruthFoundation`. -/
def TruthFoundation.isCanonical (tf : TruthFoundation) : Bool :=
  tf.creator.isInfinite &&
  tf.creator.isSimple &&
  tf.creator.isEternal &&
  tf.creature.isFinite &&
  tf.preceptPolarity.isCanonical &&
  tf.virtueHabit.isCanonical &&
  tf.forbidsMisrepresentingTruth &&
  tf.offensesHarmCovenantFidelity &&
  tf.godIsSourceOfAllTruth &&
  tf.christManifestsFullDivineTruth &&
  tf.spiritLeadsIntoAllTruth &&
  tf.unconditionalSimpleYesNoNorm &&
  tf.humanNatureInclinedToSeekTruth &&
  tf.moralDutyToSeekAndAdhereToTruth &&
  (tf.exemplarConduct == .sincereTruthfulness) &&
  tf.sincereInDeedsAndWords &&
  tf.guardsAgainstDuplicityDissimulationHypocrisy &&
  tf.mutualConfidenceSustainsSociety &&
  tf.keepsJustMeanCandorAndDiscretion &&
  tf.discipleshipAbidesInTruthSimplicity &&
  (tf.linkedCrossRef215 == 215) &&
  (tf.linkedCrossRef2153 == 2153) &&
  (tf.linkedCrossRef2104 == 2104) &&
  (tf.linkedCrossRef1458 == 1458) &&
  (tf.linkedCrossRef1807 == 1807)

/-- Divine source of truth and finite human seekers remain distinct ontological domains. -/
theorem truthFoundation_creator_ne_creature (tf : TruthFoundation) :
    DomainSubject.divine tf.creator ≠ DomainSubject.creature tf.creature :=
  creator_ne_creature tf.creator tf.creature

/-- Authentic truthfulness differs from duplicity, dissimulation, and hypocrisy. -/
theorem truthfulness_distinct_from_counterfeits :
    TruthfulnessKind.sincereTruthfulness ≠ .duplicity ∧
    TruthfulnessKind.sincereTruthfulness ≠ .dissimulation ∧
    TruthfulnessKind.sincereTruthfulness ≠ .hypocrisy := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-!
### 2. Bearing Witness to the Truth & Martyrdom (`CCC 2471..2474`)
@provenance ccc_id=2471 span=0..376 register=R3_DEONTIC
@provenance ccc_id=2472 span=0..552 register=R3_DEONTIC
@provenance ccc_id=2473 span=0..397 register=R3_DEONTIC
@provenance ccc_id=2474 span=0..931 register=R4_PASTORAL
-/

/-- Modes of Christian testimony to the truth of the faith. -/
inductive WitnessMode where
  | ordinaryLifeWitness
  | explicitFaithProfession
  | martyrdomUntoDeath
  deriving DecidableEq, Repr, BEq

/-- Witness to Christ rooted in Baptism/Confirmation, culminating in martyrdom. -/
structure ChristianWitnessModel where
  unequivocalConfessionRequired : Bool
  clearConscienceTowardGodAndOthers : Bool
  transmitsFaithByWordAndDeed : Bool
  witnessIsActOfJustice : Bool
  flowsFromBaptismAndConfirmation : Bool
  martyrdomMode : WitnessMode
  martyrdomIsSupremeWitness : Bool
  unitedToChristByCharity : Bool
  enduresDeathByFortitude : Bool
  extraordinaryBaptismOfBlood : ExtraordinaryGraceWitness
  martyrActsAnchor2474 : PastoralAnchor
  anchor2474Exact : martyrActsAnchor2474.node = node2474
  linkedCrossRef1816 : Nat
  linkedCrossRef863 : Nat
  linkedCrossRef1258 : Nat
  linkedCrossRef1011 : Nat

/-- Canonical check for `ChristianWitnessModel`. -/
def ChristianWitnessModel.isCanonical (w : ChristianWitnessModel) : Bool :=
  w.unequivocalConfessionRequired &&
  w.clearConscienceTowardGodAndOthers &&
  w.transmitsFaithByWordAndDeed &&
  w.witnessIsActOfJustice &&
  w.flowsFromBaptismAndConfirmation &&
  (w.martyrdomMode == .martyrdomUntoDeath) &&
  w.martyrdomIsSupremeWitness &&
  w.unitedToChristByCharity &&
  w.enduresDeathByFortitude &&
  w.extraordinaryBaptismOfBlood.isCanonical &&
  (w.extraordinaryBaptismOfBlood.mode == .baptismOfBlood) &&
  (w.linkedCrossRef1816 == 1816) &&
  (w.linkedCrossRef863 == 863) &&
  (w.linkedCrossRef1258 == 1258) &&
  (w.linkedCrossRef1011 == 1011)

/-- Supreme witness (martyrdom) is linked to extraordinary baptism of blood without becoming a sacrament. -/
theorem martyrdom_linked_to_baptism_of_blood (w : ChristianWitnessModel)
    (hcan : w.isCanonical = true) :
    w.martyrdomMode = .martyrdomUntoDeath ∧
    w.extraordinaryBaptismOfBlood.isSacrament = false ∧
    w.extraordinaryBaptismOfBlood.confersFruitsOfBaptism = true ∧
    w.martyrActsAnchor2474.node.cccId = 2474 := by
  simp only [ChristianWitnessModel.isCanonical, ExtraordinaryGraceWitness.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hcan
  have hmode : w.martyrdomMode = .martyrdomUntoDeath := by
    have hb := hcan.1.1.1.1.1.1.1.1.1.2
    cases hm : w.martyrdomMode <;> simp only [hm] at hb ⊢
    · cases hb
    · cases hb
  have hextra := hcan.1.1.1.1.1.2
  have hnsac : w.extraordinaryBaptismOfBlood.isSacrament = false := hextra.1.1.1
  have hfruits : w.extraordinaryBaptismOfBlood.confersFruitsOfBaptism = true := hextra.1.1.2
  have hid : w.martyrActsAnchor2474.node.cccId = 2474 := by
    rw [w.anchor2474Exact]; rfl
  exact ⟨hmode, hnsac, hfruits, hid⟩

/-!
### 3. Offenses Against Truth (`CCC 2475..2486`)
@provenance ccc_id=2475 span=0..234 register=R3_DEONTIC
@provenance ccc_id=2476 span=0..412 register=R3_DEONTIC
@provenance ccc_id=2477 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2478 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2479 span=0..298 register=R3_DEONTIC
@provenance ccc_id=2480 span=0..454 register=R3_DEONTIC
@provenance ccc_id=2481 span=0..147 register=R3_DEONTIC
@provenance ccc_id=2482 span=0..284 register=R3_DEONTIC
@provenance ccc_id=2483 span=0..272 register=R3_DEONTIC
@provenance ccc_id=2484 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2485 span=0..419 register=R3_DEONTIC
@provenance ccc_id=2486 span=0..340 register=R3_DEONTIC
-/

/-- Taxonomy of offenses against truth and neighbor reputation. -/
inductive TruthOffenseKind where
  | falseWitnessInCourt
  | perjuryUnderOath
  | rashJudgment
  | detraction
  | calumny
  | adulationGrave
  | adulationVenial
  | boasting
  | maliciousIrony
  | simpleLie
  | graveLieDeformingTruth
  deriving DecidableEq, Repr, BEq

/-- Structured descriptor distinguishing true-fault disclosure from falsehood and oath-breaking. -/
structure TruthOffenseSpec where
  kind : TruthOffenseKind
  statementIsFalse : Bool
  intentToDeceive : Bool
  madeUnderOath : Bool
  madeInCourt : Bool
  disclosesRealFaultWithoutReason : Bool
  harmsReputationOrHonor : Bool
  accompliceInGraveSin : Bool
  graveInjuryToJusticeOrCharity : Bool
  deriving DecidableEq, Repr, BEq

/-- Gravity tier for truthfulness offenses (`CCC 2480, 2484`). -/
def TruthOffenseSpec.gravity (s : TruthOffenseSpec) : SinGravityKind :=
  match s.kind with
  | .perjuryUnderOath => .mortal
  | .falseWitnessInCourt => .mortal
  | .adulationGrave => .mortal
  | .graveLieDeformingTruth => .mortal
  | _ => if s.graveInjuryToJusticeOrCharity || s.accompliceInGraveSin then .mortal else .venial

/-- Classifier verifying `detraction` discloses real faults while `calumny` deploys falsehood. -/
theorem detraction_differs_from_calumny (d c : TruthOffenseSpec)
    (hd : d.statementIsFalse = false ∧ d.disclosesRealFaultWithoutReason = true)
    (hc : c.statementIsFalse = true ∧ c.harmsReputationOrHonor = true) :
    d.statementIsFalse ≠ c.statementIsFalse ∧ d ≠ c := by
  refine ⟨?_, ?_⟩
  · rw [hd.1, hc.1]; exact Bool.false_ne_true
  · intro heq; subst heq; rw [hd.1] at hc; exact Bool.false_ne_true hc.1

/-- Complete model of offenses against truth, favorable interpretation, and intrinsic malice of lying. -/
structure OffensesAgainstTruthModel where
  putAwayFalsehoodAndSlander : Bool
  falseWitnessViolatesJustice : Bool
  perjuryAggravatedByOath : Bool
  reputationIsNaturalRight : Bool
  favorableInterpretationDuty : Bool
  clarifyAndCorrectWithLove : Bool
  adulationForbiddenWhenAccomplice : Bool
  adulationVenialWhenMerelyAgreeable : Bool
  boastingAndMaliciousIronyCondemned : Bool
  sampleLieAct : MoralAct
  lieIsDeliberate : sampleLieAct.isDeliberate = true
  lieObjectDisordered : sampleLieAct.object.isIntrinsicallyDisordered = true
  lieDisturbsTruthAndTrust : Bool
  graveLieSinInput : SinEvaluationInput
  graveLieIsGrave : graveLieSinInput.graveMatter = true
  graveLieIsKnown : graveLieSinInput.fullKnowledge = true
  graveLieIsDeliberate : graveLieSinInput.deliberateConsent = true
  linkedCrossRef2152 : Nat
  linkedCrossRef1753 : Nat
  linkedCrossRef392 : Nat
  linkedCrossRef1750 : Nat
  linkedCrossRef1756 : Nat
  linkedCrossRef1607 : Nat

/-- Canonical check for `OffensesAgainstTruthModel`. -/
def OffensesAgainstTruthModel.isCanonical (m : OffensesAgainstTruthModel) : Bool :=
  m.putAwayFalsehoodAndSlander &&
  m.falseWitnessViolatesJustice &&
  m.perjuryAggravatedByOath &&
  m.reputationIsNaturalRight &&
  m.favorableInterpretationDuty &&
  m.clarifyAndCorrectWithLove &&
  m.adulationForbiddenWhenAccomplice &&
  m.adulationVenialWhenMerelyAgreeable &&
  m.boastingAndMaliciousIronyCondemned &&
  m.lieDisturbsTruthAndTrust &&
  (m.linkedCrossRef2152 == 2152) &&
  (m.linkedCrossRef1753 == 1753) &&
  (m.linkedCrossRef392 == 392) &&
  (m.linkedCrossRef1750 == 1750) &&
  (m.linkedCrossRef1756 == 1756) &&
  (m.linkedCrossRef1607 == 1607)

/-- Lying is intrinsically disordered and therefore never objectively morally good (`CCC 2485 -> 1756`). -/
theorem lying_intrinsically_disordered_never_good (m : OffensesAgainstTruthModel) :
    m.sampleLieAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good m.sampleLieAct m.lieIsDeliberate m.lieObjectDisordered

/-- A deliberate lie with full knowledge and grave injury to justice or charity is mortal sin (`CCC 2484`). -/
theorem grave_lie_is_mortal_sin (m : OffensesAgainstTruthModel) :
    classifySinGravity m.graveLieSinInput = .mortal :=
  (mortal_iff_three_conditions m.graveLieSinInput).mpr
    ⟨m.graveLieIsGrave, m.graveLieIsKnown, m.graveLieIsDeliberate⟩

/-- Grave adulation (accomplice) and merely agreeable adulation have distinct gravity tiers (`CCC 2480`). -/
theorem adulation_grave_vs_venial_distinct :
    ({ kind := .adulationGrave, statementIsFalse := true, intentToDeceive := true,
       madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := false,
       harmsReputationOrHonor := false, accompliceInGraveSin := true,
       graveInjuryToJusticeOrCharity := false } : TruthOffenseSpec).gravity = .mortal ∧
    ({ kind := .adulationVenial, statementIsFalse := false, intentToDeceive := false,
       madeUnderOath := false, madeInCourt := false, disclosesRealFaultWithoutReason := false,
       harmsReputationOrHonor := false, accompliceInGraveSin := false,
       graveInjuryToJusticeOrCharity := false } : TruthOffenseSpec).gravity = .venial := by
  decide

/-!
### 4. Reparation (`CCC 2487`)
@provenance ccc_id=2487 span=0..549 register=R3_DEONTIC
-/

/-- Duty to repair harm caused by offenses against justice, truth, and reputation. -/
structure ReparationDuty where
  offenseAlreadyForgiven : Bool
  publicReparationPossible : Bool
  directCompensationPossible : Bool
  reparationRequiredInConscience : Bool
  secretReparationIfPublicImpossible : Bool
  moralSatisfactionIfDirectImpossible : Bool
  coversReputationDamage : Bool
  proportionedToDamageExtent : Bool
  linkedCrossRef1459 : Nat
  linkedCrossRef2412 : Nat

/-- Canonical check enforcing reparation even after forgiveness. -/
def ReparationDuty.isCanonical (r : ReparationDuty) : Bool :=
  r.reparationRequiredInConscience &&
  r.secretReparationIfPublicImpossible &&
  r.moralSatisfactionIfDirectImpossible &&
  r.coversReputationDamage &&
  r.proportionedToDamageExtent &&
  (r.linkedCrossRef1459 == 1459) &&
  (r.linkedCrossRef2412 == 2412)

/-- Forgiveness does not extinguish the conscience duty of reparation (`CCC 2487`). -/
theorem forgiveness_does_not_extinguish_reparation (r : ReparationDuty)
    (hcan : r.isCanonical = true) (hforgiven : r.offenseAlreadyForgiven = true) :
    r.offenseAlreadyForgiven = true ∧
    r.reparationRequiredInConscience = true ∧
    r.coversReputationDamage = true := by
  simp only [ReparationDuty.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hforgiven, hcan.1.1.1.1.1.1, hcan.1.1.1.2⟩

/-!
### 5. Bounded Truth Communication, Sacramental Seal & Secrets (`CCC 2488..2492`)
@provenance ccc_id=2488 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2489 span=0..443 register=R3_DEONTIC
@provenance ccc_id=2490 span=0..259 register=R2_SACRAMENTAL
@provenance ccc_id=2491 span=0..570 register=R3_DEONTIC
@provenance ccc_id=2492 span=0..406 register=R3_DEONTIC
-/

/-- Distinction between the absolute sacramental seal and ordinary/professional secrets. -/
inductive SecretKind where
  | sacramentalConfessionSeal
  | professionalSecret
  | prejudicialPrivateConfidence
  deriving DecidableEq, Repr, BEq

/-- True iff the secret admits an extraordinary grave-harm disclosure exception (`CCC 2490..2491`). -/
def SecretKind.admitsGraveHarmException : SecretKind → Bool
  | .sacramentalConfessionSeal => false
  | .professionalSecret => true
  | .prejudicialPrivateConfidence => true

/-- Discretion, sacramental seal (`SacramentsExt.PenanceActConfig`), and privacy reserve. -/
structure CommunicationDiscretionModel where
  rightToTruthNotUnconditional : Bool
  fraternalLoveGuidesDisclosure : Bool
  safetyPrivacyCommonGoodJustifySilence : Bool
  scandalAvoidanceCommandsDiscretion : Bool
  penanceConfig : PenanceActConfig
  penanceAbsolutionValid : penanceConfig.isValidAbsolution = true
  professionalSecretsPreservedNormally : Bool
  professionalGraveHarmExceptionBounded : Bool
  prejudicialInfoRequiresGraveProportionateReason : Bool
  mediaReserveForPrivateLives : Bool
  linkedCrossRef1740 : Nat
  linkedCrossRef2284 : Nat
  linkedCrossRef1467 : Nat
  linkedCrossRef2522 : Nat

/-- Canonical check for `CommunicationDiscretionModel`. -/
def CommunicationDiscretionModel.isCanonical (c : CommunicationDiscretionModel) : Bool :=
  c.rightToTruthNotUnconditional &&
  c.fraternalLoveGuidesDisclosure &&
  c.safetyPrivacyCommonGoodJustifySilence &&
  c.scandalAvoidanceCommandsDiscretion &&
  c.penanceConfig.sealPreserved &&
  c.professionalSecretsPreservedNormally &&
  c.professionalGraveHarmExceptionBounded &&
  c.prejudicialInfoRequiresGraveProportionateReason &&
  c.mediaReserveForPrivateLives &&
  (c.linkedCrossRef1740 == 1740) &&
  (c.linkedCrossRef2284 == 2284) &&
  (c.linkedCrossRef1467 == 1467) &&
  (c.linkedCrossRef2522 == 2522)

/-- The sacramental seal admits zero exceptions—strictly stronger than professional secrets (`CCC 2490..2491`). -/
theorem sacramental_seal_stricter_than_professional_secret (c : CommunicationDiscretionModel) :
    c.penanceConfig.sacramentalSeal = true ∧
    c.penanceConfig.sealDisclosurePermitted = false ∧
    SecretKind.sacramentalConfessionSeal.admitsGraveHarmException = false ∧
    SecretKind.professionalSecret.admitsGraveHarmException = true ∧
    SecretKind.sacramentalConfessionSeal ≠ SecretKind.professionalSecret := by
  have hs := seal_inviolable c.penanceAbsolutionValid
  refine ⟨hs.1, hs.2, rfl, rfl, ?_⟩
  intro h; cases h

/-!
### 6. Social Communications Media & Civil Authority (`CCC 2493..2499`)
@provenance ccc_id=2493 span=0..276 register=R4_PASTORAL
@provenance ccc_id=2494 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2495 span=0..362 register=R3_DEONTIC
@provenance ccc_id=2496 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2497 span=0..319 register=R3_DEONTIC
@provenance ccc_id=2498 span=0..811 register=R3_DEONTIC
@provenance ccc_id=2499 span=0..327 register=R3_DEONTIC
-/

/-- Ethics of information media, journalism, public authority, and anti-totalitarianism. -/
structure SocialCommunicationsEthics where
  socialJustice : SocialJusticePrinciples
  lawHierarchy : LawHierarchy
  mediaRoleAnchor2493 : PastoralAnchor
  anchor2493Exact : mediaRoleAnchor2493.node = node2493
  servesCommonGood : Bool
  societyHasRightToTrueFreeJustInfo : Bool
  honestGatheringAndDignityRespected : Bool
  allMembersPromoteSoundPublicOpinion : Bool
  usersPracticeModerationAndVigilance : Bool
  journalistsServeTruthWithoutDefamation : Bool
  authoritySafeguardsFreedomOfInfo : Bool
  authorityPunishesPrivacyReputationBreach : Bool
  noDisinformationManipulation : Bool
  condemnsTotalitarianTruthFalsification : Bool
  linkedCrossRef1906 : Nat
  linkedCrossRef906 : Nat
  linkedCrossRef2525 : Nat
  linkedCrossRef2237 : Nat
  linkedCrossRef2286 : Nat
  linkedCrossRef1903 : Nat

/-- Canonical check for `SocialCommunicationsEthics`. -/
def SocialCommunicationsEthics.isCanonical (sc : SocialCommunicationsEthics) : Bool :=
  sc.socialJustice.isCanonical &&
  sc.lawHierarchy.isCanonical &&
  sc.servesCommonGood &&
  sc.societyHasRightToTrueFreeJustInfo &&
  sc.honestGatheringAndDignityRespected &&
  sc.allMembersPromoteSoundPublicOpinion &&
  sc.usersPracticeModerationAndVigilance &&
  sc.journalistsServeTruthWithoutDefamation &&
  sc.authoritySafeguardsFreedomOfInfo &&
  sc.authorityPunishesPrivacyReputationBreach &&
  sc.noDisinformationManipulation &&
  sc.condemnsTotalitarianTruthFalsification &&
  (sc.linkedCrossRef1906 == 1906) &&
  (sc.linkedCrossRef906 == 906) &&
  (sc.linkedCrossRef2525 == 2525) &&
  (sc.linkedCrossRef2237 == 2237) &&
  (sc.linkedCrossRef2286 == 2286) &&
  (sc.linkedCrossRef1903 == 1903)

/-- Totalitarian disinformation violates both moral order and social justice (`CCC 2498..2499`). -/
theorem media_ethics_blocks_totalitarian_disinformation (sc : SocialCommunicationsEthics)
    (hcan : sc.isCanonical = true) :
    sc.noDisinformationManipulation = true ∧
    sc.condemnsTotalitarianTruthFalsification = true ∧
    sc.mediaRoleAnchor2493.node.cccId = 2493 := by
  simp only [SocialCommunicationsEthics.isCanonical, Bool.and_eq_true] at hcan
  refine ⟨hcan.1.1.1.1.1.1.1.2, hcan.1.1.1.1.1.1.2, ?_⟩
  rw [sc.anchor2493Exact]; rfl

/-!
### 7. Truth, Beauty, and Sacred Art (`CCC 2500..2503`)
@provenance ccc_id=2500 span=0..1450 register=R4_PASTORAL
@provenance ccc_id=2501 span=0..830 register=R4_PASTORAL
@provenance ccc_id=2502 span=0..594 register=R4_PASTORAL
@provenance ccc_id=2503 span=0..318 register=R4_PASTORAL
-/

/-- Structural and pastoral anchoring of truth, beauty, artistic vocation, and sacred art. -/
structure TruthBeautySacredArt where
  splendorOfTruthAnchor2500 : LiturgicalPrayerAnchor
  anchor2500Exact : splendorOfTruthAnchor2500.anchor.node = node2500
  artisticVocationAnchor2501 : LiturgicalPrayerAnchor
  anchor2501Exact : artisticVocationAnchor2501.anchor.node = node2501
  sacredArtBeautyAnchor2502 : LiturgicalPrayerAnchor
  anchor2502Exact : sacredArtBeautyAnchor2502.anchor.node = node2502
  bishopsStewardshipAnchor2503 : PastoralAnchor
  anchor2503Exact : bishopsStewardshipAnchor2503.node = node2503
  artOrderedToUltimateEnd : Bool
  sacredArtEvokesTranscendentMystery : Bool
  bishopsPromoteAuthenticAndRemoveUnfit : Bool
  linkedCrossRef1804 : Nat
  linkedCrossRef341 : Nat
  linkedCrossRef339 : Nat

/-- Canonical check for `TruthBeautySacredArt`. -/
def TruthBeautySacredArt.isCanonical (tb : TruthBeautySacredArt) : Bool :=
  tb.artOrderedToUltimateEnd &&
  tb.sacredArtEvokesTranscendentMystery &&
  tb.bishopsPromoteAuthenticAndRemoveUnfit &&
  (tb.linkedCrossRef1804 == 1804) &&
  (tb.linkedCrossRef341 == 341) &&
  (tb.linkedCrossRef339 == 339)

theorem sacred_art_anchors_verified (tb : TruthBeautySacredArt) :
    tb.splendorOfTruthAnchor2500.anchor.node.cccId = 2500 ∧
    tb.artisticVocationAnchor2501.anchor.node.cccId = 2501 ∧
    tb.sacredArtBeautyAnchor2502.anchor.node.cccId = 2502 ∧
    tb.bishopsStewardshipAnchor2503.node.cccId = 2503 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tb.anchor2500Exact]; rfl
  · rw [tb.anchor2501Exact]; rfl
  · rw [tb.anchor2502Exact]; rfl
  · rw [tb.anchor2503Exact]; rfl

/-!
### 8. *In Brief* `B68` (`CCC 2504..2513`) & Explicit Bridge Premises
@provenance ccc_id=2504 span=0..195 register=R3_DEONTIC
@provenance ccc_id=2505 span=0..168 register=R3_DEONTIC
@provenance ccc_id=2506 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2507 span=0..103 register=R3_DEONTIC
@provenance ccc_id=2508 span=0..86 register=R3_DEONTIC
@provenance ccc_id=2509 span=0..59 register=R3_DEONTIC
@provenance ccc_id=2510 span=0..145 register=R3_DEONTIC
@provenance ccc_id=2511 span=0..151 register=R2_SACRAMENTAL
@provenance ccc_id=2512 span=0..165 register=R3_DEONTIC
@provenance ccc_id=2513 span=0..333 register=R4_PASTORAL
-/

/-- Integrated Eighth Commandment doctrinal system spanning `CCC 2464..2513`. -/
structure EighthCommandmentSystem where
  truthFoundation : TruthFoundation
  witness : ChristianWitnessModel
  offenses : OffensesAgainstTruthModel
  reparation : ReparationDuty
  discretion : CommunicationDiscretionModel
  communications : SocialCommunicationsEthics
  sacredArt : TruthBeautySacredArt
  inBriefArtAnchor2513 : PastoralAnchor
  anchor2513Exact : inBriefArtAnchor2513.node = node2513

/-- Complete canonical validity predicate across all subsections of `P3_24`. -/
def EighthCommandmentSystem.isCanonical (sys : EighthCommandmentSystem) : Bool :=
  sys.truthFoundation.isCanonical &&
  sys.witness.isCanonical &&
  sys.offenses.isCanonical &&
  sys.reparation.isCanonical &&
  sys.discretion.isCanonical &&
  sys.communications.isCanonical &&
  sys.sacredArt.isCanonical

/-- Explicit bridge premise: divine truth foundation entails the Decalogue/new-creation pairing (`B68:2504`). -/
def BridgePremise_TruthGroundedInDecalogueAndNewSelf (sys : EighthCommandmentSystem) : Prop :=
  sys.truthFoundation.isCanonical = true →
  sys.truthFoundation.forbidsMisrepresentingTruth = true ∧
  sys.truthFoundation.christManifestsFullDivineTruth = true

/-- Explicit bridge premise: fraternal love disclosure rule aligns with the golden rule (`B68:2510`). -/
def BridgePremise_GoldenRuleGovernsDisclosure (sys : EighthCommandmentSystem) : Prop :=
  sys.discretion.fraternalLoveGuidesDisclosure = true →
  sys.discretion.rightToTruthNotUnconditional = true

/-- Explicit bridge premise: combining inviolable seal with bounded professional secrets (`B68:2511`). -/
def BridgePremise_SealCombinedWithProfessionalConfidentiality (sys : EighthCommandmentSystem) : Prop :=
  sys.discretion.penanceConfig.sealDisclosurePermitted = false →
  sys.discretion.professionalSecretsPreservedNormally = true ∧
  sys.discretion.prejudicialInfoRequiresGraveProportionateReason = true

/-- Explicit bridge premise: sacred art vocation ordered toward praise of infinite divine beauty (`B68:2513`). -/
def BridgePremise_SacredArtExpressesInfiniteBeauty (sys : EighthCommandmentSystem) : Prop :=
  sys.sacredArt.sacredArtEvokesTranscendentMystery = true →
  sys.inBriefArtAnchor2513.node.cccId = 2513

/-- Conjunctive summary of all ten *In Brief* `B68` propositions (`CCC 2504..2513`). -/
structure InBriefB68Summary (sys : EighthCommandmentSystem) : Prop where
  ib2504_noFalseWitnessAndNewSelf :
    sys.truthFoundation.forbidsMisrepresentingTruth = true ∧
    sys.truthFoundation.christManifestsFullDivineTruth = true
  ib2505_truthfulnessVirtue :
    sys.truthFoundation.sincereInDeedsAndWords = true ∧
    sys.truthFoundation.guardsAgainstDuplicityDissimulationHypocrisy = true
  ib2506_witnessAndMartyrdom :
    sys.witness.unequivocalConfessionRequired = true ∧
    sys.witness.martyrdomIsSupremeWitness = true
  ib2507_reputationProtected :
    sys.offenses.reputationIsNaturalRight = true
  ib2508_lyingDefinedAndEvil :
    sys.offenses.sampleLieAct.evaluateObjective = .morallyEvil
  ib2509_reparationRequired :
    sys.reparation.reparationRequiredInConscience = true
  ib2510_discerningDisclosure :
    sys.discretion.rightToTruthNotUnconditional = true
  ib2511_sealAndSecrets :
    sys.discretion.penanceConfig.sealDisclosurePermitted = false ∧
    sys.discretion.professionalSecretsPreservedNormally = true ∧
    sys.discretion.prejudicialInfoRequiresGraveProportionateReason = true
  ib2512_infoRightAndUserDiscipline :
    sys.communications.societyHasRightToTrueFreeJustInfo = true ∧
    sys.communications.usersPracticeModerationAndVigilance = true
  ib2513_sacredArtAnchor :
    sys.inBriefArtAnchor2513.node.cccId = 2513

/-- *In Brief* `B68` entailment proved cleanly from body doctrine plus explicit named bridge premises. -/
theorem eighthCommandment_entails_inBriefB68 (sys : EighthCommandmentSystem)
    (hcan : sys.isCanonical = true)
    (hbp1 : BridgePremise_TruthGroundedInDecalogueAndNewSelf sys)
    (hbp2 : BridgePremise_GoldenRuleGovernsDisclosure sys)
    (hbp3 : BridgePremise_SealCombinedWithProfessionalConfidentiality sys)
    (hbp4 : BridgePremise_SacredArtExpressesInfiniteBeauty sys) :
    InBriefB68Summary sys := by
  simp only [EighthCommandmentSystem.isCanonical, Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨⟨htf, hwit⟩, hoff⟩, hrep⟩, hdisc⟩, hcomm⟩, hart⟩
  have htf' := htf
  simp only [TruthFoundation.isCanonical, Bool.and_eq_true] at htf'
  have hwit' := hwit
  simp only [ChristianWitnessModel.isCanonical, Bool.and_eq_true] at hwit'
  have hoff' := hoff
  simp only [OffensesAgainstTruthModel.isCanonical, Bool.and_eq_true] at hoff'
  have hrep' := hrep
  simp only [ReparationDuty.isCanonical, Bool.and_eq_true] at hrep'
  have hdisc' := hdisc
  simp only [CommunicationDiscretionModel.isCanonical, Bool.and_eq_true] at hdisc'
  have hcomm' := hcomm
  simp only [SocialCommunicationsEthics.isCanonical, Bool.and_eq_true] at hcomm'
  have hart' := hart
  simp only [TruthBeautySacredArt.isCanonical, Bool.and_eq_true] at hart'
  have hseal := (sacramental_seal_stricter_than_professional_secret sys.discretion).2.1
  exact {
    ib2504_noFalseWitnessAndNewSelf := hbp1 htf
    ib2505_truthfulnessVirtue := ⟨htf'.1.1.1.1.1.1.1.1.1.2, htf'.1.1.1.1.1.1.1.1.2⟩
    ib2506_witnessAndMartyrdom := ⟨hwit'.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hwit'.1.1.1.1.1.1.1.1.2⟩
    ib2507_reputationProtected := hoff'.1.1.1.1.1.1.1.1.1.1.1.1.2
    ib2508_lyingDefinedAndEvil := lying_intrinsically_disordered_never_good sys.offenses
    ib2509_reparationRequired := hrep'.1.1.1.1.1.1
    ib2510_discerningDisclosure := hbp2 hdisc'.1.1.1.1.1.1.1.1.1.1.1.2
    ib2511_sealAndSecrets := ⟨hseal, (hbp3 hseal).1, (hbp3 hseal).2⟩
    ib2512_infoRightAndUserDiscipline := ⟨hcomm'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hcomm'.1.1.1.1.1.1.1.1.1.1.1.2⟩
    ib2513_sacredArtAnchor := hbp4 hart'.1.1.1.1.2
  }

/-! ### Constructive Non-Degenerate Satisfiability Witness -/

private def sampleCreator : CreatorDomain :=
  { label := "GodOfTruth", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "HumanSpeaker", isFinite := true, isComposite := true, isTemporal := true,
    isSexDifferentiated := true, isFallible := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true, actualGrace := true, gratuitouslyGiven := true,
    indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace, faith := true, hope := true, charity := true,
    adoptedFilialStatus := true }

private def sampleVirtueHabit : VirtueHabit :=
  { Virtue := SampleVirtueKind,
    cardinalExemplar := .prudence,
    theologicalExemplar := .charity,
    distinctVirtueOrders := (by intro h; cases h),
    originOf := fun | .prudence => .acquiredByHumanEffort | .charity => .infusedByGod,
    originCardinal := rfl,
    originTheological := rfl,
    isFirmHabitualDisposition := true,
    prudenceGovernsOtherCardinals := true,
    charityIsFormOfVirtues := true,
    rootedInSupernaturalLife := sampleSupernaturalLife }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noFalseWitness", polarity := .negativeUniversal,
        bindsSemperEtProSemper := true, admitsNoProportionateException := true,
        permitsPrudentialApplication := false },
    positiveSample :=
      { label := "speakTruthInCharity", polarity := .positiveAffirmative,
        bindsSemperEtProSemper := false, admitsNoProportionateException := false,
        permitsPrudentialApplication := true },
    distinctPolarities := (by intro h; cases h),
    negativeAlwaysBinding := ⟨rfl, rfl⟩,
    decalogueIsOrganicWhole := true,
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleLieMoralAct : MoralAct :=
  { isDeliberate := true,
    followedConscienceJudgment := false,
    conscience :=
      { attunedToObjectiveOrder := false, invincibleIgnorance := false,
        culpableNegligence := true, followsJudgmentInGoodFaith := false },
    object :=
      { objectLabel := "intentionalFalsehood", conformsToTrueGood := false,
        intrinsicallyEvil := false, intrinsicallyDisordered := true },
    intention :=
      { voluntary :=
          { isDeliberate := true,
            primaryEnd :=
              { targetLabel := "deceiveNeighbor", conformsToTrueGood := false,
                orderedToUltimateEnd := false, isIntrinsicallyEvil := false },
            secondaryEnds := [],
            directedToEcclesialAct := false } },
    circumstances := [] }

private def samplePenanceConfig : PenanceActConfig :=
  { baseConfig :=
      { sacrament := .penance,
        matter := { kind := .penance, isProperMatter := true, physicalSign := "penitentActs" },
        form := { kind := .penance, isProperForm := true, trinitarianInvocation := true },
        minister := { role := .priest, isInStateOfGrace := true,
                      hasCanonicalJurisdictionOrNecessity := true },
        intention :=
          { voluntary :=
              { isDeliberate := true,
                primaryEnd :=
                  { targetLabel := "absolvePenitent", conformsToTrueGood := true,
                    orderedToUltimateEnd := true, isIntrinsicallyEvil := false },
                secondaryEnds := [],
                directedToEcclesialAct := true },
            toDoWhatChurchDoes := true },
        recipient :=
          { isLivingHuman := true, eligibleRecipient := true,
            hasFaithOrEcclesialProxy := true, freeOfMoralObstacle := true,
            openToGrace := true },
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } },
    penitentActs :=
      { contrition := .imperfectAttrition, integralConfession := true,
        firmPurposeOfAmendment := true, willingnessForSatisfaction := true },
    wordsOfAbsolutionSpoken := true,
    hasCanonicalFaculty := true,
    inDangerOfDeath := false,
    sacramentalSeal := true,
    sealDisclosurePermitted := false }

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel,
    eternalLaw := .eternalLaw, naturalLaw := .naturalLaw,
    oldLaw := .oldLaw, newLaw := .newLaw,
    eternalNeNatural := (by intro h; cases h),
    naturalNeOld := (by intro h; cases h),
    oldNeNew := (by intro h; cases h),
    eternalNeOld := (by intro h; cases h),
    eternalNeNew := (by intro h; cases h),
    naturalNeNew := (by intro h; cases h),
    naturalParticipatesInEternal := true,
    naturalUniversalImmutable := true,
    newLawFulfilsOldLaw := true,
    newLawIsLawOfGraceAndCharity := true,
    humanLawBindingIffConsistentWithNatural := true }

private def sampleSocialJustice : SocialJusticePrinciples :=
  { commonGoodHasThreeElements := true,
    subsidiarityProtectsLowerCommunities := true,
    solidarityUnitesHumanFamily := true,
    authorityDerivesFromMoralOrder := true,
    propertyMode := .privatePropertySubordinated,
    propertySubordinatedToUniversalDestination := rfl,
    privatePropertyLegitimateYetNotAbsolute := true,
    deathPenaltyInadmissibleInModernContext := true,
    justWageOwedInJustice := true,
    legitimateDefenseBoundedByDoubleEffect :=
      { chosenObjectGoodOrNeutral := true, evilEffectUnintendedSideEffect := true,
        goodEffectNotViaEvilMeans := true, proportionatelyGraveReason := true } }

private def sampleAnchor2474 : PastoralAnchor :=
  { node := node2474,
    span := { cccId := 2474, spanStart := 0, spanEnd := 931, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

private def sampleAnchor2493 : PastoralAnchor :=
  { node := node2493,
    span := { cccId := 2493, spanStart := 0, spanEnd := 276, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

private def sampleAnchor2500 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2500,
        span := { cccId := 2500, spanStart := 0, spanEnd := 1450, register := .R4_PASTORAL },
        isPastoral := rfl, validNode := rfl, validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

private def sampleAnchor2501 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2501,
        span := { cccId := 2501, spanStart := 0, spanEnd := 830, register := .R4_PASTORAL },
        isPastoral := rfl, validNode := rfl, validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

private def sampleAnchor2502 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2502,
        span := { cccId := 2502, spanStart := 0, spanEnd := 594, register := .R4_PASTORAL },
        isPastoral := rfl, validNode := rfl, validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

private def sampleAnchor2503 : PastoralAnchor :=
  { node := node2503,
    span := { cccId := 2503, spanStart := 0, spanEnd := 318, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

private def sampleAnchor2513 : PastoralAnchor :=
  { node := node2513,
    span := { cccId := 2513, spanStart := 0, spanEnd := 333, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- Constructive satisfiability witness for the complete `EighthCommandmentSystem`. -/
theorem eighthCommandmentSystem_satisfiable :
    ∃ sys : EighthCommandmentSystem,
      sys.isCanonical = true ∧
      sys.offenses.sampleLieAct.evaluateObjective = .morallyEvil ∧
      sys.discretion.penanceConfig.sealDisclosurePermitted = false ∧
      sys.inBriefArtAnchor2513.node.cccId = 2513 := by
  let sys : EighthCommandmentSystem :=
    { truthFoundation :=
        { creator := sampleCreator, creature := sampleCreature,
          preceptPolarity := samplePreceptPolarity, virtueHabit := sampleVirtueHabit,
          forbidsMisrepresentingTruth := true, offensesHarmCovenantFidelity := true,
          godIsSourceOfAllTruth := true, christManifestsFullDivineTruth := true,
          spiritLeadsIntoAllTruth := true, unconditionalSimpleYesNoNorm := true,
          humanNatureInclinedToSeekTruth := true, moralDutyToSeekAndAdhereToTruth := true,
          exemplarConduct := .sincereTruthfulness, sincereInDeedsAndWords := true,
          guardsAgainstDuplicityDissimulationHypocrisy := true,
          mutualConfidenceSustainsSociety := true, keepsJustMeanCandorAndDiscretion := true,
          discipleshipAbidesInTruthSimplicity := true,
          linkedCrossRef215 := 215, linkedCrossRef2153 := 2153,
          linkedCrossRef2104 := 2104, linkedCrossRef1458 := 1458,
          linkedCrossRef1807 := 1807 },
      witness :=
        { unequivocalConfessionRequired := true, clearConscienceTowardGodAndOthers := true,
          transmitsFaithByWordAndDeed := true, witnessIsActOfJustice := true,
          flowsFromBaptismAndConfirmation := true, martyrdomMode := .martyrdomUntoDeath,
          martyrdomIsSupremeWitness := true, unitedToChristByCharity := true,
          enduresDeathByFortitude := true,
          extraordinaryBaptismOfBlood :=
            { mode := .baptismOfBlood, isSacrament := false,
              confersFruitsOfBaptism := true, imprintsCharacter := false,
              divineFreedomNotBound := true },
          martyrActsAnchor2474 := sampleAnchor2474, anchor2474Exact := rfl,
          linkedCrossRef1816 := 1816, linkedCrossRef863 := 863,
          linkedCrossRef1258 := 1258, linkedCrossRef1011 := 1011 },
      offenses :=
        { putAwayFalsehoodAndSlander := true, falseWitnessViolatesJustice := true,
          perjuryAggravatedByOath := true, reputationIsNaturalRight := true,
          favorableInterpretationDuty := true, clarifyAndCorrectWithLove := true,
          adulationForbiddenWhenAccomplice := true, adulationVenialWhenMerelyAgreeable := true,
          boastingAndMaliciousIronyCondemned := true,
          sampleLieAct := sampleLieMoralAct,
          lieIsDeliberate := rfl, lieObjectDisordered := rfl,
          lieDisturbsTruthAndTrust := true,
          graveLieSinInput :=
            { graveMatter := true, fullKnowledge := true, deliberateConsent := true,
              isMoralDefect := true, destroysCharity := true },
          graveLieIsGrave := rfl, graveLieIsKnown := rfl, graveLieIsDeliberate := rfl,
          linkedCrossRef2152 := 2152, linkedCrossRef1753 := 1753,
          linkedCrossRef392 := 392, linkedCrossRef1750 := 1750,
          linkedCrossRef1756 := 1756, linkedCrossRef1607 := 1607 },
      reparation :=
        { offenseAlreadyForgiven := true, publicReparationPossible := false,
          directCompensationPossible := false, reparationRequiredInConscience := true,
          secretReparationIfPublicImpossible := true,
          moralSatisfactionIfDirectImpossible := true,
          coversReputationDamage := true, proportionedToDamageExtent := true,
          linkedCrossRef1459 := 1459, linkedCrossRef2412 := 2412 },
      discretion :=
        { rightToTruthNotUnconditional := true, fraternalLoveGuidesDisclosure := true,
          safetyPrivacyCommonGoodJustifySilence := true,
          scandalAvoidanceCommandsDiscretion := true,
          penanceConfig := samplePenanceConfig,
          penanceAbsolutionValid := rfl,
          professionalSecretsPreservedNormally := true,
          professionalGraveHarmExceptionBounded := true,
          prejudicialInfoRequiresGraveProportionateReason := true,
          mediaReserveForPrivateLives := true,
          linkedCrossRef1740 := 1740, linkedCrossRef2284 := 2284,
          linkedCrossRef1467 := 1467, linkedCrossRef2522 := 2522 },
      communications :=
        { socialJustice := sampleSocialJustice, lawHierarchy := sampleLawHierarchy,
          mediaRoleAnchor2493 := sampleAnchor2493, anchor2493Exact := rfl,
          servesCommonGood := true, societyHasRightToTrueFreeJustInfo := true,
          honestGatheringAndDignityRespected := true,
          allMembersPromoteSoundPublicOpinion := true,
          usersPracticeModerationAndVigilance := true,
          journalistsServeTruthWithoutDefamation := true,
          authoritySafeguardsFreedomOfInfo := true,
          authorityPunishesPrivacyReputationBreach := true,
          noDisinformationManipulation := true,
          condemnsTotalitarianTruthFalsification := true,
          linkedCrossRef1906 := 1906, linkedCrossRef906 := 906,
          linkedCrossRef2525 := 2525, linkedCrossRef2237 := 2237,
          linkedCrossRef2286 := 2286, linkedCrossRef1903 := 1903 },
      sacredArt :=
        { splendorOfTruthAnchor2500 := sampleAnchor2500, anchor2500Exact := rfl,
          artisticVocationAnchor2501 := sampleAnchor2501, anchor2501Exact := rfl,
          sacredArtBeautyAnchor2502 := sampleAnchor2502, anchor2502Exact := rfl,
          bishopsStewardshipAnchor2503 := sampleAnchor2503, anchor2503Exact := rfl,
          artOrderedToUltimateEnd := true,
          sacredArtEvokesTranscendentMystery := true,
          bishopsPromoteAuthenticAndRemoveUnfit := true,
          linkedCrossRef1804 := 1804, linkedCrossRef341 := 341,
          linkedCrossRef339 := 339 },
      inBriefArtAnchor2513 := sampleAnchor2513, anchor2513Exact := rfl }
  exact ⟨sys, rfl, lying_intrinsically_disordered_never_good sys.offenses, rfl, rfl⟩

end FormalCCC.BlindA.Pillar3.EighthCommandment
