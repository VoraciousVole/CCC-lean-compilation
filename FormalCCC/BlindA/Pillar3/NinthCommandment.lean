import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_25_NinthCommandment`
(`CCC 2514..2533`, 20 paragraphs: `R1=2, R2=0, R3=15, R4=3`, *In Brief* `B69:2528..2533`).

Covers:
1. Concupiscence threefold distinction, post-fall inclination vs. formal sin, and
   composite spirit-body spiritual battle (`CCC 2514..2516`).
2. Purification of the heart, sixth Beatitude promise, and post-baptismal struggle
   means: chastity, purity of intention, purity of vision, and prayer (`CCC 2517..2520`).
3. Modesty as integral part of temperance, cultural variation with universal dignity
   intuition, purification of social climate, and rejection of false permissiveness (`CCC 2521..2527`).
4. *In Brief* block `B69` (`CCC 2528..2533`), explicit bridge premises, and structural invariants.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All comments and labels are original paraphrases with no copied source passages.
-/

namespace FormalCCC.BlindA.Pillar3.NinthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Helper Nodes and Structural Slices (`CCC 2514..2533`) -/

/-- Exact slice of the 20 `ParagraphNode` records for `P3_25_NinthCommandment`. -/
def ninthCmdNodes : List ParagraphNode :=
  (p3Chunk16.drop 23).take 20

/-- Lookup helper for `CCC 2514` (xrefs `377, 400`). -/
def node2514 : ParagraphNode := p3Chunk16[23]'(by decide)

/-- Lookup helper for `CCC 2515` (`R1_ONTOLOGY`, `sec=[R3_DEONTIC]`, xref `405`). -/
def node2515 : ParagraphNode := p3Chunk16[24]'(by decide)

/-- Lookup helper for `CCC 2516` (`R1_ONTOLOGY`, `sec=[R3_DEONTIC]`, xrefs `362, 407`). -/
def node2516 : ParagraphNode := p3Chunk16[25]'(by decide)

/-- Lookup helper for `CCC 2517` (`sec=[R4_PASTORAL]`, xrefs `1809, 368`). -/
def node2517 : ParagraphNode := p3Chunk16[26]'(by decide)

/-- Lookup helper for `CCC 2518` (`sec=[R1_ONTOLOGY, R4_PASTORAL]`, xrefs `158, 94`). -/
def node2518 : ParagraphNode := p3Chunk16[27]'(by decide)

/-- Lookup helper for `CCC 2519` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY]`, xrefs `2501, 2548, 2819`). -/
def node2519 : ParagraphNode := p3Chunk16[28]'(by decide)

/-- Lookup helper for `CCC 2520` (`sec=[R2_SACRAMENTAL, R4_PASTORAL]`, xrefs `1264, 1752, 1762, 2337, 2846`). -/
def node2520 : ParagraphNode := p3Chunk16[29]'(by decide)

/-- Lookup helper for `CCC 2522` (xref `2492`). -/
def node2522 : ParagraphNode := p3Chunk16[31]'(by decide)

/-- Lookup helper for `CCC 2523` (xref `2354`). -/
def node2523 : ParagraphNode := p3Chunk16[32]'(by decide)

/-- Lookup helper for `CCC 2525` (xref `2344`). -/
def node2525 : ParagraphNode := p3Chunk16[34]'(by decide)

/-- Lookup helper for `CCC 2526` (xref `1740`). -/
def node2526 : ParagraphNode := p3Chunk16[35]'(by decide)

/-- Lookup helper for `CCC 2527` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY, R3_DEONTIC]`, xref `1204`). -/
def node2527 : ParagraphNode := p3Chunk16[36]'(by decide)

/-- Lookup helper for `CCC 2531` (`R4_PASTORAL`, `sec=[R1_ONTOLOGY]`, In Brief `B69`). -/
def node2531 : ParagraphNode := p3Chunk16[40]'(by decide)

/-- Lookup helper for `CCC 2532` (`sec=[R4_PASTORAL]`, In Brief `B69`). -/
def node2532 : ParagraphNode := p3Chunk16[41]'(by decide)

theorem ninthCmdNodes_length : ninthCmdNodes.length = 20 := rfl

theorem ninthCmdNodes_consecutive : isConsecutiveFrom 2514 ninthCmdNodes = true := by
  decide

theorem ninthCmdNodes_all_valid : ninthCmdNodes.all nodeValid = true := by
  decide

theorem ninthCmd_register_counts :
    ninthCmdNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    ninthCmdNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    ninthCmdNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 15 ∧
    ninthCmdNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 := by
  decide

theorem ninthCmd_secondary_register_counts :
    ninthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 4 ∧
    ninthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 1 ∧
    ninthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    ninthCmdNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 4 := by
  decide

theorem ninthCmd_secondary_registers_exact :
    node2515.secondaryRegisters = [.R3_DEONTIC] ∧
    node2516.secondaryRegisters = [.R3_DEONTIC] ∧
    node2517.secondaryRegisters = [.R4_PASTORAL] ∧
    node2518.secondaryRegisters = [.R1_ONTOLOGY, .R4_PASTORAL] ∧
    node2519.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2520.secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    node2527.secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    node2531.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node2532.secondaryRegisters = [.R4_PASTORAL] := by
  decide

theorem ninthCmd_marginCrossRefs_exact :
    node2514.marginCrossRefs = [377, 400] ∧
    node2515.marginCrossRefs = [405] ∧
    node2516.marginCrossRefs = [362, 407] ∧
    node2517.marginCrossRefs = [1809, 368] ∧
    node2518.marginCrossRefs = [158, 94] ∧
    node2519.marginCrossRefs = [2501, 2548, 2819] ∧
    node2520.marginCrossRefs = [1264, 1752, 1762, 2337, 2846] ∧
    node2522.marginCrossRefs = [2492] ∧
    node2523.marginCrossRefs = [2354] ∧
    node2525.marginCrossRefs = [2344] ∧
    node2526.marginCrossRefs = [1740] ∧
    node2527.marginCrossRefs = [1204] := by
  decide

theorem ninthCmd_marginCrossRefs_count :
    (ninthCmdNodes.map (fun n => n.marginCrossRefs.length)).sum = 22 := by
  decide

theorem ninthCmd_inBriefBlock_69_spec :
    inBriefBlock_69.blockId = "B69" ∧
    inBriefBlock_69.pillar = 3 ∧
    inBriefBlock_69.inBriefIds.length = 6 ∧
    inBriefBlock_69.bodyIds.length = 14 ∧
    inBriefBlock_69.isCrossArticle = false ∧
    blockValid inBriefBlock_69 = true := by
  decide

/-!
### 1. Concupiscence & Composite Human Struggle (`CCC 2514..2516`)
@provenance ccc_id=2514 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2515 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=2516 span=0..860 register=R1_ONTOLOGY
-/

/-- Johannine threefold taxonomy of disordered covetousness (`CCC 2514`). -/
inductive ConcupiscenceKind where
  | lustOfFlesh
  | lustOfEyes
  | prideOfLife
  deriving DecidableEq, Repr, BEq

/-- Ontology of concupiscence, composite anthropology, and original sin (`CCC 2514..2516`). -/
structure ConcupiscenceOntology where
  originalSin : OriginalSinTransmission
  ninthTarget : ConcupiscenceKind
  tenthTarget : ConcupiscenceKind
  distinctTargets : ninthTarget ≠ tenthTarget
  unconsentedInclination : MoralAct
  inclinationNotDeliberate : unconsentedInclination.isDeliberate = false
  stemsFromFirstSin : Bool
  unsettlesMoralFacultiesAndInclinesToSin : Bool
  notASinInItself : Bool
  spiritualBattleConcernsVirtuesAndVices : Bool
  linkedCrossRef377 : Nat
  linkedCrossRef400 : Nat
  linkedCrossRef405 : Nat
  linkedCrossRef362 : Nat
  linkedCrossRef407 : Nat

/-- Canonical check for `ConcupiscenceOntology`. -/
def ConcupiscenceOntology.isCanonical (c : ConcupiscenceOntology) : Bool :=
  c.originalSin.isCanonical &&
  (c.ninthTarget == .lustOfFlesh) &&
  (c.tenthTarget == .lustOfEyes) &&
  c.stemsFromFirstSin &&
  c.unsettlesMoralFacultiesAndInclinesToSin &&
  c.notASinInItself &&
  c.spiritualBattleConcernsVirtuesAndVices &&
  (c.linkedCrossRef377 == 377) &&
  (c.linkedCrossRef400 == 400) &&
  (c.linkedCrossRef405 == 405) &&
  (c.linkedCrossRef362 == 362) &&
  (c.linkedCrossRef407 == 407)

/-- Concupiscence without deliberate consent is non-deliberate rather than formal sin (`CCC 2515`). -/
theorem concupiscence_not_formal_sin_without_consent (c : ConcupiscenceOntology) :
    c.unconsentedInclination.evaluateObjective = .nonDeliberate := by
  simp [MoralAct.evaluateObjective, c.inclinationNotDeliberate]

/-- Spiritual battle never condemns the human body: composite nature remains good (`CCC 2516 -> 362`). -/
theorem spiritual_battle_affirms_bodily_goodness (c : ConcupiscenceOntology)
    (hcan : c.isCanonical = true) :
    c.originalSin.humanNature.formsSingleHumanNature = true ∧
    c.originalSin.humanNature.bodyIsGood = true ∧
    c.originalSin.createdNatureRemainsGood = true := by
  simp only [ConcupiscenceOntology.isCanonical, Bool.and_eq_true] at hcan
  have hos : c.originalSin.isCanonical = true := hcan.1.1.1.1.1.1.1.1.1.1.1
  have h1 := originalSin_privation_preserves_nature_goodness c.originalSin hos
  have hcomp : c.originalSin.humanNature.isCanonical = true := by
    simp only [OriginalSinTransmission.isCanonical, Bool.and_eq_true] at hos
    exact hos.1.1.1.1.1.1.1
  have h2 := compositeHumanNature_blocks_substance_dualism_and_traducianism c.originalSin.humanNature hcomp
  exact ⟨h2.1, h1.2.2.2, h1.2.1⟩

/-!
### 2. Purification of the Heart & Sixth Beatitude (`CCC 2517..2520`)
@provenance ccc_id=2517 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2518 span=0..583 register=R3_DEONTIC
@provenance ccc_id=2519 span=0..353 register=R4_PASTORAL
@provenance ccc_id=2520 span=0..1045 register=R3_DEONTIC
-/

/-- The four post-baptismal means of heart purification (`CCC 2520`). -/
inductive PurificationMeansKind where
  | virtueAndGiftOfChastity
  | purityOfIntention
  | purityOfVisionAndImagination
  | prayerForContinence
  deriving DecidableEq, Repr, BEq

/-- Heart purification, sixth beatitude, and post-baptismal grace cooperation (`CCC 2517..2520`). -/
structure HeartPurificationModel where
  beatitude : BeatitudeTeleology
  virtueHabit : VirtueHabit
  graceCooperation : GraceFreeWillCooperation
  pureIntention : VoluntaryIntention
  heartIsSeatOfMoralPersonality : Bool
  attunedInCharityChastityOrthodoxy : Bool
  baptismPurifiesAllSinsYetStruggleRemains : Bool
  continenceRequiresDivineGift : Bool
  allFourMeansPracticed : List PurificationMeansKind
  includesAllFourMeans :
    allFourMeansPracticed.contains .virtueAndGiftOfChastity &&
    allFourMeansPracticed.contains .purityOfIntention &&
    allFourMeansPracticed.contains .purityOfVisionAndImagination &&
    allFourMeansPracticed.contains .prayerForContinence = true
  visionOfGodAnchor2519 : LiturgicalPrayerAnchor
  anchor2519Exact : visionOfGodAnchor2519.anchor.node = node2519
  linkedCrossRef1809 : Nat
  linkedCrossRef368 : Nat
  linkedCrossRef158 : Nat
  linkedCrossRef94 : Nat
  linkedCrossRef2501 : Nat
  linkedCrossRef1264 : Nat
  linkedCrossRef1752 : Nat
  linkedCrossRef2337 : Nat
  linkedCrossRef2846 : Nat

/-- Canonical check for `HeartPurificationModel`. -/
def HeartPurificationModel.isCanonical (h : HeartPurificationModel) : Bool :=
  h.beatitude.isCanonical &&
  h.virtueHabit.isCanonical &&
  h.graceCooperation.isAuthenticMerit &&
  h.pureIntention.allEndsGood &&
  h.heartIsSeatOfMoralPersonality &&
  h.attunedInCharityChastityOrthodoxy &&
  h.baptismPurifiesAllSinsYetStruggleRemains &&
  h.continenceRequiresDivineGift &&
  (h.linkedCrossRef1809 == 1809) &&
  (h.linkedCrossRef368 == 368) &&
  (h.linkedCrossRef158 == 158) &&
  (h.linkedCrossRef94 == 94) &&
  (h.linkedCrossRef2501 == 2501) &&
  (h.linkedCrossRef1264 == 1264) &&
  (h.linkedCrossRef1752 == 1752) &&
  (h.linkedCrossRef2337 == 2337) &&
  (h.linkedCrossRef2846 == 2846)

/-- Continence and purity cooperate with gratuitous grace rather than Pelagian self-power (`CCC 2520`). -/
theorem continence_requires_grace_and_freedom (h : HeartPurificationModel)
    (hcan : h.isCanonical = true) :
    h.graceCooperation.grace.gratuitouslyGiven = true ∧
    h.graceCooperation.freedom.freeConsent = true ∧
    h.virtueHabit.originOf h.virtueHabit.theologicalExemplar ≠ .acquiredByHumanEffort ∧
    h.visionOfGodAnchor2519.anchor.node.cccId = 2519 := by
  simp only [HeartPurificationModel.isCanonical, Bool.and_eq_true] at hcan
  have hmerit := authentic_merit_requires_grace_and_freedom h.graceCooperation
    hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨hmerit.1, hmerit.2, virtue_blocks_pelagian_infused_acquisition h.virtueHabit, ?_⟩
  rw [h.anchor2519Exact]; rfl

/-!
### 3. Modesty & Purification of Social Climate (`CCC 2521..2527`)
@provenance ccc_id=2521 span=0..350 register=R3_DEONTIC
@provenance ccc_id=2522 span=0..391 register=R3_DEONTIC
@provenance ccc_id=2523 span=0..402 register=R3_DEONTIC
@provenance ccc_id=2524 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2525 span=0..286 register=R3_DEONTIC
@provenance ccc_id=2526 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2527 span=0..445 register=R4_PASTORAL
-/

/-- Modesty, cultural expression, media restraint, education, and Gospel renewal (`CCC 2521..2527`). -/
structure ModestyAndSocialClimate where
  lawHierarchy : LawHierarchy
  freedom : HumanFreedom
  modestyIntegralToTemperance : Bool
  protectsIntimateCenterOfPerson : Bool
  patienceDecencyAndDiscretion : Bool
  protectsFeelingsAndBodyFromVoyeurism : Bool
  culturalFormsVaryDignityUniversal : Bool
  educatesYouthInRespectForPerson : Bool
  socialClimateAndMediaRestraint : Bool
  rejectsMoralPermissivenessError : Bool
  gospelRenewalAnchor2527 : PastoralAnchor
  anchor2527Exact : gospelRenewalAnchor2527.node = node2527
  linkedCrossRef2492 : Nat
  linkedCrossRef2354 : Nat
  linkedCrossRef2344 : Nat
  linkedCrossRef1740 : Nat
  linkedCrossRef1204 : Nat

/-- Canonical check for `ModestyAndSocialClimate`. -/
def ModestyAndSocialClimate.isCanonical (m : ModestyAndSocialClimate) : Bool :=
  m.lawHierarchy.isCanonical &&
  m.freedom.isAuthenticExercise &&
  m.modestyIntegralToTemperance &&
  m.protectsIntimateCenterOfPerson &&
  m.patienceDecencyAndDiscretion &&
  m.protectsFeelingsAndBodyFromVoyeurism &&
  m.culturalFormsVaryDignityUniversal &&
  m.educatesYouthInRespectForPerson &&
  m.socialClimateAndMediaRestraint &&
  m.rejectsMoralPermissivenessError &&
  (m.linkedCrossRef2492 == 2492) &&
  (m.linkedCrossRef2354 == 2354) &&
  (m.linkedCrossRef2344 == 2344) &&
  (m.linkedCrossRef1740 == 1740) &&
  (m.linkedCrossRef1204 == 1204)

/-- True human freedom rejects moral permissiveness and requires moral-law education (`CCC 2526`). -/
theorem modesty_and_law_ordered_freedom (m : ModestyAndSocialClimate)
    (hcan : m.isCanonical = true) :
    m.protectsIntimateCenterOfPerson = true ∧
    m.culturalFormsVaryDignityUniversal = true ∧
    m.rejectsMoralPermissivenessError = true ∧
    m.gospelRenewalAnchor2527.node.cccId = 2527 := by
  simp only [ModestyAndSocialClimate.isCanonical, Bool.and_eq_true] at hcan
  refine ⟨hcan.1.1.1.1.1.1.1.1.1.1.1.2, hcan.1.1.1.1.1.1.1.1.2,
    hcan.1.1.1.1.1.2, ?_⟩
  rw [m.anchor2527Exact]; rfl

/-!
### 4. *In Brief* `B69` (`CCC 2528..2533`) & Explicit Bridge Premises
@provenance ccc_id=2528 span=0..105 register=R3_DEONTIC
@provenance ccc_id=2529 span=0..65 register=R3_DEONTIC
@provenance ccc_id=2530 span=0..88 register=R3_DEONTIC
@provenance ccc_id=2531 span=0..97 register=R4_PASTORAL
@provenance ccc_id=2532 span=0..102 register=R3_DEONTIC
@provenance ccc_id=2533 span=0..132 register=R3_DEONTIC
-/

/-- Integrated Ninth Commandment doctrinal system spanning `CCC 2514..2533`. -/
structure NinthCommandmentSystem where
  concupiscence : ConcupiscenceOntology
  purification : HeartPurificationModel
  modesty : ModestyAndSocialClimate
  inBriefVisionAnchor2531 : PastoralAnchor
  anchor2531Exact : inBriefVisionAnchor2531.node = node2531

/-- Complete canonical validity predicate across `P3_25`. -/
def NinthCommandmentSystem.isCanonical (sys : NinthCommandmentSystem) : Bool :=
  sys.concupiscence.isCanonical &&
  sys.purification.isCanonical &&
  sys.modesty.isCanonical

/-- Explicit bridge premise: carnal concupiscence entails internal-adultery warning (`B69:2528`). -/
def BridgePremise_LustfulLookConstitutesInternalAdultery (sys : NinthCommandmentSystem) : Prop :=
  sys.concupiscence.ninthTarget = .lustOfFlesh →
  sys.purification.heartIsSeatOfMoralPersonality = true

/-- Explicit bridge premise: present Godward sight anticipates beatific vision (`B69:2531`). -/
def BridgePremise_PresentGodwardVisionAnticipatesBeatitude (sys : NinthCommandmentSystem) : Prop :=
  sys.purification.visionOfGodAnchor2519.anchor.node.cccId = 2519 →
  sys.inBriefVisionAnchor2531.node.cccId = 2531

/-- Explicit bridge premise: concise `B69:2533` linking purity, modesty, and intimate center. -/
def BridgePremise_ModestyAsUniversalTemperanceNorm (sys : NinthCommandmentSystem) : Prop :=
  sys.modesty.modestyIntegralToTemperance = true →
  sys.modesty.patienceDecencyAndDiscretion = true ∧
  sys.modesty.protectsIntimateCenterOfPerson = true

/-- Conjunctive summary of all six *In Brief* `B69` propositions (`CCC 2528..2533`). -/
structure InBriefB69Summary (sys : NinthCommandmentSystem) : Prop where
  ib2528_internalAdulteryWarning :
    sys.purification.heartIsSeatOfMoralPersonality = true
  ib2529_warnsAgainstCarnalConcupiscence :
    sys.concupiscence.ninthTarget = .lustOfFlesh ∧
    sys.concupiscence.ninthTarget ≠ sys.concupiscence.tenthTarget
  ib2530_purifyHeartAndTemperance :
    sys.modesty.modestyIntegralToTemperance = true
  ib2531_pureInHeartSeeGodAnchor :
    sys.inBriefVisionAnchor2531.node.cccId = 2531
  ib2532_fourPurificationMeans :
    sys.purification.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
    sys.purification.allFourMeansPracticed.contains .purityOfIntention = true ∧
    sys.purification.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
    sys.purification.allFourMeansPracticed.contains .prayerForContinence = true
  ib2533_modestyProtectsIntimateCenter :
    sys.modesty.patienceDecencyAndDiscretion = true ∧
    sys.modesty.protectsIntimateCenterOfPerson = true

/-- *In Brief* `B69` entailment proved cleanly from body doctrine plus explicit named bridge premises. -/
theorem ninthCommandment_entails_inBriefB69 (sys : NinthCommandmentSystem)
    (hcan : sys.isCanonical = true)
    (hbp1 : BridgePremise_LustfulLookConstitutesInternalAdultery sys)
    (hbp2 : BridgePremise_PresentGodwardVisionAnticipatesBeatitude sys)
    (hbp3 : BridgePremise_ModestyAsUniversalTemperanceNorm sys) :
    InBriefB69Summary sys := by
  simp only [NinthCommandmentSystem.isCanonical, Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨hc, hp⟩, hm⟩
  have hninth : sys.concupiscence.ninthTarget = .lustOfFlesh := by
    simp only [ConcupiscenceOntology.isCanonical, Bool.and_eq_true] at hc
    have hb := hc.1.1.1.1.1.1.1.1.1.1.2
    cases ht : sys.concupiscence.ninthTarget <;> simp only [ht] at hb ⊢
    · cases hb
    · cases hb
  have hmod : sys.modesty.modestyIntegralToTemperance = true := by
    simp only [ModestyAndSocialClimate.isCanonical, Bool.and_eq_true] at hm
    exact hm.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hmeans :
      sys.purification.allFourMeansPracticed.contains .virtueAndGiftOfChastity = true ∧
      sys.purification.allFourMeansPracticed.contains .purityOfIntention = true ∧
      sys.purification.allFourMeansPracticed.contains .purityOfVisionAndImagination = true ∧
      sys.purification.allFourMeansPracticed.contains .prayerForContinence = true := by
    have hm4 := sys.purification.includesAllFourMeans
    simp only [Bool.and_eq_true] at hm4
    exact ⟨hm4.1.1.1, hm4.1.1.2, hm4.1.2, hm4.2⟩
  have h2519 : sys.purification.visionOfGodAnchor2519.anchor.node.cccId = 2519 := by
    rw [sys.purification.anchor2519Exact]; rfl
  exact {
    ib2528_internalAdulteryWarning := hbp1 hninth
    ib2529_warnsAgainstCarnalConcupiscence := ⟨hninth, sys.concupiscence.distinctTargets⟩
    ib2530_purifyHeartAndTemperance := hmod
    ib2531_pureInHeartSeeGodAnchor := hbp2 h2519
    ib2532_fourPurificationMeans := hmeans
    ib2533_modestyProtectsIntimateCenter := hbp3 hmod
  }

/-! ### Constructive Non-Degenerate Satisfiability Witness -/

private def sampleCreator : CreatorDomain :=
  { label := "HolyGod", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "HumanPerson", isFinite := true, isComposite := true, isTemporal := true,
    isSexDifferentiated := true, isFallible := true }

private def sampleCompositeHuman : CompositeHumanNature :=
  { creatureProfile := sampleCreature,
    hasMaterialBody := true, hasSpiritualSoul := true,
    soulIsFormOfBody := true, formsSingleHumanNature := true,
    soulOrigin := .immediateCreationByGod, soulIsImmortal := true,
    bodyReunitedAtResurrection := true, spiritOrderedToSupernaturalEnd := true,
    noDualityInSoul := true, bodyIsGood := true }

private def sampleOriginalSin : OriginalSinTransmission :=
  { humanNature := sampleCompositeHuman,
    adamReceivedHolinessForAllNature := true, transmittedByPropagation := true,
    deprivedOfOriginalHolinessAndJustice := true,
    sinMode := .contractedOriginalState, analogicalSenseOfSin := true,
    createdNatureRemainsGood := true, freedomWoundedNotAnnihilated := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true, actualGrace := true, gratuitouslyGiven := true,
    indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace, faith := true, hope := true, charity := true,
    adoptedFilialStatus := true }

private def sampleFreedom : HumanFreedom :=
  { hasReasonAndWill := true, freeConsent := true, cooperatingWithGrace := true,
    coercedOrCompelled := false }

private def sampleUnconsentedInclination : MoralAct :=
  { isDeliberate := false, followedConscienceJudgment := false,
    conscience :=
      { attunedToObjectiveOrder := true, invincibleIgnorance := false,
        culpableNegligence := false, followsJudgmentInGoodFaith := true },
    object :=
      { objectLabel := "involuntaryMovement", conformsToTrueGood := false,
        intrinsicallyEvil := false, intrinsicallyDisordered := true },
    intention :=
      { voluntary :=
          { isDeliberate := false,
            primaryEnd :=
              { targetLabel := "none", conformsToTrueGood := true,
                orderedToUltimateEnd := true, isIntrinsicallyEvil := false },
            secondaryEnds := [], directedToEcclesialAct := false } },
    circumstances := [] }

private def sampleBeatitude : BeatitudeTeleology :=
  { creator := sampleCreator, ultimateEndKind := .beatificVisionGod,
    End := BeatitudeEndKind, godUltimateEnd := .beatificVisionGod,
    createdGoodEnd := .finiteCreatedGood,
    distinctEnds := (by intro h; cases h),
    satisfiesInfiniteDesire := fun e => e = .beatificVisionGod,
    godAloneSatisfies := fun _ => Iff.rfl,
    orderedToCharity := true, transcendsEarthlyProsperity := true,
    giftOfGraceNotSelfAchieved := true }

private def sampleVirtueHabit : VirtueHabit :=
  { Virtue := SampleVirtueKind,
    cardinalExemplar := .prudence, theologicalExemplar := .charity,
    distinctVirtueOrders := (by intro h; cases h),
    originOf := fun | .prudence => .acquiredByHumanEffort | .charity => .infusedByGod,
    originCardinal := rfl, originTheological := rfl,
    isFirmHabitualDisposition := true, prudenceGovernsOtherCardinals := true,
    charityIsFormOfVirtues := true, rootedInSupernaturalLife := sampleSupernaturalLife }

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
    naturalParticipatesInEternal := true, naturalUniversalImmutable := true,
    newLawFulfilsOldLaw := true, newLawIsLawOfGraceAndCharity := true,
    humanLawBindingIffConsistentWithNatural := true }

private def sampleAnchor2519 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2519,
        span := { cccId := 2519, spanStart := 0, spanEnd := 353, register := .R4_PASTORAL },
        isPastoral := rfl, validNode := rfl, validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

private def sampleAnchor2527 : PastoralAnchor :=
  { node := node2527,
    span := { cccId := 2527, spanStart := 0, spanEnd := 445, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

private def sampleAnchor2531 : PastoralAnchor :=
  { node := node2531,
    span := { cccId := 2531, spanStart := 0, spanEnd := 97, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- Constructive satisfiability witness for the complete `NinthCommandmentSystem`. -/
theorem ninthCommandmentSystem_satisfiable :
    ∃ sys : NinthCommandmentSystem,
      sys.isCanonical = true ∧
      sys.concupiscence.unconsentedInclination.evaluateObjective = .nonDeliberate ∧
      sys.concupiscence.ninthTarget ≠ sys.concupiscence.tenthTarget ∧
      sys.inBriefVisionAnchor2531.node.cccId = 2531 := by
  let sys : NinthCommandmentSystem :=
    { concupiscence :=
        { originalSin := sampleOriginalSin,
          ninthTarget := .lustOfFlesh, tenthTarget := .lustOfEyes,
          distinctTargets := (by intro h; cases h),
          unconsentedInclination := sampleUnconsentedInclination,
          inclinationNotDeliberate := rfl,
          stemsFromFirstSin := true,
          unsettlesMoralFacultiesAndInclinesToSin := true,
          notASinInItself := true,
          spiritualBattleConcernsVirtuesAndVices := true,
          linkedCrossRef377 := 377, linkedCrossRef400 := 400,
          linkedCrossRef405 := 405, linkedCrossRef362 := 362,
          linkedCrossRef407 := 407 },
      purification :=
        { beatitude := sampleBeatitude, virtueHabit := sampleVirtueHabit,
          graceCooperation :=
            { grace := sampleGrace, freedom := sampleFreedom,
              precedingDivineInitiative := true, meritOrderEstablished := true },
          pureIntention :=
            { isDeliberate := true,
              primaryEnd :=
                { targetLabel := "fulfillGodsWill", conformsToTrueGood := true,
                  orderedToUltimateEnd := true, isIntrinsicallyEvil := false },
              secondaryEnds := [], directedToEcclesialAct := false },
          heartIsSeatOfMoralPersonality := true,
          attunedInCharityChastityOrthodoxy := true,
          baptismPurifiesAllSinsYetStruggleRemains := true,
          continenceRequiresDivineGift := true,
          allFourMeansPracticed :=
            [.virtueAndGiftOfChastity, .purityOfIntention,
             .purityOfVisionAndImagination, .prayerForContinence],
          includesAllFourMeans := rfl,
          visionOfGodAnchor2519 := sampleAnchor2519, anchor2519Exact := rfl,
          linkedCrossRef1809 := 1809, linkedCrossRef368 := 368,
          linkedCrossRef158 := 158, linkedCrossRef94 := 94,
          linkedCrossRef2501 := 2501, linkedCrossRef1264 := 1264,
          linkedCrossRef1752 := 1752, linkedCrossRef2337 := 2337,
          linkedCrossRef2846 := 2846 },
      modesty :=
        { lawHierarchy := sampleLawHierarchy, freedom := sampleFreedom,
          modestyIntegralToTemperance := true,
          protectsIntimateCenterOfPerson := true,
          patienceDecencyAndDiscretion := true,
          protectsFeelingsAndBodyFromVoyeurism := true,
          culturalFormsVaryDignityUniversal := true,
          educatesYouthInRespectForPerson := true,
          socialClimateAndMediaRestraint := true,
          rejectsMoralPermissivenessError := true,
          gospelRenewalAnchor2527 := sampleAnchor2527, anchor2527Exact := rfl,
          linkedCrossRef2492 := 2492, linkedCrossRef2354 := 2354,
          linkedCrossRef2344 := 2344, linkedCrossRef1740 := 1740,
          linkedCrossRef1204 := 1204 },
      inBriefVisionAnchor2531 := sampleAnchor2531, anchor2531Exact := rfl }
  exact ⟨sys, rfl, concupiscence_not_formal_sin_without_consent sys.concupiscence,
    sys.concupiscence.distinctTargets, rfl⟩

end FormalCCC.BlindA.Pillar3.NinthCommandment
