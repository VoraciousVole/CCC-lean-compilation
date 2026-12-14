import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
import FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch

/-!
Adjudicated canonical formalization of Cluster `P1_29_MaryMotherOfChurch`
(`CCC 963..975`, Tier 2, `inBriefBlock_30` / `B30`):
- Independently audits `BlindA.Pillar1.MaryMotherOfChurch` against `paragraphs.jsonl`
  and `structural_index.json`, locking `CanonicalMaryMotherOfChurchModel`,
  `CanonicalMaryMotherOfChurchBody` (`CCC 963..972`), and
  `MaryMotherOfChurchInBriefPredicates` (`CCC 973..975`).
- Strengthens Track A by:
  1. Verifying all `13` structural nodes (`963..975`), primary counts (`8 R1_ONTOLOGY`,
     `0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `5 R4_PASTORAL`), and all secondary
     register annotations (`5 R1_ONTOLOGY`, `1 R2_SACRAMENTAL` on `971`,
     `0 R3_DEONTIC`, `5 R4_PASTORAL`) in `adjudicated_inBriefBlock_B30_aligned`;
  2. Anchoring all `5` primary `R4_PASTORAL` nodes (`964, 965, 967, 971, 972`) with
     bounded spans, secondary `R1_ONTOLOGY` (`971` also `.R2_SACRAMENTAL`), exhaustion
     proof, 5-way `MarianPastoralGenre` distinctness, and literal doctrinal clauses;
  3. Checking `marianGraceLife.faith = true` (`968`), `GraceFreeWillCooperation` and
     `AnalogicalBridge` purification (`970`), `SacramentalMinister` ministerial vs.
     faithful sharing in Christ's priesthood (`970`), equal Trinitarian `DivineOusia`
     grounding divine adoration (`971`), `Theotokos` hypostatic ownership (`963`),
     full pairwise distinctness on `MarianEcclesialTitle` and `MediationMode`, and
     immaculate preservation separating Mary from ordinary transmitted original sin (`966`);
  4. Preserving `InBrief974` as a pure zero-bridge deductive entailment while splitting
     `BlindA`'s `Bridge973` atomically into `IP-1580` (Lk 1:38 *fiat* for Christ's whole
     mission) and `IP-1581` (universal Mystical Body maternity) alongside `IP-1582` (`CPG § 15`).
- Proves bidirectional correspondence (`BlindA ↔ CanonicalMaryMotherOfChurchModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch
open FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
  (MarianPastoralGenre MarianPastoralAnchor MarianEcclesialTitle MediationMode
   ChristianWorshipMode MaryMotherOfChurchBodyDoctrine)

/-! ## Section 1: Block `B30` Alignment, Secondary Registers, & `5` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_29_MaryMotherOfChurch` (`CCC 963..975`).
-/
def adjClusterRef_P1_29 : ClusterRef :=
  { clusterId := "P1_29_MaryMotherOfChurch"
    pillar := 1
    startId := 963
    endId := 975
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Ordered slice of all `13` structural nodes (`CCC 963..975`) from `p1Chunk19[12..24]`.
-/
def adjMaryNodes : List ParagraphNode :=
  (p1Chunk19.drop 12).take 13

private def mkAdjP1Chunk19MaryPastoral
    (idx : Nat) (hidx : idx < p1Chunk19.length)
    (cid clen : Nat)
    (hId : (p1Chunk19[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk19[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk19[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk19[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk19_valid _ (List.getElem_mem hidx)
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=964 span=0..805 register=R4_PASTORAL -/
def adjPastoralAnchor_964 : PastoralAnchor :=
  mkAdjP1Chunk19MaryPastoral 13 (by decide) 964 805 rfl rfl rfl

/-- @provenance ccc_id=965 span=0..262 register=R4_PASTORAL -/
def adjPastoralAnchor_965 : PastoralAnchor :=
  mkAdjP1Chunk19MaryPastoral 14 (by decide) 965 262 rfl rfl rfl

/-- @provenance ccc_id=967 span=0..317 register=R4_PASTORAL -/
def adjPastoralAnchor_967 : PastoralAnchor :=
  mkAdjP1Chunk19MaryPastoral 16 (by decide) 967 317 rfl rfl rfl

/-- @provenance ccc_id=971 span=0..720 register=R4_PASTORAL -/
def adjPastoralAnchor_971 : PastoralAnchor :=
  mkAdjP1Chunk19MaryPastoral 20 (by decide) 971 720 rfl rfl rfl

/-- @provenance ccc_id=972 span=0..804 register=R4_PASTORAL -/
def adjPastoralAnchor_972 : PastoralAnchor :=
  mkAdjP1Chunk19MaryPastoral 21 (by decide) 972 804 rfl rfl rfl

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Ordered registry of all `5` primary `R4_PASTORAL` structural anchors (`964, 965, 967, 971, 972`).
-/
def adjMaryPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_964, adjPastoralAnchor_965, adjPastoralAnchor_967,
   adjPastoralAnchor_971, adjPastoralAnchor_972]

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Structural alignment theorem verifying `inBriefBlock_30` (`B30`), exact `13`-node
sequence (`963..975`), exact primary register counts (`8 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
`0 R3_DEONTIC`, `5 R4_PASTORAL`), all secondary register annotations across `963..975`,
and universal node validity.
-/
theorem adjudicated_inBriefBlock_B30_aligned :
    adjClusterRef_P1_29.isValid = true ∧
    inBriefBlock_30.blockId = "B30" ∧
    inBriefBlock_30.pillar = 1 ∧
    blockValid inBriefBlock_30 = true ∧
    inBriefBlock_30.isCrossArticle = false ∧
    inBriefBlock_30.bodyIds = List.range' 963 10 ∧
    inBriefBlock_30.inBriefIds = [973, 974, 975] ∧
    adjMaryNodes.length = 13 ∧
    adjMaryNodes.map (·.cccId) = List.range' 963 13 ∧
    adjMaryNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 8 ∧
    adjMaryNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjMaryNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjMaryNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 5 ∧
    adjMaryNodes.all nodeValid = true ∧
    (p1Chunk19[12]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk19[13]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[14]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[15]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk19[16]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[17]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk19[18]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk19[19]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[20]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    (p1Chunk19[21]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[22]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[23]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[24]'(by decide)).secondaryRegisters = [.R4_PASTORAL] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Non-vacuous verification of all `5` primary `R4_PASTORAL` anchors (`964, 965, 967, 971, 972`):
unique IDs, bounded spans, secondary `R1_ONTOLOGY` (`971` also `.R2_SACRAMENTAL`),
exhaustion over `adjMaryNodes`, and full `MarianPastoralGenre` distinctness.
-/
theorem adjudicated_mary_pastoral_anchors_verified :
    adjMaryPastoralAnchors.length = 5 ∧
    adjMaryPastoralAnchors.map (fun pa => pa.node.cccId) = [964, 965, 967, 971, 972] ∧
    (adjMaryPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjMaryPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.secondaryRegisters.contains .R1_ONTOLOGY = true) ∧
    (p1Chunk19[20]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjMaryNodes →
      pa.node.cccId ∈ [964, 965, 967, 971, 972]) ∧
    MarianPastoralGenre.calvaryFaithPilgrimage ≠ .upperRoomPentecostSupplication ∧
    MarianPastoralGenre.upperRoomPentecostSupplication ≠ .ecclesialTypusModel ∧
    MarianPastoralGenre.ecclesialTypusModel ≠ .liturgicalFeastsAndRosaryDevotion ∧
    MarianPastoralGenre.liturgicalFeastsAndRosaryDevotion ≠ .eschatologicalSignOfHope := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, ?_,
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  · intro pa hmem
    have hb := pa.cccId_in_bounds
    have hm := pa.matches_node_id
    have hs := pa.span_bounded
    have hp := pa.isPastoral
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hb.1, hb.2, hm, hs.1, hs.2, hp, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨hb.1, hb.2, hm, hs.1, hs.2, hp, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨hb.1, hb.2, hm, hs.1, hs.2, hp, rfl⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨hb.1, hb.2, hm, hs.1, hs.2, hp, rfl⟩
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · exact ⟨hb.1, hb.2, hm, hs.1, hs.2, hp, rfl⟩
            · contradiction
  · intro pa hmem
    have hchk :
        adjMaryNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [964, 965, 967, 971, 972])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Frozen Canonical Structures (`CanonicalMaryMotherOfChurchModel`, `CanonicalMaryMotherOfChurchBody`, `MaryMotherOfChurchInBriefPredicates`) -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Canonical adjudicated semantic model for `P1_29_MaryMotherOfChurch` (`CCC 963..975`),
uniting `HypostaticUnion`, `EcclesialCommunion`, `EschatologicalJudgment`,
`OriginalSinTransmission`, `TrinitarianOntology`, `AnalogicalPredicationSystem`,
`AnalogicalBridge`, `SupernaturalLife`, `HumanFreedom`, `GraceFreeWillCooperation`,
`SacramentalMinister`, `SacramentalConfig`, and all `5` `R4_PASTORAL` anchors
(`964, 965, 967, 971, 972`), while keeping uncovered *In Brief* bridge targets
(`IP-1580 .. IP-1582`) outside `CanonicalMaryMotherOfChurchBody`.
-/
structure CanonicalMaryMotherOfChurchModel where
  -- Kernel foundations & carriers
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  ordinaryOriginalSin : OriginalSinTransmission
  trinity : TrinitarianOntology
  analogical : AnalogicalPredicationSystem
  mediationBridge : AnalogicalBridge
  marianGraceLife : SupernaturalLife
  marianFreedom : HumanFreedom
  marianCooperation : GraceFreeWillCooperation
  ministerialPriesthoodShare : SacramentalMinister
  marianFeastEucharistCfg : SacramentalConfig
  christRedeemerEntity : analogical.Entity
  maryCreatureEntity : analogical.Entity
  faithfulCreatureEntity : analogical.Entity
  -- Predicates & injective witnesses
  titleHeld : MarianEcclesialTitle → Prop
  titleWitness : MarianEcclesialTitle → Nat
  isSoleAutonomousMediator : analogical.Entity → Prop
  participatesSubordinateCooperation : analogical.Entity → Prop
  mediationModeValid : MediationMode → Prop
  mediationModeWitness : MediationMode → Nat
  worshipDirectedTo : ChristianWorshipMode → analogical.Entity → Prop
  -- Pastoral anchors (`964, 965, 967, 971, 972`)
  pa964 : PastoralAnchor
  pa965 : PastoralAnchor
  pa967 : PastoralAnchor
  pa971 : PastoralAnchor
  pa972 : PastoralAnchor
  /-- @provenance ccc_id=964 span=0..805 register=R4_PASTORAL -/
  inseparableUnionFromConceptionToCross : Prop
  pilgrimageOfFaithConsentingLovinglyToVictimsImmolation : Prop
  givenAtCrossAsMotherToDisciple : Prop
  /-- @provenance ccc_id=965 span=0..262 register=R4_PASTORAL -/
  aidedChurchBeginningsWithApostlesAndWomen : Prop
  upperRoomPrayerForOvershadowingSpirit : Prop
  /-- @provenance ccc_id=967 span=0..317 register=R4_PASTORAL -/
  completeAdherenceToFatherSonAndSpiritPromptings : Prop
  preeminentUniqueMemberAndTypusOfChurch : Prop
  /-- @provenance ccc_id=971 span=0..720 register=R4_PASTORAL -/
  allGenerationsCallBlessedAndIntrinsicToWorship : Prop
  faithfulFlyToProtectionInDangersAndNeeds : Prop
  devotionFostersEqualAdorationOfFatherSonSpirit : Prop
  liturgicalFeastsAndRosaryGospelEpitomeExpressDevotion : Prop
  /-- @provenance ccc_id=972 span=0..804 register=R4_PASTORAL -/
  contemplatedMysteryOfPilgrimAndHomelandChurch : Prop
  awaitedInTrinityAndSaintsGloryAsLordAndOwnMother : Prop
  eschatologicalImageAndBeginningOfPerfectedChurch : Prop
  shinesAsCertainHopeAndComfortToPilgrims : Prop
  -- Christological, Assumption, & Mediation doctrine (`963, 966, 968..970`)
  /-- @provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY -/
  charityCooperatedInBirthOfBelieversInChurch : Prop
  /-- @provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY -/
  immaculatelyPreservedFromOriginalSinStain : Prop
  immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful : Prop
  earthlyLifeCompletedTakenUpBodyAndSoul : Prop
  exaltedAsQueenConformedToConquerorSon : Prop
  dormitionByzantineTroparionLiturgicalWitness : Prop
  /-- @provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY -/
  obedientFaithHopeCharityRestoringSupernaturalLife : Prop
  motherInOrderOfGrace : Prop
  /-- @provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY -/
  uninterruptedMotherhoodFromConsentToFulfillment : Prop
  heavenlyManifoldIntercessionBringsSalvationGifts : Prop
  /-- @provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY -/
  salutaryInfluenceDrawsAllPowerFromChristMerits : Prop
  neitherObscuresNorDiminishesUniqueMediation : Prop
  priesthoodAndOneGoodnessSharedSubordinately : Prop
  -- Unassumed *In Brief* bridge targets (`973, 975`)
  /-- @provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY -/
  annunciationFiatCollaboratesWithWholeWork : Prop
  /-- @provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY -/
  motherWhereverChristIsSaviorAndHead : Prop
  /-- @provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY -/
  cpg15NewEveCredalConfession : Prop

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 963..972` (`inBriefBlock_30.bodyIds`),
keeping uncovered *In Brief* bridge targets (`IP-1580 .. IP-1582`) external.
-/
structure CanonicalMaryMotherOfChurchBody (M : CanonicalMaryMotherOfChurchModel) : Prop where
  /--
  @provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
  @provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
  -/
  christologyEcclesialAndAssumption :
    M.christology.isCanonical = true ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.christology.divineSpec.isCanonical = true ∧
    M.christology.humanSpec.isCanonical = true ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.ecclesial.isCanonical = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    (∀ t : MarianEcclesialTitle, M.titleHeld t) ∧
    (∀ t1 t2 : MarianEcclesialTitle, t1 ≠ t2 → M.titleWitness t1 ≠ M.titleWitness t2) ∧
    M.charityCooperatedInBirthOfBelieversInChurch ∧
    M.ordinaryOriginalSin.isCanonical = true ∧
    M.ordinaryOriginalSin.transmittedByPropagation = true ∧
    M.immaculatelyPreservedFromOriginalSinStain ∧
    M.immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful ∧
    M.earthlyLifeCompletedTakenUpBodyAndSoul ∧
    M.exaltedAsQueenConformedToConquerorSon ∧
    M.dormitionByzantineTroparionLiturgicalWitness ∧
    M.eschatology.isCanonical = true ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.eschatology.newHeavensAndNewEarth = true
  /--
  @provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
  @provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
  @provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
  -/
  graceCooperationAndSubordinateMediation :
    M.marianGraceLife.isActive = true ∧
    M.marianGraceLife.faith = true ∧
    M.marianGraceLife.hope = true ∧
    M.marianGraceLife.charity = true ∧
    M.marianFreedom.isAuthenticExercise = true ∧
    M.marianFreedom.cooperatingWithGrace = true ∧
    M.marianCooperation.grace = M.marianGraceLife.grace ∧
    M.marianCooperation.freedom = M.marianFreedom ∧
    M.marianCooperation.isAuthenticMerit = true ∧
    M.marianCooperation.precedingDivineInitiative = true ∧
    M.obedientFaithHopeCharityRestoringSupernaturalLife ∧
    M.motherInOrderOfGrace ∧
    M.uninterruptedMotherhoodFromConsentToFulfillment ∧
    M.heavenlyManifoldIntercessionBringsSalvationGifts ∧
    M.analogical.isCreator M.christRedeemerEntity ∧
    M.analogical.isCreature M.maryCreatureEntity ∧
    M.analogical.isCreature M.faithfulCreatureEntity ∧
    M.analogical.analogicallyGood M.christRedeemerEntity ∧
    M.maryCreatureEntity ≠ M.faithfulCreatureEntity ∧
    M.mediationBridge.divineAttributionValid = true ∧
    M.mediationBridge.predicate.isProperlyPurified = true ∧
    M.isSoleAutonomousMediator M.christRedeemerEntity ∧
    (∀ e : M.analogical.Entity, M.analogical.isCreature e → ¬ M.isSoleAutonomousMediator e) ∧
    M.participatesSubordinateCooperation M.maryCreatureEntity ∧
    M.participatesSubordinateCooperation M.faithfulCreatureEntity ∧
    M.ministerialPriesthoodShare.role = .priest ∧
    M.ministerialPriesthoodShare.hasCanonicalJurisdictionOrNecessity = true ∧
    M.salutaryInfluenceDrawsAllPowerFromChristMerits ∧
    M.neitherObscuresNorDiminishesUniqueMediation ∧
    M.priesthoodAndOneGoodnessSharedSubordinately ∧
    (∀ m : MediationMode, M.mediationModeValid m) ∧
    (∀ m1 m2 : MediationMode, m1 ≠ m2 → M.mediationModeWitness m1 ≠ M.mediationModeWitness m2)
  /--
  @provenance ccc_id=971 span=0..720 register=R4_PASTORAL
  -/
  trinitarianAdorationVsMarianDevotion :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.father ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
    M.worshipDirectedTo .divineAdorationToTrinity M.christRedeemerEntity ∧
    (∀ e : M.analogical.Entity,
      M.analogical.isCreature e → ¬ M.worshipDirectedTo .divineAdorationToTrinity e) ∧
    M.worshipDirectedTo .specialMarianDevotion M.maryCreatureEntity ∧
    M.marianFeastEucharistCfg.sacrament = .eucharist ∧
    M.marianFeastEucharistCfg.isValid = true ∧
    M.marianFeastEucharistCfg.isLicit = true ∧
    M.marianFeastEucharistCfg.isFruitful = true
  /--
  @provenance ccc_id=964 span=0..805 register=R4_PASTORAL
  @provenance ccc_id=965 span=0..262 register=R4_PASTORAL
  @provenance ccc_id=967 span=0..317 register=R4_PASTORAL
  @provenance ccc_id=971 span=0..720 register=R4_PASTORAL
  @provenance ccc_id=972 span=0..804 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.pa964.node.cccId = 964 ∧
    M.pa964.node.primaryRegister = .R4_PASTORAL ∧
    M.pa964.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa965.node.cccId = 965 ∧
    M.pa965.node.primaryRegister = .R4_PASTORAL ∧
    M.pa965.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa967.node.cccId = 967 ∧
    M.pa967.node.primaryRegister = .R4_PASTORAL ∧
    M.pa967.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa971.node.cccId = 971 ∧
    M.pa971.node.primaryRegister = .R4_PASTORAL ∧
    M.pa971.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa971.node.secondaryRegisters.contains .R2_SACRAMENTAL = true ∧
    M.pa972.node.cccId = 972 ∧
    M.pa972.node.primaryRegister = .R4_PASTORAL ∧
    M.pa972.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.inseparableUnionFromConceptionToCross ∧
    M.pilgrimageOfFaithConsentingLovinglyToVictimsImmolation ∧
    M.givenAtCrossAsMotherToDisciple ∧
    M.aidedChurchBeginningsWithApostlesAndWomen ∧
    M.upperRoomPrayerForOvershadowingSpirit ∧
    M.completeAdherenceToFatherSonAndSpiritPromptings ∧
    M.preeminentUniqueMemberAndTypusOfChurch ∧
    M.allGenerationsCallBlessedAndIntrinsicToWorship ∧
    M.faithfulFlyToProtectionInDangersAndNeeds ∧
    M.devotionFostersEqualAdorationOfFatherSonSpirit ∧
    M.liturgicalFeastsAndRosaryGospelEpitomeExpressDevotion ∧
    M.contemplatedMysteryOfPilgrimAndHomelandChurch ∧
    M.awaitedInTrinityAndSaintsGloryAsLordAndOwnMother ∧
    M.eschatologicalImageAndBeginningOfPerfectedChurch ∧
    M.shinesAsCertainHopeAndComfortToPilgrims

/-! ### Locked *In Brief* Target Predicates (`B30: CCC 973..975`) -/

/-- @provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY -/
def InBrief973 (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.inseparableUnionFromConceptionToCross ∧
  M.uninterruptedMotherhoodFromConsentToFulfillment ∧
  M.titleHeld .motherOfChristsMembers ∧
  M.annunciationFiatCollaboratesWithWholeWork ∧
  M.motherWhereverChristIsSaviorAndHead

/-- @provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY -/
def InBrief974 (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.earthlyLifeCompletedTakenUpBodyAndSoul ∧
  M.exaltedAsQueenConformedToConquerorSon ∧
  M.eschatology.bodilyResurrectionAllDead = true ∧
  M.eschatology.soulReunitedWithOwnBody = true ∧
  M.titleHeld .motherOfChristsMembers

/-- @provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY -/
def InBrief975 (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.titleHeld .motherOfGod ∧
  M.titleHeld .motherOfTheChurch ∧
  M.titleHeld .motherOfChristsMembers ∧
  M.heavenlyManifoldIntercessionBringsSalvationGifts ∧
  M.cpg15NewEveCredalConfession

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_30` / `B30`: `CCC 973..975`).
-/
structure MaryMotherOfChurchInBriefPredicates (M : CanonicalMaryMotherOfChurchModel) : Prop where
  ib973 : InBrief973 M
  ib974 : InBrief974 M
  ib975 : InBrief975 M

/-! ## Section 3: Mediation, Worship, Immaculate Preservation, & Assumption Coherence -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Anti-addition, Christological *Theotokos*, analogical purification, and worship boundary:
1. Creator/Creature separation prevents any additive parity with the Incarnate Redeemer (`970`);
2. `HypostaticUnion` keeps two unconfused natures in one Son (`Theotokos` ground, `963`);
3. Full 5-title and 3-mediation-mode distinctness (`963, 969, 970`);
4. Equal divine `Ousia` adored across Father, Son, and Spirit separated from Marian
   devotion, while Marian feast Eucharists remain *ex opere operato* valid (`971`).
-/
theorem adjudicated_mary_mediation_worship_and_christology
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) (g : Bool) :
    (M.christRedeemerEntity ≠ M.maryCreatureEntity ∧
     M.maryCreatureEntity ≠ M.faithfulCreatureEntity ∧
     M.isSoleAutonomousMediator M.christRedeemerEntity ∧
     ¬ M.isSoleAutonomousMediator M.maryCreatureEntity ∧
     M.mediationBridge.predicate.isProperlyPurified = true ∧
     M.marianCooperation.grace.gratuitouslyGiven = true ∧
     M.marianCooperation.freedom.freeConsent = true) ∧
    (M.christology.divineNature ≠ M.christology.humanNature ∧
     M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
     M.titleWitness .motherOfGod ≠ M.titleWitness .motherOfTheChurch ∧
     M.titleWitness .motherOfTheChurch ≠ M.titleWitness .motherOfChristsMembers ∧
     M.mediationModeWitness .christUniquePrimaryMediation ≠
       M.mediationModeWitness .marianSubordinateParticipatedCooperation ∧
     M.mediationModeWitness .marianSubordinateParticipatedCooperation ≠
       M.mediationModeWitness .ministerialAndFaithfulCooperation) ∧
    (ChristianWorshipMode.divineAdorationToTrinity ≠ .specialMarianDevotion ∧
     ¬ M.worshipDirectedTo .divineAdorationToTrinity M.maryCreatureEntity ∧
     M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.holySpirit ∧
     M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit ∧
     ({ M.marianFeastEucharistCfg with
        minister := { M.marianFeastEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true) := by
  rcases hBody.christologyEcclesialAndAssumption with
    ⟨hchCan, _, _, _, _, _, _, _, htitInj, _⟩
  rcases hBody.graceCooperationAndSubordinateMediation with
    ⟨_, _, _, _, _, _, _, _, hmerit, _, _, _, _, _, hcr, hm, _, _, hmf, _, hpur,
     hsole, hnocre, _, _, _, _, _, _, _, _, hmodInj⟩
  rcases hBody.trinitarianAdorationVsMarianDevotion with
    ⟨hfs, hsh, _, hofs, hosh, _, hnow, _, _, heval, _⟩
  have hsep := analogical_separates_creator_and_creature M.analogical hcr hm
  have hmer := authentic_merit_requires_grace_and_freedom M.marianCooperation hmerit
  have hdist := hypostaticUnion_distinct_natures_one_person M.christology
  have hfeuc := valid_independent_of_minister_holiness M.marianFeastEucharistCfg g
  refine ⟨⟨hsep, hmf, hsole, hnocre M.maryCreatureEntity hm, hpur, hmer.1, hmer.2⟩,
          ⟨hdist.1, hdist.2.2,
           htitInj .motherOfGod .motherOfTheChurch (by intro h; cases h),
           htitInj .motherOfTheChurch .motherOfChristsMembers (by intro h; cases h),
           hmodInj .christUniquePrimaryMediation .marianSubordinateParticipatedCooperation
             (by intro h; cases h),
           hmodInj .marianSubordinateParticipatedCooperation .ministerialAndFaithfulCooperation
             (by intro h; cases h)⟩,
          ⟨(by intro h; cases h), hnow M.maryCreatureEntity hm, hofs.trans hosh, hfs, hsh, ?_⟩⟩
  rw [hfeuc, heval]

/--
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Immaculate preservation privilege and eschatological resurrection anticipation (`966, 972`):
verifies `OriginalSinTransmission` non-personal propagation mode and nature goodness
contrasted with Mary's singular preservation, and grounds bodily Assumption in
distinctness of particular and final judgments.
-/
theorem adjudicated_mary_immaculate_and_assumption_coherence
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    M.ordinaryOriginalSin.sinMode = .contractedOriginalState ∧
    M.ordinaryOriginalSin.createdNatureRemainsGood = true ∧
    M.immaculatelyPreservedFromOriginalSinStain ∧
    M.immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.eschatology.newHeavensAndNewEarth = true ∧
    M.eschatology.particularTiming ≠ M.eschatology.generalTiming := by
  rcases hBody.christologyEcclesialAndAssumption with
    ⟨_, _, _, _, _, _, _, _, _, _, hosCan, _, hpres, hdist, _, _, _, heschCan,
     hpart, hres, hreun, hnew⟩
  have hmode := originalSin_distinct_from_personal_sin M.ordinaryOriginalSin hosCan
  have hgood := originalSin_privation_preserves_nature_goodness M.ordinaryOriginalSin hosCan
  have hpv := particular_vs_final_judgment_distinct M.eschatology heschCan
  exact ⟨hmode.1, hgood.2.1, hpres, hdist, hpart, hres, hreun, hnew, hpv.1⟩

/-! ## Section 4: Direct (`974`), Direct Cores (`973, 975`), & Bridged Entailments (`IP-1580 .. IP-1582`) -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 973`: conception-to-cross union, uninterrupted
consent-based motherhood, and motherhood of Christ's members (`963, 964, 969`).
-/
theorem body_directly_entails_inBrief973_core
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    M.inseparableUnionFromConceptionToCross ∧
    M.uninterruptedMotherhoodFromConsentToFulfillment ∧
    M.titleHeld .motherOfChristsMembers :=
  ⟨hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.1 .motherOfChristsMembers⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
Entailment of `InBrief973` isolating `IP-1580` (`IP1580_AnnunciationFiatWholeWorkCollaborationBridge`)
and `IP-1581` (`IP1581_UniversalSaviorHeadMysticalMotherhoodBridge`).
-/
theorem body_entails_inBrief973
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M)
    (hip1580 : IP1580_AnnunciationFiatWholeWorkCollaborationBridge
      M.marianFreedom
      M.inseparableUnionFromConceptionToCross
      M.uninterruptedMotherhoodFromConsentToFulfillment
      M.annunciationFiatCollaboratesWithWholeWork)
    (hip1581 : IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
      M.ecclesial
      (M.titleHeld .motherOfChristsMembers)
      M.motherInOrderOfGrace
      M.motherWhereverChristIsSaviorAndHead) :
    InBrief973 M := by
  have hc := body_directly_entails_inBrief973_core M hBody
  have hg := hBody.graceCooperationAndSubordinateMediation
  have hca := hBody.christologyEcclesialAndAssumption
  exact ⟨hc.1, hc.2.1, hc.2.2,
    hip1580.annunciationAssentToFiatWholeWork hg.2.2.2.2.1 hg.2.2.2.2.2.1 hc.1 hc.2.1,
    hip1581.ecclesialHeadshipToUniversalMaternity
      hca.2.2.2.2.2.1 hca.2.2.2.2.2.2.1 hc.2.2 hg.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
Pure direct zero-bridge entailment of `InBrief974` from `CCC 963, 966` (completed
earthly course, body-and-soul Assumption, exaltation as Queen, Resurrection share,
and anticipation of believers' bodily resurrection).
-/
theorem body_directly_entails_inBrief974
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    InBrief974 M :=
  have hca := hBody.christologyEcclesialAndAssumption
  ⟨hca.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hca.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hca.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hca.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hca.2.2.2.2.2.2.2.1 .motherOfChristsMembers⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 975`: Mother of God, Mother of the Church,
mother of Christ's members, and heavenly intercession (`963, 969`).
-/
theorem body_directly_entails_inBrief975_core
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    M.titleHeld .motherOfGod ∧
    M.titleHeld .motherOfTheChurch ∧
    M.titleHeld .motherOfChristsMembers ∧
    M.heavenlyManifoldIntercessionBringsSalvationGifts :=
  ⟨hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.1 .motherOfGod,
   hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.1 .motherOfTheChurch,
   hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.1 .motherOfChristsMembers,
   hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Entailment of `InBrief975` isolating `IP-1582` (`IP1582_CPG15NewEveCredalConfessionBridge`).
-/
theorem body_entails_inBrief975
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M)
    (hip1582 : IP1582_CPG15NewEveCredalConfessionBridge
      (M.titleHeld .motherOfGod)
      (M.titleHeld .motherOfTheChurch)
      M.heavenlyManifoldIntercessionBringsSalvationGifts
      M.cpg15NewEveCredalConfession) :
    InBrief975 M :=
  have hc := body_directly_entails_inBrief975_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1582.titlesAndIntercessionToCPG15NewEve hc.1 hc.2.1 hc.2.2.2⟩

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `MaryMotherOfChurchInBriefPredicates M`
(`B30: CCC 973..975`) from `CanonicalMaryMotherOfChurchBody M` plus `IP-1580 .. IP-1582`
(keeping `InBrief974` strictly bridge-free).
-/
theorem body_entails_maryMotherOfChurch_inBrief
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M)
    (hip1580 : IP1580_AnnunciationFiatWholeWorkCollaborationBridge
      M.marianFreedom
      M.inseparableUnionFromConceptionToCross
      M.uninterruptedMotherhoodFromConsentToFulfillment
      M.annunciationFiatCollaboratesWithWholeWork)
    (hip1581 : IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
      M.ecclesial
      (M.titleHeld .motherOfChristsMembers)
      M.motherInOrderOfGrace
      M.motherWhereverChristIsSaviorAndHead)
    (hip1582 : IP1582_CPG15NewEveCredalConfessionBridge
      (M.titleHeld .motherOfGod)
      (M.titleHeld .motherOfTheChurch)
      M.heavenlyManifoldIntercessionBringsSalvationGifts
      M.cpg15NewEveCredalConfession) :
    MaryMotherOfChurchInBriefPredicates M :=
  { ib973 := body_entails_inBrief973 M hBody hip1580 hip1581
    ib974 := body_directly_entails_inBrief974 M hBody
    ib975 := body_entails_inBrief975 M hBody hip1582 }

/-! ## Section 5: Bidirectional Correspondence with `BlindA.Pillar1.MaryMotherOfChurch` -/

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Unconditional projection of `(M, hBody)` into
`FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MaryMotherOfChurchBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    MaryMotherOfChurchBodyDoctrine where
  christologyAssumption :=
    { christology := M.christology
      ecclesial := M.ecclesial
      eschatology := M.eschatology
      ordinaryOriginalSin := M.ordinaryOriginalSin
      titleHeld := M.titleHeld
      christologyAndEcclesialCanonical :=
        ⟨hBody.christologyEcclesialAndAssumption.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.2.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.1⟩
      allFiveTitlesAffirmed := hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.1
      charityCooperatedInBirthOfBelievers := true
      inseparableUnionFromConceptionToCross := true
      givenAtCrossAsMotherToDisciple := true
      upperRoomPrayerForPentecostSpirit := true
      preservedFreeFromOriginalSinPrivilege :=
        ⟨hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.2.2.2.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.2.2.2.2.1⟩
      immaculatePreservationDistinguishesMary := true
      earthlyLifeCompletedTakenUpBodyAndSoul := true
      exaltedAsQueenConformedToConquerorSon := true
      singularResurrectionParticipationAnticipatingChristians :=
        ⟨hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.christologyEcclesialAndAssumption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      preeminentUniqueMemberAndTypusOfChurch := true
      eschatologicalImageAndBeginningOfPerfectedChurch := true
      shinesAsCertainHopeAndComfortToPilgrims := true }
  mediationDevotion :=
    { trinity := M.trinity
      analogical := M.analogical
      marianGraceLife := M.marianGraceLife
      marianFreedom := M.marianFreedom
      marianFeastEucharistCfg := M.marianFeastEucharistCfg
      christRedeemerEntity := M.christRedeemerEntity
      maryCreatureEntity := M.maryCreatureEntity
      faithfulCreatureEntity := M.faithfulCreatureEntity
      isSoleAutonomousMediator := M.isSoleAutonomousMediator
      participatesSubordinateCooperation := M.participatesSubordinateCooperation
      mediationModeValid := M.mediationModeValid
      worshipDirectedTo := M.worshipDirectedTo
      singularCooperationRestoringSupernaturalLife :=
        ⟨hBody.graceCooperationAndSubordinateMediation.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.1⟩
      motherInOrderOfGrace := true
      uninterruptedMotherhoodFromConsentToFulfillment := true
      heavenlyManifoldIntercessionBringsSalvationGifts := true
      uniqueChristMediationBlocksCreatureParity :=
        ⟨hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      salutaryInfluenceDrawsAllPowerFromChristMerits := true
      neitherObscuresNorDiminishesUniqueMediation := true
      allThreeMediationModesOrdered :=
        hBody.graceCooperationAndSubordinateMediation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      devotionEssentiallyDistinctFromTrinitarianAdoration :=
        ⟨hBody.trinitarianAdorationVsMarianDevotion.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianAdorationVsMarianDevotion.2.2.2.2.2.2.2.2.2.2.2⟩
      devotionFostersDivineAdoration := true
      liturgicalFeastsAndRosaryExpressDevotion := true }
  pastoralAnchors :=
    [ { anchor := M.pa964
        genre := .calvaryFaithPilgrimage
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.1
        crossRefs := [534, 618]
        crossRefsValid := rfl }
    , { anchor := M.pa965
        genre := .upperRoomPentecostSupplication
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.1
        crossRefs := []
        crossRefsValid := rfl }
    , { anchor := M.pa967
        genre := .ecclesialTypusModel
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.1
        crossRefs := [2679, 507]
        crossRefsValid := rfl }
    , { anchor := M.pa971
        genre := .liturgicalFeastsAndRosaryDevotion
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.1
        crossRefs := [1172, 2673, 2674, 2675, 2676, 2677, 2678, 2679]
        crossRefsValid := rfl }
    , { anchor := M.pa972
        genre := .eschatologicalSignOfHope
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        crossRefs := [2853, 773, 829]
        crossRefsValid := rfl } ]
  annunciationFiatTermAndUniversalMysticalBodyScope :=
    M.annunciationFiatCollaboratesWithWholeWork ∧ M.motherWhereverChristIsSaviorAndHead
  cpg15NewEveTitleAndCredoConfession := M.cpg15NewEveCredalConfession
  pastoralIdsExact := by
    simp [hBody.pastoralAnchorsIntact.1,
      hBody.pastoralAnchorsIntact.2.2.2.1,
      hBody.pastoralAnchorsIntact.2.2.2.2.2.2.1,
      hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.1,
      hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def canonicalMaryBridge : AnalogicalBridge where
  predicate :=
    { res :=
        { perfectionName := "goodnessAndMediationSource"
          compatibleWithSimplicity := true
          viaAffirmationisGround := true
          viaNegationisPurified := true }
      creatureModus :=
        { conceptualMode := "subordinateParticipatedCooperation"
          boundedByFinitude := true
          carriesComposition := true
          carriesCreaturelyDefect := false }
      viaAffirmationis := true
      viaNegationis := true
      viaEminentiae := true
      maiorDissimilitudo := true }
  creator := { label := "RedeemerSource", isInfinite := true, isSimple := true, isEternal := true }
  creature :=
    { label := "ParticipatedCreature"
      isFinite := true
      isComposite := true
      isTemporal := true
      isSexDifferentiated := true
      isFallible := false }
  divineAttributionValid := true
  purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩

private def canonicalPriesthoodShareMinister : SacramentalMinister where
  role := .priest
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

/-- Lift `BlindA.Pillar1.MaryMotherOfChurch.MaryMotherOfChurchBodyDoctrine` into `CanonicalMaryMotherOfChurchModel`. -/
def blindAToCanonical (A : MaryMotherOfChurchBodyDoctrine) : CanonicalMaryMotherOfChurchModel where
  christology := A.christologyAssumption.christology
  ecclesial := A.christologyAssumption.ecclesial
  eschatology := A.christologyAssumption.eschatology
  ordinaryOriginalSin := A.christologyAssumption.ordinaryOriginalSin
  trinity := A.mediationDevotion.trinity
  analogical := A.mediationDevotion.analogical
  mediationBridge := canonicalMaryBridge
  marianGraceLife := A.mediationDevotion.marianGraceLife
  marianFreedom := A.mediationDevotion.marianFreedom
  marianCooperation :=
    { grace := A.mediationDevotion.marianGraceLife.grace
      freedom := A.mediationDevotion.marianFreedom
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  ministerialPriesthoodShare := canonicalPriesthoodShareMinister
  marianFeastEucharistCfg := A.mediationDevotion.marianFeastEucharistCfg
  christRedeemerEntity := A.mediationDevotion.christRedeemerEntity
  maryCreatureEntity := A.mediationDevotion.maryCreatureEntity
  faithfulCreatureEntity := A.mediationDevotion.faithfulCreatureEntity
  titleHeld := A.christologyAssumption.titleHeld
  titleWitness := fun
    | .motherOfGod => 0
    | .motherOfRedeemer => 1
    | .motherOfChristsMembers => 2
    | .motherOfTheChurch => 3
    | .advocateHelperBenefactressMediatrix => 4
  isSoleAutonomousMediator := A.mediationDevotion.isSoleAutonomousMediator
  participatesSubordinateCooperation := A.mediationDevotion.participatesSubordinateCooperation
  mediationModeValid := A.mediationDevotion.mediationModeValid
  mediationModeWitness := fun
    | .christUniquePrimaryMediation => 0
    | .marianSubordinateParticipatedCooperation => 1
    | .ministerialAndFaithfulCooperation => 2
  worshipDirectedTo := A.mediationDevotion.worshipDirectedTo
  pa964 := match A.pastoralAnchors with | a0 :: _ => a0.anchor | _ => adjPastoralAnchor_964
  pa965 := match A.pastoralAnchors with | _ :: a1 :: _ => a1.anchor | _ => adjPastoralAnchor_965
  pa967 := match A.pastoralAnchors with | _ :: _ :: a2 :: _ => a2.anchor | _ => adjPastoralAnchor_967
  pa971 := match A.pastoralAnchors with | _ :: _ :: _ :: a3 :: _ => a3.anchor | _ => adjPastoralAnchor_971
  pa972 := match A.pastoralAnchors with | _ :: _ :: _ :: _ :: a4 :: _ => a4.anchor | _ => adjPastoralAnchor_972
  inseparableUnionFromConceptionToCross :=
    A.christologyAssumption.inseparableUnionFromConceptionToCross = true
  pilgrimageOfFaithConsentingLovinglyToVictimsImmolation :=
    A.christologyAssumption.inseparableUnionFromConceptionToCross = true
  givenAtCrossAsMotherToDisciple :=
    A.christologyAssumption.givenAtCrossAsMotherToDisciple = true
  aidedChurchBeginningsWithApostlesAndWomen :=
    A.christologyAssumption.upperRoomPrayerForPentecostSpirit = true
  upperRoomPrayerForOvershadowingSpirit :=
    A.christologyAssumption.upperRoomPrayerForPentecostSpirit = true
  completeAdherenceToFatherSonAndSpiritPromptings :=
    A.christologyAssumption.preeminentUniqueMemberAndTypusOfChurch = true
  preeminentUniqueMemberAndTypusOfChurch :=
    A.christologyAssumption.preeminentUniqueMemberAndTypusOfChurch = true
  allGenerationsCallBlessedAndIntrinsicToWorship :=
    A.mediationDevotion.liturgicalFeastsAndRosaryExpressDevotion = true
  faithfulFlyToProtectionInDangersAndNeeds :=
    A.mediationDevotion.liturgicalFeastsAndRosaryExpressDevotion = true
  devotionFostersEqualAdorationOfFatherSonSpirit :=
    A.mediationDevotion.devotionFostersDivineAdoration = true
  liturgicalFeastsAndRosaryGospelEpitomeExpressDevotion :=
    A.mediationDevotion.liturgicalFeastsAndRosaryExpressDevotion = true
  contemplatedMysteryOfPilgrimAndHomelandChurch :=
    A.christologyAssumption.eschatologicalImageAndBeginningOfPerfectedChurch = true
  awaitedInTrinityAndSaintsGloryAsLordAndOwnMother :=
    A.christologyAssumption.eschatologicalImageAndBeginningOfPerfectedChurch = true
  eschatologicalImageAndBeginningOfPerfectedChurch :=
    A.christologyAssumption.eschatologicalImageAndBeginningOfPerfectedChurch = true
  shinesAsCertainHopeAndComfortToPilgrims :=
    A.christologyAssumption.shinesAsCertainHopeAndComfortToPilgrims = true
  charityCooperatedInBirthOfBelieversInChurch :=
    A.christologyAssumption.charityCooperatedInBirthOfBelievers = true
  immaculatelyPreservedFromOriginalSinStain :=
    A.christologyAssumption.immaculatePreservationDistinguishesMary = true
  immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful :=
    A.christologyAssumption.immaculatePreservationDistinguishesMary = true
  earthlyLifeCompletedTakenUpBodyAndSoul :=
    A.christologyAssumption.earthlyLifeCompletedTakenUpBodyAndSoul = true
  exaltedAsQueenConformedToConquerorSon :=
    A.christologyAssumption.exaltedAsQueenConformedToConquerorSon = true
  dormitionByzantineTroparionLiturgicalWitness :=
    A.christologyAssumption.earthlyLifeCompletedTakenUpBodyAndSoul = true
  obedientFaithHopeCharityRestoringSupernaturalLife :=
    A.mediationDevotion.marianGraceLife.isActive = true
  motherInOrderOfGrace := A.mediationDevotion.motherInOrderOfGrace = true
  uninterruptedMotherhoodFromConsentToFulfillment :=
    A.mediationDevotion.uninterruptedMotherhoodFromConsentToFulfillment = true
  heavenlyManifoldIntercessionBringsSalvationGifts :=
    A.mediationDevotion.heavenlyManifoldIntercessionBringsSalvationGifts = true
  salutaryInfluenceDrawsAllPowerFromChristMerits :=
    A.mediationDevotion.salutaryInfluenceDrawsAllPowerFromChristMerits = true
  neitherObscuresNorDiminishesUniqueMediation :=
    A.mediationDevotion.neitherObscuresNorDiminishesUniqueMediation = true
  priesthoodAndOneGoodnessSharedSubordinately :=
    A.mediationDevotion.neitherObscuresNorDiminishesUniqueMediation = true
  annunciationFiatCollaboratesWithWholeWork :=
    A.annunciationFiatTermAndUniversalMysticalBodyScope
  motherWhereverChristIsSaviorAndHead :=
    A.annunciationFiatTermAndUniversalMysticalBodyScope
  cpg15NewEveCredalConfession := A.cpg15NewEveTitleAndCredoConfession

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Blind Track A (`MaryMotherOfChurchBodyDoctrine`) lifts cleanly into
`CanonicalMaryMotherOfChurchBody` once the audited faith-virtue check (`968`),
analogical goodness check (`970`), eschatological timing/new-earth flags (`966, 972`),
and `5`-anchor pastoral list/secondary `R2_SACRAMENTAL` bounds (`971`) are verified.
-/
theorem blindA_withAuditEnrichment_implies_canonicalBody
    (A : MaryMotherOfChurchBodyDoctrine)
    (hFaithVirtue : A.mediationDevotion.marianGraceLife.faith = true)
    (hAnalogicalGood :
      A.mediationDevotion.analogical.analogicallyGood A.mediationDevotion.christRedeemerEntity)
    (hEschatAudit :
      A.christologyAssumption.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
      A.christologyAssumption.eschatology.newHeavensAndNewEarth = true)
    (hPastoralExact :
      ∃ a0 a1 a2 a3 a4 : MarianPastoralAnchor,
        A.pastoralAnchors = [a0, a1, a2, a3, a4] ∧
        a0.anchor.node.cccId = 964 ∧
        a1.anchor.node.cccId = 965 ∧
        a2.anchor.node.cccId = 967 ∧
        a3.anchor.node.cccId = 971 ∧
        a3.anchor.node.secondaryRegisters.contains .R2_SACRAMENTAL = true ∧
        a4.anchor.node.cccId = 972) :
    CanonicalMaryMotherOfChurchBody (blindAToCanonical A) := by
  rcases hPastoralExact with ⟨a0, a1, a2, a3, a4, hlist, hid0, hid1, hid2, hid3, hsac3, hid4⟩
  have hf := A.bodyFlagsHold
  have hce := A.christologyAssumption.christologyAndEcclesialCanonical
  have hchr := hce.1
  simp only [HypostaticUnion.isCanonical, Bool.and_eq_true] at hchr
  have hdivCan : A.christologyAssumption.christology.divineSpec.isCanonical = true :=
    hchr.1.1.1.1.1.1.1.1
  have hhumCan : A.christologyAssumption.christology.humanSpec.isCanonical = true :=
    hchr.1.1.1.1.1.1.1.2
  have hos := A.christologyAssumption.preservedFreeFromOriginalSinPrivilege
  have hesch := A.christologyAssumption.singularResurrectionParticipationAnticipatingChristians
  have hgr := A.mediationDevotion.singularCooperationRestoringSupernaturalLife
  have hmed := A.mediationDevotion.uniqueChristMediationBlocksCreatureParity
  have hdev := A.mediationDevotion.devotionEssentiallyDistinctFromTrinitarianAdoration
  have hmerit : (blindAToCanonical A).marianCooperation.isAuthenticMerit = true := by
    have hact := hgr.1
    simp only [SupernaturalLife.isActive, Bool.and_eq_true] at hact
    simp [blindAToCanonical, GraceFreeWillCooperation.isAuthenticMerit,
      hact.1.1, hact.1.2, hgr.2.2.2.1, hgr.2.2.2.2]
  have htitInj : ∀ t1 t2 : MarianEcclesialTitle, t1 ≠ t2 →
      (blindAToCanonical A).titleWitness t1 ≠ (blindAToCanonical A).titleWitness t2 := by
    intro t1 t2 hne
    cases t1 <;> cases t2 <;> simp [blindAToCanonical] at hne ⊢
  have hmodInj : ∀ m1 m2 : MediationMode, m1 ≠ m2 →
      (blindAToCanonical A).mediationModeWitness m1 ≠
      (blindAToCanonical A).mediationModeWitness m2 := by
    intro m1 m2 hne
    cases m1 <;> cases m2 <;> simp [blindAToCanonical] at hne ⊢
  refine
    { christologyEcclesialAndAssumption :=
        ⟨hce.1, A.christologyAssumption.christology.humanNatureAssumedBySon,
         hdivCan, hhumCan, hce.2.1, hce.2.2.1, hce.2.2.2,
         A.christologyAssumption.allFiveTitlesAffirmed, htitInj,
         hf.1, hos.1, hos.2,
         hf.2.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.1,
         hesch.1, hEschatAudit.1, hesch.2.1, hesch.2.2, hEschatAudit.2⟩
      graceCooperationAndSubordinateMediation :=
        ⟨hgr.1, hFaithVirtue, hgr.2.1, hgr.2.2.1, hgr.2.2.2.1, hgr.2.2.2.2,
         rfl, rfl, hmerit, rfl,
         hgr.1, hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hmed.1, hmed.2.1, hmed.2.2.1, hAnalogicalGood, hmed.2.2.2.1,
         rfl, rfl,
         hmed.2.2.2.2.1, hmed.2.2.2.2.2.1, hmed.2.2.2.2.2.2.1, hmed.2.2.2.2.2.2.2,
         rfl, rfl,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         A.mediationDevotion.allThreeMediationModesOrdered, hmodInj⟩
      trinitarianAdorationVsMarianDevotion :=
        ⟨hdev.1, hdev.2.1, hdev.2.2.1,
         (A.mediationDevotion.trinity.fatherIsGod.trans A.mediationDevotion.trinity.sonIsGod.symm),
         (A.mediationDevotion.trinity.sonIsGod.trans A.mediationDevotion.trinity.spiritIsGod.symm),
         hdev.2.2.2.1, hdev.2.2.2.2.1, hdev.2.2.2.2.2.1,
         hdev.2.2.2.2.2.2.1, hdev.2.2.2.2.2.2.2.1, hdev.2.2.2.2.2.2.2.2.1,
         hdev.2.2.2.2.2.2.2.2.2⟩
      pastoralAnchorsIntact := ?_ }
  dsimp [blindAToCanonical]
  rw [hlist]
  exact ⟨hid0, a0.anchor.isPastoral, a0.hasOntologicalSecondary,
    hid1, a1.anchor.isPastoral, a1.hasOntologicalSecondary,
    hid2, a2.anchor.isPastoral, a2.hasOntologicalSecondary,
    hid3, a3.anchor.isPastoral, a3.hasOntologicalSecondary, hsac3,
    hid4, a4.anchor.isPastoral, a4.hasOntologicalSecondary,
    hf.2.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=973 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=974 span=0..256 register=R1_ONTOLOGY
@provenance ccc_id=975 span=0..182 register=R1_ONTOLOGY
Unconditional bidirectional equivalence (`↔`) across all `3` *In Brief* propositions
(`B30: CCC 973..975`) between `CanonicalMaryMotherOfChurchModel` and
`BlindA.Pillar1.MaryMotherOfChurch`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief973 M ↔ FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.InBrief973 A) ∧
    (InBrief974 M ↔ FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.InBrief974 A) ∧
    (InBrief975 M ↔ FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.InBrief975 A) := by
  intro A
  have hc73 := body_directly_entails_inBrief973_core M hBody
  have hc74 := body_directly_entails_inBrief974 M hBody
  have hc75 := body_directly_entails_inBrief975_core M hBody
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, hc73.2.2, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h; exact ⟨hc73.1, hc73.2.1, hc73.2.2,
        h.annunciationConsentAndUniversalMysticalMotherhood.2.2.2.1,
        h.annunciationConsentAndUniversalMysticalMotherhood.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.body_directly_entails_inBrief974 A
    · intro _; exact hc74
  · constructor
    · intro h; exact ⟨⟨hc75.1, hc75.2.1, hc75.2.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h; exact ⟨hc75.1, hc75.2.1, hc75.2.2.1, hc75.2.2.2,
        h.cpg15NewEveMotherOfChurchHeavenlyOffice.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch
