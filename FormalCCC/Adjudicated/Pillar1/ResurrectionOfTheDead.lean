import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead
import FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead

/-!
Adjudicated canonical formalization of Cluster `P1_31_ResurrectionOfTheDead`
(`CCC 988..1019`, Tier 2, `inBriefBlock_32` / `B32`):
- Independently audits `BlindA.Pillar1.ResurrectionOfTheDead` against
  `paragraphs.jsonl` and `structural_index.json`, locking
  `CanonicalResurrectionOfTheDeadModel`, `CanonicalResurrectionOfTheDeadBody`
  (`CCC 988..1014`), and `ResurrectionOfTheDeadInBriefPredicates` (`CCC 1015..1019`).
- Strengthens Track A by:
  1. Verifying all `32` structural nodes (`988..1019`), exact primary register
     counts (`27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `1 R3_DEONTIC` on `1004`,
     `4 R4_PASTORAL` on `1007, 1011, 1012, 1014`), and all `12` multi-register
     secondary tags (`3 R1`, `6 R2`, `3 R3`, `1 R4`);
  2. Anchoring all `4` `R4_PASTORAL` nodes non-vacuously via `PastoralAnchor` and
     `LiturgicalPrayerAnchor` while enforcing `disposesToOpenReception = true`
     and exact node/secondary alignment inside `CanonicalResurrectionOfTheDeadBody`;
  3. Integrating `AnalogicalPredicationSystem` on faith-only resurrection mode
     (`1000`), `EcclesialCommunion` (`1003`), `HypostaticUnion` (`IP-1620`), and
     full `R3_DEONTIC` `MoralAct` models on `998` (good vs. evil works), `1004`
     (distinct own-body and suffering-neighbor respect acts vs. desecration),
     `1009` (Christ's obedient submission), and `1014` (conscience vigilance vs.
     unrepented mortal sin), backed by `good_end_and_consequences_cannot_redeem_intrinsic_evil`;
  4. De-compressing Track A's `15` bare `Bool` flags across `988..1013` into
     structured propositions and enforcing full pairwise injectivity across
     `ResurrectionRevelationStage`, `PostMortemExpectancyAccount`,
     `BodyRaisingMode`, and `DeathSignificanceFacet`;
  5. Keeping `InBrief1016` strictly zero-bridge (restoring explicit soul-separation
     and risen-Christ clauses from Body) while splitting `1015` atomically into
     `IP-1620` (Word made flesh to redeem flesh) and `IP-1621` (Tertullian's
     flesh-hinge synthesis) alongside `IP-1622 .. IP-1624` (`1017..1019`).
- Proves bidirectional correspondence (`BlindA ↔ CanonicalResurrectionOfTheDeadModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead
open FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead
  (ChristianDeathPastoralGenre ResurrectionRevelationStage BodyRaisingMode
   PostMortemExpectancyAccount isOrthodoxPostMortemAccount DeathSignificanceFacet
   ResurrectionPastoralAnchor ResurrectionBodyDoctrine)

/-! ## Section 1: Block `B32` Alignment, Secondary Registers, & `4` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_31_ResurrectionOfTheDead` (`CCC 988..1019`).
-/
def adjClusterRef_P1_31 : ClusterRef :=
  { clusterId := "P1_31_ResurrectionOfTheDead"
    pillar := 1
    startId := 988
    endId := 1019
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Ordered slice of all `32` structural nodes (`CCC 988..1019`) from `p1Chunk19[37..49]`
and `p1Chunk20[0..18]`.
-/
def adjResurrectionNodes : List ParagraphNode :=
  p1Chunk19.drop 37 ++ p1Chunk20.take 19

private theorem hLen19_adj : p1Chunk19.length = 50 := p1Chunk19_len
private theorem hLen20_adj : p1Chunk20.length = 50 := p1Chunk20_len

private theorem mem_chunk20_adj_valid {idx : Nat} (h : idx < p1Chunk20.length) :
    nodeValid (p1Chunk20[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk20_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def adjNode1007 : ParagraphNode := p1Chunk20[6]'(by rw [hLen20_adj]; omega)
/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def adjNode1011 : ParagraphNode := p1Chunk20[10]'(by rw [hLen20_adj]; omega)
/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def adjNode1012 : ParagraphNode := p1Chunk20[11]'(by rw [hLen20_adj]; omega)
/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def adjNode1014 : ParagraphNode := p1Chunk20[13]'(by rw [hLen20_adj]; omega)

private def mkAdjP1Chunk20Pastoral
    (idx : Nat) (hidx : idx < p1Chunk20.length)
    (cid clen : Nat)
    (hId : (p1Chunk20[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk20[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk20[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk20[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk20_adj_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def adjPastoralAnchor_1007 : PastoralAnchor :=
  mkAdjP1Chunk20Pastoral 6 (by rw [hLen20_adj]; omega) 1007 508 rfl rfl rfl

/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def adjPastoralAnchor_1011 : PastoralAnchor :=
  mkAdjP1Chunk20Pastoral 10 (by rw [hLen20_adj]; omega) 1011 494 rfl rfl rfl

/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def adjPastoralAnchor_1012 : PastoralAnchor :=
  mkAdjP1Chunk20Pastoral 11 (by rw [hLen20_adj]; omega) 1012 250 rfl rfl rfl

/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def adjPastoralAnchor_1014 : PastoralAnchor :=
  mkAdjP1Chunk20Pastoral 13 (by rw [hLen20_adj]; omega) 1014 921 rfl rfl rfl

/-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1007 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1007
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1011 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1011
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1012 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1012
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1014 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1014
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Ordered list of all `4` `R4_PASTORAL` structural anchors (`1007, 1011, 1012, 1014`).
-/
def adjResurrectionPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_1007, adjPastoralAnchor_1011, adjPastoralAnchor_1012, adjPastoralAnchor_1014]

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Structural alignment theorem verifying `inBriefBlock_32` (`B32`), exact `32`-node
ID sequence (`988..1019`), primary counts (`27 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
`1 R3_DEONTIC`, `4 R4_PASTORAL`), universal node validity, and all `12` secondary
register annotations (`3 R1`, `6 R2`, `3 R3`, `1 R4`).
-/
theorem adjudicated_inBriefBlock_B32_aligned :
    adjClusterRef_P1_31.isValid = true ∧
    inBriefBlock_32.blockId = "B32" ∧
    inBriefBlock_32.pillar = 1 ∧
    blockValid inBriefBlock_32 = true ∧
    inBriefBlock_32.isCrossArticle = false ∧
    inBriefBlock_32.bodyIds = List.range' 988 27 ∧
    inBriefBlock_32.inBriefIds = [1015, 1016, 1017, 1018, 1019] ∧
    adjResurrectionNodes.length = 32 ∧
    adjResurrectionNodes.map (·.cccId) = List.range' 988 32 ∧
    adjResurrectionNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 27 ∧
    adjResurrectionNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjResurrectionNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    adjResurrectionNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 4 ∧
    adjResurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 3 ∧
    adjResurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 6 ∧
    adjResurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    adjResurrectionNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 1 ∧
    (p1Chunk19[43]'(by rw [hLen19_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk19[47]'(by rw [hLen19_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk19[49]'(by rw [hLen19_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk20[1]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk20[2]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk20[3]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[6]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[8]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk20[9]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL, .R4_PASTORAL] ∧
    (p1Chunk20[10]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk20[11]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk20[13]'(by rw [hLen20_adj]; omega)).secondaryRegisters = [.R3_DEONTIC] ∧
    adjResurrectionNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Non-vacuous verification of all `4` `R4_PASTORAL` anchors (`1007, 1011, 1012, 1014`),
open reception dispositions, secondary registers, complete anchor exhaustion, and
distinctness across cluster taxonomic enums.
-/
theorem adjudicated_resurrection_pastoral_anchors_verified :
    adjResurrectionPastoralAnchors.length = 4 ∧
    adjResurrectionPastoralAnchors.map (fun pa => pa.node.cccId) = [1007, 1011, 1012, 1014] ∧
    (adjResurrectionPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjResurrectionPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_1007.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1011.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1012.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_1014.disposesToOpenReception = true ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjResurrectionNodes →
      pa.node.cccId ∈ [1007, 1011, 1012, 1014]) ∧
    (∀ n ∈ adjResurrectionNodes, n.primaryRegister ≠ .R2_SACRAMENTAL) ∧
    ChristianDeathPastoralGenre.mortalityUrgencyAndCreatorRemembrance ≠
      .prayerfulVigilanceAgainstMortalSin ∧
    ResurrectionRevelationStage.creatorAndCovenantFidelityOT ≠
      .apostolicEyewitnessKerygma ∧
    PostMortemExpectancyAccount.catholicOnceForAllBodilyResurrection ≠
      .disembodiedSpiritualSurvivalOnly ∧
    DeathSignificanceFacet.sinEnteredEnemyCurse ≠
      .christObedientPaschalGain := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, rfl, ?_, ?_,
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  · intro pa _
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
           pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩
  · intro pa hmem
    have hchk :
        adjResurrectionNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [1007, 1011, 1012, 1014])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid
  · intro n hmem hsac
    have hchk : adjResurrectionNodes.all (fun m => m.primaryRegister != .R2_SACRAMENTAL) = true := rfl
    have hn := List.all_eq_true.mp hchk n hmem
    rw [hsac] at hn
    cases hn

/-! ## Section 2: Frozen Canonical Structures (`CanonicalResurrectionOfTheDeadModel`, `CanonicalResurrectionOfTheDeadBody`, `ResurrectionOfTheDeadInBriefPredicates`) -/

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Canonical adjudicated model for `P1_31_ResurrectionOfTheDead` (`CCC 988..1019`),
uniting shared Kernel foundations (`TrinitarianOntology`, `AnalogicalPredicationSystem`,
`HypostaticUnion`, `EcclesialCommunion`, `CompositeHumanNature`, `OriginalSinTransmission`,
`EschatologicalJudgment`, `SupernaturalLife`, `SacramentalConfig`, `HumanFreedom`,
`MoralAct`, and all `4` `R4_PASTORAL` anchors) while keeping uncovered `B32`
bridge targets (`IP-1620 .. IP-1624`) outside `CanonicalResurrectionOfTheDeadBody`.
-/
structure CanonicalResurrectionOfTheDeadModel where
  -- Shared Kernel carriers
  trinity : TrinitarianOntology
  analogy : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  godEntity : analogy.Entity
  mortalBodyEntity : analogy.Entity
  union : HypostaticUnion
  ecclesial : EcclesialCommunion
  humanNature : CompositeHumanNature
  originalSin : OriginalSinTransmission
  eschatology : EschatologicalJudgment
  creedalFaithLife : SupernaturalLife
  graceLife : SupernaturalLife
  baptismCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  believerFreedom : HumanFreedom
  christObedientFreedom : HumanFreedom
  goodDeedsLifeAct : MoralAct
  evilDeedsJudgmentAct : MoralAct
  respectOwnBodyAct : MoralAct
  respectSufferingNeighborBodyAct : MoralAct
  desecrateBodyAct : MoralAct
  christObedientDeathAct : MoralAct
  vigilantConscienceAct : MoralAct
  unrepentedMortalSinAct : MoralAct
  raisingOp : trinity.OperationAdExtra
  -- Pastoral anchors (`1007, 1011, 1012, 1014`)
  pa1007 : PastoralAnchor
  pa1011 : PastoralAnchor
  pa1012 : PastoralAnchor
  pa1014 : PastoralAnchor
  lpa1007 : LiturgicalPrayerAnchor
  lpa1011 : LiturgicalPrayerAnchor
  lpa1012 : LiturgicalPrayerAnchor
  lpa1014 : LiturgicalPrayerAnchor
  -- Taxonomies & pairwise distinctness witnesses
  stageAttested : ResurrectionRevelationStage → Prop
  stageWitness : ResurrectionRevelationStage → Nat
  raisingModeHeld : BodyRaisingMode → Prop
  expectancyHeld : PostMortemExpectancyAccount → Prop
  accountWitness : PostMortemExpectancyAccount → Nat
  deathFacetHeld : DeathSignificanceFacet → Prop
  deathFacetWitness : DeathSignificanceFacet → Nat
  -- Creedal & Progressive Revelation (`988..995`)
  /-- @provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY -/
  creedConfessesTriuneActionAndCulminatesInLastDayResurrectionAndLife : Prop
  /-- @provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY -/
  christRisenLivesForever : Prop
  righteousLiveForeverWithRisenChristAfterDeath : Prop
  indwellingSpiritVivifiesMortalBodiesRom8_11 : Prop
  /-- @provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY -/
  fleshDenotesWeakMortalHumanNature : Prop
  apostlesCreedLiteralResurrectionOfFlesh : Prop
  /-- @provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY -/
  resurrectionEssentialFromBeginningsTertullian : Prop
  firstCorinthians15KerygmaAndFirstfruits : Prop
  /-- @provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY -/
  creatorOfWholeManSoulAndBody : Prop
  covenantFidelityToAbrahamAndMaccabeanMartyrs : Prop
  /-- @provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY -/
  jesusRefutesSadduceesAsGodOfLiving : Prop
  /-- @provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY -/
  jesusIsResurrectionAndLifeJn11_25 : Prop
  believersWhoEatFleshAndDrinkBloodRaisedOnLastDay : Prop
  preEasterDeadRestorationsArePledgeOfDifferentOrder : Prop
  foretellsOwnThirdDaySignOfJonahAndTemple : Prop
  /-- @provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY -/
  apostolicWitnessMealsGroundRisingLikeAndThroughChrist : Prop
  -- What, Who, How, When, Sacramental Participation & Body Dignity (`996..1004`)
  /-- @provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY -/
  spiritualSurvivalAcceptedWhileBodilyResurrectionOpposed : Prop
  /-- @provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY -/
  soulSeparatedFromBodyAtDeath : Prop
  bodyDecaysWhileSoulMeetsGodAwaitingReunion : Prop
  almightyGrantsIncorruptibleLifeViaJesusResurrectionPower : Prop
  /-- @provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY -/
  allDeadRiseToLifeOrJudgmentJn5_29 : Prop
  /-- @provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY -/
  christRaisedWithOwnBodyLk24_39NotMortalReturn : Prop
  ownBorneBodyChangedIntoSpiritualBody : Prop
  lateranIVDS801And1Cor15SeedImperishableAnalogy : Prop
  /-- @provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY -/
  modeExceedsImaginationAccessibleOnlyToFaith : Prop
  irenaeusEucharistForetasteTwoRealitiesEarthlyHeavenly : Prop
  /-- @provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY -/
  associatedWithParousia1Thes4_16LastDay : Prop
  /-- @provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY -/
  baptismalCoRisingInSpiritThroughFaithCol2_12 : Prop
  /-- @provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY -/
  heavenlyLifeHiddenInChristCol3_3 : Prop
  nourishedByEucharistBelongingToBodyOfChrist : Prop
  /-- @provenance ccc_id=1004 span=0..506 register=R3_DEONTIC -/
  bodyAndSoulParticipateInChristDignity1Cor6 : Prop
  respectOwnAndSufferingNeighborBody : Prop
  -- Dying in Christ Jesus & `R4_PASTORAL` (`1005..1014`)
  /-- @provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY -/
  dyingWithChristAwayFromBodyAtHomeWithLord2Cor5_8 : Prop
  /-- @provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY -/
  deathNaturalYetWagesOfSinAndPaschalShareInGrace : Prop
  /-- @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL -/
  temporalMortalityUrgencyRememberCreatorEccl12 : Prop
  /-- @provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY -/
  godDestinedManImmunityPriorToSin : Prop
  deathEnteredContraryToPlanAsLastEnemy : Prop
  /-- @provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY -/
  christFreeObedientSubmissionTurnsCurseToBlessing : Prop
  /-- @provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY -/
  toDieIsGainPhil1_21AndBaptismCompletedInGrace : Prop
  physicalDeathCompletesIncorporationIntoRedeemingAct : Prop
  /-- @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL -/
  godCallsBelieverToLovingObedienceAndSeeGod : Prop
  /-- @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL -/
  liturgyPrefaceLifeChangedNotEnded : Prop
  /-- @provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY -/
  singleEarthlyCourseOnceToDieNoReincarnation : Prop
  /-- @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL -/
  litanyHailMaryJosephAndQuietConscienceAgainstSecondDeath : Prop
  -- Unassumed *In Brief* bridge targets (`IP-1620 .. IP-1624`)
  /-- @provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY -/
  wordMadeFleshToRedeemFlesh : Prop
  /-- @provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY -/
  tertullianCaroSalutisCardoFulfillment : Prop
  /-- @provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY -/
  lyonsIIDS854ThisFleshAndTombCorruptible : Prop
  /-- @provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY -/
  bodilyDeathAttributedToOriginalSin : Prop
  /-- @provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY -/
  deathConqueredAndSalvationOpenedForAll : Prop

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 988..1014` (`B32.bodyIds`),
keeping `IP-1620 .. IP-1624` bridge conclusions unassumed.
-/
structure CanonicalResurrectionOfTheDeadBody
    (M : CanonicalResurrectionOfTheDeadModel) : Prop where
  /-- @provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY -/
  carrierCoherence :
    M.originalSin.humanNature = M.humanNature ∧
    M.humanNature.isCanonical = true ∧
    M.originalSin.isCanonical = true ∧
    M.eschatology.isCanonical = true ∧
    M.union.isCanonical = true ∧
    M.ecclesial.isCanonical = true ∧
    M.creatorProfile.isInfinite = true ∧
    M.creatorProfile.isSimple = true ∧
    M.creatorProfile.isEternal = true ∧
    M.analogy.isCreator M.godEntity ∧
    M.analogy.isCreature M.mortalBodyEntity ∧
    M.analogy.analogicallyGood M.godEntity ∧
    M.analogy.analogicallyGood M.mortalBodyEntity
  /--
  @provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
  @provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
  @provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
  @provenance ccc_id=991 span=0..537 register=R1_ONTOLOGY
  @provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
  @provenance ccc_id=993 span=0..334 register=R1_ONTOLOGY
  @provenance ccc_id=994 span=0..589 register=R1_ONTOLOGY
  @provenance ccc_id=995 span=0..269 register=R1_ONTOLOGY
  -/
  creedalAndProgressiveRevelation :
    M.creedConfessesTriuneActionAndCulminatesInLastDayResurrectionAndLife ∧
    M.christRisenLivesForever ∧
    M.righteousLiveForeverWithRisenChristAfterDeath ∧
    M.indwellingSpiritVivifiesMortalBodiesRom8_11 ∧
    M.trinity.actsAdExtra M.trinity.father M.raisingOp ∧
    M.trinity.actsAdExtra M.trinity.son M.raisingOp ∧
    M.trinity.actsAdExtra M.trinity.holySpirit M.raisingOp ∧
    M.creedalFaithLife.isActive = true ∧
    M.creedalFaithLife.hope = true ∧
    M.creedalFaithLife.grace.indwellingTrinity = true ∧
    M.fleshDenotesWeakMortalHumanNature ∧
    M.apostlesCreedLiteralResurrectionOfFlesh ∧
    M.humanNature.soulIsImmortal = true ∧
    M.humanNature.bodyReunitedAtResurrection = true ∧
    M.humanNature.bodyIsGood = true ∧
    M.resurrectionEssentialFromBeginningsTertullian ∧
    M.firstCorinthians15KerygmaAndFirstfruits ∧
    M.creatorOfWholeManSoulAndBody ∧
    M.covenantFidelityToAbrahamAndMaccabeanMartyrs ∧
    M.jesusRefutesSadduceesAsGodOfLiving ∧
    M.jesusIsResurrectionAndLifeJn11_25 ∧
    M.believersWhoEatFleshAndDrinkBloodRaisedOnLastDay ∧
    M.preEasterDeadRestorationsArePledgeOfDifferentOrder ∧
    M.foretellsOwnThirdDaySignOfJonahAndTemple ∧
    M.apostolicWitnessMealsGroundRisingLikeAndThroughChrist ∧
    (∀ s : ResurrectionRevelationStage, M.stageAttested s) ∧
    (∀ s1 s2 : ResurrectionRevelationStage, s1 ≠ s2 → M.stageWitness s1 ≠ M.stageWitness s2) ∧
    (∀ m : BodyRaisingMode, M.raisingModeHeld m) ∧
    BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody
  /--
  @provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
  @provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
  @provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
  @provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
  @provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
  @provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
  @provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
  @provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
  @provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
  -/
  bodilyRisingSacramentsAndDeontic :
    M.spiritualSurvivalAcceptedWhileBodilyResurrectionOpposed ∧
    M.expectancyHeld .catholicOnceForAllBodilyResurrection ∧
    (∀ a : PostMortemExpectancyAccount,
      isOrthodoxPostMortemAccount a = false → ¬ M.expectancyHeld a) ∧
    (∀ a1 a2 : PostMortemExpectancyAccount, a1 ≠ a2 → M.accountWitness a1 ≠ M.accountWitness a2) ∧
    M.soulSeparatedFromBodyAtDeath ∧
    M.bodyDecaysWhileSoulMeetsGodAwaitingReunion ∧
    M.almightyGrantsIncorruptibleLifeViaJesusResurrectionPower ∧
    M.humanNature.soulIsFormOfBody = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.allDeadRiseToLifeOrJudgmentJn5_29 ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.mechanicalUniversalismRejected = true ∧
    M.goodDeedsLifeAct.isDeliberate = true ∧
    M.goodDeedsLifeAct.isIntegralGood = true ∧
    M.goodDeedsLifeAct.evaluateObjective = .morallyGood ∧
    M.evilDeedsJudgmentAct.isDeliberate = true ∧
    M.evilDeedsJudgmentAct.object.isIntrinsicallyDisordered = true ∧
    M.christRaisedWithOwnBodyLk24_39NotMortalReturn ∧
    M.ownBorneBodyChangedIntoSpiritualBody ∧
    M.lateranIVDS801And1Cor15SeedImperishableAnalogy ∧
    M.modeExceedsImaginationAccessibleOnlyToFaith ∧
    M.irenaeusEucharistForetasteTwoRealitiesEarthlyHeavenly ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true ∧
    M.eucharistCfg.isLicit = true ∧
    M.eucharistCfg.isFruitful = true ∧
    M.associatedWithParousia1Thes4_16LastDay ∧
    M.eschatology.generalTiming = .generalFinalAtParousia ∧
    M.eschatology.generalIncludesBodilyResurrection = true ∧
    M.baptismalCoRisingInSpiritThroughFaithCol2_12 ∧
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.baptismCfg.isLicit = true ∧
    M.baptismCfg.isFruitful = true ∧
    M.heavenlyLifeHiddenInChristCol3_3 ∧
    M.nourishedByEucharistBelongingToBodyOfChrist ∧
    M.bodyAndSoulParticipateInChristDignity1Cor6 ∧
    M.respectOwnAndSufferingNeighborBody ∧
    M.believerFreedom.isAuthenticExercise = true ∧
    M.respectOwnBodyAct.isDeliberate = true ∧
    M.respectOwnBodyAct.isIntegralGood = true ∧
    M.respectOwnBodyAct.evaluateObjective = .morallyGood ∧
    M.respectSufferingNeighborBodyAct.isDeliberate = true ∧
    M.respectSufferingNeighborBodyAct.isIntegralGood = true ∧
    M.respectSufferingNeighborBodyAct.evaluateObjective = .morallyGood ∧
    M.desecrateBodyAct.isDeliberate = true ∧
    M.desecrateBodyAct.object.isIntrinsicallyDisordered = true
  /--
  @provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY
  @provenance ccc_id=1006 span=0..288 register=R1_ONTOLOGY
  @provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
  @provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
  @provenance ccc_id=1010 span=0..781 register=R1_ONTOLOGY
  @provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
  -/
  dyingInChristDoctrine :
    M.dyingWithChristAwayFromBodyAtHomeWithLord2Cor5_8 ∧
    M.deathNaturalYetWagesOfSinAndPaschalShareInGrace ∧
    M.graceLife.isActive = true ∧
    M.graceLife.grace.sanctifyingGrace = true ∧
    M.godDestinedManImmunityPriorToSin ∧
    M.deathEnteredContraryToPlanAsLastEnemy ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.christFreeObedientSubmissionTurnsCurseToBlessing ∧
    M.christObedientFreedom.isAuthenticExercise = true ∧
    M.christObedientFreedom.cooperatingWithGrace = true ∧
    M.christObedientDeathAct.isDeliberate = true ∧
    M.christObedientDeathAct.isIntegralGood = true ∧
    M.christObedientDeathAct.evaluateObjective = .morallyGood ∧
    M.toDieIsGainPhil1_21AndBaptismCompletedInGrace ∧
    M.physicalDeathCompletesIncorporationIntoRedeemingAct ∧
    M.singleEarthlyCourseOnceToDieNoReincarnation ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    (∀ f : DeathSignificanceFacet, M.deathFacetHeld f) ∧
    (∀ f1 f2 : DeathSignificanceFacet, f1 ≠ f2 → M.deathFacetWitness f1 ≠ M.deathFacetWitness f2)
  /--
  @provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
  @provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
  @provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
  @provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.pa1007.node.cccId = 1007 ∧
    M.pa1007.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1007.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.lpa1007.anchor = M.pa1007 ∧
    M.lpa1007.disposesToOpenReception = true ∧
    M.temporalMortalityUrgencyRememberCreatorEccl12 ∧
    M.pa1011.node.cccId = 1011 ∧
    M.pa1011.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1011.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    M.lpa1011.anchor = M.pa1011 ∧
    M.lpa1011.disposesToOpenReception = true ∧
    M.godCallsBelieverToLovingObedienceAndSeeGod ∧
    M.pa1012.node.cccId = 1012 ∧
    M.pa1012.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1012.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    M.lpa1012.anchor = M.pa1012 ∧
    M.lpa1012.disposesToOpenReception = true ∧
    M.liturgyPrefaceLifeChangedNotEnded ∧
    M.pa1014.node.cccId = 1014 ∧
    M.pa1014.node.primaryRegister = .R4_PASTORAL ∧
    M.pa1014.node.secondaryRegisters = [.R3_DEONTIC] ∧
    M.lpa1014.anchor = M.pa1014 ∧
    M.lpa1014.disposesToOpenReception = true ∧
    M.litanyHailMaryJosephAndQuietConscienceAgainstSecondDeath ∧
    M.vigilantConscienceAct.isDeliberate = true ∧
    M.vigilantConscienceAct.isIntegralGood = true ∧
    M.vigilantConscienceAct.evaluateObjective = .morallyGood ∧
    M.unrepentedMortalSinAct.isDeliberate = true ∧
    M.unrepentedMortalSinAct.object.isIntrinsicallyDisordered = true

/-! ### Locked *In Brief* Target Predicates (`B32: CCC 1015..1019`) -/

/-- @provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY -/
def InBrief1015 (M : CanonicalResurrectionOfTheDeadModel) : Prop :=
  M.creatorOfWholeManSoulAndBody ∧
  M.humanNature.bodyIsGood = true ∧
  M.humanNature.bodyReunitedAtResurrection = true ∧
  M.wordMadeFleshToRedeemFlesh ∧
  M.tertullianCaroSalutisCardoFulfillment

/-- @provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY -/
def InBrief1016 (M : CanonicalResurrectionOfTheDeadModel) : Prop :=
  M.soulSeparatedFromBodyAtDeath ∧
  M.christRisenLivesForever ∧
  M.humanNature.soulIsImmortal = true ∧
  M.humanNature.bodyReunitedAtResurrection = true ∧
  M.eschatology.soulReunitedWithOwnBody = true ∧
  M.eschatology.bodilyResurrectionAllDead = true ∧
  M.eschatology.generalTiming = .generalFinalAtParousia

/-- @provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY -/
def InBrief1017 (M : CanonicalResurrectionOfTheDeadModel) : Prop :=
  M.humanNature.bodyReunitedAtResurrection = true ∧
  M.ownBorneBodyChangedIntoSpiritualBody ∧
  M.lyonsIIDS854ThisFleshAndTombCorruptible

/-- @provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY -/
def InBrief1018 (M : CanonicalResurrectionOfTheDeadModel) : Prop :=
  M.originalSin.isCanonical = true ∧
  M.godDestinedManImmunityPriorToSin ∧
  M.bodilyDeathAttributedToOriginalSin

/-- @provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY -/
def InBrief1019 (M : CanonicalResurrectionOfTheDeadModel) : Prop :=
  M.christObedientFreedom.isAuthenticExercise = true ∧
  M.christObedientFreedom.cooperatingWithGrace = true ∧
  M.deathEnteredContraryToPlanAsLastEnemy ∧
  M.deathConqueredAndSalvationOpenedForAll

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_32` / `B32`: `CCC 1015..1019`).
-/
structure ResurrectionOfTheDeadInBriefPredicates
    (M : CanonicalResurrectionOfTheDeadModel) : Prop where
  ib1015 : InBrief1015 M
  ib1016 : InBrief1016 M
  ib1017 : InBrief1017 M
  ib1018 : InBrief1018 M
  ib1019 : InBrief1019 M

/-! ## Section 3: Coherence, Non-Collapse, Sacramental, & Deontic Theorems -/

/--
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=996 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1000 span=0..506 register=R1_ONTOLOGY
@provenance ccc_id=1002 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=1003 span=0..425 register=R1_ONTOLOGY
@provenance ccc_id=1004 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1013 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Master doctrinal, sacramental, analogical, eschatological, and `R3_DEONTIC` coherence
theorem for `P1_31_ResurrectionOfTheDead`.
-/
theorem adjudicated_resurrection_doctrinal_sacramental_and_deontic_coherence
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (g : Bool) :
    (M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit ∧
     M.humanNature.formsSingleHumanNature = true ∧
     M.humanNature.soulOrigin = .immediateCreationByGod ∧
     M.originalSin.createdNatureRemainsGood = true ∧
     M.godEntity ≠ M.mortalBodyEntity ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity) ∧
    (¬ M.expectancyHeld .disembodiedSpiritualSurvivalOnly ∧
     ¬ M.expectancyHeld .reincarnationCycleAfterDeath ∧
     M.eschatology.particularTiming ≠ M.eschatology.generalTiming ∧
     M.stageWitness .creatorAndCovenantFidelityOT ≠ M.stageWitness .christLivingGodAndPersonNT ∧
     M.stageWitness .christLivingGodAndPersonNT ≠ M.stageWitness .apostolicEyewitnessKerygma ∧
     M.stageWitness .creatorAndCovenantFidelityOT ≠ M.stageWitness .apostolicEyewitnessKerygma ∧
     M.accountWitness .catholicOnceForAllBodilyResurrection ≠
       M.accountWitness .disembodiedSpiritualSurvivalOnly ∧
     M.accountWitness .disembodiedSpiritualSurvivalOnly ≠
       M.accountWitness .reincarnationCycleAfterDeath ∧
     M.accountWitness .catholicOnceForAllBodilyResurrection ≠
       M.accountWitness .reincarnationCycleAfterDeath ∧
     M.deathFacetWitness .naturalTemporalTerminus ≠ M.deathFacetWitness .sinEnteredEnemyCurse ∧
     M.deathFacetWitness .sinEnteredEnemyCurse ≠ M.deathFacetWitness .christObedientPaschalGain ∧
     M.deathFacetWitness .naturalTemporalTerminus ≠ M.deathFacetWitness .christObedientPaschalGain) ∧
    (({ M.baptismCfg with
        minister := { M.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.eucharistCfg with
        minister := { M.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament M.baptismCfg).character.indelible = true) ∧
    (M.goodDeedsLifeAct.evaluateObjective = .morallyGood ∧
     M.respectOwnBodyAct.evaluateObjective = .morallyGood ∧
     M.respectSufferingNeighborBodyAct.evaluateObjective = .morallyGood ∧
     M.christObedientDeathAct.evaluateObjective = .morallyGood ∧
     M.vigilantConscienceAct.evaluateObjective = .morallyGood ∧
     M.evilDeedsJudgmentAct.evaluateObjective = .morallyEvil ∧
     M.evilDeedsJudgmentAct.isIntegralGood = false ∧
     M.desecrateBodyAct.evaluateObjective = .morallyEvil ∧
     M.desecrateBodyAct.isIntegralGood = false ∧
     M.unrepentedMortalSinAct.evaluateObjective = .morallyEvil ∧
     M.unrepentedMortalSinAct.isIntegralGood = false) := by
  have hc := hBody.carrierCoherence
  have hcr := hBody.creedalAndProgressiveRevelation
  have hbr := hBody.bodilyRisingSacramentsAndDeontic
  have hdy := hBody.dyingInChristDoctrine
  have hpa := hBody.pastoralAnchorsIntact
  have htri := ousia_identity_does_not_collapse_hypostases M.trinity
  have hhum := compositeHumanNature_blocks_substance_dualism_and_traducianism M.humanNature hc.2.1
  have hsin := originalSin_privation_preserves_nature_goodness M.originalSin hc.2.2.1
  have hana := analogical_separates_creator_and_creature M.analogy hc.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2.1
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hdist := particular_vs_final_judgment_distinct M.eschatology hc.2.2.2.1
  have hst := hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hacc := hbr.2.2.2.1
  have hfac := hdy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvb := valid_independent_of_minister_holiness M.baptismCfg g
  have hve := valid_independent_of_minister_holiness M.eucharistCfg g
  have hbapSac := hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbapVal := hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heucVal := hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hbapSac hbapVal
  have hevEv := intrinsic_evil_object_never_good M.evilDeedsJudgmentAct
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hevRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.evilDeedsJudgmentAct
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdesEv := intrinsic_evil_object_never_good M.desecrateBodyAct
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdesRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.desecrateBodyAct
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsinEv := intrinsic_evil_object_never_good M.unrepentedMortalSinAct
    hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsinRed := good_end_and_consequences_cannot_redeem_intrinsic_evil M.unrepentedMortalSinAct
    hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨htri.2.2.1, htri.2.2.2.1, hhum.1, hhum.2.2.1, hsin.2.1, hana, hsub.2.2.2⟩,
    ⟨hbr.2.2.1 .disembodiedSpiritualSurvivalOnly rfl,
     hbr.2.2.1 .reincarnationCycleAfterDeath rfl,
     hdist.1,
     hst .creatorAndCovenantFidelityOT .christLivingGodAndPersonNT (by intro h; cases h),
     hst .christLivingGodAndPersonNT .apostolicEyewitnessKerygma (by intro h; cases h),
     hst .creatorAndCovenantFidelityOT .apostolicEyewitnessKerygma (by intro h; cases h),
     hacc .catholicOnceForAllBodilyResurrection .disembodiedSpiritualSurvivalOnly (by intro h; cases h),
     hacc .disembodiedSpiritualSurvivalOnly .reincarnationCycleAfterDeath (by intro h; cases h),
     hacc .catholicOnceForAllBodilyResurrection .reincarnationCycleAfterDeath (by intro h; cases h),
     hfac .naturalTemporalTerminus .sinEnteredEnemyCurse (by intro h; cases h),
     hfac .sinEnteredEnemyCurse .christObedientPaschalGain (by intro h; cases h),
     hfac .naturalTemporalTerminus .christObedientPaschalGain (by intro h; cases h)⟩,
    ⟨?_, ?_, hch.2.1⟩,
    ⟨hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hdy.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hevEv, hevRed.1, hdesEv, hdesRed.1, hsinEv, hsinRed.1⟩⟩
  · rw [hvb, hbapVal]
  · rw [hve, heucVal]

/-! ## Section 4: Direct Zero-Bridge `1016`, Direct Cores, & Bridged Entailments (`IP-1620 .. IP-1624`) -/

/--
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=992 span=0..705 register=R1_ONTOLOGY
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1015`: Creator of whole man, bodily goodness, and fleshly reunion.
-/
theorem body_directly_entails_inBrief1015_core
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    M.creatorOfWholeManSoulAndBody ∧
    M.humanNature.bodyIsGood = true ∧
    M.humanNature.bodyReunitedAtResurrection = true :=
  ⟨hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
Entailment of `InBrief1015` isolating `IP-1620` (`IP1620_WordMadeFleshRedemptionOfFleshBridge`)
and `IP-1621` (`IP1621_TertullianCaroSalutisCardoBridge`).
-/
theorem body_entails_inBrief1015
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (hip1620 : IP1620_WordMadeFleshRedemptionOfFleshBridge
      M.union M.creatorOfWholeManSoulAndBody M.wordMadeFleshToRedeemFlesh)
    (hip1621 : IP1621_TertullianCaroSalutisCardoBridge
      M.humanNature M.wordMadeFleshToRedeemFlesh M.tertullianCaroSalutisCardoFulfillment) :
    InBrief1015 M := by
  have hc := body_directly_entails_inBrief1015_core M hBody
  have hcan := hBody.carrierCoherence.2.2.2.2.1
  simp only [HypostaticUnion.isCanonical, HumanNature.isCanonical,
    CompositeHumanNature.isCanonical, Bool.and_eq_true] at hcan
  have hflesh : M.union.humanSpec.trueCorporealFlesh = true := hcan.1.1.1.1.1.1.1.2.1.2
  have hgood : M.union.humanSpec.composition.bodyIsGood = true := hcan.1.1.1.1.1.1.1.2.1.1.1.2
  have hw := hip1620.incarnationalFleshAssumptionToRedemption
    M.union.humanNatureAssumedBySon hflesh hgood hc.1
  have ht := hip1621.creationAndRedemptionToTertullianHinge hc.2.1 hc.2.2 hw
  exact ⟨hc.1, hc.2.1, hc.2.2, hw, ht⟩

/--
@provenance ccc_id=989 span=0..482 register=R1_ONTOLOGY
@provenance ccc_id=997 span=0..335 register=R1_ONTOLOGY
@provenance ccc_id=998 span=0..158 register=R1_ONTOLOGY
@provenance ccc_id=1001 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=1005 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
Direct zero-bridge entailment: `CCC 989, 997, 998, 1001, 1005` directly entail `InBrief1016`
with zero external implicit premises.
-/
theorem body_directly_entails_inBrief1016
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    InBrief1016 M :=
  ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.1,
   hBody.creedalAndProgressiveRevelation.2.1,
   hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.1,
   hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.1,
   hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=990 span=0..272 register=R1_ONTOLOGY
@provenance ccc_id=999 span=0..748 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1017`: bodily reunion and spiritual transformation.
-/
theorem body_directly_entails_inBrief1017_core
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    M.humanNature.bodyReunitedAtResurrection = true ∧
    M.ownBorneBodyChangedIntoSpiritualBody :=
  ⟨hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
Entailment of `InBrief1017` isolating `IP-1622` (`IP1622_LyonsIIDS854NumericalFleshAndTombBridge`).
-/
theorem body_entails_inBrief1017
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (hip1622 : IP1622_LyonsIIDS854NumericalFleshAndTombBridge
      M.humanNature M.ownBorneBodyChangedIntoSpiritualBody M.lyonsIIDS854ThisFleshAndTombCorruptible) :
    InBrief1017 M :=
  have hc := body_directly_entails_inBrief1017_core M hBody
  ⟨hc.1, hc.2, hip1622.lateranIdentityToLyonsIIDS854AndTomb hc.1 hc.2⟩

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1018`: canonical original sin and pre-lapsarian immunity.
-/
theorem body_directly_entails_inBrief1018_core
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    M.originalSin.isCanonical = true ∧
    M.godDestinedManImmunityPriorToSin :=
  ⟨hBody.carrierCoherence.2.2.1, hBody.dyingInChristDoctrine.2.2.2.2.1⟩

/--
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
Entailment of `InBrief1018` isolating `IP-1623` (`IP1623_AdamicOriginalSinDeathAttributionBridge`).
-/
theorem body_entails_inBrief1018
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (hip1623 : IP1623_AdamicOriginalSinDeathAttributionBridge
      M.originalSin M.godDestinedManImmunityPriorToSin M.bodilyDeathAttributedToOriginalSin) :
    InBrief1018 M :=
  have hc := body_directly_entails_inBrief1018_core M hBody
  have hmode := (originalSin_distinct_from_personal_sin M.originalSin hc.1).1
  ⟨hc.1, hc.2, hip1623.primalSinImmunityLossToOriginalSin hc.1 hmode hc.2⟩

/--
@provenance ccc_id=1008 span=0..493 register=R1_ONTOLOGY
@provenance ccc_id=1009 span=0..321 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 1019`: Christ's free obedient submission and death's enemy status.
-/
theorem body_directly_entails_inBrief1019_core
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    M.christObedientFreedom.isAuthenticExercise = true ∧
    M.christObedientFreedom.cooperatingWithGrace = true ∧
    M.deathEnteredContraryToPlanAsLastEnemy :=
  ⟨hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.1,
   hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.2.1,
   hBody.dyingInChristDoctrine.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Entailment of `InBrief1019` isolating `IP-1624` (`IP1624_PaschalDeathConquestAndUniversalSalvationBridge`).
-/
theorem body_entails_inBrief1019
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (hip1624 : IP1624_PaschalDeathConquestAndUniversalSalvationBridge
      M.christObedientFreedom M.christFreeObedientSubmissionTurnsCurseToBlessing
      M.deathConqueredAndSalvationOpenedForAll) :
    InBrief1019 M :=
  have hc := body_directly_entails_inBrief1019_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1624.obedientSubmissionToUniversalVictory hc.1 hc.2.1
     hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Master *In Brief* entailment deriving `ResurrectionOfTheDeadInBriefPredicates M` (`B32: 1015..1019`)
from `CanonicalResurrectionOfTheDeadBody M` plus `IP-1620 .. IP-1624` (and zero bridges for `1016`).
-/
theorem body_entails_resurrection_inBrief
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M)
    (hip1620 : IP1620_WordMadeFleshRedemptionOfFleshBridge
      M.union M.creatorOfWholeManSoulAndBody M.wordMadeFleshToRedeemFlesh)
    (hip1621 : IP1621_TertullianCaroSalutisCardoBridge
      M.humanNature M.wordMadeFleshToRedeemFlesh M.tertullianCaroSalutisCardoFulfillment)
    (hip1622 : IP1622_LyonsIIDS854NumericalFleshAndTombBridge
      M.humanNature M.ownBorneBodyChangedIntoSpiritualBody M.lyonsIIDS854ThisFleshAndTombCorruptible)
    (hip1623 : IP1623_AdamicOriginalSinDeathAttributionBridge
      M.originalSin M.godDestinedManImmunityPriorToSin M.bodilyDeathAttributedToOriginalSin)
    (hip1624 : IP1624_PaschalDeathConquestAndUniversalSalvationBridge
      M.christObedientFreedom M.christFreeObedientSubmissionTurnsCurseToBlessing
      M.deathConqueredAndSalvationOpenedForAll) :
    ResurrectionOfTheDeadInBriefPredicates M :=
  { ib1015 := body_entails_inBrief1015 M hBody hip1620 hip1621
    ib1016 := body_directly_entails_inBrief1016 M hBody
    ib1017 := body_entails_inBrief1017 M hBody hip1622
    ib1018 := body_entails_inBrief1018 M hBody hip1623
    ib1019 := body_entails_inBrief1019 M hBody hip1624 }

/-! ## Section 5: Bidirectional Correspondence with Blind Track A (`BlindA ↔ Canonical`) -/

private def mkAdjResPastoralList (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) : List ResurrectionPastoralAnchor :=
  let hpa := hBody.pastoralAnchorsIntact
  [ { anchor := M.pa1007
      liturgicalPrayer := M.lpa1007
      genre := .mortalityUrgencyAndCreatorRemembrance
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := hpa.2.2.1
      crossRefs := []
      crossRefsValid := rfl
      sameAnchor := hpa.2.2.2.1 }
  , { anchor := M.pa1011
      liturgicalPrayer := M.lpa1011
      genre := .filialDesireToDepartAndSeeGod
      expectedSecondary := [.R1_ONTOLOGY]
      secondaryMatches := hpa.2.2.2.2.2.2.2.2.1
      crossRefs := [1025]
      crossRefsValid := rfl
      sameAnchor := hpa.2.2.2.2.2.2.2.2.2.1 }
  , { anchor := M.pa1012
      liturgicalPrayer := M.lpa1012
      genre := .liturgicalPrefaceLifeChangedNotEnded
      expectedSecondary := [.R2_SACRAMENTAL]
      secondaryMatches := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := []
      crossRefsValid := rfl
      sameAnchor := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  , { anchor := M.pa1014
      liturgicalPrayer := M.lpa1014
      genre := .prayerfulVigilanceAgainstMortalSin
      expectedSecondary := [.R3_DEONTIC]
      secondaryMatches := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      crossRefs := [2676, 2677]
      crossRefsValid := rfl
      sameAnchor := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 } ]

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Unconditional projection of `(M, hBody)` into `BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    ResurrectionBodyDoctrine where
  creedalRev :=
    { trinity := M.trinity
      humanNature := M.humanNature
      eschatology := M.eschatology
      creedalFaithLife := M.creedalFaithLife
      eucharistPledgeCfg := M.eucharistCfg
      raisingOp := M.raisingOp
      stageAttested := M.stageAttested
      creedCulminatesInLastDayResurrectionAndLife := true
      triuneResurrectionAgencyWithIndwellingSpirit :=
        ⟨hBody.creedalAndProgressiveRevelation.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.1,
         hBody.carrierCoherence.2.2.2.1⟩
      fleshDenotesWeakMortalHumanReanimated :=
        ⟨hBody.carrierCoherence.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      resurrectionOfDeadEssentialToKerygmaFirstfruits := true
      creatorOfWholeManAndCovenantFidelityHope := true
      maccabeanMartyrsConfessCreatorRaising := true
      jesusRefutesSadduceesAsGodOfLiving := true
      christPersonResurrectionAndEucharisticPledge :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      foretellsOwnThirdDaySignOfJonah := true
      apostolicMealsWithRisenLordGroundHope := true
      allThreeRevelationStagesAttested :=
        hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  bodilyRising :=
    { humanNature := M.humanNature
      eschatology := M.eschatology
      baptismCfg := M.baptismCfg
      eucharistCfg := M.eucharistCfg
      believerFreedom := M.believerFreedom
      respectHumanBodyAct := M.respectOwnBodyAct
      desecrateBodyAct := M.desecrateBodyAct
      expectancyHeld := M.expectancyHeld
      orthodoxAccountRejectsDisembodiedOrCyclicalRivals :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.1⟩
      soulSeparationAwaitsAlmightyIncorruptibleReunion :=
        ⟨hBody.carrierCoherence.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.1,
         hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.1⟩
      universalRaisingForLifeOrJudgment :=
        ⟨hBody.carrierCoherence.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.1⟩
      sameBorneBodyChangedIntoImperishableSpiritualBody := true
      modeAccessibleOnlyByFaithYetForetastedInEucharist :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      definitiveRaisingAssociatedWithParousiaLastDay :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      baptismalCoRisingAlreadyActiveInSpirit :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      heavenlyLifeHiddenInChristNourishedByEucharist := true
      bodyDignityRequiresRespectForSelfAndSufferingNeighbor :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  dyingInChrist :=
    { originalSin := M.originalSin
      eschatology := M.eschatology
      baptismCfg := M.baptismCfg
      graceLife := M.graceLife
      christObedientFreedom := M.christObedientFreedom
      vigilantConscienceAct := M.vigilantConscienceAct
      unrepentedMortalSinAct := M.unrepentedMortalSinAct
      pastoralAnchors := mkAdjResPastoralList M hBody
      deathFacetHeld := M.deathFacetHeld
      departureSeparatesSoulUntilResurrectionReunion :=
        ⟨by rw [hBody.carrierCoherence.1]
            exact hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.1,
         by rw [hBody.carrierCoherence.1]
            exact hBody.creedalAndProgressiveRevelation.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      dyingInGraceSharesLordDeathAndResurrection :=
        ⟨hBody.dyingInChristDoctrine.2.2.1, hBody.dyingInChristDoctrine.2.2.2.1⟩
      temporalMortalityLendsUrgencyToFulfillment := true
      deathEnteredContraryToPlanAsSinConsequence :=
        ⟨hBody.carrierCoherence.2.2.1, hBody.dyingInChristDoctrine.2.2.2.2.2.2.1⟩
      godDestinedManImmunityPriorToSin := true
      deathRemainsLastEnemyToBeConquered := true
      christFreeObedientSubmissionTurnsCurseToBlessing :=
        ⟨hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.1,
         hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.2.1⟩
      baptismalDyingWithChristCompletedInGrace :=
        ⟨hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.bodilyRisingSacramentsAndDeontic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      godCallsBelieverToLovingObedienceInDeath := true
      liturgyProclaimsLifeChangedNotEnded := true
      pilgrimageEndsOnceForAllWithoutReincarnation :=
        ⟨hBody.carrierCoherence.2.2.2.1,
         hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      noReturnToRepeatedEarthlyLives := true
      pastoralVigilanceClearsConscienceAndGuardsAgainstSecondDeath :=
        ⟨hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      pastoralIdsExact := by
        simp [mkAdjResPastoralList,
          hBody.pastoralAnchorsIntact.1,
          hBody.pastoralAnchorsIntact.2.2.2.2.2.2.1,
          hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      allThreeDeathFacetsHeld :=
        hBody.dyingInChristDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  tertullianHingeAndWordMadeFleshRedemption :=
    M.wordMadeFleshToRedeemFlesh ∧ M.tertullianCaroSalutisCardoFulfillment
  lyonsIIDS854NumericalFleshAndTombCorruptibility :=
    M.lyonsIIDS854ThisFleshAndTombCorruptible
  adamicOriginalSinAttributionToBodilyDeath :=
    M.bodilyDeathAttributedToOriginalSin
  paschalDeathConquersDeathAndOpensSalvationToAll :=
    M.deathConqueredAndSalvationOpenedForAll
  sharedEschatologyAligned := ⟨rfl, rfl⟩
  sharedHumanNatureAligned := ⟨rfl, hBody.carrierCoherence.1.symm⟩
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private inductive AdjResAnalogicalEntity where
  | creatorGod
  | finiteBody
  deriving DecidableEq, Repr, BEq

private def adjResAnalogical : AnalogicalPredicationSystem where
  Entity := AdjResAnalogicalEntity
  isCreator := fun e => e = .creatorGod
  isCreature := fun e => e = .finiteBody
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e = .finiteBody
  creatorCreatureDisjoint := fun e h => by cases e <;> cases h.1 <;> cases h.2
  creatorNotFinite := fun e hg hf => by cases e <;> cases hg <;> cases hf
  creatureFiniteWhenGood := fun _ hc _ => hc
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g with
    | creatorGod =>
      cases c with
      | creatorGod => cases hc
      | finiteBody => exact fun h => by cases h
    | finiteBody => cases hg

private def adjResUnion (B : ResurrectionBodyDoctrine) : HypostaticUnion where
  trinity := B.creedalRev.trinity
  divineSpec :=
    { creator := { label := "AdjWord", isInfinite := true, isSimple := true, isEternal := true }
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := B.creedalRev.humanNature
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := fun h => by cases h
  completeDualNatures := fun n => by
    cases n
    · left; rfl
    · right; rfl
  natureOwner := fun _ => B.creedalRev.trinity.son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

private def adjResEcclesial : EcclesialCommunion where
  Community := Bool
  catholicChurch := true
  separatedCommunity := false
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = true
  hasRealSanctifyingElements := fun _ => True
  inVisiblePetrineCommunion := fun c => c = true
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ _ => trivial
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := trivial
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def mkAdjGoodAct (lbl endLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := lbl
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances := []

private def mkAdjEvilAct (lbl endLbl : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := lbl
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLbl
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

/--
@provenance ccc_id=988 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Lift `BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionBodyDoctrine` into
`CanonicalResurrectionOfTheDeadModel`.
-/
def blindAToCanonical (B : ResurrectionBodyDoctrine) : CanonicalResurrectionOfTheDeadModel where
  trinity := B.creedalRev.trinity
  analogy := adjResAnalogical
  creatorProfile := { label := "AdjCreator", isInfinite := true, isSimple := true, isEternal := true }
  godEntity := .creatorGod
  mortalBodyEntity := .finiteBody
  union := adjResUnion B
  ecclesial := adjResEcclesial
  humanNature := B.creedalRev.humanNature
  originalSin := B.dyingInChrist.originalSin
  eschatology := B.creedalRev.eschatology
  creedalFaithLife := B.creedalRev.creedalFaithLife
  graceLife := B.dyingInChrist.graceLife
  baptismCfg := B.bodilyRising.baptismCfg
  eucharistCfg := B.bodilyRising.eucharistCfg
  believerFreedom := B.bodilyRising.believerFreedom
  christObedientFreedom := B.dyingInChrist.christObedientFreedom
  goodDeedsLifeAct := mkAdjGoodAct "doGoodInChrist" "resurrectionOfLife"
  evilDeedsJudgmentAct := mkAdjEvilAct "doEvilObstinately" "resurrectionOfJudgment"
  respectOwnBodyAct := B.bodilyRising.respectHumanBodyAct
  respectSufferingNeighborBodyAct := B.bodilyRising.respectHumanBodyAct
  desecrateBodyAct := B.bodilyRising.desecrateBodyAct
  christObedientDeathAct := mkAdjGoodAct "obedientSubmissionToFather" "transformCurseToBlessing"
  vigilantConscienceAct := B.dyingInChrist.vigilantConscienceAct
  unrepentedMortalSinAct := B.dyingInChrist.unrepentedMortalSinAct
  raisingOp := B.creedalRev.raisingOp
  pa1007 :=
    match B.dyingInChrist.pastoralAnchors with
    | a :: _ => a.anchor
    | [] => adjPastoralAnchor_1007
  pa1011 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: b :: _ => b.anchor
    | _ => adjPastoralAnchor_1011
  pa1012 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: _ :: c :: _ => c.anchor
    | _ => adjPastoralAnchor_1012
  pa1014 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: _ :: _ :: d :: _ => d.anchor
    | _ => adjPastoralAnchor_1014
  lpa1007 :=
    match B.dyingInChrist.pastoralAnchors with
    | a :: _ => a.liturgicalPrayer
    | [] => adjLiturgicalAnchor_1007
  lpa1011 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: b :: _ => b.liturgicalPrayer
    | _ => adjLiturgicalAnchor_1011
  lpa1012 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: _ :: c :: _ => c.liturgicalPrayer
    | _ => adjLiturgicalAnchor_1012
  lpa1014 :=
    match B.dyingInChrist.pastoralAnchors with
    | _ :: _ :: _ :: d :: _ => d.liturgicalPrayer
    | _ => adjLiturgicalAnchor_1014
  stageAttested := B.creedalRev.stageAttested
  stageWitness := fun
    | .creatorAndCovenantFidelityOT => 0
    | .christLivingGodAndPersonNT => 1
    | .apostolicEyewitnessKerygma => 2
  raisingModeHeld := fun _ => True
  expectancyHeld := B.bodilyRising.expectancyHeld
  accountWitness := fun
    | .catholicOnceForAllBodilyResurrection => 0
    | .disembodiedSpiritualSurvivalOnly => 1
    | .reincarnationCycleAfterDeath => 2
  deathFacetHeld := B.dyingInChrist.deathFacetHeld
  deathFacetWitness := fun
    | .naturalTemporalTerminus => 0
    | .sinEnteredEnemyCurse => 1
    | .christObedientPaschalGain => 2
  creedConfessesTriuneActionAndCulminatesInLastDayResurrectionAndLife :=
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true
  christRisenLivesForever := B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true
  righteousLiveForeverWithRisenChristAfterDeath :=
    B.creedalRev.creedCulminatesInLastDayResurrectionAndLife = true
  indwellingSpiritVivifiesMortalBodiesRom8_11 :=
    B.creedalRev.creedalFaithLife.grace.indwellingTrinity = true
  fleshDenotesWeakMortalHumanNature := B.creedalRev.humanNature.bodyIsGood = true
  apostlesCreedLiteralResurrectionOfFlesh := B.creedalRev.humanNature.bodyReunitedAtResurrection = true
  resurrectionEssentialFromBeginningsTertullian :=
    B.creedalRev.resurrectionOfDeadEssentialToKerygmaFirstfruits = true
  firstCorinthians15KerygmaAndFirstfruits :=
    B.creedalRev.resurrectionOfDeadEssentialToKerygmaFirstfruits = true
  creatorOfWholeManSoulAndBody := B.creedalRev.creatorOfWholeManAndCovenantFidelityHope = true
  covenantFidelityToAbrahamAndMaccabeanMartyrs :=
    B.creedalRev.maccabeanMartyrsConfessCreatorRaising = true
  jesusRefutesSadduceesAsGodOfLiving := B.creedalRev.jesusRefutesSadduceesAsGodOfLiving = true
  jesusIsResurrectionAndLifeJn11_25 := B.creedalRev.eucharistPledgeCfg.isValid = true
  believersWhoEatFleshAndDrinkBloodRaisedOnLastDay := B.creedalRev.eucharistPledgeCfg.isFruitful = true
  preEasterDeadRestorationsArePledgeOfDifferentOrder :=
    BodyRaisingMode.temporalReturnToMortalLife ≠ .glorifiedImperishableSpiritualBody
  foretellsOwnThirdDaySignOfJonahAndTemple := B.creedalRev.foretellsOwnThirdDaySignOfJonah = true
  apostolicWitnessMealsGroundRisingLikeAndThroughChrist :=
    B.creedalRev.apostolicMealsWithRisenLordGroundHope = true
  spiritualSurvivalAcceptedWhileBodilyResurrectionOpposed :=
    ¬ B.bodilyRising.expectancyHeld .disembodiedSpiritualSurvivalOnly
  soulSeparatedFromBodyAtDeath := B.bodilyRising.eschatology.soulReunitedWithOwnBody = true
  bodyDecaysWhileSoulMeetsGodAwaitingReunion := B.bodilyRising.humanNature.soulIsFormOfBody = true
  almightyGrantsIncorruptibleLifeViaJesusResurrectionPower :=
    B.bodilyRising.humanNature.bodyReunitedAtResurrection = true
  allDeadRiseToLifeOrJudgmentJn5_29 := B.bodilyRising.eschatology.bodilyResurrectionAllDead = true
  christRaisedWithOwnBodyLk24_39NotMortalReturn :=
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true
  ownBorneBodyChangedIntoSpiritualBody :=
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true
  lateranIVDS801And1Cor15SeedImperishableAnalogy :=
    B.bodilyRising.sameBorneBodyChangedIntoImperishableSpiritualBody = true
  modeExceedsImaginationAccessibleOnlyToFaith := B.bodilyRising.eucharistCfg.isValid = true
  irenaeusEucharistForetasteTwoRealitiesEarthlyHeavenly := B.bodilyRising.eucharistCfg.isFruitful = true
  associatedWithParousia1Thes4_16LastDay :=
    B.bodilyRising.eschatology.generalTiming = .generalFinalAtParousia
  baptismalCoRisingInSpiritThroughFaithCol2_12 := B.bodilyRising.baptismCfg.isValid = true
  heavenlyLifeHiddenInChristCol3_3 := B.bodilyRising.heavenlyLifeHiddenInChristNourishedByEucharist = true
  nourishedByEucharistBelongingToBodyOfChrist :=
    B.bodilyRising.heavenlyLifeHiddenInChristNourishedByEucharist = true
  bodyAndSoulParticipateInChristDignity1Cor6 := B.bodilyRising.believerFreedom.isAuthenticExercise = true
  respectOwnAndSufferingNeighborBody := B.bodilyRising.respectHumanBodyAct.evaluateObjective = .morallyGood
  dyingWithChristAwayFromBodyAtHomeWithLord2Cor5_8 :=
    B.dyingInChrist.originalSin.humanNature.soulIsImmortal = true
  deathNaturalYetWagesOfSinAndPaschalShareInGrace := B.dyingInChrist.graceLife.isActive = true
  temporalMortalityUrgencyRememberCreatorEccl12 :=
    B.dyingInChrist.temporalMortalityLendsUrgencyToFulfillment = true
  godDestinedManImmunityPriorToSin := B.dyingInChrist.godDestinedManImmunityPriorToSin = true
  deathEnteredContraryToPlanAsLastEnemy := B.dyingInChrist.deathRemainsLastEnemyToBeConquered = true
  christFreeObedientSubmissionTurnsCurseToBlessing :=
    B.dyingInChrist.christObedientFreedom.isAuthenticExercise = true
  toDieIsGainPhil1_21AndBaptismCompletedInGrace := B.dyingInChrist.baptismCfg.isFruitful = true
  physicalDeathCompletesIncorporationIntoRedeemingAct := B.dyingInChrist.baptismCfg.isValid = true
  godCallsBelieverToLovingObedienceAndSeeGod := B.dyingInChrist.godCallsBelieverToLovingObedienceInDeath = true
  liturgyPrefaceLifeChangedNotEnded := B.dyingInChrist.liturgyProclaimsLifeChangedNotEnded = true
  singleEarthlyCourseOnceToDieNoReincarnation := B.dyingInChrist.noReturnToRepeatedEarthlyLives = true
  litanyHailMaryJosephAndQuietConscienceAgainstSecondDeath :=
    B.dyingInChrist.vigilantConscienceAct.evaluateObjective = .morallyGood
  wordMadeFleshToRedeemFlesh := B.tertullianHingeAndWordMadeFleshRedemption
  tertullianCaroSalutisCardoFulfillment := B.tertullianHingeAndWordMadeFleshRedemption
  lyonsIIDS854ThisFleshAndTombCorruptible := B.lyonsIIDS854NumericalFleshAndTombCorruptibility
  bodilyDeathAttributedToOriginalSin := B.adamicOriginalSinAttributionToBodilyDeath
  deathConqueredAndSalvationOpenedForAll := B.paschalDeathConquersDeathAndOpensSalvationToAll

/--
@provenance ccc_id=1007 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1011 span=0..494 register=R4_PASTORAL
@provenance ccc_id=1012 span=0..250 register=R4_PASTORAL
@provenance ccc_id=1014 span=0..921 register=R4_PASTORAL
Every `BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionBodyDoctrine` whose `4`
`pastoralAnchors` satisfy open-reception and secondary-register checks lifts cleanly
into `CanonicalResurrectionOfTheDeadBody`.
-/
theorem blindA_withAuditCoherence_implies_canonicalBody
    (B : ResurrectionBodyDoctrine)
    (hPastAudit : ∀ a ∈ B.dyingInChrist.pastoralAnchors,
      a.liturgicalPrayer.disposesToOpenReception = true ∧
      ((a.anchor.node.cccId = 1007 → a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY]) ∧
       (a.anchor.node.cccId = 1011 → a.anchor.node.secondaryRegisters = [.R1_ONTOLOGY]) ∧
       (a.anchor.node.cccId = 1012 → a.anchor.node.secondaryRegisters = [.R2_SACRAMENTAL]) ∧
       (a.anchor.node.cccId = 1014 → a.anchor.node.secondaryRegisters = [.R3_DEONTIC]))) :
    CanonicalResurrectionOfTheDeadBody (blindAToCanonical B) := by
  have hf := B.bodyFlagsHold
  have htri := B.creedalRev.triuneResurrectionAgencyWithIndwellingSpirit
  have hfl := B.creedalRev.fleshDenotesWeakMortalHumanReanimated
  have hpl := B.creedalRev.christPersonResurrectionAndEucharisticPledge
  have hacc := B.bodilyRising.orthodoxAccountRejectsDisembodiedOrCyclicalRivals
  have hsoul := B.bodilyRising.soulSeparationAwaitsAlmightyIncorruptibleReunion
  have huniv := B.bodilyRising.universalRaisingForLifeOrJudgment
  have heu := B.bodilyRising.modeAccessibleOnlyByFaithYetForetastedInEucharist
  have hpar := B.bodilyRising.definitiveRaisingAssociatedWithParousiaLastDay
  have hbap := B.bodilyRising.baptismalCoRisingAlreadyActiveInSpirit
  have hbod := B.bodilyRising.bodyDignityRequiresRespectForSelfAndSufferingNeighbor
  have hdep := B.dyingInChrist.departureSeparatesSoulUntilResurrectionReunion
  have hdyg := B.dyingInChrist.dyingInGraceSharesLordDeathAndResurrection
  have hsin := B.dyingInChrist.deathEnteredContraryToPlanAsSinConsequence
  have hob := B.dyingInChrist.christFreeObedientSubmissionTurnsCurseToBlessing
  have hbd := B.dyingInChrist.baptismalDyingWithChristCompletedInGrace
  have hpil := B.dyingInChrist.pilgrimageEndsOnceForAllWithoutReincarnation
  have hvig := B.dyingInChrist.pastoralVigilanceClearsConscienceAndGuardsAgainstSecondDeath
  have hpids := B.dyingInChrist.pastoralIdsExact
  have hshE := B.sharedEschatologyAligned
  have hshH := B.sharedHumanNatureAligned
  have hUnionCan : (adjResUnion B).isCanonical = true := by
    simp only [HypostaticUnion.isCanonical, DivineNature.isCanonical, HumanNature.isCanonical,
      adjResUnion, hfl.1, Bool.and_self]
  have hEcclCan : adjResEcclesial.isCanonical = true := by decide
  have hstageInj : ∀ s1 s2 : ResurrectionRevelationStage, s1 ≠ s2 →
      (blindAToCanonical B).stageWitness s1 ≠ (blindAToCanonical B).stageWitness s2 := by
    intro s1 s2 hne
    cases s1 <;> cases s2 <;> simp [blindAToCanonical] at hne ⊢
  have haccInj : ∀ a1 a2 : PostMortemExpectancyAccount, a1 ≠ a2 →
      (blindAToCanonical B).accountWitness a1 ≠ (blindAToCanonical B).accountWitness a2 := by
    intro a1 a2 hne
    cases a1 <;> cases a2 <;> simp [blindAToCanonical] at hne ⊢
  have hfacInj : ∀ f1 f2 : DeathSignificanceFacet, f1 ≠ f2 →
      (blindAToCanonical B).deathFacetWitness f1 ≠ (blindAToCanonical B).deathFacetWitness f2 := by
    intro f1 f2 hne
    cases f1 <;> cases f2 <;> simp [blindAToCanonical] at hne ⊢
  rcases hlist : B.dyingInChrist.pastoralAnchors with _ | ⟨a0, t1⟩
  · rw [hlist] at hpids; cases hpids
  rcases t1 with _ | ⟨a1, t2⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2
  rcases t2 with _ | ⟨a2, t3⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2
  rcases t3 with _ | ⟨a3, t4⟩
  · rw [hlist] at hpids; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpids; cases hpids.2.2.2
  rw [hlist] at hpids
  simp only [List.map_cons, List.cons.injEq] at hpids
  rcases hpids with ⟨hid0, hid1, hid2, hid3, _⟩
  have ha0 := hPastAudit a0 (by rw [hlist]; simp)
  have ha1 := hPastAudit a1 (by rw [hlist]; simp)
  have ha2 := hPastAudit a2 (by rw [hlist]; simp)
  have ha3 := hPastAudit a3 (by rw [hlist]; simp)
  refine
    { carrierCoherence :=
        ⟨(hshH.1.trans hshH.2).symm, hfl.1, hsin.1, htri.2.2.2.2.2.2, hUnionCan, hEcclCan,
         rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩
      creedalAndProgressiveRevelation :=
        ⟨hf.1, hf.1, hf.1, htri.2.2.2.2.2.1, htri.1, htri.2.1, htri.2.2.1,
         htri.2.2.2.1, htri.2.2.2.2.1, htri.2.2.2.2.2.1,
         hfl.2.2.2, hfl.2.2.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2,
         hf.2.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
         hpl.2.1, hpl.2.2.2.1, hpl.2.2.2.2, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
         B.creedalRev.allThreeRevelationStagesAttested, hstageInj, fun _ => trivial, hpl.2.2.2.2⟩
      bodilyRisingSacramentsAndDeontic :=
        ⟨hacc.2 .disembodiedSpiritualSurvivalOnly rfl, hacc.1, hacc.2, haccInj,
         hsoul.2.2.2,
         hsoul.2.1,
         hsoul.2.2.1,
         by dsimp only [blindAToCanonical]; rw [hshH.1]; exact hsoul.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hsoul.2.2.2,
         huniv.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact huniv.2.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact huniv.2.2,
         rfl, rfl, rfl, rfl, rfl,
         hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         heu.2.1, heu.2.2.2, heu.1, heu.2.1, heu.2.2.1, heu.2.2.2,
         hpar.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hpar.1,
         by dsimp only [blindAToCanonical]; rw [hshE.1]; exact hpar.2,
         hbap.2.1, hbap.1, hbap.2.1, hbap.2.2.1, hbap.2.2.2,
         hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
         hbod.1, hbod.2.2.2.1, hbod.1,
         hbod.2.1, hbod.2.2.1, hbod.2.2.2.1,
         hbod.2.1, hbod.2.2.1, hbod.2.2.2.1,
         hbod.2.2.2.2.1, hbod.2.2.2.2.2⟩
      dyingInChristDoctrine :=
        ⟨hdep.1, hdyg.1, hdyg.1, hdyg.2,
         hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hsin.2,
         hob.1, hob.1, hob.2, rfl, rfl, rfl,
         hbd.2.2, hbd.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         by dsimp only [blindAToCanonical]; rw [hshE.1, hshE.2]; exact hpil.2,
         B.dyingInChrist.allThreeDeathFacetsHeld, hfacInj⟩
      pastoralAnchorsIntact := ?_ }
  dsimp [blindAToCanonical]
  rw [hlist]
  dsimp only
  exact ⟨hid0, a0.anchor.isPastoral, ha0.2.1 hid0, a0.sameAnchor, ha0.1,
    hf.2.2.2.2.2.2.2.2.2.1,
    hid1, a1.anchor.isPastoral, ha1.2.2.1 hid1, a1.sameAnchor, ha1.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid2, a2.anchor.isPastoral, ha2.2.2.2.1 hid2, a2.sameAnchor, ha2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hid3, a3.anchor.isPastoral, ha3.2.2.2.2 hid3, a3.sameAnchor, ha3.1,
    hvig.2.2.1, hvig.1, hvig.2.1, hvig.2.2.1, hvig.2.2.2.1, hvig.2.2.2.2⟩

/--
@provenance ccc_id=1015 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=1016 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=1017 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=1018 span=0..132 register=R1_ONTOLOGY
@provenance ccc_id=1019 span=0..207 register=R1_ONTOLOGY
Unconditional pairwise `↔` equivalence across all `5` *In Brief* propositions
(`B32: CCC 1015..1019`) between `CanonicalResurrectionOfTheDeadModel` and `BlindA`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalResurrectionOfTheDeadModel)
    (hBody : CanonicalResurrectionOfTheDeadBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief1015 M ↔ FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1015 A) ∧
    (InBrief1016 M ↔ FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1016 A) ∧
    (InBrief1017 M ↔ FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1017 A) ∧
    (InBrief1018 M ↔ FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1018 A) ∧
    (InBrief1019 M ↔ FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.InBrief1019 A) := by
  intro A
  have hc15 := body_directly_entails_inBrief1015_core M hBody
  have h16 := body_directly_entails_inBrief1016 M hBody
  have hc17 := body_directly_entails_inBrief1017_core M hBody
  have hc18 := body_directly_entails_inBrief1018_core M hBody
  have hc19 := body_directly_entails_inBrief1019_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, rfl, hc15.2.1, hc15.2.2, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩⟩
    · intro h
      exact ⟨hc15.1, hc15.2.1, hc15.2.2,
        h.fleshCreationRedemptionAndResurrectionFulfillment.2.2.2.2.1,
        h.fleshCreationRedemptionAndResurrectionFulfillment.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.body_directly_entails_inBrief1016 A
    · intro _; exact h16
  · constructor
    · intro h
      exact ⟨⟨hc17.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨hc17.1, hc17.2, h.numericalFleshIdentityAndSpiritualTransformation.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc18.1, rfl, h.2.2⟩⟩
    · intro h
      exact ⟨hc18.1, hc18.2, h.bodilyDeathPenaltyOfOriginalSin.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨hc19.1, hc19.2.1, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc19.1, hc19.2.1, hc19.2.2, h.sonFreeObedientDeathConqueredDeathForAll.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead
