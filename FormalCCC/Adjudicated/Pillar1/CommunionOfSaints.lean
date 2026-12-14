import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.CommunionOfSaints
import FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints

/-!
Adjudicated canonical formalization of Cluster `P1_28_CommunionOfSaints`
(`CCC 946..962`, Tier 2, `inBriefBlock_29` / `B29`):
- Independently audits `BlindA.Pillar1.CommunionOfSaints` against `paragraphs.jsonl`
  and `structural_index.json`, locking `CanonicalCommunionOfSaintsModel`,
  `CanonicalCommunionOfSaintsBody` (`CCC 946..959`), and
  `CommunionOfSaintsInBriefPredicates` (`CCC 960..962`).
- Strengthens Track A by:
  1. Verifying all `17` structural nodes (`946..962`), primary counts (`11 R1_ONTOLOGY`,
     `2 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `3 R4_PASTORAL`), and all `11` secondary
     register annotations (`5 R1_ONTOLOGY`, `3 R2_SACRAMENTAL`, `1 R3_DEONTIC`,
     `2 R4_PASTORAL`) in `adjudicated_inBriefBlock_B29_aligned`;
  2. Anchoring all `3` primary `R4_PASTORAL` nodes (`956, 957, 959`) with secondary
     `R1_ONTOLOGY` checks, genre separation, exhaustion proof, and literal clauses
     (Earth-acquired merits via Christ, non-exemplarist devotional purpose, filial praise);
  3. Constraining `trinity` (`947, 948, 951, 959`), `suffrageEucharistCfg` (`R2_SACRAMENTAL`
     on `958`), `SacramentKind` character contrast (`baptism ≠ eucharist`), full 5-domain
     and 3-state injectivity, `good_end_and_consequences_cannot_redeem_intrinsic_evil`
     on `952..953`, and `Hope` + `Charity` + `Freedom` invariants across `949, 952, 953`;
  4. Splitting `BlindA`'s coarse `Bridge961` into atomic `IP-1561` (`2 Cor 5:15` universal
     atonement) and `IP-1562` (`Col 1:24` redemptive suffering fruitfulness) alongside
     `IP-1560` (`LG 3`) and `IP-1563` (`CPG § 30`).
- Proves bidirectional correspondence (`BlindA ↔ CanonicalCommunionOfSaintsModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.CommunionOfSaints

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints
open FormalCCC.BlindA.Pillar1.CommunionOfSaints
  (SaintsCommunionPastoralGenre SaintsPastoralAnchor SpiritualGoodsSharingDomain
   ChurchEschatologicalState SaintsHonorMode CommunionOfSaintsBodyDoctrine)

/-! ## Section 1: Block `B29` Alignment, Secondary Registers, & `3` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_28_CommunionOfSaints` (`CCC 946..962`).
-/
def adjClusterRef_P1_28 : ClusterRef :=
  { clusterId := "P1_28_CommunionOfSaints"
    pillar := 1
    startId := 946
    endId := 962
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Ordered slice of all `17` structural nodes (`CCC 946..962`) across `p1Chunk18[45..49]`
and `p1Chunk19[0..11]`.
-/
def adjCommunionNodes : List ParagraphNode :=
  p1Chunk18.drop 45 ++ p1Chunk19.take 12

private def mkAdjP1Chunk19Pastoral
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

/-- @provenance ccc_id=956 span=0..561 register=R4_PASTORAL -/
def adjPastoralAnchor_956 : PastoralAnchor :=
  mkAdjP1Chunk19Pastoral 5 (by decide) 956 561 rfl rfl rfl

/-- @provenance ccc_id=957 span=0..722 register=R4_PASTORAL -/
def adjPastoralAnchor_957 : PastoralAnchor :=
  mkAdjP1Chunk19Pastoral 6 (by decide) 957 722 rfl rfl rfl

/-- @provenance ccc_id=959 span=0..235 register=R4_PASTORAL -/
def adjPastoralAnchor_959 : PastoralAnchor :=
  mkAdjP1Chunk19Pastoral 8 (by decide) 959 235 rfl rfl rfl

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Ordered registry of all `3` primary `R4_PASTORAL` structural anchors (`956, 957, 959`).
-/
def adjCommunionPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_956, adjPastoralAnchor_957, adjPastoralAnchor_959]

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Structural alignment theorem verifying `inBriefBlock_29` (`B29`), exact `17`-node sequence
(`946..962`), exact primary register counts (`11 R1_ONTOLOGY`, `2 R2_SACRAMENTAL`,
`1 R3_DEONTIC`, `3 R4_PASTORAL`), all `11` secondary register annotations, and
universal node validity.
-/
theorem adjudicated_inBriefBlock_B29_aligned :
    adjClusterRef_P1_28.isValid = true ∧
    inBriefBlock_29.blockId = "B29" ∧
    inBriefBlock_29.pillar = 1 ∧
    blockValid inBriefBlock_29 = true ∧
    inBriefBlock_29.isCrossArticle = false ∧
    inBriefBlock_29.bodyIds = List.range' 946 14 ∧
    inBriefBlock_29.inBriefIds = [960, 961, 962] ∧
    adjCommunionNodes.length = 17 ∧
    adjCommunionNodes.map (·.cccId) = List.range' 946 17 ∧
    adjCommunionNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 11 ∧
    adjCommunionNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 2 ∧
    adjCommunionNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    adjCommunionNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjCommunionNodes.all nodeValid = true ∧
    (p1Chunk18[46]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk18[47]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk18[49]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[1]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[2]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk19[5]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[6]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[7]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk19[8]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[9]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk19[11]'(by decide)).secondaryRegisters = [.R4_PASTORAL] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Non-vacuous verification of all `3` primary `R4_PASTORAL` anchors (`956, 957, 959`):
exact IDs, bounded spans, secondary `R1_ONTOLOGY` tags, exhaustion over
`adjCommunionNodes`, and distinctness of pastoral genres.
-/
theorem adjudicated_communion_pastoral_anchors_verified :
    adjCommunionPastoralAnchors.length = 3 ∧
    adjCommunionPastoralAnchors.map (fun pa => pa.node.cccId) = [956, 957, 959] ∧
    (adjCommunionPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjCommunionPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      pa.node.secondaryRegisters = [.R1_ONTOLOGY]) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjCommunionNodes →
      pa.node.cccId ∈ [956, 957, 959]) ∧
    SaintsCommunionPastoralGenre.heavenlyIntercessionWitness ≠
      .martyrCompanionshipAndWorshipDistinction ∧
    SaintsCommunionPastoralGenre.martyrCompanionshipAndWorshipDistinction ≠
      .trinitarianFamilyDoxologyExhortation := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, (by intro h; cases h), (by intro h; cases h)⟩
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
        · contradiction
  · intro pa hmem
    have hchk :
        adjCommunionNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [956, 957, 959])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Frozen Canonical Structures (`CanonicalCommunionOfSaintsModel`, `CanonicalCommunionOfSaintsBody`, `CommunionOfSaintsInBriefPredicates`) -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Canonical adjudicated semantic model for `P1_28_CommunionOfSaints` (`CCC 946..962`),
integrating `EcclesialCommunion`, `TrinitarianOntology`, `EschatologicalJudgment`,
`AnalogicalPredicationSystem`, `SacramentalConfig` (Baptism, Eucharist, all seven
sacramental bonds, and `958` Eucharistic suffrages), `SupernaturalLife`, `HumanFreedom`,
`MoralAct`, and all `3` `R4_PASTORAL` anchors (`956, 957, 959`), while isolating
*In Brief* bridge targets (`IP-1560 .. IP-1563`) outside `CanonicalCommunionOfSaintsBody`.
-/
structure CanonicalCommunionOfSaintsModel where
  -- Kernel structures & entity/sacramental carriers
  ecclesial : EcclesialCommunion
  trinity : TrinitarianOntology
  eschatology : EschatologicalJudgment
  analogical : AnalogicalPredicationSystem
  christCreatorEntity : analogical.Entity
  martyrCreatureEntity : analogical.Entity
  pilgrimCreatureEntity : analogical.Entity
  baptismCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  suffrageEucharistCfg : SacramentalConfig
  sacramentalLinkCfg : SacramentKind → SacramentalConfig
  apostolicLife : SupernaturalLife
  charityLife : SupernaturalLife
  stewardFreedom : HumanFreedom
  stewardshipHelpAct : MoralAct
  selfishHoardingAct : MoralAct
  charitableSolidarityAct : MoralAct
  committingSinAct : MoralAct
  -- Taxonomic predicates & witnesses
  goodsDomainHeld : SpiritualGoodsSharingDomain → Prop
  goodsDomainWitness : SpiritualGoodsSharingDomain → Nat
  churchStateActive : ChurchEschatologicalState → Prop
  churchStateWitness : ChurchEschatologicalState → Nat
  honorModeDistinguished : SaintsHonorMode → analogical.Entity → Prop
  -- Pastoral anchors (`956, 957, 959`)
  pa956 : PastoralAnchor
  pa957 : PastoralAnchor
  pa959 : PastoralAnchor
  /-- @provenance ccc_id=956 span=0..561 register=R4_PASTORAL -/
  heavenlySaintsCloselyUnitedToChristFixChurchHoliness : Prop
  heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator : Prop
  heavenlyFraternalConcernHelpsEarthlyWeakness : Prop
  /-- @provenance ccc_id=957 span=0..722 register=R4_PASTORAL -/
  memoryCherishedBeyondExampleToStrengthenSpiritUnion : Prop
  devotionJoinsFaithfulToFountainChrist : Prop
  adorationOfGodSonSeparatedFromFraternalImitationOfMartyrs : Prop
  /-- @provenance ccc_id=959 span=0..235 register=R4_PASTORAL -/
  filialLoveAndTrinitarianPraiseFulfillDeepestVocation : Prop
  -- Spiritual goods, faith, sacraments, charisms (`946..951`)
  /-- @provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY -/
  creedalExplanationOfHolyCatholicChurchAsAssemblyOfSaints : Prop
  /-- @provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY -/
  faithfulFormOneBodyUnderChristHead : Prop
  christRichesCommunicatedViaSacraments : Prop
  oneSpiritGovernsCommonTreasury : Prop
  /-- @provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY -/
  easternSanctaSanctisProclaimedBeforeCommunion : Prop
  sanctiFedByEucharistGrowAndShareKoinoniaInWorld : Prop
  /-- @provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY -/
  jerusalemApostolicTeachingFellowshipBreadPrayers : Prop
  faithTreasureEnrichedBySharing : Prop
  /-- @provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL -/
  fruitOfAllSacramentsBelongsToAllFaithful : Prop
  /-- @provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY -/
  spiritDistributesCharismsForCommonGood : Prop
  -- Stewardship & moral solidarity (`952..953`)
  /-- @provenance ccc_id=952 span=0..292 register=R3_DEONTIC -/
  temporalGoodsHeldInCommonAsLordsSteward : Prop
  readyToAidNeedyAndNeighbors : Prop
  /-- @provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY -/
  solidarityAcrossLivingAndDead : Prop
  leastCharitableActProfitsAllLivingAndDead : Prop
  everySinHarmsCommunion : Prop
  -- Three states, uninterrupted exchange, & suffrages (`954..955, 958`)
  /-- @provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY -/
  varyingDegreesShareSameCharityAndPraise : Prop
  allInChristFormOneChurch : Prop
  /-- @provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY -/
  unbrokenUnionReinforcedByGoodsExchange : Prop
  /-- @provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL -/
  ecclesialSuffragesForDeceasedFromEarliestDays : Prop
  suffragesHelpDeadAndMakeTheirIntercessionEffective : Prop
  -- Unassumed *In Brief* bridge targets (`960..962`)
  /-- @provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY -/
  eucharistRepresentsAndEffectsUnityLG3 : Prop
  /-- @provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY -/
  christDiedForAll2Cor5_15 : Prop
  /-- @provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY -/
  doingAndSufferingInChristBearsFruitForAll : Prop
  /-- @provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY -/
  mercifulLoveAndSaintsAttentiveCPG30 : Prop

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 946..959` (`inBriefBlock_29.bodyIds`),
leaving uncovered *In Brief* bridges (`IP-1560 .. IP-1563`) strictly external.
-/
structure CanonicalCommunionOfSaintsBody (M : CanonicalCommunionOfSaintsModel) : Prop where
  /--
  @provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
  @provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
  @provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
  @provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY
  @provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY
  -/
  spiritualGoodsCommunion :
    M.ecclesial.isCanonical = true ∧
    M.ecclesial.marks.isHoly = true ∧
    M.ecclesial.marks.isCatholic = true ∧
    M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia ∧
    M.creedalExplanationOfHolyCatholicChurchAsAssemblyOfSaints ∧
    M.faithfulFormOneBodyUnderChristHead ∧
    M.christRichesCommunicatedViaSacraments ∧
    M.oneSpiritGovernsCommonTreasury ∧
    M.easternSanctaSanctisProclaimedBeforeCommunion ∧
    M.sanctiFedByEucharistGrowAndShareKoinoniaInWorld ∧
    M.apostolicLife.isActive = true ∧
    M.apostolicLife.faith = true ∧
    M.apostolicLife.hope = true ∧
    M.apostolicLife.charity = true ∧
    M.jerusalemApostolicTeachingFellowshipBreadPrayers ∧
    M.faithTreasureEnrichedBySharing ∧
    M.spiritDistributesCharismsForCommonGood ∧
    (∀ d : SpiritualGoodsSharingDomain, M.goodsDomainHeld d) ∧
    (∀ d1 d2 : SpiritualGoodsSharingDomain, d1 ≠ d2 →
      M.goodsDomainWitness d1 ≠ M.goodsDomainWitness d2)
  /--
  @provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
  @provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
  -/
  sacramentalCommunionAndSuffrages :
    M.fruitOfAllSacramentsBelongsToAllFaithful ∧
    (∀ k : SacramentKind,
      (M.sacramentalLinkCfg k).sacrament = k ∧
      (M.sacramentalLinkCfg k).isValid = true ∧
      (M.sacramentalLinkCfg k).isLicit = true ∧
      (M.sacramentalLinkCfg k).isFruitful = true) ∧
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.baptismCfg.isLicit = true ∧
    M.baptismCfg.isFruitful = true ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true ∧
    M.eucharistCfg.isLicit = true ∧
    M.eucharistCfg.isFruitful = true ∧
    M.suffrageEucharistCfg.sacrament = .eucharist ∧
    M.suffrageEucharistCfg.isValid = true ∧
    M.suffrageEucharistCfg.isLicit = true ∧
    M.ecclesialSuffragesForDeceasedFromEarliestDays ∧
    M.suffragesHelpDeadAndMakeTheirIntercessionEffective
  /--
  @provenance ccc_id=952 span=0..292 register=R3_DEONTIC
  @provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
  -/
  deonticStewardshipAndSolidarity :
    M.stewardFreedom.isAuthenticExercise = true ∧
    M.stewardFreedom.cooperatingWithGrace = true ∧
    M.charityLife.isActive = true ∧
    M.charityLife.charity = true ∧
    M.stewardshipHelpAct.isDeliberate = true ∧
    M.stewardshipHelpAct.isIntegralGood = true ∧
    M.stewardshipHelpAct.evaluateObjective = .morallyGood ∧
    M.stewardshipHelpAct.conscience.attunedToObjectiveOrder = true ∧
    M.selfishHoardingAct.isDeliberate = true ∧
    M.selfishHoardingAct.object.isIntrinsicallyDisordered = true ∧
    M.charitableSolidarityAct.isDeliberate = true ∧
    M.charitableSolidarityAct.isIntegralGood = true ∧
    M.charitableSolidarityAct.evaluateObjective = .morallyGood ∧
    M.charitableSolidarityAct.conscience.attunedToObjectiveOrder = true ∧
    M.committingSinAct.isDeliberate = true ∧
    M.committingSinAct.object.isIntrinsicallyDisordered = true ∧
    M.temporalGoodsHeldInCommonAsLordsSteward ∧
    M.readyToAidNeedyAndNeighbors ∧
    M.solidarityAcrossLivingAndDead ∧
    M.leastCharitableActProfitsAllLivingAndDead ∧
    M.everySinHarmsCommunion
  /--
  @provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
  @provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY
  @provenance ccc_id=957 span=0..722 register=R4_PASTORAL
  -/
  threeStatesAndWorshipBoundary :
    (∀ s : ChurchEschatologicalState, M.churchStateActive s) ∧
    (∀ s1 s2 : ChurchEschatologicalState, s1 ≠ s2 →
      M.churchStateWitness s1 ≠ M.churchStateWitness s2) ∧
    M.varyingDegreesShareSameCharityAndPraise ∧
    M.allInChristFormOneChurch ∧
    M.eschatology.isCanonical = true ∧
    M.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
    M.eschatology.generalRevealsCosmicMeaning = true ∧
    M.eschatology.purgatoryAssuredOfSalvation = true ∧
    M.eschatology.purgatoryDistinctFromHell = true ∧
    M.unbrokenUnionReinforcedByGoodsExchange ∧
    M.analogical.isCreator M.christCreatorEntity ∧
    M.analogical.isCreature M.martyrCreatureEntity ∧
    M.analogical.isCreature M.pilgrimCreatureEntity ∧
    M.martyrCreatureEntity ≠ M.pilgrimCreatureEntity ∧
    M.honorModeDistinguished .divineWorshipOfChristSon M.christCreatorEntity ∧
    (∀ e : M.analogical.Entity,
      M.analogical.isCreature e → ¬ M.honorModeDistinguished .divineWorshipOfChristSon e) ∧
    M.honorModeDistinguished .fraternalDevotionToMartyrs M.martyrCreatureEntity
  /--
  @provenance ccc_id=956 span=0..561 register=R4_PASTORAL
  @provenance ccc_id=957 span=0..722 register=R4_PASTORAL
  @provenance ccc_id=959 span=0..235 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.pa956.node.cccId = 956 ∧
    M.pa956.node.primaryRegister = .R4_PASTORAL ∧
    M.pa956.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa957.node.cccId = 957 ∧
    M.pa957.node.primaryRegister = .R4_PASTORAL ∧
    M.pa957.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.pa959.node.cccId = 959 ∧
    M.pa959.node.primaryRegister = .R4_PASTORAL ∧
    M.pa959.node.secondaryRegisters.contains .R1_ONTOLOGY = true ∧
    M.heavenlySaintsCloselyUnitedToChristFixChurchHoliness ∧
    M.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator ∧
    M.heavenlyFraternalConcernHelpsEarthlyWeakness ∧
    M.memoryCherishedBeyondExampleToStrengthenSpiritUnion ∧
    M.devotionJoinsFaithfulToFountainChrist ∧
    M.adorationOfGodSonSeparatedFromFraternalImitationOfMartyrs ∧
    M.filialLoveAndTrinitarianPraiseFulfillDeepestVocation

/-! ### Locked *In Brief* Target Predicates (`B29: CCC 960..962`) -/

/-- @provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY -/
def InBrief960 (M : CanonicalCommunionOfSaintsModel) : Prop :=
  M.ecclesial.isCanonical = true ∧
  M.faithfulFormOneBodyUnderChristHead ∧
  M.eucharistCfg.sacrament = .eucharist ∧
  M.eucharistCfg.isValid = true ∧
  M.eucharistRepresentsAndEffectsUnityLG3

/-- @provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY -/
def InBrief961 (M : CanonicalCommunionOfSaintsModel) : Prop :=
  M.sanctiFedByEucharistGrowAndShareKoinoniaInWorld ∧
  M.leastCharitableActProfitsAllLivingAndDead ∧
  M.christDiedForAll2Cor5_15 ∧
  M.doingAndSufferingInChristBearsFruitForAll

/-- @provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY -/
def InBrief962 (M : CanonicalCommunionOfSaintsModel) : Prop :=
  M.churchStateActive .earthlyPilgrims ∧
  M.churchStateActive .deceasedBeingPurified ∧
  M.churchStateActive .blessedInHeavenlyGlory ∧
  M.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator ∧
  M.mercifulLoveAndSaintsAttentiveCPG30

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_29` / `B29`: `CCC 960..962`).
-/
structure CommunionOfSaintsInBriefPredicates (M : CanonicalCommunionOfSaintsModel) : Prop where
  ib960 : InBrief960 M
  ib961 : InBrief961 M
  ib962 : InBrief962 M

/-! ## Section 3: Sacramental, Eschatological, Analogical, & Deontic Coherence Theorems -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Master ecclesial, Trinitarian, and *ex opere operato* sacramental coherence theorem:
1. Preserves Catholic *subsistit in* fullness over separated communities while
   blocking relativism and keeping Father/Son/Spirit non-collapsed (`946..948, 959`);
2. Proves *ex opere operato* minister-holiness invariance across Baptism, Eucharist,
   and `958` Eucharistic suffrages for the purifying dead;
3. Contrasts Baptism's indelible non-repeatable character against Eucharist (`950`);
4. Establishes full pairwise injectivity across all `5` `SpiritualGoodsSharingDomain`s.
-/
theorem adjudicated_communion_sacramental_and_ecclesial_coherence
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) (g : Bool) :
    (M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     M.ecclesial.marks.allFourHold = true ∧
     ¬ (∀ c : M.ecclesial.Community,
        M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c) ∧
     M.trinity.father ≠ M.trinity.son ∧
     M.trinity.son ≠ M.trinity.holySpirit) ∧
    (({ M.baptismCfg with minister := { M.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.eucharistCfg with minister := { M.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.suffrageEucharistCfg with minister := { M.suffrageEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament M.baptismCfg).character.indelible = true ∧
     SacramentKind.baptism.hasCharacter = true ∧
     SacramentKind.eucharist.hasCharacter = false) ∧
    (M.goodsDomainWitness .apostolicFaithDeposit ≠ M.goodsDomainWitness .sacramentalBonds ∧
     M.goodsDomainWitness .sacramentalBonds ≠ M.goodsDomainWitness .spiritualCharisms ∧
     M.goodsDomainWitness .spiritualCharisms ≠ M.goodsDomainWitness .temporalStewardship ∧
     M.goodsDomainWitness .temporalStewardship ≠ M.goodsDomainWitness .charitySolidarity) := by
  rcases hBody.spiritualGoodsCommunion with
    ⟨hec, hholy, hcath, _, _, hfs, hsh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomInj⟩
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism M.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation M.ecclesial hec
  have hmarksAll : M.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  rcases hBody.sacramentalCommunionAndSuffrages with
    ⟨_, _, hbKind, hbVal, _, _, heKind, heVal, _, _, hsKind, hsVal, _⟩
  have hvb := valid_independent_of_minister_holiness M.baptismCfg g
  have hve := valid_independent_of_minister_holiness M.eucharistCfg g
  have hvs := valid_independent_of_minister_holiness M.suffrageEucharistCfg g
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hbKind hbVal
  refine ⟨⟨hsub.2.2.2, hmarksAll, hrel.1, hfs, hsh⟩, ⟨?_, ?_, ?_, hch.2.1, rfl, rfl⟩,
    ⟨hdomInj .apostolicFaithDeposit .sacramentalBonds (by intro h; cases h),
     hdomInj .sacramentalBonds .spiritualCharisms (by intro h; cases h),
     hdomInj .spiritualCharisms .temporalStewardship (by intro h; cases h),
     hdomInj .temporalStewardship .charitySolidarity (by intro h; cases h)⟩⟩
  · rw [hvb, hbVal]
  · rw [hve, heVal]
  · rw [hvs, hsVal]

/--
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
Eschatological three-state coherence, Creator/Creature worship boundary, and
`R3_DEONTIC` stewardship/charity vs. irredeemably evil hoarding/sin (`952..954, 957`):
enforces `good_end_and_consequences_cannot_redeem_intrinsic_evil` on `selfishHoardingAct`
and `committingSinAct`.
-/
theorem adjudicated_communion_states_worship_and_deontic_coherence
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    (M.churchStateWitness .earthlyPilgrims ≠ M.churchStateWitness .deceasedBeingPurified ∧
     M.churchStateWitness .deceasedBeingPurified ≠ M.churchStateWitness .blessedInHeavenlyGlory ∧
     M.churchStateWitness .earthlyPilgrims ≠ M.churchStateWitness .blessedInHeavenlyGlory ∧
     ChurchEschatologicalState.earthlyPilgrims.toPostMortemOutcome = none ∧
     ChurchEschatologicalState.deceasedBeingPurified.toPostMortemOutcome =
       some .postMortemPurification ∧
     ChurchEschatologicalState.blessedInHeavenlyGlory.toPostMortemOutcome =
       some .immediateBeatificVision ∧
     (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
     (particularOutcomeOf true false).eventualFinalState ≠
       (particularOutcomeOf false false).eventualFinalState) ∧
    (M.christCreatorEntity ≠ M.martyrCreatureEntity ∧
     M.martyrCreatureEntity ≠ M.pilgrimCreatureEntity ∧
     SaintsHonorMode.divineWorshipOfChristSon ≠ .fraternalDevotionToMartyrs ∧
     ¬ M.honorModeDistinguished .divineWorshipOfChristSon M.martyrCreatureEntity) ∧
    (M.stewardshipHelpAct.evaluateObjective = .morallyGood ∧
     M.charitableSolidarityAct.evaluateObjective = .morallyGood ∧
     M.selfishHoardingAct.evaluateObjective = .morallyEvil ∧
     M.selfishHoardingAct.isIntegralGood = false ∧
     M.committingSinAct.evaluateObjective = .morallyEvil ∧
     M.committingSinAct.isIntegralGood = false ∧
     M.charitableSolidarityAct ≠ M.committingSinAct) := by
  rcases hBody.threeStatesAndWorshipBoundary with
    ⟨_, hstInj, _, _, _, _, _, _, _, _, hcr, hma, _, hmp, _, hnow, _⟩
  rcases hBody.deonticStewardshipAndSolidarity with
    ⟨_, _, _, _, _, _, hstGood, _, hhoDel, hhoDis, _, _, hchGood, _, hsinDel, hsinDis, _⟩
  have hpur := purgatory_assured_of_salvation_distinct_from_hell
  have hsep := analogical_separates_creator_and_creature M.analogical hcr hma
  have hev1 := intrinsic_evil_object_never_good M.selfishHoardingAct hhoDel hhoDis
  have hred1 := good_end_and_consequences_cannot_redeem_intrinsic_evil M.selfishHoardingAct hhoDis
  have hev2 := intrinsic_evil_object_never_good M.committingSinAct hsinDel hsinDis
  have hred2 := good_end_and_consequences_cannot_redeem_intrinsic_evil M.committingSinAct hsinDis
  refine ⟨⟨hstInj .earthlyPilgrims .deceasedBeingPurified (by intro h; cases h),
           hstInj .deceasedBeingPurified .blessedInHeavenlyGlory (by intro h; cases h),
           hstInj .earthlyPilgrims .blessedInHeavenlyGlory (by intro h; cases h),
           rfl, rfl, rfl, hpur.2.1, hpur.2.2.2⟩,
          ⟨hsep, hmp, (by intro h; cases h), hnow M.martyrCreatureEntity hma⟩,
          ⟨hstGood, hchGood, hev1, hred1.1, hev2, hred2.1, ?_⟩⟩
  intro heq
  rw [heq, hev2] at hchGood
  cases hchGood

/-! ## Section 4: Direct Cores & Audited *In Brief* Entailments (`IP-1560 .. IP-1563`) -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 960`: canonical ecclesial communion, one-body unity
under Christ, and valid Eucharist (`946..948, 950`).
-/
theorem body_directly_entails_inBrief960_core
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    M.ecclesial.isCanonical = true ∧
    M.faithfulFormOneBodyUnderChristHead ∧
    M.eucharistCfg.sacrament = .eucharist ∧
    M.eucharistCfg.isValid = true :=
  ⟨hBody.spiritualGoodsCommunion.1,
   hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.1,
   hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.1,
   hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Entailment of `InBrief960` isolating `IP-1560` (`IP1560_LG3EucharistSignAndEffectBridge`).
-/
theorem body_entails_inBrief960
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M)
    (hip1560 : IP1560_LG3EucharistSignAndEffectBridge
      M.eucharistCfg
      M.faithfulFormOneBodyUnderChristHead
      M.eucharistRepresentsAndEffectsUnityLG3) :
    InBrief960 M := by
  have hc := body_directly_entails_inBrief960_core M hBody
  have heuFruit := hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.2.1
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    hip1560.sacramentalEfficacyToLG3DualFormula hc.2.2.1 hc.2.2.2 heuFruit hc.2.1⟩

/--
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 961`: Eucharistic *sancti* growth in `koinonia` and
universal profitability of charitable acts (`948, 953`).
-/
theorem body_directly_entails_inBrief961_core
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    M.sanctiFedByEucharistGrowAndShareKoinoniaInWorld ∧
    M.leastCharitableActProfitsAllLivingAndDead :=
  ⟨hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
Entailment of `InBrief961` isolating `IP-1561` (`IP1561_ChristDiedForAllAtonementBridge`)
and `IP-1562` (`IP1562_RedemptiveSufferingFruitInChristBridge`).
-/
theorem body_entails_inBrief961
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M)
    (hip1561 : IP1561_ChristDiedForAllAtonementBridge
      M.sanctiFedByEucharistGrowAndShareKoinoniaInWorld
      M.solidarityAcrossLivingAndDead
      M.christDiedForAll2Cor5_15)
    (hip1562 : IP1562_RedemptiveSufferingFruitInChristBridge
      M.leastCharitableActProfitsAllLivingAndDead
      M.christDiedForAll2Cor5_15
      M.doingAndSufferingInChristBearsFruitForAll) :
    InBrief961 M := by
  have hc := body_directly_entails_inBrief961_core M hBody
  have hsol := hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2Cor := hip1561.solidarityToUniversalAtonement hc.1 hsol
  exact ⟨hc.1, hc.2, h2Cor, hip1562.charityAndAtonementToSufferingFruit hc.2 h2Cor⟩

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 962`: all three Church states united plus heavenly
saints' intercession through Christ (`954, 956`).
-/
theorem body_directly_entails_inBrief962_core
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    M.churchStateActive .earthlyPilgrims ∧
    M.churchStateActive .deceasedBeingPurified ∧
    M.churchStateActive .blessedInHeavenlyGlory ∧
    M.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator :=
  ⟨hBody.threeStatesAndWorshipBoundary.1 .earthlyPilgrims,
   hBody.threeStatesAndWorshipBoundary.1 .deceasedBeingPurified,
   hBody.threeStatesAndWorshipBoundary.1 .blessedInHeavenlyGlory,
   hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Entailment of `InBrief962` isolating `IP-1563`
(`IP1563_CPG30MercifulLoveAttentionToPrayerBridge`).
-/
theorem body_entails_inBrief962
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M)
    (hip1563 : IP1563_CPG30MercifulLoveAttentionToPrayerBridge
      M.eschatology
      (M.churchStateActive .earthlyPilgrims)
      (M.churchStateActive .deceasedBeingPurified)
      (M.churchStateActive .blessedInHeavenlyGlory)
      M.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator
      M.suffragesHelpDeadAndMakeTheirIntercessionEffective
      M.mercifulLoveAndSaintsAttentiveCPG30) :
    InBrief962 M := by
  have hc := body_directly_entails_inBrief962_core M hBody
  have hpur := hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.1
  have hsuf := hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    hip1563.threeStatesAndSuffragesToCPG30 hpur hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hsuf⟩

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `CommunionOfSaintsInBriefPredicates M`
(`B29: CCC 960..962`) from `CanonicalCommunionOfSaintsBody M` plus `IP-1560 .. IP-1563`.
-/
theorem body_entails_communionOfSaints_inBrief
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M)
    (hip1560 : IP1560_LG3EucharistSignAndEffectBridge
      M.eucharistCfg
      M.faithfulFormOneBodyUnderChristHead
      M.eucharistRepresentsAndEffectsUnityLG3)
    (hip1561 : IP1561_ChristDiedForAllAtonementBridge
      M.sanctiFedByEucharistGrowAndShareKoinoniaInWorld
      M.solidarityAcrossLivingAndDead
      M.christDiedForAll2Cor5_15)
    (hip1562 : IP1562_RedemptiveSufferingFruitInChristBridge
      M.leastCharitableActProfitsAllLivingAndDead
      M.christDiedForAll2Cor5_15
      M.doingAndSufferingInChristBearsFruitForAll)
    (hip1563 : IP1563_CPG30MercifulLoveAttentionToPrayerBridge
      M.eschatology
      (M.churchStateActive .earthlyPilgrims)
      (M.churchStateActive .deceasedBeingPurified)
      (M.churchStateActive .blessedInHeavenlyGlory)
      M.heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator
      M.suffragesHelpDeadAndMakeTheirIntercessionEffective
      M.mercifulLoveAndSaintsAttentiveCPG30) :
    CommunionOfSaintsInBriefPredicates M :=
  { ib960 := body_entails_inBrief960 M hBody hip1560
    ib961 := body_entails_inBrief961 M hBody hip1561 hip1562
    ib962 := body_entails_inBrief962 M hBody hip1563 }

/-! ## Section 5: Bidirectional Correspondence with `BlindA.Pillar1.CommunionOfSaints` -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Unconditional projection of `(M, hBody)` into
`FormalCCC.BlindA.Pillar1.CommunionOfSaints.CommunionOfSaintsBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    CommunionOfSaintsBodyDoctrine where
  goods :=
    { ecclesial := M.ecclesial
      trinity := M.trinity
      eucharistCfg := M.eucharistCfg
      apostolicLife := M.apostolicLife
      goodsDomainHeld := M.goodsDomainHeld
      communionOfSaintsIsTheChurch :=
        ⟨hBody.spiritualGoodsCommunion.1,
         hBody.spiritualGoodsCommunion.2.2.2.2.1⟩
      faithfulFormOneBodyUnderChristHead := true
      christRichesCommunicatedViaSacraments := true
      oneSpiritGovernsCommonTreasury := true
      sanctaHolyGiftsEucharisticKoinonia :=
        ⟨hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.2.1⟩
      sanctiHolyPersonsGrowAndShareKoinonia := true
      jerusalemApostolicTeachingBreakingBreadPrayers := true
      faithTreasureEnrichedBySharing :=
        ⟨hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      spiritDistributesCharismsForCommonGood := true
      allFiveGoodsDomainsActive :=
        hBody.spiritualGoodsCommunion.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  states :=
    { baptismCfg := M.baptismCfg
      eucharistCfg := M.eucharistCfg
      sacramentalLinkCfg := M.sacramentalLinkCfg
      eschatology := M.eschatology
      analogical := M.analogical
      christCreatorEntity := M.christCreatorEntity
      martyrCreatureEntity := M.martyrCreatureEntity
      pilgrimCreatureEntity := M.pilgrimCreatureEntity
      churchStateActive := M.churchStateActive
      honorModeDistinguished := M.honorModeDistinguished
      allSacramentsUniteFaithfulToChristAndEachOther := fun k =>
        let hk := hBody.sacramentalCommunionAndSuffrages.2.1 k
        ⟨hk.1, hk.2.1, hk.2.2.2⟩
      baptismIsEntryGateToChurch :=
        ⟨hBody.sacramentalCommunionAndSuffrages.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.1⟩
      eucharistPrimarilyEffectsCommunion :=
        ⟨hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalCommunionAndSuffrages.2.2.2.2.2.2.2.2.2.1⟩
      allThreeChurchStatesUnitedInOneChurch := hBody.threeStatesAndWorshipBoundary.1
      varyingDegreesShareSameCharityAndPraise := true
      parousiaEndsDeathAndSubjectsAll :=
        ⟨hBody.threeStatesAndWorshipBoundary.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.1⟩
      unbrokenUnionReinforcedByGoodsExchange := true
      heavenlySaintsIntercedeViaOneMediatorChrist := true
      worshipAndMartyrLoveEssentiallySeparated :=
        ⟨hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.threeStatesAndWorshipBoundary.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      devotionToSaintsJoinsToFountainChrist := true
      lexOrandiSuffragesHelpPurifiedDead := true
      suffragesRenderDeceasedIntercessionEffective := true
      oneFamilyPraisingTrinityFulfillsVocation := true }
  solidarity :=
    { stewardFreedom := M.stewardFreedom
      charityLife := M.charityLife
      stewardshipHelpAct := M.stewardshipHelpAct
      selfishHoardingAct := M.selfishHoardingAct
      charitableSolidarityAct := M.charitableSolidarityAct
      committingSinAct := M.committingSinAct
      christianStewardHoldsGoodsForCommonAid :=
        ⟨hBody.deonticStewardshipAndSolidarity.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.1⟩
      charityAndSinSolidarityAsymmetry :=
        ⟨hBody.deonticStewardshipAndSolidarity.2.2.1,
         hBody.deonticStewardshipAndSolidarity.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.deonticStewardshipAndSolidarity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      leastCharitableActProfitsAllLivingAndDead := true
      everySinHarmsCommunion := true }
  pastoralAnchors :=
    [ { anchor := M.pa956
        genre := .heavenlyIntercessionWitness
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.1
        crossRefs := [1370, 2683]
        crossRefsValid := rfl }
    , { anchor := M.pa957
        genre := .martyrCompanionshipAndWorshipDistinction
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.1
        crossRefs := [1173]
        crossRefsValid := rfl }
    , { anchor := M.pa959
        genre := .trinitarianFamilyDoxologyExhortation
        hasOntologicalSecondary := hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.1
        crossRefs := [1027]
        crossRefsValid := rfl } ]
  lg3EucharistRepresentsAndBringsUnity := M.eucharistRepresentsAndEffectsUnityLG3
  christDiedForAllAndSufferingBearsFruitForAll :=
    M.christDiedForAll2Cor5_15 ∧ M.doingAndSufferingInChristBearsFruitForAll
  cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers := M.mercifulLoveAndSaintsAttentiveCPG30
  pastoralIdsExact := by
    simp [hBody.pastoralAnchorsIntact.1,
      hBody.pastoralAnchorsIntact.2.2.2.1,
      hBody.pastoralAnchorsIntact.2.2.2.2.2.2.1]
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.CommunionOfSaints.CommunionOfSaintsBodyDoctrine` into `CanonicalCommunionOfSaintsModel`. -/
def blindAToCanonical (A : CommunionOfSaintsBodyDoctrine) : CanonicalCommunionOfSaintsModel where
  ecclesial := A.goods.ecclesial
  trinity := A.goods.trinity
  eschatology := A.states.eschatology
  analogical := A.states.analogical
  christCreatorEntity := A.states.christCreatorEntity
  martyrCreatureEntity := A.states.martyrCreatureEntity
  pilgrimCreatureEntity := A.states.pilgrimCreatureEntity
  baptismCfg := A.states.baptismCfg
  eucharistCfg := A.states.eucharistCfg
  suffrageEucharistCfg := A.states.eucharistCfg
  sacramentalLinkCfg := A.states.sacramentalLinkCfg
  apostolicLife := A.goods.apostolicLife
  charityLife := A.solidarity.charityLife
  stewardFreedom := A.solidarity.stewardFreedom
  stewardshipHelpAct := A.solidarity.stewardshipHelpAct
  selfishHoardingAct := A.solidarity.selfishHoardingAct
  charitableSolidarityAct := A.solidarity.charitableSolidarityAct
  committingSinAct := A.solidarity.committingSinAct
  goodsDomainHeld := A.goods.goodsDomainHeld
  goodsDomainWitness := fun
    | .apostolicFaithDeposit => 0
    | .sacramentalBonds => 1
    | .spiritualCharisms => 2
    | .temporalStewardship => 3
    | .charitySolidarity => 4
  churchStateActive := A.states.churchStateActive
  churchStateWitness := fun
    | .earthlyPilgrims => 0
    | .deceasedBeingPurified => 1
    | .blessedInHeavenlyGlory => 2
  honorModeDistinguished := A.states.honorModeDistinguished
  pa956 := match A.pastoralAnchors with | a0 :: _ => a0.anchor | _ => adjPastoralAnchor_956
  pa957 := match A.pastoralAnchors with | _ :: a1 :: _ => a1.anchor | _ => adjPastoralAnchor_957
  pa959 := match A.pastoralAnchors with | _ :: _ :: a2 :: _ => a2.anchor | _ => adjPastoralAnchor_959
  heavenlySaintsCloselyUnitedToChristFixChurchHoliness :=
    A.states.heavenlySaintsIntercedeViaOneMediatorChrist = true
  heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator :=
    A.states.heavenlySaintsIntercedeViaOneMediatorChrist = true
  heavenlyFraternalConcernHelpsEarthlyWeakness :=
    A.states.heavenlySaintsIntercedeViaOneMediatorChrist = true
  memoryCherishedBeyondExampleToStrengthenSpiritUnion :=
    A.states.devotionToSaintsJoinsToFountainChrist = true
  devotionJoinsFaithfulToFountainChrist :=
    A.states.devotionToSaintsJoinsToFountainChrist = true
  adorationOfGodSonSeparatedFromFraternalImitationOfMartyrs :=
    A.states.analogical.isCreator A.states.christCreatorEntity
  filialLoveAndTrinitarianPraiseFulfillDeepestVocation :=
    A.states.oneFamilyPraisingTrinityFulfillsVocation = true
  creedalExplanationOfHolyCatholicChurchAsAssemblyOfSaints :=
    A.goods.ecclesial.isCanonical = true
  faithfulFormOneBodyUnderChristHead :=
    A.goods.faithfulFormOneBodyUnderChristHead = true
  christRichesCommunicatedViaSacraments :=
    A.goods.christRichesCommunicatedViaSacraments = true
  oneSpiritGovernsCommonTreasury :=
    A.goods.oneSpiritGovernsCommonTreasury = true
  easternSanctaSanctisProclaimedBeforeCommunion :=
    A.goods.sanctiHolyPersonsGrowAndShareKoinonia = true
  sanctiFedByEucharistGrowAndShareKoinoniaInWorld :=
    A.goods.sanctiHolyPersonsGrowAndShareKoinonia = true
  jerusalemApostolicTeachingFellowshipBreadPrayers :=
    A.goods.jerusalemApostolicTeachingBreakingBreadPrayers = true
  faithTreasureEnrichedBySharing :=
    A.goods.jerusalemApostolicTeachingBreakingBreadPrayers = true
  fruitOfAllSacramentsBelongsToAllFaithful :=
    A.states.baptismCfg.isValid = true ∧ A.states.eucharistCfg.isValid = true
  spiritDistributesCharismsForCommonGood :=
    A.goods.spiritDistributesCharismsForCommonGood = true
  temporalGoodsHeldInCommonAsLordsSteward :=
    A.solidarity.stewardshipHelpAct.evaluateObjective = .morallyGood
  readyToAidNeedyAndNeighbors :=
    A.solidarity.stewardshipHelpAct.isIntegralGood = true
  solidarityAcrossLivingAndDead :=
    A.solidarity.leastCharitableActProfitsAllLivingAndDead = true
  leastCharitableActProfitsAllLivingAndDead :=
    A.solidarity.leastCharitableActProfitsAllLivingAndDead = true
  everySinHarmsCommunion :=
    A.solidarity.everySinHarmsCommunion = true
  varyingDegreesShareSameCharityAndPraise :=
    A.states.varyingDegreesShareSameCharityAndPraise = true
  allInChristFormOneChurch :=
    ∀ s : ChurchEschatologicalState, A.states.churchStateActive s
  unbrokenUnionReinforcedByGoodsExchange :=
    A.states.unbrokenUnionReinforcedByGoodsExchange = true
  ecclesialSuffragesForDeceasedFromEarliestDays :=
    A.states.lexOrandiSuffragesHelpPurifiedDead = true
  suffragesHelpDeadAndMakeTheirIntercessionEffective :=
    A.states.suffragesRenderDeceasedIntercessionEffective = true
  eucharistRepresentsAndEffectsUnityLG3 := A.lg3EucharistRepresentsAndBringsUnity
  christDiedForAll2Cor5_15 := A.christDiedForAllAndSufferingBearsFruitForAll
  doingAndSufferingInChristBearsFruitForAll := A.christDiedForAllAndSufferingBearsFruitForAll
  mercifulLoveAndSaintsAttentiveCPG30 := A.cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
Blind Track A (`CommunionOfSaintsBodyDoctrine`) lifts cleanly into
`CanonicalCommunionOfSaintsBody` once the audited Trinitarian/ecclesial checks,
sacramental liceity on `sacramentalLinkCfg`, deontic cooperation/conscience bindings,
eschatological timing invariants, and `3`-anchor pastoral length/ID bounds are supplied.
-/
theorem blindA_withAuditEnrichment_implies_canonicalBody
    (A : CommunionOfSaintsBodyDoctrine)
    (hEcclesialSinners : A.goods.ecclesial.includesSinnersWhileRemainingHoly = true)
    (hEcclesialHolyCath :
      A.goods.ecclesial.marks.isHoly = true ∧ A.goods.ecclesial.marks.isCatholic = true)
    (hHope : A.goods.apostolicLife.hope = true)
    (hSacLicit : ∀ k : SacramentKind, (A.states.sacramentalLinkCfg k).isLicit = true)
    (hDeonticAudit :
      A.solidarity.stewardFreedom.cooperatingWithGrace = true ∧
      A.solidarity.stewardshipHelpAct.conscience.attunedToObjectiveOrder = true ∧
      A.solidarity.charitableSolidarityAct.conscience.attunedToObjectiveOrder = true)
    (hEschatAudit :
      A.states.eschatology.particularAppliesToImmortalSoulAtDeath = true ∧
      A.states.eschatology.generalRevealsCosmicMeaning = true)
    (hPastoralExact :
      ∃ a0 a1 a2 : SaintsPastoralAnchor,
        A.pastoralAnchors = [a0, a1, a2] ∧
        a0.anchor.node.cccId = 956 ∧
        a1.anchor.node.cccId = 957 ∧
        a2.anchor.node.cccId = 959) :
    CanonicalCommunionOfSaintsBody (blindAToCanonical A) := by
  rcases hPastoralExact with ⟨a0, a1, a2, hlist, hid0, hid1, hid2⟩
  have hf := A.bodyFlagsHold
  have htr := A.goods.trinity.threeDistinctHypostases
  have hcath := A.goods.communionOfSaintsIsTheChurch
  have hsan := A.goods.sanctaHolyGiftsEucharisticKoinonia
  have hfaith := A.goods.faithTreasureEnrichedBySharing
  have hbap := A.states.baptismIsEntryGateToChurch
  have heu := A.states.eucharistPrimarilyEffectsCommunion
  have hesch := A.states.parousiaEndsDeathAndSubjectsAll
  have hw := A.states.worshipAndMartyrLoveEssentiallySeparated
  have hst := A.solidarity.christianStewardHoldsGoodsForCommonAid
  have hch := A.solidarity.charityAndSinSolidarityAsymmetry
  have hdomInj : ∀ d1 d2 : SpiritualGoodsSharingDomain, d1 ≠ d2 →
      (blindAToCanonical A).goodsDomainWitness d1 ≠ (blindAToCanonical A).goodsDomainWitness d2 := by
    intro d1 d2 hne
    cases d1 <;> cases d2 <;> simp [blindAToCanonical] at hne ⊢
  have hstInj : ∀ s1 s2 : ChurchEschatologicalState, s1 ≠ s2 →
      (blindAToCanonical A).churchStateWitness s1 ≠ (blindAToCanonical A).churchStateWitness s2 := by
    intro s1 s2 hne
    cases s1 <;> cases s2 <;> simp [blindAToCanonical] at hne ⊢
  refine
    { spiritualGoodsCommunion :=
        ⟨hcath.1, hEcclesialHolyCath.1, hEcclesialHolyCath.2, hEcclesialSinners, hcath.2,
         htr.1, htr.2.1, A.goods.trinity.sonIsGod, hcath.1,
         hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.1,
         hfaith.1, hfaith.2.1, hHope, hfaith.2.2,
         hf.2.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
         A.goods.allFiveGoodsDomainsActive, hdomInj⟩
      sacramentalCommunionAndSuffrages :=
        ⟨⟨hbap.2.1, heu.2.1⟩,
         (fun k =>
           let hk := A.states.allSacramentsUniteFaithfulToChristAndEachOther k
           ⟨hk.1, hk.2.1, hSacLicit k, hk.2.2⟩),
         hbap.1, hbap.2.1, hbap.2.2.1, hbap.2.2.2,
         heu.1, heu.2.1, heu.2.2.1, heu.2.2.2,
         heu.1, heu.2.1, heu.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1⟩
      deonticStewardshipAndSolidarity :=
        ⟨hch.2.1, hDeonticAudit.1, hch.1, by
           have hc := hch.1
           simp [SupernaturalLife.isActive, Bool.and_eq_true] at hc
           exact hc.2,
         hst.1, hst.2.1, hst.2.2.1, hDeonticAudit.2.1, hst.2.2.2.1, hst.2.2.2.2,
         hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hDeonticAudit.2.2,
         hch.2.2.2.2.2.1, hch.2.2.2.2.2.2,
         hst.2.2.1, hst.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      threeStatesAndWorshipBoundary :=
        ⟨A.states.allThreeChurchStatesUnitedInOneChurch, hstInj,
         hf.2.2.2.2.2.2.1, A.states.allThreeChurchStatesUnitedInOneChurch,
         hesch.1, hEschatAudit.1, hEschatAudit.2, hesch.2.1, hesch.2.2,
         hf.2.2.2.2.2.2.2.1,
         hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
         hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩
      pastoralAnchorsIntact := ?_ }
  dsimp [blindAToCanonical]
  rw [hlist]
  exact ⟨hid0, a0.anchor.isPastoral, a0.hasOntologicalSecondary,
    hid1, a1.anchor.isPastoral, a1.hasOntologicalSecondary,
    hid2, a2.anchor.isPastoral, a2.hasOntologicalSecondary,
    hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hw.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Unconditional bidirectional equivalence (`↔`) across all `3` *In Brief* propositions
(`B29: CCC 960..962`) between `CanonicalCommunionOfSaintsModel` and
`BlindA.Pillar1.CommunionOfSaints`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalCommunionOfSaintsModel) (hBody : CanonicalCommunionOfSaintsBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief960 M ↔ FormalCCC.BlindA.Pillar1.CommunionOfSaints.InBrief960 A) ∧
    (InBrief961 M ↔ FormalCCC.BlindA.Pillar1.CommunionOfSaints.InBrief961 A) ∧
    (InBrief962 M ↔ FormalCCC.BlindA.Pillar1.CommunionOfSaints.InBrief962 A) := by
  intro A
  have hc60 := body_directly_entails_inBrief960_core M hBody
  have hc61 := body_directly_entails_inBrief961_core M hBody
  have hc62 := body_directly_entails_inBrief962_core M hBody
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨hc60.1, rfl, hc60.2.2.1, hc60.2.2.2, h.2.2.2.2⟩⟩
    · intro h; exact ⟨hc60.1, hc60.2.1, hc60.2.2.1, hc60.2.2.2,
        h.sanctaEucharistRepresentsAndBringsUnity.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, h.2.2.1, h.2.2.2⟩⟩
    · intro h; exact ⟨hc61.1, hc61.2,
        h.sanctiChristDiedForAllUniversalFruit.2.2.1,
        h.sanctiChristDiedForAllUniversalFruit.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨hc62.1, hc62.2.1, hc62.2.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h; exact ⟨hc62.1, hc62.2.1, hc62.2.2.1, hc62.2.2.2,
        h.threeStatesOneChurchAndMercifulAttentionToPrayer.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.CommunionOfSaints
