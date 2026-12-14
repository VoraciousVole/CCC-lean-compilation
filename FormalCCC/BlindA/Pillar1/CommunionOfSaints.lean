import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_28_CommunionOfSaints`
(`CCC 946..962`):
- Tier 2 cluster (`17/17` paragraphs: `11 R1_ONTOLOGY`, `2 R2_SACRAMENTAL` [`950, 958`],
  `1 R3_DEONTIC` [`952`], `3 R4_PASTORAL` [`956, 957, 959`]; secondary registers:
  `5 R1_ONTOLOGY` [`950, 952, 956, 957, 959`], `3 R2_SACRAMENTAL` [`947, 948, 960`],
  `1 R3_DEONTIC` [`953`], `2 R4_PASTORAL` [`958, 962`]), aligned with
  `inBriefBlock_29` (`B29`: `bodyIds = 946..959`, `inBriefIds = 960..962`).
- Non-vacuous `Kernel.Pastoral` anchoring for all `3` primary `R4_PASTORAL` paragraphs
  (`956, 957, 959`) with exhaustion proof over `communionOfSaintsNodes`.
- Substantive formalization of all `17/17` paragraphs via `Kernel.CreedExt`
  (`EcclesialCommunion`, `EschatologicalJudgment`), `Kernel.Ontology`
  (`TrinitarianOntology`, `AnalogicalPredicationSystem`), `Kernel.Core`
  (`SupernaturalLife`, `HumanFreedom`), `Kernel.Sacramental` (*ex opere operato*
  Baptismal gate and Eucharistic summit), and `Kernel.Deontic` (`MoralAct`):
  1. Ontological identification of saintly communion with the Church, shared spiritual
     treasury, sacred Eucharistic gifts (`sancta`) and holy persons (`sancti`),
     apostolic faith enrichment, and charism distribution (`946..949, 951`);
  2. Sacramental unity centered on Baptism and Eucharist (`950`) and *lex orandi*
     liturgical suffrages assisting souls in purification (`958`);
  3. Deontic material stewardship (`952`) and moral-mystical solidarity where charity
     benefits every member and sin wounds the whole communion (`953`);
  4. Three states of one Church (`pilgrims`, `purifyingDead`, `glorifiedBlessed`),
     unbroken exchange of spiritual benefits, saints' intercession through Christ the
     sole Mediator, distinctness of divine Christ-worship from martyr devotion, and
     Trinitarian doxology (`954..959`).
- *In Brief* entailment analysis (`B29: 960..962`): direct Body cores paired with
  explicitly isolated unassumed `Prop` bridges for `LG 3` dual sign/cause (`960`),
  Christ's universal atonement and redemptive suffering fruitfulness (`961`), and
  Paul VI's *Credo* attestation of attentive divine mercy (`962`).

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.CommunionOfSaints

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 17 Structural Nodes & Register Checks (`CCC 946..962`) -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
Cluster descriptor for `P1_28_CommunionOfSaints` (`CCC 946..962`, Tier 2).
-/
def clusterRef_P1_28 : ClusterRef :=
  { clusterId := "P1_28_CommunionOfSaints"
    pillar := 1
    startId := 946
    endId := 962
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen18 : p1Chunk18.length = 50 := p1Chunk18_len
private theorem hLen19 : p1Chunk19.length = 50 := p1Chunk19_len

private theorem mem_chunk18_valid {idx : Nat} (h : idx < p1Chunk18.length) :
    nodeValid (p1Chunk18[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk18_valid _ (List.getElem_mem h)

private theorem mem_chunk19_valid {idx : Nat} (h : idx < p1Chunk19.length) :
    nodeValid (p1Chunk19[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk19_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY -/
def node946 : ParagraphNode := p1Chunk18[45]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY -/
def node947 : ParagraphNode := p1Chunk18[46]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY -/
def node948 : ParagraphNode := p1Chunk18[47]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY -/
def node949 : ParagraphNode := p1Chunk18[48]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL -/
def node950 : ParagraphNode := p1Chunk18[49]'(by rw [hLen18]; omega)
/-- @provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY -/
def node951 : ParagraphNode := p1Chunk19[0]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=952 span=0..292 register=R3_DEONTIC -/
def node952 : ParagraphNode := p1Chunk19[1]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY -/
def node953 : ParagraphNode := p1Chunk19[2]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY -/
def node954 : ParagraphNode := p1Chunk19[3]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY -/
def node955 : ParagraphNode := p1Chunk19[4]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=956 span=0..561 register=R4_PASTORAL -/
def node956 : ParagraphNode := p1Chunk19[5]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=957 span=0..722 register=R4_PASTORAL -/
def node957 : ParagraphNode := p1Chunk19[6]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL -/
def node958 : ParagraphNode := p1Chunk19[7]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=959 span=0..235 register=R4_PASTORAL -/
def node959 : ParagraphNode := p1Chunk19[8]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY -/
def node960 : ParagraphNode := p1Chunk19[9]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY -/
def node961 : ParagraphNode := p1Chunk19[10]'(by rw [hLen19]; omega)
/-- @provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY -/
def node962 : ParagraphNode := p1Chunk19[11]'(by rw [hLen19]; omega)

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Ordered sequence of `inBriefBlock_29` (`B29`) Body nodes (`CCC 946..959`, `14` nodes).
-/
def b29BodyNodes : List ParagraphNode :=
  [node946, node947, node948, node949, node950, node951, node952,
   node953, node954, node955, node956, node957, node958, node959]

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_29` (`B29`) *In Brief* nodes (`CCC 960..962`, `3` nodes).
-/
def b29InBriefNodes : List ParagraphNode :=
  [node960, node961, node962]

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Complete ordered list of all `17` structural nodes (`CCC 946..962`) in `P1_28_CommunionOfSaints`.
-/
def communionOfSaintsNodes : List ParagraphNode :=
  b29BodyNodes ++ b29InBriefNodes

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Verification that `clusterRef_P1_28`, `inBriefBlock_29` (`B29`), and all `17` nodes align
with exact primary (`11 R1_ONTOLOGY`, `2 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `3 R4_PASTORAL`)
and secondary (`5 R1_ONTOLOGY`, `3 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `2 R4_PASTORAL`) counts.
-/
theorem clusterAndBlock_B29_consistent :
    clusterRef_P1_28.isValid = true ∧
    blockValid inBriefBlock_29 = true ∧
    communionOfSaintsNodes.length = 17 ∧
    b29BodyNodes.map (·.cccId) = inBriefBlock_29.bodyIds ∧
    b29InBriefNodes.map (·.cccId) = inBriefBlock_29.inBriefIds ∧
    communionOfSaintsNodes.map (·.cccId) = inBriefBlock_29.bodyIds ++ inBriefBlock_29.inBriefIds ∧
    inBriefBlock_29.bodyIds = [946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959] ∧
    inBriefBlock_29.inBriefIds = [960, 961, 962] ∧
    communionOfSaintsNodes.all nodeValid = true ∧
    communionOfSaintsNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 11 ∧
    communionOfSaintsNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 2 ∧
    communionOfSaintsNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    communionOfSaintsNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    node950.primaryRegister = .R2_SACRAMENTAL ∧
    node958.primaryRegister = .R2_SACRAMENTAL ∧
    node952.primaryRegister = .R3_DEONTIC ∧
    node956.primaryRegister = .R4_PASTORAL ∧
    node957.primaryRegister = .R4_PASTORAL ∧
    node959.primaryRegister = .R4_PASTORAL ∧
    communionOfSaintsNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 5 ∧
    communionOfSaintsNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 3 ∧
    communionOfSaintsNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 1 ∧
    communionOfSaintsNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 2 ∧
    node947.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node948.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node950.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node952.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node953.secondaryRegisters = [.R3_DEONTIC] ∧
    node956.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node957.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node958.secondaryRegisters = [.R4_PASTORAL] ∧
    node959.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node960.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node962.secondaryRegisters = [.R4_PASTORAL] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [communionOfSaintsNodes, b29BodyNodes, b29InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node946, node947, node948, node949, node950, node951, node952, node953,
    node954, node955, node956, node957, node958, node959, node960, node961, node962,
    mem_chunk18_valid, mem_chunk19_valid, Bool.and_self]

/-! ## Section 1: Non-Vacuous `Kernel.Pastoral` Anchors (`CCC 956, 957, 959`) -/

private def mkP1Chunk19Pastoral
    (idx : Nat) (hidx : idx < p1Chunk19.length)
    (cid clen : Nat)
    (hId : (p1Chunk19[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk19[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk19[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk19[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := mem_chunk19_valid hidx
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Genres characterizing the three primary `R4_PASTORAL` paragraphs (`956, 957, 959`):
heavenly intercession through Christ (`956`), devotional companionship with martyrs
distinguished from divine Christ-worship (`957`), and Trinitarian family praise (`959`).
-/
inductive SaintsCommunionPastoralGenre where
  | heavenlyIntercessionWitness
  | martyrCompanionshipAndWorshipDistinction
  | trinitarianFamilyDoxologyExhortation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Non-vacuous `Kernel.Pastoral` wrapper verifying secondary `R1_ONTOLOGY` linkage,
genre tag, and valid outgoing cross-references.
-/
structure SaintsPastoralAnchor where
  anchor : PastoralAnchor
  genre : SaintsCommunionPastoralGenre
  hasOntologicalSecondary : anchor.node.secondaryRegisters.contains .R1_ONTOLOGY = true
  crossRefs : List Nat
  crossRefsValid : crossRefs.all validParagraphId = true

/-- @provenance ccc_id=956 span=0..561 register=R4_PASTORAL -/
def pastoralAnchor_956 : PastoralAnchor :=
  mkP1Chunk19Pastoral 5 (by rw [hLen19]; omega) 956 561 rfl rfl rfl

/-- @provenance ccc_id=957 span=0..722 register=R4_PASTORAL -/
def pastoralAnchor_957 : PastoralAnchor :=
  mkP1Chunk19Pastoral 6 (by rw [hLen19]; omega) 957 722 rfl rfl rfl

/-- @provenance ccc_id=959 span=0..235 register=R4_PASTORAL -/
def pastoralAnchor_959 : PastoralAnchor :=
  mkP1Chunk19Pastoral 8 (by rw [hLen19]; omega) 959 235 rfl rfl rfl

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Complete `Kernel.Pastoral` registry anchoring all `3` primary `R4_PASTORAL` paragraphs
(`956, 957, 959`) inside `P1_28_CommunionOfSaints`.
-/
def communionPastoralAnchors : List SaintsPastoralAnchor :=
  [ { anchor := pastoralAnchor_956
      genre := .heavenlyIntercessionWitness
      hasOntologicalSecondary := rfl
      crossRefs := [1370, 2683]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_957
      genre := .martyrCompanionshipAndWorshipDistinction
      hasOntologicalSecondary := rfl
      crossRefs := [1173]
      crossRefsValid := rfl }
  , { anchor := pastoralAnchor_959
      genre := .trinitarianFamilyDoxologyExhortation
      hasOntologicalSecondary := rfl
      crossRefs := [1027]
      crossRefsValid := rfl } ]

/--
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Exactness, boundedness, and exhaustion theorem: all `3` `R4_PASTORAL` anchors carry
valid bounds and exhaust every primary `R4_PASTORAL` node in `CCC 946..962`.
-/
theorem communionPastoralAnchors_exact_and_bounded :
    communionPastoralAnchors.map (fun a => a.anchor.node.cccId) = [956, 957, 959] ∧
    (∀ a ∈ communionPastoralAnchors,
      a.anchor.span.cccId = a.anchor.node.cccId ∧
      a.anchor.span.spanStart ≤ a.anchor.span.spanEnd ∧
      a.anchor.span.spanEnd ≤ a.anchor.node.charLength ∧
      a.anchor.node.primaryRegister = .R4_PASTORAL) ∧
    (∀ pa : PastoralAnchor, pa.node ∈ communionOfSaintsNodes →
      pa.node.cccId ∈ [956, 957, 959]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a _
    exact ⟨a.anchor.matches_node_id, (a.anchor.span_bounded).1, (a.anchor.span_bounded).2,
      a.anchor.isPastoral⟩
  · intro pa hmem
    have hchk :
        communionOfSaintsNodes.all
          (fun n => decide (n.primaryRegister ≠ .R4_PASTORAL ∨
            n.cccId ∈ [956, 957, 959])) = true := rfl
    have hn := List.all_eq_true.mp hchk pa.node hmem
    simp only [decide_eq_true_eq] at hn
    rcases hn with hne | hid
    · exact absurd pa.isPastoral hne
    · exact hid

/-! ## Section 2: Doctrinal Taxonomies (`CCC 947..958`) -/

/--
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
Five spheres of shared ecclesial goods articulated across `CCC 947..953`: apostolic
faith deposit, seven sacraments, Spirit charisms, temporal stewardship, and charity.
-/
inductive SpiritualGoodsSharingDomain where
  | apostolicFaithDeposit
  | sacramentalBonds
  | spiritualCharisms
  | temporalStewardship
  | charitySolidarity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
Three simultaneous states of Christ's one Church prior to the Parousia (`CCC 954`):
earthly wayfarers, deceased undergoing purification, and blessed souls in heaven.
-/
inductive ChurchEschatologicalState where
  | earthlyPilgrims
  | deceasedBeingPurified
  | blessedInHeavenlyGlory
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
Alignment of post-mortem states in `ChurchEschatologicalState` with `Kernel.CreedExt.ParticularOutcome`:
earthly pilgrims are still journeying (`none`), while deceased states map respectively
to `.postMortemPurification` (assured of salvation) and `.immediateBeatificVision`.
-/
def ChurchEschatologicalState.toPostMortemOutcome :
    ChurchEschatologicalState → Option ParticularOutcome
  | .earthlyPilgrims => none
  | .deceasedBeingPurified => some .postMortemPurification
  | .blessedInHeavenlyGlory => some .immediateBeatificVision

/--
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
Essential distinction between divine worship directed to Christ the Son of God and
devotional love honoring martyrs and saints as royal disciples (`CCC 957`).
-/
inductive SaintsHonorMode where
  | divineWorshipOfChristSon
  | fraternalDevotionToMartyrs
  deriving DecidableEq, Repr, BEq

/-! ## Section 3: Substantive Body Doctrine (`CCC 946..959`) -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY
@provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY
Ontological communion of spiritual goods (`CCC 946..949, 951`): identity of saintly
communion with the Church (`946`), shared treasury under Christ the Head and one
Spirit (`947`), dual meaning of sacred gifts (`sancta`) and holy members (`sancti`)
(`948`), enriched apostolic faith (`949`), and common-good charisms (`951`).
-/
structure EcclesialSpiritualGoodsCommunion where
  ecclesial : EcclesialCommunion
  trinity : TrinitarianOntology
  eucharistCfg : SacramentalConfig
  apostolicLife : SupernaturalLife
  goodsDomainHeld : SpiritualGoodsSharingDomain → Prop
  /-- @provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY -/
  communionOfSaintsIsTheChurch :
    ecclesial.isCanonical = true ∧
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  /-- @provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY -/
  faithfulFormOneBodyUnderChristHead : Bool
  christRichesCommunicatedViaSacraments : Bool
  oneSpiritGovernsCommonTreasury : Bool
  /-- @provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY -/
  sanctaHolyGiftsEucharisticKoinonia :
    eucharistCfg.sacrament = .eucharist ∧
    eucharistCfg.isValid = true ∧
    eucharistCfg.isLicit = true ∧
    eucharistCfg.isFruitful = true
  sanctiHolyPersonsGrowAndShareKoinonia : Bool
  /-- @provenance ccc_id=949 span=0..333 register=R1_ONTOLOGY -/
  jerusalemApostolicTeachingBreakingBreadPrayers : Bool
  faithTreasureEnrichedBySharing :
    apostolicLife.isActive = true ∧
    apostolicLife.faith = true ∧
    apostolicLife.charity = true
  /-- @provenance ccc_id=951 span=0..248 register=R1_ONTOLOGY -/
  spiritDistributesCharismsForCommonGood : Bool
  allFiveGoodsDomainsActive : ∀ d : SpiritualGoodsSharingDomain, goodsDomainHeld d

/--
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Sacramental communion (`950`), three ecclesial states (`954`), uninterrupted exchange of
spiritual goods (`955`), heavenly intercession through Christ (`956`), worship vs.
martyr-devotion distinction (`957`), *lex orandi* suffrages for the dead (`958`), and
Trinitarian doxology (`959`).
-/
structure SacramentalAndThreeStatesCommunion where
  baptismCfg : SacramentalConfig
  eucharistCfg : SacramentalConfig
  sacramentalLinkCfg : SacramentKind → SacramentalConfig
  eschatology : EschatologicalJudgment
  analogical : AnalogicalPredicationSystem
  christCreatorEntity : analogical.Entity
  martyrCreatureEntity : analogical.Entity
  pilgrimCreatureEntity : analogical.Entity
  churchStateActive : ChurchEschatologicalState → Prop
  honorModeDistinguished : SaintsHonorMode → analogical.Entity → Prop
  /-- @provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL -/
  allSacramentsUniteFaithfulToChristAndEachOther :
    ∀ k : SacramentKind,
      (sacramentalLinkCfg k).sacrament = k ∧
      (sacramentalLinkCfg k).isValid = true ∧
      (sacramentalLinkCfg k).isFruitful = true
  baptismIsEntryGateToChurch :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    baptismCfg.isLicit = true ∧
    baptismCfg.isFruitful = true
  eucharistPrimarilyEffectsCommunion :
    eucharistCfg.sacrament = .eucharist ∧
    eucharistCfg.isValid = true ∧
    eucharistCfg.isLicit = true ∧
    eucharistCfg.isFruitful = true
  /-- @provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY -/
  allThreeChurchStatesUnitedInOneChurch : ∀ s : ChurchEschatologicalState, churchStateActive s
  varyingDegreesShareSameCharityAndPraise : Bool
  parousiaEndsDeathAndSubjectsAll :
    eschatology.isCanonical = true ∧
    eschatology.purgatoryAssuredOfSalvation = true ∧
    eschatology.purgatoryDistinctFromHell = true
  /-- @provenance ccc_id=955 span=0..247 register=R1_ONTOLOGY -/
  unbrokenUnionReinforcedByGoodsExchange : Bool
  /-- @provenance ccc_id=956 span=0..561 register=R4_PASTORAL -/
  heavenlySaintsIntercedeViaOneMediatorChrist : Bool
  /-- @provenance ccc_id=957 span=0..722 register=R4_PASTORAL -/
  worshipAndMartyrLoveEssentiallySeparated :
    analogical.isCreator christCreatorEntity ∧
    analogical.isCreature martyrCreatureEntity ∧
    analogical.isCreature pilgrimCreatureEntity ∧
    martyrCreatureEntity ≠ pilgrimCreatureEntity ∧
    honorModeDistinguished .divineWorshipOfChristSon christCreatorEntity ∧
    (∀ e : analogical.Entity,
      analogical.isCreature e → ¬ honorModeDistinguished .divineWorshipOfChristSon e) ∧
    honorModeDistinguished .fraternalDevotionToMartyrs martyrCreatureEntity
  devotionToSaintsJoinsToFountainChrist : Bool
  /-- @provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL -/
  lexOrandiSuffragesHelpPurifiedDead : Bool
  suffragesRenderDeceasedIntercessionEffective : Bool
  /-- @provenance ccc_id=959 span=0..235 register=R4_PASTORAL -/
  oneFamilyPraisingTrinityFulfillsVocation : Bool

/--
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
Deontic temporal stewardship (`952`) and moral-mystical charity vs. sin asymmetry (`953`),
grounded in `Kernel.Deontic.MoralAct`, `Kernel.Core.HumanFreedom`, and `SupernaturalLife`.
-/
structure CharitySolidarityAndStewardship where
  stewardFreedom : HumanFreedom
  charityLife : SupernaturalLife
  stewardshipHelpAct : MoralAct
  selfishHoardingAct : MoralAct
  charitableSolidarityAct : MoralAct
  committingSinAct : MoralAct
  /-- @provenance ccc_id=952 span=0..292 register=R3_DEONTIC -/
  christianStewardHoldsGoodsForCommonAid :
    stewardshipHelpAct.isDeliberate = true ∧
    stewardshipHelpAct.isIntegralGood = true ∧
    stewardshipHelpAct.evaluateObjective = .morallyGood ∧
    selfishHoardingAct.isDeliberate = true ∧
    selfishHoardingAct.object.isIntrinsicallyDisordered = true
  /-- @provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY -/
  charityAndSinSolidarityAsymmetry :
    charityLife.isActive = true ∧
    stewardFreedom.isAuthenticExercise = true ∧
    charitableSolidarityAct.isDeliberate = true ∧
    charitableSolidarityAct.isIntegralGood = true ∧
    charitableSolidarityAct.evaluateObjective = .morallyGood ∧
    committingSinAct.isDeliberate = true ∧
    committingSinAct.object.isIntrinsicallyDisordered = true
  leastCharitableActProfitsAllLivingAndDead : Bool
  everySinHarmsCommunion : Bool

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=959 span=0..235 register=R4_PASTORAL
Complete Body doctrine structure for `P1_28_CommunionOfSaints` (`CCC 946..959`),
leaving uncovered *In Brief* nuances (`960..962`) strictly unassumed.
-/
structure CommunionOfSaintsBodyDoctrine where
  goods : EcclesialSpiritualGoodsCommunion
  states : SacramentalAndThreeStatesCommunion
  solidarity : CharitySolidarityAndStewardship
  pastoralAnchors : List SaintsPastoralAnchor
  /-- Unassumed `Prop` slots for *In Brief* bridge gaps (`CCC 960..962`). -/
  lg3EucharistRepresentsAndBringsUnity : Prop
  christDiedForAllAndSufferingBearsFruitForAll : Prop
  cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers : Prop
  /-- Verified `R4_PASTORAL` anchor IDs (`956, 957, 959`). -/
  pastoralIdsExact :
    pastoralAnchors.map (fun a => a.anchor.node.cccId) = [956, 957, 959]
  /-- Core Body boolean assertions (`CCC 946..959`). -/
  bodyFlagsHold :
    goods.faithfulFormOneBodyUnderChristHead = true ∧
    goods.christRichesCommunicatedViaSacraments = true ∧
    goods.oneSpiritGovernsCommonTreasury = true ∧
    goods.sanctiHolyPersonsGrowAndShareKoinonia = true ∧
    goods.jerusalemApostolicTeachingBreakingBreadPrayers = true ∧
    goods.spiritDistributesCharismsForCommonGood = true ∧
    states.varyingDegreesShareSameCharityAndPraise = true ∧
    states.unbrokenUnionReinforcedByGoodsExchange = true ∧
    states.heavenlySaintsIntercedeViaOneMediatorChrist = true ∧
    states.devotionToSaintsJoinsToFountainChrist = true ∧
    states.lexOrandiSuffragesHelpPurifiedDead = true ∧
    states.suffragesRenderDeceasedIntercessionEffective = true ∧
    states.oneFamilyPraisingTrinityFulfillsVocation = true ∧
    solidarity.leastCharitableActProfitsAllLivingAndDead = true ∧
    solidarity.everySinHarmsCommunion = true

/-! ## Section 4: Substantive Sacramental, Eschatological & Deontic Theorems -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
Sacramental and ecclesial coherence (`CCC 946, 948, 950`):
1. `EcclesialCommunion` preserves *subsistit in* fullness (`catholicChurch ≠ separatedCommunity`)
   while maintaining all four creedal marks;
2. Baptism and Eucharist remain valid *ex opere operato* under minister holiness variation,
   with Baptism imprinting an indelible non-repeatable character (`hasCharacter = true`)
   unlike Eucharist (`hasCharacter = false`).
-/
theorem communion_ecclesial_and_sacramental_ex_opere_operato
    (B : CommunionOfSaintsBodyDoctrine) (g : Bool) :
    (B.goods.ecclesial.catholicChurch ≠ B.goods.ecclesial.separatedCommunity ∧
     B.goods.ecclesial.marks.allFourHold = true ∧
     ¬ (∀ c : B.goods.ecclesial.Community,
        B.goods.ecclesial.hasRealSanctifyingElements c →
        B.goods.ecclesial.hasFullnessOfMeans c)) ∧
    (({ B.states.baptismCfg with
        minister := { B.states.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.states.eucharistCfg with
        minister := { B.states.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament B.states.baptismCfg).character.indelible = true ∧
     SacramentKind.baptism.hasCharacter = true ∧
     SacramentKind.eucharist.hasCharacter = false) := by
  have hec := B.goods.communionOfSaintsIsTheChurch
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.goods.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism B.goods.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation B.goods.ecclesial hec.1
  have hmarksAll : B.goods.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  have hb := B.states.baptismIsEntryGateToChurch
  have heu := B.states.eucharistPrimarilyEffectsCommunion
  have hvb := valid_independent_of_minister_holiness B.states.baptismCfg g
  have hve := valid_independent_of_minister_holiness B.states.eucharistCfg g
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hb.1 hb.2.1
  refine ⟨⟨hsub.2.2.2, hmarksAll, hrel.1⟩, ?_, ?_, hch.2.1, rfl, rfl⟩
  · rw [hvb, hb.2.1]
  · rw [hve, heu.2.1]

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
Eschatological three-state coherence, Purgatory assurance, and worship distinction
(`CCC 954, 957, 958`):
1. The three ecclesial states (`earthlyPilgrims`, `deceasedBeingPurified`,
   `blessedInHeavenlyGlory`) are mutually distinct, and post-mortem purification leads
   infallibly to heaven while remaining distinct from eternal exclusion;
2. `AnalogicalPredicationSystem` separates divine Christ-worship from any creaturely
   veneration (`christCreatorEntity ≠ martyrCreatureEntity` and `¬ divineWorship` of creatures).
-/
theorem communion_three_states_purgatory_and_worship_boundary
    (B : CommunionOfSaintsBodyDoctrine) :
    (ChurchEschatologicalState.earthlyPilgrims ≠ .deceasedBeingPurified ∧
     ChurchEschatologicalState.deceasedBeingPurified ≠ .blessedInHeavenlyGlory ∧
     ChurchEschatologicalState.earthlyPilgrims.toPostMortemOutcome = none ∧
     ChurchEschatologicalState.deceasedBeingPurified.toPostMortemOutcome =
       some .postMortemPurification ∧
     (particularOutcomeOf true false).isAssuredOfSalvation = true ∧
     (particularOutcomeOf true false).eventualFinalState ≠
       (particularOutcomeOf false false).eventualFinalState) ∧
    (B.states.christCreatorEntity ≠ B.states.martyrCreatureEntity ∧
     SaintsHonorMode.divineWorshipOfChristSon ≠ .fraternalDevotionToMartyrs ∧
     ¬ B.states.honorModeDistinguished .divineWorshipOfChristSon B.states.martyrCreatureEntity) := by
  have hpur := purgatory_assured_of_salvation_distinct_from_hell
  have hw := B.states.worshipAndMartyrLoveEssentiallySeparated
  refine ⟨⟨(by intro h; cases h), (by intro h; cases h), rfl, rfl, hpur.2.1, hpur.2.2.2⟩,
    ⟨analogical_separates_creator_and_creature B.states.analogical hw.1 hw.2.1,
     (by intro h; cases h),
     hw.2.2.2.2.2.1 B.states.martyrCreatureEntity hw.2.1⟩⟩

/--
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
Deontic stewardship and moral solidarity theorem (`CCC 952..953`):
generous stewardship and charitable acts evaluate objectively `.morallyGood`, whereas
selfish hoarding and sin harming communion evaluate `.morallyEvil`.
-/
theorem communion_stewardship_and_charity_sin_asymmetry
    (B : CommunionOfSaintsBodyDoctrine) :
    B.solidarity.stewardshipHelpAct.evaluateObjective = .morallyGood ∧
    B.solidarity.charitableSolidarityAct.evaluateObjective = .morallyGood ∧
    B.solidarity.selfishHoardingAct.evaluateObjective = .morallyEvil ∧
    B.solidarity.committingSinAct.evaluateObjective = .morallyEvil ∧
    B.solidarity.charitableSolidarityAct ≠ B.solidarity.committingSinAct := by
  have hst := B.solidarity.christianStewardHoldsGoodsForCommonAid
  have hch := B.solidarity.charityAndSinSolidarityAsymmetry
  have hev1 := intrinsic_evil_object_never_good B.solidarity.selfishHoardingAct hst.2.2.2.1 hst.2.2.2.2
  have hev2 := intrinsic_evil_object_never_good B.solidarity.committingSinAct hch.2.2.2.2.2.1 hch.2.2.2.2.2.2
  refine ⟨hst.2.2.1, hch.2.2.2.2.1, hev1, hev2, ?_⟩
  intro heq
  rw [heq, hev2] at hch
  cases hch.2.2.2.2.1

/-! ## Section 5: *In Brief* Targets (`B29: 960..962`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
*In Brief* `CCC 960` (`B29`, secondary `R2_SACRAMENTAL`): the Church as saintly communion
refers primarily to sacred gifts (`sancta`), preeminently the Eucharist, representing
and effecting the one-body unity of believers.
-/
structure InBrief960 (B : CommunionOfSaintsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY -/
  sanctaEucharistRepresentsAndBringsUnity :
    B.goods.ecclesial.isCanonical = true ∧
    B.goods.faithfulFormOneBodyUnderChristHead = true ∧
    B.states.eucharistCfg.sacrament = .eucharist ∧
    B.states.eucharistCfg.isValid = true ∧
    B.lg3EucharistRepresentsAndBringsUnity

/--
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
*In Brief* `CCC 961` (`B29`): saintly communion also designates holy persons (`sancti`)
united in the crucified Redeemer who gave himself universally, making each act and trial
redound to communal benefit.
-/
structure InBrief961 (B : CommunionOfSaintsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY -/
  sanctiChristDiedForAllUniversalFruit :
    B.goods.sanctiHolyPersonsGrowAndShareKoinonia = true ∧
    B.solidarity.leastCharitableActProfitsAllLivingAndDead = true ∧
    B.christDiedForAllAndSufferingBearsFruitForAll

/--
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
*In Brief* `CCC 962` (`B29`, secondary `R4_PASTORAL`): creedal profession (`CPG § 30`)
that pilgrims, purifying dead, and heavenly blessed form one Church in which God's
merciful love and the saints attend constantly to prayer.
-/
structure InBrief962 (B : CommunionOfSaintsBodyDoctrine) : Prop where
  /-- @provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY -/
  threeStatesOneChurchAndMercifulAttentionToPrayer :
    B.states.churchStateActive .earthlyPilgrims ∧
    B.states.churchStateActive .deceasedBeingPurified ∧
    B.states.churchStateActive .blessedInHeavenlyGlory ∧
    B.states.heavenlySaintsIntercedeViaOneMediatorChrist = true ∧
    B.cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_29` (`B29`: `CCC 960..962`).
-/
structure CommunionOfSaintsInBrief (B : CommunionOfSaintsBodyDoctrine) : Prop where
  ib960 : InBrief960 B
  ib961 : InBrief961 B
  ib962 : InBrief962 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under Anti-Smoothing -/

/--
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Bridge `960`: supplies the explicit `LG 3` sacramental dual-efficacy formula ("both
represented and brought about" by the Eucharist), extending `950`'s causal assertion.
-/
structure Bridge960_LG3EucharistSignAndCause
    (B : CommunionOfSaintsBodyDoctrine) : Prop where
  eucharistEffectToLG3SignAndCause :
    B.goods.faithfulFormOneBodyUnderChristHead = true →
    B.states.eucharistCfg.isValid = true →
    B.lg3EucharistRepresentsAndBringsUnity

/--
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
Bridge `961`: supplies Christ's universal atonement (`2 Cor 5:15`) and extends `953`'s
charity-act profitability to all doing and suffering in Christ.
-/
structure Bridge961_ChristDiedForAllSufferingFruit
    (B : CommunionOfSaintsBodyDoctrine) : Prop where
  charitySolidarityToUniversalSufferingFruit :
    B.goods.sanctiHolyPersonsGrowAndShareKoinonia = true →
    B.solidarity.leastCharitableActProfitsAllLivingAndDead = true →
    B.christDiedForAllAndSufferingBearsFruitForAll

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Bridge `962`: supplies Paul VI `CPG § 30`'s explicit attestation that God's merciful love
alongside the saints attends unceasingly to prayers across the one threefold Church.
-/
structure Bridge962_CPG30MercifulAttentionToPrayer
    (B : CommunionOfSaintsBodyDoctrine) : Prop where
  threeStatesAndIntercessionToCPG30 :
    B.states.churchStateActive .earthlyPilgrims →
    B.states.churchStateActive .deceasedBeingPurified →
    B.states.churchStateActive .blessedInHeavenlyGlory →
    B.states.heavenlySaintsIntercedeViaOneMediatorChrist = true →
    B.cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for `inBriefBlock_29` (`960..962`).
-/
structure CommunionOfSaintsInBriefBridges
    (B : CommunionOfSaintsBodyDoctrine) : Prop where
  b960 : Bridge960_LG3EucharistSignAndCause B
  b961 : Bridge961_ChristDiedForAllSufferingFruit B
  b962 : Bridge962_CPG30MercifulAttentionToPrayer B

/-! ### Direct Body Cores & Bridge-Parameterized *In Brief* Entailments -/

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Direct Body core of `CCC 960` (zero external bridges): canonical ecclesial communion,
one-body membership under Christ, and valid Eucharist (`946..948, 950`).
-/
theorem body_directly_entails_inBrief960_core (B : CommunionOfSaintsBodyDoctrine) :
    B.goods.ecclesial.isCanonical = true ∧
    B.goods.faithfulFormOneBodyUnderChristHead = true ∧
    B.states.eucharistCfg.sacrament = .eucharist ∧
    B.states.eucharistCfg.isValid = true :=
  ⟨B.goods.communionOfSaintsIsTheChurch.1,
   B.bodyFlagsHold.1,
   B.states.eucharistPrimarilyEffectsCommunion.1,
   B.states.eucharistPrimarilyEffectsCommunion.2.1⟩

/--
@provenance ccc_id=947 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
Full entailment of `CCC 960` isolating `Bridge960_LG3EucharistSignAndCause`.
-/
theorem body_entails_inBrief960 (B : CommunionOfSaintsBodyDoctrine)
    (hbr : Bridge960_LG3EucharistSignAndCause B) :
    InBrief960 B :=
  have hc := body_directly_entails_inBrief960_core B
  { sanctaEucharistRepresentsAndBringsUnity :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.eucharistEffectToLG3SignAndCause hc.2.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=948 span=0..498 register=R1_ONTOLOGY
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
Direct Body core of `CCC 961` (zero external bridges): holy persons in `koinonia` and
universal profitability of charitable acts (`948, 953`).
-/
theorem body_directly_entails_inBrief961_core (B : CommunionOfSaintsBodyDoctrine) :
    B.goods.sanctiHolyPersonsGrowAndShareKoinonia = true ∧
    B.solidarity.leastCharitableActProfitsAllLivingAndDead = true :=
  ⟨B.bodyFlagsHold.2.2.2.1,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=953 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
Full entailment of `CCC 961` isolating `Bridge961_ChristDiedForAllSufferingFruit`.
-/
theorem body_entails_inBrief961 (B : CommunionOfSaintsBodyDoctrine)
    (hbr : Bridge961_ChristDiedForAllSufferingFruit B) :
    InBrief961 B :=
  have hc := body_directly_entails_inBrief961_core B
  { sanctiChristDiedForAllUniversalFruit :=
      ⟨hc.1, hc.2, hbr.charitySolidarityToUniversalSufferingFruit hc.1 hc.2⟩ }

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Direct Body core of `CCC 962` (zero external bridges): all three Church states united
plus heavenly saints' intercession (`954, 956`).
-/
theorem body_directly_entails_inBrief962_core (B : CommunionOfSaintsBodyDoctrine) :
    B.states.churchStateActive .earthlyPilgrims ∧
    B.states.churchStateActive .deceasedBeingPurified ∧
    B.states.churchStateActive .blessedInHeavenlyGlory ∧
    B.states.heavenlySaintsIntercedeViaOneMediatorChrist = true :=
  ⟨B.states.allThreeChurchStatesUnitedInOneChurch .earthlyPilgrims,
   B.states.allThreeChurchStatesUnitedInOneChurch .deceasedBeingPurified,
   B.states.allThreeChurchStatesUnitedInOneChurch .blessedInHeavenlyGlory,
   B.bodyFlagsHold.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Full entailment of `CCC 962` isolating `Bridge962_CPG30MercifulAttentionToPrayer`.
-/
theorem body_entails_inBrief962 (B : CommunionOfSaintsBodyDoctrine)
    (hbr : Bridge962_CPG30MercifulAttentionToPrayer B) :
    InBrief962 B :=
  have hc := body_directly_entails_inBrief962_core B
  { threeStatesOneChurchAndMercifulAttentionToPrayer :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.threeStatesAndIntercessionToCPG30 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Master entailment theorem deriving `CommunionOfSaintsInBrief B` (`B29: 960..962`) from
`CommunionOfSaintsBodyDoctrine` plus explicit unassumed bridge hypotheses.
-/
theorem body_entails_communionOfSaints_inBrief (B : CommunionOfSaintsBodyDoctrine)
    (hbr : CommunionOfSaintsInBriefBridges B) :
    CommunionOfSaintsInBrief B :=
  { ib960 := body_entails_inBrief960 B hbr.b960
    ib961 := body_entails_inBrief961 B hbr.b961
    ib962 := body_entails_inBrief962 B hbr.b962 }

/-! ## Section 6: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessSaintsEntity where
  | christRedeemerCreator
  | martyrWitnessCreature
  | earthlyPilgrimCreature
  deriving DecidableEq, Repr, BEq

private def witnessSaintsAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessSaintsEntity
  isCreator := fun e => e = .christRedeemerCreator
  isCreature := fun e => e = .martyrWitnessCreature ∨ e = .earthlyPilgrimCreature
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .christRedeemerCreator
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

private def witnessSaintsTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def witnessSaintsEcclesial : EcclesialCommunion where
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

private def witnessSaintsEschatology : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def mkSaintsSacramentCfg (k : SacramentKind) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .holyOrders => .bishop
    | _ => .priest
  let signStr : String :=
    match k with
    | .baptism => "water"
    | .eucharist => "breadAndWine"
    | _ => "sacramentalSign"
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := signStr }
    form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
    minister :=
      { role := role
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "ecclesialCommunionSacrament"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true }
        toDoWhatChurchDoes := true }
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

private def mkSaintsGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkSaintsEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := false
      culpableNegligence := true
      followsJudgmentInGoodFaith := false }
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=950 span=0..570 register=R2_SACRAMENTAL
@provenance ccc_id=952 span=0..292 register=R3_DEONTIC
@provenance ccc_id=954 span=0..643 register=R1_ONTOLOGY
@provenance ccc_id=956 span=0..561 register=R4_PASTORAL
@provenance ccc_id=957 span=0..722 register=R4_PASTORAL
@provenance ccc_id=958 span=0..515 register=R2_SACRAMENTAL
Constructive inhabited model witness for `CommunionOfSaintsBodyDoctrine` with multi-element
carriers (`|Entity| = 3`, `|Community| = 2`, `|SpiritualGoodsSharingDomain| = 5`,
`|ChurchEschatologicalState| = 3`, `|SacramentKind| = 7`, `|SaintsHonorMode| = 2`),
satisfying all Body assertions (`CCC 946..959`) while setting all three unassumed
*In Brief* bridge slots (`960, 961, 962`) strictly to `False`.
-/
def canonicalCommunionOfSaintsWitness : CommunionOfSaintsBodyDoctrine where
  goods :=
    { ecclesial := witnessSaintsEcclesial
      trinity := witnessSaintsTrinity
      eucharistCfg := mkSaintsSacramentCfg .eucharist
      apostolicLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      goodsDomainHeld := fun _ => True
      communionOfSaintsIsTheChurch := ⟨rfl, rfl⟩
      faithfulFormOneBodyUnderChristHead := true
      christRichesCommunicatedViaSacraments := true
      oneSpiritGovernsCommonTreasury := true
      sanctaHolyGiftsEucharisticKoinonia := ⟨rfl, rfl, rfl, rfl⟩
      sanctiHolyPersonsGrowAndShareKoinonia := true
      jerusalemApostolicTeachingBreakingBreadPrayers := true
      faithTreasureEnrichedBySharing := ⟨rfl, rfl, rfl⟩
      spiritDistributesCharismsForCommonGood := true
      allFiveGoodsDomainsActive := fun _ => trivial }
  states :=
    { baptismCfg := mkSaintsSacramentCfg .baptism
      eucharistCfg := mkSaintsSacramentCfg .eucharist
      sacramentalLinkCfg := mkSaintsSacramentCfg
      eschatology := witnessSaintsEschatology
      analogical := witnessSaintsAnalogical
      christCreatorEntity := .christRedeemerCreator
      martyrCreatureEntity := .martyrWitnessCreature
      pilgrimCreatureEntity := .earthlyPilgrimCreature
      churchStateActive := fun _ => True
      honorModeDistinguished := fun m e =>
        match m with
        | .divineWorshipOfChristSon => e = .christRedeemerCreator
        | .fraternalDevotionToMartyrs => e = .martyrWitnessCreature
      allSacramentsUniteFaithfulToChristAndEachOther := fun k => by
        cases k <;> exact ⟨rfl, rfl, rfl⟩
      baptismIsEntryGateToChurch := ⟨rfl, rfl, rfl, rfl⟩
      eucharistPrimarilyEffectsCommunion := ⟨rfl, rfl, rfl, rfl⟩
      allThreeChurchStatesUnitedInOneChurch := fun _ => trivial
      varyingDegreesShareSameCharityAndPraise := true
      parousiaEndsDeathAndSubjectsAll := ⟨rfl, rfl, rfl⟩
      unbrokenUnionReinforcedByGoodsExchange := true
      heavenlySaintsIntercedeViaOneMediatorChrist := true
      worshipAndMartyrLoveEssentiallySeparated :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, (by intro h; cases h), rfl,
         (fun e he hwor => by
           rcases he with h1 | h2
           · rw [h1] at hwor; cases hwor
           · rw [h2] at hwor; cases hwor),
         rfl⟩
      devotionToSaintsJoinsToFountainChrist := true
      lexOrandiSuffragesHelpPurifiedDead := true
      suffragesRenderDeceasedIntercessionEffective := true
      oneFamilyPraisingTrinityFulfillsVocation := true }
  solidarity :=
    { stewardFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      charityLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      stewardshipHelpAct :=
        mkSaintsGoodAct "generousAidToNeedyNeighbor" "commonStewardshipCharity" "ecclesialAid"
      selfishHoardingAct :=
        mkSaintsEvilAct "selfishHoardingAgainstNeedy" "refusalOfStewardship" "withholdingAid"
      charitableSolidarityAct :=
        mkSaintsGoodAct "humbleCharityForWholeBody" "edifyLivingAndDead" "communionSolidarity"
      committingSinAct :=
        mkSaintsEvilAct "deliberateSinWoundingBody" "selfCenteredDivision" "communionBreach"
      christianStewardHoldsGoodsForCommonAid := ⟨rfl, rfl, rfl, rfl, rfl⟩
      charityAndSinSolidarityAsymmetry := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      leastCharitableActProfitsAllLivingAndDead := true
      everySinHarmsCommunion := true }
  pastoralAnchors := communionPastoralAnchors
  lg3EucharistRepresentsAndBringsUnity := False
  christDiedForAllAndSufferingBearsFruitForAll := False
  cpg30MercifulLoveOfGodAndSaintsAttentiveToPrayers := False
  pastoralIdsExact := rfl
  bodyFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=946 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=960 span=0..233 register=R1_ONTOLOGY
@provenance ccc_id=961 span=0..193 register=R1_ONTOLOGY
@provenance ccc_id=962 span=0..323 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalCommunionOfSaintsWitness`:
1. Multi-element domain distinctness across Creator/Martyr/Pilgrim entities, Ecclesial
   communities, Church states, Baptism vs. Eucharist, and `MoralAct` objects;
2. Direct Body cores (`960_core, 961_core, 962_core`) hold constructively with zero bridges;
3. Bridge-dependent *In Brief* propositions (`InBrief960, InBrief961, InBrief962`)
   strictly fail without their explicit unassumed bridge hypotheses.
-/
theorem canonicalCommunionOfSaintsWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalCommunionOfSaintsWitness.states.analogical.Entity, e1 ≠ e2) ∧
    (canonicalCommunionOfSaintsWitness.goods.ecclesial.catholicChurch ≠
      canonicalCommunionOfSaintsWitness.goods.ecclesial.separatedCommunity) ∧
    (ChurchEschatologicalState.earthlyPilgrims ≠ .deceasedBeingPurified) ∧
    (canonicalCommunionOfSaintsWitness.solidarity.charitableSolidarityAct ≠
      canonicalCommunionOfSaintsWitness.solidarity.committingSinAct) ∧
    (canonicalCommunionOfSaintsWitness.goods.ecclesial.isCanonical = true ∧
      canonicalCommunionOfSaintsWitness.states.eucharistCfg.isValid = true) ∧
    (canonicalCommunionOfSaintsWitness.goods.sanctiHolyPersonsGrowAndShareKoinonia = true ∧
      canonicalCommunionOfSaintsWitness.solidarity.leastCharitableActProfitsAllLivingAndDead = true) ∧
    (canonicalCommunionOfSaintsWitness.states.churchStateActive .earthlyPilgrims ∧
      canonicalCommunionOfSaintsWitness.states.heavenlySaintsIntercedeViaOneMediatorChrist = true) ∧
    ¬ InBrief960 canonicalCommunionOfSaintsWitness ∧
    ¬ InBrief961 canonicalCommunionOfSaintsWitness ∧
    ¬ InBrief962 canonicalCommunionOfSaintsWitness := by
  have hec := communion_ecclesial_and_sacramental_ex_opere_operato
    canonicalCommunionOfSaintsWitness false
  have hw := communion_three_states_purgatory_and_worship_boundary
    canonicalCommunionOfSaintsWitness
  have hdeo := communion_stewardship_and_charity_sin_asymmetry
    canonicalCommunionOfSaintsWitness
  have hc60 := body_directly_entails_inBrief960_core canonicalCommunionOfSaintsWitness
  have hc61 := body_directly_entails_inBrief961_core canonicalCommunionOfSaintsWitness
  have hc62 := body_directly_entails_inBrief962_core canonicalCommunionOfSaintsWitness
  refine ⟨⟨WitnessSaintsEntity.christRedeemerCreator,
      WitnessSaintsEntity.martyrWitnessCreature, hw.2.1⟩,
    hec.1.1, hw.1.1, hdeo.2.2.2.2,
    ⟨hc60.1, hc60.2.2.2⟩,
    ⟨hc61.1, hc61.2⟩,
    ⟨hc62.1, hc62.2.2.2⟩,
    ?_, ?_, ?_⟩
  · intro h60; exact h60.sanctaEucharistRepresentsAndBringsUnity.2.2.2.2
  · intro h61; exact h61.sanctiChristDiedForAllUniversalFruit.2.2
  · intro h62; exact h62.threeStatesOneChurchAndMercifulAttentionToPrayer.2.2.2.2

end FormalCCC.BlindA.Pillar1.CommunionOfSaints
