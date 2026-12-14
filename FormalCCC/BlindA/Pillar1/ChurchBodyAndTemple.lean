import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of `P1_25_ChurchBodyAndTemple`
(`CCC 781..810`):
- Tier 1 cluster (`30/30` paragraphs: `26 R1_ONTOLOGY`, `1 R2_SACRAMENTAL` [`784`],
  `3 R3_DEONTIC` [`786, 800, 801`], `0 R4_PASTORAL`; secondary registers:
  `3 R1_ONTOLOGY` [`784, 786, 800`], `7 R2_SACRAMENTAL` [`782, 787, 790, 798, 801, 804, 805`],
  `3 R3_DEONTIC` [`782, 783, 791`], and `3 R4_PASTORAL` [`793, 794, 795`]), aligned with
  `inBriefBlock_26` (`B26`: `bodyIds = 781..801`, `inBriefIds = 802..810`).
- Explicit proof of zero primary `R4_PASTORAL` anchors (`∀ pa : PastoralAnchor,
  pa.node ∈ churchBodyAndTempleNodes → False`) alongside full structural and
  register-count proofs.
- Substantive formalization of all `30/30` paragraphs leveraging `Kernel.Core`
  (`GraceGift`, `SupernaturalLife`, `HumanFreedom`, `ConscienceJudgment`),
  `Kernel.Ontology` (`TrinitarianOntology`, `AnalogicalPredicationSystem`),
  `Kernel.CreedExt` (`HypostaticUnion`, `EcclesialCommunion`, `EschatologicalJudgment`),
  `Kernel.Sacramental` (*ex opere operato* Baptismal character & Eucharist), and
  `Kernel.Deontic` (`MoralAct` triads):
  1. People of God (`781..786`): universal divine call, Israelite covenant figure,
     seven distinguishing marks, participation in Christ's triune priestly/prophetic/kingly
     offices, `R2_SACRAMENTAL` baptismal priesthood (`784`), *sensus fidei* (`785`), and
     `R3_DEONTIC` royal service to the poor and interior self-mastery (`786`);
  2. Body of Christ (`787..796`): vine/Eucharistic abiding, Pentecostal mystical
     incorporation, threefold structural facets, Baptism/Eucharist union, diversity
     transcending human divisions, preeminent Headship, Paschal conformity, *Christus totus*,
     and non-collapsing personal distinction of Bridegroom and Bride (`796`);
  3. Temple of the Holy Spirit (`797..801`): Spirit as soul of Mystical Body, sixfold
     vital operations, charisms ordered to ecclesial building-up, `R3_DEONTIC` charity
     rule (`800`), and mandatory pastoral discernment/submission (`801`).
- *In Brief* entailment analysis (`B26: 802..810`): direct zero-bridge entailments for
  `803` and `809`, alongside direct Body cores and explicit unassumed `Prop` bridges
  for `802, 804..808, 810`.

Epistemically isolated Track A module.
-/

namespace FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Metadata, All 30 Structural Nodes & Register Checks (`CCC 781..810`) -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
Cluster descriptor for `P1_25_ChurchBodyAndTemple` (`CCC 781..810`, Tier 1).
-/
def clusterRef_P1_25 : ClusterRef :=
  { clusterId := "P1_25_ChurchBodyAndTemple"
    pillar := 1
    startId := 781
    endId := 810
    dominantRegister := .R1_ONTOLOGY }

private theorem hLen15 : p1Chunk15.length = 50 := p1Chunk15_len
private theorem hLen16 : p1Chunk16.length = 50 := p1Chunk16_len

private theorem mem_chunk15_valid {idx : Nat} (h : idx < p1Chunk15.length) :
    nodeValid (p1Chunk15[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk15_valid _ (List.getElem_mem h)

private theorem mem_chunk16_valid {idx : Nat} (h : idx < p1Chunk16.length) :
    nodeValid (p1Chunk16[idx]'h) = true :=
  List.all_eq_true.mp p1Chunk16_valid _ (List.getElem_mem h)

/-- @provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY -/
def node781 : ParagraphNode := p1Chunk15[30]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY -/
def node782 : ParagraphNode := p1Chunk15[31]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY -/
def node783 : ParagraphNode := p1Chunk15[32]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL -/
def node784 : ParagraphNode := p1Chunk15[33]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY -/
def node785 : ParagraphNode := p1Chunk15[34]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=786 span=0..1138 register=R3_DEONTIC -/
def node786 : ParagraphNode := p1Chunk15[35]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY -/
def node787 : ParagraphNode := p1Chunk15[36]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY -/
def node788 : ParagraphNode := p1Chunk15[37]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY -/
def node789 : ParagraphNode := p1Chunk15[38]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY -/
def node790 : ParagraphNode := p1Chunk15[39]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY -/
def node791 : ParagraphNode := p1Chunk15[40]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY -/
def node792 : ParagraphNode := p1Chunk15[41]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY -/
def node793 : ParagraphNode := p1Chunk15[42]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY -/
def node794 : ParagraphNode := p1Chunk15[43]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY -/
def node795 : ParagraphNode := p1Chunk15[44]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY -/
def node796 : ParagraphNode := p1Chunk15[45]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY -/
def node797 : ParagraphNode := p1Chunk15[46]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY -/
def node798 : ParagraphNode := p1Chunk15[47]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY -/
def node799 : ParagraphNode := p1Chunk15[48]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=800 span=0..433 register=R3_DEONTIC -/
def node800 : ParagraphNode := p1Chunk15[49]'(by rw [hLen15]; omega)
/-- @provenance ccc_id=801 span=0..350 register=R3_DEONTIC -/
def node801 : ParagraphNode := p1Chunk16[0]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY -/
def node802 : ParagraphNode := p1Chunk16[1]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY -/
def node803 : ParagraphNode := p1Chunk16[2]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY -/
def node804 : ParagraphNode := p1Chunk16[3]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY -/
def node805 : ParagraphNode := p1Chunk16[4]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY -/
def node806 : ParagraphNode := p1Chunk16[5]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY -/
def node807 : ParagraphNode := p1Chunk16[6]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
def node808 : ParagraphNode := p1Chunk16[7]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY -/
def node809 : ParagraphNode := p1Chunk16[8]'(by rw [hLen16]; omega)
/-- @provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY -/
def node810 : ParagraphNode := p1Chunk16[9]'(by rw [hLen16]; omega)

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Ordered sequence of `inBriefBlock_26` (`B26`) Body nodes (`CCC 781..801`, `21` nodes).
-/
def b26BodyNodes : List ParagraphNode :=
  [node781, node782, node783, node784, node785, node786, node787, node788, node789,
   node790, node791, node792, node793, node794, node795, node796, node797, node798,
   node799, node800, node801]

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Ordered sequence of `inBriefBlock_26` (`B26`) *In Brief* nodes (`CCC 802..810`, `9` nodes).
-/
def b26InBriefNodes : List ParagraphNode :=
  [node802, node803, node804, node805, node806, node807, node808, node809, node810]

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Complete ordered list of all `30` structural nodes (`CCC 781..810`) in `P1_25_ChurchBodyAndTemple`.
-/
def churchBodyAndTempleNodes : List ParagraphNode :=
  b26BodyNodes ++ b26InBriefNodes

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Verification that `clusterRef_P1_25`, `inBriefBlock_26` (`B26`), and all `30` nodes align
cleanly: `26 R1_ONTOLOGY`, `1 R2_SACRAMENTAL` (`784`), `3 R3_DEONTIC` (`786, 800, 801`),
`0 R4_PASTORAL` primary nodes, plus exact secondary register counts (`3 R1_ONTOLOGY`,
`7 R2_SACRAMENTAL`, `3 R3_DEONTIC`, `3 R4_PASTORAL`).
-/
theorem clusterAndBlock_B26_consistent :
    clusterRef_P1_25.isValid = true ∧
    blockValid inBriefBlock_26 = true ∧
    churchBodyAndTempleNodes.length = 30 ∧
    b26BodyNodes.map (·.cccId) = inBriefBlock_26.bodyIds ∧
    b26InBriefNodes.map (·.cccId) = inBriefBlock_26.inBriefIds ∧
    churchBodyAndTempleNodes.map (·.cccId) = inBriefBlock_26.bodyIds ++ inBriefBlock_26.inBriefIds ∧
    inBriefBlock_26.bodyIds =
      [781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793,
       794, 795, 796, 797, 798, 799, 800, 801] ∧
    inBriefBlock_26.inBriefIds = [802, 803, 804, 805, 806, 807, 808, 809, 810] ∧
    churchBodyAndTempleNodes.all nodeValid = true ∧
    churchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 26 ∧
    churchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 1 ∧
    churchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 3 ∧
    churchBodyAndTempleNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    node784.primaryRegister = .R2_SACRAMENTAL ∧
    node786.primaryRegister = .R3_DEONTIC ∧
    node800.primaryRegister = .R3_DEONTIC ∧
    node801.primaryRegister = .R3_DEONTIC ∧
    churchBodyAndTempleNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 3 ∧
    churchBodyAndTempleNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 7 ∧
    churchBodyAndTempleNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 3 ∧
    churchBodyAndTempleNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 3 ∧
    node782.secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    node784.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node786.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node800.secondaryRegisters = [.R1_ONTOLOGY] ∧
    node801.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node804.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node805.secondaryRegisters = [.R2_SACRAMENTAL] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [churchBodyAndTempleNodes, b26BodyNodes, b26InBriefNodes,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    node781, node782, node783, node784, node785, node786, node787, node788,
    node789, node790, node791, node792, node793, node794, node795, node796,
    node797, node798, node799, node800, node801, node802, node803, node804,
    node805, node806, node807, node808, node809, node810,
    mem_chunk15_valid, mem_chunk16_valid, Bool.and_self]

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Explicit proof that zero primary `R4_PASTORAL` anchors inhabit `P1_25_ChurchBodyAndTemple`:
any `Kernel.PastoralAnchor` pointing into `churchBodyAndTempleNodes` yields `False`.
-/
theorem no_pastoral_anchors_in_churchBodyAndTemple :
    ∀ pa : PastoralAnchor, pa.node ∈ churchBodyAndTempleNodes → False := by
  intro pa hmem
  have hno :
      churchBodyAndTempleNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := rfl
  have hchk := List.all_eq_true.mp hno pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/-! ## Section 1: Doctrinal Taxonomies (`CCC 782..789, 798`) -/

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
Seven defining marks distinguishing the New Covenant People of God from every purely
ethnic, cultural, or political grouping (`CCC 782`).
-/
inductive PeopleOfGodMark where
  | godsOwnAcquiredPeople
  | entryByFaithAndBaptismRebirth
  | messianicHeadAndSpiritAnointing
  | dignityAndFreedomOfAdoptedSons
  | newCommandmentLawOfSpiritLove
  | saltLightMissionForUniversalUnity
  | kingdomOfGodDestinyToPerfection
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
Christ's threefold messianic office shared by the entire People of God (`CCC 783..786`).
-/
inductive MessianicOffice where
  | priestlyOffice
  | propheticOffice
  | royalOffice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
Three structural dimensions of the Church as Body of Christ (`CCC 789`):
member unity in diversity, Christological Headship, and nuptial Bride relation.
-/
inductive BodyOfChristAspect where
  | unityAndDiversityOfMembers
  | christHeadOfBody
  | churchBrideOfChrist
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
Six vital ecclesial operations through which the Holy Spirit builds up Christ's Body (`CCC 798`).
-/
inductive SpiritOperationKind where
  | godsWordBuildingUp
  | baptismFormingBody
  | sacramentsGrowthAndHealing
  | graceOfApostlesFirstPlace
  | virtuesForGoodAction
  | specialGracesCharisms
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: Substantive Body Doctrine (`CCC 781..801`) -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
The Church as People of God (`CCC 781..786`): universal call and Israelite covenant
preparation (`781`), seven distinguishing marks (`782`), triune office participation (`783`),
`R2_SACRAMENTAL` baptismal priesthood (`784`), prophetic *sensus fidei* (`785`), and
`R3_DEONTIC` royal service to the poor and interior self-governance (`786`).
-/
structure PeopleOfGodAndTriuneOffices where
  baptismCfg : SacramentalConfig
  filialDignityFreedom : HumanFreedom
  filialSupernaturalLife : SupernaturalLife
  eschatology : EschatologicalJudgment
  royalServiceAct : MoralAct
  selfIndulgentNeglectAct : MoralAct
  markHolds : PeopleOfGodMark → Prop
  officeParticipated : MessianicOffice → Prop
  /-- @provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY -/
  universalAcceptableFearAndRightAction : Bool
  savedAsOrderedPeopleNotIsolatedIndividuals : Bool
  israelCovenantPreparesSpiritNewCovenant : Bool
  /-- @provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY -/
  allSevenMarksHold : ∀ m : PeopleOfGodMark, markHolds m
  godPropertyOfNoSingleNation : Bool
  entryViaFaithAndValidBaptism :
    baptismCfg.sacrament = .baptism ∧
    baptismCfg.isValid = true ∧
    baptismCfg.isLicit = true ∧
    baptismCfg.isFruitful = true
  filialFreedomAndNewLawOfSpirit :
    filialDignityFreedom.isAuthenticExercise = true ∧
    filialSupernaturalLife.isActive = true ∧
    filialSupernaturalLife.adoptedFilialStatus = true ∧
    eschatology.isCanonical = true
  /-- @provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY -/
  allThreeOfficesParticipated : ∀ o : MessianicOffice, officeParticipated o
  missionAndServiceResponsibilitiesFlow : Bool
  /-- @provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL -/
  commonRoyalPriesthoodByBaptismalCharacter :
    (evaluateSacrament baptismCfg).character.imprintsCharacter = true ∧
    (evaluateSacrament baptismCfg).character.indelible = true ∧
    (evaluateSacrament baptismCfg).character.nonRepeatable = true
  consecratedSpiritualHouseDistinctFromMinisterial : Bool
  /-- @provenance ccc_id=785 span=0..342 register=R1_ONTOLOGY -/
  propheticSensusFideiLayAndClergyAdhesion : Bool
  witnessesAndDeepensFaithInWorld : Bool
  /-- @provenance ccc_id=786 span=0..1138 register=R3_DEONTIC -/
  christKingshipExercisedByCrossResurrectionService : Bool
  toReignIsToServePoorAndGovernBody :
    royalServiceAct.isDeliberate = true ∧
    royalServiceAct.isIntegralGood = true ∧
    royalServiceAct.evaluateObjective = .morallyGood ∧
    royalServiceAct.conscience.followsJudgmentInGoodFaith = true ∧
    selfIndulgentNeglectAct.isDeliberate = true ∧
    selfIndulgentNeglectAct.object.isIntrinsicallyDisordered = true

/--
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
The Church as Body of Christ (`CCC 787..796`): vine and Eucharistic communion (`787`),
Pentecostal mystical incorporation (`788`), threefold Body framework (`789`),
Baptismal/Eucharistic union with Christ's Passion and glory (`790`), diversity overcoming
human divisions (`791`), Headship preeminence (`792`), Paschal conformity and growth gifts
(`793..794`), *Christus totus* (`795`), and personal distinction within Bridegroom-Bride
covenant (`796`, using `AnalogicalPredicationSystem`, `HypostaticUnion`, `EcclesialCommunion`).
-/
structure BodyOfChristCommunionAndBride where
  christology : HypostaticUnion
  ecclesial : EcclesialCommunion
  analogical : AnalogicalPredicationSystem
  eucharistCfg : SacramentalConfig
  fraternalSolidarityAct : MoralAct
  christBridegroomEntity : analogical.Entity
  churchBrideEntity : analogical.Entity
  faithfulMemberEntity : analogical.Entity
  aspectActive : BodyOfChristAspect → Prop
  /-- @provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY -/
  vineBranchesAndEucharisticAbiding : Bool
  associatesDisciplesWithMissionJoySuffering : Bool
  /-- @provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY -/
  ascensionPromiseAndSpiritIntensifyCommunion : Bool
  mysticallyConstitutesNationsAsHisBody : Bool
  /-- @provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY -/
  allThreeBodyAspectsActive : ∀ a : BodyOfChristAspect, aspectActive a
  /-- @provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY -/
  sacramentsUniteReallyWithPassionAndGlory :
    eucharistCfg.sacrament = .eucharist ∧
    eucharistCfg.isValid = true ∧
    eucharistCfg.isLicit = true ∧
    eucharistCfg.isFruitful = true
  /-- @provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY -/
  unityPreservesDiversityAndTriumphsOverDivisions :
    ecclesial.isCanonical = true ∧
    fraternalSolidarityAct.isDeliberate = true ∧
    fraternalSolidarityAct.isIntegralGood = true ∧
    fraternalSolidarityAct.evaluateObjective = .morallyGood
  /-- @provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY -/
  christPreeminentHeadOfCreationAndChurch :
    christology.isCanonical = true ∧
    christology.actsAttributedToSonPerson = true
  /-- @provenance ccc_id=793 span=0..301 register=R1_ONTOLOGY -/
  membersConformToChristSufferingAndGlory : Bool
  /-- @provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY -/
  christProvidesGrowthGiftsWithinBody : Bool
  /-- @provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY -/
  christusTotusHeadAndMembersOneMysticalPerson : Bool
  /-- @provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY -/
  unityImpliesPersonalDistinctionBridegroomAndBride :
    analogical.isCreator christBridegroomEntity ∧
    analogical.isCreature churchBrideEntity ∧
    analogical.isCreature faithfulMemberEntity ∧
    analogical.analogicallyGood christBridegroomEntity ∧
    churchBrideEntity ≠ faithfulMemberEntity
  everlastingCovenantExPersonaCapitisEtCorporis : Bool

/--
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
The Church as Temple of the Holy Spirit (`CCC 797..801`): Spirit as soul of Mystical
Body (`797`), six vital operations (`798`), charisms ordered to common edification (`799`),
`R3_DEONTIC` charity criterion (`800`), and non-exempt pastoral discernment (`801`).
-/
structure TempleOfHolySpiritAndCharisms where
  ecclesial : EcclesialCommunion
  charitableSubmittedCharismAct : MoralAct
  nonCharitableCharismAct : MoralAct
  unsubmittedCharismAct : MoralAct
  CharismClaim : Type
  isGenuineSpiritGift : CharismClaim → Prop
  conformsToCharityMeasure : CharismClaim → Prop
  submittedToChurchShepherds : CharismClaim → Prop
  orderedToCommonGood : CharismClaim → Prop
  spiritOperationActive : SpiritOperationKind → Prop
  /-- @provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY -/
  spiritIsSoulOfMysticalBodyAndLivingTemple :
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  whereChurchIsSpiritAndEveryGraceAre : Bool
  /-- @provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY -/
  allSixSpiritOperationsActive : ∀ op : SpiritOperationKind, spiritOperationActive op
  /-- @provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY -/
  charismsOrderedToChurchBuildingAndWorldNeeds : Bool
  /-- @provenance ccc_id=800 span=0..433 register=R3_DEONTIC -/
  charismsAcceptedWithGratitudeUnderCharityMeasure :
    charitableSubmittedCharismAct.isDeliberate = true ∧
    charitableSubmittedCharismAct.isIntegralGood = true ∧
    charitableSubmittedCharismAct.evaluateObjective = .morallyGood ∧
    nonCharitableCharismAct.isDeliberate = true ∧
    nonCharitableCharismAct.object.isIntrinsicallyDisordered = true
  unauthenticOrUncharitableFailsTrueMeasure :
    ∀ c : CharismClaim, orderedToCommonGood c → isGenuineSpiritGift c ∧ conformsToCharityMeasure c
  /-- @provenance ccc_id=801 span=0..350 register=R3_DEONTIC -/
  discernmentNecessaryNoneExemptFromShepherds :
    (∀ c : CharismClaim, orderedToCommonGood c → submittedToChurchShepherds c) ∧
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    ecclesial.foundation.petrinePrimacyAndSuccession = true
  unsubmittedCharismViolatesEcclesialOrder :
    unsubmittedCharismAct.isDeliberate = true ∧
    unsubmittedCharismAct.object.isIntrinsicallyDisordered = true
  shepherdsTestAllWithoutExtinguishingSpirit : Bool

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Complete Body doctrine for `P1_25_ChurchBodyAndTemple` (`CCC 781..801`), separating
Body-attested propositions strictly from unassumed `Prop` bridge slots required by
*In Brief* summaries (`802, 804..808, 810`).
-/
structure ChurchBodyAndTempleBodyDoctrine where
  peopleOfGod : PeopleOfGodAndTriuneOffices
  bodyOfChrist : BodyOfChristCommunionAndBride
  templeOfSpirit : TempleOfHolySpiritAndCharisms
  /-- Unassumed `Prop` bridge slots for *In Brief* extensions (`802, 804..808, 810`). -/
  titus2_14RedemptionFromAllIniquity : Prop
  lg13AndAg1UniversalFamilyCall : Prop
  eucharisticPreeminenceAboveAllSacraments : Prop
  solidarityWithPersecutedMembers : Prop
  prepositionalReciprocityForAndWithHer : Prop
  purifiedByBloodAndFruitfulMotherhood : Prop
  cyprianLg4TrinitarianUnityGrounding : Prop
  /-- Body boolean invariants for `CCC 781..786`. -/
  peopleFlagsHold :
    peopleOfGod.universalAcceptableFearAndRightAction = true ∧
    peopleOfGod.savedAsOrderedPeopleNotIsolatedIndividuals = true ∧
    peopleOfGod.israelCovenantPreparesSpiritNewCovenant = true ∧
    peopleOfGod.godPropertyOfNoSingleNation = true ∧
    peopleOfGod.missionAndServiceResponsibilitiesFlow = true ∧
    peopleOfGod.consecratedSpiritualHouseDistinctFromMinisterial = true ∧
    peopleOfGod.propheticSensusFideiLayAndClergyAdhesion = true ∧
    peopleOfGod.witnessesAndDeepensFaithInWorld = true ∧
    peopleOfGod.christKingshipExercisedByCrossResurrectionService = true
  /-- Body boolean invariants for `CCC 787..796`. -/
  bodyFlagsHold :
    bodyOfChrist.vineBranchesAndEucharisticAbiding = true ∧
    bodyOfChrist.associatesDisciplesWithMissionJoySuffering = true ∧
    bodyOfChrist.ascensionPromiseAndSpiritIntensifyCommunion = true ∧
    bodyOfChrist.mysticallyConstitutesNationsAsHisBody = true ∧
    bodyOfChrist.membersConformToChristSufferingAndGlory = true ∧
    bodyOfChrist.christProvidesGrowthGiftsWithinBody = true ∧
    bodyOfChrist.christusTotusHeadAndMembersOneMysticalPerson = true ∧
    bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true
  /-- Body boolean invariants for `CCC 797..801`. -/
  templeFlagsHold :
    templeOfSpirit.whereChurchIsSpiritAndEveryGraceAre = true ∧
    templeOfSpirit.charismsOrderedToChurchBuildingAndWorldNeeds = true ∧
    templeOfSpirit.shepherdsTestAllWithoutExtinguishingSpirit = true

/-! ## Section 3: Substantive Sacramental, Christological, Ecclesial & Deontic Theorems -/

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
Sacramental *ex opere operato* validity and deontic royal service (`CCC 782, 784, 786, 790`):
1. Both Baptism (`784`) and Eucharist (`790`) remain valid independently of minister
   holiness variation (`valid_independent_of_minister_holiness`), and valid Baptism
   imprints an indelible, non-repeatable spiritual character;
2. `Kernel.Sacramental` maintains strict separation (`valid_not_implies_licit` and
   `valid_not_implies_fruitful`);
3. Royal Christian service to the poor and interior self-mastery (`786`) evaluates
   `.morallyGood`, whereas self-indulgent neglect evaluates `.morallyEvil`.
-/
theorem baptismal_priesthood_sacramental_and_royal_deontic
    (B : ChurchBodyAndTempleBodyDoctrine) (g : Bool) :
    (({ B.peopleOfGod.baptismCfg with
        minister := { B.peopleOfGod.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ B.bodyOfChrist.eucharistCfg with
        minister := { B.bodyOfChrist.eucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     (evaluateSacrament B.peopleOfGod.baptismCfg).character.imprintsCharacter = true ∧
     (evaluateSacrament B.peopleOfGod.baptismCfg).character.indelible = true ∧
     (evaluateSacrament B.peopleOfGod.baptismCfg).character.nonRepeatable = true) ∧
    ((∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isLicit = false) ∧
     (∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isFruitful = false)) ∧
    (B.peopleOfGod.royalServiceAct.evaluateObjective = .morallyGood ∧
     B.peopleOfGod.selfIndulgentNeglectAct.evaluateObjective = .morallyEvil) := by
  have hb := B.peopleOfGod.entryViaFaithAndValidBaptism
  have he := B.bodyOfChrist.sacramentsUniteReallyWithPassionAndGlory
  have hvb := valid_independent_of_minister_holiness B.peopleOfGod.baptismCfg g
  have hve := valid_independent_of_minister_holiness B.bodyOfChrist.eucharistCfg g
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hb.1 hb.2.1
  have hroy := B.peopleOfGod.toReignIsToServePoorAndGovernBody
  have hev := intrinsic_evil_object_never_good B.peopleOfGod.selfIndulgentNeglectAct
    hroy.2.2.2.2.1 hroy.2.2.2.2.2
  refine ⟨⟨?_, ?_, hch.1, hch.2.1, hch.2.2⟩,
    ⟨valid_not_implies_licit, valid_not_implies_fruitful⟩, ⟨hroy.2.2.1, hev⟩⟩
  · rw [hvb, hb.2.1]
  · rw [hve, he.2.1]

/--
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
Mystical Body unity and Bridegroom-Bride personal distinction (`CCC 791..792, 795..796`):
1. `AnalogicalPredicationSystem` enforces `christBridegroomEntity ≠ churchBrideEntity`
   and `churchBrideEntity ≠ faithfulMemberEntity`, blocking pantheistic collapse of
   Bridegroom and Bride into a single 1-element entity domain;
2. `HypostaticUnion` preserves Christ's two unconfused natures and three distinct
   Trinitarian Hypostases (`father ≠ son ≠ holySpirit`);
3. `EcclesialCommunion` preserves *subsistit in* (`catholicChurch ≠ separatedCommunity`),
   all four creedal marks, and blocks relativism and rigorist exclusivism.
-/
theorem christus_totus_preserves_bridegroom_bride_distinction
    (B : ChurchBodyAndTempleBodyDoctrine) :
    (B.bodyOfChrist.christBridegroomEntity ≠ B.bodyOfChrist.churchBrideEntity ∧
     B.bodyOfChrist.churchBrideEntity ≠ B.bodyOfChrist.faithfulMemberEntity ∧
     ¬ (∀ x y : B.bodyOfChrist.analogical.Entity, x = y) ∧
     ¬ (∀ x : B.bodyOfChrist.analogical.Entity,
        B.bodyOfChrist.analogical.analogicallyGood x →
        B.bodyOfChrist.analogical.finiteSpatiotemporal x)) ∧
    (B.bodyOfChrist.christology.divineNature ≠ B.bodyOfChrist.christology.humanNature ∧
     B.bodyOfChrist.christology.trinity.father ≠ B.bodyOfChrist.christology.trinity.son ∧
     B.bodyOfChrist.christology.trinity.son ≠ B.bodyOfChrist.christology.trinity.holySpirit) ∧
    (B.bodyOfChrist.ecclesial.catholicChurch ≠ B.bodyOfChrist.ecclesial.separatedCommunity ∧
     B.bodyOfChrist.ecclesial.marks.allFourHold = true ∧
     ¬ (∀ c : B.bodyOfChrist.ecclesial.Community,
        B.bodyOfChrist.ecclesial.hasRealSanctifyingElements c →
        B.bodyOfChrist.ecclesial.hasFullnessOfMeans c)) := by
  have hbr := B.bodyOfChrist.unityImpliesPersonalDistinctionBridegroomAndBride
  have hsep := analogical_separates_creator_and_creature B.bodyOfChrist.analogical hbr.1 hbr.2.1
  have huniv := analogical_blocks_univocal_leak B.bodyOfChrist.analogical hbr.1 hbr.2.2.2.1
  have hdist := hypostaticUnion_distinct_natures_one_person B.bodyOfChrist.christology
  have htr := B.bodyOfChrist.christology.trinity.threeDistinctHypostases
  have hec := B.bodyOfChrist.unityPreservesDiversityAndTriumphsOverDivisions
  have hsub := subsistitIn_preserves_fullness_and_outside_elements B.bodyOfChrist.ecclesial
  have hrel := ecclesial_blocks_relativism_and_exclusivism B.bodyOfChrist.ecclesial
  have hmk := ecclesial_four_marks_and_petrine_foundation B.bodyOfChrist.ecclesial hec.1
  have hmarksAll : B.bodyOfChrist.ecclesial.marks.allFourHold = true := by
    simp [FourEcclesialMarks.allFourHold, hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1]
  refine ⟨⟨hsep, hbr.2.2.2.2, ?_, huniv⟩, ⟨hdist.1, htr.1, htr.2.1⟩,
    ⟨hsub.2.2.2, hmarksAll, hrel.1⟩⟩
  intro hcoll
  exact hsep (hcoll B.bodyOfChrist.christBridegroomEntity B.bodyOfChrist.churchBrideEntity)

/--
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Deontic charism rule and non-exempt pastoral discernment (`CCC 799..801`):
1. Every charism ordered to the common good must be genuine, conform to charity,
   and submit to Church shepherds (zero exemption);
2. Charitable submitted charism acts evaluate `.morallyGood`, whereas both
   non-charitable charism exercises (`800`) and shepherd-defying exercises (`801`)
   evaluate `.morallyEvil`;
3. Apostolic/Petrine governance and spiritual animation hold concurrently (`797, 801`).
-/
theorem charism_deontic_discernment_and_charity_measure
    (B : ChurchBodyAndTempleBodyDoctrine) :
    (∀ c : B.templeOfSpirit.CharismClaim,
      B.templeOfSpirit.orderedToCommonGood c →
      B.templeOfSpirit.isGenuineSpiritGift c ∧
      B.templeOfSpirit.conformsToCharityMeasure c ∧
      B.templeOfSpirit.submittedToChurchShepherds c) ∧
    (B.templeOfSpirit.charitableSubmittedCharismAct.evaluateObjective = .morallyGood ∧
     B.templeOfSpirit.nonCharitableCharismAct.evaluateObjective = .morallyEvil ∧
     B.templeOfSpirit.unsubmittedCharismAct.evaluateObjective = .morallyEvil) ∧
    (B.templeOfSpirit.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
     B.templeOfSpirit.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
     B.templeOfSpirit.ecclesial.foundation.petrinePrimacyAndSuccession = true) := by
  have hchar := B.templeOfSpirit.charismsAcceptedWithGratitudeUnderCharityMeasure
  have hdis := B.templeOfSpirit.discernmentNecessaryNoneExemptFromShepherds
  have hunsub := B.templeOfSpirit.unsubmittedCharismViolatesEcclesialOrder
  have he1 := intrinsic_evil_object_never_good B.templeOfSpirit.nonCharitableCharismAct
    hchar.2.2.2.1 hchar.2.2.2.2
  have he2 := intrinsic_evil_object_never_good B.templeOfSpirit.unsubmittedCharismAct
    hunsub.1 hunsub.2
  refine ⟨?_, ⟨hchar.2.2.1, he1, he2⟩,
    ⟨B.templeOfSpirit.spiritIsSoulOfMysticalBodyAndLivingTemple, hdis.2.1, hdis.2.2⟩⟩
  intro c hc
  have h1 := B.templeOfSpirit.unauthenticOrUncharitableFailsTrueMeasure c hc
  have h2 := hdis.1 c hc
  exact ⟨h1.1, h1.2, h2⟩

/-! ## Section 4: *In Brief* Targets (`B26: 802..810`) & Explicit Bridge Isolation -/

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
*In Brief* `CCC 802` (`B26`): `Titus 2:14` confession that Christ gave himself to
redeem us from iniquity and purify a people of his own.
-/
structure InBrief802 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY -/
  christGaveHimselfToRedeemAndPurifyOwnPeople :
    B.peopleOfGod.savedAsOrderedPeopleNotIsolatedIndividuals = true ∧
    B.peopleOfGod.markHolds .godsOwnAcquiredPeople ∧
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true ∧
    B.titus2_14RedemptionFromAllIniquity

/--
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
*In Brief* `CCC 803` (`B26`): `1 Pet 2:9` royal-priesthood and holy-nation declaration.
-/
structure InBrief803 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY -/
  chosenRaceRoyalPriesthoodHolyNationGodsPeople :
    B.peopleOfGod.markHolds .godsOwnAcquiredPeople ∧
    B.peopleOfGod.officeParticipated .priestlyOffice ∧
    B.peopleOfGod.consecratedSpiritualHouseDistinctFromMinisterial = true

/--
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
*In Brief* `CCC 804` (`B26`, secondary `R2_SACRAMENTAL`): entry via faith and Baptism,
paired with `LG 13` / `AG 1` universal call to form one family and People of God.
-/
structure InBrief804 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY -/
  baptismalEntryAndUniversalOneFamilyCall :
    B.peopleOfGod.baptismCfg.sacrament = .baptism ∧
    B.peopleOfGod.baptismCfg.isValid = true ∧
    B.peopleOfGod.markHolds .entryByFaithAndBaptismRebirth ∧
    B.peopleOfGod.universalAcceptableFearAndRightAction = true ∧
    B.lg13AndAg1UniversalFamilyCall

/--
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
*In Brief* `CCC 805` (`B26`, secondary `R2_SACRAMENTAL`): risen Christ establishes
believers as his Body through Spirit and sacraments, with Eucharistic preeminence.
-/
structure InBrief805 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY -/
  bodyEstablishedBySpiritSacramentsAboveAllEucharist :
    B.bodyOfChrist.ascensionPromiseAndSpiritIntensifyCommunion = true ∧
    B.bodyOfChrist.mysticallyConstitutesNationsAsHisBody = true ∧
    B.bodyOfChrist.eucharistCfg.sacrament = .eucharist ∧
    B.bodyOfChrist.eucharistCfg.isValid = true ∧
    B.peopleOfGod.christKingshipExercisedByCrossResurrectionService = true ∧
    B.eucharisticPreeminenceAboveAllSacraments

/--
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
*In Brief* `CCC 806` (`B26`): plurality of offices and members inside ecclesial unity,
with mutual solidarity especially toward suffering, impoverished, and persecuted persons.
-/
structure InBrief806 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY -/
  memberDiversityAndSolidarityWithSufferingPoorPersecuted :
    B.bodyOfChrist.aspectActive .unityAndDiversityOfMembers ∧
    B.bodyOfChrist.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    B.peopleOfGod.royalServiceAct.evaluateObjective = .morallyGood ∧
    B.solidarityWithPersecutedMembers

/--
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
*In Brief* `CCC 807` (`B26`): Christ as Head of Body with reciprocal life-indwelling
("from him, in him, for him; with her and in her").
-/
structure InBrief807 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY -/
  christHeadReciprocalIndwellingWithBody :
    B.bodyOfChrist.aspectActive .christHeadOfBody ∧
    B.bodyOfChrist.vineBranchesAndEucharisticAbiding = true ∧
    B.bodyOfChrist.christProvidesGrowthGiftsWithinBody = true ∧
    B.bodyOfChrist.christusTotusHeadAndMembersOneMysticalPerson = true ∧
    B.prepositionalReciprocityForAndWithHer

/--
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
*In Brief* `CCC 808` (`B26`): Church as Bride loved and surrendered-for by Christ,
cleansed through his blood and constituted generative mother toward adopted offspring.
-/
structure InBrief808 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY -/
  bridePurifiedByBloodAndFruitfulMother :
    B.bodyOfChrist.aspectActive .churchBrideOfChrist ∧
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true ∧
    B.bodyOfChrist.christBridegroomEntity ≠ B.bodyOfChrist.churchBrideEntity ∧
    B.purifiedByBloodAndFruitfulMotherhood

/--
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
*In Brief* `CCC 809` (`B26`): Church as Temple of Holy Spirit—soul of Mystical Body,
life principle, source of unity in diversity, and treasury of gifts and charisms.
-/
structure InBrief809 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY -/
  templeSoulLifeUnityInDiversityAndCharisms :
    B.templeOfSpirit.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    B.templeOfSpirit.whereChurchIsSpiritAndEveryGraceAre = true ∧
    (∀ op : SpiritOperationKind, B.templeOfSpirit.spiritOperationActive op) ∧
    B.templeOfSpirit.charismsOrderedToChurchBuildingAndWorldNeeds = true ∧
    B.bodyOfChrist.aspectActive .unityAndDiversityOfMembers

/--
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
*In Brief* `CCC 810` (`B26`): Cyprianic / `LG 4` formula grounding universal Church
unity in the unity of Father, Son, and Holy Spirit.
-/
structure InBrief810 (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  /-- @provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY -/
  universalChurchUnityFromTrinitarianUnity :
    B.bodyOfChrist.christology.trinity.father ≠ B.bodyOfChrist.christology.trinity.son ∧
    B.bodyOfChrist.christology.trinity.son ≠ B.bodyOfChrist.christology.trinity.holySpirit ∧
    B.bodyOfChrist.ecclesial.marks.isOne = true ∧
    B.cyprianLg4TrinitarianUnityGrounding

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Combined *In Brief* bundle for `inBriefBlock_26` (`B26`: `CCC 802..810`).
-/
structure ChurchBodyAndTempleInBrief (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  ib802 : InBrief802 B
  ib803 : InBrief803 B
  ib804 : InBrief804 B
  ib805 : InBrief805 B
  ib806 : InBrief806 B
  ib807 : InBrief807 B
  ib808 : InBrief808 B
  ib809 : InBrief809 B
  ib810 : InBrief810 B

/-! ### Explicit `Prop` Bridge Premises Isolated Under the Anti-Smoothing Rule -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
Bridge `802`: supplies explicit `Titus 2:14` phrasing ("redeem from all iniquity")
beyond `781, 782, 796` Body claims.
-/
structure Bridge802_Titus2_14Redemption (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  covenantSelfGiftToTitus2_14 :
    B.peopleOfGod.markHolds .godsOwnAcquiredPeople →
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true →
    B.titus2_14RedemptionFromAllIniquity

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
Bridge `804`: supplies external `LG 13` and `AG 1` citations ("all men called", "one family").
-/
structure Bridge804_LG13AndAG1UniversalCall (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  universalAcceptanceToLG13AndAG1 :
    B.peopleOfGod.baptismCfg.isValid = true →
    B.peopleOfGod.universalAcceptableFearAndRightAction = true →
    B.lg13AndAg1UniversalFamilyCall

/--
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
Bridge `805`: elevates the Eucharist strictly "above all" among sacramental Body bonds
(whereas `790` pairs Baptism and Eucharist coordinately).
-/
structure Bridge805_EucharisticPreeminence (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  sacramentalUnionToEucharistPrimacy :
    B.bodyOfChrist.eucharistCfg.isValid = true →
    B.bodyOfChrist.mysticallyConstitutesNationsAsHisBody = true →
    B.eucharisticPreeminenceAboveAllSacraments

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
Bridge `806`: extends poor-and-suffering solidarity (`786, 791`) explicitly to "the persecuted"
(absent from `781..801`).
-/
structure Bridge806_SolidarityWithPersecuted (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  poorSufferingToPersecutedSolidarity :
    B.peopleOfGod.royalServiceAct.evaluateObjective = .morallyGood →
    B.bodyOfChrist.fraternalSolidarityAct.evaluateObjective = .morallyGood →
    B.solidarityWithPersecutedMembers

/--
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
Bridge `807`: generalizes mutual abiding (`787`) and Headship (`792..795`) to the fivefold
prepositional formula ("from him, in him, for him; with her and in her").
-/
structure Bridge807_PrepositionalReciprocity (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  abidingAndHeadshipToFivefoldPrepositions :
    B.bodyOfChrist.aspectActive .christHeadOfBody →
    B.bodyOfChrist.vineBranchesAndEucharisticAbiding = true →
    B.prepositionalReciprocityForAndWithHer

/--
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
Bridge `808`: supplies blood-cleansing and generative maternal title toward adopted offspring
absent from `796` (and `781..801` generally).
-/
structure Bridge808_BloodAndFruitfulMother (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  brideSanctificationToBloodAndMotherhood :
    B.bodyOfChrist.aspectActive .churchBrideOfChrist →
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true →
    B.purifiedByBloodAndFruitfulMotherhood

/--
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Bridge `810`: supplies Cyprianic Trinitarian-unity citation (*De Orat. Dom.* 23) / `LG 4`
grounding universal ecclesial unity directly in divine Trinitarian unity.
-/
structure Bridge810_CyprianTrinitarianUnity (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  trinitarianParticipationToCyprianUnity :
    B.bodyOfChrist.ecclesial.marks.isOne = true →
    B.templeOfSpirit.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true →
    B.cyprianLg4TrinitarianUnityGrounding

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Bundled explicit `Prop` bridge hypotheses for deriving `ChurchBodyAndTempleInBrief B` (`B26`).
-/
structure ChurchBodyAndTempleInBriefBridges (B : ChurchBodyAndTempleBodyDoctrine) : Prop where
  b802 : Bridge802_Titus2_14Redemption B
  b804 : Bridge804_LG13AndAG1UniversalCall B
  b805 : Bridge805_EucharisticPreeminence B
  b806 : Bridge806_SolidarityWithPersecuted B
  b807 : Bridge807_PrepositionalReciprocity B
  b808 : Bridge808_BloodAndFruitfulMother B
  b810 : Bridge810_CyprianTrinitarianUnity B

/-! ### Direct Entailments (`803, 809`), Direct Cores (`802, 804..808, 810`) & Bridged Theorems -/

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
Direct Body core of `CCC 802` (zero external bridges).
-/
theorem body_directly_entails_inBrief802_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.peopleOfGod.savedAsOrderedPeopleNotIsolatedIndividuals = true ∧
    B.peopleOfGod.markHolds .godsOwnAcquiredPeople ∧
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true :=
  ⟨B.peopleFlagsHold.2.1,
   B.peopleOfGod.allSevenMarksHold .godsOwnAcquiredPeople,
   B.bodyFlagsHold.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
Full entailment of `CCC 802` isolating `Bridge802_Titus2_14Redemption`.
-/
theorem body_entails_inBrief802 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge802_Titus2_14Redemption B) :
    InBrief802 B :=
  have hc := body_directly_entails_inBrief802_core B
  { christGaveHimselfToRedeemAndPurifyOwnPeople :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.covenantSelfGiftToTitus2_14 hc.2.1 hc.2.2⟩ }

/--
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=783 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 782..784` directly entail `InBrief803`.
-/
theorem body_directly_entails_inBrief803 (B : ChurchBodyAndTempleBodyDoctrine) :
    InBrief803 B :=
  { chosenRaceRoyalPriesthoodHolyNationGodsPeople :=
      ⟨B.peopleOfGod.allSevenMarksHold .godsOwnAcquiredPeople,
       B.peopleOfGod.allThreeOfficesParticipated .priestlyOffice,
       B.peopleFlagsHold.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=782 span=0..1316 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
Direct Body core of `CCC 804` (zero external bridges): baptismal entry and universal acceptance.
-/
theorem body_directly_entails_inBrief804_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.peopleOfGod.baptismCfg.sacrament = .baptism ∧
    B.peopleOfGod.baptismCfg.isValid = true ∧
    B.peopleOfGod.markHolds .entryByFaithAndBaptismRebirth ∧
    B.peopleOfGod.universalAcceptableFearAndRightAction = true :=
  ⟨B.peopleOfGod.entryViaFaithAndValidBaptism.1,
   B.peopleOfGod.entryViaFaithAndValidBaptism.2.1,
   B.peopleOfGod.allSevenMarksHold .entryByFaithAndBaptismRebirth,
   B.peopleFlagsHold.1⟩

/--
@provenance ccc_id=804 span=0..196 register=R1_ONTOLOGY
Full entailment of `CCC 804` isolating `Bridge804_LG13AndAG1UniversalCall`.
-/
theorem body_entails_inBrief804 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge804_LG13AndAG1UniversalCall B) :
    InBrief804 B :=
  have hc := body_directly_entails_inBrief804_core B
  { baptismalEntryAndUniversalOneFamilyCall :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.universalAcceptanceToLG13AndAG1 hc.2.1 hc.2.2.2⟩ }

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=788 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=790 span=0..516 register=R1_ONTOLOGY
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
Direct Body core of `CCC 805` (zero external bridges): Spirit and sacraments of the
crucified-risen Christ establishing believers as his Body.
-/
theorem body_directly_entails_inBrief805_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.bodyOfChrist.ascensionPromiseAndSpiritIntensifyCommunion = true ∧
    B.bodyOfChrist.mysticallyConstitutesNationsAsHisBody = true ∧
    B.bodyOfChrist.eucharistCfg.sacrament = .eucharist ∧
    B.bodyOfChrist.eucharistCfg.isValid = true ∧
    B.peopleOfGod.christKingshipExercisedByCrossResurrectionService = true :=
  ⟨B.bodyFlagsHold.2.2.1,
   B.bodyFlagsHold.2.2.2.1,
   B.bodyOfChrist.sacramentsUniteReallyWithPassionAndGlory.1,
   B.bodyOfChrist.sacramentsUniteReallyWithPassionAndGlory.2.1,
   B.peopleFlagsHold.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=805 span=0..211 register=R1_ONTOLOGY
Full entailment of `CCC 805` isolating `Bridge805_EucharisticPreeminence`.
-/
theorem body_entails_inBrief805 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge805_EucharisticPreeminence B) :
    InBrief805 B :=
  have hc := body_directly_entails_inBrief805_core B
  { bodyEstablishedBySpiritSacramentsAboveAllEucharist :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
       hbr.sacramentalUnionToEucharistPrimacy hc.2.2.2.1 hc.2.1⟩ }

/--
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
Direct Body core of `CCC 806` (zero external bridges): diversity in unity and
solidarity with poor and suffering members.
-/
theorem body_directly_entails_inBrief806_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.bodyOfChrist.aspectActive .unityAndDiversityOfMembers ∧
    B.bodyOfChrist.fraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    B.peopleOfGod.royalServiceAct.evaluateObjective = .morallyGood :=
  ⟨B.bodyOfChrist.allThreeBodyAspectsActive .unityAndDiversityOfMembers,
   B.bodyOfChrist.unityPreservesDiversityAndTriumphsOverDivisions.2.2.2,
   B.peopleOfGod.toReignIsToServePoorAndGovernBody.2.2.1⟩

/--
@provenance ccc_id=806 span=0..179 register=R1_ONTOLOGY
Full entailment of `CCC 806` isolating `Bridge806_SolidarityWithPersecuted`.
-/
theorem body_entails_inBrief806 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge806_SolidarityWithPersecuted B) :
    InBrief806 B :=
  have hc := body_directly_entails_inBrief806_core B
  { memberDiversityAndSolidarityWithSufferingPoorPersecuted :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.poorSufferingToPersecutedSolidarity hc.2.2 hc.2.1⟩ }

/--
@provenance ccc_id=787 span=0..486 register=R1_ONTOLOGY
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=794 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=795 span=0..960 register=R1_ONTOLOGY
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
Direct Body core of `CCC 807` (zero external bridges): Headship, vine abiding,
and *Christus totus* unity.
-/
theorem body_directly_entails_inBrief807_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.bodyOfChrist.aspectActive .christHeadOfBody ∧
    B.bodyOfChrist.vineBranchesAndEucharisticAbiding = true ∧
    B.bodyOfChrist.christProvidesGrowthGiftsWithinBody = true ∧
    B.bodyOfChrist.christusTotusHeadAndMembersOneMysticalPerson = true :=
  ⟨B.bodyOfChrist.allThreeBodyAspectsActive .christHeadOfBody,
   B.bodyFlagsHold.1,
   B.bodyFlagsHold.2.2.2.2.2.1,
   B.bodyFlagsHold.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=807 span=0..123 register=R1_ONTOLOGY
Full entailment of `CCC 807` isolating `Bridge807_PrepositionalReciprocity`.
-/
theorem body_entails_inBrief807 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge807_PrepositionalReciprocity B) :
    InBrief807 B :=
  have hc := body_directly_entails_inBrief807_core B
  { christHeadReciprocalIndwellingWithBody :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
       hbr.abidingAndHeadshipToFivefoldPrepositions hc.1 hc.2.1⟩ }

/--
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
Direct Body core of `CCC 808` (zero external bridges): nuptial Bride identity,
covenant self-giving, and personal Bridegroom-Bride distinction (`796`).
-/
theorem body_directly_entails_inBrief808_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.bodyOfChrist.aspectActive .churchBrideOfChrist ∧
    B.bodyOfChrist.everlastingCovenantExPersonaCapitisEtCorporis = true ∧
    B.bodyOfChrist.christBridegroomEntity ≠ B.bodyOfChrist.churchBrideEntity :=
  have hdist := christus_totus_preserves_bridegroom_bride_distinction B
  ⟨B.bodyOfChrist.allThreeBodyAspectsActive .churchBrideOfChrist,
   B.bodyFlagsHold.2.2.2.2.2.2.2,
   hdist.1.1⟩

/--
@provenance ccc_id=808 span=0..169 register=R1_ONTOLOGY
Full entailment of `CCC 808` isolating `Bridge808_BloodAndFruitfulMother`.
-/
theorem body_entails_inBrief808 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge808_BloodAndFruitfulMother B) :
    InBrief808 B :=
  have hc := body_directly_entails_inBrief808_core B
  { bridePurifiedByBloodAndFruitfulMother :=
      ⟨hc.1, hc.2.1, hc.2.2, hbr.brideSanctificationToBloodAndMotherhood hc.1 hc.2.1⟩ }

/--
@provenance ccc_id=789 span=0..411 register=R1_ONTOLOGY
@provenance ccc_id=797 span=0..858 register=R1_ONTOLOGY
@provenance ccc_id=798 span=0..651 register=R1_ONTOLOGY
@provenance ccc_id=799 span=0..222 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
Direct entailment (zero external bridges): `CCC 789, 797..799` directly entail `InBrief809`.
-/
theorem body_directly_entails_inBrief809 (B : ChurchBodyAndTempleBodyDoctrine) :
    InBrief809 B :=
  { templeSoulLifeUnityInDiversityAndCharisms :=
      ⟨B.templeOfSpirit.spiritIsSoulOfMysticalBodyAndLivingTemple,
       B.templeFlagsHold.1,
       B.templeOfSpirit.allSixSpiritOperationsActive,
       B.templeFlagsHold.2.1,
       B.bodyOfChrist.allThreeBodyAspectsActive .unityAndDiversityOfMembers⟩ }

/--
@provenance ccc_id=791 span=0..832 register=R1_ONTOLOGY
@provenance ccc_id=792 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Direct Body core of `CCC 810` (zero external bridges): Trinitarian Hypostasis distinction
and visible ecclesial unity (`791..792`).
-/
theorem body_directly_entails_inBrief810_core (B : ChurchBodyAndTempleBodyDoctrine) :
    B.bodyOfChrist.christology.trinity.father ≠ B.bodyOfChrist.christology.trinity.son ∧
    B.bodyOfChrist.christology.trinity.son ≠ B.bodyOfChrist.christology.trinity.holySpirit ∧
    B.bodyOfChrist.ecclesial.marks.isOne = true :=
  have htr := B.bodyOfChrist.christology.trinity.threeDistinctHypostases
  have hmk := ecclesial_four_marks_and_petrine_foundation
    B.bodyOfChrist.ecclesial B.bodyOfChrist.unityPreservesDiversityAndTriumphsOverDivisions.1
  ⟨htr.1, htr.2.1, hmk.1⟩

/--
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Full entailment of `CCC 810` isolating `Bridge810_CyprianTrinitarianUnity`.
-/
theorem body_entails_inBrief810 (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : Bridge810_CyprianTrinitarianUnity B) :
    InBrief810 B :=
  have hc := body_directly_entails_inBrief810_core B
  { universalChurchUnityFromTrinitarianUnity :=
      ⟨hc.1, hc.2.1, hc.2.2,
       hbr.trinitarianParticipationToCyprianUnity hc.2.2
         B.templeOfSpirit.spiritIsSoulOfMysticalBodyAndLivingTemple⟩ }

/--
@provenance ccc_id=802 span=0..125 register=R1_ONTOLOGY
@provenance ccc_id=810 span=0..186 register=R1_ONTOLOGY
Master entailment theorem deriving `ChurchBodyAndTempleInBrief B` (`B26`: `CCC 802..810`)
from `ChurchBodyAndTempleBodyDoctrine` (`781..801`) plus explicit `Prop` bridges.
-/
theorem body_entails_churchBodyAndTemple_inBrief
    (B : ChurchBodyAndTempleBodyDoctrine)
    (hbr : ChurchBodyAndTempleInBriefBridges B) :
    ChurchBodyAndTempleInBrief B :=
  { ib802 := body_entails_inBrief802 B hbr.b802
    ib803 := body_directly_entails_inBrief803 B
    ib804 := body_entails_inBrief804 B hbr.b804
    ib805 := body_entails_inBrief805 B hbr.b805
    ib806 := body_entails_inBrief806 B hbr.b806
    ib807 := body_entails_inBrief807 B hbr.b807
    ib808 := body_entails_inBrief808 B hbr.b808
    ib809 := body_directly_entails_inBrief809 B
    ib810 := body_entails_inBrief810 B hbr.b810 }

/-! ## Section 5: Constructive Non-Trivial Model Witness & Anti-Smoothing Verification -/

private inductive WitnessBodyEntity where
  | christBridegroom
  | churchBride
  | faithfulMember
  deriving DecidableEq, Repr, BEq

private inductive WitnessCharismClaim where
  | humbleHealingService
  | propheticWordInCharity
  deriving DecidableEq, Repr, BEq

private def witnessBodyCreator : CreatorDomain :=
  { label := "EternalBridegroomLord"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def witnessBodyCreature : CreatureDomain :=
  { label := "CreatedPilgrimMember"
    isFinite := true
    isComposite := true
    isTemporal := true
    isSexDifferentiated := true
    isFallible := true }

private def witnessBodyTrinity : TrinitarianOntology where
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

private def witnessBodyHypostaticUnion : HypostaticUnion where
  trinity := witnessBodyTrinity
  divineSpec :=
    { creator := witnessBodyCreator
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { creatureProfile := witnessBodyCreature
          hasMaterialBody := true
          hasSpiritualSoul := true
          soulIsFormOfBody := true
          formsSingleHumanNature := true
          soulOrigin := .immediateCreationByGod
          soulIsImmortal := true
          bodyReunitedAtResurrection := true
          spiritOrderedToSupernaturalEnd := true
          noDualityInSoul := true
          bodyIsGood := true }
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
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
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

private def witnessBodyAnalogical : AnalogicalPredicationSystem where
  Entity := WitnessBodyEntity
  isCreator := fun e => e = .christBridegroom
  isCreature := fun e => e = .churchBride ∨ e = .faithfulMember
  analogicallyGood := fun _ => True
  finiteSpatiotemporal := fun e => e ≠ .christBridegroom
  creatorCreatureDisjoint := fun e h => by cases e <;> simp at h
  creatorNotFinite := fun e he hfin => by cases e <;> simp at he hfin
  creatureFiniteWhenGood := fun e hc _ => by
    cases e
    · rcases hc with h1 | h2
      · cases h1
      · cases h2
    · intro h; cases h
    · intro h; cases h
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

private def witnessBodyEcclesial : EcclesialCommunion where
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

private def witnessBodyEschatology : EschatologicalJudgment where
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

private def witnessSacramentCfg (k : SacramentKind) (matterLabel endLabel : String)
    (role : MinisterialRole) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := matterLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := role
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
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
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

private def mkBodyGoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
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

private def mkBodyEvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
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
@provenance ccc_id=781 span=0..739 register=R1_ONTOLOGY
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
Constructive inhabited model witness for `ChurchBodyAndTempleBodyDoctrine` with
multi-element carriers (`|Entity| = 3`, `|CharismClaim| = 2`, `|DivineHypostasis| = 3`,
`|Nature| = 2`, `|Community| = 2`, `|PeopleOfGodMark| = 7`, `|MessianicOffice| = 3`,
`|BodyOfChristAspect| = 3`, `|SpiritOperationKind| = 6`), satisfying all Body assertions
(`CCC 781..801`) while setting all seven unassumed *In Brief* bridge slots
(`802, 804..808, 810`) strictly to `False`.
-/
def canonicalChurchBodyAndTempleWitness : ChurchBodyAndTempleBodyDoctrine where
  peopleOfGod :=
    { baptismCfg := witnessSacramentCfg .baptism "water" "baptismalRebirth" .priest
      filialDignityFreedom :=
        { hasReasonAndWill := true
          freeConsent := true
          cooperatingWithGrace := true
          coercedOrCompelled := false }
      filialSupernaturalLife :=
        { grace :=
            { sanctifyingGrace := true
              actualGrace := true
              gratuitouslyGiven := true
              indwellingTrinity := true }
          faith := true
          hope := true
          charity := true
          adoptedFilialStatus := true }
      eschatology := witnessBodyEschatology
      royalServiceAct :=
        mkBodyGoodAct "royalServiceToPoorAndBodySelfMastery" "serveChristInPoor" "commonPriesthood"
      selfIndulgentNeglectAct :=
        mkBodyEvilAct "selfIndulgentDominationOverWeak" "pridefulControl" "abusedStewardship"
      markHolds := fun _ => True
      officeParticipated := fun _ => True
      universalAcceptableFearAndRightAction := true
      savedAsOrderedPeopleNotIsolatedIndividuals := true
      israelCovenantPreparesSpiritNewCovenant := true
      allSevenMarksHold := fun _ => trivial
      godPropertyOfNoSingleNation := true
      entryViaFaithAndValidBaptism := ⟨rfl, rfl, rfl, rfl⟩
      filialFreedomAndNewLawOfSpirit := ⟨rfl, rfl, rfl, rfl⟩
      allThreeOfficesParticipated := fun _ => trivial
      missionAndServiceResponsibilitiesFlow := true
      commonRoyalPriesthoodByBaptismalCharacter := ⟨rfl, rfl, rfl⟩
      consecratedSpiritualHouseDistinctFromMinisterial := true
      propheticSensusFideiLayAndClergyAdhesion := true
      witnessesAndDeepensFaithInWorld := true
      christKingshipExercisedByCrossResurrectionService := true
      toReignIsToServePoorAndGovernBody := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  bodyOfChrist :=
    { christology := witnessBodyHypostaticUnion
      ecclesial := witnessBodyEcclesial
      analogical := witnessBodyAnalogical
      eucharistCfg := witnessSacramentCfg .eucharist "breadAndWine" "mysticalBodyCommunion" .priest
      fraternalSolidarityAct :=
        mkBodyGoodAct "fraternalSympathyAcrossMembers" "mutualCharity" "ecclesialBodyUnity"
      christBridegroomEntity := .christBridegroom
      churchBrideEntity := .churchBride
      faithfulMemberEntity := .faithfulMember
      aspectActive := fun _ => True
      vineBranchesAndEucharisticAbiding := true
      associatesDisciplesWithMissionJoySuffering := true
      ascensionPromiseAndSpiritIntensifyCommunion := true
      mysticallyConstitutesNationsAsHisBody := true
      allThreeBodyAspectsActive := fun _ => trivial
      sacramentsUniteReallyWithPassionAndGlory := ⟨rfl, rfl, rfl, rfl⟩
      unityPreservesDiversityAndTriumphsOverDivisions := ⟨rfl, rfl, rfl, rfl⟩
      christPreeminentHeadOfCreationAndChurch := ⟨rfl, rfl⟩
      membersConformToChristSufferingAndGlory := true
      christProvidesGrowthGiftsWithinBody := true
      christusTotusHeadAndMembersOneMysticalPerson := true
      unityImpliesPersonalDistinctionBridegroomAndBride :=
        ⟨rfl, Or.inl rfl, Or.inr rfl, trivial, (by intro h; cases h)⟩
      everlastingCovenantExPersonaCapitisEtCorporis := true }
  templeOfSpirit :=
    { ecclesial := witnessBodyEcclesial
      charitableSubmittedCharismAct :=
        mkBodyGoodAct "charitableSubmittedCharismService" "buildUpBodyInLove" "episcopalDiscernment"
      nonCharitableCharismAct :=
        mkBodyEvilAct "vaingloriousCharismWithoutCharity" "selfDisplay" "unmeasuredZeal"
      unsubmittedCharismAct :=
        mkBodyEvilAct "schismaticRefusalOfShepherdDiscernment" "autonomousFactionalism" "refusedSubmission"
      CharismClaim := WitnessCharismClaim
      isGenuineSpiritGift := fun _ => True
      conformsToCharityMeasure := fun _ => True
      submittedToChurchShepherds := fun _ => True
      orderedToCommonGood := fun _ => True
      spiritOperationActive := fun _ => True
      spiritIsSoulOfMysticalBodyAndLivingTemple := rfl
      whereChurchIsSpiritAndEveryGraceAre := true
      allSixSpiritOperationsActive := fun _ => trivial
      charismsOrderedToChurchBuildingAndWorldNeeds := true
      charismsAcceptedWithGratitudeUnderCharityMeasure := ⟨rfl, rfl, rfl, rfl, rfl⟩
      unauthenticOrUncharitableFailsTrueMeasure := fun _ _ => ⟨trivial, trivial⟩
      discernmentNecessaryNoneExemptFromShepherds := ⟨fun _ _ => trivial, rfl, rfl⟩
      unsubmittedCharismViolatesEcclesialOrder := ⟨rfl, rfl⟩
      shepherdsTestAllWithoutExtinguishingSpirit := true }
  titus2_14RedemptionFromAllIniquity := False
  lg13AndAg1UniversalFamilyCall := False
  eucharisticPreeminenceAboveAllSacraments := False
  solidarityWithPersecutedMembers := False
  prepositionalReciprocityForAndWithHer := False
  purifiedByBloodAndFruitfulMotherhood := False
  cyprianLg4TrinitarianUnityGrounding := False
  peopleFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  templeFlagsHold := ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=784 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=786 span=0..1138 register=R3_DEONTIC
@provenance ccc_id=796 span=0..1394 register=R1_ONTOLOGY
@provenance ccc_id=800 span=0..433 register=R3_DEONTIC
@provenance ccc_id=801 span=0..350 register=R3_DEONTIC
@provenance ccc_id=803 span=0..89 register=R1_ONTOLOGY
@provenance ccc_id=809 span=0..198 register=R1_ONTOLOGY
Non-triviality and Anti-Smoothing verification on `canonicalChurchBodyAndTempleWitness`:
1. Multi-element domain distinctness across Bridegroom/Bride/Member entities, Hypostatic
   natures, Ecclesial communities, Baptism vs. Eucharist `SacramentalConfig`s,
   `CharismClaim`s, and `MoralAct` objects;
2. Direct *In Brief* entailments (`InBrief803`, `InBrief809`) hold with zero bridges;
3. All seven bridge-dependent *In Brief* conclusions (`802, 804..808, 810`) strictly fail
   without their explicit unassumed bridge hypotheses.
-/
theorem canonicalChurchBodyAndTempleWitness_nontrivial_and_unsmoothed :
    (∃ e1 e2 : canonicalChurchBodyAndTempleWitness.bodyOfChrist.analogical.Entity, e1 ≠ e2) ∧
    (∃ c1 c2 : canonicalChurchBodyAndTempleWitness.templeOfSpirit.CharismClaim, c1 ≠ c2) ∧
    (canonicalChurchBodyAndTempleWitness.bodyOfChrist.christology.divineNature ≠
      canonicalChurchBodyAndTempleWitness.bodyOfChrist.christology.humanNature) ∧
    (canonicalChurchBodyAndTempleWitness.bodyOfChrist.ecclesial.catholicChurch ≠
      canonicalChurchBodyAndTempleWitness.bodyOfChrist.ecclesial.separatedCommunity) ∧
    (canonicalChurchBodyAndTempleWitness.peopleOfGod.baptismCfg ≠
      canonicalChurchBodyAndTempleWitness.bodyOfChrist.eucharistCfg) ∧
    (canonicalChurchBodyAndTempleWitness.templeOfSpirit.charitableSubmittedCharismAct ≠
      canonicalChurchBodyAndTempleWitness.templeOfSpirit.unsubmittedCharismAct) ∧
    InBrief803 canonicalChurchBodyAndTempleWitness ∧
    InBrief809 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief802 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief804 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief805 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief806 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief807 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief808 canonicalChurchBodyAndTempleWitness ∧
    ¬ InBrief810 canonicalChurchBodyAndTempleWitness := by
  have hchr := christus_totus_preserves_bridegroom_bride_distinction canonicalChurchBodyAndTempleWitness
  refine ⟨⟨WitnessBodyEntity.christBridegroom, WitnessBodyEntity.churchBride, hchr.1.1⟩,
    ⟨WitnessCharismClaim.humbleHealingService, WitnessCharismClaim.propheticWordInCharity,
     (by intro h; cases h)⟩,
    hchr.2.1.1, hchr.2.2.1, ?_, ?_,
    body_directly_entails_inBrief803 canonicalChurchBodyAndTempleWitness,
    body_directly_entails_inBrief809 canonicalChurchBodyAndTempleWitness,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hsac : SacramentKind.baptism = SacramentKind.eucharist :=
      congrArg (fun c : SacramentalConfig => c.sacrament) h
    cases hsac
  · intro h
    have hlbl : ("charitableSubmittedCharismService" : String) =
        "schismaticRefusalOfShepherdDiscernment" :=
      congrArg (fun a : MoralAct => a.object.objectLabel) h
    exact absurd hlbl (by decide)
  · intro h802; exact h802.christGaveHimselfToRedeemAndPurifyOwnPeople.2.2.2
  · intro h804; exact h804.baptismalEntryAndUniversalOneFamilyCall.2.2.2.2
  · intro h805; exact h805.bodyEstablishedBySpiritSacramentsAboveAllEucharist.2.2.2.2.2
  · intro h806; exact h806.memberDiversityAndSolidarityWithSufferingPoorPersecuted.2.2.2
  · intro h807; exact h807.christHeadReciprocalIndwellingWithBody.2.2.2.2
  · intro h808; exact h808.bridePurifiedByBloodAndFruitfulMother.2.2.2
  · intro h810; exact h810.universalChurchUnityFromTrinitarianUnity.2.2.2

end FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple
