import FormalCCC.Kernel
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments
import FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments
import FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments

/-!
Adjudicated canonical formalization of Cluster `P2_03_PaschalMysteryInSacraments`
(`CCC 1113..1134`, Tier 1, `inBriefBlock_35` / `B35`):
- Dual-blind reconciliation of `BlindA.Pillar2.PaschalMysteryInSacraments`
  (`PaschalSacramentsSystem`) and `BlindB.Pillar2.PaschalMysteryInSacraments`
  (`PaschalSacramentalSystem`), locking `CanonicalPaschalMysteryInSacramentsModel`,
  `CanonicalPaschalMysteryInSacramentsBody` (`CCC 1113..1130`), and
  `PaschalMysteryInBriefPredicates` (`CCC 1131..1134`).
- Covers all `22 / 22` paragraphs (`1113..1130` body + `1131..1134` *In Brief*)
  with verified provenance tags strictly within Pillar 2 (`0 <= start <= end <= char_length`).
- Primary register counts: `2 R1_ONTOLOGY` (`1115, 1116`), `20 R2_SACRAMENTAL`,
  `0 R3_DEONTIC`, `0 R4_PASTORAL`. Proves zero primary `PastoralAnchor` inhabitants
  while preserving exact secondary register metadata (`11 R1_ONTOLOGY`, `2 R2_SACRAMENTAL`,
  `1 R3_DEONTIC` on `1125`, `5 R4_PASTORAL` on `1122, 1123, 1126, 1133, 1134`).
- Upfront counterfeit-satisfiability: all carriers (`Person`, `Act`, `SacramentEvent`,
  `Phase`, `Rite`, `FaithContent`, `PaschalMysteryCarrier`), flags, and predicates remain
  unconstrained in `CanonicalPaschalMysteryInSacramentsModel`, with doctrinal and
  non-degeneracy constraints placed exclusively inside
  `CanonicalPaschalMysteryInSacramentsBody`.
- Shared-universe (`Ω₀`) compatibility: exposes `trinity`, `hypostaticUnion`, `ecclesial`,
  `eschatology`, `Person`, `Act`, `SacramentEvent`, `toKernelAct`, `toSacramentalConfig`,
  and `hasSanctifyingGrace` / `personLivesForGodInChrist` so `Models/Pillar2/` projects
  directly from `Ω₀` by `rfl` without importing `Models/` here.
- Isolates five atomic unstated bridge premises (`IP-1700` .. `IP-1704`) in
  `FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments` while proving
  `CCC 1132` with zero bridge premises.
-/

namespace FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments

abbrev BlindASystem :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.PaschalSacramentsSystem
abbrev BlindBSystem :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.PaschalSacramentalSystem

abbrev InstitutionAttestation :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InstitutionAttestation
abbrev EcclesialSacramentDirection :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.EcclesialSacramentDirection
abbrev RiteAgentKind :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.RiteAgentKind
abbrev SignTemporalAspect :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.SignTemporalAspect
abbrev PaschalMysteryFoundation :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.PaschalMysteryFoundation
abbrev CharacterSealEffects :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.CharacterSealEffects

abbrev ChristMysteryPhase :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ChristMysteryPhase
abbrev DiscernmentStage :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.DiscernmentStage
abbrev LiturgicalCenter :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.LiturgicalCenter
abbrev EcclesialDiscernment :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialDiscernment
abbrev DivineMasterworkOntology :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.DivineMasterworkOntology
abbrev EcclesialReciprocity :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialReciprocity
abbrev PriesthoodParticipationB :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.PriesthoodParticipation
abbrev MinisterialServiceBond :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.MinisterialServiceBond
abbrev IndelibleCharacterState :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.IndelibleCharacterState
abbrev EvangelizationSacramentLink :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EvangelizationSacramentLink
abbrev SacramentalPurposeAndFaith :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalPurposeAndFaith
abbrev LiturgicalActor :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.LiturgicalActor
abbrev RiteModificationProposal :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.RiteModificationProposal
abbrev EcumenicalCriterion :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcumenicalCriterion
abbrev SacramentalEfficacy :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalEfficacy
abbrev ExOpereOperatoLaw :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw
abbrev SalvationAddresseeScope :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SalvationAddresseeScope
abbrev SacramentalGraceProfile :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile
abbrev TemporalSignAxis :=
  FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.TemporalSignAxis

/-! ## Section 1: Block `B35` Alignment, Register Verification, & Zero Primary `PastoralAnchor` -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`).
-/
def adjClusterRef_P2_03 : ClusterRef :=
  { clusterId := "P2_03_PaschalMysteryInSacraments"
    pillar := 2
    startId := 1113
    endId := 1134
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Ordered slice of all `22` structural nodes (`CCC 1113..1134`) from `p2Chunk00` and `p2Chunk01`.
-/
def adjPaschalMysteryNodes : List ParagraphNode :=
  p2Chunk00.drop 47 ++ p2Chunk01.take 19

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Structural alignment theorem verifying `inBriefBlock_35` (`B35`), exact `22`-node sequence
(`1113..1134`), exact primary register counts (`2 R1_ONTOLOGY`, `20 R2_SACRAMENTAL`,
`0 R3_DEONTIC`, `0 R4_PASTORAL`), exact secondary register counts (`11 R1_ONTOLOGY`,
`2 R2_SACRAMENTAL`, `1 R3_DEONTIC`, `5 R4_PASTORAL`), `nodeValid`, and impossibility of
any primary `PastoralAnchor` inside `adjPaschalMysteryNodes`.
-/
theorem adjudicated_inBriefBlock_B35_aligned :
    adjClusterRef_P2_03.isValid = true ∧
    inBriefBlock_35.blockId = "B35" ∧
    inBriefBlock_35.pillar = 2 ∧
    blockValid inBriefBlock_35 = true ∧
    inBriefBlock_35.isCrossArticle = false ∧
    inBriefBlock_35.bodyIds = List.range' 1113 18 ∧
    inBriefBlock_35.inBriefIds = [1131, 1132, 1133, 1134] ∧
    adjPaschalMysteryNodes.length = 22 ∧
    adjPaschalMysteryNodes.map (·.cccId) = List.range' 1113 22 ∧
    adjPaschalMysteryNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjPaschalMysteryNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 20 ∧
    adjPaschalMysteryNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjPaschalMysteryNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    adjPaschalMysteryNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 11 ∧
    adjPaschalMysteryNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 2 ∧
    adjPaschalMysteryNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 1 ∧
    adjPaschalMysteryNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 5 ∧
    adjPaschalMysteryNodes.all nodeValid = true ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjPaschalMysteryNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hno :
      adjPaschalMysteryNodes.all (fun n => n.primaryRegister != .R4_PASTORAL) = true := rfl
  have hchk := List.all_eq_true.mp hno pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/--
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Records the exact five nodes carrying secondary `.R4_PASTORAL` classification while
confirming zero primary `PastoralAnchor` inhabitants across `P2_03`.
-/
theorem adjudicated_secondary_pastoral_nodes :
    (adjPaschalMysteryNodes.filter (fun n => n.secondaryRegisters.contains .R4_PASTORAL)).map
      (·.cccId) = [1122, 1123, 1126, 1133, 1134] ∧
    (adjPaschalMysteryNodes.filter (fun n => n.primaryRegister == .R1_ONTOLOGY)).map
      (·.cccId) = [1115, 1116] ∧
    (adjPaschalMysteryNodes.filter (fun n => n.secondaryRegisters.contains .R3_DEONTIC)).map
      (·.cccId) = [1125] :=
  ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Canonical ordered inventory of all seven strict-sense sacraments (reconciling BlindA & BlindB).
-/
def canonicalSevenSacraments : List SacramentKind :=
  [.baptism, .confirmation, .eucharist, .penance, .anointingOfSick, .holyOrders, .matrimony]

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Completeness, uniqueness (`Nodup`), and exact cardinality `7` of `canonicalSevenSacraments`.
-/
theorem canonicalSevenSacraments_complete_nodup_len :
    canonicalSevenSacraments.length = 7 ∧
    canonicalSevenSacraments.Nodup ∧
    ∀ s : SacramentKind, s ∈ canonicalSevenSacraments := by
  refine ⟨rfl, by decide, fun s => by cases s <;> simp [canonicalSevenSacraments]⟩

/-! ## Section 2: Unconstrained `Model` & Locked `Body` (`CCC 1113..1130`) -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Canonical adjudicated model for `P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`).

Counterfeit-satisfiability invariant: zero doctrinal `Prop` constraints live on this
structure. Every carrier (`Person`, `Act`, `SacramentEvent`, `Phase`, `Rite`,
`FaithContent`, `PaschalMysteryCarrier`), boolean flag, and bridge target remains freely
toggleable so counterfeit heresy models (`M_heretic`) inhabit this structure directly and
are refuted strictly by `CanonicalPaschalMysteryInSacramentsBody`.
-/
structure CanonicalPaschalMysteryInSacramentsModel where
  -- Shared Kernel singletons aligned to `Ω₀` by `rfl` downstream
  trinity : TrinitarianOntology
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  liturgy : TrinitarianLiturgy
  -- Shared concrete carriers & factorization maps aligned to `Ω₀` by `rfl` downstream
  Person : Type
  Act : Type
  SacramentEvent : Type
  toKernelAct : Act → MoralAct
  toSacramentalConfig : SacramentEvent → SacramentalConfig
  -- Unconstrained cluster carriers enabling genuine counterfeit & 1-element collapse mutants
  Phase : Type
  Rite : Type
  FaithContent : Type
  PaschalMysteryCarrier : Type
  paschalElementA : PaschalMysteryCarrier
  paschalElementB : PaschalMysteryCarrier
  -- Concrete person & event witnesses
  witnessLay : Person
  witnessOrdained : Person
  witnessUnworthyOrdained : Person
  witnessUnbaptized : Person
  holyMinisterEvent : SacramentEvent
  unworthyMinisterEvent : SacramentEvent
  obexUnfruitfulEvent : SacramentEvent
  invalidFormEvent : SacramentEvent
  vaingloriousMinisterAct : Act
  -- CCC 1113: Liturgical center & seven-sacrament taxonomy
  liturgicalCenter : LiturgicalCenter
  taxonomy : SevenSacramentsTaxonomy
  -- CCC 1114 & 1117: Christ's institution separated from gradual ecclesial discernment
  institutedByChrist : SacramentKind → Bool
  attestedBy : InstitutionAttestation → Bool
  allSevenNewLaw : Bool
  discernment : EcclesialDiscernment
  analogousToScriptureCanonAndDogma : Bool
  faithfulStewardOfDispensation : Bool
  -- CCC 1115 & 1116: Relational Christological phase foundation & divine masterwork
  foundationFlags : PaschalMysteryFoundation
  earthlyHidden : Phase
  earthlyPublic : Phase
  paschalCore : Phase
  ecclesialMystery : Phase
  anticipates : Phase → Phase → Prop
  passesOverInto : Phase → Phase → Prop
  salvificPower : Phase → Prop
  masterwork : DivineMasterworkOntology
  -- CCC 1118: Ecclesial reciprocity ("by" and "for" the Church)
  reciprocity : EcclesialReciprocity
  oneMysticalPersonWithHead : Bool
  -- CCC 1119 & 1120: Common vs. ordained priesthood & apostolic service bond
  hasBaptismalPriesthood : Person → Prop
  hasOrdainedPriesthood : Person → Prop
  baptismalEnabledBy : SacramentKind → Bool
  ordainedEnabledBy : SacramentKind → Bool
  enabledByBaptismAndConfirmation : ∀ p, hasBaptismalPriesthood p → Prop
  ordainedNourishesWithWordAndGrace : ∀ p, hasOrdainedPriesthood p → Prop
  ministerialBond : MinisterialServiceBond
  guaranteesChristHimselfActs : Bool
  -- CCC 1121: Indelible sacramental character across all 7 sacraments
  characterOf : SacramentKind → IndelibleCharacterState
  characterEffects : SacramentKind → CharacterSealEffects
  -- CCC 1122..1126: Evangelization, purpose, lex orandi, rite custody, ecumenism
  evangelization : EvangelizationSacramentLink
  purpose : SacramentalPurposeAndFaith
  apostolicDeposit : FaithContent
  liturgicalConfession : FaithContent
  churchFaithPrecedesIndividualFaith : Bool
  liturgyConstitutiveOfTradition : Bool
  mayModifyRiteArbitrarily : RiteAgentKind → Rite → Bool
  modificationFollowsObedienceAndReverence : RiteAgentKind → Rite → Bool
  ecumenical : EcumenicalCriterion
  -- CCC 1127..1128: Trinitarian efficacy & ex opere operato
  efficacy : SacramentalEfficacy
  exOpereOperato : ExOpereOperatoLaw
  -- CCC 1129: Ordinary necessity, sanctifying grace, & extraordinary grace channels
  hasSanctifyingGrace : Person → Prop
  isBeliever : Person → Prop
  necessaryForSalvation : Person → Prop
  properGracePerSacrament : SacramentKind → Person → Prop
  graceProfileOf : SacramentKind → SacramentalGraceProfile
  extraordinaryWitness : ExtraordinaryGraceWitness
  -- CCC 1130: Eschatological orientation & Thomistic threefold temporal sign
  celebratedUntilParousia : Bool
  drawnBySpiritMaranaTha : Bool
  guaranteeAndForetasteOfEternalLife : Bool
  sharesNowInEverlastingLife : Bool
  commemoratesPassion : TemporalSignAxis
  demonstratesGrace : TemporalSignAxis
  prefiguresFutureGlory : TemporalSignAxis
  signHasTemporalAspect : SignTemporalAspect → Bool
  -- External *In Brief* bridge targets (`1131, 1133, 1134`) kept unconstrained in Model
  visibleRitesMakePresentProperGraces : Prop
  spiritPreparesByWordInDisposedHearts : Prop
  personalFruitLifeForGodInChrist : Prop
  personLivesForGodInChrist : Person → Prop
  ecclesialFruitIncreaseInCharity : Prop
  ecclesialFruitMissionOfWitness : Prop

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Canonical locked Body doctrine strictly scoped to `CCC 1113..1130`
(`inBriefBlock_35.bodyIds`), leaving *In Brief* bridge targets (`IP-1700` .. `IP-1704`)
outside the body.
-/
structure CanonicalPaschalMysteryInSacramentsBody
    (M : CanonicalPaschalMysteryInSacramentsModel) : Prop where
  /--
  @provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
  @provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
  Shared Trinitarian, Chalcedonian, ecclesial, and eschatological ontology coherence plus
  non-degenerate cluster carrier separation (`paschalElementA ≠ paschalElementB`).
  -/
  sharedOntologyCoherence :
    M.liturgy.trinity = M.trinity ∧
    M.hypostaticUnion.trinity = M.trinity ∧
    M.masterwork.trinity = M.trinity ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.ecclesial.isCanonical = true ∧
    M.liturgy.isCanonical = true ∧
    M.paschalElementA ≠ M.paschalElementB
  /--
  @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
  @provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
  @provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
  Seven-sacrament centrality, dominical institution, threefold attestation, and faithful
  non-inventive ecclesial discernment.
  -/
  institutionAndDiscernmentCoherence :
    M.liturgicalCenter.isOrdered = true ∧
    M.taxonomy.isCanonical = true ∧
    (∀ s : SacramentKind, M.institutedByChrist s = true) ∧
    (∀ a : InstitutionAttestation, M.attestedBy a = true) ∧
    M.allSevenNewLaw = true ∧
    M.discernment.isFaithfulStewardship = true ∧
    M.analogousToScriptureCanonAndDogma = true ∧
    M.faithfulStewardOfDispensation = true
  /--
  @provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
  @provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
  Earthly anticipation and Paschal passage into sacramental mysteries (distinct phases,
  uniform salvific power, Spirit-wrought masterworks of the new covenant).
  -/
  paschalFoundationCoherence :
    M.foundationFlags.isCanonical = true ∧
    M.masterwork.isCanonical = true ∧
    M.earthlyPublic ≠ M.ecclesialMystery ∧
    M.anticipates M.earthlyHidden M.paschalCore ∧
    M.anticipates M.earthlyPublic M.paschalCore ∧
    M.passesOverInto M.paschalCore M.ecclesialMystery ∧
    M.salvificPower M.earthlyHidden ∧
    M.salvificPower M.earthlyPublic ∧
    M.salvificPower M.paschalCore ∧
    M.salvificPower M.ecclesialMystery
  /--
  @provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
  @provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
  @provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
  Ecclesial reciprocity, organic distinction between common baptismal priesthood and
  ordained ministry (`ordained → baptismal` with distinct non-collapsed witnesses), and
  non-replacing apostolic service bond.
  -/
  ecclesialAndPriesthoodCoherence :
    M.reciprocity.isComplete = true ∧
    M.oneMysticalPersonWithHead = true ∧
    M.baptismalEnabledBy .baptism = true ∧
    M.baptismalEnabledBy .confirmation = true ∧
    M.ordainedEnabledBy .holyOrders = true ∧
    M.ordainedEnabledBy .baptism = false ∧
    (∀ p : M.Person, M.hasOrdainedPriesthood p → M.hasBaptismalPriesthood p) ∧
    M.ministerialBond.isCanonical = true ∧
    M.guaranteesChristHimselfActs = true ∧
    M.witnessLay ≠ M.witnessOrdained ∧
    M.witnessOrdained ≠ M.witnessUnworthyOrdained ∧
    M.witnessLay ≠ M.witnessUnbaptized ∧
    M.hasBaptismalPriesthood M.witnessLay ∧
    ¬ M.hasOrdainedPriesthood M.witnessLay ∧
    M.hasOrdainedPriesthood M.witnessOrdained ∧
    M.hasOrdainedPriesthood M.witnessUnworthyOrdained ∧
    ¬ M.hasBaptismalPriesthood M.witnessUnbaptized
  /--
  @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
  Exact alignment of sacramental character and non-repeatability across all seven
  sacraments (both positive seals and negative non-character rites).
  -/
  characterCoherence :
    (∀ s : SacramentKind,
      (M.characterOf s).isCanonical = true ∧ (M.characterOf s).sacrament = s) ∧
    (∀ s : SacramentKind,
      s.hasCharacter = true → (M.characterEffects s).isCanonical = true)
  /--
  @provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
  @provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
  @provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
  @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
  @provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
  Word/faith preparation, threefold purpose, *lex orandi* fidelity to the apostolic
  deposit, non-arbitrary rite custody, and ecumenical dialogue criterion.
  -/
  faithLexOrandiCoherence :
    M.evangelization.isOrdered = true ∧
    M.purpose.isComplete = true ∧
    M.liturgicalConfession = M.apostolicDeposit ∧
    M.churchFaithPrecedesIndividualFaith = true ∧
    M.liturgyConstitutiveOfTradition = true ∧
    (∀ a r, M.mayModifyRiteArbitrarily a r = false) ∧
    (∀ a r, M.modificationFollowsObedienceAndReverence a r = true →
      a = .supremeEcclesialAuthority) ∧
    M.ecumenical.isCanonical = true
  /--
  @provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
  @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
  Trinitarian efficacy, orthodox *ex opere operato* law, concrete event witnesses
  (worthy/fruitful, unworthy-vainglorious/still-valid-and-fruitful, obex/unfruitful,
  invalid non-Trinitarian form), and moral-vs-sacramental split on vainglorious ministry.
  -/
  efficacyAndExOpereOperatoCoherence :
    M.efficacy.isCanonical = true ∧
    M.exOpereOperato.isOrthodox = true ∧
    (M.toSacramentalConfig M.holyMinisterEvent).minister.isInStateOfGrace = true ∧
    (M.toSacramentalConfig M.holyMinisterEvent).isValid = true ∧
    (M.toSacramentalConfig M.holyMinisterEvent).isLicit = true ∧
    (M.toSacramentalConfig M.holyMinisterEvent).isFruitful = true ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).minister.isInStateOfGrace = false ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).isValid = true ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).isFruitful = true ∧
    (M.toSacramentalConfig M.obexUnfruitfulEvent).isValid = true ∧
    (M.toSacramentalConfig M.obexUnfruitfulEvent).isFruitful = false ∧
    (M.toSacramentalConfig M.obexUnfruitfulEvent).recipient.freeOfMoralObstacle = false ∧
    (M.toSacramentalConfig M.invalidFormEvent).isValid = false ∧
    (M.toKernelAct M.vaingloriousMinisterAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.vaingloriousMinisterAct).intention.voluntary.satisfiesChurchIntention = true ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).intention.voluntary =
      (M.toKernelAct M.vaingloriousMinisterAct).intention.voluntary
  /--
  @provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
  Ordinary necessity for believers, grace-status separation, proper grace profiles for
  all seven sacraments, and compatibility with extraordinary non-sacramental grace.
  -/
  salvationNecessityCoherence :
    (∀ p : M.Person, M.isBeliever p → M.necessaryForSalvation p) ∧
    (∀ s : SacramentKind,
      (M.graceProfileOf s).isCanonical = true ∧ (M.graceProfileOf s).sacrament = s) ∧
    M.extraordinaryWitness.isCanonical = true ∧
    M.hasSanctifyingGrace M.witnessOrdained ∧
    ¬ M.hasSanctifyingGrace M.witnessUnworthyOrdained ∧
    ¬ M.hasSanctifyingGrace M.witnessUnbaptized
  /--
  @provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
  Eschatological horizon and pairwise-distinct Thomistic threefold temporal sign structure.
  -/
  eschatologicalSignCoherence :
    M.celebratedUntilParousia = true ∧
    M.drawnBySpiritMaranaTha = true ∧
    M.guaranteeAndForetasteOfEternalLife = true ∧
    M.sharesNowInEverlastingLife = true ∧
    M.commemoratesPassion = .commemorativePastPassion ∧
    M.demonstratesGrace = .demonstrativePresentGrace ∧
    M.prefiguresFutureGlory = .prefigurativeFutureGlory ∧
    (∀ t : SignTemporalAspect, M.signHasTemporalAspect t = true)

/-! ## Section 3: Substantive Doctrinal Theorems (`CCC 1113..1130`) -/

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Anti-Donatist *ex opere operato* invariance over `Kernel.SacramentalConfig`.
-/
theorem canonical_ex_opere_operato_minister_holiness_invariance
    (cfg : SacramentalConfig) (g : Bool) :
    let cfg' := { cfg with minister := { cfg.minister with isInStateOfGrace := g } }
    cfg'.isValid = cfg.isValid ∧
    (evaluateSacrament cfg').character = (evaluateSacrament cfg).character :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.ex_opere_operato_minister_holiness_invariance
    cfg g

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Inside any canonical model, the unworthy minister's vainglorious act is personally
objectively evil yet satisfies ecclesial intention and produces a valid, fruitful rite.
-/
theorem canonical_vainglorious_ministry_split
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) :
    (M.toKernelAct M.vaingloriousMinisterAct).evaluateObjective = .morallyEvil ∧
    (M.toKernelAct M.vaingloriousMinisterAct).intention.voluntary.satisfiesChurchIntention = true ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).minister.isInStateOfGrace = false ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).isValid = true ∧
    (M.toSacramentalConfig M.unworthyMinisterEvent).isFruitful = true ∧
    ¬ M.hasSanctifyingGrace M.witnessUnworthyOrdained ∧
    M.hasOrdainedPriesthood M.witnessUnworthyOrdained := by
  have he := B.efficacyAndExOpereOperatoCoherence
  have hs := B.salvationNecessityCoherence
  have hp := B.ecclesialAndPriesthoodCoherence
  exact ⟨he.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
An obstacle in the recipient blocks fruitfulness even while leaving validity intact.
-/
theorem canonical_obex_blocks_fruit_despite_validity
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) :
    (M.toSacramentalConfig M.obexUnfruitfulEvent).isValid = true ∧
    (M.toSacramentalConfig M.obexUnfruitfulEvent).isFruitful = false ∧
    (M.toSacramentalConfig M.obexUnfruitfulEvent).recipient.freeOfMoralObstacle = false := by
  have he := B.efficacyAndExOpereOperatoCoherence
  exact ⟨he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Exact character classification across all seven sacraments: strictly Baptism, Confirmation,
and Holy Orders imprint an indelible, non-repeatable character; the other four do not.
-/
theorem canonical_character_exact_iff_kernel
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) (s : SacramentKind) :
    ((M.characterOf s).hasCharacter = true ↔
      s = .baptism ∨ s = .confirmation ∨ s = .holyOrders) ∧
    ((M.characterOf s).hasCharacter = true →
      (M.characterOf s).remainsForever = true ∧ (M.characterOf s).repeatable = false) := by
  have hc := B.characterCoherence.1 s
  have hcan := hc.1
  have hsac := hc.2
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.IndelibleCharacterState.isCanonical,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcan
  have hch_eq : (M.characterOf s).hasCharacter = s.hasCharacter :=
    hcan.1.1.trans (congrArg SacramentKind.hasCharacter hsac)
  constructor
  · rw [hch_eq]; exact (character_imprinting_subset s).1
  · intro hch
    rcases hcan.2 with hfalse | hprops
    · rw [hch] at hfalse; cases hfalse
    · exact ⟨hprops.1.2, hprops.2⟩

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Losing active sanctifying grace never erases a sacrament's indelible character seal.
-/
theorem canonical_character_survives_grace_loss
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) (s : SacramentKind) :
    let after := FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.loseActiveGrace
      (M.characterOf s)
    after.hasCharacter = (M.characterOf s).hasCharacter ∧
    after.remainsForever = (M.characterOf s).remainsForever ∧
    after.repeatable = (M.characterOf s).repeatable ∧
    after.isCanonical = true := by
  have h := FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.character_survives_loss_of_grace
    (M.characterOf s)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (B.characterCoherence.1 s).1⟩

/--
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Faithful ecclesial stewardship identifies strictly seven sacraments and forbids inventing
new ones.
-/
theorem canonical_stewardship_forbids_invention
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) :
    M.discernment.inventsNewSacraments = false ∧
    M.discernment.strictSevenIdentified = true ∧
    M.liturgicalCenter.enumeratedCount = 7 := by
  have hi := B.institutionAndDiscernmentCoherence
  have hst := FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.stewardship_forbids_invention
    hi.2.2.2.2.2.1
  have hlc := hi.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.LiturgicalCenter.isOrdered,
    Bool.and_eq_true, beq_iff_eq] at hlc
  exact ⟨hst.1, hst.2, hlc.1.2⟩

/--
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
No agent may modify a sacramental rite arbitrarily; lawful adaptation belongs strictly to
supreme ecclesial authority acting in obedience and reverence.
-/
theorem canonical_rite_modification_guardrails
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) (a : RiteAgentKind) (r : M.Rite) :
    M.mayModifyRiteArbitrarily a r = false ∧
    (M.modificationFollowsObedienceAndReverence a r = true →
      a = .supremeEcclesialAuthority) :=
  ⟨B.faithLexOrandiCoherence.2.2.2.2.2.1 a r,
   B.faithLexOrandiCoherence.2.2.2.2.2.2.1 a r⟩

/--
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Ordinary sacramental necessity for believers remains compatible with God's sovereign freedom
to confer baptismal fruits extraordinarily outside the visible rite.
-/
theorem canonical_ordinary_necessity_compatible_with_extraordinary
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) (p : M.Person) (hbel : M.isBeliever p) :
    M.necessaryForSalvation p ∧
    M.extraordinaryWitness.isSacrament = false ∧
    M.extraordinaryWitness.confersFruitsOfBaptism = true ∧
    M.extraordinaryWitness.divineFreedomNotBound = true := by
  have hs := B.salvationNecessityCoherence
  have he := hs.2.2.1
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at he
  exact ⟨hs.1 p hbel, he.1.1.1, he.1.1.2, he.2⟩

/--
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Pairwise non-collapse of the Thomistic threefold temporal sign referents.
-/
theorem canonical_threefold_sign_axes_distinct
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) :
    M.commemoratesPassion ≠ M.demonstratesGrace ∧
    M.demonstratesGrace ≠ M.prefiguresFutureGlory ∧
    M.commemoratesPassion ≠ M.prefiguresFutureGlory := by
  have he := B.eschatologicalSignCoherence
  rw [he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! ## Section 4: Dual-Blind Adjudication Correspondence & Divergence Witnesses -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Sound projection from the canonical adjudicated model and body into Track A's
`PaschalSacramentsSystem`.
-/
def canonicalBody_to_blindASystem
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (B : CanonicalPaschalMysteryInSacramentsBody M) : BlindASystem :=
  let hlc := B.institutionAndDiscernmentCoherence.1
  let hinst := B.institutionAndDiscernmentCoherence
  let hrec := B.ecclesialAndPriesthoodCoherence.1
  let hmb := B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.1
  let hev := B.faithLexOrandiCoherence.1
  let hpur := B.faithLexOrandiCoherence.2.1
  let hecu := B.faithLexOrandiCoherence.2.2.2.2.2.2.2
  let heff := B.efficacyAndExOpereOperatoCoherence.1
  let hex := B.efficacyAndExOpereOperatoCoherence.2.1
  let hgp := (B.salvationNecessityCoherence.2.1 .baptism).1
  { Person := M.Person
    Rite := M.Rite
    liturgy := M.liturgy
    foundation := M.foundationFlags
    institution :=
      { liturgyCentersOnEucharistAndSeven := M.liturgicalCenter.eucharistAtCenter
        taxonomy := M.taxonomy
        institutedByChrist := M.institutedByChrist
        attestedBy := M.attestedBy
        churchDiscernsGraduallyBySpirit := M.discernment.guidedByHolySpirit
        analogousToScriptureCanonAndDogma := M.analogousToScriptureCanonAndDogma
        faithfulStewardOfDispensation := M.faithfulStewardOfDispensation
        strictSacramentCount := M.liturgicalCenter.enumeratedCount }
    ecclesial :=
      { churchIsSacramentOfChristBySpirit := M.reciprocity.byTheChurch_instrumentOfChrist
        sacramentsMakeChurchByCommunion := M.reciprocity.forTheChurch_buildsUpCommunity
        eucharistSupremeCommunionSign := M.reciprocity.eucharistExemplary
        oneMysticalPersonWithHead := M.oneMysticalPersonWithHead
        hasBaptismalPriesthood := M.hasBaptismalPriesthood
        hasOrdainedPriesthood := M.hasOrdainedPriesthood
        enabledByBaptismAndConfirmation := M.enabledByBaptismAndConfirmation
        ordainedNourishesWithWordAndGrace := M.ordainedNourishesWithWordAndGrace
        ministerialServesBaptismal := M.ministerialBond.servesBaptismalPriesthood
        apostolicSuccessionTiesToChrist := M.ministerialBond.apostolicSuccessionLine
        guaranteesChristHimselfActs := M.guaranteesChristHimselfActs
        actsInPersonaChristi := M.ministerialBond.actsInNameAndPersonOfChrist
        ordainedImpliesBaptismal := B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.1 }
    characterEffects := M.characterEffects
    faithLex :=
      { missionToBaptizeInsideEvangelization := M.evangelization.baptismalMissionInsideEvangelization
        wordAndFaithPrepareSacraments := M.evangelization.faithAssentPrepares
        preachingRequiredForSacramentalMinistry := M.evangelization.preachingWordRequired
        purposeSanctifiesBuildsBodyWorshipsGod :=
          M.purpose.sanctifiesHumanity && M.purpose.buildsUpBodyOfChrist &&
          M.purpose.rendersWorshipToGod
        signsInstructByWordsAndObjects := M.purpose.instructsAsSign
        presupposesNourishesStrengthensExpressesFaith :=
          M.purpose.presupposesFaith && M.purpose.nourishesFaith &&
          M.purpose.strengthensFaith && M.purpose.expressesFaith
        churchFaithPrecedesIndividualFaith := M.churchFaithPrecedesIndividualFaith
        lexOrandiEqualsLexCredendi := true
        liturgyConstitutiveOfLivingTradition := M.liturgyConstitutiveOfTradition
        essentialCriterionForEcumenicalDialogue := M.ecumenical.lexOrandiEssentialForDialogue
        mayModifyRiteArbitrarily := M.mayModifyRiteArbitrarily
        modificationFollowsObedienceAndReverence := M.modificationFollowsObedienceAndReverence
        noArbitraryModification := B.faithLexOrandiCoherence.2.2.2.2.2.1
        onlySupremeAuthorityMayAdapt := B.faithLexOrandiCoherence.2.2.2.2.2.2.1 }
    efficacy :=
      { confersSignifiedGraceWhenWorthy := M.efficacy.confersSignifiedGrace
        christHimselfActsInSacraments := M.efficacy.christHimselfAtWork
        fatherAlwaysHearsChurchEpiclesis := M.efficacy.fatherAlwaysHearsChurchPrayer
        spiritTransformsIntoDivineLife := M.efficacy.spiritTransformsIntoDivineLife
        exOpereOperatoByChristsWork := M.exOpereOperato.byChristsOnceForAllWork
        notWroughtByHumanRighteousness := M.exOpereOperato.notByHumanRighteousness
        fruitsDependOnRecipientDisposition := M.exOpereOperato.fruitsDependOnRecipientDisposition
        isBeliever := M.isBeliever
        necessaryForSalvation := M.necessaryForSalvation
        ordinaryNecessityForBelievers := B.salvationNecessityCoherence.1
        properGracePerSacrament := M.properGracePerSacrament
        healsAndConformsToSon :=
          (M.graceProfileOf .baptism).healsAndTransforms &&
          (M.graceProfileOf .baptism).conformsToSonOfGod
        adoptionMakesPartakerOfDivineNature :=
          (M.graceProfileOf .baptism).filialAdoptionAndDivineParticipation
        celebratedUntilParousia := M.celebratedUntilParousia
        guaranteeAndForetasteOfEternalLife := M.guaranteeAndForetasteOfEternalLife
        signHasTemporalAspect := M.signHasTemporalAspect
        allThreeTemporalAspects := B.eschatologicalSignCoherence.2.2.2.2.2.2.2 }
    extraordinaryWitness := M.extraordinaryWitness
    liturgyCanonical := B.sharedOntologyCoherence.2.2.2.2.2.2.2.1
    foundationCanonical := B.paschalFoundationCoherence.1
    institutionCanonical := by
      simp only [FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InstitutionAndDiscernment.isCanonical,
        Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.LiturgicalCenter.isOrdered,
        Bool.and_eq_true, beq_iff_eq] at hlc
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialDiscernment.isFaithfulStewardship,
        Bool.and_eq_true, Bool.not_eq_true'] at hinst
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlc.1.1, hinst.2.1⟩, fun s _ => hinst.2.2.1 s⟩,
        hinst.2.2.2.1 .sacredScripture⟩, hinst.2.2.2.1 .apostolicTradition⟩,
        hinst.2.2.2.1 .patristicConsensus⟩, hinst.2.2.2.2.2.1.1.1.1.1.1⟩,
        hinst.2.2.2.2.2.2.1⟩, hinst.2.2.2.2.2.2.2⟩, hlc.1.2⟩
    characterCanonical := B.characterCoherence.2
    extraordinaryCanonical := B.salvationNecessityCoherence.2.2.1
    ecclesialCommunionHolds := by
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialReciprocity.isComplete,
        Bool.and_eq_true] at hrec
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.MinisterialServiceBond.isCanonical,
        Bool.and_eq_true, Bool.not_eq_true'] at hmb
      exact ⟨hrec.1.1.1.1, hrec.1.1.2, hrec.2,
        B.ecclesialAndPriesthoodCoherence.2.1,
        hmb.1.1.1.1.1, hmb.1.1.1.1.2,
        B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.2.1,
        hmb.1.1.2⟩
    faithLexHolds := by
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EvangelizationSacramentLink.isOrdered,
        Bool.and_eq_true] at hev
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalPurposeAndFaith.isComplete,
        Bool.and_eq_true] at hpur
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcumenicalCriterion.isCanonical,
        Bool.and_eq_true] at hecu
      exact ⟨hev.1.2, hev.1.1.2, hev.1.1.1,
        by simp [hpur.1.1.1.1.1.1.1, hpur.1.1.1.1.1.1.2, hpur.1.1.1.1.1.2],
        hpur.1.1.1.1.2,
        by simp [hpur.1.1.1.2, hpur.1.1.2, hpur.1.2, hpur.2],
        B.faithLexOrandiCoherence.2.2.2.1,
        rfl,
        B.faithLexOrandiCoherence.2.2.2.2.1,
        hecu.1.2⟩
    efficacyHolds := by
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalEfficacy.isCanonical,
        Bool.and_eq_true] at heff
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw.isOrthodox,
        Bool.and_eq_true] at hex
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile.isCanonical,
        Bool.and_eq_true] at hgp
      exact ⟨heff.1.1.1.1, heff.1.1.1.2, heff.1.1.2, heff.2,
        hex.1.1.1.1, hex.1.1.1.2, hex.2,
        by simp [hgp.1.1.1.2, hgp.1.1.2],
        hgp.1.2,
        B.eschatologicalSignCoherence.1,
        B.eschatologicalSignCoherence.2.2.1⟩ }

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Sound projection from the canonical adjudicated model and body into Track B's
`PaschalSacramentalSystem`.
-/
noncomputable def canonicalBody_to_blindBSystem
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (B : CanonicalPaschalMysteryInSacramentsBody M) : BlindBSystem :=
  letI : DecidablePred M.hasOrdainedPriesthood :=
    fun p => Classical.propDecidable (M.hasOrdainedPriesthood p)
  { liturgicalCenter := M.liturgicalCenter
    institution :=
      { institutedByChrist := M.institutedByChrist
        witnessedBy := fun
          | .sacredScripture => M.attestedBy .sacredScripture
          | .apostolicTradition => M.attestedBy .apostolicTradition
          | .patristicConsensus => M.attestedBy .patristicConsensus
        allSevenNewLaw := M.allSevenNewLaw }
    foundation :=
      { Phase := M.Phase
        earthlyHidden := M.earthlyHidden
        earthlyPublic := M.earthlyPublic
        paschalCore := M.paschalCore
        ecclesialMystery := M.ecclesialMystery
        anticipates := M.anticipates
        passesOverInto := M.passesOverInto
        salvificPower := M.salvificPower
        distinctEarthlyAndMystery := B.paschalFoundationCoherence.2.2.1
        hiddenAnticipatesPaschal := B.paschalFoundationCoherence.2.2.2.1
        publicAnticipatesPaschal := B.paschalFoundationCoherence.2.2.2.2.1
        paschalPassesToMystery := B.paschalFoundationCoherence.2.2.2.2.2.1
        earthlySalvific :=
          ⟨B.paschalFoundationCoherence.2.2.2.2.2.2.1,
           B.paschalFoundationCoherence.2.2.2.2.2.2.2.1⟩
        paschalSalvific := B.paschalFoundationCoherence.2.2.2.2.2.2.2.2.1
        mysterySalvific := B.paschalFoundationCoherence.2.2.2.2.2.2.2.2.2 }
    masterwork := M.masterwork
    discernment := M.discernment
    reciprocity := M.reciprocity
    community :=
      { Person := M.Person
        unitedWithChristHead := M.oneMysticalPersonWithHead
        baptismalEnabledBy := M.baptismalEnabledBy
        ordainedEnabledBy := M.ordainedEnabledBy
        participationOf := fun p =>
          if M.hasOrdainedPriesthood p then .ordainedMinisterial else .baptismalCommon
        witnessLay := M.witnessLay
        witnessOrdained := M.witnessOrdained
        layIsBaptismal := by
          have hno : ¬ M.hasOrdainedPriesthood M.witnessLay :=
            B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp [hno]
        ordainedIsMinisterial := by
          have ho : M.hasOrdainedPriesthood M.witnessOrdained :=
            B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp [ho]
        distinctRoles := B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.2.2.1 }
    ministerialBond := M.ministerialBond
    characterOf := M.characterOf
    evangelization := M.evangelization
    purpose := M.purpose
    lexOrandi :=
      { FaithContent := M.FaithContent
        apostolicDeposit := M.apostolicDeposit
        liturgicalConfession := M.liturgicalConfession
        churchFaithPrecedesBeliever := M.churchFaithPrecedesIndividualFaith
        prayerRuleMatchesFaithRule := B.faithLexOrandiCoherence.2.2.1
        liturgyConstitutiveOfTradition := M.liturgyConstitutiveOfTradition }
    ecumenical := M.ecumenical
    efficacy := M.efficacy
    exOpereOperato := M.exOpereOperato
    graceProfileOf := M.graceProfileOf
    temporalSign :=
      { celebratedUntilChristReturns := M.celebratedUntilParousia
        drawnBySpiritMaranaTha := M.drawnBySpiritMaranaTha
        presentGuaranteeOfInheritance := M.guaranteeAndForetasteOfEternalLife
        sharesNowInEverlastingLife := M.sharesNowInEverlastingLife
        commemoratesPassion := M.commemoratesPassion
        demonstratesGrace := M.demonstratesGrace
        prefiguresFutureGlory := M.prefiguresFutureGlory
        pastAxisValid := B.eschatologicalSignCoherence.2.2.2.2.1
        presentAxisValid := B.eschatologicalSignCoherence.2.2.2.2.2.1
        futureAxisValid := B.eschatologicalSignCoherence.2.2.2.2.2.2.1 }
    validHolyMinisterFruitful := M.toSacramentalConfig M.holyMinisterEvent
    validUnworthyMinisterFruitful := M.toSacramentalConfig M.unworthyMinisterEvent
    validObexUnfruitful := M.toSacramentalConfig M.obexUnfruitfulEvent
    centerOk := B.institutionAndDiscernmentCoherence.1
    institutionOk := by
      have hi := B.institutionAndDiscernmentCoherence
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ChristInstitutionRecord.isCanonical,
        Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨⟨⟨fun s _ => hi.2.2.1 s, hi.2.2.2.1 .sacredScripture⟩,
        hi.2.2.2.1 .apostolicTradition⟩, hi.2.2.2.1 .patristicConsensus⟩, hi.2.2.2.2.1⟩
    masterworkOk := B.paschalFoundationCoherence.2.1
    discernmentOk := B.institutionAndDiscernmentCoherence.2.2.2.2.2.1
    reciprocityOk := B.ecclesialAndPriesthoodCoherence.1
    communityOk := by
      have hp := B.ecclesialAndPriesthoodCoherence
      simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.PriestlyCommunity.isStructured,
        Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨⟨⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2.1⟩, hp.2.2.2.2.1⟩, hp.2.2.2.2.2.1⟩
    ministerialBondOk := B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.1
    characterOk := B.characterCoherence.1
    evangelizationOk := B.faithLexOrandiCoherence.1
    purposeOk := B.faithLexOrandiCoherence.2.1
    lexOrandiOk := by
      simp [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.LexOrandiStructure.isCoherent,
        B.faithLexOrandiCoherence.2.2.2.1, B.faithLexOrandiCoherence.2.2.2.2.1]
    ecumenicalOk := B.faithLexOrandiCoherence.2.2.2.2.2.2.2
    efficacyOk := B.efficacyAndExOpereOperatoCoherence.1
    exOpereOperatoOk := B.efficacyAndExOpereOperatoCoherence.2.1
    graceProfileOk := B.salvationNecessityCoherence.2.1
    temporalSignOk := by
      have he := B.eschatologicalSignCoherence
      simp [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ThreefoldTemporalSign.isEschatological,
        he.1, he.2.1, he.2.2.1, he.2.2.2.1]
    holyMinisterOk := by
      have he := B.efficacyAndExOpereOperatoCoherence
      exact ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.2.1⟩
    unworthyMinisterOk := by
      have he := B.efficacyAndExOpereOperatoCoherence
      exact ⟨he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1⟩
    obexOk := by
      have he := B.efficacyAndExOpereOperatoCoherence
      exact ⟨he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.2.1⟩ }

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Exact agreement between Track A and Track B anti-Donatist *ex opere operato* theorems.
-/
theorem blindA_and_blindB_agree_ex_opere_operato
    (cfg : SacramentalConfig) (g1 g2 : Bool) :
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g1 } }).isValid =
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g2 } }).isValid := by
  have h1 :=
    (FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.ex_opere_operato_minister_holiness_invariance
      cfg g1).1
  have h2 :=
    (FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.ex_opere_operato_minister_holiness_invariance
      cfg g2).1
  exact (h1.trans h2.symm).trans
    (FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ex_opere_operato_invariance
      cfg g2 g2)

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Exact agreement between Track A and Track B on the three character-imprinting sacraments.
-/
theorem blindA_and_blindB_agree_character_subset (s : SacramentKind) :
    ((s.hasCharacter = true ↔ s = .baptism ∨ s = .confirmation ∨ s = .holyOrders) ∧
      (s.hasCharacter = true → s.isRepeatable = false)) :=
  FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.character_sacraments_exact_iff s

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Formal witness for `DIV-P2-0304`: Track A only constrains `characterEffects s` when
`s.hasCharacter = true`, so a Track A witness can assign `indeliblePermanent = true` to
`.eucharist` even though `.eucharist.hasCharacter = false`, whereas `CanonicalBody` blocks
that via `characterCoherence.1` (adopted from Track B).
-/
theorem divergence_DIV_P2_0304_blindA_allows_eucharist_seal :
    (FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.witnessPaschalSacramentsSystem.characterEffects
      .eucharist).indeliblePermanent = true ∧
    SacramentKind.eucharist.hasCharacter = false :=
  ⟨rfl, rfl⟩

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
Formal witness for `DIV-P2-0303`: in Track B's `canonicalBlindBWitness`, the exclusive
function `participationOf` assigns `.ordainedMinisterial` (not `.baptismalCommon`) to an
ordained witness, so `ordained → baptismal` must be carried separately (adopted from Track A).
-/
theorem divergence_DIV_P2_0303_blindB_exclusive_priesthood_tag :
    let w := FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.canonicalBlindBWitness
    w.community.participationOf w.community.witnessOrdained = .ordainedMinisterial ∧
    w.community.participationOf w.community.witnessOrdained ≠ .baptismalCommon :=
  ⟨rfl, by intro h; cases h⟩

/-! ## Section 5: *In Brief* Block `B35` (`CCC 1131..1134`) & Entailment Theorems -/

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Locked *In Brief* target bundle for `B35` (`CCC 1131..1134`), matching Blind A's structured
clauses while grounding personal fruit directly on `M.hasSanctifyingGrace` /
`M.personLivesForGodInChrist`.
-/
structure PaschalMysteryInBriefPredicates
    (M : CanonicalPaschalMysteryInSacramentsModel) : Prop where
  /-- @provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL -/
  inBrief1131 :
    M.efficacy.confersSignifiedGrace = true ∧
    M.exOpereOperato.byChristsOnceForAllWork = true ∧
    (∀ s : SacramentKind, M.institutedByChrist s = true) ∧
    M.faithfulStewardOfDispensation = true ∧
    M.reciprocity.byTheChurch_instrumentOfChrist = true ∧
    M.efficacy.spiritTransformsIntoDivineLife = true ∧
    (∀ s : SacramentKind, (M.graceProfileOf s).filialAdoptionAndDivineParticipation = true) ∧
    M.visibleRitesMakePresentProperGraces ∧
    M.exOpereOperato.fruitsDependOnRecipientDisposition = true
  /-- @provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL -/
  inBrief1132 :
    M.oneMysticalPersonWithHead = true ∧
    M.ministerialBond.servesBaptismalPriesthood = true ∧
    (∀ p : M.Person, M.hasOrdainedPriesthood p → M.hasBaptismalPriesthood p)
  /-- @provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL -/
  inBrief1133 :
    M.spiritPreparesByWordInDisposedHearts ∧
    M.purpose.presupposesFaith = true ∧
    M.purpose.nourishesFaith = true ∧
    M.purpose.strengthensFaith = true ∧
    M.purpose.expressesFaith = true
  /-- @provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL -/
  inBrief1134 :
    M.personalFruitLifeForGodInChrist ∧
    (∀ p : M.Person, M.hasSanctifyingGrace p → M.personLivesForGodInChrist p) ∧
    M.ecclesialFruitIncreaseInCharity ∧
    M.ecclesialFruitMissionOfWitness

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1131`, explicitly consuming `IP-1700`.
-/
theorem body_entails_inBrief1131
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M)
    (ip1700 : IP1700_VisibleRitesMakePresentProperGrace
      (M.foundationFlags.visibleActsPassIntoMysteries = true)
      (M.purpose.instructsAsSign = true)
      (M.efficacy.confersSignifiedGrace = true)
      (∀ s : SacramentKind, (M.graceProfileOf s).properToThisSacrament = true)
      M.visibleRitesMakePresentProperGraces) :
    M.efficacy.confersSignifiedGrace = true ∧
    M.exOpereOperato.byChristsOnceForAllWork = true ∧
    (∀ s : SacramentKind, M.institutedByChrist s = true) ∧
    M.faithfulStewardOfDispensation = true ∧
    M.reciprocity.byTheChurch_instrumentOfChrist = true ∧
    M.efficacy.spiritTransformsIntoDivineLife = true ∧
    (∀ s : SacramentKind, (M.graceProfileOf s).filialAdoptionAndDivineParticipation = true) ∧
    M.visibleRitesMakePresentProperGraces ∧
    M.exOpereOperato.fruitsDependOnRecipientDisposition = true := by
  have heff := B.efficacyAndExOpereOperatoCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalEfficacy.isCanonical,
    Bool.and_eq_true] at heff
  have hex := B.efficacyAndExOpereOperatoCoherence.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw.isOrthodox,
    Bool.and_eq_true] at hex
  have hrec := B.ecclesialAndPriesthoodCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialReciprocity.isComplete,
    Bool.and_eq_true] at hrec
  have hf := B.paschalFoundationCoherence.1
  simp only [FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.PaschalMysteryFoundation.isCanonical,
    Bool.and_eq_true] at hf
  have hpur := B.faithLexOrandiCoherence.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalPurposeAndFaith.isComplete,
    Bool.and_eq_true] at hpur
  have hproper : ∀ s : SacramentKind, (M.graceProfileOf s).properToThisSacrament = true := by
    intro s
    have hg := (B.salvationNecessityCoherence.2.1 s).1
    simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile.isCanonical,
      Bool.and_eq_true] at hg
    exact hg.1.1.1.1.2
  have hadopt : ∀ s : SacramentKind,
      (M.graceProfileOf s).filialAdoptionAndDivineParticipation = true := by
    intro s
    have hg := (B.salvationNecessityCoherence.2.1 s).1
    simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile.isCanonical,
      Bool.and_eq_true] at hg
    exact hg.1.2
  exact ⟨heff.1.1.1.1, hex.1.1.1.1,
    B.institutionAndDiscernmentCoherence.2.2.1,
    B.institutionAndDiscernmentCoherence.2.2.2.2.2.2.2,
    hrec.1.1.1.1, heff.2, hadopt,
    ip1700.visibleSignEconomyMakesPresentProperGrace
      hf.1.1.1.2 hpur.1.1.1.1.2 heff.1.1.1.1 hproper,
    hex.2⟩

/--
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
Direct zero-bridge body-to-*In Brief* entailment for `CCC 1132`.
-/
theorem body_entails_inBrief1132
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M) :
    M.oneMysticalPersonWithHead = true ∧
    M.ministerialBond.servesBaptismalPriesthood = true ∧
    (∀ p : M.Person, M.hasOrdainedPriesthood p → M.hasBaptismalPriesthood p) := by
  have hmb := B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.MinisterialServiceBond.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hmb
  exact ⟨B.ecclesialAndPriesthoodCoherence.2.1,
    hmb.1.1.1.1.1,
    B.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1133`, explicitly consuming `IP-1701`.
-/
theorem body_entails_inBrief1133
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M)
    (ip1701 : IP1701_SpiritPreparesHeartsViaWordAndFaith
      (M.foundationFlags.actionsOfHolySpiritInChurch = true)
      (M.evangelization.faithAssentPrepares = true)
      (M.efficacy.spiritTransformsIntoDivineLife = true)
      M.spiritPreparesByWordInDisposedHearts) :
    M.spiritPreparesByWordInDisposedHearts ∧
    M.purpose.presupposesFaith = true ∧
    M.purpose.nourishesFaith = true ∧
    M.purpose.strengthensFaith = true ∧
    M.purpose.expressesFaith = true := by
  have hf := B.paschalFoundationCoherence.1
  simp only [FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.PaschalMysteryFoundation.isCanonical,
    Bool.and_eq_true] at hf
  have hev := B.faithLexOrandiCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EvangelizationSacramentLink.isOrdered,
    Bool.and_eq_true] at hev
  have heff := B.efficacyAndExOpereOperatoCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalEfficacy.isCanonical,
    Bool.and_eq_true] at heff
  have hpur := B.faithLexOrandiCoherence.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalPurposeAndFaith.isComplete,
    Bool.and_eq_true] at hpur
  exact ⟨ip1701.spiritPreparesPriorToReception hf.1.2 hev.1.1.2 heff.2,
    hpur.1.1.1.2, hpur.1.1.2, hpur.1.2, hpur.2⟩

/--
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1134`, explicitly consuming `IP-1702`, `IP-1703`,
and `IP-1704`.
-/
theorem body_entails_inBrief1134
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M)
    (ip1702 : IP1702_FilialUnionAsPersonalLifeForGod
      M.Person
      ((M.graceProfileOf .baptism).filialAdoptionAndDivineParticipation = true)
      M.hasSanctifyingGrace
      M.personalFruitLifeForGodInChrist
      M.personLivesForGodInChrist)
    (ip1703 : IP1703_EcclesialCommunionYieldsCharityIncrease
      (M.reciprocity.forTheChurch_buildsUpCommunity = true)
      (M.purpose.buildsUpBodyOfChrist = true)
      M.ecclesialFruitIncreaseInCharity)
    (ip1704 : IP1704_EvangelizationYieldsMissionOfWitness
      (M.evangelization.baptismalMissionInsideEvangelization = true)
      (M.reciprocity.forTheChurch_buildsUpCommunity = true)
      M.ecclesialFruitMissionOfWitness) :
    M.personalFruitLifeForGodInChrist ∧
    (∀ p : M.Person, M.hasSanctifyingGrace p → M.personLivesForGodInChrist p) ∧
    M.ecclesialFruitIncreaseInCharity ∧
    M.ecclesialFruitMissionOfWitness := by
  have hg := (B.salvationNecessityCoherence.2.1 .baptism).1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile.isCanonical,
    Bool.and_eq_true] at hg
  have hrec := B.ecclesialAndPriesthoodCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EcclesialReciprocity.isComplete,
    Bool.and_eq_true] at hrec
  have hpur := B.faithLexOrandiCoherence.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalPurposeAndFaith.isComplete,
    Bool.and_eq_true] at hpur
  have hev := B.faithLexOrandiCoherence.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.EvangelizationSacramentLink.isOrdered,
    Bool.and_eq_true] at hev
  exact ⟨ip1702.adoptionGroundsPersonalLifeForGod hg.1.2,
    ip1702.graceYieldsPersonalLifeForGod,
    ip1703.communionAndBodyBuildingIncreaseCharity hrec.1.1.2 hpur.1.1.1.1.1.1.2,
    ip1704.evangelizationCommunionGroundsWitness hev.1.2 hrec.1.1.2⟩

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Bundled body-to-*In Brief* (`B35`) entailment theorem explicitly consuming
`PaschalMysteryImplicitPremiseBundle` (`IP-1700` .. `IP-1704`).
-/
theorem body_entails_paschalMystery_inBrief
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M)
    (ips : PaschalMysteryImplicitPremiseBundle
      M.Person
      (M.foundationFlags.visibleActsPassIntoMysteries = true)
      (M.purpose.instructsAsSign = true)
      (M.efficacy.confersSignifiedGrace = true)
      (∀ s : SacramentKind, (M.graceProfileOf s).properToThisSacrament = true)
      M.visibleRitesMakePresentProperGraces
      (M.foundationFlags.actionsOfHolySpiritInChurch = true)
      (M.evangelization.faithAssentPrepares = true)
      (M.efficacy.spiritTransformsIntoDivineLife = true)
      M.spiritPreparesByWordInDisposedHearts
      ((M.graceProfileOf .baptism).filialAdoptionAndDivineParticipation = true)
      M.hasSanctifyingGrace
      M.personalFruitLifeForGodInChrist
      M.personLivesForGodInChrist
      (M.reciprocity.forTheChurch_buildsUpCommunity = true)
      (M.purpose.buildsUpBodyOfChrist = true)
      M.ecclesialFruitIncreaseInCharity
      (M.evangelization.baptismalMissionInsideEvangelization = true)
      M.ecclesialFruitMissionOfWitness) :
    PaschalMysteryInBriefPredicates M :=
  { inBrief1131 := body_entails_inBrief1131 B ips.ip1700
    inBrief1132 := body_entails_inBrief1132 B
    inBrief1133 := body_entails_inBrief1133 B ips.ip1701
    inBrief1134 := body_entails_inBrief1134 B ips.ip1702 ips.ip1703 ips.ip1704 }

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Cross-track equivalence verifying that `CanonicalPaschalMysteryInSacramentsBody` implies
every Track A *In Brief* target structure (`InBrief_1131` .. `InBrief_1134`) given the
identical `IP-1700` .. `IP-1704` bundle.
-/
theorem canonical_inBrief_B35_implies_blindA
    {M : CanonicalPaschalMysteryInSacramentsModel}
    (B : CanonicalPaschalMysteryInSacramentsBody M)
    (ips : PaschalMysteryImplicitPremiseBundle
      M.Person
      (M.foundationFlags.visibleActsPassIntoMysteries = true)
      (M.purpose.instructsAsSign = true)
      (M.efficacy.confersSignifiedGrace = true)
      (∀ s : SacramentKind, (M.graceProfileOf s).properToThisSacrament = true)
      M.visibleRitesMakePresentProperGraces
      (M.foundationFlags.actionsOfHolySpiritInChurch = true)
      (M.evangelization.faithAssentPrepares = true)
      (M.efficacy.spiritTransformsIntoDivineLife = true)
      M.spiritPreparesByWordInDisposedHearts
      ((M.graceProfileOf .baptism).filialAdoptionAndDivineParticipation = true)
      M.hasSanctifyingGrace
      M.personalFruitLifeForGodInChrist
      M.personLivesForGodInChrist
      (M.reciprocity.forTheChurch_buildsUpCommunity = true)
      (M.purpose.buildsUpBodyOfChrist = true)
      M.ecclesialFruitIncreaseInCharity
      (M.evangelization.baptismalMissionInsideEvangelization = true)
      M.ecclesialFruitMissionOfWitness) :
    let A := canonicalBody_to_blindASystem M B
    FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InBrief_1131
      A M.visibleRitesMakePresentProperGraces ∧
    FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InBrief_1132 A ∧
    FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InBrief_1133
      A M.spiritPreparesByWordInDisposedHearts ∧
    FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.InBrief_1134
      M.personalFruitLifeForGodInChrist
      M.ecclesialFruitIncreaseInCharity
      M.ecclesialFruitMissionOfWitness := by
  have ib := body_entails_paschalMystery_inBrief B ips
  let A := canonicalBody_to_blindASystem M B
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.entails_1131
      A M.visibleRitesMakePresentProperGraces (fun _ _ _ => ib.inBrief1131.2.2.2.2.2.2.2.1)
  · exact FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.entails_1132 A
  · exact FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.entails_1133
      A M.spiritPreparesByWordInDisposedHearts (fun _ _ => ib.inBrief1133.1)
  · exact FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments.entails_1134
      A M.personalFruitLifeForGodInChrist
      M.ecclesialFruitIncreaseInCharity
      M.ecclesialFruitMissionOfWitness
      (fun _ => ib.inBrief1134.1)
      (fun _ _ => ib.inBrief1134.2.2.1)
      (fun _ => ib.inBrief1134.2.2.2)

end FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
