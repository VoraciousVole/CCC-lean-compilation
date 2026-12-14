import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ForgivenessOfSins
import FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins

/-!
Adjudicated canonical formalization of Cluster `P1_30_ForgivenessOfSins`
(`CCC 976..987`, Tier 2, `inBriefBlock_31` / `B31`):
- Independently audits `BlindA.Pillar1.ForgivenessOfSins` against `paragraphs.jsonl`
  and `structural_index.json`, locking `CanonicalForgivenessOfSinsModel`,
  `CanonicalForgivenessOfSinsBody` (`CCC 976..983`), and
  `ForgivenessOfSinsInBriefPredicates` (`CCC 984..987`).
- Strengthens Track A by:
  1. Verifying all `12` structural nodes (`976..987`), primary counts (`0 R1_ONTOLOGY`,
     `12 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `0 R4_PASTORAL`), all secondary register
     tags (`8 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `2 R3_DEONTIC` on `978, 982`,
     `0 R4_PASTORAL`), and explicitly proving zero `PastoralAnchor` inhabitants
     across `adjForgivenessOfSinsNodes`;
  2. Modeling both presbyteral (`priestPenanceCfg`) and episcopal (`bishopPenanceCfg`)
     valid Penance alongside invalid non-presbyteral attempts by both `.deacon`
     (`deaconAttemptCfg`) and `.layOrUnbaptized` (`layAttemptCfg`);
  3. Separating `978` baptismal effacement across original sin, personal faults, and
     temporal penalty (`freedomWoundedNotAnnihilated = true`, `baptizedLife.faith = true`),
     enforcing `good_end_and_consequences_cannot_redeem_intrinsic_evil` on `978, 982`,
     constraining `PrimaryCausality`/`SecondaryCausality` (`983`), `eschatology`
     (`godPredestinesNoneToHell`, `mechanicalUniversalismRejected`, `982`), and
     injectivity on `ForgivenessSacramentMode` and `ApostolicReconciliationAct`;
  4. Keeping `InBrief984` strictly zero-bridge while isolating `IP-1600` (`985` Baptism
     bestows Holy Spirit), splitting `986` into atomic `IP-1601` (bishops and priests
     dual order) and `IP-1602` (normal Penance channel), and grounding `IP-1603` (`987`
     *Roman Catechism* I, 11, 6 instrumental causality) in `PrimaryCausality`/`SecondaryCausality`.
- Proves bidirectional correspondence (`BlindA ↔ CanonicalForgivenessOfSinsModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins
open FormalCCC.BlindA.Pillar1.ForgivenessOfSins
  (ForgivenessSacramentMode ApostolicReconciliationAct ForgivenessOfSinsBodyDoctrine)

/-! ## Section 1: Block `B31` Alignment, Secondary Registers, & Zero `R4_PASTORAL` Proof -/

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Verified cluster descriptor for `P1_30_ForgivenessOfSins` (`CCC 976..987`).
-/
def adjClusterRef_P1_30 : ClusterRef :=
  { clusterId := "P1_30_ForgivenessOfSins"
    pillar := 1
    startId := 976
    endId := 987
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Ordered slice of all `12` structural nodes (`CCC 976..987`) from `p1Chunk19[25..36]`.
-/
def adjForgivenessOfSinsNodes : List ParagraphNode :=
  (p1Chunk19.drop 25).take 12

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Structural alignment theorem verifying `inBriefBlock_31` (`B31`), exact `12`-node sequence
(`976..987`), exact primary register counts (`0 R1_ONTOLOGY`, `12 R2_SACRAMENTAL`,
`0 R3_DEONTIC`, `0 R4_PASTORAL`), all secondary register annotations (`8 R1_ONTOLOGY`,
`2 R3_DEONTIC`), universal node validity, and impossibility of any `PastoralAnchor`.
-/
theorem adjudicated_inBriefBlock_B31_aligned :
    adjClusterRef_P1_30.isValid = true ∧
    inBriefBlock_31.blockId = "B31" ∧
    inBriefBlock_31.pillar = 1 ∧
    blockValid inBriefBlock_31 = true ∧
    inBriefBlock_31.isCrossArticle = false ∧
    inBriefBlock_31.bodyIds = List.range' 976 8 ∧
    inBriefBlock_31.inBriefIds = [984, 985, 986, 987] ∧
    adjForgivenessOfSinsNodes.length = 12 ∧
    adjForgivenessOfSinsNodes.map (·.cccId) = List.range' 976 12 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 12 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 8 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 2 ∧
    adjForgivenessOfSinsNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 0 ∧
    adjForgivenessOfSinsNodes.all nodeValid = true ∧
    (p1Chunk19[25]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[26]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[27]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY, .R3_DEONTIC] ∧
    (p1Chunk19[28]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[29]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[30]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[31]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk19[32]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[33]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[34]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk19[35]'(by decide)).secondaryRegisters = [] ∧
    (p1Chunk19[36]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjForgivenessOfSinsNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hsac :
      adjForgivenessOfSinsNodes.all (fun n => n.primaryRegister == .R2_SACRAMENTAL) = true := rfl
  have hchk := List.all_eq_true.mp hsac pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Dedicated zero-pastoral theorem verifying that neither any primary `PastoralAnchor` nor
any secondary `.R4_PASTORAL` register tag inhabits `P1_30_ForgivenessOfSins`.
-/
theorem adjudicated_forgivenessOfSins_zero_pastoral_anchors :
    (∀ pa : PastoralAnchor, pa.node ∈ adjForgivenessOfSinsNodes → False) ∧
    (∀ n ∈ adjForgivenessOfSinsNodes, .R4_PASTORAL ∉ n.secondaryRegisters) := by
  refine ⟨adjudicated_inBriefBlock_B31_aligned.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro n hn hmem
  have hchk :
      adjForgivenessOfSinsNodes.all
        (fun x => x.secondaryRegisters.all (fun r => r != .R4_PASTORAL)) = true := rfl
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hchk n hn) .R4_PASTORAL hmem
  cases hc

/-! ## Section 2: Frozen Canonical Structures (`CanonicalForgivenessOfSinsModel`, `CanonicalForgivenessOfSinsBody`, `ForgivenessOfSinsInBriefPredicates`) -/

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
Canonical adjudicated semantic model for `P1_30_ForgivenessOfSins` (`CCC 976..987`),
integrating `TrinitarianOntology`, `EcclesialCommunion`, `SacramentalMinister`,
`SacramentalConfig` (Baptism, presbyteral and episcopal Penance, invalid `.deacon`
and `.layOrUnbaptized` Penance attempts), `OriginalSinTransmission`, `EschatologicalJudgment`,
`PrimaryCausality`, `SecondaryCausality`, `SupernaturalLife`, `HumanFreedom`, and
`MoralAct`, while isolating uncovered *In Brief* bridge targets (`IP-1600 .. IP-1603`)
outside `CanonicalForgivenessOfSinsBody`.
-/
structure CanonicalForgivenessOfSinsModel where
  -- Kernel foundations & carriers
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  originalSin : OriginalSinTransmission
  christPrimaryAuthor : PrimaryCausality
  ministerInstrument : SecondaryCausality
  priestMinister : SacramentalMinister
  bishopMinister : SacramentalMinister
  deaconMinister : SacramentalMinister
  baptismCfg : SacramentalConfig
  priestPenanceCfg : SacramentalConfig
  bishopPenanceCfg : SacramentalConfig
  deaconAttemptCfg : SacramentalConfig
  layAttemptCfg : SacramentalConfig
  baptizedLife : SupernaturalLife
  believerFreedom : HumanFreedom
  penitentFreedom : HumanFreedom
  resistingConcupiscenceAct : MoralAct
  consentingToSinAct : MoralAct
  honestRepentanceAct : MoralAct
  obstinateImpenitenceAct : MoralAct
  -- Taxonomies & injective witnesses
  modeActive : ForgivenessSacramentMode → Prop
  modeWitness : ForgivenessSacramentMode → Nat
  reconciliationActPerformed : ApostolicReconciliationAct → Prop
  reconciliationActWitness : ApostolicReconciliationAct → Nat
  -- Unconstrained non-Kernel domain carrier (`CCC 978, 983`)
  ForgivenessOrderCarrier : Type
  divineForgiverSource : ForgivenessOrderCarrier
  humanPenitentSubject : ForgivenessOrderCarrier
  -- Creedal, baptismal, & concupiscence combat (`976..978`)
  /-- @provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL -/
  creedAssociatesForgivenessWithSpiritChurchAndSaints : Prop
  risenChristConferredPowerToForgiveAndRetainSins : Prop
  partTwoTreatsBaptismPenanceAndEucharist : Prop
  /-- @provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL -/
  tiedToFaithAndBaptismMk16_15_16 : Prop
  unitesToChristDeathAndResurrectionJustification : Prop
  walkingInNewnessOfLifeRom6_4 : Prop
  /-- @provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL -/
  completeEffacementOfOriginalSinPersonalOffensesAndPenalty : Prop
  natureWeaknessAndConcupiscenceRemainForCombat : Prop
  -- Penance keys, apostolic reconciliation, & universal pardon (`979..983`)
  /-- @provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL -/
  baptismNotSoleUseOfKeys : Prop
  penitentsForgivenUntilEndOfEarthlyLife : Prop
  /-- @provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL -/
  penanceReconcilesWithGodAndChurchAsLaboriousBaptism : Prop
  salvationNecessitySymmetryAfterPostBaptismalFall : Prop
  /-- @provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL -/
  deadSoulRevivedByChristBloodAndSpiritAction : Prop
  savedByChristGraceEph2 : Prop
  /-- @provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL -/
  noOffenseUnforgivableWhenRepentanceHonest : Prop
  gatesOfForgivenessAlwaysOpenToRepentant : Prop
  /-- @provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL -/
  powerSurpassesAngelsAndArchangels : Prop
  godConfirmsFromAboveWhatPriestsDoBelow : Prop
  withoutChurchForgivenessNoHopeOfEternalLife : Prop
  -- Unassumed *In Brief* bridge targets (`985..987`)
  /-- @provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL -/
  baptismBestowsHolySpirit : Prop
  /-- @provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL -/
  absolutionExercisedByBishopsAndPriests : Prop
  /-- @provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL -/
  exercisedNormallyInPenance : Prop
  /-- @provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL -/
  romanCatechismInstrumentsAndJustification : Prop

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
Canonical Body doctrine scoped strictly to `CCC 976..983` (`inBriefBlock_31.bodyIds`),
leaving uncovered *In Brief* bridges (`IP-1600 .. IP-1603`) external.
-/
structure CanonicalForgivenessOfSinsBody (M : CanonicalForgivenessOfSinsModel) : Prop where
  /--
  @provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
  @provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
  @provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
  -/
  creedalApostolicAndMinisterialOrder :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
    M.ecclesial.isCanonical = true ∧
    M.ecclesial.marks.isHoly = true ∧
    M.ecclesial.includesSinnersWhileRemainingHoly = true ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
    M.creedAssociatesForgivenessWithSpiritChurchAndSaints ∧
    M.risenChristConferredPowerToForgiveAndRetainSins ∧
    M.partTwoTreatsBaptismPenanceAndEucharist ∧
    (∀ m : ForgivenessSacramentMode, M.modeActive m) ∧
    (∀ m1 m2 : ForgivenessSacramentMode, m1 ≠ m2 → M.modeWitness m1 ≠ M.modeWitness m2) ∧
    (∀ a : ApostolicReconciliationAct, M.reconciliationActPerformed a) ∧
    (∀ a1 a2 : ApostolicReconciliationAct, a1 ≠ a2 →
      M.reconciliationActWitness a1 ≠ M.reconciliationActWitness a2) ∧
    M.deadSoulRevivedByChristBloodAndSpiritAction ∧
    M.savedByChristGraceEph2 ∧
    M.priestMinister.role = .priest ∧
    M.priestMinister.hasCanonicalJurisdictionOrNecessity = true ∧
    M.bishopMinister.role = .bishop ∧
    M.bishopMinister.hasCanonicalJurisdictionOrNecessity = true ∧
    M.deaconMinister.role = .deacon ∧
    M.christPrimaryAuthor.sustainsInBeing = true ∧
    M.christPrimaryAuthor.movesWithoutViolatingFreedom = true ∧
    M.ministerInstrument.sustainedByPrimary = true ∧
    M.ministerInstrument.genuineCreatedEfficacy = true ∧
    M.powerSurpassesAngelsAndArchangels ∧
    M.godConfirmsFromAboveWhatPriestsDoBelow ∧
    M.withoutChurchForgivenessNoHopeOfEternalLife
  /--
  @provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
  @provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
  -/
  baptismalRegenerationAndConcupiscenceCombat :
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.baptismCfg.isLicit = true ∧
    M.baptismCfg.isFruitful = true ∧
    M.baptismCfg.intention.voluntary.directedToEcclesialAct = true ∧
    M.baptizedLife.isActive = true ∧
    M.baptizedLife.faith = true ∧
    M.baptizedLife.grace.gratuitouslyGiven = true ∧
    M.baptizedLife.adoptedFilialStatus = true ∧
    M.tiedToFaithAndBaptismMk16_15_16 ∧
    M.unitesToChristDeathAndResurrectionJustification ∧
    M.walkingInNewnessOfLifeRom6_4 ∧
    M.originalSin.isCanonical = true ∧
    M.originalSin.transmittedByPropagation = true ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.originalSin.freedomWoundedNotAnnihilated = true ∧
    M.completeEffacementOfOriginalSinPersonalOffensesAndPenalty ∧
    M.natureWeaknessAndConcupiscenceRemainForCombat ∧
    M.believerFreedom.isAuthenticExercise = true ∧
    M.believerFreedom.cooperatingWithGrace = true ∧
    M.resistingConcupiscenceAct.isDeliberate = true ∧
    M.resistingConcupiscenceAct.isIntegralGood = true ∧
    M.resistingConcupiscenceAct.evaluateObjective = .morallyGood ∧
    M.resistingConcupiscenceAct.conscience.attunedToObjectiveOrder = true ∧
    M.resistingConcupiscenceAct.conscience.followsJudgmentInGoodFaith = true ∧
    M.consentingToSinAct.isDeliberate = true ∧
    M.consentingToSinAct.object.isIntrinsicallyDisordered = true
  /--
  @provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
  @provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
  @provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
  -/
  penanceKeysAndUniversalMercy :
    M.baptismNotSoleUseOfKeys ∧
    M.penitentsForgivenUntilEndOfEarthlyLife ∧
    M.priestPenanceCfg.sacrament = .penance ∧
    M.priestPenanceCfg.minister.role = .priest ∧
    M.priestPenanceCfg.isValid = true ∧
    M.priestPenanceCfg.isLicit = true ∧
    M.priestPenanceCfg.isFruitful = true ∧
    M.bishopPenanceCfg.sacrament = .penance ∧
    M.bishopPenanceCfg.minister.role = .bishop ∧
    M.bishopPenanceCfg.isValid = true ∧
    M.bishopPenanceCfg.isLicit = true ∧
    M.deaconAttemptCfg.sacrament = .penance ∧
    M.deaconAttemptCfg.minister.role = .deacon ∧
    M.layAttemptCfg.sacrament = .penance ∧
    M.layAttemptCfg.minister.role = .layOrUnbaptized ∧
    M.penanceReconcilesWithGodAndChurchAsLaboriousBaptism ∧
    M.salvationNecessitySymmetryAfterPostBaptismalFall ∧
    M.penitentFreedom.isAuthenticExercise = true ∧
    M.penitentFreedom.cooperatingWithGrace = true ∧
    M.honestRepentanceAct.isDeliberate = true ∧
    M.honestRepentanceAct.isIntegralGood = true ∧
    M.honestRepentanceAct.evaluateObjective = .morallyGood ∧
    M.honestRepentanceAct.conscience.attunedToObjectiveOrder = true ∧
    M.obstinateImpenitenceAct.isDeliberate = true ∧
    M.obstinateImpenitenceAct.object.isIntrinsicallyDisordered = true ∧
    M.eschatology.isCanonical = true ∧
    M.eschatology.godPredestinesNoneToHell = true ∧
    M.eschatology.hellIsRealPossibleState = true ∧
    M.eschatology.selfExclusionByUnrepentedMortalSin = true ∧
    M.eschatology.mechanicalUniversalismRejected = true ∧
    M.noOffenseUnforgivableWhenRepentanceHonest ∧
    M.gatesOfForgivenessAlwaysOpenToRepentant
  /--
  @provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
  -/
  forgivenessDomainSeparation : M.divineForgiverSource ≠ M.humanPenitentSubject

/-! ### Locked *In Brief* Target Predicates (`B31: CCC 984..987`) -/

/-- @provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL -/
def InBrief984 (M : CanonicalForgivenessOfSinsModel) : Prop :=
  M.trinity.son ≠ M.trinity.holySpirit ∧
  M.ecclesial.isCanonical = true ∧
  M.risenChristConferredPowerToForgiveAndRetainSins

/-- @provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL -/
def InBrief985 (M : CanonicalForgivenessOfSinsModel) : Prop :=
  M.baptismCfg.sacrament = .baptism ∧
  M.baptismCfg.isValid = true ∧
  M.baptismCfg.isFruitful = true ∧
  M.baptizedLife.isActive = true ∧
  M.baptizedLife.adoptedFilialStatus = true ∧
  M.baptismBestowsHolySpirit

/-- @provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL -/
def InBrief986 (M : CanonicalForgivenessOfSinsModel) : Prop :=
  M.priestPenanceCfg.sacrament = .penance ∧
  M.priestPenanceCfg.isValid = true ∧
  M.baptismNotSoleUseOfKeys ∧
  M.priestMinister.role = .priest ∧
  M.bishopMinister.role = .bishop ∧
  M.absolutionExercisedByBishopsAndPriests ∧
  M.exercisedNormallyInPenance

/-- @provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL -/
def InBrief987 (M : CanonicalForgivenessOfSinsModel) : Prop :=
  M.priestMinister.role = .priest ∧
  M.baptismCfg.isValid = true ∧
  M.priestPenanceCfg.isValid = true ∧
  M.godConfirmsFromAboveWhatPriestsDoBelow ∧
  M.romanCatechismInstrumentsAndJustification

/--
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Locked *In Brief* summary bundle (`inBriefBlock_31` / `B31`: `CCC 984..987`).
-/
structure ForgivenessOfSinsInBriefPredicates (M : CanonicalForgivenessOfSinsModel) : Prop where
  ib984 : InBrief984 M
  ib985 : InBrief985 M
  ib986 : InBrief986 M
  ib987 : InBrief987 M

/-! ## Section 3: Sacramental Character, Ministerial Capability, & Deontic Integrity -/

/--
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
Sacramental character, repeatability, *ex opere operato*, and ministerial validity:
1. Baptism imprints an indelible non-repeatable character whereas Penance does not (`977, 979..980`);
2. Baptism, presbyteral Penance, and episcopal Penance remain invariant under
   minister holiness toggling (`g : Bool`);
3. Penance validity holds for both `.bishop` and `.priest`, while failing for both
   `.deacon` (`deaconAttemptCfg.isValid = false`) and `.layOrUnbaptized` (`layAttemptCfg.isValid = false`).
-/
theorem adjudicated_forgiveness_sacramental_and_ministerial_coherence
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) (g : Bool) :
    ((evaluateSacrament M.baptismCfg).character.imprintsCharacter = true ∧
     (evaluateSacrament M.baptismCfg).character.indelible = true ∧
     (evaluateSacrament M.baptismCfg).character.nonRepeatable = true ∧
     SacramentKind.baptism.hasCharacter = true ∧
     SacramentKind.penance.hasCharacter = false) ∧
    (({ M.baptismCfg with minister := { M.baptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.priestPenanceCfg with minister := { M.priestPenanceCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
     ({ M.bishopPenanceCfg with minister := { M.bishopPenanceCfg.minister with isInStateOfGrace := g } }).isValid = true) ∧
    (M.priestPenanceCfg.isValid = true ∧
     M.bishopPenanceCfg.isValid = true ∧
     M.deaconAttemptCfg.isValid = false ∧
     M.layAttemptCfg.isValid = false) := by
  rcases hBody.baptismalRegenerationAndConcupiscenceCombat with
    ⟨hbKind, hbVal, _⟩
  rcases hBody.penanceKeysAndUniversalMercy with
    ⟨_, _, hppKind, _, hppVal, _, _, hbpKind, _, hbpVal, _, hdKind, hdRole, hlKind, hlRole, _⟩
  have hch := valid_baptism_imprints_indelible_nonrepeatable_character hbKind hbVal
  have hvb := valid_independent_of_minister_holiness M.baptismCfg g
  have hvp := valid_independent_of_minister_holiness M.priestPenanceCfg g
  have hvbish := valid_independent_of_minister_holiness M.bishopPenanceCfg g
  have hdCap : M.deaconAttemptCfg.ministerCapable = false := by
    simp [SacramentalConfig.ministerCapable, hdKind, hdRole]
    decide
  have hlCap : M.layAttemptCfg.ministerCapable = false := by
    simp [SacramentalConfig.ministerCapable, hlKind, hlRole]
    decide
  have hdInvalid : M.deaconAttemptCfg.isValid = false := by
    simp [SacramentalConfig.isValid, hdCap]
  have hlInvalid : M.layAttemptCfg.isValid = false := by
    simp [SacramentalConfig.isValid, hlCap]
  refine ⟨⟨hch.1, hch.2.1, hch.2.2, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ⟨hppVal, hbpVal, hdInvalid, hlInvalid⟩⟩
  · rw [hvb, hbVal]
  · rw [hvp, hppVal]
  · rw [hvbish, hbpVal]

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
Trinitarian, ecclesial, anthropological, and `R3_DEONTIC` combat/repentance integrity:
1. Preserves Son/Spirit distinctness and Catholic *subsistit in* fullness (`976, 980..981`);
2. Preserves created nature goodness and non-annihilated freedom under `OriginalSinTransmission` (`978`);
3. Enforces `.morallyGood` on concupiscence resistance and honest repentance vs.
   irredeemably `.morallyEvil` on sin consent and obstinate impenitence (`978, 982`);
4. Verifies pairwise distinctness on `ForgivenessSacramentMode` and `ApostolicReconciliationAct`.
-/
theorem adjudicated_forgiveness_deontic_trinitarian_and_ecclesial_integrity
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    (M.trinity.son ≠ M.trinity.holySpirit ∧
     M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity) ∧
    (M.originalSin.sinMode = .contractedOriginalState ∧
     M.originalSin.createdNatureRemainsGood = true ∧
     M.originalSin.freedomWoundedNotAnnihilated = true) ∧
    (M.resistingConcupiscenceAct.evaluateObjective = .morallyGood ∧
     M.honestRepentanceAct.evaluateObjective = .morallyGood ∧
     M.consentingToSinAct.evaluateObjective = .morallyEvil ∧
     M.consentingToSinAct.isIntegralGood = false ∧
     M.obstinateImpenitenceAct.evaluateObjective = .morallyEvil ∧
     M.obstinateImpenitenceAct.isIntegralGood = false ∧
     M.resistingConcupiscenceAct ≠ M.consentingToSinAct ∧
     M.honestRepentanceAct ≠ M.obstinateImpenitenceAct) ∧
    (M.modeWitness .baptismFirstAndChief ≠ M.modeWitness .penancePostBaptismalKeys ∧
     M.modeWitness .penancePostBaptismalKeys ≠ M.modeWitness .eucharistAndOtherSacraments ∧
     M.reconciliationActWitness .proclaimConversionAndForgiveness ≠
       M.reconciliationActWitness .impartBaptismalRemission ∧
     M.reconciliationActWitness .impartBaptismalRemission ≠
       M.reconciliationActWitness .reconcileViaKeysPower) := by
  rcases hBody.creedalApostolicAndMinisterialOrder with
    ⟨_, hsh, hosh, _, _, _, _, _, _, _, _, _, hmodInj, _, hactInj, _⟩
  rcases hBody.baptismalRegenerationAndConcupiscenceCombat with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hosCan, _, hgood, hwound, _, _, _, _, _, _,
     hresGood, _, _, hconDel, hconDis⟩
  rcases hBody.penanceKeysAndUniversalMercy with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhonGood, _, hobsDel, hobsDis, _⟩
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  have hmode := originalSin_distinct_from_personal_sin M.originalSin hosCan
  have hev1 := intrinsic_evil_object_never_good M.consentingToSinAct hconDel hconDis
  have hred1 := good_end_and_consequences_cannot_redeem_intrinsic_evil M.consentingToSinAct hconDis
  have hev2 := intrinsic_evil_object_never_good M.obstinateImpenitenceAct hobsDel hobsDis
  have hred2 := good_end_and_consequences_cannot_redeem_intrinsic_evil M.obstinateImpenitenceAct hobsDis
  refine ⟨⟨hsh, hosh, hsub.2.2.2⟩, ⟨hmode.1, hgood, hwound⟩,
    ⟨hresGood, hhonGood, hev1, hred1.1, hev2, hred2.1, ?_, ?_⟩,
    ⟨hmodInj .baptismFirstAndChief .penancePostBaptismalKeys (by intro h; cases h),
     hmodInj .penancePostBaptismalKeys .eucharistAndOtherSacraments (by intro h; cases h),
     hactInj .proclaimConversionAndForgiveness .impartBaptismalRemission (by intro h; cases h),
     hactInj .impartBaptismalRemission .reconcileViaKeysPower (by intro h; cases h)⟩⟩
  · intro heq; rw [heq, hev1] at hresGood; cases hresGood
  · intro heq; rw [heq, hev2] at hhonGood; cases hhonGood

/-! ## Section 4: Direct (`984`), Direct Cores (`985..987`), & Bridged Entailments (`IP-1600 .. IP-1603`) -/

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
Pure direct zero-bridge entailment of `InBrief984` from `CCC 976` (Creedal link between
sin forgiveness, the Holy Spirit, canonical Church, and Christ's resurrection gift).
-/
theorem body_directly_entails_inBrief984
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    InBrief984 M :=
  have hcr := hBody.creedalApostolicAndMinisterialOrder
  ⟨hcr.2.1, hcr.2.2.2.1, hcr.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 985`: valid, fruitful Baptism uniting to Christ's
death and Resurrection (`977`).
-/
theorem body_directly_entails_inBrief985_core
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    M.baptismCfg.sacrament = .baptism ∧
    M.baptismCfg.isValid = true ∧
    M.baptismCfg.isFruitful = true ∧
    M.baptizedLife.isActive = true ∧
    M.baptizedLife.adoptedFilialStatus = true :=
  have hb := hBody.baptismalRegenerationAndConcupiscenceCombat
  ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
Entailment of `InBrief985` isolating `IP-1600` (`IP1600_BaptismImpartsHolySpiritBridge`).
-/
theorem body_entails_inBrief985
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M)
    (hip1600 : IP1600_BaptismImpartsHolySpiritBridge
      M.baptismCfg M.baptizedLife M.baptismBestowsHolySpirit) :
    InBrief985 M :=
  have hc := body_directly_entails_inBrief985_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1600.paschalBaptismToSpiritBestowal hc.1 hc.2.1 hc.2.2.2.1⟩

/--
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 986`: valid Penance, post-baptismal keys power,
and presbyteral/episcopal ministerial orders (`979..980, 983`).
-/
theorem body_directly_entails_inBrief986_core
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    M.priestPenanceCfg.sacrament = .penance ∧
    M.priestPenanceCfg.isValid = true ∧
    M.baptismNotSoleUseOfKeys ∧
    M.priestMinister.role = .priest ∧
    M.bishopMinister.role = .bishop :=
  have hcr := hBody.creedalApostolicAndMinisterialOrder
  have hp := hBody.penanceKeysAndUniversalMercy
  ⟨hp.2.2.1, hp.2.2.2.2.1, hp.1,
   hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=979 span=0..404 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=981 span=0..776 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
Entailment of `InBrief986` isolating `IP-1601` (`IP1601_BishopsAndPriestsCollegialOrderBridge`)
and `IP-1602` (`IP1602_NormalPenanceChannelBridge`).
-/
theorem body_entails_inBrief986
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M)
    (hip1601 : IP1601_BishopsAndPriestsCollegialOrderBridge
      M.bishopMinister M.priestMinister
      M.ecclesial.foundation.builtOnTwelveApostles
      M.absolutionExercisedByBishopsAndPriests)
    (hip1602 : IP1602_NormalPenanceChannelBridge
      M.priestPenanceCfg M.baptismNotSoleUseOfKeys M.exercisedNormallyInPenance) :
    InBrief986 M :=
  have hc := body_directly_entails_inBrief986_core M hBody
  have hap := hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.1
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1601.apostolicOrderToBishopPriestPairing hc.2.2.2.2 hc.2.2.2.1 hap,
   hip1602.postBaptismalKeysToNormalPenanceChannel hc.1 hc.2.1 hc.2.2.1⟩

/--
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Direct zero-bridge core of `CCC 987`: priestly order, valid Baptism and Penance,
and divine confirmation from above (`977, 980, 983`).
-/
theorem body_directly_entails_inBrief987_core
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    M.priestMinister.role = .priest ∧
    M.baptismCfg.isValid = true ∧
    M.priestPenanceCfg.isValid = true ∧
    M.godConfirmsFromAboveWhatPriestsDoBelow :=
  have hcr := hBody.creedalApostolicAndMinisterialOrder
  have hb := hBody.baptismalRegenerationAndConcupiscenceCombat
  have hp := hBody.penanceKeysAndUniversalMercy
  ⟨hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.2.1,
   hp.2.2.2.2.1,
   hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Entailment of `InBrief987` isolating `IP-1603`
(`IP1603_RomanCatechismInstrumentalCausalityBridge`).
-/
theorem body_entails_inBrief987
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M)
    (hip1603 : IP1603_RomanCatechismInstrumentalCausalityBridge
      M.christPrimaryAuthor M.ministerInstrument
      M.baptismCfg M.priestPenanceCfg
      M.godConfirmsFromAboveWhatPriestsDoBelow
      M.romanCatechismInstrumentsAndJustification) :
    InBrief987 M :=
  have hc := body_directly_entails_inBrief987_core M hBody
  have hcr := hBody.creedalApostolicAndMinisterialOrder
  have hprim := hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsec1 := hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsec2 := hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1603.divineConfirmationToInstrumentalCausality
     hprim hsec1 hsec2 hc.2.1 hc.2.2.1 hc.2.2.2⟩

/--
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Master *In Brief* entailment theorem deriving `ForgivenessOfSinsInBriefPredicates M`
(`B31: CCC 984..987`) from `CanonicalForgivenessOfSinsBody M` plus `IP-1600 .. IP-1603`
(keeping `InBrief984` strictly bridge-free).
-/
theorem body_entails_forgivenessOfSins_inBrief
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M)
    (hip1600 : IP1600_BaptismImpartsHolySpiritBridge
      M.baptismCfg M.baptizedLife M.baptismBestowsHolySpirit)
    (hip1601 : IP1601_BishopsAndPriestsCollegialOrderBridge
      M.bishopMinister M.priestMinister
      M.ecclesial.foundation.builtOnTwelveApostles
      M.absolutionExercisedByBishopsAndPriests)
    (hip1602 : IP1602_NormalPenanceChannelBridge
      M.priestPenanceCfg M.baptismNotSoleUseOfKeys M.exercisedNormallyInPenance)
    (hip1603 : IP1603_RomanCatechismInstrumentalCausalityBridge
      M.christPrimaryAuthor M.ministerInstrument
      M.baptismCfg M.priestPenanceCfg
      M.godConfirmsFromAboveWhatPriestsDoBelow
      M.romanCatechismInstrumentsAndJustification) :
    ForgivenessOfSinsInBriefPredicates M :=
  { ib984 := body_directly_entails_inBrief984 M hBody
    ib985 := body_entails_inBrief985 M hBody hip1600
    ib986 := body_entails_inBrief986 M hBody hip1601 hip1602
    ib987 := body_entails_inBrief987 M hBody hip1603 }

/-! ## Section 5: Bidirectional Correspondence with `BlindA.Pillar1.ForgivenessOfSins` -/

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=983 span=0..696 register=R2_SACRAMENTAL
Unconditional projection of `(M, hBody)` into
`FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ForgivenessOfSinsBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    ForgivenessOfSinsBodyDoctrine where
  apostolic :=
    { trinity := M.trinity
      ecclesial := M.ecclesial
      priestMinister := M.priestMinister
      bishopMinister := M.bishopMinister
      deaconMinister := M.deaconMinister
      reconciliationActPerformed := M.reconciliationActPerformed
      creedLinksForgivenessWithSpiritChurchAndSaints :=
        ⟨hBody.creedalApostolicAndMinisterialOrder.2.1,
         hBody.creedalApostolicAndMinisterialOrder.2.2.2.1,
         hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.1,
         hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.1⟩
      risenChristConferredDivinePowerWithSpirit := true
      partTwoTreatsBaptismPenanceEucharist := true
      allThreeReconciliationActsCarriedOut :=
        hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      deadSoulRevivedByChristBloodAndSpiritAction := true
      ordainedRolesHoldAbsolutionPower :=
        ⟨⟨hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         ⟨hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      godConfirmsFromAboveWhatPriestsDoBelow := true
      withoutChurchForgivenessNoHopeOfEternalLife := true }
  baptismal :=
    { baptismCfg := M.baptismCfg
      originalSin := M.originalSin
      baptizedLife := M.baptizedLife
      believerFreedom := M.believerFreedom
      resistingConcupiscenceAct := M.resistingConcupiscenceAct
      consentingToSinAct := M.consentingToSinAct
      tiedToFaithAndBaptismMk16 := true
      firstAndChiefSacramentUnitingToPaschalChrist :=
        ⟨hBody.baptismalRegenerationAndConcupiscenceCombat.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.1⟩
      totalEffacementOfOriginalSinPersonalSinsAndPenalty :=
        ⟨hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      natureWeaknessAndConcupiscenceRemainForCombat :=
        ⟨hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.baptismalRegenerationAndConcupiscenceCombat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      completeBaptismalRemissionFlag := true
      concupiscenceCombatContinuesFlag := true }
  penance :=
    { penanceCfg := M.priestPenanceCfg
      nonPriestlyAttemptCfg := M.deaconAttemptCfg
      ecclesial := M.ecclesial
      eschatology := M.eschatology
      honestRepentanceAct := M.honestRepentanceAct
      obstinateImpenitenceAct := M.obstinateImpenitenceAct
      penitentFreedom := M.penitentFreedom
      baptismNotSoleUseOfKeys := true
      penitentsForgivenUntilEndOfEarthlyLife := true
      penanceReconcilesWithGodAndChurch :=
        ⟨hBody.penanceKeysAndUniversalMercy.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.creedalApostolicAndMinisterialOrder.2.2.2.1⟩
      laboriousBaptismNecessaryAfterPostBaptismalFall := true
      noOffenseUnforgivableWhenRepentanceHonest :=
        ⟨hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.penanceKeysAndUniversalMercy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      gatesOfForgivenessAlwaysOpenToRepentant := true }
  modeActive := M.modeActive
  allThreeModesActive := hBody.creedalApostolicAndMinisterialOrder.2.2.2.2.2.2.2.2.2.2.2.1
  baptismGivesHolySpiritExplicitly := M.baptismBestowsHolySpirit
  exercisedByBishopsAndPriestsNormallyInPenance :=
    M.absolutionExercisedByBishopsAndPriests ∧ M.exercisedNormallyInPenance
  romanCatechismInstrumentsAndJustificationGrace := M.romanCatechismInstrumentsAndJustification
  bodyFlagsHold := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def canonicalSoleAuthor : PrimaryCausality :=
  { creator := { label := "ChristSoleAuthor", isInfinite := true, isSimple := true, isEternal := true }
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

private def canonicalMinisterInstrument : SecondaryCausality :=
  { createdAgent :=
      { label := "MinisterInstrument"
        isFinite := true
        isComposite := true
        isTemporal := true
        isSexDifferentiated := true
        isFallible := true }
    sustainedByPrimary := true
    genuineCreatedEfficacy := true
    autonomousWithinCreatedOrder := true }

private def mkCanonicalPenanceRoleCfg (r : MinisterialRole) : SacramentalConfig where
  sacrament := .penance
  matter := { kind := .penance, isProperMatter := true, physicalSign := "contritionAndAbsolution" }
  form := { kind := .penance, isProperForm := true, trinitarianInvocation := false }
  minister := { role := r, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "reconcilePenitent"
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

/-- Lift `BlindA.Pillar1.ForgivenessOfSins.ForgivenessOfSinsBodyDoctrine` into `CanonicalForgivenessOfSinsModel`. -/
def blindAToCanonical (A : ForgivenessOfSinsBodyDoctrine) : CanonicalForgivenessOfSinsModel where
  trinity := A.apostolic.trinity
  ecclesial := A.apostolic.ecclesial
  eschatology := A.penance.eschatology
  originalSin := A.baptismal.originalSin
  christPrimaryAuthor := canonicalSoleAuthor
  ministerInstrument := canonicalMinisterInstrument
  priestMinister := A.apostolic.priestMinister
  bishopMinister := A.apostolic.bishopMinister
  deaconMinister := A.apostolic.deaconMinister
  baptismCfg := A.baptismal.baptismCfg
  priestPenanceCfg := A.penance.penanceCfg
  bishopPenanceCfg := mkCanonicalPenanceRoleCfg .bishop
  deaconAttemptCfg := A.penance.nonPriestlyAttemptCfg
  layAttemptCfg := mkCanonicalPenanceRoleCfg .layOrUnbaptized
  baptizedLife := A.baptismal.baptizedLife
  believerFreedom := A.baptismal.believerFreedom
  penitentFreedom := A.penance.penitentFreedom
  resistingConcupiscenceAct := A.baptismal.resistingConcupiscenceAct
  consentingToSinAct := A.baptismal.consentingToSinAct
  honestRepentanceAct := A.penance.honestRepentanceAct
  obstinateImpenitenceAct := A.penance.obstinateImpenitenceAct
  modeActive := A.modeActive
  modeWitness := fun
    | .baptismFirstAndChief => 0
    | .penancePostBaptismalKeys => 1
    | .eucharistAndOtherSacraments => 2
  reconciliationActPerformed := A.apostolic.reconciliationActPerformed
  reconciliationActWitness := fun
    | .proclaimConversionAndForgiveness => 0
    | .impartBaptismalRemission => 1
    | .reconcileViaKeysPower => 2
  ForgivenessOrderCarrier := Bool
  divineForgiverSource := true
  humanPenitentSubject := false
  creedAssociatesForgivenessWithSpiritChurchAndSaints :=
    A.apostolic.ecclesial.isCanonical = true
  risenChristConferredPowerToForgiveAndRetainSins :=
    A.apostolic.risenChristConferredDivinePowerWithSpirit = true
  partTwoTreatsBaptismPenanceAndEucharist :=
    A.apostolic.partTwoTreatsBaptismPenanceEucharist = true
  tiedToFaithAndBaptismMk16_15_16 := A.baptismal.tiedToFaithAndBaptismMk16 = true
  unitesToChristDeathAndResurrectionJustification :=
    A.baptismal.baptismCfg.isValid = true
  walkingInNewnessOfLifeRom6_4 := A.baptismal.baptizedLife.isActive = true
  completeEffacementOfOriginalSinPersonalOffensesAndPenalty :=
    A.baptismal.completeBaptismalRemissionFlag = true
  natureWeaknessAndConcupiscenceRemainForCombat :=
    A.baptismal.concupiscenceCombatContinuesFlag = true
  baptismNotSoleUseOfKeys := A.penance.baptismNotSoleUseOfKeys = true
  penitentsForgivenUntilEndOfEarthlyLife :=
    A.penance.penitentsForgivenUntilEndOfEarthlyLife = true
  penanceReconcilesWithGodAndChurchAsLaboriousBaptism :=
    A.penance.laboriousBaptismNecessaryAfterPostBaptismalFall = true
  salvationNecessitySymmetryAfterPostBaptismalFall :=
    A.penance.laboriousBaptismNecessaryAfterPostBaptismalFall = true
  deadSoulRevivedByChristBloodAndSpiritAction :=
    A.apostolic.deadSoulRevivedByChristBloodAndSpiritAction = true
  savedByChristGraceEph2 := A.apostolic.deadSoulRevivedByChristBloodAndSpiritAction = true
  noOffenseUnforgivableWhenRepentanceHonest :=
    A.penance.gatesOfForgivenessAlwaysOpenToRepentant = true
  gatesOfForgivenessAlwaysOpenToRepentant :=
    A.penance.gatesOfForgivenessAlwaysOpenToRepentant = true
  powerSurpassesAngelsAndArchangels :=
    A.apostolic.godConfirmsFromAboveWhatPriestsDoBelow = true
  godConfirmsFromAboveWhatPriestsDoBelow :=
    A.apostolic.godConfirmsFromAboveWhatPriestsDoBelow = true
  withoutChurchForgivenessNoHopeOfEternalLife :=
    A.apostolic.withoutChurchForgivenessNoHopeOfEternalLife = true
  baptismBestowsHolySpirit := A.baptismGivesHolySpiritExplicitly
  absolutionExercisedByBishopsAndPriests := A.exercisedByBishopsAndPriestsNormallyInPenance
  exercisedNormallyInPenance := A.exercisedByBishopsAndPriestsNormallyInPenance
  romanCatechismInstrumentsAndJustification := A.romanCatechismInstrumentsAndJustificationGrace

/--
@provenance ccc_id=976 span=0..658 register=R2_SACRAMENTAL
@provenance ccc_id=977 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=978 span=0..528 register=R2_SACRAMENTAL
@provenance ccc_id=980 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=982 span=0..332 register=R2_SACRAMENTAL
Blind Track A (`ForgivenessOfSinsBodyDoctrine`) lifts cleanly into
`CanonicalForgivenessOfSinsBody` once the audited ecclesial holiness/sinners checks,
baptismal faith/gratuitous grace/freedom-wounding checks (`977..978`), presbyteral
Penance role check (`980`), deontic conscience/cooperation checks (`978, 982`), and
eschatological non-universalism/hell checks (`982`) are verified.
-/
theorem blindA_withAuditEnrichment_implies_canonicalBody
    (A : ForgivenessOfSinsBodyDoctrine)
    (hEcclesialHoliness :
      A.apostolic.ecclesial.marks.isHoly = true ∧
      A.apostolic.ecclesial.includesSinnersWhileRemainingHoly = true)
    (hBaptismAudit :
      A.baptismal.baptismCfg.intention.voluntary.directedToEcclesialAct = true ∧
      A.baptismal.baptizedLife.faith = true ∧
      A.baptismal.baptizedLife.grace.gratuitouslyGiven = true ∧
      A.baptismal.originalSin.freedomWoundedNotAnnihilated = true)
    (hPenancePriestRole : A.penance.penanceCfg.minister.role = .priest)
    (hDeonticAudit :
      A.baptismal.believerFreedom.cooperatingWithGrace = true ∧
      A.baptismal.resistingConcupiscenceAct.conscience.attunedToObjectiveOrder = true ∧
      A.baptismal.resistingConcupiscenceAct.conscience.followsJudgmentInGoodFaith = true ∧
      A.penance.penitentFreedom.cooperatingWithGrace = true ∧
      A.penance.honestRepentanceAct.conscience.attunedToObjectiveOrder = true)
    (hEschatAudit :
      A.penance.eschatology.godPredestinesNoneToHell = true ∧
      A.penance.eschatology.hellIsRealPossibleState = true ∧
      A.penance.eschatology.mechanicalUniversalismRejected = true) :
    CanonicalForgivenessOfSinsBody (blindAToCanonical A) := by
  have hf := A.bodyFlagsHold
  have htr := A.apostolic.trinity.threeDistinctHypostases
  have hcr := A.apostolic.creedLinksForgivenessWithSpiritChurchAndSaints
  have hord := A.apostolic.ordainedRolesHoldAbsolutionPower
  have hbap := A.baptismal.firstAndChiefSacramentUnitingToPaschalChrist
  have hos := A.baptismal.totalEffacementOfOriginalSinPersonalSinsAndPenalty
  have hcm := A.baptismal.natureWeaknessAndConcupiscenceRemainForCombat
  have hp := A.penance.penanceReconcilesWithGodAndChurch
  have hrep := A.penance.noOffenseUnforgivableWhenRepentanceHonest
  have hmodInj : ∀ m1 m2 : ForgivenessSacramentMode, m1 ≠ m2 →
      (blindAToCanonical A).modeWitness m1 ≠ (blindAToCanonical A).modeWitness m2 := by
    intro m1 m2 hne
    cases m1 <;> cases m2 <;> simp [blindAToCanonical] at hne ⊢
  have hactInj : ∀ a1 a2 : ApostolicReconciliationAct, a1 ≠ a2 →
      (blindAToCanonical A).reconciliationActWitness a1 ≠
      (blindAToCanonical A).reconciliationActWitness a2 := by
    intro a1 a2 hne
    cases a1 <;> cases a2 <;> simp [blindAToCanonical] at hne ⊢
  refine
    { creedalApostolicAndMinisterialOrder :=
        ⟨htr.1, hcr.1,
         (A.apostolic.trinity.sonIsGod.trans A.apostolic.trinity.spiritIsGod.symm),
         hcr.2.1, hEcclesialHoliness.1, hEcclesialHoliness.2, hcr.2.2.1, hcr.2.2.2,
         hcr.2.1, hf.1, hf.2.1,
         A.allThreeModesActive, hmodInj,
         A.apostolic.allThreeReconciliationActsCarriedOut, hactInj,
         hf.2.2.1, hf.2.2.1,
         hord.1.1, hord.1.2, hord.2.1.1, hord.2.1.2, hord.2.2,
         rfl, rfl, rfl, rfl,
         hf.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩
      baptismalRegenerationAndConcupiscenceCombat :=
        ⟨hbap.1, hbap.2.1, hbap.2.2.1, hbap.2.2.2.1, hBaptismAudit.1,
         hbap.2.2.2.2.1, hBaptismAudit.2.1, hBaptismAudit.2.2.1, hbap.2.2.2.2.2,
         hf.2.2.2.2.2.1, hbap.2.1, hbap.2.2.2.2.1,
         hos.1, hos.2.1, hos.2.2, hBaptismAudit.2.2.2,
         hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         hcm.1, hDeonticAudit.1,
         hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hDeonticAudit.2.1, hDeonticAudit.2.2.1,
         hcm.2.2.2.2.1, hcm.2.2.2.2.2⟩
      penanceKeysAndUniversalMercy :=
        ⟨hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
         hp.1, hPenancePriestRole, hp.2.1, hp.2.2.1, hp.2.2.2.1,
         rfl, rfl, rfl, rfl,
         hp.2.2.2.2.1, hp.2.2.2.2.2.1, rfl, rfl,
         hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
         hrep.1, hDeonticAudit.2.2.2.1,
         hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hDeonticAudit.2.2.2.2,
         hrep.2.2.2.2.1, hrep.2.2.2.2.2.1,
         hrep.2.2.2.2.2.2.1, hEschatAudit.1, hEschatAudit.2.1,
         hrep.2.2.2.2.2.2.2, hEschatAudit.2.2,
         hf.2.2.2.2.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.2.2.2.2.2⟩
      forgivenessDomainSeparation := by intro h; cases h }

/--
@provenance ccc_id=984 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=985 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=986 span=0..167 register=R2_SACRAMENTAL
@provenance ccc_id=987 span=0..259 register=R2_SACRAMENTAL
Unconditional bidirectional equivalence (`↔`) across all `4` *In Brief* propositions
(`B31: CCC 984..987`) between `CanonicalForgivenessOfSinsModel` and
`BlindA.Pillar1.ForgivenessOfSins`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalForgivenessOfSinsModel) (hBody : CanonicalForgivenessOfSinsBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief984 M ↔ FormalCCC.BlindA.Pillar1.ForgivenessOfSins.InBrief984 A) ∧
    (InBrief985 M ↔ FormalCCC.BlindA.Pillar1.ForgivenessOfSins.InBrief985 A) ∧
    (InBrief986 M ↔ FormalCCC.BlindA.Pillar1.ForgivenessOfSins.InBrief986 A) ∧
    (InBrief987 M ↔ FormalCCC.BlindA.Pillar1.ForgivenessOfSins.InBrief987 A) := by
  intro A
  have hc84 := body_directly_entails_inBrief984 M hBody
  have hc85 := body_directly_entails_inBrief985_core M hBody
  have hc86 := body_directly_entails_inBrief986_core M hBody
  have hc87 := body_directly_entails_inBrief987_core M hBody
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ForgivenessOfSins.body_directly_entails_inBrief984 A
    · intro _; exact hc84
  · constructor
    · intro h; exact ⟨⟨hc85.1, hc85.2.1, hc85.2.2.1, hc85.2.2.2.1, hc85.2.2.2.2, h.2.2.2.2.2⟩⟩
    · intro h; exact ⟨hc85.1, hc85.2.1, hc85.2.2.1, hc85.2.2.2.1, hc85.2.2.2.2,
        h.baptismPrimaryPaschalUnionAndSpiritGift.2.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨hc86.1, hc86.2.1, rfl, hc86.2.2.2.1, hc86.2.2.2.2,
        ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩⟩
    · intro h; exact ⟨hc86.1, hc86.2.1, hc86.2.2.1, hc86.2.2.2.1, hc86.2.2.2.2,
        h.postBaptismalAbsolutionNormallyByBishopsAndPriests.2.2.2.2.2.1,
        h.postBaptismalAbsolutionNormallyByBishopsAndPriests.2.2.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨hc87.1, hc87.2.1, hc87.2.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h; exact ⟨hc87.1, hc87.2.1, hc87.2.2.1, hc87.2.2.2,
        h.instrumentalCausalityOfPriestsAndSacraments.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins
