import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial
import FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
import FormalCCC.BlindB.Pillar1.CrucifixionAndBurial

/-!
Adjudicated canonical formalization of Cluster `P1_20_CrucifixionAndBurial`
(`CCC 595..630`, Tier 1, `dominant_register = R1_ONTOLOGY`, `inBriefBlock_18` / `B18`
and `inBriefBlock_19` / `B19`):
- Locks `CanonicalCrucifixionAndBurialModel`, `CanonicalCrucifixionAndBurialBody`
  (`CCC 595..618` and `624..628`), and `CrucifixionAndBurialInBriefPredicates`
  (`B18: 619..623` and `B19: 629..630`).
- Anchors and verifies ALL `3/3` `R4_PASTORAL` paragraphs (`595, 596, 618`) non-vacuously
  via `Kernel.Pastoral` (`PastoralAnchor`, `LiturgicalPrayerAnchor`), checking exact
  IDs, `Nodup`, bounded character spans, `B18` linkage, and secondary registers.
- Unifies `R3_DEONTIC` anti-deicide and culpability asymmetry (`597, 598` via
  `Kernel.Deontic`), `R2_SACRAMENTAL` Eucharist/Holy Orders/Baptism (`610, 611, 628`
  via `Kernel.Sacramental`), and `R1_ONTOLOGY` Passion, Dyothelite obedience,
  providential permission, and tomb-time hypostatic continuity (`599..609, 612..617,
  624..627`), adopting the stricter non-smoothing boundary wherever Track A and
  Track B differ (`622` via Track B, `623` via Track A, `629..630` via Track B).
- Derives `InBrief619` directly (`0` bridges), exports direct zero-bridge Body cores
  for `620..623, 629..630`, isolates explicit bridges `IP-1400 .. IP-1405`, and
  proves bidirectional equivalence `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial
open FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
  (PassionAgentCategory CrucifixionPastoralRegistry CrucifixionAndBurialBodyDoctrine)
open FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
  (JerusalemStanceKind RedemptiveSacrificeFacet PaschalSacramentalMode ChristBodySoulState
   CrucifixionBurialSystem CrucifixionBurialBody crucifixionBody_deontic_guilt_asymmetry)

/-! ## Section 1: Blocks `B18` & `B19` Alignment, `3/3` `R4_PASTORAL` Anchors, & Bijections -/

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_20_CrucifixionAndBurial` (`CCC 595..630`).
-/
def adjClusterRef_P1_20 : ClusterRef :=
  { clusterId := "P1_20_CrucifixionAndBurial"
    pillar := 1
    startId := 595
    endId := 630
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Ordered slice of all `36` structural `ParagraphNode`s (`CCC 595..630`) from
`p1Chunk11[44..49]` and `p1Chunk12[0..29]`.
-/
def adjCrucifixionNodes : List ParagraphNode :=
  p1Chunk11.drop 44 ++ p1Chunk12.take 30

private def mkP1Chunk11Pastoral
    (idx : Nat) (hidx : idx < p1Chunk11.length) (cid clen : Nat)
    (hId : (p1Chunk11[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk11[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk11[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk11[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk11_valid _ (List.getElem_mem hidx)
  validSpan := by simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]; left; rfl

private def mkP1Chunk12Pastoral
    (idx : Nat) (hidx : idx < p1Chunk12.length) (cid clen : Nat)
    (hId : (p1Chunk12[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk12[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk12[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk12[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk12_valid _ (List.getElem_mem hidx)
  validSpan := by simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]; left; rfl

/-- @provenance ccc_id=595 span=0..700 register=R4_PASTORAL -/
def adjPa595 : PastoralAnchor := mkP1Chunk11Pastoral 44 (by decide) 595 700 rfl rfl rfl
/-- @provenance ccc_id=596 span=0..815 register=R4_PASTORAL -/
def adjPa596 : PastoralAnchor := mkP1Chunk11Pastoral 45 (by decide) 596 815 rfl rfl rfl
/-- @provenance ccc_id=618 span=0..798 register=R4_PASTORAL -/
def adjPa618 : PastoralAnchor := mkP1Chunk12Pastoral 17 (by decide) 618 798 rfl rfl rfl

/-- @provenance ccc_id=595 span=0..700 register=R4_PASTORAL -/
def adjLpa595 : LiturgicalPrayerAnchor :=
  { anchor := adjPa595, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=596 span=0..815 register=R4_PASTORAL -/
def adjLpa596 : LiturgicalPrayerAnchor :=
  { anchor := adjPa596, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=618 span=0..798 register=R4_PASTORAL -/
def adjLpa618 : LiturgicalPrayerAnchor :=
  { anchor := adjPa618, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Complete ordered list of all `3` `R4_PASTORAL` anchors in `P1_20_CrucifixionAndBurial`.
-/
def adjCrucifixionPastoralAnchors : List PastoralAnchor :=
  [adjPa595, adjPa596, adjPa618]

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Verification of `adjClusterRef_P1_20`, `inBriefBlock_18` (`B18`), `inBriefBlock_19` (`B19`),
all `36` valid nodes, exact register counts (`28 R1`, `3 R2`, `2 R3`, `3 R4`), and
key secondary registers (`597, 598, 610, 617, 621, 623, 624, 628`).
-/
theorem adjudicated_inBriefBlocks_B18_B19_aligned :
    adjClusterRef_P1_20.isValid = true ∧
    inBriefBlock_18.blockId = "B18" ∧
    inBriefBlock_19.blockId = "B19" ∧
    blockValid inBriefBlock_18 = true ∧
    blockValid inBriefBlock_19 = true ∧
    adjCrucifixionNodes.length = 36 ∧
    adjCrucifixionNodes.map (·.cccId) =
      inBriefBlock_18.bodyIds ++ inBriefBlock_18.inBriefIds ++
      inBriefBlock_19.bodyIds ++ inBriefBlock_19.inBriefIds ∧
    inBriefBlock_18.inBriefIds = [619, 620, 621, 622, 623] ∧
    inBriefBlock_19.bodyIds = [624, 625, 626, 627, 628] ∧
    inBriefBlock_19.inBriefIds = [629, 630] ∧
    adjCrucifixionNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 28 ∧
    adjCrucifixionNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    adjCrucifixionNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 2 ∧
    adjCrucifixionNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 ∧
    adjCrucifixionNodes.all nodeValid = true ∧
    (p1Chunk11[46]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[47]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk12[16]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk12[20]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk12[22]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk12[23]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk12[27]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  decide

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Non-vacuous `Kernel.Pastoral` verification of all `3/3` `R4_PASTORAL` paragraphs
(`595, 596, 618`): exact count, `Nodup`, bounded spans, `B18` linkage, `.R1_ONTOLOGY`
secondary registers, and scriptural source open-reception dispositions.
-/
theorem adjudicated_crucifixion_pastoral_anchors_verified :
    adjCrucifixionPastoralAnchors.length = 3 ∧
    adjCrucifixionPastoralAnchors.map (·.node.cccId) = [595, 596, 618] ∧
    (adjCrucifixionPastoralAnchors.map (·.node.cccId)).Nodup ∧
    (∀ pa ∈ adjCrucifixionPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      !pa.node.isInBrief = true ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_18.inBriefIds) ∧
    adjPa595.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjPa596.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjPa618.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjLpa595.disposesToOpenReception = true ∧
    adjLpa596.disposesToOpenReception = true ∧
    adjLpa618.disposesToOpenReception = true := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pa hmem
  have hlink :
      adjCrucifixionPastoralAnchors.all (fun a =>
        !a.node.isInBrief && (a.node.summarizedByInBriefIds == inBriefBlock_18.inBriefIds)) = true := by
    decide
  have hrow := List.all_eq_true.mp hlink pa hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2, pa.matches_node_id,
    pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral, hrow.1, hrow.2⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalCrucifixionAndBurialModel`, `CanonicalCrucifixionAndBurialBody`, `CrucifixionAndBurialInBriefPredicates`) -/

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Canonical adjudicated semantic model for `P1_20_CrucifixionAndBurial` (`CCC 595..630`),
unifying all Track A and Track B carriers, `Kernel` structures, and `3` `R4_PASTORAL`
anchors while isolating *In Brief* bridge targets (`IP-1400 .. IP-1405`) outside
`CanonicalCrucifixionAndBurialBody`.
-/
structure CanonicalCrucifixionAndBurialModel where
  -- Kernel structures & typed carriers
  christology : HypostaticUnion
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  primaryCausality : PrimaryCausality
  secondaryAgency : SecondaryCausality
  privatio : PrivatioBoni
  originalSin : OriginalSinTransmission
  savingGrace : GraceGift
  justifiedLife : SupernaturalLife
  meritCooperation : GraceFreeWillCooperation
  freeHumanResponse : HumanFreedom
  christObedientFreedom : HumanFreedom
  christOfferingIntention : VoluntaryIntention
  passionOp : christology.trinity.OperationAdExtra
  -- Deontic actors, objects, & acts (`597, 598`)
  unjustTrialObject : MoralObject
  collectiveBlameObject : MoralObject
  justTruthObject : MoralObject
  collectiveGuiltAntiDeicideAct : MoralAct
  christianSinRelapseAct : MoralAct
  ignorantTrialActorAct : MoralAct
  justNonCollectiveJudgmentAct : MoralAct
  personalLiability : PassionAgentCategory → Prop
  -- Sacramental configurations (`610, 611, 628`)
  lastSupperEucharistCfg : SacramentalConfig
  apostolicPriesthoodCfg : SacramentalConfig
  immersionBaptismCfg : SacramentalConfig
  baptismalNewLife : SupernaturalLife
  -- Typed multi-element carriers (`|D| > 1`)
  HumanPerson : Type
  diedForPerson : HumanPerson → Prop
  RedemptiveAgent : Type
  uniqueDivineHumanRedeemer : RedemptiveAgent
  mereSinlessCreature : RedemptiveAgent
  MoralImputabilityCase : Type
  individualActorCase : MoralImputabilityCase
  laterCollectiveCase : MoralImputabilityCase
  -- Pastoral anchors (`595, 596, 618`)
  r4Anchors : List PastoralAnchor
  lpa595 : LiturgicalPrayerAnchor
  lpa596 : LiturgicalPrayerAnchor
  lpa618 : LiturgicalPrayerAnchor
  -- I. Trial Complexity & Non-Collective Responsibility (`595..598`)
  jerusalemStancesPresent : JerusalemStanceKind → Prop
  /-- @provenance ccc_id=595 span=0..700 register=R4_PASTORAL -/
  secretDisciplesAndPostPentecostPriestsBelieved : Prop
  /-- @provenance ccc_id=596 span=0..815 register=R4_PASTORAL -/
  caiaphasExpedientProphecyAndRomanPoliticalPressure : Prop
  /-- @provenance ccc_id=597 span=0..1035 register=R3_DEONTIC -/
  directParticipantJudgmentKnownToGodAlone : Prop
  noCollectiveGuiltOnJerusalemOrPosterity : Prop
  ignoranceMitigatesHistoricalTrialImputability : Prop
  jewsNeverRejectedOrAccursedByScripture : Prop
  /-- @provenance ccc_id=598 span=0..1260 register=R3_DEONTIC -/
  sinnersMoralAuthorsOfPassion : Prop
  knowingChristianRelapseMoreCulpable : Prop
  -- II. Providential Plan & Universal Expiation (`599..605`)
  /-- @provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY -/
  deathNotBlindChanceOrPassiveScript : Prop
  foreknownInSavingPlanPreservingFreedom : Prop
  /-- @provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY -/
  eternalImmediacyPermitsBlindnessWithoutAuthorship : Prop
  /-- @provenance ccc_id=601 span=0..694 register=R1_ONTOLOGY -/
  scripturalSufferingServantRansomConfessedAndTaught : Prop
  emmausAndApostlesTaughtServantMeaning : Prop
  /-- @provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY -/
  preciousLambRansomInFallenFleshLikeness : Prop
  /-- @provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY -/
  solidarityWithSinnersWithoutPersonalReprobation : Prop
  fatherHandedOverSonToReconcileSinners : Prop
  /-- @provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY -/
  priorUnmeritedFatherlyLoveSendsExpiation : Prop
  sonSentAsExpiationWhileStillSinners : Prop
  /-- @provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY -/
  universalSalvificWillExcludesNoHuman : Prop
  manyContrastsUniqueRedeemerWithAllHumanity : Prop
  -- III. Dyothelite Obedience, Sacraments, & Cross Sacrifice (`606..618`)
  /-- @provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY -/
  incarnateFilialMissionEmbracesFathersWill : Prop
  onceForAllBodilyOfferingInLovingCommunion : Prop
  /-- @provenance ccc_id=607 span=0..412 register=R1_ONTOLOGY -/
  wholeLifeDirectedToRedemptiveHourAndCup : Prop
  /-- @provenance ccc_id=608 span=0..520 register=R1_ONTOLOGY -/
  baptistSignifiesServantAndPaschalLambRansom : Prop
  /-- @provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY -/
  humanHeartFreeInstrumentOfSovereignLove : Prop
  sovereignFreedomInLayingDownLife : Prop
  /-- @provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL -/
  lastSupperFreeVoluntaryMemorialAnticipation : Prop
  sacramentalModesActive : PaschalSacramentalMode → Prop
  /-- @provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL -/
  eucharistMemorialAndApostolicPriesthoodInstituted : Prop
  /-- @provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY -/
  gethsemaneCupAcceptedByHumanWillSubmission : Prop
  sinlessHumanNatureShrinksFromDeath : Prop
  /-- @provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY -/
  definitivePaschalAndNewCovenantReconciliationBlood : Prop
  /-- @provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY -/
  uniqueTrinitarianFatherGiftAndSpiritSelfOffering : Prop
  /-- @provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY -/
  servantSubstitutionAndAdamObedienceReversal : Prop
  vicariousServantSatisfactionToFather : Prop
  /-- @provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY -/
  loveToEndAndHeadshipOfDivinePersonAvailForAll : Prop
  facetsActive : RedemptiveSacrificeFacet → Prop
  /-- @provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY -/
  trentUniqueSalvationSourceMeritedJustification : Prop
  liturgicalVenerationCrossAsSoleHope : Prop
  /-- @provenance ccc_id=618 span=0..798 register=R4_PASTORAL -/
  disciplesAndMaryAssociatedWithUniqueCrossMediator : Prop
  crossOnlyLadderToHeaven : Prop
  -- IV. True Death, Tomb Stay, Incorruptibility, & Immersion Baptism (`624..628`)
  /-- @provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY -/
  tastedDeathSoulBodySeparatedOnHolySaturday : Prop
  tastedDeathByGraceForEveryone : Prop
  holySaturdayGreatSabbathCosmicPeace : Prop
  /-- @provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY -/
  tombLinksPassibleAndRisenStatesInOnePerson : Prop
  sonArrestedCorruptionAndSourceOfReunion : Prop
  bodyStatesOrdered : ChristBodySoulState → Prop
  /-- @provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY -/
  onePersonRemainsUnitedToBothSeparatedSoulAndBody : Prop
  noNestorianSplitAtDeath : Prop
  /-- @provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY -/
  realDeathYetCorpsePreservedFromCorruptionUntilThirdDay : Prop
  thirdDayResurrectionSignifiedIncorruption : Prop
  /-- @provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL -/
  immersionBaptismSignifiesBurialIntoNewLife : Prop
  -- V. Unassumed *In Brief* `B18`/`B19` bridge targets (`IP-1400 .. IP-1405`)
  /-- @provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY -/
  godInChristReconcilingWorldFormula2Cor5 : Prop
  /-- @provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY -/
  lastSupperBothSymbolizedAndMadeReallyPresent : Prop
  /-- @provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY -/
  redemptionConsistsInLoveToEndRansom : Prop
  /-- @provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY -/
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis : Prop
  /-- @provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY -/
  trulyIncarnateSonDiedAndWasBuried : Prop
  /-- @provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY -/
  personAssumedSeparatedPartsSoBodySawNoDecay : Prop

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Canonical Body doctrine scoped strictly to `B18.bodyIds` (`595..618`) and `B19.bodyIds`
(`624..628`), keeping all six *In Brief* bridge targets (`IP-1400 .. IP-1405`) unassumed.
-/
structure CanonicalCrucifixionAndBurialBody
    (M : CanonicalCrucifixionAndBurialModel) : Prop where
  /--
  @provenance ccc_id=595 span=0..700 register=R4_PASTORAL
  @provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
  @provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
  -/
  trialAndDeonticResponsibility :
    M.uniqueDivineHumanRedeemer ≠ M.mereSinlessCreature ∧
    M.individualActorCase ≠ M.laterCollectiveCase ∧
    M.r4Anchors.length = 3 ∧
    M.r4Anchors.map (·.node.cccId) = [595, 596, 618] ∧
    (M.r4Anchors.map (·.node.cccId)).Nodup ∧
    M.r4Anchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node) = true ∧
    M.lpa595.anchor.node.cccId = 595 ∧
    M.lpa596.anchor.node.cccId = 596 ∧
    M.lpa618.anchor.node.cccId = 618 ∧
    M.lpa595.disposesToOpenReception = true ∧
    M.lpa596.disposesToOpenReception = true ∧
    M.lpa618.disposesToOpenReception = true ∧
    M.jerusalemStancesPresent .secretImperfectDisciple ∧
    M.jerusalemStancesPresent .politicallyMotivatedAccuser ∧
    M.jerusalemStancesPresent .ignorantManipulatedPopulace ∧
    M.secretDisciplesAndPostPentecostPriestsBelieved ∧
    M.caiaphasExpedientProphecyAndRomanPoliticalPressure ∧
    M.unjustTrialObject.isIntrinsicallyDisordered = true ∧
    M.collectiveBlameObject.isIntrinsicallyDisordered = true ∧
    M.collectiveGuiltAntiDeicideAct.isDeliberate = true ∧
    M.collectiveGuiltAntiDeicideAct.object = M.collectiveBlameObject ∧
    ¬ M.personalLiability .jerusalemNonParticipant ∧
    ¬ M.personalLiability .laterGenerationJewishPerson ∧
    M.ignorantTrialActorAct.isDeliberate = true ∧
    M.ignorantTrialActorAct.object = M.unjustTrialObject ∧
    M.ignorantTrialActorAct.conscience.invincibleIgnorance = true ∧
    M.ignorantTrialActorAct.conscience.culpableNegligence = false ∧
    M.justNonCollectiveJudgmentAct.isDeliberate = true ∧
    M.justNonCollectiveJudgmentAct.isIntegralGood = true ∧
    M.justNonCollectiveJudgmentAct.object = M.justTruthObject ∧
    M.christianSinRelapseAct.isDeliberate = true ∧
    M.christianSinRelapseAct.object.isIntrinsicallyDisordered = true ∧
    M.christianSinRelapseAct.conscience.invincibleIgnorance = false ∧
    M.christianSinRelapseAct.circumstances = [] ∧
    M.christianSinRelapseAct.evaluateSubjectiveCulpability = .fullCulpability ∧
    M.directParticipantJudgmentKnownToGodAlone ∧
    M.noCollectiveGuiltOnJerusalemOrPosterity ∧
    M.ignoranceMitigatesHistoricalTrialImputability ∧
    M.jewsNeverRejectedOrAccursedByScripture ∧
    M.sinnersMoralAuthorsOfPassion ∧
    M.knowingChristianRelapseMoreCulpable
  /--
  @provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
  @provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
  -/
  salvificPlanAndUniversalRedemption :
    M.primaryCausality.movesWithoutViolatingFreedom = true ∧
    M.primaryCausality.creator.isEternal = true ∧
    M.creatorProfile.isEternal = true ∧
    M.secondaryAgency.genuineCreatedEfficacy = true ∧
    M.secondaryAgency.autonomousWithinCreatedOrder = true ∧
    M.secondaryAgency.sustainedByPrimary = true ∧
    M.privatio.evilOrigin = .privationOfDueGood ∧
    M.privatio.godIsAuthorOfMoralEvil = false ∧
    M.privatio.providenceDrawsGoodFromEvil = true ∧
    M.freeHumanResponse.hasReasonAndWill = true ∧
    M.originalSin.isCanonical = true ∧
    M.savingGrace.gratuitouslyGiven = true ∧
    M.meritCooperation.precedingDivineInitiative = true ∧
    M.deathNotBlindChanceOrPassiveScript ∧
    M.foreknownInSavingPlanPreservingFreedom ∧
    M.eternalImmediacyPermitsBlindnessWithoutAuthorship ∧
    M.scripturalSufferingServantRansomConfessedAndTaught ∧
    M.emmausAndApostlesTaughtServantMeaning ∧
    M.preciousLambRansomInFallenFleshLikeness ∧
    M.solidarityWithSinnersWithoutPersonalReprobation ∧
    M.fatherHandedOverSonToReconcileSinners ∧
    M.priorUnmeritedFatherlyLoveSendsExpiation ∧
    M.sonSentAsExpiationWhileStillSinners ∧
    M.universalSalvificWillExcludesNoHuman ∧
    M.manyContrastsUniqueRedeemerWithAllHumanity ∧
    (∀ p : M.HumanPerson, M.diedForPerson p)
  /--
  @provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
  @provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
  @provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
  @provenance ccc_id=618 span=0..798 register=R4_PASTORAL
  -/
  oblationAndDyotheliteObedience :
    M.christology.isCanonical = true ∧
    M.christology.humanSpec.likeUsExceptSin = true ∧
    M.christology.humanWill ≠ M.christology.divineWill ∧
    M.christology.humanWillCooperatingWithDivine = true ∧
    M.christology.humanWillNotOpposed = true ∧
    M.christology.actsAttributedToSonPerson = true ∧
    M.christology.natureOwner M.christology.divineNature = M.christology.trinity.son ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.father M.passionOp ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.son M.passionOp ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.holySpirit M.passionOp ∧
    M.christology.trinity.father ≠ M.christology.trinity.son ∧
    M.christology.trinity.son ≠ M.christology.trinity.holySpirit ∧
    M.christObedientFreedom.isAuthenticExercise = true ∧
    M.christOfferingIntention.isDeliberate = true ∧
    M.christOfferingIntention.allEndsGood = true ∧
    M.justifiedLife.isActive = true ∧
    M.meritCooperation.isAuthenticMerit = true ∧
    M.incarnateFilialMissionEmbracesFathersWill ∧
    M.onceForAllBodilyOfferingInLovingCommunion ∧
    M.wholeLifeDirectedToRedemptiveHourAndCup ∧
    M.baptistSignifiesServantAndPaschalLambRansom ∧
    M.humanHeartFreeInstrumentOfSovereignLove ∧
    M.sovereignFreedomInLayingDownLife ∧
    M.gethsemaneCupAcceptedByHumanWillSubmission ∧
    M.sinlessHumanNatureShrinksFromDeath ∧
    M.definitivePaschalAndNewCovenantReconciliationBlood ∧
    M.uniqueTrinitarianFatherGiftAndSpiritSelfOffering ∧
    M.servantSubstitutionAndAdamObedienceReversal ∧
    M.vicariousServantSatisfactionToFather ∧
    M.loveToEndAndHeadshipOfDivinePersonAvailForAll ∧
    (∀ f : RedemptiveSacrificeFacet, M.facetsActive f) ∧
    M.trentUniqueSalvationSourceMeritedJustification ∧
    M.liturgicalVenerationCrossAsSoleHope ∧
    M.disciplesAndMaryAssociatedWithUniqueCrossMediator ∧
    M.crossOnlyLadderToHeaven
  /--
  @provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
  @provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
  @provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
  -/
  sacramentalEconomy :
    M.lastSupperEucharistCfg.sacrament = .eucharist ∧
    M.lastSupperEucharistCfg.isValid = true ∧
    M.lastSupperEucharistCfg.isLicit = true ∧
    M.lastSupperEucharistCfg.isFruitful = true ∧
    M.lastSupperEucharistCfg.intention.isSufficient = true ∧
    M.apostolicPriesthoodCfg.sacrament = .holyOrders ∧
    M.apostolicPriesthoodCfg.isValid = true ∧
    M.apostolicPriesthoodCfg.isLicit = true ∧
    M.apostolicPriesthoodCfg.isFruitful = true ∧
    M.apostolicPriesthoodCfg.minister.role = .bishop ∧
    (evaluateSacrament M.apostolicPriesthoodCfg).character.indelible = true ∧
    (evaluateSacrament M.apostolicPriesthoodCfg).character.nonRepeatable = true ∧
    M.immersionBaptismCfg.sacrament = .baptism ∧
    M.immersionBaptismCfg.isValid = true ∧
    M.immersionBaptismCfg.isLicit = true ∧
    M.immersionBaptismCfg.isFruitful = true ∧
    M.immersionBaptismCfg.form.trinitarianInvocation = true ∧
    (evaluateSacrament M.immersionBaptismCfg).character.indelible = true ∧
    (evaluateSacrament M.immersionBaptismCfg).character.nonRepeatable = true ∧
    M.baptismalNewLife.isActive = true ∧
    M.baptismalNewLife.adoptedFilialStatus = true ∧
    (∀ m : PaschalSacramentalMode, M.sacramentalModesActive m) ∧
    M.lastSupperFreeVoluntaryMemorialAnticipation ∧
    M.eucharistMemorialAndApostolicPriesthoodInstituted ∧
    M.immersionBaptismSignifiesBurialIntoNewLife
  /--
  @provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
  @provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
  @provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
  @provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
  -/
  burialAndIncorruption :
    M.christology.humanSpec.composition.isCanonical = true ∧
    M.christology.humanSpec.composition.hasMaterialBody = true ∧
    M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    M.christology.humanSpec.composition.soulIsFormOfBody = true ∧
    M.christology.humanSpec.composition.bodyReunitedAtResurrection = true ∧
    M.christology.withoutDivision = true ∧
    M.christology.withoutSeparation = true ∧
    M.tastedDeathSoulBodySeparatedOnHolySaturday ∧
    M.tastedDeathByGraceForEveryone ∧
    M.holySaturdayGreatSabbathCosmicPeace ∧
    M.tombLinksPassibleAndRisenStatesInOnePerson ∧
    M.sonArrestedCorruptionAndSourceOfReunion ∧
    (∀ st : ChristBodySoulState, M.bodyStatesOrdered st) ∧
    M.onePersonRemainsUnitedToBothSeparatedSoulAndBody ∧
    M.noNestorianSplitAtDeath ∧
    M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay ∧
    M.thirdDayResurrectionSignifiedIncorruption

/-! ### Locked *In Brief* Target Predicates (`B18: 619..623`, `B19: 629..630`) -/

/-- @provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY -/
def InBrief619 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.scripturalSufferingServantRansomConfessedAndTaught

/-- @provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY -/
def InBrief620 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.priorUnmeritedFatherlyLoveSendsExpiation ∧
  M.sonSentAsExpiationWhileStillSinners ∧
  M.definitivePaschalAndNewCovenantReconciliationBlood ∧
  M.godInChristReconcilingWorldFormula2Cor5

/-- @provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY -/
def InBrief621 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.christObedientFreedom.isAuthenticExercise = true ∧
  M.sovereignFreedomInLayingDownLife ∧
  M.lastSupperEucharistCfg.sacrament = .eucharist ∧
  M.lastSupperEucharistCfg.isValid = true ∧
  M.lastSupperFreeVoluntaryMemorialAnticipation ∧
  M.lastSupperBothSymbolizedAndMadeReallyPresent

/-- @provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY -/
def InBrief622 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.preciousLambRansomInFallenFleshLikeness ∧
  M.originalSin.isCanonical = true ∧
  M.christology.actsAttributedToSonPerson = true ∧
  (∀ p : M.HumanPerson, M.diedForPerson p) ∧
  M.manyContrastsUniqueRedeemerWithAllHumanity ∧
  M.loveToEndAndHeadshipOfDivinePersonAvailForAll ∧
  M.redemptionConsistsInLoveToEndRansom

/-- @provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY -/
def InBrief623 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.christology.humanWillCooperatingWithDivine = true ∧
  M.gethsemaneCupAcceptedByHumanWillSubmission ∧
  M.servantSubstitutionAndAdamObedienceReversal ∧
  M.vicariousServantSatisfactionToFather ∧
  M.trentUniqueSalvationSourceMeritedJustification ∧
  M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis

/-- @provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY -/
def InBrief629 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.christology.humanSpec.composition.hasMaterialBody = true ∧
  M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
  M.christology.natureOwner M.christology.divineNature = M.christology.trinity.son ∧
  M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
  (∀ p : M.HumanPerson, M.diedForPerson p) ∧
  M.tastedDeathByGraceForEveryone ∧
  M.tastedDeathSoulBodySeparatedOnHolySaturday ∧
  M.trulyIncarnateSonDiedAndWasBuried

/-- @provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY -/
def InBrief630 (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
  M.christology.withoutDivision = true ∧
  M.christology.withoutSeparation = true ∧
  M.onePersonRemainsUnitedToBothSeparatedSoulAndBody ∧
  M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay ∧
  M.personAssumedSeparatedPartsSoBodySawNoDecay

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Locked *In Brief* summary bundle across `inBriefBlock_18` (`619..623`) and
`inBriefBlock_19` (`629..630`) for `P1_20_CrucifixionAndBurial`.
-/
structure CrucifixionAndBurialInBriefPredicates
    (M : CanonicalCrucifixionAndBurialModel) : Prop where
  ib619 : InBrief619 M
  ib620 : InBrief620 M
  ib621 : InBrief621 M
  ib622 : InBrief622 M
  ib623 : InBrief623 M
  ib629 : InBrief629 M
  ib630 : InBrief630 M

/-! ## Section 3: Guardrail Coherence Theorems (`CCC 595..618, 624..628`) -/

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
Anti-deicide and culpability-separation theorem (`CCC 597..598`) via `Kernel.Deontic`:
collective deicide imputation is `.morallyEvil` (`isIntegralGood = false`), neither
Jerusalem non-participants nor Jews across history bear trial guilt, ignorant actors
remain `.nonImputable` despite objective disorder, `justNonCollectiveJudgmentAct`
evaluates `.morallyGood`, and knowing believer relapse incurs `.fullCulpability`.
-/
theorem adjudicated_crucifixion_deontic_antiDeicide_and_culpability
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.collectiveGuiltAntiDeicideAct.evaluateObjective = .morallyEvil ∧
    M.collectiveGuiltAntiDeicideAct.isIntegralGood = false ∧
    ¬ M.personalLiability .jerusalemNonParticipant ∧
    ¬ M.personalLiability .laterGenerationJewishPerson ∧
    M.ignorantTrialActorAct.evaluateObjective = .morallyEvil ∧
    M.ignorantTrialActorAct.evaluateSubjectiveCulpability = .nonImputable ∧
    M.justNonCollectiveJudgmentAct.evaluateObjective = .morallyGood ∧
    M.christianSinRelapseAct.evaluateObjective = .morallyEvil ∧
    M.christianSinRelapseAct.evaluateSubjectiveCulpability = .fullCulpability ∧
    M.christianSinRelapseAct.evaluateSubjectiveCulpability ≠
      M.ignorantTrialActorAct.evaluateSubjectiveCulpability := by
  have ht := hBody.trialAndDeonticResponsibility
  have hColObj : M.collectiveGuiltAntiDeicideAct.object.isIntrinsicallyDisordered = true := by
    rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColEv := intrinsic_evil_object_never_good
    M.collectiveGuiltAntiDeicideAct ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hColObj
  have hColRed := good_end_and_consequences_cannot_redeem_intrinsic_evil
    M.collectiveGuiltAntiDeicideAct hColObj
  have hIgnObj : M.ignorantTrialActorAct.object.isIntrinsicallyDisordered = true := by
    rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIgnSep := invincible_ignorance_separates_objective_from_subjective
    M.ignorantTrialActorAct
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hIgnObj
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJustGood : M.justNonCollectiveJudgmentAct.evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hRelEv := intrinsic_evil_object_never_good
    M.christianSinRelapseAct
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRelSub : M.christianSinRelapseAct.evaluateSubjectiveCulpability = .fullCulpability :=
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNe : M.christianSinRelapseAct.evaluateSubjectiveCulpability ≠
      M.ignorantTrialActorAct.evaluateSubjectiveCulpability := by
    rw [hRelSub, hIgnSep.2]; intro h; cases h
  exact ⟨hColEv, hColRed.1,
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hIgnSep.1, hIgnSep.2, hJustGood, hRelEv, hRelSub, hNe⟩

/--
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Dyothelite obedience, Trinitarian non-collapse, and tomb hypostatic unity (`CCC 606, 612, 614, 626`).
-/
theorem adjudicated_crucifixion_dyothelite_trinitarian_and_burial_unity
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    (M.christology.divineWill ≠ M.christology.humanWill ∧
     M.christology.humanWillCooperatingWithDivine = true ∧
     M.christology.humanWillNotOpposed = true) ∧
    (M.christology.trinity.father ≠ M.christology.trinity.son ∧
     M.christology.trinity.son ≠ M.christology.trinity.holySpirit ∧
     M.christology.trinity.ousiaOf M.christology.trinity.father =
       M.christology.trinity.ousiaOf M.christology.trinity.son) ∧
    (M.christology.divineNature ≠ M.christology.humanNature ∧
     M.christology.natureOwner M.christology.divineNature =
       M.christology.natureOwner M.christology.humanNature ∧
     M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
     M.christology.humanSpec.composition.bodyReunitedAtResurrection = true) := by
  have hdyo := dyothelite_wills_distinct_not_opposed M.christology hBody.oblationAndDyotheliteObedience.1
  have htri := ousia_identity_does_not_collapse_hypostases M.christology.trinity
  have hhyp := hypostaticUnion_distinct_natures_one_person M.christology
  exact
    ⟨⟨hdyo.1, hdyo.2.2.1, hdyo.2.2.2⟩,
     ⟨htri.2.2.1, htri.2.2.2.1, htri.1⟩,
     ⟨hhyp.1, hhyp.2.1, hhyp.2.2, hBody.burialAndIncorruption.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Paschal sacramental triad (`CCC 610, 611, 628`): Eucharist, Holy Orders, and immersion
Baptism are three distinct valid/licit/fruitful sacraments whose *ex opere operato*
validity is invariant to ministerial holiness, while Holy Orders and Baptism imprint
indelible non-repeatable characters (unlike Eucharist).
-/
theorem adjudicated_crucifixion_sacramental_eucharist_orders_baptism
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (g : Bool) :
    M.lastSupperEucharistCfg.sacrament ≠ M.apostolicPriesthoodCfg.sacrament ∧
    M.apostolicPriesthoodCfg.sacrament ≠ M.immersionBaptismCfg.sacrament ∧
    M.lastSupperEucharistCfg.sacrament ≠ M.immersionBaptismCfg.sacrament ∧
    ({ M.lastSupperEucharistCfg with
         minister := { M.lastSupperEucharistCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ M.apostolicPriesthoodCfg with
         minister := { M.apostolicPriesthoodCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ M.immersionBaptismCfg with
         minister := { M.immersionBaptismCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
    (evaluateSacrament M.apostolicPriesthoodCfg).character.indelible = true ∧
    (evaluateSacrament M.immersionBaptismCfg).character.indelible = true ∧
    (evaluateSacrament M.lastSupperEucharistCfg).character.imprintsCharacter = false := by
  have hs := hBody.sacramentalEconomy
  have heSac : M.lastSupperEucharistCfg.sacrament = .eucharist := hs.1
  have heVal : M.lastSupperEucharistCfg.isValid = true := hs.2.1
  have hoSac : M.apostolicPriesthoodCfg.sacrament = .holyOrders := hs.2.2.2.2.2.1
  have hoVal : M.apostolicPriesthoodCfg.isValid = true := hs.2.2.2.2.2.2.1
  have hbSac : M.immersionBaptismCfg.sacrament = .baptism := hs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbVal : M.immersionBaptismCfg.isValid = true := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hne1 : M.lastSupperEucharistCfg.sacrament ≠ M.apostolicPriesthoodCfg.sacrament := by
    rw [heSac, hoSac]; intro h; cases h
  have hne2 : M.apostolicPriesthoodCfg.sacrament ≠ M.immersionBaptismCfg.sacrament := by
    rw [hoSac, hbSac]; intro h; cases h
  have hne3 : M.lastSupperEucharistCfg.sacrament ≠ M.immersionBaptismCfg.sacrament := by
    rw [heSac, hbSac]; intro h; cases h
  have hdE := (valid_independent_of_minister_holiness M.lastSupperEucharistCfg g).trans heVal
  have hdO := (valid_independent_of_minister_holiness M.apostolicPriesthoodCfg g).trans hoVal
  have hdB := (valid_independent_of_minister_holiness M.immersionBaptismCfg g).trans hbVal
  have hChE : (evaluateSacrament M.lastSupperEucharistCfg).character.imprintsCharacter = false := by
    simp [evaluateSacrament, heSac, SacramentKind.hasCharacter]
  exact ⟨hne1, hne2, hne3, hdE, hdO, hdB,
    hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChE⟩

/--
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
Providence, primary-secondary causality, and anti-Manichaean goodness (`CCC 599, 600, 602`).
-/
theorem adjudicated_crucifixion_providence_not_author_of_evil
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
    M.privatio.godIsAuthorOfMoralEvil = false ∧
    M.primaryCausality.movesWithoutViolatingFreedom = true ∧
    M.secondaryAgency.genuineCreatedEfficacy = true ∧
    M.originalSin.sinMode = .contractedOriginalState ∧
    M.originalSin.createdNatureRemainsGood = true ∧
    M.christology.humanSpec.likeUsExceptSin = true := by
  have hsp := hBody.salvificPlanAndUniversalRedemption
  have hpm := privatioBoni_blocks_manichaean_dualism M.privatio
  have hos := originalSin_distinct_from_personal_sin M.originalSin hsp.2.2.2.2.2.2.2.2.2.2.1
  have hog := originalSin_privation_preserves_nature_goodness M.originalSin hsp.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hpm.1, hpm.2.2.2, hsp.1, hsp.2.2.2.1, hos.1, hog.2.1,
    hBody.oblationAndDyotheliteObedience.2.1⟩

/-! ## Section 4: Direct & Bridged *In Brief* Entailments (`B18: 619..623`, `B19: 629..630`) -/

/--
@provenance ccc_id=601 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
Pure zero-bridge direct entailment of `InBrief619` from `CCC 601`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief619
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    InBrief619 M :=
  hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/--
@provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief620` (`604, 613`).
-/
theorem body_directly_entails_inBrief620_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.priorUnmeritedFatherlyLoveSendsExpiation ∧
    M.sonSentAsExpiationWhileStillSinners ∧
    M.definitivePaschalAndNewCovenantReconciliationBlood :=
  ⟨hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
Entailment of `InBrief620` explicitly isolating `IP-1400`
(`IP1400_PaulineCosmicReconciliation2Cor5Bridge`).
-/
theorem body_entails_inBrief620
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1400 : IP1400_PaulineCosmicReconciliation2Cor5Bridge
      M.savingGrace
      M.fatherHandedOverSonToReconcileSinners
      (M.priorUnmeritedFatherlyLoveSendsExpiation ∧ M.sonSentAsExpiationWhileStillSinners)
      M.definitivePaschalAndNewCovenantReconciliationBlood
      M.godInChristReconcilingWorldFormula2Cor5) :
    InBrief620 M :=
  have hc := body_directly_entails_inBrief620_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1400.expiationAndGiftTo2Cor5Reconciliation
     hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.1
     hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
     ⟨hc.1, hc.2.1⟩ hc.2.2⟩

/--
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief621` (`609..610`).
-/
theorem body_directly_entails_inBrief621_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.christObedientFreedom.isAuthenticExercise = true ∧
    M.sovereignFreedomInLayingDownLife ∧
    M.lastSupperEucharistCfg.sacrament = .eucharist ∧
    M.lastSupperEucharistCfg.isValid = true ∧
    M.lastSupperFreeVoluntaryMemorialAnticipation :=
  ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.sacramentalEconomy.1,
   hBody.sacramentalEconomy.2.1,
   hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
Entailment of `InBrief621` explicitly isolating `IP-1401`
(`IP1401_LastSupperSymbolAndRealPresenceBridge`).
-/
theorem body_entails_inBrief621
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1401 : IP1401_LastSupperSymbolAndRealPresenceBridge
      M.lastSupperEucharistCfg M.christObedientFreedom
      M.lastSupperFreeVoluntaryMemorialAnticipation
      M.eucharistMemorialAndApostolicPriesthoodInstituted
      M.lastSupperBothSymbolizedAndMadeReallyPresent) :
    InBrief621 M :=
  have hc := body_directly_entails_inBrief621_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1401.memorialInstitutionToSymbolAndRealPresence
     hc.2.2.1 hc.2.2.2.1 hc.1 hc.2.2.2.2
     hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief622` (`602, 605, 616`).
-/
theorem body_directly_entails_inBrief622_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.preciousLambRansomInFallenFleshLikeness ∧
    M.originalSin.isCanonical = true ∧
    M.christology.actsAttributedToSonPerson = true ∧
    (∀ p : M.HumanPerson, M.diedForPerson p) ∧
    M.manyContrastsUniqueRedeemerWithAllHumanity ∧
    M.loveToEndAndHeadshipOfDivinePersonAvailForAll :=
  ⟨hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.1,
   hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=608 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
Entailment of `InBrief622` explicitly isolating `IP-1402`
(`IP1402_RedemptionRansomLoveIdentityBridge`, Track B stricter non-smoothing boundary).
-/
theorem body_entails_inBrief622
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1402 : IP1402_RedemptionRansomLoveIdentityBridge
      M.christology
      M.preciousLambRansomInFallenFleshLikeness
      M.manyContrastsUniqueRedeemerWithAllHumanity
      M.loveToEndAndHeadshipOfDivinePersonAvailForAll
      M.redemptionConsistsInLoveToEndRansom) :
    InBrief622 M :=
  have hc := body_directly_entails_inBrief622_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
   hip1402.ransomAndLoveToRedemptionIdentity hc.2.2.1 hc.1 hc.2.2.2.2.1 hc.2.2.2.2.2⟩

/--
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief623` (`606, 612, 615, 617`).
-/
theorem body_directly_entails_inBrief623_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.christology.humanWillCooperatingWithDivine = true ∧
    M.gethsemaneCupAcceptedByHumanWillSubmission ∧
    M.servantSubstitutionAndAdamObedienceReversal ∧
    M.vicariousServantSatisfactionToFather ∧
    M.trentUniqueSalvationSourceMeritedJustification :=
  have ho := hBody.oblationAndDyotheliteObedience
  ⟨ho.2.2.2.1,
   ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
Entailment of `InBrief623` explicitly isolating `IP-1403`
(`IP1403_Phil2CrossObedienceServantBridge`, Track A stricter non-smoothing boundary).
-/
theorem body_entails_inBrief623
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1403 : IP1403_Phil2CrossObedienceServantBridge
      M.christology
      (M.servantSubstitutionAndAdamObedienceReversal ∧ M.vicariousServantSatisfactionToFather)
      M.trentUniqueSalvationSourceMeritedJustification
      M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis) :
    InBrief623 M :=
  have hc := body_directly_entails_inBrief623_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1403.obedienceAndServantToPhil2CrossFormula hc.1 ⟨hc.2.2.1, hc.2.2.2.1⟩ hc.2.2.2.2⟩

/--
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief629` (`624, 626`).
-/
theorem body_directly_entails_inBrief629_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.christology.humanSpec.composition.hasMaterialBody = true ∧
    M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    M.christology.natureOwner M.christology.divineNature = M.christology.trinity.son ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    (∀ p : M.HumanPerson, M.diedForPerson p) ∧
    M.tastedDeathByGraceForEveryone ∧
    M.tastedDeathSoulBodySeparatedOnHolySaturday :=
  have hb := hBody.burialAndIncorruption
  ⟨hb.2.1, hb.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.1,
   hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.1,
   hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hb.2.2.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
Entailment of `InBrief629` explicitly isolating `IP-1404`
(`IP1404_IncarnateSonDeathBurialIdentityBridge`, Track B stricter non-smoothing boundary).
-/
theorem body_entails_inBrief629
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1404 : IP1404_IncarnateSonDeathBurialIdentityBridge
      M.christology
      M.tastedDeathByGraceForEveryone
      M.tombLinksPassibleAndRisenStatesInOnePerson
      M.trulyIncarnateSonDiedAndWasBuried) :
    InBrief629 M :=
  have hc := body_directly_entails_inBrief629_core M hBody
  have hb := hBody.burialAndIncorruption
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
   hip1404.tombUnionToIncarnateCreedalSubject
     hc.2.2.2.1 hc.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Direct zero-bridge core of `InBrief630` (`626..627`).
-/
theorem body_directly_entails_inBrief630_core
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.christology.withoutDivision = true ∧
    M.christology.withoutSeparation = true ∧
    M.onePersonRemainsUnitedToBothSeparatedSoulAndBody ∧
    M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay :=
  have hb := hBody.burialAndIncorruption
  ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Entailment of `InBrief630` explicitly isolating `IP-1405`
(`IP1405_TombHypostaticIncorruptionActs13Bridge`, Track B stricter non-smoothing boundary).
-/
theorem body_entails_inBrief630
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1405 : IP1405_TombHypostaticIncorruptionActs13Bridge
      M.christology
      M.onePersonRemainsUnitedToBothSeparatedSoulAndBody
      M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
      M.personAssumedSeparatedPartsSoBodySawNoDecay) :
    InBrief630 M :=
  have hc := body_directly_entails_inBrief630_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1405.hypostaticTombStayToActs13Incorruption
     hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2⟩

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `CrucifixionAndBurialInBriefPredicates M`
across both `B18` (`619..623`) and `B19` (`629..630`) from `CanonicalCrucifixionAndBurialBody M`
plus explicit implicit premises `IP-1400 .. IP-1405` (with zero bridges on `619`).
-/
theorem body_entails_crucifixionAndBurial_inBrief
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1400 : IP1400_PaulineCosmicReconciliation2Cor5Bridge
      M.savingGrace
      M.fatherHandedOverSonToReconcileSinners
      (M.priorUnmeritedFatherlyLoveSendsExpiation ∧ M.sonSentAsExpiationWhileStillSinners)
      M.definitivePaschalAndNewCovenantReconciliationBlood
      M.godInChristReconcilingWorldFormula2Cor5)
    (hip1401 : IP1401_LastSupperSymbolAndRealPresenceBridge
      M.lastSupperEucharistCfg M.christObedientFreedom
      M.lastSupperFreeVoluntaryMemorialAnticipation
      M.eucharistMemorialAndApostolicPriesthoodInstituted
      M.lastSupperBothSymbolizedAndMadeReallyPresent)
    (hip1402 : IP1402_RedemptionRansomLoveIdentityBridge
      M.christology
      M.preciousLambRansomInFallenFleshLikeness
      M.manyContrastsUniqueRedeemerWithAllHumanity
      M.loveToEndAndHeadshipOfDivinePersonAvailForAll
      M.redemptionConsistsInLoveToEndRansom)
    (hip1403 : IP1403_Phil2CrossObedienceServantBridge
      M.christology
      (M.servantSubstitutionAndAdamObedienceReversal ∧ M.vicariousServantSatisfactionToFather)
      M.trentUniqueSalvationSourceMeritedJustification
      M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis)
    (hip1404 : IP1404_IncarnateSonDeathBurialIdentityBridge
      M.christology
      M.tastedDeathByGraceForEveryone
      M.tombLinksPassibleAndRisenStatesInOnePerson
      M.trulyIncarnateSonDiedAndWasBuried)
    (hip1405 : IP1405_TombHypostaticIncorruptionActs13Bridge
      M.christology
      M.onePersonRemainsUnitedToBothSeparatedSoulAndBody
      M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
      M.personAssumedSeparatedPartsSoBodySawNoDecay) :
    CrucifixionAndBurialInBriefPredicates M :=
  { ib619 := body_directly_entails_inBrief619 M hBody
    ib620 := body_entails_inBrief620 M hBody hip1400
    ib621 := body_entails_inBrief621 M hBody hip1401
    ib622 := body_entails_inBrief622 M hBody hip1402
    ib623 := body_entails_inBrief623 M hBody hip1403
    ib629 := body_entails_inBrief629 M hBody hip1404
    ib630 := body_entails_inBrief630 M hBody hip1405 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

private def canonicalCrucifixionRegistryFromModel
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    CrucifixionPastoralRegistry where
  lpa595 := M.lpa595
  lpa596 := M.lpa596
  lpa618 := M.lpa618
  secretDisciplesAndPostPentecostPriestsBelieved := true
  caiaphasExpedientProphecyAndRomanPoliticalPressure := true
  disciplesAndMaryAssociatedWithUniqueCrossMediator := true
  anchorIdsMatch := by
    have ht := hBody.trialAndDeonticResponsibility
    simp [ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1]
  dispositionsOpen :=
    ⟨hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.1,
     hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.1,
     hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Project `(M, hBody)` directly into Blind Track A's `CrucifixionAndBurialBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    CrucifixionAndBurialBodyDoctrine where
  christology := M.christology
  pastoral := canonicalCrucifixionRegistryFromModel M hBody
  deontic :=
    { collectiveGuiltAntiDeicideAct := M.collectiveGuiltAntiDeicideAct
      christianSinRelapseAct := M.christianSinRelapseAct
      ignorantTrialActorAct := M.ignorantTrialActorAct
      personalLiability := M.personalLiability
      directParticipantJudgmentKnownToGodAlone := true
      sinnersMoralAuthorsOfPassion := true
      collectiveDeicideImputationIntrinsicallyEvil := by
        have ht := hBody.trialAndDeonticResponsibility
        refine ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      noCollectiveLiabilityOnJerusalemOrPosterity :=
        ⟨hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      ignoranceMitigatesHistoricalTrialImputability := by
        have ht := hBody.trialAndDeonticResponsibility
        refine ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
          ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      knowingChristianRelapseFullCulpability :=
        ⟨hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trialAndDeonticResponsibility.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  redemption :=
    { primaryCausality := M.primaryCausality
      secondaryAgency := M.secondaryAgency
      privatio := M.privatio
      freeHumanResponse := M.freeHumanResponse
      originalSin := M.originalSin
      HumanPerson := M.HumanPerson
      diedForPerson := M.diedForPerson
      eternalPlanNotChanceOrPassiveScript :=
        ⟨hBody.salvificPlanAndUniversalRedemption.1,
         hBody.salvificPlanAndUniversalRedemption.2.2.2.1,
         hBody.salvificPlanAndUniversalRedemption.2.2.2.2.1⟩
      immediateEternityPermitsBlindnessWithoutAuthoringEvil :=
        ⟨hBody.salvificPlanAndUniversalRedemption.2.1,
         hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.1,
         hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.1,
         hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.1⟩
      scripturalSufferingServantRansomConfessedAndTaught := true
      preciousLambRansomInFallenFleshLikeness :=
        hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.1
      solidarityWithSinnersWithoutPersonalReprobation := true
      priorUnmeritedFatherlyLoveSendsExpiation := true
      universalSalvificWillExcludesNoHuman :=
        hBody.salvificPlanAndUniversalRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      servantSubstitutionAndAdamObedienceReversal := true
      trentUniqueSalvationSourceMeritedJustification := true }
  obedience :=
    { christHumanFreedom := M.christObedientFreedom
      passionOp := M.passionOp
      canonicalUnion := hBody.oblationAndDyotheliteObedience.1
      incarnateFilialMissionEmbracesFathersWill :=
        ⟨hBody.oblationAndDyotheliteObedience.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.1⟩
      wholeLifeDirectedToRedemptiveHourAndCup := true
      baptistSignifiesServantAndPaschalLambRansom := true
      humanHeartFreeInstrumentOfSovereignLove :=
        ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.1⟩
      gethsemaneSinlessHumanNatureSubmitsHumanWillToFather :=
        ⟨hBody.oblationAndDyotheliteObedience.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.1⟩
      definitivePaschalAndNewCovenantReconciliationBlood := true
      uniqueTrinitarianFatherGiftAndSpiritSelfOffering :=
        ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      loveToEndAndHeadshipOfDivinePersonAvailForAll :=
        ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.1⟩ }
  sacramental :=
    { lastSupperEucharistCfg := M.lastSupperEucharistCfg
      apostolicPriesthoodCfg := M.apostolicPriesthoodCfg
      immersionBaptismCfg := M.immersionBaptismCfg
      lastSupperFreeVoluntaryMemorialAnticipation :=
        ⟨hBody.sacramentalEconomy.1, hBody.sacramentalEconomy.2.1,
         hBody.sacramentalEconomy.2.2.1, hBody.sacramentalEconomy.2.2.2.2.1⟩
      eucharistMemorialAndApostolicPriesthoodInstituted :=
        ⟨hBody.sacramentalEconomy.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.1⟩
      immersionBaptismSignifiesBurialAndNewLife :=
        ⟨hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sacramentalEconomy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  burial :=
    { tastedDeathSoulBodySeparatedOnHolySaturday :=
        ⟨hBody.burialAndIncorruption.2.1,
         hBody.burialAndIncorruption.2.2.1,
         hBody.burialAndIncorruption.2.2.2.1⟩
      tombStayArrestsDecayAndPreparesResurrectionReunion :=
        hBody.burialAndIncorruption.2.2.2.2.1
      onePersonRemainsUnitedToBothSeparatedSoulAndBody :=
        ⟨hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.1,
         hBody.oblationAndDyotheliteObedience.2.2.2.2.2.2.2.1,
         hBody.burialAndIncorruption.2.2.2.2.2.1,
         hBody.burialAndIncorruption.2.2.2.2.2.2.1⟩
      realDeathYetCorpsePreservedFromCorruptionUntilThirdDay := true }
  godInChristReconcilingWorldFormula2Cor5 := M.godInChristReconcilingWorldFormula2Cor5
  lastSupperBothSymbolizedAndMadeReallyPresent := M.lastSupperBothSymbolizedAndMadeReallyPresent
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis := M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Project `(M, hBody)` directly into Blind Track B's `CrucifixionBurialSystem`.
-/
def toBlindBSystem
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    CrucifixionBurialSystem where
  trinity := M.christology.trinity
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  primaryCause := M.primaryCausality
  secondaryAgentCause := M.secondaryAgency
  privatio := M.privatio
  humanComposition := M.christology.humanSpec.composition
  originalSin := M.originalSin
  hypostatic := M.christology
  savingGrace := M.savingGrace
  justifiedLife := M.justifiedLife
  meritCooperation := M.meritCooperation
  christObedientFreedom := M.christObedientFreedom
  christOfferingIntention := M.christOfferingIntention
  unjustTrialObject := M.unjustTrialObject
  collectiveBlameObject := M.collectiveBlameObject
  justTruthObject := M.justTruthObject
  ignorantJerusalemAct := M.ignorantTrialActorAct
  collectiveGuiltProjectionAct := M.collectiveGuiltAntiDeicideAct
  knowingChristianSinAct := M.christianSinRelapseAct
  justNonCollectiveJudgmentAct := M.justNonCollectiveJudgmentAct
  eucharistConfig := M.lastSupperEucharistCfg
  holyOrdersConfig := M.apostolicPriesthoodCfg
  baptismBurialConfig := M.immersionBaptismCfg
  baptismalNewLife := M.baptismalNewLife
  r4Anchors := M.r4Anchors
  prayerAnchor595 := M.lpa595
  prayerAnchor596 := M.lpa596
  prayerAnchor618 := M.lpa618
  RedemptiveAgent := M.RedemptiveAgent
  uniqueDivineHumanRedeemer := M.uniqueDivineHumanRedeemer
  mereSinlessCreature := M.mereSinlessCreature
  redeemerDistinctFromCreature := hBody.trialAndDeonticResponsibility.1
  MoralImputabilityCase := M.MoralImputabilityCase
  individualActorCase := M.individualActorCase
  laterCollectiveCase := M.laterCollectiveCase
  imputabilityCasesDistinct := hBody.trialAndDeonticResponsibility.2.1
  jerusalemStancesPresent := M.jerusalemStancesPresent
  authoritiesDividedSomeSecretlyBelieved := M.secretDisciplesAndPostPentecostPriestsBelieved
  postPentecostPriestsPhariseesConverted := M.secretDisciplesAndPostPentecostPriestsBelieved
  sanhedrinBiblicalChargeShiftedToPolitical := M.caiaphasExpedientProphecyAndRomanPoliticalPressure
  politicallyPressuredPilateToCondemn := M.caiaphasExpedientProphecyAndRomanPoliticalPressure
  individualTrialFaultKnownToGodOnly := M.directParticipantJudgmentKnownToGodAlone
  noCollectiveGuiltOnContemporaryJerusalem := M.noCollectiveGuiltOnJerusalemOrPosterity
  ignoranceMitigatesJerusalemResponsibility := M.ignoranceMitigatesHistoricalTrialImputability
  noIndiscriminateGuiltOnAnyGeneration := M.noCollectiveGuiltOnJerusalemOrPosterity
  jewsNeverRejectedOrAccursedByScripture := M.jewsNeverRejectedOrAccursedByScripture
  sinnersUniversallyAuthorsOfPassion := M.sinnersMoralAuthorsOfPassion
  knowingChristianRelapseMoreCulpable := M.knowingChristianRelapseMoreCulpable
  deathNotBlindChanceNorFatalisticScript := M.deathNotBlindChanceOrPassiveScript
  foreknownInSavingPlanPreservingFreedom := M.foreknownInSavingPlanPreservingFreedom
  eternalImmediacyIncorporatesFreeConsent := M.eternalImmediacyPermitsBlindnessWithoutAuthorship
  blindActsPermittedForSalvationWithoutAuthorship := M.eternalImmediacyPermitsBlindnessWithoutAuthorship
  scriptureForetoldServantRansomFromSin := M.scripturalSufferingServantRansomConfessedAndTaught
  apostolicCreedChristDiedForSinsPerScriptures := M.scripturalSufferingServantRansomConfessedAndTaught
  emmausAndApostlesTaughtServantMeaning := M.emmausAndApostlesTaughtServantMeaning
  ransomedByUnblemishedLambBloodForeseen := M.preciousLambRansomInFallenFleshLikeness
  sinlessSonAssumedFallenLikenessForRighteousness := M.preciousLambRansomInFallenFleshLikeness
  solidarityWithoutPersonalReprobation := M.solidarityWithSinnersWithoutPersonalReprobation
  fatherHandedOverSonToReconcileSinners := M.fatherHandedOverSonToReconcileSinners
  antecedentBenevolentLovePriorToMerit := M.priorUnmeritedFatherlyLoveSendsExpiation
  sonSentAsExpiationWhileStillSinners := M.sonSentAsExpiationWhileStillSinners
  universalRedemptionNoHumanExcluded := M.universalSalvificWillExcludesNoHuman
  manyContrastsUniqueRedeemerWithAllHumanity := M.manyContrastsUniqueRedeemerWithAllHumanity
  sonEmbracedFatherWillFromIncarnation := M.incarnateFilialMissionEmbracesFathersWill
  onceForAllBodilyOfferingInLovingCommunion := M.onceForAllBodilyOfferingInLovingCommunion
  passionDesiredAsIncarnationPurpose := M.wholeLifeDirectedToRedemptiveHourAndCup
  jordanLambUnitesServantAndPassover := M.baptistSignifiesServantAndPaschalLambRansom
  humanHeartFreelyInstrumentOfDivineLove := M.humanHeartFreeInstrumentOfSovereignLove
  sovereignFreedomInLayingDownLife := M.sovereignFreedomInLayingDownLife
  lastSupperTransformsMealIntoOfferingMemorial := M.lastSupperFreeVoluntaryMemorialAnticipation
  sacramentalModesActive := M.sacramentalModesActive
  eucharistPerpetuatesSacrificeMemorial := M.eucharistMemorialAndApostolicPriesthoodInstituted
  apostlesIncludedAndInstitutedNewCovenantPriests := M.eucharistMemorialAndApostolicPriesthoodInstituted
  gethsemaniCupAcceptedAfterLastSupper := M.gethsemaneCupAcceptedByHumanWillSubmission
  sinlessHumanNatureShrinksFromDeath := M.sinlessHumanNatureShrinksFromDeath
  humanWillFreelyConsentsToFathersWill := M.gethsemaneCupAcceptedByHumanWillSubmission
  paschalAndNewCovenantSacrificeUnited := M.definitivePaschalAndNewCovenantReconciliationBlood
  uniqueSacrificeSurpassesAllOthers := M.uniqueTrinitarianFatherGiftAndSpiritSelfOffering
  fatherGiftAndSonSpiritOfferingInReparation := M.uniqueTrinitarianFatherGiftAndSpiritSelfOffering
  obedienceReversesAdamMakingManyRighteous := M.servantSubstitutionAndAdamObedienceReversal
  vicariousServantSatisfactionToFather := M.vicariousServantSatisfactionToFather
  loveToEndConfersInfiniteRedemptiveValue := M.loveToEndAndHeadshipOfDivinePersonAvailForAll
  divinePersonHeadEnablesUniversalAtonement := M.loveToEndAndHeadshipOfDivinePersonAvailForAll
  facetsActive := M.facetsActive
  trentCrossSourceOfSalvationAndJustification := M.trentUniqueSalvationSourceMeritedJustification
  liturgicalVenerationCrossAsSoleHope := M.liturgicalVenerationCrossAsSoleHope
  crossSoleMediatorsSacrificeInvitingParticipation := M.disciplesAndMaryAssociatedWithUniqueCrossMediator
  marySupremelyAssociatedFirstBeneficiary := M.disciplesAndMaryAssociatedWithUniqueCrossMediator
  crossOnlyLadderToHeaven := M.crossOnlyLadderToHeaven
  tastedDeathByGraceForEveryone := M.tastedDeathByGraceForEveryone
  trueDeathSeparatedSoulAndBodyInTomb := M.tastedDeathSoulBodySeparatedOnHolySaturday
  holySaturdayGreatSabbathCosmicPeace := M.holySaturdayGreatSabbathCosmicPeace
  tombLinksPassibleAndRisenStatesInOnePerson := M.tombLinksPassibleAndRisenStatesInOnePerson
  sonArrestedCorruptionAndSourceOfReunion := M.sonArrestedCorruptionAndSourceOfReunion
  bodyStatesOrdered := M.bodyStatesOrdered
  divinePersonRetainedBothSeparatedSoulAndBody := M.onePersonRemainsUnitedToBothSeparatedSoulAndBody
  noNestorianSplitAtDeath := M.noNestorianSplitAtDeath
  notOrdinaryCorpsePreservedFromCorruption := M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
  thirdDayResurrectionSignifiedIncorruption := M.thirdDayResurrectionSignifiedIncorruption
  baptismImmersionSignifiesBurialIntoNewLife := M.immersionBaptismSignifiesBurialIntoNewLife
  godInChristReconcilingWorldToHimself := M.godInChristReconcilingWorldFormula2Cor5
  lastSupperBothSymbolizedAndMadeReallyPresent := M.lastSupperBothSymbolizedAndMadeReallyPresent
  redemptionConsistsInLoveToEndRansom := M.redemptionConsistsInLoveToEndRansom
  trulyIncarnateSonDiedAndWasBuried := M.trulyIncarnateSonDiedAndWasBuried
  personAssumedSeparatedPartsSoBodySawNoDecay := M.personAssumedSeparatedPartsSoBodySawNoDecay

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Every `(M, hBody)` directly satisfies Blind Track B's `CrucifixionBurialBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M) :
    CrucifixionBurialBody (toBlindBSystem M hBody) :=
  have ht := hBody.trialAndDeonticResponsibility
  have hsp := hBody.salvificPlanAndUniversalRedemption
  have hob := hBody.oblationAndDyotheliteObedience
  have hsc := hBody.sacramentalEconomy
  have hbu := hBody.burialAndIncorruption
  { trialCulpability :=
      { dividedAuthoritiesAndPostPentecostFaith :=
          ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        sanhedrinTransferAndPilateCoercion :=
          ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        personalJudgmentAndNoCollectiveGuilt :=
          ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        universalSinnersAndBelieverResponsibility :=
          ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
    salvificPlan :=
      { foreknownPlanWithoutFatalism :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1⟩
        eternalImmediacyAndPermissionOfBlindness :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.1,
           hsp.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.1⟩
        scripturalServantRansomFulfillment :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        unblemishedLambAndFallenLikeness :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.1⟩
        solidarySinBearingWithoutReprobation :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        antecedentBenevolentInitiative :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        universalRedemptionWithoutException :=
          ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
    oblationSacrifice :=
      { incarnationFilialWillCommunion :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.1⟩
        passionPurposeOfIncarnation :=
          hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sufferingServantAndPaschalLamb :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .paschalDeliveranceLamb⟩
        freeInstrumentOfDivineLove :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        lastSupperSacramentalMemorial :=
          ⟨hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .lastSupperMemorialSacrifice,
           hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1⟩
        eucharistAndApostolicPriesthoodInstitution :=
          ⟨hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .apostolicNewCovenantPriesthood,
           hsc.2.2.2.2.2.1, hsc.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2.2.2.1⟩
        gethsemaniDyotheliteConsent :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.1, hob.2.2.2.2.1⟩
        paschalAndNewCovenantSacrifice :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .newCovenantCommunionBlood⟩
        uniqueTrinitarianGiftAndReparation :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .filialReparationGift,
           hob.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        obedientSubstitutionAndSatisfaction :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .sufferingServantExpiation⟩
        divinePersonHeadEnablesUniversalSatisfaction :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.1, hob.2.2.2.2.2.2.2.1⟩
        trentMeritedJustificationAndCrossHope :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
    burialBaptism :=
      { tastedDeathAndHolySaturdayRest :=
          ⟨hbu.2.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.2.2.1,
           hbu.1⟩
        tombMeetingPointOfDeathAndLife :=
          ⟨hbu.2.2.2.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        hypostaticContinuityAcrossSeparatedParts :=
          ⟨hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.1.trans hob.2.2.2.2.2.2.2.1.symm⟩
        realDeathWithoutCorpseDecay :=
          ⟨hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        baptismalBurialIntoNewLife :=
          ⟨hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .baptismalImmersionBurial,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
    pastoralAnchoring :=
      { allThreeAnchorsValid :=
          ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩
        prayerAnchorsAnchored :=
          ⟨ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1,
           ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.1⟩
        crossPartnershipAndMarianAssociation :=
          ⟨hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ } }

/-- Lift Blind Track A's `CrucifixionAndBurialBodyDoctrine` into `CanonicalCrucifixionAndBurialModel`. -/
def blindAToCanonical
    (A : CrucifixionAndBurialBodyDoctrine)
    (savingGrace : GraceGift)
    (justifiedLife baptismalNewLife : SupernaturalLife)
    (meritCooperation : GraceFreeWillCooperation)
    (christOfferingIntention : VoluntaryIntention)
    (justNonCollectiveJudgmentAct : MoralAct) :
    CanonicalCrucifixionAndBurialModel where
  christology := A.christology
  creatorProfile := A.christology.divineSpec.creator
  creatureProfile := A.christology.humanSpec.composition.creatureProfile
  primaryCausality := A.redemption.primaryCausality
  secondaryAgency := A.redemption.secondaryAgency
  privatio := A.redemption.privatio
  originalSin := A.redemption.originalSin
  savingGrace := savingGrace
  justifiedLife := justifiedLife
  meritCooperation := meritCooperation
  freeHumanResponse := A.redemption.freeHumanResponse
  christObedientFreedom := A.obedience.christHumanFreedom
  christOfferingIntention := christOfferingIntention
  passionOp := A.obedience.passionOp
  unjustTrialObject := A.deontic.ignorantTrialActorAct.object
  collectiveBlameObject := A.deontic.collectiveGuiltAntiDeicideAct.object
  justTruthObject := justNonCollectiveJudgmentAct.object
  collectiveGuiltAntiDeicideAct := A.deontic.collectiveGuiltAntiDeicideAct
  christianSinRelapseAct := A.deontic.christianSinRelapseAct
  ignorantTrialActorAct := A.deontic.ignorantTrialActorAct
  justNonCollectiveJudgmentAct := justNonCollectiveJudgmentAct
  personalLiability := A.deontic.personalLiability
  lastSupperEucharistCfg := A.sacramental.lastSupperEucharistCfg
  apostolicPriesthoodCfg := A.sacramental.apostolicPriesthoodCfg
  immersionBaptismCfg := A.sacramental.immersionBaptismCfg
  baptismalNewLife := baptismalNewLife
  HumanPerson := A.redemption.HumanPerson
  diedForPerson := A.redemption.diedForPerson
  RedemptiveAgent := Bool
  uniqueDivineHumanRedeemer := true
  mereSinlessCreature := false
  MoralImputabilityCase := Bool
  individualActorCase := true
  laterCollectiveCase := false
  r4Anchors := [A.pastoral.lpa595.anchor, A.pastoral.lpa596.anchor, A.pastoral.lpa618.anchor]
  lpa595 := A.pastoral.lpa595
  lpa596 := A.pastoral.lpa596
  lpa618 := A.pastoral.lpa618
  jerusalemStancesPresent := fun _ => A.pastoral.secretDisciplesAndPostPentecostPriestsBelieved = true
  secretDisciplesAndPostPentecostPriestsBelieved := A.pastoral.secretDisciplesAndPostPentecostPriestsBelieved = true
  caiaphasExpedientProphecyAndRomanPoliticalPressure := A.pastoral.caiaphasExpedientProphecyAndRomanPoliticalPressure = true
  directParticipantJudgmentKnownToGodAlone := A.deontic.directParticipantJudgmentKnownToGodAlone = true
  noCollectiveGuiltOnJerusalemOrPosterity :=
    ¬ A.deontic.personalLiability .jerusalemNonParticipant ∧
    ¬ A.deontic.personalLiability .laterGenerationJewishPerson
  ignoranceMitigatesHistoricalTrialImputability :=
    A.deontic.ignorantTrialActorAct.isDeliberate = true ∧
    A.deontic.ignorantTrialActorAct.object.isIntrinsicallyDisordered = true ∧
    A.deontic.ignorantTrialActorAct.conscience.invincibleIgnorance = true ∧
    A.deontic.ignorantTrialActorAct.conscience.culpableNegligence = false
  jewsNeverRejectedOrAccursedByScripture := A.deontic.collectiveGuiltAntiDeicideAct.object.isIntrinsicallyDisordered = true
  sinnersMoralAuthorsOfPassion := A.deontic.sinnersMoralAuthorsOfPassion = true
  knowingChristianRelapseMoreCulpable := A.deontic.christianSinRelapseAct.evaluateSubjectiveCulpability = .fullCulpability
  deathNotBlindChanceOrPassiveScript :=
    A.redemption.primaryCausality.movesWithoutViolatingFreedom = true ∧
    A.redemption.secondaryAgency.genuineCreatedEfficacy = true ∧
    A.redemption.secondaryAgency.autonomousWithinCreatedOrder = true
  foreknownInSavingPlanPreservingFreedom :=
    A.redemption.primaryCausality.movesWithoutViolatingFreedom = true ∧
    A.redemption.secondaryAgency.genuineCreatedEfficacy = true ∧
    A.redemption.secondaryAgency.autonomousWithinCreatedOrder = true
  eternalImmediacyPermitsBlindnessWithoutAuthorship :=
    A.redemption.primaryCausality.creator.isEternal = true ∧
    A.redemption.privatio.godIsAuthorOfMoralEvil = false ∧
    A.redemption.privatio.providenceDrawsGoodFromEvil = true ∧
    A.redemption.freeHumanResponse.hasReasonAndWill = true
  scripturalSufferingServantRansomConfessedAndTaught := A.redemption.scripturalSufferingServantRansomConfessedAndTaught = true
  emmausAndApostlesTaughtServantMeaning := A.redemption.scripturalSufferingServantRansomConfessedAndTaught = true
  preciousLambRansomInFallenFleshLikeness := A.redemption.originalSin.isCanonical = true
  solidarityWithSinnersWithoutPersonalReprobation := A.redemption.solidarityWithSinnersWithoutPersonalReprobation = true
  fatherHandedOverSonToReconcileSinners := A.redemption.solidarityWithSinnersWithoutPersonalReprobation = true
  priorUnmeritedFatherlyLoveSendsExpiation := A.redemption.priorUnmeritedFatherlyLoveSendsExpiation = true
  sonSentAsExpiationWhileStillSinners := A.redemption.priorUnmeritedFatherlyLoveSendsExpiation = true
  universalSalvificWillExcludesNoHuman := ∀ p : A.redemption.HumanPerson, A.redemption.diedForPerson p
  manyContrastsUniqueRedeemerWithAllHumanity := ∀ p : A.redemption.HumanPerson, A.redemption.diedForPerson p
  incarnateFilialMissionEmbracesFathersWill :=
    A.christology.humanWillCooperatingWithDivine = true ∧
    A.christology.humanWillNotOpposed = true
  onceForAllBodilyOfferingInLovingCommunion :=
    A.christology.humanWillCooperatingWithDivine = true ∧
    A.christology.humanWillNotOpposed = true
  wholeLifeDirectedToRedemptiveHourAndCup := A.obedience.wholeLifeDirectedToRedemptiveHourAndCup = true
  baptistSignifiesServantAndPaschalLambRansom := A.obedience.baptistSignifiesServantAndPaschalLambRansom = true
  humanHeartFreeInstrumentOfSovereignLove :=
    A.obedience.christHumanFreedom.isAuthenticExercise = true ∧
    A.christology.actsAttributedToSonPerson = true
  sovereignFreedomInLayingDownLife :=
    A.obedience.christHumanFreedom.isAuthenticExercise = true ∧
    A.christology.actsAttributedToSonPerson = true
  lastSupperFreeVoluntaryMemorialAnticipation :=
    A.sacramental.lastSupperEucharistCfg.sacrament = .eucharist ∧
    A.sacramental.lastSupperEucharistCfg.isValid = true ∧
    A.sacramental.lastSupperEucharistCfg.isLicit = true ∧
    A.sacramental.lastSupperEucharistCfg.intention.isSufficient = true
  sacramentalModesActive := fun _ => A.sacramental.lastSupperEucharistCfg.isValid = true
  eucharistMemorialAndApostolicPriesthoodInstituted :=
    A.sacramental.apostolicPriesthoodCfg.sacrament = .holyOrders ∧
    A.sacramental.apostolicPriesthoodCfg.isValid = true ∧
    A.sacramental.apostolicPriesthoodCfg.minister.role = .bishop ∧
    (evaluateSacrament A.sacramental.apostolicPriesthoodCfg).character.indelible = true ∧
    (evaluateSacrament A.sacramental.apostolicPriesthoodCfg).character.nonRepeatable = true
  gethsemaneCupAcceptedByHumanWillSubmission :=
    A.christology.humanSpec.likeUsExceptSin = true ∧
    A.christology.humanWill ≠ A.christology.divineWill ∧
    A.christology.humanWillCooperatingWithDivine = true ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son
  sinlessHumanNatureShrinksFromDeath :=
    A.christology.humanSpec.likeUsExceptSin = true ∧
    A.christology.humanWill ≠ A.christology.divineWill ∧
    A.christology.humanWillCooperatingWithDivine = true ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son
  definitivePaschalAndNewCovenantReconciliationBlood := A.obedience.definitivePaschalAndNewCovenantReconciliationBlood = true
  uniqueTrinitarianFatherGiftAndSpiritSelfOffering :=
    A.christology.trinity.actsAdExtra A.christology.trinity.father A.obedience.passionOp ∧
    A.christology.trinity.actsAdExtra A.christology.trinity.son A.obedience.passionOp ∧
    A.christology.trinity.actsAdExtra A.christology.trinity.holySpirit A.obedience.passionOp ∧
    A.christology.trinity.father ≠ A.christology.trinity.son ∧
    A.christology.trinity.son ≠ A.christology.trinity.holySpirit
  servantSubstitutionAndAdamObedienceReversal := A.redemption.servantSubstitutionAndAdamObedienceReversal = true
  vicariousServantSatisfactionToFather := A.redemption.servantSubstitutionAndAdamObedienceReversal = true
  loveToEndAndHeadshipOfDivinePersonAvailForAll :=
    A.christology.natureOwner A.christology.divineNature = A.christology.trinity.son ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son ∧
    A.christology.actsAttributedToSonPerson = true
  facetsActive := fun _ =>
    A.christology.natureOwner A.christology.divineNature = A.christology.trinity.son ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son ∧
    A.christology.actsAttributedToSonPerson = true
  trentUniqueSalvationSourceMeritedJustification := A.redemption.trentUniqueSalvationSourceMeritedJustification = true
  liturgicalVenerationCrossAsSoleHope := A.redemption.trentUniqueSalvationSourceMeritedJustification = true
  disciplesAndMaryAssociatedWithUniqueCrossMediator := A.pastoral.disciplesAndMaryAssociatedWithUniqueCrossMediator = true
  crossOnlyLadderToHeaven := A.pastoral.disciplesAndMaryAssociatedWithUniqueCrossMediator = true
  tastedDeathSoulBodySeparatedOnHolySaturday :=
    A.christology.humanSpec.composition.hasMaterialBody = true ∧
    A.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    A.christology.humanSpec.composition.soulIsFormOfBody = true
  tastedDeathByGraceForEveryone :=
    A.christology.humanSpec.composition.hasMaterialBody = true ∧
    A.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    A.christology.humanSpec.composition.soulIsFormOfBody = true
  holySaturdayGreatSabbathCosmicPeace :=
    A.christology.humanSpec.composition.hasMaterialBody = true ∧
    A.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    A.christology.humanSpec.composition.soulIsFormOfBody = true
  tombLinksPassibleAndRisenStatesInOnePerson := A.christology.humanSpec.composition.bodyReunitedAtResurrection = true
  sonArrestedCorruptionAndSourceOfReunion := A.christology.humanSpec.composition.bodyReunitedAtResurrection = true
  bodyStatesOrdered := fun _ => A.burial.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay = true
  onePersonRemainsUnitedToBothSeparatedSoulAndBody :=
    A.christology.natureOwner A.christology.divineNature = A.christology.trinity.son ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son ∧
    A.christology.withoutDivision = true ∧
    A.christology.withoutSeparation = true
  noNestorianSplitAtDeath :=
    A.christology.natureOwner A.christology.divineNature = A.christology.trinity.son ∧
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son ∧
    A.christology.withoutDivision = true ∧
    A.christology.withoutSeparation = true
  realDeathYetCorpsePreservedFromCorruptionUntilThirdDay := A.burial.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay = true
  thirdDayResurrectionSignifiedIncorruption := A.burial.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay = true
  immersionBaptismSignifiesBurialIntoNewLife :=
    A.sacramental.immersionBaptismCfg.sacrament = .baptism ∧
    A.sacramental.immersionBaptismCfg.isValid = true ∧
    A.sacramental.immersionBaptismCfg.form.trinitarianInvocation = true ∧
    (evaluateSacrament A.sacramental.immersionBaptismCfg).character.indelible = true ∧
    (evaluateSacrament A.sacramental.immersionBaptismCfg).character.nonRepeatable = true
  godInChristReconcilingWorldFormula2Cor5 := A.godInChristReconcilingWorldFormula2Cor5
  lastSupperBothSymbolizedAndMadeReallyPresent := A.lastSupperBothSymbolizedAndMadeReallyPresent
  redemptionConsistsInLoveToEndRansom := False
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis := A.phil2CrossObedienceFulfillsIs53AndRom5Synthesis
  trulyIncarnateSonDiedAndWasBuried := False
  personAssumedSeparatedPartsSoBodySawNoDecay := False

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Blind Track A lifts cleanly into `CanonicalCrucifixionAndBurialBody` when paired with
Track B's Kernel enrichments (`savingGrace`, `justifiedLife`, `baptismalNewLife`,
`meritCooperation`, `christOfferingIntention`, `justNonCollectiveJudgmentAct`, and
bounded pastoral anchors).
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (A : CrucifixionAndBurialBodyDoctrine)
    (savingGrace : GraceGift)
    (justifiedLife baptismalNewLife : SupernaturalLife)
    (meritCooperation : GraceFreeWillCooperation)
    (christOfferingIntention : VoluntaryIntention)
    (justNonCollectiveJudgmentAct : MoralAct)
    (hTrackBKernel :
      savingGrace.gratuitouslyGiven = true ∧
      meritCooperation.precedingDivineInitiative = true ∧
      meritCooperation.isAuthenticMerit = true ∧
      justifiedLife.isActive = true ∧
      baptismalNewLife.isActive = true ∧
      baptismalNewLife.adoptedFilialStatus = true ∧
      christOfferingIntention.isDeliberate = true ∧
      christOfferingIntention.allEndsGood = true ∧
      justNonCollectiveJudgmentAct.isDeliberate = true ∧
      justNonCollectiveJudgmentAct.isIntegralGood = true ∧
      A.christology.divineSpec.creator.isEternal = true ∧
      A.redemption.secondaryAgency.sustainedByPrimary = true ∧
      A.redemption.privatio.evilOrigin = .privationOfDueGood ∧
      A.deontic.christianSinRelapseAct.conscience.invincibleIgnorance = false ∧
      A.deontic.christianSinRelapseAct.circumstances = [] ∧
      A.sacramental.lastSupperEucharistCfg.isFruitful = true ∧
      A.sacramental.apostolicPriesthoodCfg.isLicit = true ∧
      A.sacramental.apostolicPriesthoodCfg.isFruitful = true ∧
      A.sacramental.immersionBaptismCfg.isLicit = true ∧
      A.sacramental.immersionBaptismCfg.isFruitful = true)
    (hPastBounds :
      [A.pastoral.lpa595.anchor, A.pastoral.lpa596.anchor, A.pastoral.lpa618.anchor].all (fun a =>
        decide (a.node.primaryRegister = .R4_PASTORAL) &&
        nodeValid a.node &&
        a.span.fitsNode a.node) = true) :
    CanonicalCrucifixionAndBurialBody
      (blindAToCanonical A savingGrace justifiedLife baptismalNewLife
        meritCooperation christOfferingIntention justNonCollectiveJudgmentAct) := by
  have hf := A.bodyCoreFlagsHold
  let hde := A.deontic
  let hre := A.redemption
  let hob := A.obedience
  let hsc := A.sacramental
  let hbu := A.burial
  have hdis := A.pastoral.dispositionsOpen
  have hids := A.pastoral.anchorIdsMatch
  simp only [List.cons.injEq, and_true] at hids
  have hMap :
      [A.pastoral.lpa595.anchor, A.pastoral.lpa596.anchor, A.pastoral.lpa618.anchor].map
        (·.node.cccId) = [595, 596, 618] := by
    simp [hids.1, hids.2.1, hids.2.2]
  have hNodup :
      ([A.pastoral.lpa595.anchor, A.pastoral.lpa596.anchor, A.pastoral.lpa618.anchor].map
        (·.node.cccId)).Nodup := by
    rw [hMap]; decide
  have hCompCan : A.christology.humanSpec.composition.isCanonical = true := by
    have hcan := hob.canonicalUnion
    simp only [HypostaticUnion.isCanonical, HumanNature.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.1.1.2.1.1.1
  have hEuchInt : hsc.lastSupperEucharistCfg.intention.isSufficient = true :=
    hsc.lastSupperFreeVoluntaryMemorialAnticipation.2.2.2
  refine
    { trialAndDeonticResponsibility :=
        ⟨(by intro h; cases h), (by intro h; cases h), rfl, hMap, hNodup, hPastBounds,
         hids.1, hids.2.1, hids.2.2, hdis.1, hdis.2.1, hdis.2.2,
         hf.1, hf.1, hf.1, hf.1, hf.2.1,
         hde.ignoranceMitigatesHistoricalTrialImputability.2.1,
         hde.collectiveDeicideImputationIntrinsicallyEvil.2,
         hde.collectiveDeicideImputationIntrinsicallyEvil.1, rfl,
         hde.noCollectiveLiabilityOnJerusalemOrPosterity.1,
         hde.noCollectiveLiabilityOnJerusalemOrPosterity.2,
         hde.ignoranceMitigatesHistoricalTrialImputability.1, rfl,
         hde.ignoranceMitigatesHistoricalTrialImputability.2.2.1,
         hde.ignoranceMitigatesHistoricalTrialImputability.2.2.2,
         hTrackBKernel.2.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.1, rfl,
         hde.knowingChristianRelapseFullCulpability.1,
         hde.knowingChristianRelapseFullCulpability.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hde.knowingChristianRelapseFullCulpability.2.2,
         hf.2.2.2.1,
         ⟨hde.noCollectiveLiabilityOnJerusalemOrPosterity.1,
          hde.noCollectiveLiabilityOnJerusalemOrPosterity.2⟩,
         hde.ignoranceMitigatesHistoricalTrialImputability,
         hde.collectiveDeicideImputationIntrinsicallyEvil.2,
         hf.2.2.2.2.1,
         hde.knowingChristianRelapseFullCulpability.2.2⟩
      salvificPlanAndUniversalRedemption :=
        ⟨hre.eternalPlanNotChanceOrPassiveScript.1,
         hre.immediateEternityPermitsBlindnessWithoutAuthoringEvil.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.1,
         hre.eternalPlanNotChanceOrPassiveScript.2.1,
         hre.eternalPlanNotChanceOrPassiveScript.2.2,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hre.immediateEternityPermitsBlindnessWithoutAuthoringEvil.2.1,
         hre.immediateEternityPermitsBlindnessWithoutAuthoringEvil.2.2.1,
         hre.immediateEternityPermitsBlindnessWithoutAuthoringEvil.2.2.2,
         hre.preciousLambRansomInFallenFleshLikeness,
         hTrackBKernel.1,
         hTrackBKernel.2.1,
         hre.eternalPlanNotChanceOrPassiveScript,
         hre.eternalPlanNotChanceOrPassiveScript,
         hre.immediateEternityPermitsBlindnessWithoutAuthoringEvil,
         hf.2.2.2.2.2.1, hf.2.2.2.2.2.1,
         hre.preciousLambRansomInFallenFleshLikeness,
         hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         hre.universalSalvificWillExcludesNoHuman,
         hre.universalSalvificWillExcludesNoHuman,
         hre.universalSalvificWillExcludesNoHuman⟩
      oblationAndDyotheliteObedience :=
        ⟨hob.canonicalUnion,
         hob.gethsemaneSinlessHumanNatureSubmitsHumanWillToFather.1,
         hob.gethsemaneSinlessHumanNatureSubmitsHumanWillToFather.2.1,
         hob.incarnateFilialMissionEmbracesFathersWill.1,
         hob.incarnateFilialMissionEmbracesFathersWill.2,
         hob.humanHeartFreeInstrumentOfSovereignLove.2,
         hob.loveToEndAndHeadshipOfDivinePersonAvailForAll.1,
         hob.loveToEndAndHeadshipOfDivinePersonAvailForAll.2.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering.2.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering.2.2.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering.2.2.2.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering.2.2.2.2,
         hob.humanHeartFreeInstrumentOfSovereignLove.1,
         hTrackBKernel.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.1,
         hTrackBKernel.2.2.1,
         hob.incarnateFilialMissionEmbracesFathersWill,
         hob.incarnateFilialMissionEmbracesFathersWill,
         hf.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hob.humanHeartFreeInstrumentOfSovereignLove,
         hob.humanHeartFreeInstrumentOfSovereignLove,
         hob.gethsemaneSinlessHumanNatureSubmitsHumanWillToFather,
         hob.gethsemaneSinlessHumanNatureSubmitsHumanWillToFather,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hob.uniqueTrinitarianFatherGiftAndSpiritSelfOffering,
         hf.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.1,
         hob.loveToEndAndHeadshipOfDivinePersonAvailForAll,
         fun _ => hob.loveToEndAndHeadshipOfDivinePersonAvailForAll,
         hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.1, hf.2.2.1⟩
      sacramentalEconomy :=
        ⟨hsc.lastSupperFreeVoluntaryMemorialAnticipation.1,
         hsc.lastSupperFreeVoluntaryMemorialAnticipation.2.1,
         hsc.lastSupperFreeVoluntaryMemorialAnticipation.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hEuchInt,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted.1,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted.2.2.1,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted.2.2.2.1,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted.2.2.2.2,
         hsc.immersionBaptismSignifiesBurialAndNewLife.1,
         hsc.immersionBaptismSignifiesBurialAndNewLife.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hsc.immersionBaptismSignifiesBurialAndNewLife.2.2.1,
         hsc.immersionBaptismSignifiesBurialAndNewLife.2.2.2.1,
         hsc.immersionBaptismSignifiesBurialAndNewLife.2.2.2.2,
         hTrackBKernel.2.2.2.2.1,
         hTrackBKernel.2.2.2.2.2.1,
         fun _ => hsc.lastSupperFreeVoluntaryMemorialAnticipation.2.1,
         hsc.lastSupperFreeVoluntaryMemorialAnticipation,
         hsc.eucharistMemorialAndApostolicPriesthoodInstituted,
         hsc.immersionBaptismSignifiesBurialAndNewLife⟩
      burialAndIncorruption :=
        ⟨hCompCan,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday.1,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday.2.1,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday.2.2,
         hbu.tombStayArrestsDecayAndPreparesResurrectionReunion,
         hbu.onePersonRemainsUnitedToBothSeparatedSoulAndBody.2.2.1,
         hbu.onePersonRemainsUnitedToBothSeparatedSoulAndBody.2.2.2,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday,
         hbu.tastedDeathSoulBodySeparatedOnHolySaturday,
         hbu.tombStayArrestsDecayAndPreparesResurrectionReunion,
         hbu.tombStayArrestsDecayAndPreparesResurrectionReunion,
         fun _ => hf.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hbu.onePersonRemainsUnitedToBothSeparatedSoulAndBody,
         hbu.onePersonRemainsUnitedToBothSeparatedSoulAndBody,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }

/-- Lift Blind Track B's `CrucifixionBurialSystem` into `CanonicalCrucifixionAndBurialModel`. -/
def blindBToCanonical
    (S : CrucifixionBurialSystem) (passionOp : S.hypostatic.trinity.OperationAdExtra) :
    CanonicalCrucifixionAndBurialModel where
  christology := S.hypostatic
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  primaryCausality := S.primaryCause
  secondaryAgency := S.secondaryAgentCause
  privatio := S.privatio
  originalSin := S.originalSin
  savingGrace := S.savingGrace
  justifiedLife := S.justifiedLife
  meritCooperation := S.meritCooperation
  freeHumanResponse := S.christObedientFreedom
  christObedientFreedom := S.christObedientFreedom
  christOfferingIntention := S.christOfferingIntention
  passionOp := passionOp
  unjustTrialObject := S.unjustTrialObject
  collectiveBlameObject := S.collectiveBlameObject
  justTruthObject := S.justTruthObject
  collectiveGuiltAntiDeicideAct := S.collectiveGuiltProjectionAct
  christianSinRelapseAct := S.knowingChristianSinAct
  ignorantTrialActorAct := S.ignorantJerusalemAct
  justNonCollectiveJudgmentAct := S.justNonCollectiveJudgmentAct
  personalLiability := fun
    | .jerusalemNonParticipant | .laterGenerationJewishPerson => False
    | _ => S.sinnersUniversallyAuthorsOfPassion
  lastSupperEucharistCfg := S.eucharistConfig
  apostolicPriesthoodCfg := S.holyOrdersConfig
  immersionBaptismCfg := S.baptismBurialConfig
  baptismalNewLife := S.baptismalNewLife
  HumanPerson := Bool
  diedForPerson := fun _ => S.universalRedemptionNoHumanExcluded
  RedemptiveAgent := S.RedemptiveAgent
  uniqueDivineHumanRedeemer := S.uniqueDivineHumanRedeemer
  mereSinlessCreature := S.mereSinlessCreature
  MoralImputabilityCase := S.MoralImputabilityCase
  individualActorCase := S.individualActorCase
  laterCollectiveCase := S.laterCollectiveCase
  r4Anchors := S.r4Anchors
  lpa595 := S.prayerAnchor595
  lpa596 := S.prayerAnchor596
  lpa618 := S.prayerAnchor618
  jerusalemStancesPresent := S.jerusalemStancesPresent
  secretDisciplesAndPostPentecostPriestsBelieved :=
    S.authoritiesDividedSomeSecretlyBelieved ∧ S.postPentecostPriestsPhariseesConverted
  caiaphasExpedientProphecyAndRomanPoliticalPressure :=
    S.sanhedrinBiblicalChargeShiftedToPolitical ∧ S.politicallyPressuredPilateToCondemn
  directParticipantJudgmentKnownToGodAlone := S.individualTrialFaultKnownToGodOnly
  noCollectiveGuiltOnJerusalemOrPosterity :=
    S.noCollectiveGuiltOnContemporaryJerusalem ∧ S.noIndiscriminateGuiltOnAnyGeneration
  ignoranceMitigatesHistoricalTrialImputability := S.ignoranceMitigatesJerusalemResponsibility
  jewsNeverRejectedOrAccursedByScripture := S.jewsNeverRejectedOrAccursedByScripture
  sinnersMoralAuthorsOfPassion := S.sinnersUniversallyAuthorsOfPassion
  knowingChristianRelapseMoreCulpable := S.knowingChristianRelapseMoreCulpable
  deathNotBlindChanceOrPassiveScript := S.deathNotBlindChanceNorFatalisticScript
  foreknownInSavingPlanPreservingFreedom := S.foreknownInSavingPlanPreservingFreedom
  eternalImmediacyPermitsBlindnessWithoutAuthorship :=
    S.eternalImmediacyIncorporatesFreeConsent ∧ S.blindActsPermittedForSalvationWithoutAuthorship
  scripturalSufferingServantRansomConfessedAndTaught := S.apostolicCreedChristDiedForSinsPerScriptures
  emmausAndApostlesTaughtServantMeaning := S.emmausAndApostlesTaughtServantMeaning
  preciousLambRansomInFallenFleshLikeness := S.ransomedByUnblemishedLambBloodForeseen
  solidarityWithSinnersWithoutPersonalReprobation := S.solidarityWithoutPersonalReprobation
  fatherHandedOverSonToReconcileSinners := S.fatherHandedOverSonToReconcileSinners
  priorUnmeritedFatherlyLoveSendsExpiation := S.antecedentBenevolentLovePriorToMerit
  sonSentAsExpiationWhileStillSinners := S.sonSentAsExpiationWhileStillSinners
  universalSalvificWillExcludesNoHuman := S.universalRedemptionNoHumanExcluded
  manyContrastsUniqueRedeemerWithAllHumanity := S.manyContrastsUniqueRedeemerWithAllHumanity
  incarnateFilialMissionEmbracesFathersWill := S.sonEmbracedFatherWillFromIncarnation
  onceForAllBodilyOfferingInLovingCommunion := S.onceForAllBodilyOfferingInLovingCommunion
  wholeLifeDirectedToRedemptiveHourAndCup := S.passionDesiredAsIncarnationPurpose
  baptistSignifiesServantAndPaschalLambRansom := S.jordanLambUnitesServantAndPassover
  humanHeartFreeInstrumentOfSovereignLove := S.humanHeartFreelyInstrumentOfDivineLove
  sovereignFreedomInLayingDownLife := S.sovereignFreedomInLayingDownLife
  lastSupperFreeVoluntaryMemorialAnticipation := S.lastSupperTransformsMealIntoOfferingMemorial
  sacramentalModesActive := S.sacramentalModesActive
  eucharistMemorialAndApostolicPriesthoodInstituted :=
    S.eucharistPerpetuatesSacrificeMemorial ∧ S.apostlesIncludedAndInstitutedNewCovenantPriests
  gethsemaneCupAcceptedByHumanWillSubmission := S.humanWillFreelyConsentsToFathersWill
  sinlessHumanNatureShrinksFromDeath := S.sinlessHumanNatureShrinksFromDeath
  definitivePaschalAndNewCovenantReconciliationBlood := S.paschalAndNewCovenantSacrificeUnited
  uniqueTrinitarianFatherGiftAndSpiritSelfOffering := S.fatherGiftAndSonSpiritOfferingInReparation
  servantSubstitutionAndAdamObedienceReversal := S.obedienceReversesAdamMakingManyRighteous
  vicariousServantSatisfactionToFather := S.vicariousServantSatisfactionToFather
  loveToEndAndHeadshipOfDivinePersonAvailForAll := S.loveToEndConfersInfiniteRedemptiveValue
  facetsActive := S.facetsActive
  trentUniqueSalvationSourceMeritedJustification := S.trentCrossSourceOfSalvationAndJustification
  liturgicalVenerationCrossAsSoleHope := S.liturgicalVenerationCrossAsSoleHope
  disciplesAndMaryAssociatedWithUniqueCrossMediator :=
    S.crossSoleMediatorsSacrificeInvitingParticipation ∧
    S.marySupremelyAssociatedFirstBeneficiary
  crossOnlyLadderToHeaven := S.crossOnlyLadderToHeaven
  tastedDeathSoulBodySeparatedOnHolySaturday := S.trueDeathSeparatedSoulAndBodyInTomb
  tastedDeathByGraceForEveryone := S.tastedDeathByGraceForEveryone
  holySaturdayGreatSabbathCosmicPeace := S.holySaturdayGreatSabbathCosmicPeace
  tombLinksPassibleAndRisenStatesInOnePerson := S.tombLinksPassibleAndRisenStatesInOnePerson
  sonArrestedCorruptionAndSourceOfReunion := S.sonArrestedCorruptionAndSourceOfReunion
  bodyStatesOrdered := S.bodyStatesOrdered
  onePersonRemainsUnitedToBothSeparatedSoulAndBody := S.divinePersonRetainedBothSeparatedSoulAndBody
  noNestorianSplitAtDeath := S.noNestorianSplitAtDeath
  realDeathYetCorpsePreservedFromCorruptionUntilThirdDay := S.notOrdinaryCorpsePreservedFromCorruption
  thirdDayResurrectionSignifiedIncorruption := S.thirdDayResurrectionSignifiedIncorruption
  immersionBaptismSignifiesBurialIntoNewLife := S.baptismImmersionSignifiesBurialIntoNewLife
  godInChristReconcilingWorldFormula2Cor5 := S.godInChristReconcilingWorldToHimself
  lastSupperBothSymbolizedAndMadeReallyPresent := S.lastSupperBothSymbolizedAndMadeReallyPresent
  redemptionConsistsInLoveToEndRansom := S.redemptionConsistsInLoveToEndRansom
  phil2CrossObedienceFulfillsIs53AndRom5Synthesis := False
  trulyIncarnateSonDiedAndWasBuried := S.trulyIncarnateSonDiedAndWasBuried
  personAssumedSeparatedPartsSoBodySawNoDecay := S.personAssumedSeparatedPartsSoBodySawNoDecay

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Blind Track B (`CrucifixionBurialBody S`) lifts cleanly into `CanonicalCrucifixionAndBurialBody`
when paired with `S.hypostatic.trinity` alignment, `passionOp` ad-extra action, and
Track A's Kernel invariants (`primaryCause.creator.isEternal`, `christObedientFreedom.hasReasonAndWill`,
`eucharistConfig.intention.isSufficient`, `hypostatic.withoutDivision/withoutSeparation`,
and non-repeatable Holy Orders / Baptism character).
-/
theorem blindB_withKernelEnrichment_implies_canonicalBody
    (S : CrucifixionBurialSystem) (hB : CrucifixionBurialBody S)
    (passionOp : S.hypostatic.trinity.OperationAdExtra)
    (hTrinOp :
      S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.father passionOp ∧
      S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.son passionOp ∧
      S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.holySpirit passionOp)
    (hExtra :
      S.primaryCause.creator.isEternal = true ∧
      S.secondaryAgentCause.autonomousWithinCreatedOrder = true ∧
      S.christObedientFreedom.hasReasonAndWill = true ∧
      S.eucharistConfig.intention.isSufficient = true ∧
      S.hypostatic.withoutDivision = true ∧
      S.hypostatic.withoutSeparation = true) :
    CanonicalCrucifixionAndBurialBody (blindBToCanonical S passionOp) := by
  have hdeo := crucifixionBody_deontic_guilt_asymmetry hB
  have htr := hB.trialCulpability
  have hsp := hB.salvificPlan
  have hob := hB.oblationSacrifice
  have hbu := hB.burialBaptism
  have hpa := hB.pastoralAnchoring
  have hCompCan : S.hypostatic.humanSpec.composition.isCanonical = true := by
    have hcan := hob.incarnationFilialWillCommunion.2.2
    simp only [HypostaticUnion.isCanonical, HumanNature.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.1.1.2.1.1.1
  have hCompParts :
      S.hypostatic.humanSpec.composition.hasMaterialBody = true ∧
      S.hypostatic.humanSpec.composition.hasSpiritualSoul = true ∧
      S.hypostatic.humanSpec.composition.soulIsFormOfBody = true ∧
      S.hypostatic.humanSpec.composition.bodyReunitedAtResurrection = true := by
    have hcc := hCompCan
    simp only [CompositeHumanNature.isCanonical, Bool.and_eq_true] at hcc
    exact ⟨hcc.1.1.1.1.1.1.1.1.1.2, hcc.1.1.1.1.1.1.1.1.2, hcc.1.1.1.1.1.1.1.2, hcc.1.1.1.2⟩
  have hdyo := dyothelite_wills_distinct_not_opposed
    S.hypostatic hob.incarnationFilialWillCommunion.2.2
  have hordVal := hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.2.1
  have hordSac := hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.1
  have hordChar :
      (evaluateSacrament S.holyOrdersConfig).character.indelible = true ∧
      (evaluateSacrament S.holyOrdersConfig).character.nonRepeatable = true := by
    simp [evaluateSacrament, hordSac, hordVal, SacramentKind.hasCharacter]
  have hbapVal := hbu.baptismalBurialIntoNewLife.2.2.2.1
  have hbapSac := hbu.baptismalBurialIntoNewLife.2.2.1
  have hbapChar := valid_baptism_imprints_indelible_nonrepeatable_character hbapSac hbapVal
  exact
    { trialAndDeonticResponsibility :=
        ⟨S.redeemerDistinctFromCreature, S.imputabilityCasesDistinct,
         hpa.allThreeAnchorsValid.1, hpa.allThreeAnchorsValid.2.1,
         hpa.allThreeAnchorsValid.2.2.1, hpa.allThreeAnchorsValid.2.2.2,
         hpa.prayerAnchorsAnchored.1, hpa.prayerAnchorsAnchored.2.1,
         hpa.prayerAnchorsAnchored.2.2.1, hpa.prayerAnchorsAnchored.2.2.2.1,
         hpa.prayerAnchorsAnchored.2.2.2.2.1, hpa.prayerAnchorsAnchored.2.2.2.2.2,
         htr.dividedAuthoritiesAndPostPentecostFaith.2.2,
         htr.sanhedrinTransferAndPilateCoercion.2.2,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.1,
         ⟨htr.dividedAuthoritiesAndPostPentecostFaith.1,
          htr.dividedAuthoritiesAndPostPentecostFaith.2.1⟩,
         ⟨htr.sanhedrinTransferAndPilateCoercion.1,
          htr.sanhedrinTransferAndPilateCoercion.2.1⟩,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (by intro h; exact h), (by intro h; exact h),
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         htr.universalSinnersAndBelieverResponsibility.2.2.1,
         htr.universalSinnersAndBelieverResponsibility.2.2.2.1,
         htr.universalSinnersAndBelieverResponsibility.2.2.2.2.1,
         htr.universalSinnersAndBelieverResponsibility.2.2.2.2.2,
         hdeo.2.2.2.2.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.1,
         ⟨htr.personalJudgmentAndNoCollectiveGuilt.2.1,
          htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.1⟩,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.1,
         htr.personalJudgmentAndNoCollectiveGuilt.2.2.2.2.1,
         htr.universalSinnersAndBelieverResponsibility.1,
         htr.universalSinnersAndBelieverResponsibility.2.1⟩
      salvificPlanAndUniversalRedemption :=
        ⟨hsp.foreknownPlanWithoutFatalism.2.2.1,
         hExtra.1,
         hsp.eternalImmediacyAndPermissionOfBlindness.2.2.1,
         hsp.foreknownPlanWithoutFatalism.2.2.2.1,
         hExtra.2.1,
         hsp.foreknownPlanWithoutFatalism.2.2.2.2,
         hsp.eternalImmediacyAndPermissionOfBlindness.2.2.2.1,
         hsp.eternalImmediacyAndPermissionOfBlindness.2.2.2.2.1,
         hsp.eternalImmediacyAndPermissionOfBlindness.2.2.2.2.2,
         hExtra.2.2.1,
         hsp.unblemishedLambAndFallenLikeness.2.2.1,
         hsp.antecedentBenevolentInitiative.2.2.1,
         hsp.antecedentBenevolentInitiative.2.2.2,
         hsp.foreknownPlanWithoutFatalism.1,
         hsp.foreknownPlanWithoutFatalism.2.1,
         ⟨hsp.eternalImmediacyAndPermissionOfBlindness.1,
          hsp.eternalImmediacyAndPermissionOfBlindness.2.1⟩,
         hsp.scripturalServantRansomFulfillment.2.1,
         hsp.scripturalServantRansomFulfillment.2.2,
         hsp.unblemishedLambAndFallenLikeness.1,
         hsp.solidarySinBearingWithoutReprobation.1,
         hsp.solidarySinBearingWithoutReprobation.2,
         hsp.antecedentBenevolentInitiative.1,
         hsp.antecedentBenevolentInitiative.2.1,
         hsp.universalRedemptionWithoutException.1,
         hsp.universalRedemptionWithoutException.2,
         fun _ => hsp.universalRedemptionWithoutException.1⟩
      oblationAndDyotheliteObedience :=
        ⟨hob.incarnationFilialWillCommunion.2.2,
         hsp.unblemishedLambAndFallenLikeness.2.2.2,
         hdyo.1.symm,
         hob.gethsemaniDyotheliteConsent.2.2.2.1,
         hob.gethsemaniDyotheliteConsent.2.2.2.2,
         hob.divinePersonHeadEnablesUniversalSatisfaction.2.2.1,
         S.hypostatic.divineNatureOwnedBySon,
         S.hypostatic.humanNatureAssumedBySon,
         hTrinOp.1, hTrinOp.2.1, hTrinOp.2.2,
         S.hypostatic.trinity.threeDistinctHypostases.1,
         S.hypostatic.trinity.threeDistinctHypostases.2.1,
         hob.freeInstrumentOfDivineLove.2.2.1,
         hob.freeInstrumentOfDivineLove.2.2.2.1,
         hob.freeInstrumentOfDivineLove.2.2.2.2,
         hob.trentMeritedJustificationAndCrossHope.2.2.1,
         hob.trentMeritedJustificationAndCrossHope.2.2.2,
         hob.incarnationFilialWillCommunion.1,
         hob.incarnationFilialWillCommunion.2.1,
         hob.passionPurposeOfIncarnation,
         hob.sufferingServantAndPaschalLamb.1,
         hob.freeInstrumentOfDivineLove.1,
         hob.freeInstrumentOfDivineLove.2.1,
         hob.gethsemaniDyotheliteConsent.2.2.1,
         hob.gethsemaniDyotheliteConsent.2.1,
         hob.paschalAndNewCovenantSacrifice.1,
         hob.uniqueTrinitarianGiftAndReparation.2.1,
         hob.obedientSubstitutionAndSatisfaction.1,
         hob.obedientSubstitutionAndSatisfaction.2.1,
         hob.divinePersonHeadEnablesUniversalSatisfaction.1,
         fun f => by
           cases f
           · exact hob.sufferingServantAndPaschalLamb.2
           · exact hob.obedientSubstitutionAndSatisfaction.2.2
           · exact hob.paschalAndNewCovenantSacrifice.2
           · exact hob.uniqueTrinitarianGiftAndReparation.2.2.1,
         hob.trentMeritedJustificationAndCrossHope.1,
         hob.trentMeritedJustificationAndCrossHope.2.1,
         ⟨hpa.crossPartnershipAndMarianAssociation.1,
          hpa.crossPartnershipAndMarianAssociation.2.1⟩,
         hpa.crossPartnershipAndMarianAssociation.2.2⟩
      sacramentalEconomy :=
        ⟨hob.lastSupperSacramentalMemorial.2.2.1,
         hob.lastSupperSacramentalMemorial.2.2.2.1,
         hob.lastSupperSacramentalMemorial.2.2.2.2.1,
         hob.lastSupperSacramentalMemorial.2.2.2.2.2,
         hExtra.2.2.2.1,
         hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.1,
         hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.2.1,
         hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.2.2.1,
         hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.2.2.2.1,
         hob.eucharistAndApostolicPriesthoodInstitution.2.2.2.2.2.2.2,
         hordChar.1, hordChar.2,
         hbu.baptismalBurialIntoNewLife.2.2.1,
         hbu.baptismalBurialIntoNewLife.2.2.2.1,
         hbu.baptismalBurialIntoNewLife.2.2.2.2.1,
         hbu.baptismalBurialIntoNewLife.2.2.2.2.2.1,
         hbu.baptismalBurialIntoNewLife.2.2.2.2.2.2.1,
         hbapChar.2.1, hbapChar.2.2,
         hbu.baptismalBurialIntoNewLife.2.2.2.2.2.2.2.1,
         hbu.baptismalBurialIntoNewLife.2.2.2.2.2.2.2.2,
         fun m => by
           cases m
           · exact hob.lastSupperSacramentalMemorial.2.1
           · exact hob.eucharistAndApostolicPriesthoodInstitution.2.2.1
           · exact hbu.baptismalBurialIntoNewLife.2.1,
         hob.lastSupperSacramentalMemorial.1,
         ⟨hob.eucharistAndApostolicPriesthoodInstitution.1,
          hob.eucharistAndApostolicPriesthoodInstitution.2.1⟩,
         hbu.baptismalBurialIntoNewLife.1⟩
      burialAndIncorruption :=
        ⟨hCompCan, hCompParts.1, hCompParts.2.1, hCompParts.2.2.1, hCompParts.2.2.2,
         hExtra.2.2.2.2.1, hExtra.2.2.2.2.2,
         hbu.tastedDeathAndHolySaturdayRest.2.1,
         hbu.tastedDeathAndHolySaturdayRest.1,
         hbu.tastedDeathAndHolySaturdayRest.2.2.1,
         hbu.tombMeetingPointOfDeathAndLife.1,
         hbu.tombMeetingPointOfDeathAndLife.2.1,
         hbu.tombMeetingPointOfDeathAndLife.2.2,
         hbu.hypostaticContinuityAcrossSeparatedParts.1,
         hbu.hypostaticContinuityAcrossSeparatedParts.2.1,
         hbu.realDeathWithoutCorpseDecay.1,
         hbu.realDeathWithoutCorpseDecay.2⟩ }

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all seven *In Brief* propositions (`B18: 619..623`,
`B19: 629..630`) between `CanonicalCrucifixionAndBurialModel` and Blind Track A under
`toBlindADoctrine`, parameterized by Track B's stricter non-smoothing boundaries
`IP-1402` (`622`), `IP-1404` (`629`), and `IP-1405` (`630`).
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1402 : IP1402_RedemptionRansomLoveIdentityBridge
      M.christology
      M.preciousLambRansomInFallenFleshLikeness
      M.manyContrastsUniqueRedeemerWithAllHumanity
      M.loveToEndAndHeadshipOfDivinePersonAvailForAll
      M.redemptionConsistsInLoveToEndRansom)
    (hip1404 : IP1404_IncarnateSonDeathBurialIdentityBridge
      M.christology
      M.tastedDeathByGraceForEveryone
      M.tombLinksPassibleAndRisenStatesInOnePerson
      M.trulyIncarnateSonDiedAndWasBuried)
    (hip1405 : IP1405_TombHypostaticIncorruptionActs13Bridge
      M.christology
      M.onePersonRemainsUnitedToBothSeparatedSoulAndBody
      M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
      M.personAssumedSeparatedPartsSoBodySawNoDecay) :
    let A := toBlindADoctrine M hBody
    (InBrief619 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief619 A) ∧
    (InBrief620 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief620 A) ∧
    (InBrief621 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief621 A) ∧
    (InBrief622 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief622 A) ∧
    (InBrief623 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief623 A) ∧
    (InBrief629 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief629 A) ∧
    (InBrief630 M ↔ FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief630 A) := by
  intro A
  have hd19 := body_directly_entails_inBrief619 M hBody
  have hc20 := body_directly_entails_inBrief620_core M hBody
  have hc21 := body_directly_entails_inBrief621_core M hBody
  have hc23 := body_directly_entails_inBrief623_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro _; exact FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief619 A
    · intro _; exact hd19
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, h.2.2.2⟩⟩
    · intro h; exact ⟨hc20.1, hc20.2.1, hc20.2.2,
        h.salvationFromPriorLoveExpiationAndReconciliation.2.2⟩
  · constructor
    · intro h; exact ⟨⟨hc21.1, hc21.2.2.1, hc21.2.2.2.1, h.2.2.2.2.2⟩⟩
    · intro h; exact ⟨hc21.1, hc21.2.1, hc21.2.2.1, hc21.2.2.2.1, hc21.2.2.2.2,
        h.freeSelfOfferingSymbolizedAndReallyPresentAtSupper.2.2.2⟩
  · constructor
    · intro _; exact FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief622 A
    · intro _; exact body_entails_inBrief622 M hBody hip1402
  · constructor
    · intro h; exact ⟨⟨hc23.1, rfl, rfl, h.2.2.2.2.2⟩⟩
    · intro h; exact ⟨hc23.1, hc23.2.1, hc23.2.2.1, hc23.2.2.2.1, hc23.2.2.2.2,
        h.obedienceUntoCrossFulfillsAtoningServant.2.2.2⟩
  · constructor
    · intro _; exact FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief629 A
    · intro _; exact body_entails_inBrief629 M hBody hip1404
  · constructor
    · intro _; exact FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.body_directly_entails_inBrief630 A
    · intro _; exact body_entails_inBrief630 M hBody hip1405

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all seven *In Brief* propositions (`B18: 619..623`,
`B19: 629..630`) between `CanonicalCrucifixionAndBurialModel` and Blind Track B under
`toBlindBSystem`, parameterized by Track A's stricter non-smoothing boundary `IP-1403` (`623`).
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1403 : IP1403_Phil2CrossObedienceServantBridge
      M.christology
      (M.servantSubstitutionAndAdamObedienceReversal ∧ M.vicariousServantSatisfactionToFather)
      M.trentUniqueSalvationSourceMeritedJustification
      M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis) :
    let S := toBlindBSystem M hBody
    (InBrief619 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief619 S) ∧
    (InBrief620 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief620 S) ∧
    (InBrief621 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief621 S) ∧
    (InBrief622 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief622 S) ∧
    (InBrief623 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief623 S) ∧
    (InBrief629 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief629 S) ∧
    (InBrief630 M ↔ FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief630 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hd19 := body_directly_entails_inBrief619 M hBody
  have hc20 := body_directly_entails_inBrief620_core M hBody
  have hc21 := body_directly_entails_inBrief621_core M hBody
  have hc22 := body_directly_entails_inBrief622_core M hBody
  have hc29 := body_directly_entails_inBrief629_core M hBody
  have hc30 := body_directly_entails_inBrief630_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro _; exact FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.body_entails_inBrief_619 S hBB
    · intro _; exact hd19
  · constructor
    · intro h; exact ⟨hc20.1, hc20.2.1, h.2.2.2⟩
    · intro h; exact ⟨hc20.1, hc20.2.1, hc20.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨hc21.2.1, hc21.2.2.2.2, h.2.2.2.2.2⟩
    · intro h; exact ⟨hc21.1, hc21.2.1, hc21.2.2.1, hc21.2.2.2.1, hc21.2.2.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨hc22.2.2.2.2.1, hc22.2.2.2.2.2, hc22.1, h.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc22.1, hc22.2.1, hc22.2.2.1, hc22.2.2.2.1, hc22.2.2.2.2.1,
        hc22.2.2.2.2.2, h.2.2.2⟩
  · constructor
    · intro _; exact FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.body_entails_inBrief_623 S hBB
    · intro _; exact body_entails_inBrief623 M hBody hip1403
  · constructor
    · intro h; exact ⟨hc29.2.2.2.2.2.1, hc29.2.2.2.2.2.2, h.2.2.2.2.2.2.2⟩
    · intro h; exact ⟨hc29.1, hc29.2.1, hc29.2.2.1, hc29.2.2.2.1, hc29.2.2.2.2.1,
        hc29.2.2.2.2.2.1, hc29.2.2.2.2.2.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨hc30.2.2.2.1, hc30.2.2.2.2, h.2.2.2.2.2⟩
    · intro h; exact ⟨hc30.1, hc30.2.1, hc30.2.2.1, hc30.2.2.2.1, hc30.2.2.2.2, h.2.2⟩

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Direct transitive `BlindA ↔ BlindB` equivalence across all seven *In Brief* propositions
(`619..623, 629..630`) mediated by `CanonicalCrucifixionAndBurialModel` and explicitly
parameterized by the four boundary implicit premises `IP-1402 .. IP-1405`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalCrucifixionAndBurialModel) (hBody : CanonicalCrucifixionAndBurialBody M)
    (hip1402 : IP1402_RedemptionRansomLoveIdentityBridge
      M.christology
      M.preciousLambRansomInFallenFleshLikeness
      M.manyContrastsUniqueRedeemerWithAllHumanity
      M.loveToEndAndHeadshipOfDivinePersonAvailForAll
      M.redemptionConsistsInLoveToEndRansom)
    (hip1403 : IP1403_Phil2CrossObedienceServantBridge
      M.christology
      (M.servantSubstitutionAndAdamObedienceReversal ∧ M.vicariousServantSatisfactionToFather)
      M.trentUniqueSalvationSourceMeritedJustification
      M.phil2CrossObedienceFulfillsIs53AndRom5Synthesis)
    (hip1404 : IP1404_IncarnateSonDeathBurialIdentityBridge
      M.christology
      M.tastedDeathByGraceForEveryone
      M.tombLinksPassibleAndRisenStatesInOnePerson
      M.trulyIncarnateSonDiedAndWasBuried)
    (hip1405 : IP1405_TombHypostaticIncorruptionActs13Bridge
      M.christology
      M.onePersonRemainsUnitedToBothSeparatedSoulAndBody
      M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay
      M.personAssumedSeparatedPartsSoBodySawNoDecay) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief619 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief619 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief620 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief620 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief621 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief621 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief622 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief622 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief623 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief623 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief629 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief629 S) ∧
    (FormalCCC.BlindA.Pillar1.CrucifixionAndBurial.InBrief630 A ↔
      FormalCCC.BlindB.Pillar1.CrucifixionAndBurial.InBrief630 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody hip1402 hip1404 hip1405
  have hB := canonical_inBrief_iff_blindB M hBody hip1403
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.1.symm.trans hB.2.2.2.2.1,
     hA.2.2.2.2.2.1.symm.trans hB.2.2.2.2.2.1,
     hA.2.2.2.2.2.2.symm.trans hB.2.2.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial


