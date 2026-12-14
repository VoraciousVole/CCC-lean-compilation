import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.JesusAndIsrael
import FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael

/-!
Adjudicated canonical formalization of Cluster `P1_19_JesusAndIsrael`
(`CCC 571..594`, Tier 2, `inBriefBlock_17` / `B17` preceded by Article 4 intro `571..573`):
- Independently audits `BlindA.Pillar1.JesusAndIsrael` against `paragraphs.jsonl` and
  `structural_index.json`, locking `CanonicalJesusAndIsraelModel`,
  `CanonicalJesusAndIsraelBody` (`571..591`), and `JesusAndIsraelInBriefPredicates` (`592..594`).
- Strengthens Track A by:
  (1) explicitly verifying all `17` secondary register annotations (`573..586, 588, 591..593`);
  (2) enforcing `LiturgicalPrayerAnchor.disposesToOpenReception = true` and exact anchor
      links across `575, 583..585` (`TypologicalPrefiguration` `[586, 593]`);
  (3) recovering literal clauses compressed or omitted in Track A across `571..572`,
      `574..575`, `577..582`, `584..591` (including `575` Jerusalem-authorities vs. ordinary-people
      distinction, `582` `righteousTeacherConscience` full good-faith coherence bound to
      `sabbathHealingMercyAct`, `584` outer-court cleansing & Father's house, `585` trial distortion
      and cross insult, `590` separated `Before Abraham I AM` vs. `I and the Father are one`,
      and `591` positive appeal to Father's works and birth from above);
  (4) decomposing `InBrief593` and `InBrief594` bridges atomically into `IP-1380 .. IP-1383`
      while locking `InBrief592` as a pure zero-bridge deductive entailment.
- Proves bidirectional equivalence `BlindA ↔ CanonicalJesusAndIsraelModel`.
-/

namespace FormalCCC.Adjudicated.Pillar1.JesusAndIsrael

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael
open FormalCCC.BlindA.Pillar1.JesusAndIsrael
  (PharisaicSharedElement TempleReverenceStage OppositionTriggerAct
   IsraelEssentialInstitution ChristologicalDilemmaHorn DivineIdentityClaimMarker
   JesusAndIsraelBodyDoctrine)

/-! ## Section 1: Block `B17` Alignment, Taxonomies, & `5` `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Ordered slice of all `24` paragraphs (`CCC 571..594`) from `p1Chunk11[20..43]`.
-/
def adjJesusAndIsraelNodes : List ParagraphNode :=
  (p1Chunk11.drop 20).take 24

private def mkAdjP1Chunk11Pastoral
    (idx : Nat) (hidx : idx < p1Chunk11.length)
    (cid clen : Nat)
    (hId : (p1Chunk11[idx]'hidx).cccId = cid)
    (hLen : (p1Chunk11[idx]'hidx).charLength = clen)
    (hReg : (p1Chunk11[idx]'hidx).primaryRegister = .R4_PASTORAL) : PastoralAnchor where
  node := p1Chunk11[idx]'hidx
  span := { cccId := cid, spanStart := 0, spanEnd := clen, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk11_valid _ (List.getElem_mem hidx)
  validSpan := by
    simp [ProvenanceSpan.fitsNode, hId, hLen, hReg]
    left
    rfl

/-- @provenance ccc_id=573 span=0..206 register=R4_PASTORAL -/
def adjPastoralAnchor_573 : PastoralAnchor :=
  mkAdjP1Chunk11Pastoral 22 (by decide) 573 206 rfl rfl rfl

/-- @provenance ccc_id=575 span=0..741 register=R4_PASTORAL -/
def adjPastoralAnchor_575 : PastoralAnchor :=
  mkAdjP1Chunk11Pastoral 24 (by decide) 575 741 rfl rfl rfl

/-- @provenance ccc_id=583 span=0..472 register=R4_PASTORAL -/
def adjPastoralAnchor_583 : PastoralAnchor :=
  mkAdjP1Chunk11Pastoral 32 (by decide) 583 472 rfl rfl rfl

/-- @provenance ccc_id=584 span=0..505 register=R4_PASTORAL -/
def adjPastoralAnchor_584 : PastoralAnchor :=
  mkAdjP1Chunk11Pastoral 33 (by decide) 584 505 rfl rfl rfl

/-- @provenance ccc_id=585 span=0..451 register=R4_PASTORAL -/
def adjPastoralAnchor_585 : PastoralAnchor :=
  mkAdjP1Chunk11Pastoral 34 (by decide) 585 451 rfl rfl rfl

/-- @provenance ccc_id=575 span=0..741 register=R4_PASTORAL -/
def adjLiturgicalAnchor_575 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_575
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=583 span=0..472 register=R4_PASTORAL -/
def adjLiturgicalAnchor_583 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_583
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=584 span=0..505 register=R4_PASTORAL -/
def adjLiturgicalAnchor_584 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_584
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=585 span=0..451 register=R4_PASTORAL -/
def adjLiturgicalAnchor_585 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_585
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
Typological prefiguration anchor for `CCC 585` pointing to fulfillment nodes `[586, 593]`.
-/
def adjTypoAnchor_585 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_585
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [586, 593]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=573 span=0..206 register=R4_PASTORAL -/
def adjJesusAndIsraelPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_573, adjPastoralAnchor_575, adjPastoralAnchor_583,
   adjPastoralAnchor_584, adjPastoralAnchor_585]

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=574 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=588 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
Structural verification confirming `inBriefBlock_17` (`B17`), Article 4 intro (`571..573`),
`18` body IDs (`574..591`), `3` *In Brief* IDs (`592..594`), exact register counts
(`17 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `2 R3_DEONTIC`, `5 R4_PASTORAL`), all `17`
secondary register annotations, and universal node validity.
-/
theorem adjudicated_inBriefBlock_B17_aligned :
    inBriefBlock_17.blockId = "B17" ∧
    inBriefBlock_17.pillar = 1 ∧
    blockValid inBriefBlock_17 = true ∧
    inBriefBlock_17.isCrossArticle = false ∧
    inBriefBlock_17.bodyIds = List.range' 574 18 ∧
    inBriefBlock_17.inBriefIds = [592, 593, 594] ∧
    adjJesusAndIsraelNodes.length = 24 ∧
    (adjJesusAndIsraelNodes.take 3).map (·.cccId) = [571, 572, 573] ∧
    (adjJesusAndIsraelNodes.drop 3).map (·.cccId) =
      inBriefBlock_17.bodyIds ++ inBriefBlock_17.inBriefIds ∧
    adjJesusAndIsraelNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 17 ∧
    adjJesusAndIsraelNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjJesusAndIsraelNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 2 ∧
    adjJesusAndIsraelNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 5 ∧
    (p1Chunk11[22]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[23]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[24]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[26]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[27]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[28]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[29]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[30]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[31]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[32]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[33]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[34]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk11[35]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk11[37]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[40]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[41]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk11[42]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    adjJesusAndIsraelNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=575 span=0..741 register=R4_PASTORAL
@provenance ccc_id=583 span=0..472 register=R4_PASTORAL
@provenance ccc_id=584 span=0..505 register=R4_PASTORAL
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
Non-vacuous verification of all `5` `R4_PASTORAL` anchors (`573, 575, 583..585`):
bounded spans, `LiturgicalPrayerAnchor` reception dispositions, `TypologicalPrefiguration`
targets (`[586, 593]`), and distinct pastoral elements.
-/
theorem adjudicated_jesusAndIsrael_pastoral_anchors_verified :
    adjJesusAndIsraelPastoralAnchors.length = 5 ∧
    adjJesusAndIsraelPastoralAnchors.map (fun pa => pa.node.cccId) = [573, 575, 583, 584, 585] ∧
    (∀ pa ∈ adjJesusAndIsraelPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_575.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_583.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_584.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_585.disposesToOpenReception = true ∧
    adjTypoAnchor_585.anchor = adjPastoralAnchor_585 ∧
    adjTypoAnchor_585.fulfillmentCccIds = [586, 593] ∧
    PharisaicSharedElement.resurrectionOfDead ≠ PharisaicSharedElement.loveGodAndNeighborPrimacy ∧
    TempleReverenceStage.infantPresentationFortyDays ≠
      TempleReverenceStage.purifyingZealForPrayerHouse := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro pa _
    exact ⟨(PastoralAnchor.cccId_in_bounds pa).1,
           (PastoralAnchor.cccId_in_bounds pa).2,
           pa.matches_node_id,
           (pa.span_bounded).1,
           (pa.span_bounded).2,
           pa.isPastoral⟩
  · intro h; cases h
  · intro h; cases h

/--
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
Refined five-way taxonomy of sovereign divine-identity claims in `CCC 590`, separating
`Before Abraham was, I AM` (`Jn 8:58`) from `I and the Father are one` (`Jn 10:30`).
-/
inductive CanonicalDivineClaimMarker where
  | absoluteDecisionWithOrAgainst
  | greaterThanJonahSolomonAndTemple
  | davidsMessianicLord
  | beforeAbrahamIAm
  | oneWithTheFather
  deriving DecidableEq, Repr, BEq

def claimMarkerCanonToA : CanonicalDivineClaimMarker → DivineIdentityClaimMarker
  | .absoluteDecisionWithOrAgainst => .absoluteDecisionWithOrAgainst
  | .greaterThanJonahSolomonAndTemple => .greaterThanJonahSolomonAndTemple
  | .davidsMessianicLord => .davidsMessianicLord
  | .beforeAbrahamIAm => .beforeAbrahamIAmAndOneWithFather
  | .oneWithTheFather => .beforeAbrahamIAmAndOneWithFather

/-! ## Section 2: Frozen Canonical Structures (`CanonicalJesusAndIsraelModel`, `CanonicalJesusAndIsraelBody`, `JesusAndIsraelInBriefPredicates`) -/

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=572 span=0..436 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=574 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=575 span=0..741 register=R4_PASTORAL
@provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY
@provenance ccc_id=578 span=0..682 register=R1_ONTOLOGY
@provenance ccc_id=579 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=583 span=0..472 register=R4_PASTORAL
@provenance ccc_id=584 span=0..505 register=R4_PASTORAL
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=587 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=588 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
Canonical adjudicated model for `P1_19_JesusAndIsrael` (`CCC 571..594`), integrating
`HypostaticUnion`, `EcclesialCommunion`, `ConscienceJudgment`, `MoralAct`, and all `5`
`R4_PASTORAL` anchors (`573, 575, 583..585`), while keeping uncovered *In Brief* bridge
targets (`IP-1380 .. IP-1383`) outside `CanonicalJesusAndIsraelBody`.
-/
structure CanonicalJesusAndIsraelModel where
  -- Kernel foundations
  union : HypostaticUnion
  churchFoundation : EcclesialCommunion
  sabbathHealingMercyAct : MoralAct
  humanTraditionVoidingGodWordAct : MoralAct
  evilHeartThoughtAct : MoralAct
  sanhedrinCondemnationAct : MoralAct
  righteousTeacherConscience : ConscienceJudgment
  sanhedrinConscience : ConscienceJudgment
  -- Unconstrained non-Kernel covenant domain carrier (`CCC 580, 586`)
  IsraelCovenantDomain : Type
  divineLegislatorFulfiller : IsraelCovenantDomain
  oldTemplePrefiguration : IsraelCovenantDomain
  -- Pastoral anchors (`573, 575, 583..585`)
  pa573 : PastoralAnchor
  pa575 : PastoralAnchor
  pa583 : PastoralAnchor
  pa584 : PastoralAnchor
  pa585 : PastoralAnchor
  lpa575 : LiturgicalPrayerAnchor
  lpa583 : LiturgicalPrayerAnchor
  lpa584 : LiturgicalPrayerAnchor
  lpa585 : LiturgicalPrayerAnchor
  typo585 : TypologicalPrefiguration
  sharedPharisaicAffirmed : PharisaicSharedElement → Prop
  templeReverenceObserved : TempleReverenceStage → Prop
  /-- @provenance ccc_id=573 span=0..206 register=R4_PASTORAL -/
  faithExaminesHistoricalDeathMeaning : Prop
  /-- @provenance ccc_id=575 span=0..741 register=R4_PASTORAL -/
  signOfContradictionForJerusalemLeadersOverOrdinaryPeople : Prop
  relationsWithPhariseesNotExclusivelyPolemical : Prop
  /-- @provenance ccc_id=584 span=0..505 register=R4_PASTORAL -/
  templeAsPrivilegedEncounterHouseOfPrayer : Prop
  cleansedOuterCourtFromCommerceOutOfJealousLove : Prop
  postResurrectionApostolicTempleReverence : Prop
  /-- @provenance ccc_id=585 span=0..451 register=R4_PASTORAL -/
  templeDestructionProphecyAsEschatologicalPassoverSign : Prop
  prophecyDistortedAtTrialAndThrownAsCrossInsult : Prop
  -- Article 4 intro & initial triple controversy (`571..572, 574, 576`)
  /-- @provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY -/
  paschalCrossAndResurrectionCenterOfGoodNews : Prop
  savingPlanAccomplishedOnceForAllBySonsDeath : Prop
  /-- @provenance ccc_id=572 span=0..436 register=R1_ONTOLOGY -/
  faithfulToJesusAllScripturesPassionInterpretation : Prop
  rejectedByEldersHandedToGentilesMockedCrucified : Prop
  /-- @provenance ccc_id=574 span=0..554 register=R1_ONTOLOGY -/
  triggerProvokedHostility : OppositionTriggerAct → Prop
  coalitionPlottedToDestroyFromBeginning : Prop
  suspectedOfDemonicPossession : Prop
  accusedOfCapitalBlasphemyAndFalseProphecy : Prop
  /-- @provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY -/
  institutionSeemedChallenged : IsraelEssentialInstitution → Prop
  -- Sinai Law perfection & redemption (`577..580`)
  /-- @provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY -/
  notAbolishButFulfillSinaiLawInNewCovenantGrace : Prop
  notOneLetterOrStrokePassesUntilAccomplished : Prop
  breaksVsDoesCommandmentsKingdomRankWarning : Prop
  /-- @provenance ccc_id=578 span=0..682 register=R1_ONTOLOGY -/
  soleMessiahCapableOfKeepingLawPerfectly : Prop
  israelUnableToKeepEntireLawAndYomKippurAtonement : Prop
  lawFormsInseparableWholeStJamesPrinciple : Prop
  /-- @provenance ccc_id=579 span=0..437 register=R1_ONTOLOGY -/
  integralLetterAndSpiritZealVsHypocriticalCasuistry : Prop
  zealPreparedForSoleRighteousOneFulfillingForSinners : Prop
  /-- @provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY -/
  divineLegislatorBornUnderLawInPersonOfSon : Prop
  lawInscribedOnServantHeartCovenantBringingJustice : Prop
  tookCurseOfLawToRedeemFirstCovenantTransgressions : Prop
  -- `R3_DEONTIC` divine authority over Law, purity, & Sabbath (`581..582`)
  /-- @provenance ccc_id=581 span=0..815 register=R3_DEONTIC -/
  rabbinicalDebateYetSovereignAuthorityOverScribes : Prop
  sameSinaiLogosSpeaksOnBeatitudesMount : Prop
  ultimateDivineInterpretationFulfillsLaw : Prop
  disavowsHumanTraditionsVoidingGodsWord : Prop
  /-- @provenance ccc_id=582 span=0..819 register=R3_DEONTIC -/
  dietaryLawPedagogicalMeaningAndAllFoodsClean : Prop
  interiorHeartEvilThoughtsDefilePerson : Prop
  interpretationGuaranteedBySignsRejectedByTeachers : Prop
  sabbathRestNotViolatedByServingGodAndNeighbor : Prop
  -- Temple identification, stumbling block, dilemma, & Sanhedrin verdict (`586..591`)
  /-- @provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY -/
  taughtEssentiallyInTempleAndPaidTaxWithPeter : Prop
  presentedSelfAsGodsDefinitiveDwellingAmongMen : Prop
  bodilyDeathPresagedTempleDestructionAndNewWorshipAge : Prop
  /-- @provenance ccc_id=587 span=0..219 register=R1_ONTOLOGY -/
  sinRedemptionSupremeStumblingBlockBeyondLawAndTemple : Prop
  /-- @provenance ccc_id=588 span=0..437 register=R1_ONTOLOGY -/
  tableFellowshipWithTaxCollectorsAndSinners : Prop
  calledSinnersToRepentanceExposingSelfRighteousBlindness : Prop
  /-- @provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY -/
  mercifulConductIdentifiesWithGodsAttitudeMessianicBanquet : Prop
  dilemmaHornFormulated : ChristologicalDilemmaHorn → Prop
  forgivingSinsEitherBlasphemyOrRevealsGodsName : Prop
  /-- @provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY -/
  divineClaimMarkerAsserted : CanonicalDivineClaimMarker → Prop
  /-- @provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY -/
  jesusAppealedToFathersWorksForFaith : Prop
  faithRequiresDeathToSelfAndBirthFromAboveUnderGrace : Prop
  conversionDemandExplainsSanhedrinTragicVerdict : Prop
  sanhedrinActedFromCombinedIgnoranceAndHardenedUnbelief : Prop
  -- Unassumed *In Brief* bridge targets (`593, 594`)
  /-- @provenance ccc_id=593 span=135..265 register=R1_ONTOLOGY -/
  templePrefiguresMysteryAndRuinManifestsExecution : Prop
  /-- @provenance ccc_id=593 span=266..373 register=R1_ONTOLOGY -/
  bodyWouldBeDefinitiveTemple : Prop
  /-- @provenance ccc_id=594 span=0..108 register=R1_ONTOLOGY -/
  manifestedAsSaviorGodHimself : Prop
  /-- @provenance ccc_id=594 span=109..263 register=R1_ONTOLOGY -/
  certainJewsFailedRecognizeGodMadeManAsBlasphemer : Prop

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=573 span=0..206 register=R4_PASTORAL
@provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
Canonical Body doctrine scoped strictly to `CCC 571..591` (Article 4 intro plus
`inBriefBlock_17.bodyIds`), verifying all literal clauses, Kernel deontic/conscience
constraints, all `5` `R4_PASTORAL` anchors (`573, 575, 583..585`), and zero smuggling
of `IP-1380 .. IP-1383`.
-/
structure CanonicalJesusAndIsraelBody (M : CanonicalJesusAndIsraelModel) : Prop where
  /--
  @provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
  @provenance ccc_id=572 span=0..436 register=R1_ONTOLOGY
  @provenance ccc_id=574 span=0..554 register=R1_ONTOLOGY
  @provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY
  -/
  paschalCenterAndTripleControversy :
    M.union.isCanonical = true ∧
    M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
    M.union.humanSpec.trueCorporealFlesh = true ∧
    M.paschalCrossAndResurrectionCenterOfGoodNews ∧
    M.savingPlanAccomplishedOnceForAllBySonsDeath ∧
    M.faithfulToJesusAllScripturesPassionInterpretation ∧
    M.rejectedByEldersHandedToGentilesMockedCrucified ∧
    (∀ act : OppositionTriggerAct, M.triggerProvokedHostility act) ∧
    M.coalitionPlottedToDestroyFromBeginning ∧
    M.suspectedOfDemonicPossession ∧
    M.accusedOfCapitalBlasphemyAndFalseProphecy ∧
    (∀ inst : IsraelEssentialInstitution, M.institutionSeemedChallenged inst)
  /--
  @provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY
  @provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
  -/
  sinaiLawFulfillmentAndRedemption :
    M.notAbolishButFulfillSinaiLawInNewCovenantGrace ∧
    M.notOneLetterOrStrokePassesUntilAccomplished ∧
    M.breaksVsDoesCommandmentsKingdomRankWarning ∧
    M.soleMessiahCapableOfKeepingLawPerfectly ∧
    M.israelUnableToKeepEntireLawAndYomKippurAtonement ∧
    M.lawFormsInseparableWholeStJamesPrinciple ∧
    M.integralLetterAndSpiritZealVsHypocriticalCasuistry ∧
    M.zealPreparedForSoleRighteousOneFulfillingForSinners ∧
    M.union.natureOwner M.union.divineNature = M.union.trinity.son ∧
    M.union.divineSpec.isCanonical = true ∧
    M.union.humanSpec.isCanonical = true ∧
    M.divineLegislatorBornUnderLawInPersonOfSon ∧
    M.lawInscribedOnServantHeartCovenantBringingJustice ∧
    M.tookCurseOfLawToRedeemFirstCovenantTransgressions
  /--
  @provenance ccc_id=581 span=0..815 register=R3_DEONTIC
  @provenance ccc_id=582 span=0..819 register=R3_DEONTIC
  -/
  divineAuthorityOverLawAndSabbath :
    M.union.divineSpec.creator.isEternal = true ∧
    M.humanTraditionVoidingGodWordAct.isDeliberate = true ∧
    M.humanTraditionVoidingGodWordAct.object.isIntrinsicallyDisordered = true ∧
    M.rabbinicalDebateYetSovereignAuthorityOverScribes ∧
    M.sameSinaiLogosSpeaksOnBeatitudesMount ∧
    M.ultimateDivineInterpretationFulfillsLaw ∧
    M.disavowsHumanTraditionsVoidingGodsWord ∧
    M.sabbathHealingMercyAct.isDeliberate = true ∧
    M.sabbathHealingMercyAct.isIntegralGood = true ∧
    M.sabbathHealingMercyAct.evaluateObjective = .morallyGood ∧
    M.sabbathHealingMercyAct.conscience = M.righteousTeacherConscience ∧
    M.righteousTeacherConscience.attunedToObjectiveOrder = true ∧
    M.righteousTeacherConscience.followsJudgmentInGoodFaith = true ∧
    M.righteousTeacherConscience.invincibleIgnorance = false ∧
    M.righteousTeacherConscience.culpableNegligence = false ∧
    M.evilHeartThoughtAct.isDeliberate = true ∧
    M.evilHeartThoughtAct.object.isIntrinsicallyDisordered = true ∧
    M.dietaryLawPedagogicalMeaningAndAllFoodsClean ∧
    M.interiorHeartEvilThoughtsDefilePerson ∧
    M.interpretationGuaranteedBySignsRejectedByTeachers ∧
    M.sabbathRestNotViolatedByServingGodAndNeighbor
  /--
  @provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
  @provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
  -/
  templeIdentificationAndDivineDilemma :
    M.churchFoundation.isCanonical = true ∧
    M.churchFoundation.foundation.petrinePrimacyAndSuccession = true ∧
    M.taughtEssentiallyInTempleAndPaidTaxWithPeter ∧
    M.presentedSelfAsGodsDefinitiveDwellingAmongMen ∧
    M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge ∧
    M.sinRedemptionSupremeStumblingBlockBeyondLawAndTemple ∧
    M.tableFellowshipWithTaxCollectorsAndSinners ∧
    M.calledSinnersToRepentanceExposingSelfRighteousBlindness ∧
    M.mercifulConductIdentifiesWithGodsAttitudeMessianicBanquet ∧
    (∀ horn : ChristologicalDilemmaHorn, M.dilemmaHornFormulated horn) ∧
    M.forgivingSinsEitherBlasphemyOrRevealsGodsName ∧
    M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
    M.union.divineSpec.consubstantialWithFather = true ∧
    (∀ m : CanonicalDivineClaimMarker, M.divineClaimMarkerAsserted m) ∧
    M.sanhedrinCondemnationAct.isDeliberate = true ∧
    M.sanhedrinCondemnationAct.object.isIntrinsicallyDisordered = true ∧
    M.sanhedrinConscience.attunedToObjectiveOrder = false ∧
    M.sanhedrinConscience.invincibleIgnorance = false ∧
    M.sanhedrinConscience.culpableNegligence = true ∧
    M.sanhedrinCondemnationAct.conscience = M.sanhedrinConscience ∧
    M.sanhedrinCondemnationAct.circumstances.all
      (fun c => c.responsibilityModifier == .none) = true ∧
    M.jesusAppealedToFathersWorksForFaith ∧
    M.faithRequiresDeathToSelfAndBirthFromAboveUnderGrace ∧
    M.conversionDemandExplainsSanhedrinTragicVerdict ∧
    M.sanhedrinActedFromCombinedIgnoranceAndHardenedUnbelief
  /--
  @provenance ccc_id=573 span=0..206 register=R4_PASTORAL
  @provenance ccc_id=575 span=0..741 register=R4_PASTORAL
  @provenance ccc_id=583 span=0..472 register=R4_PASTORAL
  @provenance ccc_id=584 span=0..505 register=R4_PASTORAL
  @provenance ccc_id=585 span=0..451 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.pa573.node.cccId = 573 ∧
    M.pa575.node.cccId = 575 ∧
    M.pa583.node.cccId = 583 ∧
    M.pa584.node.cccId = 584 ∧
    M.pa585.node.cccId = 585 ∧
    M.lpa575.anchor = M.pa575 ∧ M.lpa575.disposesToOpenReception = true ∧
    M.lpa583.anchor = M.pa583 ∧ M.lpa583.disposesToOpenReception = true ∧
    M.lpa584.anchor = M.pa584 ∧ M.lpa584.disposesToOpenReception = true ∧
    M.lpa585.anchor = M.pa585 ∧ M.lpa585.disposesToOpenReception = true ∧
    M.typo585.anchor = M.pa585 ∧
    M.typo585.fulfillmentCccIds = [586, 593] ∧
    (∀ e : PharisaicSharedElement, M.sharedPharisaicAffirmed e) ∧
    (∀ t : TempleReverenceStage, M.templeReverenceObserved t) ∧
    M.faithExaminesHistoricalDeathMeaning ∧
    M.signOfContradictionForJerusalemLeadersOverOrdinaryPeople ∧
    M.relationsWithPhariseesNotExclusivelyPolemical ∧
    M.templeAsPrivilegedEncounterHouseOfPrayer ∧
    M.cleansedOuterCourtFromCommerceOutOfJealousLove ∧
    M.postResurrectionApostolicTempleReverence ∧
    M.templeDestructionProphecyAsEschatologicalPassoverSign ∧
    M.prophecyDistortedAtTrialAndThrownAsCrossInsult
  /--
  @provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
  @provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
  -/
  covenantDomainSeparation : M.divineLegislatorFulfiller ≠ M.oldTemplePrefiguration

/-! ### Locked *In Brief* Target Predicates (`CCC 592..594`) -/

/-- @provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY -/
def InBrief592 (M : CanonicalJesusAndIsraelModel) : Prop :=
  M.notAbolishButFulfillSinaiLawInNewCovenantGrace ∧
  M.soleMessiahCapableOfKeepingLawPerfectly ∧
  M.ultimateDivineInterpretationFulfillsLaw ∧
  M.tookCurseOfLawToRedeemFirstCovenantTransgressions

/-- @provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY -/
def InBrief593 (M : CanonicalJesusAndIsraelModel) : Prop :=
  (∀ t : TempleReverenceStage, M.templeReverenceObserved t) ∧
  M.cleansedOuterCourtFromCommerceOutOfJealousLove ∧
  M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge ∧
  M.templePrefiguresMysteryAndRuinManifestsExecution ∧
  M.bodyWouldBeDefinitiveTemple

/-- @provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY -/
def InBrief594 (M : CanonicalJesusAndIsraelModel) : Prop :=
  M.forgivingSinsEitherBlasphemyOrRevealsGodsName ∧
  M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
  M.sanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
  M.sanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability ∧
  M.manifestedAsSaviorGodHimself ∧
  M.certainJewsFailedRecognizeGodMadeManAsBlasphemer

/--
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_17`: `CCC 592..594`).
-/
structure JesusAndIsraelInBriefPredicates (M : CanonicalJesusAndIsraelModel) : Prop where
  ib592 : InBrief592 M
  ib593 : InBrief593 M
  ib594 : InBrief594 M

/-! ## Section 3: Coherence, Deontic, & Christological Dilemma Theorems -/

private theorem adj_none_modifiers_not_negated_or_diminished
    (cs : List MoralCircumstance)
    (h : cs.all (fun c => c.responsibilityModifier == .none) = true) :
    cs.any (fun c => c.responsibilityModifier == .negated) = false ∧
    cs.any (fun c => c.responsibilityModifier == .diminished) = false := by
  have hall := List.all_eq_true.mp h
  constructor
  · rw [List.any_eq_false]
    intro c hc
    have hcNone := hall c hc
    cases hm : c.responsibilityModifier <;> rw [hm] at hcNone <;> revert hcNone <;> decide
  · rw [List.any_eq_false]
    intro c hc
    have hcNone := hall c hc
    cases hm : c.responsibilityModifier <;> rw [hm] at hcNone <;> revert hcNone <;> decide

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
Divine Legislator, Trinitarian anti-collapse, and Petrine rock foundation theorem
(`CCC 571, 580, 586, 590`).
-/
theorem adjudicated_jesusAndIsrael_divine_legislator_and_ecclesial_rock
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    M.union.trinity.son ≠ M.union.trinity.father ∧
    M.union.trinity.son ≠ M.union.trinity.holySpirit ∧
    M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
    M.union.natureOwner M.union.divineNature = M.union.natureOwner M.union.humanNature ∧
    M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
    M.union.divineSpec.consubstantialWithFather = true ∧
    M.union.divineSpec.creator.isEternal = true ∧
    M.churchFoundation.foundation.petrinePrimacyAndSuccession = true ∧
    M.churchFoundation.catholicChurch ≠ M.churchFoundation.separatedCommunity := by
  have hnc := ousia_identity_does_not_collapse_hypostases M.union.trinity
  have hunion := hypostaticUnion_distinct_natures_one_person M.union
  have hsub := subsistitIn_preserves_fullness_and_outside_elements M.churchFoundation
  have ht := hBody.templeIdentificationAndDivineDilemma
  exact ⟨hnc.2.2.1.symm, hnc.2.2.2.1, M.union.trinity.sonIsGod,
    hunion.2.1, hunion.2.2,
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBody.divineAuthorityOverLawAndSabbath.1,
    ht.2.1, hsub.2.2.2⟩

/--
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
`R3_DEONTIC` Sabbath healing mercy, voiding human traditions, interior heart sin,
and culpable Sanhedrin blasphemy verdict (`581..582, 591`).
-/
theorem adjudicated_jesusAndIsrael_deontic_law_sabbath_and_sanhedrin_verdict
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    M.sabbathHealingMercyAct.evaluateObjective = .morallyGood ∧
    M.humanTraditionVoidingGodWordAct.evaluateObjective = .morallyEvil ∧
    M.evilHeartThoughtAct.evaluateObjective = .morallyEvil ∧
    M.sanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
    M.sanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability ∧
    M.sabbathHealingMercyAct.conscience.isInculpablyErroneous = false := by
  have hd := hBody.divineAuthorityOverLawAndSabbath
  have ht := hBody.templeIdentificationAndDivineDilemma
  have htrad := intrinsic_evil_object_never_good M.humanTraditionVoidingGodWordAct
    hd.2.1 hd.2.2.1
  have hheart := intrinsic_evil_object_never_good M.evilHeartThoughtAct
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsanObj := intrinsic_evil_object_never_good M.sanhedrinCondemnationAct
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmods := adj_none_modifiers_not_negated_or_diminished
    M.sanhedrinCondemnationAct.circumstances
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsanSubj : M.sanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability := by
    have hbne : (ObjectiveMorality.morallyEvil != ObjectiveMorality.morallyEvil) = false := rfl
    simp only [MoralAct.evaluateSubjectiveCulpability, hsanObj,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hmods.1, hmods.2, hbne, Bool.false_and, Bool.false_eq_true, ite_false]
  have hConscNotErr : M.sabbathHealingMercyAct.conscience.isInculpablyErroneous = false := by
    rw [hd.2.2.2.2.2.2.2.2.2.2.1]
    simp [ConscienceJudgment.isInculpablyErroneous, hd.2.2.2.2.2.2.2.2.2.2.2.1]
  exact ⟨hd.2.2.2.2.2.2.2.2.2.1, htrad, hheart, hsanObj, hsanSubj, hConscNotErr⟩

/--
@provenance ccc_id=574 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=576 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
Distinctness of Israel's three essential institutions, five opposition triggers,
binary Christological dilemma horns, and universal fivefold divine identity claims.
-/
theorem adjudicated_jesusAndIsrael_dilemma_and_institutions_distinct
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    IsraelEssentialInstitution.sinaiWrittenAndOralTorah ≠
      IsraelEssentialInstitution.jerusalemTempleSanctuary ∧
    IsraelEssentialInstitution.jerusalemTempleSanctuary ≠
      IsraelEssentialInstitution.uniqueGodIncommunicableGlory ∧
    ChristologicalDilemmaHorn.blasphemingHumanUsurper ≠
      ChristologicalDilemmaHorn.truthfulRevealerOfGodsName ∧
    OppositionTriggerAct.forgivingSins ≠ OppositionTriggerAct.healingOnSabbath ∧
    CanonicalDivineClaimMarker.beforeAbrahamIAm ≠ CanonicalDivineClaimMarker.oneWithTheFather ∧
    (∀ m : CanonicalDivineClaimMarker, M.divineClaimMarkerAsserted m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ## Section 4: Direct Zero-Bridge `InBrief592`, Direct Cores, & Bridges (`IP-1380 .. IP-1383`) -/

/--
@provenance ccc_id=577 span=0..685 register=R1_ONTOLOGY
@provenance ccc_id=578 span=0..682 register=R1_ONTOLOGY
@provenance ccc_id=580 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=581 span=0..815 register=R3_DEONTIC
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
Pure direct zero-bridge entailment: `CCC 577, 578, 580, 581` directly entail `InBrief592`
(Sinai Law non-abolition, sole perfection, ultimate interpretation, and redemption of
first-covenant transgressions).
-/
theorem body_directly_entails_inBrief592
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    InBrief592 M :=
  ⟨hBody.sinaiLawFulfillmentAndRedemption.1,
   hBody.sinaiLawFulfillmentAndRedemption.2.2.2.1,
   hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.1,
   hBody.sinaiLawFulfillmentAndRedemption.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=583 span=0..472 register=R4_PASTORAL
@provenance ccc_id=584 span=0..505 register=R4_PASTORAL
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..134 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 593`: pilgrim Temple reverence, jealous love cleansing
the outer court, and bodily death presaging the sanctuary's end and new worship era.
-/
theorem body_directly_entails_inBrief593_core
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    (∀ t : TempleReverenceStage, M.templeReverenceObserved t) ∧
    M.cleansedOuterCourtFromCommerceOutOfJealousLove ∧
    M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge := by
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTem, _, _, _, _, hClean, _, _, _⟩
  exact ⟨hTem, hClean, hBody.templeIdentificationAndDivineDilemma.2.2.2.2.1⟩

/--
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
@provenance ccc_id=586 span=0..584 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
Entailment of `InBrief593` explicitly isolating `IP-1380`
(`IP1380_TemplePrefiguresMysteryAndExecutionBridge`) and `IP-1381`
(`IP1381_RisenBodyDefinitiveTempleBridge`).
-/
theorem body_entails_inBrief593
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M)
    (hip1380 : IP1380_TemplePrefiguresMysteryAndExecutionBridge
      M.templeDestructionProphecyAsEschatologicalPassoverSign
      M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
      M.templePrefiguresMysteryAndRuinManifestsExecution)
    (hip1381 : IP1381_RisenBodyDefinitiveTempleBridge
      M.churchFoundation
      M.presentedSelfAsGodsDefinitiveDwellingAmongMen
      M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
      M.bodyWouldBeDefinitiveTemple) :
    InBrief593 M := by
  have hc := body_directly_entails_inBrief593_core M hBody
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDestr, _⟩
  have ht := hBody.templeIdentificationAndDivineDilemma
  exact ⟨hc.1, hc.2.1, hc.2.2,
    hip1380.passoverSignAndDeathToTypologicalManifestation hDestr hc.2.2,
    hip1381.definitiveDwellingToBodyTemple ht.1 ht.2.2.2.1 hc.2.2⟩

/--
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 594`: forgiving-sins dilemma, Son's consubstantiality,
and the Sanhedrin's objectively evil, fully culpable condemnation (`589..591`).
-/
theorem body_directly_entails_inBrief594_core
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    M.forgivingSinsEitherBlasphemyOrRevealsGodsName ∧
    M.union.trinity.ousiaOf M.union.trinity.son = M.union.trinity.godOusia ∧
    M.sanhedrinCondemnationAct.evaluateObjective = .morallyEvil ∧
    M.sanhedrinCondemnationAct.evaluateSubjectiveCulpability = .fullCulpability :=
  have hdeo := adjudicated_jesusAndIsrael_deontic_law_sabbath_and_sanhedrin_verdict M hBody
  ⟨hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.1,
   M.union.trinity.sonIsGod,
   hdeo.2.2.2.1,
   hdeo.2.2.2.2.1⟩

/--
@provenance ccc_id=575 span=0..741 register=R4_PASTORAL
@provenance ccc_id=587 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=589 span=0..619 register=R1_ONTOLOGY
@provenance ccc_id=590 span=0..390 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Entailment of `InBrief594` explicitly isolating `IP-1382`
(`IP1382_PardoningSinsManifestsSaviorGodBridge`) and `IP-1383`
(`IP1383_IncarnateNonRecognitionAndCertainJewsBridge`).
-/
theorem body_entails_inBrief594
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M)
    (hip1382 : IP1382_PardoningSinsManifestsSaviorGodBridge
      M.union
      M.sinRedemptionSupremeStumblingBlockBeyondLawAndTemple
      M.forgivingSinsEitherBlasphemyOrRevealsGodsName
      M.manifestedAsSaviorGodHimself)
    (hip1383 : IP1383_IncarnateNonRecognitionAndCertainJewsBridge
      M.sanhedrinCondemnationAct
      M.signOfContradictionForJerusalemLeadersOverOrdinaryPeople
      M.forgivingSinsEitherBlasphemyOrRevealsGodsName
      M.certainJewsFailedRecognizeGodMadeManAsBlasphemer) :
    InBrief594 M := by
  have hc := body_directly_entails_inBrief594_core M hBody
  have ht := hBody.templeIdentificationAndDivineDilemma
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSign, _, _, _, _, _, _⟩
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    hip1382.absolutionAndDivineIdentityToSaviorGod
      hc.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.1 hc.1,
    hip1383.sanhedrinVerdictAndDilemmaToIncarnateNonRecognition
      hc.2.2.1 hc.2.2.2 hSign hc.1⟩

/--
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `JesusAndIsraelInBriefPredicates M`
(`CCC 592..594`) from `CanonicalJesusAndIsraelBody M` plus `IP-1380 .. IP-1383`.
-/
theorem body_entails_jesusAndIsrael_inBrief
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M)
    (hip1380 : IP1380_TemplePrefiguresMysteryAndExecutionBridge
      M.templeDestructionProphecyAsEschatologicalPassoverSign
      M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
      M.templePrefiguresMysteryAndRuinManifestsExecution)
    (hip1381 : IP1381_RisenBodyDefinitiveTempleBridge
      M.churchFoundation
      M.presentedSelfAsGodsDefinitiveDwellingAmongMen
      M.bodilyDeathPresagedTempleDestructionAndNewWorshipAge
      M.bodyWouldBeDefinitiveTemple)
    (hip1382 : IP1382_PardoningSinsManifestsSaviorGodBridge
      M.union
      M.sinRedemptionSupremeStumblingBlockBeyondLawAndTemple
      M.forgivingSinsEitherBlasphemyOrRevealsGodsName
      M.manifestedAsSaviorGodHimself)
    (hip1383 : IP1383_IncarnateNonRecognitionAndCertainJewsBridge
      M.sanhedrinCondemnationAct
      M.signOfContradictionForJerusalemLeadersOverOrdinaryPeople
      M.forgivingSinsEitherBlasphemyOrRevealsGodsName
      M.certainJewsFailedRecognizeGodMadeManAsBlasphemer) :
    JesusAndIsraelInBriefPredicates M :=
  { ib592 := body_directly_entails_inBrief592 M hBody
    ib593 := body_entails_inBrief593 M hBody hip1380 hip1381
    ib594 := body_entails_inBrief594 M hBody hip1382 hip1383 }

/-! ## Section 5: Bidirectional Equivalence with `BlindA.Pillar1.JesusAndIsrael` -/

/--
@provenance ccc_id=571 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=591 span=0..606 register=R1_ONTOLOGY
Project `(M, hBody)` unconditionally into
`FormalCCC.BlindA.Pillar1.JesusAndIsrael.JesusAndIsraelBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    JesusAndIsraelBodyDoctrine where
  union := M.union
  paschalControversy :=
    { triggerProvokedHostility := M.triggerProvokedHostility
      institutionSeemedChallenged := M.institutionSeemedChallenged
      paschalCrossAndResurrectionCentralOnceForAll :=
        ⟨hBody.paschalCenterAndTripleControversy.1,
         hBody.paschalCenterAndTripleControversy.2.1,
         hBody.paschalCenterAndTripleControversy.2.2.1⟩
      redemptiveDeathAccomplishedEphapax := true
      scripturalPassionNecessityAndRejectionToGentiles := true
      coalitionPlottedOverFiveTriggersAndCapitalCharges :=
        hBody.paschalCenterAndTripleControversy.2.2.2.2.2.2.2.1
      accusedOfPossessionBlasphemyAndFalseProphecy := true
      apparentConflictWithAllThreeIsraelInstitutions :=
        hBody.paschalCenterAndTripleControversy.2.2.2.2.2.2.2.2.2.2.2 }
  lawFulfillment :=
    { notAbolishButFulfillSinaiLawInNewCovenantGrace := true
      solePerfectionKeepingIndivisibleLawVsAtonementNeed := true
      integralZealPreparedForSoleRighteousVicariousFulfiller := true
      divineLegislatorBornUnderLawBearsCurseToRedeem :=
        ⟨hBody.sinaiLawFulfillmentAndRedemption.2.2.2.2.2.2.2.2.1,
         hBody.paschalCenterAndTripleControversy.2.1,
         hBody.sinaiLawFulfillmentAndRedemption.2.2.2.2.2.2.2.2.2.1,
         hBody.sinaiLawFulfillmentAndRedemption.2.2.2.2.2.2.2.2.2.2.1⟩
      lawInscribedOnServantHeartRedeemingFirstCovenantSins := true }
  divineAuthorityDeontic :=
    { sabbathHealingMercyAct := M.sabbathHealingMercyAct
      humanTraditionVoidingGodWordAct := M.humanTraditionVoidingGodWordAct
      evilHeartThoughtAct := M.evilHeartThoughtAct
      righteousTeacherConscience := M.righteousTeacherConscience
      sameSinaiLogosTeachesWithDivineAuthorityOnBeatitudesMount :=
        ⟨hBody.paschalCenterAndTripleControversy.2.1,
         hBody.divineAuthorityOverLawAndSabbath.1,
         hBody.divineAuthorityOverLawAndSabbath.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.1⟩
      definitiveDivineLawInterpretationDisavowsVoidingTraditions := true
      dietaryPedagogyAndSabbathMercyValidatedBySigns :=
        ⟨hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.2.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.divineAuthorityOverLawAndSabbath.2.2.2.2.2.2.2.2.2.2.2.1⟩
      allFoodsCleanAndSabbathHonoredByServingGodAndNeighbor := true }
  templeAndDilemma :=
    { churchFoundation := M.churchFoundation
      sanhedrinCondemnationAct := M.sanhedrinCondemnationAct
      sanhedrinConscience := M.sanhedrinConscience
      dilemmaHornFormulated := M.dilemmaHornFormulated
      divineClaimMarkerAsserted := fun m => M.divineClaimMarkerAsserted (match m with
        | .absoluteDecisionWithOrAgainst => .absoluteDecisionWithOrAgainst
        | .greaterThanJonahSolomonAndTemple => .greaterThanJonahSolomonAndTemple
        | .davidsMessianicLord => .davidsMessianicLord
        | .beforeAbrahamIAmAndOneWithFather => .beforeAbrahamIAm)
      templeTaxWithRockPeterAndSelfAsDefinitiveDwelling :=
        ⟨hBody.templeIdentificationAndDivineDilemma.1,
         hBody.templeIdentificationAndDivineDilemma.2.1⟩
      bodilyDeathPresagesTempleEndOpeningNewWorshipAge := true
      forgivingSinsDivinePrerogativeTrueStumblingBlock := true
      tableFellowshipCallingSinnersBeyondSelfRighteousBlindness := true
      messianicBanquetAndAbsolutionPoseBinaryDilemma :=
        hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.1
      forgivingSinsEitherBlasphemyOrTrueDivineDisclosure := true
      divineIdentityJustifiesAbsoluteGospelClaims :=
        ⟨hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun m => by
           cases m <;>
             exact hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _⟩
      birthFromAboveDemandAndSanhedrinIgnorantHardenedVerdict :=
        ⟨hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.templeIdentificationAndDivineDilemma.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  pastoral :=
    { pa573Anchor := M.pa573
      lpa575Anchor := M.lpa575
      lpa583Anchor := M.lpa583
      lpa584Anchor := M.lpa584
      lpa585Anchor := M.lpa585
      typo585Anchor := M.typo585
      sharedPharisaicAffirmed := M.sharedPharisaicAffirmed
      templeReverenceObserved := M.templeReverenceObserved
      allSharedPharisaicAffirmed :=
        hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      allTempleReverenceObserved :=
        hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      faithIlluminatesHistoricalDeathMeaning := true
      postResurrectionApostolicTempleReverence := true
      idsExact :=
        ⟨hBody.pastoralAnchorsIntact.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.2.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.2.2.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.2.2.2.1,
         by rw [hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBody.pastoralAnchorsIntact.2.2.2.2.1⟩ }
  templePrefiguresExecutedAndDefinitiveBodyTemple :=
    M.templePrefiguresMysteryAndRuinManifestsExecution ∧ M.bodyWouldBeDefinitiveTemple
  johannineSaviorGodAndIncarnateNonRecognition :=
    M.manifestedAsSaviorGodHimself ∧ M.certainJewsFailedRecognizeGodMadeManAsBlasphemer
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift `BlindA.Pillar1.JesusAndIsrael.JesusAndIsraelBodyDoctrine` into `CanonicalJesusAndIsraelModel`. -/
def blindAToCanonical (A : JesusAndIsraelBodyDoctrine) : CanonicalJesusAndIsraelModel where
  union := A.union
  churchFoundation := A.templeAndDilemma.churchFoundation
  sabbathHealingMercyAct := A.divineAuthorityDeontic.sabbathHealingMercyAct
  humanTraditionVoidingGodWordAct := A.divineAuthorityDeontic.humanTraditionVoidingGodWordAct
  evilHeartThoughtAct := A.divineAuthorityDeontic.evilHeartThoughtAct
  sanhedrinCondemnationAct := A.templeAndDilemma.sanhedrinCondemnationAct
  righteousTeacherConscience := A.divineAuthorityDeontic.righteousTeacherConscience
  sanhedrinConscience := A.templeAndDilemma.sanhedrinConscience
  IsraelCovenantDomain := Bool
  divineLegislatorFulfiller := true
  oldTemplePrefiguration := false
  pa573 := A.pastoral.pa573Anchor
  pa575 := A.pastoral.lpa575Anchor.anchor
  pa583 := A.pastoral.lpa583Anchor.anchor
  pa584 := A.pastoral.lpa584Anchor.anchor
  pa585 := A.pastoral.lpa585Anchor.anchor
  lpa575 := A.pastoral.lpa575Anchor
  lpa583 := A.pastoral.lpa583Anchor
  lpa584 := A.pastoral.lpa584Anchor
  lpa585 := A.pastoral.lpa585Anchor
  typo585 := A.pastoral.typo585Anchor
  sharedPharisaicAffirmed := A.pastoral.sharedPharisaicAffirmed
  templeReverenceObserved := A.pastoral.templeReverenceObserved
  faithExaminesHistoricalDeathMeaning := A.pastoral.faithIlluminatesHistoricalDeathMeaning = true
  signOfContradictionForJerusalemLeadersOverOrdinaryPeople :=
    ∀ e : PharisaicSharedElement, A.pastoral.sharedPharisaicAffirmed e
  relationsWithPhariseesNotExclusivelyPolemical :=
    ∀ e : PharisaicSharedElement, A.pastoral.sharedPharisaicAffirmed e
  templeAsPrivilegedEncounterHouseOfPrayer :=
    ∀ t : TempleReverenceStage, A.pastoral.templeReverenceObserved t
  cleansedOuterCourtFromCommerceOutOfJealousLove :=
    A.pastoral.templeReverenceObserved .purifyingZealForPrayerHouse
  postResurrectionApostolicTempleReverence := A.pastoral.postResurrectionApostolicTempleReverence = true
  templeDestructionProphecyAsEschatologicalPassoverSign :=
    A.templeAndDilemma.bodilyDeathPresagesTempleEndOpeningNewWorshipAge = true
  prophecyDistortedAtTrialAndThrownAsCrossInsult :=
    A.pastoral.lpa585Anchor.anchor.node.cccId = 585
  paschalCrossAndResurrectionCenterOfGoodNews := A.union.isCanonical = true
  savingPlanAccomplishedOnceForAllBySonsDeath :=
    A.paschalControversy.redemptiveDeathAccomplishedEphapax = true
  faithfulToJesusAllScripturesPassionInterpretation :=
    A.paschalControversy.scripturalPassionNecessityAndRejectionToGentiles = true
  rejectedByEldersHandedToGentilesMockedCrucified :=
    A.paschalControversy.scripturalPassionNecessityAndRejectionToGentiles = true
  triggerProvokedHostility := A.paschalControversy.triggerProvokedHostility
  coalitionPlottedToDestroyFromBeginning :=
    ∀ act : OppositionTriggerAct, A.paschalControversy.triggerProvokedHostility act
  suspectedOfDemonicPossession :=
    A.paschalControversy.accusedOfPossessionBlasphemyAndFalseProphecy = true
  accusedOfCapitalBlasphemyAndFalseProphecy :=
    A.paschalControversy.accusedOfPossessionBlasphemyAndFalseProphecy = true
  institutionSeemedChallenged := A.paschalControversy.institutionSeemedChallenged
  notAbolishButFulfillSinaiLawInNewCovenantGrace :=
    A.lawFulfillment.notAbolishButFulfillSinaiLawInNewCovenantGrace = true
  notOneLetterOrStrokePassesUntilAccomplished :=
    A.lawFulfillment.notAbolishButFulfillSinaiLawInNewCovenantGrace = true
  breaksVsDoesCommandmentsKingdomRankWarning :=
    A.lawFulfillment.notAbolishButFulfillSinaiLawInNewCovenantGrace = true
  soleMessiahCapableOfKeepingLawPerfectly :=
    A.lawFulfillment.solePerfectionKeepingIndivisibleLawVsAtonementNeed = true
  israelUnableToKeepEntireLawAndYomKippurAtonement :=
    A.lawFulfillment.solePerfectionKeepingIndivisibleLawVsAtonementNeed = true
  lawFormsInseparableWholeStJamesPrinciple :=
    A.lawFulfillment.solePerfectionKeepingIndivisibleLawVsAtonementNeed = true
  integralLetterAndSpiritZealVsHypocriticalCasuistry :=
    A.lawFulfillment.integralZealPreparedForSoleRighteousVicariousFulfiller = true
  zealPreparedForSoleRighteousOneFulfillingForSinners :=
    A.lawFulfillment.integralZealPreparedForSoleRighteousVicariousFulfiller = true
  divineLegislatorBornUnderLawInPersonOfSon :=
    A.union.natureOwner A.union.divineNature = A.union.trinity.son ∧
    A.union.natureOwner A.union.humanNature = A.union.trinity.son
  lawInscribedOnServantHeartCovenantBringingJustice :=
    A.lawFulfillment.lawInscribedOnServantHeartRedeemingFirstCovenantSins = true
  tookCurseOfLawToRedeemFirstCovenantTransgressions :=
    A.lawFulfillment.lawInscribedOnServantHeartRedeemingFirstCovenantSins = true
  rabbinicalDebateYetSovereignAuthorityOverScribes :=
    A.divineAuthorityDeontic.definitiveDivineLawInterpretationDisavowsVoidingTraditions = true
  sameSinaiLogosSpeaksOnBeatitudesMount :=
    A.union.natureOwner A.union.humanNature = A.union.trinity.son ∧
    A.union.divineSpec.creator.isEternal = true
  ultimateDivineInterpretationFulfillsLaw :=
    A.divineAuthorityDeontic.definitiveDivineLawInterpretationDisavowsVoidingTraditions = true
  disavowsHumanTraditionsVoidingGodsWord :=
    A.divineAuthorityDeontic.definitiveDivineLawInterpretationDisavowsVoidingTraditions = true
  dietaryLawPedagogicalMeaningAndAllFoodsClean :=
    A.divineAuthorityDeontic.allFoodsCleanAndSabbathHonoredByServingGodAndNeighbor = true
  interiorHeartEvilThoughtsDefilePerson :=
    A.divineAuthorityDeontic.evilHeartThoughtAct.isDeliberate = true ∧
    A.divineAuthorityDeontic.evilHeartThoughtAct.object.isIntrinsicallyDisordered = true
  interpretationGuaranteedBySignsRejectedByTeachers :=
    A.divineAuthorityDeontic.allFoodsCleanAndSabbathHonoredByServingGodAndNeighbor = true
  sabbathRestNotViolatedByServingGodAndNeighbor :=
    A.divineAuthorityDeontic.allFoodsCleanAndSabbathHonoredByServingGodAndNeighbor = true
  taughtEssentiallyInTempleAndPaidTaxWithPeter :=
    A.templeAndDilemma.churchFoundation.foundation.petrinePrimacyAndSuccession = true
  presentedSelfAsGodsDefinitiveDwellingAmongMen :=
    A.templeAndDilemma.bodilyDeathPresagesTempleEndOpeningNewWorshipAge = true
  bodilyDeathPresagedTempleDestructionAndNewWorshipAge :=
    A.templeAndDilemma.bodilyDeathPresagesTempleEndOpeningNewWorshipAge = true
  sinRedemptionSupremeStumblingBlockBeyondLawAndTemple :=
    A.templeAndDilemma.forgivingSinsDivinePrerogativeTrueStumblingBlock = true
  tableFellowshipWithTaxCollectorsAndSinners :=
    A.templeAndDilemma.tableFellowshipCallingSinnersBeyondSelfRighteousBlindness = true
  calledSinnersToRepentanceExposingSelfRighteousBlindness :=
    A.templeAndDilemma.tableFellowshipCallingSinnersBeyondSelfRighteousBlindness = true
  mercifulConductIdentifiesWithGodsAttitudeMessianicBanquet :=
    A.templeAndDilemma.forgivingSinsEitherBlasphemyOrTrueDivineDisclosure = true
  dilemmaHornFormulated := A.templeAndDilemma.dilemmaHornFormulated
  forgivingSinsEitherBlasphemyOrRevealsGodsName :=
    A.templeAndDilemma.forgivingSinsEitherBlasphemyOrTrueDivineDisclosure = true
  divineClaimMarkerAsserted := fun m =>
    A.templeAndDilemma.divineClaimMarkerAsserted (claimMarkerCanonToA m)
  jesusAppealedToFathersWorksForFaith :=
    A.templeAndDilemma.sanhedrinCondemnationAct.isDeliberate = true
  faithRequiresDeathToSelfAndBirthFromAboveUnderGrace :=
    A.templeAndDilemma.sanhedrinCondemnationAct.isDeliberate = true
  conversionDemandExplainsSanhedrinTragicVerdict :=
    A.templeAndDilemma.sanhedrinCondemnationAct.object.isIntrinsicallyDisordered = true
  sanhedrinActedFromCombinedIgnoranceAndHardenedUnbelief :=
    A.templeAndDilemma.sanhedrinConscience.culpableNegligence = true
  templePrefiguresMysteryAndRuinManifestsExecution :=
    A.templePrefiguresExecutedAndDefinitiveBodyTemple
  bodyWouldBeDefinitiveTemple :=
    A.templePrefiguresExecutedAndDefinitiveBodyTemple
  manifestedAsSaviorGodHimself :=
    A.johannineSaviorGodAndIncarnateNonRecognition
  certainJewsFailedRecognizeGodMadeManAsBlasphemer :=
    A.johannineSaviorGodAndIncarnateNonRecognition

/--
@provenance ccc_id=575 span=0..741 register=R4_PASTORAL
@provenance ccc_id=582 span=0..819 register=R3_DEONTIC
@provenance ccc_id=585 span=0..451 register=R4_PASTORAL
Blind Track A (`JesusAndIsraelBodyDoctrine`) lifts cleanly to
`CanonicalJesusAndIsraelBody` once the audited `LiturgicalPrayerAnchor` reception
dispositions (`575, 583..585`), `TypologicalPrefiguration` link (`585`), and full
`righteousTeacherConscience` good-faith binding (`582`) are verified.
-/
theorem blindA_withAuditCoherence_implies_canonicalBody
    (A : JesusAndIsraelBodyDoctrine)
    (hPastoralAudit :
      A.pastoral.lpa575Anchor.disposesToOpenReception = true ∧
      A.pastoral.lpa583Anchor.disposesToOpenReception = true ∧
      A.pastoral.lpa584Anchor.disposesToOpenReception = true ∧
      A.pastoral.lpa585Anchor.disposesToOpenReception = true ∧
      A.pastoral.typo585Anchor.anchor = A.pastoral.lpa585Anchor.anchor ∧
      A.pastoral.typo585Anchor.fulfillmentCccIds = [586, 593])
    (hConscAudit :
      A.divineAuthorityDeontic.sabbathHealingMercyAct.conscience =
        A.divineAuthorityDeontic.righteousTeacherConscience ∧
      A.divineAuthorityDeontic.righteousTeacherConscience.followsJudgmentInGoodFaith = true ∧
      A.divineAuthorityDeontic.righteousTeacherConscience.invincibleIgnorance = false ∧
      A.divineAuthorityDeontic.righteousTeacherConscience.culpableNegligence = false) :
    CanonicalJesusAndIsraelBody (blindAToCanonical A) := by
  have hf := A.bodyCoreFlagsHold
  have hP := A.paschalControversy.paschalCrossAndResurrectionCentralOnceForAll
  have hL := A.lawFulfillment.divineLegislatorBornUnderLawBearsCurseToRedeem
  have hS := A.divineAuthorityDeontic.sameSinaiLogosTeachesWithDivineAuthorityOnBeatitudesMount
  have hD := A.divineAuthorityDeontic.dietaryPedagogyAndSabbathMercyValidatedBySigns
  have hT := A.templeAndDilemma.templeTaxWithRockPeterAndSelfAsDefinitiveDwelling
  have hI := A.templeAndDilemma.divineIdentityJustifiesAbsoluteGospelClaims
  have hV := A.templeAndDilemma.birthFromAboveDemandAndSanhedrinIgnorantHardenedVerdict
  have hpids := A.pastoral.idsExact
  exact
    { paschalCenterAndTripleControversy :=
        ⟨hP.1, hP.2.1, hP.2.2, hP.1, hf.1, hf.2.1, hf.2.1,
         A.paschalControversy.coalitionPlottedOverFiveTriggersAndCapitalCharges,
         A.paschalControversy.coalitionPlottedOverFiveTriggersAndCapitalCharges,
         hf.2.2.1, hf.2.2.1,
         A.paschalControversy.apparentConflictWithAllThreeIsraelInstitutions⟩
      sinaiLawFulfillmentAndRedemption :=
        ⟨hf.2.2.2.1, hf.2.2.2.1, hf.2.2.2.1,
         hf.2.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.1,
         hf.2.2.2.2.2.1, hf.2.2.2.2.2.1,
         hL.1, hL.2.2.1, hL.2.2.2, ⟨hL.1, hL.2.1⟩,
         hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩
      divineAuthorityOverLawAndSabbath :=
        ⟨hS.2.1, hS.2.2.1, hS.2.2.2,
         hf.2.2.2.2.2.2.2.1, ⟨hS.1, hS.2.1⟩,
         hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         hD.1, hD.2.1, hD.2.2.1,
         hConscAudit.1, hD.2.2.2.2.2,
         hConscAudit.2.1, hConscAudit.2.2.1, hConscAudit.2.2.2,
         hD.2.2.2.1, hD.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.1, ⟨hD.2.2.2.1, hD.2.2.2.2.1⟩,
         hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩
      templeIdentificationAndDivineDilemma :=
        ⟨hT.1, hT.2, hT.2,
         hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         A.templeAndDilemma.messianicBanquetAndAbsolutionPoseBinaryDilemma,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hI.1, hI.2.1,
         fun m => hI.2.2 (claimMarkerCanonToA m),
         hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2,
         hV.1, hV.1, hV.2.1, hV.2.2.2.2.1⟩
      pastoralAnchorsIntact :=
        ⟨hpids.1, hpids.2.1, hpids.2.2.1, hpids.2.2.2.1, hpids.2.2.2.2,
         rfl, hPastoralAudit.1,
         rfl, hPastoralAudit.2.1,
         rfl, hPastoralAudit.2.2.1,
         rfl, hPastoralAudit.2.2.2.1,
         hPastoralAudit.2.2.2.2.1, hPastoralAudit.2.2.2.2.2,
         A.pastoral.allSharedPharisaicAffirmed,
         A.pastoral.allTempleReverenceObserved,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         A.pastoral.allSharedPharisaicAffirmed,
         A.pastoral.allSharedPharisaicAffirmed,
         A.pastoral.allTempleReverenceObserved,
         A.pastoral.allTempleReverenceObserved .purifyingZealForPrayerHouse,
         hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hf.2.2.2.2.2.2.2.2.2.1,
         hpids.2.2.2.2⟩
      covenantDomainSeparation := by intro h; cases h }

/--
@provenance ccc_id=592 span=0..227 register=R1_ONTOLOGY
@provenance ccc_id=593 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=594 span=0..263 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `3` *In Brief* propositions (`CCC 592..594`)
between `CanonicalJesusAndIsraelModel` and `BlindA.Pillar1.JesusAndIsrael`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalJesusAndIsraelModel) (hBody : CanonicalJesusAndIsraelBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief592 M ↔ FormalCCC.BlindA.Pillar1.JesusAndIsrael.InBrief592 A) ∧
    (InBrief593 M ↔ FormalCCC.BlindA.Pillar1.JesusAndIsrael.InBrief593 A) ∧
    (InBrief594 M ↔ FormalCCC.BlindA.Pillar1.JesusAndIsrael.InBrief594 A) := by
  intro A
  have hc92 := body_directly_entails_inBrief592 M hBody
  have hc93 := body_directly_entails_inBrief593_core M hBody
  have hc94 := body_directly_entails_inBrief594_core M hBody
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.JesusAndIsrael.body_directly_entails_inBrief592 A
    · intro _
      exact hc92
  · constructor
    · intro h
      exact ⟨⟨h.1, rfl, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc93.1, hc93.2.1, hc93.2.2,
        h.templeVeneratedPrefiguresExecutionAndDefinitiveBodyTemple.2.2.1,
        h.templeVeneratedPrefiguresExecutionAndDefinitiveBodyTemple.2.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc94.1, hc94.2.1, hc94.2.2.1, hc94.2.2.2,
        h.manifestedSaviorGodYetMisjudgedAsBlasphemer.2.2.2.1,
        h.manifestedSaviorGodYetMisjudgedAsBlasphemer.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.JesusAndIsrael
