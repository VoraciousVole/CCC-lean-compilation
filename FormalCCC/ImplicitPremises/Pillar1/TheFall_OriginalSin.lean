import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic

/-!
Catalog of unstated sapiential, demonological, conciliar, magisterial, patristic,
and cross-cluster bridge premises (`IP-1280 .. IP-1286`, reserved block `1280..1299`)
uncovered during dual-blind adjudication (`BlindA` vs `BlindB`) of Cluster
`P1_14_TheFall_OriginalSin` (`CCC 385..412 -> 413..421`, `inBriefBlock_12`).

Every bridge premise is isolated as a named `Prop`-valued `structure` (never a
global Lean postulate), annotated with structured bridge metadata, and proved
non-redundant via an explicit constructive Lean countermodel.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1280 tradition="Scriptural-Sapiential" bridges_ccc=[385,391,400->413] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief413,body_entails_fall_inBrief] rationale="Supplies the explicit Wis 1:13 negation (God neither authored death nor takes joy in creatures perishing) beyond general creator goodness (385), envy-driven demonic seduction (391), and death's historical entry (400) to close CCC 413." -/
structure IP1280_Wis1_13LifeOriginBridge
    (privatio : PrivatioBoni)
    (demonEnvyExists : Prop)
    (bodilyDeathEnteredHistory : Prop)
    (wis1_13GodDidNotMakeNorDelightInDeath : Prop) : Prop where
  goodCreationAndEnvyToWis1_13 :
    privatio.godIsAuthorOfMoralEvil = false →
    demonEnvyExists →
    bodilyDeathEnteredHistory →
    wis1_13GodDidNotMakeNorDelightInDeath

/-! @implicit_premise id=IP-1281 tradition="Theological-Demonological" bridges_ccc=[392,394->414] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief414,body_entails_fall_inBrief,canonical_inBrief_iff_blindB] rationale="Resolves Track A vs Track B divergence on CCC 414: bridges angelic rebellion echoes (392) and mendacious seduction toward disobedience (394) to the teleological characterization in CCC 414 that demons seek to draw humanity into their own revolt." -/
structure IP1281_AngelicRevoltAssociationBridge
    (tempterEchoesRebellion : Prop)
    (gravestWorkMendaciousSeduction : Prop)
    (demonsTryToAssociateHumanityInRevolt : Prop) : Prop where
  seductionToRevoltAssociation :
    tempterEchoesRebellion →
    gravestWorkMendaciousSeduction →
    demonsTryToAssociateHumanityInRevolt

/-! @implicit_premise id=IP-1282 tradition="Conciliar-Anthropological" bridges_ccc=[375,390,391,396,397,398->415] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief415,body_entails_fall_inBrief] rationale="Synthesizes primeval historicity (390), demonic enticement (391), friendship conditioned on free submission (396), and disordered self-deification (397..398) with prelapsarian rectitude (cf. 375) to derive Gaudium et Spes 13 § 1's condensed formula in CCC 415." -/
structure IP1282_GS13_1RectitudeAndGoalBridge
    (primevalHistoricalDeed : Prop)
    (primordialFriendshipFreeSubmission : Prop)
    (primalSinAct : MoralAct)
    (soughtLikenessApartFromGod : Prop)
    (gs13_1StateOfRectitudeAndGoalApartFromGod : Prop) : Prop where
  primevalFallToGS13_1Synthesis :
    primevalHistoricalDeed →
    primordialFriendshipFreeSubmission →
    primalSinAct.evaluateObjective = .morallyEvil →
    soughtLikenessApartFromGod →
    gs13_1StateOfRectitudeAndGoalApartFromGod

/-! @implicit_premise id=IP-1283 tradition="Magisterial-Tridentine" bridges_ccc=[404,405,406->419] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief419,body_entails_fall_inBrief] rationale="Joins propagated transmission (404), individual inherence without personal guilt (405), and anti-Pelagian conciliar teaching against bad-example reduction (406) to yield Paul VI's CPG 16 / Tridentine antithesis formula in CCC 419 (propagation vs imitation)." -/
structure IP1283_CPG16TrentPropagationFormulaBridge
    (transmission : OriginalSinTransmission)
    (properToEachWithoutPersonalFault : Prop)
    (rejectsPelagianism : Prop)
    (orangeIIAndTrentJudgments : Prop)
    (cpg16TrentPropagationNotImitation : Prop) : Prop where
  propagationAndAntiPelagianismToCPG16 :
    transmission.transmittedByPropagation = true →
    properToEachWithoutPersonalFault →
    rejectsPelagianism →
    orangeIIAndTrentJudgments →
    cpg16TrentPropagationNotImitation

/-! @implicit_premise id=IP-1284 tradition="Patristic-Soteriological" bridges_ccc=[411,412->420] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief420,body_entails_fall_inBrief,canonical_inBrief_iff_blindB] rationale="Resolves Track A vs Track B divergence on CCC 420: connects New Adam's superabundant cross obedience (411), St. Leo's contrast against demonic envy's theft (412), and Rom 5:20 grace excess (412) to CCC 420's direct comparison between Christ's victory gifts and sin's deprivation." -/
structure IP1284_VictoryBlessingsOverSinLossBridge
    (newAdamObedientCrossAmends : Prop)
    (leoGreaterBlessingsThanDemonEnvyTook : Prop)
    (rom5_20GraceSuperabounded : Prop)
    (christVictoryBlessingsExceedSinLoss : Prop) : Prop where
  leoEnvyFormulaToSinVictoryComparison :
    newAdamObedientCrossAmends →
    leoGreaterBlessingsThanDemonEnvyTook →
    rom5_20GraceSuperabounded →
    christVictoryBlessingsExceedSinLoss

/-! @implicit_premise id=IP-1285 tradition="Metaphysical-Creation" bridges_ccc=[299,301,385,395->421] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief421,body_entails_fall_inBrief] rationale="Cross-cluster link to CCC 299..301: extends infinite divine goodness (385) and providential sustaining causality (395) to Gaudium et Spes 2 § 2's metaphysical affirmation in CCC 421 that creation was instituted and is continuously preserved in existence through Creator love." -/
structure IP1285_CosmicConservationInLoveBridge
    (godInfinitelyGood : Prop)
    (primaryCause : PrimaryCausality)
    (creationGoodness : CreationGoodness)
    (worldEstablishedAndKeptByLove : Prop) : Prop where
  creatorGoodnessAndSustenanceToLoveConservation :
    godInfinitelyGood →
    primaryCause.sustainsInBeing = true →
    creationGoodness.isCanonical = true →
    worldEstablishedAndKeptByLove

/-! @implicit_premise id=IP-1286 tradition="Conciliar-Soteriological" bridges_ccc=[388,394,407,411,654->421] required_by=[FallAndOriginalSinInBriefPredicates,body_entails_inBrief421,body_entails_fall_inBrief] rationale="Cross-cluster link to CCC 654 (Paschal Mystery): integrates sin captivity (407), destruction of demonic works (394), death-Resurrection illumination (388), and New Adam's cross obedience (411) into Gaudium et Spes 2 § 2's Paschal liberation clause in CCC 421." -/
structure IP1286_GS2_2PaschalLiberationBridge
    (devilCaptivityYetFreedomRemains : Prop)
    (sonDestroysDevilWorks : Prop)
    (paschalMeaningRevealed : Prop)
    (newAdamCrossObedience : Prop)
    (freedByCrucifiedAndRisenChrist : Prop) : Prop where
  paschalMysteryBreaksEvilPowerGS2_2 :
    devilCaptivityYetFreedomRemains →
    sonDestroysDevilWorks →
    paschalMeaningRevealed →
    newAdamCrossObedience →
    freedByCrucifiedAndRisenChrist

/-!
### Non-Redundancy Countermodels (`IP-1280 .. IP-1286`)
Each theorem constructs an explicit witness satisfying every Body antecedent
while falsifying the bridged *In Brief* clause, proving non-redundancy.
-/

private def probeCreator : CreatorDomain :=
  { label := "ProbeCreator", isInfinite := true, isSimple := true, isEternal := true }

private def probeCreature : CreatureDomain :=
  { label := "ProbeCreature", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def probePrimaryCause : PrimaryCausality :=
  { creator := probeCreator, exNihilo := true, sustainsInBeing := true,
    movesWithoutViolatingFreedom := true }

private def probeCreationGoodness : CreationGoodness :=
  { primaryCause := probePrimaryCause, creatureNature := probeCreature,
    orderedByDivineWisdom := true, everyCreatedNatureGood := true,
    inStateOfJourneying := true, permitsFreeConsentAndTrial := true }

private def probePrivatio : PrivatioBoni where
  Being := Bool
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = true
  suffersPrivation := fun b => b = false
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = false
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb => ⟨trivial, fun hp => by rw [hb] at hp; cases hp⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

private def probePrimalSinAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "disobedience"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "apartFromGod"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def probeOriginalSin : OriginalSinTransmission :=
  { humanNature :=
      { creatureProfile := probeCreature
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
    adamReceivedHolinessForAllNature := true
    transmittedByPropagation := true
    deprivedOfOriginalHolinessAndJustice := true
    sinMode := .contractedOriginalState
    analogicalSenseOfSin := true
    createdNatureRemainsGood := true
    freedomWoundedNotAnnihilated := true }

theorem ip1280_non_redundant :
    ∃ (pEnvy pDeath tgtWis : Prop),
      pEnvy ∧ pDeath ∧ ¬ tgtWis ∧
      ¬ IP1280_Wis1_13LifeOriginBridge probePrivatio pEnvy pDeath tgtWis := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.goodCreationAndEnvyToWis1_13 rfl trivial trivial

theorem ip1281_non_redundant :
    ∃ (pReb pSed tgtAssoc : Prop),
      pReb ∧ pSed ∧ ¬ tgtAssoc ∧
      ¬ IP1281_AngelicRevoltAssociationBridge pReb pSed tgtAssoc := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.seductionToRevoltAssociation trivial trivial

theorem ip1282_non_redundant :
    ∃ (pHist pSub pApart tgtGS13 : Prop),
      pHist ∧ pSub ∧ pApart ∧ ¬ tgtGS13 ∧
      ¬ IP1282_GS13_1RectitudeAndGoalBridge pHist pSub probePrimalSinAct pApart tgtGS13 := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.primevalFallToGS13_1Synthesis trivial trivial rfl trivial

theorem ip1283_non_redundant :
    ∃ (pEach pNoPel pConc tgtCPG : Prop),
      pEach ∧ pNoPel ∧ pConc ∧ ¬ tgtCPG ∧
      ¬ IP1283_CPG16TrentPropagationFormulaBridge
          probeOriginalSin pEach pNoPel pConc tgtCPG := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.propagationAndAntiPelagianismToCPG16 rfl trivial trivial trivial

theorem ip1284_non_redundant :
    ∃ (pNew pLeo pRom tgtVic : Prop),
      pNew ∧ pLeo ∧ pRom ∧ ¬ tgtVic ∧
      ¬ IP1284_VictoryBlessingsOverSinLossBridge pNew pLeo pRom tgtVic := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.leoEnvyFormulaToSinVictoryComparison trivial trivial trivial

theorem ip1285_non_redundant :
    ∃ (pGood tgtLove : Prop),
      pGood ∧ ¬ tgtLove ∧
      ¬ IP1285_CosmicConservationInLoveBridge
          pGood probePrimaryCause probeCreationGoodness tgtLove := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.creatorGoodnessAndSustenanceToLoveConservation trivial rfl rfl

theorem ip1286_non_redundant :
    ∃ (pCap pDest pPas pNew tgtLib : Prop),
      pCap ∧ pDest ∧ pPas ∧ pNew ∧ ¬ tgtLib ∧
      ¬ IP1286_GS2_2PaschalLiberationBridge pCap pDest pPas pNew tgtLib := by
  refine ⟨True, True, True, True, False,
    trivial, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.paschalMysteryBreaksEvilPowerGS2_2 trivial trivial trivial trivial

end FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
