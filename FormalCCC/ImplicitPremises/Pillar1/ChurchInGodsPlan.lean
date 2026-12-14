import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental

/-!
Catalog of unstated Ecclesiological, Paschal, and Cross-Cluster implicit bridge
premises (`IP-1480 .. IP-1483`, reserved block `1480..1499`) uncovered during
independent Tier 2 audit of Cluster `P1_24_ChurchInGodsPlan`
(`CCC 748..776 -> 777..780`, `inBriefBlock_25`).

Every bridge premise is formalized as an explicit `Prop`-valued `structure`
(never a bare Lean postulate), annotated with structured bridge metadata, and
proven non-redundant via a constructive Lean countermodel witness.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1480 tradition="Ecclesiological-Eucharistic" bridges_ccc=[751,752->777] required_by=[ChurchInGodsPlanInBriefPredicates,body_entails_inBrief777,body_entails_churchInGodsPlan_inBrief] rationale="Aligns CCC 751's divine gathering of people from earth's ends and CCC 752's life drawn from Word and Christ's Body with CCC 777's explicit instrumental formula stating that God's Word convokes the People of God and Eucharistic nourishment forms Christ's Body." -/
structure IP1480_WordConvocationAndEucharisticNourishmentBridge
    (eucharistCfg : SacramentalConfig)
    (ekklesiaConvocationAndPeopleGathering : Prop)
    (drawsLifeFromWordAndBecomesChristsBody : Prop)
    (wordConvokesPeopleAndNourishedByChristsBody : Prop) : Prop where
  convocationAndEucharistToWordInstrument :
    eucharistCfg.sacrament = .eucharist →
    eucharistCfg.isValid = true →
    ekklesiaConvocationAndPeopleGathering →
    drawsLifeFromWordAndBecomesChristsBody →
    wordConvokesPeopleAndNourishedByChristsBody

/-! @implicit_premise id=IP-1481 tradition="Paschal-Eschatological" bridges_ccc=[648,730,759,766,769->778] required_by=[ChurchInGodsPlanInBriefPredicates,body_entails_inBrief778,body_entails_churchInGodsPlan_inBrief] rationale="Surfaces two external components absent from CCC 751..776 required by CCC 778: Christ's Resurrection fulfillment alongside the Cross (766 cites only Eucharist and Cross, cf. 648..658) and the Rev 14:4 designation of the redeemed assembly beyond 769's all-the-just phrasing." -/
structure IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge
    (esch : EschatologicalJudgment)
    (crossSelfGivingFulfillment : Prop)
    (pentecostalManifestationAndJustGathered : Prop)
    (resurrectionFulfillmentAndRev14_4Assembly : Prop) : Prop where
  crossAndJustToResurrectionAndRev14_4 :
    esch.generalTiming = .generalFinalAtParousia →
    esch.newHeavensAndNewEarth = true →
    crossSelfGivingFulfillment →
    pentecostalManifestationAndJustGathered →
    resurrectionFulfillmentAndRev14_4Assembly

/-! @implicit_premise id=IP-1482 tradition="Eschatological-Dogmatic" bridges_ccc=[769,1021,1030,1040->769] required_by=[toBlindADoctrine,body_entails_downstream_ecclesial_and_eschatological_canon] rationale="Tier 2 audit separation: prevents CCC 769's pilgrim trials and Parousia glory perfection from silently bundling downstream Article 12 predicates (particular judgment at death, purgatory, bodily resurrection of all dead, and anti-universalism inside Kernel.CreedExt.EschatologicalJudgment.isCanonical, CCC 1021..1060)." -/
structure IP1482_PilgrimChurchToFullEschatologicalCanonBridge
    (esch : EschatologicalJudgment)
    (perfectedAtParousiaAfterGreatTrials : Prop)
    (fullEschatologicalCanonProp : Prop) : Prop where
  pilgrimConsummationToFullEschatologicalCanon :
    perfectedAtParousiaAfterGreatTrials →
    esch.generalTiming = .generalFinalAtParousia →
    esch.newHeavensAndNewEarth = true →
    fullEschatologicalCanonProp

/-! @implicit_premise id=IP-1483 tradition="Ecclesiological-Conciliar" bridges_ccc=[750,761,765,770,811,816,870->750] required_by=[toBlindADoctrine,body_entails_downstream_ecclesial_and_eschatological_canon] rationale="Tier 2 audit separation: decouples CCC 750/761/765/770 (four creedal marks, Twelve with Peter, righteous across nations, visible-spiritual mystery) from downstream Article 9 Paragraph 3 ecclesiology (subsistit in fullness vs separated communities, episcopal college, and non-federation in Kernel.CreedExt.EcclesialCommunion.isCanonical, CCC 811..870)." -/
structure IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge
    (eccl : EcclesialCommunion)
    (fourMarksConfessedInTriuneFaith : Prop)
    (twelveWithPeterAndUniversalGrace : Prop)
    (fullEcclesialCanonProp : Prop) : Prop where
  marksAndPeterToFullEcclesialCanon :
    fourMarksConfessedInTriuneFaith →
    twelveWithPeterAndUniversalGrace →
    eccl.marks.allFourHold = true →
    eccl.foundation.petrinePrimacyAndSuccession = true →
    eccl.foundation.builtOnTwelveApostles = true →
    fullEcclesialCanonProp

/-! ### Non-Redundancy Countermodels (`IP-1480 .. IP-1483`) -/

private def probePlanEucharistCfg : SacramentalConfig where
  sacrament := .eucharist
  matter := { kind := .eucharist, isProperMatter := true, physicalSign := "probeBreadWine" }
  form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
  minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "probeEucharisticAssembly"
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

private def probePlanEschatology : EschatologicalJudgment where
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

private def probePlanEcclesial : EcclesialCommunion where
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

theorem ip1480_non_redundant :
    ∃ (pConv pBody tgtWord : Prop),
      pConv ∧ pBody ∧ ¬ tgtWord ∧
      ¬ IP1480_WordConvocationAndEucharisticNourishmentBridge
          probePlanEucharistCfg pConv pBody tgtWord := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.convocationAndEucharistToWordInstrument rfl rfl trivial trivial

theorem ip1481_non_redundant :
    ∃ (pCross pJust tgtRev : Prop),
      pCross ∧ pJust ∧ ¬ tgtRev ∧
      ¬ IP1481_ResurrectionFulfillmentAndRev14_4AssemblyBridge
          probePlanEschatology pCross pJust tgtRev := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.crossAndJustToResurrectionAndRev14_4 rfl rfl trivial trivial

theorem ip1482_non_redundant :
    ∃ (pTrials tgtEsch : Prop),
      pTrials ∧ ¬ tgtEsch ∧
      ¬ IP1482_PilgrimChurchToFullEschatologicalCanonBridge
          probePlanEschatology pTrials tgtEsch := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.pilgrimConsummationToFullEschatologicalCanon trivial rfl rfl

theorem ip1483_non_redundant :
    ∃ (pMarks pTwelve tgtEccl : Prop),
      pMarks ∧ pTwelve ∧ ¬ tgtEccl ∧
      ¬ IP1483_FourMarksAndPeterToSubsistitInEcclesiologyBridge
          probePlanEcclesial pMarks pTwelve tgtEccl := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.marksAndPeterToFullEcclesialCanon trivial trivial rfl rfl rfl

end FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
