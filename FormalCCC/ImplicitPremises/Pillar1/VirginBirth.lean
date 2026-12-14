import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic

/-!
Catalog of unstated Genealogical, Liturgical, Patristic, Scriptural, and Thomistic
implicit bridge premises (`IP-1340 .. IP-1344`, reserved block `1340..1359`) uncovered
during dual-blind adjudication (`BlindA` vs `BlindB`) of Cluster `P1_17_VirginBirth`
(`CCC 484..507 -> 508..511`, `inBriefBlock_15`).

Every bridge premise is formalized as an explicit `Prop`-valued `structure` (never
a bare Lean postulate), carries structured bridge metadata, and is
proven non-redundant by an explicit constructive Lean countermodel.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.VirginBirth

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1340 tradition="Typological-Genealogical" bridges_ccc=[488,489->508] required_by=[VirginBirthInBriefPredicates,body_entails_inBrief508,body_entails_virginBirth_inBrief] rationale="Connects Mary's eternal predestination as a Davidic daughter of Israel (488) and the Old Testament promise of Eve's victorious posterity (489) to the genealogical phrasing in CCC 508 framing her divine election specifically from among Eve's descendants." -/
structure IP1340_EveDescendantElectionBridge
    (eternallyChosenDavidicVirgin : Prop)
    (oldCovenantEvePromisePrepared : Prop)
    (chosenFromDescendantsOfEve : Prop) : Prop where
  davidicAndTypologicalChoiceToEvePosterity :
    eternallyChosenDavidicVirgin →
    oldCovenantEvePromisePrepared →
    chosenFromDescendantsOfEve

/-! @implicit_premise id=IP-1341 tradition="Conciliar-Liturgical" bridges_ccc=[490,492->508] required_by=[VirginBirthInBriefPredicates,body_entails_inBrief508,body_entails_virginBirth_inBrief] rationale="Bridges prevenient grace fullness (490) and Christocentric exalted redemption before the foundation of the world (492, LG 53) to Sacrosanctum Concilium 103's liturgical title quoted in CCC 508 naming Mary the most excellent fruit of redemption." -/
structure IP1341_SC103MostExcellentFruitBridge
    (maryGrace : GraceGift)
    (exaltedRedemptionBySonsMerits : Prop)
    (chosenInChristBeforeFoundation : Prop)
    (mostExcellentFruitOfRedemptionSC103 : Prop) : Prop where
  exaltedRedemptionToSC103LiturgicalTitle :
    maryGrace.sanctifyingGrace = true →
    maryGrace.gratuitouslyGiven = true →
    exaltedRedemptionBySonsMerits →
    chosenInChristBeforeFoundation →
    mostExcellentFruitOfRedemptionSC103

/-! @implicit_premise id=IP-1342 tradition="Patristic-Augustinian" bridges_ccc=[496,499->510] required_by=[VirginBirthInBriefPredicates,body_entails_inBrief510,body_entails_virginBirth_inBrief] rationale="Surfaces St. Augustine's explicit Sermon 186, 1 enumeration in CCC 510 specifying Marian virginity not only in conceiving (496) and giving birth / ever-virginity (499) but also explicitly in carrying Christ and nursing him at her breast." -/
structure IP1342_AugustineSerm186GestationNursingBridge
    (conceivedWithoutHumanSeed : Prop)
    (tripartitePerpetualVirginity : Prop)
    (birthSanctifiedVirginalIntegrity : Prop)
    (augustineFivefoldGestationAndNursingVirginity : Prop) : Prop where
  perpetualVirginityToAugustineSerm186 :
    conceivedWithoutHumanSeed →
    tripartitePerpetualVirginity →
    birthSanctifiedVirginalIntegrity →
    augustineFivefoldGestationAndNursingVirginity

/-! @implicit_premise id=IP-1343 tradition="Scriptural-Marian" bridges_ccc=[494,506->510] required_by=[VirginBirthInBriefPredicates,body_entails_inBrief510,body_entails_virginBirth_inBrief] rationale="Links Mary's Annunciation fiat (494) and undivided faith self-gift (506) to the synthesizing summary in CCC 510 affirming total, whole-being dedication under Lk 1:38's handmaid title." -/
structure IP1343_WholeBeingHandmaidLk1_38Bridge
    (fiatObedienceAct : MoralAct)
    (virginitySignsUndoubtingFaith : Prop)
    (wholeBeingHandmaidOfLord : Prop) : Prop where
  fiatAndUndividedFaithToTotalHandmaid :
    fiatObedienceAct.evaluateObjective = .morallyGood →
    virginitySignsUndoubtingFaith →
    wholeBeingHandmaidOfLord

/-! @implicit_premise id=IP-1344 tradition="Scholastic-Thomistic" bridges_ccc=[488,494,502->511] required_by=[VirginBirthInBriefPredicates,body_entails_inBrief511,body_entails_virginBirth_inBrief] rationale="Isolates St. Thomas Aquinas's Summa Theologiae III, 30, 1 representational thesis cited in CCC 511 that Mary gave Marian consent as proxy for all humanity, extending free welcome (488, 502) and New Eve obedience (494)." -/
structure IP1344_AquinasRepresentativeFiatBridge
    (marianCooperation : GraceFreeWillCooperation)
    (fiatObedienceAct : MoralAct)
    (maternalAssentForHumanityWelcome : Prop)
    (utteredYesInNameOfAllHumanNature : Prop) : Prop where
  marianFiatToAquinasRepresentativeHumanNature :
    marianCooperation.isAuthenticMerit = true →
    fiatObedienceAct.evaluateObjective = .morallyGood →
    maternalAssentForHumanityWelcome →
    utteredYesInNameOfAllHumanNature

/-! ### Non-Redundancy Countermodels (`IP-1340 .. IP-1344`) -/

private def probeMarianGrace : GraceGift where
  sanctifyingGrace := true
  actualGrace := true
  gratuitouslyGiven := true
  indwellingTrinity := true

private def probeMarianFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

private def probeMarianCooperation : GraceFreeWillCooperation where
  grace := probeMarianGrace
  freedom := probeMarianFreedom
  precedingDivineInitiative := true
  meritOrderEstablished := true

private def probeFiatObedienceAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "obedientFiatConsent"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "serveDivineWord"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances := []

theorem ip1340_non_redundant :
    ∃ (pChoice pEve tgtEve : Prop),
      pChoice ∧ pEve ∧ ¬ tgtEve ∧
      ¬ IP1340_EveDescendantElectionBridge pChoice pEve tgtEve := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.davidicAndTypologicalChoiceToEvePosterity trivial trivial

theorem ip1341_non_redundant :
    ∃ (pExalt pFound tgtSC103 : Prop),
      pExalt ∧ pFound ∧ ¬ tgtSC103 ∧
      ¬ IP1341_SC103MostExcellentFruitBridge probeMarianGrace pExalt pFound tgtSC103 := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.exaltedRedemptionToSC103LiturgicalTitle rfl rfl trivial trivial

theorem ip1342_non_redundant :
    ∃ (pNoSeed pPerp pSanct tgtAug : Prop),
      pNoSeed ∧ pPerp ∧ pSanct ∧ ¬ tgtAug ∧
      ¬ IP1342_AugustineSerm186GestationNursingBridge pNoSeed pPerp pSanct tgtAug := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.perpetualVirginityToAugustineSerm186 trivial trivial trivial

theorem ip1343_non_redundant :
    ∃ (pFaith tgtHand : Prop),
      pFaith ∧ ¬ tgtHand ∧
      ¬ IP1343_WholeBeingHandmaidLk1_38Bridge probeFiatObedienceAct pFaith tgtHand := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.fiatAndUndividedFaithToTotalHandmaid rfl trivial

theorem ip1344_non_redundant :
    ∃ (pWelcome tgtHumanNature : Prop),
      pWelcome ∧ ¬ tgtHumanNature ∧
      ¬ IP1344_AquinasRepresentativeFiatBridge
          probeMarianCooperation probeFiatObedienceAct pWelcome tgtHumanNature := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.marianFiatToAquinasRepresentativeHumanNature rfl rfl trivial

end FormalCCC.ImplicitPremises.Pillar1.VirginBirth
