import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic

/-!
Catalog of unstated liturgical, scriptural, conciliar, and patristic bridge
premises (`IP-1260 .. IP-1264`, reserved block `1260..1279`) uncovered during
dual-blind adjudication (`BlindA` vs `BlindB`) of Cluster `P1_13_CreationOfMan`
(`CCC 355..379 -> 380..384`, `inBriefBlock_11`).

Every bridge premise is isolated as a named `Prop`-valued `structure` (never a
global Lean postulate), annotated with structured bridge metadata, and proved
non-redundant via an explicit constructive Lean countermodel.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.CreationOfMan

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1260 tradition="Liturgical-LexOrandi" bridges_ccc=[355,358,373->380] required_by=[CreationOfManInBriefPredicates,body_entails_inBrief380,body_entails_creation_inBrief] rationale="Supplies the Eucharistic Prayer IV liturgical doxology (Roman Missal, EP IV, 118) unifying divine-image creation (355), cosmic offering and service to God (358), and provident care over creatures (373) into the unified Father-addressed prayer formula of CCC 380." -/
structure IP1260_EPIVLiturgicalFatherStewardshipBridge
    (imagoDeiAffirmed : Prop)
    (cosmosOrderedToServiceOfGod : Prop)
    (stewardshipAct : MoralAct)
    (stewardshipVocationSharesProvidence : Prop)
    (epFourFatherFormedLikenessAndRule : Prop) : Prop where
  imagoServiceStewardshipToEPIVDoxology :
    imagoDeiAffirmed →
    cosmosOrderedToServiceOfGod →
    stewardshipAct.evaluateObjective = .morallyGood →
    stewardshipVocationSharesProvidence →
    epFourFatherFormedLikenessAndRule

/-! @implicit_premise id=IP-1261 tradition="Scriptural-Christological" bridges_ccc=[53,293,356,359->381] required_by=[CreationOfManInBriefPredicates,body_entails_inBrief381,body_entails_creation_inBrief] rationale="Connects humanity's call to share divine life (356), the Adam-Christ exemplar synthesis (359), and eternal filial election (cf. 53, 293) to the explicit Pauline predestination doctrine in CCC 381 (Col 1:15; Eph 1:3-6) regarding reproducing the incarnate Son's image." -/
structure IP1261_PaulinePredestinationImageBridge
    (calledToShareDivineLife : Prop)
    (mysteryIlluminatedInIncarnateWord : Prop)
    (firstAdamPatternedOnLastAdam : Prop)
    (predestinedToReproduceIncarnateSonImage : Prop) : Prop where
  adamTypologyToFilialPredestination :
    calledToShareDivineLife →
    mysteryIlluminatedInIncarnateWord →
    firstAdamPatternedOnLastAdam →
    predestinedToReproduceIncarnateSonImage

/-! @implicit_premise id=IP-1262 tradition="Scriptural-Ecclesiological" bridges_ccc=[359,361,501->381] required_by=[CreationOfManInBriefPredicates,body_entails_inBrief381,body_entails_creation_inBrief] rationale="Bridges the second Adam's saving assumption of human nature (359) and universal fraternal solidarity (361) with Rom 8:29 / Eph 1:3-6 (cf. 501) to establish the ecclesial adoption thesis of CCC 381 that Christ stands as firstborn among many brothers and sisters." -/
structure IP1262_Rom8FirstbornFraternityBridge
    (secondAdamAssumesRoleToSaveImage : Prop)
    (allHumanPersonsTrulyKindred : Prop)
    (christFirstbornAmongManySiblings : Prop) : Prop where
  kinshipAndRedemptiveExemplarToFirstborn :
    secondAdamAssumesRoleToSaveImage →
    allHumanPersonsTrulyKindred →
    christFirstbornAmongManySiblings

/-! @implicit_premise id=IP-1263 tradition="Conciliar-Anthropological" bridges_ccc=[369,371,372->383] required_by=[CreationOfManInBriefPredicates,body_entails_inBrief383,body_entails_creation_inBrief] rationale="Elevates equal personal dignity (369), non-solitary mutual creation (371), and reciprocal complementarity (372) to Gaudium et Spes 12 § 4's explicit ordinal primacy claim in CCC 383 designating man-woman partnership as the primordial form of interpersonal communion." -/
structure IP1263_GS12FirstCommunionPriorityBridge
    (equalPersonalDignity : Prop)
    (createdTogetherEachForOther : Prop)
    (complementaryCommunionNotHalfMade : Prop)
    (partnershipFirstFormOfCommunionGS12 : Prop) : Prop where
  complementarityToPrimordialCommunionPriority :
    equalPersonalDignity →
    createdTogetherEachForOther →
    complementaryCommunionNotHalfMade →
    partnershipFirstFormOfCommunionGS12

/-! @implicit_premise id=IP-1264 tradition="Patristic-Anthropological" bridges_ccc=[374,375,376,378,379->384] required_by=[CreationOfManInBriefPredicates,body_entails_inBrief384,body_entails_creation_inBrief] rationale="Synthesizes prelapsarian divine amity (374), active original holiness and justice (375..376), unburdened Edenic labor (378), and pre-fall scope (379) into CCC 384's causal conclusion attributing paradisal beatitude of man and woman directly to friendship with God." -/
structure IP1264_ParadiseHappinessFromFriendshipBridge
    (originalFriendshipAndHarmony : Prop)
    (originalLife : SupernaturalLife)
    (originalJusticeDimensionsConfirmed : Prop)
    (gardenWorkCollaboration : Prop)
    (lostByFirstSin : Prop)
    (happinessInParadiseFlowedFromFriendship : Prop) : Prop where
  originalJusticeToCausalEdenicBeatitude :
    originalFriendshipAndHarmony →
    originalLife.isActive = true →
    originalJusticeDimensionsConfirmed →
    gardenWorkCollaboration →
    lostByFirstSin →
    happinessInParadiseFlowedFromFriendship

/-!
### Non-Redundancy Countermodels (`IP-1260 .. IP-1264`)
Each theorem constructs an explicit witness satisfying every Body antecedent
while falsifying the bridged *In Brief* clause, proving non-redundancy.
-/

private def probeStewardshipAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object :=
      { objectLabel := "providentStewardship"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "careForCreation"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def probeOriginalLife : SupernaturalLife :=
  { grace :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

theorem ip1260_non_redundant :
    ∃ (pImg pCosm pStew tgtEPIV : Prop),
      pImg ∧ pCosm ∧ pStew ∧ ¬ tgtEPIV ∧
      ¬ IP1260_EPIVLiturgicalFatherStewardshipBridge
          pImg pCosm probeStewardshipAct pStew tgtEPIV := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.imagoServiceStewardshipToEPIVDoxology trivial trivial rfl trivial

theorem ip1261_non_redundant :
    ∃ (pLife pWord pAdam tgtPred : Prop),
      pLife ∧ pWord ∧ pAdam ∧ ¬ tgtPred ∧
      ¬ IP1261_PaulinePredestinationImageBridge pLife pWord pAdam tgtPred := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.adamTypologyToFilialPredestination trivial trivial trivial

theorem ip1262_non_redundant :
    ∃ (pSec pKin tgtFirst : Prop),
      pSec ∧ pKin ∧ ¬ tgtFirst ∧
      ¬ IP1262_Rom8FirstbornFraternityBridge pSec pKin tgtFirst := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.kinshipAndRedemptiveExemplarToFirstborn trivial trivial

theorem ip1263_non_redundant :
    ∃ (pEq pTog pComp tgtGS12 : Prop),
      pEq ∧ pTog ∧ pComp ∧ ¬ tgtGS12 ∧
      ¬ IP1263_GS12FirstCommunionPriorityBridge pEq pTog pComp tgtGS12 := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.complementarityToPrimordialCommunionPriority trivial trivial trivial

theorem ip1264_non_redundant :
    ∃ (pFr pJust pWork pLost tgtBeat : Prop),
      pFr ∧ pJust ∧ pWork ∧ pLost ∧ ¬ tgtBeat ∧
      ¬ IP1264_ParadiseHappinessFromFriendshipBridge
          pFr probeOriginalLife pJust pWork pLost tgtBeat := by
  refine ⟨True, True, True, True, False,
    trivial, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.originalJusticeToCausalEdenicBeatitude trivial rfl trivial trivial trivial

end FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
