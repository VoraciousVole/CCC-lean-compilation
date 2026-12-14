import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt

/-!
Catalog of unstated Incarnational, Patristic, Conciliar, Anthropological,
and Paschal-Soteriological implicit bridge premises (`IP-1620 .. IP-1624`,
reserved block `1620..1639`) isolated during independent adjudication of
Cluster `P1_31_ResurrectionOfTheDead` (`CCC 988..1014 -> 1015..1019`,
`inBriefBlock_32` / `B32`).

`InBrief1016` is entailed directly with zero external bridges. Every uncovered
bridge premise across `1015, 1017..1019` is formalized as an explicit `Prop`-valued
`structure` (never a bare Lean postulate) and paired with a constructive Lean
countermodel proving strict non-redundancy.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1620 tradition="Christological-Incarnational" bridges_ccc=[456,990,992->1015] required_by=[ResurrectionOfTheDeadInBriefPredicates,body_entails_inBrief1015,body_entails_resurrection_inBrief] rationale="Cross-cluster Incarnational premise (cf. CCC 456..461): links Creator-of-flesh faith (992), bodily goodness (990), and HypostaticUnion corporeal assumption to InBrief1015's explicit confession that the Eternal Word became flesh specifically to redeem bodily flesh." -/
structure IP1620_WordMadeFleshRedemptionOfFleshBridge
    (union : HypostaticUnion)
    (creatorOfWholeManAndFlesh : Prop)
    (wordMadeFleshToRedeemFlesh : Prop) : Prop where
  incarnationalFleshAssumptionToRedemption :
    union.natureOwner union.humanNature = union.trinity.son →
    union.humanSpec.trueCorporealFlesh = true →
    union.humanSpec.composition.bodyIsGood = true →
    creatorOfWholeManAndFlesh →
    wordMadeFleshToRedeemFlesh

/-! @implicit_premise id=IP-1621 tradition="Patristic-Soteriological" bridges_ccc=[988,990,992->1015] required_by=[ResurrectionOfTheDeadInBriefPredicates,body_entails_inBrief1015,body_entails_resurrection_inBrief] rationale="Patristic synthesis (Tertullian, De res. 8, 2): bridges fleshly creation (990, 992) and Incarnational redemption of flesh (IP-1620) to InBrief1015's explicit claim that bodily flesh is salvation's hinge and resurrection fulfills both creation and redemption." -/
structure IP1621_TertullianCaroSalutisCardoBridge
    (humanNature : CompositeHumanNature)
    (wordMadeFleshToRedeemFlesh : Prop)
    (tertullianCaroSalutisCardoFulfillment : Prop) : Prop where
  creationAndRedemptionToTertullianHinge :
    humanNature.bodyIsGood = true →
    humanNature.bodyReunitedAtResurrection = true →
    wordMadeFleshToRedeemFlesh →
    tertullianCaroSalutisCardoFulfillment

/-! @implicit_premise id=IP-1622 tradition="Conciliar-Scriptural" bridges_ccc=[990,999->1017] required_by=[ResurrectionOfTheDeadInBriefPredicates,body_entails_inBrief1017,body_entails_resurrection_inBrief] rationale="Elevates CCC 999's Lateran IV DS 801 identity and 1 Cor 15 seed analogy to InBrief1017's explicit Council of Lyons II (DS 854) attestation of presently possessed flesh and tomb-sowing corruptibility imagery (1 Cor 15:42-44)." -/
structure IP1622_LyonsIIDS854NumericalFleshAndTombBridge
    (humanNature : CompositeHumanNature)
    (ownBorneBodyRaisedImperishable : Prop)
    (lyonsIIDS854ThisFleshAndTombCorruptible : Prop) : Prop where
  lateranIdentityToLyonsIIDS854AndTomb :
    humanNature.bodyReunitedAtResurrection = true →
    ownBorneBodyRaisedImperishable →
    lyonsIIDS854ThisFleshAndTombCorruptible

/-! @implicit_premise id=IP-1623 tradition="Conciliar-Anthropological" bridges_ccc=[376,401,404,1008->1018] required_by=[ResurrectionOfTheDeadInBriefPredicates,body_entails_inBrief1018,body_entails_resurrection_inBrief] rationale="Cross-article identification (cf. CCC 376, 401, 404; Trent DS 1511; GS 18): maps CCC 1008's general mention of primal human sin and pre-lapsarian immunity specifically onto the contracted state of OriginalSinTransmission in InBrief1018." -/
structure IP1623_AdamicOriginalSinDeathAttributionBridge
    (originalSin : OriginalSinTransmission)
    (godDestinedImmunityPriorToSin : Prop)
    (bodilyDeathAttributedToOriginalSin : Prop) : Prop where
  primalSinImmunityLossToOriginalSin :
    originalSin.isCanonical = true →
    originalSin.sinMode = .contractedOriginalState →
    godDestinedImmunityPriorToSin →
    bodilyDeathAttributedToOriginalSin

/-! @implicit_premise id=IP-1624 tradition="Paschal-Soteriological" bridges_ccc=[605,616,1008,1009,1010->1019] required_by=[ResurrectionOfTheDeadInBriefPredicates,body_entails_inBrief1019,body_entails_resurrection_inBrief] rationale="Cross-cluster Paschal bridge (cf. CCC 605, 616): upgrades Christ's obedient death submission (1009) and death's enemy status (1008) into InBrief1019's explicit pro-nobis suffering, accomplished victory over death, and universal opening of salvation to all." -/
structure IP1624_PaschalDeathConquestAndUniversalSalvationBridge
    (christFreedom : HumanFreedom)
    (obedientDeathTransformsCurse : Prop)
    (deathConqueredAndSalvationOpenedForAll : Prop) : Prop where
  obedientSubmissionToUniversalVictory :
    christFreedom.isAuthenticExercise = true →
    christFreedom.cooperatingWithGrace = true →
    obedientDeathTransformsCurse →
    deathConqueredAndSalvationOpenedForAll

/-! ### Non-Redundancy Countermodels (`IP-1620 .. IP-1624`) -/

private def probeTrinity : TrinitarianOntology where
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
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun h => absurd heq h⟩
    · exact ⟨Or.inr heq, fun h => h⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def probeHuman : CompositeHumanNature where
  creatureProfile :=
    { label := "ProbeMortalHumanity"
      isFinite := true
      isComposite := true
      isTemporal := true
      isSexDifferentiated := true
      isFallible := true }
  hasMaterialBody := true
  hasSpiritualSoul := true
  soulIsFormOfBody := true
  formsSingleHumanNature := true
  soulOrigin := .immediateCreationByGod
  soulIsImmortal := true
  bodyReunitedAtResurrection := true
  spiritOrderedToSupernaturalEnd := true
  noDualityInSoul := true
  bodyIsGood := true

private def probeUnion : HypostaticUnion where
  trinity := probeTrinity
  divineSpec :=
    { creator := { label := "ProbeWordCreator", isInfinite := true, isSimple := true, isEternal := true }
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition :=
        { probeHuman with
          creatureProfile :=
            { label := "ProbeLogosHumanity"
              isFinite := true
              isComposite := true
              isTemporal := true
              isSexDifferentiated := true
              isFallible := false } }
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
    · left; rfl
    · right; rfl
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

private def probeOriginalSin : OriginalSinTransmission where
  humanNature := probeHuman
  adamReceivedHolinessForAllNature := true
  transmittedByPropagation := true
  deprivedOfOriginalHolinessAndJustice := true
  sinMode := .contractedOriginalState
  analogicalSenseOfSin := true
  createdNatureRemainsGood := true
  freedomWoundedNotAnnihilated := true

private def probeFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

theorem ip1620_non_redundant :
    ∃ (pCreator tgtRedeem : Prop),
      pCreator ∧ ¬ tgtRedeem ∧
      ¬ IP1620_WordMadeFleshRedemptionOfFleshBridge probeUnion pCreator tgtRedeem := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.incarnationalFleshAssumptionToRedemption rfl rfl rfl trivial

theorem ip1621_non_redundant :
    ∃ (pRedeem tgtTert : Prop),
      pRedeem ∧ ¬ tgtTert ∧
      ¬ IP1621_TertullianCaroSalutisCardoBridge probeHuman pRedeem tgtTert := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.creationAndRedemptionToTertullianHinge rfl rfl trivial

theorem ip1622_non_redundant :
    ∃ (pLateran tgtLyons : Prop),
      pLateran ∧ ¬ tgtLyons ∧
      ¬ IP1622_LyonsIIDS854NumericalFleshAndTombBridge probeHuman pLateran tgtLyons := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.lateranIdentityToLyonsIIDS854AndTomb rfl trivial

theorem ip1623_non_redundant :
    ∃ (pImm tgtOrig : Prop),
      pImm ∧ ¬ tgtOrig ∧
      ¬ IP1623_AdamicOriginalSinDeathAttributionBridge probeOriginalSin pImm tgtOrig := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.primalSinImmunityLossToOriginalSin rfl rfl trivial

theorem ip1624_non_redundant :
    ∃ (pObed tgtUniv : Prop),
      pObed ∧ ¬ tgtUniv ∧
      ¬ IP1624_PaschalDeathConquestAndUniversalSalvationBridge probeFreedom pObed tgtUniv := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.obedientSubmissionToUniversalVictory rfl rfl trivial

end FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead
