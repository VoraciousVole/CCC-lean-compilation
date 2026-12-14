import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt

/-!
Catalog of unstated Mariological-Scriptural, Ecclesial-Pauline, and Patristic-Magisterial
implicit bridge premises (`IP-1580 .. IP-1582`, reserved block `1580..1599`) uncovered
during independent adjudication of Cluster `P1_29_MaryMotherOfChurch`
(`CCC 963..972 -> 973..975`, `inBriefBlock_30`).

`InBrief974` requires zero external bridges and is derived directly from `CCC 963, 966`.
Every uncovered bridge premise for `973` and `975` is formalized as an explicit `Prop`-valued
`structure` (never a bare Lean postulate) paired with a constructive non-redundancy witness.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1580 tradition="Mariological-Scriptural" bridges_ccc=[494,964,968,969->973] required_by=[MaryMotherOfChurchInBriefPredicates,body_entails_inBrief973,body_entails_maryMotherOfChurch_inBrief] rationale="Cross-cluster link to Lk 1:38 (CCC 494): synthesizes Mary's conception-to-Calvary union (964), singular saving cooperation (968), and Annunciation assent (969) into CCC 973's explicit fiat terminology collaborating already with Christ's entire redemptive mission." -/
structure IP1580_AnnunciationFiatWholeWorkCollaborationBridge
    (marianFreedom : HumanFreedom)
    (inseparableUnionFromConceptionToCross : Prop)
    (uninterruptedMotherhoodFromConsent : Prop)
    (annunciationFiatCollaboratesWithWholeWork : Prop) : Prop where
  annunciationAssentToFiatWholeWork :
    marianFreedom.isAuthenticExercise = true →
    marianFreedom.cooperatingWithGrace = true →
    inseparableUnionFromConceptionToCross →
    uninterruptedMotherhoodFromConsent →
    annunciationFiatCollaboratesWithWholeWork

/-! @implicit_premise id=IP-1581 tradition="Ecclesial-Pauline" bridges_ccc=[792,963,969->973] required_by=[MaryMotherOfChurchInBriefPredicates,body_entails_inBrief973,body_entails_maryMotherOfChurch_inBrief] rationale="Extends Mary's maternal relation toward Christ's members (963) and uninterrupted grace-order motherhood (969) via Mystical Body headship (cf. CCC 792) to CCC 973's universal spatial quantifier asserting her maternity wherever Christ acts as Savior and Head." -/
structure IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
    (ecclesial : EcclesialCommunion)
    (motherOfMembersTitle : Prop)
    (motherInOrderOfGrace : Prop)
    (motherWhereverChristIsSaviorAndHead : Prop) : Prop where
  ecclesialHeadshipToUniversalMaternity :
    ecclesial.isCanonical = true →
    ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true →
    motherOfMembersTitle →
    motherInOrderOfGrace →
    motherWhereverChristIsSaviorAndHead

/-! @implicit_premise id=IP-1582 tradition="Patristic-Magisterial" bridges_ccc=[411,511,726,963,969->975] required_by=[MaryMotherOfChurchInBriefPredicates,body_entails_inBrief975,body_entails_maryMotherOfChurch_inBrief] rationale="Cross-cluster patristic-magisterial bridge (cf. CCC 411, 511, 726): supplies the Irenaean new-Eve typology absent from CCC 963..972 and joins Theotokos, Mother of the Church (963), and heavenly intercession (969) to Paul VI's Credo of the People of God § 15." -/
structure IP1582_CPG15NewEveCredalConfessionBridge
    (theotokosTitle : Prop)
    (motherOfChurchTitle : Prop)
    (heavenlyIntercessionActive : Prop)
    (cpg15NewEveCredalConfession : Prop) : Prop where
  titlesAndIntercessionToCPG15NewEve :
    theotokosTitle →
    motherOfChurchTitle →
    heavenlyIntercessionActive →
    cpg15NewEveCredalConfession

/-! ### Non-Redundancy Countermodels (`IP-1580 .. IP-1582`) -/

private def probeMarianFreedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

private def probeMarianEcclesial : EcclesialCommunion where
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

theorem ip1580_non_redundant :
    ∃ (pUnion pCon tgtFiat : Prop),
      pUnion ∧ pCon ∧ ¬ tgtFiat ∧
      ¬ IP1580_AnnunciationFiatWholeWorkCollaborationBridge
          probeMarianFreedom pUnion pCon tgtFiat := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.annunciationAssentToFiatWholeWork rfl rfl trivial trivial

theorem ip1581_non_redundant :
    ∃ (pMem pGrace tgtUniv : Prop),
      pMem ∧ pGrace ∧ ¬ tgtUniv ∧
      ¬ IP1581_UniversalSaviorHeadMysticalMotherhoodBridge
          probeMarianEcclesial pMem pGrace tgtUniv := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.ecclesialHeadshipToUniversalMaternity rfl rfl trivial trivial

theorem ip1582_non_redundant :
    ∃ (pTheo pMoC pInt tgtCPG : Prop),
      pTheo ∧ pMoC ∧ pInt ∧ ¬ tgtCPG ∧
      ¬ IP1582_CPG15NewEveCredalConfessionBridge pTheo pMoC pInt tgtCPG := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.titlesAndIntercessionToCPG15NewEve trivial trivial trivial

end FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch
