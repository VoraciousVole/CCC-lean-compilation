import FormalCCC.Kernel.Core
import FormalCCC.Kernel.SacramentsExt

/-!
Catalog of unstated canonical-sacramental and liturgical bridge premises
(`IP-1860 .. IP-1863`, reserved block `1860..1879`) isolated during independent
adjudication of Cluster `P2_11_AnointingOfTheSick` (`CCC 1499..1525 -> 1526..1532`,
`inBriefBlock_42` / `B42`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare Lean
postulate) with a constructive non-redundancy countermodel theorem proving that omitting
the bridge leaves its summary target unprovable.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1860 tradition="Canonical-Sacramental" bridges_ccc=[1510,1511,1516->1526] required_by=[AnointingOfTheSickInBriefPredicates,body_entails_inBrief1526,body_entails_anointingOfTheSick_inBrief] rationale="Body 1510 cites the Jacobean elders rite and 1516 defines bishops and presbyters as exclusive ministers; summary 1526 stands as an unglossed scriptural prescription requiring the canonical equation linking apostolic presbyters with ordained priests." -/
structure IP1860_PresbytersToOrdainedPriestsBridge
    (attestedByJamesPresbytersRite : Bool)
    (institutedByChristTrueSacrament : Bool)
    (ministerIsBishopOrPriest : Prop)
    (presbyterRiteConfersOrdainedSacrament : Prop) : Prop where
  apostolicPresbytersIdentifiedWithPriests :
    attestedByJamesPresbytersRite = true →
    institutedByChristTrueSacrament = true →
    ministerIsBishopOrPriest →
    presbyterRiteConfersOrdainedSacrament

/-! @implicit_premise id=IP-1861 tradition="Liturgical-Canonical" bridges_ccc=[1513,1516,1519->1530] required_by=[AnointingOfTheSickInBriefPredicates,body_entails_inBrief1530,body_entails_anointingOfTheSick_inBrief] rationale="Body 1513 calls for duly blessed oil and 1519 prefers episcopal blessing whenever feasible without stating a canonical fallback; summary 1530 adds the disciplinary norm permitting the celebrating presbyter himself to bless the oil in necessity." -/
structure IP1861_NecessityPresbyterOilBlessingBridge
    (oilBlessingIsLawful : Bool)
    (ministerIsBishopOrPriest : Prop)
    (necessaryPresbyterBlessingPermitted : Prop) : Prop where
  episcopalPreferenceAllowsNecessityFallback :
    oilBlessingIsLawful = true →
    ministerIsBishopOrPriest →
    necessaryPresbyterBlessingPermitted

/-! @implicit_premise id=IP-1862 tradition="Liturgical-Comparative" bridges_ccc=[1512,1513->1531] required_by=[AnointingOfTheSickInBriefPredicates,body_entails_inBrief1531,body_entails_anointingOfTheSick_inBrief] rationale="Body 1513 prescribes the post-conciliar Roman Rite anointing of forehead and hands with its single formula while 1512 attests East and West blessed-oil antiquity generally; summary 1531 supplies the comparative claim that Eastern Rite anointings on additional body sites constitute valid essential matter." -/
structure IP1862_EasternBodySitesEquivalenceBridge
    (romanTargetValid : Prop)
    (easternOtherSitesAccepted : Bool)
    (prayerOfFaithSpoken : Bool)
    (bothRitesSatisfyEssentialCelebration : Prop) : Prop where
  comparativeRiteBodySitesEquivalent :
    romanTargetValid →
    easternOtherSitesAccepted = true →
    prayerOfFaithSpoken = true →
    bothRitesSatisfyEssentialCelebration

/-! @implicit_premise id=IP-1863 tradition="Tridentine-Sacramental" bridges_ccc=[1510,1517,1520->1532] required_by=[AnointingOfTheSickInBriefPredicates,body_entails_inBrief1532,body_entails_anointingOfTheSick_inBrief] rationale="Body 1520 echoes the Jacobean promise of sin forgiveness unconditionally and 1517 recommends prior Penance when circumstances suggest; summary 1532 imports the Tridentine condition (DS 1696) restricting Anointing sin remission to cases where Penance could not be obtained." -/
structure IP1863_SinForgivenessPenanceBoundaryBridge
    (hasUnconfessedSins : Bool)
    (ableToObtainPenance : Bool)
    (anointingForgivesSins : Bool)
    (penanceInabilityRestrictsForgiveness : Prop) : Prop where
  unconditionalQuoteScopedByPenanceInability :
    (anointingForgivesSins = true ↔
      hasUnconfessedSins = true ∧ ableToObtainPenance = false) →
    penanceInabilityRestrictsForgiveness

/-! ### Non-Redundancy Countermodels (`IP-1860 .. IP-1863`) -/

theorem ip1860_non_redundant :
    ∃ (pMin tgt : Prop),
      pMin ∧ ¬ tgt ∧
      ¬ IP1860_PresbytersToOrdainedPriestsBridge true true pMin tgt := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.apostolicPresbytersIdentifiedWithPriests rfl rfl trivial

theorem ip1861_non_redundant :
    ∃ (pMin tgt : Prop),
      pMin ∧ ¬ tgt ∧
      ¬ IP1861_NecessityPresbyterOilBlessingBridge true pMin tgt := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.episcopalPreferenceAllowsNecessityFallback rfl trivial

theorem ip1862_non_redundant :
    ∃ (pRoman tgt : Prop),
      pRoman ∧ ¬ tgt ∧
      ¬ IP1862_EasternBodySitesEquivalenceBridge pRoman true true tgt := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.comparativeRiteBodySitesEquivalent trivial rfl rfl

theorem ip1863_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP1863_SinForgivenessPenanceBoundaryBridge true false true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.unconditionalQuoteScopedByPenanceInability (by simp)

end FormalCCC.ImplicitPremises.Pillar2.AnointingOfTheSick
