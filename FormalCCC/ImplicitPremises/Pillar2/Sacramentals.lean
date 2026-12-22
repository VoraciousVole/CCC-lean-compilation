import FormalCCC.Kernel.Core
import FormalCCC.Kernel.SacramentsExt

/-!
Catalog of unstated terminological, moral-liturgical, and pastoral-cultural bridge premises
(`IP-1920 .. IP-1922`, reserved block `1920..1939`) isolated during independent
adjudication of Cluster `P2_14_Sacramentals` (`CCC 1667..1676 -> 1677..1679`,
`inBriefBlock_45` / `B45`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare Lean
postulate) with a constructive non-redundancy countermodel theorem proving that omitting
the bridge leaves its summary target unprovable.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.Sacramentals

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1920 tradition="Sacramental-Terminology" bridges_ccc=[1667,1670->1677] required_by=[SacramentalsInBriefPredicates,body_entails_inBrief1677,body_entails_sacramentals_inBrief] rationale="Body 1667 describes sacramentals as disposing recipients toward the chief sacramental effect; summary 1677 paraphrases that readiness as preparation to receive the fruit of the sacraments, linking disposition to fruitful reception." -/
structure IP1920_ChiefEffectToSacramentalFruitBridge
    (disposesToChiefSacramentalEffect : Bool)
    (preparesForSacraments : Bool)
    (preparesForFruitOfSacraments : Prop) : Prop where
  chiefEffectDispositionYieldsFruitReadiness :
    disposesToChiefSacramentalEffect = true →
    preparesForSacraments = true →
    preparesForFruitOfSacraments

/-! @implicit_premise id=IP-1921 tradition="Liturgical-Moral" bridges_ccc=[1670,1671->1678] required_by=[SacramentalsInBriefPredicates,body_entails_inBrief1678,body_entails_sacramentals_inBrief] rationale="Body 1670 directs proper material usage toward sanctification and praise while 1671 unites praise with petition for divine gifts; summary 1678 adds the evangelical norm that ecclesial intercession aims at using divine gifts in line with the Gospel ethos." -/
structure IP1921_PraiseAndUseToGospelSpiritBridge
    (directsMaterialUseToPraise : Bool)
    (petitionsDivineGifts : Bool)
    (reliesOnChurchIntercession : Bool)
    (intercedesForGospelAlignedUse : Prop) : Prop where
  materialPraiseAndPetitionToGospelEthos :
    directsMaterialUseToPraise = true →
    petitionsDivineGifts = true →
    reliesOnChurchIntercession = true →
    intercedesForGospelAlignedUse

/-! @implicit_premise id=IP-1922 tradition="Pastoral-Cultural" bridges_ccc=[1674,1675,1676->1679] required_by=[SacramentalsInBriefPredicates,body_entails_inBrief1679,body_entails_sacramentals_inBrief] rationale="Body 1676 frames popular piety as Christian wisdom subject to episcopal discernment and needed purification; summary 1679 adds explicit multi-cultural rootedness and links discernment and evangelical instinct directly to fostering criteria." -/
structure IP1922_WisdomToCulturallyRootedPietyBridge
    (purifiedWhenNeeded : Bool)
    (subjectToEpiscopalDiscernment : Bool)
    (sustainsChristianHumanism : Bool)
    (anchor1676Present : Prop)
    (clarifiedInLightOfFaith : Prop)
    (fosteredAsCulturallyRootedWisdom : Prop) : Prop where
  discernmentAndHumanismToCulturalFostering :
    purifiedWhenNeeded = true →
    subjectToEpiscopalDiscernment = true →
    sustainsChristianHumanism = true →
    anchor1676Present →
    clarifiedInLightOfFaith ∧ fosteredAsCulturallyRootedWisdom

/-! ### Non-Redundancy Countermodels (`IP-1920 .. IP-1922`) -/

theorem ip1920_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP1920_ChiefEffectToSacramentalFruitBridge true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.chiefEffectDispositionYieldsFruitReadiness rfl rfl

theorem ip1921_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP1921_PraiseAndUseToGospelSpiritBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.materialPraiseAndPetitionToGospelEthos rfl rfl rfl

theorem ip1922_non_redundant :
    ∃ (pAnchor tgtClar tgtFost : Prop),
      pAnchor ∧ ¬ (tgtClar ∧ tgtFost) ∧
      ¬ IP1922_WisdomToCulturallyRootedPietyBridge true true true pAnchor tgtClar tgtFost := by
  refine ⟨True, False, False, trivial, (fun h => h.1), fun hbr => ?_⟩
  exact (hbr.discernmentAndHumanismToCulturalFostering rfl rfl rfl trivial).1

end FormalCCC.ImplicitPremises.Pillar2.Sacramentals
