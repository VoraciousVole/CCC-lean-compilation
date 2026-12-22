import FormalCCC.Kernel.Core
import FormalCCC.Kernel.SacramentsExt

/-!
Catalog of unstated liturgical-cultural and ecclesiological-apostolic bridge premises
(`IP-1740 .. IP-1742`, reserved block `1740..1759`) isolated during independent
adjudication of Cluster `P2_05_LiturgicalDiversity` (`CCC 1200..1206 -> 1207..1209`,
`inBriefBlock_37` / `B37`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare Lean
postulate) with a constructive non-redundancy countermodel theorem proving that omitting
the bridge leaves its summary target unprovable.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.LiturgicalDiversity

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1740 tradition="Liturgical-Cultural" bridges_ccc=[1202,1204,1205,1206->1207] required_by=[LiturgicalDiversityInBriefPredicates,body_entails_inBrief1207,body_entails_liturgicalDiversity_inBrief] rationale="Body paragraphs 1204-1206 affirm that liturgy takes expression within cultures without abolishing them while subordinating adaptation to received Tradition; summary 1207 adds the converse causal claim that Christian liturgy actively produces and molds human cultures." -/
structure IP1740_LiturgyGeneratesAndShapesCultureBridge
    (redeemsAndFulfillsCulture : Bool)
    (purifiesAuthenticCulturalRiches : Bool)
    (adaptationSubordinateToTradition : Bool)
    (liturgyGeneratesAndShapesCultures : Prop) : Prop where
  inculturatedWorshipToCultureFormation :
    redeemsAndFulfillsCulture = true →
    purifiesAuthenticCulturalRiches = true →
    adaptationSubordinateToTradition = true →
    liturgyGeneratesAndShapesCultures

/-! @implicit_premise id=IP-1741 tradition="Ecclesiological-Conciliar" bridges_ccc=[830,835,1200,1202,1203->1208] required_by=[LiturgicalDiversityInBriefPredicates,body_entails_inBrief1208,body_entails_liturgicalDiversity_inBrief] rationale="Body 1200-1203 establishes one Paschal mystery across diverse lawfully recognized rites and links catholicity to purifying cultural riches; summary 1208 adds the explicit signifying link (cf. CCC 830, 835) that legitimate plural rites visibly manifest catholicity because they signify and communicate the single mystery of Christ." -/
structure IP1741_PluralRitesManifestCatholicityBridge
    (distinctRecognizedRitesExist : Prop)
    (allCelebrateOneMystery : Prop)
    (signifiesAndCommunicatesChristMystery : Prop)
    (manifestsEcclesialCatholicity : Prop) : Prop where
  oneMysteryPluralRitesToCatholicitySign :
    distinctRecognizedRitesExist →
    allCelebrateOneMystery →
    signifiesAndCommunicatesChristMystery →
    manifestsEcclesialCatholicity

/-! @implicit_premise id=IP-1742 tradition="Ecclesiological-Apostolic" bridges_ccc=[861,1200,1206->1209] required_by=[LiturgicalDiversityInBriefPredicates,body_entails_inBrief1209,body_entails_liturgicalDiversity_inBrief] rationale="Body 1206 requires fidelity to common faith, Christ-given sacramental signs, and hierarchical communion without explicitly naming apostolic succession; summary 1209 specifies apostolic-Tradition reception and bridges hierarchical communion to apostolic succession (cf. CCC 861) as both sign and guarantee." -/
structure IP1742_ApostolicSuccessionGuaranteeBridge
    (fidelityToCommonFaith : Bool)
    (fidelityToChristGivenSigns : Bool)
    (fidelityToHierarchicalCommunion : Bool)
    (unityCriterionIsFaithAndSacramentCommunion : Prop)
    (signifiedByApostolicSuccession : Prop)
    (guaranteedByApostolicSuccession : Prop) : Prop where
  hierarchicalCommunionToApostolicSuccession :
    fidelityToCommonFaith = true →
    fidelityToChristGivenSigns = true →
    fidelityToHierarchicalCommunion = true →
    unityCriterionIsFaithAndSacramentCommunion →
    signifiedByApostolicSuccession ∧ guaranteedByApostolicSuccession

/-! ### Non-Redundancy Countermodels (`IP-1740 .. IP-1742`) -/

theorem ip1740_non_redundant :
    ∃ (tgtCultureGen : Prop),
      ¬ tgtCultureGen ∧
      ¬ IP1740_LiturgyGeneratesAndShapesCultureBridge true true true tgtCultureGen := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.inculturatedWorshipToCultureFormation rfl rfl rfl

theorem ip1741_non_redundant :
    ∃ (pDist pOne pSig tgtCath : Prop),
      pDist ∧ pOne ∧ pSig ∧ ¬ tgtCath ∧
      ¬ IP1741_PluralRitesManifestCatholicityBridge pDist pOne pSig tgtCath := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.oneMysteryPluralRitesToCatholicitySign trivial trivial trivial

theorem ip1742_non_redundant :
    ∃ (pComm tgtSig tgtGuar : Prop),
      pComm ∧ ¬ (tgtSig ∧ tgtGuar) ∧
      ¬ IP1742_ApostolicSuccessionGuaranteeBridge true true true pComm tgtSig tgtGuar := by
  refine ⟨True, False, False, trivial, (fun h => h.1), fun hbr => ?_⟩
  exact (hbr.hierarchicalCommunionToApostolicSuccession rfl rfl rfl trivial).1

end FormalCCC.ImplicitPremises.Pillar2.LiturgicalDiversity
