import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt

/-!
Catalog of unstated Scholastic, liturgical, pneumatological, and Pauline bridge premises
discovered during dual-blind adjudication of Cluster `P2_03_PaschalMysteryInSacraments`
(body `CCC 1113..1130` -> *In Brief* block `B35`: `CCC 1131..1134`).

Every entry (`IP-1700` .. `IP-1704`) isolates a genuinely non-redundant premise needed
to close a specific *In Brief* entailment without theological smoothing:
- `IP-1700` (`1131`): Visible liturgical rites signify and make present each proper grace.
- `IP-1701` (`1133`): Holy Spirit prepares well-disposed hearts through the Word and faith.
- `IP-1702` (`1134`): Filial union framed as personal life for God in Christ Jesus.
- `IP-1703` (`1134`): Ecclesial communion and Body-building framed as growth in charity.
- `IP-1704` (`1134`): Evangelizing mission framed as ecclesial mission of witness.

`CCC 1132` entails directly from `CCC 1119..1120` with zero implicit bridge premises.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1700 tradition="Sacramental-Liturgical" bridges_ccc=[1115,1123,1127,1129->1131] required_by=[PaschalMysteryInBriefPredicates,body_entails_inBrief1131,body_entails_paschalMystery_inBrief] rationale="Body clauses describe earthly visibility passing into mysteries (1115), instructive words and objects (1123), efficacious communication (1127), and proper grace (1129); summary 1131 compresses these into visible rites making present each proper grace (cf. SC 59, DS 1606)." -/
structure IP1700_VisibleRitesMakePresentProperGrace
    (visibleActsPassIntoMysteries : Prop)
    (signsInstructByWordsAndObjects : Prop)
    (confersSignifiedGraceWhenWorthy : Prop)
    (properGracePerSacrament : Prop)
    (visibleRitesMakePresentProperGraces : Prop) : Prop where
  visibleSignEconomyMakesPresentProperGrace :
    visibleActsPassIntoMysteries →
    signsInstructByWordsAndObjects →
    confersSignifiedGraceWhenWorthy →
    properGracePerSacrament →
    visibleRitesMakePresentProperGraces

/-! @implicit_premise id=IP-1701 tradition="Pneumatological-Liturgical" bridges_ccc=[1116,1122,1127,1129->1133] required_by=[PaschalMysteryInBriefPredicates,body_entails_inBrief1133,body_entails_paschalMystery_inBrief] rationale="Body 1122 assigns sacramental preparation to proclaimed Word and assenting faith while 1116, 1127, and 1129 locate Spirit activity within rites; summary 1133 explicitly attributes prior preparation of well-disposed hearts through Word and faith to the Holy Spirit." -/
structure IP1701_SpiritPreparesHeartsViaWordAndFaith
    (actionsOfHolySpiritInChurch : Prop)
    (wordAndFaithPrepareSacraments : Prop)
    (spiritTransformsIntoDivineLife : Prop)
    (spiritPreparesByWordInDisposedHearts : Prop) : Prop where
  spiritPreparesPriorToReception :
    actionsOfHolySpiritInChurch →
    wordAndFaithPrepareSacraments →
    spiritTransformsIntoDivineLife →
    spiritPreparesByWordInDisposedHearts

/-! @implicit_premise id=IP-1702 tradition="Pauline-Soteriological" bridges_ccc=[1129->1134] required_by=[PaschalMysteryInBriefPredicates,body_entails_inBrief1134,body_entails_paschalMystery_inBrief] rationale="Body 1129 designates filial adoption and living union with the Son as sacramental fruit; summary 1134 characterizes this personal fruit using Pauline Rom 6:11 phrasing as life for God in Christ Jesus." -/
structure IP1702_FilialUnionAsPersonalLifeForGod
    (Person : Type)
    (adoptionMakesPartakerOfDivineNature : Prop)
    (hasSanctifyingGrace : Person → Prop)
    (personalFruitLifeForGodInChrist : Prop)
    (personLivesForGodInChrist : Person → Prop) : Prop where
  adoptionGroundsPersonalLifeForGod :
    adoptionMakesPartakerOfDivineNature → personalFruitLifeForGodInChrist
  graceYieldsPersonalLifeForGod :
    ∀ p : Person, hasSanctifyingGrace p → personLivesForGodInChrist p

/-! @implicit_premise id=IP-1703 tradition="Ecclesiological-Augustinian" bridges_ccc=[1118,1123->1134] required_by=[PaschalMysteryInBriefPredicates,body_entails_inBrief1134,body_entails_paschalMystery_inBrief] rationale="Body 1118 links sacraments to communion with divine love and 1123 names building up the Body of Christ; summary 1134 specifies this ecclesial fruit as a concrete increase in charity." -/
structure IP1703_EcclesialCommunionYieldsCharityIncrease
    (sacramentsMakeChurchByCommunion : Prop)
    (purposeBuildsUpBody : Prop)
    (ecclesialFruitIncreaseInCharity : Prop) : Prop where
  communionAndBodyBuildingIncreaseCharity :
    sacramentsMakeChurchByCommunion →
    purposeBuildsUpBody →
    ecclesialFruitIncreaseInCharity

/-! @implicit_premise id=IP-1704 tradition="Missiological-Ecclesial" bridges_ccc=[1118,1122->1134] required_by=[PaschalMysteryInBriefPredicates,body_entails_inBrief1134,body_entails_paschalMystery_inBrief] rationale="Body 1122 locates sacramental ministry inside the evangelizing mandate and 1118 stresses ecclesial communion; summary 1134 summarizes this outward ecclesial fruit as a mission of witness." -/
structure IP1704_EvangelizationYieldsMissionOfWitness
    (missionToBaptizeInsideEvangelization : Prop)
    (sacramentsMakeChurchByCommunion : Prop)
    (ecclesialFruitMissionOfWitness : Prop) : Prop where
  evangelizationCommunionGroundsWitness :
    missionToBaptizeInsideEvangelization →
    sacramentsMakeChurchByCommunion →
    ecclesialFruitMissionOfWitness

/--
Bundled catalog of all five non-redundant implicit bridge premises (`IP-1700` .. `IP-1704`)
required to close `B35` (`CCC 1131..1134`) from body paragraphs `CCC 1113..1130`.
-/
structure PaschalMysteryImplicitPremiseBundle
    (Person : Type)
    (visibleActsPassIntoMysteries : Prop)
    (signsInstructByWordsAndObjects : Prop)
    (confersSignifiedGraceWhenWorthy : Prop)
    (properGracePerSacrament : Prop)
    (visibleRitesMakePresentProperGraces : Prop)
    (actionsOfHolySpiritInChurch : Prop)
    (wordAndFaithPrepareSacraments : Prop)
    (spiritTransformsIntoDivineLife : Prop)
    (spiritPreparesByWordInDisposedHearts : Prop)
    (adoptionMakesPartakerOfDivineNature : Prop)
    (hasSanctifyingGrace : Person → Prop)
    (personalFruitLifeForGodInChrist : Prop)
    (personLivesForGodInChrist : Person → Prop)
    (sacramentsMakeChurchByCommunion : Prop)
    (purposeBuildsUpBody : Prop)
    (ecclesialFruitIncreaseInCharity : Prop)
    (missionToBaptizeInsideEvangelization : Prop)
    (ecclesialFruitMissionOfWitness : Prop) : Prop where
  ip1700 : IP1700_VisibleRitesMakePresentProperGrace
    visibleActsPassIntoMysteries signsInstructByWordsAndObjects
    confersSignifiedGraceWhenWorthy properGracePerSacrament
    visibleRitesMakePresentProperGraces
  ip1701 : IP1701_SpiritPreparesHeartsViaWordAndFaith
    actionsOfHolySpiritInChurch wordAndFaithPrepareSacraments
    spiritTransformsIntoDivineLife spiritPreparesByWordInDisposedHearts
  ip1702 : IP1702_FilialUnionAsPersonalLifeForGod
    Person adoptionMakesPartakerOfDivineNature hasSanctifyingGrace
    personalFruitLifeForGodInChrist personLivesForGodInChrist
  ip1703 : IP1703_EcclesialCommunionYieldsCharityIncrease
    sacramentsMakeChurchByCommunion purposeBuildsUpBody ecclesialFruitIncreaseInCharity
  ip1704 : IP1704_EvangelizationYieldsMissionOfWitness
    missionToBaptizeInsideEvangelization sacramentsMakeChurchByCommunion
    ecclesialFruitMissionOfWitness

end FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments
