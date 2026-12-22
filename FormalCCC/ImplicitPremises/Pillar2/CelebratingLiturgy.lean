import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Sacramental

/-!
Catalog of unstated liturgical, conciliar, and cross-article bridge premises
discovered during independent verification and adjudication of `P2_04_CelebratingLiturgy`
(`CCC 1135..1199`, body `1136..1186` -> *In Brief* block `B36` `1187..1199`).

Reserved IP range: `IP-1720..IP-1739`.
Every entry (`IP-1720..IP-1728`) isolates a genuinely non-redundant premise
verified directly against `data/normalized/paragraphs.jsonl` and
`FormalCCC/Structure/Pillar2.lean`:
- `IP-1720`: Naming the apostles explicitly inside the heavenly assembly (`1138 -> 1187`).
- `IP-1721`: Explicit Nicaea II `latria` vs. `dulia`/`hyperdulia` icon split (`1159..1161, 2132 -> 1192`).
- `IP-1722`: Sunday as day of the Christian family and rest from work (`1166..1167, 2185 -> 1193`).
- `IP-1723`: *SC 106* foundation-and-kernel formula for Sunday (`1166..1167 -> 1193`).
- `IP-1724`: Liturgical year naming Ascension, Pentecost, and blessed hope (`1168, 1171 -> 1194`).
- `IP-1725`: Sanctoral memorials explicitly adding apostles and heavenly union (`1138, 1172..1173 -> 1195`).
- `IP-1726`: Liturgy of the Hours adding canticles, blessings, and Spirit-petition (`1174..1177 -> 1196`).
- `IP-1727`: Naming the heavenly Jerusalem explicitly over the Father's house (`1186 -> 1198`).
- `IP-1728`: Naming the Holy Trinity explicitly as addressee of church worship (`1181 -> 1199`).

Note: `CCC 1138` explicitly cites the Mother of God, so Mary's presence in `1187`
requires NO bridge premise (correcting `BlindA`).
-/

namespace FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1720 tradition="Biblical-Ecclesiological" bridges_ccc=[1138->1187] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1138 lists the twenty-four elders representing both covenants without explicitly naming the apostles; B36 summary 1187 enumerates the apostles distinctly alongside Mary and the saints." -/
structure IP1720_ApostlesInHeavenlyAssembly
    (eldersOfBothCovenants apostlesInHeavenlyLiturgy : Prop) : Prop where
  eldersIncludeNamedApostles :
    eldersOfBothCovenants → apostlesInHeavenlyLiturgy

/-! @implicit_premise id=IP-1721 tradition="Conciliar-NicaeaII" bridges_ccc=[1159,1161,2132->1192] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1159..1161 describe venerable icons of Christ, Mary, angels, and saints without explicitly stating latria adoration for Christ alone versus dulia veneration for creatures; B36 summary 1192 supplies this Nicaea II separation (cf. CCC 2132)." -/
structure IP1721_IconAdorationVenerationSplit
    (iconsOfChristAndSaintsVenerable
     christReceivesAdorationOnly
     creaturesReceiveVenerationOnly : Prop) : Prop where
  nicaeaIIHonorDistinction :
    iconsOfChristAndSaintsVenerable →
    christReceivesAdorationOnly ∧ creaturesReceiveVenerationOnly

/-! @implicit_premise id=IP-1722 tradition="Conciliar-Moral" bridges_ccc=[1166,1167,2185->1193] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1166..1167 establish Sunday as Resurrection day and primary Eucharistic assembly without mentioning domestic family observance or cessation of work; summary 1193 draws those elements from SC 106 and Third Commandment teaching." -/
structure IP1722_SundayChristianFamilyAndRest
    (sundayPreeminentAssembly
     sundayChristianFamilyDay
     sundayJoyAndRestFromWork : Prop) : Prop where
  assemblyEntailsFamilyAndRest :
    sundayPreeminentAssembly →
    sundayChristianFamilyDay ∧ sundayJoyAndRestFromWork

/-! @implicit_premise id=IP-1723 tradition="Liturgical-Conciliar" bridges_ccc=[1166,1167->1193] required_by=[CelebratingLiturgyInBriefPredicates] rationale="Body paragraphs 1166..1167 treat Sunday as the first and eighth day preceding the annual cycle section; summary 1193 supplies the explicit SC 106 formulation labeling Sunday the core structural basis of the whole year." -/
structure IP1723_SundayFoundationKernelFormula
    (sundayFirstAndEighthDay sundayFoundationAndKernel : Prop) : Prop where
  eighthDayGroundsAnnualKernel :
    sundayFirstAndEighthDay → sundayFoundationAndKernel

/-! @implicit_premise id=IP-1724 tradition="Liturgical-Conciliar" bridges_ccc=[1168,1171->1194] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1168 and 1171 mention the Easter Triduum plus Annunciation, Christmas, and Epiphany; summary 1194 cites SC 102 explicitly extending the span through Ascension, Pentecost, and eschatological hope of the Lord's return." -/
structure IP1724_LiturgicalYearAscensionPentecostHope
    (yearUnfoldsPaschalAndIncarnation
     liturgicalYearAscensionPentecostHope : Prop) : Prop where
  annualCycleSpansAscensionPentecostReturn :
    yearUnfoldsPaschalAndIncarnation → liturgicalYearAscensionPentecostHope

/-! @implicit_premise id=IP-1725 tradition="Liturgical-Ecclesiological" bridges_ccc=[1138,1172,1173->1195] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1172..1173 honor Mary, martyrs, and other saints during the annual cycle without explicitly naming the apostles or stating union with heaven's liturgy on fixed calendar days; summary 1195 bridges to 1138." -/
structure IP1725_SanctoralApostlesAndHeavenlyUnion
    (maryAndSaintsHonoredInCycle
     earthlySharesHeavenlyLiturgy
     sanctoralIncludesApostles
     sanctoralUnitedWithHeaven : Prop) : Prop where
  sanctoralExtendsToApostles :
    maryAndSaintsHonoredInCycle → sanctoralIncludesApostles
  sanctoralManifestsHeavenlyUnion :
    maryAndSaintsHonoredInCycle →
    earthlySharesHeavenlyLiturgy →
    sanctoralUnitedWithHeaven

/-! @implicit_premise id=IP-1726 tradition="Liturgical-Pneumatological" bridges_ccc=[1174,1177->1196] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1174..1177 cover psalms, Scripture readings, hymns, and litanies offered to the Father; summary 1196 adds canticles and blessings plus explicit petition for the Spirit's gift upon humanity." -/
structure IP1726_HoursCanticlesBlessingsSpiritGift
    (hoursPsalmsWordAndHymns
     hoursCanticlesAndBlessings
     hoursImploresSpiritOnWorld : Prop) : Prop where
  officeIncludesCanticlesAndBlessings :
    hoursPsalmsWordAndHymns → hoursCanticlesAndBlessings
  officeImploresSpiritGift :
    hoursPsalmsWordAndHymns → hoursImploresSpiritOnWorld

/-! @implicit_premise id=IP-1727 tradition="Eschatological-Biblical" bridges_ccc=[1186->1198] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1186 characterizes the church building as an eschatological figure of the Father's house; summary 1198 explicitly designates that destination as the holy city, the heavenly Jerusalem." -/
structure IP1727_HeavenlyJerusalemSymbolName
    (eschatologicalFathersHouse
     visibleChurchImageOfHeavenlyJerusalem : Prop) : Prop where
  fathersHouseIdentifiedAsJerusalem :
    eschatologicalFathersHouse → visibleChurchImageOfHeavenlyJerusalem

/-! @implicit_premise id=IP-1728 tradition="Trinitarian-Liturgical" bridges_ccc=[1181->1199] required_by=[CelebratingLiturgyInBriefPredicates] rationale="CCC 1181 names worship of the Son's presence inside the house of God without explicitly stating the Holy Trinity; summary 1199 frames public church worship explicitly as glory rendered to the Trinity." -/
structure IP1728_ChurchPublicWorshipToTrinity
    (houseOfGodSonPresenceWorshipped
     publicWorshipToGloryOfTrinity : Prop) : Prop where
  sonWorshipAddressesTriuneGod :
    houseOfGodSonPresenceWorshipped → publicWorshipToGloryOfTrinity

/--
Complete bundle of all 9 non-redundant implicit premises (`IP-1720..IP-1728`)
required to close every `B36` (`CCC 1187..1199`) entailment from the body slice
(`CCC 1136..1186`).
-/
structure CelebratingLiturgyImplicitPremiseBundle
    (eldersOfBothCovenants apostlesInHeavenlyLiturgy : Prop)
    (iconsOfChristAndSaintsVenerable
     christReceivesAdorationOnly
     creaturesReceiveVenerationOnly : Prop)
    (sundayPreeminentAssembly
     sundayChristianFamilyDay
     sundayJoyAndRestFromWork : Prop)
    (sundayFirstAndEighthDay sundayFoundationAndKernel : Prop)
    (yearUnfoldsPaschalAndIncarnation
     liturgicalYearAscensionPentecostHope : Prop)
    (maryAndSaintsHonoredInCycle
     earthlySharesHeavenlyLiturgy
     sanctoralIncludesApostles
     sanctoralUnitedWithHeaven : Prop)
    (hoursPsalmsWordAndHymns
     hoursCanticlesAndBlessings
     hoursImploresSpiritOnWorld : Prop)
    (eschatologicalFathersHouse
     visibleChurchImageOfHeavenlyJerusalem : Prop)
    (houseOfGodSonPresenceWorshipped
     publicWorshipToGloryOfTrinity : Prop) : Prop where
  ip1720 : IP1720_ApostlesInHeavenlyAssembly
    eldersOfBothCovenants apostlesInHeavenlyLiturgy
  ip1721 : IP1721_IconAdorationVenerationSplit
    iconsOfChristAndSaintsVenerable christReceivesAdorationOnly creaturesReceiveVenerationOnly
  ip1722 : IP1722_SundayChristianFamilyAndRest
    sundayPreeminentAssembly sundayChristianFamilyDay sundayJoyAndRestFromWork
  ip1723 : IP1723_SundayFoundationKernelFormula
    sundayFirstAndEighthDay sundayFoundationAndKernel
  ip1724 : IP1724_LiturgicalYearAscensionPentecostHope
    yearUnfoldsPaschalAndIncarnation liturgicalYearAscensionPentecostHope
  ip1725 : IP1725_SanctoralApostlesAndHeavenlyUnion
    maryAndSaintsHonoredInCycle earthlySharesHeavenlyLiturgy
    sanctoralIncludesApostles sanctoralUnitedWithHeaven
  ip1726 : IP1726_HoursCanticlesBlessingsSpiritGift
    hoursPsalmsWordAndHymns hoursCanticlesAndBlessings hoursImploresSpiritOnWorld
  ip1727 : IP1727_HeavenlyJerusalemSymbolName
    eschatologicalFathersHouse visibleChurchImageOfHeavenlyJerusalem
  ip1728 : IP1728_ChurchPublicWorshipToTrinity
    houseOfGodSonPresenceWorshipped publicWorshipToGloryOfTrinity

end FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
