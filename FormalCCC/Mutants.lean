import FormalCCC.Mutants.Pillar1.Trinity
import FormalCCC.Mutants.Pillar2.Baptism
import FormalCCC.Mutants.Pillar3.MoralityOfHumanActs
import FormalCCC.Mutants.Pillar1.Prologue
import FormalCCC.Mutants.Pillar1.CapacityForGod
import FormalCCC.Mutants.Pillar1.RevelationOfGod
import FormalCCC.Mutants.Pillar1.TransmissionOfRevelation
import FormalCCC.Mutants.Pillar1.SacredScripture
import FormalCCC.Mutants.Pillar1.ResponseOfFaith
import FormalCCC.Mutants.Pillar1.CreedsIntro
import FormalCCC.Mutants.Pillar1.BelieveInOneGod
import FormalCCC.Mutants.Pillar1.GodTheAlmighty
import FormalCCC.Mutants.Pillar1.CreatorAndProvidence
import FormalCCC.Mutants.Pillar1.HeavenAndEarth
import FormalCCC.Mutants.Pillar1.CreationOfMan
import FormalCCC.Mutants.Pillar1.TheFall_OriginalSin
import FormalCCC.Mutants.Pillar1.JesusChristTitles
import FormalCCC.Mutants.Pillar1.Incarnation_SonOfGod
import FormalCCC.Mutants.Pillar1.VirginBirth
import FormalCCC.Mutants.Pillar1.MysteriesOfChristsLife
import FormalCCC.Mutants.Pillar1.JesusAndIsrael
import FormalCCC.Mutants.Pillar1.CrucifixionAndBurial
import FormalCCC.Mutants.Pillar1.DescentAndResurrection
import FormalCCC.Mutants.Pillar1.AscensionAndJudgment
import FormalCCC.Mutants.Pillar1.HolySpirit
import FormalCCC.Mutants.Pillar1.ChurchInGodsPlan
import FormalCCC.Mutants.Pillar1.ChurchBodyAndTemple
import FormalCCC.Mutants.Pillar1.FourMarksOfChurch
import FormalCCC.Mutants.Pillar1.HierarchyLaityConsecrated
import FormalCCC.Mutants.Pillar1.CommunionOfSaints
import FormalCCC.Mutants.Pillar1.MaryMotherOfChurch
import FormalCCC.Mutants.Pillar1.ForgivenessOfSins
import FormalCCC.Mutants.Pillar1.ResurrectionOfTheDead
import FormalCCC.Mutants.Pillar1.LifeEverlastingAndAmen
import FormalCCC.Mutants.Pillar2.LiturgyIntro
import FormalCCC.Mutants.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.Mutants.Pillar2.PaschalMysteryInSacraments
import FormalCCC.Mutants.Pillar2.CelebratingLiturgy
import FormalCCC.Mutants.Pillar2.LiturgicalDiversity
import FormalCCC.Mutants.Pillar2.SevenSacramentsIntro
import FormalCCC.Mutants.Pillar2.SacramentOfConfirmation
import FormalCCC.Mutants.Pillar2.SacramentOfEucharist
import FormalCCC.Mutants.Pillar2.PenanceAndReconciliation
import FormalCCC.Mutants.Pillar2.AnointingOfTheSick
import FormalCCC.Mutants.Pillar2.HolyOrders
import FormalCCC.Mutants.Pillar2.Matrimony
import FormalCCC.Mutants.Pillar2.Sacramentals
import FormalCCC.Mutants.Pillar3.ImageOfGod
import FormalCCC.Mutants.Pillar3.VocationToBeatitude
import FormalCCC.Mutants.Pillar3.MansFreedom
import FormalCCC.Mutants.Pillar3.MoralityOfPassions
import FormalCCC.Mutants.Pillar3.MoralConscience
import FormalCCC.Mutants.Pillar3.TheVirtues
import FormalCCC.Mutants.Pillar3.Sin
import FormalCCC.Mutants.Pillar3.PersonAndSociety
import FormalCCC.Mutants.Pillar3.ParticipationSocialLife
import FormalCCC.Mutants.Pillar3.SocialJustice
import FormalCCC.Mutants.Pillar3.MoralLaw
import FormalCCC.Mutants.Pillar3.GraceAndJustification
import FormalCCC.Mutants.Pillar3.ChurchMotherAndTeacher
import FormalCCC.Mutants.Pillar3.TenCommandmentsOverview
import FormalCCC.Mutants.Pillar3.FirstCommandment
import FormalCCC.Mutants.Pillar3.SecondCommandment
import FormalCCC.Mutants.Pillar3.ThirdCommandment
import FormalCCC.Mutants.Pillar3.FourthCommandment
import FormalCCC.Mutants.Pillar3.FifthCommandment
import FormalCCC.Mutants.Pillar3.SixthCommandment
import FormalCCC.Mutants.Pillar3.SeventhCommandment
import FormalCCC.Mutants.Pillar3.EighthCommandment
import FormalCCC.Mutants.Pillar3.NinthCommandment
import FormalCCC.Mutants.Pillar3.TenthCommandment
import FormalCCC.Mutants.Pillar4.RevelationOfPrayer_OT
import FormalCCC.Mutants.Pillar4.WellspringsOfPrayer
import FormalCCC.Mutants.Pillar4.TheWayOfPrayer
import FormalCCC.Mutants.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.Mutants.Pillar4.OurFatherInHeaven
import FormalCCC.Mutants.Pillar4.SevenPetitionsAndDoxology

/-!
Top-level import hub for adversarial heresy-mutant refutations (`FormalCCC.Mutants`).
Re-exports:
- `Pillar1.Trinity`: Pilot 1 (`MUT-001 .. MUT-009`, Trinitarian & analogical-predication mutants)
- `Pillar2.Baptism`: Pilot 2 (`MUT-020 .. MUT-028`, sacramental & baptismal-character mutants)
- `Pillar3.MoralityOfHumanActs`: Pilot 3 (`MUT-040 .. MUT-044`, moral-act & culpability mutants)
- `Pillar1.Prologue`: `M3.1-W1A` (`MUT-1020 .. MUT-1023`, Prologue mutants)
- `Pillar1.CapacityForGod`: `M3.1-W1A` (`MUT-1040 .. MUT-1044`, natural knowledge & analogy mutants)
- `Pillar1.RevelationOfGod`: `M3.1-W1A` (`MUT-1060 .. MUT-1064`, salvation-history & closure mutants)
- `Pillar1.TransmissionOfRevelation`: `M3.1-W1A` (`MUT-1080 .. MUT-1084`, Tradition & Magisterium mutants)
- `Pillar1.SacredScripture`: `M3.1-W1A` (`MUT-1100 .. MUT-1104`, inspiration & canon mutants)
- `Pillar1.ResponseOfFaith`: `M3.1-W1A` (`MUT-1120 .. MUT-1124`, grace, freedom & creed mutants)
- `Pillar1.CreedsIntro`: `M3.1-W1B` (`MUT-1140 .. MUT-1143`, baptismal formula & creedal unity mutants)
- `Pillar1.BelieveInOneGod`: `M3.1-W1B` (`MUT-1160 .. MUT-1164`, polytheism, univocity & idolatry mutants)
- `Pillar1.GodTheAlmighty`: `M3.1-W1B` (`MUT-1200 .. MUT-1203`, voluntarism & Manichaean limitation mutants)
- `Pillar1.CreatorAndProvidence`: `M3.1-W1B` (`MUT-1220 .. MUT-1225`, dualism, pantheism, occasionalism & ex-nihilo mutants)
- `Pillar1.HeavenAndEarth`: `M3.1-W1B` (`MUT-1240 .. MUT-1244`, Gnostic dualism, corporeal-angel & ecological tyranny mutants)
- `Pillar1.CreationOfMan`: `M3.1-W1B` (`MUT-1260 .. MUT-1264`, body-soul dualism, traducianism & domination mutants)
- `Pillar1.TheFall_OriginalSin`: `M3.1-W1B` (`MUT-1280 .. MUT-1285`, Pelagianism, total depravity & original-sin mutants)
- `Pillar1.JesusChristTitles`: `M3.1-W1C` (`MUT-1300 .. MUT-1304`, Arian, adoptionist, totalitarian & one-element collapse mutants)
- `Pillar1.Incarnation_SonOfGod`: `M3.1-W1C` (`MUT-1320 .. MUT-1325`, Nestorian, Monophysite, Docetic, Monothelite, Arian & collapse mutants)
- `Pillar1.VirginBirth`: `M3.1-W1C` (`MUT-1340 .. MUT-1344`, Adoptionist, perpetual-virginity, Immaculate Conception & ecclesial-archetype mutants)
- `Pillar1.MysteriesOfChristsLife`: `M3.1-W1C` (`MUT-1360 .. MUT-1364`, Docetic, Pelagian, Donatist, deontic-inversion & collapse mutants)
- `Pillar1.JesusAndIsrael`: `M3.1-W1C` (`MUT-1380 .. MUT-1384`, Marcionite, antinomian, Temple-replacement & Sanhedrin distortion mutants)
- `Pillar1.CrucifixionAndBurial`: `M3.1-W1C` (`MUT-1400 .. MUT-1404`, collective-deicide, fatalist, Monothelite, Donatist/Nestorian tomb & collapse mutants)
- `Pillar1.DescentAndResurrection`: `M3.1-W1C` (`MUT-1420 .. MUT-1424`, Sheol, empty-tomb, Docetic-subjectivist, Trinitarian-split & collapse mutants)
- `Pillar1.AscensionAndJudgment`: `M3.1-W1C` (`MUT-1440 .. MUT-1444`, priestly-mediation, Kingdom, immanentized-utopia, Last-Judgment & collapse mutants)
- `Pillar1.HolySpirit`: `M3.1-W1D` (`MUT-1460 .. MUT-1464`, Pneumatomachian, Filioque, Donatist, Pelagian & collapse mutants)
- `Pillar1.ChurchInGodsPlan`: `M3.1-W1D` (`MUT-1480 .. MUT-1484`, univocity, Manichaean, anti-subsistit, Donatist & collapse mutants)
- `Pillar1.ChurchBodyAndTemple`: `M3.1-W1D` (`MUT-1500 .. MUT-1504`, Donatist, pantheistic, deontic, covenantal & collapse mutants)
- `Pillar1.FourMarksOfChurch`: `M3.1-W1D` (`MUT-1520 .. MUT-1524`, Modalist, Donatist, rigorism/relativism, apostolic & collapse mutants)
- `Pillar1.HierarchyLaityConsecrated`: `M3.1-W1D` (`MUT-1540 .. MUT-1544`, hierarchy, magisterial, laity/conscience, consecrated-life & collapse mutants)
- `Pillar1.CommunionOfSaints`: `M3.1-W1D` (`MUT-1560 .. MUT-1564`, spiritual-goods, suffrages, intercession, dualist & collapse mutants)
- `Pillar1.MaryMotherOfChurch`: `M3.1-W1D` (`MUT-1580 .. MUT-1584`, Theotokos, Marian-mediation, Assumption, adoration & collapse mutants)
- `Pillar1.ForgivenessOfSins`: `M3.1-W1D` (`MUT-1600 .. MUT-1604`, Spirit-divorce, Donatist, Novatian, deontic & collapse mutants)
- `Pillar1.ResurrectionOfTheDead`: `M3.1-W1D` (`MUT-1620 .. MUT-1624`, Gnostic flesh-denial, reincarnation, numerical-identity, Donatist & collapse mutants)
- `Pillar1.LifeEverlastingAndAmen`: `M3.1-W1D` (`MUT-1640 .. MUT-1644`, soul-sleep, universalism, Purgatory, pantheist & collapse mutants)
- `Pillar2.LiturgyIntro`: `M3.2-W2A` (`MUT-1660 .. MUT-1664, MUT-1679`, liturgical intro mutants)
- `Pillar2.LiturgyWorkOfTrinity`: `M3.2-W2A` (`MUT-1680 .. MUT-1689, MUT-1699`, Trinitarian liturgy & blessing polarity mutants)
- `Pillar2.PaschalMysteryInSacraments`: `M3.2-W2A` (`MUT-1700 .. MUT-1709, MUT-1719`, ex opere operato, character & stewardship mutants)
- `Pillar2.CelebratingLiturgy`: `M3.2-W2A` (`MUT-1720 .. MUT-1726, MUT-1739`, celebrating liturgy & sacred images mutants)
- `Pillar2.LiturgicalDiversity`: `M3.2-W2A` (`MUT-1740 .. MUT-1744, MUT-1759`, liturgical diversity & adaptation mutants)
- `Pillar2.SevenSacramentsIntro`: `M3.2-W2A` (`MUT-1760 .. MUT-1764, MUT-1779`, seven-sacrament partition & teleology mutants)
- `Pillar2.SacramentOfConfirmation`: `M3.2-W2A` (`MUT-1800 .. MUT-1806, MUT-1819`, Confirmation rite, minister & character mutants)
- `Pillar2.SacramentOfEucharist`: `M3.2-W2B` (`MUT-1820 .. MUT-1829, MUT-1839`, Real Presence, consecration, grace & intercommunion mutants)
- `Pillar2.PenanceAndReconciliation`: `M3.2-W2B` (`MUT-1840 .. MUT-1849, MUT-1859`, faculty, seal, contrition, general absolution & indulgence mutants)
- `Pillar2.AnointingOfTheSick`: `M3.2-W2B` (`MUT-1860 .. MUT-1867, MUT-1879`, minister, oil blessing, site & healing/forgiveness mutants)
- `Pillar2.HolyOrders`: `M3.2-W2B` (`MUT-1880 .. MUT-1889, MUT-1899`, episcopal ordination, character, sex, celibacy & priesthood mutants)
- `Pillar2.Matrimony`: `M3.2-W2B` (`MUT-1900 .. MUT-1909, MUT-1919`, consent, Eastern/Latin minister, indissolubility & union mutants)
- `Pillar2.Sacramentals`: `M3.2-W2B` (`MUT-1920 .. MUT-1928, MUT-1939`, ex opere operato, consecration, exorcism & piety mutants)
- `Pillar3.ImageOfGod`: `M3.3-W3A` (`MUT-1980 .. MUT-1988`, imago Dei, soul immortality, dignity & original-sin mutants)
- `Pillar3.VocationToBeatitude`: `M3.3-W3A` (`MUT-2000 .. MUT-2009`, beatitude teleology, idolatry, grace & Decalogue mutants)
- `Pillar3.MansFreedom`: `M3.3-W3A` (`MUT-2020 .. MUT-2029`, license, determinism, double-effect & imputability mutants)
- `Pillar3.MoralityOfPassions`: `M3.3-W3A` (`MUT-2060 .. MUT-2067`, Stoic apatheia, sentimentalism & passion-order mutants)
- `Pillar3.MoralConscience`: `M3.3-W3A` (`MUT-2080 .. MUT-2089`, relativism, coercion, proportionalism & ignorance mutants)
- `Pillar3.TheVirtues`: `M3.3-W3A` (`MUT-2100 .. MUT-2109`, Pelagianism, Stoicism, dead faith, hope & charity mutants)
- `Pillar3.Sin`: `M3.3-W3A` (`MUT-2120 .. MUT-2129`, laxism, rigorism, Manichaeism, mercy & social-sin mutants)
- `Pillar3.PersonAndSociety`: `M3.3-W3B` (`MUT-2140 .. MUT-2149`, individualism, collectivism, subsidiarity & reform mutants)
- `Pillar3.ParticipationSocialLife`: `M3.3-W3B` (`MUT-2160 .. MUT-2169`, authority, unjust-statute, common-good & tyranny mutants)
- `Pillar3.SocialJustice`: `M3.3-W3B` (`MUT-2180 .. MUT-2193`, equal-dignity, discrimination, solidarity & property mutants)
- `Pillar3.MoralLaw`: `M3.3-W3B` (`MUT-2200 .. MUT-2210`, positivism, relativism, Old/New Law & proportionalism mutants)
- `Pillar3.GraceAndJustification`: `M3.3-W3B` (`MUT-2220 .. MUT-2229`, Pelagianism, Semi-Pelagianism, forensic-only & merit mutants)
- `Pillar3.ChurchMotherAndTeacher`: `M3.3-W3B` (`MUT-2240 .. MUT-2247`, Magisterium, infallibility, precepts & antinomianism mutants)
- `Pillar3.TenCommandmentsOverview`: `M3.3-W3C` (`MUT-2260 .. MUT-2271`, Decalogue unity, covenant, gravity & B60 bridge mutants)
- `Pillar3.FirstCommandment`: `M3.3-W3C` (`MUT-2280 .. MUT-2291`, idolatry, superstition, simony, atheism & icon mutants)
- `Pillar3.SecondCommandment`: `M3.3-W3C` (`MUT-2300 .. MUT-2311`, blasphemy, perjury, baptismal-naming & character mutants)
- `Pillar3.ThirdCommandment`: `M3.3-W3C` (`MUT-2320 .. MUT-2331`, Sunday Eucharist, Mass gravity, excuse & rest mutants)
- `Pillar3.FourthCommandment`: `M3.3-W3C` (`MUT-2340 .. MUT-2353`, family, subsidiarity, unjust-law, vocation & resistance mutants)
- `Pillar3.FifthCommandment`: `M3.3-W3D` (`MUT-2360 .. MUT-2375`, homicide, defense, 2018 `CCC 2267` death penalty, abortion, euthanasia, torture & war mutants)
- `Pillar3.SixthCommandment`: `M3.3-W3D` (`MUT-2380 .. MUT-2393`, chastity, lust, masturbation, rape, contraception & marriage mutants)
- `Pillar3.SeventhCommandment`: `M3.3-W3D` (`MUT-2400 .. MUT-2413`, property, theft, restitution, wages, restored `CCC 2436` social security & justice mutants)
- `Pillar3.EighthCommandment`: `M3.3-W3D` (`MUT-2420 .. MUT-2433`, lying, seal, reparation, slander, martyrdom & media mutants)
- `Pillar3.NinthCommandment`: `M3.3-W3D` (`MUT-2440 .. MUT-2452`, concupiscence, purity of heart, modesty & battle mutants)
- `Pillar3.TenthCommandment`: `M3.3-W3D` (`MUT-2460 .. MUT-2473`, avarice, envy, law-grace, detachment & desire mutants)
- `Pillar4.RevelationOfPrayer_OT`: `M3.4-W4A` (`MUT-2480 .. MUT-2489`, prayer mediation, humility, heart & ecclesial mutants)
- `Pillar4.WellspringsOfPrayer`: `M3.4-W4A` (`MUT-2540 .. MUT-2549`, wellsprings, liturgy, Scripture, Tradition & virtue mutants)
- `Pillar4.TheWayOfPrayer`: `M3.4-W4A` (`MUT-2560 .. MUT-2571`, Trinitarian way, Holy Name, plurality & Marian mediation mutants)
- `Pillar4.BattleOfPrayer_HourOfJesus`: `M3.4-W4A` (`MUT-2620 .. MUT-2633`, combat, acedia, quietism, presumption & unceasing prayer mutants)
- `Pillar4.OurFatherInHeaven`: `M3.4-W4A` (`MUT-2660 .. MUT-2672`, divine paternity, Trinity, spatialized heaven & ownership mutants)
- `Pillar4.SevenPetitionsAndDoxology`: `M3.4-W4A` (`MUT-2680 .. MUT-2693`, petition priority, daily bread, forgiveness, temptation, evil & Amen mutants)
-/
