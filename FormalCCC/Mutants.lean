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
-/
