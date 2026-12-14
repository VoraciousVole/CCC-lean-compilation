import FormalCCC.ImplicitPremises.Trinity
import FormalCCC.ImplicitPremises.Baptism
import FormalCCC.ImplicitPremises.MoralityOfHumanActs
import FormalCCC.ImplicitPremises.Pillar1.Prologue
import FormalCCC.ImplicitPremises.Pillar1.CapacityForGod
import FormalCCC.ImplicitPremises.Pillar1.RevelationOfGod
import FormalCCC.ImplicitPremises.Pillar1.TransmissionOfRevelation
import FormalCCC.ImplicitPremises.Pillar1.SacredScripture
import FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith
import FormalCCC.ImplicitPremises.Pillar1.CreedsIntro
import FormalCCC.ImplicitPremises.Pillar1.BelieveInOneGod
import FormalCCC.ImplicitPremises.Pillar1.GodTheAlmighty
import FormalCCC.ImplicitPremises.Pillar1.CreatorAndProvidence
import FormalCCC.ImplicitPremises.Pillar1.HeavenAndEarth
import FormalCCC.ImplicitPremises.Pillar1.CreationOfMan
import FormalCCC.ImplicitPremises.Pillar1.TheFall_OriginalSin
import FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles
import FormalCCC.ImplicitPremises.Pillar1.Incarnation_SonOfGod
import FormalCCC.ImplicitPremises.Pillar1.VirginBirth
import FormalCCC.ImplicitPremises.Pillar1.MysteriesOfChristsLife
import FormalCCC.ImplicitPremises.Pillar1.JesusAndIsrael
import FormalCCC.ImplicitPremises.Pillar1.CrucifixionAndBurial
import FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
import FormalCCC.ImplicitPremises.Pillar1.AscensionAndJudgment
import FormalCCC.ImplicitPremises.Pillar1.HolySpirit
import FormalCCC.ImplicitPremises.Pillar1.ChurchInGodsPlan
import FormalCCC.ImplicitPremises.Pillar1.ChurchBodyAndTemple
import FormalCCC.ImplicitPremises.Pillar1.FourMarksOfChurch
import FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated
import FormalCCC.ImplicitPremises.Pillar1.CommunionOfSaints
import FormalCCC.ImplicitPremises.Pillar1.MaryMotherOfChurch
import FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins
import FormalCCC.ImplicitPremises.Pillar1.ResurrectionOfTheDead
import FormalCCC.ImplicitPremises.Pillar1.LifeEverlastingAndAmen

/-!
Top-level import hub for cataloged implicit Scholastic, Patristic, canonical,
and philosophical background bridge premises (`FormalCCC.ImplicitPremises`).
Re-exports:
- `Trinity`: `IP-001 .. IP-010` (Pilot 1: `CCC 41..43`, `232..267`)
- `Baptism`: `IP-020 .. IP-036` (Pilot 2: `CCC 1213..1284`)
- `MoralityOfHumanActs`: `IP-040 .. IP-048` (Pilot 3: `CCC 1749..1761`)
- `Pillar1.Prologue`: `IP-1020 .. IP-1021` (`CCC 1..25`)
- `Pillar1.CapacityForGod`: `IP-1040 .. IP-1046` (`CCC 26..49`)
- `Pillar1.RevelationOfGod`: `IP-1060 .. IP-1066` (`CCC 50..73`)
- `Pillar1.TransmissionOfRevelation`: `IP-1080 .. IP-1083` (`CCC 74..100`)
- `Pillar1.SacredScripture`: `IP-1100 .. IP-1106` (`CCC 101..141`)
- `Pillar1.ResponseOfFaith`: `IP-1120 .. IP-1127` (`CCC 142..184`)
- `Pillar1.CreedsIntro`: `IP-1140 .. IP-1141` (`CCC 185..198`)
- `Pillar1.BelieveInOneGod`: `IP-1160 .. IP-1163` (`CCC 199..231`)
- `Pillar1.GodTheAlmighty`: `IP-1200 .. IP-1204` (`CCC 268..278`)
- `Pillar1.CreatorAndProvidence`: `IP-1220 .. IP-1228` (`CCC 279..324`)
- `Pillar1.HeavenAndEarth`: `IP-1240 .. IP-1244` (`CCC 325..354`)
- `Pillar1.CreationOfMan`: `IP-1260 .. IP-1264` (`CCC 355..384`)
- `Pillar1.TheFall_OriginalSin`: `IP-1280 .. IP-1286` (`CCC 385..421`)
- `Pillar1.JesusChristTitles`: `IP-1300 .. IP-1305` (`CCC 422..455`)
- `Pillar1.Incarnation_SonOfGod`: `IP-1320 .. IP-1323` (`CCC 456..483`)
- `Pillar1.VirginBirth`: `IP-1340 .. IP-1344` (`CCC 484..511`)
- `Pillar1.MysteriesOfChristsLife`: `IP-1360 .. IP-1366` (`CCC 512..570`)
- `Pillar1.JesusAndIsrael`: `IP-1380 .. IP-1383` (`CCC 571..594`)
- `Pillar1.CrucifixionAndBurial`: `IP-1400 .. IP-1405` (`CCC 595..630`)
- `Pillar1.DescentAndResurrection`: `IP-1420 .. IP-1425` (`CCC 631..658`)
- `Pillar1.AscensionAndJudgment`: `IP-1440 .. IP-1445` (`CCC 659..682`)
- `Pillar1.HolySpirit`: `IP-1460 .. IP-1465` (`CCC 683..747`)
- `Pillar1.ChurchInGodsPlan`: `IP-1480 .. IP-1483` (`CCC 748..780`)
- `Pillar1.ChurchBodyAndTemple`: `IP-1500 .. IP-1507` (`CCC 781..810`)
- `Pillar1.FourMarksOfChurch`: `IP-1520 .. IP-1523` (`CCC 811..870`)
- `Pillar1.HierarchyLaityConsecrated`: `IP-1540 .. IP-1547` (`CCC 871..945`)
- `Pillar1.CommunionOfSaints`: `IP-1560 .. IP-1563` (`CCC 946..962`)
- `Pillar1.MaryMotherOfChurch`: `IP-1580 .. IP-1582` (`CCC 963..975`)
- `Pillar1.ForgivenessOfSins`: `IP-1600 .. IP-1603` (`CCC 976..987`)
- `Pillar1.ResurrectionOfTheDead`: `IP-1620 .. IP-1624` (`CCC 988..1019`)
- `Pillar1.LifeEverlastingAndAmen`: `IP-1640 .. IP-1648` (`CCC 1020..1065`)
-/
