import FormalCCC.Adjudicated.Pillar1.Trinity
import FormalCCC.Adjudicated.Pillar2.Baptism
import FormalCCC.Adjudicated.Pillar3.MoralityOfHumanActs
import FormalCCC.Adjudicated.Pillar1.Prologue
import FormalCCC.Adjudicated.Pillar1.CapacityForGod
import FormalCCC.Adjudicated.Pillar1.RevelationOfGod
import FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation
import FormalCCC.Adjudicated.Pillar1.SacredScripture
import FormalCCC.Adjudicated.Pillar1.ResponseOfFaith
import FormalCCC.Adjudicated.Pillar1.CreedsIntro
import FormalCCC.Adjudicated.Pillar1.BelieveInOneGod
import FormalCCC.Adjudicated.Pillar1.GodTheAlmighty
import FormalCCC.Adjudicated.Pillar1.CreatorAndProvidence
import FormalCCC.Adjudicated.Pillar1.HeavenAndEarth
import FormalCCC.Adjudicated.Pillar1.CreationOfMan
import FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin
import FormalCCC.Adjudicated.Pillar1.JesusChristTitles
import FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod
import FormalCCC.Adjudicated.Pillar1.VirginBirth
import FormalCCC.Adjudicated.Pillar1.MysteriesOfChristsLife
import FormalCCC.Adjudicated.Pillar1.JesusAndIsrael
import FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial
import FormalCCC.Adjudicated.Pillar1.DescentAndResurrection
import FormalCCC.Adjudicated.Pillar1.AscensionAndJudgment
import FormalCCC.Adjudicated.Pillar1.HolySpirit
import FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan
import FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple
import FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch
import FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated
import FormalCCC.Adjudicated.Pillar1.CommunionOfSaints
import FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch
import FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins
import FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead
import FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen
import FormalCCC.Adjudicated.Pillar2.LiturgyIntro
import FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
import FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy
import FormalCCC.Adjudicated.Pillar2.LiturgicalDiversity
import FormalCCC.Adjudicated.Pillar2.SevenSacramentsIntro
import FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation
import FormalCCC.Adjudicated.Pillar2.SacramentOfEucharist
import FormalCCC.Adjudicated.Pillar2.PenanceAndReconciliation
import FormalCCC.Adjudicated.Pillar2.AnointingOfTheSick
import FormalCCC.Adjudicated.Pillar2.HolyOrders
import FormalCCC.Adjudicated.Pillar2.Matrimony
import FormalCCC.Adjudicated.Pillar2.Sacramentals
import FormalCCC.Adjudicated.Pillar3.ImageOfGod
import FormalCCC.Adjudicated.Pillar3.VocationToBeatitude
import FormalCCC.Adjudicated.Pillar3.MansFreedom
import FormalCCC.Adjudicated.Pillar3.MoralityOfPassions
import FormalCCC.Adjudicated.Pillar3.MoralConscience
import FormalCCC.Adjudicated.Pillar3.TheVirtues
import FormalCCC.Adjudicated.Pillar3.Sin
import FormalCCC.Adjudicated.Pillar3.PersonAndSociety
import FormalCCC.Adjudicated.Pillar3.ParticipationSocialLife
import FormalCCC.Adjudicated.Pillar3.SocialJustice
import FormalCCC.Adjudicated.Pillar3.MoralLaw
import FormalCCC.Adjudicated.Pillar3.GraceAndJustification
import FormalCCC.Adjudicated.Pillar3.ChurchMotherAndTeacher
import FormalCCC.Adjudicated.Pillar3.TenCommandmentsOverview
import FormalCCC.Adjudicated.Pillar3.FirstCommandment
import FormalCCC.Adjudicated.Pillar3.SecondCommandment
import FormalCCC.Adjudicated.Pillar3.ThirdCommandment
import FormalCCC.Adjudicated.Pillar3.FourthCommandment
import FormalCCC.Adjudicated.Pillar3.FifthCommandment
import FormalCCC.Adjudicated.Pillar3.SixthCommandment
import FormalCCC.Adjudicated.Pillar3.SeventhCommandment
import FormalCCC.Adjudicated.Pillar3.EighthCommandment
import FormalCCC.Adjudicated.Pillar3.NinthCommandment
import FormalCCC.Adjudicated.Pillar3.TenthCommandment
import FormalCCC.Adjudicated.Pillar4.RevelationOfPrayer_OT
import FormalCCC.Adjudicated.Pillar4.WellspringsOfPrayer
import FormalCCC.Adjudicated.Pillar4.TheWayOfPrayer
import FormalCCC.Adjudicated.Pillar4.BattleOfPrayer_HourOfJesus
import FormalCCC.Adjudicated.Pillar4.OurFatherInHeaven
import FormalCCC.Adjudicated.Pillar4.SevenPetitionsAndDoxology

/-!
Top-level import hub for adjudicated canonical formalizations (`FormalCCC.Adjudicated`).
Re-exports:
- `Pillar1.Trinity`: Pilot 1 (`R1_ONTOLOGY`, `CCC 41..43`, `232..267`, *In Brief* `B07`)
- `Pillar2.Baptism`: Pilot 2 (`R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1213..1284`, *In Brief* `B38`)
- `Pillar3.MoralityOfHumanActs`: Pilot 3 (`R3_DEONTIC`, `CCC 1749..1761`, *In Brief* `B49`)
- `Pillar1.Prologue`: `M3.1-W1A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1..25`)
- `Pillar1.CapacityForGod`: `M3.1-W1A` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 26..49`, *In Brief* `B01`)
- `Pillar1.RevelationOfGod`: `M3.1-W1A` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 50..73`, *In Brief* `B02`)
- `Pillar1.TransmissionOfRevelation`: `M3.1-W1A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 74..100`, *In Brief* `B03`)
- `Pillar1.SacredScripture`: `M3.1-W1A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 101..141`, *In Brief* `B04`)
- `Pillar1.ResponseOfFaith`: `M3.1-W1A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 142..184`, *In Brief* `B05`)
- `Pillar1.CreedsIntro`: `M3.1-W1B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 185..198`)
- `Pillar1.BelieveInOneGod`: `M3.1-W1B` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 199..231`, *In Brief* `B06`)
- `Pillar1.GodTheAlmighty`: `M3.1-W1B` (`R1_ONTOLOGY`, `CCC 268..278`, *In Brief* `B08`)
- `Pillar1.CreatorAndProvidence`: `M3.1-W1B` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 279..324`, *In Brief* `B09`)
- `Pillar1.HeavenAndEarth`: `M3.1-W1B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 325..354`, *In Brief* `B10`)
- `Pillar1.CreationOfMan`: `M3.1-W1B` (`R1_ONTOLOGY` / `R3_DEONTIC`, `CCC 355..384`, *In Brief* `B11`)
- `Pillar1.TheFall_OriginalSin`: `M3.1-W1B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC`, `CCC 385..421`, *In Brief* `B12`)
- `Pillar1.JesusChristTitles`: `M3.1-W1C` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 422..455`, *In Brief* `B13`)
- `Pillar1.Incarnation_SonOfGod`: `M3.1-W1C` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 456..483`, *In Brief* `B14`)
- `Pillar1.VirginBirth`: `M3.1-W1C` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 484..511`, *In Brief* `B15`)
- `Pillar1.MysteriesOfChristsLife`: `M3.1-W1C` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 512..570`, *In Brief* `B16`)
- `Pillar1.JesusAndIsrael`: `M3.1-W1C` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 571..594`, *In Brief* `B17`)
- `Pillar1.CrucifixionAndBurial`: `M3.1-W1C` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 595..630`, *In Brief* `B18` / `B19`)
- `Pillar1.DescentAndResurrection`: `M3.1-W1C` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 631..658`, *In Brief* `B20` / `B21`)
- `Pillar1.AscensionAndJudgment`: `M3.1-W1C` (`R1_ONTOLOGY`, `CCC 659..682`, *In Brief* `B22` / `B23`)
- `Pillar1.HolySpirit`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 683..747`, *In Brief* `B24`)
- `Pillar1.ChurchInGodsPlan`: `M3.1-W1D` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 748..780`, *In Brief* `B25`)
- `Pillar1.ChurchBodyAndTemple`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC`, `CCC 781..810`, *In Brief* `B26`)
- `Pillar1.FourMarksOfChurch`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 811..870`, *In Brief* `B27`)
- `Pillar1.HierarchyLaityConsecrated`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 871..945`, *In Brief* `B28`)
- `Pillar1.CommunionOfSaints`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 946..962`, *In Brief* `B29`)
- `Pillar1.MaryMotherOfChurch`: `M3.1-W1D` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 963..975`, *In Brief* `B30`)
- `Pillar1.ForgivenessOfSins`: `M3.1-W1D` (`R2_SACRAMENTAL`, `CCC 976..987`, *In Brief* `B31`)
- `Pillar1.ResurrectionOfTheDead`: `M3.1-W1D` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 988..1019`, *In Brief* `B32`)
- `Pillar1.LifeEverlastingAndAmen`: `M3.1-W1D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1020..1065`, *In Brief* `B33` / Creedal *Amen*)
- `Pillar2.LiturgyIntro`: `M3.2-W2A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1066..1076`)
- `Pillar2.LiturgyWorkOfTrinity`: `M3.2-W2A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1077..1112`, *In Brief* `B34`)
- `Pillar2.PaschalMysteryInSacraments`: `M3.2-W2A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL`, `CCC 1113..1134`, *In Brief* `B35`)
- `Pillar2.CelebratingLiturgy`: `M3.2-W2A` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1135..1199`, *In Brief* `B36`)
- `Pillar2.LiturgicalDiversity`: `M3.2-W2A` (`R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1200..1209`, *In Brief* `B37`)
- `Pillar2.SevenSacramentsIntro`: `M3.2-W2A` (`R2_SACRAMENTAL`, `CCC 1210..1212`)
- `Pillar2.SacramentOfConfirmation`: `M3.2-W2A` (`R2_SACRAMENTAL`, `CCC 1285..1321`, *In Brief* `B39`)
- `Pillar2.SacramentOfEucharist`: `M3.2-W2B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1322..1419`, *In Brief* `B40`)
- `Pillar2.PenanceAndReconciliation`: `M3.2-W2B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1420..1498`, *In Brief* `B41`)
- `Pillar2.AnointingOfTheSick`: `M3.2-W2B` (`R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1499..1532`, *In Brief* `B42`)
- `Pillar2.HolyOrders`: `M3.2-W2B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL`, `CCC 1533..1600`, *In Brief* `B43`)
- `Pillar2.Matrimony`: `M3.2-W2B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1601..1666`, *In Brief* `B44`)
- `Pillar2.Sacramentals`: `M3.2-W2B` (`R2_SACRAMENTAL` / `R4_PASTORAL`, `CCC 1667..1679`, *In Brief* `B45`)
- `Pillar3.ImageOfGod`: `M3.3-W3A` (`R1_ONTOLOGY`, `CCC 1701..1715`, *In Brief* `B46`)
- `Pillar3.VocationToBeatitude`: `M3.3-W3A` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1716..1729`, *In Brief* `B47`)
- `Pillar3.MansFreedom`: `M3.3-W3A` (`R1_ONTOLOGY` / `R3_DEONTIC`, `CCC 1730..1748`, *In Brief* `B48`)
- `Pillar3.MoralityOfPassions`: `M3.3-W3A` (`R3_DEONTIC`, `CCC 1762..1775`, *In Brief* `B50`)
- `Pillar3.MoralConscience`: `M3.3-W3A` (`R3_DEONTIC` / `R4_PASTORAL`, `CCC 1776..1802`, *In Brief* `B51`)
- `Pillar3.TheVirtues`: `M3.3-W3A` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1803..1845`, *In Brief* `B52`)
- `Pillar3.Sin`: `M3.3-W3A` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1846..1876`, *In Brief* `B53`)
- `Pillar3.PersonAndSociety`: `M3.3-W3B` (`R1_ONTOLOGY` / `R3_DEONTIC`, `CCC 1877..1896`, *In Brief* `B54`)
- `Pillar3.ParticipationSocialLife`: `M3.3-W3B` (`R3_DEONTIC`, `CCC 1897..1927`, *In Brief* `B55`)
- `Pillar3.SocialJustice`: `M3.3-W3B` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1928..1948`, *In Brief* `B56`)
- `Pillar3.MoralLaw`: `M3.3-W3B` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 1949..1986`, *In Brief* `B57`)
- `Pillar3.GraceAndJustification`: `M3.3-W3B` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 1987..2029`, *In Brief* `B58`)
- `Pillar3.ChurchMotherAndTeacher`: `M3.3-W3B` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2030..2051`, *In Brief* `B59`)
- `Pillar3.TenCommandmentsOverview`: `M3.3-W3C` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2052..2082`, *In Brief* `B60`)
- `Pillar3.FirstCommandment`: `M3.3-W3C` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2083..2141`, *In Brief* `B61`)
- `Pillar3.SecondCommandment`: `M3.3-W3C` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2142..2167`, *In Brief* `B62`)
- `Pillar3.ThirdCommandment`: `M3.3-W3C` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2168..2195`, *In Brief* `B63`)
- `Pillar3.FourthCommandment`: `M3.3-W3C` (`R1_ONTOLOGY` / `R3_DEONTIC`, `CCC 2196..2257`, *In Brief* `B64`)
- `Pillar3.FifthCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2258..2330`, *In Brief* `B65`)
- `Pillar3.SixthCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2331..2400`, *In Brief* `B66`)
- `Pillar3.SeventhCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2401..2463`, *In Brief* `B67`)
- `Pillar3.EighthCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R2_SACRAMENTAL` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2464..2513`, *In Brief* `B68`)
- `Pillar3.NinthCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2514..2533`, *In Brief* `B69`)
- `Pillar3.TenthCommandment`: `M3.3-W3D` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2534..2557`, *In Brief* `B70`)
- `Pillar4.RevelationOfPrayer_OT`: `M3.4-W4A` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 2558..2597`, *In Brief* `B71`)
- `Pillar4.WellspringsOfPrayer`: `M3.4-W4A` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 2650..2662`, *In Brief* `B74`)
- `Pillar4.TheWayOfPrayer`: `M3.4-W4A` (`R1_ONTOLOGY` / `R4_PASTORAL`, `CCC 2663..2682`, *In Brief* `B75`)
- `Pillar4.BattleOfPrayer_HourOfJesus`: `M3.4-W4A` (`R3_DEONTIC` / `R4_PASTORAL`, `CCC 2725..2758`, *In Brief* `B78*`)
- `Pillar4.OurFatherInHeaven`: `M3.4-W4A` (`R1_ONTOLOGY`, `CCC 2777..2802`, *In Brief* `B80`)
- `Pillar4.SevenPetitionsAndDoxology`: `M3.4-W4A` (`R1_ONTOLOGY` / `R3_DEONTIC` / `R4_PASTORAL`, `CCC 2803..2865`, *In Brief* `B81*`)
-/
