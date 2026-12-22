import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2

/-!
Blind Track A formalization of `P2_12_HolyOrders` (`CCC 1533..1600`):
- Intro paragraphs: `CCC 1533..1535` (3 paragraphs, `R2_SACRAMENTAL`)
- Body paragraphs: `CCC 1536..1589` (54 paragraphs: `R1_ONTOLOGY = 2` [`1544, 1545`], `R2_SACRAMENTAL = 52`)
- *In Brief* block `B43`: `CCC 1590..1600` (11 paragraphs, `R2_SACRAMENTAL`)
- Total: 68 paragraphs (`R1=2, R2=66, R3=0, R4=0`). Zero primary `PastoralAnchor` inhabitants.

Design principles:
1. Reuses `FormalCCC.Kernel.SacramentsExt` (`HolyOrdersDegree`, `HolyOrdersConfig`,
   `holyOrders_requires_bishop_minister`, `holyOrders_requires_baptized_male`,
   `holyOrders_imprints_character`, `SacramentKind.category`) and
   `FormalCCC.Kernel.Sacramental` (`SacramentalConfig`, `MinisterialRole`,
   `evaluateSacrament`, `valid_independent_of_minister_holiness`).
2. Keeps `hasSanctifyingGrace` strictly independent of `isBaptized` and
   `hasIndelibleHolyOrdersCharacter`, avoiding any `Unit` or boolean collapse.
3. Separates ecclesial celibacy discipline (East/West liceity norms) from sacramental
   validity (`HolyOrdersConfig.isValid`) and post-ordination marriage impediments.
4. Separates permanent ontological character from active exercise status (discharge /
   prohibition never erases character) and from personal holiness (*ex opere operato*).
5. Derives all eleven *In Brief* `B43` (`CCC 1590..1600`) entailment theorems from body
   structures using explicit typed bridge hypotheses for unstated background links.
6. Anchors all 68 paragraph spans (`1533..1600`) against `p2Chunk09` and `p2Chunk10`
   via `Kernel.ProvenanceSpan.fitsNode`.
-/

namespace FormalCCC.BlindA.Pillar2.HolyOrders

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Core Domain Enumerations -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
Cluster descriptor for `P2_12_HolyOrders` (`CCC 1533..1600`).
-/
def clusterRef_P2_12 : ClusterRef :=
  { clusterId := "P2_12_HolyOrders"
    pillar := 2
    startId := 1533
    endId := 1600
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
Structural validity check verifying `P2_12_HolyOrders` lies inside Pillar 2 bounds.
-/
theorem clusterRef_P2_12_valid : clusterRef_P2_12.isValid = true := rfl

/--
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Historical ecclesial bodies (`ordines`) referenced in liturgical tradition,
distinguishing the three sacramentally ordained orders from other vocations.
-/
inductive EcclesialOrderName where
  | ordoEpiscoporum
  | ordoPresbyterorum
  | ordoDiaconorum
  | catechumens
  | virgins
  | spouses
  | widows
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
True iff the ecclesial order is entered through the sacrament of Holy Orders.
-/
def EcclesialOrderName.isSacramentalOrdination : EcclesialOrderName → Bool
  | .ordoEpiscoporum => true
  | .ordoPresbyterorum => true
  | .ordoDiaconorum => true
  | _ => false

/--
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Maps each sacramentally ordained `EcclesialOrderName` to its `Kernel.HolyOrdersDegree`.
-/
def EcclesialOrderName.toDegree? : EcclesialOrderName → Option HolyOrdersDegree
  | .ordoEpiscoporum => some .episcopate
  | .ordoPresbyterorum => some .presbyterate
  | .ordoDiaconorum => some .diaconate
  | _ => none

/--
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Inverse mapping from `Kernel.HolyOrdersDegree` to its liturgical `EcclesialOrderName`.
-/
def degreeToOrderName : HolyOrdersDegree → EcclesialOrderName
  | .episcopate => .ordoEpiscoporum
  | .presbyterate => .ordoPresbyterorum
  | .diaconate => .ordoDiaconorum

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Ontological modes distinguishing Christ's unique source priesthood from the
common baptismal priesthood and the ministerial hierarchical priesthood.
-/
inductive PriesthoodMode where
  | christUniqueSource
  | commonBaptismal
  | ministerialHierarchical
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
Old Covenant typological figures invoked in Christian liturgical prefaces and theology.
-/
inductive OldCovenantFigure where
  | melchizedek
  | aaronAndLevites
  | seventyElders
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
The threefold ecclesial office (`tria munera`) exercised by ordained ministers.
-/
inductive SacredMunus where
  | docendi
  | liturgicum
  | regendi
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Liturgical tradition families distinguishing Latin and Eastern disciplines.
-/
inductive OrdinationTradition where
  | latinWest
  | easternChurches
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
Preparatory and explanatory ceremonies surrounding the essential ordination rite.
-/
inductive AdditionalRiteKind where
  | presentationAndElection
  | bishopInstruction
  | candidateExamination
  | litanyOfSaints
  | chrismAnointing
  | gospelBookHanding
  | ringMiterCrosier
  | patenAndChalice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Biological sex carrier distinguishing male and female ordination candidates.
-/
inductive BiologicalSex where
  | male
  | female
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Regional canonical discipline governing marriage prior to ordination.
-/
inductive CelibacyPolicyKind where
  | latinNormativeCelibacy
  | easternMarriedLowerOrders
  | universalCelibateEpiscopate
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Canonical exercise status of an ordained person, distinct from permanent character.
-/
inductive ExerciseStatus where
  | notYetOrdained
  | activeMinistry
  | dischargedOrProhibited
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
Maps each `HolyOrdersDegree` to its corresponding `Kernel.MinisterialRole`.
-/
def degreeToMinisterialRole : HolyOrdersDegree → MinisterialRole
  | .episcopate => .bishop
  | .presbyterate => .priest
  | .diaconate => .deacon

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
All three degrees of Holy Orders are pairwise distinct.
-/
theorem three_degrees_pairwise_distinct :
    HolyOrdersDegree.episcopate ≠ HolyOrdersDegree.presbyterate ∧
    HolyOrdersDegree.presbyterate ≠ HolyOrdersDegree.diaconate ∧
    HolyOrdersDegree.episcopate ≠ HolyOrdersDegree.diaconate := by
  decide

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
Exact sacerdotal partition: bishops and priests share ministerial priesthood,
whereas deacons receive ordination strictly for ministry of service.
-/
theorem sacerdotal_iff_episcopate_or_presbyterate (d : HolyOrdersDegree) :
    d.isSacerdotal = true ↔ d = .episcopate ∨ d = .presbyterate := by
  cases d <;> decide

/--
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Mapping from `EcclesialOrderName` to `HolyOrdersDegree` succeeds iff it is a sacramental order.
-/
theorem sacramental_order_iff_some_degree (o : EcclesialOrderName) :
    o.isSacramentalOrdination = true ↔ o.toDegree?.isSome = true := by
  cases o <;> decide

/-! ## Section 1: Sacraments at the Service of Communion Intro (`CCC 1533..1535`) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
Summary of the initiation sacraments grounding the shared Christian vocation
to holiness, mission, and life in the Spirit during earthly pilgrimage.
-/
structure InitiationFoundation where
  baptismKind : SacramentKind
  confirmationKind : SacramentKind
  eucharistKind : SacramentKind
  groundsCommonHolinessVocation : Bool
  groundsEvangelizingMission : Bool
  grantsPilgrimSpiritualGrace : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
Canonical check that `InitiationFoundation` covers exactly the three initiation sacraments.
-/
def InitiationFoundation.isCanonical (f : InitiationFoundation) : Bool :=
  (f.baptismKind.category == .initiation) &&
  (f.confirmationKind.category == .initiation) &&
  (f.eucharistKind.category == .initiation) &&
  (f.baptismKind != f.confirmationKind) &&
  (f.confirmationKind != f.eucharistKind) &&
  (f.baptismKind != f.eucharistKind) &&
  f.groundsCommonHolinessVocation &&
  f.groundsEvangelizingMission &&
  f.grantsPilgrimSpiritualGrace

/--
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
Sacraments at the service of communion presuppose common baptismal consecration
and confer distinct consecrations ordered toward building up the Church for others.
-/
structure ServiceOfCommunionProfile where
  sacrament : SacramentKind
  isOrderedToOthersSalvation : Bool
  buildsUpPeopleOfGod : Bool
  personalSalvationViaService : Bool
  presupposesBaptismAndConfirmation : Bool
  consecratesForParticularMission : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
Canonical criteria for Holy Orders and Matrimony as service-of-communion sacraments.
-/
def ServiceOfCommunionProfile.isCanonical (p : ServiceOfCommunionProfile) : Bool :=
  (p.sacrament.category == .serviceOfCommunion) &&
  p.isOrderedToOthersSalvation &&
  p.buildsUpPeopleOfGod &&
  p.personalSalvationViaService &&
  p.presupposesBaptismAndConfirmation &&
  p.consecratesForParticularMission

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
Holy Orders and Matrimony occupy the `serviceOfCommunion` category, disjoint from initiation.
-/
theorem service_sacraments_disjoint_from_initiation :
    SacramentKind.holyOrders.category = .serviceOfCommunion ∧
    SacramentKind.matrimony.category = .serviceOfCommunion ∧
    SacramentKind.holyOrders.category ≠ SacramentKind.baptism.category ∧
    SacramentKind.matrimony.category ≠ SacramentKind.eucharist.category := by
  decide

/--
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
Any canonical service-of-communion sacrament must be either Holy Orders or Matrimony
and presupposes prior baptismal and confirmation consecration.
-/
theorem canonical_service_profile_holy_orders_or_matrimony {p : ServiceOfCommunionProfile}
    (h : p.isCanonical = true) :
    (p.sacrament = .holyOrders ∨ p.sacrament = .matrimony) ∧
    p.presupposesBaptismAndConfirmation = true ∧
    p.isOrderedToOthersSalvation = true := by
  simp only [ServiceOfCommunionProfile.isCanonical, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hcat, hoth⟩, _⟩, _⟩, hpre⟩, _⟩
  refine ⟨?_, hpre, hoth⟩
  cases hs : p.sacrament <;> rw [hs] at hcat <;>
    simp [SacramentKind.category] at hcat <;>
    first | exact Or.inl rfl | exact Or.inr rfl | contradiction

/-! ## Section 2: Names, Old & New Covenant Priesthood (`CCC 1536..1553`) -/

/--
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Semantic specification of ordination (`ordinatio` / `consecratio`): incorporates a
man into a sacramental order via Christ-given `sacra potestas`, never mere human delegation.
-/
structure OrdinationConcept where
  targetOrder : EcclesialOrderName
  continuesApostolicMission : Bool
  confersSacredPowerFromChrist : Bool
  merelyCommunityElection : Bool
  isSettingApartConsecratio : Bool
  visibleSignLayingHandsAndPrayer : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Canonical check distinguishing sacramental ordination from simple election or delegation.
-/
def OrdinationConcept.isCanonical (c : OrdinationConcept) : Bool :=
  c.targetOrder.isSacramentalOrdination &&
  c.continuesApostolicMission &&
  c.confersSacredPowerFromChrist &&
  !c.merelyCommunityElection &&
  c.isSettingApartConsecratio &&
  c.visibleSignLayingHandsAndPrayer

/--
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
Old Covenant Levitical priesthood profile: liturgical service set apart within Israel,
unable to accomplish definitive salvation on its own, yet typologically prefiguring
the New Covenant threefold ministry reflected in ordination prefaces.
-/
structure OldCovenantPriesthood where
  tribeOfLeviSetApart : Bool
  actsForPeopleTowardGod : Bool
  proclaimsWordAndSacrifices : Bool
  repeatsSacrificesCeaselessly : Bool
  achievesDefinitiveSanctification : Bool
  prefiguresEpiscopate : OldCovenantFigure
  prefiguresPresbyterate : OldCovenantFigure
  prefiguresDiaconate : OldCovenantFigure
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
Canonical structural description of Old Covenant priesthood limitations and prefigurations.
-/
def OldCovenantPriesthood.isCanonical (oc : OldCovenantPriesthood) : Bool :=
  oc.tribeOfLeviSetApart &&
  oc.actsForPeopleTowardGod &&
  oc.proclaimsWordAndSacrifices &&
  oc.repeatsSacrificesCeaselessly &&
  !oc.achievesDefinitiveSanctification &&
  (oc.prefiguresEpiscopate == .aaronAndLevites) &&
  (oc.prefiguresPresbyterate == .seventyElders) &&
  (oc.prefiguresDiaconate == .aaronAndLevites)

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Ontological model of Christ's unique mediation and priesthood (`R1_ONTOLOGY`):
fulfills Old Covenant figures by one definitive sacrifice, made present through
ordained ministers without multiplying or diminishing Christ's single priesthood.
-/
structure ChristUniquePriesthoodOntology where
  sourceMode : PriesthoodMode
  prefiguredBy : OldCovenantFigure
  isUniqueMediator : Bool
  onceForAllRedemptiveSacrifice : Bool
  perfectsSanctifiedDefinitively : Bool
  madePresentInEucharist : Bool
  ministerialParticipationDiminishesUniqueness : Bool
  truePriestIsChristAlone : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Canonical ontological constraint preserving the uniqueness of Christ's priesthood.
-/
def ChristUniquePriesthoodOntology.isCanonical (cp : ChristUniquePriesthoodOntology) : Bool :=
  (cp.sourceMode == .christUniqueSource) &&
  (cp.prefiguredBy == .melchizedek) &&
  cp.isUniqueMediator &&
  cp.onceForAllRedemptiveSacrifice &&
  cp.perfectsSanctifiedDefinitively &&
  cp.madePresentInEucharist &&
  !cp.ministerialParticipationDiminishesUniqueness &&
  cp.truePriestIsChristAlone

/--
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Contrast theorem: Old Covenant sacrifice cannot achieve definitive sanctification,
whereas Christ's unique sacrifice accomplishes it once for all without rival priesthoods.
-/
theorem old_covenant_vs_christ_priesthood
    {oc : OldCovenantPriesthood} {cp : ChristUniquePriesthoodOntology}
    (hoc : oc.isCanonical = true) (hcp : cp.isCanonical = true) :
    oc.achievesDefinitiveSanctification = false ∧
    cp.perfectsSanctifiedDefinitively = true ∧
    cp.ministerialParticipationDiminishesUniqueness = false ∧
    cp.sourceMode ≠ .ministerialHierarchical := by
  simp only [OldCovenantPriesthood.isCanonical, ChristUniquePriesthoodOntology.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hoc hcp
  have hmode : cp.sourceMode = .christUniqueSource := by
    have hbeq : (cp.sourceMode == .christUniqueSource) = true := hcp.1.1.1.1.1.1.1
    cases hm : cp.sourceMode <;> simp [hm] at hbeq <;> first | rfl | exact absurd hbeq (by decide)
  refine ⟨hoc.1.1.1.2, hcp.1.1.1.2, hcp.1.2, ?_⟩
  rw [hmode]; decide

/--
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Participation distinguishing the common priesthood of all baptized faithful from the
ministerial priesthood: mutually ordered, yet differing in essence, not merely degree.
-/
structure TwoPriesthoodsRelation where
  commonMode : PriesthoodMode
  ministerialMode : PriesthoodMode
  bothShareOnePriesthoodOfChrist : Bool
  orderedOneToAnother : Bool
  differEssentially : Bool
  commonUnfoldsBaptismalGrace : Bool
  ministerialServesCommon : Bool
  transmittedByOwnSacrament : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Canonical criterion for the mutual ordering and essential distinction of the two priesthoods.
-/
def TwoPriesthoodsRelation.isCanonical (r : TwoPriesthoodsRelation) : Bool :=
  (r.commonMode == .commonBaptismal) &&
  (r.ministerialMode == .ministerialHierarchical) &&
  r.bothShareOnePriesthoodOfChrist &&
  r.orderedOneToAnother &&
  r.differEssentially &&
  r.commonUnfoldsBaptismalGrace &&
  r.ministerialServesCommon &&
  r.transmittedByOwnSacrament

/--
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Non-collapse theorem: common and ministerial priesthood modes are distinct yet ordered together.
-/
theorem two_priesthoods_distinct_and_ordered {r : TwoPriesthoodsRelation}
    (h : r.isCanonical = true) :
    r.commonMode ≠ r.ministerialMode ∧
    r.differEssentially = true ∧
    r.ministerialServesCommon = true := by
  simp only [TwoPriesthoodsRelation.isCanonical, Bool.and_eq_true] at h
  have hc : r.commonMode = .commonBaptismal := by
    have hbeq : (r.commonMode == .commonBaptismal) = true := h.1.1.1.1.1.1.1
    cases hm : r.commonMode <;> simp [hm] at hbeq <;> first | rfl | exact absurd hbeq (by decide)
  have hm : r.ministerialMode = .ministerialHierarchical := by
    have hbeq : (r.ministerialMode == .ministerialHierarchical) = true := h.1.1.1.1.1.1.2
    cases hx : r.ministerialMode <;> simp [hx] at hbeq <;> first | rfl | exact absurd hbeq (by decide)
  refine ⟨?_, h.1.1.1.2, h.1.2⟩
  rw [hc, hm]; decide

/--
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL
@provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
Representation of Christ as Head (`in persona Christi Capitis`) and of the Church
(`in nomine totius Ecclesiae`), explicitly separating guaranteed sacramental action
from fallible non-sacramental human conduct.
-/
structure MinisterialRepresentation where
  actsInPersonaChristiCapitis : Bool
  bishopLivingImageOfFather : Bool
  preservedFromAllHumanWeakness : Bool
  spiritGuaranteesSacraments : Bool
  spiritGuaranteesAllPersonalActs : Bool
  personalSinCanHarmApostolicFruit : Bool
  serviceMeasuredByChristHumility : Bool
  actsInNameOfWholeChurch : Bool
  isMereCommunityDelegate : Bool
  representsChurchBecauseRepresentsChrist : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
Canonical criterion guarding both sacramental guarantee and non-impeccability realism.
-/
def MinisterialRepresentation.isCanonical (mr : MinisterialRepresentation) : Bool :=
  mr.actsInPersonaChristiCapitis &&
  mr.bishopLivingImageOfFather &&
  !mr.preservedFromAllHumanWeakness &&
  mr.spiritGuaranteesSacraments &&
  !mr.spiritGuaranteesAllPersonalActs &&
  mr.personalSinCanHarmApostolicFruit &&
  mr.serviceMeasuredByChristHumility &&
  mr.actsInNameOfWholeChurch &&
  !mr.isMereCommunityDelegate &&
  mr.representsChurchBecauseRepresentsChrist

/--
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
Separates sacramental efficacy from personal impeccability and rejects community-delegation reduction.
-/
theorem sacramental_guarantee_without_impeccability {mr : MinisterialRepresentation}
    (h : mr.isCanonical = true) :
    mr.spiritGuaranteesSacraments = true ∧
    mr.spiritGuaranteesAllPersonalActs = false ∧
    mr.isMereCommunityDelegate = false ∧
    mr.representsChurchBecauseRepresentsChrist = true := by
  simp only [MinisterialRepresentation.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.2, h.2⟩

/-! ## Section 3: The Three Degrees of Holy Orders (`CCC 1554..1571`) -/

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
Organic structure of the Church requiring all three sacramentally ordained degrees:
episcopate (sacerdotal), presbyterate (sacerdotal), and diaconate (service).
-/
structure OrganicMinistryTriad where
  episcopateDegree : HolyOrdersDegree
  presbyterateDegree : HolyOrdersDegree
  diaconateDegree : HolyOrdersDegree
  allThreeConferredByOrdination : Bool
  irreplaceableForChurchStructure : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
Canonical check ensuring all three distinct degrees appear in their proper sacerdotal/diaconal roles.
-/
def OrganicMinistryTriad.isCanonical (t : OrganicMinistryTriad) : Bool :=
  (t.episcopateDegree == .episcopate) &&
  (t.presbyterateDegree == .presbyterate) &&
  (t.diaconateDegree == .diaconate) &&
  t.episcopateDegree.isSacerdotal &&
  t.presbyterateDegree.isSacerdotal &&
  !t.diaconateDegree.isSacerdotal &&
  t.allThreeConferredByOrdination &&
  t.irreplaceableForChurchStructure

/--
@provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL
Episcopal consecration profile encoding apostolic succession, fullness of orders,
triple office, collegial communion, particular-Church leadership, and Eucharistic presidency.
-/
structure EpiscopateProfile where
  degree : HolyOrdersDegree
  inApostolicSuccession : Bool
  transmitsGiftOfSpirit : Bool
  fullnessOfHolyOrders : Bool
  confersTeachingOffice : Bool
  confersSanctifyingOffice : Bool
  confersRulingOffice : Bool
  inHierarchicalCommunionWithCollege : Bool
  interventionOfBishopOfRomeForLawfulness : Bool
  visibleHeadOfParticularChurch : Bool
  collegialSolicitudeForAllChurches : Bool
  specialEucharisticPresidency : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL
Canonical criterion for episcopal consecration and collegial communion.
-/
def EpiscopateProfile.isCanonical (e : EpiscopateProfile) : Bool :=
  (e.degree == .episcopate) &&
  e.inApostolicSuccession &&
  e.transmitsGiftOfSpirit &&
  e.fullnessOfHolyOrders &&
  e.confersTeachingOffice &&
  e.confersSanctifyingOffice &&
  e.confersRulingOffice &&
  e.inHierarchicalCommunionWithCollege &&
  e.interventionOfBishopOfRomeForLawfulness &&
  e.visibleHeadOfParticularChurch &&
  e.collegialSolicitudeForAllChurches &&
  e.specialEucharisticPresidency

/--
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1563 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1565 span=0..388 register=R2_SACRAMENTAL
@provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL
@provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL
@provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL
Presbyteral ordination profile: subordinate co-workers united with bishops in
sacerdotal dignity, ordered to universal mission and supreme Eucharistic exercise,
forming the diocesan `presbyterium` in obedience and sacramental brotherhood.
-/
structure PresbyterateProfile where
  degree : HolyOrdersDegree
  coWorkerOfEpiscopalOrder : Bool
  hasSupremePontificalDegree : Bool
  presupposesInitiationSacraments : Bool
  actsInPersonaChristiCapitis : Bool
  universalMissionScope : Bool
  supremeExerciseInEucharist : Bool
  memberOfDiocesanPresbyterium : Bool
  dependentOnBishopCommunion : Bool
  promiseOfObedienceAndPeace : Bool
  presbytersImposeHandsAfterBishop : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL
@provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL
@provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL
Canonical criterion for presbyteral dignity, dependence on bishop, and brotherhood.
-/
def PresbyterateProfile.isCanonical (p : PresbyterateProfile) : Bool :=
  (p.degree == .presbyterate) &&
  p.coWorkerOfEpiscopalOrder &&
  !p.hasSupremePontificalDegree &&
  p.presupposesInitiationSacraments &&
  p.actsInPersonaChristiCapitis &&
  p.universalMissionScope &&
  p.supremeExerciseInEucharist &&
  p.memberOfDiocesanPresbyterium &&
  p.dependentOnBishopCommunion &&
  p.promiseOfObedienceAndPeace &&
  p.presbytersImposeHandsAfterBishop

/--
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL
Diaconal ordination profile: ordained for ministry (`diakonia`) rather than priesthood,
only bishop lays hands, indelible character, liturgical/word/charity service, and
permanent diaconate open to married men.
-/
structure DiaconateProfile where
  degree : HolyOrdersDegree
  ordainedUntoPriesthood : Bool
  onlyBishopLaysHands : Bool
  imprintsIndelibleCharacter : Bool
  assistsInEucharistAndCommunion : Bool
  assistsAtMarriagesAndFunerals : Bool
  proclaimsGospelAndPreaches : Bool
  dedicatesToCharityMinistries : Bool
  restoredAsPermanentRankInLatin : Bool
  alwaysMaintainedInEast : Bool
  canBeConferredOnMarriedMen : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL
Canonical criterion ensuring the diaconate stays distinct from sacerdotal priesthood.
-/
def DiaconateProfile.isCanonical (d : DiaconateProfile) : Bool :=
  (d.degree == .diaconate) &&
  !d.degree.isSacerdotal &&
  !d.ordainedUntoPriesthood &&
  d.onlyBishopLaysHands &&
  d.imprintsIndelibleCharacter &&
  d.assistsInEucharistAndCommunion &&
  d.assistsAtMarriagesAndFunerals &&
  d.proclaimsGospelAndPreaches &&
  d.dedicatesToCharityMinistries &&
  d.restoredAsPermanentRankInLatin &&
  d.alwaysMaintainedInEast &&
  d.canBeConferredOnMarriedMen

/--
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
Hierarchical distinction across all three degrees: episcopate holds fullness,
presbyterate is sacerdotal without supreme degree, diaconate is non-sacerdotal service.
-/
theorem three_degrees_hierarchical_distinction
    {e : EpiscopateProfile} {p : PresbyterateProfile} {d : DiaconateProfile}
    (he : e.isCanonical = true) (hp : p.isCanonical = true) (hd : d.isCanonical = true) :
    e.fullnessOfHolyOrders = true ∧
    p.hasSupremePontificalDegree = false ∧
    d.ordainedUntoPriesthood = false ∧
    d.onlyBishopLaysHands = true ∧
    e.degree.isSacerdotal = true ∧
    p.degree.isSacerdotal = true ∧
    d.degree.isSacerdotal = false := by
  simp only [EpiscopateProfile.isCanonical, PresbyterateProfile.isCanonical,
    DiaconateProfile.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at he hp hd
  have hed : e.degree = .episcopate := by
    have hb : (e.degree == .episcopate) = true := he.1.1.1.1.1.1.1.1.1.1.1
    cases hx : e.degree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)
  have hpd : p.degree = .presbyterate := by
    have hb : (p.degree == .presbyterate) = true := hp.1.1.1.1.1.1.1.1.1.1
    cases hx : p.degree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)
  have hdd : d.degree = .diaconate := by
    have hb : (d.degree == .diaconate) = true := hd.1.1.1.1.1.1.1.1.1.1.1
    cases hx : d.degree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)
  refine ⟨he.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.2,
    hd.1.1.1.1.1.1.1.1.1.2, hd.1.1.1.1.1.1.1.1.2, ?_, ?_, ?_⟩
  · simp [hed, HolyOrdersDegree.isSacerdotal]
  · simp [hpd, HolyOrdersDegree.isSacerdotal]
  · simp [hdd, HolyOrdersDegree.isSacerdotal]

/-! ## Section 4: Celebration & Essential Ordination Rite (`CCC 1572..1574`) -/

/--
@provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL
Liturgical setting of ordination for bishops, priests, and deacons.
-/
structure OrdinationLiturgicalSetting where
  degree : HolyOrdersDegree
  preferablyOnSunday : Bool
  inCathedralWithSolemnity : Bool
  broadFaithfulParticipation : Bool
  withinEucharisticLiturgy : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL
Canonical liturgical setting norms shared by all three degrees.
-/
def OrdinationLiturgicalSetting.isCanonical (s : OrdinationLiturgicalSetting) : Bool :=
  s.preferablyOnSunday &&
  s.inCathedralWithSolemnity &&
  s.broadFaithfulParticipation &&
  s.withinEucharisticLiturgy

/--
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
Complete ordination rite pairing the essential rite (encoded in `Kernel.HolyOrdersConfig`)
with variable preparatory and post-consecratory explanatory rites across traditions.
-/
structure OrdinationCelebration where
  essential : HolyOrdersConfig
  setting : OrdinationLiturgicalSetting
  tradition : OrdinationTradition
  preparatoryRites : List AdditionalRiteKind
  explanatoryRites : List AdditionalRiteKind
  settingMatchesDegree : setting.degree = essential.degree
  bishopImposesHandsOnHead : Bool
  consecratoryPrayerAsksSpiritGifts : Bool

/--
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
Sacramental validity depends strictly on the essential rite (`HolyOrdersConfig.isValid`)
and not on the varying preparatory or explanatory ceremonies across rites.
-/
def OrdinationCelebration.isValid (oc : OrdinationCelebration) : Bool :=
  oc.essential.isValid &&
  oc.bishopImposesHandsOnHead &&
  oc.consecratoryPrayerAsksSpiritGifts

/--
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
Invariance theorem: varying additional rites across liturgical traditions never alters
essential ordination validity.
-/
theorem additional_rites_do_not_alter_validity (oc : OrdinationCelebration)
    (prep2 exp2 : List AdditionalRiteKind) (t2 : OrdinationTradition) :
    ({ oc with tradition := t2, preparatoryRites := prep2, explanatoryRites := exp2 }).isValid =
    oc.isValid := rfl

/-! ## Section 5: Minister, Recipient, Call & Celibacy (`CCC 1575..1580`) -/

/--
@provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
Apostolic-line minister verification proving Christ acts through validly consecrated bishops.
-/
structure ApostolicMinister where
  ministerConfig : SacramentalMinister
  inApostolicSuccessionLine : Bool
  christContinuesActingThrough : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Only a validly consecrated bishop in apostolic succession may confer any of the three degrees.
-/
theorem valid_ordination_requires_bishop_in_kernel {ho : HolyOrdersConfig}
    (hval : ho.isValid = true) :
    ho.baseConfig.minister.role = .bishop :=
  holyOrders_requires_bishop_minister hval

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Candidate/subject state explicitly separating:
- `isBaptized` (baptismal initiation),
- `hasSanctifyingGrace` (personal moral/grace state),
- `hasIndelibleHolyOrdersCharacter` (permanent ordination character),
- `exerciseStatus` (active ministry vs. discharged/forbidden),
- `biologicalSex` (`male` vs. `female`), and
- marital/celibacy status.
-/
structure OrdinationSubject where
  isLivingHuman : Bool
  isBaptized : Bool
  biologicalSex : BiologicalSex
  hasSanctifyingGrace : Bool
  hasIndelibleHolyOrdersCharacter : Bool
  ordainedDegree : Option HolyOrdersDegree
  exerciseStatus : ExerciseStatus
  isMarried : Bool
  freelyAcceptsCelibacy : Bool
  publicCelibacyIntention : Bool
  suitabilityRecognized : Bool
  calledByChurchAuthority : Bool
  claimsOfficeAsRight : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Ordinary recipient validity criterion: living, baptized male human (`vir`).
-/
def OrdinationSubject.isValidOrdinand (s : OrdinationSubject) : Bool :=
  s.isLivingHuman && s.isBaptized && (s.biologicalSex == .male)

/--
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Ecclesial call criterion: suitability must be duly recognized by Church authority;
self-claimed right never grounds admission to orders.
-/
def OrdinationSubject.isDulyCalled (s : OrdinationSubject) : Bool :=
  s.suitabilityRecognized && s.calledByChurchAuthority && !s.claimsOfficeAsRight

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Binding theorem linking `OrdinationSubject.isValidOrdinand` directly to
`Kernel.holyOrders_requires_baptized_male`.
-/
theorem ordinary_validity_requires_baptized_male
    {ho : HolyOrdersConfig} {s : OrdinationSubject}
    (hval : ho.isValid = true)
    (hlink : ho.candidateIsBaptizedMale = s.isValidOrdinand) :
    s.isBaptized = true ∧ s.biologicalSex = .male := by
  have hk : ho.candidateIsBaptizedMale = true := holyOrders_requires_baptized_male hval
  rw [hlink] at hk
  simp only [OrdinationSubject.isValidOrdinand, Bool.and_eq_true] at hk
  refine ⟨hk.1.2, ?_⟩
  have hbeq : (s.biologicalSex == .male) = true := hk.2
  cases hsex : s.biologicalSex <;> simp [hsex] at hbeq <;> first | rfl | exact absurd hbeq (by decide)

/--
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
No individual possesses a right to ordination; claiming the office unilaterally fails `isDulyCalled`.
-/
theorem no_individual_right_to_ordination (s : OrdinationSubject)
    (hclaim : s.claimsOfficeAsRight = true) :
    s.isDulyCalled = false := by
  simp [OrdinationSubject.isDulyCalled, hclaim]

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Canonical celibacy discipline evaluator separating regional liceity rules from validity.
- Episcopate: celibate across both Latin and Eastern traditions (`1579, 1580`).
- Presbyterate: celibate norm in Latin Church (`1579, 1599`); married men allowed in East (`1580`).
- Diaconate: married men permitted for permanent diaconate in both East and West (`1571, 1579, 1580`).
-/
def satisfiesCelibacyDiscipline (trad : OrdinationTradition) (deg : HolyOrdersDegree)
    (s : OrdinationSubject) (isPermanentDeacon : Bool := true) : Bool :=
  match trad, deg with
  | _, .episcopate => !s.isMarried && s.freelyAcceptsCelibacy && s.publicCelibacyIntention
  | .latinWest, .presbyterate => !s.isMarried && s.freelyAcceptsCelibacy && s.publicCelibacyIntention
  | .easternChurches, .presbyterate => true
  | .latinWest, .diaconate =>
      if isPermanentDeacon then true
      else !s.isMarried && s.freelyAcceptsCelibacy && s.publicCelibacyIntention
  | .easternChurches, .diaconate => true

/--
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Universal post-ordination marriage rule: in both East and West, an already-ordained
man cannot subsequently contract marriage.
-/
def canMarryAfterOrdination (s : OrdinationSubject) : Bool :=
  !s.hasIndelibleHolyOrdersCharacter

/--
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Once ordained (carrying the indelible character), subsequent marriage is disallowed in both traditions.
-/
theorem ordained_man_cannot_marry (s : OrdinationSubject)
    (hord : s.hasIndelibleHolyOrdersCharacter = true) :
    canMarryAfterOrdination s = false := by
  simp [canMarryAfterOrdination, hord]

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Discipline vs. validity distinction: toggling a candidate's marital/celibacy fields
does not alter `HolyOrdersConfig.isValid` when the candidate remains a baptized male.
-/
theorem celibacy_discipline_distinct_from_validity
    (ho : HolyOrdersConfig) (s1 s2 : OrdinationSubject)
    (hsame : s1.isValidOrdinand = s2.isValidOrdinand) :
    ({ ho with candidateIsBaptizedMale := s1.isValidOrdinand }).isValid =
    ({ ho with candidateIsBaptizedMale := s2.isValidOrdinand }).isValid := by
  rw [hsame]

/-! ## Section 6: Indelible Character, Discharge & *Ex Opere Operato* (`CCC 1581..1584`) -/

/--
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Permanent ontological transition produced by valid ordination: imprints an indelible,
non-repeatable character configuring the subject to Christ in the threefold office.
-/
def applyValidOrdination (deg : HolyOrdersDegree) (s : OrdinationSubject) : OrdinationSubject :=
  { s with
    hasIndelibleHolyOrdersCharacter := true
    ordainedDegree := some deg
    exerciseStatus := .activeMinistry }

/--
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Canonical discharge / prohibition from clerical duties suspends active exercise
without erasing the indelible character or restoring strict lay status.
-/
def dischargeFromExercise (s : OrdinationSubject) : OrdinationSubject :=
  { s with exerciseStatus := .dischargedOrProhibited }

/--
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
Discharging an ordained minister never erases the indelible character or reverts
`ordainedDegree` or `hasSanctifyingGrace`.
-/
theorem discharge_preserves_indelible_character (s : OrdinationSubject)
    (hchar : s.hasIndelibleHolyOrdersCharacter = true) :
    (dischargeFromExercise s).hasIndelibleHolyOrdersCharacter = true ∧
    (dischargeFromExercise s).exerciseStatus = .dischargedOrProhibited ∧
    (dischargeFromExercise s).ordainedDegree = s.ordainedDegree ∧
    (dischargeFromExercise s).hasSanctifyingGrace = s.hasSanctifyingGrace := by
  exact ⟨hchar, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
Valid ordination confers an indelible, non-repeatable character matching Baptism and Confirmation.
-/
theorem valid_ordination_character_parallels_baptism_and_confirmation
    {ho : HolyOrdersConfig} (hval : ho.isValid = true) :
    (evaluateSacrament ho.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament ho.baseConfig).character.indelible = true ∧
    (evaluateSacrament ho.baseConfig).character.nonRepeatable = true ∧
    SacramentKind.baptism.hasCharacter = true ∧
    SacramentKind.confirmation.hasCharacter = true ∧
    SacramentKind.holyOrders.hasCharacter = true := by
  have hch := holyOrders_imprints_character hval
  exact ⟨hch.1, hch.2.1, hch.2.2, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Anti-Donatist *ex opere operato* theorem for Holy Orders: an ordained minister's
personal state of grace never alters the validity of sacraments conferred through him.
-/
theorem unworthy_minister_does_not_invalidate_orders (ho : HolyOrdersConfig) (g : Bool) :
    ({ ho with
        baseConfig :=
          { ho.baseConfig with
              minister := { ho.baseConfig.minister with isInStateOfGrace := g } } }).isValid =
    ho.isValid := by
  have hbase := valid_independent_of_minister_holiness ho.baseConfig g
  simp [HolyOrdersConfig.isValid, hbase]

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Models Christ acting through even an unworthy ordained minister without defiling grace.
-/
structure UnworthyMinisterEfficacy where
  ministerInGrace : Bool
  christActsUltimately : Bool
  giftRemainsPure : Bool
  validityPreserved : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Regardless of `ministerInGrace`, pure grace flows from Christ when He acts through the sacrament.
-/
def canonicalUnworthyEfficacy (inGrace : Bool) : UnworthyMinisterEfficacy :=
  { ministerInGrace := inGrace
    christActsUltimately := true
    giftRemainsPure := true
    validityPreserved := true }

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Even when `ministerInGrace = false`, `giftRemainsPure` and `validityPreserved` stay `true`.
-/
theorem unworthy_minister_preserves_purity :
    (canonicalUnworthyEfficacy false).ministerInGrace = false ∧
    (canonicalUnworthyEfficacy false).giftRemainsPure = true ∧
    (canonicalUnworthyEfficacy false).validityPreserved = true := by
  decide

/-! ## Section 7: Effects of Holy Orders (`CCC 1585..1589`) -/

/--
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL
@provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL
@provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Proper sacramental grace conferred by Holy Orders per degree, together with the
urgent call to personal conversion and purification (distinct from validity).
-/
structure OrdinationEffects where
  degree : HolyOrdersDegree
  configuresToChristPriestTeacherPastor : Bool
  episcopalGoverningStrengthGrace : Bool
  episcopalPreferentialLoveForPoor : Bool
  presbyteralAltarAndWordGrace : Bool
  presbyteralSacrificeAndRebirthGrace : Bool
  diaconalLiturgyGospelCharityGrace : Bool
  callsMinisterToConversionAndPurity : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL
@provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL
@provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Degree-indexed check verifying proper spiritual effects for bishop, priest, or deacon.
-/
def OrdinationEffects.isCanonical (ef : OrdinationEffects) : Bool :=
  ef.configuresToChristPriestTeacherPastor &&
  ef.callsMinisterToConversionAndPurity &&
  match ef.degree with
  | .episcopate => ef.episcopalGoverningStrengthGrace && ef.episcopalPreferentialLoveForPoor
  | .presbyterate => ef.presbyteralAltarAndWordGrace && ef.presbyteralSacrificeAndRebirthGrace
  | .diaconate => ef.diaconalLiturgyGospelCharityGrace

/--
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Every canonical degree outcome configures the ordained to Christ and calls to holiness.
-/
theorem canonical_effects_configure_and_call {ef : OrdinationEffects}
    (h : ef.isCanonical = true) :
    ef.configuresToChristPriestTeacherPastor = true ∧
    ef.callsMinisterToConversionAndPurity = true := by
  simp only [OrdinationEffects.isCanonical, Bool.and_eq_true] at h
  exact h.1

/-! ## Section 8: Integrated Body Bundle & *In Brief* `B43` Entailments (`CCC 1590..1600`) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Integrated body bundle uniting all doctrinal subsystems of `CCC 1533..1589`.
-/
structure HolyOrdersBody where
  initiation : InitiationFoundation
  serviceProfile : ServiceOfCommunionProfile
  concept : OrdinationConcept
  oldCovenant : OldCovenantPriesthood
  christPriesthood : ChristUniquePriesthoodOntology
  twoPriesthoods : TwoPriesthoodsRelation
  representation : MinisterialRepresentation
  triad : OrganicMinistryTriad
  episcopate : EpiscopateProfile
  presbyterate : PresbyterateProfile
  diaconate : DiaconateProfile
  celebration : OrdinationCelebration
  bishopEffects : OrdinationEffects
  presbyterEffects : OrdinationEffects
  deaconEffects : OrdinationEffects

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
Explicit typed bridge supplying the Pastoral Epistles' laying-on-of-hands witness
(2 Tim 1:6; 1 Tim 3:1; Titus 1:5) summarized in *In Brief* `1590`.
-/
structure PaulineApostolicTestimonyBridge_1590 where
  timothyGiftByLayingHands : Bool
  bishopOfficeCalledNoble : Bool
  titusAppointsPresbytersInTowns : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
Explicit typed bridge linking episcopal collegiality to Petrine authority of the Pope
summarized in *In Brief* `1594`.
-/
structure PetrineAuthorityBridge_1594 where
  collegeActsUnderPopeAuthority : Bool
  popeIsSuccessorOfPeter : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
Explicit typed bridge linking diocesan `presbyterium` membership to assignment of
a parish community or determinate ecclesial office (`1595`).
-/
structure ParishChargeBridge_1595 where
  receivesParishOrDeterminateOfficeFromBishop : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Explicit typed bridge certifying a Latin presbyteral candidate's free and public
celibacy intention (`1599`).
-/
structure LatinPresbyterCelibacyBridge_1599 where
  candidate : OrdinationSubject
  isUnmarried : candidate.isMarried = false
  freelyAccepts : candidate.freelyAcceptsCelibacy = true
  publiclyManifests : candidate.publicCelibacyIntention = true

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
*In Brief* `1590` entailment: Pastoral Epistles testify to Spirit-gift via laying on of hands
for bishops and presbyters alongside body `OrdinationConcept` and `EpiscopateProfile`.
-/
theorem inBrief_1590_entailed (body : HolyOrdersBody)
    (b : PaulineApostolicTestimonyBridge_1590)
    (hc : body.concept.isCanonical = true)
    (hb : b.timothyGiftByLayingHands = true ∧ b.bishopOfficeCalledNoble = true ∧
          b.titusAppointsPresbytersInTowns = true) :
    body.concept.visibleSignLayingHandsAndPrayer = true ∧
    b.timothyGiftByLayingHands = true ∧
    b.titusAppointsPresbytersInTowns = true := by
  simp only [OrdinationConcept.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.2, hb.1, hb.2.2⟩

/--
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
*In Brief* `1591` entailment: the Church is priestly through common baptismal priesthood;
ministerial priesthood is ordered to serve it *in persona Christi Capitis*.
-/
theorem inBrief_1591_entailed (body : HolyOrdersBody)
    (hr : body.twoPriesthoods.isCanonical = true)
    (hm : body.representation.isCanonical = true) :
    body.twoPriesthoods.bothShareOnePriesthoodOfChrist = true ∧
    body.twoPriesthoods.ministerialServesCommon = true ∧
    body.representation.actsInPersonaChristiCapitis = true := by
  simp only [TwoPriesthoodsRelation.isCanonical, MinisterialRepresentation.isCanonical,
    Bool.and_eq_true] at hr hm
  exact ⟨hr.1.1.1.1.1.2, hr.1.2, hm.1.1.1.1.1.1.1.1.1⟩

/--
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
*In Brief* `1592` entailment: ministerial priesthood differs essentially from common
priesthood, confers sacred power, and exercises the three munera (`docendi`, `liturgicum`, `regendi`).
-/
theorem inBrief_1592_entailed (body : HolyOrdersBody)
    (hr : body.twoPriesthoods.isCanonical = true)
    (hc : body.concept.isCanonical = true)
    (he : body.episcopate.isCanonical = true) :
    body.twoPriesthoods.differEssentially = true ∧
    body.concept.confersSacredPowerFromChrist = true ∧
    body.episcopate.confersTeachingOffice = true ∧
    body.episcopate.confersSanctifyingOffice = true ∧
    body.episcopate.confersRulingOffice = true := by
  simp only [TwoPriesthoodsRelation.isCanonical, OrdinationConcept.isCanonical,
    EpiscopateProfile.isCanonical, Bool.and_eq_true] at hr hc he
  exact ⟨hr.1.1.1.2, hc.1.1.1.2,
    he.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.2, he.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
*In Brief* `1593` entailment: ordained ministry operates in three distinct, irreplaceable
degrees: episcopate, presbyterate, and diaconate.
-/
theorem inBrief_1593_entailed (body : HolyOrdersBody)
    (ht : body.triad.isCanonical = true) :
    body.triad.episcopateDegree = .episcopate ∧
    body.triad.presbyterateDegree = .presbyterate ∧
    body.triad.diaconateDegree = .diaconate ∧
    body.triad.allThreeConferredByOrdination = true ∧
    body.triad.irreplaceableForChurchStructure = true := by
  simp only [OrganicMinistryTriad.isCanonical, Bool.and_eq_true] at ht
  refine ⟨?_, ?_, ?_, ht.1.2, ht.2⟩
  · have hb : (body.triad.episcopateDegree == .episcopate) = true := ht.1.1.1.1.1.1.1
    cases hx : body.triad.episcopateDegree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)
  · have hb : (body.triad.presbyterateDegree == .presbyterate) = true := ht.1.1.1.1.1.1.2
    cases hx : body.triad.presbyterateDegree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)
  · have hb : (body.triad.diaconateDegree == .diaconate) = true := ht.1.1.1.1.1.2
    cases hx : body.triad.diaconateDegree <;> simp [hx] at hb <;> first | rfl | exact absurd hb (by decide)

/--
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
*In Brief* `1594` entailment: bishop receives fullness of Holy Orders, joins episcopal college,
heads the particular Church, and shares apostolic mission under the Pope (via explicit bridge).
-/
theorem inBrief_1594_entailed (body : HolyOrdersBody)
    (bp : PetrineAuthorityBridge_1594)
    (he : body.episcopate.isCanonical = true)
    (hbp : bp.collegeActsUnderPopeAuthority = true ∧ bp.popeIsSuccessorOfPeter = true) :
    body.episcopate.fullnessOfHolyOrders = true ∧
    body.episcopate.inHierarchicalCommunionWithCollege = true ∧
    body.episcopate.visibleHeadOfParticularChurch = true ∧
    bp.collegeActsUnderPopeAuthority = true := by
  simp only [EpiscopateProfile.isCanonical, Bool.and_eq_true] at he
  exact ⟨he.1.1.1.1.1.1.1.1.2, he.1.1.1.1.2, he.1.1.2, hbp.1⟩

/--
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
*In Brief* `1595` entailment: priests are united in sacerdotal dignity yet depend on bishops,
form the `presbyterium`, and receive parish or determinate office charge (via explicit bridge).
-/
theorem inBrief_1595_entailed (body : HolyOrdersBody)
    (bpar : ParishChargeBridge_1595)
    (hp : body.presbyterate.isCanonical = true)
    (hpar : bpar.receivesParishOrDeterminateOfficeFromBishop = true) :
    body.presbyterate.coWorkerOfEpiscopalOrder = true ∧
    body.presbyterate.dependentOnBishopCommunion = true ∧
    body.presbyterate.memberOfDiocesanPresbyterium = true ∧
    bpar.receivesParishOrDeterminateOfficeFromBishop = true := by
  simp only [PresbyterateProfile.isCanonical, Bool.and_eq_true] at hp
  exact ⟨hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.2, hp.1.1.1.2, hpar⟩

/--
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
*In Brief* `1596` entailment: deacons serve without receiving ministerial priesthood,
carrying out word, worship, governance, and charity tasks under the bishop.
-/
theorem inBrief_1596_entailed (body : HolyOrdersBody)
    (hd : body.diaconate.isCanonical = true)
    (hef : body.deaconEffects.isCanonical = true)
    (hdeg : body.deaconEffects.degree = .diaconate) :
    body.diaconate.ordainedUntoPriesthood = false ∧
    body.diaconate.proclaimsGospelAndPreaches = true ∧
    body.diaconate.dedicatesToCharityMinistries = true ∧
    body.deaconEffects.diaconalLiturgyGospelCharityGrace = true := by
  simp only [DiaconateProfile.isCanonical, OrdinationEffects.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true', hdeg] at hd hef
  exact ⟨hd.1.1.1.1.1.1.1.1.1.2, hd.1.1.1.1.2, hd.1.1.1.2, hef.2⟩

/--
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
*In Brief* `1597` entailment: laying on of hands and solemn consecratory prayer confer
Holy Orders and imprint an indelible sacramental character.
-/
theorem inBrief_1597_entailed (body : HolyOrdersBody)
    (hval : body.celebration.isValid = true) :
    body.celebration.essential.layingOnOfHands = true ∧
    body.celebration.essential.consecratoryPrayerSpoken = true ∧
    (evaluateSacrament body.celebration.essential.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament body.celebration.essential.baseConfig).character.indelible = true := by
  simp only [OrdinationCelebration.isValid, Bool.and_eq_true] at hval
  have hess := hval.1.1
  have hch := holyOrders_imprints_character hess
  simp only [HolyOrdersConfig.isValid, Bool.and_eq_true] at hess
  exact ⟨hess.1.1.1.2, hess.1.1.2, hch.1, hch.2.1⟩

/--
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
*In Brief* `1598` entailment: ordinary valid ordination requires a baptized male duly
recognized and called by Church authority alone.
-/
theorem inBrief_1598_entailed (body : HolyOrdersBody) (s : OrdinationSubject)
    (hval : body.celebration.essential.isValid = true)
    (hlink : body.celebration.essential.candidateIsBaptizedMale = s.isValidOrdinand)
    (hcall : s.isDulyCalled = true) :
    s.isBaptized = true ∧
    s.biologicalSex = .male ∧
    s.suitabilityRecognized = true ∧
    s.calledByChurchAuthority = true := by
  have hbm := ordinary_validity_requires_baptized_male hval hlink
  simp only [OrdinationSubject.isDulyCalled, Bool.and_eq_true] at hcall
  exact ⟨hbm.1, hbm.2, hcall.1.1, hcall.1.2⟩

/--
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
*In Brief* `1599` entailment: in the Latin Church, presbyteral candidates normally manifest
free celibacy intention (via explicit bridge certifying discipline).
-/
theorem inBrief_1599_entailed (bcel : LatinPresbyterCelibacyBridge_1599) :
    satisfiesCelibacyDiscipline .latinWest .presbyterate bcel.candidate = true := by
  simp [satisfiesCelibacyDiscipline, bcel.isUnmarried, bcel.freelyAccepts, bcel.publiclyManifests]

/--
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
*In Brief* `1600` entailment: bishops alone validly confer Holy Orders in all three degrees.
-/
theorem inBrief_1600_entailed (body : HolyOrdersBody)
    (hval : body.celebration.essential.isValid = true) :
    body.celebration.essential.baseConfig.minister.role = .bishop :=
  valid_ordination_requires_bishop_in_kernel hval

/-! ## Section 9: Constructive Non-Triviality & State-Separation Witnesses -/

/--
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
Sample valid ministerial intention for ordination witness construction.
-/
def sampleOrdinationIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "conferHolyOrders"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/--
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
Helper constructing a `Kernel.HolyOrdersConfig` for any degree and bishop grace state.
-/
def mkOrdinationConfig (deg : HolyOrdersDegree) (bishopInGrace : Bool := true) : HolyOrdersConfig :=
  { baseConfig :=
      { sacrament := .holyOrders
        matter := { kind := .holyOrders, isProperMatter := true, physicalSign := "layingOnOfHands" }
        form := { kind := .holyOrders, isProperForm := true, trinitarianInvocation := true }
        minister :=
          { role := .bishop
            isInStateOfGrace := bishopInGrace
            hasCanonicalJurisdictionOrNecessity := true }
        intention := sampleOrdinationIntention
        recipient :=
          { isLivingHuman := true
            eligibleRecipient := true
            hasFaithOrEcclesialProxy := true
            freeOfMoralObstacle := true
            openToGrace := true }
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
    degree := deg
    layingOnOfHands := true
    consecratoryPrayerSpoken := true
    candidateIsBaptizedMale := true
    imprintsIndelibleCharacter := true
    actsInPersonaChristiCapitis := deg.isSacerdotal }

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Witness subject 1: baptized, celibate male seminarian in sanctifying grace, not yet ordained.
-/
def sampleLayCandidateInGrace : OrdinationSubject :=
  { isLivingHuman := true
    isBaptized := true
    biologicalSex := .male
    hasSanctifyingGrace := true
    hasIndelibleHolyOrdersCharacter := false
    ordainedDegree := none
    exerciseStatus := .notYetOrdained
    isMarried := false
    freelyAcceptsCelibacy := true
    publicCelibacyIntention := true
    suitabilityRecognized := true
    calledByChurchAuthority := true
    claimsOfficeAsRight := false }

/--
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Witness subject 2: validly ordained priest who fell from grace and was discharged from office,
yet retains baptismal status and indelible Holy Orders character.
-/
def sampleDischargedPriestWithoutGrace : OrdinationSubject :=
  { dischargeFromExercise (applyValidOrdination .presbyterate sampleLayCandidateInGrace) with
    hasSanctifyingGrace := false }

/--
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Witness subject 3: married baptized male eligible for Eastern presbyterate or permanent diaconate.
-/
def sampleMarriedEasternCandidate : OrdinationSubject :=
  { sampleLayCandidateInGrace with
    isMarried := true
    freelyAcceptsCelibacy := false
    publicCelibacyIntention := false }

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
State-separation theorem ruling out boolean collapse between `isBaptized`,
`hasSanctifyingGrace`, `hasIndelibleHolyOrdersCharacter`, and `exerciseStatus`.
-/
theorem grace_baptism_character_independent :
    (sampleLayCandidateInGrace.isBaptized = true ∧
     sampleLayCandidateInGrace.hasSanctifyingGrace = true ∧
     sampleLayCandidateInGrace.hasIndelibleHolyOrdersCharacter = false) ∧
    (sampleDischargedPriestWithoutGrace.isBaptized = true ∧
     sampleDischargedPriestWithoutGrace.hasSanctifyingGrace = false ∧
     sampleDischargedPriestWithoutGrace.hasIndelibleHolyOrdersCharacter = true ∧
     sampleDischargedPriestWithoutGrace.exerciseStatus = .dischargedOrProhibited) ∧
    sampleLayCandidateInGrace ≠ sampleDischargedPriestWithoutGrace := by
  decide

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Constructive witness contrasting Latin vs. Eastern discipline for a married candidate
while preserving valid ordinand status across both traditions.
-/
theorem east_west_celibacy_discipline_witness :
    sampleMarriedEasternCandidate.isValidOrdinand = true ∧
    satisfiesCelibacyDiscipline .easternChurches .presbyterate sampleMarriedEasternCandidate = true ∧
    satisfiesCelibacyDiscipline .latinWest .presbyterate sampleMarriedEasternCandidate = false ∧
    satisfiesCelibacyDiscipline .latinWest .diaconate sampleMarriedEasternCandidate true = true ∧
    satisfiesCelibacyDiscipline .latinWest .episcopate sampleMarriedEasternCandidate = false := by
  decide

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Concrete non-trivial witness confirming validity across all three degrees and independence
from the consecrating bishop's personal state of grace.
-/
theorem three_degrees_and_ex_opere_operato_witness :
    (mkOrdinationConfig .episcopate true).isValid = true ∧
    (mkOrdinationConfig .presbyterate false).isValid = true ∧
    (mkOrdinationConfig .diaconate true).isValid = true ∧
    (mkOrdinationConfig .episcopate true).degree.isSacerdotal = true ∧
    (mkOrdinationConfig .presbyterate false).degree.isSacerdotal = true ∧
    (mkOrdinationConfig .diaconate true).degree.isSacerdotal = false := by
  decide

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Canonical inhabited witness of the full `HolyOrdersBody` bundle.
-/
def canonicalHolyOrdersBody : HolyOrdersBody :=
  { initiation :=
      { baptismKind := .baptism
        confirmationKind := .confirmation
        eucharistKind := .eucharist
        groundsCommonHolinessVocation := true
        groundsEvangelizingMission := true
        grantsPilgrimSpiritualGrace := true }
    serviceProfile :=
      { sacrament := .holyOrders
        isOrderedToOthersSalvation := true
        buildsUpPeopleOfGod := true
        personalSalvationViaService := true
        presupposesBaptismAndConfirmation := true
        consecratesForParticularMission := true }
    concept :=
      { targetOrder := .ordoPresbyterorum
        continuesApostolicMission := true
        confersSacredPowerFromChrist := true
        merelyCommunityElection := false
        isSettingApartConsecratio := true
        visibleSignLayingHandsAndPrayer := true }
    oldCovenant :=
      { tribeOfLeviSetApart := true
        actsForPeopleTowardGod := true
        proclaimsWordAndSacrifices := true
        repeatsSacrificesCeaselessly := true
        achievesDefinitiveSanctification := false
        prefiguresEpiscopate := .aaronAndLevites
        prefiguresPresbyterate := .seventyElders
        prefiguresDiaconate := .aaronAndLevites }
    christPriesthood :=
      { sourceMode := .christUniqueSource
        prefiguredBy := .melchizedek
        isUniqueMediator := true
        onceForAllRedemptiveSacrifice := true
        perfectsSanctifiedDefinitively := true
        madePresentInEucharist := true
        ministerialParticipationDiminishesUniqueness := false
        truePriestIsChristAlone := true }
    twoPriesthoods :=
      { commonMode := .commonBaptismal
        ministerialMode := .ministerialHierarchical
        bothShareOnePriesthoodOfChrist := true
        orderedOneToAnother := true
        differEssentially := true
        commonUnfoldsBaptismalGrace := true
        ministerialServesCommon := true
        transmittedByOwnSacrament := true }
    representation :=
      { actsInPersonaChristiCapitis := true
        bishopLivingImageOfFather := true
        preservedFromAllHumanWeakness := false
        spiritGuaranteesSacraments := true
        spiritGuaranteesAllPersonalActs := false
        personalSinCanHarmApostolicFruit := true
        serviceMeasuredByChristHumility := true
        actsInNameOfWholeChurch := true
        isMereCommunityDelegate := false
        representsChurchBecauseRepresentsChrist := true }
    triad :=
      { episcopateDegree := .episcopate
        presbyterateDegree := .presbyterate
        diaconateDegree := .diaconate
        allThreeConferredByOrdination := true
        irreplaceableForChurchStructure := true }
    episcopate :=
      { degree := .episcopate
        inApostolicSuccession := true
        transmitsGiftOfSpirit := true
        fullnessOfHolyOrders := true
        confersTeachingOffice := true
        confersSanctifyingOffice := true
        confersRulingOffice := true
        inHierarchicalCommunionWithCollege := true
        interventionOfBishopOfRomeForLawfulness := true
        visibleHeadOfParticularChurch := true
        collegialSolicitudeForAllChurches := true
        specialEucharisticPresidency := true }
    presbyterate :=
      { degree := .presbyterate
        coWorkerOfEpiscopalOrder := true
        hasSupremePontificalDegree := false
        presupposesInitiationSacraments := true
        actsInPersonaChristiCapitis := true
        universalMissionScope := true
        supremeExerciseInEucharist := true
        memberOfDiocesanPresbyterium := true
        dependentOnBishopCommunion := true
        promiseOfObedienceAndPeace := true
        presbytersImposeHandsAfterBishop := true }
    diaconate :=
      { degree := .diaconate
        ordainedUntoPriesthood := false
        onlyBishopLaysHands := true
        imprintsIndelibleCharacter := true
        assistsInEucharistAndCommunion := true
        assistsAtMarriagesAndFunerals := true
        proclaimsGospelAndPreaches := true
        dedicatesToCharityMinistries := true
        restoredAsPermanentRankInLatin := true
        alwaysMaintainedInEast := true
        canBeConferredOnMarriedMen := true }
    celebration :=
      { essential := mkOrdinationConfig .presbyterate
        setting :=
          { degree := .presbyterate
            preferablyOnSunday := true
            inCathedralWithSolemnity := true
            broadFaithfulParticipation := true
            withinEucharisticLiturgy := true }
        tradition := .latinWest
        preparatoryRites := [.presentationAndElection, .bishopInstruction,
          .candidateExamination, .litanyOfSaints]
        explanatoryRites := [.chrismAnointing, .patenAndChalice]
        settingMatchesDegree := rfl
        bishopImposesHandsOnHead := true
        consecratoryPrayerAsksSpiritGifts := true }
    bishopEffects :=
      { degree := .episcopate
        configuresToChristPriestTeacherPastor := true
        episcopalGoverningStrengthGrace := true
        episcopalPreferentialLoveForPoor := true
        presbyteralAltarAndWordGrace := false
        presbyteralSacrificeAndRebirthGrace := false
        diaconalLiturgyGospelCharityGrace := false
        callsMinisterToConversionAndPurity := true }
    presbyterEffects :=
      { degree := .presbyterate
        configuresToChristPriestTeacherPastor := true
        episcopalGoverningStrengthGrace := false
        episcopalPreferentialLoveForPoor := false
        presbyteralAltarAndWordGrace := true
        presbyteralSacrificeAndRebirthGrace := true
        diaconalLiturgyGospelCharityGrace := false
        callsMinisterToConversionAndPurity := true }
    deaconEffects :=
      { degree := .diaconate
        configuresToChristPriestTeacherPastor := true
        episcopalGoverningStrengthGrace := false
        episcopalPreferentialLoveForPoor := false
        presbyteralAltarAndWordGrace := false
        presbyteralSacrificeAndRebirthGrace := false
        diaconalLiturgyGospelCharityGrace := true
        callsMinisterToConversionAndPurity := true } }

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
End-to-end verification theorem exercising all eleven `B43` *In Brief* entailments
on `canonicalHolyOrdersBody` with explicit typed bridge instances.
-/
theorem inBrief_B43_all_entailed :
    let body := canonicalHolyOrdersBody
    let b1590 : PaulineApostolicTestimonyBridge_1590 :=
      { timothyGiftByLayingHands := true
        bishopOfficeCalledNoble := true
        titusAppointsPresbytersInTowns := true }
    let b1594 : PetrineAuthorityBridge_1594 :=
      { collegeActsUnderPopeAuthority := true
        popeIsSuccessorOfPeter := true }
    let b1595 : ParishChargeBridge_1595 :=
      { receivesParishOrDeterminateOfficeFromBishop := true }
    let b1599 : LatinPresbyterCelibacyBridge_1599 :=
      { candidate := sampleLayCandidateInGrace
        isUnmarried := rfl
        freelyAccepts := rfl
        publiclyManifests := rfl }
    body.initiation.isCanonical = true ∧
    body.serviceProfile.isCanonical = true ∧
    body.concept.visibleSignLayingHandsAndPrayer = true ∧
    b1590.timothyGiftByLayingHands = true ∧
    body.twoPriesthoods.differEssentially = true ∧
    body.triad.irreplaceableForChurchStructure = true ∧
    b1594.collegeActsUnderPopeAuthority = true ∧
    b1595.receivesParishOrDeterminateOfficeFromBishop = true ∧
    body.diaconate.ordainedUntoPriesthood = false ∧
    (evaluateSacrament body.celebration.essential.baseConfig).character.indelible = true ∧
    sampleLayCandidateInGrace.isBaptized = true ∧
    sampleLayCandidateInGrace.biologicalSex = .male ∧
    satisfiesCelibacyDiscipline .latinWest .presbyterate b1599.candidate = true ∧
    body.celebration.essential.baseConfig.minister.role = .bishop := by
  have h1590 := inBrief_1590_entailed canonicalHolyOrdersBody
    { timothyGiftByLayingHands := true
      bishopOfficeCalledNoble := true
      titusAppointsPresbytersInTowns := true }
    (by decide) ⟨rfl, rfl, rfl⟩
  have h1591 := inBrief_1591_entailed canonicalHolyOrdersBody (by decide) (by decide)
  have h1592 := inBrief_1592_entailed canonicalHolyOrdersBody (by decide) (by decide) (by decide)
  have h1593 := inBrief_1593_entailed canonicalHolyOrdersBody (by decide)
  have h1594 := inBrief_1594_entailed canonicalHolyOrdersBody
    { collegeActsUnderPopeAuthority := true, popeIsSuccessorOfPeter := true }
    (by decide) ⟨rfl, rfl⟩
  have h1595 := inBrief_1595_entailed canonicalHolyOrdersBody
    { receivesParishOrDeterminateOfficeFromBishop := true }
    (by decide) rfl
  have h1596 := inBrief_1596_entailed canonicalHolyOrdersBody (by decide) (by decide) rfl
  have h1597 := inBrief_1597_entailed canonicalHolyOrdersBody (by decide)
  have h1598 := inBrief_1598_entailed canonicalHolyOrdersBody sampleLayCandidateInGrace
    (by decide) (by decide) (by decide)
  have h1599 := inBrief_1599_entailed
    { candidate := sampleLayCandidateInGrace
      isUnmarried := rfl
      freelyAccepts := rfl
      publiclyManifests := rfl }
  have h1600 := inBrief_1600_entailed canonicalHolyOrdersBody (by decide)
  exact ⟨by decide, by decide, h1590.1, h1590.2.1, h1592.1, h1593.2.2.2.2,
    h1594.2.2.2, h1595.2.2.2, h1596.1, h1597.2.2.2, h1598.1, h1598.2.1, h1599, h1600⟩

/-! ## Section 10: Exhaustive Structural Provenance Anchoring (`CCC 1533..1600`, `68/68`) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL
@provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1563 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1565 span=0..388 register=R2_SACRAMENTAL
@provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL
@provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL
@provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL
@provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
@provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL
@provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL
@provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Exhaustive list of all 68 `ProvenanceSpan` records for `P2_12_HolyOrders`.
-/
def holyOrdersSpans : List ProvenanceSpan :=
  [ { cccId := 1533, spanStart := 0, spanEnd := 335, register := .R2_SACRAMENTAL }
  , { cccId := 1534, spanStart := 0, spanEnd := 281, register := .R2_SACRAMENTAL }
  , { cccId := 1535, spanStart := 0, spanEnd := 437, register := .R2_SACRAMENTAL }
  , { cccId := 1536, spanStart := 0, spanEnd := 447, register := .R2_SACRAMENTAL }
  , { cccId := 1537, spanStart := 0, spanEnd := 488, register := .R2_SACRAMENTAL }
  , { cccId := 1538, spanStart := 0, spanEnd := 809, register := .R2_SACRAMENTAL }
  , { cccId := 1539, spanStart := 0, spanEnd := 434, register := .R2_SACRAMENTAL }
  , { cccId := 1540, spanStart := 0, spanEnd := 326, register := .R2_SACRAMENTAL }
  , { cccId := 1541, spanStart := 0, spanEnd := 601, register := .R2_SACRAMENTAL }
  , { cccId := 1542, spanStart := 0, spanEnd := 364, register := .R2_SACRAMENTAL }
  , { cccId := 1543, spanStart := 0, spanEnd := 533, register := .R2_SACRAMENTAL }
  , { cccId := 1544, spanStart := 0, spanEnd := 475, register := .R1_ONTOLOGY }
  , { cccId := 1545, spanStart := 0, spanEnd := 373, register := .R1_ONTOLOGY }
  , { cccId := 1546, spanStart := 0, spanEnd := 439, register := .R2_SACRAMENTAL }
  , { cccId := 1547, spanStart := 0, spanEnd := 759, register := .R2_SACRAMENTAL }
  , { cccId := 1548, spanStart := 0, spanEnd := 822, register := .R2_SACRAMENTAL }
  , { cccId := 1549, spanStart := 0, spanEnd := 310, register := .R2_SACRAMENTAL }
  , { cccId := 1550, spanStart := 0, spanEnd := 538, register := .R2_SACRAMENTAL }
  , { cccId := 1551, spanStart := 0, spanEnd := 655, register := .R2_SACRAMENTAL }
  , { cccId := 1552, spanStart := 0, spanEnd := 286, register := .R2_SACRAMENTAL }
  , { cccId := 1553, spanStart := 0, spanEnd := 699, register := .R2_SACRAMENTAL }
  , { cccId := 1554, spanStart := 0, spanEnd := 1011, register := .R2_SACRAMENTAL }
  , { cccId := 1555, spanStart := 0, spanEnd := 395, register := .R2_SACRAMENTAL }
  , { cccId := 1556, spanStart := 0, spanEnd := 294, register := .R2_SACRAMENTAL }
  , { cccId := 1557, spanStart := 0, spanEnd := 324, register := .R2_SACRAMENTAL }
  , { cccId := 1558, spanStart := 0, spanEnd := 640, register := .R2_SACRAMENTAL }
  , { cccId := 1559, spanStart := 0, spanEnd := 613, register := .R2_SACRAMENTAL }
  , { cccId := 1560, spanStart := 0, spanEnd := 472, register := .R2_SACRAMENTAL }
  , { cccId := 1561, spanStart := 0, spanEnd := 255, register := .R2_SACRAMENTAL }
  , { cccId := 1562, spanStart := 0, spanEnd := 583, register := .R2_SACRAMENTAL }
  , { cccId := 1563, spanStart := 0, spanEnd := 523, register := .R2_SACRAMENTAL }
  , { cccId := 1564, spanStart := 0, spanEnd := 517, register := .R2_SACRAMENTAL }
  , { cccId := 1565, spanStart := 0, spanEnd := 388, register := .R2_SACRAMENTAL }
  , { cccId := 1566, spanStart := 0, spanEnd := 605, register := .R2_SACRAMENTAL }
  , { cccId := 1567, spanStart := 0, spanEnd := 906, register := .R2_SACRAMENTAL }
  , { cccId := 1568, spanStart := 0, spanEnd := 422, register := .R2_SACRAMENTAL }
  , { cccId := 1569, spanStart := 0, spanEnd := 319, register := .R2_SACRAMENTAL }
  , { cccId := 1570, spanStart := 0, spanEnd := 611, register := .R2_SACRAMENTAL }
  , { cccId := 1571, spanStart := 0, spanEnd := 734, register := .R2_SACRAMENTAL }
  , { cccId := 1572, spanStart := 0, spanEnd := 451, register := .R2_SACRAMENTAL }
  , { cccId := 1573, spanStart := 0, spanEnd := 322, register := .R2_SACRAMENTAL }
  , { cccId := 1574, spanStart := 0, spanEnd := 1235, register := .R2_SACRAMENTAL }
  , { cccId := 1575, spanStart := 0, spanEnd := 410, register := .R2_SACRAMENTAL }
  , { cccId := 1576, spanStart := 0, spanEnd := 342, register := .R2_SACRAMENTAL }
  , { cccId := 1577, spanStart := 0, spanEnd := 545, register := .R2_SACRAMENTAL }
  , { cccId := 1578, spanStart := 0, spanEnd := 422, register := .R2_SACRAMENTAL }
  , { cccId := 1579, spanStart := 0, spanEnd := 554, register := .R2_SACRAMENTAL }
  , { cccId := 1580, spanStart := 0, spanEnd := 568, register := .R2_SACRAMENTAL }
  , { cccId := 1581, spanStart := 0, spanEnd := 286, register := .R2_SACRAMENTAL }
  , { cccId := 1582, spanStart := 0, spanEnd := 237, register := .R2_SACRAMENTAL }
  , { cccId := 1583, spanStart := 0, spanEnd := 374, register := .R2_SACRAMENTAL }
  , { cccId := 1584, spanStart := 0, spanEnd := 606, register := .R2_SACRAMENTAL }
  , { cccId := 1585, spanStart := 0, spanEnd := 153, register := .R2_SACRAMENTAL }
  , { cccId := 1586, spanStart := 0, spanEnd := 1231, register := .R2_SACRAMENTAL }
  , { cccId := 1587, spanStart := 0, spanEnd := 737, register := .R2_SACRAMENTAL }
  , { cccId := 1588, spanStart := 0, spanEnd := 238, register := .R2_SACRAMENTAL }
  , { cccId := 1589, spanStart := 0, spanEnd := 1193, register := .R2_SACRAMENTAL }
  , { cccId := 1590, spanStart := 0, spanEnd := 391, register := .R2_SACRAMENTAL }
  , { cccId := 1591, spanStart := 0, spanEnd := 460, register := .R2_SACRAMENTAL }
  , { cccId := 1592, spanStart := 0, spanEnd := 327, register := .R2_SACRAMENTAL }
  , { cccId := 1593, spanStart := 0, spanEnd := 371, register := .R2_SACRAMENTAL }
  , { cccId := 1594, spanStart := 0, spanEnd := 384, register := .R2_SACRAMENTAL }
  , { cccId := 1595, spanStart := 0, spanEnd := 400, register := .R2_SACRAMENTAL }
  , { cccId := 1596, spanStart := 0, spanEnd := 337, register := .R2_SACRAMENTAL }
  , { cccId := 1597, spanStart := 0, spanEnd := 257, register := .R2_SACRAMENTAL }
  , { cccId := 1598, spanStart := 0, spanEnd := 266, register := .R2_SACRAMENTAL }
  , { cccId := 1599, spanStart := 0, spanEnd := 267, register := .R2_SACRAMENTAL }
  , { cccId := 1600, spanStart := 0, spanEnd := 75, register := .R2_SACRAMENTAL } ]

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Slice of `p2Chunk09` and `p2Chunk10` holding `CCC 1533..1600` (`68` nodes).
-/
def holyOrdersNodes : List ParagraphNode :=
  p2Chunk09.drop 17 ++ p2Chunk10.take 35

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
All 68 `holyOrdersSpans` match consecutive IDs `1533..1600` and pass `ProvenanceSpan.fitsNode`
against the exact corresponding `ParagraphNode` in `holyOrdersNodes`.
-/
theorem holyOrdersSpans_fit_pillar2 :
    holyOrdersSpans.length = 68 ∧
    holyOrdersNodes.length = 68 ∧
    holyOrdersSpans.map (·.cccId) = List.range' 1533 68 ∧
    (List.zip holyOrdersSpans holyOrdersNodes).all (fun p => p.1.fitsNode p.2) = true := by
  decide

end FormalCCC.BlindA.Pillar2.HolyOrders
