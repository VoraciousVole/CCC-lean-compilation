import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Track B (Epistemically Isolated) Autoformalization of `P2_12_HolyOrders`:
Chapter introduction (`CCC 1533..1535`), Article 6 body (`CCC 1536..1589`),
and *In Brief* summary (`CCC 1590..1600`, `inBriefBlock_43` / `B43`).

Register partition (68 paragraphs total, `R3 = 0`, `R4 = 0`):
- `R1_ONTOLOGY` (2): `1544, 1545`
- `R2_SACRAMENTAL` (66): `1533..1543, 1546..1600`

Track-B algebraic/record modeling principles:
- Uses `Kernel.HolyOrdersDegree` and `Kernel.HolyOrdersConfig` alongside an
  independent record-level ordination evaluator separating ontological validity
  (`isValidOrdination`), canonical liceity (`isLicitOrdination`), and degree-specific
  sacramental grace.
- Strictly separates `isBaptized`, `hasIndelibleOrdersCharacter`, and
  `hasSanctifyingGrace` inside `OrdainedPersonState`, proving that grave sin clears
  grace while preserving character, and canonical discharge restricts exercise
  without erasing the permanent imprint.
- Separates ecclesiastical celibacy discipline (`latinChurch` vs `easternChurches`)
  from ontological validity, while blocking post-ordination marriage in both traditions.
- Proves all eleven `B43` (`1590..1600`) *In Brief* entailment theorems under an
  explicit typed bridge record (`B43BridgeHypotheses`).
- Zero incomplete proofs, zero custom postulates, zero single-element collapses,
  zero vacuous propositions, and zero pastoral anchor inhabitants (`R4 = 0`).
-/

namespace FormalCCC.BlindB.Pillar2.HolyOrders

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ==========================================================================
    SECTION 1: Cluster Reference, `B43` Alignment, & Chapter Framing
    ========================================================================== -/

/-! @provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL -/
/-- Cluster descriptor for `P2_12_HolyOrders` (`CCC 1533..1600`). -/
def clusterRef : ClusterRef :=
  { clusterId := "P2_12_HolyOrders"
    pillar := 2
    startId := 1533
    endId := 1600
    dominantRegister := .R2_SACRAMENTAL }

/-! @provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL -/
/-- Cluster range stays strictly within Pillar 2 bounds (`1066..1690`). -/
theorem clusterRef_valid : clusterRef.isValid = true := rfl

/-! @provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL -/
/-- Alignment with structural `inBriefBlock_43` (`B43`: body `1536..1589`, ib `1590..1600`). -/
theorem inBriefBlock_B43_aligned :
    inBriefBlock_43.blockId = "B43" ∧
    inBriefBlock_43.pillar = 2 ∧
    inBriefBlock_43.bodyIds = List.range' 1536 54 ∧
    inBriefBlock_43.inBriefIds = List.range' 1590 11 ∧
    inBriefBlock_43.bodyIds.length = 54 ∧
    inBriefBlock_43.inBriefIds.length = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL -/
/-- Orientation profile contrasting initiation and service-of-communion sacraments. -/
structure ServiceSacramentOrientation where
  sacrament : SacramentKind
  groundsCommonVocation : Bool
  orderedToOthersSalvation : Bool
  requiresPriorInitiation : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL -/
/-- Canonical orientation mapping for the seven sacraments (`CCC 1533..1535`). -/
def sacramentOrientation (s : SacramentKind) : ServiceSacramentOrientation :=
  match s with
  | .baptism | .confirmation | .eucharist =>
    { sacrament := s
      groundsCommonVocation := true
      orderedToOthersSalvation := false
      requiresPriorInitiation := false }
  | .penance | .anointingOfSick =>
    { sacrament := s
      groundsCommonVocation := false
      orderedToOthersSalvation := false
      requiresPriorInitiation := true }
  | .holyOrders | .matrimony =>
    { sacrament := s
      groundsCommonVocation := false
      orderedToOthersSalvation := true
      requiresPriorInitiation := true }

/-! @provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL -/
/-- Holy Orders and Matrimony both belong to `serviceOfCommunion` and presuppose initiation. -/
theorem service_sacraments_orientation (s : SacramentKind)
    (hs : s.category = .serviceOfCommunion) :
    (sacramentOrientation s).orderedToOthersSalvation = true ∧
    (sacramentOrientation s).requiresPriorInitiation = true := by
  cases s <;> simp [SacramentKind.category, sacramentOrientation] at hs ⊢

/-! @provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL -/
/-- Apostolic ministry perpetuation profile for Holy Orders (`CCC 1536`). -/
structure ApostolicMinistrySpec where
  continuesApostolicMission : Bool
  enduresUntilEndOfTime : Bool
  degreeCount : Nat
  includesEpiscopate : Bool
  includesPresbyterate : Bool
  includesDiaconate : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL -/
/-- Canonical apostolic ministry specification for Holy Orders. -/
def canonicalApostolicMinistry : ApostolicMinistrySpec :=
  { continuesApostolicMission := true
    enduresUntilEndOfTime := true
    degreeCount := 3
    includesEpiscopate := true
    includesPresbyterate := true
    includesDiaconate := true }

/-! @provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL -/
/-- Historical ecclesial bodies (*ordines*) attested in Tradition (`CCC 1537`). -/
inductive EcclesialOrdoKind where
  | episcoporum
  | presbyterorum
  | diaconorum
  | catechumenorum
  | virginum
  | coniugatorum
  | viduarum
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL -/
/-- Only the three hierarchical orders are conferred by the sacrament of Holy Orders. -/
def EcclesialOrdoKind.isSacramentalOrder : EcclesialOrdoKind → Bool
  | .episcoporum | .presbyterorum | .diaconorum => true
  | .catechumenorum | .virginum | .coniugatorum | .viduarum => false

/-! @provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL -/
/-- Map each sacramental `EcclesialOrdoKind` to `Kernel.HolyOrdersDegree`. -/
def EcclesialOrdoKind.toDegree? : EcclesialOrdoKind → Option HolyOrdersDegree
  | .episcoporum => some .episcopate
  | .presbyterorum => some .presbyterate
  | .diaconorum => some .diaconate
  | _ => none

/-! @provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL -/
/-- Modes of designating or incorporating a person into an ecclesial role (`CCC 1538`). -/
inductive DesignationMode where
  | sacramentalOrdination
  | communityElection
  | delegatedMandate
  | simpleBlessing
  | civilAppointment
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL -/
/-- Effect record for an incorporation rite distinguishing *sacra potestas* from delegation. -/
structure IncorporationEffect where
  mode : DesignationMode
  confersHolySpiritGift : Bool
  confersSacraPotestas : Bool
  isConsecratioSettingApart : Bool
  hasLayingOnOfHandsAndPrayer : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL -/
/-- Sacramental ordination confers Spirit-given *sacra potestas* beyond mere election. -/
def evaluatesIncorporation (m : DesignationMode) : IncorporationEffect :=
  match m with
  | .sacramentalOrdination =>
    { mode := m
      confersHolySpiritGift := true
      confersSacraPotestas := true
      isConsecratioSettingApart := true
      hasLayingOnOfHandsAndPrayer := true }
  | _ =>
    { mode := m
      confersHolySpiritGift := false
      confersSacraPotestas := false
      isConsecratioSettingApart := false
      hasLayingOnOfHandsAndPrayer := false }

/-! @provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL -/
/-- Only sacramental ordination—not election, delegation, or blessing—confers *sacra potestas*. -/
theorem sacra_potestas_iff_ordination (m : DesignationMode) :
    (evaluatesIncorporation m).confersSacraPotestas = true ↔ m = .sacramentalOrdination := by
  cases m <;> decide

/-! @provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL -/
/-- Old Covenant prefiguration record contrasted with definitive salvation in Christ (`CCC 1539..1543`). -/
structure OldCovenantMinistry where
  tribeSetApart : Bool
  offersRepeatedSacrifices : Bool
  effectsDefinitiveSanctification : Bool
  prefiguresEpiscopalOrder : Bool
  prefiguresPresbyteralOrder : Bool
  prefiguresDiaconalOrder : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL -/
/-- Canonical summary of Levitical/Aaronic/elder prefiguration across the three liturgical prefaces. -/
def canonicalOldCovenantMinistry : OldCovenantMinistry :=
  { tribeSetApart := true
    offersRepeatedSacrifices := true
    effectsDefinitiveSanctification := false
    prefiguresEpiscopalOrder := true
    prefiguresPresbyteralOrder := true
    prefiguresDiaconalOrder := true }

/-! @provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL -/
/-- The Old Covenant ministry prefigures all three New Covenant orders yet lacks definitive salvation. -/
theorem old_covenant_prefigures_yet_incomplete :
    canonicalOldCovenantMinistry.prefiguresEpiscopalOrder = true ∧
    canonicalOldCovenantMinistry.prefiguresPresbyteralOrder = true ∧
    canonicalOldCovenantMinistry.prefiguresDiaconalOrder = true ∧
    canonicalOldCovenantMinistry.offersRepeatedSacrifices = true ∧
    canonicalOldCovenantMinistry.effectsDefinitiveSanctification = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 2: `R1_ONTOLOGY` — Christ's Unique Priesthood & Representation
    ========================================================================== -/

/-! @provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY -/
/--
Ontological architecture of the one priesthood of Christ (`CCC 1544..1545`):
one mediator, Melchizedek fulfillment, one unrepeatable cross-sacrifice, and
sacramental re-presentation that preserves uniqueness without multiplying victims.
-/
structure UniquePriesthoodOntology where
  SacrificeAct : Type
  PriestAgent : Type
  christCrossSacrifice : SacrificeAct
  eucharisticCelebration : SacrificeAct
  distinctRitualMoment : christCrossSacrifice ≠ eucharisticCelebration
  christHighPriest : PriestAgent
  ordainedMinister : PriestAgent
  distinctAgent : christHighPriest ≠ ordainedMinister
  isTrueSourcePriest : PriestAgent → Prop
  participatesAsMinister : PriestAgent → Prop
  onlyChristIsSource : ∀ a, isTrueSourcePriest a ↔ a = christHighPriest
  ministerParticipatesWithoutRivalry :
    participatesAsMinister ordainedMinister ∧ ¬ isTrueSourcePriest ordainedMinister
  fulfilledMelchizedekFigure : Bool
  onceForAllPerfected : Bool
  madePresentInEucharist : Bool
  diminishesUniqueness : Bool
  uniquenessPreserved : diminishesUniqueness = false

/-! @provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY -/
/-- Canonical carrier for unique priesthood witness (`CCC 1544..1545`). -/
inductive CanonicalSacrificeMoment where
  | calvaryOnceForAll
  | eucharisticMemorial
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY -/
/-- Canonical carrier separating Christ as source priest from his human minister. -/
inductive CanonicalPriestRole where
  | christSourcePriest
  | ordainedHumanMinister
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY -/
/-! @provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY -/
/-- Constructive witness for `UniquePriesthoodOntology` ruling out collapse. -/
def canonicalUniquePriesthood : UniquePriesthoodOntology where
  SacrificeAct := CanonicalSacrificeMoment
  PriestAgent := CanonicalPriestRole
  christCrossSacrifice := .calvaryOnceForAll
  eucharisticCelebration := .eucharisticMemorial
  distinctRitualMoment := by intro h; cases h
  christHighPriest := .christSourcePriest
  ordainedMinister := .ordainedHumanMinister
  distinctAgent := by intro h; cases h
  isTrueSourcePriest := fun a => a = .christSourcePriest
  participatesAsMinister := fun a => a = .ordainedHumanMinister
  onlyChristIsSource := fun _ => Iff.rfl
  ministerParticipatesWithoutRivalry := ⟨rfl, by intro h; cases h⟩
  fulfilledMelchizedekFigure := true
  onceForAllPerfected := true
  madePresentInEucharist := true
  diminishesUniqueness := false
  uniquenessPreserved := rfl

/-! @provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY -/
/-- Ministerial participation never turns the human minister into a rival source priest. -/
theorem minister_not_rival_source_priest (u : UniquePriesthoodOntology) :
    u.participatesAsMinister u.ordainedMinister ∧
    ¬ u.isTrueSourcePriest u.ordainedMinister ∧
    u.christHighPriest ≠ u.ordainedMinister ∧
    u.diminishesUniqueness = false :=
  ⟨u.ministerParticipatesWithoutRivalry.1,
   u.ministerParticipatesWithoutRivalry.2,
   u.distinctAgent,
   u.uniquenessPreserved⟩

/-! @provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL -/
/-- The two distinct modes of participating in Christ's single priesthood (`CCC 1546..1547`). -/
inductive PriesthoodParticipationMode where
  | commonBaptismal
  | ministerialHierarchical
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL -/
/-- Structural profile differentiating common and ministerial priesthood in essence. -/
structure PriesthoodModeProfile where
  mode : PriesthoodParticipationMode
  transmittedByInitiation : Bool
  transmittedByHolyOrders : Bool
  confersSacraPotestas : Bool
  unfoldsBaptismalGrace : Bool
  servesOtherMode : Bool
  orderedToOneAnother : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL -/
/-- Canonical profile for both modes of participation in Christ's priesthood. -/
def priesthoodProfile (m : PriesthoodParticipationMode) : PriesthoodModeProfile :=
  match m with
  | .commonBaptismal =>
    { mode := m
      transmittedByInitiation := true
      transmittedByHolyOrders := false
      confersSacraPotestas := false
      unfoldsBaptismalGrace := true
      servesOtherMode := false
      orderedToOneAnother := true }
  | .ministerialHierarchical =>
    { mode := m
      transmittedByInitiation := false
      transmittedByHolyOrders := true
      confersSacraPotestas := true
      unfoldsBaptismalGrace := false
      servesOtherMode := true
      orderedToOneAnother := true }

/-! @provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL -/
/-- Common and ministerial priesthood differ essentially rather than merely in degree. -/
theorem common_and_ministerial_differ_essentially :
    (priesthoodProfile .commonBaptismal).confersSacraPotestas = false ∧
    (priesthoodProfile .ministerialHierarchical).confersSacraPotestas = true ∧
    (priesthoodProfile .ministerialHierarchical).servesOtherMode = true ∧
    (priesthoodProfile .commonBaptismal).orderedToOneAnother = true ∧
    (priesthoodProfile .ministerialHierarchical).orderedToOneAnother = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL -/
/-- Representation model for *in persona Christi Capitis* and *in nomine Ecclesiae* (`CCC 1548..1553`). -/
structure MinisterialRepresentation where
  actsInPersonaChristiCapitis : Bool
  bishopIsTyposTouPatros : Bool
  actsInNameOfWholeChurch : Bool
  isMereCommunityDelegate : Bool
  sacramentalActsGuaranteedBySpirit : Bool
  allPersonalActsInfallible : Bool
  authorityMeasuredByService : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL -/
/-- Canonical representation profile combining head-representation with human fallibility. -/
def canonicalRepresentation : MinisterialRepresentation :=
  { actsInPersonaChristiCapitis := true
    bishopIsTyposTouPatros := true
    actsInNameOfWholeChurch := true
    isMereCommunityDelegate := false
    sacramentalActsGuaranteedBySpirit := true
    allPersonalActsInfallible := false
    authorityMeasuredByService := true }

/-! @provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL -/
/-- Ministerial acts are grounded in Christ (not delegation), with sacramental guarantee distinct from impeccability. -/
theorem representation_not_delegation_and_not_impeccable :
    canonicalRepresentation.actsInPersonaChristiCapitis = true ∧
    canonicalRepresentation.actsInNameOfWholeChurch = true ∧
    canonicalRepresentation.isMereCommunityDelegate = false ∧
    canonicalRepresentation.sacramentalActsGuaranteedBySpirit = true ∧
    canonicalRepresentation.allPersonalActsInfallible = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 3: The Three Degrees — Episcopate, Presbyterate, Diaconate
    ========================================================================== -/

/-! @provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL -/
/-- The three *munera* of ordained ministry (`CCC 1558, 1592`). -/
inductive MunusKind where
  | docendi
  | liturgicum
  | regendi
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1563 span=0..523 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1565 span=0..388 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL -/
/-- Comprehensive degree profile indexed by `Kernel.HolyOrdersDegree` (`CCC 1554..1571`). -/
structure DegreeProfile where
  degree : HolyOrdersDegree
  isSacerdotal : Bool
  confersFullnessOfOrders : Bool
  inApostolicSuccession : Bool
  requiresPapalInterventionForLawfulOrdination : Bool
  dependsOnBishopForExercise : Bool
  actsInPersonaChristiCapitis : Bool
  configuresToChristServant : Bool
  onlyBishopLaysHandsSign : Bool
  hasUniversalMissionDimension : Bool
  supremeExerciseInEucharist : Bool
  permanentMarriedOptionPermitted : Bool
  munera : List MunusKind
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL -/
/-- Canonical profile assignment for episcopate, presbyterate, and diaconate. -/
def degreeProfile (d : HolyOrdersDegree) : DegreeProfile :=
  match d with
  | .episcopate =>
    { degree := .episcopate
      isSacerdotal := true
      confersFullnessOfOrders := true
      inApostolicSuccession := true
      requiresPapalInterventionForLawfulOrdination := true
      dependsOnBishopForExercise := false
      actsInPersonaChristiCapitis := true
      configuresToChristServant := false
      onlyBishopLaysHandsSign := false
      hasUniversalMissionDimension := true
      supremeExerciseInEucharist := true
      permanentMarriedOptionPermitted := false
      munera := [.docendi, .liturgicum, .regendi] }
  | .presbyterate =>
    { degree := .presbyterate
      isSacerdotal := true
      confersFullnessOfOrders := false
      inApostolicSuccession := false
      requiresPapalInterventionForLawfulOrdination := false
      dependsOnBishopForExercise := true
      actsInPersonaChristiCapitis := true
      configuresToChristServant := false
      onlyBishopLaysHandsSign := false
      hasUniversalMissionDimension := true
      supremeExerciseInEucharist := true
      permanentMarriedOptionPermitted := false
      munera := [.docendi, .liturgicum, .regendi] }
  | .diaconate =>
    { degree := .diaconate
      isSacerdotal := false
      confersFullnessOfOrders := false
      inApostolicSuccession := false
      requiresPapalInterventionForLawfulOrdination := false
      dependsOnBishopForExercise := true
      actsInPersonaChristiCapitis := false
      configuresToChristServant := true
      onlyBishopLaysHandsSign := true
      hasUniversalMissionDimension := false
      supremeExerciseInEucharist := false
      permanentMarriedOptionPermitted := true
      munera := [.docendi, .liturgicum, .regendi] }

/-! @provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL -/
/-- Track-B `degreeProfile.isSacerdotal` agrees identically with `Kernel.HolyOrdersDegree.isSacerdotal`. -/
theorem degreeProfile_matches_kernel_sacerdotal (d : HolyOrdersDegree) :
    (degreeProfile d).isSacerdotal = d.isSacerdotal := by
  cases d <;> rfl

/-! @provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL -/
/-- Episcopal college membership requires both consecration and hierarchical communion (`CCC 1559..1560`). -/
structure EpiscopalCollegialStatus where
  hasSacramentalConsecration : Bool
  inHierarchicalCommunionWithHead : Bool
  hasRomanPontiffIntervention : Bool
  headsParticularChurch : Bool
  bearsUniversalSolicitude : Bool
  eucharistManifestsLocalChurch : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-- Membership in the episcopal college requires both consecration and communion with head. -/
def EpiscopalCollegialStatus.isCollegeMember (e : EpiscopalCollegialStatus) : Bool :=
  e.hasSacramentalConsecration && e.inHierarchicalCommunionWithHead

/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-- Lawful episcopal ordination additionally requires intervention of the Bishop of Rome. -/
def EpiscopalCollegialStatus.isLawfullyInstalled (e : EpiscopalCollegialStatus) : Bool :=
  e.isCollegeMember && e.hasRomanPontiffIntervention

/-! @provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL -/
/-- Presbyteral communion record capturing obedience, *presbyterium* brotherhood, and bishop dependence. -/
structure PresbyteriumBond where
  unitedInSacerdotalDignity : Bool
  dependsOnOwnBishop : Bool
  promisedObedience : Bool
  coWorkersImposeHandsLiturgically : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL -/
/-- Valid exercise of presbyteral ministry requires communion and dependence on the bishop. -/
def PresbyteriumBond.isRegularExercise (pb : PresbyteriumBond) : Bool :=
  pb.unitedInSacerdotalDignity && pb.dependsOnOwnBishop && pb.promisedObedience

/-! @provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL -/
/-- Diaconal ministry duties under the authority of the bishop (`CCC 1569..1571`). -/
structure DiaconalServiceScope where
  assistsAtEucharist : Bool
  distributesCommunion : Bool
  assistsAndBlessesMarriages : Bool
  proclaimsGospelAndPreaches : Bool
  presidesFunerals : Bool
  performsCharityMinistries : Bool
  underBishopAuthority : Bool
  isPermanentRank : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL -/
/-- All three degrees of Holy Orders are distinct—ruling out degree collapse. -/
theorem three_degrees_pairwise_distinct :
    HolyOrdersDegree.episcopate ≠ HolyOrdersDegree.presbyterate ∧
    HolyOrdersDegree.presbyterate ≠ HolyOrdersDegree.diaconate ∧
    HolyOrdersDegree.episcopate ≠ HolyOrdersDegree.diaconate := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! @provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL -/
/-- Only the episcopate carries fullness of Orders; only the diaconate is non-sacerdotal. -/
theorem degree_fullness_and_service_characterization (d : HolyOrdersDegree) :
    ((degreeProfile d).confersFullnessOfOrders = true ↔ d = .episcopate) ∧
    ((degreeProfile d).isSacerdotal = false ↔ d = .diaconate) := by
  cases d <;> decide

/-! ==========================================================================
    SECTION 4: Celebration, Validity, Subject, & Celibacy Discipline
    ========================================================================== -/

/-! @provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL -/
/-- Recommended liturgical context for conferring all three degrees (`CCC 1572`). -/
structure OrdinationCelebrationContext where
  onSunday : Bool
  inCathedral : Bool
  withinEucharisticLiturgy : Bool
  withFaithfulParticipating : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL -/
/-- Essential rite of Holy Orders across all three degrees (`CCC 1573`). -/
structure EssentialOrdinationRite where
  bishopLaysHandsOnHead : Bool
  consecratoryPrayerSpoken : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL -/
/-- Additional explanatory signs varying across liturgical traditions (`CCC 1574`). -/
inductive ExplanatoryRiteSign where
  | chrismAnointing
  | gospelBook
  | ringMiterCrosier
  | patenAndChalice
  | presentationAndLitany
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL -/
/-- Explanatory signs belong to ritual expression, not to the essential validity core. -/
def ExplanatoryRiteSign.isEssentialForValidity : ExplanatoryRiteSign → Bool
  | _ => false

/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Ecclesial discipline tradition governing pre-ordination marital status (`CCC 1579..1580`). -/
inductive ChurchDisciplineTradition where
  | latinChurch
  | easternChurches
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Candidate marital status prior to ordination. -/
inductive MaritalStatus where
  | celibate
  | married
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL -/
/-- Biological sex of an ordination candidate (`CCC 1577`). -/
inductive CandidateSex where
  | male
  | female
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Ecclesiastical celibacy discipline check separated cleanly from validity (`CCC 1571, 1579..1580`). -/
def celibacyDisciplinePermits
    (tradition : ChurchDisciplineTradition)
    (degree : HolyOrdersDegree)
    (marital : MaritalStatus)
    (isPermanentDiaconate : Bool) : Bool :=
  match tradition, degree, marital with
  | _, .episcopate, .celibate => true
  | _, .episcopate, .married => false
  | .latinChurch, .presbyterate, .celibate => true
  | .latinChurch, .presbyterate, .married => false
  | .easternChurches, .presbyterate, _ => true
  | .latinChurch, .diaconate, .celibate => true
  | .latinChurch, .diaconate, .married => isPermanentDiaconate
  | .easternChurches, .diaconate, _ => true

/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- In both East and West, marriage after receiving Holy Orders is disallowed (`CCC 1580`). -/
def postOrdinationMarriagePermitted (_tradition : ChurchDisciplineTradition) : Bool := false

/-! @provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Full Track-B ordination attempt wrapping `Kernel.HolyOrdersConfig` plus discipline/vocation fields. -/
structure OrdinationAttempt where
  kernelConfig : HolyOrdersConfig
  ministerInApostolicSuccession : Bool
  candidateSex : CandidateSex
  candidateIsBaptized : Bool
  candidateAlreadyHoldsDegree : Bool
  calledByChurchAuthority : Bool
  tradition : ChurchDisciplineTradition
  candidateMarital : MaritalStatus
  isPermanentDiaconate : Bool
  romanMandateIfBishop : Bool
  essentialRite : EssentialOrdinationRite
  explanatorySigns : List ExplanatoryRiteSign
  celebrationContext : OrdinationCelebrationContext
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/--
Ontological validity predicate (`CCC 1573, 1576..1577, 1582`):
depends strictly on `kernelConfig.isValid`, bishop in apostolic succession,
baptized male subject not already holding that degree, and essential rite.
Independent of celibacy discipline, explanatory signs, and minister holiness.
-/
def OrdinationAttempt.isValidOrdination (a : OrdinationAttempt) : Bool :=
  a.kernelConfig.isValid &&
  a.ministerInApostolicSuccession &&
  (a.candidateSex == .male) &&
  a.candidateIsBaptized &&
  !a.candidateAlreadyHoldsDegree &&
  a.essentialRite.bishopLaysHandsOnHead &&
  a.essentialRite.consecratoryPrayerSpoken

/-! @provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Canonical liceity adds ecclesial call, celibacy discipline, Roman mandate, and base liceity. -/
def OrdinationAttempt.isLicitOrdination (a : OrdinationAttempt) : Bool :=
  a.isValidOrdination &&
  a.kernelConfig.baseConfig.isLicit &&
  a.calledByChurchAuthority &&
  celibacyDisciplinePermits a.tradition a.kernelConfig.degree a.candidateMarital a.isPermanentDiaconate &&
  (if a.kernelConfig.degree == .episcopate then a.romanMandateIfBishop else true)

/-! @provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL -/
/-- No candidate possesses a unilateral right to claim ordination (`CCC 1578`). -/
def candidateHasClaimRight (_a : OrdinationAttempt) : Bool := false

/-! @provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL -/
/-- Bishop-only validity theorem (`CCC 1576, 1600`): delegating to `Kernel.holyOrders_requires_bishop_minister`. -/
theorem valid_ordination_requires_bishop {a : OrdinationAttempt}
    (hval : a.isValidOrdination = true) :
    a.kernelConfig.baseConfig.minister.role = .bishop ∧
    a.ministerInApostolicSuccession = true := by
  simp only [OrdinationAttempt.isValidOrdination, Bool.and_eq_true] at hval
  have hk : a.kernelConfig.isValid = true := hval.1.1.1.1.1.1
  have hsucc : a.ministerInApostolicSuccession = true := hval.1.1.1.1.1.2
  exact ⟨holyOrders_requires_bishop_minister hk, hsucc⟩

/-! @provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL -/
/-- Non-bishops (priests, deacons, laypersons) can never validly confer Holy Orders. -/
theorem non_bishop_cannot_validly_ordain (a : OrdinationAttempt)
    (hrole : a.kernelConfig.baseConfig.minister.role ≠ .bishop) :
    a.isValidOrdination = false := by
  cases hv : a.isValidOrdination with
  | false => rfl
  | true => exact False.elim (hrole (valid_ordination_requires_bishop hv).1)

/-! @provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL -/
/-- Baptized male requirement theorem (`CCC 1577, 1598`). -/
theorem valid_ordination_requires_baptized_male {a : OrdinationAttempt}
    (hval : a.isValidOrdination = true) :
    a.candidateSex = .male ∧
    a.candidateIsBaptized = true ∧
    a.kernelConfig.candidateIsBaptizedMale = true := by
  simp only [OrdinationAttempt.isValidOrdination, Bool.and_eq_true] at hval
  have hsex : (a.candidateSex == .male) = true := hval.1.1.1.1.2
  have hbap : a.candidateIsBaptized = true := hval.1.1.1.2
  have hk : a.kernelConfig.isValid = true := hval.1.1.1.1.1.1
  have hsexEq : a.candidateSex = .male := by
    cases hs : a.candidateSex with
    | male => rfl
    | female => rw [hs] at hsex; cases hsex
  exact ⟨hsexEq, hbap, holyOrders_requires_baptized_male hk⟩

/-! @provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL -/
/-- Attempting ordination of a female candidate is always invalid (`CCC 1577`). -/
theorem female_ordination_invalid (a : OrdinationAttempt)
    (hsex : a.candidateSex = .female) :
    a.isValidOrdination = false := by
  cases hv : a.isValidOrdination with
  | false => rfl
  | true =>
    have hm := (valid_ordination_requires_baptized_male hv).1
    rw [hsex] at hm
    cases hm

/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- Changing celibacy discipline or tradition never alters ontological validity (`CCC 1579..1580`). -/
theorem celibacy_discipline_independent_of_validity
    (a : OrdinationAttempt) (t : ChurchDisciplineTradition) (m : MaritalStatus) :
    ({ a with tradition := t, candidateMarital := m }).isValidOrdination = a.isValidOrdination := by
  rfl

/-! @provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL -/
/-- Varying additional explanatory signs leaves ordination validity invariant (`CCC 1574`). -/
theorem explanatory_signs_independent_of_validity
    (a : OrdinationAttempt) (signs : List ExplanatoryRiteSign) :
    ({ a with explanatorySigns := signs }).isValidOrdination = a.isValidOrdination := by
  rfl

/-! @provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL -/
/-- Anti-Donatist invariance (`CCC 1550, 1584`): minister holiness never alters ordination validity. -/
theorem valid_ordination_independent_of_minister_holiness
    (a : OrdinationAttempt) (g : Bool) :
    ({ a with
        kernelConfig :=
          { a.kernelConfig with
              baseConfig :=
                { a.kernelConfig.baseConfig with
                    minister := { a.kernelConfig.baseConfig.minister with isInStateOfGrace := g } } }
      }).isValidOrdination = a.isValidOrdination := by
  have hk := valid_independent_of_minister_holiness a.kernelConfig.baseConfig g
  simp only [OrdinationAttempt.isValidOrdination, HolyOrdersConfig.isValid, hk]

/-! @provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL -/
/-- East-West discipline contrast: married presbyters permitted in East, barred normally in Latin Rite. -/
theorem eastern_vs_latin_married_presbyter_discipline :
    celibacyDisciplinePermits .easternChurches .presbyterate .married false = true ∧
    celibacyDisciplinePermits .latinChurch .presbyterate .married false = false ∧
    celibacyDisciplinePermits .latinChurch .diaconate .married true = true ∧
    celibacyDisciplinePermits .easternChurches .episcopate .married false = false ∧
    postOrdinationMarriagePermitted .latinChurch = false ∧
    postOrdinationMarriagePermitted .easternChurches = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 5: State Machine — Character vs. Grace, Effects, & Holiness
    ========================================================================== -/

/-! @provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL -/
/--
Algebraic person state keeping `isBaptized`, `hasSanctifyingGrace`, and
`hasIndelibleHolyOrdersCharacter` strictly orthogonal (`CCC 1581..1583`).
-/
structure OrdainedPersonState where
  personId : String
  isBaptized : Bool
  isConfirmed : Bool
  hasSanctifyingGrace : Bool
  hasIndelibleBaptismCharacter : Bool
  hasIndelibleHolyOrdersCharacter : Bool
  highestOrder : Option HolyOrdersDegree
  configuredToTripleOffice : Bool
  isSuspendedOrDischarged : Bool
  canContractMarriage : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL -/
/-- Valid ordination transition preserving grace separation and locking non-marriageability. -/
def applyValidOrdination (p : OrdainedPersonState) (a : OrdinationAttempt) : OrdainedPersonState :=
  if a.isValidOrdination then
    { p with
        hasIndelibleHolyOrdersCharacter := true
        highestOrder := some a.kernelConfig.degree
        configuredToTripleOffice := true
        canContractMarriage := false }
  else p

/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL -/
/-- Post-ordination grave sin removes sanctifying grace without erasing baptismal or Orders character. -/
def applyGraveSin (p : OrdainedPersonState) : OrdainedPersonState :=
  { p with hasSanctifyingGrace := false }

/-! @provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL -/
/-- Discharge from obligations or suspension restricts exercise while preserving indelible character. -/
def applyDischargeOrSuspension (p : OrdainedPersonState) : OrdainedPersonState :=
  { p with isSuspendedOrDischarged := true }

/-! @provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL -/
/-- A validly ordained person cannot strictly revert to the lay state (`CCC 1583`). -/
def revertsToLaymanStrictly (p : OrdainedPersonState) : Bool :=
  !p.hasIndelibleHolyOrdersCharacter

/-! @provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-- Valid ordination imprints permanent character and matches `Kernel.holyOrders_imprints_character`. -/
theorem valid_ordination_imprints_indelible_character
    (p : OrdainedPersonState) {a : OrdinationAttempt}
    (hval : a.isValidOrdination = true) :
    (applyValidOrdination p a).hasIndelibleHolyOrdersCharacter = true ∧
    (applyValidOrdination p a).configuredToTripleOffice = true ∧
    (applyValidOrdination p a).canContractMarriage = false ∧
    (applyValidOrdination p a).hasSanctifyingGrace = p.hasSanctifyingGrace ∧
    (evaluateSacrament a.kernelConfig.baseConfig).character.indelible = true ∧
    (evaluateSacrament a.kernelConfig.baseConfig).character.nonRepeatable = true := by
  have hk : a.kernelConfig.isValid = true := by
    simp only [OrdinationAttempt.isValidOrdination, Bool.and_eq_true] at hval
    exact hval.1.1.1.1.1.1
  have hchar := holyOrders_imprints_character hk
  refine ⟨?_, ?_, ?_, ?_, hchar.2.1, hchar.2.2⟩
  · simp [applyValidOrdination, hval]
  · simp [applyValidOrdination, hval]
  · simp [applyValidOrdination, hval]
  · simp [applyValidOrdination, hval]

/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL -/
/-- Grave sin removes grace yet preserves baptismal and Holy Orders characters intact. -/
theorem grave_sin_clears_grace_keeps_character (p : OrdainedPersonState) :
    (applyGraveSin p).hasSanctifyingGrace = false ∧
    (applyGraveSin p).isBaptized = p.isBaptized ∧
    (applyGraveSin p).hasIndelibleBaptismCharacter = p.hasIndelibleBaptismCharacter ∧
    (applyGraveSin p).hasIndelibleHolyOrdersCharacter = p.hasIndelibleHolyOrdersCharacter :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL -/
/-- Discharge or suspension never erases the indelible ordination character (`CCC 1583`). -/
theorem discharge_never_erases_character (p : OrdainedPersonState)
    (hord : p.hasIndelibleHolyOrdersCharacter = true) :
    (applyDischargeOrSuspension p).isSuspendedOrDischarged = true ∧
    (applyDischargeOrSuspension p).hasIndelibleHolyOrdersCharacter = true ∧
    revertsToLaymanStrictly (applyDischargeOrSuspension p) = false := by
  simp [applyDischargeOrSuspension, revertsToLaymanStrictly, hord]

/-! @provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL -/
/-- Re-ordination to an already-held degree is always invalid (`CCC 1582`). -/
theorem reordination_same_degree_invalid (a : OrdinationAttempt)
    (hheld : a.candidateAlreadyHoldsDegree = true) :
    a.isValidOrdination = false := by
  simp [OrdinationAttempt.isValidOrdination, hheld]

/-! @provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL -/
/-- Proper sacramental grace profile specific to each degree (`CCC 1585..1588`). -/
structure DegreeProperGrace where
  degree : HolyOrdersDegree
  configuresToPriestTeacherPastor : Bool
  governingSpiritOfStrength : Bool
  altarWordAndRebirthMinistry : Bool
  strengthensForDiakonia : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL -/
/-- Canonical proper grace imparted by each degree of Holy Orders. -/
def properGraceForDegree (d : HolyOrdersDegree) : DegreeProperGrace :=
  match d with
  | .episcopate =>
    { degree := .episcopate
      configuresToPriestTeacherPastor := true
      governingSpiritOfStrength := true
      altarWordAndRebirthMinistry := false
      strengthensForDiakonia := false }
  | .presbyterate =>
    { degree := .presbyterate
      configuresToPriestTeacherPastor := true
      governingSpiritOfStrength := false
      altarWordAndRebirthMinistry := true
      strengthensForDiakonia := false }
  | .diaconate =>
    { degree := .diaconate
      configuresToPriestTeacherPastor := true
      governingSpiritOfStrength := false
      altarWordAndRebirthMinistry := false
      strengthensForDiakonia := true }

/-! @provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL -/
/-- Normative call to personal conversion and holiness accompanying ordained ministry (`CCC 1589`). -/
structure HolinessCallObligation where
  callsToInteriorConversion : Bool
  callsToConformLifeToChrist : Bool
  holinessRequiredForValidSacrament : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL -/
/-- Canonical separation: urgent call to holiness coexists with *ex opere operato* validity. -/
def canonicalHolinessCall : HolinessCallObligation :=
  { callsToInteriorConversion := true
    callsToConformLifeToChrist := true
    holinessRequiredForValidSacrament := false }

/-! ==========================================================================
    SECTION 6: `B43` (`1590..1600`) *In Brief* Entailment Theorems
    ========================================================================== -/

/-! @provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL -/
/-! @provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL -/
/--
Explicit typed bridge hypotheses required to deduce the `B43` (`1590..1600`)
*In Brief* propositions from the body definitions without hidden assumptions.
-/
structure B43BridgeHypotheses where
  pastoralEpistlesWitnessLayingOnOfHands : Prop
  apostolicWitnessHolds : pastoralEpistlesWitnessLayingOnOfHands
  ignatianOrganicNecessity : Prop
  ignatianBridgeHolds : ignatianOrganicNecessity
  romanPontiffIsSuccessorOfPeter : Prop
  petrineSuccessionHolds : romanPontiffIsSuccessorOfPeter
  parishChargeEntrustedByBishop : Prop
  parishChargeHolds : parishChargeEntrustedByBishop
  deaconCharityAndWordUnderBishop : Prop
  deaconScopeHolds : deaconCharityAndWordUnderBishop

/-! @provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1590`: Apostolic laying on of hands and offices of bishop and presbyter. -/
theorem inBrief_1590_apostolic_laying_on_of_hands (br : B43BridgeHypotheses) :
    br.pastoralEpistlesWitnessLayingOnOfHands ∧
    (evaluatesIncorporation .sacramentalOrdination).hasLayingOnOfHandsAndPrayer = true ∧
    canonicalApostolicMinistry.includesEpiscopate = true ∧
    canonicalApostolicMinistry.includesPresbyterate = true :=
  ⟨br.apostolicWitnessHolds, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1591`: Common baptismal priesthood and ordered ministerial priesthood. -/
theorem inBrief_1591_common_and_ministerial_priesthood :
    (priesthoodProfile .commonBaptismal).transmittedByInitiation = true ∧
    (priesthoodProfile .ministerialHierarchical).transmittedByHolyOrders = true ∧
    (priesthoodProfile .ministerialHierarchical).servesOtherMode = true ∧
    canonicalRepresentation.actsInPersonaChristiCapitis = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1592`: Essential difference via *sacra potestas* and the three *munera*. -/
theorem inBrief_1592_essential_difference_and_three_munera :
    (priesthoodProfile .commonBaptismal).confersSacraPotestas = false ∧
    (priesthoodProfile .ministerialHierarchical).confersSacraPotestas = true ∧
    (degreeProfile .episcopate).munera = [.docendi, .liturgicum, .regendi] ∧
    (degreeProfile .presbyterate).munera = [.docendi, .liturgicum, .regendi] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1593`: Three irreplaceable degrees forming the organic structure of the Church. -/
theorem inBrief_1593_three_degrees_organic_structure (br : B43BridgeHypotheses) :
    canonicalApostolicMinistry.degreeCount = 3 ∧
    EcclesialOrdoKind.episcoporum.isSacramentalOrder = true ∧
    EcclesialOrdoKind.presbyterorum.isSacramentalOrder = true ∧
    EcclesialOrdoKind.diaconorum.isSacramentalOrder = true ∧
    br.ignatianOrganicNecessity :=
  ⟨rfl, rfl, rfl, rfl, br.ignatianBridgeHolds⟩

/-! @provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1594`: Episcopal fullness, collegial integration, and Petrine communion. -/
theorem inBrief_1594_episcopal_fullness_and_collegiality
    (br : B43BridgeHypotheses) (e : EpiscopalCollegialStatus)
    (hmem : e.isCollegeMember = true) :
    (degreeProfile .episcopate).confersFullnessOfOrders = true ∧
    e.hasSacramentalConsecration = true ∧
    e.inHierarchicalCommunionWithHead = true ∧
    br.romanPontiffIsSuccessorOfPeter := by
  simp only [EpiscopalCollegialStatus.isCollegeMember, Bool.and_eq_true] at hmem
  exact ⟨rfl, hmem.1, hmem.2, br.petrineSuccessionHolds⟩

/-! @provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1595`: Presbyteral dignity, dependence on bishop, and parish charge. -/
theorem inBrief_1595_presbyteral_unity_and_cooperation
    (br : B43BridgeHypotheses) (pb : PresbyteriumBond)
    (hreg : pb.isRegularExercise = true) :
    (degreeProfile .presbyterate).isSacerdotal = true ∧
    (degreeProfile .presbyterate).dependsOnBishopForExercise = true ∧
    pb.unitedInSacerdotalDignity = true ∧
    pb.dependsOnOwnBishop = true ∧
    br.parishChargeEntrustedByBishop := by
  simp only [PresbyteriumBond.isRegularExercise, Bool.and_eq_true] at hreg
  exact ⟨rfl, rfl, hreg.1.1, hreg.1.2, br.parishChargeHolds⟩

/-! @provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1596`: Diaconate is non-sacerdotal service under episcopal authority. -/
theorem inBrief_1596_diaconal_service_non_sacerdotal
    (br : B43BridgeHypotheses) (ds : DiaconalServiceScope)
    (hauth : ds.underBishopAuthority = true) :
    (degreeProfile .diaconate).isSacerdotal = false ∧
    (degreeProfile .diaconate).configuresToChristServant = true ∧
    ds.underBishopAuthority = true ∧
    br.deaconCharityAndWordUnderBishop :=
  ⟨rfl, rfl, hauth, br.deaconScopeHolds⟩

/-! @provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1597`: Laying on of hands, consecratory prayer, and indelible character. -/
theorem inBrief_1597_essential_rite_and_indelible_character
    (p : OrdainedPersonState) {a : OrdinationAttempt}
    (hval : a.isValidOrdination = true) :
    a.essentialRite.bishopLaysHandsOnHead = true ∧
    a.essentialRite.consecratoryPrayerSpoken = true ∧
    (applyValidOrdination p a).hasIndelibleHolyOrdersCharacter = true := by
  have hchar := (valid_ordination_imprints_indelible_character p hval).1
  simp only [OrdinationAttempt.isValidOrdination, Bool.and_eq_true] at hval
  exact ⟨hval.1.2, hval.2, hchar⟩

/-! @provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1598`: Baptized male subject and exclusive right of Church authority to call. -/
theorem inBrief_1598_baptized_male_and_ecclesial_call
    {a : OrdinationAttempt} (hval : a.isValidOrdination = true)
    (hlic : a.isLicitOrdination = true) :
    a.candidateSex = .male ∧
    a.candidateIsBaptized = true ∧
    a.calledByChurchAuthority = true ∧
    candidateHasClaimRight a = false := by
  have hm := valid_ordination_requires_baptized_male hval
  simp only [OrdinationAttempt.isLicitOrdination, Bool.and_eq_true] at hlic
  exact ⟨hm.1, hm.2.1, hlic.1.1.2, rfl⟩

/-! @provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1599`: Latin presbyteral celibacy discipline for licit conferral. -/
theorem inBrief_1599_latin_presbyteral_celibacy_discipline
    {a : OrdinationAttempt}
    (hlat : a.tradition = .latinChurch)
    (hpres : a.kernelConfig.degree = .presbyterate)
    (hlic : a.isLicitOrdination = true) :
    a.candidateMarital = .celibate := by
  simp only [OrdinationAttempt.isLicitOrdination, Bool.and_eq_true] at hlic
  have hcel : celibacyDisciplinePermits a.tradition a.kernelConfig.degree a.candidateMarital a.isPermanentDiaconate = true :=
    hlic.1.2
  rw [hlat, hpres] at hcel
  cases hm : a.candidateMarital with
  | celibate => rfl
  | married => rw [hm] at hcel; cases hcel

/-! @provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL -/
/-- `B43` / `CCC 1600`: Bishops validly confer Holy Orders in all three degrees. -/
theorem inBrief_1600_bishops_confer_three_degrees
    {a : OrdinationAttempt} (hval : a.isValidOrdination = true) :
    a.kernelConfig.baseConfig.minister.role = .bishop ∧
    (a.kernelConfig.degree = .episcopate ∨
     a.kernelConfig.degree = .presbyterate ∨
     a.kernelConfig.degree = .diaconate) := by
  refine ⟨(valid_ordination_requires_bishop hval).1, ?_⟩
  cases a.kernelConfig.degree
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-! ==========================================================================
    SECTION 7: Constructive Witnesses & Non-Collapse / Separation Proofs
    ========================================================================== -/

/-- Canonical minimal ministerial intention used in local Track-B witnesses. -/
private def witnessChurchIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "ordain_minister"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/-- Valid, licit Eastern married presbyter ordination witness (`CCC 1576..1580`). -/
def easternMarriedPresbyterAttempt : OrdinationAttempt :=
  { kernelConfig :=
      { baseConfig :=
          { sacrament := .holyOrders
            matter := { kind := .holyOrders, isProperMatter := true, physicalSign := "laying_on_of_hands" }
            form := { kind := .holyOrders, isProperForm := true, trinitarianInvocation := true }
            minister := { role := .bishop, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
            intention := witnessChurchIntention
            recipient :=
              { isLivingHuman := true
                eligibleRecipient := true
                hasFaithOrEcclesialProxy := true
                freeOfMoralObstacle := true
                openToGrace := true }
            context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
        degree := .presbyterate
        layingOnOfHands := true
        consecratoryPrayerSpoken := true
        candidateIsBaptizedMale := true
        imprintsIndelibleCharacter := true
        actsInPersonaChristiCapitis := true }
    ministerInApostolicSuccession := true
    candidateSex := .male
    candidateIsBaptized := true
    candidateAlreadyHoldsDegree := false
    calledByChurchAuthority := true
    tradition := .easternChurches
    candidateMarital := .married
    isPermanentDiaconate := false
    romanMandateIfBishop := false
    essentialRite := { bishopLaysHandsOnHead := true, consecratoryPrayerSpoken := true }
    explanatorySigns := [.chrismAnointing, .patenAndChalice]
    celebrationContext :=
      { onSunday := true, inCathedral := true, withinEucharisticLiturgy := true, withFaithfulParticipating := true } }

/-- Witness proving a married Eastern presbyter ordination is both valid and licit. -/
theorem eastern_married_presbyter_valid_and_licit :
    easternMarriedPresbyterAttempt.isValidOrdination = true ∧
    easternMarriedPresbyterAttempt.isLicitOrdination = true := by
  decide

/-- Witness proving celibacy discipline separates validity from liceity in the Latin presbyterate. -/
theorem valid_not_implies_licit_celibacy_case :
    ∃ a : OrdinationAttempt, a.isValidOrdination = true ∧ a.isLicitOrdination = false := by
  refine ⟨{ easternMarriedPresbyterAttempt with tradition := .latinChurch }, ?_⟩
  decide

/-- Witness proving `hasSanctifyingGrace` is strictly separate from `isBaptized` and Orders character. -/
theorem grace_separate_from_baptism_and_character :
    ∃ p1 p2 : OrdainedPersonState,
      p1 ≠ p2 ∧
      p1.isBaptized = true ∧
      p1.hasIndelibleHolyOrdersCharacter = true ∧
      p1.hasSanctifyingGrace = true ∧
      p2.isBaptized = true ∧
      p2.hasIndelibleHolyOrdersCharacter = true ∧
      p2.hasSanctifyingGrace = false := by
  let p1 : OrdainedPersonState :=
    { personId := "presbyter_alpha"
      isBaptized := true
      isConfirmed := true
      hasSanctifyingGrace := true
      hasIndelibleBaptismCharacter := true
      hasIndelibleHolyOrdersCharacter := true
      highestOrder := some .presbyterate
      configuredToTripleOffice := true
      isSuspendedOrDischarged := false
      canContractMarriage := false }
  refine ⟨p1, applyGraveSin p1, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  have hg := congrArg OrdainedPersonState.hasSanctifyingGrace h
  cases hg

/-- Witness proving `isBaptized` is strictly separate from `hasIndelibleHolyOrdersCharacter`. -/
theorem baptized_separate_from_orders_character :
    ∃ pLay pOrd : OrdainedPersonState,
      pLay ≠ pOrd ∧
      pLay.isBaptized = true ∧
      pLay.hasIndelibleHolyOrdersCharacter = false ∧
      pOrd.isBaptized = true ∧
      pOrd.hasIndelibleHolyOrdersCharacter = true := by
  let pLay : OrdainedPersonState :=
    { personId := "lay_baptized"
      isBaptized := true
      isConfirmed := true
      hasSanctifyingGrace := true
      hasIndelibleBaptismCharacter := true
      hasIndelibleHolyOrdersCharacter := false
      highestOrder := none
      configuredToTripleOffice := false
      isSuspendedOrDischarged := false
      canContractMarriage := true }
  let pOrd := applyValidOrdination pLay easternMarriedPresbyterAttempt
  refine ⟨pLay, pOrd, ?_, rfl, rfl, rfl, ?_⟩
  · intro h
    have hc := congrArg OrdainedPersonState.hasIndelibleHolyOrdersCharacter h
    have htrue : pOrd.hasIndelibleHolyOrdersCharacter = true :=
      (valid_ordination_imprints_indelible_character pLay eastern_married_presbyter_valid_and_licit.1).1
    rw [htrue] at hc
    cases hc
  · exact (valid_ordination_imprints_indelible_character pLay eastern_married_presbyter_valid_and_licit.1).1

/-- Witness ruling out 1-element collapse across `DesignationMode`, `PriesthoodParticipationMode`, and `OrdainedPersonState`. -/
theorem non_trivial_domain_separations :
    DesignationMode.sacramentalOrdination ≠ DesignationMode.communityElection ∧
    PriesthoodParticipationMode.commonBaptismal ≠ PriesthoodParticipationMode.ministerialHierarchical ∧
    ChurchDisciplineTradition.latinChurch ≠ ChurchDisciplineTradition.easternChurches ∧
    CandidateSex.male ≠ CandidateSex.female ∧
    canonicalUniquePriesthood.christCrossSacrifice ≠ canonicalUniquePriesthood.eucharisticCelebration ∧
    canonicalUniquePriesthood.christHighPriest ≠ canonicalUniquePriesthood.ordainedMinister := by
  refine ⟨?_, ?_, ?_, ?_, canonicalUniquePriesthood.distinctRitualMoment,
    canonicalUniquePriesthood.distinctAgent⟩ <;> intro h <;> cases h

end FormalCCC.BlindB.Pillar2.HolyOrders
