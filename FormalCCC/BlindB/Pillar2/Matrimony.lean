import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer Track B (`FormalCCC.BlindB.Pillar2.Matrimony`):
Independent algebraic and record-based formalization of Pillar 2 cluster
`P2_13_Matrimony` (`CCC 1601..1666`, 66 paragraphs: `R1=7, R2=30, R3=17, R4=12`;
*In Brief* block `B44:1659..1666`).

Architecture:
1. `R1_ONTOLOGY` (`CCC 1602..1608`): spousal anthropology, image-of-God vocation,
   sin-origin (rather than nature-origin) of relational disorder, persisting creation
   order, and indispensability of divine grace.
2. `R2_SACRAMENTAL` (`CCC 1601, 1612..1613, 1615..1617, 1620..1632, 1635, 1638..1642, 1659..1663`):
   rich Track-B matrimonial record separating `isBaptized` from `hasSanctifyingGrace`,
   modeling Latin vs. Eastern ministerial forms, essential uncoerced consent, tribunal
   nullity, mixed unions vs. disparity of cult, non-character perpetual bond, and
   proper spousal grace.
3. `R3_DEONTIC` (`CCC 1614, 1633..1634, 1637, 1643..1653, 1664..1665`):
   normative obligations, `Kernel.Deontic.MoralAct` evaluations, separation vs.
   civil remarriage, mixed-union safeguards, and fecundity/education duties.
4. `R4_PASTORAL` (`CCC 1609..1611, 1618..1619, 1636, 1654..1658, 1666`):
   all 12 pastoral paragraphs anchored non-vacuously via `Kernel.PastoralAnchor`
   and `Kernel.LiturgicalPrayerAnchor` referencing `FormalCCC.Structure.p2Chunk10..12`.
5. `B44` (`CCC 1659..1666`) *In Brief* entailment theorems with explicit typed
   bridge premises linking body paragraphs to each summary item.
6. Non-triviality witnesses and separation theorems ruling out collapses between
   baptism and sanctifying grace, consent and invalid ceremony, bond and character,
   and physical separation and attempted remarriage.
-/

namespace FormalCCC.BlindB.Pillar2.Matrimony

open FormalCCC.Structure
open FormalCCC.Kernel

/-!
### Section 1: Ontological Creation Order, Fall Distortion, and Restorative Grace (`R1_ONTOLOGY`)
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
@provenance ccc_id=1606 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
-/

/-- Canonical historical phases traced across Scripture for spousal covenant theology. -/
inductive CovenantEpoch where
  | primalCreation
  | fallenHistory
  | israelPedagogy
  | christicRenewal
  | heavenlyBanquet
  deriving DecidableEq, Repr, BEq

/-- Root explanation for conflict and rupture between spouses. -/
inductive DisorderSource where
  | createdNatureItself
  | ancestralAndPersonalSin
  deriving DecidableEq, Repr, BEq

/-- Concrete condition of the spousal communion across salvation history. -/
inductive CommunionCondition where
  | unfallenHarmony
  | woundedBySin
  | healedThroughGrace
  deriving DecidableEq, Repr, BEq

/--
Track-B ontological structure capturing the created goodness, complementarity,
sin-induced woundedness, and grace-dependency of marriage (`CCC 1602..1608`).
-/
structure SpousalOntologyRecord where
  epoch : CovenantEpoch
  scripturalArcSpansCreationToFeast : Bool
  creatorAuthoredInstitution : Bool
  notPurelyHumanConvention : Bool
  universalCulturalRecognition : Bool
  humanCreatedForLoveAsImage : Bool
  maleFemaleEqualComplementary : Bool
  intendedFecundStewardship : Bool
  oneFleshUnbreakableDesign : Bool
  threatenedByDiscordAndDomination : Bool
  disorderSource : DisorderSource
  creationOrderPersists : Bool
  condition : CommunionCondition
  divineGraceNeverRefused : Bool
  graceNeededToAchieveFullUnion : Bool
  deriving DecidableEq, Repr, BEq

/-- Predicate certifying full fidelity to the created and redeemed spousal ontology. -/
def SpousalOntologyRecord.isDoctrinallyCoherent (r : SpousalOntologyRecord) : Bool :=
  r.scripturalArcSpansCreationToFeast &&
  r.creatorAuthoredInstitution &&
  r.notPurelyHumanConvention &&
  r.humanCreatedForLoveAsImage &&
  r.maleFemaleEqualComplementary &&
  r.intendedFecundStewardship &&
  r.oneFleshUnbreakableDesign &&
  (r.disorderSource == .ancestralAndPersonalSin) &&
  r.creationOrderPersists &&
  r.divineGraceNeverRefused &&
  r.graceNeededToAchieveFullUnion

/-- Relational rupture stems from sin rather than from human nature itself (`CCC 1607`). -/
theorem disorder_origin_is_sin_not_nature {r : SpousalOntologyRecord}
    (h : r.isDoctrinallyCoherent = true) :
    r.disorderSource = .ancestralAndPersonalSin ∧
    r.disorderSource ≠ .createdNatureItself := by
  simp only [SpousalOntologyRecord.isDoctrinallyCoherent, Bool.and_eq_true] at h
  have hbeq := h.1.1.1.2
  cases hsrc : r.disorderSource with
  | createdNatureItself =>
    rw [hsrc] at hbeq
    have hfalse : (DisorderSource.createdNatureItself == DisorderSource.ancestralAndPersonalSin) = false := rfl
    rw [hfalse] at hbeq
    cases hbeq
  | ancestralAndPersonalSin =>
    refine ⟨rfl, ?_⟩
    intro hcontra
    cases hcontra

/-- Even under sin-wounded conditions, divine authorship and creation order endure (`CCC 1603, 1608`). -/
theorem creation_order_persists_with_grace_help {r : SpousalOntologyRecord}
    (h : r.isDoctrinallyCoherent = true) :
    r.creatorAuthoredInstitution = true ∧
    r.notPurelyHumanConvention = true ∧
    r.creationOrderPersists = true ∧
    r.divineGraceNeverRefused = true ∧
    r.graceNeededToAchieveFullUnion = true := by
  simp only [SpousalOntologyRecord.isDoctrinallyCoherent, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Equal complementarity and fecundity belong to the Creator's original design (`CCC 1604..1605`). -/
theorem image_vocation_and_one_flesh_design {r : SpousalOntologyRecord}
    (h : r.isDoctrinallyCoherent = true) :
    r.humanCreatedForLoveAsImage = true ∧
    r.maleFemaleEqualComplementary = true ∧
    r.intendedFecundStewardship = true ∧
    r.oneFleshUnbreakableDesign = true := by
  simp only [SpousalOntologyRecord.isDoctrinallyCoherent, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-!
### Section 2: Track-B Sacramental Records & Rite/Consent/Bond Algebra (`R2_SACRAMENTAL`)
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL
@provenance ccc_id=1613 span=0..354 register=R2_SACRAMENTAL
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1624 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1627 span=0..264 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1631 span=0..702 register=R2_SACRAMENTAL
@provenance ccc_id=1632 span=0..948 register=R2_SACRAMENTAL
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1642 span=0..1131 register=R2_SACRAMENTAL
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
@provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL
-/

/-- Biological complementarity of the two spouses (`CCC 1601, 1605, 1625`). -/
inductive SpousalSex where
  | man
  | woman
  deriving DecidableEq, Repr, BEq

/-- Liturgical tradition governing ministerial validity requirements (`CCC 1623`). -/
inductive MarriageRiteTradition where
  | latinRite
  | easternRite
  deriving DecidableEq, Repr, BEq

/-- Confessional category of a marriage involving at least one Catholic or baptized pair (`CCC 1633..1635`). -/
inductive UnionConfessionalKind where
  | twoCatholics
  | mixedBaptizedNonCatholic
  | disparityOfCult
  | naturalNonCatholic
  deriving DecidableEq, Repr, BEq

/-- Tribunal determination distinguishing a valid bond from declared nullity (`CCC 1629`). -/
inductive TribunalDetermination where
  | presumedValid
  | nullityDeclared
  | civillyDivorcedBondStillStanding
  deriving DecidableEq, Repr, BEq

/--
Profile of an individual contracting party.
Explicitly keeps `isBaptized` separate from `hasSanctifyingGrace` so sacramental
status and interior state of grace never collapse into a single boolean.
-/
structure ContractingParty where
  partyId : Nat
  sex : SpousalSex
  isBaptized : Bool
  isCatholic : Bool
  hasSanctifyingGrace : Bool
  freeFromConstraint : Bool
  freeFromGraveFear : Bool
  freeFromNaturalOrEcclesialImpediment : Bool
  deliberateMutualSelfGift : Bool
  acceptsEssentialEndsAndProperties : Bool
  deriving DecidableEq, Repr, BEq

/-- Free, uncoerced, informed consent of one contracting party (`CCC 1625..1628`). -/
def ContractingParty.givesFreeConsent (p : ContractingParty) : Bool :=
  p.freeFromConstraint &&
  p.freeFromGraveFear &&
  p.freeFromNaturalOrEcclesialImpediment &&
  p.deliberateMutualSelfGift &&
  p.acceptsEssentialEndsAndProperties

/-- Canonical and liturgical execution parameters (`CCC 1621..1624, 1630..1632, 1635, 1663`). -/
structure CelebrationForm where
  riteTradition : MarriageRiteTradition
  spousesMutuallyExchangeConsent : Bool
  priestOrDeaconAssists : Bool
  easternPriestlyBlessingGiven : Bool
  epiclesisAndBlessingInvoked : Bool
  witnessesPresent : Bool
  publicLiturgicalCelebration : Bool
  celebratedDuringEucharist : Bool
  penancePreparationOffered : Bool
  marriagePreparationReceived : Bool
  expressPermissionGranted : Bool
  expressDisparityDispensationGranted : Bool
  catholicFaithObligationConfirmed : Bool
  nonCatholicNotifiedOfObligations : Bool
  deriving DecidableEq, Repr, BEq

/-- Proper sacramental grace profile conferred on baptized spouses (`CCC 1615..1617, 1624, 1638..1642, 1661`). -/
structure SpousalGraceProfile where
  covenantOfChristAndChurchSignified : Bool
  holySpiritSealsCovenant : Bool
  perfectsHumanLove : Bool
  strengthensIndissolubleUnity : Bool
  mutualSanctificationSupport : Bool
  fruitOfCrossAndEucharist : Bool
  foretasteOfHeavenlyBanquet : Bool
  spousalAndVirginityBothFromLord : Bool
  deriving DecidableEq, Repr, BEq

/-- Bond properties contrasting perpetual covenant bond with indelible character (`CCC 1121, 1638..1640`). -/
structure MatrimonialBondProfile where
  sealedByGod : Bool
  perpetualAndExclusive : Bool
  ratified : Bool
  consummated : Bool
  imprintsSacramentalCharacter : Bool
  churchCanDissolveRatifiedConsummated : Bool
  deriving DecidableEq, Repr, BEq

/-- Track-B comprehensive record for a specific matrimonial celebration and ontology. -/
structure MatrimonialOrderModel where
  ontology : SpousalOntologyRecord
  kernelCovenant : MatrimonialCovenant
  firstParty : ContractingParty
  secondParty : ContractingParty
  confessionalKind : UnionConfessionalKind
  form : CelebrationForm
  graceProfile : SpousalGraceProfile
  bond : MatrimonialBondProfile
  tribunalStatus : TribunalDetermination
  priorNaturalObligationsDischarged : Bool
  canaConfirmsGoodness : Bool
  baptismIsNuptialBathToEucharist : Bool
  deriving DecidableEq, Repr, BEq

/-- Check whether the pair satisfies biological complementarity (`CCC 1601, 1625`). -/
def MatrimonialOrderModel.isManAndWoman (m : MatrimonialOrderModel) : Bool :=
  (m.firstParty.sex != m.secondParty.sex)

/-- Determine whether both contracting parties are baptized (`CCC 1601, 1617, 1660`). -/
def MatrimonialOrderModel.bothBaptized (m : MatrimonialOrderModel) : Bool :=
  m.firstParty.isBaptized && m.secondParty.isBaptized

/-- Essential consent gate requiring free, informed self-gift by both parties (`CCC 1625..1628`). -/
def MatrimonialOrderModel.hasEssentialConsent (m : MatrimonialOrderModel) : Bool :=
  m.firstParty.givesFreeConsent &&
  m.secondParty.givesFreeConsent &&
  m.form.spousesMutuallyExchangeConsent

/-- Rite-sensitive ministerial validity check matching Latin and Eastern traditions (`CCC 1623`). -/
def MatrimonialOrderModel.ministerialValidityOk (m : MatrimonialOrderModel) : Bool :=
  match m.form.riteTradition with
  | .latinRite => m.form.spousesMutuallyExchangeConsent
  | .easternRite => m.form.spousesMutuallyExchangeConsent && m.form.easternPriestlyBlessingGiven

/-- Impediment check for disparity of cult requiring express dispensation for validity (`CCC 1635`). -/
def MatrimonialOrderModel.disparityDispensationValidityOk (m : MatrimonialOrderModel) : Bool :=
  match m.confessionalKind with
  | .disparityOfCult =>
    m.form.expressDisparityDispensationGranted &&
    m.form.catholicFaithObligationConfirmed &&
    m.form.nonCatholicNotifiedOfObligations
  | _ => true

/-- Liceity permission check for mixed marriages (`CCC 1635`). -/
def MatrimonialOrderModel.mixedPermissionLiceityOk (m : MatrimonialOrderModel) : Bool :=
  match m.confessionalKind with
  | .mixedBaptizedNonCatholic =>
    m.form.expressPermissionGranted &&
    m.form.catholicFaithObligationConfirmed &&
    m.form.nonCatholicNotifiedOfObligations
  | _ => true

/-- Track-B overall validity predicate (`CCC 1601, 1623..1631, 1635, 1638..1640`). -/
def MatrimonialOrderModel.isValidOrder (m : MatrimonialOrderModel) : Bool :=
  m.isManAndWoman &&
  m.hasEssentialConsent &&
  m.ministerialValidityOk &&
  m.disparityDispensationValidityOk &&
  m.kernelCovenant.isValidMarriage &&
  (m.tribunalStatus != .nullityDeclared)

/-- Track-B canonical liceity predicate (`CCC 1621..1622, 1630..1631, 1635, 1663`). -/
def MatrimonialOrderModel.isLicitOrder (m : MatrimonialOrderModel) : Bool :=
  m.isValidOrder &&
  m.form.priestOrDeaconAssists &&
  m.form.witnessesPresent &&
  m.form.publicLiturgicalCelebration &&
  m.mixedPermissionLiceityOk

/-- Track-B fruitfulness predicate depending on state of grace (`hasSanctifyingGrace` distinct from `isBaptized`). -/
def MatrimonialOrderModel.isFruitfulOrder (m : MatrimonialOrderModel) : Bool :=
  m.isValidOrder &&
  m.firstParty.hasSanctifyingGrace &&
  m.secondParty.hasSanctifyingGrace &&
  m.graceProfile.holySpiritSealsCovenant

/-- Track-B sacramentality predicate: valid covenant between two baptized persons (`CCC 1601, 1617, 1660`). -/
def MatrimonialOrderModel.isSacramentalOrder (m : MatrimonialOrderModel) : Bool :=
  m.isValidOrder &&
  m.bothBaptized &&
  m.kernelCovenant.isSacramentalMarriage

/-- Track-B absolute indissolubility for ratified and consummated sacramental bonds (`CCC 1640, 1664`). -/
def MatrimonialOrderModel.isAbsolutelyIndissolubleOrder (m : MatrimonialOrderModel) : Bool :=
  m.isSacramentalOrder &&
  m.bond.sealedByGod &&
  m.bond.perpetualAndExclusive &&
  m.bond.ratified &&
  m.bond.consummated &&
  !m.bond.churchCanDissolveRatifiedConsummated &&
  m.kernelCovenant.isAbsolutelyIndissoluble

/-- Parties declared null by tribunal may marry anew once prior natural duties are settled (`CCC 1629`). -/
def MatrimonialOrderModel.partiesFreeAfterNullity (m : MatrimonialOrderModel) : Bool :=
  (m.tribunalStatus == .nullityDeclared) && m.priorNaturalObligationsDischarged

/-- Non-character covenant check: Matrimony confers a perpetual bond without sacramental character (`CCC 1121, 1638`). -/
theorem matrimony_bond_without_character :
    SacramentKind.matrimony.hasCharacter = false ∧
    SacramentKind.matrimony.isRepeatable = true ∧
    SacramentKind.baptism.hasCharacter = true ∧
    SacramentKind.matrimony ≠ SacramentKind.baptism := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  cases h

/-- Lack of free, uncoerced, deliberate consent invalidates the marriage (`CCC 1626..1628`). -/
theorem coerced_or_missing_consent_invalid (m : MatrimonialOrderModel)
    (hbad : m.firstParty.freeFromConstraint = false ∨
            m.firstParty.freeFromGraveFear = false ∨
            m.secondParty.deliberateMutualSelfGift = false ∨
            m.form.spousesMutuallyExchangeConsent = false) :
    m.isValidOrder = false := by
  rcases hbad with h1 | h2 | h3 | h4
  · simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.hasEssentialConsent,
      ContractingParty.givesFreeConsent, h1]
  · simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.hasEssentialConsent,
      ContractingParty.givesFreeConsent, h2]
  · simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.hasEssentialConsent,
      ContractingParty.givesFreeConsent, h3]
  · simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.hasEssentialConsent, h4]

/-- In the Eastern tradition, absence of the priest's blessing renders the sacrament invalid (`CCC 1623`). -/
theorem eastern_rite_requires_priestly_blessing (m : MatrimonialOrderModel)
    (heast : m.form.riteTradition = .easternRite)
    (hnobless : m.form.easternPriestlyBlessingGiven = false) :
    m.isValidOrder = false := by
  simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.ministerialValidityOk,
    heast, hnobless]

/-- Disparity of cult without express dispensation is invalid (`CCC 1635`). -/
theorem disparity_of_cult_without_dispensation_invalid (m : MatrimonialOrderModel)
    (hdisp : m.confessionalKind = .disparityOfCult)
    (hnodisp : m.form.expressDisparityDispensationGranted = false) :
    m.isValidOrder = false := by
  simp [MatrimonialOrderModel.isValidOrder, MatrimonialOrderModel.disparityDispensationValidityOk,
    hdisp, hnodisp]

/-- Mixed marriage without express permission may remain valid yet is canonically illicit (`CCC 1635`). -/
theorem mixed_marriage_without_permission_illicit (m : MatrimonialOrderModel)
    (hmix : m.confessionalKind = .mixedBaptizedNonCatholic)
    (hnoperm : m.form.expressPermissionGranted = false) :
    m.isLicitOrder = false := by
  simp [MatrimonialOrderModel.isLicitOrder, MatrimonialOrderModel.mixedPermissionLiceityOk,
    hmix, hnoperm]

/-- Indissoluble bond entails ratified consummation, non-dissolubility by Church, and baptized spouses (`CCC 1640`). -/
theorem indissoluble_order_unbreakable_and_sacramental {m : MatrimonialOrderModel}
    (hind : m.isAbsolutelyIndissolubleOrder = true) :
    m.bothBaptized = true ∧
    m.bond.ratified = true ∧
    m.bond.consummated = true ∧
    m.bond.churchCanDissolveRatifiedConsummated = false := by
  simp only [MatrimonialOrderModel.isAbsolutelyIndissolubleOrder,
    MatrimonialOrderModel.isSacramentalOrder, Bool.and_eq_true, Bool.not_eq_true'] at hind
  exact ⟨hind.1.1.1.1.1.1.1.2, hind.1.1.1.2, hind.1.1.2, hind.1.2⟩

/-- Valid marriage can be unfruitful when sanctifying grace is absent, proving independence (`CCC 1622`). -/
theorem valid_not_implies_fruitful_matrimony {m : MatrimonialOrderModel}
    (hval : m.isValidOrder = true)
    (hnoGrace : m.firstParty.hasSanctifyingGrace = false) :
    m.isValidOrder = true ∧ m.isFruitfulOrder = false := by
  refine ⟨hval, ?_⟩
  simp [MatrimonialOrderModel.isFruitfulOrder, hnoGrace]

/-- Christ's grace makes possible what sin burdened; baptismal status and sanctifying grace remain distinct fields. -/
theorem baptized_field_distinct_from_grace_field (p : ContractingParty) (g : Bool) :
    ({ p with hasSanctifyingGrace := g }).isBaptized = p.isBaptized := rfl

/-!
### Section 3: Deontic Norms, Moral Acts, Separation, and Fecundity (`R3_DEONTIC`)
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1647 span=0..295 register=R3_DEONTIC
@provenance ccc_id=1648 span=0..513 register=R3_DEONTIC
@provenance ccc_id=1649 span=0..566 register=R3_DEONTIC
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
@provenance ccc_id=1653 span=0..311 register=R3_DEONTIC
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
-/

/-- Normative properties governing conjugal love and family life (`CCC 1614, 1643..1648, 1652..1653`). -/
structure ConjugalMoralNorms where
  jesusTeachesOriginalIndissolubility : Bool
  mosesDivorceWasConcessionToHardness : Bool
  mixedAndDisparityRequireCircumspection : Bool
  disunityCreatesTensionOverFaithAndChildren : Bool
  believingSpouseSanctifiesThroughWitness : Bool
  conjugalLoveInvolvesTotality : Bool
  unityExcludesPolygamy : Bool
  equalPersonalDignityOfSpouses : Bool
  fidelityIsDefinitiveNotProvisional : Bool
  groundedInDivineCovenantFidelity : Bool
  opennessToProcreationAndEducation : Bool
  parentsAreFirstEducators : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all essential conjugal moral norms are upheld (`CCC 1614, 1643..1653`). -/
def ConjugalMoralNorms.allUpheld (n : ConjugalMoralNorms) : Bool :=
  n.jesusTeachesOriginalIndissolubility &&
  n.unityExcludesPolygamy &&
  n.equalPersonalDignityOfSpouses &&
  n.fidelityIsDefinitiveNotProvisional &&
  n.groundedInDivineCovenantFidelity &&
  n.opennessToProcreationAndEducation &&
  n.parentsAreFirstEducators

/-- Legal/pastoral state of spouses who live apart or attempt civil remarriage (`CCC 1649..1651, 1665`). -/
structure MaritalIrregularSituation where
  firstMarriageValid : Bool
  physicalSeparationPracticallyNecessary : Bool
  contractedCivilRemarriage : Bool
  repentedAndCommittedToContinence : Bool
  separatedFromChurch : Bool
  encouragedToHearWordAttendMassPray : Bool
  encouragedToEducateChildrenInFaith : Bool
  deriving DecidableEq, Repr, BEq

/-- Permitted physical separation preserves the bond and forbids a new union (`CCC 1649`). -/
def MaritalIrregularSituation.isPermittedSeparation (s : MaritalIrregularSituation) : Bool :=
  s.firstMarriageValid &&
  s.physicalSeparationPracticallyNecessary &&
  !s.contractedCivilRemarriage &&
  !s.separatedFromChurch

/-- Objective contravention of divine law occurs on civil remarriage after a valid bond (`CCC 1650, 1665`). -/
def MaritalIrregularSituation.contravenesDivineLaw (s : MaritalIrregularSituation) : Bool :=
  s.firstMarriageValid && s.contractedCivilRemarriage

/-- Eucharistic communion eligibility for divorced-and-remarried persons (`CCC 1650, 1665`). -/
def MaritalIrregularSituation.mayReceiveEucharist (s : MaritalIrregularSituation) : Bool :=
  !s.contravenesDivineLaw || s.repentedAndCommittedToContinence

/-- Ecclesial offices/responsibilities restriction while objective situation persists (`CCC 1650`). -/
def MaritalIrregularSituation.restrictedFromCertainRoles (s : MaritalIrregularSituation) : Bool :=
  s.contravenesDivineLaw

/-- Penance absolution availability requires repentance and commitment to continence (`CCC 1650`). -/
def MaritalIrregularSituation.mayReceiveAbsolution (s : MaritalIrregularSituation) : Bool :=
  !s.contravenesDivineLaw || s.repentedAndCommittedToContinence

/-- Helper constructing a sound default conscience judgment for `Kernel.Deontic.MoralAct`. -/
def orderedConscience : ConscienceJudgment :=
  { attunedToObjectiveOrder := true
    invincibleIgnorance := false
    culpableNegligence := false
    followsJudgmentInGoodFaith := true }

/-- Helper constructing a good primary intention for conjugal acts. -/
def goodConjugalIntention (label : String) : MoralIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := label
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true } }

/-- `Kernel.Deontic.MoralAct`: faithful mutual self-gift within valid marriage (`CCC 1643..1646`). -/
def faithfulMutualSelfGiftAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := orderedConscience
    object :=
      { objectLabel := "faithfulDefinitiveSpousalGift"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention := goodConjugalIntention "upholdCovenantLove"
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "validIndissolubleBond"
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

/-- `Kernel.Deontic.MoralAct`: polygamous union violating unity and equal dignity (`CCC 1645, 1664`). -/
def polygamyAct (intent : MoralIntention) (circs : List MoralCircumstance) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := orderedConscience
    object :=
      { objectLabel := "polygamousUnion"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention := intent
    circumstances := circs }

/-- `Kernel.Deontic.MoralAct`: civil remarriage during life of a valid spouse (`CCC 1650, 1665`). -/
def civilRemarriageAct (cons : ConscienceJudgment) (intent : MoralIntention)
    (circs : List MoralCircumstance) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := cons
    object :=
      { objectLabel := "civilRemarriageWithLivingValidSpouse"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention := intent
    circumstances := circs }

/-- `Kernel.Deontic.MoralAct`: deliberate refusal of marital fecundity (`CCC 1652, 1664`). -/
def refusalOfFertilityAct (intent : MoralIntention) (circs : List MoralCircumstance) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := orderedConscience
    object :=
      { objectLabel := "deliberateRefusalOfFecundity"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention := intent
    circumstances := circs }

/-- `Kernel.Deontic.MoralAct`: provisional arrangement excluding definitive commitment (`CCC 1646`). -/
def provisionalUnionAct (intent : MoralIntention) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := orderedConscience
    object :=
      { objectLabel := "temporaryTrialUnion"
        conformsToTrueGood := false
        intrinsicallyEvil := false
        intrinsicallyDisordered := true }
    intention := intent
    circumstances := [] }

/-- `Kernel.Deontic.MoralAct`: physical separation without remarriage when cohabitation is impossible (`CCC 1649`). -/
def physicalSeparationOnlyAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience := orderedConscience
    object :=
      { objectLabel := "protectivePhysicalSeparationKeepingBond"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention := goodConjugalIntention "protectWellbeingAndPreserveBond"
    circumstances :=
      [{ kind := .context
         circumstanceLabel := "cohabitationPracticallyImpossible"
         isFitting := true
         hasGoodConsequence := true
         responsibilityModifier := .none }] }

theorem faithful_self_gift_morally_good :
    faithfulMutualSelfGiftAct.evaluateObjective = .morallyGood := by
  decide

theorem physical_separation_only_morally_good :
    physicalSeparationOnlyAct.evaluateObjective = .morallyGood := by
  decide

/-- Polygamy is objectively evil regardless of intentions or circumstances (`CCC 1645, 1664`). -/
theorem polygamy_always_morally_evil (intent : MoralIntention)
    (circs : List MoralCircumstance) :
    (polygamyAct intent circs).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (polygamyAct intent circs) rfl rfl

/-- Deliberate refusal of fertility is objectively evil regardless of ends (`CCC 1652, 1664`). -/
theorem refusal_of_fertility_always_morally_evil (intent : MoralIntention)
    (circs : List MoralCircumstance) :
    (refusalOfFertilityAct intent circs).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (refusalOfFertilityAct intent circs) rfl rfl

/-- Provisional commitment excluding definitive self-gift is objectively evil (`CCC 1646`). -/
theorem provisional_union_always_morally_evil (intent : MoralIntention) :
    (provisionalUnionAct intent).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (provisionalUnionAct intent) rfl rfl

/-- Civil remarriage stays objectively evil even when non-culpable ignorance removes imputability (`CCC 1650, 1793`). -/
theorem civil_remarriage_evil_separates_culpability
    (cons : ConscienceJudgment) (intent : MoralIntention) (circs : List MoralCircumstance)
    (hign : cons.invincibleIgnorance = true) (hnonneg : cons.culpableNegligence = false) :
    (civilRemarriageAct cons intent circs).evaluateObjective = .morallyEvil ∧
    (civilRemarriageAct cons intent circs).evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    (civilRemarriageAct cons intent circs) rfl rfl hign hnonneg

/-- Unrepentant civil remarriage excludes Eucharist and certain ecclesial offices while keeping Church membership (`CCC 1650..1651, 1665`). -/
theorem divorced_remarried_status_consequences (s : MaritalIrregularSituation)
    (hvalid : s.firstMarriageValid = true)
    (hremar : s.contractedCivilRemarriage = true)
    (hnocont : s.repentedAndCommittedToContinence = false)
    (hinChurch : s.separatedFromChurch = false) :
    s.contravenesDivineLaw = true ∧
    s.mayReceiveEucharist = false ∧
    s.mayReceiveAbsolution = false ∧
    s.restrictedFromCertainRoles = true ∧
    s.separatedFromChurch = false := by
  simp [MaritalIrregularSituation.contravenesDivineLaw,
    MaritalIrregularSituation.mayReceiveEucharist,
    MaritalIrregularSituation.mayReceiveAbsolution,
    MaritalIrregularSituation.restrictedFromCertainRoles,
    hvalid, hremar, hnocont, hinChurch]

/-!
### Section 4: Non-Vacuous Pastoral Anchors (`R4_PASTORAL`, all 12 paragraphs)
@provenance ccc_id=1609 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1610 span=0..471 register=R4_PASTORAL
@provenance ccc_id=1611 span=0..531 register=R4_PASTORAL
@provenance ccc_id=1618 span=0..751 register=R4_PASTORAL
@provenance ccc_id=1619 span=0..281 register=R4_PASTORAL
@provenance ccc_id=1636 span=0..449 register=R4_PASTORAL
@provenance ccc_id=1654 span=0..222 register=R4_PASTORAL
@provenance ccc_id=1655 span=0..461 register=R4_PASTORAL
@provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
@provenance ccc_id=1657 span=0..543 register=R4_PASTORAL
@provenance ccc_id=1658 span=0..736 register=R4_PASTORAL
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
-/

/-- Helper fetching a `ParagraphNode` from `p2Chunk10` with proven index bound. -/
private def node10 (i : Nat) (hi : i < 50) : ParagraphNode :=
  p2Chunk10[i]'(by rw [p2Chunk10_len]; exact hi)

/-- Helper fetching a `ParagraphNode` from `p2Chunk11` with proven index bound. -/
private def node11 (i : Nat) (hi : i < 50) : ParagraphNode :=
  p2Chunk11[i]'(by rw [p2Chunk11_len]; exact hi)

/-- Helper fetching a `ParagraphNode` from `p2Chunk12` with proven index bound. -/
private def node12 (i : Nat) (hi : i < 25) : ParagraphNode :=
  p2Chunk12[i]'(by rw [p2Chunk12_len]; exact hi)

def anchor_1609 : PastoralAnchor where
  node := node10 43 (by decide)
  span := { cccId := 1609, spanStart := 0, spanEnd := 371, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1609 : LiturgicalPrayerAnchor where
  anchor := anchor_1609
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1610 : PastoralAnchor where
  node := node10 44 (by decide)
  span := { cccId := 1610, spanStart := 0, spanEnd := 471, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1610 : LiturgicalPrayerAnchor where
  anchor := anchor_1610
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1611 : PastoralAnchor where
  node := node10 45 (by decide)
  span := { cccId := 1611, spanStart := 0, spanEnd := 531, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1611 : LiturgicalPrayerAnchor where
  anchor := anchor_1611
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1618 : PastoralAnchor where
  node := node11 2 (by decide)
  span := { cccId := 1618, spanStart := 0, spanEnd := 751, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1618 : LiturgicalPrayerAnchor where
  anchor := anchor_1618
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1619 : PastoralAnchor where
  node := node11 3 (by decide)
  span := { cccId := 1619, spanStart := 0, spanEnd := 281, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1619 : LiturgicalPrayerAnchor where
  anchor := anchor_1619
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1636 : PastoralAnchor where
  node := node11 20 (by decide)
  span := { cccId := 1636, spanStart := 0, spanEnd := 449, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def anchor_1654 : PastoralAnchor where
  node := node11 38 (by decide)
  span := { cccId := 1654, spanStart := 0, spanEnd := 222, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def anchor_1655 : PastoralAnchor where
  node := node11 39 (by decide)
  span := { cccId := 1655, spanStart := 0, spanEnd := 461, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def litAnchor_1655 : LiturgicalPrayerAnchor where
  anchor := anchor_1655
  hasLiturgicalOrScripturalSource := by decide
  disposesToOpenReception := true

def anchor_1656 : PastoralAnchor where
  node := node11 40 (by decide)
  span := { cccId := 1656, spanStart := 0, spanEnd := 526, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def anchor_1657 : PastoralAnchor where
  node := node11 41 (by decide)
  span := { cccId := 1657, spanStart := 0, spanEnd := 543, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def anchor_1658 : PastoralAnchor where
  node := node11 42 (by decide)
  span := { cccId := 1658, spanStart := 0, spanEnd := 736, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

def anchor_1666 : PastoralAnchor where
  node := node12 0 (by decide)
  span := { cccId := 1666, spanStart := 0, spanEnd := 249, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := by decide
  validSpan := by decide

/-- Complete list of all 12 `R4_PASTORAL` structural anchors in `P2_13_Matrimony`. -/
def allR4Anchors : List PastoralAnchor :=
  [anchor_1609, anchor_1610, anchor_1611, anchor_1618, anchor_1619, anchor_1636,
   anchor_1654, anchor_1655, anchor_1656, anchor_1657, anchor_1658, anchor_1666]

theorem r4_anchor_count_is_twelve : allR4Anchors.length = 12 := rfl

theorem r4_anchor_ids_exact :
    allR4Anchors.map (·.node.cccId) =
      [1609, 1610, 1611, 1618, 1619, 1636, 1654, 1655, 1656, 1657, 1658, 1666] := rfl

theorem r4_anchors_all_pillar2_and_bounded :
    allR4Anchors.all (fun a => a.node.pillar == 2 && a.span.fitsNode a.node) = true := by
  decide

/-!
### Section 5: *In Brief* Block `B44` (`CCC 1659..1666`) Entailment Theorems
Linked directly to `FormalCCC.Structure.inBriefBlock_44` with explicit typed
bridge premises isolating any background assumptions from direct body claims.
-/

/-- Explicit typed bridge hypotheses required to entail `B44:1659..1666` from `1601..1658`. -/
structure B44BridgePremises where
  ephesiansMysterySummarizesChristChurch : Bool
  creatorLawAlignsWithBaptizedElevation : Bool
  sacramentalGraceSignifiesUnionAndSanctifies : Bool
  mutualConsentSummarizesDefinitiveGift : Bool
  publicEcclesialFormProtectsStateOfLife : Bool
  unityIndissolubilityFecundityAreEssentialTriad : Bool
  remarriedRemainInChurchWithoutEucharist : Bool
  homeReceivesFirstProclamationAsDomesticChurch : Bool
  deriving DecidableEq, Repr, BEq

/-- Verify structural alignment of `inBriefBlock_44` with cluster `1601..1666`. -/
theorem b44_block_matches_cluster :
    inBriefBlock_44.blockId = "B44" ∧
    inBriefBlock_44.pillar = 2 ∧
    inBriefBlock_44.inBriefIds = [1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666] := by
  exact ⟨rfl, rfl, rfl⟩

/-- `B44` / `CCC 1659`: spousal love signifies Christ's covenantal love for the Church (`from 1616`). -/
theorem inBrief_1659_entailed (m : MatrimonialOrderModel) (b : B44BridgePremises)
    (h1616 : m.graceProfile.covenantOfChristAndChurchSignified = true)
    (hb : b.ephesiansMysterySummarizesChristChurch = true) :
    m.graceProfile.covenantOfChristAndChurchSignified = true ∧
    b.ephesiansMysterySummarizesChristChurch = true :=
  ⟨h1616, hb⟩

/-- `B44` / `CCC 1660`: Creator-founded covenant elevated to a sacrament for the baptized (`from 1601, 1603, 1617`). -/
theorem inBrief_1660_entailed (m : MatrimonialOrderModel) (b : B44BridgePremises)
    (hont : m.ontology.isDoctrinallyCoherent = true)
    (hsac : m.isSacramentalOrder = true)
    (hb : b.creatorLawAlignsWithBaptizedElevation = true) :
    m.ontology.creatorAuthoredInstitution = true ∧
    m.bothBaptized = true ∧
    m.kernelCovenant.isSacramentalMarriage = true ∧
    b.creatorLawAlignsWithBaptizedElevation = true := by
  simp only [SpousalOntologyRecord.isDoctrinallyCoherent,
    MatrimonialOrderModel.isSacramentalOrder, Bool.and_eq_true] at hont hsac
  exact ⟨hont.1.1.1.1.1.1.1.1.1.2, hsac.1.2, hsac.2, hb⟩

/-- `B44` / `CCC 1661`: sacrament signifies Christ-Church union and confers sanctifying love (`from 1616..1617, 1641..1642`). -/
theorem inBrief_1661_entailed (m : MatrimonialOrderModel) (b : B44BridgePremises)
    (hsig : m.graceProfile.covenantOfChristAndChurchSignified = true)
    (hperf : m.graceProfile.perfectsHumanLove = true)
    (hstr : m.graceProfile.strengthensIndissolubleUnity = true)
    (hsan : m.graceProfile.mutualSanctificationSupport = true)
    (hb : b.sacramentalGraceSignifiesUnionAndSanctifies = true) :
    m.graceProfile.covenantOfChristAndChurchSignified = true ∧
    m.graceProfile.perfectsHumanLove = true ∧
    m.graceProfile.strengthensIndissolubleUnity = true ∧
    m.graceProfile.mutualSanctificationSupport = true ∧
    b.sacramentalGraceSignifiesUnionAndSanctifies = true :=
  ⟨hsig, hperf, hstr, hsan, hb⟩

/-- `B44` / `CCC 1662`: marriage rests on free, mutual, definitive consent (`from 1626..1628, 1646`). -/
theorem inBrief_1662_entailed (m : MatrimonialOrderModel) (b : B44BridgePremises)
    (hval : m.isValidOrder = true)
    (hb : b.mutualConsentSummarizesDefinitiveGift = true) :
    m.hasEssentialConsent = true ∧
    m.kernelCovenant.freeInformedConsent = true ∧
    b.mutualConsentSummarizesDefinitiveGift = true := by
  simp only [MatrimonialOrderModel.isValidOrder, MatrimonialCovenant.isValidMarriage,
    Bool.and_eq_true] at hval
  exact ⟨hval.1.1.1.1.2, hval.1.2.1.1.1.1.2, hb⟩

/-- `B44` / `CCC 1663`: public liturgical form before minister, witnesses, and assembly (`from 1630..1631`). -/
theorem inBrief_1663_entailed (m : MatrimonialOrderModel) (b : B44BridgePremises)
    (hlic : m.isLicitOrder = true)
    (hb : b.publicEcclesialFormProtectsStateOfLife = true) :
    m.form.priestOrDeaconAssists = true ∧
    m.form.witnessesPresent = true ∧
    m.form.publicLiturgicalCelebration = true ∧
    b.publicEcclesialFormProtectsStateOfLife = true := by
  simp only [MatrimonialOrderModel.isLicitOrder, Bool.and_eq_true] at hlic
  exact ⟨hlic.1.1.1.2, hlic.1.1.2, hlic.1.2, hb⟩

/-- `B44` / `CCC 1664`: unity, indissolubility, and fecundity exclude polygamy, divorce, and refusal (`from 1640, 1645, 1652`). -/
theorem inBrief_1664_entailed (m : MatrimonialOrderModel) (n : ConjugalMoralNorms)
    (b : B44BridgePremises)
    (hind : m.isAbsolutelyIndissolubleOrder = true)
    (hnorms : n.allUpheld = true)
    (hb : b.unityIndissolubilityFecundityAreEssentialTriad = true) :
    m.kernelCovenant.unityMonogamous = true ∧
    m.kernelCovenant.opennessToFecundity = true ∧
    n.unityExcludesPolygamy = true ∧
    (polygamyAct (goodConjugalIntention "any") []).evaluateObjective = .morallyEvil ∧
    (refusalOfFertilityAct (goodConjugalIntention "any") []).evaluateObjective = .morallyEvil ∧
    b.unityIndissolubilityFecundityAreEssentialTriad = true := by
  have hk := ratified_consummated_marriage_indissoluble
    (by
      simp only [MatrimonialOrderModel.isAbsolutelyIndissolubleOrder, Bool.and_eq_true] at hind
      exact hind.2)
  simp only [ConjugalMoralNorms.allUpheld, Bool.and_eq_true] at hnorms
  exact ⟨hk.2.1, hk.2.2.2.1, hnorms.1.1.1.1.1.2,
    polygamy_always_morally_evil _ _, refusal_of_fertility_always_morally_evil _ _, hb⟩

/-- `B44` / `CCC 1665`: remarriage after valid bond violates divine law without Church separation (`from 1650..1651`). -/
theorem inBrief_1665_entailed (s : MaritalIrregularSituation) (b : B44BridgePremises)
    (hvalid : s.firstMarriageValid = true)
    (hremar : s.contractedCivilRemarriage = true)
    (hnocont : s.repentedAndCommittedToContinence = false)
    (hinChurch : s.separatedFromChurch = false)
    (hedu : s.encouragedToEducateChildrenInFaith = true)
    (hb : b.remarriedRemainInChurchWithoutEucharist = true) :
    s.contravenesDivineLaw = true ∧
    s.mayReceiveEucharist = false ∧
    s.separatedFromChurch = false ∧
    s.encouragedToEducateChildrenInFaith = true ∧
    b.remarriedRemainInChurchWithoutEucharist = true := by
  have hd := divorced_remarried_status_consequences s hvalid hremar hnocont hinChurch
  exact ⟨hd.1, hd.2.1, hd.2.2.2.2, hedu, hb⟩

/-- `B44` / `CCC 1666`: domestic church summary anchored non-vacuously via `PastoralAnchor` (`from 1656..1657`). -/
theorem inBrief_1666_anchored (b : B44BridgePremises)
    (hb : b.homeReceivesFirstProclamationAsDomesticChurch = true) :
    anchor_1666.node.cccId = 1666 ∧
    anchor_1666.span.spanEnd = 249 ∧
    anchor_1656.node.cccId = 1656 ∧
    anchor_1657.node.cccId = 1657 ∧
    b.homeReceivesFirstProclamationAsDomesticChurch = true :=
  ⟨rfl, rfl, rfl, rfl, hb⟩

/-!
### Section 6: Constructive Non-Triviality Witnesses & Separation Proofs
-/

def sampleOntology : SpousalOntologyRecord :=
  { epoch := .christicRenewal
    scripturalArcSpansCreationToFeast := true
    creatorAuthoredInstitution := true
    notPurelyHumanConvention := true
    universalCulturalRecognition := true
    humanCreatedForLoveAsImage := true
    maleFemaleEqualComplementary := true
    intendedFecundStewardship := true
    oneFleshUnbreakableDesign := true
    threatenedByDiscordAndDomination := true
    disorderSource := .ancestralAndPersonalSin
    creationOrderPersists := true
    condition := .healedThroughGrace
    divineGraceNeverRefused := true
    graceNeededToAchieveFullUnion := true }

def sampleBaseMatrimonyCfg : SacramentalConfig :=
  { sacrament := .matrimony
    matter := { kind := .matrimony, isProperMatter := true, physicalSign := "mutualConsentSign" }
    form := { kind := .matrimony, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .layOrUnbaptized, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "contractMarriage"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true }
        toDoWhatChurchDoes := true }
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

def sampleKernelCovenant (bothBap : Bool) : MatrimonialCovenant :=
  { baseConfig := sampleBaseMatrimonyCfg
    spousesAreMinisters := true
    freeInformedConsent := true
    bothSpousesBaptized := bothBap
    unityMonogamous := true
    conjugalFidelity := true
    opennessToFecundity := true
    orderedToGoodOfSpouses := true
    ratified := true
    consummated := true }

def sampleParty (pid : Nat) (sx : SpousalSex) (bap cath grace : Bool) : ContractingParty :=
  { partyId := pid
    sex := sx
    isBaptized := bap
    isCatholic := cath
    hasSanctifyingGrace := grace
    freeFromConstraint := true
    freeFromGraveFear := true
    freeFromNaturalOrEcclesialImpediment := true
    deliberateMutualSelfGift := true
    acceptsEssentialEndsAndProperties := true }

def sampleCelebrationForm (trad : MarriageRiteTradition) (eastBless perm disp : Bool) :
    CelebrationForm :=
  { riteTradition := trad
    spousesMutuallyExchangeConsent := true
    priestOrDeaconAssists := true
    easternPriestlyBlessingGiven := eastBless
    epiclesisAndBlessingInvoked := true
    witnessesPresent := true
    publicLiturgicalCelebration := true
    celebratedDuringEucharist := true
    penancePreparationOffered := true
    marriagePreparationReceived := true
    expressPermissionGranted := perm
    expressDisparityDispensationGranted := disp
    catholicFaithObligationConfirmed := true
    nonCatholicNotifiedOfObligations := true }

def sampleGraceProfile : SpousalGraceProfile :=
  { covenantOfChristAndChurchSignified := true
    holySpiritSealsCovenant := true
    perfectsHumanLove := true
    strengthensIndissolubleUnity := true
    mutualSanctificationSupport := true
    fruitOfCrossAndEucharist := true
    foretasteOfHeavenlyBanquet := true
    spousalAndVirginityBothFromLord := true }

def sampleBondProfile : MatrimonialBondProfile :=
  { sealedByGod := true
    perpetualAndExclusive := true
    ratified := true
    consummated := true
    imprintsSacramentalCharacter := false
    churchCanDissolveRatifiedConsummated := false }

def sampleLatinSacramentalMarriage : MatrimonialOrderModel :=
  { ontology := sampleOntology
    kernelCovenant := sampleKernelCovenant true
    firstParty := sampleParty 1 .man true true true
    secondParty := sampleParty 2 .woman true true true
    confessionalKind := .twoCatholics
    form := sampleCelebrationForm .latinRite false false false
    graceProfile := sampleGraceProfile
    bond := sampleBondProfile
    tribunalStatus := .presumedValid
    priorNaturalObligationsDischarged := true
    canaConfirmsGoodness := true
    baptismIsNuptialBathToEucharist := true }

def sampleEasternMarriage (withBlessing : Bool) : MatrimonialOrderModel :=
  { sampleLatinSacramentalMarriage with
      form := sampleCelebrationForm .easternRite withBlessing false false }

def sampleMixedMarriage (withPermission : Bool) : MatrimonialOrderModel :=
  { sampleLatinSacramentalMarriage with
      secondParty := sampleParty 2 .woman true false true
      confessionalKind := .mixedBaptizedNonCatholic
      form := sampleCelebrationForm .latinRite false withPermission false }

def sampleDisparityOfCultMarriage (withDispensation : Bool) : MatrimonialOrderModel :=
  { sampleLatinSacramentalMarriage with
      kernelCovenant := sampleKernelCovenant false
      secondParty := sampleParty 2 .woman false false false
      confessionalKind := .disparityOfCult
      form := sampleCelebrationForm .latinRite false false withDispensation }

theorem sample_latin_marriage_valid_licit_fruitful_indissoluble :
    sampleLatinSacramentalMarriage.isValidOrder = true ∧
    sampleLatinSacramentalMarriage.isLicitOrder = true ∧
    sampleLatinSacramentalMarriage.isFruitfulOrder = true ∧
    sampleLatinSacramentalMarriage.isSacramentalOrder = true ∧
    sampleLatinSacramentalMarriage.isAbsolutelyIndissolubleOrder = true ∧
    sampleLatinSacramentalMarriage.bond.imprintsSacramentalCharacter = false := by
  decide

theorem eastern_blessing_separates_validity :
    (sampleEasternMarriage true).isValidOrder = true ∧
    (sampleEasternMarriage false).isValidOrder = false := by
  decide

theorem mixed_permission_separates_liceity :
    (sampleMixedMarriage true).isLicitOrder = true ∧
    (sampleMixedMarriage false).isValidOrder = true ∧
    (sampleMixedMarriage false).isLicitOrder = false := by
  decide

theorem disparity_dispensation_separates_natural_validity :
    (sampleDisparityOfCultMarriage true).isValidOrder = true ∧
    (sampleDisparityOfCultMarriage true).isSacramentalOrder = false ∧
    (sampleDisparityOfCultMarriage false).isValidOrder = false := by
  decide

/-- Explicit separation proving `isBaptized` and `hasSanctifyingGrace` never collapse. -/
theorem baptism_and_sanctifying_grace_separated :
    ∃ p1 p2 : ContractingParty,
      p1.isBaptized = true ∧ p1.hasSanctifyingGrace = false ∧
      p2.isBaptized = false ∧ p2.hasSanctifyingGrace = true ∧
      p1 ≠ p2 := by
  refine ⟨sampleParty 10 .man true true false, sampleParty 11 .woman false false true,
    rfl, rfl, rfl, rfl, ?_⟩
  intro h
  cases h

theorem spousal_sex_non_trivial : SpousalSex.man ≠ SpousalSex.woman := by
  intro h; cases h

theorem rite_tradition_non_trivial :
    MarriageRiteTradition.latinRite ≠ MarriageRiteTradition.easternRite := by
  intro h; cases h

theorem disorder_source_non_trivial :
    DisorderSource.createdNatureItself ≠ DisorderSource.ancestralAndPersonalSin := by
  intro h; cases h

end FormalCCC.BlindB.Pillar2.Matrimony
