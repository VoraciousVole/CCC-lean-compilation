import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_13_Matrimony` (`CCC 1601..1666`):
- Body paragraphs: `CCC 1601..1658` (58 paragraphs)
- *In Brief* block `B44`: `CCC 1659..1666` (8 paragraphs)
- Total: 66 paragraphs (`R1=7, R2=30, R3=17, R4=12`).

Core invariants:
1. Depends strictly on `FormalCCC.Kernel` (`Core`, `Ontology`, `Sacramental`, `SacramentsExt`,
   `Deontic`, `Pastoral`) and `FormalCCC.Structure` (`Pillar2`, `InBriefMap`).
2. Reuses `Kernel.MatrimonialCovenant`, `Kernel.matrimony_consent_essential`,
   `Kernel.matrimony_sacramental_requires_baptized_spouses`, and
   `Kernel.ratified_consummated_marriage_indissoluble`.
3. Separates Latin and Eastern ministerial traditions (`CCC 1623`): Latin spouses mutually
   confer the sacrament, whereas Eastern validity additionally requires the priestly blessing.
4. Separates Matrimony's non-character status (`SacramentKind.matrimony.hasCharacter = false`,
   repeatable after widowhood) from the irrevocable lifetime bond of a ratified and consummated
   sacramental union (`CCC 1638..1640`).
5. Keeps `isBaptized` independent from `hasSanctifyingGrace`, `hasIndelibleBaptismalCharacter`,
   and `inValidLivingBond`, preventing state collapse across mixed unions, post-baptismal sin,
   and divorced-and-remarried pastoral situations (`CCC 1633..1637, 1650..1651`).
6. Encodes `R3_DEONTIC` acts via `Kernel.Deontic.MoralAct`, separating objective disorder from
   subjective culpability.
7. Anchors all 12 `R4_PASTORAL` paragraphs (`1609, 1610, 1611, 1618, 1619, 1636, 1654, 1655,
   1656, 1657, 1658, 1666`) non-vacuously via `Kernel.Pastoral` types.
8. Proves all 8 *In Brief* entailments (`B44: 1659..1666`) with explicit typed bridge hypotheses.
-/

namespace FormalCCC.BlindA.Pillar2.Matrimony

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Core Domain Enumerations -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
Cluster descriptor for `P2_13_Matrimony` (`CCC 1601..1666`).
-/
def clusterRef_P2_13 : ClusterRef :=
  { clusterId := "P2_13_Matrimony"
    pillar := 2
    startId := 1601
    endId := 1666
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
Checks that `P2_13_Matrimony` stays within canonical Pillar 2 boundaries.
-/
theorem clusterRef_P2_13_valid : clusterRef_P2_13.isValid = true := rfl

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Canonical tradition governing ministerial celebration of marriage.
-/
inductive MarriageTradition where
  | latinRite
  | easternChurches
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Distinctness of Latin and Eastern traditions prevents collapsing their validity rules.
-/
theorem marriageTradition_distinct :
    MarriageTradition.latinRite ≠ MarriageTradition.easternChurches := by
  intro h; cases h

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
Ecclesial-baptismal classification of a contracting couple.
-/
inductive ConfessionalUnionKind where
  | bothCatholic
  | mixedMarriage
  | disparityOfCult
  | bothUnbaptized
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
All three canonical non-identical union kinds remain pairwise distinct.
-/
theorem confessionalUnionKind_pairwise_distinct :
    ConfessionalUnionKind.bothCatholic ≠ ConfessionalUnionKind.mixedMarriage ∧
    ConfessionalUnionKind.mixedMarriage ≠ ConfessionalUnionKind.disparityOfCult ∧
    ConfessionalUnionKind.bothCatholic ≠ ConfessionalUnionKind.disparityOfCult ∧
    ConfessionalUnionKind.disparityOfCult ≠ ConfessionalUnionKind.bothUnbaptized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
Biological-personal complement of marriage contracting parties.
-/
inductive SpousalSex where
  | man
  | woman
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
Personal state record strictly decoupling `isBaptized` from `hasSanctifyingGrace`,
indelible baptismal character, and active matrimonial bond.
-/
structure SpousalPersonState where
  sex : SpousalSex
  isCatholic : Bool
  isBaptized : Bool
  hasBaptismalCharacter : Bool
  hasSanctifyingGrace : Bool
  freeFromNaturalImpediment : Bool
  freeFromEcclesialImpediment : Bool
  inValidLivingBond : Bool
  civillyRemarriedWhileBound : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
Witness proving `isBaptized` and `hasSanctifyingGrace` vary independently.
-/
theorem baptized_independent_of_sanctifyingGrace :
    ∃ s1 s2 : SpousalPersonState,
      s1.isBaptized = true ∧ s1.hasSanctifyingGrace = true ∧
      s2.isBaptized = true ∧ s2.hasSanctifyingGrace = false ∧
      s1 ≠ s2 := by
  refine ⟨{
    sex := .man, isCatholic := true, isBaptized := true, hasBaptismalCharacter := true,
    hasSanctifyingGrace := true, freeFromNaturalImpediment := true,
    freeFromEcclesialImpediment := true, inValidLivingBond := true,
    civillyRemarriedWhileBound := false
  }, {
    sex := .man, isCatholic := true, isBaptized := true, hasBaptismalCharacter := true,
    hasSanctifyingGrace := false, freeFromNaturalImpediment := true,
    freeFromEcclesialImpediment := true, inValidLivingBond := true,
    civillyRemarriedWhileBound := true
  }, rfl, rfl, rfl, rfl, ?_⟩
  intro h; cases h

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
Witness proving a person may hold sanctifying grace/good faith before baptism
without falsely marking `isBaptized = true`.
-/
theorem grace_possible_without_baptism_flag_collapse :
    ∃ s : SpousalPersonState, s.isBaptized = false ∧ s.hasSanctifyingGrace = true := by
  refine ⟨{
    sex := .woman, isCatholic := false, isBaptized := false, hasBaptismalCharacter := false,
    hasSanctifyingGrace := true, freeFromNaturalImpediment := true,
    freeFromEcclesialImpediment := true, inValidLivingBond := false,
    civillyRemarriedWhileBound := false
  }, rfl, rfl⟩

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
Helper checking whether a pair of parties forms a man-woman couple.
-/
def isManWomanPair (a b : SpousalPersonState) : Bool :=
  (a.sex == .man && b.sex == .woman) || (a.sex == .woman && b.sex == .man)

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
Classify a contracting couple from the baptismal and Catholic status of both spouses.
-/
def classifyUnion (a b : SpousalPersonState) : ConfessionalUnionKind :=
  if a.isCatholic && b.isCatholic then .bothCatholic
  else if a.isBaptized && b.isBaptized && (a.isCatholic || b.isCatholic) then .mixedMarriage
  else if (a.isCatholic && !b.isBaptized) || (!a.isBaptized && b.isCatholic) then .disparityOfCult
  else .bothUnbaptized

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Sacramental dignity arises only when both parties are baptized.
-/
theorem classifyUnion_bothBaptized_iff (a b : SpousalPersonState)
    (hcatImp : (a.isCatholic = true → a.isBaptized = true) ∧
               (b.isCatholic = true → b.isBaptized = true))
    (honeCat : a.isCatholic = true ∨ b.isCatholic = true) :
    (classifyUnion a b = .bothCatholic ∨ classifyUnion a b = .mixedMarriage) ↔
    (a.isBaptized = true ∧ b.isBaptized = true) := by
  cases ha : a.isCatholic <;> cases hb : b.isCatholic <;>
    cases hab : a.isBaptized <;> cases hbb : b.isBaptized <;>
    simp [classifyUnion, ha, hb, hab, hbb] at hcatImp honeCat ⊢

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Canonical helper building a base `Kernel.SacramentalConfig` for matrimony.
-/
def mkMatrimonyBaseConfig (role : MinisterialRole) (inGrace hasAuth emergency followNorms : Bool)
    (deliberate churchDirected living eligible proxy noObex openGrace : Bool) : SacramentalConfig :=
  { sacrament := .matrimony
    matter := { kind := .matrimony, isProperMatter := true, physicalSign := "spousalConsentSign" }
    form := { kind := .matrimony, isProperForm := true, trinitarianInvocation := true }
    minister := { role := role, isInStateOfGrace := inGrace, hasCanonicalJurisdictionOrNecessity := hasAuth }
    intention :=
      { voluntary :=
          { isDeliberate := deliberate
            primaryEnd :=
              { targetLabel := "contractMarriage"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := churchDirected }
        toDoWhatChurchDoes := churchDirected }
    recipient :=
      { isLivingHuman := living
        eligibleRecipient := eligible
        hasFaithOrEcclesialProxy := proxy
        freeOfMoralObstacle := noObex
        openToGrace := openGrace }
    context := { isEmergencyNecessity := emergency, followsLiturgicalNorms := followNorms } }

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
Standard canonical matrimony base configuration.
-/
def sampleMatrimonyBaseConfig : SacramentalConfig :=
  mkMatrimonyBaseConfig .layOrUnbaptized true true false true true true true true true true true

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
Anti-Donatist sanity check reusing `Kernel.valid_independent_of_minister_holiness`.
-/
theorem matrimony_validity_independent_of_minister_holiness (cfg : SacramentalConfig) (g : Bool) :
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g } }).isValid = cfg.isValid :=
  valid_independent_of_minister_holiness cfg g

/-! ## Section 1: Marriage in God's Plan, Fall, Pedagogy, Christ & Virginity (`CCC 1601..1620`) -/

/--
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
Ontological foundation of marriage in creation and salvation history.
-/
structure MatrimonialCreationOrder where
  authoredByCreator : Bool
  merelyHumanConvention : Bool
  endowedWithDivineLaws : Bool
  manAndWomanEqualDignity : Bool
  createdForMutualHelp : Bool
  twoBecomeOneFlesh : Bool
  imageOfDivineFaithfulLove : Bool
  blessedForFecundityAndStewardship : Bool
  spansCreationToLambFeast : Bool
  culturalVariationsExist : Bool
  commonPermanentTraitsPersist : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1602 span=0..460 register=R1_ONTOLOGY
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
Canonical predicate confirming divine authorship, equality, unity, and persistence across cultures.
-/
def MatrimonialCreationOrder.isCanonical (m : MatrimonialCreationOrder) : Bool :=
  m.authoredByCreator &&
  !m.merelyHumanConvention &&
  m.endowedWithDivineLaws &&
  m.manAndWomanEqualDignity &&
  m.createdForMutualHelp &&
  m.twoBecomeOneFlesh &&
  m.imageOfDivineFaithfulLove &&
  m.blessedForFecundityAndStewardship &&
  m.spansCreationToLambFeast &&
  m.commonPermanentTraitsPersist

/--
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
Cultural diversity in historical marriage customs never negates divine authorship or invariant core traits.
-/
theorem creation_order_not_reducible_to_convention {m : MatrimonialCreationOrder}
    (h : m.isCanonical = true) :
    m.authoredByCreator = true ∧
    m.merelyHumanConvention = false ∧
    m.commonPermanentTraitsPersist = true ∧
    m.manAndWomanEqualDignity = true := by
  simp only [MatrimonialCreationOrder.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.2, h.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=1604 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1605 span=0..580 register=R1_ONTOLOGY
Concrete canonical witness for `MatrimonialCreationOrder`.
-/
def canonicalCreationOrder : MatrimonialCreationOrder :=
  { authoredByCreator := true
    merelyHumanConvention := false
    endowedWithDivineLaws := true
    manAndWomanEqualDignity := true
    createdForMutualHelp := true
    twoBecomeOneFlesh := true
    imageOfDivineFaithfulLove := true
    blessedForFecundityAndStewardship := true
    spansCreationToLambFeast := true
    culturalVariationsExist := true
    commonPermanentTraitsPersist := true }

theorem canonicalCreationOrder_valid : canonicalCreationOrder.isCanonical = true := by
  decide

/--
@provenance ccc_id=1606 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
Origin of relational disorder: stems from primal sin rather than created human nature,
while the underlying order persists and requires divine grace for healing.
-/
inductive RelationalDisorderOrigin where
  | createdNatureItself
  | primalSinRupture
  deriving DecidableEq, Repr, BEq

structure MarriageUnderSin where
  disorderOrigin : RelationalDisorderOrigin
  discordThreatensUnion : Bool
  dominationAndLustDistortAttraction : Bool
  childbearingAndWorkBurdened : Bool
  creationOrderPersistsThoughWounded : Bool
  graceRefusedByGod : Bool
  graceRequiredForOriginalUnion : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1606 span=0..496 register=R1_ONTOLOGY
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
Orthodox diagnosis attributing marriage wounds to sin while affirming persistent order and merciful grace.
-/
def MarriageUnderSin.isOrthodoxDiagnosis (s : MarriageUnderSin) : Bool :=
  (s.disorderOrigin == .primalSinRupture) &&
  s.discordThreatensUnion &&
  s.dominationAndLustDistortAttraction &&
  s.childbearingAndWorkBurdened &&
  s.creationOrderPersistsThoughWounded &&
  !s.graceRefusedByGod &&
  s.graceRequiredForOriginalUnion

/--
@provenance ccc_id=1607 span=0..592 register=R1_ONTOLOGY
@provenance ccc_id=1608 span=0..310 register=R1_ONTOLOGY
Relational disorder cannot originate in created nature; grace remains offered and necessary.
-/
theorem fall_disorder_from_sin_not_nature {s : MarriageUnderSin}
    (h : s.isOrthodoxDiagnosis = true) :
    s.disorderOrigin ≠ .createdNatureItself ∧
    s.creationOrderPersistsThoughWounded = true ∧
    s.graceRefusedByGod = false ∧
    s.graceRequiredForOriginalUnion = true := by
  simp only [MarriageUnderSin.isOrthodoxDiagnosis, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
  intro heq
  rw [heq] at h
  cases h.1.1.1.1.1.1

/--
@provenance ccc_id=1609 span=0..371 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1609` in `p2Chunk10`.
-/
def node_1609 : ParagraphNode := p2Chunk10.get ⟨43, by decide⟩

/-- Non-vacuous pastoral anchor for mercy and remedial value of marriage post-Fall (`CCC 1609`). -/
def pastoralAnchor_1609 : PastoralAnchor :=
  { node := node_1609
    span := { cccId := 1609, spanStart := 0, spanEnd := 371, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/-- Typological linkage from Genesis remedy to New Covenant grace (`CCC 1609 -> 1615, 1642`). -/
def typology_1609 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1609
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1615, 1642]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1609 span=0..371 register=R4_PASTORAL
Structural bounds and fulfillment check for `CCC 1609`.
-/
theorem pastoralAnchor_1609_coherent :
    pastoralAnchor_1609.span.cccId = 1609 ∧
    pastoralAnchor_1609.span.spanEnd ≤ pastoralAnchor_1609.node.charLength ∧
    typology_1609.fulfillmentCccIds = [1615, 1642] := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1609).trans (by decide),
         (PastoralAnchor.span_bounded pastoralAnchor_1609).2, rfl⟩

/--
@provenance ccc_id=1610 span=0..471 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1610` in `p2Chunk10`.
-/
def node_1610 : ParagraphNode := p2Chunk10.get ⟨44, by decide⟩

/-- Non-vacuous pastoral anchor for Old Law pedagogy (`CCC 1610`). -/
def pastoralAnchor_1610 : PastoralAnchor :=
  { node := node_1610
    span := { cccId := 1610, spanStart := 0, spanEnd := 471, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/-- Typological progression from Mosaic concession to Christ's original standard (`CCC 1610 -> 1614`). -/
def typology_1610 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1610
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1614]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1610 span=0..471 register=R4_PASTORAL
Structural bounds and fulfillment link for `CCC 1610`.
-/
theorem pastoralAnchor_1610_coherent :
    pastoralAnchor_1610.span.cccId = 1610 ∧
    typology_1610.fulfillmentCccIds.all validParagraphId = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1610).trans (by decide),
         typology_1610.fulfillmentIdsValid⟩

/--
@provenance ccc_id=1611 span=0..531 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1611` in `p2Chunk10`.
-/
def node_1611 : ParagraphNode := p2Chunk10.get ⟨45, by decide⟩

/-- Non-vacuous pastoral anchor for prophetic nuptial imagery (`CCC 1611`). -/
def pastoralAnchor_1611 : PastoralAnchor :=
  { node := node_1611
    span := { cccId := 1611, spanStart := 0, spanEnd := 531, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/-- Scripturally backed anchor for prophetic covenant song (`CCC 1611`). -/
def liturgicalAnchor_1611 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1611
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/-- Typological linkage from prophetic covenant fidelity to Christ-Church mystery (`CCC 1611 -> 1612, 1616`). -/
def typology_1611 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1611
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1612, 1616]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1611 span=0..531 register=R4_PASTORAL
Coherence proof for prophetic nuptial anchor `CCC 1611`.
-/
theorem pastoralAnchor_1611_coherent :
    liturgicalAnchor_1611.anchor.span.cccId = 1611 ∧
    liturgicalAnchor_1611.disposesToOpenReception = true ∧
    typology_1611.fulfillmentCccIds = [1612, 1616] := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1611).trans (by decide), rfl, rfl⟩

/--
@provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL
@provenance ccc_id=1613 span=0..354 register=R2_SACRAMENTAL
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
Sacramental economy of marriage renewed in the Lord: Incarnation, Cana, Cross grace,
Pauline Christ-Church mystery, and baptismal-nuptial link to Eucharist.
-/
structure MarriageInTheLord where
  covenant : MatrimonialCovenant
  israelCovenantPreparedIncarnation : Bool
  canaConfirmsGoodnessAndPresence : Bool
  graceIsFruitOfCross : Bool
  restoresOriginalOrder : Bool
  signifiesChristAndChurchUnion : Bool
  baptismAsNuptialBathPrecedes : Bool
  communicatesSacramentalGrace : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1612 span=0..297 register=R2_SACRAMENTAL
@provenance ccc_id=1613 span=0..354 register=R2_SACRAMENTAL
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
Checks full Christological and ecclesial coherence of sacramental marriage.
-/
def MarriageInTheLord.isCanonical (ml : MarriageInTheLord) : Bool :=
  ml.covenant.isSacramentalMarriage &&
  ml.israelCovenantPreparedIncarnation &&
  ml.canaConfirmsGoodnessAndPresence &&
  ml.graceIsFruitOfCross &&
  ml.restoresOriginalOrder &&
  ml.signifiesChristAndChurchUnion &&
  ml.baptismAsNuptialBathPrecedes &&
  ml.communicatesSacramentalGrace

/--
@provenance ccc_id=1617 span=0..477 register=R2_SACRAMENTAL
Every canonical Christian marriage in the Lord presupposes baptism of both spouses.
-/
theorem marriageInTheLord_requires_baptized_spouses {ml : MarriageInTheLord}
    (h : ml.isCanonical = true) :
    ml.covenant.bothSpousesBaptized = true ∧
    ml.signifiesChristAndChurchUnion = true ∧
    ml.communicatesSacramentalGrace = true := by
  simp only [MarriageInTheLord.isCanonical, Bool.and_eq_true] at h
  have hcov := matrimony_sacramental_requires_baptized_spouses h.1.1.1.1.1.1.1
  exact ⟨hcov.2, h.1.1.2, h.2⟩

/--
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
Mosaic divorce permission classified explicitly against Christ's permanent norm.
-/
inductive DivorceNormLayer where
  | originalCreatorLaw
  | mosaicConcessionHardnessOfHeart
  | christDefinitiveRestoration
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
Christ's teaching restores the original law rather than treating Mosaic concession as permanent norm.
-/
theorem divorceNormLayer_distinct :
    DivorceNormLayer.mosaicConcessionHardnessOfHeart ≠ DivorceNormLayer.originalCreatorLaw ∧
    DivorceNormLayer.christDefinitiveRestoration ≠ DivorceNormLayer.mosaicConcessionHardnessOfHeart := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h

/--
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
Moral act encoding intentional dissolution of a valid marriage bond.
-/
def divorceValidBondMoralAct (invincibleIgnorance negligent : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := invincibleIgnorance
        culpableNegligence := negligent
        followsJudgmentInGoodFaith := invincibleIgnorance && !negligent }
    object :=
      { objectLabel := "dissolveValidBond"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "seekPeaceOrEscape"
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances :=
      [ { kind := .consequence
          circumstanceLabel := "socialHardship"
          isFitting := false
          hasGoodConsequence := false
          responsibilityModifier := .none } ] }

/--
@provenance ccc_id=1614 span=0..382 register=R3_DEONTIC
Dissolving a valid bond is objectively evil regardless of motivation (`Kernel.intrinsic_evil_object_never_good`).
-/
theorem divorceValidBond_objectively_evil (ign neg : Bool) :
    (divorceValidBondMoralAct ign neg).evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good (divorceValidBondMoralAct ign neg) rfl rfl

/--
@provenance ccc_id=1618 span=0..751 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1618` in `p2Chunk11`.
-/
def node_1618 : ParagraphNode := p2Chunk11.get ⟨2, by decide⟩

/-- Non-vacuous pastoral anchor for consecrated renunciation of marriage (`CCC 1618`). -/
def pastoralAnchor_1618 : PastoralAnchor :=
  { node := node_1618
    span := { cccId := 1618, spanStart := 0, spanEnd := 751, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

def liturgicalAnchor_1618 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1618
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1618 span=0..751 register=R4_PASTORAL
Bounds and scriptural source verification for `CCC 1618`.
-/
theorem pastoralAnchor_1618_coherent :
    liturgicalAnchor_1618.anchor.span.cccId = 1618 ∧
    liturgicalAnchor_1618.anchor.span.spanEnd ≤ liturgicalAnchor_1618.anchor.node.charLength := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1618).trans (by decide),
         (PastoralAnchor.span_bounded pastoralAnchor_1618).2⟩

/--
@provenance ccc_id=1619 span=0..281 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1619` in `p2Chunk11`.
-/
def node_1619 : ParagraphNode := p2Chunk11.get ⟨3, by decide⟩

/-- Non-vacuous pastoral anchor for kingdom-oriented virginity (`CCC 1619`). -/
def pastoralAnchor_1619 : PastoralAnchor :=
  { node := node_1619
    span := { cccId := 1619, spanStart := 0, spanEnd := 281, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

def typology_1619 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1619
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [1620]
    fulfillmentIdsValid := by decide }

/--
@provenance ccc_id=1619 span=0..281 register=R4_PASTORAL
Coherence check linking `CCC 1619` to vocation complementarity `CCC 1620`.
-/
theorem pastoralAnchor_1619_coherent :
    pastoralAnchor_1619.span.cccId = 1619 ∧
    typology_1619.fulfillmentCccIds = [1620] := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1619).trans (by decide), rfl⟩

/--
@provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL
Complementary dignity of Matrimony and consecrated virginity for the Kingdom.
-/
inductive ChristianVocationState where
  | sacramentOfMatrimony
  | kingdomVirginity
  deriving DecidableEq, Repr, BEq

structure VocationComplementarity where
  marriageFromLord : Bool
  virginityFromLord : Bool
  marriageIsTrueGood : Bool
  virginityHigherSign : Bool
  mutualEsteemPreserved : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1620 span=0..656 register=R2_SACRAMENTAL
Denigrating marriage destroys authentic praise of virginity because the better presupposes the good.
-/
def VocationComplementarity.isBalanced (v : VocationComplementarity) : Bool :=
  v.marriageFromLord && v.virginityFromLord &&
  v.marriageIsTrueGood && v.virginityHigherSign &&
  v.mutualEsteemPreserved

theorem vocationComplementarity_rejects_marriage_denigration {v : VocationComplementarity}
    (hden : v.marriageIsTrueGood = false) :
    v.isBalanced = false := by
  simp [VocationComplementarity.isBalanced, hden]

/-! ## Section 2: Celebration, Ministers (Latin vs. Eastern), and Epiclesis (`CCC 1621..1624`) -/

/--
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
Liturgical setting of marriage inside Holy Mass and penitential preparation.
-/
structure MarriageLiturgicalCelebration where
  tradition : MarriageTradition
  celebratedDuringMass : Bool
  bothPartiesCatholic : Bool
  connectedToPaschalMystery : Bool
  sealsConsentInEucharisticOffering : Bool
  spousesPreparedViaPenance : Bool
  validCelebration : Bool
  worthyCelebration : Bool
  fruitfulCelebration : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
@provenance ccc_id=1622 span=0..299 register=R2_SACRAMENTAL
Checks liturgical normativity for Catholic marriage celebrations.
-/
def MarriageLiturgicalCelebration.isExemplary (c : MarriageLiturgicalCelebration) : Bool :=
  (!c.bothPartiesCatholic || (c.tradition != .latinRite) || c.celebratedDuringMass) &&
  c.connectedToPaschalMystery &&
  c.sealsConsentInEucharisticOffering &&
  c.validCelebration &&
  c.worthyCelebration &&
  c.fruitfulCelebration

/--
@provenance ccc_id=1621 span=0..763 register=R2_SACRAMENTAL
For two Catholics in the Latin rite, exemplary celebration takes place during Holy Mass.
-/
theorem latin_catholic_exemplary_uses_mass {c : MarriageLiturgicalCelebration}
    (hex : c.isExemplary = true)
    (hlat : c.tradition = .latinRite)
    (hcat : c.bothPartiesCatholic = true) :
    c.celebratedDuringMass = true := by
  simp only [MarriageLiturgicalCelebration.isExemplary, hlat, hcat, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_true, Bool.false_or] at hex
  rcases hex.1.1.1.1.1 with hne | hmass
  · exact absurd hne (by decide)
  · exact hmass

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Tradition-sensitive minister model (`CCC 1623`):
- Latin tradition: spouses mutually confer the sacrament; priestly blessing is NOT a validity condition.
- Eastern tradition: priest (bishop or presbyter) is witness AND his blessing IS required for validity.
-/
structure MarriageMinisterProfile where
  tradition : MarriageTradition
  spousesMutuallyConferConsent : Bool
  expressedBeforeChurch : Bool
  assistingClericIsPriestOrBishop : Bool
  priestlyBlessingConferred : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Tradition-indexed validity predicate for ministerial conferral.
-/
def MarriageMinisterProfile.isValidMinisterialConferral (mp : MarriageMinisterProfile) : Bool :=
  mp.spousesMutuallyConferConsent &&
  mp.expressedBeforeChurch &&
  match mp.tradition with
  | .latinRite => true
  | .easternChurches => mp.assistingClericIsPriestOrBishop && mp.priestlyBlessingConferred

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
In Eastern Churches, omitting the priestly blessing invalidates the sacrament.
-/
theorem eastern_requires_priestly_blessing_for_validity (mp : MarriageMinisterProfile)
    (heast : mp.tradition = .easternChurches)
    (hnoBless : mp.priestlyBlessingConferred = false) :
    mp.isValidMinisterialConferral = false := by
  simp [MarriageMinisterProfile.isValidMinisterialConferral, heast, hnoBless]

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
In Eastern Churches, a deacon or lay witness alone cannot satisfy the priestly blessing rule.
-/
theorem eastern_requires_priest_or_bishop (mp : MarriageMinisterProfile)
    (heast : mp.tradition = .easternChurches)
    (hnoPriest : mp.assistingClericIsPriestOrBishop = false) :
    mp.isValidMinisterialConferral = false := by
  simp [MarriageMinisterProfile.isValidMinisterialConferral, heast, hnoPriest]

/--
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
Explicit separation between Latin and Eastern ministerial validity requirements.
-/
theorem latin_and_eastern_minister_rules_distinct :
    ∃ ml me : MarriageMinisterProfile,
      ml.tradition = .latinRite ∧
      me.tradition = .easternChurches ∧
      ml.priestlyBlessingConferred = false ∧
      me.priestlyBlessingConferred = false ∧
      ml.isValidMinisterialConferral = true ∧
      me.isValidMinisterialConferral = false := by
  refine ⟨{
    tradition := .latinRite
    spousesMutuallyConferConsent := true
    expressedBeforeChurch := true
    assistingClericIsPriestOrBishop := false
    priestlyBlessingConferred := false
  }, {
    tradition := .easternChurches
    spousesMutuallyConferConsent := true
    expressedBeforeChurch := true
    assistingClericIsPriestOrBishop := true
    priestlyBlessingConferred := false
  }, rfl, rfl, rfl, rfl, by decide, by decide⟩

/--
@provenance ccc_id=1624 span=0..389 register=R2_SACRAMENTAL
Liturgical epiclesis bestowing the Holy Spirit as seal and enduring source of spousal fidelity.
-/
structure MatrimonialEpiclesis where
  prayerOfBlessingInvoked : Bool
  epiclesisInvoked : Bool
  holySpiritAsSealOfCovenant : Bool
  sourceOfRenewedFidelity : Bool
  deriving DecidableEq, Repr, BEq

def MatrimonialEpiclesis.isCanonical (ep : MatrimonialEpiclesis) : Bool :=
  ep.prayerOfBlessingInvoked &&
  ep.epiclesisInvoked &&
  ep.holySpiritAsSealOfCovenant &&
  ep.sourceOfRenewedFidelity

theorem epiclesis_seals_covenant {ep : MatrimonialEpiclesis} (h : ep.isCanonical = true) :
    ep.holySpiritAsSealOfCovenant = true ∧ ep.sourceOfRenewedFidelity = true := by
  simp only [MatrimonialEpiclesis.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-! ## Section 3: Free Informed Consent, Nullity, Canonical Form & Preparation (`CCC 1625..1632`) -/

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1627 span=0..264 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Complete specification of spousal consent integrating `Kernel.HumanFreedom`.
-/
structure SpousalConsent where
  partyA : SpousalPersonState
  partyB : SpousalPersonState
  freedomA : HumanFreedom
  freedomB : HumanFreedom
  consentExchanged : Bool
  mutualSelfGift : Bool
  graveExternalFearAbsent : Bool
  substitutedByExternalPower : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Validity of matrimonial consent: man-woman pair, freedom from impediments, deliberate uncoerced
self-gift, and zero substitution by external human power.
-/
def SpousalConsent.isValid (sc : SpousalConsent) : Bool :=
  isManWomanPair sc.partyA sc.partyB &&
  sc.partyA.freeFromNaturalImpediment &&
  sc.partyA.freeFromEcclesialImpediment &&
  sc.partyB.freeFromNaturalImpediment &&
  sc.partyB.freeFromEcclesialImpediment &&
  sc.consentExchanged &&
  sc.mutualSelfGift &&
  sc.freedomA.isAuthenticExercise &&
  sc.freedomB.isAuthenticExercise &&
  sc.graveExternalFearAbsent &&
  !sc.substitutedByExternalPower

/--
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
Without exchanged consent, no valid marriage arises.
-/
theorem consent_lacking_invalid (sc : SpousalConsent) (hno : sc.consentExchanged = false) :
    sc.isValid = false := by
  simp [SpousalConsent.isValid, hno]

/--
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Coercion on either party invalidates matrimonial consent.
-/
theorem coercion_invalidates_consent (sc : SpousalConsent)
    (hcoerce : sc.freedomA.coercedOrCompelled = true ∨ sc.freedomB.coercedOrCompelled = true) :
    sc.isValid = false := by
  rcases hcoerce with ha | hb
  · simp [SpousalConsent.isValid, HumanFreedom.isAuthenticExercise, ha]
  · simp [SpousalConsent.isValid, HumanFreedom.isAuthenticExercise, hb]

/--
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Grave external fear or substitution by another human authority invalidates consent.
-/
theorem fear_or_substitution_invalidates_consent (sc : SpousalConsent)
    (hbad : sc.graveExternalFearAbsent = false ∨ sc.substitutedByExternalPower = true) :
    sc.isValid = false := by
  rcases hbad with hf | hs
  · simp [SpousalConsent.isValid, hf]
  · simp [SpousalConsent.isValid, hs]

/--
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
Direct bridge to `Kernel.matrimony_consent_essential`.
-/
theorem kernel_consent_bridge (m : MatrimonialCovenant) (hno : m.freeInformedConsent = false) :
    m.isValidMarriage = false :=
  matrimony_consent_essential m hno

/--
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
Ecclesiastical declaration of nullity vs. dissolution: nullity affirms no valid union ever existed.
-/
inductive NullityDetermination where
  | marriageNeverExisted
  | validMarriageDissolved
  deriving DecidableEq, Repr, BEq

structure TribunalNullityProcess where
  competentTribunalExamined : Bool
  priorDefectProven : Bool
  determination : NullityDetermination
  priorNaturalObligationsDischarged : Bool
  partiesFreeToMarry : Bool
  deriving DecidableEq, Repr, BEq

def TribunalNullityProcess.isCanonical (tn : TribunalNullityProcess) : Bool :=
  tn.competentTribunalExamined &&
  tn.priorDefectProven &&
  (tn.determination == .marriageNeverExisted) &&
  (!tn.partiesFreeToMarry || tn.priorNaturalObligationsDischarged)

/--
@provenance ccc_id=1629 span=0..372 register=R2_SACRAMENTAL
A canonical declaration of nullity never claims to dissolve a valid marriage.
-/
theorem nullity_never_dissolves_valid_marriage {tn : TribunalNullityProcess}
    (h : tn.isCanonical = true) :
    tn.determination = .marriageNeverExisted ∧
    tn.determination ≠ .validMarriageDissolved := by
  simp only [TribunalNullityProcess.isCanonical, Bool.and_eq_true] at h
  have hdet : tn.determination = .marriageNeverExisted := by
    have hbeq := h.1.2
    cases hd : tn.determination
    · rfl
    · rw [hd] at hbeq; cases hbeq
  exact ⟨hdet, by rw [hdet]; intro hc; cases hc⟩

/--
@provenance ccc_id=1630 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1631 span=0..702 register=R2_SACRAMENTAL
Public ecclesiastical form and the four converging grounds for witnesses and liturgy.
-/
structure EcclesiasticalForm where
  ministerReceivesInChurchName : Bool
  churchBlessingGiven : Bool
  witnessesPresent : Bool
  celebratedInPublicLiturgy : Bool
  establishesEcclesialRightsDuties : Bool
  ensuresCertaintyOfState : Bool
  protectsPublicConsentFidelity : Bool
  deriving DecidableEq, Repr, BEq

def EcclesiasticalForm.isComplete (ef : EcclesiasticalForm) : Bool :=
  ef.ministerReceivesInChurchName &&
  ef.churchBlessingGiven &&
  ef.witnessesPresent &&
  ef.celebratedInPublicLiturgy &&
  ef.establishesEcclesialRightsDuties &&
  ef.ensuresCertaintyOfState &&
  ef.protectsPublicConsentFidelity

/--
@provenance ccc_id=1632 span=0..948 register=R2_SACRAMENTAL
Preparation for responsible and free matrimonial consent involving family, pastors, and community.
-/
structure MarriagePreparation where
  familyExampleAndTeaching : Bool
  pastorAndCommunitySupport : Bool
  timelyFormationInDignityAndChastity : Bool
  preparesFreeResponsibleConsent : Bool
  deriving DecidableEq, Repr, BEq

def MarriagePreparation.isAdequate (mp : MarriagePreparation) : Bool :=
  mp.familyExampleAndTeaching &&
  mp.pastorAndCommunitySupport &&
  mp.timelyFormationInDignityAndChastity &&
  mp.preparesFreeResponsibleConsent

/-! ## Section 4: Mixed Marriages & Disparity of Cult (`CCC 1633..1637`) -/

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Canonical discipline distinguishing express permission (liceity for mixed marriage) from
express dispensation (validity for disparity of cult).
-/
structure CrossConfessionalCase where
  unionKind : ConfessionalUnionKind
  expressPermissionGranted : Bool
  expressDispensationGranted : Bool
  endsAndPropertiesNotExcluded : Bool
  catholicPreservesOwnFaith : Bool
  catholicEducatesChildrenInChurch : Bool
  obligationsDisclosedToOtherParty : Bool
  baseConsentValid : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Shared prerequisites for both permission and dispensation in Latin Church law.
-/
def CrossConfessionalCase.satisfiesSharedAssurances (cc : CrossConfessionalCase) : Bool :=
  cc.endsAndPropertiesNotExcluded &&
  cc.catholicPreservesOwnFaith &&
  cc.catholicEducatesChildrenInChurch &&
  cc.obligationsDisclosedToOtherParty

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Validity rule: disparity of cult requires express dispensation; mixed marriage does not fail
validity for lacking permission alone.
-/
def CrossConfessionalCase.isValid (cc : CrossConfessionalCase) : Bool :=
  cc.baseConsentValid &&
  match cc.unionKind with
  | .bothCatholic => true
  | .mixedMarriage => true
  | .disparityOfCult => cc.expressDispensationGranted && cc.satisfiesSharedAssurances
  | .bothUnbaptized => true

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Liceity rule: mixed marriage requires express permission plus shared assurances.
-/
def CrossConfessionalCase.isLicit (cc : CrossConfessionalCase) : Bool :=
  cc.isValid &&
  match cc.unionKind with
  | .bothCatholic => true
  | .mixedMarriage => cc.expressPermissionGranted && cc.satisfiesSharedAssurances
  | .disparityOfCult => cc.expressDispensationGranted && cc.satisfiesSharedAssurances
  | .bothUnbaptized => true

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Without express dispensation, disparity of cult is invalid in the Latin Church.
-/
theorem disparity_of_cult_without_dispensation_invalid (cc : CrossConfessionalCase)
    (hkind : cc.unionKind = .disparityOfCult)
    (hnoDisp : cc.expressDispensationGranted = false) :
    cc.isValid = false := by
  simp [CrossConfessionalCase.isValid, hkind, hnoDisp]

/--
@provenance ccc_id=1635 span=0..624 register=R2_SACRAMENTAL
Mixed marriage without permission is illicit yet remains valid when consent holds.
-/
theorem mixed_marriage_permission_separates_liceity_from_validity :
    ∃ cc : CrossConfessionalCase,
      cc.unionKind = .mixedMarriage ∧
      cc.expressPermissionGranted = false ∧
      cc.isValid = true ∧
      cc.isLicit = false := by
  refine ⟨{
    unionKind := .mixedMarriage
    expressPermissionGranted := false
    expressDispensationGranted := false
    endsAndPropertiesNotExcluded := true
    catholicPreservesOwnFaith := true
    catholicEducatesChildrenInChurch := true
    obligationsDisclosedToOtherParty := true
    baseConsentValid := true
  }, rfl, rfl, by decide, by decide⟩

/--
@provenance ccc_id=1633 span=0..325 register=R3_DEONTIC
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
Disparity of cult is non-sacramental because both spouses are not baptized (`Kernel` bridge).
-/
theorem disparity_of_cult_not_sacramental (m : MatrimonialCovenant)
    (hunbap : m.bothSpousesBaptized = false) :
    m.isSacramentalMarriage = false := by
  simp [MatrimonialCovenant.isSacramentalMarriage, hunbap]

/--
@provenance ccc_id=1634 span=0..843 register=R3_DEONTIC
Structured acknowledgment of real pastoral tensions in cross-confessional unions without calling
confessional difference itself an insurmountable obstacle.
-/
structure CrossConfessionalTensionAssessment where
  confessionalDifferenceInsurmountable : Bool
  requiresParticularPastoralCare : Bool
  disparityIncreasesRisk : Bool
  childEducationRequiresDiscernment : Bool
  guardAgainstReligiousIndifference : Bool
  deriving DecidableEq, Repr, BEq

def CrossConfessionalTensionAssessment.isBalanced (t : CrossConfessionalTensionAssessment) : Bool :=
  !t.confessionalDifferenceInsurmountable &&
  t.requiresParticularPastoralCare &&
  t.disparityIncreasesRisk &&
  t.childEducationRequiresDiscernment &&
  t.guardAgainstReligiousIndifference

/--
@provenance ccc_id=1636 span=0..449 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1636` in `p2Chunk11`.
-/
def node_1636 : ParagraphNode := p2Chunk11.get ⟨20, by decide⟩

/-- Non-vacuous pastoral anchor for ecumenical pastoral care of mixed marriages (`CCC 1636`). -/
def pastoralAnchor_1636 : PastoralAnchor :=
  { node := node_1636
    span := { cccId := 1636, spanStart := 0, spanEnd := 449, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

structure EcumenicalMixedMarriagePractice where
  anchor : PastoralAnchor
  fostersCommonFaith : Bool
  respectsDifferences : Bool
  helpsResolveEcclesialTensions : Bool

def ecumenicalPractice_1636 : EcumenicalMixedMarriagePractice :=
  { anchor := pastoralAnchor_1636
    fostersCommonFaith := true
    respectsDifferences := true
    helpsResolveEcclesialTensions := true }

/--
@provenance ccc_id=1636 span=0..449 register=R4_PASTORAL
Coherence check for ecumenical mixed-marriage pastoral anchor `CCC 1636`.
-/
theorem pastoralAnchor_1636_coherent :
    ecumenicalPractice_1636.anchor.span.cccId = 1636 ∧
    ecumenicalPractice_1636.fostersCommonFaith = true ∧
    ecumenicalPractice_1636.respectsDifferences = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1636).trans (by decide), rfl, rfl⟩

/--
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
Moral act encoding coerced religious conversion of a non-believing spouse: violates freedom of faith.
-/
def coercedConversionMoralAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "coerceSpouseConversion"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "spouseSalvation"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/--
@provenance ccc_id=1637 span=0..542 register=R3_DEONTIC
Conversion in disparity of cult must remain free; coercing it is objectively evil even for a good end.
-/
theorem coerced_conversion_objectively_evil :
    coercedConversionMoralAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good coercedConversionMoralAct rfl rfl

/-! ## Section 5: Effects — Enduring Bond, Non-Character, Proper Grace (`CCC 1638..1642`) -/

/--
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Distinguishes Matrimony's perpetual lifetime covenant bond from sacramental character.
-/
structure MatrimonialBondEffect where
  covenant : MatrimonialCovenant
  perpetualAndExclusive : Bool
  sealedByGod : Bool
  integratedIntoDivineCovenant : Bool
  churchCanDissolveRatifiedConsummated : Bool
  imprintsSacramentalCharacter : Bool
  repeatableAfterDeathOfSpouse : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1638 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1639 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Canonical effect rules: no character imprint, yet absolute lifetime indissolubility once
sacramentally ratified and consummated.
-/
def MatrimonialBondEffect.isCanonical (be : MatrimonialBondEffect) : Bool :=
  be.covenant.isAbsolutelyIndissoluble &&
  be.perpetualAndExclusive &&
  be.sealedByGod &&
  be.integratedIntoDivineCovenant &&
  !be.churchCanDissolveRatifiedConsummated &&
  (be.imprintsSacramentalCharacter == SacramentKind.matrimony.hasCharacter) &&
  (be.repeatableAfterDeathOfSpouse == SacramentKind.matrimony.isRepeatable)

/--
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
Core anti-collapse theorem separating non-character status from irrevocable covenant bond:
Matrimony imprints NO indelible character (and may be celebrated again after a spouse's death),
yet a ratified and consummated sacramental union cannot be dissolved by any human or ecclesial power.
-/
theorem matrimony_no_character_yet_enduring_bond {be : MatrimonialBondEffect}
    (h : be.isCanonical = true) :
    SacramentKind.matrimony.hasCharacter = false ∧
    SacramentKind.matrimony.isRepeatable = true ∧
    be.imprintsSacramentalCharacter = false ∧
    be.repeatableAfterDeathOfSpouse = true ∧
    be.churchCanDissolveRatifiedConsummated = false ∧
    be.covenant.ratified = true ∧
    be.covenant.consummated = true ∧
    be.covenant.unityMonogamous = true ∧
    be.covenant.conjugalFidelity = true := by
  simp only [MatrimonialBondEffect.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hind := ratified_consummated_marriage_indissoluble h.1.1.1.1.1.1
  have hchar : be.imprintsSacramentalCharacter = false := by
    have := h.1.2
    simp [SacramentKind.hasCharacter] at this
    exact this
  have hrep : be.repeatableAfterDeathOfSpouse = true := by
    have := h.2
    simp [SacramentKind.isRepeatable] at this
    exact this
  exact ⟨rfl, rfl, hchar, hrep, h.1.1.2, hind.2.2.2.2.1, hind.2.2.2.2.2, hind.2.1, hind.2.2.1⟩

/--
@provenance ccc_id=1641 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1642 span=0..1131 register=R2_SACRAMENTAL
Proper sacramental grace bestowed by Christ upon Christian spouses.
-/
structure MatrimonialGraceEffect where
  gift : GraceGift
  christIsSource : Bool
  perfectsConjugalLove : Bool
  strengthensIndissolubleUnity : Bool
  aidsHolinessAndChildEducation : Bool
  sustainsCrossesAndForgiveness : Bool
  foretasteOfLambFeast : Bool
  deriving DecidableEq, Repr, BEq

def MatrimonialGraceEffect.isFruitful (mg : MatrimonialGraceEffect) : Bool :=
  mg.gift.sanctifyingGrace &&
  mg.gift.gratuitouslyGiven &&
  mg.christIsSource &&
  mg.perfectsConjugalLove &&
  mg.strengthensIndissolubleUnity &&
  mg.aidsHolinessAndChildEducation &&
  mg.sustainsCrossesAndForgiveness

theorem matrimonial_grace_requires_christ_source {mg : MatrimonialGraceEffect}
    (h : mg.isFruitful = true) :
    mg.christIsSource = true ∧
    mg.perfectsConjugalLove = true ∧
    mg.sustainsCrossesAndForgiveness = true := by
  simp only [MatrimonialGraceEffect.isFruitful, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.2⟩

/-! ## Section 6: Conjugal Love, Unity, Fidelity, Separation, Divorce, Fecundity & Domestic Church (`CCC 1643..1658`) -/

/--
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1647 span=0..295 register=R3_DEONTIC
@provenance ccc_id=1648 span=0..513 register=R3_DEONTIC
Essential properties of conjugal love rooted in God's irrevocable covenant fidelity.
-/
structure ConjugalLoveSpecification where
  integratesWholePerson : Bool
  unityMonogamous : Bool
  equalPersonalDignity : Bool
  inviolableFidelity : Bool
  indissolubleCommunity : Bool
  opennessToFertility : Bool
  rootedInDivineFidelity : Bool
  sustainedByCommunitySupport : Bool
  deriving DecidableEq, Repr, BEq

def ConjugalLoveSpecification.isAuthentic (cl : ConjugalLoveSpecification) : Bool :=
  cl.integratesWholePerson &&
  cl.unityMonogamous &&
  cl.equalPersonalDignity &&
  cl.inviolableFidelity &&
  cl.indissolubleCommunity &&
  cl.opennessToFertility &&
  cl.rootedInDivineFidelity

/--
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
Moral act encoding polygamy: intrinsically violates exclusive unity and equal personal dignity.
-/
def polygamyMoralAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "contractPolygamousUnion"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "familyExpansion"
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

theorem polygamy_objectively_evil : polygamyMoralAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good polygamyMoralAct rfl rfl

/--
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
Moral act encoding faithful, definitive mutual self-gift.
-/
def faithfulSelfGiftMoralAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := true
    conscience :=
      { attunedToObjectiveOrder := true
        invincibleIgnorance := false
        culpableNegligence := false
        followsJudgmentInGoodFaith := true }
    object :=
      { objectLabel := "faithfulDefinitiveSelfGift"
        conformsToTrueGood := true
        intrinsicallyEvil := false
        intrinsicallyDisordered := false }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "spousalCommunionInChrist"
                conformsToTrueGood := true
                orderedToUltimateEnd := true
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := true } }
    circumstances :=
      [ { kind := .context
          circumstanceLabel := "mutualVowBeforeChurch"
          isFitting := true
          hasGoodConsequence := true
          responsibilityModifier := .none } ] }

theorem faithfulSelfGift_integrally_good :
    faithfulSelfGiftMoralAct.evaluateObjective = .morallyGood := by
  decide

/--
@provenance ccc_id=1649 span=0..566 register=R3_DEONTIC
Physical separation of spouses when cohabitation is practically impossible: permitted without
dissolving the bond or freeing either party to contract a new marriage.
-/
structure PhysicalSeparationCase where
  livingTogetherImpossible : Bool
  physicallySeparated : Bool
  validBondRemainsIntact : Bool
  freeToContractNewUnion : Bool
  reconciliationPreferredIfPossible : Bool
  communitySupportsFidelity : Bool
  deriving DecidableEq, Repr, BEq

def PhysicalSeparationCase.isCanonical (ps : PhysicalSeparationCase) : Bool :=
  ps.livingTogetherImpossible &&
  ps.physicallySeparated &&
  ps.validBondRemainsIntact &&
  !ps.freeToContractNewUnion &&
  ps.reconciliationPreferredIfPossible &&
  ps.communitySupportsFidelity

theorem physical_separation_preserves_bond {ps : PhysicalSeparationCase}
    (h : ps.isCanonical = true) :
    ps.validBondRemainsIntact = true ∧ ps.freeToContractNewUnion = false := by
  simp only [PhysicalSeparationCase.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/--
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
@provenance ccc_id=1651 span=0..670 register=R3_DEONTIC
Pastoral and sacramental status of baptized Catholics civilly remarried while a first valid
spouse lives: objective contravention bars Eucharistic communion while persisting, Penance
requires repentance and continence, yet baptismal membership in the Church persists.
-/
structure DivorcedRemarriedStatus where
  spouse : SpousalPersonState
  firstMarriageValid : Bool
  newCivilUnionRecognizedValid : Bool
  objectivelyContravenesGodLaw : Bool
  separatedFromChurch : Bool
  mayReceiveEucharisticCommunion : Bool
  mayExerciseCertainEcclesialOffices : Bool
  repentedViolation : Bool
  committedToCompleteContinence : Bool
  absolutionMayBeGranted : Bool
  encouragedToWordMassPrayerCharity : Bool
  deriving DecidableEq, Repr, BEq

def DivorcedRemarriedStatus.isCanonical (dr : DivorcedRemarriedStatus) : Bool :=
  dr.spouse.isBaptized &&
  dr.firstMarriageValid &&
  dr.spouse.civillyRemarriedWhileBound &&
  !dr.newCivilUnionRecognizedValid &&
  dr.objectivelyContravenesGodLaw &&
  !dr.separatedFromChurch &&
  !dr.mayReceiveEucharisticCommunion &&
  !dr.mayExerciseCertainEcclesialOffices &&
  (dr.absolutionMayBeGranted == (dr.repentedViolation && dr.committedToCompleteContinence)) &&
  dr.encouragedToWordMassPrayerCharity

theorem divorced_remarried_not_separated_yet_barred_communion {dr : DivorcedRemarriedStatus}
    (h : dr.isCanonical = true) :
    dr.separatedFromChurch = false ∧
    dr.mayReceiveEucharisticCommunion = false ∧
    dr.newCivilUnionRecognizedValid = false ∧
    dr.encouragedToWordMassPrayerCharity = true := by
  simp only [DivorcedRemarriedStatus.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.1.1.1.1.2, h.2⟩

theorem divorced_remarried_absolution_requires_repentance_and_continence
    {dr : DivorcedRemarriedStatus} (h : dr.isCanonical = true)
    (habs : dr.absolutionMayBeGranted = true) :
    dr.repentedViolation = true ∧ dr.committedToCompleteContinence = true := by
  simp only [DivorcedRemarriedStatus.isCanonical, Bool.and_eq_true] at h
  have hcond := h.1.2
  rw [habs] at hcond
  cases hr : dr.repentedViolation <;> cases hc : dr.committedToCompleteContinence <;>
    simp [hr, hc] at hcond ⊢

/--
@provenance ccc_id=1650 span=0..918 register=R3_DEONTIC
Moral act encoding civil remarriage while a valid spouse lives, with explicit
separation of objective disorder from subjective culpability under invincible ignorance.
-/
def remarriageWhileBoundMoralAct (invIgn culpableNeg : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := invIgn && !culpableNeg
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := invIgn
        culpableNegligence := culpableNeg
        followsJudgmentInGoodFaith := invIgn && !culpableNeg }
    object :=
      { objectLabel := "remarryWhileValidSpouseLives"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "establishNewHousehold"
                conformsToTrueGood := true
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

theorem remarriage_while_bound_objective_vs_subjective :
    (remarriageWhileBoundMoralAct true false).evaluateObjective = .morallyEvil ∧
    (remarriageWhileBoundMoralAct true false).evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    (remarriageWhileBoundMoralAct true false) rfl rfl rfl rfl

/--
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
@provenance ccc_id=1653 span=0..311 register=R3_DEONTIC
Procreation and moral/spiritual education of children as crowning gift and parental duty.
-/
structure FecundityAndEducationDuty where
  orderedToProcreation : Bool
  orderedToEducation : Bool
  parentsAreFirstEducators : Bool
  servesLifeMoralAndSpiritual : Bool
  cooperatesWithCreatorLove : Bool
  deriving DecidableEq, Repr, BEq

def FecundityAndEducationDuty.isCanonical (fe : FecundityAndEducationDuty) : Bool :=
  fe.orderedToProcreation &&
  fe.orderedToEducation &&
  fe.parentsAreFirstEducators &&
  fe.servesLifeMoralAndSpiritual &&
  fe.cooperatesWithCreatorLove

/--
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
Moral act encoding deliberate exclusion of fertility from marriage.
-/
def refusalOfFertilityMoralAct : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := false
    conscience :=
      { attunedToObjectiveOrder := false
        invincibleIgnorance := false
        culpableNegligence := true
        followsJudgmentInGoodFaith := false }
    object :=
      { objectLabel := "refuseMarriageFertility"
        conformsToTrueGood := false
        intrinsicallyEvil := true
        intrinsicallyDisordered := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "excludeOffspring"
                conformsToTrueGood := false
                orderedToUltimateEnd := false
                isIntrinsicallyEvil := true }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

theorem refusal_of_fertility_objectively_evil :
    refusalOfFertilityMoralAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good refusalOfFertilityMoralAct rfl rfl

/--
@provenance ccc_id=1654 span=0..222 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1654` in `p2Chunk11`.
-/
def node_1654 : ParagraphNode := p2Chunk11.get ⟨38, by decide⟩

def pastoralAnchor_1654 : PastoralAnchor :=
  { node := node_1654
    span := { cccId := 1654, spanStart := 0, spanEnd := 222, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

structure ChildlessSpousesFruitfulness where
  anchor : PastoralAnchor
  humanAndChristianMeaning : Bool
  fruitfulInCharityHospitalitySacrifice : Bool

def childlessFruitfulness_1654 : ChildlessSpousesFruitfulness :=
  { anchor := pastoralAnchor_1654
    humanAndChristianMeaning := true
    fruitfulInCharityHospitalitySacrifice := true }

/--
@provenance ccc_id=1654 span=0..222 register=R4_PASTORAL
Coherence check for `CCC 1654`.
-/
theorem pastoralAnchor_1654_coherent :
    childlessFruitfulness_1654.anchor.span.cccId = 1654 ∧
    childlessFruitfulness_1654.fruitfulInCharityHospitalitySacrifice = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1654).trans (by decide), rfl⟩

/--
@provenance ccc_id=1655 span=0..461 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1655` in `p2Chunk11`.
-/
def node_1655 : ParagraphNode := p2Chunk11.get ⟨39, by decide⟩

def pastoralAnchor_1655 : PastoralAnchor :=
  { node := node_1655
    span := { cccId := 1655, spanStart := 0, spanEnd := 461, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

def liturgicalAnchor_1655 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1655
    hasLiturgicalOrScripturalSource := by decide
    disposesToOpenReception := true }

/--
@provenance ccc_id=1655 span=0..461 register=R4_PASTORAL
Coherence check for Holy Family / believing household anchor `CCC 1655`.
-/
theorem pastoralAnchor_1655_coherent :
    liturgicalAnchor_1655.anchor.span.cccId = 1655 ∧
    liturgicalAnchor_1655.disposesToOpenReception = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1655).trans (by decide), rfl⟩

/--
@provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1656` in `p2Chunk11`.
-/
def node_1656 : ParagraphNode := p2Chunk11.get ⟨40, by decide⟩

def pastoralAnchor_1656 : PastoralAnchor :=
  { node := node_1656
    span := { cccId := 1656, spanStart := 0, spanEnd := 526, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/--
@provenance ccc_id=1657 span=0..543 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1657` in `p2Chunk11`.
-/
def node_1657 : ParagraphNode := p2Chunk11.get ⟨41, by decide⟩

def pastoralAnchor_1657 : PastoralAnchor :=
  { node := node_1657
    span := { cccId := 1657, spanStart := 0, spanEnd := 543, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

structure DomesticChurchProfile where
  anchor1656 : PastoralAnchor
  anchor1657 : PastoralAnchor
  firstHeraldsOfFaith : Bool
  fostersVocations : Bool
  exercisesBaptismalPriesthood : Bool
  communityOfGraceAndPrayer : Bool
  schoolOfVirtuesAndCharity : Bool

def domesticChurchProfile : DomesticChurchProfile :=
  { anchor1656 := pastoralAnchor_1656
    anchor1657 := pastoralAnchor_1657
    firstHeraldsOfFaith := true
    fostersVocations := true
    exercisesBaptismalPriesthood := true
    communityOfGraceAndPrayer := true
    schoolOfVirtuesAndCharity := true }

/--
@provenance ccc_id=1656 span=0..526 register=R4_PASTORAL
@provenance ccc_id=1657 span=0..543 register=R4_PASTORAL
Coherence check for `Ecclesia domestica` anchors `CCC 1656..1657`.
-/
theorem domesticChurch_1656_1657_coherent :
    domesticChurchProfile.anchor1656.span.cccId = 1656 ∧
    domesticChurchProfile.anchor1657.span.cccId = 1657 ∧
    domesticChurchProfile.exercisesBaptismalPriesthood = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1656).trans (by decide),
         (PastoralAnchor.matches_node_id pastoralAnchor_1657).trans (by decide), rfl⟩

/--
@provenance ccc_id=1658 span=0..736 register=R4_PASTORAL
Verified `ParagraphNode` reference for `CCC 1658` in `p2Chunk11`.
-/
def node_1658 : ParagraphNode := p2Chunk11.get ⟨42, by decide⟩

def pastoralAnchor_1658 : PastoralAnchor :=
  { node := node_1658
    span := { cccId := 1658, spanStart := 0, spanEnd := 736, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

structure SinglePersonsSolicitude where
  anchor : PastoralAnchor
  doorsOfHomesAndChurchOpen : Bool
  pastorsShowActiveCare : Bool
  noOneWithoutEcclesialFamily : Bool

def singlePersonsSolicitude_1658 : SinglePersonsSolicitude :=
  { anchor := pastoralAnchor_1658
    doorsOfHomesAndChurchOpen := true
    pastorsShowActiveCare := true
    noOneWithoutEcclesialFamily := true }

/--
@provenance ccc_id=1658 span=0..736 register=R4_PASTORAL
Coherence check for pastoral solicitude toward single persons (`CCC 1658`).
-/
theorem pastoralAnchor_1658_coherent :
    singlePersonsSolicitude_1658.anchor.span.cccId = 1658 ∧
    singlePersonsSolicitude_1658.noOneWithoutEcclesialFamily = true := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1658).trans (by decide), rfl⟩

/-! ## Section 7: *In Brief* Block `B44` (`CCC 1659..1666`) & Explicit Bridge Entailments -/

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
Verify `inBriefBlock_44` matches `1659..1666` inside Pillar 2.
-/
theorem inBriefBlock_44_ids_exact :
    inBriefBlock_44.inBriefIds = [1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666] := rfl

theorem inBriefBlock_44_is_valid : blockValid inBriefBlock_44 = true := inBriefBlock_44_valid

/--
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
Bridge premise confirming `Eph 5:25,32` summary faithfully condenses `CCC 1616`.
-/
structure Bridge_IB1659 where
  body1616SignifiesMystery : MarriageInTheLord → Prop
  paulineSummaryFaithful : ∀ ml, ml.isCanonical = true → body1616SignifiesMystery ml

theorem entails_IB1659 (ml : MarriageInTheLord) (b : Bridge_IB1659)
    (h : ml.isCanonical = true) :
    ml.signifiesChristAndChurchUnion = true ∧ b.body1616SignifiesMystery ml := by
  exact ⟨(marriageInTheLord_requires_baptized_spouses h).2.1, b.paulineSummaryFaithful ml h⟩

/--
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
Bridge premise uniting `CCC 1601`, `1603`, and `1652` for the definition of the marriage covenant.
-/
structure Bridge_IB1660 where
  orderedToGoodOfCouple : MatrimonialCovenant → Prop
  raisedWhenBothBaptized : ∀ m, m.isSacramentalMarriage = true → orderedToGoodOfCouple m

theorem entails_IB1660 (co : MatrimonialCreationOrder) (m : MatrimonialCovenant)
    (b : Bridge_IB1660) (hco : co.isCanonical = true) (hm : m.isSacramentalMarriage = true) :
    co.authoredByCreator = true ∧
    m.bothSpousesBaptized = true ∧
    m.isValidMarriage = true ∧
    b.orderedToGoodOfCouple m := by
  have hcr := creation_order_not_reducible_to_convention hco
  have hsac := matrimony_sacramental_requires_baptized_spouses hm
  exact ⟨hcr.1, hsac.2, hsac.1, b.raisedWhenBothBaptized m hm⟩

/--
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
Bridge premise uniting `CCC 1616` and `1641..1642` on spousal grace and sanctification.
-/
structure Bridge_IB1661 where
  sanctifiesTowardEternalLife : MatrimonialGraceEffect → Prop
  graceSanctifies : ∀ mg, mg.isFruitful = true → sanctifiesTowardEternalLife mg

theorem entails_IB1661 (ml : MarriageInTheLord) (mg : MatrimonialGraceEffect)
    (b : Bridge_IB1661) (hml : ml.isCanonical = true) (hmg : mg.isFruitful = true) :
    ml.signifiesChristAndChurchUnion = true ∧
    mg.perfectsConjugalLove = true ∧
    b.sanctifiesTowardEternalLife mg := by
  exact ⟨(marriageInTheLord_requires_baptized_spouses hml).2.1,
         (matrimonial_grace_requires_christ_source hmg).2.1,
         b.graceSanctifies mg hmg⟩

/--
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
Bridge premise summarizing mutual definitive consent (`CCC 1626..1628`).
-/
structure Bridge_IB1662 where
  mutualDefinitiveGift : SpousalConsent → Prop
  validImpliesGift : ∀ sc, sc.isValid = true → mutualDefinitiveGift sc

theorem entails_IB1662 (sc : SpousalConsent) (m : MatrimonialCovenant) (b : Bridge_IB1662)
    (hsc : sc.isValid = true) (hno : m.freeInformedConsent = false) :
    b.mutualDefinitiveGift sc ∧ m.isValidMarriage = false := by
  exact ⟨b.validImpliesGift sc hsc, matrimony_consent_essential m hno⟩

/--
@provenance ccc_id=1663 span=0..278 register=R2_SACRAMENTAL
Bridge premise summarizing public liturgical celebration (`CCC 1630..1631`).
-/
structure Bridge_IB1663 where
  publicAssemblyWitness : EcclesiasticalForm → Prop
  completeFormIsPublic : ∀ ef, ef.isComplete = true → publicAssemblyWitness ef

theorem entails_IB1663 (ef : EcclesiasticalForm) (b : Bridge_IB1663)
    (h : ef.isComplete = true) :
    b.publicAssemblyWitness ef ∧ ef.celebratedInPublicLiturgy = true ∧ ef.witnessesPresent = true := by
  simp only [EcclesiasticalForm.isComplete, Bool.and_eq_true] at h
  exact ⟨b.completeFormIsPublic ef (by
    simp only [EcclesiasticalForm.isComplete, Bool.and_eq_true]
    exact h), h.1.1.1.2, h.1.1.1.1.2⟩

/--
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
Bridge premise unifying essential properties and their three direct contradictions (`CCC 1645, 1650, 1652`).
-/
structure Bridge_IB1664 where
  unityIndissolubilityFertility : ConjugalLoveSpecification → Prop
  authenticPreservesTriad : ∀ cl, cl.isAuthentic = true → unityIndissolubilityFertility cl

theorem entails_IB1664 (cl : ConjugalLoveSpecification) (be : MatrimonialBondEffect)
    (b : Bridge_IB1664) (hcl : cl.isAuthentic = true) (hbe : be.isCanonical = true) :
    b.unityIndissolubilityFertility cl ∧
    be.churchCanDissolveRatifiedConsummated = false ∧
    polygamyMoralAct.evaluateObjective = .morallyEvil ∧
    (divorceValidBondMoralAct false true).evaluateObjective = .morallyEvil ∧
    refusalOfFertilityMoralAct.evaluateObjective = .morallyEvil := by
  exact ⟨b.authenticPreservesTriad cl hcl,
         (matrimony_no_character_yet_enduring_bond hbe).2.2.2.2.1,
         polygamy_objectively_evil,
         divorceValidBond_objectively_evil false true,
         refusal_of_fertility_objectively_evil⟩

/--
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
Bridge premise summarizing divorced-and-remarried status and Christian duty (`CCC 1650..1651`).
-/
structure Bridge_IB1665 where
  childFaithEducationDuty : DivorcedRemarriedStatus → Prop
  canonicalRetainsDuty : ∀ dr, dr.isCanonical = true → childFaithEducationDuty dr

theorem entails_IB1665 (dr : DivorcedRemarriedStatus) (b : Bridge_IB1665)
    (h : dr.isCanonical = true) :
    dr.separatedFromChurch = false ∧
    dr.mayReceiveEucharisticCommunion = false ∧
    dr.objectivelyContravenesGodLaw = true ∧
    b.childFaithEducationDuty dr := by
  have hst := divorced_remarried_not_separated_yet_barred_communion h
  simp only [DivorcedRemarriedStatus.isCanonical, Bool.and_eq_true] at h
  exact ⟨hst.1, hst.2.1, h.1.1.1.1.1.2, b.canonicalRetainsDuty dr (by
    simp only [DivorcedRemarriedStatus.isCanonical, Bool.and_eq_true]
    exact h)⟩

/--
@provenance ccc_id=1666 span=0..249 register=R4_PASTORAL
Verified `ParagraphNode` reference for *In Brief* pastoral paragraph `CCC 1666` in `p2Chunk12`.
-/
def node_1666 : ParagraphNode := p2Chunk12.get ⟨0, by decide⟩

def pastoralAnchor_1666 : PastoralAnchor :=
  { node := node_1666
    span := { cccId := 1666, spanStart := 0, spanEnd := 249, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

structure Bridge_IB1666 where
  summarizesDomesticChurch : DomesticChurchProfile → PastoralAnchor → Prop
  matchesBody : summarizesDomesticChurch domesticChurchProfile pastoralAnchor_1666

theorem entails_IB1666 (b : Bridge_IB1666) :
    pastoralAnchor_1666.span.cccId = 1666 ∧
    domesticChurchProfile.communityOfGraceAndPrayer = true ∧
    domesticChurchProfile.schoolOfVirtuesAndCharity = true ∧
    b.summarizesDomesticChurch domesticChurchProfile pastoralAnchor_1666 := by
  exact ⟨(PastoralAnchor.matches_node_id pastoralAnchor_1666).trans (by decide),
         rfl, rfl, b.matchesBody⟩

/-! ## Section 8: Complete Provenance Coverage Registry (`CCC 1601..1666`, 66/66 Unique IDs) -/

/--
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
Exact provenance span list covering every paragraph of `P2_13_Matrimony` (`1601..1666`).
-/
def provenanceSpans_P2_13 : List ProvenanceSpan := [
  { cccId := 1601, spanStart := 0, spanEnd := 328, register := .R2_SACRAMENTAL },
  { cccId := 1602, spanStart := 0, spanEnd := 460, register := .R1_ONTOLOGY },
  { cccId := 1603, spanStart := 0, spanEnd := 913, register := .R1_ONTOLOGY },
  { cccId := 1604, spanStart := 0, spanEnd := 596, register := .R1_ONTOLOGY },
  { cccId := 1605, spanStart := 0, spanEnd := 580, register := .R1_ONTOLOGY },
  { cccId := 1606, spanStart := 0, spanEnd := 496, register := .R1_ONTOLOGY },
  { cccId := 1607, spanStart := 0, spanEnd := 592, register := .R1_ONTOLOGY },
  { cccId := 1608, spanStart := 0, spanEnd := 310, register := .R1_ONTOLOGY },
  { cccId := 1609, spanStart := 0, spanEnd := 371, register := .R4_PASTORAL },
  { cccId := 1610, spanStart := 0, spanEnd := 471, register := .R4_PASTORAL },
  { cccId := 1611, spanStart := 0, spanEnd := 531, register := .R4_PASTORAL },
  { cccId := 1612, spanStart := 0, spanEnd := 297, register := .R2_SACRAMENTAL },
  { cccId := 1613, spanStart := 0, spanEnd := 354, register := .R2_SACRAMENTAL },
  { cccId := 1614, spanStart := 0, spanEnd := 382, register := .R3_DEONTIC },
  { cccId := 1615, spanStart := 0, spanEnd := 722, register := .R2_SACRAMENTAL },
  { cccId := 1616, spanStart := 0, spanEnd := 375, register := .R2_SACRAMENTAL },
  { cccId := 1617, spanStart := 0, spanEnd := 477, register := .R2_SACRAMENTAL },
  { cccId := 1618, spanStart := 0, spanEnd := 751, register := .R4_PASTORAL },
  { cccId := 1619, spanStart := 0, spanEnd := 281, register := .R4_PASTORAL },
  { cccId := 1620, spanStart := 0, spanEnd := 656, register := .R2_SACRAMENTAL },
  { cccId := 1621, spanStart := 0, spanEnd := 763, register := .R2_SACRAMENTAL },
  { cccId := 1622, spanStart := 0, spanEnd := 299, register := .R2_SACRAMENTAL },
  { cccId := 1623, spanStart := 0, spanEnd := 386, register := .R2_SACRAMENTAL },
  { cccId := 1624, spanStart := 0, spanEnd := 389, register := .R2_SACRAMENTAL },
  { cccId := 1625, spanStart := 0, spanEnd := 228, register := .R2_SACRAMENTAL },
  { cccId := 1626, spanStart := 0, spanEnd := 163, register := .R2_SACRAMENTAL },
  { cccId := 1627, spanStart := 0, spanEnd := 264, register := .R2_SACRAMENTAL },
  { cccId := 1628, spanStart := 0, spanEnd := 215, register := .R2_SACRAMENTAL },
  { cccId := 1629, spanStart := 0, spanEnd := 372, register := .R2_SACRAMENTAL },
  { cccId := 1630, spanStart := 0, spanEnd := 299, register := .R2_SACRAMENTAL },
  { cccId := 1631, spanStart := 0, spanEnd := 702, register := .R2_SACRAMENTAL },
  { cccId := 1632, spanStart := 0, spanEnd := 948, register := .R2_SACRAMENTAL },
  { cccId := 1633, spanStart := 0, spanEnd := 325, register := .R3_DEONTIC },
  { cccId := 1634, spanStart := 0, spanEnd := 843, register := .R3_DEONTIC },
  { cccId := 1635, spanStart := 0, spanEnd := 624, register := .R2_SACRAMENTAL },
  { cccId := 1636, spanStart := 0, spanEnd := 449, register := .R4_PASTORAL },
  { cccId := 1637, spanStart := 0, spanEnd := 542, register := .R3_DEONTIC },
  { cccId := 1638, spanStart := 0, spanEnd := 275, register := .R2_SACRAMENTAL },
  { cccId := 1639, spanStart := 0, spanEnd := 336, register := .R2_SACRAMENTAL },
  { cccId := 1640, spanStart := 0, spanEnd := 448, register := .R2_SACRAMENTAL },
  { cccId := 1641, spanStart := 0, spanEnd := 384, register := .R2_SACRAMENTAL },
  { cccId := 1642, spanStart := 0, spanEnd := 1131, register := .R2_SACRAMENTAL },
  { cccId := 1643, spanStart := 0, spanEnd := 660, register := .R3_DEONTIC },
  { cccId := 1644, spanStart := 0, spanEnd := 554, register := .R3_DEONTIC },
  { cccId := 1645, spanStart := 0, spanEnd := 250, register := .R3_DEONTIC },
  { cccId := 1646, spanStart := 0, spanEnd := 428, register := .R3_DEONTIC },
  { cccId := 1647, spanStart := 0, spanEnd := 295, register := .R3_DEONTIC },
  { cccId := 1648, spanStart := 0, spanEnd := 513, register := .R3_DEONTIC },
  { cccId := 1649, spanStart := 0, spanEnd := 566, register := .R3_DEONTIC },
  { cccId := 1650, spanStart := 0, spanEnd := 918, register := .R3_DEONTIC },
  { cccId := 1651, spanStart := 0, spanEnd := 670, register := .R3_DEONTIC },
  { cccId := 1652, spanStart := 0, spanEnd := 850, register := .R3_DEONTIC },
  { cccId := 1653, spanStart := 0, spanEnd := 311, register := .R3_DEONTIC },
  { cccId := 1654, spanStart := 0, spanEnd := 222, register := .R4_PASTORAL },
  { cccId := 1655, spanStart := 0, spanEnd := 461, register := .R4_PASTORAL },
  { cccId := 1656, spanStart := 0, spanEnd := 526, register := .R4_PASTORAL },
  { cccId := 1657, spanStart := 0, spanEnd := 543, register := .R4_PASTORAL },
  { cccId := 1658, spanStart := 0, spanEnd := 736, register := .R4_PASTORAL },
  { cccId := 1659, spanStart := 0, spanEnd := 165, register := .R2_SACRAMENTAL },
  { cccId := 1660, spanStart := 0, spanEnd := 421, register := .R2_SACRAMENTAL },
  { cccId := 1661, spanStart := 0, spanEnd := 362, register := .R2_SACRAMENTAL },
  { cccId := 1662, spanStart := 0, spanEnd := 208, register := .R2_SACRAMENTAL },
  { cccId := 1663, spanStart := 0, spanEnd := 278, register := .R2_SACRAMENTAL },
  { cccId := 1664, spanStart := 0, spanEnd := 274, register := .R3_DEONTIC },
  { cccId := 1665, spanStart := 0, spanEnd := 291, register := .R3_DEONTIC },
  { cccId := 1666, spanStart := 0, spanEnd := 249, register := .R4_PASTORAL }
]

/-- Exactly 66 unique paragraphs are covered inside Pillar 2 (`1601..1666`). -/
theorem provenanceSpans_P2_13_count : provenanceSpans_P2_13.length = 66 := rfl

theorem provenanceSpans_P2_13_nodup : (provenanceSpans_P2_13.map (·.cccId)).Nodup := by
  decide

theorem provenanceSpans_P2_13_all_pillar2 :
    provenanceSpans_P2_13.all (fun s => inRangeForPillar 2 s.cccId) = true := by
  decide

/-- Every provenance span in `P2_13` matches its exact `ParagraphNode` bounds and register. -/
theorem provenanceSpans_P2_13_fit_nodes :
    provenanceSpans_P2_13.all (fun s =>
      (p2Chunk10 ++ p2Chunk11 ++ p2Chunk12).any (fun n => s.fitsNode n)) = true := by
  decide

end FormalCCC.BlindA.Pillar2.Matrimony
