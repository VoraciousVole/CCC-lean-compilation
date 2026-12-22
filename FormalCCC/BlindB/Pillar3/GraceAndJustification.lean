import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3

/-!
BlindB independent autoformalization of Pillar 3, Chapter 3, Article 2:
Grace and Justification (`CCC 1987..2029`, cluster `P3_14_GraceAndJustification`,
*In Brief* block `B58`: `2017..2029` summarizing body `1987..2016`).

Register breakdown (`structural_index.json` primary registers):
- `R1_ONTOLOGY`: `1987..2014`, `2016..2027` (`40` paragraphs)
- `R4_PASTORAL`: `2015`, `2028`, `2029` (`3` paragraphs — anchored structurally
  via `Kernel.PastoralAnchor` and `Kernel.LiturgicalPrayerAnchor` where a
  scriptural footnote exists, with zero vacuous `True` theorems)

All comments are original technical prose with no verbatim CCC text. Any
unstated bridge premises needed for *In Brief* entailments (`2017..2029`)
are surfaced explicitly as theorem parameters (`Bridge_*`).
-/

namespace FormalCCC.BlindB.Pillar3.GraceAndJustification

open FormalCCC.Structure
open FormalCCC.Kernel

/-! ### 1. Structural Lookup & Pastoral Anchors (`CCC 2015, 2028, 2029`, Block `B58`) -/

/-- Index lookup helper for nodes in `p3Chunk05` (`CCC 1941..1990`). -/
private def chunk05Node (offset : Nat) (h : offset < 50) : ParagraphNode :=
  p3Chunk05[offset]'(by rw [p3Chunk05_len]; exact h)

private theorem chunk05Node_valid (offset : Nat) (h : offset < 50) :
    nodeValid (chunk05Node offset h) = true :=
  all_all_mem p3Chunk05_valid _ (List.getElem_mem _)

/-- Index lookup helper for nodes in `p3Chunk06` (`CCC 1991..2040`). -/
private def chunk06Node (offset : Nat) (h : offset < 50) : ParagraphNode :=
  p3Chunk06[offset]'(by rw [p3Chunk06_len]; exact h)

private theorem chunk06Node_valid (offset : Nat) (h : offset < 50) :
    nodeValid (chunk06Node offset h) = true :=
  all_all_mem p3Chunk06_valid _ (List.getElem_mem _)

/-- Verification that *In Brief* block `B58` binds `2017..2029` to `1987..2016`. -/
theorem blockB58_structure :
    inBriefBlock_58.blockId = "B58" ∧
    inBriefBlock_58.pillar = 3 ∧
    inBriefBlock_58.inBriefIds.length = 13 ∧
    inBriefBlock_58.bodyIds.length = 30 ∧
    blockValid inBriefBlock_58 = true :=
  ⟨rfl, rfl, rfl, rfl, inBriefBlock_58_valid⟩

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Structural node for `CCC 2015` (offset 24 in `p3Chunk06`). -/
def node2015 : ParagraphNode := chunk06Node 24 (by omega)

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Span record covering `CCC 2015`. -/
def span2015 : ProvenanceSpan :=
  { cccId := 2015, spanStart := 0, spanEnd := 385, register := .R4_PASTORAL }

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 2015`. -/
def pastoralAnchor2015 : PastoralAnchor :=
  { node := node2015
    span := span2015
    isPastoral := rfl
    validNode := chunk06Node_valid 24 (by omega)
    validSpan := by rfl }

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Scriptural-source liturgical anchor for `CCC 2015` (footnote 68: Scripture). -/
def scripturalAnchor2015 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2015
    hasLiturgicalOrScripturalSource := by rfl
    disposesToOpenReception := true }

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Verified structural bounds and cross-references for `CCC 2015`. -/
theorem pastoralAnchor2015_verified :
    pastoralAnchor2015.node.cccId = 2015 ∧
    pastoralAnchor2015.span.spanStart = 0 ∧
    pastoralAnchor2015.span.spanEnd = 385 ∧
    pastoralAnchor2015.span.spanEnd ≤ pastoralAnchor2015.node.charLength ∧
    pastoralAnchor2015.node.marginCrossRefs = [1438, 2725, 407] :=
  ⟨rfl, rfl, rfl, pastoralAnchor2015.span_bounded.2, rfl⟩

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Structural node for `CCC 2028` (offset 37 in `p3Chunk06`). -/
def node2028 : ParagraphNode := chunk06Node 37 (by omega)

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Span record covering `CCC 2028`. -/
def span2028 : ProvenanceSpan :=
  { cccId := 2028, spanStart := 0, spanEnd := 223, register := .R4_PASTORAL }

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 2028` (Council and Patristic footnotes). -/
def pastoralAnchor2028 : PastoralAnchor :=
  { node := node2028
    span := span2028
    isPastoral := rfl
    validNode := chunk06Node_valid 37 (by omega)
    validSpan := by rfl }

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Verified structural bounds and Council/Patristic source backing for `CCC 2028`. -/
theorem pastoralAnchor2028_verified :
    pastoralAnchor2028.node.cccId = 2028 ∧
    pastoralAnchor2028.node.isInBrief = true ∧
    pastoralAnchor2028.span.spanEnd ≤ pastoralAnchor2028.node.charLength ∧
    pastoralAnchor2028.node.footnotes.any (fun f => f.category == FootnoteCategory.COUNCIL) = true ∧
    pastoralAnchor2028.node.footnotes.any (fun f => f.category == FootnoteCategory.PATRISTIC) = true :=
  ⟨rfl, rfl, pastoralAnchor2028.span_bounded.2, rfl, rfl⟩

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Structural node for `CCC 2029` (offset 38 in `p3Chunk06`). -/
def node2029 : ParagraphNode := chunk06Node 38 (by omega)

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Span record covering `CCC 2029`. -/
def span2029 : ProvenanceSpan :=
  { cccId := 2029, spanStart := 0, spanEnd := 102, register := .R4_PASTORAL }

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 2029`. -/
def pastoralAnchor2029 : PastoralAnchor :=
  { node := node2029
    span := span2029
    isPastoral := rfl
    validNode := chunk06Node_valid 38 (by omega)
    validSpan := by rfl }

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Scriptural-source liturgical anchor for `CCC 2029` (footnote 1: Scripture). -/
def scripturalAnchor2029 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2029
    hasLiturgicalOrScripturalSource := by rfl
    disposesToOpenReception := true }

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Verified structural bounds for `CCC 2029`. -/
theorem pastoralAnchor2029_verified :
    pastoralAnchor2029.node.cccId = 2029 ∧
    pastoralAnchor2029.node.isInBrief = true ∧
    pastoralAnchor2029.span.spanEnd ≤ pastoralAnchor2029.node.charLength ∧
    scripturalAnchor2029.disposesToOpenReception = true :=
  ⟨rfl, rfl, pastoralAnchor2029.span_bounded.2, rfl⟩

/-! ### 2. Justification (`CCC 1987..1995`) -/

/-!
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
-/
/-- Pneumatological justification uniting cleansing, divine righteousness, faith, and Baptism (`CCC 1987`). -/
structure PneumaticJustification where
  spiritGraceEmpowersJustification : Bool
  cleansesFromSin : Bool
  communicatesDivineRighteousness : Bool
  mediatedByFaithInChrist : Bool
  mediatedByBaptism : Bool
  dyingAndRisingWithChrist : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1987`. -/
def PneumaticJustification.isCanonical (p : PneumaticJustification) : Bool :=
  p.spiritGraceEmpowersJustification &&
  p.cleansesFromSin &&
  p.communicatesDivineRighteousness &&
  p.mediatedByFaithInChrist &&
  p.mediatedByBaptism &&
  p.dyingAndRisingWithChrist

/-!
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
-/
/-- Canonical pneumatic justification unites faith and Baptism with paschal renewal. -/
theorem pneumaticJustification_effects (p : PneumaticJustification) (h : p.isCanonical = true) :
    p.cleansesFromSin = true ∧
    p.communicatesDivineRighteousness = true ∧
    p.mediatedByFaithInChrist = true ∧
    p.mediatedByBaptism = true ∧
    p.dyingAndRisingWithChrist = true := by
  simp only [PneumaticJustification.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
-/
/-- Participation in Christ's Passion, Resurrection, ecclesial Body, and divine nature (`CCC 1988`). -/
structure PaschalTheosis where
  participatesInPassionByDyingToSin : Bool
  participatesInResurrectionByNewLife : Bool
  graftedIntoEcclesialBody : Bool
  communicantInDivineNature : Bool
  indwellingSpiritDivinizes : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1988`. -/
def PaschalTheosis.isCanonical (pt : PaschalTheosis) : Bool :=
  pt.participatesInPassionByDyingToSin &&
  pt.participatesInResurrectionByNewLife &&
  pt.graftedIntoEcclesialBody &&
  pt.communicantInDivineNature &&
  pt.indwellingSpiritDivinizes

/-!
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
-/
/-- Divinization flows through Spirit indwelling and ecclesial union with the risen Christ. -/
theorem paschalTheosis_unites_ecclesial_and_divine (pt : PaschalTheosis) (h : pt.isCanonical = true) :
    pt.graftedIntoEcclesialBody = true ∧
    pt.communicantInDivineNature = true ∧
    pt.indwellingSpiritDivinizes = true := by
  simp only [PaschalTheosis.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
-/
/-- Dual movement of conversion distinguishing full interior renewal from purely forensic imputation (`CCC 1989`). -/
inductive JustificationScopeKind where
  | forensicOnlyImputation
  | remissionAndInteriorRenewal
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
-/
/-- Conversion as the first Spirit effect initiating justification (`CCC 1989`). -/
structure ConversionJustification where
  conversionIsFirstSpiritWork : Bool
  movedByGraceTurnsTowardGod : Bool
  movedByGraceTurnsAwayFromSin : Bool
  acceptsForgivenessAndRighteousness : Bool
  scope : JustificationScopeKind
  interiorRenewalIncluded : scope = .remissionAndInteriorRenewal
  sanctifiesInteriorPerson : Bool

/-!
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1989`. -/
def ConversionJustification.isCanonical (cj : ConversionJustification) : Bool :=
  cj.conversionIsFirstSpiritWork &&
  cj.movedByGraceTurnsTowardGod &&
  cj.movedByGraceTurnsAwayFromSin &&
  cj.acceptsForgivenessAndRighteousness &&
  (cj.scope == .remissionAndInteriorRenewal) &&
  cj.sanctifiesInteriorPerson

/-!
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
-/
/-- Blocks purely forensic-only accounts that omit interior sanctification and renewal. -/
theorem conversion_blocks_forensic_only (cj : ConversionJustification) :
    cj.scope ≠ .forensicOnlyImputation := by
  rw [cj.interiorRenewalIncluded]
  intro h; cases h

/-!
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
-/
/-- Restorative effects of justification following God's merciful initiative (`CCC 1990`). -/
structure JustificationHealing where
  detachesFromSin : Bool
  purifiesHeart : Bool
  followsMercifulInitiative : Bool
  reconcilesWithGod : Bool
  freesFromSinEnslavement : Bool
  healsSoul : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1990`. -/
def JustificationHealing.isCanonical (jh : JustificationHealing) : Bool :=
  jh.detachesFromSin &&
  jh.purifiesHeart &&
  jh.followsMercifulInitiative &&
  jh.reconcilesWithGod &&
  jh.freesFromSinEnslavement &&
  jh.healsSoul

/-!
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
-/
/-- Justification simultaneously liberates, reconciles, purifies, and heals. -/
theorem justificationHealing_all_effects (jh : JustificationHealing) (h : jh.isCanonical = true) :
    jh.detachesFromSin = true ∧
    jh.reconcilesWithGod = true ∧
    jh.freesFromSinEnslavement = true ∧
    jh.healsSoul = true := by
  simp only [JustificationHealing.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
-/
/-- Reception of divine righteousness (rectitude of divine love) and theological virtues (`CCC 1991`). -/
structure RighteousnessInfusion where
  acceptedByFaithInChrist : Bool
  righteousnessIsRectitudeOfLove : Bool
  infusesFaith : Bool
  infusesHope : Bool
  infusesCharity : Bool
  grantsObedienceToDivineWill : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1991`. -/
def RighteousnessInfusion.isCanonical (ri : RighteousnessInfusion) : Bool :=
  ri.acceptedByFaithInChrist &&
  ri.righteousnessIsRectitudeOfLove &&
  ri.infusesFaith &&
  ri.infusesHope &&
  ri.infusesCharity &&
  ri.grantsObedienceToDivineWill

/-!
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
-/
/-- Justification pours all three theological virtues together with loving obedience. -/
theorem righteousness_infuses_triad (ri : RighteousnessInfusion) (h : ri.isCanonical = true) :
    ri.infusesFaith = true ∧ ri.infusesHope = true ∧ ri.infusesCharity = true ∧
    ri.grantsObedienceToDivineWill = true := by
  simp only [RighteousnessInfusion.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
-/
/-- Causal synthesis of justification: meritorious, instrumental, formal, and final causes (`CCC 1992`). -/
structure JustificationCauses where
  meritedByChristsPassion : Bool
  expiatoryOfferingForAllSins : Bool
  conferredInBaptism : Bool
  baptismIsSacramentOfFaith : Bool
  inwardlyJustByMercy : Bool
  goalGloryOfGodAndChrist : Bool
  goalEternalLifeGift : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1992`. -/
def JustificationCauses.isCanonical (jc : JustificationCauses) : Bool :=
  jc.meritedByChristsPassion &&
  jc.expiatoryOfferingForAllSins &&
  jc.conferredInBaptism &&
  jc.baptismIsSacramentOfFaith &&
  jc.inwardlyJustByMercy &&
  jc.goalGloryOfGodAndChrist &&
  jc.goalEternalLifeGift

/-!
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
-/
/-- Justification traces to Christ's Passion, Baptismal conferral, divine glory, and eternal life. -/
theorem justificationCauses_complete (jc : JustificationCauses) (h : jc.isCanonical = true) :
    jc.meritedByChristsPassion = true ∧
    jc.conferredInBaptism = true ∧
    jc.inwardlyJustByMercy = true ∧
    jc.goalGloryOfGodAndChrist = true ∧
    jc.goalEternalLifeGift = true := by
  simp only [JustificationCauses.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
-/
/-- Cooperation between divine grace and human freedom without coercion or self-salvation (`CCC 1993`). -/
structure JustificationCooperation where
  order : JustificationOrder
  assentOfFaithToWord : Bool
  cooperationOfCharityWithSpirit : Bool
  spiritPrecedesAndPreservesAssent : Bool
  humanAbleToRejectInspiration : Bool
  unableToSelfMoveToJusticeWithoutGrace : Bool

/-!
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1993`. -/
def JustificationCooperation.isCanonical (jc : JustificationCooperation) : Bool :=
  jc.order.isCanonical &&
  jc.assentOfFaithToWord &&
  jc.cooperationOfCharityWithSpirit &&
  jc.spiritPrecedesAndPreservesAssent &&
  jc.humanAbleToRejectInspiration &&
  jc.unableToSelfMoveToJusticeWithoutGrace

/-!
@provenance ccc_id=1993 span=0..560 register=R1_ONTOLOGY
-/
/-- Excludes coercive determinism while preserving inability to self-justify without grace. -/
theorem justificationCooperation_balanced (jc : JustificationCooperation)
    (h : jc.isCanonical = true) :
    jc.humanAbleToRejectInspiration = true ∧
    jc.unableToSelfMoveToJusticeWithoutGrace = true ∧
    jc.order.firstGraceStrictlyUnmerited = true ∧
    jc.order.precedingGraceInitiatesConversion = true := by
  simp only [JustificationCooperation.isCanonical, Bool.and_eq_true] at h
  have hb := justification_blocks_pelagianism_and_semipelagianism jc.order h.1.1.1.1.1
  exact ⟨h.1.2, h.2, hb.1, hb.2.1⟩

/-!
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
-/
/-- Comparative ordering of divine works contrasting cosmic creation, angelic creation, and justification (`CCC 1994`). -/
inductive DivineWorkRank where
  | cosmosCreation
  | angelCreationJustice
  | sinnerJustificationMercy
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
-/
/-- Comparative greatness of justification over creation (`CCC 1994`). -/
structure JustificationExcellency where
  mostExcellentWorkOfLove : Bool
  manifestInChristGrantedBySpirit : Bool
  surpassesCosmosEndurance : Bool
  surpassesAngelsInMercy : Bool
  supremeWork : DivineWorkRank
  isSupreme : supremeWork = .sinnerJustificationMercy

/-!
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1994`. -/
def JustificationExcellency.isCanonical (je : JustificationExcellency) : Bool :=
  je.mostExcellentWorkOfLove &&
  je.manifestInChristGrantedBySpirit &&
  je.surpassesCosmosEndurance &&
  je.surpassesAngelsInMercy &&
  (je.supremeWork == .sinnerJustificationMercy)

/-!
@provenance ccc_id=1994 span=0..504 register=R1_ONTOLOGY
-/
/-- Justification stands strictly above both cosmos and angel creation as mercy's highest work. -/
theorem justificationExcellency_supreme (je : JustificationExcellency) :
    je.supremeWork ≠ .cosmosCreation ∧ je.supremeWork ≠ .angelCreationJustice := by
  rw [je.isSupreme]
  constructor <;> intro h <;> cases h

/-!
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
-/
/-- Interior mastery of the Holy Spirit sanctifying the entire human person (`CCC 1995`). -/
structure WholeBeingSanctification where
  spiritMastersInteriorLife : Bool
  birthsInnerPerson : Bool
  sanctifiesWholeBeing : Bool
  freedFromSinOrderedToEternalLife : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1995`. -/
def WholeBeingSanctification.isCanonical (ws : WholeBeingSanctification) : Bool :=
  ws.spiritMastersInteriorLife &&
  ws.birthsInnerPerson &&
  ws.sanctifiesWholeBeing &&
  ws.freedFromSinOrderedToEternalLife

/-!
@provenance ccc_id=1995 span=0..442 register=R1_ONTOLOGY
-/
/-- Whole-being sanctification connects interior birth to eternal-life finality. -/
theorem wholeBeingSanctification_complete (ws : WholeBeingSanctification) (h : ws.isCanonical = true) :
    ws.birthsInnerPerson = true ∧ ws.sanctifiesWholeBeing = true ∧
    ws.freedFromSinOrderedToEternalLife = true := by
  simp only [WholeBeingSanctification.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-! ### 3. Grace (`CCC 1996..2005`) -/

/-!
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
-/
/-- Definition of grace as free, undeserved divine help toward filial adoption (`CCC 1996`). -/
structure GraceFavorDefinition where
  gift : GraceGift
  justificationComesFromGrace : Bool
  freeUndeservedHelp : Bool
  enablesResponseToAdoptiveCall : Bool
  partakersOfDivineNatureAndEternalLife : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1996`. -/
def GraceFavorDefinition.isCanonical (gf : GraceFavorDefinition) : Bool :=
  gf.gift.gratuitouslyGiven &&
  gf.justificationComesFromGrace &&
  gf.freeUndeservedHelp &&
  gf.enablesResponseToAdoptiveCall &&
  gf.partakersOfDivineNatureAndEternalLife

/-!
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
-/
/-- Canonical grace is gratuitous and enables adoptive participation in divine life. -/
theorem graceFavor_gratuitous_adoption (gf : GraceFavorDefinition) (h : gf.isCanonical = true) :
    gf.gift.gratuitouslyGiven = true ∧
    gf.freeUndeservedHelp = true ∧
    gf.enablesResponseToAdoptiveCall = true ∧
    gf.partakersOfDivineNatureAndEternalLife = true := by
  simp only [GraceFavorDefinition.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
-/
/-- Trinitarian structure of grace uniting Father, Son, and Holy Spirit in the baptized (`CCC 1997`). -/
structure TrinitarianGrace where
  participationInDivineLife : Bool
  introducesIntoTrinitarianIntimacy : Bool
  baptismLinksToChristHead : Bool
  adoptedFilialAddressToFather : Bool
  spiritBreathesCharityAndFormsChurch : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1997`. -/
def TrinitarianGrace.isCanonical (tg : TrinitarianGrace) : Bool :=
  tg.participationInDivineLife &&
  tg.introducesIntoTrinitarianIntimacy &&
  tg.baptismLinksToChristHead &&
  tg.adoptedFilialAddressToFather &&
  tg.spiritBreathesCharityAndFormsChurch

/-!
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
-/
/-- Grace integrates all three divine Persons with ecclesial incorporation. -/
theorem trinitarianGrace_all_persons (tg : TrinitarianGrace) (h : tg.isCanonical = true) :
    tg.introducesIntoTrinitarianIntimacy = true ∧
    tg.adoptedFilialAddressToFather = true ∧
    tg.baptismLinksToChristHead = true ∧
    tg.spiritBreathesCharityAndFormsChurch = true := by
  simp only [TrinitarianGrace.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.2, h.1.1.2, h.2⟩

/-!
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
-/
/-- Distinction between natural created capacities and supernatural vocation (`CCC 1998`). -/
inductive VocationOrderKind where
  | purelyNaturalCapacity
  | supernaturalDivineGift
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
-/
/-- Transcendence of the eternal-life vocation above all created intellect and will (`CCC 1998`). -/
structure SupernaturalVocation where
  order : VocationOrderKind
  isSupernatural : order = .supernaturalDivineGift
  dependsSolelyOnDivineInitiative : Bool
  godAloneRevealsAndGivesSelf : Bool
  surpassesEveryCreatedPower : Bool

/-!
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1998`. -/
def SupernaturalVocation.isCanonical (sv : SupernaturalVocation) : Bool :=
  (sv.order == .supernaturalDivineGift) &&
  sv.dependsSolelyOnDivineInitiative &&
  sv.godAloneRevealsAndGivesSelf &&
  sv.surpassesEveryCreatedPower

/-!
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
-/
/-- Rejects naturalistic reductions of the vocation to eternal life. -/
theorem supernaturalVocation_blocks_naturalism (sv : SupernaturalVocation) :
    sv.order ≠ .purelyNaturalCapacity := by
  rw [sv.isSupernatural]
  intro h; cases h

/-!
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
-/
/-- Infused sanctifying (deifying) grace received in Baptism as source of new creation (`CCC 1999`). -/
structure SanctifyingDeifyingGrace where
  life : SupernaturalLife
  infusedBySpiritIntoSoul : Bool
  healsAndSanctifiesSoul : Bool
  receivedInBaptism : Bool
  sourceOfSanctification : Bool
  establishesNewCreationAndReconciliation : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 1999`. -/
def SanctifyingDeifyingGrace.isCanonical (sg : SanctifyingDeifyingGrace) : Bool :=
  sg.life.isActive &&
  sg.infusedBySpiritIntoSoul &&
  sg.healsAndSanctifiesSoul &&
  sg.receivedInBaptism &&
  sg.sourceOfSanctification &&
  sg.establishesNewCreationAndReconciliation

/-!
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
-/
/-- Sanctifying grace combines active divine life with Baptismal infusion and new creation. -/
theorem sanctifyingGrace_active_and_infused (sg : SanctifyingDeifyingGrace)
    (h : sg.isCanonical = true) :
    sg.life.grace.sanctifyingGrace = true ∧
    sg.infusedBySpiritIntoSoul = true ∧
    sg.healsAndSanctifiesSoul = true ∧
    sg.receivedInBaptism = true := by
  simp only [SanctifyingDeifyingGrace.isCanonical, SupernaturalLife.isActive, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-!
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
-/
/-- Fundamental taxonomy separating permanent habitual grace from transient actual graces (`CCC 2000`). -/
inductive GraceModalityKind where
  | habitualSanctifying
  | actualIntervention
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
-/
/-- Distinction between stable habitual grace and situational actual interventions (`CCC 2000`). -/
structure HabitualVsActualGrace where
  habitualKind : GraceModalityKind
  actualKind : GraceModalityKind
  distinctModalities : habitualKind ≠ actualKind
  habitualIsHabitual : habitualKind = .habitualSanctifying
  actualIsActual : actualKind = .actualIntervention
  habitualIsPermanentDisposition : Bool
  actualIsDivineIntervention : Bool

/-!
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2000`. -/
def HabitualVsActualGrace.isCanonical (ha : HabitualVsActualGrace) : Bool :=
  (ha.habitualKind == .habitualSanctifying) &&
  (ha.actualKind == .actualIntervention) &&
  ha.habitualIsPermanentDisposition &&
  ha.actualIsDivineIntervention

/-!
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
-/
/-- Habitual and actual graces remain strictly distinct modalities. -/
theorem habitual_ne_actual_grace (ha : HabitualVsActualGrace) :
    ha.habitualKind ≠ ha.actualKind :=
  ha.distinctModalities

/-!
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
-/
/-- Priority of prevenient grace preparing the will and consequent grace completing it (`CCC 2001`). -/
structure PrevenientAndConsequentGrace where
  preparationIsAlreadyGrace : Bool
  arousesAndSustainsCollaboration : Bool
  godBeginsSoWeMayWill : Bool
  prevenientForHealingAndCalling : Bool
  consequentForLifeAndGlorification : Bool
  withoutGraceCanDoNothing : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2001`. -/
def PrevenientAndConsequentGrace.isCanonical (pc : PrevenientAndConsequentGrace) : Bool :=
  pc.preparationIsAlreadyGrace &&
  pc.arousesAndSustainsCollaboration &&
  pc.godBeginsSoWeMayWill &&
  pc.prevenientForHealingAndCalling &&
  pc.consequentForLifeAndGlorification &&
  pc.withoutGraceCanDoNothing

/-!
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
-/
/-- Blocks Semi-Pelagian self-preparation by affirming grace precedes even initial willing. -/
theorem prevenientGrace_blocks_self_preparation (pc : PrevenientAndConsequentGrace)
    (h : pc.isCanonical = true) :
    pc.preparationIsAlreadyGrace = true ∧
    pc.godBeginsSoWeMayWill = true ∧
    pc.withoutGraceCanDoNothing = true := by
  simp only [PrevenientAndConsequentGrace.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.2, h.2⟩

/-!
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
-/
/-- Divine initiative evoking free human response toward eternal sabbath rest (`CCC 2002`). -/
structure GraceAndFreedomResponse where
  beatitude : BeatitudeTeleology
  initiativePrecedesPreparesElicits : Bool
  freedomGroundedInImagoDei : Bool
  soulEntersLoveCommunionFreely : Bool
  graceAnswersAndPerfectsFreedom : Bool
  longingSatisfiedByGodAlone : Bool

/-!
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2002`. -/
def GraceAndFreedomResponse.isCanonical (gr : GraceAndFreedomResponse) : Bool :=
  gr.beatitude.isCanonical &&
  gr.initiativePrecedesPreparesElicits &&
  gr.freedomGroundedInImagoDei &&
  gr.soulEntersLoveCommunionFreely &&
  gr.graceAnswersAndPerfectsFreedom &&
  gr.longingSatisfiedByGodAlone

/-!
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
-/
/-- Connects free response under grace directly to the beatific-vision teleology (`BeatitudeTeleology`). -/
theorem graceAndFreedom_ordered_to_god (gr : GraceAndFreedomResponse)
    (h : gr.isCanonical = true) :
    gr.initiativePrecedesPreparesElicits = true ∧
    gr.graceAnswersAndPerfectsFreedom = true ∧
    ¬ gr.beatitude.satisfiesInfiniteDesire gr.beatitude.createdGoodEnd := by
  simp only [GraceAndFreedomResponse.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.2, beatitude_blocks_secular_reduction gr.beatitude⟩

/-!
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
-/
/-- Distinct species of graces associated with ecclesial mission and common good (`CCC 2003`). -/
inductive EcclesialGraceSpecies where
  | sanctifyingCore
  | sacramentalProper
  | charismSpecial
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
-/
/-- Sacramental graces and charisms ordered toward sanctifying grace and Church charity (`CCC 2003`). -/
structure SacramentalAndCharismGrace where
  primarySpecies : EcclesialGraceSpecies
  sacramentalSpecies : EcclesialGraceSpecies
  charismSpecies : EcclesialGraceSpecies
  speciesPairwiseDistinct :
    primarySpecies ≠ sacramentalSpecies ∧
    sacramentalSpecies ≠ charismSpecies ∧
    primarySpecies ≠ charismSpecies
  charismsOrientedToSanctifyingGrace : Bool
  charismsOrderedToCommonGood : Bool
  charismsServeCharityBuildingChurch : Bool

/-!
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2003`. -/
def SacramentalAndCharismGrace.isCanonical (sc : SacramentalAndCharismGrace) : Bool :=
  (sc.primarySpecies == .sanctifyingCore) &&
  (sc.sacramentalSpecies == .sacramentalProper) &&
  (sc.charismSpecies == .charismSpecial) &&
  sc.charismsOrientedToSanctifyingGrace &&
  sc.charismsOrderedToCommonGood &&
  sc.charismsServeCharityBuildingChurch

/-!
@provenance ccc_id=2003 span=0..767 register=R1_ONTOLOGY
-/
/-- Charisms remain subordinate to sanctifying grace and ecclesial common good. -/
theorem charisms_subordinate_to_sanctifying (sc : SacramentalAndCharismGrace)
    (h : sc.isCanonical = true) :
    sc.charismsOrientedToSanctifyingGrace = true ∧
    sc.charismsOrderedToCommonGood = true ∧
    sc.charismsServeCharityBuildingChurch = true := by
  simp only [SacramentalAndCharismGrace.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
-/
/-- Special graces of state accompanying Christian responsibilities and ecclesial ministries (`CCC 2004`). -/
structure GraceOfState where
  accompaniesChristianResponsibilities : Bool
  accompaniesEcclesialMinistries : Bool
  differentiatedAccordingToGift : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2004`. -/
def GraceOfState.isCanonical (gs : GraceOfState) : Bool :=
  gs.accompaniesChristianResponsibilities &&
  gs.accompaniesEcclesialMinistries &&
  gs.differentiatedAccordingToGift

/-!
@provenance ccc_id=2004 span=0..507 register=R1_ONTOLOGY
-/
/-- Canonical graces of state sustain both ordinary vocations and ecclesial service. -/
theorem graceOfState_supports_vocation (gs : GraceOfState) (h : gs.isCanonical = true) :
    gs.accompaniesChristianResponsibilities = true ∧ gs.accompaniesEcclesialMinistries = true := by
  simp only [GraceOfState.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

/-!
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
-/
/-- Epistemic mode of knowing one's state of grace (`CCC 2005`). -/
inductive GraceKnowledgeMode where
  | faithAndTrustfulPoverty
  | infallibleFeelingCertainty
  | autonomousWorksProof
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
-/
/-- Grace transcends direct experience, permitting hope from fruits without presumptuous certainty (`CCC 2005`). -/
structure GraceEpistemicLimit where
  knowledgeMode : GraceKnowledgeMode
  knownByFaithNotExperience : knowledgeMode = .faithAndTrustfulPoverty
  cannotConcludeFromFeelingsAlone : Bool
  cannotConcludeFromWorksAlone : Bool
  fruitsOfferHopefulSign : Bool
  trustfulPovertyAttitude : Bool

/-!
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2005`. -/
def GraceEpistemicLimit.isCanonical (ge : GraceEpistemicLimit) : Bool :=
  (ge.knowledgeMode == .faithAndTrustfulPoverty) &&
  ge.cannotConcludeFromFeelingsAlone &&
  ge.cannotConcludeFromWorksAlone &&
  ge.fruitsOfferHopefulSign &&
  ge.trustfulPovertyAttitude

/-!
@provenance ccc_id=2005 span=0..791 register=R1_ONTOLOGY
-/
/-- Blocks both sentimental presumption and self-justifying works-certainty. -/
theorem graceEpistemicLimit_blocks_presumption (ge : GraceEpistemicLimit) :
    ge.knowledgeMode ≠ .infallibleFeelingCertainty ∧
    ge.knowledgeMode ≠ .autonomousWorksProof := by
  rw [ge.knownByFaithNotExperience]
  constructor <;> intro h <;> cases h

/-! ### 4. Merit (`CCC 2006..2011`) -/

/-!
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
-/
/-- General community-level notion of merit rooted in justice and equality (`CCC 2006`). -/
structure GeneralMeritNotion where
  recompenseByCommunity : Bool
  coversRewardAndPenalty : Bool
  relativeToJusticeEquality : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2006`. -/
def GeneralMeritNotion.isCanonical (gm : GeneralMeritNotion) : Bool :=
  gm.recompenseByCommunity && gm.coversRewardAndPenalty && gm.relativeToJusticeEquality

/-!
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
-/
/-- General merit presupposes community justice proportional to equality. -/
theorem generalMerit_justice_equality (gm : GeneralMeritNotion) (h : gm.isCanonical = true) :
    gm.relativeToJusticeEquality = true ∧ gm.recompenseByCommunity = true := by
  simp only [GeneralMeritNotion.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.2, h.1.1⟩

/-!
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
-/
/-- Strict claim classification distinguishing creaturely strict debt from gratuitous divine gift (`CCC 2007`). -/
inductive MeritRightKind where
  | strictDebtClaim
  | noStrictRightGratuitous
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
-/
/-- Immeasurable Creator-creature inequality excluding any strict right to merit before God (`CCC 2007`). -/
structure NoStrictMeritClaim where
  creator : CreatorDomain
  creature : CreatureDomain
  rightKind : MeritRightKind
  noStrictRight : rightKind = .noStrictRightGratuitous
  immeasurableInequality : Bool
  everythingReceivedFromCreator : Bool

/-!
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2007`. -/
def NoStrictMeritClaim.isCanonical (nm : NoStrictMeritClaim) : Bool :=
  (nm.rightKind == .noStrictRightGratuitous) &&
  nm.immeasurableInequality &&
  nm.everythingReceivedFromCreator

/-!
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
-/
/-- Rejects any claim of strict justice debt against the Creator. -/
theorem noStrictMerit_blocks_debt_claim (nm : NoStrictMeritClaim) :
    nm.rightKind ≠ .strictDebtClaim ∧
    DomainSubject.divine nm.creator ≠ DomainSubject.creature nm.creature := by
  refine ⟨?_, creator_ne_creature nm.creator nm.creature⟩
  rw [nm.noStrictRight]
  intro h; cases h

/-!
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
-/
/-- Priority ordering in Christian merit: divine grace first, human collaboration second (`CCC 2008`). -/
structure MeritAttributionOrder where
  freePlanAssociatesHumanWithGrace : Bool
  divineInitiativeFirst : Bool
  humanCollaborationSecond : Bool
  meritPrimarilyFromGrace : Bool
  meritItselfDueToGod : Bool
  proceedsInChristWithSpiritHelp : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2008`. -/
def MeritAttributionOrder.isCanonical (ma : MeritAttributionOrder) : Bool :=
  ma.freePlanAssociatesHumanWithGrace &&
  ma.divineInitiativeFirst &&
  ma.humanCollaborationSecond &&
  ma.meritPrimarilyFromGrace &&
  ma.meritItselfDueToGod &&
  ma.proceedsInChristWithSpiritHelp

/-!
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
-/
/-- Merit is ascribed primarily to grace and only secondarily to free cooperation. -/
theorem meritAttribution_grace_first (ma : MeritAttributionOrder) (h : ma.isCanonical = true) :
    ma.divineInitiativeFirst = true ∧
    ma.humanCollaborationSecond = true ∧
    ma.meritPrimarilyFromGrace = true ∧
    ma.meritItselfDueToGod = true := by
  simp only [MeritAttributionOrder.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-!
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
-/
/-- True merit bestowed through adoptive filiation under God's gratuitous justice (`CCC 2009`). -/
structure FilialGratuitousMerit where
  filialAdoptionConferTrueMerit : Bool
  accordingToGratuitousJustice : Bool
  rightByGraceAndLove : Bool
  coHeirsOfEternalLife : Bool
  meritsAreGodsGifts : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2009`. -/
def FilialGratuitousMerit.isCanonical (fg : FilialGratuitousMerit) : Bool :=
  fg.filialAdoptionConferTrueMerit &&
  fg.accordingToGratuitousJustice &&
  fg.rightByGraceAndLove &&
  fg.coHeirsOfEternalLife &&
  fg.meritsAreGodsGifts

/-!
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
-/
/-- True merit in gratuitous justice remains throughout a divine gift. -/
theorem filialMerit_remains_gift (fg : FilialGratuitousMerit) (h : fg.isCanonical = true) :
    fg.filialAdoptionConferTrueMerit = true ∧
    fg.accordingToGratuitousJustice = true ∧
    fg.meritsAreGodsGifts = true := by
  simp only [FilialGratuitousMerit.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩

/-!
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
-/
/-- Strict asymmetry between unmerited initial grace and grace-enabled subsequent merit (`CCC 2010`). -/
structure InitialVsSubsequentMerit where
  initialGraceUnmeritable : Bool
  canMeritSanctificationGraces : Bool
  canMeritIncreaseOfGraceAndCharity : Bool
  canMeritEternalLifeAttainment : Bool
  canMeritSuitableTemporalGoods : Bool
  forSelfAndOthers : Bool
  linkedToChristianPrayer : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2010`. -/
def InitialVsSubsequentMerit.isCanonical (is : InitialVsSubsequentMerit) : Bool :=
  is.initialGraceUnmeritable &&
  is.canMeritSanctificationGraces &&
  is.canMeritIncreaseOfGraceAndCharity &&
  is.canMeritEternalLifeAttainment &&
  is.canMeritSuitableTemporalGoods &&
  is.forSelfAndOthers &&
  is.linkedToChristianPrayer

/-!
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
-/
/-- Distinguishes strictly unmerited initial grace from subsequent graces merited in charity. -/
theorem initial_unmerited_subsequent_possible (is : InitialVsSubsequentMerit)
    (h : is.isCanonical = true) :
    is.initialGraceUnmeritable = true ∧
    is.canMeritEternalLifeAttainment = true ∧
    is.canMeritSuitableTemporalGoods = true ∧
    is.forSelfAndOthers = true := by
  simp only [InitialVsSubsequentMerit.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-!
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
-/
/-- Christ's charity as principal source of supernatural quality and merit (`CCC 2011`). -/
structure CharityMeritSource where
  virtue : VirtueHabit
  christsCharityIsSourceOfAllMerit : Bool
  unionInActiveLoveGivesSupernaturalQuality : Bool
  saintsAcknowledgeMeritsAsPureGrace : Bool

/-!
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2011`. -/
def CharityMeritSource.isCanonical (cm : CharityMeritSource) : Bool :=
  cm.virtue.isCanonical &&
  cm.christsCharityIsSourceOfAllMerit &&
  cm.unionInActiveLoveGivesSupernaturalQuality &&
  cm.saintsAcknowledgeMeritsAsPureGrace

/-!
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
-/
/-- Links merit source directly to infused charity (`VirtueHabit`) rather than Pelagian self-acquisition. -/
theorem charityMerit_infused_not_pelagian (cm : CharityMeritSource) (h : cm.isCanonical = true) :
    cm.christsCharityIsSourceOfAllMerit = true ∧
    cm.saintsAcknowledgeMeritsAsPureGrace = true ∧
    cm.virtue.originOf cm.virtue.theologicalExemplar ≠ .acquiredByHumanEffort := by
  simp only [CharityMeritSource.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.2, virtue_blocks_pelagian_infused_acquisition cm.virtue⟩

/-! ### 5. Christian Holiness (`CCC 2012..2016`) -/

/-!
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
-/
/-- Salvific sequence stages from foreknowledge through glorification (`CCC 2012`). -/
inductive SalvificStage where
  | foreknown
  | predestined
  | called
  | justified
  | glorified
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
-/
/-- Strict causal progression from divine foreknowledge to glorification (`CCC 2012`). -/
def SalvificStage.rank : SalvificStage → Nat
  | .foreknown => 0
  | .predestined => 1
  | .called => 2
  | .justified => 3
  | .glorified => 4

/-!
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
-/
/-- Golden chain conforming believers to the image of the Son (`CCC 2012`). -/
structure PredestinationChain where
  worksForGoodWithLoversOfGod : Bool
  conformsToImageOfSon : Bool
  stageProgressionOrdered :
    SalvificStage.foreknown.rank < SalvificStage.predestined.rank ∧
    SalvificStage.predestined.rank < SalvificStage.called.rank ∧
    SalvificStage.called.rank < SalvificStage.justified.rank ∧
    SalvificStage.justified.rank < SalvificStage.glorified.rank

/-!
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2012`. -/
def PredestinationChain.isCanonical (pc : PredestinationChain) : Bool :=
  pc.worksForGoodWithLoversOfGod && pc.conformsToImageOfSon

/-!
@provenance ccc_id=2012 span=0..363 register=R1_ONTOLOGY
-/
/-- Confirms calling strictly precedes justification and justification precedes glorification. -/
theorem predestination_strict_order (pc : PredestinationChain) :
    SalvificStage.called.rank < SalvificStage.justified.rank ∧
    SalvificStage.justified.rank < SalvificStage.glorified.rank :=
  ⟨pc.stageProgressionOrdered.2.2.1, pc.stageProgressionOrdered.2.2.2⟩

/-!
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
-/
/-- Universal call of all baptized faithful to fullness of Christian life and charity (`CCC 2013`). -/
structure UniversalHolinessCall where
  allStatesOfLifeCalled : Bool
  calledToFullnessAndPerfectionOfCharity : Bool
  usesStrengthOfChristsGift : Bool
  devotedToGloryAndNeighborService : Bool
  manifestInLivesOfSaints : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2013`. -/
def UniversalHolinessCall.isCanonical (uh : UniversalHolinessCall) : Bool :=
  uh.allStatesOfLifeCalled &&
  uh.calledToFullnessAndPerfectionOfCharity &&
  uh.usesStrengthOfChristsGift &&
  uh.devotedToGloryAndNeighborService &&
  uh.manifestInLivesOfSaints

/-!
@provenance ccc_id=2013 span=0..623 register=R1_ONTOLOGY
-/
/-- Universal holiness applies to every state of life without restricting perfection to an elite. -/
theorem universalHoliness_all_states (uh : UniversalHolinessCall) (h : uh.isCanonical = true) :
    uh.allStatesOfLifeCalled = true ∧
    uh.calledToFullnessAndPerfectionOfCharity = true ∧
    uh.devotedToGloryAndNeighborService = true := by
  simp only [UniversalHolinessCall.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.2⟩

/-!
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
-/
/-- Ordinary call to mystical union vs. extraordinary signs granted only to some (`CCC 2014`). -/
structure MysticalUnionOrder where
  progressTendsToIntimateChristUnion : Bool
  participatesViaSacramentsInTrinity : Bool
  allCalledToIntimateUnion : Bool
  extraordinarySignsGrantedOnlyToSome : Bool
  signsManifestGratuitousGiftForAll : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2014`. -/
def MysticalUnionOrder.isCanonical (mu : MysticalUnionOrder) : Bool :=
  mu.progressTendsToIntimateChristUnion &&
  mu.participatesViaSacramentsInTrinity &&
  mu.allCalledToIntimateUnion &&
  mu.extraordinarySignsGrantedOnlyToSome &&
  mu.signsManifestGratuitousGiftForAll

/-!
@provenance ccc_id=2014 span=0..456 register=R1_ONTOLOGY
-/
/-- Distinguishes universal intimacy from selective extraordinary mystical signs. -/
theorem mysticalUnion_universal_vs_extraordinary (mu : MysticalUnionOrder)
    (h : mu.isCanonical = true) :
    mu.allCalledToIntimateUnion = true ∧
    mu.extraordinarySignsGrantedOnlyToSome = true ∧
    mu.signsManifestGratuitousGiftForAll = true := by
  simp only [MysticalUnionOrder.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Secondary structural model for `CCC 2015`: holiness via the Cross, battle, and endless ascent. -/
structure CrossWayAscesis where
  anchor : PastoralAnchor
  passesByWayOfCross : Bool
  requiresRenunciationAndBattle : Bool
  ascesisLeadsToBeatitudePeace : Bool
  unboundedProgressFromBeginningToBeginning : Bool

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Canonical predicate for `CCC 2015` (non-vacuous pastoral structure). -/
def CrossWayAscesis.isCanonical (cw : CrossWayAscesis) : Bool :=
  cw.passesByWayOfCross &&
  cw.requiresRenunciationAndBattle &&
  cw.ascesisLeadsToBeatitudePeace &&
  cw.unboundedProgressFromBeginningToBeginning

/-!
@provenance ccc_id=2015 span=0..385 register=R4_PASTORAL
-/
/-- Non-vacuous anchor theorem connecting `CCC 2015` ascesis to its verified `PastoralAnchor`. -/
theorem crossWayAscesis_anchored (cw : CrossWayAscesis) (h : cw.isCanonical = true) :
    cw.anchor.node.cccId = cw.anchor.span.cccId ∧
    cw.passesByWayOfCross = true ∧
    cw.requiresRenunciationAndBattle = true ∧
    cw.unboundedProgressFromBeginningToBeginning = true := by
  simp only [CrossWayAscesis.isCanonical, Bool.and_eq_true] at h
  exact ⟨cw.anchor.matches_node_id.symm, h.1.1.1, h.1.1.2, h.2⟩

/-!
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
-/
/-- Hope of final perseverance and eschatological gathering in the New Jerusalem (`CCC 2016`). -/
structure FinalPerseveranceHope where
  hopeForFinalPerseveranceGrace : Bool
  hopeForDivineRecompenseOfGraceWorks : Bool
  sharedRuleOfLifeAndBlessedHope : Bool
  gatheredIntoNewJerusalem : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
-/
/-- Canonical predicate for `CCC 2016`. -/
def FinalPerseveranceHope.isCanonical (fp : FinalPerseveranceHope) : Bool :=
  fp.hopeForFinalPerseveranceGrace &&
  fp.hopeForDivineRecompenseOfGraceWorks &&
  fp.sharedRuleOfLifeAndBlessedHope &&
  fp.gatheredIntoNewJerusalem

/-!
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
-/
/-- Final perseverance hope integrates grace-enabled works with eschatological mercy. -/
theorem finalPerseverance_eschatological (fp : FinalPerseveranceHope) (h : fp.isCanonical = true) :
    fp.hopeForFinalPerseveranceGrace = true ∧
    fp.hopeForDivineRecompenseOfGraceWorks = true ∧
    fp.gatheredIntoNewJerusalem = true := by
  simp only [FinalPerseveranceHope.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

/-! ### 6. *In Brief* Block `B58` (`CCC 2017..2029`) & Body Entailments -/

/-!
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2017`: Spirit grace confers divine righteousness, uniting by faith and Baptism to Christ's life. -/
structure InBrief2017 where
  spiritConfersRighteousness : Bool
  unitesByFaithAndBaptism : Bool
  participatesInPaschalMystery : Bool
  sharesInChristsLife : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
-/
/-- Derivation of `CCC 2017` from `1987` and `1988` without hidden premises. -/
theorem entail_2017_from_1987_1988
    (p : PneumaticJustification) (pt : PaschalTheosis)
    (hp : p.isCanonical = true) (hpt : pt.isCanonical = true) :
    ∃ ib : InBrief2017,
      ib.spiritConfersRighteousness = true ∧
      ib.unitesByFaithAndBaptism = true ∧
      ib.participatesInPaschalMystery = true ∧
      ib.sharesInChristsLife = true := by
  have hpe := pneumaticJustification_effects p hp
  have hpte := paschalTheosis_unites_ecclesial_and_divine pt hpt
  exact ⟨{ spiritConfersRighteousness := p.communicatesDivineRighteousness
           unitesByFaithAndBaptism := p.mediatedByFaithInChrist && p.mediatedByBaptism
           participatesInPaschalMystery := pt.participatesInPassionByDyingToSin && pt.participatesInResurrectionByNewLife
           sharesInChristsLife := pt.communicantInDivineNature },
    hpe.2.1,
    by simp [hpe.2.2.1, hpe.2.2.2.1],
    by
      simp only [PaschalTheosis.isCanonical, Bool.and_eq_true] at hpt
      simp [hpt.1.1.1.1, hpt.1.1.1.2],
    hpte.2.1⟩

/-!
@provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2018`: dual aspect of justification (turning toward God, away from sin) receiving grace. -/
structure InBrief2018 where
  hasTwoAspectsLikeConversion : Bool
  turnsTowardGod : Bool
  turnsAwayFromSin : Bool
  acceptsForgivenessAndRighteousness : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY
-/
/-- Derivation of `CCC 2018` from `1989` (explicitly noting the dual-aspect mapping bridge). -/
theorem entail_2018_from_1989
    (cj : ConversionJustification) (hcj : cj.isCanonical = true)
    (bridgeConversionMirrorsJustification :
      cj.conversionIsFirstSpiritWork = true → Bool)
    (hbridge : bridgeConversionMirrorsJustification (by
      simp only [ConversionJustification.isCanonical, Bool.and_eq_true] at hcj
      exact hcj.1.1.1.1.1) = true) :
    ∃ ib : InBrief2018,
      ib.hasTwoAspectsLikeConversion = true ∧
      ib.turnsTowardGod = true ∧
      ib.turnsAwayFromSin = true ∧
      ib.acceptsForgivenessAndRighteousness = true := by
  simp only [ConversionJustification.isCanonical, Bool.and_eq_true] at hcj
  exact ⟨{ hasTwoAspectsLikeConversion := bridgeConversionMirrorsJustification hcj.1.1.1.1.1
           turnsTowardGod := cj.movedByGraceTurnsTowardGod
           turnsAwayFromSin := cj.movedByGraceTurnsAwayFromSin
           acceptsForgivenessAndRighteousness := cj.acceptsForgivenessAndRighteousness },
    hbridge, hcj.1.1.1.1.2, hcj.1.1.1.2, hcj.1.1.2⟩

/-!
@provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2019`: remission of sins, sanctification, and interior renewal. -/
structure InBrief2019 where
  remissionIncluded : Bool
  sanctificationIncluded : Bool
  interiorRenewalIncluded : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2019` from `1989`. -/
theorem entail_2019_from_1989
    (cj : ConversionJustification) (hcj : cj.isCanonical = true) :
    ∃ ib : InBrief2019,
      ib.remissionIncluded = true ∧
      ib.sanctificationIncluded = true ∧
      ib.interiorRenewalIncluded = true := by
  simp only [ConversionJustification.isCanonical, Bool.and_eq_true] at hcj
  have hscope : cj.scope == .remissionAndInteriorRenewal := hcj.1.2
  have hrem : (cj.scope == .remissionAndInteriorRenewal) = true := hscope
  exact ⟨{ remissionIncluded := (cj.scope == .remissionAndInteriorRenewal)
           sanctificationIncluded := cj.sanctifiesInteriorPerson
           interiorRenewalIncluded := (cj.scope == .remissionAndInteriorRenewal) },
    hrem, hcj.2, hrem⟩

/-!
@provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2020`: Passion merit, Baptismal gift, righteousness, glory/eternal-life goal, supreme mercy. -/
structure InBrief2020 where
  meritedByPassion : Bool
  grantedThroughBaptism : Bool
  conformsToRighteousness : Bool
  goalGloryAndEternalLife : Bool
  mostExcellentMercyWork : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY
-/
/-- Derivation of `CCC 2020` from `1992` and `1994`. -/
theorem entail_2020_from_1992_1994
    (jc : JustificationCauses) (je : JustificationExcellency)
    (hjc : jc.isCanonical = true) (hje : je.isCanonical = true) :
    ∃ ib : InBrief2020,
      ib.meritedByPassion = true ∧
      ib.grantedThroughBaptism = true ∧
      ib.conformsToRighteousness = true ∧
      ib.goalGloryAndEternalLife = true ∧
      ib.mostExcellentMercyWork = true := by
  have hjce := justificationCauses_complete jc hjc
  simp only [JustificationExcellency.isCanonical, Bool.and_eq_true] at hje
  exact ⟨{ meritedByPassion := jc.meritedByChristsPassion
           grantedThroughBaptism := jc.conferredInBaptism
           conformsToRighteousness := jc.inwardlyJustByMercy
           goalGloryAndEternalLife := jc.goalGloryOfGodAndChrist && jc.goalEternalLifeGift
           mostExcellentMercyWork := je.mostExcellentWorkOfLove && je.surpassesAngelsInMercy },
    hjce.1, hjce.2.1, hjce.2.2.1, by simp [hjce.2.2.2.1, hjce.2.2.2.2],
    by simp [hje.1.1.1.1, hje.1.2]⟩

/-!
@provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2021`: grace helps answer adoptive vocation and enters Trinitarian intimacy. -/
structure InBrief2021 where
  helpsRespondToAdoptiveVocation : Bool
  entersTrinitarianIntimacy : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2021` from `1996` and `1997`. -/
theorem entail_2021_from_1996_1997
    (gf : GraceFavorDefinition) (tg : TrinitarianGrace)
    (hgf : gf.isCanonical = true) (htg : tg.isCanonical = true) :
    ∃ ib : InBrief2021,
      ib.helpsRespondToAdoptiveVocation = true ∧
      ib.entersTrinitarianIntimacy = true := by
  exact ⟨{ helpsRespondToAdoptiveVocation := gf.enablesResponseToAdoptiveCall
           entersTrinitarianIntimacy := tg.introducesIntoTrinitarianIntimacy },
    (graceFavor_gratuitous_adoption gf hgf).2.2.1,
    (trinitarianGrace_all_persons tg htg).1⟩

/-!
@provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2022`: divine initiative precedes, prepares, elicits, and perfects free human response. -/
structure InBrief2022 where
  precedesPreparesElicits : Bool
  callsFreedomToCooperate : Bool
  perfectsFreedom : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2022 span=0..216 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2022` from `2001` and `2002`. -/
theorem entail_2022_from_2001_2002
    (pc : PrevenientAndConsequentGrace) (gr : GraceAndFreedomResponse)
    (hpc : pc.isCanonical = true) (hgr : gr.isCanonical = true) :
    ∃ ib : InBrief2022,
      ib.precedesPreparesElicits = true ∧
      ib.callsFreedomToCooperate = true ∧
      ib.perfectsFreedom = true := by
  have hpce := prevenientGrace_blocks_self_preparation pc hpc
  have hgre := graceAndFreedom_ordered_to_god gr hgr
  exact ⟨{ precedesPreparesElicits := gr.initiativePrecedesPreparesElicits
           callsFreedomToCooperate := pc.arousesAndSustainsCollaboration
           perfectsFreedom := gr.graceAnswersAndPerfectsFreedom },
    hgre.1,
    by
      simp only [PrevenientAndConsequentGrace.isCanonical, Bool.and_eq_true] at hpc
      exact hpc.1.1.1.1.2,
    by
      have _ := hpce.1
      exact hgre.2.1⟩

/-!
@provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2023`: sanctifying grace as gratuitous life gift infused by Spirit to heal and sanctify. -/
structure InBrief2023 where
  gratuitousGiftOfGodsLife : Bool
  infusedBySpirit : Bool
  healsAndSanctifies : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2023 span=0..159 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2023` from `1999`. -/
theorem entail_2023_from_1999
    (sg : SanctifyingDeifyingGrace) (hsg : sg.isCanonical = true) :
    ∃ ib : InBrief2023,
      ib.gratuitousGiftOfGodsLife = true ∧
      ib.infusedBySpirit = true ∧
      ib.healsAndSanctifies = true := by
  have hsge := sanctifyingGrace_active_and_infused sg hsg
  simp only [SanctifyingDeifyingGrace.isCanonical, SupernaturalLife.isActive, Bool.and_eq_true] at hsg
  exact ⟨{ gratuitousGiftOfGodsLife := sg.life.grace.gratuitouslyGiven
           infusedBySpirit := sg.infusedBySpiritIntoSoul
           healsAndSanctifies := sg.healsAndSanctifiesSoul },
    hsg.1.1.1.1.1.1.2, hsge.2.1, hsge.2.2.1⟩

/-!
@provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2024`: pleasing quality, charisms for common good, and habitual vs. actual distinction. -/
structure InBrief2024 where
  sanctifyingMakesPleasingToGod : Bool
  charismsOrientedToSanctifyingAndCommonGood : Bool
  actualDistinctFromPermanentHabitual : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2024 span=0..284 register=R1_ONTOLOGY
-/
/-- Derivation of `CCC 2024` from `2000` and `2003` with explicit pleasingness bridge hypothesis. -/
theorem entail_2024_from_2000_2003
    (ha : HabitualVsActualGrace) (sc : SacramentalAndCharismGrace)
    (hha : ha.isCanonical = true) (hsc : sc.isCanonical = true)
    (bridgeSanctifyingMakesPleasing : Bool)
    (hbridge : bridgeSanctifyingMakesPleasing = true) :
    ∃ ib : InBrief2024,
      ib.sanctifyingMakesPleasingToGod = true ∧
      ib.charismsOrientedToSanctifyingAndCommonGood = true ∧
      ib.actualDistinctFromPermanentHabitual = true := by
  have hsce := charisms_subordinate_to_sanctifying sc hsc
  simp only [HabitualVsActualGrace.isCanonical, Bool.and_eq_true] at hha
  exact ⟨{ sanctifyingMakesPleasingToGod := bridgeSanctifyingMakesPleasing
           charismsOrientedToSanctifyingAndCommonGood :=
             sc.charismsOrientedToSanctifyingGrace && sc.charismsOrderedToCommonGood
           actualDistinctFromPermanentHabitual :=
             ha.habitualIsPermanentDisposition && ha.actualIsDivineIntervention },
    hbridge,
    by simp [hsce.1, hsce.2.1],
    by simp [hha.1.2, hha.2]⟩

/-!
@provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2025`: merit grounded in God's free plan, grace first, human collaboration second. -/
structure InBrief2025 where
  freePlanAssociatesHuman : Bool
  graceFirstHumanSecond : Bool
  meritDueToGod : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2025` from `2008`. -/
theorem entail_2025_from_2008
    (ma : MeritAttributionOrder) (hma : ma.isCanonical = true) :
    ∃ ib : InBrief2025,
      ib.freePlanAssociatesHuman = true ∧
      ib.graceFirstHumanSecond = true ∧
      ib.meritDueToGod = true := by
  have hmae := meritAttribution_grace_first ma hma
  simp only [MeritAttributionOrder.isCanonical, Bool.and_eq_true] at hma
  exact ⟨{ freePlanAssociatesHuman := ma.freePlanAssociatesHumanWithGrace
           graceFirstHumanSecond := ma.meritPrimarilyFromGrace && ma.humanCollaborationSecond
           meritDueToGod := ma.meritItselfDueToGod },
    hma.1.1.1.1.1, by simp [hmae.2.2.1, hmae.2.1], hmae.2.2.2⟩

/-!
@provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2026`: true merit via adoptive filiation and gratuitous justice, charity principal source. -/
structure InBrief2026 where
  confersTrueMeritByAdoption : Bool
  accordingToGratuitousJustice : Bool
  charityPrincipalSource : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2026` from `2009` and `2011`. -/
theorem entail_2026_from_2009_2011
    (fg : FilialGratuitousMerit) (cm : CharityMeritSource)
    (hfg : fg.isCanonical = true) (hcm : cm.isCanonical = true) :
    ∃ ib : InBrief2026,
      ib.confersTrueMeritByAdoption = true ∧
      ib.accordingToGratuitousJustice = true ∧
      ib.charityPrincipalSource = true := by
  have hfge := filialMerit_remains_gift fg hfg
  have hcme := charityMerit_infused_not_pelagian cm hcm
  exact ⟨{ confersTrueMeritByAdoption := fg.filialAdoptionConferTrueMerit
           accordingToGratuitousJustice := fg.accordingToGratuitousJustice
           charityPrincipalSource := cm.christsCharityIsSourceOfAllMerit },
    hfge.1, hfge.2.1, hcme.1⟩

/-!
@provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY
-/
/-- *In Brief* `CCC 2027`: initial grace unmeritable; subsequent eternal-life and temporal graces meritable. -/
structure InBrief2027 where
  initialGraceUnmeritable : Bool
  canMeritEternalLifeGraces : Bool
  canMeritTemporalGoods : Bool
  forSelfAndOthers : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY
-/
/-- Direct derivation of `CCC 2027` from `2010`. -/
theorem entail_2027_from_2010
    (iv : InitialVsSubsequentMerit) (hiv : iv.isCanonical = true) :
    ∃ ib : InBrief2027,
      ib.initialGraceUnmeritable = true ∧
      ib.canMeritEternalLifeGraces = true ∧
      ib.canMeritTemporalGoods = true ∧
      ib.forSelfAndOthers = true := by
  have hive := initial_unmerited_subsequent_possible iv hiv
  exact ⟨{ initialGraceUnmeritable := iv.initialGraceUnmeritable
           canMeritEternalLifeGraces := iv.canMeritEternalLifeAttainment
           canMeritTemporalGoods := iv.canMeritSuitableTemporalGoods
           forSelfAndOthers := iv.forSelfAndOthers },
    hive.1, hive.2.1, hive.2.2.1, hive.2.2.2⟩

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral bridge for *In Brief* `CCC 2028` (universal perfection call with no upper bound). -/
structure InBrief2028Bridge where
  anchor : PastoralAnchor
  callsAllToCharityPerfection : Bool
  perfectionHasNoFiniteLimit : Bool

/-!
@provenance ccc_id=2028 span=0..223 register=R4_PASTORAL
-/
/-- Derivation of `CCC 2028` bridge from `2013` and `2015`, anchored to `pastoralAnchor2028`. -/
theorem entail_2028_from_2013_2015
    (uh : UniversalHolinessCall) (cw : CrossWayAscesis)
    (huh : uh.isCanonical = true) (hcw : cw.isCanonical = true) :
    ∃ ib : InBrief2028Bridge,
      ib.anchor.node.cccId = 2028 ∧
      ib.callsAllToCharityPerfection = true ∧
      ib.perfectionHasNoFiniteLimit = true := by
  have huhe := universalHoliness_all_states uh huh
  have hcwe := crossWayAscesis_anchored cw hcw
  exact ⟨{ anchor := pastoralAnchor2028
           callsAllToCharityPerfection := uh.calledToFullnessAndPerfectionOfCharity
           perfectionHasNoFiniteLimit := cw.unboundedProgressFromBeginningToBeginning },
    rfl, huhe.2.1, hcwe.2.2.2⟩

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral bridge for *In Brief* `CCC 2029` (self-denial and cross-bearing discipleship). -/
structure InBrief2029Bridge where
  anchor : LiturgicalPrayerAnchor
  callsToRenunciationAndCross : Bool
  disposedToFollowChrist : Bool

/-!
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Derivation of `CCC 2029` bridge from `2015` and `2016`, anchored to `scripturalAnchor2029`. -/
theorem entail_2029_from_2015_2016
    (cw : CrossWayAscesis) (fp : FinalPerseveranceHope)
    (hcw : cw.isCanonical = true) (hfp : fp.isCanonical = true) :
    ∃ ib : InBrief2029Bridge,
      ib.anchor.anchor.node.cccId = 2029 ∧
      ib.anchor.disposesToOpenReception = true ∧
      ib.callsToRenunciationAndCross = true ∧
      ib.disposedToFollowChrist = true := by
  have hcwe := crossWayAscesis_anchored cw hcw
  have hfpe := finalPerseverance_eschatological fp hfp
  exact ⟨{ anchor := scripturalAnchor2029
           callsToRenunciationAndCross := cw.passesByWayOfCross && cw.requiresRenunciationAndBattle
           disposedToFollowChrist := fp.hopeForFinalPerseveranceGrace },
    rfl, rfl, by simp [hcwe.2.1, hcwe.2.2.1], hfpe.1⟩

/-! ### 7. Unified Consistency System & Anti-Collapse Witness (`CCC 1987..2029`) -/

/-- Unified cluster bundle synthesizing all doctrinal structures of `P3_14_GraceAndJustification`. -/
structure GraceAndJustificationSystem where
  pneumatic : PneumaticJustification
  theosis : PaschalTheosis
  conversion : ConversionJustification
  healing : JustificationHealing
  righteousness : RighteousnessInfusion
  causes : JustificationCauses
  cooperation : JustificationCooperation
  excellency : JustificationExcellency
  wholeBeing : WholeBeingSanctification
  graceFavor : GraceFavorDefinition
  trinitarian : TrinitarianGrace
  supernatural : SupernaturalVocation
  sanctifying : SanctifyingDeifyingGrace
  habitualVsActual : HabitualVsActualGrace
  prevenientConsequent : PrevenientAndConsequentGrace
  freedomResponse : GraceAndFreedomResponse
  sacramentalCharism : SacramentalAndCharismGrace
  graceOfState : GraceOfState
  epistemicLimit : GraceEpistemicLimit
  generalMerit : GeneralMeritNotion
  noStrictMerit : NoStrictMeritClaim
  meritAttribution : MeritAttributionOrder
  filialMerit : FilialGratuitousMerit
  initialVsSubsequent : InitialVsSubsequentMerit
  charityMerit : CharityMeritSource
  predestination : PredestinationChain
  universalHoliness : UniversalHolinessCall
  mysticalUnion : MysticalUnionOrder
  crossWay : CrossWayAscesis
  finalPerseverance : FinalPerseveranceHope

/-- Canonical predicate checking all 30 body components simultaneously. -/
def GraceAndJustificationSystem.isCanonical (s : GraceAndJustificationSystem) : Bool :=
  s.pneumatic.isCanonical &&
  s.theosis.isCanonical &&
  s.conversion.isCanonical &&
  s.healing.isCanonical &&
  s.righteousness.isCanonical &&
  s.causes.isCanonical &&
  s.cooperation.isCanonical &&
  s.excellency.isCanonical &&
  s.wholeBeing.isCanonical &&
  s.graceFavor.isCanonical &&
  s.trinitarian.isCanonical &&
  s.supernatural.isCanonical &&
  s.sanctifying.isCanonical &&
  s.habitualVsActual.isCanonical &&
  s.prevenientConsequent.isCanonical &&
  s.freedomResponse.isCanonical &&
  s.sacramentalCharism.isCanonical &&
  s.graceOfState.isCanonical &&
  s.epistemicLimit.isCanonical &&
  s.generalMerit.isCanonical &&
  s.noStrictMerit.isCanonical &&
  s.meritAttribution.isCanonical &&
  s.filialMerit.isCanonical &&
  s.initialVsSubsequent.isCanonical &&
  s.charityMerit.isCanonical &&
  s.predestination.isCanonical &&
  s.universalHoliness.isCanonical &&
  s.mysticalUnion.isCanonical &&
  s.crossWay.isCanonical &&
  s.finalPerseverance.isCanonical

/-- Constructive anti-heresy summary excluding six distinct doctrinal errors simultaneously. -/
theorem system_excludes_six_errors (s : GraceAndJustificationSystem)
    (h : s.isCanonical = true) :
    s.conversion.scope ≠ .forensicOnlyImputation ∧
    s.supernatural.order ≠ .purelyNaturalCapacity ∧
    s.habitualVsActual.habitualKind ≠ s.habitualVsActual.actualKind ∧
    s.epistemicLimit.knowledgeMode ≠ .infallibleFeelingCertainty ∧
    s.noStrictMerit.rightKind ≠ .strictDebtClaim ∧
    s.cooperation.order.firstGraceStrictlyUnmerited = true := by
  have hcoop : s.cooperation.isCanonical = true := by
    simp only [GraceAndJustificationSystem.isCanonical, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨conversion_blocks_forensic_only s.conversion,
    supernaturalVocation_blocks_naturalism s.supernatural,
    habitual_ne_actual_grace s.habitualVsActual,
    (graceEpistemicLimit_blocks_presumption s.epistemicLimit).1,
    (noStrictMerit_blocks_debt_claim s.noStrictMerit).1,
    (justificationCooperation_balanced s.cooperation hcoop).2.2.1⟩

/-- Inhabited non-degenerate consistency witness for `GraceAndJustificationSystem`. -/
theorem graceAndJustificationSystem_inhabited :
    ∃ s : GraceAndJustificationSystem,
      s.isCanonical = true ∧
      s.cooperation.order.unjustifiedState ≠ s.cooperation.order.justifiedState ∧
      s.excellency.supremeWork ≠ .cosmosCreation ∧
      s.habitualVsActual.habitualKind ≠ s.habitualVsActual.actualKind ∧
      s.noStrictMerit.rightKind ≠ .strictDebtClaim := by
  let creator : CreatorDomain :=
    { label := "Creator", isInfinite := true, isSimple := true, isEternal := true }
  let creature : CreatureDomain :=
    { label := "Human", isFinite := true, isComposite := true, isTemporal := true,
      isSexDifferentiated := true, isFallible := true }
  let grace : GraceGift :=
    { sanctifyingGrace := true, actualGrace := true,
      gratuitouslyGiven := true, indwellingTrinity := true }
  let life : SupernaturalLife :=
    { grace := grace, faith := true, hope := true, charity := true, adoptedFilialStatus := true }
  let freedom : HumanFreedom :=
    { hasReasonAndWill := true, freeConsent := true,
      cooperatingWithGrace := true, coercedOrCompelled := false }
  let coop : GraceFreeWillCooperation :=
    { grace := grace, freedom := freedom,
      precedingDivineInitiative := true, meritOrderEstablished := true }
  let jOrder : JustificationOrder :=
    { State := JustificationStateKind
      unjustifiedState := .unjustified
      justifiedState := .justified
      distinctStates := by intro h; cases h
      cooperation := coop
      life := life
      firstGraceStrictlyUnmerited := true
      precedingGraceInitiatesConversion := true
      justificationRemitsSinAndSanctifies := true
      meritPossibleOnlyWithinGrace := true
      noStrictClaimOverGod := true
      freedomCooperatesWithoutPelagianSelfSalvation := true }
  let beat : BeatitudeTeleology :=
    { creator := creator
      ultimateEndKind := .beatificVisionGod
      End := BeatitudeEndKind
      godUltimateEnd := .beatificVisionGod
      createdGoodEnd := .finiteCreatedGood
      distinctEnds := by intro h; cases h
      satisfiesInfiniteDesire := fun e => e = .beatificVisionGod
      godAloneSatisfies := fun _ => Iff.rfl
      orderedToCharity := true
      transcendsEarthlyProsperity := true
      giftOfGraceNotSelfAchieved := true }
  let virt : VirtueHabit :=
    { Virtue := SampleVirtueKind
      cardinalExemplar := .prudence
      theologicalExemplar := .charity
      distinctVirtueOrders := by intro h; cases h
      originOf := fun | .prudence => .acquiredByHumanEffort | .charity => .infusedByGod
      originCardinal := rfl
      originTheological := rfl
      isFirmHabitualDisposition := true
      prudenceGovernsOtherCardinals := true
      charityIsFormOfVirtues := true
      rootedInSupernaturalLife := life }
  let s : GraceAndJustificationSystem :=
    { pneumatic :=
        { spiritGraceEmpowersJustification := true, cleansesFromSin := true,
          communicatesDivineRighteousness := true, mediatedByFaithInChrist := true,
          mediatedByBaptism := true, dyingAndRisingWithChrist := true }
      theosis :=
        { participatesInPassionByDyingToSin := true, participatesInResurrectionByNewLife := true,
          graftedIntoEcclesialBody := true, communicantInDivineNature := true,
          indwellingSpiritDivinizes := true }
      conversion :=
        { conversionIsFirstSpiritWork := true, movedByGraceTurnsTowardGod := true,
          movedByGraceTurnsAwayFromSin := true, acceptsForgivenessAndRighteousness := true,
          scope := .remissionAndInteriorRenewal, interiorRenewalIncluded := rfl,
          sanctifiesInteriorPerson := true }
      healing :=
        { detachesFromSin := true, purifiesHeart := true, followsMercifulInitiative := true,
          reconcilesWithGod := true, freesFromSinEnslavement := true, healsSoul := true }
      righteousness :=
        { acceptedByFaithInChrist := true, righteousnessIsRectitudeOfLove := true,
          infusesFaith := true, infusesHope := true, infusesCharity := true,
          grantsObedienceToDivineWill := true }
      causes :=
        { meritedByChristsPassion := true, expiatoryOfferingForAllSins := true,
          conferredInBaptism := true, baptismIsSacramentOfFaith := true,
          inwardlyJustByMercy := true, goalGloryOfGodAndChrist := true,
          goalEternalLifeGift := true }
      cooperation :=
        { order := jOrder, assentOfFaithToWord := true,
          cooperationOfCharityWithSpirit := true, spiritPrecedesAndPreservesAssent := true,
          humanAbleToRejectInspiration := true, unableToSelfMoveToJusticeWithoutGrace := true }
      excellency :=
        { mostExcellentWorkOfLove := true, manifestInChristGrantedBySpirit := true,
          surpassesCosmosEndurance := true, surpassesAngelsInMercy := true,
          supremeWork := .sinnerJustificationMercy, isSupreme := rfl }
      wholeBeing :=
        { spiritMastersInteriorLife := true, birthsInnerPerson := true,
          sanctifiesWholeBeing := true, freedFromSinOrderedToEternalLife := true }
      graceFavor :=
        { gift := grace, justificationComesFromGrace := true, freeUndeservedHelp := true,
          enablesResponseToAdoptiveCall := true, partakersOfDivineNatureAndEternalLife := true }
      trinitarian :=
        { participationInDivineLife := true, introducesIntoTrinitarianIntimacy := true,
          baptismLinksToChristHead := true, adoptedFilialAddressToFather := true,
          spiritBreathesCharityAndFormsChurch := true }
      supernatural :=
        { order := .supernaturalDivineGift, isSupernatural := rfl,
          dependsSolelyOnDivineInitiative := true, godAloneRevealsAndGivesSelf := true,
          surpassesEveryCreatedPower := true }
      sanctifying :=
        { life := life, infusedBySpiritIntoSoul := true, healsAndSanctifiesSoul := true,
          receivedInBaptism := true, sourceOfSanctification := true,
          establishesNewCreationAndReconciliation := true }
      habitualVsActual :=
        { habitualKind := .habitualSanctifying, actualKind := .actualIntervention,
          distinctModalities := (by intro h; cases h),
          habitualIsHabitual := rfl, actualIsActual := rfl,
          habitualIsPermanentDisposition := true, actualIsDivineIntervention := true }
      prevenientConsequent :=
        { preparationIsAlreadyGrace := true, arousesAndSustainsCollaboration := true,
          godBeginsSoWeMayWill := true, prevenientForHealingAndCalling := true,
          consequentForLifeAndGlorification := true, withoutGraceCanDoNothing := true }
      freedomResponse :=
        { beatitude := beat, initiativePrecedesPreparesElicits := true,
          freedomGroundedInImagoDei := true, soulEntersLoveCommunionFreely := true,
          graceAnswersAndPerfectsFreedom := true, longingSatisfiedByGodAlone := true }
      sacramentalCharism :=
        { primarySpecies := .sanctifyingCore, sacramentalSpecies := .sacramentalProper,
          charismSpecies := .charismSpecial,
          speciesPairwiseDistinct := ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩,
          charismsOrientedToSanctifyingGrace := true, charismsOrderedToCommonGood := true,
          charismsServeCharityBuildingChurch := true }
      graceOfState :=
        { accompaniesChristianResponsibilities := true, accompaniesEcclesialMinistries := true,
          differentiatedAccordingToGift := true }
      epistemicLimit :=
        { knowledgeMode := .faithAndTrustfulPoverty, knownByFaithNotExperience := rfl,
          cannotConcludeFromFeelingsAlone := true, cannotConcludeFromWorksAlone := true,
          fruitsOfferHopefulSign := true, trustfulPovertyAttitude := true }
      generalMerit :=
        { recompenseByCommunity := true, coversRewardAndPenalty := true,
          relativeToJusticeEquality := true }
      noStrictMerit :=
        { creator := creator, creature := creature, rightKind := .noStrictRightGratuitous,
          noStrictRight := rfl, immeasurableInequality := true,
          everythingReceivedFromCreator := true }
      meritAttribution :=
        { freePlanAssociatesHumanWithGrace := true, divineInitiativeFirst := true,
          humanCollaborationSecond := true, meritPrimarilyFromGrace := true,
          meritItselfDueToGod := true, proceedsInChristWithSpiritHelp := true }
      filialMerit :=
        { filialAdoptionConferTrueMerit := true, accordingToGratuitousJustice := true,
          rightByGraceAndLove := true, coHeirsOfEternalLife := true,
          meritsAreGodsGifts := true }
      initialVsSubsequent :=
        { initialGraceUnmeritable := true, canMeritSanctificationGraces := true,
          canMeritIncreaseOfGraceAndCharity := true, canMeritEternalLifeAttainment := true,
          canMeritSuitableTemporalGoods := true, forSelfAndOthers := true,
          linkedToChristianPrayer := true }
      charityMerit :=
        { virtue := virt, christsCharityIsSourceOfAllMerit := true,
          unionInActiveLoveGivesSupernaturalQuality := true,
          saintsAcknowledgeMeritsAsPureGrace := true }
      predestination :=
        { worksForGoodWithLoversOfGod := true, conformsToImageOfSon := true,
          stageProgressionOrdered := ⟨by decide, by decide, by decide, by decide⟩ }
      universalHoliness :=
        { allStatesOfLifeCalled := true, calledToFullnessAndPerfectionOfCharity := true,
          usesStrengthOfChristsGift := true, devotedToGloryAndNeighborService := true,
          manifestInLivesOfSaints := true }
      mysticalUnion :=
        { progressTendsToIntimateChristUnion := true, participatesViaSacramentsInTrinity := true,
          allCalledToIntimateUnion := true, extraordinarySignsGrantedOnlyToSome := true,
          signsManifestGratuitousGiftForAll := true }
      crossWay :=
        { anchor := pastoralAnchor2015, passesByWayOfCross := true,
          requiresRenunciationAndBattle := true, ascesisLeadsToBeatitudePeace := true,
          unboundedProgressFromBeginningToBeginning := true }
      finalPerseverance :=
        { hopeForFinalPerseveranceGrace := true, hopeForDivineRecompenseOfGraceWorks := true,
          sharedRuleOfLifeAndBlessedHope := true, gatheredIntoNewJerusalem := true } }
  exact ⟨s, rfl, jOrder.distinctStates,
    (justificationExcellency_supreme s.excellency).1,
    s.habitualVsActual.distinctModalities,
    (noStrictMerit_blocks_debt_claim s.noStrictMerit).1⟩

/-! ### 8. Structural Node Coverage Binding (`CCC 1987..1990` & `1991..2029`) -/

/-!
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1988 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
-/
/-- Verified structural slice for `CCC 1987..1990` in `p3Chunk05`. -/
theorem chunk05_cluster_nodes_valid :
    (chunk05Node 46 (by omega)).cccId = 1987 ∧
    (chunk05Node 47 (by omega)).cccId = 1988 ∧
    (chunk05Node 48 (by omega)).cccId = 1989 ∧
    (chunk05Node 49 (by omega)).cccId = 1990 ∧
    nodeValid (chunk05Node 46 (by omega)) = true ∧
    nodeValid (chunk05Node 49 (by omega)) = true :=
  ⟨rfl, rfl, rfl, rfl, chunk05Node_valid 46 (by omega), chunk05Node_valid 49 (by omega)⟩

/-!
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=2016 span=0..429 register=R1_ONTOLOGY
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=2029 span=0..102 register=R4_PASTORAL
-/
/-- Verified structural boundary endpoints for `CCC 1991..2029` in `p3Chunk06`. -/
theorem chunk06_cluster_endpoints_valid :
    (chunk06Node 0 (by omega)).cccId = 1991 ∧
    (chunk06Node 25 (by omega)).cccId = 2016 ∧
    (chunk06Node 26 (by omega)).cccId = 2017 ∧
    (chunk06Node 38 (by omega)).cccId = 2029 ∧
    (chunk06Node 26 (by omega)).isInBrief = true ∧
    (chunk06Node 38 (by omega)).isInBrief = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end FormalCCC.BlindB.Pillar3.GraceAndJustification
