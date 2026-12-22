import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Pillar4
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer Track A formalization of `P4_05_TheWayOfPrayer` (`CCC 2663..2682`):
- Body paragraphs (`CCC 2663..2679`): `7` `R1_ONTOLOGY` (`2664, 2665, 2666, 2667, 2670, 2672, 2673`)
  and `10` `R4_PASTORAL` (`2663, 2668, 2669, 2671, 2674, 2675, 2676, 2677, 2678, 2679`).
- *In Brief* block `B75` (`CCC 2680..2682`, `isCrossArticle := false`): `3` `R4_PASTORAL`
  paragraphs (`2680, 2681, 2682`).
- Total: `20` paragraphs (`R1=7, R2=0, R3=0, R4=13`).

Design discipline (Track A):
1. All `13` `R4_PASTORAL` paragraphs are anchored structurally via `Kernel.PastoralAnchor`
   against `FormalCCC.Structure.p4Chunk02` (with `LiturgicalPrayerAnchor` for the `7` nodes
   that carry verified Scripture or Liturgical footnote entries: `2668, 2671, 2675, 2676,
   2677, 2679, 2681`). Zero vacuous `True` theorems.
2. All `7` `R1_ONTOLOGY` paragraphs are substantively formalized using `Kernel.Prayer`
   (`PrayerMediation`, `PrayerAddressTarget`, `PrayerMediationMode`, `PrayerTaxonomy`)
   alongside domain-specific Christological, pneumatological, and ecclesial types.
3. Epistemic candor on doctrinal tensions and bridge premises:
   - `CCC 2664` affirms exclusive access to the Father through Christ's humanity, whereas
     `CCC 2665` affirms legitimate direct invocation of Christ alongside primary address to
     the Father. These coexist cleanly by distinguishing `.toFather` (ultimate primary
     addressee) from `.toSonAsGod` (divine Person directly invoked), contrasting both with
     forbidden `.toCreatureAsMediator` and `.toIdolOrSelf`.
   - `CCC 2670` reasons rhetorically from the Spirit's divinizing work in Baptism to the
     fittingness of adoring the Spirit; the unspoken bridge premise linking divinizing power
     exclusively to divine consubstantiality is surfaced explicitly as a parameter rather than
     smuggled in silently.
   - `CCC 2673` locates communion with the Mother of Jesus *within* and *through* the Son's
     glorified humanity; `B75` summary `2682` additionally draws on `R4_PASTORAL` entries
     `2674..2679` for Mary's exemplar role.
-/

namespace FormalCCC.BlindA.Pillar4.TheWayOfPrayer

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & `B75` In-Brief Block Metadata -/

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
Cluster descriptor for `P4_05_TheWayOfPrayer` (`CCC 2663..2682`).
-/
def clusterRef_P4_05 : ClusterRef :=
  { clusterId := "P4_05_TheWayOfPrayer"
    pillar := 4
    startId := 2663
    endId := 2682
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
Verifies `clusterRef_P4_05` sits within canonical Pillar 4 paragraph bounds.
-/
theorem clusterRef_P4_05_valid : clusterRef_P4_05.isValid = true := rfl

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Verifies structural validity and intra-article scope of *In Brief* block `B75`.
-/
theorem inBriefBlock_B75_verified :
    blockValid inBriefBlock_75 = true ∧
    inBriefBlock_75.blockId = "B75" ∧
    inBriefBlock_75.isCrossArticle = false ∧
    inBriefBlock_75.inBriefIds = [2680, 2681, 2682] ∧
    inBriefBlock_75.bodyIds =
      [2663, 2664, 2665, 2666, 2667, 2668, 2669, 2670, 2671,
       2672, 2673, 2674, 2675, 2676, 2677, 2678, 2679] := by
  exact ⟨inBriefBlock_75_valid, rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Structural `R4_PASTORAL` Anchors (`13` paragraphs) -/

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
Structural node for `CCC 2663` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2663 : ParagraphNode := p4Chunk02[5]'(by decide)

/--
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
Structural node for `CCC 2668` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2668 : ParagraphNode := p4Chunk02[10]'(by decide)

/--
@provenance ccc_id=2669 span=0..417 register=R4_PASTORAL
Structural node for `CCC 2669` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2669 : ParagraphNode := p4Chunk02[11]'(by decide)

/--
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
Structural node for `CCC 2671` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2671 : ParagraphNode := p4Chunk02[13]'(by decide)

/--
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
Structural node for `CCC 2674` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2674 : ParagraphNode := p4Chunk02[16]'(by decide)

/--
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Structural node for `CCC 2675` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2675 : ParagraphNode := p4Chunk02[17]'(by decide)

/--
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
Structural node for `CCC 2676` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2676 : ParagraphNode := p4Chunk02[18]'(by decide)

/--
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
Structural node for `CCC 2677` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2677 : ParagraphNode := p4Chunk02[19]'(by decide)

/--
@provenance ccc_id=2678 span=0..483 register=R4_PASTORAL
Structural node for `CCC 2678` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2678 : ParagraphNode := p4Chunk02[20]'(by decide)

/--
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
Structural node for `CCC 2679` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2679 : ParagraphNode := p4Chunk02[21]'(by decide)

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
Structural node for *In Brief* `CCC 2680` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2680 : ParagraphNode := p4Chunk02[22]'(by decide)

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
Structural node for *In Brief* `CCC 2681` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2681 : ParagraphNode := p4Chunk02[23]'(by decide)

/--
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Structural node for *In Brief* `CCC 2682` from `FormalCCC.Structure.p4Chunk02`.
-/
def node2682 : ParagraphNode := p4Chunk02[24]'(by decide)

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
Pastoral anchor for `CCC 2663` (ecclesial prayer idioms and Magisterial discernment).
-/
def pastoralAnchor2663 : PastoralAnchor :=
  { node := node2663
    span := { cccId := 2663, spanStart := 0, spanEnd := 419, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
Pastoral anchor for `CCC 2668` (attentive repetition of Jesus' name in continuous prayer).
-/
def pastoralAnchor2668 : PastoralAnchor :=
  { node := node2668
    span := { cccId := 2668, spanStart := 0, spanEnd := 456, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
Scripture-backed liturgical anchor for `CCC 2668`.
-/
def liturgicalAnchor2668 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2668
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2669 span=0..417 register=R4_PASTORAL
Pastoral anchor for `CCC 2669` (veneration of Christ's pierced Heart and the Way of the Cross).
-/
def pastoralAnchor2669 : PastoralAnchor :=
  { node := node2669
    span := { cccId := 2669, spanStart := 0, spanEnd := 417, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
Pastoral anchor for `CCC 2671` (traditional invocations addressed to the Consoler Spirit).
-/
def pastoralAnchor2671 : PastoralAnchor :=
  { node := node2671
    span := { cccId := 2671, spanStart := 0, spanEnd := 703, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
Liturgical/Scriptural prayer anchor for `CCC 2671`.
-/
def liturgicalAnchor2671 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2671
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
Pastoral anchor for `CCC 2674` (Mary's transparent pointing toward Christ, the sole Mediator).
-/
def pastoralAnchor2674 : PastoralAnchor :=
  { node := node2674
    span := { cccId := 2674, spanStart := 0, spanEnd := 501, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Pastoral anchor for `CCC 2675` (two alternating movements in Marian liturgical praise and entrustment).
-/
def pastoralAnchor2675 : PastoralAnchor :=
  { node := node2675
    span := { cccId := 2675, spanStart := 0, spanEnd := 605, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Scripture-backed prayer anchor for `CCC 2675`.
-/
def liturgicalAnchor2675 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2675
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
Pastoral anchor for `CCC 2676` (exposition of the angel's and Elizabeth's greetings in the Hail Mary).
-/
def pastoralAnchor2676 : PastoralAnchor :=
  { node := node2676
    span := { cccId := 2676, spanStart := 0, spanEnd := 1701, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
Scripture-backed prayer anchor for `CCC 2676`.
-/
def liturgicalAnchor2676 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2676
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
Pastoral anchor for `CCC 2677` (intercessory petition in the second half of the Hail Mary).
-/
def pastoralAnchor2677 : PastoralAnchor :=
  { node := node2677
    span := { cccId := 2677, spanStart := 0, spanEnd := 1003, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
Scripture-backed prayer anchor for `CCC 2677`.
-/
def liturgicalAnchor2677 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2677
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2678 span=0..483 register=R4_PASTORAL
Pastoral anchor for `CCC 2678` (Western rosary and Eastern Marian hymns sharing one prayer tradition).
-/
def pastoralAnchor2678 : PastoralAnchor :=
  { node := node2678
    span := { cccId := 2678, spanStart := 0, spanEnd := 483, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
Pastoral anchor for `CCC 2679` (Mary as ecclesial archetype of prayer uniting believers in hope).
-/
def pastoralAnchor2679 : PastoralAnchor :=
  { node := node2679
    span := { cccId := 2679, spanStart := 0, spanEnd := 401, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
Scripture-backed prayer anchor for `CCC 2679`.
-/
def liturgicalAnchor2679 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2679
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
Pastoral anchor for *In Brief* `CCC 2680` (primary address to the Father; invocation of Jesus' name).
-/
def pastoralAnchor2680 : PastoralAnchor :=
  { node := node2680
    span := { cccId := 2680, spanStart := 0, spanEnd := 190, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
Pastoral anchor for *In Brief* `CCC 2681` (invoking the Spirit as interior teacher of prayer).
-/
def pastoralAnchor2681 : PastoralAnchor :=
  { node := node2681
    span := { cccId := 2681, spanStart := 0, spanEnd := 166, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
Scripture-backed prayer anchor for *In Brief* `CCC 2681`.
-/
def liturgicalAnchor2681 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2681
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Pastoral anchor for *In Brief* `CCC 2682` (praying in communion with the Virgin Mary).
-/
def pastoralAnchor2682 : PastoralAnchor :=
  { node := node2682
    span := { cccId := 2682, spanStart := 0, spanEnd := 247, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
@provenance ccc_id=2669 span=0..417 register=R4_PASTORAL
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
@provenance ccc_id=2678 span=0..483 register=R4_PASTORAL
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Collects all `13` verified `R4_PASTORAL` anchors in `P4_05_TheWayOfPrayer`.
-/
def allPastoralAnchors : List PastoralAnchor :=
  [ pastoralAnchor2663, pastoralAnchor2668, pastoralAnchor2669, pastoralAnchor2671
  , pastoralAnchor2674, pastoralAnchor2675, pastoralAnchor2676, pastoralAnchor2677
  , pastoralAnchor2678, pastoralAnchor2679, pastoralAnchor2680, pastoralAnchor2681
  , pastoralAnchor2682 ]

/--
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
Collects all `7` `LiturgicalPrayerAnchor` wrappers backed by Scripture/Liturgical footnotes.
-/
def allLiturgicalAnchors : List LiturgicalPrayerAnchor :=
  [ liturgicalAnchor2668, liturgicalAnchor2671, liturgicalAnchor2675, liturgicalAnchor2676
  , liturgicalAnchor2677, liturgicalAnchor2679, liturgicalAnchor2681 ]

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Confirms exact count, distinct IDs, exact `R4_PASTORAL` typing, and span bounds across
all `13` pastoral anchors and all `7` liturgical/scriptural anchors.
-/
theorem pastoral_anchors_verified :
    allPastoralAnchors.length = 13 ∧
    allLiturgicalAnchors.length = 7 ∧
    (allPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    allPastoralAnchors.all (fun pa => pa.node.primaryRegister == .R4_PASTORAL) = true ∧
    allPastoralAnchors.all (fun pa => pa.span.fitsNode pa.node) = true ∧
    allLiturgicalAnchors.all (fun la => la.disposesToOpenReception) = true := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-! ## Section 2: Domain Taxonomies for `R1_ONTOLOGY` Paragraphs (`7` paragraphs) -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
Social scope of Christian prayer (`CCC 2664`): communal liturgy or personal devotion.
-/
inductive PrayerScope where
  | communal
  | personal
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
Expressive modality referenced in `CCC 2664`: spoken vocal prayer or interior prayer.
-/
inductive PrayerModality where
  | vocal
  | interior
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
Representative liturgical and New Testament titles used when addressing Christ directly.
-/
inductive ChristologicalInvocationTitle where
  | sonOfGod
  | wordOfGod
  | lord
  | savior
  | lambOfGod
  | king
  | belovedSon
  | sonOfTheVirgin
  | goodShepherd
  | lifeLightHopeResurrection
  | friendOfHumanity
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
Ontological dimensions unified in the incarnate name of Jesus (`CCC 2666`).
-/
inductive HolyNameAspect where
  | receivedInIncarnation
  | ineffableDivineNameGivenInHumanity
  | encompassesGodManAndEconomy
  | conveysPresenceItSignifies
  | welcomesRisenRedeemingSon
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
Structural elements combined in the classic Eastern/Western Jesus Prayer (`CCC 2667`).
-/
inductive JesusPrayerComponent where
  | philippiansChristologicalConfession
  | publicanAndBlindBeggarMercyCry
  | opensHeartToWeaknessAndMercy
  | transmittedViaSinaiSyriaAthos
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
Pneumatological roles grounding direct invocation and adoration of the Holy Spirit (`CCC 2670`).
-/
inductive SpiritPrayerRole where
  | prevenientGraceDrawsToChrist
  | recallsChristAndTeachesPrayer
  | invokedDailyAtActionBoundaries
  | divinizesThroughBaptism
  | worthyOfAdoration
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
Attributes of the Holy Spirit as interior teacher and ecclesial bond of prayer (`CCC 2672`).
-/
inductive InteriorMasterRole where
  | anointingPermeatesWholeBeing
  | artisanOfLivingPrayerTradition
  | oneSpiritAcrossDiversePersonalPaths
  | constitutesPrayerInChurchCommunion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Relational union effected by the Spirit in Christian prayer (`CCC 2673`).
-/
inductive UnionInPrayerTarget where
  | onlySonInGlorifiedHumanity
  | filialPrayerWithinChurch
  | communionWithMotherOfJesus
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
Classifies whether a candidate prayer address targets a divine Person validly or commits
a creature/idol substitution error.
-/
def isDivinePersonAddress : PrayerAddressTarget → Bool
  | .toFather => true
  | .toSonAsGod => true
  | .toHolySpiritAsGod => true
  | .toCreatureAsMediator => false
  | .toIdolOrSelf => false

/-! ## Section 3: Core Ontological Structure for `P4_05_TheWayOfPrayer` -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Structured representation of the `7` `R1_ONTOLOGY` doctrines in Article 2 ("The Way of Prayer"),
grounded directly in `FormalCCC.Kernel.PrayerMediation` and `FormalCCC.Kernel.PrayerTaxonomy`.
-/
structure TheWayOfPrayer_Core where
  mediation : PrayerMediation
  mediationIsCanonical : mediation.isCanonical = true
  directChristTaxonomy : PrayerTaxonomy
  directChristTaxonomyCanonical : directChristTaxonomy.isCanonical = true
  -- CCC 2664: Exclusive way to the Father via Christ's sacred humanity
  accessToFatherOnlyInChrist : PrayerScope → PrayerModality → Bool
  sacredHumanityIsWayOfSpirit : Bool
  noAlternativeWayToFather : Bool
  -- CCC 2665: Father-primacy compatible with direct liturgical prayer to Christ as God
  directPrayerTargetForChrist : PrayerAddressTarget
  directPrayerToChristAuthorized : Bool
  christInvocationTitles : List ChristologicalInvocationTitle
  -- CCC 2666: Unique incarnational name containing the presence it signifies
  holyNameAspectHeld : HolyNameAspect → Bool
  divineNameIneffableApartFromIncarnation : Bool
  uniqueNameWithRealSignifiedPresence : Bool
  -- CCC 2667: Classical short invocation of faith and mercy
  jesusPrayerComponentHeld : JesusPrayerComponent → Bool
  -- CCC 2670: Holy Spirit's prevenient initiative, baptismal divinization, and adoration
  spiritRoleHeld : SpiritPrayerRole → Bool
  spiritDirectInvocationInvited : Bool
  -- CCC 2672: Spirit as interior Master across many personal paths in ecclesial communion
  interiorMasterRoleHeld : InteriorMasterRole → Bool
  diversePersonalPathsCompatibleWithOneSpirit : Bool
  -- CCC 2673: Spirit unites believers to the Son's glorified humanity and through him to Mary
  unionTargetHeld : UnionInPrayerTarget → Bool
  unionWithMaryMediatedThroughSon : Bool

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Canonical conformance predicate combining all `7` `R1_ONTOLOGY` requirements of `P4_05`.
-/
def TheWayOfPrayer_Core.isOrthodox (w : TheWayOfPrayer_Core) : Bool :=
  (w.accessToFatherOnlyInChrist .communal .vocal) &&
  (w.accessToFatherOnlyInChrist .communal .interior) &&
  (w.accessToFatherOnlyInChrist .personal .vocal) &&
  (w.accessToFatherOnlyInChrist .personal .interior) &&
  w.sacredHumanityIsWayOfSpirit &&
  w.noAlternativeWayToFather &&
  (w.directPrayerTargetForChrist == .toSonAsGod) &&
  w.directPrayerToChristAuthorized &&
  !w.christInvocationTitles.isEmpty &&
  w.holyNameAspectHeld .receivedInIncarnation &&
  w.holyNameAspectHeld .ineffableDivineNameGivenInHumanity &&
  w.holyNameAspectHeld .encompassesGodManAndEconomy &&
  w.holyNameAspectHeld .conveysPresenceItSignifies &&
  w.holyNameAspectHeld .welcomesRisenRedeemingSon &&
  w.divineNameIneffableApartFromIncarnation &&
  w.uniqueNameWithRealSignifiedPresence &&
  w.jesusPrayerComponentHeld .philippiansChristologicalConfession &&
  w.jesusPrayerComponentHeld .publicanAndBlindBeggarMercyCry &&
  w.jesusPrayerComponentHeld .opensHeartToWeaknessAndMercy &&
  w.jesusPrayerComponentHeld .transmittedViaSinaiSyriaAthos &&
  w.spiritRoleHeld .prevenientGraceDrawsToChrist &&
  w.spiritRoleHeld .recallsChristAndTeachesPrayer &&
  w.spiritRoleHeld .invokedDailyAtActionBoundaries &&
  w.spiritRoleHeld .divinizesThroughBaptism &&
  w.spiritRoleHeld .worthyOfAdoration &&
  w.spiritDirectInvocationInvited &&
  w.interiorMasterRoleHeld .anointingPermeatesWholeBeing &&
  w.interiorMasterRoleHeld .artisanOfLivingPrayerTradition &&
  w.interiorMasterRoleHeld .oneSpiritAcrossDiversePersonalPaths &&
  w.interiorMasterRoleHeld .constitutesPrayerInChurchCommunion &&
  w.diversePersonalPathsCompatibleWithOneSpirit &&
  w.unionTargetHeld .onlySonInGlorifiedHumanity &&
  w.unionTargetHeld .filialPrayerWithinChurch &&
  w.unionTargetHeld .communionWithMotherOfJesus &&
  w.unionWithMaryMediatedThroughSon

/-! ## Section 4: Substantive `R1_ONTOLOGY` Theorems (`CCC 2664..2667, 2670, 2672, 2673`) -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
For every scope (communal or personal) and modality (vocal or interior), access to the
Father is mediated exclusively through Christ's sacred humanity, never by magic or
Pelagian self-effort, and always with three really distinct divine hypostases.
-/
theorem ccc2664_exclusive_christic_way {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (s : PrayerScope) (m : PrayerModality) :
    w.accessToFatherOnlyInChrist s m = true ∧
    w.sacredHumanityIsWayOfSpirit = true ∧
    w.noAlternativeWayToFather = true ∧
    w.mediation.mediationMode ≠ .mechanicalMagicFormula ∧
    w.mediation.mediationMode ≠ .byHumanEffortAlone ∧
    w.mediation.addresseePerson ≠ w.mediation.mediatingPerson := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have hacc : w.accessToFatherOnlyInChrist s m = true := by
    cases s <;> cases m
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hmp := prayerMediation_rejects_magic_or_pelagian w.mediationIsCanonical
  have hdp := prayerMediation_distinct_persons w.mediation
  refine ⟨hacc, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
          h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
          hmp.1, hmp.2.1, hdp.1⟩

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
Resolves the apparent tension between `CCC 2664` (prayer access to the Father through Christ)
and `CCC 2665` (direct prayer addressed to Christ): primary mediation addresses `.toFather`,
while direct Christological invocation targets `.toSonAsGod`—both valid divine Persons,
strictly distinct from `.toCreatureAsMediator` and `.toIdolOrSelf`.
-/
theorem ccc2665_direct_christ_prayer_consistent_with_father_primacy
    {w : TheWayOfPrayer_Core} (h : w.isOrthodox = true) :
    w.mediation.primaryTarget = .toFather ∧
    w.directPrayerTargetForChrist = .toSonAsGod ∧
    w.mediation.primaryTarget ≠ w.directPrayerTargetForChrist ∧
    isDivinePersonAddress w.mediation.primaryTarget = true ∧
    isDivinePersonAddress w.directPrayerTargetForChrist = true ∧
    w.directPrayerTargetForChrist ≠ .toCreatureAsMediator ∧
    w.directPrayerTargetForChrist ≠ .toIdolOrSelf ∧
    w.directPrayerToChristAuthorized = true ∧
    w.christInvocationTitles ≠ [] := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have hmed := w.mediationIsCanonical
  simp only [PrayerMediation.isCanonical, Bool.and_eq_true] at hmed
  have hpt : w.mediation.primaryTarget = .toFather := by
    have hb := hmed.1.1.1.1.1.1.1.1
    cases ht : w.mediation.primaryTarget <;> rw [ht] at hb <;> first | rfl | cases hb
  have hdt : w.directPrayerTargetForChrist = .toSonAsGod := by
    have hb := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    cases hd : w.directPrayerTargetForChrist <;> rw [hd] at hb <;> first | rfl | cases hb
  have hne_titles : w.christInvocationTitles ≠ [] := by
    have hb := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    cases hl : w.christInvocationTitles <;> rw [hl] at hb <;> simp at hb ⊢
  refine ⟨hpt, hdt, ?_, ?_, ?_, ?_, ?_,
          h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hne_titles⟩
  · rw [hpt, hdt]; decide
  · rw [hpt]; rfl
  · rw [hdt]; rfl
  · rw [hdt]; decide
  · rw [hdt]; decide

/--
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
The incarnate name of Jesus holds all five ontological aspects: incarnational reception,
communication of the ineffable divine name in humanity, inclusion of God-man and salvation
economy, real presence of what it signifies, and welcome of the risen Son.
-/
theorem ccc2666_holy_name_all_aspects {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (a : HolyNameAspect) :
    w.holyNameAspectHeld a = true ∧
    w.divineNameIneffableApartFromIncarnation = true ∧
    w.uniqueNameWithRealSignifiedPresence = true := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have ha : w.holyNameAspectHeld a = true := by
    cases a
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨ha, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
The classical Jesus Prayer integrates all four components (Christological confession,
mercy cry, heart-opening to human weakness and divine mercy, and Eastern/Western monastic
transmission).
-/
theorem ccc2667_jesus_prayer_components {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (c : JesusPrayerComponent) :
    w.jesusPrayerComponentHeld c = true ∧
    w.directChristTaxonomy.rootedInHeart = true := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have hc : w.jesusPrayerComponentHeld c = true := by
    cases c
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨hc, prayerTaxonomy_requires_heart w.directChristTaxonomy w.directChristTaxonomyCanonical⟩

/--
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
Pneumatological prayer doctrine: the Spirit's prevenient grace draws every prayer to Jesus,
depends on gratuitous grace initiative, and establishes direct invocation of the Spirit.
-/
theorem ccc2670_spirit_roles_and_grace {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (r : SpiritPrayerRole) :
    w.spiritRoleHeld r = true ∧
    w.spiritDirectInvocationInvited = true ∧
    w.mediation.requiresGraceInitiative = true ∧
    w.mediation.grace.gratuitouslyGiven = true := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have hr : w.spiritRoleHeld r = true := by
    cases r
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.2
  have hg := prayerMediation_requires_grace w.mediationIsCanonical
  exact ⟨hr, h.1.1.1.1.1.1.1.1.1.2, hg.1, hg.2.1⟩

/--
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
Explicitly separates the inferential bridge in `CCC 2670`: from the Spirit's divinizing work
in Baptism, adoration follows *given* the explicit background premise that only a divine
Person worthy of worship can divinize creatures in Baptism.
-/
theorem ccc2670_spirit_adoration_explicit_bridge {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true)
    (hBridgeDivinizerIsWorshipable :
      w.spiritRoleHeld .divinizesThroughBaptism = true →
      isDivinePersonAddress .toHolySpiritAsGod = true →
      w.spiritRoleHeld .worthyOfAdoration = true) :
    w.spiritRoleHeld .worthyOfAdoration = true := by
  have hd := (ccc2670_spirit_roles_and_grace h .divinizesThroughBaptism).1
  exact hBridgeDivinizerIsWorshipable hd rfl

/--
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
The Holy Spirit acts as interior teacher and artisan of living tradition, harmonizing a
genuine plurality of personal paths within ecclesial communion.
-/
theorem ccc2672_interior_master_and_plurality {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (r : InteriorMasterRole) :
    w.interiorMasterRoleHeld r = true ∧
    w.diversePersonalPathsCompatibleWithOneSpirit = true ∧
    w.mediation.indwellingPerson ≠ w.mediation.mediatingPerson := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have hr : w.interiorMasterRoleHeld r = true := by
    cases r
    · exact h.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
  have hdp := prayerMediation_distinct_persons w.mediation
  exact ⟨hr, h.1.1.1.1.2, hdp.2.1.symm⟩

/--
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Communion with the Mother of Jesus in Christian prayer is never detached from or parallel to
Christ: the Spirit unites believers through and inside the Son's glorified humanity.
-/
theorem ccc2673_union_with_son_and_mother_mediated {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) (t : UnionInPrayerTarget) :
    w.unionTargetHeld t = true ∧
    w.unionWithMaryMediatedThroughSon = true ∧
    w.mediation.primaryTarget ≠ .toCreatureAsMediator := by
  simp only [TheWayOfPrayer_Core.isOrthodox, Bool.and_eq_true] at h
  have ht : w.unionTargetHeld t = true := by
    cases t
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
  have hnt := prayerMediation_rejects_nonTrinitarian w.mediationIsCanonical
  exact ⟨ht, h.2, hnt.1⟩

/-! ## Section 5: Cross-Check Against `B75` *In Brief* Structural Anchors (`2680..2682`) -/

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
Links the verified pastoral anchor `CCC 2680` to the substantive `R1_ONTOLOGY` doctrines
(`2664..2667`) that ground primary address to the Father and direct invocation of Christ's name.
-/
theorem b75_2680_alignment_with_r1_body {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) :
    pastoralAnchor2680.node.cccId = 2680 ∧
    w.mediation.primaryTarget = .toFather ∧
    w.directPrayerTargetForChrist = .toSonAsGod ∧
    w.holyNameAspectHeld .conveysPresenceItSignifies = true ∧
    w.jesusPrayerComponentHeld .publicanAndBlindBeggarMercyCry = true := by
  have h65 := ccc2665_direct_christ_prayer_consistent_with_father_primacy h
  have h66 := ccc2666_holy_name_all_aspects h .conveysPresenceItSignifies
  have h67 := ccc2667_jesus_prayer_components h .publicanAndBlindBeggarMercyCry
  exact ⟨rfl, h65.1, h65.2.1, h66.1, h67.1⟩

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
Links the verified Scripture-backed anchor `CCC 2681` to the pneumatological `R1_ONTOLOGY`
doctrines (`2670, 2672`) presenting the Spirit as interior teacher and object of invocation.
-/
theorem b75_2681_alignment_with_r1_body {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) :
    liturgicalAnchor2681.anchor.node.cccId = 2681 ∧
    w.spiritDirectInvocationInvited = true ∧
    w.spiritRoleHeld .recallsChristAndTeachesPrayer = true ∧
    w.interiorMasterRoleHeld .artisanOfLivingPrayerTradition = true := by
  have h70 := ccc2670_spirit_roles_and_grace h .recallsChristAndTeachesPrayer
  have h72 := ccc2672_interior_master_and_plurality h .artisanOfLivingPrayerTradition
  exact ⟨rfl, h70.2.1, h70.1, h72.1⟩

/--
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Links `CCC 2682` to `CCC 2673` (`R1_ONTOLOGY`: Marian communion within the Son) while
explicitly recording that Mary's praise/entrustment posture relies on `R4_PASTORAL` anchor
`CCC 2675` rather than solely on `R1` prose.
-/
theorem b75_2682_alignment_with_r1_and_r4_body {w : TheWayOfPrayer_Core}
    (h : w.isOrthodox = true) :
    pastoralAnchor2682.node.cccId = 2682 ∧
    liturgicalAnchor2675.anchor.node.cccId = 2675 ∧
    w.unionTargetHeld .communionWithMotherOfJesus = true ∧
    w.unionWithMaryMediatedThroughSon = true ∧
    w.mediation.primaryTarget ≠ .toCreatureAsMediator := by
  have h73 := ccc2673_union_with_son_and_mother_mediated h .communionWithMotherOfJesus
  exact ⟨rfl, rfl, h73.1, h73.2.1, h73.2.2⟩

end FormalCCC.BlindA.Pillar4.TheWayOfPrayer
