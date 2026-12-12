import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2

/-!
Blind Track A formalization of Pilot 2 (`P2_07_SacramentOfBaptism`):
- Body paragraphs: `CCC 1213..1274` (62 paragraphs: 57 `R2_SACRAMENTAL`, 5 `R4_PASTORAL`)
- *In Brief* summary paragraphs: `CCC 1275..1284` (10 `R2_SACRAMENTAL` paragraphs)

Design discipline:
1. All `R4_PASTORAL` paragraphs (`1217, 1218, 1219, 1221, 1222`) are anchored via
   `FormalCCC.Kernel.Pastoral` (`PastoralAnchor`, `LiturgicalPrayerAnchor`,
   `TypologicalPrefiguration`) directly against `FormalCCC.Structure.Pillar2.p2Chunk03`
   with zero vacuous `True` theorems.
2. Substantive `R2_SACRAMENTAL` doctrine is packaged in `BaptismDoctrineSystem`
   and integrated with `FormalCCC.Kernel.Sacramental` (`SacramentalConfig`,
   `evaluateSacrament`, `ExtraordinaryGraceWitness`) and `FormalCCC.Kernel.Core`
   (`VoluntaryIntention`, `SupernaturalLife`).
3. Anti-smoothing discipline: external or unstated bridge premises required for
   *In Brief* entailment (`1212` Confirmation-strengthening & Eucharistic transformation,
   `846` necessity of the Church, character inherence in the soul, causal link from
   character to non-repeatability, etc.) are never hidden inside `BaptismDoctrineSystem`;
   they are exposed explicitly as parameters on the `entails_1275 .. entails_1284` theorems.
-/

namespace FormalCCC.BlindA.Pillar2.Baptism

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Domain Vocabulary -/

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
Cluster descriptor for `P2_07_SacramentOfBaptism` (`CCC 1213..1284`).
-/
def clusterRef_P2_07 : ClusterRef :=
  { clusterId := "P2_07_SacramentOfBaptism"
    pillar := 2
    startId := 1213
    endId := 1284
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
Structural validity of the `P2_07_SacramentOfBaptism` cluster bounds.
-/
theorem clusterRef_P2_07_valid : clusterRef_P2_07.isValid = true := rfl

/--
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
The three sacraments of Christian initiation (`Baptism`, `Confirmation`, `Eucharist`).
-/
inductive ChristianInitiationSacrament where
  | baptism
  | confirmation
  | eucharist
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
Maps each Christian initiation sacrament to the shared `Kernel.SacramentKind`.
-/
def ChristianInitiationSacrament.toSacramentKind :
    ChristianInitiationSacrament → SacramentKind
  | .baptism => .baptism
  | .confirmation => .confirmation
  | .eucharist => .eucharist

/--
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL
Liturgical and canonical traditions distinguished in the Baptism article (`Latin` vs `Eastern`).
-/
inductive EcclesialTradition where
  | latinRite
  | easternRite
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1214 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..187 register=R2_SACRAMENTAL
Material water modes: `tripleImmersion` and `triplePouring` (`1239`), plus
unspecified general pouring (`1278`, `1284`).
-/
inductive BaptismWaterMode where
  | tripleImmersion
  | triplePouring
  | generalPouring
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
True iff the water mode satisfies the explicit triple immersion/pouring specification of `CCC 1239`.
-/
def BaptismWaterMode.isTripleEssentialMode : BaptismWaterMode → Bool
  | .tripleImmersion => true
  | .triplePouring => true
  | .generalPouring => false

/--
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..163 register=R2_SACRAMENTAL
True iff the water mode performs immersion or pouring on the candidate's head (`1278`).
-/
def BaptismWaterMode.isImmersionOrPouring : BaptismWaterMode → Bool
  | _ => true

/--
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=188..270 register=R2_SACRAMENTAL
Verbal formula variants: Latin active (`withNamePrefix` distinguishing `1240` named
invocation from `1284`), Eastern passive (`1240`), or invalid non-Trinitarian speech.
-/
inductive BaptismVerbalFormula where
  | latinActive (withNamePrefix : Bool)
  | easternPassive
  | nonTrinitarian
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1240 span=81..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL
True iff the formula invokes the Most Holy Trinity (Father, Son, Holy Spirit).
-/
def BaptismVerbalFormula.isTrinitarian : BaptismVerbalFormula → Bool
  | .latinActive _ => true
  | .easternPassive => true
  | .nonTrinitarian => false

/--
@provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL
Invariant apostolic elements of Christian initiation (`CCC 1229`).
-/
inductive InitiationStage where
  | wordProclamation
  | gospelConversion
  | faithProfession
  | baptismRite
  | spiritOutpouring
  | eucharisticAdmission
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL
Explanatory post-baptismal rites illuminating baptismal grace (`CCC 1241..1245`).
-/
inductive BaptismalPostRite where
  | chrismAnointing
  | whiteGarment
  | easterCandle
  | ourFatherPrayerRight
  | firstHolyCommunion
  | solemnBlessingAndMotherBlessing
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
Degrees of visible/sacramental ecclesial communion documented in `CCC 1249, 1271`.
-/
inductive EcclesialCommunionStatus where
  | fullCatholicCommunion
  | imperfectBaptismalCommunion
  | catechumenHouseholdUnion
  | outsideVisibleCommunion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1214 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL
@provenance ccc_id=1262 span=0..289 register=R2_SACRAMENTAL
Symbolic dimensions of baptismal water signifying death, purification, life, and Spirit rebirth.
-/
inductive WaterSymbolismAspect where
  | sourceOfLife
  | deathAndCrossBurial
  | purificationFromSin
  | spiritRegeneration
  deriving DecidableEq, Repr, BEq

/-! ## Section 1: `R4_PASTORAL` Typological & Liturgical Anchors (`CCC 1217, 1218, 1219, 1221, 1222`) -/

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1217` extracted from `FormalCCC.Structure.Pillar2.p2Chunk03`.
-/
def node1217 : ParagraphNode := p2Chunk03[1]'(by decide)

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1218` extracted from `FormalCCC.Structure.Pillar2.p2Chunk03`.
-/
def node1218 : ParagraphNode := p2Chunk03[2]'(by decide)

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1219` extracted from `FormalCCC.Structure.Pillar2.p2Chunk03`.
-/
def node1219 : ParagraphNode := p2Chunk03[3]'(by decide)

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1221` extracted from `FormalCCC.Structure.Pillar2.p2Chunk03`.
-/
def node1221 : ParagraphNode := p2Chunk03[5]'(by decide)

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Exact `ParagraphNode` for `CCC 1222` extracted from `FormalCCC.Structure.Pillar2.p2Chunk03`.
-/
def node1222 : ParagraphNode := p2Chunk03[6]'(by decide)

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Pastoral anchor for `CCC 1217` (Easter Vigil water-blessing liturgy).
-/
def pastoralAnchor_1217 : PastoralAnchor :=
  { node := node1217
    span := { cccId := 1217, spanStart := 0, spanEnd := 419, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1217` (Roman Missal Easter Vigil water blessing).
-/
def liturgicalAnchor_1217 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1217
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Pastoral anchor for `CCC 1218` (primeval creation waters overshadowed by the Spirit).
-/
def pastoralAnchor_1218 : PastoralAnchor :=
  { node := node1218
    span := { cccId := 1218, spanStart := 0, spanEnd := 296, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1218` (`Gen 1:2` and Easter Vigil blessing).
-/
def liturgicalAnchor_1218 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1218
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Typological prefiguration for `CCC 1218` linking primeval waters to `CCC 1224, 1238`.
-/
def typological_1218 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1218
    figureKind := .creationWaters
    fulfillmentCccIds := [1224, 1238]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Pastoral anchor for `CCC 1219` (Noah's ark and the Great Flood).
-/
def pastoralAnchor_1219 : PastoralAnchor :=
  { node := node1219
    span := { cccId := 1219, spanStart := 0, spanEnd := 270, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1219` (`1 Pet 3:20` and Easter Vigil blessing).
-/
def liturgicalAnchor_1219 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1219
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Typological prefiguration for `CCC 1219` linking the flood ark to `CCC 1223, 1262, 1263`.
-/
def typological_1219 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1219
    figureKind := .floodArk
    fulfillmentCccIds := [1223, 1262, 1263]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Pastoral anchor for `CCC 1221` (Red Sea liberation typology).
-/
def pastoralAnchor_1221 : PastoralAnchor :=
  { node := node1221
    span := { cccId := 1221, spanStart := 0, spanEnd := 321, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1221` (Roman Missal Red Sea prayer).
-/
def liturgicalAnchor_1221 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1221
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Typological prefiguration for `CCC 1221` linking the Red Sea crossing to `CCC 1223, 1250`.
-/
def typological_1221 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1221
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1223, 1250]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Pastoral anchor for `CCC 1222` (Jordan River crossing prefiguring promised inheritance).
-/
def pastoralAnchor_1222 : PastoralAnchor :=
  { node := node1222
    span := { cccId := 1222, spanStart := 0, spanEnd := 258, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Typological prefiguration for `CCC 1222` linking the Jordan crossing to `CCC 1223, 1274`.
-/
def typological_1222 : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1222
    figureKind := .jordanCrossing
    fulfillmentCccIds := [1223, 1274]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
All five `R4_PASTORAL` anchors in `P2_07_SacramentOfBaptism`.
-/
def baptismPastoralAnchors : List PastoralAnchor :=
  [pastoralAnchor_1217, pastoralAnchor_1218, pastoralAnchor_1219,
   pastoralAnchor_1221, pastoralAnchor_1222]

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Every `R4_PASTORAL` anchor in `1213..1284` matches its exact paragraph ID, bounded span, and `R4_PASTORAL` register.
-/
theorem baptismPastoralAnchors_verified :
    baptismPastoralAnchors.map (fun pa => pa.node.cccId) = [1217, 1218, 1219, 1221, 1222] ∧
    ∀ pa ∈ baptismPastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL := by
  refine ⟨rfl, ?_⟩
  intro pa hmem
  exact ⟨pa.matches_node_id, (pa.span_bounded).1, (pa.span_bounded).2, pa.isPastoral⟩

/-! ## Section 2: `Kernel.Sacramental` State Machine Configuration & Invariants -/

/--
@provenance ccc_id=1256 span=248..327 register=R2_SACRAMENTAL
Constructs a `Kernel.MinisterialIntention` encoding deliberate ministerial intent
aligned with the ecclesial action of Baptism (`CCC 1256`).
-/
def mkBaptismIntention (willsChurchAction : Bool) : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := willsChurchAction
        primaryEnd :=
          { targetLabel := "baptize"
            conformsToTrueGood := willsChurchAction
            orderedToUltimateEnd := willsChurchAction
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := willsChurchAction }
    toDoWhatChurchDoes := willsChurchAction }

/--
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Translates Baptism-specific configuration parameters into a `Kernel.SacramentalConfig`.
`allowGeneralPouring` keeps the `CCC 1239` triple-mode requirement distinct from `CCC 1284`
unqualified emergency pouring unless explicitly toggled.
-/
def mkBaptismSacramentalConfig
    (waterMode : BaptismWaterMode)
    (formula : BaptismVerbalFormula)
    (minister : SacramentalMinister)
    (willsChurchIntention : Bool)
    (isLivingHuman : Bool)
    (alreadyBaptized : Bool)
    (hasFaithOrProxy : Bool)
    (freeOfMoralObstacle : Bool)
    (openToGrace : Bool)
    (context : EcclesialContext)
    (allowGeneralPouring : Bool := false) : SacramentalConfig :=
  let properWater :=
    if allowGeneralPouring then waterMode.isImmersionOrPouring
    else waterMode.isTripleEssentialMode
  { sacrament := .baptism
    matter :=
      { kind := .baptism
        isProperMatter := properWater
        physicalSign := "water" }
    form :=
      { kind := .baptism
        isProperForm := formula.isTrinitarian
        trinitarianInvocation := formula.isTrinitarian }
    minister := minister
    intention := mkBaptismIntention willsChurchIntention
    recipient :=
      { isLivingHuman := isLivingHuman
        eligibleRecipient := !alreadyBaptized
        hasFaithOrEcclesialProxy := hasFaithOrProxy
        freeOfMoralObstacle := freeOfMoralObstacle
        openToGrace := openToGrace }
    context := context }

/--
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=81..250 register=R2_SACRAMENTAL
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Ordinary valid, licit, and fruitful Baptism by an ordinary minister with canonical
authorization, triple water immersion/pouring, Trinitarian formula, Church intention,
and an eligible open recipient imprints an indelible non-repeatable character.
-/
theorem ordinary_baptism_valid_licit_fruitful :
    let cfg := mkBaptismSacramentalConfig
      .tripleImmersion (.latinActive true)
      { role := .deacon, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      true true false true true true
      { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    let out := evaluateSacrament cfg
    out.isValid = true ∧ out.isLicit = true ∧ out.isFruitful = true ∧
    out.character.imprintsCharacter = true ∧
    out.character.indelible = true ∧
    out.character.nonRepeatable = true := by
  decide

/--
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
Emergency Baptism rule (`CCC 1256`): in case of necessity (`isEmergencyNecessity = true`),
even a non-baptized minister (`role = .layOrUnbaptized`) validly baptizes and imprints
the indelible character when using water, Trinitarian formula, and Church intention.
-/
theorem emergency_unbaptized_minister_valid
    (waterMode : BaptismWaterMode) (htriple : waterMode.isTripleEssentialMode = true)
    (formula : BaptismVerbalFormula) (htrin : formula.isTrinitarian = true)
    (g : Bool) :
    let cfg := mkBaptismSacramentalConfig
      waterMode formula
      { role := .layOrUnbaptized, isInStateOfGrace := g, hasCanonicalJurisdictionOrNecessity := true }
      true true false true true true
      { isEmergencyNecessity := true, followsLiturgicalNorms := false }
    (evaluateSacrament cfg).isValid = true ∧
    (evaluateSacrament cfg).character.indelible = true := by
  cases waterMode with
  | generalPouring => simp [BaptismWaterMode.isTripleEssentialMode] at htriple
  | tripleImmersion | triplePouring =>
    cases formula with
    | nonTrinitarian => simp [BaptismVerbalFormula.isTrinitarian] at htrin
    | latinActive b => cases b <;> cases g <;> decide
    | easternPassive => cases g <;> decide

/--
@provenance ccc_id=1256 span=0..247 register=R2_SACRAMENTAL
Outside emergency necessity, a lay or unbaptized person is not a capable minister of Baptism.
-/
theorem non_emergency_lay_minister_invalid :
    let cfg := mkBaptismSacramentalConfig
      .triplePouring (.latinActive true)
      { role := .layOrUnbaptized, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := false }
      true true false true true true
      { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    cfg.isValid = false := by
  decide

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=279..326 register=R2_SACRAMENTAL
Canonical non-repeatability (`CCC 1246, 1272`): attempting Baptism on an already-baptized
person (`alreadyBaptized = true`) yields `isValid = false`.
-/
theorem already_baptized_invalid
    (waterMode : BaptismWaterMode) (formula : BaptismVerbalFormula)
    (minister : SacramentalMinister) (wills : Bool) (liv proxy obs openG : Bool)
    (ctx : EcclesialContext) (allowGen : Bool) :
    (mkBaptismSacramentalConfig waterMode formula minister wills liv true
      proxy obs openG ctx allowGen).isValid = false := by
  simp [mkBaptismSacramentalConfig, SacramentalConfig.isValid]

/--
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
Absence of ecclesial ministerial intention invalidates Baptism regardless of
ministerial role or external rite.
-/
theorem missing_church_intention_invalid
    (waterMode : BaptismWaterMode) (formula : BaptismVerbalFormula)
    (minister : SacramentalMinister) (liv already proxy obs openG : Bool)
    (ctx : EcclesialContext) (allowGen : Bool) :
    (mkBaptismSacramentalConfig waterMode formula minister false liv already
      proxy obs openG ctx allowGen).isValid = false := by
  simp [mkBaptismSacramentalConfig, SacramentalConfig.isValid, mkBaptismIntention,
    MinisterialIntention.isSufficient, VoluntaryIntention.satisfiesChurchIntention]

/--
@provenance ccc_id=1240 span=81..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL
A non-Trinitarian formula invalidates Baptism.
-/
theorem non_trinitarian_formula_invalid
    (waterMode : BaptismWaterMode) (minister : SacramentalMinister)
    (wills liv already proxy obs openG : Bool) (ctx : EcclesialContext) (allowGen : Bool) :
    (mkBaptismSacramentalConfig waterMode .nonTrinitarian minister wills liv already
      proxy obs openG ctx allowGen).isValid = false := by
  simp [mkBaptismSacramentalConfig, SacramentalConfig.isValid, BaptismVerbalFormula.isTrinitarian]

/--
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
Anti-Donatist invariance specialized to Baptism (`CCC 1256`, reusing `Kernel.Sacramental`):
changing the minister's personal state of grace never alters sacramental validity.
-/
theorem baptism_valid_independent_of_minister_holiness
    (waterMode : BaptismWaterMode) (formula : BaptismVerbalFormula)
    (role : MinisterialRole) (auth : Bool)
    (wills liv already proxy obs openG : Bool)
    (ctx : EcclesialContext) (allowGen : Bool) (g1 g2 : Bool) :
    (mkBaptismSacramentalConfig waterMode formula
      { role := role, isInStateOfGrace := g1, hasCanonicalJurisdictionOrNecessity := auth }
      wills liv already proxy obs openG ctx allowGen).isValid =
    (mkBaptismSacramentalConfig waterMode formula
      { role := role, isInStateOfGrace := g2, hasCanonicalJurisdictionOrNecessity := auth }
      wills liv already proxy obs openG ctx allowGen).isValid := by
  have h1 := valid_independent_of_minister_holiness
    (mkBaptismSacramentalConfig waterMode formula
      { role := role, isInStateOfGrace := g1, hasCanonicalJurisdictionOrNecessity := auth }
      wills liv already proxy obs openG ctx allowGen) g2
  simpa [mkBaptismSacramentalConfig] using h1.symm

/--
@provenance ccc_id=1272 span=184..278 register=R2_SACRAMENTAL
Sin never erases the baptismal character even where moral obstacles block salvific
fruitfulness (`CCC 1272`): valid Baptism with `freeOfMoralObstacle = false` remains
valid and imprints indelible character while evaluating to unfruitful.
-/
theorem sin_obstacle_blocks_fruit_preserves_character :
    let cfg := mkBaptismSacramentalConfig
      .triplePouring .easternPassive
      { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      true true false true false false
      { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    let out := evaluateSacrament cfg
    out.isValid = true ∧ out.isFruitful = false ∧
    out.character.imprintsCharacter = true ∧ out.character.indelible = true := by
  decide

/--
@provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
Martyrdom (`CCC 1258`) confers baptismal fruits non-sacramentally without imprinting
the sacramental character.
-/
def baptismOfBloodWitness : ExtraordinaryGraceWitness :=
  { mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true }

/--
@provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL
Verification that `baptismOfBloodWitness` satisfies canonical extraordinary-grace bounds.
-/
theorem baptismOfBloodWitness_canonical :
    baptismOfBloodWitness.isCanonical = true ∧
    baptismOfBloodWitness.isSacrament = false ∧
    baptismOfBloodWitness.confersFruitsOfBaptism = true ∧
    baptismOfBloodWitness.imprintsCharacter = false := by
  decide

/-! ## Section 3: Substantive Doctrinal System (`CCC 1213..1274`) -/

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1214 span=0..299 register=R2_SACRAMENTAL
@provenance ccc_id=1215 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1216 span=0..908 register=R2_SACRAMENTAL
@provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL
@provenance ccc_id=1223 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1224 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1225 span=0..643 register=R2_SACRAMENTAL
@provenance ccc_id=1226 span=0..680 register=R2_SACRAMENTAL
@provenance ccc_id=1227 span=0..530 register=R2_SACRAMENTAL
@provenance ccc_id=1228 span=0..223 register=R2_SACRAMENTAL
@provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL
@provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL
@provenance ccc_id=1231 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1232 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL
@provenance ccc_id=1236 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1237 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1238 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL
@provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
@provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL
Foundational identity, Christological institution, water symbolism, initiation sequencing,
and liturgical celebration of Baptism (`CCC 1213..1245` `R2_SACRAMENTAL` paragraphs).
-/
structure BaptismOriginsAndRites where
  /-- @provenance ccc_id=1213 span=0..158 register=R2_SACRAMENTAL -/
  isBasisAndGatewayOfChristianLife : Prop
  /-- @provenance ccc_id=1213 span=0..158 register=R2_SACRAMENTAL -/
  isDoorToOtherSacraments : Prop
  /-- @provenance ccc_id=1213 span=159..402 register=R2_SACRAMENTAL -/
  baptismIsBirthIntoNewLife : Prop
  /-- @provenance ccc_id=1214 span=0..299 register=R2_SACRAMENTAL -/
  immersionSignifiesDeathBurialAndResurrectionWithChrist : Prop
  /-- @provenance ccc_id=1215 span=0..221 register=R2_SACRAMENTAL -/
  washingOfRegenerationRequiredForKingdom : Prop
  /-- @provenance ccc_id=1216 span=0..507 register=R2_SACRAMENTAL -/
  patristicTitlesIncludeEnlightenmentAndSeal : Prop
  /-- @provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL -/
  conferredOnThoseBringingNothingOfOwn : Prop
  /-- @provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL -/
  waterSymbolizesAspect : WaterSymbolismAspect → Prop
  /-- @provenance ccc_id=1223 span=0..170 register=R2_SACRAMENTAL -/
  christFulfilledPrefigurationsAtJordan : Prop
  /-- @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
  greatCommissionMakeDisciplesAllNations : Prop
  /-- @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
  greatCommissionBaptizeInTrinitarianName : Prop
  /-- @provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL -/
  greatCommissionTeachAllChristCommanded : Prop
  /-- @provenance ccc_id=1224 span=0..365 register=R2_SACRAMENTAL -/
  christKenoticJordanManifestedTrinity : Prop
  /-- @provenance ccc_id=1225 span=0..444 register=R2_SACRAMENTAL -/
  paschalCrossBloodAndWaterOpenedFountain : Prop
  /-- @provenance ccc_id=1226 span=0..680 register=R2_SACRAMENTAL -/
  pentecostCelebratedBaptismConnectedWithFaith : Prop
  /-- @provenance ccc_id=1227 span=0..530 register=R2_SACRAMENTAL -/
  paulineBathPurifiesJustifiesSanctifies : Prop
  /-- @provenance ccc_id=1228 span=0..223 register=R2_SACRAMENTAL -/
  wordBroughtToWaterBecomesSacrament : Prop
  /-- @provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL -/
  apostolicInitiationIncludesStage : InitiationStage → Prop
  /-- @provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL -/
  catechumenateHistoricalPreparatoryRites : Prop
  /-- @provenance ccc_id=1231 span=0..447 register=R2_SACRAMENTAL -/
  infantBaptismRequiresPostBaptismalCatechumenate : Prop
  /-- @provenance ccc_id=1232 span=0..496 register=R2_SACRAMENTAL -/
  vaticanIIRestoredAdultCatechumenateAndAdaptation : Prop
  /-- @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL -/
  initiationAccomplishedByTriad : ChristianInitiationSacrament → Prop
  /-- @provenance ccc_id=1233 span=220..563 register=R2_SACRAMENTAL -/
  riteSequencingDistinguished : EcclesialTradition → Bool → Prop
  /-- @provenance ccc_id=1234 span=0..310 register=R2_SACRAMENTAL -/
  ritesSignifyAndBringAboutGrace : Prop
  /-- @provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL -/
  thresholdSignOfCrossMarksOwnership : Prop
  /-- @provenance ccc_id=1236 span=0..294 register=R2_SACRAMENTAL -/
  wordProclamationElicitsFaithResponse : Prop
  /-- @provenance ccc_id=1237 span=0..362 register=R2_SACRAMENTAL -/
  preBaptismalExorcismRenunciationProfession : Prop
  /-- @provenance ccc_id=1238 span=0..285 register=R2_SACRAMENTAL -/
  baptismalWaterConsecratedByEpiclesis : Prop
  /-- @provenance ccc_id=1239 span=0..228 register=R2_SACRAMENTAL -/
  essentialRiteSignifiesDeathToSinAndTrinityEntry : Prop
  /-- @provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL -/
  essentialWaterValid : BaptismWaterMode → Prop
  /-- @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL -/
  essentialFormulaValid : EcclesialTradition → BaptismVerbalFormula → Prop
  /-- @provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL -/
  postBaptismalRiteObserved : BaptismalPostRite → Prop
  /-- @provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL -/
  confirmationConfirmsAndCompletesBaptismAnointing : Prop
  /-- @provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL -/
  neophyteChildOfGodEntitledToPrayOurFather : Prop
  /-- @provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL -/
  eucharistFeedsNewLifeWithBodyAndBlood : Prop
  /-- @provenance ccc_id=1245 span=0..137 register=R2_SACRAMENTAL -/
  solemnBlessingAndMothersBlessingConclude : Prop
  /-- @provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL -/
  basisAndNewLifeHold :
    isBasisAndGatewayOfChristianLife ∧ isDoorToOtherSacraments ∧
    baptismIsBirthIntoNewLife ∧ immersionSignifiesDeathBurialAndResurrectionWithChrist ∧
    washingOfRegenerationRequiredForKingdom ∧ patristicTitlesIncludeEnlightenmentAndSeal ∧
    conferredOnThoseBringingNothingOfOwn
  /-- @provenance ccc_id=1223 span=0..422 register=R2_SACRAMENTAL -/
  institutionAndGreatCommissionHold :
    christFulfilledPrefigurationsAtJordan ∧
    greatCommissionMakeDisciplesAllNations ∧
    greatCommissionBaptizeInTrinitarianName ∧
    greatCommissionTeachAllChristCommanded ∧
    christKenoticJordanManifestedTrinity ∧
    paschalCrossBloodAndWaterOpenedFountain ∧
    pentecostCelebratedBaptismConnectedWithFaith ∧
    paulineBathPurifiesJustifiesSanctifies ∧
    wordBroughtToWaterBecomesSacrament
  /-- @provenance ccc_id=1230 span=0..396 register=R2_SACRAMENTAL -/
  catechumenateAndCelebrationHold :
    catechumenateHistoricalPreparatoryRites ∧
    infantBaptismRequiresPostBaptismalCatechumenate ∧
    vaticanIIRestoredAdultCatechumenateAndAdaptation ∧
    ritesSignifyAndBringAboutGrace ∧
    thresholdSignOfCrossMarksOwnership ∧
    wordProclamationElicitsFaithResponse ∧
    preBaptismalExorcismRenunciationProfession ∧
    baptismalWaterConsecratedByEpiclesis ∧
    essentialRiteSignifiesDeathToSinAndTrinityEntry ∧
    confirmationConfirmsAndCompletesBaptismAnointing ∧
    neophyteChildOfGodEntitledToPrayOurFather ∧
    eucharistFeedsNewLifeWithBodyAndBlood ∧
    solemnBlessingAndMothersBlessingConclude
  /-- @provenance ccc_id=1220 span=0..209 register=R2_SACRAMENTAL -/
  waterAspectsComplete : ∀ a : WaterSymbolismAspect, waterSymbolizesAspect a
  /-- @provenance ccc_id=1229 span=0..415 register=R2_SACRAMENTAL -/
  initiationStagesComplete : ∀ s : InitiationStage, apostolicInitiationIncludesStage s
  /-- @provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL -/
  triadComplete : ∀ s : ChristianInitiationSacrament, initiationAccomplishedByTriad s
  /-- @provenance ccc_id=1233 span=220..563 register=R2_SACRAMENTAL -/
  sequencingRecorded :
    riteSequencingDistinguished .easternRite true ∧
    riteSequencingDistinguished .latinRite false
  /-- @provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL -/
  tripleWaterModesValid :
    essentialWaterValid .tripleImmersion ∧ essentialWaterValid .triplePouring
  /-- @provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL -/
  trinitarianFormulasValid :
    essentialFormulaValid .latinRite (.latinActive true) ∧
    essentialFormulaValid .easternRite .easternPassive ∧
    ∀ tr, ¬ essentialFormulaValid tr .nonTrinitarian
  /-- @provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL -/
  postRitesComplete : ∀ r : BaptismalPostRite, postBaptismalRiteObserved r

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL
@provenance ccc_id=1248 span=0..567 register=R2_SACRAMENTAL
@provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL
@provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
@provenance ccc_id=1251 span=0..137 register=R2_SACRAMENTAL
@provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
@provenance ccc_id=1253 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1254 span=0..341 register=R2_SACRAMENTAL
@provenance ccc_id=1255 span=0..413 register=R2_SACRAMENTAL
Recipient eligibility, catechumenal preparation, infant Baptism, and ecclesial faith
(`CCC 1246..1255`).
-/
structure BaptismEligibilityAndFormation (Person : Type) where
  /-- @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL -/
  isLivingPerson : Person → Prop
  /-- @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL -/
  isBaptized : Person → Prop
  /-- @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL -/
  isAbleToBeBaptized : Person → Prop
  /-- @provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL -/
  eligibilityRule : ∀ p, isAbleToBeBaptized p ↔ isLivingPerson p ∧ ¬ isBaptized p
  /-- @provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL -/
  adultCatechumenateDisposesForInitiation : Prop
  /-- @provenance ccc_id=1248 span=0..567 register=R2_SACRAMENTAL -/
  catechumenFormationInMysteryVirtuesCharity : Prop
  /-- @provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL -/
  isCatechumen : Person → Prop
  /-- @provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL -/
  communionStatus : Person → EcclesialCommunionStatus
  /-- @provenance ccc_id=1249 span=0..243 register=R2_SACRAMENTAL -/
  catechumenJoinedToChurch : ∀ p, isCatechumen p → ¬ isBaptized p →
    communionStatus p = .catechumenHouseholdUnion
  /-- @provenance ccc_id=1250 span=0..246 register=R2_SACRAMENTAL -/
  isChild : Person → Prop
  /-- @provenance ccc_id=1250 span=0..246 register=R2_SACRAMENTAL -/
  bornWithFallenNatureAndOriginalSin : Person → Prop
  /-- @provenance ccc_id=1250 span=0..246 register=R2_SACRAMENTAL -/
  needsRebirthForFreedomOfChildrenOfGod : Person → Prop
  /-- @provenance ccc_id=1250 span=0..246 register=R2_SACRAMENTAL -/
  childrenNeedBaptismForFreedom :
    ∀ p, isChild p → bornWithFallenNatureAndOriginalSin p →
      needsRebirthForFreedomOfChildrenOfGod p
  /-- @provenance ccc_id=1250 span=247..487 register=R2_SACRAMENTAL -/
  infantBaptismManifestsGratuitousGrace : Prop
  /-- @provenance ccc_id=1250 span=342..487 register=R2_SACRAMENTAL -/
  dutyNotToDenyOrDelayInfantBaptism : Prop
  /-- @provenance ccc_id=1251 span=0..137 register=R2_SACRAMENTAL -/
  accordsWithParentalNurturingRole : Prop
  /-- @provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL -/
  infantBaptismImmemorialTradition : Prop
  /-- @provenance ccc_id=1252 span=73..302 register=R2_SACRAMENTAL -/
  infantBaptismSecondCenturyWitnessAndPossibleApostolic : Prop
  /-- @provenance ccc_id=1253 span=0..159 register=R2_SACRAMENTAL -/
  believingRequiresCommunityFaithOfChurch : Prop
  /-- @provenance ccc_id=1253 span=160..268 register=R2_SACRAMENTAL -/
  faithRequiredIsBeginningNotMature : Prop
  /-- @provenance ccc_id=1254 span=0..341 register=R2_SACRAMENTAL -/
  faithMustGrowAfterBaptismAndEasterVigilRenewal : Prop
  /-- @provenance ccc_id=1255 span=0..413 register=R2_SACRAMENTAL -/
  parentsGodparentsOfficiumAndCommunitySafeguardGrace : Prop
  /--
  @provenance ccc_id=1247 span=0..353 register=R2_SACRAMENTAL
  @provenance ccc_id=1250 span=247..487 register=R2_SACRAMENTAL
  @provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
  @provenance ccc_id=1253 span=0..371 register=R2_SACRAMENTAL
  @provenance ccc_id=1254 span=0..341 register=R2_SACRAMENTAL
  @provenance ccc_id=1255 span=0..413 register=R2_SACRAMENTAL
  -/
  formationAndInfantDoctrineHold :
    adultCatechumenateDisposesForInitiation ∧
    catechumenFormationInMysteryVirtuesCharity ∧
    infantBaptismManifestsGratuitousGrace ∧
    dutyNotToDenyOrDelayInfantBaptism ∧
    accordsWithParentalNurturingRole ∧
    infantBaptismImmemorialTradition ∧
    infantBaptismSecondCenturyWitnessAndPossibleApostolic ∧
    believingRequiresCommunityFaithOfChurch ∧
    faithRequiredIsBeginningNotMature ∧
    faithMustGrowAfterBaptismAndEasterVigilRenewal ∧
    parentsGodparentsOfficiumAndCommunitySafeguardGrace

/--
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
Ministers, Church intention, necessity dialectic, extraordinary channels, and
unbaptized children (`CCC 1256..1261`).
-/
structure BaptismMinistersAndSalvation (Person : Type) where
  /-- @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
  isOrdinaryMinister : EcclesialTradition → MinisterialRole → Prop
  /-- @provenance ccc_id=1256 span=0..102 register=R2_SACRAMENTAL -/
  ordinaryMinisterSpec :
    isOrdinaryMinister .latinRite .bishop ∧
    isOrdinaryMinister .latinRite .priest ∧
    isOrdinaryMinister .latinRite .deacon ∧
    isOrdinaryMinister .easternRite .bishop ∧
    isOrdinaryMinister .easternRite .priest
  /-- @provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL -/
  emergencyValidlyBaptizes :
    MinisterialRole → BaptismWaterMode → BaptismVerbalFormula → MinisterialIntention → Prop
  /-- @provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL -/
  emergencyRuleAnyPerson :
    ∀ (ministerRole : MinisterialRole) (waterMode : BaptismWaterMode)
      (formula : BaptismVerbalFormula) (intent : MinisterialIntention),
      waterMode.isTripleEssentialMode = true →
      formula.isTrinitarian = true →
      intent.isSufficient = true →
      emergencyValidlyBaptizes ministerRole waterMode formula intent
  /-- @provenance ccc_id=1256 span=328..456 register=R2_SACRAMENTAL -/
  groundedInUniversalSavingWillAndNecessity : Prop
  /-- @provenance ccc_id=1257 span=0..302 register=R2_SACRAMENTAL -/
  gospelProclaimedAndCouldAsk : Person → Prop
  /-- @provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL -/
  canBeSaved : Person → Prop
  /-- @provenance ccc_id=1257 span=0..65 register=R2_SACRAMENTAL -/
  lordAffirmsBaptismNecessaryForSalvation : Prop
  /-- @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL -/
  necessaryForOrdinarySalvation : Person → Prop
  /-- @provenance ccc_id=1257 span=156..302 register=R2_SACRAMENTAL -/
  ordinaryNecessityWhenGospelProclaimed :
    ∀ p, gospelProclaimedAndCouldAsk p → necessaryForOrdinarySalvation p
  /-- @provenance ccc_id=1257 span=303..661 register=R2_SACRAMENTAL -/
  churchKnowsNoOtherAssuredOrdinaryMeans : Prop
  /-- @provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL -/
  godBoundSalvationToBaptismYetNotBoundBySacraments : Prop
  /-- @provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL -/
  sufferedDeathForFaithUnbaptized : Person → Prop
  /-- @provenance ccc_id=1258 span=182..295 register=R2_SACRAMENTAL -/
  receivesFruitsOfBaptismWithoutSacrament : Person → Prop
  /-- @provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL -/
  baptismOfBloodConfersFruits :
    ∀ p, sufferedDeathForFaithUnbaptized p → receivesFruitsOfBaptismWithoutSacrament p
  /-- @provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL -/
  diedCatechumenWithExplicitDesireRepentanceCharity : Person → Prop
  /-- @provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL -/
  explicitDesireAssuresSalvation :
    ∀ p, diedCatechumenWithExplicitDesireRepentanceCharity p → canBeSaved p
  /-- @provenance ccc_id=1260 span=0..419 register=R2_SACRAMENTAL -/
  spiritOffersPaschalPossibilityToAll : Prop
  /-- @provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL -/
  ignorantOfGospelAndChurchSeeksTruthDoesGodWill : Person → Prop
  /-- @provenance ccc_id=1260 span=420..527 register=R2_SACRAMENTAL -/
  implicitDesireCanBeSaved :
    ∀ p, ignorantOfGospelAndChurchSeeksTruthDoesGodWill p → canBeSaved p
  /-- @provenance ccc_id=1261 span=0..147 register=R2_SACRAMENTAL -/
  childDiedWithoutBaptism : Person → Prop
  /-- @provenance ccc_id=1261 span=0..147 register=R2_SACRAMENTAL -/
  entrustedToMercyInFuneralRites : Person → Prop
  /-- @provenance ccc_id=1261 span=148..428 register=R2_SACRAMENTAL -/
  hopedWayOfSalvationByDivineMercy : Person → Prop
  /-- @provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL -/
  deceasedChildMercyAndHope :
    ∀ p, childDiedWithoutBaptism p →
      entrustedToMercyInFuneralRites p ∧ hopedWayOfSalvationByDivineMercy p
  /-- @provenance ccc_id=1261 span=429..551 register=R2_SACRAMENTAL -/
  urgentCallNotToHinderInfantBaptism : Prop
  /--
  @provenance ccc_id=1256 span=328..456 register=R2_SACRAMENTAL
  @provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL
  @provenance ccc_id=1260 span=0..419 register=R2_SACRAMENTAL
  @provenance ccc_id=1261 span=429..551 register=R2_SACRAMENTAL
  -/
  necessityAndMercyPrinciplesHold :
    groundedInUniversalSavingWillAndNecessity ∧
    lordAffirmsBaptismNecessaryForSalvation ∧
    churchKnowsNoOtherAssuredOrdinaryMeans ∧
    godBoundSalvationToBaptismYetNotBoundBySacraments ∧
    spiritOffersPaschalPossibilityToAll ∧
    urgentCallNotToHinderInfantBaptism

/--
@provenance ccc_id=1262 span=0..289 register=R2_SACRAMENTAL
@provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL
@provenance ccc_id=1264 span=0..526 register=R2_SACRAMENTAL
@provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1268 span=0..445 register=R2_SACRAMENTAL
@provenance ccc_id=1269 span=0..558 register=R2_SACRAMENTAL
@provenance ccc_id=1270 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Grace, purification, justification, ecclesial incorporation, common priesthood,
ecumenical bond, indelible character, and eschatological seal (`CCC 1262..1274`).
-/
structure BaptismalGraceAndCharacter
    (Person : Type)
    (isBaptized : Person → Prop)
    (communionStatus : Person → EcclesialCommunionStatus) where
  /-- @provenance ccc_id=1262 span=0..289 register=R2_SACRAMENTAL -/
  purificationFromSinAndSpiritRebirth : Person → Prop
  /-- @provenance ccc_id=1262 span=0..289 register=R2_SACRAMENTAL -/
  baptizedPrincipalEffects : ∀ p, isBaptized p → purificationFromSinAndSpiritRebirth p
  /-- @provenance ccc_id=1263 span=0..104 register=R2_SACRAMENTAL -/
  forgivenOriginalAndAllPersonalSinsAndPunishment : Person → Prop
  /-- @provenance ccc_id=1263 span=105..317 register=R2_SACRAMENTAL -/
  nothingRemainsImpedingKingdomEntry : Person → Prop
  /-- @provenance ccc_id=1264 span=0..526 register=R2_SACRAMENTAL -/
  temporalConsequencesAndConcupiscenceRemainForCombat : Person → Prop
  /-- @provenance ccc_id=1264 span=0..526 register=R2_SACRAMENTAL -/
  concupiscenceHarmlessWithoutConsentByGrace : Person → Prop
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  isNewCreature : Person → Prop
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  isAdoptedSonOfGod : Person → Prop
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  isPartakerOfDivineNature : Person → Prop
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  isMemberOfChristAndCoHeir : Person → Prop
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  isTempleOfHolySpirit : Person → Prop
  /-- @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
  hasSanctifyingGraceOrganism : Person → SupernaturalLife → Prop
  /-- @provenance ccc_id=1266 span=0..456 register=R2_SACRAMENTAL -/
  sanctifyingGraceEnablesVirtuesAndGifts :
    ∀ p s, hasSanctifyingGraceOrganism p s → s.isActive = true ∧ s.faith = true ∧ s.hope = true
  /-- @provenance ccc_id=1267 span=0..135 register=R2_SACRAMENTAL -/
  isMemberOfBodyOfChrist : Person → Prop
  /-- @provenance ccc_id=1267 span=63..135 register=R2_SACRAMENTAL -/
  isIncorporatedIntoChurch : Person → Prop
  /-- @provenance ccc_id=1267 span=136..356 register=R2_SACRAMENTAL -/
  onePeopleTranscendingNaturalLimits : Prop
  /-- @provenance ccc_id=1268 span=0..445 register=R2_SACRAMENTAL -/
  sharesCommonPriesthoodPriestlyPropheticRoyal : Person → Prop
  /-- @provenance ccc_id=1269 span=0..558 register=R2_SACRAMENTAL -/
  hasEcclesialDutiesAndSacramentalRights : Person → Prop
  /-- @provenance ccc_id=1270 span=0..199 register=R2_SACRAMENTAL -/
  mustProfessFaithAndJoinMission : Person → Prop
  /-- @provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL -/
  ecumenicalSacramentalBondOfUnity :
    ∀ p, isBaptized p →
      communionStatus p = .fullCatholicCommunion ∨
      communionStatus p = .imperfectBaptismalCommunion
  /-- @provenance ccc_id=1272 span=0..183 register=R2_SACRAMENTAL -/
  hasIndelibleBaptismalCharacter : Person → Prop
  /-- @provenance ccc_id=1272 span=184..278 register=R2_SACRAMENTAL -/
  noSinErasesCharacterDespiteBlockingFruit : Person → Prop
  /-- @provenance ccc_id=1272 span=279..326 register=R2_SACRAMENTAL -/
  cannotBeRepeated : Person → Prop
  /-- @provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL -/
  characterConsecratesForWorshipAndCharity : Person → Prop
  /-- @provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL -/
  eschatologicalSealForResurrectionHope : Person → Prop
  /-- @provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL -/
  baptizedSinRemission :
    ∀ p, isBaptized p →
      forgivenOriginalAndAllPersonalSinsAndPunishment p ∧
      nothingRemainsImpedingKingdomEntry p
  /-- @provenance ccc_id=1264 span=0..526 register=R2_SACRAMENTAL -/
  baptizedConcupiscenceLaw :
    ∀ p, isBaptized p →
      temporalConsequencesAndConcupiscenceRemainForCombat p ∧
      concupiscenceHarmlessWithoutConsentByGrace p
  /-- @provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL -/
  baptizedFilialAndTempleStatus :
    ∀ p, isBaptized p →
      isNewCreature p ∧ isAdoptedSonOfGod p ∧ isPartakerOfDivineNature p ∧
      isMemberOfChristAndCoHeir p ∧ isTempleOfHolySpirit p
  /--
  @provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
  @provenance ccc_id=1268 span=0..445 register=R2_SACRAMENTAL
  @provenance ccc_id=1269 span=0..558 register=R2_SACRAMENTAL
  @provenance ccc_id=1270 span=0..199 register=R2_SACRAMENTAL
  -/
  baptizedEcclesialIncorporation :
    ∀ p, isBaptized p →
      isMemberOfBodyOfChrist p ∧ isIncorporatedIntoChurch p ∧
      onePeopleTranscendingNaturalLimits ∧
      sharesCommonPriesthoodPriestlyPropheticRoyal p ∧
      hasEcclesialDutiesAndSacramentalRights p ∧
      mustProfessFaithAndJoinMission p
  /--
  @provenance ccc_id=1272 span=0..326 register=R2_SACRAMENTAL
  @provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL
  @provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
  -/
  baptizedCharacterEffects :
    ∀ p, isBaptized p →
      hasIndelibleBaptismalCharacter p ∧
      noSinErasesCharacterDespiteBlockingFruit p ∧
      cannotBeRepeated p ∧
      characterConsecratesForWorshipAndCharity p ∧
      eschatologicalSealForResurrectionHope p

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Complete formal doctrinal structure for the body paragraphs of `P2_07_SacramentOfBaptism`
(`CCC 1213..1274`, `R2_SACRAMENTAL`).
-/
structure BaptismDoctrineSystem where
  Person : Type
  origins : BaptismOriginsAndRites
  eligibility : BaptismEligibilityAndFormation Person
  salvation : BaptismMinistersAndSalvation Person
  grace : BaptismalGraceAndCharacter Person eligibility.isBaptized eligibility.communionStatus

/-! ## Section 4: Deductive Coherence & Dialectical Theorems (`CCC 1246, 1257..1260, 1271..1272`) -/

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=279..326 register=R2_SACRAMENTAL
Any baptized person is both canonically ineligible for re-baptism (`1246`) and
bound by non-repeatability (`1272`).
-/
theorem baptized_person_ineligible_and_nonrepeatable
    (B : BaptismDoctrineSystem) {p : B.Person}
    (hbap : B.eligibility.isBaptized p) :
    ¬ B.eligibility.isAbleToBeBaptized p ∧ B.grace.cannotBeRepeated p := by
  refine ⟨?_, (B.grace.baptizedCharacterEffects p hbap).2.2.1⟩
  intro hable
  have hcond := (B.eligibility.eligibilityRule p).mp hable
  exact hcond.2 hbap

/--
@provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
Anti-rigorism theorem (`CCC 1257..1260`): an unqualified biconditional claiming that
only sacramentally baptized persons can be saved (`∀ p, canBeSaved p → isBaptized p`)
is refuted whenever any unbaptized catechumen with explicit desire (`1259`) or
unbaptized sincere truth-seeker (`1260`) exists.
-/
theorem unqualified_water_necessity_conflicts_with_extraordinary_salvation
    (B : BaptismDoctrineSystem) {p : B.Person}
    (hunbap : ¬ B.eligibility.isBaptized p)
    (hextr : B.salvation.diedCatechumenWithExplicitDesireRepentanceCharity p ∨
             B.salvation.ignorantOfGospelAndChurchSeeksTruthDoesGodWill p) :
    ¬ (∀ q : B.Person, B.salvation.canBeSaved q → B.eligibility.isBaptized q) := by
  intro huniv
  have hsaved : B.salvation.canBeSaved p := by
    rcases hextr with hcat | hseek
    · exact B.salvation.explicitDesireAssuresSalvation p hcat
    · exact B.salvation.implicitDesireCanBeSaved p hseek
  exact hunbap (huniv p hsaved)

/--
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=0..326 register=R2_SACRAMENTAL
Any baptized person holds either full or imperfect sacramental communion with the
Catholic Church (`1271`), carries the unerasable character (`1272`), and shares the
common priesthood (`1268`).
-/
theorem baptized_ecclesial_unity_and_indelibility
    (B : BaptismDoctrineSystem) {p : B.Person}
    (hbap : B.eligibility.isBaptized p) :
    (B.eligibility.communionStatus p = .fullCatholicCommunion ∨
     B.eligibility.communionStatus p = .imperfectBaptismalCommunion) ∧
    B.grace.noSinErasesCharacterDespiteBlockingFruit p ∧
    B.grace.sharesCommonPriesthoodPriestlyPropheticRoyal p := by
  refine ⟨B.grace.ecumenicalSacramentalBondOfUnity p hbap, ?_, ?_⟩
  · exact (B.grace.baptizedCharacterEffects p hbap).2.1
  · exact (B.grace.baptizedEcclesialIncorporation p hbap).2.2.2.1

/-! ## Section 5: *In Brief* Target Predicates (`CCC 1275..1284`) & Explicit Bridge Entailments -/

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
Formal proposition of *In Brief* `CCC 1275`: Christian initiation is accomplished by
Baptism (beginning of new life), Confirmation (its strengthening), and the Eucharist
(nourishing with Christ's Body and Blood for transformation in Christ).
-/
def InBrief1275
    (B : BaptismDoctrineSystem)
    (confirmationStrengthensNewLife : Prop)
    (eucharistTransformsInChrist : Prop) : Prop :=
  (∀ s : ChristianInitiationSacrament, B.origins.initiationAccomplishedByTriad s) ∧
  B.origins.baptismIsBirthIntoNewLife ∧
  confirmationStrengthensNewLife ∧
  B.origins.eucharistFeedsNewLifeWithBodyAndBlood ∧
  eucharistTransformsInChrist

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1213 span=159..402 register=R2_SACRAMENTAL
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
Entailment of `CCC 1275` from `1213..1274` together with explicit external bridges
from `CCC 1212` (Confirmation as strengthening of new life and Eucharistic nourishment
effecting transformation in Christ).
-/
theorem entails_1275
    (B : BaptismDoctrineSystem)
    (confirmationStrengthensNewLife : Prop)
    (eucharistTransformsInChrist : Prop)
    (h1212_confStrengthens :
      B.origins.confirmationConfirmsAndCompletesBaptismAnointing → confirmationStrengthensNewLife)
    (h1212_euchTransforms :
      B.origins.eucharistFeedsNewLifeWithBodyAndBlood → eucharistTransformsInChrist) :
    InBrief1275 B confirmationStrengthensNewLife eucharistTransformsInChrist := by
  refine ⟨B.origins.triadComplete,
          B.origins.basisAndNewLifeHold.2.2.1,
          h1212_confStrengthens B.origins.catechumenateAndCelebrationHold.2.2.2.2.2.2.2.2.2.1,
          B.origins.catechumenateAndCelebrationHold.2.2.2.2.2.2.2.2.2.2.2.1,
          h1212_euchTransforms B.origins.catechumenateAndCelebrationHold.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
Formal proposition of *In Brief* `CCC 1276`: the Great Commission (`Mt 28:19-20`)
to make disciples of all nations, baptizing in the Trinitarian name and teaching all
Christ commanded.
-/
def InBrief1276 (B : BaptismDoctrineSystem) : Prop :=
  B.origins.greatCommissionMakeDisciplesAllNations ∧
  B.origins.greatCommissionBaptizeInTrinitarianName ∧
  B.origins.greatCommissionTeachAllChristCommanded

/--
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL
Direct entailment of `CCC 1276` from `CCC 1223` with zero external bridge premises.
-/
theorem entails_1276 (B : BaptismDoctrineSystem) : InBrief1276 B := by
  have h := B.origins.institutionAndGreatCommissionHold
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1277`: Baptism initiates new Christian life;
by divine mandate it is salvifically necessary, alongside ecclesial necessity entered
through the baptismal gate.
-/
def InBrief1277
    (B : BaptismDoctrineSystem)
    (churchHerselfNecessaryForSalvation : Prop) : Prop :=
  B.origins.baptismIsBirthIntoNewLife ∧
  B.salvation.lordAffirmsBaptismNecessaryForSalvation ∧
  churchHerselfNecessaryForSalvation ∧
  (∀ p : B.Person, B.eligibility.isBaptized p → B.grace.isIncorporatedIntoChurch p)

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1213 span=159..402 register=R2_SACRAMENTAL
@provenance ccc_id=1257 span=0..302 register=R2_SACRAMENTAL
@provenance ccc_id=1267 span=63..135 register=R2_SACRAMENTAL
Entailment of `CCC 1277` exposing the external bridge `CCC 846` (necessity of the Church
herself for salvation, cited only by margin cross-reference in `CCC 1257`).
-/
theorem entails_1277
    (B : BaptismDoctrineSystem)
    (churchHerselfNecessaryForSalvation : Prop)
    (h846_churchNecessity : churchHerselfNecessaryForSalvation) :
    InBrief1277 B churchHerselfNecessaryForSalvation := by
  refine ⟨B.origins.basisAndNewLifeHold.2.2.1,
          B.salvation.necessityAndMercyPrinciplesHold.2.1,
          h846_churchNecessity,
          ?_⟩
  intro p hbap
  exact (B.grace.baptizedEcclesialIncorporation p hbap).2.1

/--
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1278`: essential baptismal rite combines water
immersion or pouring with Trinitarian invocation.
-/
def InBrief1278 (B : BaptismDoctrineSystem) : Prop :=
  B.origins.essentialRiteSignifiesDeathToSinAndTrinityEntry ∧
  B.origins.essentialWaterValid .tripleImmersion ∧
  B.origins.essentialWaterValid .triplePouring ∧
  B.origins.essentialFormulaValid .latinRite (.latinActive true) ∧
  B.origins.essentialFormulaValid .easternRite .easternPassive

/--
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
Direct entailment of `CCC 1278` from `CCC 1239..1240` with zero external bridge premises.
-/
theorem entails_1278 (B : BaptismDoctrineSystem) : InBrief1278 B := by
  refine ⟨B.origins.catechumenateAndCelebrationHold.2.2.2.2.2.2.2.2.1,
          B.origins.tripleWaterModesValid.1,
          B.origins.tripleWaterModesValid.2,
          B.origins.trinitarianFormulasValid.1,
          B.origins.trinitarianFormulasValid.2.1⟩

/--
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
Formal proposition of *In Brief* `CCC 1279`: fruit of Baptism includes forgiveness of
original and personal sins, birth into new life as adoptive son of the Father, member of
Christ, temple of the Holy Spirit, incorporation into the Church (Body of Christ), and
sharing in Christ's priesthood.
-/
def InBrief1279
    (B : BaptismDoctrineSystem)
    (adoptedSonOfFather : B.Person → Prop) : Prop :=
  B.origins.baptismIsBirthIntoNewLife ∧
  ∀ p : B.Person, B.eligibility.isBaptized p →
    B.grace.forgivenOriginalAndAllPersonalSinsAndPunishment p ∧
    adoptedSonOfFather p ∧
    B.grace.isMemberOfChristAndCoHeir p ∧
    B.grace.isTempleOfHolySpirit p ∧
    B.grace.isIncorporatedIntoChurch p ∧
    B.grace.isMemberOfBodyOfChrist p ∧
    B.grace.sharesCommonPriesthoodPriestlyPropheticRoyal p

/--
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL
@provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1268 span=0..445 register=R2_SACRAMENTAL
Entailment of `CCC 1279` exposing the filiation-to-Father bridge (`1265` "son of God" to
`1279` "son of the Father", cf. `1243`) and the `ipso facto` ecclesial-Body identity bridge
(`1265`/`1267`, cf. `CCC 782`).
-/
theorem entails_1279
    (B : BaptismDoctrineSystem)
    (adoptedSonOfFather : B.Person → Prop)
    (h1265_sonOfFather :
      ∀ p : B.Person, B.grace.isAdoptedSonOfGod p → adoptedSonOfFather p)
    (h782_memberImpliesBodyAndChurch :
      ∀ p : B.Person, B.grace.isMemberOfChristAndCoHeir p →
        B.grace.isIncorporatedIntoChurch p ∧ B.grace.isMemberOfBodyOfChrist p) :
    InBrief1279 B adoptedSonOfFather := by
  refine ⟨B.origins.basisAndNewLifeHold.2.2.1, ?_⟩
  intro p hbap
  have hsin := (B.grace.baptizedSinRemission p hbap).1
  have hfil := B.grace.baptizedFilialAndTempleStatus p hbap
  have hecc := B.grace.baptizedEcclesialIncorporation p hbap
  have hbody := h782_memberImpliesBodyAndChurch p hfil.2.2.2.1
  exact ⟨hsin, h1265_sonOfFather p hfil.2.1, hfil.2.2.2.1, hfil.2.2.2.2,
    hbody.1, hbody.2, hecc.2.2.2.1⟩

/--
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1280`: Baptism stamps the soul with an
unerasable spiritual character consecrating for worship and grounding non-repeatability.
-/
def InBrief1280
    (B : BaptismDoctrineSystem)
    (characterInheresInSoul : B.Person → Prop) : Prop :=
  ∀ p : B.Person, B.eligibility.isBaptized p →
    B.grace.hasIndelibleBaptismalCharacter p ∧
    characterInheresInSoul p ∧
    B.grace.characterConsecratesForWorshipAndCharity p ∧
    (B.grace.hasIndelibleBaptismalCharacter p → B.grace.cannotBeRepeated p)

/--
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL
Entailment of `CCC 1280` explicitly surfacing two unstated premises absent from `1213..1274`:
(1) that the baptismal character inheres in the soul (`soul` never appears in `1213..1274`),
and (2) the causal dependence (`because of the character`, cf. `DS 1609`, `CCC 1121`)
grounding non-repeatability in the character rather than merely asserting both side by side.
-/
theorem entails_1280
    (B : BaptismDoctrineSystem)
    (characterInheresInSoul : B.Person → Prop)
    (h_soulInherence :
      ∀ p : B.Person, B.grace.hasIndelibleBaptismalCharacter p → characterInheresInSoul p)
    (h_characterCausesNonRepeatability :
      ∀ p : B.Person, B.grace.hasIndelibleBaptismalCharacter p → B.grace.cannotBeRepeated p) :
    InBrief1280 B characterInheresInSoul := by
  intro p hbap
  have hch := B.grace.baptizedCharacterEffects p hbap
  exact ⟨hch.1, h_soulInherence p hch.1, hch.2.2.2.1, h_characterCausesNonRepeatability p⟩

/--
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1281`: unbaptized martyrs, catechumens meeting
`1259` criteria, and sincere grace-moved seekers ignorant of the Church can attain salvation.
-/
def InBrief1281
    (B : BaptismDoctrineSystem)
    (graceInspiredSincereSeeker : B.Person → Prop) : Prop :=
  (∀ p : B.Person, B.salvation.sufferedDeathForFaithUnbaptized p → B.salvation.canBeSaved p) ∧
  (∀ p : B.Person, B.eligibility.isCatechumen p →
    B.salvation.diedCatechumenWithExplicitDesireRepentanceCharity p → B.salvation.canBeSaved p) ∧
  (∀ p : B.Person, graceInspiredSincereSeeker p → B.salvation.canBeSaved p)

/--
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
Entailment of `CCC 1281` exposing the explicit bridge from `1258`'s "fruits of Baptism"
to salvation (`canBeSaved`) and the `LG 16` phrasing bridge aligning `1260` truth-seekers
with grace-inspired sincere God-seekers.
-/
theorem entails_1281
    (B : BaptismDoctrineSystem)
    (graceInspiredSincereSeeker : B.Person → Prop)
    (h1258_fruitsImplySalvation :
      ∀ p : B.Person, B.salvation.receivesFruitsOfBaptismWithoutSacrament p →
        B.salvation.canBeSaved p)
    (h_LG16_seekerBridge :
      ∀ p : B.Person, graceInspiredSincereSeeker p →
        B.salvation.ignorantOfGospelAndChurchSeeksTruthDoesGodWill p) :
    InBrief1281 B graceInspiredSincereSeeker := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hmartyr
    exact h1258_fruitsImplySalvation p (B.salvation.baptismOfBloodConfersFruits p hmartyr)
  · intro p _ hcat
    exact B.salvation.explicitDesireAssuresSalvation p hcat
  · intro p hseek
    exact B.salvation.implicitDesireCanBeSaved p (h_LG16_seekerBridge p hseek)

/--
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1282`: infant Baptism reflects earliest ecclesial
practice as an unmerited divine gift mediated by ecclesial faith toward true freedom.
-/
def InBrief1282
    (B : BaptismDoctrineSystem)
    (sinceEarliestTimesAdministeredToChildren : Prop)
    (doesNotPresupposeHumanMerit : Prop)
    (childrenBaptizedInFaithOfChurch : B.Person → Prop) : Prop :=
  sinceEarliestTimesAdministeredToChildren ∧
  doesNotPresupposeHumanMerit ∧
  (∀ p : B.Person, B.eligibility.isChild p → B.eligibility.isBaptized p →
    childrenBaptizedInFaithOfChurch p) ∧
  (∀ p : B.Person, B.eligibility.isChild p →
    B.eligibility.bornWithFallenNatureAndOriginalSin p →
    B.eligibility.needsRebirthForFreedomOfChildrenOfGod p)

/--
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
@provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL
@provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
@provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
@provenance ccc_id=1253 span=0..371 register=R2_SACRAMENTAL
Entailment of `CCC 1282` explicitly exposing: (1) `1252` immemorial/2nd-century
tradition bridging to earliest-practice summary, (2) `1216`/`1250` gratuitousness
bridging to absence of prior human merit (cf. `CCC 1996`), and (3) `1253` ecclesial
faith and godparent proxy bridging to infant Baptism within ecclesial faith.
-/
theorem entails_1282
    (B : BaptismDoctrineSystem)
    (sinceEarliestTimesAdministeredToChildren : Prop)
    (doesNotPresupposeHumanMerit : Prop)
    (childrenBaptizedInFaithOfChurch : B.Person → Prop)
    (h1252_earliestTimes :
      B.eligibility.infantBaptismImmemorialTradition →
      B.eligibility.infantBaptismSecondCenturyWitnessAndPossibleApostolic →
      sinceEarliestTimesAdministeredToChildren)
    (h1996_noHumanMerit :
      B.origins.conferredOnThoseBringingNothingOfOwn →
      B.eligibility.infantBaptismManifestsGratuitousGrace →
      doesNotPresupposeHumanMerit)
    (h1253_faithOfChurchProxy :
      B.eligibility.believingRequiresCommunityFaithOfChurch →
      ∀ p : B.Person, B.eligibility.isChild p → B.eligibility.isBaptized p →
        childrenBaptizedInFaithOfChurch p) :
    InBrief1282 B sinceEarliestTimesAdministeredToChildren
      doesNotPresupposeHumanMerit childrenBaptizedInFaithOfChurch := by
  have hf := B.eligibility.formationAndInfantDoctrineHold
  refine ⟨h1252_earliestTimes hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1,
          h1996_noHumanMerit B.origins.basisAndNewLifeHold.2.2.2.2.2.2 hf.2.2.1,
          h1253_faithOfChurchProxy hf.2.2.2.2.2.2.2.1,
          B.eligibility.childrenNeedBaptismForFreedom⟩

/--
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1283`: for unbaptized deceased children, liturgical
practice invites trust in divine mercy and intercessory prayer for their salvation.
-/
def InBrief1283
    (B : BaptismDoctrineSystem)
    (liturgyInvitesPrayerForTheirSalvation : B.Person → Prop) : Prop :=
  ∀ p : B.Person, B.salvation.childDiedWithoutBaptism p →
    B.salvation.entrustedToMercyInFuneralRites p ∧
    B.salvation.hopedWayOfSalvationByDivineMercy p ∧
    liturgyInvitesPrayerForTheirSalvation p

/--
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..428 register=R2_SACRAMENTAL
Entailment of `CCC 1283` surfacing the bridge from `1261`'s liturgical entrustment and
salvation hope to `1283`'s explicit invitation to intercede in prayer.
-/
theorem entails_1283
    (B : BaptismDoctrineSystem)
    (liturgyInvitesPrayerForTheirSalvation : B.Person → Prop)
    (h1261_prayerBridge :
      ∀ p : B.Person,
        B.salvation.entrustedToMercyInFuneralRites p →
        B.salvation.hopedWayOfSalvationByDivineMercy p →
        liturgyInvitesPrayerForTheirSalvation p) :
    InBrief1283 B liturgyInvitesPrayerForTheirSalvation := by
  intro p hchild
  have hm := B.salvation.deceasedChildMercyAndHope p hchild
  exact ⟨hm.1, hm.2, h1261_prayerBridge p hm.1 hm.2⟩

/--
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Formal proposition for *In Brief* `CCC 1284`: emergency necessity permits any minister
holding ecclesial intention to baptize via water pouring and Latin Trinitarian speech.
-/
def InBrief1284
    (B : BaptismDoctrineSystem)
    (emergencyGeneralPouringValid : MinisterialRole → MinisterialIntention → Prop) : Prop :=
  ∀ (r : MinisterialRole) (intent : MinisterialIntention),
    intent.isSufficient = true →
    B.salvation.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent ∧
    emergencyGeneralPouringValid r intent

/--
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..250 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
Entailment of `CCC 1284`: triple pouring with named Latin Trinitarian formula follows
directly from `1239, 1240, 1256`, while unqualified pouring count (`generalPouring`) and
omitted candidate name (`latinActive false`) are exposed explicitly as a bridge hypothesis.
-/
theorem entails_1284
    (B : BaptismDoctrineSystem)
    (emergencyGeneralPouringValid : MinisterialRole → MinisterialIntention → Prop)
    (h1239_emergencySimplification :
      ∀ (r : MinisterialRole) (intent : MinisterialIntention),
        intent.isSufficient = true →
        B.salvation.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent →
        emergencyGeneralPouringValid r intent) :
    InBrief1284 B emergencyGeneralPouringValid := by
  intro r intent hint
  have htriple : B.salvation.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent :=
    B.salvation.emergencyRuleAnyPerson r .triplePouring (.latinActive true) intent rfl rfl hint
  exact ⟨htriple, h1239_emergencySimplification r intent hint htriple⟩

/-! ## Section 6: Constructive Non-Trivial Model Witness (`|Person| = 9 > 1`) -/

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
Concrete 9-element person domain witnessing the joint satisfiability and non-degeneracy
of `BaptismDoctrineSystem` across adult/infant baptized Catholics, separated validly-baptized
Christians, living catechumens, unbaptized martyrs, deceased catechumens, sincere
non-Gospel seekers, and deceased unbaptized children.
-/
inductive WitnessBaptismPerson where
  | catholicAdultBaptized
  | separatedBaptizedChristian
  | catholicInfantBaptized
  | livingCatechumen
  | unbaptizedInfantLiving
  | unbaptizedMartyr
  | deceasedCatechumenWithDesire
  | sincereNonGospelSeeker
  | deceasedUnbaptizedChild
  deriving DecidableEq, Repr, BEq

private def witnessIsBaptized : WitnessBaptismPerson → Prop
  | .catholicAdultBaptized => True
  | .separatedBaptizedChristian => True
  | .catholicInfantBaptized => True
  | _ => False

private def witnessIsLiving : WitnessBaptismPerson → Prop
  | .catholicAdultBaptized => True
  | .separatedBaptizedChristian => True
  | .catholicInfantBaptized => True
  | .livingCatechumen => True
  | .unbaptizedInfantLiving => True
  | _ => False

private def witnessCommunion : WitnessBaptismPerson → EcclesialCommunionStatus
  | .catholicAdultBaptized => .fullCatholicCommunion
  | .catholicInfantBaptized => .fullCatholicCommunion
  | .separatedBaptizedChristian => .imperfectBaptismalCommunion
  | .livingCatechumen => .catechumenHouseholdUnion
  | _ => .outsideVisibleCommunion

private def witnessSupernaturalLife : SupernaturalLife :=
  { grace :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Inhabited constructive model witness of `BaptismDoctrineSystem` over `WitnessBaptismPerson`.
-/
def canonicalBaptismModel : BaptismDoctrineSystem where
  Person := WitnessBaptismPerson
  origins :=
    { isBasisAndGatewayOfChristianLife := True
      isDoorToOtherSacraments := True
      baptismIsBirthIntoNewLife := True
      immersionSignifiesDeathBurialAndResurrectionWithChrist := True
      washingOfRegenerationRequiredForKingdom := True
      patristicTitlesIncludeEnlightenmentAndSeal := True
      conferredOnThoseBringingNothingOfOwn := True
      waterSymbolizesAspect := fun _ => True
      christFulfilledPrefigurationsAtJordan := True
      greatCommissionMakeDisciplesAllNations := True
      greatCommissionBaptizeInTrinitarianName := True
      greatCommissionTeachAllChristCommanded := True
      christKenoticJordanManifestedTrinity := True
      paschalCrossBloodAndWaterOpenedFountain := True
      pentecostCelebratedBaptismConnectedWithFaith := True
      paulineBathPurifiesJustifiesSanctifies := True
      wordBroughtToWaterBecomesSacrament := True
      apostolicInitiationIncludesStage := fun _ => True
      catechumenateHistoricalPreparatoryRites := True
      infantBaptismRequiresPostBaptismalCatechumenate := True
      vaticanIIRestoredAdultCatechumenateAndAdaptation := True
      initiationAccomplishedByTriad := fun _ => True
      riteSequencingDistinguished := fun _ _ => True
      ritesSignifyAndBringAboutGrace := True
      thresholdSignOfCrossMarksOwnership := True
      wordProclamationElicitsFaithResponse := True
      preBaptismalExorcismRenunciationProfession := True
      baptismalWaterConsecratedByEpiclesis := True
      essentialRiteSignifiesDeathToSinAndTrinityEntry := True
      essentialWaterValid := fun m => m.isTripleEssentialMode = true
      essentialFormulaValid := fun tr f =>
        (tr == .latinRite && f == .latinActive true) ||
        (tr == .easternRite && f == .easternPassive)
      postBaptismalRiteObserved := fun _ => True
      confirmationConfirmsAndCompletesBaptismAnointing := True
      neophyteChildOfGodEntitledToPrayOurFather := True
      eucharistFeedsNewLifeWithBodyAndBlood := True
      solemnBlessingAndMothersBlessingConclude := True
      basisAndNewLifeHold := by repeat (first | constructor | trivial)
      institutionAndGreatCommissionHold := by repeat (first | constructor | trivial)
      catechumenateAndCelebrationHold := by repeat (first | constructor | trivial)
      waterAspectsComplete := fun _ => trivial
      initiationStagesComplete := fun _ => trivial
      triadComplete := fun _ => trivial
      sequencingRecorded := ⟨trivial, trivial⟩
      tripleWaterModesValid := ⟨rfl, rfl⟩
      trinitarianFormulasValid := ⟨rfl, rfl, by intro tr; cases tr <;> decide⟩
      postRitesComplete := fun _ => trivial }
  eligibility :=
    { isLivingPerson := witnessIsLiving
      isBaptized := witnessIsBaptized
      isAbleToBeBaptized := fun p => witnessIsLiving p ∧ ¬ witnessIsBaptized p
      eligibilityRule := fun _ => Iff.rfl
      adultCatechumenateDisposesForInitiation := True
      catechumenFormationInMysteryVirtuesCharity := True
      isCatechumen := fun p => p = .livingCatechumen
      communionStatus := witnessCommunion
      catechumenJoinedToChurch := by
        intro p hp _
        subst hp
        rfl
      isChild := fun p =>
        p = .catholicInfantBaptized ∨ p = .unbaptizedInfantLiving ∨ p = .deceasedUnbaptizedChild
      bornWithFallenNatureAndOriginalSin := fun p =>
        p = .unbaptizedInfantLiving ∨ p = .deceasedUnbaptizedChild
      needsRebirthForFreedomOfChildrenOfGod := fun p =>
        p = .unbaptizedInfantLiving ∨ p = .deceasedUnbaptizedChild
      childrenNeedBaptismForFreedom := by
        intro p _ hborn
        exact hborn
      infantBaptismManifestsGratuitousGrace := True
      dutyNotToDenyOrDelayInfantBaptism := True
      accordsWithParentalNurturingRole := True
      infantBaptismImmemorialTradition := True
      infantBaptismSecondCenturyWitnessAndPossibleApostolic := True
      believingRequiresCommunityFaithOfChurch := True
      faithRequiredIsBeginningNotMature := True
      faithMustGrowAfterBaptismAndEasterVigilRenewal := True
      parentsGodparentsOfficiumAndCommunitySafeguardGrace := True
      formationAndInfantDoctrineHold := by repeat (first | constructor | trivial) }
  salvation :=
    { isOrdinaryMinister := fun tr r =>
        match tr, r with
        | .latinRite, .bishop | .latinRite, .priest | .latinRite, .deacon => True
        | .easternRite, .bishop | .easternRite, .priest => True
        | _, _ => False
      ordinaryMinisterSpec := by repeat (first | constructor | trivial)
      emergencyValidlyBaptizes := fun _ w f i =>
        w.isTripleEssentialMode = true ∧ f.isTrinitarian = true ∧ i.isSufficient = true
      emergencyRuleAnyPerson := fun _ _ _ _ hw hf hi => ⟨hw, hf, hi⟩
      groundedInUniversalSavingWillAndNecessity := True
      gospelProclaimedAndCouldAsk := fun p => p = .livingCatechumen
      canBeSaved := fun p =>
        witnessIsBaptized p ∨ p = .unbaptizedMartyr ∨
        p = .deceasedCatechumenWithDesire ∨ p = .sincereNonGospelSeeker
      lordAffirmsBaptismNecessaryForSalvation := True
      necessaryForOrdinarySalvation := fun p => p = .livingCatechumen
      ordinaryNecessityWhenGospelProclaimed := fun _ hp => hp
      churchKnowsNoOtherAssuredOrdinaryMeans := True
      godBoundSalvationToBaptismYetNotBoundBySacraments := True
      sufferedDeathForFaithUnbaptized := fun p => p = .unbaptizedMartyr
      receivesFruitsOfBaptismWithoutSacrament := fun p => p = .unbaptizedMartyr
      baptismOfBloodConfersFruits := fun _ hp => hp
      diedCatechumenWithExplicitDesireRepentanceCharity := fun p =>
        p = .deceasedCatechumenWithDesire
      explicitDesireAssuresSalvation := by
        intro p hp
        right; right; left; exact hp
      spiritOffersPaschalPossibilityToAll := True
      ignorantOfGospelAndChurchSeeksTruthDoesGodWill := fun p => p = .sincereNonGospelSeeker
      implicitDesireCanBeSaved := by
        intro p hp
        right; right; right; exact hp
      childDiedWithoutBaptism := fun p => p = .deceasedUnbaptizedChild
      entrustedToMercyInFuneralRites := fun p => p = .deceasedUnbaptizedChild
      hopedWayOfSalvationByDivineMercy := fun p => p = .deceasedUnbaptizedChild
      deceasedChildMercyAndHope := fun _ hp => ⟨hp, hp⟩
      urgentCallNotToHinderInfantBaptism := True
      necessityAndMercyPrinciplesHold := by repeat (first | constructor | trivial) }
  grace :=
    { purificationFromSinAndSpiritRebirth := witnessIsBaptized
      baptizedPrincipalEffects := fun _ hp => hp
      forgivenOriginalAndAllPersonalSinsAndPunishment := witnessIsBaptized
      nothingRemainsImpedingKingdomEntry := witnessIsBaptized
      temporalConsequencesAndConcupiscenceRemainForCombat := witnessIsBaptized
      concupiscenceHarmlessWithoutConsentByGrace := witnessIsBaptized
      isNewCreature := witnessIsBaptized
      isAdoptedSonOfGod := witnessIsBaptized
      isPartakerOfDivineNature := witnessIsBaptized
      isMemberOfChristAndCoHeir := witnessIsBaptized
      isTempleOfHolySpirit := witnessIsBaptized
      hasSanctifyingGraceOrganism := fun p s => witnessIsBaptized p ∧ s = witnessSupernaturalLife
      sanctifyingGraceEnablesVirtuesAndGifts := by
        intro p s ⟨_, hs⟩
        subst hs
        decide
      isMemberOfBodyOfChrist := witnessIsBaptized
      isIncorporatedIntoChurch := witnessIsBaptized
      onePeopleTranscendingNaturalLimits := True
      sharesCommonPriesthoodPriestlyPropheticRoyal := witnessIsBaptized
      hasEcclesialDutiesAndSacramentalRights := witnessIsBaptized
      mustProfessFaithAndJoinMission := witnessIsBaptized
      ecumenicalSacramentalBondOfUnity := by
        intro p hp
        cases p <;> simp [witnessIsBaptized] at hp <;> simp [witnessCommunion]
      hasIndelibleBaptismalCharacter := witnessIsBaptized
      noSinErasesCharacterDespiteBlockingFruit := witnessIsBaptized
      cannotBeRepeated := witnessIsBaptized
      characterConsecratesForWorshipAndCharity := witnessIsBaptized
      eschatologicalSealForResurrectionHope := witnessIsBaptized
      baptizedSinRemission := fun _ hp => ⟨hp, hp⟩
      baptizedConcupiscenceLaw := fun _ hp => ⟨hp, hp⟩
      baptizedFilialAndTempleStatus := fun _ hp => ⟨hp, hp, hp, hp, hp⟩
      baptizedEcclesialIncorporation := fun _ hp => ⟨hp, hp, trivial, hp, hp, hp⟩
      baptizedCharacterEffects := fun _ hp => ⟨hp, hp, hp, hp, hp⟩ }

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
Non-degeneracy theorem: `canonicalBaptismModel` inhabits a domain with strictly distinct
persons across baptized Catholics, separated validly-baptized Christians, eligible living
catechumens, and unbaptized sincere seekers who can be saved.
-/
theorem canonicalBaptismModel_nondegenerate :
    ∃ x y z w : canonicalBaptismModel.Person,
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ z ≠ w ∧
      canonicalBaptismModel.eligibility.isBaptized x ∧
      canonicalBaptismModel.eligibility.communionStatus x = .fullCatholicCommunion ∧
      canonicalBaptismModel.eligibility.isBaptized y ∧
      canonicalBaptismModel.eligibility.communionStatus y = .imperfectBaptismalCommunion ∧
      canonicalBaptismModel.eligibility.isAbleToBeBaptized z ∧
      ¬ canonicalBaptismModel.eligibility.isBaptized w ∧
      canonicalBaptismModel.salvation.canBeSaved w := by
  refine ⟨.catholicAdultBaptized, .separatedBaptizedChristian,
    .livingCatechumen, .sincereNonGospelSeeker, ?_⟩
  refine ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), trivial, rfl, trivial, rfl,
    ⟨trivial, fun h => h⟩, fun h => h, ?_⟩
  right; right; right; rfl

end FormalCCC.BlindA.Pillar2.Baptism
