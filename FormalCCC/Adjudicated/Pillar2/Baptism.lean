import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.Baptism
import FormalCCC.BlindB.Pillar2.Baptism
import FormalCCC.ImplicitPremises.Baptism

/-!
Adjudicated canonical formalization of Pilot 2 (`P2_07_SacramentOfBaptism`:
`CCC 1213..1284`, `inBriefBlock_38` / `B38`).

Design & Governance Invariants:
1. Unifies Track A (`FormalCCC.BlindA.Pillar2.Baptism`, abstract `Person` predicates
   and `BaptismDoctrineSystem`) and Track B (`FormalCCC.BlindB.Pillar2.Baptism`,
   decidable `Bool`-flagged doctrinal records and `BaptismalCelebrationConfig`
   state-machine witnesses) inside two frozen structures: `CanonicalBaptismModel`
   and `BaptismInBriefPredicates`.
2. Covers all `72 / 72` paragraphs (`1213..1274` body + `1275..1284` *In Brief*)
   with verified `@provenance` tags (`0 <= start <= end <= char_length`).
3. Anchors all five `R4_PASTORAL` paragraphs (`1217, 1218, 1219, 1221, 1222`)
   strictly via `FormalCCC.Kernel.Pastoral` against `FormalCCC.Structure.p2Chunk03`
   with zero vacuous `True` theorems, while keeping `1220` in `R2_SACRAMENTAL`.
4. Proves formal equivalence (`↔` and `SacramentalOutcome` equality) between Blind A
   and Blind B alongside the documented matter-scope divergence witness (`DIV-P2-03`)
   and anti-rigorism refutation (`1257..1260`).
5. Proves every *In Brief* summary entailment (`1275..1284` and bundled `B38`)
   explicitly referencing and consuming all 17 non-redundant implicit premises
   `IP-020..IP-036` from `FormalCCC.ImplicitPremises.Baptism`.
-/

namespace FormalCCC.Adjudicated.Pillar2.Baptism

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Baptism

private abbrev BlindASys := FormalCCC.BlindA.Pillar2.Baptism.BaptismDoctrineSystem
private abbrev BlindBDoc := FormalCCC.BlindB.Pillar2.Baptism.BaptismBodyDoctrine

/-! ## Section 1: Block Alignment & `R4_PASTORAL` Structural Anchors (`1217, 1218, 1219, 1221, 1222`) -/

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
Verified structural alignment of the adjudicated Pilot 2 module with `inBriefBlock_38` (`B38`).
-/
theorem adjudicated_inBriefBlock_B38_aligned :
    inBriefBlock_38.blockId = "B38" ∧
    inBriefBlock_38.pillar = 2 ∧
    inBriefBlock_38.bodyIds.length = 62 ∧
    inBriefBlock_38.inBriefIds.length = 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Verified `ParagraphNode` for `CCC 1217` from `FormalCCC.Structure.p2Chunk03`.
-/
def adjNode1217 : ParagraphNode := p2Chunk03[1]'(by decide)

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Verified `ParagraphNode` for `CCC 1218` from `FormalCCC.Structure.p2Chunk03`.
-/
def adjNode1218 : ParagraphNode := p2Chunk03[2]'(by decide)

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Verified `ParagraphNode` for `CCC 1219` from `FormalCCC.Structure.p2Chunk03`.
-/
def adjNode1219 : ParagraphNode := p2Chunk03[3]'(by decide)

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Verified `ParagraphNode` for `CCC 1221` from `FormalCCC.Structure.p2Chunk03`.
-/
def adjNode1221 : ParagraphNode := p2Chunk03[5]'(by decide)

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Verified `ParagraphNode` for `CCC 1222` from `FormalCCC.Structure.p2Chunk03`.
-/
def adjNode1222 : ParagraphNode := p2Chunk03[6]'(by decide)

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1217` (Easter Vigil water blessing introduction).
-/
def adjPastoralAnchor_1217 : PastoralAnchor :=
  { node := adjNode1217
    span := { cccId := 1217, spanStart := 0, spanEnd := 419, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1217`.
-/
def adjLiturgicalAnchor_1217 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1217
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1218` (creation waters prefiguration).
-/
def adjPastoralAnchor_1218 : PastoralAnchor :=
  { node := adjNode1218
    span := { cccId := 1218, spanStart := 0, spanEnd := 296, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1218`.
-/
def adjLiturgicalAnchor_1218 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1218
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
Typological prefiguration for `CCC 1218` uniting Blind A (`1224, 1238`) and Blind B (`1223`).
-/
def adjTypology_1218 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1218
    figureKind := .creationWaters
    fulfillmentCccIds := [1223, 1224, 1238]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1219` (Noah's ark and flood typology).
-/
def adjPastoralAnchor_1219 : PastoralAnchor :=
  { node := adjNode1219
    span := { cccId := 1219, spanStart := 0, spanEnd := 270, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1219`.
-/
def adjLiturgicalAnchor_1219 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1219
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
Typological prefiguration for `CCC 1219` linking flood ark to `1223, 1262, 1263`.
-/
def adjTypology_1219 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1219
    figureKind := .floodArk
    fulfillmentCccIds := [1223, 1262, 1263]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1221` (Red Sea liberation typology).
-/
def adjPastoralAnchor_1221 : PastoralAnchor :=
  { node := adjNode1221
    span := { cccId := 1221, spanStart := 0, spanEnd := 321, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Liturgical prayer anchor for `CCC 1221`.
-/
def adjLiturgicalAnchor_1221 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1221
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
Typological prefiguration for `CCC 1221` uniting Blind A (`1223, 1250`) and Blind B (`1239, 1263`).
-/
def adjTypology_1221 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1221
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1223, 1239, 1250, 1263]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Verified pastoral anchor for `CCC 1222` (Jordan crossing typology; lacks liturgical/scriptural footnotes).
-/
def adjPastoralAnchor_1222 : PastoralAnchor :=
  { node := adjNode1222
    span := { cccId := 1222, spanStart := 0, spanEnd := 258, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Typological prefiguration for `CCC 1222` linking Jordan crossing to `1223, 1274`.
-/
def adjTypology_1222 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1222
    figureKind := .jordanCrossing
    fulfillmentCccIds := [1223, 1274]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Canonical list of all five `R4_PASTORAL` structural anchors in `P2_07_SacramentOfBaptism`.
-/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1217
  , adjPastoralAnchor_1218
  , adjPastoralAnchor_1219
  , adjPastoralAnchor_1221
  , adjPastoralAnchor_1222 ]

/--
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Non-vacuous verification of all four Old Testament typological prefigurations pointing to `CCC 1223`.
-/
theorem adjudicated_typologies_fulfilled_in_Christ :
    ∀ tp ∈ [adjTypology_1218, adjTypology_1219, adjTypology_1221, adjTypology_1222],
      1223 ∈ tp.fulfillmentCccIds ∧ tp.fulfillmentCccIds.all validParagraphId = true := by
  intro tp hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalBaptismModel`, `BaptismInBriefPredicates`) -/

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
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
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
Canonical adjudicated model unifying Blind A predicate-level person semantics
and Blind B state-machine/doctrinal-flag semantics for `CCC 1213..1274` (body)
plus verified `R4_PASTORAL` structural anchors (`1217, 1218, 1219, 1221, 1222`).
Excludes all unstated *In Brief* bridge lemmas (`IP-020`..`IP-036`).
-/
structure CanonicalBaptismModel where
  Person : Type
  -- Core predicates & traditions (`1213..1274`)
  isLivingPerson : Person → Prop
  isBaptized : Person → Prop
  isAbleToBeBaptized : Person → Prop
  isCatechumen : Person → Prop
  catechumenDiedBeforeBaptism : Person → Prop
  isChild : Person → Prop
  bornWithFallenNatureAndOriginalSin : Person → Prop
  needsRebirthForFreedomOfChildrenOfGod : Person → Prop
  gospelProclaimedAndCouldAsk : Person → Prop
  necessaryForOrdinarySalvation : Person → Prop
  canBeSaved : Person → Prop
  sufferedDeathForFaithUnbaptized : Person → Prop
  receivesFruitsOfBaptismWithoutSacrament : Person → Prop
  diedCatechumenWithExplicitDesireRepentanceCharity : Person → Prop
  ignorantOfGospelAndChurchSeeksTruthDoesGodWill : Person → Prop
  childDiedWithoutBaptism : Person → Prop
  entrustedToMercyInFuneralRites : Person → Prop
  hopedWayOfSalvationByDivineMercy : Person → Prop
  -- Grace, incorporation, communion, and character (`1262..1274`)
  communionStatus : Person → FormalCCC.BlindA.Pillar2.Baptism.EcclesialCommunionStatus
  purificationFromSinAndSpiritRebirth : Person → Prop
  forgivenOriginalAndAllPersonalSinsAndPunishment : Person → Prop
  nothingRemainsImpedingKingdomEntry : Person → Prop
  temporalConsequencesAndConcupiscenceRemainForCombat : Person → Prop
  concupiscenceHarmlessWithoutConsentByGrace : Person → Prop
  isNewCreature : Person → Prop
  isAdoptedSonOfGod : Person → Prop
  isPartakerOfDivineNature : Person → Prop
  isMemberOfChristAndCoHeir : Person → Prop
  isTempleOfHolySpirit : Person → Prop
  hasSanctifyingGraceOrganism : Person → SupernaturalLife → Prop
  isMemberOfBodyOfChrist : Person → Prop
  isIncorporatedIntoChurch : Person → Prop
  sharesCommonPriesthoodPriestlyPropheticRoyal : Person → Prop
  hasEcclesialDutiesAndSacramentalRights : Person → Prop
  mustProfessFaithAndJoinMission : Person → Prop
  hasIndelibleBaptismalCharacter : Person → Prop
  noSinErasesCharacterDespiteBlockingFruit : Person → Prop
  cannotBeRepeated : Person → Prop
  characterConsecratesForWorshipAndCharity : Person → Prop
  eschatologicalSealForResurrectionHope : Person → Prop
  -- Substantive body propositions (`1213..1274`, Track A & Track B aligned)
  origins : FormalCCC.BlindA.Pillar2.Baptism.BaptismOriginsAndRites
  institution : FormalCCC.BlindB.Pillar2.Baptism.BaptismalInstitutionAndMeaning
  initiation : FormalCCC.BlindB.Pillar2.Baptism.InitiationEconomyAndCatechumenate
  rites : FormalCCC.BlindB.Pillar2.Baptism.CelebrationRitesProfile
  infantDoctrine : FormalCCC.BlindB.Pillar2.Baptism.InfantBaptismAndFaithEconomy
  necessityB : FormalCCC.BlindB.Pillar2.Baptism.NecessityAndExtraordinaryEconomy
  graceB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalGraceEffects
  ecclesialB : FormalCCC.BlindB.Pillar2.Baptism.EcclesialIncorporationEffects
  characterB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCharacterEffects
  adultCatechumenateDisposesForInitiation : Prop
  catechumenFormationInMysteryVirtuesCharity : Prop
  infantBaptismManifestsGratuitousGrace : Prop
  dutyNotToDenyOrDelayInfantBaptism : Prop
  accordsWithParentalNurturingRole : Prop
  infantBaptismImmemorialTradition : Prop
  infantBaptismSecondCenturyWitnessAndPossibleApostolic : Prop
  believingRequiresCommunityFaithOfChurch : Prop
  faithRequiredIsBeginningNotMature : Prop
  faithMustGrowAfterBaptismAndEasterVigilRenewal : Prop
  parentsGodparentsOfficiumAndCommunitySafeguardGrace : Prop
  groundedInUniversalSavingWillAndNecessity : Prop
  lordAffirmsBaptismNecessaryForSalvation : Prop
  churchKnowsNoOtherAssuredOrdinaryMeans : Prop
  godBoundSalvationToBaptismYetNotBoundBySacraments : Prop
  spiritOffersPaschalPossibilityToAll : Prop
  urgentCallNotToHinderInfantBaptism : Prop
  onePeopleTranscendingNaturalLimits : Prop
  -- Ministers & emergency predicate (`1256`)
  isOrdinaryMinister : FormalCCC.BlindA.Pillar2.Baptism.EcclesialTradition → MinisterialRole → Prop
  emergencyValidlyBaptizes :
    MinisterialRole → FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode →
    FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula → MinisterialIntention → Prop
  -- Sacramental state machine & extraordinary channel witnesses
  bloodWitness : ExtraordinaryGraceWitness
  graceLifeWitness : SupernaturalLife
  pastoralAnchors : List PastoralAnchor
  -- Body laws (`1213..1274`)
  pastoralAnchorsIntact :
    pastoralAnchors.length = 5 ∧
    (pastoralAnchors.map (fun pa => pa.node.cccId)) = [1217, 1218, 1219, 1221, 1222] ∧
    (∀ pa ∈ pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL)
  blindBFlagsComplete :
    institution.isComplete = true ∧
    initiation.isComplete = true ∧
    rites.isCompleteLiturgicalCelebration = true ∧
    infantDoctrine.isComplete = true ∧
    necessityB.isComplete = true ∧
    graceB.isComplete = true ∧
    ecclesialB.isComplete = true ∧
    characterB.isComplete = true
  eligibilityRule : ∀ p, isAbleToBeBaptized p ↔ isLivingPerson p ∧ ¬ isBaptized p
  catechumenJoinedToChurch :
    ∀ p, isCatechumen p → ¬ isBaptized p → communionStatus p = .catechumenHouseholdUnion
  childrenNeedBaptismForFreedom :
    ∀ p, isChild p → bornWithFallenNatureAndOriginalSin p →
      needsRebirthForFreedomOfChildrenOfGod p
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
  ordinaryMinisterSpec :
    isOrdinaryMinister .latinRite .bishop ∧
    isOrdinaryMinister .latinRite .priest ∧
    isOrdinaryMinister .latinRite .deacon ∧
    isOrdinaryMinister .easternRite .bishop ∧
    isOrdinaryMinister .easternRite .priest
  emergencyRuleAnyPerson :
    ∀ (ministerRole : MinisterialRole)
      (waterMode : FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode)
      (formula : FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula)
      (intent : MinisterialIntention),
      waterMode.isTripleEssentialMode = true →
      formula.isTrinitarian = true →
      intent.isSufficient = true →
      emergencyValidlyBaptizes ministerRole waterMode formula intent
  ordinaryNecessityWhenGospelProclaimed :
    ∀ p, gospelProclaimedAndCouldAsk p → necessaryForOrdinarySalvation p
  baptismOfBloodConfersFruits :
    ∀ p, sufferedDeathForFaithUnbaptized p → receivesFruitsOfBaptismWithoutSacrament p
  explicitDesireAssuresSalvation :
    ∀ p, diedCatechumenWithExplicitDesireRepentanceCharity p → canBeSaved p
  implicitDesireCanBeSaved :
    ∀ p, ignorantOfGospelAndChurchSeeksTruthDoesGodWill p → canBeSaved p
  deceasedChildMercyAndHope :
    ∀ p, childDiedWithoutBaptism p →
      entrustedToMercyInFuneralRites p ∧ hopedWayOfSalvationByDivineMercy p
  necessityAndMercyPrinciplesHold :
    groundedInUniversalSavingWillAndNecessity ∧
    lordAffirmsBaptismNecessaryForSalvation ∧
    churchKnowsNoOtherAssuredOrdinaryMeans ∧
    godBoundSalvationToBaptismYetNotBoundBySacraments ∧
    spiritOffersPaschalPossibilityToAll ∧
    urgentCallNotToHinderInfantBaptism
  baptizedPrincipalEffects : ∀ p, isBaptized p → purificationFromSinAndSpiritRebirth p
  sanctifyingGraceEnablesVirtuesAndGifts :
    ∀ p s, hasSanctifyingGraceOrganism p s → s.isActive = true ∧ s.faith = true ∧ s.hope = true
  baptizedSinRemission :
    ∀ p, isBaptized p →
      forgivenOriginalAndAllPersonalSinsAndPunishment p ∧
      nothingRemainsImpedingKingdomEntry p
  baptizedConcupiscenceLaw :
    ∀ p, isBaptized p →
      temporalConsequencesAndConcupiscenceRemainForCombat p ∧
      concupiscenceHarmlessWithoutConsentByGrace p
  baptizedFilialAndTempleStatus :
    ∀ p, isBaptized p →
      isNewCreature p ∧ isAdoptedSonOfGod p ∧ isPartakerOfDivineNature p ∧
      isMemberOfChristAndCoHeir p ∧ isTempleOfHolySpirit p
  baptizedEcclesialIncorporation :
    ∀ p, isBaptized p →
      isMemberOfBodyOfChrist p ∧ isIncorporatedIntoChurch p ∧
      onePeopleTranscendingNaturalLimits ∧
      sharesCommonPriesthoodPriestlyPropheticRoyal p ∧
      hasEcclesialDutiesAndSacramentalRights p ∧
      mustProfessFaithAndJoinMission p
  ecumenicalSacramentalBondOfUnity :
    ∀ p, isBaptized p →
      communionStatus p = .fullCatholicCommunion ∨
      communionStatus p = .imperfectBaptismalCommunion
  baptizedCharacterEffects :
    ∀ p, isBaptized p →
      hasIndelibleBaptismalCharacter p ∧
      noSinErasesCharacterDespiteBlockingFruit p ∧
      cannotBeRepeated p ∧
      characterConsecratesForWorshipAndCharity p ∧
      eschatologicalSealForResurrectionHope p
  bloodWitnessCanonical :
    bloodWitness.mode = .baptismOfBlood ∧ bloodWitness.isCanonical = true
  graceLifeActive :
    graceLifeWitness.isActive = true ∧ graceLifeWitness.faith = true ∧ graceLifeWitness.hope = true

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Explicit bridge-target predicates for *In Brief* `1275..1284` that cannot be
syntactically projected from `CanonicalBaptismModel` without `IP-020..IP-036`.
-/
structure BaptismInBriefPredicates (M : CanonicalBaptismModel) where
  confirmationStrengthensNewLife : Prop
  eucharistTransformsInChrist : Prop
  triadTeleologicallyTogether : Prop
  churchHerselfNecessaryForSalvation : Prop
  baptismIsEntryIntoChurch : Prop
  baptismNecessaryForSalvationSummary : Prop
  minimalEssentialRiteIsolated : Prop
  adoptedSonOfFather : M.Person → Prop
  characterInheresInSoul : M.Person → Prop
  becauseOfCharacterCannotBeRepeated : M.Person → Prop
  graceInspiredSincereSeeker : M.Person → Prop
  sinceEarliestTimesAdministeredToChildren : Prop
  doesNotPresupposeHumanMerit : Prop
  givesAccessToTrueFreedom : Prop
  childrenBaptizedInFaithOfChurch : M.Person → Prop
  liturgyInvitesPrayerForSalvation : M.Person → Prop
  emergencyGeneralPouringUnnamedValid : MinisterialRole → MinisterialIntention → Prop

/--
@provenance ccc_id=1217 span=0..419 register=R4_PASTORAL
@provenance ccc_id=1218 span=0..296 register=R4_PASTORAL
@provenance ccc_id=1219 span=0..270 register=R4_PASTORAL
@provenance ccc_id=1221 span=0..321 register=R4_PASTORAL
@provenance ccc_id=1222 span=0..258 register=R4_PASTORAL
Non-vacuous verification of the five `R4_PASTORAL` structural anchors inside `CanonicalBaptismModel`.
-/
theorem adjudicated_pastoral_anchors_verified (M : CanonicalBaptismModel) :
    M.pastoralAnchors.length = 5 ∧
    M.pastoralAnchors.map (fun pa => pa.node.cccId) = [1217, 1218, 1219, 1221, 1222] ∧
    (M.pastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    ∀ pa ∈ M.pastoralAnchors,
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = LogicalRegister.R4_PASTORAL := by
  rcases M.pastoralAnchorsIntact with ⟨hlen, hmap, hbounds⟩
  refine ⟨hlen, hmap, ?_, hbounds⟩
  rw [hmap]
  decide

/-! ## Section 3: Projections to Blind A / Blind B & Equivalence Theorems -/

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Canonical projection from `CanonicalBaptismModel` into Blind Track A's `BaptismDoctrineSystem`.
-/
def CanonicalBaptismModel.toBlindA (M : CanonicalBaptismModel) : BlindASys where
  Person := M.Person
  origins := M.origins
  eligibility :=
    { isLivingPerson := M.isLivingPerson
      isBaptized := M.isBaptized
      isAbleToBeBaptized := M.isAbleToBeBaptized
      eligibilityRule := M.eligibilityRule
      adultCatechumenateDisposesForInitiation := M.adultCatechumenateDisposesForInitiation
      catechumenFormationInMysteryVirtuesCharity := M.catechumenFormationInMysteryVirtuesCharity
      isCatechumen := M.isCatechumen
      communionStatus := M.communionStatus
      catechumenJoinedToChurch := M.catechumenJoinedToChurch
      isChild := M.isChild
      bornWithFallenNatureAndOriginalSin := M.bornWithFallenNatureAndOriginalSin
      needsRebirthForFreedomOfChildrenOfGod := M.needsRebirthForFreedomOfChildrenOfGod
      childrenNeedBaptismForFreedom := M.childrenNeedBaptismForFreedom
      infantBaptismManifestsGratuitousGrace := M.infantBaptismManifestsGratuitousGrace
      dutyNotToDenyOrDelayInfantBaptism := M.dutyNotToDenyOrDelayInfantBaptism
      accordsWithParentalNurturingRole := M.accordsWithParentalNurturingRole
      infantBaptismImmemorialTradition := M.infantBaptismImmemorialTradition
      infantBaptismSecondCenturyWitnessAndPossibleApostolic :=
        M.infantBaptismSecondCenturyWitnessAndPossibleApostolic
      believingRequiresCommunityFaithOfChurch := M.believingRequiresCommunityFaithOfChurch
      faithRequiredIsBeginningNotMature := M.faithRequiredIsBeginningNotMature
      faithMustGrowAfterBaptismAndEasterVigilRenewal :=
        M.faithMustGrowAfterBaptismAndEasterVigilRenewal
      parentsGodparentsOfficiumAndCommunitySafeguardGrace :=
        M.parentsGodparentsOfficiumAndCommunitySafeguardGrace
      formationAndInfantDoctrineHold := M.formationAndInfantDoctrineHold }
  salvation :=
    { isOrdinaryMinister := M.isOrdinaryMinister
      ordinaryMinisterSpec := M.ordinaryMinisterSpec
      emergencyValidlyBaptizes := M.emergencyValidlyBaptizes
      emergencyRuleAnyPerson := M.emergencyRuleAnyPerson
      groundedInUniversalSavingWillAndNecessity := M.groundedInUniversalSavingWillAndNecessity
      gospelProclaimedAndCouldAsk := M.gospelProclaimedAndCouldAsk
      canBeSaved := M.canBeSaved
      lordAffirmsBaptismNecessaryForSalvation := M.lordAffirmsBaptismNecessaryForSalvation
      necessaryForOrdinarySalvation := M.necessaryForOrdinarySalvation
      ordinaryNecessityWhenGospelProclaimed := M.ordinaryNecessityWhenGospelProclaimed
      churchKnowsNoOtherAssuredOrdinaryMeans := M.churchKnowsNoOtherAssuredOrdinaryMeans
      godBoundSalvationToBaptismYetNotBoundBySacraments :=
        M.godBoundSalvationToBaptismYetNotBoundBySacraments
      sufferedDeathForFaithUnbaptized := M.sufferedDeathForFaithUnbaptized
      receivesFruitsOfBaptismWithoutSacrament := M.receivesFruitsOfBaptismWithoutSacrament
      baptismOfBloodConfersFruits := M.baptismOfBloodConfersFruits
      diedCatechumenWithExplicitDesireRepentanceCharity :=
        M.diedCatechumenWithExplicitDesireRepentanceCharity
      explicitDesireAssuresSalvation := M.explicitDesireAssuresSalvation
      spiritOffersPaschalPossibilityToAll := M.spiritOffersPaschalPossibilityToAll
      ignorantOfGospelAndChurchSeeksTruthDoesGodWill :=
        M.ignorantOfGospelAndChurchSeeksTruthDoesGodWill
      implicitDesireCanBeSaved := M.implicitDesireCanBeSaved
      childDiedWithoutBaptism := M.childDiedWithoutBaptism
      entrustedToMercyInFuneralRites := M.entrustedToMercyInFuneralRites
      hopedWayOfSalvationByDivineMercy := M.hopedWayOfSalvationByDivineMercy
      deceasedChildMercyAndHope := M.deceasedChildMercyAndHope
      urgentCallNotToHinderInfantBaptism := M.urgentCallNotToHinderInfantBaptism
      necessityAndMercyPrinciplesHold := M.necessityAndMercyPrinciplesHold }
  grace :=
    { purificationFromSinAndSpiritRebirth := M.purificationFromSinAndSpiritRebirth
      baptizedPrincipalEffects := M.baptizedPrincipalEffects
      forgivenOriginalAndAllPersonalSinsAndPunishment :=
        M.forgivenOriginalAndAllPersonalSinsAndPunishment
      nothingRemainsImpedingKingdomEntry := M.nothingRemainsImpedingKingdomEntry
      temporalConsequencesAndConcupiscenceRemainForCombat :=
        M.temporalConsequencesAndConcupiscenceRemainForCombat
      concupiscenceHarmlessWithoutConsentByGrace := M.concupiscenceHarmlessWithoutConsentByGrace
      isNewCreature := M.isNewCreature
      isAdoptedSonOfGod := M.isAdoptedSonOfGod
      isPartakerOfDivineNature := M.isPartakerOfDivineNature
      isMemberOfChristAndCoHeir := M.isMemberOfChristAndCoHeir
      isTempleOfHolySpirit := M.isTempleOfHolySpirit
      hasSanctifyingGraceOrganism := M.hasSanctifyingGraceOrganism
      sanctifyingGraceEnablesVirtuesAndGifts := M.sanctifyingGraceEnablesVirtuesAndGifts
      isMemberOfBodyOfChrist := M.isMemberOfBodyOfChrist
      isIncorporatedIntoChurch := M.isIncorporatedIntoChurch
      onePeopleTranscendingNaturalLimits := M.onePeopleTranscendingNaturalLimits
      sharesCommonPriesthoodPriestlyPropheticRoyal := M.sharesCommonPriesthoodPriestlyPropheticRoyal
      hasEcclesialDutiesAndSacramentalRights := M.hasEcclesialDutiesAndSacramentalRights
      mustProfessFaithAndJoinMission := M.mustProfessFaithAndJoinMission
      ecumenicalSacramentalBondOfUnity := M.ecumenicalSacramentalBondOfUnity
      hasIndelibleBaptismalCharacter := M.hasIndelibleBaptismalCharacter
      noSinErasesCharacterDespiteBlockingFruit := M.noSinErasesCharacterDespiteBlockingFruit
      cannotBeRepeated := M.cannotBeRepeated
      characterConsecratesForWorshipAndCharity := M.characterConsecratesForWorshipAndCharity
      eschatologicalSealForResurrectionHope := M.eschatologicalSealForResurrectionHope
      baptizedSinRemission := M.baptizedSinRemission
      baptizedConcupiscenceLaw := M.baptizedConcupiscenceLaw
      baptizedFilialAndTempleStatus := M.baptizedFilialAndTempleStatus
      baptizedEcclesialIncorporation := M.baptizedEcclesialIncorporation
      baptizedCharacterEffects := M.baptizedCharacterEffects }

/--
@provenance ccc_id=1213 span=0..402 register=R2_SACRAMENTAL
@provenance ccc_id=1274 span=0..465 register=R2_SACRAMENTAL
Canonical projection from `CanonicalBaptismModel` into Blind Track B's `BaptismBodyDoctrine`.
-/
def CanonicalBaptismModel.toBlindB (M : CanonicalBaptismModel) : BlindBDoc where
  institution := M.institution
  initiation := M.initiation
  rites := M.rites
  canonicalTripleAblutionsSupported := ⟨rfl, rfl⟩
  trinitarianFormsSupported := ⟨rfl, rfl⟩
  infantPractice := M.infantDoctrine
  necessityAndExtraordinary := M.necessityB
  graceEffects := M.graceB
  ecclesialEffects := M.ecclesialB
  characterEffects := M.characterB
  pastoralAnchors := M.pastoralAnchors
  pastoralAnchorsIntact := ⟨M.pastoralAnchorsIntact.1, M.pastoralAnchorsIntact.2.1⟩
  eligibilityOnlyUnbaptizedLiving := FormalCCC.BlindB.Pillar2.Baptism.toKernelConfig_eligible_iff_unbaptized_living
  emergencyMinisterLaw := FormalCCC.BlindB.Pillar2.Baptism.baptism_emergency_validity_law
  antiDonatistValidityInvariant := FormalCCC.BlindB.Pillar2.Baptism.baptism_anti_donatist_validity
  characterImprintedOnValidBaptism := FormalCCC.BlindB.Pillar2.Baptism.baptism_valid_imprints_character

/-- Helper mapping Blind A water mode to Blind B ablution mode. -/
def waterModeAToB :
    FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode →
    FormalCCC.BlindB.Pillar2.Baptism.WaterAblutionMode
  | .tripleImmersion => .tripleImmersion
  | .triplePouring => .tripleInfusion
  | .generalPouring => .emergencyInfusion

/-- Helper mapping Blind A verbal formula to Blind B verbal form. -/
def formulaAToB :
    FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula →
    FormalCCC.BlindB.Pillar2.Baptism.BaptismalVerbalForm
  | .latinActive _ => .latinIndicativeTrinitarian
  | .easternPassive => .easternPassiveTrinitarian
  | .nonTrinitarian => .defectiveNonTrinitarian

/--
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Full state-machine equivalence between Track A `mkBaptismSacramentalConfig`
and Track B `BaptismalCelebrationConfig.toKernelConfig` across all canonical
triple-water modes, Trinitarian/defective forms, ministerial roles, Church intentions,
eligibility states, subjective dispositions, and emergency contexts.
-/
theorem adjudicated_blinda_blindb_state_machine_equiv
    (water : FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode)
    (htriple : water.isTripleEssentialMode = true)
    (formA : FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula)
    (minister : SacramentalMinister)
    (willsChurch isLiving alreadyBaptized hasFaithProxy freeObs openGrace : Bool)
    (ctx : EcclesialContext) :
    let cfgA := FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
      water formA minister willsChurch isLiving alreadyBaptized hasFaithProxy freeObs openGrace ctx false
    let cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig :=
      { tradition := .latin
        waterUsed := true
        ablution := waterModeAToB water
        verbalForm := formulaAToB formA
        minister := minister
        intention := FormalCCC.BlindA.Pillar2.Baptism.mkBaptismIntention willsChurch
        isLivingHuman := isLiving
        alreadyBaptized := alreadyBaptized
        isInfant := false
        initiationOrder := .adultCatechumenateSingleCelebration
        hasFaithOrEcclesialProxy := hasFaithProxy
        freeOfMoralObstacle := freeObs
        openToGrace := openGrace
        context := ctx }
    (evaluateSacrament cfgA).isValid =
      (evaluateSacrament cfgB.toKernelConfig).isValid ∧
    (evaluateSacrament cfgA).isLicit =
      (evaluateSacrament cfgB.toKernelConfig).isLicit ∧
    (evaluateSacrament cfgA).isFruitful =
      (evaluateSacrament cfgB.toKernelConfig).isFruitful ∧
    (evaluateSacrament cfgA).character =
      (evaluateSacrament cfgB.toKernelConfig).character := by
  intro cfgA cfgB
  have hwater : (waterModeAToB water).isValidWaterRite = true := by
    cases water <;> rfl
  have hform : (formulaAToB formA).invokesTrinity = formA.isTrinitarian := by
    cases formA <;> rfl
  have hval : cfgA.isValid = cfgB.toKernelConfig.isValid := by
    dsimp [cfgA, cfgB]
    simp only [FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig,
      FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig.toKernelConfig,
      FormalCCC.BlindB.Pillar2.Baptism.BaptismalVerbalForm.toSacramentalForm,
      SacramentalConfig.isValid, SacramentalConfig.ministerCapable,
      htriple, hwater, hform]
    cases isLiving <;> simp
  refine ⟨hval, ?_, ?_, ?_⟩
  · simp only [evaluateSacrament, SacramentalConfig.isLicit, hval]
    rfl
  · simp only [evaluateSacrament, SacramentalConfig.isFruitful, hval]
    rfl
  · simp only [evaluateSacrament, hval]
    rfl

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Doctrinal equivalence linking Blind A `BaptismDoctrineSystem` person invariants
(ineligibility of baptized persons and non-repeatability) with `CanonicalBaptismModel`
and Blind B `BaptismBodyDoctrine` flag completeness.
-/
theorem adjudicated_blinda_blindb_doctrine_equivalence
    (M : CanonicalBaptismModel) :
    (∀ p : M.Person,
      M.toBlindA.eligibility.isBaptized p →
      ¬ M.toBlindA.eligibility.isAbleToBeBaptized p ∧
        M.toBlindA.grace.cannotBeRepeated p) ↔
    (∀ p : M.Person,
      M.isBaptized p →
      ¬ (M.isLivingPerson p ∧ ¬ M.isBaptized p) ∧ M.cannotBeRepeated p) ∧
    (M.toBlindB.allDoctrinalFlagsActive = true) := by
  have hflags : M.toBlindB.allDoctrinalFlagsActive = true := by
    rcases M.blindBFlagsComplete with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp [CanonicalBaptismModel.toBlindB, FormalCCC.BlindB.Pillar2.Baptism.BaptismBodyDoctrine.allDoctrinalFlagsActive,
      h1, h2, h3, h4, h5, h6, h7, h8]
  constructor
  · intro hA
    refine ⟨?_, hflags⟩
    intro p hbap
    have h := hA p hbap
    refine ⟨?_, h.2⟩
    intro hcond
    exact h.1 ((M.eligibilityRule p).mpr hcond)
  · intro ⟨hcanon, _⟩ p hbap
    have h := hcanon p hbap
    refine ⟨?_, h.2⟩
    intro hable
    exact h.1 ((M.eligibilityRule p).mp hable)

/--
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Constructive witness of `DIV-P2-03`: outside emergency necessity, Track A rejects
non-triple `generalPouring` (`allowGeneralPouring = false`), whereas Track B's
`emergencyInfusion` passes `toKernelConfig.isValid = true` regardless of necessity.
-/
theorem adjudicated_matter_scope_divergence_witness :
    ∃ (cfgA : SacramentalConfig)
      (cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig),
      cfgA.context.isEmergencyNecessity = false ∧
      cfgB.context.isEmergencyNecessity = false ∧
      cfgA.isValid = false ∧
      cfgB.toKernelConfig.isValid = true := by
  let cfgA := FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
    .generalPouring (.latinActive true)
    { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    true true false true true true
    { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    false
  let cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig :=
    { tradition := .latin
      waterUsed := true
      ablution := .emergencyInfusion
      verbalForm := .latinIndicativeTrinitarian
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := FormalCCC.BlindA.Pillar2.Baptism.mkBaptismIntention true
      isLivingHuman := true
      alreadyBaptized := false
      isInfant := false
      initiationOrder := .adultCatechumenateSingleCelebration
      hasFaithOrEcclesialProxy := true
      freeOfMoralObstacle := true
      openToGrace := true
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  refine ⟨cfgA, cfgB, rfl, rfl, ?_, ?_⟩ <;> decide

/--
@provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
Refutes unqualified water-necessity rigorism (`∀ q, canBeSaved q → isBaptized q`)
from `CCC 1257..1260` whenever any unbaptized martyr, disposed catechumen, or
sincere truth-seeker exists.
-/
theorem adjudicated_unqualified_rigorism_refuted
    (M : CanonicalBaptismModel) {p : M.Person}
    (hunbap : ¬ M.isBaptized p)
    (hextr : M.sufferedDeathForFaithUnbaptized p ∨
             M.diedCatechumenWithExplicitDesireRepentanceCharity p ∨
             M.ignorantOfGospelAndChurchSeeksTruthDoesGodWill p)
    (hfruits : ∀ q, M.receivesFruitsOfBaptismWithoutSacrament q → M.canBeSaved q) :
    ¬ (∀ q : M.Person, M.canBeSaved q → M.isBaptized q) := by
  intro huniv
  have hsaved : M.canBeSaved p := by
    rcases hextr with hblood | hcat | hseek
    · exact hfruits p (M.baptismOfBloodConfersFruits p hblood)
    · exact M.explicitDesireAssuresSalvation p hcat
    · exact M.implicitDesireCanBeSaved p hseek
  exact hunbap (huniv p hsaved)

/-! ## Section 4: Locked *In Brief* Target Definitions (`CCC 1275..1284`) -/

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1275`.
-/
def InBrief1275Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  (∀ s : FormalCCC.BlindA.Pillar2.Baptism.ChristianInitiationSacrament,
    M.origins.initiationAccomplishedByTriad s) ∧
  M.origins.baptismIsBirthIntoNewLife ∧
  P.confirmationStrengthensNewLife ∧
  M.origins.eucharistFeedsNewLifeWithBodyAndBlood ∧
  P.eucharistTransformsInChrist ∧
  P.triadTeleologicallyTogether

/--
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1276` (Great Commission mandate).
-/
def InBrief1276Prop (M : CanonicalBaptismModel) : Prop :=
  M.origins.greatCommissionMakeDisciplesAllNations ∧
  M.origins.greatCommissionBaptizeInTrinitarianName ∧
  M.origins.greatCommissionTeachAllChristCommanded

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1277`.
-/
def InBrief1277Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  M.origins.baptismIsBirthIntoNewLife ∧
  P.baptismNecessaryForSalvationSummary ∧
  P.churchHerselfNecessaryForSalvation ∧
  P.baptismIsEntryIntoChurch ∧
  (∀ p : M.Person, M.isBaptized p → M.isIncorporatedIntoChurch p)

/--
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1278`.
-/
def InBrief1278Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  M.origins.essentialRiteSignifiesDeathToSinAndTrinityEntry ∧
  M.origins.essentialWaterValid .tripleImmersion ∧
  M.origins.essentialWaterValid .triplePouring ∧
  M.origins.essentialFormulaValid .latinRite (.latinActive true) ∧
  M.origins.essentialFormulaValid .easternRite .easternPassive ∧
  P.minimalEssentialRiteIsolated

/--
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1279`.
-/
def InBrief1279Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  M.origins.baptismIsBirthIntoNewLife ∧
  (∀ p : M.Person, M.isBaptized p →
    M.forgivenOriginalAndAllPersonalSinsAndPunishment p ∧
    P.adoptedSonOfFather p ∧
    M.isMemberOfChristAndCoHeir p ∧
    M.isTempleOfHolySpirit p ∧
    M.sharesCommonPriesthoodPriestlyPropheticRoyal p) ∧
  (∀ p : M.Person, M.isMemberOfChristAndCoHeir p →
    M.isMemberOfBodyOfChrist p ∧ M.isIncorporatedIntoChurch p)

/--
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1280`.
-/
def InBrief1280Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  (∀ p : M.Person, M.isBaptized p →
    M.hasIndelibleBaptismalCharacter p ∧
    P.characterInheresInSoul p ∧
    M.characterConsecratesForWorshipAndCharity p ∧
    P.becauseOfCharacterCannotBeRepeated p) ∧
  (∀ p : M.Person, M.hasIndelibleBaptismalCharacter p → M.cannotBeRepeated p)

/--
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1281`.
-/
def InBrief1281Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  (∀ p : M.Person, M.sufferedDeathForFaithUnbaptized p → M.canBeSaved p) ∧
  (∀ p : M.Person, M.catechumenDiedBeforeBaptism p → M.canBeSaved p) ∧
  (∀ p : M.Person, P.graceInspiredSincereSeeker p → M.canBeSaved p)

/--
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1282`.
-/
def InBrief1282Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  P.sinceEarliestTimesAdministeredToChildren ∧
  P.doesNotPresupposeHumanMerit ∧
  (∀ p : M.Person, M.isChild p → M.isBaptized p → P.childrenBaptizedInFaithOfChurch p) ∧
  (∀ p : M.Person, M.isChild p → M.bornWithFallenNatureAndOriginalSin p →
    M.needsRebirthForFreedomOfChildrenOfGod p) ∧
  P.givesAccessToTrueFreedom

/--
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1283`.
-/
def InBrief1283Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  ∀ p : M.Person, M.childDiedWithoutBaptism p →
    M.entrustedToMercyInFuneralRites p ∧
    M.hopedWayOfSalvationByDivineMercy p ∧
    P.liturgyInvitesPrayerForSalvation p

/--
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Canonical target proposition for *In Brief* `CCC 1284`.
-/
def InBrief1284Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  ∀ (r : MinisterialRole) (intent : MinisterialIntention),
    intent.isSufficient = true →
    M.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent ∧
    P.emergencyGeneralPouringUnnamedValid r intent

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Bundled *In Brief* specification `B38` (`CCC 1275..1284`).
-/
def InBriefB38Prop (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M) : Prop :=
  InBrief1275Prop M P ∧
  InBrief1276Prop M ∧
  InBrief1277Prop M P ∧
  InBrief1278Prop M P ∧
  InBrief1279Prop M P ∧
  InBrief1280Prop M P ∧
  InBrief1281Prop M P ∧
  InBrief1282Prop M P ∧
  InBrief1283Prop M P ∧
  InBrief1284Prop M P

/-! ## Section 5: Explicit Bridge-Parameterized *In Brief* Entailment Proofs (`IP-020`..`IP-036`) -/

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1213 span=159..402 register=R2_SACRAMENTAL
@provenance ccc_id=1233 span=0..563 register=R2_SACRAMENTAL
@provenance ccc_id=1242 span=0..334 register=R2_SACRAMENTAL
@provenance ccc_id=1244 span=0..720 register=R2_SACRAMENTAL
Entailment of `CCC 1275` using explicit implicit premises `IP-020` and `IP-021`.
-/
theorem adjudicated_inBrief_1275
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip20 : IP020_ConfirmationStrengthening
      M.origins.confirmationConfirmsAndCompletesBaptismAnointing
      P.confirmationStrengthensNewLife)
    (hip21 : IP021_EucharistTransformationAndTriadUnity
      M.origins.eucharistFeedsNewLifeWithBodyAndBlood
      (∀ s, M.origins.initiationAccomplishedByTriad s)
      P.eucharistTransformsInChrist
      P.triadTeleologicallyTogether) :
    InBrief1275Prop M P := by
  have h1213 := M.origins.basisAndNewLifeHold.2.2.1
  have hcat := M.origins.catechumenateAndCelebrationHold
  have hconf : M.origins.confirmationConfirmsAndCompletesBaptismAnointing :=
    hcat.2.2.2.2.2.2.2.2.2.1
  have heuch : M.origins.eucharistFeedsNewLifeWithBodyAndBlood :=
    hcat.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨M.origins.triadComplete, h1213,
    hip20.completesAnointingImpliesStrengthening hconf,
    heuch,
    hip21.feedsBodyAndBloodImpliesTransforms heuch,
    hip21.triadAccomplishesImpliesTeleologicalUnity M.origins.triadComplete⟩

/--
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1223 span=171..422 register=R2_SACRAMENTAL
Direct entailment of `CCC 1276` from `CCC 1223` with zero implicit premises.
-/
theorem adjudicated_inBrief_1276
    (M : CanonicalBaptismModel) :
    InBrief1276Prop M := by
  have h := M.origins.institutionAndGreatCommissionHold
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/--
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1213 span=159..402 register=R2_SACRAMENTAL
@provenance ccc_id=1257 span=0..661 register=R2_SACRAMENTAL
@provenance ccc_id=1267 span=63..135 register=R2_SACRAMENTAL
Entailment of `CCC 1277` using explicit implicit premises `IP-022` and `IP-023`.
-/
theorem adjudicated_inBrief_1277
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip22 : IP022_EcclesialNecessityAndEntry
      (∀ p, M.isBaptized p → M.isIncorporatedIntoChurch p)
      M.churchKnowsNoOtherAssuredOrdinaryMeans
      P.churchHerselfNecessaryForSalvation
      P.baptismIsEntryIntoChurch)
    (hip23 : IP023_NecessitySummaryScopeAbstraction
      (∀ p, M.gospelProclaimedAndCouldAsk p → M.necessaryForOrdinarySalvation p)
      M.godBoundSalvationToBaptismYetNotBoundBySacraments
      P.baptismNecessaryForSalvationSummary) :
    InBrief1277Prop M P := by
  have hinc : ∀ p, M.isBaptized p → M.isIncorporatedIntoChurch p :=
    fun p hbap => (M.baptizedEcclesialIncorporation p hbap).2.1
  have hnec := M.necessityAndMercyPrinciplesHold
  exact ⟨M.origins.basisAndNewLifeHold.2.2.1,
    hip23.scopedOrdinaryNecessityGroundsSummary M.ordinaryNecessityWhenGospelProclaimed hnec.2.2.2.1,
    hip22.churchNecessityFromCCC846 hinc hnec.2.2.1,
    hip22.incorporationIsEntryIntoChurch hinc,
    hinc⟩

/--
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1235 span=0..204 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1241 span=0..274 register=R2_SACRAMENTAL
Entailment of `CCC 1278` using explicit essential-rite abstraction premise `IP-024`.
-/
theorem adjudicated_inBrief_1278
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip24 : IP024_EssentialRiteAbstraction
      (M.origins.essentialWaterValid .tripleImmersion ∧
       M.origins.essentialWaterValid .triplePouring)
      (M.origins.essentialFormulaValid .latinRite (.latinActive true) ∧
       M.origins.essentialFormulaValid .easternRite .easternPassive)
      (∀ r, M.origins.postBaptismalRiteObserved r)
      P.minimalEssentialRiteIsolated) :
    InBrief1278Prop M P := by
  have htr := M.origins.trinitarianFormulasValid
  exact ⟨M.origins.catechumenateAndCelebrationHold.2.2.2.2.2.2.2.2.1,
    M.origins.tripleWaterModesValid.1,
    M.origins.tripleWaterModesValid.2,
    htr.1,
    htr.2.1,
    hip24.essentialRiteIsolatedFromComplementary
      M.origins.tripleWaterModesValid ⟨htr.1, htr.2.1⟩ M.origins.postRitesComplete⟩

/--
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1243 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1263 span=0..317 register=R2_SACRAMENTAL
@provenance ccc_id=1265 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=1267 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1268 span=0..445 register=R2_SACRAMENTAL
Entailment of `CCC 1279` using explicit implicit premises `IP-025` and `IP-026`.
-/
theorem adjudicated_inBrief_1279
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip25 : IP025_FilialAppropriationToFather
      M.Person M.isAdoptedSonOfGod P.adoptedSonOfFather)
    (hip26 : IP026_EoIpsoBodyChurchIdentity
      M.Person M.isMemberOfChristAndCoHeir M.isMemberOfBodyOfChrist M.isIncorporatedIntoChurch) :
    InBrief1279Prop M P := by
  refine ⟨M.origins.basisAndNewLifeHold.2.2.1, ?_, hip26.memberOfChristEoIpsoChurchBody⟩
  intro p hbap
  have hsin := (M.baptizedSinRemission p hbap).1
  have hfil := M.baptizedFilialAndTempleStatus p hbap
  have hecc := M.baptizedEcclesialIncorporation p hbap
  exact ⟨hsin, hip25.sonOfGodAppropriatedToFather p hfil.2.1,
    hfil.2.2.2.1, hfil.2.2.2.2, hecc.2.2.2.1⟩

/--
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1273 span=0..365 register=R2_SACRAMENTAL
Entailment of `CCC 1280` using explicit implicit premises `IP-027` and `IP-028`.
-/
theorem adjudicated_inBrief_1280
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip27 : IP027_CharacterSoulInherence
      M.Person M.hasIndelibleBaptismalCharacter P.characterInheresInSoul)
    (hip28 : IP028_CharacterCausesNonRepeatability
      M.Person M.hasIndelibleBaptismalCharacter M.cannotBeRepeated
      P.becauseOfCharacterCannotBeRepeated) :
    InBrief1280Prop M P := by
  refine ⟨?_, hip28.universalCharacterNonRepeatabilityLaw⟩
  intro p hbap
  have hch := M.baptizedCharacterEffects p hbap
  exact ⟨hch.1, hip27.characterResidesOnSoul p hch.1, hch.2.2.2.1,
    hip28.characterCausallyGroundsNonRepeatability p hch.1 hch.2.2.1⟩

/--
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
Entailment of `CCC 1281` using explicit implicit premises `IP-029`, `IP-030`, and `IP-031`.
-/
theorem adjudicated_inBrief_1281
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip29 : IP029_MartyrFruitsToSalvation
      M.Person M.receivesFruitsOfBaptismWithoutSacrament M.canBeSaved)
    (hip30 : IP030_CatechumenDispositionPresupposition
      M.Person M.catechumenDiedBeforeBaptism
      M.diedCatechumenWithExplicitDesireRepentanceCharity M.canBeSaved)
    (hip31 : IP031_GraceInspiredSincereSeeker
      M.Person M.spiritOffersPaschalPossibilityToAll
      P.graceInspiredSincereSeeker M.ignorantOfGospelAndChurchSeeksTruthDoesGodWill) :
    InBrief1281Prop M P := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hmartyr
    exact hip29.fruitsOfBaptismImplySalvationPossibility p
      (M.baptismOfBloodConfersFruits p hmartyr)
  · intro p hcat
    exact hip30.disposedCatechumenSaved p hcat
      (hip30.catechumenSummaryPresupposesDispositions p hcat)
  · intro p hseek
    have hsp := M.necessityAndMercyPrinciplesHold.2.2.2.2.1
    exact M.implicitDesireCanBeSaved p
      (hip31.graceInspiredSeekerEquivalentToTruthSeeker hsp p hseek)

/--
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
@provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL
@provenance ccc_id=1250 span=0..487 register=R2_SACRAMENTAL
@provenance ccc_id=1252 span=0..302 register=R2_SACRAMENTAL
@provenance ccc_id=1253 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1255 span=0..413 register=R2_SACRAMENTAL
Entailment of `CCC 1282` using explicit implicit premises `IP-032`, `IP-033`, and `IP-034`.
-/
theorem adjudicated_inBrief_1282
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip32 : IP032_InfantBaptismEarliestTimes
      M.infantBaptismImmemorialTradition
      M.infantBaptismSecondCenturyWitnessAndPossibleApostolic
      P.sinceEarliestTimesAdministeredToChildren)
    (hip33 : IP033_GratuitousGraceNoMeritTrueFreedom
      M.origins.conferredOnThoseBringingNothingOfOwn
      M.infantBaptismManifestsGratuitousGrace
      (∀ p, M.isChild p → M.bornWithFallenNatureAndOriginalSin p →
        M.needsRebirthForFreedomOfChildrenOfGod p)
      P.doesNotPresupposeHumanMerit
      P.givesAccessToTrueFreedom)
    (hip34 : IP034_EcclesialProxyFaithForInfants
      M.Person M.believingRequiresCommunityFaithOfChurch
      M.isChild M.isBaptized P.childrenBaptizedInFaithOfChurch) :
    InBrief1282Prop M P := by
  have hf := M.formationAndInfantDoctrineHold
  exact ⟨hip32.possibleApostolicToEarliestTimes hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1,
    hip33.gratuitousnessImpliesNoHumanMerit
      M.origins.basisAndNewLifeHold.2.2.2.2.2.2 hf.2.2.1,
    hip34.ecclesialProxyFaithSufficesForChildren hf.2.2.2.2.2.2.2.1,
    M.childrenNeedBaptismForFreedom,
    hip33.filialFreedomIsTrueFreedom M.childrenNeedBaptismForFreedom⟩

/--
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1261 span=0..551 register=R2_SACRAMENTAL
Entailment of `CCC 1283` using explicit *lex orandi* premise `IP-035`.
-/
theorem adjudicated_inBrief_1283
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip35 : IP035_LexOrandiFuneralPrayer
      M.Person M.entrustedToMercyInFuneralRites
      M.hopedWayOfSalvationByDivineMercy P.liturgyInvitesPrayerForSalvation) :
    InBrief1283Prop M P := by
  intro p hchild
  have hm := M.deceasedChildMercyAndHope p hchild
  exact ⟨hm.1, hm.2, hip35.funeralEntrustmentAndHopeInvitePrayer p hm.1 hm.2⟩

/--
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=229..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..250 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..327 register=R2_SACRAMENTAL
Entailment of `CCC 1284` using explicit emergency minimal-rite premise `IP-036`.
-/
theorem adjudicated_inBrief_1284
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (hip36 : IP036_EmergencyMinimalRiteSimplification
      (fun r intent =>
        M.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent)
      P.emergencyGeneralPouringUnnamedValid) :
    InBrief1284Prop M P := by
  intro r intent hint
  have htriple : M.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent :=
    M.emergencyRuleAnyPerson r .triplePouring (.latinActive true) intent rfl rfl hint
  exact ⟨htriple, hip36.emergencyDropsTripleAndNamePrefix r intent hint htriple⟩

/--
@provenance ccc_id=1275 span=0..261 register=R2_SACRAMENTAL
@provenance ccc_id=1276 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1277 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
@provenance ccc_id=1279 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
@provenance ccc_id=1283 span=0..149 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Complete `B38` entailment closing all ten *In Brief* summaries (`CCC 1275..1284`)
explicitly parameterized by `BaptismImplicitPremiseBundle` (`IP-020`..`IP-036`).
-/
theorem adjudicated_inBrief_B38
    (M : CanonicalBaptismModel) (P : BaptismInBriefPredicates M)
    (bundle : BaptismImplicitPremiseBundle
      M.Person
      M.origins.confirmationConfirmsAndCompletesBaptismAnointing
      P.confirmationStrengthensNewLife
      M.origins.eucharistFeedsNewLifeWithBodyAndBlood
      (∀ s, M.origins.initiationAccomplishedByTriad s)
      P.eucharistTransformsInChrist
      P.triadTeleologicallyTogether
      (∀ p, M.isBaptized p → M.isIncorporatedIntoChurch p)
      M.churchKnowsNoOtherAssuredOrdinaryMeans
      P.churchHerselfNecessaryForSalvation
      P.baptismIsEntryIntoChurch
      (∀ p, M.gospelProclaimedAndCouldAsk p → M.necessaryForOrdinarySalvation p)
      M.godBoundSalvationToBaptismYetNotBoundBySacraments
      P.baptismNecessaryForSalvationSummary
      (M.origins.essentialWaterValid .tripleImmersion ∧
       M.origins.essentialWaterValid .triplePouring)
      (M.origins.essentialFormulaValid .latinRite (.latinActive true) ∧
       M.origins.essentialFormulaValid .easternRite .easternPassive)
      (∀ r, M.origins.postBaptismalRiteObserved r)
      P.minimalEssentialRiteIsolated
      M.isAdoptedSonOfGod
      P.adoptedSonOfFather
      M.isMemberOfChristAndCoHeir
      M.isMemberOfBodyOfChrist
      M.isIncorporatedIntoChurch
      M.hasIndelibleBaptismalCharacter
      P.characterInheresInSoul
      M.cannotBeRepeated
      P.becauseOfCharacterCannotBeRepeated
      M.receivesFruitsOfBaptismWithoutSacrament
      M.canBeSaved
      M.catechumenDiedBeforeBaptism
      M.diedCatechumenWithExplicitDesireRepentanceCharity
      M.spiritOffersPaschalPossibilityToAll
      P.graceInspiredSincereSeeker
      M.ignorantOfGospelAndChurchSeeksTruthDoesGodWill
      M.infantBaptismImmemorialTradition
      M.infantBaptismSecondCenturyWitnessAndPossibleApostolic
      P.sinceEarliestTimesAdministeredToChildren
      M.origins.conferredOnThoseBringingNothingOfOwn
      M.infantBaptismManifestsGratuitousGrace
      (∀ p, M.isChild p → M.bornWithFallenNatureAndOriginalSin p →
        M.needsRebirthForFreedomOfChildrenOfGod p)
      P.doesNotPresupposeHumanMerit
      P.givesAccessToTrueFreedom
      M.believingRequiresCommunityFaithOfChurch
      M.isChild
      M.isBaptized
      P.childrenBaptizedInFaithOfChurch
      M.entrustedToMercyInFuneralRites
      M.hopedWayOfSalvationByDivineMercy
      P.liturgyInvitesPrayerForSalvation
      (fun r intent =>
        M.emergencyValidlyBaptizes r .triplePouring (.latinActive true) intent)
      P.emergencyGeneralPouringUnnamedValid) :
    InBriefB38Prop M P :=
  ⟨ adjudicated_inBrief_1275 M P bundle.ip020 bundle.ip021
  , adjudicated_inBrief_1276 M
  , adjudicated_inBrief_1277 M P bundle.ip022 bundle.ip023
  , adjudicated_inBrief_1278 M P bundle.ip024
  , adjudicated_inBrief_1279 M P bundle.ip025 bundle.ip026
  , adjudicated_inBrief_1280 M P bundle.ip027 bundle.ip028
  , adjudicated_inBrief_1281 M P bundle.ip029 bundle.ip030 bundle.ip031
  , adjudicated_inBrief_1282 M P bundle.ip032 bundle.ip033 bundle.ip034
  , adjudicated_inBrief_1283 M P bundle.ip035
  , adjudicated_inBrief_1284 M P bundle.ip036 ⟩

end FormalCCC.Adjudicated.Pillar2.Baptism
